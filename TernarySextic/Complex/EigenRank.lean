import TernarySextic.Complex.Dimension
import TernarySextic.Complex.Eigen

/-!
# The degree-six part of an apolar eigenscheme

A triple of quartic minors has eighteen quadratic multiples before
relations. For thirteen independent nodes it is enough to check that
these multiples span a space of dimension at least fifteen.
-/

noncomputable section
namespace TernarySextic.Cpx

abbrev EigenMultipliers := QuadCoords × QuadCoords × QuadCoords

/-- Multiplication of the minors by three arbitrary quadratics. -/
def eigenMultiples (P : QuarticColumns) :
    EigenMultipliers →ₗ[ℂ] Module.Dual ℂ Sextics where
  toFun w :=
    multiples 0 (eigenMinor P ![0,1,0] ![0,0,1]) (0,w.1) +
    multiples 0 (eigenMinor P ![0,0,1] ![1,0,0]) (0,w.2.1) +
    multiples 0 (eigenMinor P ![1,0,0] ![0,1,0]) (0,w.2.2)
  map_add' := by
    intro u v
    have h (A : Module.Dual ℂ QuarticColumns) (a b : QuadCoords) :
        multiples 0 A (0,a + b) = multiples 0 A (0,a) + multiples 0 A (0,b) := by
      rw [← map_add]
      simp
    simp only [Prod.fst_add, Prod.snd_add, h]
    abel
  map_smul' := by
    intro c u
    have h (A : Module.Dual ℂ QuarticColumns) (a : QuadCoords) :
        multiples 0 A (0,c • a) = c • multiples 0 A (0,a) := by
      rw [← map_smul]
      simp
    simp [h, smul_add]

theorem eigenMultiples_eval (P : QuarticColumns) (w : EigenMultipliers) (a b d : ℂ) :
    eigenMultiples P w (power a b d) =
      quadEval w.1 a b d * eigenMinor P ![0,1,0] ![0,0,1] (fourthPower ![a,b,d]) +
      quadEval w.2.1 a b d * eigenMinor P ![0,0,1] ![1,0,0] (fourthPower ![a,b,d]) +
      quadEval w.2.2 a b d * eigenMinor P ![1,0,0] ![0,1,0] (fourthPower ![a,b,d]) := by
  simp [eigenMultiples, multiples_eval]

def eigenSamples (x y z : Fin 13 → ℂ) :
    Module.Dual ℂ Sextics →ₗ[ℂ] (Fin 13 → ℂ) where
  toFun ψ i := ψ (power (x i) (y i) (z i))
  map_add' := by
    intros
    rfl
  map_smul' := by
    intros
    rfl

/-- The two rows of the matrix of minors are proportional at a node. -/
def Eigenpoint (P : QuarticColumns) (p : Directions) : Prop :=
  ∃ c : ℂ, ∀ a, cubicEval (p 0) (p 1) (p 2) (P a) = c * evDir p a

theorem Eigenpoint.minor_zero {P : QuarticColumns} {p : Directions}
    (hp : Eigenpoint P p) (a b : Directions) :
    eigenMinor P a b (fourthPower p) = 0 := by
  obtain ⟨c,hc⟩ := hp
  rw [eigenMinor_eval, hc, hc]
  ring

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem eigenGenerated_of_ranks {x y z : Fin 13 → ℂ} {P : QuarticColumns}
    (hp : ∀ i, Eigenpoint P ![x i,y i,z i])
    (ha : 15 ≤ Module.finrank ℂ (LinearMap.range (eigenMultiples P)))
    (hb : Function.Surjective (eigenSamples x y z)) :
    EigenGenerated x y z P := by
  have hin : LinearMap.range (eigenMultiples P) ≤ LinearMap.ker (eigenSamples x y z) := by
    rintro _ ⟨w,rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    change eigenMultiples P w (power (x i) (y i) (z i)) = 0
    simp only [eigenMultiples_eval, (hp i).minor_zero, mul_zero, add_zero]
  have he := range_eq_ker_of_ranks dimension_sextics (eigenMultiples P) (eigenSamples x y z)
    ha hb hin
  intro ψ hψ
  have hk : ψ.comp Sextics.subtype ∈ LinearMap.ker (eigenSamples x y z) := by
    apply LinearMap.mem_ker.mpr
    funext i
    exact hψ i
  rw [← he] at hk
  obtain ⟨w,hw⟩ := hk
  refine ⟨w.1,w.2.1,w.2.2,?_⟩
  intro a b d
  rw [← eigenMultiples_eval P w, hw]
  rfl

theorem length_of_thirteen_eigenpoints {F : Poly} (hf : F.IsHomogeneous 6)
    {P : QuarticColumns} (hP : P ∈ gradientLifts F)
    {x y z : Fin 13 → ℂ} (hp : ∀ i, Eigenpoint P ![x i,y i,z i])
    (ha : 15 ≤ Module.finrank ℂ (LinearMap.range (eigenMultiples P)))
    (hb : Function.Surjective (eigenSamples x y z)) :
    Length F 13 :=
  length_of_apolar_eigenscheme hf hP (eigenGenerated_of_ranks hp ha hb)

end TernarySextic.Cpx
