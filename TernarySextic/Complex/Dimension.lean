import TernarySextic.Complex.Intersection
import TernarySextic.Complex.PlaneCount

/-!
# Counting the equations of the section

Degree-six generation follows from two ordinary rank tests. The cubic
and quartic multiples give sixteen independent tests. The twelve
projective evaluations give twelve independent constraints.
-/

noncomputable section
namespace TernarySextic.Cpx
open MvPolynomial

abbrev Sextics := PlaneCount.H 6

theorem dimension_sextics : Module.finrank ℂ Sextics = 28 := by
  have h := PlaneCount.count 6
  unfold Sextics
  omega

def power (x y z : ℂ) : Sextics :=
  ⟨lin x y z ^ 6, by
    have hl : (lin x y z).IsHomogeneous 1 :=
      ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add
        (isHomogeneous_C_mul_X _ _)
    exact hl.pow 6⟩

abbrev Multipliers := Module.Dual ℂ CubicCoords × QuadCoords

/-- Dual multiplication map from a cubic and a quadratic to a sextic test. -/
def multiples (q : CubicCoords) (P : Module.Dual ℂ QuarticColumns) :
    Multipliers →ₗ[ℂ] Module.Dual ℂ Sextics where
  toFun w :=
    { toFun := fun F => w.1 (middle F.val q) + P (quarticContraction F.val w.2)
      map_add' := by
        intro F G
        have h : quarticContraction (F.val + G.val) w.2 =
            quarticContraction F.val w.2 + quarticContraction G.val w.2 := by
          apply LinearMap.ext
          intro a
          exact middle_add _ _ (timesQuad w.2 a)
        simp only [Submodule.coe_add, middle_add, h, map_add]
        abel
      map_smul' := by
        intro c F
        have h : quarticContraction (c • F.val) w.2 = c • quarticContraction F.val w.2 := by
          apply LinearMap.ext
          intro a
          exact middle_smul _ _ (timesQuad w.2 a)
        simp [middle_smul, h, mul_add] }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro F
    simp
    abel
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro F
    simp [mul_add]

theorem multiples_eval (q : CubicCoords) (P : Module.Dual ℂ QuarticColumns)
    (w : Multipliers) (a b d : ℂ) :
    multiples q P w (power a b d) =
      cubicEval a b d q * w.1 (cubicValues a b d) +
      quadEval w.2 a b d * P (fourthPower ![a,b,d]) := by
  have h : (power a b d).val =
      ∑ _i : Fin 1, C (1 : ℂ) * lin a b d ^ 6 := by simp [power]
  change w.1 (middle (power a b d).val q) + P (quarticContraction (power a b d).val w.2) = _
  rw [middle_expansion (c := fun _ : Fin 1 => 1) (x := fun _ => a) (y := fun _ => b)
    (z := fun _ => d) h, quartic_expansion (c := fun _ : Fin 1 => 1)
    (x := fun _ => a) (y := fun _ => b) (z := fun _ => d) h]
  simp

def sampleTests (x y z : Fin 12 → ℂ) : Module.Dual ℂ Sextics →ₗ[ℂ] (Fin 12 → ℂ) where
  toFun ψ i := ψ (power (x i) (y i) (z i))
  map_add' := by
    intros
    rfl
  map_smul' := by
    intros
    rfl


/-- Exactness follows from complementary ranks. A cubic and a quartic
supply 16 equations at 12 nodes. Three minors supply 15 at 13 nodes. -/
theorem range_eq_ker_of_ranks {n : ℕ} {V U : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup U] [Module ℂ U]
    (hdim : Module.finrank ℂ V = 28)
    (A : U →ₗ[ℂ] Module.Dual ℂ V)
    (B : Module.Dual ℂ V →ₗ[ℂ] (Fin n → ℂ))
    (ha : 28 - n ≤ Module.finrank ℂ (LinearMap.range A))
    (hb : Function.Surjective B)
    (hin : LinearMap.range A ≤ LinearMap.ker B) :
    LinearMap.range A = LinearMap.ker B := by
  by_contra hn
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hin hn)
  have h := B.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hb] at h
  simp at h
  omega

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem generated_of_ranks {x y z : Fin 12 → ℂ} {q : CubicCoords}
    {P : Module.Dual ℂ QuarticColumns}
    (hc : ∀ i, cubicEval (x i) (y i) (z i) q = 0)
    (hp : ∀ i, P (fourthPower ![x i,y i,z i]) = 0)
    (hi : Function.Injective (multiples q P))
    (hs : Function.Surjective (sampleTests x y z)) :
    GeneratedInSix x y z q P := by
  have hin : LinearMap.range (multiples q P) ≤ LinearMap.ker (sampleTests x y z) := by
    rintro _ ⟨w,rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    change multiples q P w (power (x i) (y i) (z i)) = 0
    rw [multiples_eval, hc, hp, zero_mul, mul_zero, add_zero]
  have hm : 16 ≤ Module.finrank ℂ (LinearMap.range (multiples q P)) := by
    rw [LinearMap.finrank_range_of_inj hi]
    simp [Multipliers, CubicCoords, QuadCoords, Module.finrank_prod]
  have he := range_eq_ker_of_ranks dimension_sextics (multiples q P) (sampleTests x y z)
    hm hs hin
  intro ψ hψ
  have hk : ψ.comp Sextics.subtype ∈ LinearMap.ker (sampleTests x y z) := by
    apply LinearMap.mem_ker.mpr
    funext i
    exact hψ i
  rw [← he] at hk
  obtain ⟨w,hw⟩ := hk
  refine ⟨w.1,w.2,?_⟩
  intro a b d
  rw [← multiples_eval q P w, hw]
  rfl

theorem length_of_twelve_points {F : Poly} (hf : F.IsHomogeneous 6)
    {x y z : Fin 12 → ℂ} {q : CubicCoords} (hq : middle F q = 0)
    {P : Module.Dual ℂ QuarticColumns} (hP : ∀ u, P (quarticContraction F u) = 0)
    (hc : ∀ i, cubicEval (x i) (y i) (z i) q = 0)
    (hp : ∀ i, P (fourthPower ![x i,y i,z i]) = 0)
    (hi : Function.Injective (multiples q P))
    (hs : Function.Surjective (sampleTests x y z)) : Length F 12 :=
  length_of_apolar_intersection hf hq hP (generated_of_ranks hc hp hi hs)

/-- Evaluation at an ordinary point of the variable space, restricted to sextics. -/
def pointTest (a b d : ℂ) : Module.Dual ℂ Sextics where
  toFun F := eval ![a,b,d] F.val
  map_add' := by
    intro F G
    simp
  map_smul' := by
    intro c F
    simp [smul_eq_C_mul]

/-- Powers span on the test side too. An interpolating sextic provides
an ordinary linear test on the sixth powers at the same points. -/
theorem test_of_sextic {G : Poly} (hg : G.IsHomogeneous 6) :
    ∃ φ : Module.Dual ℂ Sextics, ∀ a b d : ℂ,
      φ (power a b d) = eval ![a,b,d] G := by
  obtain ⟨n,c,x,y,z,h⟩ := exists_length hg
  refine ⟨∑ i, c i • pointTest (x i) (y i) (z i), ?_⟩
  intro a b d
  rw [LinearMap.sum_apply, h, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have third (u v w : ℂ) : ![u,v,w] 2 = w := rfl
  simp [pointTest, power, lin, third, mul_comm]

/-- To check the twelve conditions, one may give one separator for each
point, for example a product of six lines covering the other points. -/
theorem sampleTests_of_separators {x y z : Fin 12 → ℂ}
    (h : ∀ i : Fin 12, ∃ G : Poly, G.IsHomogeneous 6 ∧
      eval ![x i,y i,z i] G ≠ 0 ∧ ∀ j, j ≠ i → eval ![x j,y j,z j] G = 0) :
    Function.Surjective (sampleTests x y z) := by
  choose G hg hn hz using h
  choose φ hφ using fun i => test_of_sextic (hg i)
  intro f
  refine ⟨∑ i, (f i / eval ![x i,y i,z i] (G i)) • φ i, ?_⟩
  funext j
  change (∑ i, (f i / eval ![x i,y i,z i] (G i)) • φ i) (power (x j) (y j) (z j)) = f j
  rw [LinearMap.sum_apply, Finset.sum_eq_single j]
  · rw [LinearMap.smul_apply, hφ, smul_eq_mul, div_mul_cancel₀ _ (hn j)]
  · intro i _ hi
    rw [LinearMap.smul_apply, hφ, hz i j (Ne.symm hi), smul_zero]
  · simp

end TernarySextic.Cpx
