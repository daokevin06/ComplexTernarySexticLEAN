import TernarySextic.Complex.EigenRank
import TernarySextic.Complex.Pencil

/-!
# Interpolation from the cubic Hilbert function

In a single affine chart, the dimension of polynomial evaluations
increases strictly until all functions can be interpolated.
-/

noncomputable section
namespace TernarySextic.Cpx.Interpolation
open MvPolynomial CubicReduction

variable {n : ℕ} (p : Fin n → Directions)

def values (d : ℕ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {f | ∃ G : Poly, G.IsHomogeneous d ∧ ∀ i, eval (p i) G = f i}
  zero_mem' := ⟨0, isHomogeneous_zero _ _ _, by simp⟩
  add_mem' := by
    rintro f g ⟨P,hP,hf⟩ ⟨Q,hQ,hg⟩
    exact ⟨P + Q,hP.add hQ, fun i => by simp [hf,hg]⟩
  smul_mem' := by
    rintro c f ⟨P,hP,hf⟩
    exact ⟨C c * P,hP.C_mul _, fun i => by simp [hf]⟩

private theorem mul_linear {d : ℕ} {f : Fin n → ℂ} (hf : f ∈ values p d)
    (L : Directions) : (fun i => evDir (p i) L * f i) ∈ values p (d+1) := by
  obtain ⟨P,hP,hf⟩ := hf
  have hL : (lin (L 0) (L 1) (L 2)).IsHomogeneous 1 :=
    ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add
      (isHomogeneous_C_mul_X _ _)
  exact ⟨_,hP.mul hL, fun i => by simp [lin,evDir,hf,mul_comm]⟩

variable {p} {A : Directions}

private theorem unit {d : ℕ} (ha : ∀ i, evDir (p i) A = 1) :
    (1 : Fin n → ℂ) ∈ values p d := by
  induction d with
  | zero => exact ⟨C 1,isHomogeneous_C _ _,by simp⟩
  | succ d ih => simpa [ha] using mul_linear p ih A

private theorem full {d : ℕ} (ha : ∀ i, evDir (p i) A = 1) (hp : Function.Injective p)
    (he : values p d = values p (d+1)) : values p d = ⊤ := by
  classical
  have sep (i : Fin n) (s : Finset (Fin n)) (hi : i ∉ s) :
      ∃ f ∈ values p d, f i ≠ 0 ∧ ∀ j ∈ s, f j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,unit ha,one_ne_zero,by simp⟩
    | @insert j s _ ih =>
      rw [Finset.mem_insert,not_or] at hi
      obtain ⟨f,hf,hfi,hfs⟩ := ih hi.2
      obtain ⟨k,hk⟩ : ∃ k, p i k ≠ p j k := by
        by_contra! h
        exact hi.1 (hp (funext h))
      let L : Directions := Pi.single k 1 - p j k • A
      have hL (t : Fin n) : evDir (p t) L = p t k - p j k := by
        rw [show L = Pi.single k 1 - p j k • A from rfl, map_sub, map_smul,
          evDir_single, ha, smul_eq_mul, mul_one]
      refine ⟨_,he.symm ▸ mul_linear p hf L,?_,?_⟩
      · rw [hL]
        exact mul_ne_zero (sub_ne_zero.mpr hk) hfi
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | h
        · simp [hL]
        · simp [hfs t h]
  apply top_unique
  intro g _
  choose f hf hn hz using fun i => sep i (Finset.univ.erase i) (Finset.notMem_erase _ _)
  have hg : g = ∑ i, (g i / f i i) • f i := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · exact (div_mul_cancel₀ _ (hn i)).symm
    · intro j _ hj
      simp [hz j i (Finset.mem_erase.mpr ⟨Ne.symm hj,Finset.mem_univ _⟩)]
    · simp
  rw [hg]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)

/-- Growth stops only at the number of points. -/
theorem growth (ha : ∀ i, evDir (p i) A = 1) (hp : Function.Injective p) (d : ℕ) :
    min n (Module.finrank ℂ (values p d) + 1) ≤ Module.finrank ℂ (values p (d+1)) := by
  have le : values p d ≤ values p (d+1) := by
    intro f hf
    simpa [ha] using mul_linear p hf A
  rcases le.eq_or_lt with he | hlt
  · rw [← he, full ha hp he, finrank_top]
    simp
  exact (min_le_right _ _).trans (Submodule.finrank_lt_finrank_of_lt hlt)

private def cubics (p : Fin n → Directions) : CubicCoords →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.pi (fun i => cubicEval (p i 0) (p i 1) (p i 2))

theorem interpolate {p : Fin 13 → Directions} (ha : ∀ i, evDir (p i) A = 1)
    (hp : Function.Injective p)
    (hc : ∀ q, (∀ i, value q (p i) = 0) → q = 0) :
    Function.Surjective (eigenSamples (fun i => p i 0) (fun i => p i 1) (fun i => p i 2)) := by
  have hi : Function.Injective (cubics p) := by
    intro a b h
    apply sub_eq_zero.mp
    exact hc _ fun i => by rw [value, map_sub, sub_eq_zero]; exact congrFun h i
  have hs : LinearMap.range (cubics p) ≤ values p 3 := by
    rintro _ ⟨q,rfl⟩
    refine ⟨cubicTest q, ?_,fun i => eval_cubicTest _ _⟩
    apply IsHomogeneous.sum
    intro i _
    rw [mul_comm]
    exact (((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X _ _)).C_mul _
  have h := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hi,
    show Module.finrank ℂ CubicCoords = 10 by simp [CubicCoords]] at h
  have h₃ := growth ha hp 3
  have h₄ := growth ha hp 4
  have h₅ := growth ha hp 5
  change min 13 (Module.finrank ℂ (values p 3) + 1) ≤ Module.finrank ℂ (values p 4) at h₃
  change min 13 (Module.finrank ℂ (values p 4) + 1) ≤ Module.finrank ℂ (values p 5) at h₄
  change min 13 (Module.finrank ℂ (values p 5) + 1) ≤ Module.finrank ℂ (values p 6) at h₅
  have ht : values p 6 = ⊤ := by
    by_contra he
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr he)
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at lt
    omega
  intro v
  have hv : v ∈ values p 6 := by rw [ht]; exact Submodule.mem_top
  obtain ⟨G,hG,e⟩ := hv
  obtain ⟨φ,hφ⟩ := test_of_sextic hG
  refine ⟨φ,?_⟩
  funext i
  change φ (power (p i 0) (p i 1) (p i 2)) = v i
  rw [hφ,show ![p i 0,p i 1,p i 2] = p i by funext j; fin_cases j <;> rfl,e]

end TernarySextic.Cpx.Interpolation
