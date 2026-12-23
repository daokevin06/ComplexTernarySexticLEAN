import TernarySextic.Complex.PlaneChart

/-!
# The homogeneous count for eigensections

In degree n + 7 the three quartic generators have independent families
of relations in degrees one and three. Their coefficients range over
degrees n + 2 and n, respectively.
-/

noncomputable section
namespace TernarySextic.Cpx.EigenCount
open MvPolynomial PlaneCount

set_option maxHeartbeats 1200000

def minors (P : Fin 3 → Poly) : Fin 3 → Poly :=
  ![X 1 * P 2 - X 2 * P 1, X 2 * P 0 - X 0 * P 2, X 0 * P 1 - X 1 * P 0]

theorem minors_hom {P : Fin 3 → Poly} (hp : ∀ i, (P i).IsHomogeneous 3)
    (j : Fin 3) : (minors P j).IsHomogeneous 4 := by
  have h (a b : Fin 3) : (X a * P b - X b * P a).IsHomogeneous 4 :=
    ((isHomogeneous_X _ a).mul (hp b)).sub ((isHomogeneous_X _ b).mul (hp a))
  fin_cases j
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

private abbrev W (n : ℕ) (ι : Type) := (Fin 3 → H (n+3)) × (ι → ℂ)

private def sums (n : ℕ) {ι : Type} [Fintype ι] (P : Fin 3 → Poly) (E : ι → Poly) :
    W n ι →ₗ[ℂ] Poly where
  toFun w := (∑ j, minors P j * (w.1 j).val) + ∑ i, w.2 i • E i
  map_add' := by
    intro a b
    change (∑ j, minors P j * ((a.1 j).val + (b.1 j).val)) +
      ∑ i, (a.2 i + b.2 i) • E i = _
    simp [mul_add,add_smul,Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro c a
    change (∑ j, minors P j * (c • (a.1 j).val)) +
      ∑ i, (c * a.2 i) • E i = _
    simp [smul_add,Finset.smul_sum,smul_smul]

private def relations (n : ℕ) (ι : Type) {P : Fin 3 → Poly}
    (hp : ∀ i, (P i).IsHomogeneous 3) : H (n+2) × H n →ₗ[ℂ] W n ι where
  toFun w :=
    (fun i => ⟨w.1.val * X i + w.2.val * P i,
      ((show w.1.val.IsHomogeneous (n+2) from w.1.property).mul (isHomogeneous_X _ i)).add
        ((show w.2.val.IsHomogeneous n from w.2.property).mul (hp i))⟩,0)
  map_add' := by
    intro a b
    apply Prod.ext
    · funext i
      apply Subtype.ext
      change (a.1.val+b.1.val)*X i + (a.2.val+b.2.val)*P i =
        (a.1.val*X i+a.2.val*P i)+(b.1.val*X i+b.2.val*P i)
      ring
    · exact (zero_add _).symm
  map_smul' := by
    intro c a
    apply Prod.ext
    · funext i
      apply Subtype.ext
      change c • a.1.val * X i + c • a.2.val * P i = c • (a.1.val*X i+a.2.val*P i)
      rw [smul_mul_assoc,smul_mul_assoc,smul_add]
    · change (0 : ι → ℂ) = c • (0 : ι → ℂ)
      simp

private theorem relations_injective (n : ℕ) (ι : Type) {P : Fin 3 → Poly}
    (hp : ∀ i, (P i).IsHomogeneous 3)
    (hn : ∃ i j, X i * P j - X j * P i ≠ 0) :
    Function.Injective (relations n ι hp) := by
  obtain ⟨i,j,hm⟩ := hn
  intro a b hab
  have e (k : Fin 3) : a.1.val*X k + a.2.val*P k = b.1.val*X k + b.2.val*P k :=
    congrArg (fun w : W n ι => (w.1 k).val) hab
  apply Prod.ext
  · apply Subtype.ext
    apply mul_right_cancel₀ hm
    linear_combination P j * e i - P i * e j
  · apply Subtype.ext
    apply mul_right_cancel₀ hm
    linear_combination X i * e j - X j * e i

private theorem lower {ι : Type} [Fintype ι] {P : Fin 3 → Poly}
    (hp : ∀ i, (P i).IsHomogeneous 3)
    (hn : ∃ i j, X i * P j - X j * P i ≠ 0)
    (n : ℕ) (E : ι → Poly)
    (h : H (n+7) ≤ LinearMap.range (sums n P E)) : 13 ≤ Fintype.card ι := by
  have hs : LinearMap.range (relations n ι hp) ≤ LinearMap.ker (sums n P E) := by
    rintro _ ⟨w,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (∑ j, minors P j * (w.1.val * X j + w.2.val * P j)) +
      (∑ i, (0 : ℂ) • E i) = 0
    rw [Fin.sum_univ_three]
    have third (a b c : Poly) : ![a,b,c] 2 = c := rfl
    simp [minors,third]
    ring
  have hl := Submodule.finrank_mono h
  have hu := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj (relations_injective n ι hp hn),Module.finrank_prod] at hu
  have hd := (sums n P E).finrank_range_add_finrank_ker
  unfold W at hd
  rw [Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_pi] at hd
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hd
  nlinarith [PlaneCount.count n,PlaneCount.count (n+2),PlaneCount.count (n+3),PlaneCount.count (n+7)]

theorem count_by_separators {ι : Type} [Fintype ι] {P : Fin 3 → Poly}
    (hp : ∀ i, (P i).IsHomogeneous 3)
    (hn : ∃ i j, X i * P j - X j * P i ≠ 0)
    {A : Poly} (ha : A.IsHomogeneous 1) {B : ι → Poly}
    (hb : ∀ i, (B i).IsHomogeneous 6)
    (h0 : ∀ x : Fin 3 → ℂ, (∀ i, eval x (minors P i) = 0) → (∀ i, eval x (B i) = 0) → x = 0)
    (hX : ∀ i j, Expansion (Set.range (minors P)) A B (X j * B i)) :
    13 ≤ Fintype.card ι := by
  classical
  obtain ⟨n,h⟩ := Expansion.high hX (fun x hx => h0 x fun i => hx _ (Set.mem_range_self i))
  let E := fun i => A^(n+1) * B i
  let S := LinearMap.range (sums n P E)
  have project {f : Poly} (hf : Expansion (Set.range (minors P)) A B f) :
      homogeneousComponent (n+7) f ∈ S := by
    induction hf with
    | zero =>
      rw [map_zero]
      exact S.zero_mem
    | @equation q hq r =>
      obtain ⟨j,rfl⟩ := hq
      let u : H (n+3) := ⟨_,homogeneousComponent_mem (n+3) r⟩
      refine ⟨(Pi.single j u,0),?_⟩
      change (∑ k, minors P k * ((Pi.single j u : Fin 3 → H (n+3)) k).val) +
        (∑ i, (0 : ℂ) • E i) = _
      rw [Finset.sum_eq_single j]
      · rw [show n+7 = 4+(n+3) by omega,project_product (minors_hom hp j)]
        simp [u]
      · intro k _ hk
        simp [hk]
      · simp
    | node i m =>
      have ht := (ha.pow m).mul (hb i)
      rw [one_mul] at ht
      rw [homogeneousComponent_of_mem (n := m+6) ht]
      by_cases hm : m = n+1
      · subst m
        rw [if_pos (by omega : n+7 = n+1+6)]
        refine ⟨(0,Pi.single i 1),?_⟩
        simp [sums,E,Pi.single_apply,ite_smul]
      · rw [if_neg (by omega : n+7 ≠ m+6)]
        exact S.zero_mem
    | add _ _ ih ih' =>
      rw [map_add]
      exact S.add_mem ih ih'
    | scale c _ ih =>
      rw [map_smul]
      exact S.smul_mem c ih
  apply lower hp hn n E
  intro f hf
  have hf' : f.IsHomogeneous (n+7) := hf
  have he := project (h f hf')
  rwa [homogeneousComponent_of_mem (n := n+7) hf',if_pos rfl] at he

end TernarySextic.Cpx.EigenCount
