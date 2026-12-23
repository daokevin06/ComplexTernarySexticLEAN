import TernarySextic.Complex.Basic

/-!
# Theorem 1. Twelve powers are impossible

Adapt the triangular moment method from TernaryQuintic.Lower.
Restrict the normalized moments to the terms with nonzero x coefficient.
The (1,4) moment supplies ten independent pivots. One of three moments
of degree six must survive this restriction, since two terms on x = 0
cannot give the required second moment with both lower moments zero.
Each possible survivor provides another three pivots.
-/

namespace TernarySextic.Cpx

namespace Lower

noncomputable section

private def mom (s : Finset (Fin 12)) (w u v : Fin 12 → ℂ) (p : ℕ × ℕ) : ℂ :=
  ∑ k ∈ s, w k * u k ^ p.1 * v k ^ p.2

/-- Factor the triangular moment matrix through the coordinates in the support. -/
private theorem pivot_count (s : Finset (Fin 12)) (w u v : Fin 12 → ℂ)
    {n : ℕ} (a b : Fin n → ℕ × ℕ) (p : ℕ × ℕ)
    (hd : ∀ i, a i + b i = (1, 4) ∨ a i + b i = p)
    (hz : ∀ i j, i < j →
      (a i + b j).1 + (a i + b j).2 ≤ 5 ∧ a i + b j ≠ (1, 4))
    (h₀ : ∀ q : ℕ × ℕ, q.1 + q.2 ≤ 5 → q ≠ (1, 4) → mom s w u v q = 0)
    (h₁ : mom s w u v (1, 4) ≠ 0)
    (hp : mom s w u v p ≠ 0) : n ≤ s.card := by
  let A : Matrix (Fin n) ↥s ℂ :=
    Matrix.of fun i k ↦ w k * u k ^ (a i).1 * v k ^ (a i).2
  let B : Matrix ↥s (Fin n) ℂ :=
    Matrix.of fun k j ↦ u k ^ (b j).1 * v k ^ (b j).2
  have entry (i j : Fin n) : (A * B) i j = mom s w u v (a i + b j) := by
    rw [Matrix.mul_apply, mom, ← Finset.sum_coe_sort (s := s)]
    apply Finset.sum_congr rfl
    intro k _
    change (w k * u k ^ (a i).1 * v k ^ (a i).2) * (u k ^ (b j).1 * v k ^ (b j).2) =
      w k * u k ^ ((a i).1 + (b j).1) * v k ^ ((a i).2 + (b j).2)
    simp only [pow_add]
    ring
  have ht : (A * B).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    rw [entry]
    exact h₀ _ (hz i j hlt).1 (hz i j hlt).2
  have hdet : (A * B).det ≠ 0 := by
    rw [Matrix.det_of_lowerTriangular _ ht]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [entry]
    rcases hd i with e | e
    · rw [e]
      exact h₁
    · rw [e]
      exact hp
  have hu : IsUnit (A * B) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hr := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rwa [Matrix.rank_of_isUnit _ hu, Fintype.card_fin, Fintype.card_coe] at hr

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem ten (s : Finset (Fin 12)) (w u v : Fin 12 → ℂ)
    (h₀ : ∀ q : ℕ × ℕ, q.1 + q.2 ≤ 5 → q ≠ (1, 4) → mom s w u v q = 0)
    (h₁ : mom s w u v (1, 4) ≠ 0) : 10 ≤ s.card := by
  exact pivot_count s w u v (n := 10)
      ![(0,0), (1,0), (0,1), (1,1), (0,2), (1,2), (0,3), (1,3), (0,4), (1,4)]
      ![(1,4), (0,4), (1,3), (0,3), (1,2), (0,2), (1,1), (0,1), (1,0), (0,0)]
      (1,4) (by decide) (by decide) h₀ h₁ h₁

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem thirteen6 (s : Finset (Fin 12)) (w u v : Fin 12 → ℂ)
    (h₀ : ∀ q : ℕ × ℕ, q.1 + q.2 ≤ 5 → q ≠ (1, 4) → mom s w u v q = 0)
    (h₁ : mom s w u v (1, 4) ≠ 0)
    (hp : mom s w u v (6, 0) ≠ 0) : 13 ≤ s.card := by
  exact pivot_count s w u v (n := 13)
      ![(0,0), (1,0), (0,1), (2,0), (1,1), (0,2), (3,0), (1,2), (0,3), (4,0), (1,3), (0,4), (1,4)]
      ![(1,4), (0,4), (1,3), (4,0), (0,3), (1,2), (3,0), (0,2), (1,1), (2,0), (0,1), (1,0), (0,0)]
      (6, 0) (by decide) (by decide) h₀ h₁ hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem thirteen5 (s : Finset (Fin 12)) (w u v : Fin 12 → ℂ)
    (h₀ : ∀ q : ℕ × ℕ, q.1 + q.2 ≤ 5 → q ≠ (1, 4) → mom s w u v q = 0)
    (h₁ : mom s w u v (1, 4) ≠ 0)
    (hp : mom s w u v (5, 1) ≠ 0) : 13 ≤ s.card := by
  exact pivot_count s w u v (n := 13)
      ![(0,0), (1,0), (0,1), (2,0), (1,1), (0,2), (2,1), (1,2), (0,3), (3,1), (1,3), (0,4), (1,4)]
      ![(1,4), (0,4), (1,3), (3,1), (0,3), (1,2), (3,0), (0,2), (1,1), (2,0), (0,1), (1,0), (0,0)]
      (5, 1) (by decide) (by decide) h₀ h₁ hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem thirteen4 (s : Finset (Fin 12)) (w u v : Fin 12 → ℂ)
    (h₀ : ∀ q : ℕ × ℕ, q.1 + q.2 ≤ 5 → q ≠ (1, 4) → mom s w u v q = 0)
    (h₁ : mom s w u v (1, 4) ≠ 0)
    (hp : mom s w u v (4, 2) ≠ 0) : 13 ≤ s.card := by
  exact pivot_count s w u v (n := 13)
      ![(0,0), (1,0), (0,1), (2,0), (1,1), (0,2), (2,1), (1,2), (0,3), (2,2), (1,3), (0,4), (1,4)]
      ![(1,4), (0,4), (1,3), (2,2), (0,3), (1,2), (2,1), (0,2), (1,1), (2,0), (0,1), (1,0), (0,0)]
      (4, 2) (by decide) (by decide) h₀ h₁ hp


/-- Two points cannot carry a nonzero second moment with both preceding
moments zero, including when a point has zero y coordinate. -/
private theorem binary_two (s : Finset (Fin 12)) (c y z : Fin 12 → ℂ)
    (hc : s.card ≤ 2)
    (h0 : (∑ i ∈ s, c i * y i ^ 6) = 0)
    (h1 : (∑ i ∈ s, c i * y i ^ 5 * z i) = 0) :
    (∑ i ∈ s, c i * y i ^ 4 * z i ^ 2) = 0 := by
  by_cases he : ∃ k ∈ s, y k ≠ 0
  · obtain ⟨k,hk,hy⟩ := he
    let d := fun i => c i * y i ^ 5 * z i * y k - c i * y i ^ 6 * z k
    have hs : (∑ i ∈ s, d i) = 0 := by
      dsimp [d]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h0, h1]
      ring
    have hdk : d k = 0 := by
      dsimp [d]
      ring
    have her : (∑ i ∈ s.erase k, d i) = 0 := by
      rw [← Finset.add_sum_erase s d hk, hdk, zero_add] at hs
      exact hs
    have hcard : (s.erase k).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hk]
      omega
    apply (mul_right_cancel₀ hy)
    rw [zero_mul, Finset.sum_mul]
    calc
      _ = ∑ i ∈ s, c i * y i ^ 5 * z i * z k := by
        apply Finset.sum_congr rfl
        intro i hi
        have hd : d i = 0 := by
          by_cases e : i = k
          · rw [e, hdk]
          · exact Finset.eq_of_card_le_one_of_sum_eq hcard her i
              (Finset.mem_erase.mpr ⟨e,hi⟩)
        by_cases yi : y i = 0
        · simp [yi]
        · apply (mul_right_cancel₀ yi)
          dsimp [d] at hd
          linear_combination z i * hd
      _ = 0 := by rw [← Finset.sum_mul, h1, zero_mul]
  · push_neg at he
    exact Finset.sum_eq_zero (fun i hi => by simp [he i hi])

end
end Lower

open Lower

/-- The normalized coefficients of xyz⁴ + y⁴z² cannot come from twelve summands. -/
theorem moments_impossible (c x y z : Fin 12 → ℂ)
    (h : ∀ i j : ℕ, i + j ≤ 6 →
      (∑ k, c k * x k ^ (6 - (i + j)) * y k ^ i * z k ^ j) =
        (if i = 1 ∧ j = 4 then (1 : ℂ) / 30 else
          if i = 4 ∧ j = 2 then (1 : ℂ) / 15 else 0)) : False := by
  classical
  let s := Finset.univ.filter fun k ↦ x k ≠ 0
  let w := fun k ↦ c k * x k ^ 6
  let u := fun k ↦ y k / x k
  let v := fun k ↦ z k / x k
  have restricted (i j : ℕ) (hij : i + j ≤ 6) :
      mom s w u v (i, j) =
        ∑ k ∈ s, c k * x k ^ (6 - (i + j)) * y k ^ i * z k ^ j := by
    unfold mom
    apply Finset.sum_congr rfl
    intro k hk
    have hx := (Finset.mem_filter.mp hk).2
    have ex : x k ^ 6 = x k ^ (6 - (i + j)) * x k ^ i * x k ^ j := by
      rw [mul_assoc, ← pow_add, ← pow_add, Nat.sub_add_cancel hij]
    dsimp [w, u, v]
    rw [ex, div_pow, div_pow]
    field_simp
  have small (i j : ℕ) (hij : i + j ≤ 5) :
      mom s w u v (i, j) = (if i = 1 ∧ j = 4 then (1 : ℂ) / 30 else 0) := by
    have h5 : i + j ≤ 6 := by omega
    have hn : ¬(i = 4 ∧ j = 2) := by omega
    rw [restricted _ _ h5, Finset.sum_subset (Finset.subset_univ s)
      (f := fun k ↦ c k * x k ^ (6 - (i + j)) * y k ^ i * z k ^ j)]
    · simpa only [if_neg hn] using h i j h5
    · intro k _ hk
      have hx : x k = 0 := by simpa [s] using hk
      have he : 6 - (i + j) ≠ 0 := by omega
      simp [hx, zero_pow he]
  have h₀ : ∀ q : ℕ × ℕ, q.1 + q.2 ≤ 5 → q ≠ (1, 4) → mom s w u v q = 0 := by
    rintro ⟨i, j⟩ hij hne
    rw [small i j hij, if_neg]
    exact fun e ↦ hne (Prod.ext e.1 e.2)
  have h₁ : mom s w u v (1, 4) ≠ 0 := by
    rw [small 1 4 (by decide)]
    norm_num
  have hc : s.card + (sᶜ).card = 12 := by
    simp
  have h10 := ten s w u v h₀ h₁
  have hcard : (sᶜ).card ≤ 2 := by omega
  have h6 : mom s w u v (6,0) = 0 := by
    by_contra hn
    have := thirteen6 s w u v h₀ h₁ hn
    omega
  have h5 : mom s w u v (5,1) = 0 := by
    by_contra hn
    have := thirteen5 s w u v h₀ h₁ hn
    omega
  have h4 : mom s w u v (4,2) = 0 := by
    by_contra hn
    have := thirteen4 s w u v h₀ h₁ hn
    omega
  rw [restricted 6 0 (by decide)] at h6
  rw [restricted 5 1 (by decide)] at h5
  rw [restricted 4 2 (by decide)] at h4
  have p := h 6 0 (by decide)
  have q := h 5 1 (by decide)
  have r := h 4 2 (by decide)
  rw [← Finset.sum_add_sum_compl s, h6, zero_add] at p
  rw [← Finset.sum_add_sum_compl s, h5, zero_add] at q
  rw [← Finset.sum_add_sum_compl s, h4, zero_add] at r
  norm_num at p q r
  have hz := binary_two sᶜ c y z hcard p q
  rw [hz] at r
  norm_num at r

end TernarySextic.Cpx
