import Mathlib

/-!
The Waring length convention of the earlier projects in degree six
and three variables. All equalities are polynomial identities over ℂ.
-/

noncomputable section
open MvPolynomial
namespace TernarySextic.Cpx

abbrev Poly := MvPolynomial (Fin 3) ℂ

def lin (a b d : ℂ) : Poly := C a * X 0 + C b * X 1 + C d * X 2

/-- A complex Waring decomposition using at most n sixth powers.
Zero coefficients allow padding. -/
def Length (F : Poly) (n : ℕ) : Prop :=
  ∃ c x y z : Fin n → ℂ, F = ∑ i, C (c i) * lin (x i) (y i) (z i) ^ 6

/-- De Paris, High-rank ternary forms of even degree, Proposition 2 with k = 2. -/
def witness : Poly := X 0 * X 1 * X 2 ^ 4 + X 1 ^ 4 * X 2 ^ 2

theorem witness_homogeneous : witness.IsHomogeneous 6 := by
  have h (i : Fin 3) : (X i : Poly).IsHomogeneous 1 := isHomogeneous_X _ _
  exact ((h 0).mul (h 1) |>.mul ((h 2).pow 4)).add (((h 1).pow 4).mul ((h 2).pow 2))

theorem length_mono {F : Poly} {m n : ℕ} (h : Length F m) (hmn : m ≤ n) :
    Length F n := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    obtain ⟨c, x, y, z, e⟩ := ih
    refine ⟨Fin.cons 0 c, Fin.cons 0 x, Fin.cons 0 y, Fin.cons 0 z, ?_⟩
    rw [Fin.sum_univ_succ]
    simpa using e

theorem length_add {F G : Poly} {m n : ℕ} (hf : Length F m) (hg : Length G n) :
    Length (F + G) (m + n) := by
  obtain ⟨c, x, y, z, rfl⟩ := hf
  obtain ⟨d, u, v, w, rfl⟩ := hg
  refine ⟨Fin.append c d, Fin.append x u, Fin.append y v, Fin.append z w, ?_⟩
  simp [Fin.sum_univ_add]

end TernarySextic.Cpx
