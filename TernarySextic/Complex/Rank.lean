import TernarySextic.Complex.Basic

/-!
# Waring rank

We use ℕ with a top element
so that the definition is total even on polynomials of the wrong degree.
-/

noncomputable section
namespace TernarySextic.Cpx
open MvPolynomial

open Classical in
def complexWaringRank (F : Poly) : WithTop ℕ :=
  if h : ∃ n, Length F n then ↑(Nat.find h) else ⊤

theorem rank_le_iff (F : Poly) (n : ℕ) : complexWaringRank F ≤ ↑n ↔ Length F n := by
  classical
  unfold complexWaringRank
  split
  next h =>
    exact ⟨fun hn => length_mono (Nat.find_spec h) (WithTop.coe_le_coe.mp hn),
      fun hn => WithTop.coe_le_coe.mpr (Nat.find_min' h hn)⟩
  next h =>
    exact iff_of_false (not_le.mpr (WithTop.coe_lt_top n)) (fun hn => h ⟨n,hn⟩)

/-- Substituting arbitrary complex linear forms, even dependent ones, never
increases the length. This lets the apolar and polar results be used in
adapted coordinates. -/
theorem Length.substitute {F : Poly} {n : ℕ} (h : Length F n) (u v w : Fin 3 → ℂ) :
    Length (aeval (fun j => lin (u j) (v j) (w j)) F) n := by
  obtain ⟨c, x, y, z, rfl⟩ := h
  let transform (p : Fin 3 → ℂ) (i : Fin n) := x i * p 0 + y i * p 1 + z i * p 2
  refine ⟨c, transform u, transform v, transform w, ?_⟩
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [lin, map_mul, map_pow, map_add, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
  congr 2
  rw [MvPolynomial.funext_iff]
  intro p
  simp [transform]
  ring

/-- Ranks of all homogeneous ternary sextics. -/
def SexticRanks : Set (WithTop ℕ) :=
  {r | ∃ F : Poly, F.IsHomogeneous 6 ∧ complexWaringRank F = r}

def UpperBound (n : ℕ) : Prop :=
  ∀ F : Poly, F.IsHomogeneous 6 → Length F n

end TernarySextic.Cpx
