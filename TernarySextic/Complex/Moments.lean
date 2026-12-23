import TernarySextic.Complex.Lower
import TernarySextic.Complex.Witness

/-!
Extract the 28 normalized coefficients by formal differentiation.
-/

noncomputable section
namespace TernarySextic.Cpx
open MvPolynomial

private theorem step (i : Fin 3) (c x y z : ℂ) (n : ℕ) :
    pderiv i (C c * lin x y z ^ n) =
      C (c * n * ![x, y, z] i) * lin x y z ^ (n - 1) := by
  have hd : pderiv i (lin x y z) = C (![x, y, z] i) := by
    fin_cases i <;> simp [lin]
  rw [pderiv_C_mul, pderiv_pow, hd, map_mul, map_mul, map_natCast]
  ring

/-- Apply six partial derivatives and divide by 6 factorial. -/
private def probe (a b c d e f : Fin 3) (F : Poly) : ℂ :=
  eval (0 : Fin 3 → ℂ) (pderiv a (pderiv b (pderiv c (pderiv d (pderiv e (pderiv f F)))))) / 720

private theorem measured {n : ℕ} (a b d e f g : Fin 3) (c x y z : Fin n → ℂ) :
    probe a b d e f g (∑ k, C (c k) * lin (x k) (y k) (z k) ^ 6) =
      ∑ k, c k * ![x k, y k, z k] a * ![x k, y k, z k] b *
        ![x k, y k, z k] d * ![x k, y k, z k] e * ![x k, y k, z k] f * ![x k, y k, z k] g := by
  simp only [probe, map_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [step]
  norm_num
  ring

private theorem get_third (x y z : ℂ) : ![x, y, z] 2 = z := rfl

private def axis (i j k : ℕ) : Fin 3 :=
  if k < i then 1 else if k < i+j then 2 else 0

private def entry (F : Poly) (i j : ℕ) : ℂ :=
  probe (axis i j 0) (axis i j 1) (axis i j 2) (axis i j 3) (axis i j 4) (axis i j 5) F

set_option maxHeartbeats 6000000 in
private theorem entry_sum {n : ℕ} (c x y z : Fin n → ℂ) (i j : ℕ) (hij : i+j ≤ 6) :
    entry (∑ k, C (c k) * lin (x k) (y k) (z k) ^ 6) i j =
      ∑ k, c k * x k ^ (6 - (i + j)) * y k ^ i * z k ^ j := by
  rw [entry, measured]
  apply Finset.sum_congr rfl
  intro k _
  have hi : i ≤ 6 := by omega
  have hj : j ≤ 6 := by omega
  interval_cases i <;> interval_cases j <;> (try omega) <;> norm_num [axis, get_third] <;> ring_nf
  all_goals simp

set_option maxHeartbeats 14000000 in
/-- The rational identity allows the 28 normalized partial derivatives
to be evaluated by scalar arithmetic alone. -/
private theorem entry_witness (i j : ℕ) (hij : i+j ≤ 6) :
    entry witness i j = (if i = 1 ∧ j = 4 then (1 : ℂ) / 30 else
          if i = 4 ∧ j = 2 then (1 : ℂ) / 15 else 0) := by
  rw [witness_identity, entry_sum _ _ _ _ _ _ hij]
  have hi : i ≤ 6 := by omega
  have hj : j ≤ 6 := by omega
  interval_cases i <;> interval_cases j <;> (try omega) <;>
    norm_num [Fin.sum_univ_succ, exampleC, exampleX, exampleY, exampleZ]

/-- Theorem 1. The lower bound for the De Paris example. -/
theorem witness_not_twelve : ¬ Length witness 12 := by
  rintro ⟨c, x, y, z, he⟩
  apply moments_impossible c x y z
  intro i j hij
  rw [← entry_sum _ _ _ _ _ _ hij, ← he, entry_witness _ _ hij]

end TernarySextic.Cpx
