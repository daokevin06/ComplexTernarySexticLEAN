import TernarySextic.Complex.Basic

/-!
# Theorem 1. A rational certificate for the De Paris sextic

The first three terms give ((y+z)⁶ + (y-z)⁶ - 2y⁶)/30.
Each subsequent block uses the five directions w, w ± z, w ± t z.
With t = 3/2 and 5/2 respectively the two blocks supply
(x² z⁴ + 13z⁶/60)/4 and -((x-2y)² z⁴ + 29z⁶/60)/4.
-/

noncomputable section
namespace TernarySextic.Cpx
open MvPolynomial

def exampleC : Fin 13 → ℂ := ![1/30, 1/30, -1/15, 2/675, 2/675, -1/150, -1/150, 1/135, -2/7875, -2/7875, 1/630, 1/630, -1/375]
def exampleX : Fin 13 → ℂ := ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def exampleY : Fin 13 → ℂ := ![1, 1, 1, 0, 0, 0, 0, 0, -2, -2, -2, -2, -2]
def exampleZ : Fin 13 → ℂ := ![1, -1, 0, 3/2, -3/2, 1, -1, 0, 5/2, -5/2, 1, -1, 0]

set_option maxHeartbeats 4000000 in
/-- A rational certificate usable for both inequalities. -/
theorem witness_identity : witness =
    ∑ i, C (exampleC i) * lin (exampleX i) (exampleY i) (exampleZ i) ^ 6 := by
  rw [MvPolynomial.funext_iff]
  intro u
  simp only [witness, lin, map_sum, map_mul, map_pow, map_add, eval_X, eval_C]
  simp [Fin.sum_univ_succ, exampleC, exampleX, exampleY, exampleZ]
  ring

theorem witness_thirteen : Length witness 13 :=
  ⟨exampleC, exampleX, exampleY, exampleZ, witness_identity⟩

end TernarySextic.Cpx
