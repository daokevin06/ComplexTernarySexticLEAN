import TernarySextic.Complex.Deflation

/-!
# Avoiding a prescribed hypersurface when deflating a sextic
-/

noncomputable section
namespace TernarySextic.Cpx
open MvPolynomial

def cubicMonomial (i : Fin 10) : Poly :=
  X (cubicAxes i).1 * X (cubicAxes i).2.1 * X (cubicAxes i).2.2

/-- The polynomial of the inverse pairing for a specified inverse map. -/
def inversePairingPoly (U : CubicCoords →ₗ[ℂ] CubicCoords) : Poly :=
  ∑ i, cubicMonomial i * ∑ j, C (U (Pi.single j 1) i) * cubicMonomial j

theorem eval_inversePairingPoly (U : CubicCoords →ₗ[ℂ] CubicCoords) (x y z : ℂ) :
    eval ![x,y,z] (inversePairingPoly U) =
      cubicEval x y z (U (cubicValues x y z)) := by
  let v := cubicValues x y z
  have hv : ∑ j, v j • (Pi.single j (1 : ℂ) : CubicCoords) = v := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hu := congrArg U hv
  rw [map_sum] at hu
  change eval ![x,y,z] (inversePairingPoly U) = ∑ i, v i * U v i
  rw [← hu]
  simp only [inversePairingPoly, cubicMonomial, map_sum, map_mul, eval_C, eval_X,
    Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change v i * (∑ j, U (Pi.single j 1) i * v j) = v i * (∑ j, v j * U (Pi.single j 1) i)
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- A deflation point can be chosen off any prescribed proper hypersurface. -/
theorem exists_deflation_avoiding {F : Poly} {n : ℕ} (h : Length F n)
    (hF : Function.Injective (middle F)) {G : Poly} (hG : G ≠ 0) :
    ∃ (x y z : ℂ) (q : CubicCoords), middle F q = cubicValues x y z ∧
      cubicEval x y z q ≠ 0 ∧ eval ![x,y,z] G ≠ 0 := by
  let A := LinearEquiv.ofBijective (middle F)
    ⟨hF, LinearMap.injective_iff_surjective.mp hF⟩
  let U := A.symm.toLinearMap
  have hp : inversePairingPoly U ≠ 0 := by
    obtain ⟨x, y, z, q, hq, he⟩ := exists_deflation_point h hF
    intro hz
    have e := eval_inversePairingPoly U x y z
    have hU : U (middle F q) = q := A.symm_apply_apply q
    rw [hz, map_zero, ← hq, hU] at e
    exact he e.symm
  have hn := mul_ne_zero hp hG
  rw [Ne, MvPolynomial.funext_iff] at hn
  push_neg at hn
  obtain ⟨v, hv⟩ := hn
  have hv' : v = ![v 0, v 1, v 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hv', map_mul, eval_inversePairingPoly, map_zero] at hv
  refine ⟨v 0, v 1, v 2, U (cubicValues (v 0) (v 1) (v 2)), A.apply_symm_apply _, ?_, ?_⟩
  · exact left_ne_zero_of_mul hv
  · exact right_ne_zero_of_mul hv

end TernarySextic.Cpx
