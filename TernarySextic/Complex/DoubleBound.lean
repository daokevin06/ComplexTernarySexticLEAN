import TernarySextic.Complex.Binary

/-!
# The standard double line

The square of the first derivative annihilates the sextic. A further
linear annihilator of its polar makes that polar pure. Otherwise the
two binary generators and the correction give the required bound,
subject only to the section theorem.
-/

noncomputable section
namespace TernarySextic.Cpx.DoubleLine
open MvPolynomial

private theorem third (a b c : ℂ) : ![a,b,c] 2 = c := rfl

private theorem diff (x y z : ℂ) (n : ℕ) :
    pderiv 0 (lin x y z ^ n) = C (n * x) * lin x y z ^ (n - 1) := by
  have h : pderiv 0 (lin x y z) = C x := by simp [lin]
  rw [pderiv_pow, h, map_mul, map_natCast]
  ring

private def D : Poly →ₗ[ℂ] Poly := (pderiv 0 : Derivation ℂ Poly Poly).toLinearMap

private theorem first_polar {F : Poly} {L : Dual} (h : Represents F L) (v : Fin 3 → ℂ) :
    eval v (pderiv 0 F) = 6 * L (X 0 * lin (v 0) (v 1) (v 2) ^ 5) := by
  let ψ := (pt (v 0) (v 1) (v 2)).comp D
  have hv : ![v 0,v 1,v 2] = v := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
  have e := h ψ (C 6 * (X 0 * lin (v 0) (v 1) (v 2) ^ 5)) (by
    intro x y z
    change eval ![v 0,v 1,v 2] (pderiv 0 (lin x y z ^ 6)) = _
    rw [hv, diff]
    norm_num [lin,third]
    ring)
  rw [C_mul', map_smul, smul_eq_mul] at e
  change _ = eval ![v 0,v 1,v 2] (pderiv 0 F) at e
  rw [hv] at e
  exact e.symm

theorem kills_square {F : Poly} {L : Dual} (h : Represents F L)
    (he : pderiv 0 (pderiv 0 F) = 0) : Kills L (X 0 ^ 2) 4 := by
  intro A hA
  apply powers_separate 4 A hA (L.comp (LinearMap.mulLeft ℂ (X 0 ^ 2)))
  rintro _ ⟨a,b,c,rfl⟩
  let ψ := ((pt a b c).comp D).comp D
  have e := h ψ (C 30 * (X 0 ^ 2 * lin a b c ^ 4)) (by
    intro x y z
    change eval ![a,b,c] (pderiv 0 (pderiv 0 (lin x y z ^ 6))) = _
    rw [diff, pderiv_C_mul, diff]
    norm_num [lin,third]
    ring)
  rw [C_mul', map_smul, smul_eq_mul] at e
  change _ = eval ![a,b,c] (pderiv 0 (pderiv 0 F)) at e
  rw [he, map_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

private theorem test_congr {L : Dual} {U R : Poly} (hX : Kills L (X 0 ^ 2) 4)
    (hR : Orthogonal L 4 R) (hU : U.IsHomogeneous 1) {i : Fin 3} {e x y : ℂ}
    (h : U - C e * X i = C x * X 0 + C y * R) :
    L (X 0 * U ^ 5) = e ^ 5 * L (X 0 * X i ^ 5) := by
  let V : Poly := C e * X i
  have hV : V.IsHomogeneous 1 := isHomogeneous_C_mul_X _ _
  let S := U ^ 4 + U ^ 3 * V + U ^ 2 * V ^ 2 + U * V ^ 3 + V ^ 4
  have hS : S.IsHomogeneous 4 :=
    ((((hU.pow 4).add ((hU.pow 3).mul hV)).add ((hU.pow 2).mul (hV.pow 2))).add
      (hU.mul (hV.pow 3))).add (hV.pow 4)
  have he : L (X 0 * U ^ 5) = L (X 0 * V ^ 5) := by
    apply sub_eq_zero.mp
    rw [← map_sub, show X 0 * U ^ 5 - X 0 * V ^ 5 = X 0 * (U - V) * S by
      unfold S
      ring]
    change U - V = _ at h
    rw [h, show X 0 * (C x * X 0 + C y * R) * S =
      C x * (X 0 ^ 2 * S) + C y * (X 0 * S * R) by ring,
      map_add, C_mul', C_mul', map_smul, map_smul, hX S hS, hR S hS,
      smul_zero, smul_zero, add_zero]
  rw [he]
  unfold V
  rw [mul_pow, ← map_pow, mul_left_comm, C_mul', map_smul, smul_eq_mul]

private theorem pure_of_factor {F R : Poly} {L : Dual} (h : Represents F L)
    (hX : Kills L (X 0 ^ 2) 4) (hR : Orthogonal L 4 R) (i : Fin 3) (s t : ℂ)
    (factor : ∀ v : Fin 3 → ℂ, ∃ x y : ℂ, lin (v 0) (v 1) (v 2) -
      C (eval v (lin 0 s t)) * X i = C x * X 0 + C y * R) :
    pderiv 0 F = C (6 * L (X 0 * X i ^ 5)) * lin 0 s t ^ 5 := by
  rw [MvPolynomial.funext_iff]
  intro v
  obtain ⟨x,y,hv⟩ := factor v
  have hu : (lin (v 0) (v 1) (v 2)).IsHomogeneous 1 :=
    ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add
      (isHomogeneous_C_mul_X _ _)
  rw [first_polar h, test_congr hX hR hu hv, map_mul (eval v), eval_C, map_pow (eval v)]
  ring

private theorem linear_test {R : Poly} (hr : R.IsHomogeneous 1) : IsLinearForm R := by
  have h (i : Fin 3) : (pderiv i R).IsHomogeneous 0 := hr.pderiv
  simp only [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  have e := hr.sum_X_mul_pderiv
  rw [Fin.sum_univ_three, one_smul, h 0, h 1, h 2] at e
  refine ⟨(pderiv 0 R).coeff 0,(pderiv 1 R).coeff 0,(pderiv 2 R).coeff 0,e.symm.trans ?_⟩
  unfold lin
  ring

theorem length_of_linear_kernel {F R : Poly} {L : Dual} (hf : F.IsHomogeneous 6)
    (h : Represents F L) (hX : Kills L (X 0 ^ 2) 4)
    (hr : R.IsHomogeneous 1) (hR : Orthogonal L 4 R)
    (hn : ∀ A : Poly, A.IsHomogeneous 0 → R ≠ X 0 * A) : Length F 12 := by
  obtain ⟨a,b,c,rfl⟩ := linear_test hr
  by_cases hc : c = 0
  · subst c
    by_cases hb : b = 0
    · exact (hn (C a) (isHomogeneous_C _ _) (by simp [lin,hb,mul_comm])).elim
    refine pure_polar hf _ 0 1 (pure_of_factor h hX hR 2 0 1 ?_)
    intro v
    refine ⟨v 0 - v 1 / b * a,v 1 / b,?_⟩
    rw [MvPolynomial.funext_iff]
    intro w
    simp [lin]
    field_simp
    ring
  refine pure_polar hf _ 1 (-b/c) (pure_of_factor h hX hR 1 1 (-b/c) ?_)
  intro v
  refine ⟨v 0 - v 2 / c * a,v 2 / c,?_⟩
  rw [MvPolynomial.funext_iff]
  intro w
  simp [lin]
  field_simp
  ring

/-- A standard double line. The remaining section statement is a
problem about polynomial equations independent of the given sextic. -/
theorem double_line (sec : SectionTheorem) {F : Poly} (hf : F.IsHomogeneous 6)
    (he : pderiv 0 (pderiv 0 F) = 0) : Length F 13 := by
  obtain ⟨L,h⟩ := exists_representative hf
  have hX := kills_square h he
  by_cases low : ∀ r : Poly, r.IsHomogeneous 1 → Orthogonal L 4 r →
      ∃ A : Poly, A.IsHomogeneous 0 ∧ r = X 0 * A
  · exact length_of_double_line sec h hX low
  push_neg at low
  obtain ⟨R,hr,hR,hn⟩ := low
  exact length_mono (length_of_linear_kernel hf h hX hr hR hn) (by decide)

end TernarySextic.Cpx.DoubleLine
