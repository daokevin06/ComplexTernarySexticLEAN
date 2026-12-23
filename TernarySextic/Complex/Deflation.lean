import TernarySextic.Complex.Basic

/-!
# Removing one sixth power

The middle catalecticant is normalized by 6! so a pure sixth power
gives the outer product of its two degree-three evaluation vectors.
The kernel calculation works over any field.
-/

noncomputable section
namespace TernarySextic.Cpx

/-- If M q = v and e q ≠ 0, subtracting v ⊗ e / e q kills exactly the line
through q. Neither finite dimension nor symmetry is required. -/
theorem ker_rank_one_sub {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {M N : V →ₗ[K] W} {e : V →ₗ[K] K} {q : V} {v : W}
    (hM : Function.Injective M) (hq : M q = v) (he : e q ≠ 0)
    (hN : ∀ r, N r = M r - ((e q)⁻¹ * e r) • v) :
    LinearMap.ker N = Submodule.span K {q} := by
  ext r
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton, hN, sub_eq_zero]
  constructor
  · intro hr
    refine ⟨(e q)⁻¹ * e r, hM ?_⟩
    rw [map_smul, hq, hr]
  · rintro ⟨a, rfl⟩
    rw [map_smul, hq, map_smul, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ he, mul_one]

open MvPolynomial

abbrev CubicCoords := Fin 10 → ℂ

/-- Ordered monomials xxx, xxy, xxz, xyy, xyz, xzz, yyy, yyz, yzz, zzz. -/
def cubicAxes : Fin 10 → Fin 3 × Fin 3 × Fin 3 :=
  ![(0,0,0), (0,0,1), (0,0,2), (0,1,1), (0,1,2), (0,2,2),
    (1,1,1), (1,1,2), (1,2,2), (2,2,2)]

def cubicValues (x y z : ℂ) (i : Fin 10) : ℂ :=
  ![x,y,z] (cubicAxes i).1 * ![x,y,z] (cubicAxes i).2.1 * ![x,y,z] (cubicAxes i).2.2

def cubicEval (x y z : ℂ) : CubicCoords →ₗ[ℂ] ℂ where
  toFun q := ∑ i, cubicValues x y z i * q i
  map_add' := by
    intro q r
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a q
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private def probeSix (a b c d e f : Fin 3) (F : Poly) : ℂ :=
  eval (0 : Fin 3 → ℂ) (pderiv a (pderiv b (pderiv c (pderiv d (pderiv e (pderiv f F)))))) / 720

/-- Normalized middle catalecticant in the ordered cubic monomials. -/
def middleMatrix (F : Poly) : Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.of fun i j =>
    probeSix (cubicAxes i).1 (cubicAxes i).2.1 (cubicAxes i).2.2
      (cubicAxes j).1 (cubicAxes j).2.1 (cubicAxes j).2.2 F

def middle (F : Poly) : CubicCoords →ₗ[ℂ] CubicCoords := (middleMatrix F).mulVecLin

theorem derivative_step (i : Fin 3) (c x y z : ℂ) (n : ℕ) :
    pderiv i (C c * lin x y z ^ n) =
      C (c * n * ![x, y, z] i) * lin x y z ^ (n - 1) := by
  have hd : pderiv i (lin x y z) = C (![x, y, z] i) := by
    fin_cases i <;> simp [lin]
  rw [pderiv_C_mul, pderiv_pow, hd, map_mul, map_mul, map_natCast]
  ring

theorem middleMatrix_sub_power (F : Poly) (c x y z : ℂ) (i j : Fin 10) :
    middleMatrix (F - C c * lin x y z ^ 6) i j =
      middleMatrix F i j - c * cubicValues x y z i * cubicValues x y z j := by
  simp only [middleMatrix, Matrix.of_apply, probeSix, map_sub, sub_div, derivative_step]
  unfold cubicValues
  norm_num
  ring

theorem middle_sub_power (F : Poly) (c x y z : ℂ) (r : CubicCoords) :
    middle (F - C c * lin x y z ^ 6) r =
      middle F r - (c * cubicEval x y z r) • cubicValues x y z := by
  funext i
  change (∑ j, middleMatrix (F - C c * lin x y z ^ 6) i j * r j) =
    (∑ j, middleMatrix F i j * r j) -
      (c * ∑ j, cubicValues x y z j * r j) * cubicValues x y z i
  simp only [middleMatrix_sub_power, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

def deflated (F : Poly) (q : CubicCoords) (x y z : ℂ) : Poly :=
  F - C ((cubicEval x y z q)⁻¹) * lin x y z ^ 6

/-- For a nonsingular middle catalecticant, deflation at a point off the
inverse pairing's zero locus produces exactly one independent kernel cubic. -/
theorem ker_middle_deflated {F : Poly} {q : CubicCoords} {x y z : ℂ}
    (hF : Function.Injective (middle F)) (hq : middle F q = cubicValues x y z)
    (he : cubicEval x y z q ≠ 0) :
    LinearMap.ker (middle (deflated F q x y z)) = Submodule.span ℂ {q} := by
  exact ker_rank_one_sub hF hq he (middle_sub_power F (cubicEval x y z q)⁻¹ x y z)

theorem rank_middle_deflated {F : Poly} {q : CubicCoords} {x y z : ℂ}
    (hF : Function.Injective (middle F)) (hq : middle F q = cubicValues x y z)
    (he : cubicEval x y z q ≠ 0) :
    Module.finrank ℂ (LinearMap.range (middle (deflated F q x y z))) = 9 := by
  have hq0 : q ≠ 0 := by
    intro h
    apply he
    rw [h, map_zero]
  have h := (middle (deflated F q x y z)).finrank_range_add_finrank_ker
  rw [ker_middle_deflated hF hq he, finrank_span_singleton hq0] at h
  have hdim : Module.finrank ℂ CubicCoords = 10 := by simp [CubicCoords]
  rw [hdim] at h
  omega

/-- One power added back to a decomposition of the deflated form. -/
theorem length_of_deflated {F : Poly} {q : CubicCoords} {x y z : ℂ} {n : ℕ}
    (h : Length (deflated F q x y z) n) : Length F (n + 1) := by
  have h₁ : Length (C ((cubicEval x y z q)⁻¹) * lin x y z ^ 6) 1 := by
    refine ⟨fun _ => (cubicEval x y z q)⁻¹, fun _ => x, fun _ => y, fun _ => z, ?_⟩
    simp
  simpa only [deflated, sub_add_cancel] using length_add h h₁


theorem deflated_homogeneous {F : Poly} (hF : F.IsHomogeneous 6)
    (q : CubicCoords) (x y z : ℂ) : (deflated F q x y z).IsHomogeneous 6 := by
  have hl : (lin x y z).IsHomogeneous 1 :=
    ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add
      (isHomogeneous_C_mul_X _ _)
  exact hF.sub ((hl.pow 6).C_mul _)

theorem middleMatrix_sum_power {n : ℕ} (c x y z : Fin n → ℂ) (i j : Fin 10) :
    middleMatrix (∑ k, C (c k) * lin (x k) (y k) (z k) ^ 6) i j =
      ∑ k, c k * cubicValues (x k) (y k) (z k) i * cubicValues (x k) (y k) (z k) j := by
  simp only [middleMatrix, Matrix.of_apply, probeSix, map_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [derivative_step, cubicValues]
  norm_num
  ring

/-- Taking the trace of the inverse middle catalecticant times the
catalecticant itself gives the weighted sum of its inverse pairings. -/
theorem inverse_pairing_sum {F : Poly} {n : ℕ} (c x y z : Fin n → ℂ)
    (hf : F = ∑ k, C (c k) * lin (x k) (y k) (z k) ^ 6)
    (U : CubicCoords →ₗ[ℂ] CubicCoords) (hu : ∀ r, U (middle F r) = r) :
    ∑ k, c k * cubicEval (x k) (y k) (z k) (U (cubicValues (x k) (y k) (z k))) =
      (10 : ℂ) := by
  let v := fun k => cubicValues (x k) (y k) (z k)
  have hcol (i : Fin 10) :
      middle F (Pi.single i 1) = ∑ k, (c k * v k i) • v k := by
    funext j
    change (∑ a, middleMatrix F j a * (Pi.single i (1 : ℂ) : CubicCoords) a) = _
    rw [Finset.sum_eq_single i]
    · simp [hf, middleMatrix_sum_power, Finset.sum_apply, v, mul_right_comm]
    · intro a _ ha
      simp [ha]
    · simp
  have hdiag (i : Fin 10) : ∑ k, (c k * v k i) * U (v k) i = 1 := by
    have h := hu (Pi.single i 1)
    rw [hcol, map_sum] at h
    simpa [Finset.sum_apply] using congrFun h i
  change ∑ k, c k * (∑ i, v k i * U (v k) i) = (10 : ℂ)
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [hdiag]

/-- Every finite power decomposition of an invertible form supplies a
deflation point with nonzero denominator. -/
theorem exists_deflation_point {F : Poly} {n : ℕ} (h : Length F n)
    (hF : Function.Injective (middle F)) :
    ∃ (x y z : ℂ) (q : CubicCoords), middle F q = cubicValues x y z ∧
      cubicEval x y z q ≠ 0 := by
  obtain ⟨c, x, y, z, hf⟩ := h
  let A := LinearEquiv.ofBijective (middle F)
    ⟨hF, LinearMap.injective_iff_surjective.mp hF⟩
  have htrace := inverse_pairing_sum c x y z hf A.symm.toLinearMap A.symm_apply_apply
  by_contra hnone
  push_neg at hnone
  have hz (k : Fin n) :
      cubicEval (x k) (y k) (z k) (A.symm.toLinearMap (cubicValues (x k) (y k) (z k))) = 0 :=
    hnone _ _ _ _ (A.apply_symm_apply _)
  simp only [hz, mul_zero, Finset.sum_const_zero] at htrace
  norm_num at htrace

theorem middle_add (F G : Poly) (q : CubicCoords) :
    middle (F + G) q = middle F q + middle G q := by
  funext i
  change (∑ j, middleMatrix (F+G) i j * q j) =
    (∑ j, middleMatrix F i j * q j) + (∑ j, middleMatrix G i j * q j)
  simp only [middleMatrix, Matrix.of_apply, probeSix, map_add, add_div, add_mul,
    Finset.sum_add_distrib]

theorem middle_smul (c : ℂ) (F : Poly) (q : CubicCoords) :
    middle (c • F) q = c • middle F q := by
  funext i
  change (∑ j, middleMatrix (c • F) i j * q j) = c * ∑ j, middleMatrix F i j * q j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [middleMatrix, Matrix.of_apply, probeSix, smul_eq_C_mul, pderiv_C_mul,
    map_mul, eval_C]
  ring

end TernarySextic.Cpx
