import TernarySextic.Complex.Pencil
import TernarySextic.Complex.Conic

/-!
# Quadratic annihilators in arbitrary coordinates

Diagonalize the quadratic on the space of power directions. Transport
the polar equation by evaluating against fourth powers of linear
functionals. This avoids a chain rule for multivariate substitution.
-/

noncomputable section
namespace TernarySextic.Cpx.Quadric
open CubicReduction MvPolynomial

private theorem third (x y z : ℂ) : ![x,y,z] 2 = z := rfl

private def quadratic (u : QuadCoords) : QuadraticForm ℂ Directions :=
  u 0 • QuadraticMap.proj 0 0 + u 1 • QuadraticMap.proj 0 1 +
  u 2 • QuadraticMap.proj 0 2 + u 3 • QuadraticMap.proj 1 1 +
  u 4 • QuadraticMap.proj 1 2 + u 5 • QuadraticMap.proj 2 2

abbrev Q (u : QuadCoords) (p : Directions) := quadEval u (p 0) (p 1) (p 2)

private theorem quadratic_apply (u : QuadCoords) (p : Directions) : quadratic u p = Q u p := by
  simp only [quadratic, QuadraticMap.add_apply, QuadraticMap.smul_apply, smul_eq_mul,
    QuadraticMap.proj_apply, Q, quadEval]
  ring

private theorem diagonal (u : QuadCoords) :
    ∃ (D : Directions ≃ₗ[ℂ] Directions) (w : Fin 3 → ℂ),
    ∀ p, Q u p = ∑ i, (if w i = 0 then 0 else 1 : ℂ) * (D p i * D p i) := by
  have h := (quadratic u).equivalent_weightedSumSquares
  rw [show Module.finrank ℂ Directions = 3 by simp [Directions]] at h
  obtain ⟨w,⟨A⟩⟩ := h
  let E := A.trans (QuadraticForm.isometryEquivSumSquares w)
  refine ⟨E.toLinearEquiv,w,fun p => ?_⟩
  rw [← quadratic_apply, ← E.map_app p, QuadraticMap.weightedSumSquares_apply]
  all_goals rfl

theorem zero_of_Q {u : QuadCoords} (h : ∀ p, Q u p = 0) : u = 0 := by
  have e₀ := h ![1,0,0]
  have e₁ := h ![0,1,0]
  have e₂ := h ![0,0,1]
  have e₃ := h ![1,1,0]
  have e₄ := h ![1,0,1]
  have e₅ := h ![0,1,1]
  norm_num [third,Q,quadEval] at e₀ e₁ e₂ e₃ e₄ e₅
  simp [e₀,e₁,e₂] at e₃ e₄ e₅
  funext i
  fin_cases i <;> simp [e₀,e₁,e₂,e₃,e₄,e₅]

private def rotate : Directions ≃ₗ[ℂ] Directions where
  toFun v := ![v 1,v 2,v 0]
  invFun v := ![v 2,v 0,v 1]
  left_inv v := by
    funext i
    fin_cases i <;> rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl
  map_add' v w := by
    funext i
    fin_cases i <;> rfl
  map_smul' c v := by
    funext i
    fin_cases i <;> rfl

private def pair (x y : ℂ) := x + Complex.I * y
private def mate (x y : ℂ) := x - Complex.I * y

private theorem hyperbolic (x y : ℂ) : pair x y * mate x y = x*x + y*y := by
  unfold pair mate
  rw [← sq_sub_sq, mul_pow, Complex.I_sq]
  ring

private def split : Directions ≃ₗ[ℂ] Directions where
  toFun v := ![pair (v 0) (v 1),mate (v 0) (v 1),v 2]
  invFun v := ![(v 0 + v 1)/2, -Complex.I * ((v 0 - v 1)/2),v 2]
  left_inv v := by
    funext i
    fin_cases i <;> norm_num [third,pair,mate] <;> ring_nf <;> simp [Complex.I_sq]
  right_inv v := by
    funext i
    fin_cases i <;> norm_num [third,pair,mate] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  map_add' v w := by
    funext i
    fin_cases i <;> simp [third,pair,mate] <;> ring
  map_smul' c v := by
    funext i
    fin_cases i <;> simp [third,pair,mate] <;> ring

private def twist : Directions ≃ₗ[ℂ] Directions where
  toFun v := ![v 0,Complex.I * v 2,v 1]
  invFun v := ![v 0,v 2,-Complex.I * v 1]
  left_inv v := by
    funext i
    fin_cases i <;> simp [third, ← mul_assoc, Complex.I_mul_I]
  right_inv v := by
    funext i
    fin_cases i <;> simp [third, ← mul_assoc, Complex.I_mul_I]
  map_add' v w := by
    funext i
    fin_cases i <;> simp [third,mul_add]
  map_smul' c v := by
    funext i
    fin_cases i <;> simp [third,mul_left_comm]

/-- Normal forms for a nonzero apolar quadric, with a change of
coordinates acting on the coefficients of the sixth powers. -/
theorem normal_form {u : QuadCoords} (hu : u ≠ 0) :
    ∃ D : Directions ≃ₗ[ℂ] Directions,
      (∀ p, Q u p = D p 0 * D p 0) ∨ (∀ p, Q u p = D p 0 * D p 1) ∨
      (∀ p, Q u p = D p 0 * D p 2 - D p 1 * D p 1) := by
  obtain ⟨D,w,h⟩ := diagonal u
  simp only [Fin.sum_univ_three] at h
  have two (A : Directions ≃ₗ[ℂ] Directions)
      (e : ∀ p, Q u p = A p 0 * A p 0 + A p 1 * A p 1) :
      ∃ B : Directions ≃ₗ[ℂ] Directions, ∀ p, Q u p = B p 0 * B p 1 :=
    ⟨A.trans split, fun p => (e p).trans (hyperbolic _ _).symm⟩
  by_cases h₀ : w 0 = 0 <;> by_cases h₁ : w 1 = 0 <;> by_cases h₂ : w 2 = 0 <;>
    simp [h₀,h₁,h₂] at h
  · exact (hu (zero_of_Q h)).elim
  · exact ⟨D.trans rotate.symm, Or.inl h⟩
  · exact ⟨D.trans rotate, Or.inl h⟩
  · obtain ⟨A,e⟩ := two (D.trans rotate) h
    exact ⟨A, Or.inr (Or.inl e)⟩
  · exact ⟨D, Or.inl h⟩
  · obtain ⟨A,e⟩ := two (D.trans rotate.symm) (fun p => (h p).trans (add_comm _ _))
    exact ⟨A, Or.inr (Or.inl e)⟩
  · obtain ⟨A,e⟩ := two D h
    exact ⟨A, Or.inr (Or.inl e)⟩
  refine ⟨(D.trans split).trans twist, Or.inr (Or.inr ?_)⟩
  intro p
  change Q u p = pair (D p 0) (D p 1) * mate (D p 0) (D p 1) -
    (Complex.I * D p 2) * (Complex.I * D p 2)
  rw [h, hyperbolic, ← pow_two (Complex.I * D p 2), mul_pow, Complex.I_sq]
  ring

def form (p : Directions) : Poly := lin (p 0) (p 1) (p 2)
def sum {m : ℕ} (c : Fin m → ℂ) (p : Fin m → Directions) :=
  ∑ i, C (c i) * form (p i) ^ 6

theorem sum_homogeneous {m : ℕ} (c : Fin m → ℂ) (p : Fin m → Directions) :
    (sum c p).IsHomogeneous 6 := by
  apply IsHomogeneous.sum
  intro i _
  have h : (form (p i)).IsHomogeneous 1 :=
    ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add
      (isHomogeneous_C_mul_X _ _)
  exact (h.pow 6).C_mul _

theorem eval_form (p v : Directions) : eval v (form p) = evDir v p := by
  simp [form, lin, evDir]

theorem transpose_eval (L : Form) (p : Directions) :
    eval (coefficients L) (form p) = L p := by
  rw [eval_form, ← ev_coefficients L p]
  simp [evDir,mul_comm]

theorem change_coordinates {m n : ℕ} (c : Fin m → ℂ) (p : Fin m → Directions)
    (D : Directions ≃ₗ[ℂ] Directions) (h : Length (sum c (D ∘ p)) n) :
    Length (sum c p) n := by
  obtain ⟨b,x,y,z,hb⟩ := h
  let r (i : Fin n) : Directions := ![x i,y i,z i]
  change sum c (D ∘ p) = sum b r at hb
  let w := D.symm ∘ r
  refine ⟨b, fun i => w i 0, fun i => w i 1, fun i => w i 2, ?_⟩
  change sum c p = sum b w
  rw [MvPolynomial.funext_iff]
  intro v
  let L := (evDir v).comp D.symm.toLinearMap
  have he := congrArg (eval (coefficients L)) hb
  simp only [sum, map_sum, map_mul, eval_C, map_pow, transpose_eval, L, LinearMap.comp_apply,
    LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_apply_apply] at he
  simpa only [sum, map_sum, map_mul, eval_C, map_pow, eval_form, w, Function.comp_apply] using he

private theorem four_moments {m : ℕ} (c : Fin m → ℂ) (p : Fin m → Directions)
    {u : QuadCoords} (h : quarticContraction (sum c p) u = 0) (L : Form) :
    ∑ i, c i * Q u (p i) * L (p i) ^ 4 = 0 := by
  let a := coefficients L
  let q := timesQuad (square L) a
  have e : middle (sum c p) (timesQuad u a) = 0 := LinearMap.congr_fun h a
  have hs : sum c p = ∑ i, C (c i) * lin (p i 0) (p i 1) (p i 2) ^ 6 := rfl
  have t := congrArg (pairCubic q) e
  rw [middle_expansion hs, map_sum, map_zero] at t
  rw [← t]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, pair_power, eval_times_quad _ _ (p i)]
  unfold q a Q
  rw [eval_times_quad _ _ (p i), eval_square, ev_coefficients]
  ring

private theorem second {m : ℕ} (c : Fin m → ℂ) (p : Fin m → Directions)
    (v : Directions) (i j : Fin 3) :
    eval v (pderiv i (pderiv j (sum c p))) =
      30 * ∑ k, c k * (p k i * p k j) * (evDir v (p k)) ^ 4 := by
  have he (t : Directions) : ![t 0,t 1,t 2] = t := by
    funext l
    fin_cases l <;> rfl
  simp only [sum, form, map_sum, derivative_step, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  norm_num [lin, evDir]
  ring

/-- Only the standard double-line equation needs a separate argument.
Both reduced types have length at most twelve. -/
theorem quadric_bound
    (double : ∀ G : Poly, G.IsHomogeneous 6 → pderiv 0 (pderiv 0 G) = 0 → Length G 13)
    {F : Poly} (hf : F.IsHomogeneous 6) (hk : ¬ Function.Injective (quarticContraction F)) :
    Length F 13 := by
  rw [← LinearMap.ker_eq_bot] at hk
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨D,hD⟩ := normal_form hne
  obtain ⟨m,c,x,y,z,he⟩ := exists_length hf
  let p (i : Fin m) : Directions := ![x i,y i,z i]
  change F = sum c p at he
  have h : quarticContraction (sum c p) u = 0 := he ▸ LinearMap.mem_ker.mp hu
  have hz (v : Directions) :
      ∑ i, c i * Q u (p i) * (evDir v (D (p i)))^4 = 0 :=
    four_moments c p h ((evDir v).comp D.toLinearMap)
  have hv (i j : Fin 3) (e : ∀ a, Q u a = D a i * D a j) :
      pderiv i (pderiv j (sum c (D ∘ p))) = 0 := by
    rw [MvPolynomial.funext_iff]
    intro v
    rw [second,map_zero]
    simpa only [Function.comp_apply, e, mul_zero] using congrArg (fun x : ℂ => 30*x) (hz v)
  rw [he]
  apply change_coordinates c p D
  rcases hD with h₁ | h₂ | h₃
  · exact double _ (sum_homogeneous _ _) (hv 0 0 h₁)
  · exact length_mono (split_apolar (sum_homogeneous _ _) (hv 0 1 h₂)) (by decide)
  apply length_mono (conic_apolar (sum_homogeneous _ _) ?_) (by decide)
  rw [MvPolynomial.funext_iff]
  intro v
  rw [second,second]
  apply congrArg (fun x : ℂ => 30*x)
  apply sub_eq_zero.mp
  simpa only [Function.comp_apply, h₃, mul_sub, sub_mul, Finset.sum_sub_distrib] using hz v

end TernarySextic.Cpx.Quadric
