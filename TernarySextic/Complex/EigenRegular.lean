import TernarySextic.Complex.EigenObstruction
import TernarySextic.Complex.QuadraticProducts
import TernarySextic.Complex.RegularValue

/-!
# Regular eigenvectors away from the exceptional fibers

Add a radial cubic to the three lifts. This leaves the eigenpoints
unchanged, and permits unrestricted variation in the radial direction.
Fixing an eigenvalue gives three equations in three affine coordinates.
-/

noncomputable section
namespace TernarySextic.Cpx.EigenRegular
open MeasureTheory CubicReduction QuarticBase

variable {n : ℕ}
abbrev Parameters (n : ℕ) := (Fin n → ℂ) × QuadCoords

def system (K : (Fin n → ℂ) →ₗ[ℂ] QuarticColumns) (c : ℂ)
    (z : Directions × Parameters n) : Directions :=
  eigenEval z.1 (K z.2.1) + (quadValue z.1 z.2.2 - c) • z.1

variable (K : (Fin n → ℂ) →ₗ[ℂ] QuarticColumns) (c : ℂ)

private theorem smooth : ContDiff ℝ 1 (system K c) := by
  have h (i : Fin 3) (j : Fin 10) :
      ContDiff ℝ 1 (fun z : Directions × Parameters n => K z.2.1 (Pi.single i 1) j) := by
    let L : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
      (LinearMap.proj j).comp ((LinearMap.applyₗ (R := ℂ) (Pi.single i 1)).comp K)
    exact ((L.restrictScalars ℝ).toContinuousLinearMap.contDiff).comp
      (contDiff_fst.comp contDiff_snd)
  apply contDiff_pi.mpr
  intro i
  have h₁ : ContDiff ℝ 1 (fun z : Directions × Parameters n =>
      eigenEval z.1 (K z.2.1) i) := by
    change ContDiff ℝ 1 (fun z : Directions × Parameters n =>
      value (K z.2.1 (Pi.single i 1)) z.1)
    simp only [value_sum, V_apply]
    apply ContDiff.sum
    intro j _
    exact ContDiff.mul (by fun_prop) (h i j)
  apply h₁.add
  simp only [quadValue, quadEval, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
    smul_eq_mul]
  fun_prop

private theorem partial_derivative {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : E × M → E} {x : E} {a : M} (h : DifferentiableAt ℝ f (x,a))
    (L : M →L[ℝ] E) (e : ∀ b, f (x,b) = L b + f (x,0)) (b : M) :
    fderiv ℝ f (x,a) (0,b) = L b := by
  have h₁ : HasFDerivAt (fun v : M => (x,v)) (ContinuousLinearMap.inr ℝ E M) a :=
    (hasFDerivAt_const x a).prodMk (hasFDerivAt_id a)
  have h₂ := h.hasFDerivAt.comp a h₁
  have he : f ∘ (fun v : M => (x,v)) = fun v => L v + f (x,0) := funext e
  rw [he] at h₂
  exact DFunLike.congr_fun (h₂.unique (L.hasFDerivAt.add_const _)) b

private def variation (p : Directions) : Parameters n →ₗ[ℂ] Directions where
  toFun b := eigenEval p (K b.1) + quadValue p b.2 • p
  map_add' a b := by simp [add_smul, add_add_add_comm]
  map_smul' t b := by simp [smul_add, mul_smul]

theorem total_onto {F : Poly} (hK : LinearMap.range K = gradientLifts F)
    {p : Directions} (hp : p ≠ 0) (h : EigenGeneratedAt F p) (a : Parameters n) :
    Function.Surjective (fderiv ℝ (system K c) (p,a)) := by
  intro v
  obtain ⟨P,hP,r,hr⟩ := h v
  rw [← hK] at hP
  obtain ⟨b,rfl⟩ := hP
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! hzero
    exact hp (funext hzero)
  let u := (r / (p i * p i)) • product₂ (Pi.single i 1) (Pi.single i 1)
  have hu : quadValue p u = r := by
    unfold u
    rw [map_smul, quadValue_product, evDir_single, smul_eq_mul,
      div_mul_cancel₀ _ (mul_ne_zero hi hi)]
  let L := ((variation K p).restrictScalars ℝ).toContinuousLinearMap
  refine ⟨(0,b,u), ?_⟩
  have eq (d : Parameters n) : system K c (p,d) = L d + system K c (p,0) := by
    change _ = variation K p d + _
    simp [system, variation, sub_eq_add_neg, add_smul, neg_smul, add_assoc]
  rw [partial_derivative ((smooth K c).differentiable le_rfl _) L eq]
  change eigenEval p (K b) + quadValue p u • p = _
  rwa [hu]

theorem regular_ae {F : Poly} (hK : LinearMap.range K = gradientLifts F)
    (μ : Measure (Parameters n)) [Measure.IsAddHaarMeasure μ] :
    ∀ᵐ a ∂μ, ∀ p : Directions, p ≠ 0 → EigenGeneratedAt F p → system K c (p,a) = 0 →
      Function.Surjective (fun v : Directions => fderiv ℝ (system K c) (p,a) (v,0)) := by
  have h := RegularValue.parametric μ (smooth K c)
  rw [ae_iff]
  apply measure_mono_null _ h
  intro a ha
  by_contra he
  apply ha
  intro p hp hg hz
  by_contra hbad
  exact he ⟨(p,a),⟨hz,total_onto K c hK hp hg a,hbad⟩,rfl⟩

end TernarySextic.Cpx.EigenRegular
