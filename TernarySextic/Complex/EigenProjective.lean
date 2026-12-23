import TernarySextic.Complex.EigenOpen

/-!
# From affine regular values to transverse projective eigenvectors

At an affine solution, applying a linear form through the point to the
affine derivative removes the radial variation. The result is the
quotient Jacobian. The affine eigenvalue can be normalized to zero or
one by scaling the point.
-/

noncomputable section
namespace TernarySextic.Cpx.EigenExceptional
open CubicReduction QuarticBase EigenRegular

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {K : (Fin n → ℂ) →ₗ[ℂ] QuarticColumns} {a : Parameters n} {c : ℂ}

private theorem projected (L : Directions) (z : Directions × Parameters n) :
    evDir L (system K c z) = value (K z.2.1 L) z.1 + (quadValue z.1 z.2.2 - c) * evDir L z.1 := by
  rw [system,map_add,map_smul,smul_eq_mul,eigenEval_pair]
  rfl

private theorem projected_derivative {p Y L : Directions} (hY : evDir p Y = 1)
    (hL : evDir p L = 0) (h : system K c (p,a) = 0) (v : Directions) :
    HasDerivAt (fun t : ℂ => evDir L (system K c (p+t • v,a)))
      (jac (K a.1) p Y L v) 0 := by
  have hval := congrArg (evDir Y) h
  rw [projected,map_zero,flip Y p,hY,mul_one] at hval
  let q (t : ℂ) := quadValue (p + t • v) a.2 - c
  have hq : DifferentiableAt ℂ q 0 := by
    simp only [q,quadValue,quadEval,LinearMap.coe_mk,AddHom.coe_mk,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have e : (fun t : ℂ => evDir L (system K c (p+t • v,a))) =
      fun t => value (K a.1 L) (p+t • v) + q t * (t * evDir v L) := by
    funext t
    rw [projected,map_add,map_smul,smul_eq_mul,flip L p,hL,zero_add,flip L v]
  have hd := (value_derivative (K a.1 L) p v).add
    (hq.hasDerivAt.mul ((hasDerivAt_id' (0 : ℂ)).mul_const (evDir v L)))
  have he : q 0 = -value (K a.1 Y) p := by
    simp only [q,zero_smul,add_zero]
    exact eq_neg_of_add_eq_zero_right hval
  rw [e]
  simpa [he,jac,sub_eq_add_neg,mul_comm] using hd

private theorem projection_eq {p Y L : Directions} (hY : evDir p Y = 1)
    (hL : evDir p L = 0) (h : system K c (p,a) = 0)
    (hs : Function.Surjective (fun v : Directions => fderiv ℝ (system K c) (p,a) (v,0)))
    (v : Directions) :
    evDir L (fderiv ℝ (system K c) (p,a) (v,0)) = jac (K a.1) p Y L v := by
  have hf : DifferentiableAt ℝ (system K c) (p,a) := by
    by_contra hn
    obtain ⟨w,hw⟩ := hs 1
    rw [fderiv_zero_of_not_differentiableAt hn] at hw
    exact zero_ne_one hw
  let g := fun t : ℝ => (p + (t : ℂ) • v,a)
  have hg : HasDerivAt g (v,0) 0 := by
    have h' := ((hasDerivAt_id' (0 : ℝ)).smul_const
      ((v,0) : Directions × Parameters n)).const_add (p,a)
    simpa [g,Prod.smul_mk,Prod.mk_add_mk,Complex.coe_smul] using h'
  have e : g 0 = (p,a) := by simp [g]
  have hh : HasDerivAt (system K c ∘ g) (fderiv ℝ (system K c) (p,a) (v,0)) 0 := by
    have hd : HasFDerivAt (system K c) (fderiv ℝ (system K c) (p,a)) (g 0) := by
      rw [e]
      exact hf.hasFDerivAt
    exact hd.comp_hasDerivAt 0 hg
  let A := ((evDir L).restrictScalars ℝ).toContinuousLinearMap
  have hv := A.hasFDerivAt.comp_hasDerivAt 0 hh
  have hd := projected_derivative hY hL h v
  rw [← Complex.ofReal_zero] at hd
  exact hv.unique hd.comp_ofReal

private theorem radial {P : QuarticColumns} {p Y L : Directions} (hp : Eigenpoint P p)
    (hL : evDir p L = 0) (v : Directions) (r : ℂ) :
    jac P p Y L (v - r • p) = jac P p Y L v := by
  obtain ⟨k,hk⟩ := hp
  have ht : tangent p p = (3 : ℂ) • V p := by
    funext i
    simp only [tangent,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,V_apply]
    ring
  have hh : jacRow P p Y L p = 0 := by
    rw [jacRow_apply,jac,hL,zero_mul,sub_zero,ht,map_smul]
    change (3 : ℂ) • cubicEval (p 0) (p 1) (p 2) (P L) = 0
    rw [hk,hL,mul_zero,smul_zero]
  rw [← jacRow_apply,map_sub,map_smul,hh,smul_zero,sub_zero,jacRow_apply]

theorem nonsingular_of_regular {p : Directions} (hne : p ≠ 0)
    (hp : Eigenpoint (K a.1) p) (h : system K c (p,a) = 0)
    (hs : Function.Surjective (fun v : Directions => fderiv ℝ (system K c) (p,a) (v,0))) :
    NonsingularAt (K a.1) p := by
  obtain ⟨Y,hY⟩ := unit_vector (form_ne hne)
  obtain ⟨u,hu,hy,_⟩ := common_kernel (evDir Y) (evDir Y)
  rw [flip] at hy
  obtain ⟨L,hl,e⟩ := normalize_test hu hY hy
  obtain ⟨z,hz,hy',hz'⟩ := common_kernel (evDir Y) (evDir L)
  rw [flip] at hy'
  obtain ⟨M,hm,e'⟩ := normalize_test hz hY hy'
  obtain ⟨v,hv⟩ := hs u
  obtain ⟨w,hw⟩ := hs z
  change fderiv ℝ (system K c) (p,a) (v,0) = u at hv
  change fderiv ℝ (system K c) (p,a) (w,0) = z at hw
  let π (x : Directions) := x - evDir Y x • p
  have hπ (x : Directions) : evDir (π x) Y = 0 := by
    rw [flip]
    unfold π
    rw [map_sub,map_smul,smul_eq_mul,flip Y p,hY,mul_one,sub_self]
  refine ⟨Y,L,M,π v,π w,hY,hl,hm,hπ v,hπ w,?_⟩
  unfold π
  rw [radial hp hl,radial hp hm,radial hp hl,← projection_eq hY hl h hs,
    ← projection_eq hY hm h hs,← projection_eq hY hl h hs,hv,hw,hz',flip L u,
    flip M z,e,e',mul_one,zero_mul]
  exact one_ne_zero

private theorem jac_smul (P : QuarticColumns) (p Y L v : Directions) (s : ℂ) :
    jac P (s • p) Y L v = s^2 * jac P p (s • Y) L v := by
  have he : tangent (s • p) v = s^2 • tangent p v := by
    funext i
    simp only [tangent,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,V_apply]
    ring
  unfold jac
  rw [he,map_smul,value_smul,map_smul P]
  unfold value
  rw [map_smul]
  simp only [smul_eq_mul]
  ring

theorem nonsingular_smul {P : QuarticColumns} {p : Directions} {s : ℂ}
    (hn : s ≠ 0) (h : NonsingularAt P (s • p)) : NonsingularAt P p := by
  obtain ⟨Y,L,M,v,w,hY,hL,hM,hv,hw,hd⟩ := h
  have e (b : Directions) : evDir (s • p) b = s • evDir p b := by
    rw [flip,map_smul,flip b p]
  rw [e] at hY hL hM
  refine ⟨s • Y,L,M,v,w,by rwa [map_smul],(smul_eq_zero.mp hL).resolve_left hn,
    (smul_eq_zero.mp hM).resolve_left hn,by rw [map_smul,hv,smul_zero],
    by rw [map_smul,hw,smul_zero],?_⟩
  intro h'
  apply hd
  simp only [jac_smul]
  linear_combination (s^4) * h'

private theorem choose_scale (x : ℂ) :
    ∃ s : ℂ, s ≠ 0 ∧ (s ^ 2 * x = 0 ∨ s ^ 2 * x = 1) := by
  by_cases hx : x = 0
  · exact ⟨1,one_ne_zero,Or.inl (by rw [hx,mul_zero])⟩
  obtain ⟨s,e⟩ := IsAlgClosed.exists_pow_nat_eq x⁻¹ (by decide : 0 < 2)
  have hs : s ^ 2 * x = 1 := by rw [e,inv_mul_cancel₀ hx]
  refine ⟨s,?_,Or.inr hs⟩
  intro h
  simp [h] at hs

private theorem normalize (a : Parameters n) (K : (Fin n → ℂ) →ₗ[ℂ] QuarticColumns)
    {t : Directions} (ht : Eigenpoint (K a.1) t) :
    ∃ s c : ℂ, s ≠ 0 ∧ (c = 0 ∨ c = 1) ∧ Eigenpoint (K a.1) (s • t) ∧
      system K c (s • t,a) = 0 := by
  obtain ⟨b,hb⟩ := ht
  obtain ⟨s,hs,hc⟩ := choose_scale (b + quadValue t a.2)
  let c := s ^ 2 * (b + quadValue t a.2)
  have ev (L : Directions) : evDir (s • t) L = s * evDir t L := by
    rw [flip,map_smul,smul_eq_mul,flip L]
  have h (L : Directions) :
      value (K a.1 L) (s • t) = (s ^ 2 * b) * evDir (s • t) L := by
    rw [value_smul, ev]
    unfold value
    rw [hb]
    ring
  refine ⟨s,c,hs,hc,⟨s^2*b,h⟩,?_⟩
  have hq : quadValue (s • t) a.2 = s ^ 2 * quadValue t a.2 := by
    simp [quadValue,quadEval]
    ring
  funext i
  change value (K a.1 (Pi.single i 1)) (s • t) +
    (quadValue (s • t) a.2 - c) * (s • t) i = 0
  rw [h,evDir_single,hq]
  unfold c
  ring

private theorem nonvanishing_smul {F : Poly} {t : Directions} {s : ℂ} (hs : s ≠ 0)
    (h : NonvanishingAt F t) : NonvanishingAt F (s • t) := by
  obtain ⟨P,hP,L,hL,hne⟩ := h
  refine ⟨P,hP,L,?_,?_⟩
  · rw [flip,map_smul,flip L,hL,smul_zero]
  · rw [value_smul]
    exact mul_ne_zero (pow_ne_zero 3 hs) hne

theorem projective_choice {F : Poly} (hK : LinearMap.range K = gradientLifts F)
    {V : Set (Fin n → ℂ)} (hv : IsOpen V) (hne : V.Nonempty)
    (hs : ∃ s : Set Directions, s.Finite ∧ ∀ t : Directions, t ≠ 0 → ¬ EigenGeneratedAt F t →
      ∃ u ∈ s, ∃ c : ℂ, t = c • u) :
    ∃ b ∈ V, ∀ t : Directions, t ≠ 0 → Eigenpoint (K b) t →
      NonvanishingAt F t → NonsingularAt (K b) t := by
  obtain ⟨a,ha,hr⟩ := regular_choice K hK hv hne hs
  refine ⟨a.1,ha,?_⟩
  intro t ht he hn
  obtain ⟨s,c,hs',hc,he',hz⟩ := normalize a K he
  have hst : s • t ≠ 0 := smul_ne_zero hs' ht
  have hh := hr _ hst he' (nonvanishing_smul hs' hn) c hc hz
  exact nonsingular_smul hs' (nonsingular_of_regular hst he' hz hh)

private theorem parameterize {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (W : Submodule ℂ V) :
    ∃ n, ∃ K : (Fin n → ℂ) →ₗ[ℂ] V, LinearMap.range K = W := by
  letI : Module.Free ℂ W := Module.Free.of_divisionRing ℂ W
  let B := (Module.finBasis ℂ W).equivFun
  refine ⟨Module.finrank ℂ W,W.subtype.comp B.symm.toLinearMap,le_antisymm ?_ ?_⟩
  · rintro _ ⟨a,rfl⟩
    exact (B.symm a).property
  · intro P hP
    refine ⟨B ⟨P,hP⟩,?_⟩
    exact congrArg Subtype.val (B.symm_apply_apply ⟨P,hP⟩)

def TransverseSection (F : Poly) : Prop :=
  ∃ P ∈ gradientLifts F, ∀ t : Directions, t ≠ 0 → Eigenpoint P t → NonsingularAt P t

theorem principal_transverse {F : Poly} (hf : F.IsHomogeneous 6)
    {r : CubicCoords} {X M : Form} (hx : X ≠ 0) (hm : M ≠ 0)
    (hk : LinearMap.ker (middle F) = Submodule.span ℂ {r})
    (hr : ∀ w, value r w = X w ^ 2 * M w) :
    TransverseSection F := by
  obtain ⟨n,K,hK⟩ := parameterize (gradientLifts F)
  obtain ⟨b,_,hb⟩ := projective_choice hK isOpen_univ Set.univ_nonempty
    (principal_finite hf hx hm hk hr)
  refine ⟨K b,hK ▸ LinearMap.mem_range_self K b,?_⟩
  intro t ht hp
  exact hb t ht hp (principal_nonvanishing hf hx hm hk hr ht)

theorem residual_transverse {F : Poly} (hf : F.IsHomogeneous 6)
    {X : Form} (hx : X ≠ 0) {p : Directions} (hp : p ≠ 0)
    (hk : LinearMap.ker (middle F) =
      (LinearMap.ker (evDir p)).map (timesQuad (square X))) :
    TransverseSection F := by
  obtain ⟨n,K,hK⟩ := parameterize (gradientLifts F)
  obtain ⟨V,hv,hne,he⟩ := transverse_open K hK (pencil_transverse hf hx hp hk)
  obtain ⟨b,hb,hreg⟩ := projective_choice hK hv hne (pencil_finite hf hx hp hk)
  refine ⟨K b,hK ▸ LinearMap.mem_range_self K b,?_⟩
  intro t ht h
  by_cases htp : ∃ c : ℂ, p = c • t
  · obtain ⟨c,hc⟩ := htp
    have hn : c ≠ 0 := by
      rintro rfl
      exact hp (by simpa using hc)
    exact nonsingular_smul hn (hc ▸ he b hb)
  apply hreg t ht h
  apply pencil_nonvanishing hf hx hk
  have hn : ¬ ∃ c : ℂ, t = c • p := by
    rintro ⟨c,hc⟩
    have hn : c ≠ 0 := by
      rintro rfl
      exact ht (by simpa using hc)
    exact htp ⟨c⁻¹,by rw [hc,inv_smul_smul₀ hn]⟩
  exact apart_of_not_smul hn

end TernarySextic.Cpx.EigenExceptional
