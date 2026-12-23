import Mathlib

/-!
# Generic transversality for a square system with parameters

At a regular point of the incidence the inverse function theorem
straightens the equations to coordinate projections. In this chart
a singular zero of the specialized system is a critical point of a
map from parameter space to itself. Mathlib's equal-dimensional case
of Sard's theorem applies to each chart.
-/

noncomputable section
namespace TernarySextic.RegularValue
open MeasureTheory Set Filter
open scoped Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ M]

/-- A surjection onto the equations can be completed to a linear
coordinate system on the total space. -/
private theorem complete (D : E × M →L[ℝ] E) (hs : Function.Surjective D) :
    ∃ R : E × M →L[ℝ] M, Function.Bijective (D.prod R) := by
  let K := LinearMap.ker D.toLinearMap
  have hd : Module.finrank ℝ K = Module.finrank ℝ M := by
    have e := D.toLinearMap.finrank_range_add_finrank_ker
    have hD : LinearMap.range D.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hs
    rw [hD, finrank_top, Module.finrank_prod] at e
    exact Nat.add_left_cancel e
  let A := LinearEquiv.ofFinrankEq K M hd
  obtain ⟨T,hT⟩ := LinearMap.exists_leftInverse_of_injective K.subtype (LinearMap.ker_eq_bot.mpr K.subtype_injective)
  let R := (A.toLinearMap.comp T).toContinuousLinearMap
  have hi : Function.Injective (D.prod R).toLinearMap := by
    intro u v e
    have h : D (u-v) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.fst e)
    let w : K := ⟨u-v,h⟩
    have hz : R (u-v) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.snd e)
    change A (T (K.subtype w)) = 0 at hz
    rw [show T (K.subtype w) = w from DFunLike.congr_fun hT w] at hz
    have hw := A.injective (hz.trans A.map_zero.symm)
    exact sub_eq_zero.mp (congrArg Subtype.val hw)
  exact ⟨R,hi,LinearMap.injective_iff_surjective.mp hi⟩

/-- Failure of the specialized differential to be onto. -/
def Critical (f : E × M → E) (z : E × M) : Prop :=
  f z = 0 ∧ Function.Surjective (fderiv ℝ f z) ∧
  ¬ Function.Surjective (fun v : E => fderiv ℝ f z (v,0))

omit [FiniteDimensional ℝ E] in
private theorem projected_critical {f : E × M → E} {g : M → E × M} {u : M}
    (hf : DifferentiableAt ℝ f (g u)) (hg : DifferentiableAt ℝ g u)
    (hz : (f ∘ g) =ᶠ[𝓝 u] (fun _ => 0)) (hc : Critical f (g u)) :
    (fderiv ℝ (fun t => (g t).2) u).det = 0 := by
  have hh := (hf.hasFDerivAt.comp u hg.hasFDerivAt).congr_of_eventuallyEq hz.symm
  have he := hh.unique (hasFDerivAt_const (𝕜 := ℝ) (0 : E) u)
  have hzero (v : M) : fderiv ℝ f (g u) (fderiv ℝ g u v) = 0 :=
    DFunLike.congr_fun he v
  have hs := hg.hasFDerivAt.snd.fderiv
  rw [hs]
  by_contra h
  let L := (ContinuousLinearMap.snd ℝ E M).comp (fderiv ℝ g u)
  have hu : IsUnit L.toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have hon : Function.Surjective L := by
    obtain ⟨e,he'⟩ := hu
    intro y
    refine ⟨(↑e⁻¹ : M →ₗ[ℝ] M) y, ?_⟩
    change L.toLinearMap _ = y
    rw [← he']
    exact DFunLike.congr_fun (Units.mul_inv e) y
  apply hc.2.2
  intro y
  obtain ⟨b,hb⟩ := hc.2.1 y
  obtain ⟨v,hv⟩ := hon b.2
  have eq : (b - fderiv ℝ g u v).2 = 0 := sub_eq_zero.mpr hv.symm
  refine ⟨(b - fderiv ℝ g u v).1, ?_⟩
  dsimp only
  rw [← eq, Prod.mk.eta, map_sub, hzero, hb, sub_zero]

variable [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [Measure.IsAddHaarMeasure μ]

/-- One local inverse chart for the incidence. -/
private theorem local_chart {f : E × M → E} (hf : ContDiff ℝ 1 f)
    {z : E × M} (hc : Critical f z) :
    ∃ s ∈ 𝓝 z, μ (Prod.snd '' (s ∩ {w | Critical f w})) = 0 := by
  obtain ⟨R,hR⟩ := complete _ hc.2.1
  let G (w : E × M) := (f w,R w)
  let A : (E × M) ≃L[ℝ] (E × M) :=
    (LinearEquiv.ofBijective ((fderiv ℝ f z).prod R).toLinearMap hR).toContinuousLinearEquiv
  have hd : HasFDerivAt G (A : E × M →L[ℝ] E × M) z :=
    ((hf.differentiable le_rfl z).hasFDerivAt.prodMk R.hasFDerivAt)
  have hG : ContDiffAt ℝ 1 G z := hf.contDiffAt.prodMk R.contDiff.contDiffAt
  let e := hG.toOpenPartialHomeomorph G hd le_rfl
  have hm : z ∈ e.source := hG.mem_toOpenPartialHomeomorph_source hd le_rfl
  have hdiff : ContDiffAt ℝ 1 e.symm (G z) := hG.to_localInverse hd le_rfl
  let g (t : M) := e.symm (0,t)
  have ht : ∀ᶠ w in 𝓝 z, w ∈ e.source ∧ ContDiffAt ℝ 1 e.symm (G w) := by
    exact (e.open_source.eventually_mem hm).and
      (hG.continuousAt.eventually (hdiff.eventually (by simp)))
  let U := {w | w ∈ e.source ∧ ContDiffAt ℝ 1 e.symm (G w)}
  let S := {u | DifferentiableAt ℝ g u ∧ (f ∘ g) =ᶠ[𝓝 u] (fun _ => 0) ∧ Critical f (g u)}
  let j (u : M) := (g u).2
  have hz : μ (j '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fderiv ℝ j)
    · intro u hu
      exact hu.1.snd.hasFDerivAt.hasFDerivWithinAt
    · intro u hu
      exact projected_critical (hf.differentiable le_rfl _) hu.1 hu.2.1 hu.2.2
  refine ⟨U,ht,measure_mono_null ?_ hz⟩
  rintro _ ⟨w,⟨⟨hw,hdw⟩,hcw⟩,rfl⟩
  have ew : (0,R w) = G w := Prod.ext hcw.1.symm rfl
  have hg : g (R w) = w := by
    unfold g
    rw [ew]
    exact e.left_inv hw
  refine ⟨R w,⟨?_,?_,by rwa [hg]⟩,congrArg Prod.snd hg⟩
  · rw [← ew] at hdw
    exact (hdw.differentiableAt le_rfl).comp (R w)
      (show DifferentiableAt ℝ (fun t : M => ((0 : E),t)) (R w) by fun_prop)
  · have hw' : (0,R w) ∈ e.target := ew.symm ▸ e.map_source hw
    have hcont : ContinuousAt (fun t : M => ((0 : E),t)) (R w) := by fun_prop
    filter_upwards [hcont.eventually (e.open_target.eventually_mem hw')] with t ht'
    exact congrArg Prod.fst (e.right_inv ht')

/-- For almost every parameter, every zero at which the total derivative
is onto is already regular in the unknowns alone. -/
theorem parametric {f : E × M → E} (hf : ContDiff ℝ 1 f) :
    μ (Prod.snd '' {z | Critical f z}) = 0 := by
  let Z := {z | Critical f z}
  choose U hU hzero using fun z (hz : z ∈ Z) => local_chart μ hf hz
  obtain ⟨s,hs,hcover⟩ := (IsLindelof.of_coe (s := Z)).elim_nhds_subcover' U hU
  have hn : μ (⋃ z ∈ s, Prod.snd '' (U z z.2 ∩ Z)) = 0 :=
    (measure_biUnion_null_iff hs).mpr (fun z _ => hzero z z.2)
  apply measure_mono_null _ hn
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨z,hz,hm⟩ := mem_iUnion₂.mp (hcover hw)
  exact mem_iUnion₂.mpr ⟨z,hz,w,⟨hm,hw⟩,rfl⟩

end TernarySextic.RegularValue
