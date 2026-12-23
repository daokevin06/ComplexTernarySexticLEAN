import TernarySextic.Complex.EigenDerivative
import TernarySextic.Complex.EigenRank
import TernarySextic.Complex.EigenRegular

/-!
# Simultaneous avoidance at the exceptional fibers

In a finite-dimensional parameter space of lifts, sections avoiding
the non-base exceptional fibers form a dense open set. This avoidance
can be imposed while retaining a prescribed nonsingular first jet.
-/

noncomputable section
namespace TernarySextic.Cpx.EigenExceptional
open CubicReduction Set Filter
open scoped Topology

variable {n : ℕ} (K : (Fin n → ℂ) →ₗ[ℂ] QuarticColumns)

private def testAt (p L : Directions) : Module.Dual ℂ (Fin n → ℂ) where
  toFun a := value (K a L) p
  map_add' := by
    intros
    simp [value]
  map_smul' := by
    intros
    simp [value]

theorem cut_open {V : Set (Fin n → ℂ)} (hv : IsOpen V) (hne : V.Nonempty)
    (φ : Module.Dual ℂ (Fin n → ℂ)) {b : Fin n → ℂ} (hb : φ b ≠ 0) :
    (V ∩ {a | φ a ≠ 0}).Nonempty := by
  obtain ⟨a,ha⟩ := hne
  by_cases hz : φ a = 0
  · let g (t : ℂ) := a + t • b
    have hg : Continuous g := by
      unfold g
      fun_prop
    have h0 : g 0 ∈ V := by simpa [g] using ha
    have h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), g t ∈ V :=
      (hg.continuousAt.eventually (hv.eventually_mem h0)).filter_mono nhdsWithin_le_nhds
    have h' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
    obtain ⟨t,ht,hn⟩ := (h.and h').exists
    refine ⟨g t,ht,?_⟩
    change φ (a + t • b) ≠ 0
    rw [map_add,hz,zero_add,map_smul,smul_eq_mul]
    exact mul_ne_zero hn hb
  · exact ⟨a,ha,hz⟩

private theorem finite_cut {F : Poly} (hK : LinearMap.range K = gradientLifts F)
    {V : Set (Fin n → ℂ)} (hv : IsOpen V) (hne : V.Nonempty)
    {s : Set Directions} (hs : s.Finite) :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧
      ∀ a ∈ W, ∀ t ∈ s, NonvanishingAt F t →
        ∃ L, evDir t L = 0 ∧ value (K a L) t ≠ 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨V,hv,hne,Subset.rfl,by simp⟩
  | @insert t s hts hs ih =>
    obtain ⟨U,hu,hn,hle,he⟩ := ih
    by_cases h : NonvanishingAt F t
    · obtain ⟨P,hP,L,hL,hz⟩ := h
      rw [← hK] at hP
      obtain ⟨b,rfl⟩ := hP
      let φ := testAt K t L
      have hh : IsOpen {a | φ a ≠ 0} :=
        isOpen_ne_fun φ.toContinuousLinearMap.continuous continuous_const
      refine ⟨_,hu.inter hh,cut_open hu hn φ (b := b) hz,fun _ ha => hle ha.1,?_⟩
      intro a ha u hU h'
      rcases Set.mem_insert_iff.mp hU with rfl | hU
      · exact ⟨L,hL,ha.2⟩
      · exact he a ha.1 u hU h'
    · refine ⟨U,hu,hn,hle,?_⟩
      intro a ha u hU h'
      rcases Set.mem_insert_iff.mp hU with rfl | hU
      · exact (h h').elim
      · exact he a ha u hU h'

theorem value_smul (q : CubicCoords) (t : Directions) (c : ℂ) :
    value q (c • t) = c ^ 3 * value q t := by
  rw [value_sum,value_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [V_apply,V_apply]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem avoid_exceptions {F : Poly} (hK : LinearMap.range K = gradientLifts F)
    {V : Set (Fin n → ℂ)} (hv : IsOpen V) (hne : V.Nonempty)
    (hs : ∃ s : Set Directions, s.Finite ∧ ∀ t : Directions, t ≠ 0 → ¬ EigenGeneratedAt F t →
      ∃ u ∈ s, ∃ c : ℂ, t = c • u) :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧
      ∀ a ∈ W, ∀ t : Directions, t ≠ 0 → Eigenpoint (K a) t →
        NonvanishingAt F t → EigenGeneratedAt F t := by
  obtain ⟨s,hs,he⟩ := hs
  obtain ⟨W,hw,hn,hle,h⟩ := finite_cut K hK hv hne hs
  refine ⟨W,hw,hn,hle,?_⟩
  intro a ha t ht ht' hnv
  by_contra hbad
  obtain ⟨u,hu,c,rfl⟩ := he t ht hbad
  have hc : c ≠ 0 := by
    rintro rfl
    exact ht (zero_smul _ _)
  have ev (L : Directions) : evDir (c • u) L = c * evDir u L := by
    rw [flip, map_smul,smul_eq_mul,flip L u]
  have hnu : NonvanishingAt F u := by
    obtain ⟨P,hP,L,hL,hz⟩ := hnv
    rw [ev] at hL
    rw [value_smul] at hz
    exact ⟨P,hP,L,(mul_eq_zero.mp hL).resolve_left hc,right_ne_zero_of_mul hz⟩
  obtain ⟨L,hL,hz⟩ := h a ha u hu hnu
  obtain ⟨b,hb⟩ := ht'
  have e : value (K a L) (c • u) = b * evDir (c • u) L := hb L
  rw [value_smul,ev,hL,mul_zero,mul_zero] at e
  exact mul_ne_zero (pow_ne_zero 3 hc) hz e

private theorem jac_continuous (p Y L v : Directions) :
    Continuous (fun a => jac (K a) p Y L v) := by
  let φ : Module.Dual ℂ (Fin n → ℂ) :=
    ((2 : ℂ)⁻¹ • (testAt K (p+v) L - testAt K (p-v) L) - testAt K v L) -
      evDir v L • testAt K p Y
  have h : (fun a => jac (K a) p Y L v) = φ := by
    funext a
    rw [jac,pair_tangent]
    rfl
  rw [h]
  exact φ.toContinuousLinearMap.continuous

def NonsingularAt (P : QuarticColumns) (p : Directions) : Prop :=
  ∃ Y L M v w : Directions, evDir p Y = 1 ∧ evDir p L = 0 ∧ evDir p M = 0 ∧
    evDir v Y = 0 ∧ evDir w Y = 0 ∧
    jac P p Y L v * jac P p Y M w ≠ jac P p Y L w * jac P p Y M v

theorem transverse_open {F : Poly} (hK : LinearMap.range K = gradientLifts F)
    {p : Directions} (h : TransverseAt F p) :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧ W.Nonempty ∧ ∀ a ∈ W, NonsingularAt (K a) p := by
  obtain ⟨P,hP,Y,L,M,v,w,hY,hL,hM,hv,hw,hd⟩ := h
  rw [← hK] at hP
  obtain ⟨b,rfl⟩ := hP
  have ho := isOpen_ne_fun
    ((jac_continuous K p Y L v).mul (jac_continuous K p Y M w))
    ((jac_continuous K p Y L w).mul (jac_continuous K p Y M v))
  exact ⟨_,ho,⟨b,hd⟩,fun _ ha => ⟨Y,L,M,v,w,hY,hL,hM,hv,hw,ha⟩⟩


open MeasureTheory EigenRegular

/-- We can avoid all non-base exceptional fibers and impose both affine
regular-value conditions while staying in any nonempty open set. -/
theorem regular_choice {F : Poly} (hK : LinearMap.range K = gradientLifts F)
    {V : Set (Fin n → ℂ)} (hv : IsOpen V) (hne : V.Nonempty)
    (hs : ∃ s : Set Directions, s.Finite ∧ ∀ t : Directions, t ≠ 0 → ¬ EigenGeneratedAt F t →
      ∃ u ∈ s, ∃ c : ℂ, t = c • u) :
    ∃ a : Parameters n, a.1 ∈ V ∧
      ∀ t : Directions, t ≠ 0 → Eigenpoint (K a.1) t → NonvanishingAt F t →
        ∀ c : ℂ, c = 0 ∨ c = 1 → system K c (t,a) = 0 →
          Function.Surjective (fun v : Directions => fderiv ℝ (system K c) (t,a) (v,0)) := by
  obtain ⟨W,ho,⟨b,hb⟩,hle,he⟩ := avoid_exceptions K hK hv hne hs
  let U : Set (Parameters n) := Prod.fst ⁻¹' W
  have hU : IsOpen U := ho.preimage continuous_fst
  have ne : U.Nonempty := ⟨(b,0),hb⟩
  let μ : Measure (Parameters n) := Measure.addHaar
  have hpos := (hU.measure_pos μ ne).ne'
  have reg := (regular_ae K 0 hK μ).and (regular_ae K 1 hK μ)
  obtain ⟨a,ha,h₀,h₁⟩ := ((frequently_ae_mem_iff.mpr hpos).and_eventually reg).exists
  refine ⟨a,hle ha,?_⟩
  intro t ht hp hn c hc hz
  have h := he _ ha t ht hp hn
  rcases hc with rfl | rfl
  · exact h₀ t ht h hz
  · exact h₁ t ht h hz

end TernarySextic.Cpx.EigenExceptional
