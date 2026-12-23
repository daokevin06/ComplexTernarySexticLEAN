import TernarySextic.Complex.Eigen
import TernarySextic.Complex.Reduced

/-!
# Pointwise generation of apolar eigensections

The fiber of the quotient bundle at p is represented by directions modulo
the span of p. The obstruction to generation is a linear form L vanishing
at p such that L times a lift of p³ belongs to the linear multiples of the
middle kernel. This criterion also applies to singular middle maps.
-/

noncomputable section
namespace TernarySextic.Cpx

set_option maxHeartbeats 800000

private theorem sum_axes {n : ℕ} (v : Fin n → ℂ) :
    ∑ i, v i • (Pi.single i (1 : ℂ) : Fin n → ℂ) = v := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem dual_cubic (φ : Module.Dual ℂ CubicCoords) :
    ∃ q, pairCubic q = φ := by
  refine ⟨fun i => φ (Pi.single i 1), ?_⟩
  apply LinearMap.ext
  intro v
  change (∑ i, v i * φ (Pi.single i 1)) = φ v
  conv_rhs => rw [← sum_axes v, map_sum]
  simp only [map_smul, smul_eq_mul]

private theorem pair_axis (j : Fin 10) (v : CubicCoords) :
    pairCubic (Pi.single j 1) v = v j := by
  change (∑ i, v i * (Pi.single j (1 : ℂ) : CubicCoords) i) = v j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem kernel_of_annihilation {F : Poly} (hf : F.IsHomogeneous 6)
    {q : CubicCoords} (h : ∀ r, pairCubic q (middle F r) = 0) :
    middle F q = 0 := by
  funext j
  rw [← pair_axis j (middle F q), pair_middle hf]
  exact h _

/-- At a common zero of the kernel, p³ has a preimage under the middle map. -/
theorem middle_lift_at_base {F : Poly} (hf : F.IsHomogeneous 6) {p : Directions}
    (hb : ∀ r, middle F r = 0 → cubicEval (p 0) (p 1) (p 2) r = 0) :
    ∃ q, middle F q = cubicValues (p 0) (p 1) (p 2) := by
  change cubicValues (p 0) (p 1) (p 2) ∈ LinearMap.range (middle F)
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  obtain ⟨q,rfl⟩ := dual_cubic φ
  apply hb
  apply kernel_of_annihilation hf
  intro r
  exact (Submodule.mem_dualAnnihilator _).mp hφ _ ⟨r,rfl⟩

/-- Away from the base, changing the three cubic lifts independently gives
all values even before taking the quotient. -/
theorem gradient_lift_off_base {F : Poly} {p : Directions} {q : CubicCoords}
    (hk : middle F q = 0) (hn : cubicEval (p 0) (p 1) (p 2) q ≠ 0)
    (v : Directions) : ∃ P ∈ gradientLifts F, eigenEval p P = v := by
  let c := cubicEval (p 0) (p 1) (p 2) q
  let P := (evDir v).smulRight (c⁻¹ • q)
  refine ⟨P,?_,?_⟩
  · have e : (middle F).comp P = 0 := by
      apply LinearMap.ext
      intro a
      change middle F (evDir v a • c⁻¹ • q) = 0
      rw [map_smul, map_smul, hk, smul_zero, smul_zero]
    change (middle F).comp P ∈ Submodule.span ℂ (Set.range fourthPower)
    rw [e]
    exact Submodule.zero_mem _
  · funext i
    change cubicEval (p 0) (p 1) (p 2) (evDir v (Pi.single i 1) • c⁻¹ • q) = v i
    rw [evDir_single, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change v i * (c⁻¹ * c) = v i
    rw [inv_mul_cancel₀ hn, mul_one]

private def column (i : Fin 3) : CubicCoords →ₗ[ℂ] QuarticColumns where
  toFun q := (LinearMap.proj i : Directions →ₗ[ℂ] ℂ).smulRight q
  map_add' := by
    intro q r
    apply LinearMap.ext
    intro a
    exact smul_add (a i) q r
  map_smul' := by
    intro c q
    apply LinearMap.ext
    intro a
    exact smul_comm (a i) c q

private theorem column_sum (W : QuarticColumns) :
    ∑ i, column i (W (Pi.single i 1)) = W := by
  apply LinearMap.ext
  intro a
  rw [LinearMap.sum_apply]
  change (∑ i, a i • W (Pi.single i 1)) = W a
  conv_rhs => rw [← sum_axes a, map_sum]
  simp only [map_smul]

private def middlePost (F : Poly) : QuarticColumns →ₗ[ℂ] QuarticColumns where
  toFun P := (middle F).comp P
  map_add' := by
    intro P Q
    rw [LinearMap.comp_add]
  map_smul' := by
    intro c P
    apply LinearMap.ext
    intro a
    simp

private theorem column_middle (F : Poly) (i : Fin 3) (q : CubicCoords) :
    middlePost F (column i q) = column i (middle F q) := by
  apply LinearMap.ext
  intro a
  exact map_smul (middle F) (a i) q

def quarticProduct (q : CubicCoords) (L : Directions) :
    Module.Dual ℂ QuarticColumns where
  toFun W := pairCubic q (W L)
  map_add' := by
    intros
    simp
  map_smul' := by
    intros
    simp

theorem quarticProduct_eval (q : CubicCoords) (L w : Directions) :
    quarticProduct q L (fourthPower w) =
      evDir w L * cubicEval (w 0) (w 1) (w 2) q := by
  change pairCubic q (evDir w L • cubicValues (w 0) (w 1) (w 2)) = _
  rw [map_smul, smul_eq_mul, pair_power]

private theorem quarticProduct_middle {F : Poly} (hf : F.IsHomogeneous 6)
    {p : Directions} {q : CubicCoords}
    (hq : middle F q = cubicValues (p 0) (p 1) (p 2)) (L : Directions)
    (P : QuarticColumns) :
    quarticProduct q L (middlePost F P) = cubicEval (p 0) (p 1) (p 2) (P L) := by
  change pairCubic q (middle F (P L)) = _
  rw [pair_middle hf, hq, pair_power]

/-- Pointwise polynomial identity expressing Lq in the linear multiples
of the cubic annihilators. -/
def KernelMultiple (F : Poly) (q : CubicCoords) (L : Directions) : Prop :=
  ∃ U : Fin 3 → CubicCoords, (∀ i, middle F (U i) = 0) ∧
    ∀ w : Directions, evDir w L * cubicEval (w 0) (w 1) (w 2) q =
      ∑ i, w i * cubicEval (w 0) (w 1) (w 2) (U i)

/-- A functional killing all permissible quartics is, on pure powers,
a sum of linear multiples of the cubic annihilators. -/
theorem generated_of_dual {F : Poly} (hf : F.IsHomogeneous 6)
    (φ : Module.Dual ℂ QuarticColumns)
    (hφ : ∀ P ∈ gradientLifts F, φ ((middle F).comp P) = 0) :
    ∃ U : Fin 3 → CubicCoords, (∀ i, middle F (U i) = 0) ∧
      ∀ w : Directions, φ (fourthPower w) =
        ∑ i, w i * cubicEval (w 0) (w 1) (w 2) (U i) := by
  have h : φ ∈
      (Submodule.span ℂ (Set.range fourthPower) ⊓ LinearMap.range (middlePost F)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨ha,P,rfl⟩
    exact hφ P ha
  rw [Subspace.dualAnnihilator_inf_eq, Submodule.mem_sup] at h
  obtain ⟨f,hf₀,g,hg₀,he⟩ := h
  rw [Submodule.mem_dualAnnihilator] at hf₀ hg₀
  choose U hU using fun i => dual_cubic (g.comp (column i))
  refine ⟨U,?_,?_⟩
  · intro i
    apply kernel_of_annihilation hf
    intro r
    rw [hU, LinearMap.comp_apply]
    exact hg₀ _ ⟨column i r, column_middle F i r⟩
  · intro w
    rw [← he, LinearMap.add_apply,
      hf₀ _ (Submodule.subset_span (Set.mem_range_self w)), zero_add]
    conv_lhs => rw [← column_sum (fourthPower w), map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change g.comp (column i) (fourthPower w (Pi.single i 1)) = _
    rw [← hU]
    exact quarticProduct_eval (U i) (Pi.single i 1) w |>.trans
      (by rw [evDir_single])

/-- The dual obstruction at a base point, with no restriction on kernel dimension. -/
theorem gradient_obstruction_iff {F : Poly} (hf : F.IsHomogeneous 6)
    {p : Directions} {q : CubicCoords}
    (hq : middle F q = cubicValues (p 0) (p 1) (p 2)) (L : Directions) :
    (∀ P ∈ gradientLifts F, cubicEval (p 0) (p 1) (p 2) (P L) = 0) ↔
      KernelMultiple F q L := by
  constructor
  · intro h
    obtain ⟨U,hU,e⟩ := generated_of_dual hf (quarticProduct q L) (by
      intro P hP
      exact (quarticProduct_middle hf hq L P).trans (h P hP))
    refine ⟨U,hU,?_⟩
    intro w
    rw [← quarticProduct_eval, e]
  · rintro ⟨U,hU,e⟩ P hP
    let g : Module.Dual ℂ QuarticColumns :=
      ∑ i, quarticProduct (U i) (Pi.single i 1)
    have hin : Submodule.span ℂ (Set.range fourthPower) ≤
        LinearMap.ker (quarticProduct q L - g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,rfl⟩
      change fourthPower w ∈ LinearMap.ker (quarticProduct q L - g)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      simp only [g, LinearMap.sum_apply, quarticProduct_eval, evDir_single, e]
    have he := hin (show middlePost F P ∈ Submodule.span ℂ (Set.range fourthPower) from hP)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
      quarticProduct_middle hf hq] at he
    rw [he]
    simp only [g, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    change pairCubic (U i) (middle F (P (Pi.single i 1))) = 0
    rw [pair_middle hf, hU, map_zero]

private theorem dual_dir (φ : Module.Dual ℂ Directions) : ∃ L, evDir L = φ := by
  refine ⟨![φ ![1,0,0], φ ![0,1,0], φ ![0,0,1]], ?_⟩
  apply LinearMap.ext
  intro v
  exact (CubicReduction.form_expansion φ v).symm

theorem eigenEval_pair (p L : Directions) (P : QuarticColumns) :
    evDir L (eigenEval p P) = cubicEval (p 0) (p 1) (p 2) (P L) := by
  let φ := (cubicEval (p 0) (p 1) (p 2)).comp P
  have e (i : Fin 3) : eigenEval p P i = φ (Pi.single i 1) := rfl
  have h := congrArg φ (sum_axes L)
  rw [map_sum] at h
  change eigenEval p P 0 * L 0 + eigenEval p P 1 * L 1 + eigenEval p P 2 * L 2 = φ L
  rw [← h]
  norm_num [e, Fin.sum_univ_succ]
  ring

/-- Every fiber class modulo p occurs as an evaluation. -/
def EigenGeneratedAt (F : Poly) (p : Directions) : Prop :=
  ∀ v : Directions, ∃ P ∈ gradientLifts F, ∃ c : ℂ, eigenEval p P + c • p = v

private theorem evDir_flip (L p : Directions) : evDir L p = evDir p L := by
  simp [evDir]
  ring

theorem eigenGeneratedAt_iff {F : Poly} (hf : F.IsHomogeneous 6)
    {p : Directions} {q : CubicCoords}
    (hq : middle F q = cubicValues (p 0) (p 1) (p 2)) :
    EigenGeneratedAt F p ↔ ∀ L : Directions, evDir p L = 0 → KernelMultiple F q L → L = 0 := by
  constructor
  · intro h L hL he
    funext i
    obtain ⟨P,hP,c,hc⟩ := h (Pi.single i 1)
    have e := congrArg (evDir L) hc
    rw [map_add, map_smul, evDir_flip L p, hL, smul_zero, add_zero, evDir_single,
      eigenEval_pair, (gradient_obstruction_iff hf hq L).mpr he P hP] at e
    exact e.symm
  · intro h v
    let S := (gradientLifts F).map (eigenEval p)
    let T := Submodule.span ℂ {p}
    have hv : v ∈ S ⊔ T := by
      rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
      intro φ hφ
      obtain ⟨L,rfl⟩ := dual_dir φ
      rw [Submodule.mem_dualAnnihilator] at hφ
      have hL : evDir p L = 0 := by
        rw [evDir_flip]
        exact hφ _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
      have he : KernelMultiple F q L := by
        apply (gradient_obstruction_iff hf hq L).mp
        intro P hP
        rw [← eigenEval_pair]
        exact hφ _ (Submodule.mem_sup_left ⟨P,hP,rfl⟩)
      rw [h L hL he, evDir_flip, map_zero]
    obtain ⟨_,⟨P,hP,rfl⟩,w,hw,e⟩ := Submodule.mem_sup.mp hv
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨P,hP,c,e⟩

/-- The only failures of generation occur at common zeros of the middle
kernel carrying a nonzero linear obstruction. -/
theorem eigen_not_generated_iff {F : Poly} (hf : F.IsHomogeneous 6) (p : Directions) :
    ¬EigenGeneratedAt F p ↔ ∃ q L, middle F q = cubicValues (p 0) (p 1) (p 2) ∧
      L ≠ 0 ∧ evDir p L = 0 ∧ KernelMultiple F q L := by
  constructor
  · intro h
    have hb : ∀ r, middle F r = 0 → cubicEval (p 0) (p 1) (p 2) r = 0 := by
      intro r hk
      by_contra hn
      apply h
      intro v
      obtain ⟨P,hP,e⟩ := gradient_lift_off_base hk hn v
      exact ⟨P,hP,0,by rw [zero_smul, add_zero, e]⟩
    obtain ⟨q,hq⟩ := middle_lift_at_base hf hb
    rw [eigenGeneratedAt_iff hf hq] at h
    push_neg at h
    obtain ⟨L,hL,he,hn⟩ := h
    exact ⟨q,L,hq,hn,hL,he⟩
  · rintro ⟨q,L,hq,hn,hL,he⟩ h
    exact hn ((eigenGeneratedAt_iff hf hq).mp h L hL he)

end TernarySextic.Cpx
