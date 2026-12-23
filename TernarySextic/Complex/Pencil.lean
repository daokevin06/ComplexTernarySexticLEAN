import TernarySextic.Complex.Eigen
import TernarySextic.Complex.Reduction

/-!
# Pencils of nonreduced cubics

The repeated-line case of the sextic proof needs only binary discriminants.
If two repeated factors were independent, restrict to a plane on which
they are the two coordinates. The discriminant of the pencil would have
a nonzero coefficient. This avoids a generic smoothness argument here.
-/

noncomputable section
namespace TernarySextic.Cpx.CubicReduction
open MvPolynomial

set_option maxHeartbeats 1500000 in
theorem value_injective : Function.Injective value := by
  intro q r h
  have e (p : Point) := congrFun h p
  have h0 := e ![1,0,0]
  have h1 := e ![0,1,0]
  have h2 := e ![0,0,1]
  have h3 := e ![1,1,0]
  have h4 := e ![1,-1,0]
  have h5 := e ![1,0,1]
  have h6 := e ![1,0,-1]
  have h7 := e ![0,1,1]
  have h8 := e ![0,1,-1]
  have h9 := e ![1,1,1]
  have third (x y z : ℂ) : ![x,y,z] 2 = z := rfl
  norm_num [third, value_sum, V_apply, cubicAxes, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  funext i
  fin_cases i
  · linear_combination (norm := ring!) h0
  · linear_combination (norm := ring!) -h1 + h3 / 2 - h4 / 2
  · linear_combination (norm := ring!) -h2 + h5 / 2 - h6 / 2
  · linear_combination (norm := ring!) -h0 + h3 / 2 + h4 / 2
  · linear_combination (norm := ring!) h0 + h1 + h2 - h3 - h5 - h7 + h9
  · linear_combination (norm := ring!) -h0 + h5 / 2 + h6 / 2
  · linear_combination (norm := ring!) h1
  · linear_combination (norm := ring!) -h2 + h7 / 2 - h8 / 2
  · linear_combination (norm := ring!) -h1 + h7 / 2 + h8 / 2
  · linear_combination (norm := ring!) h2

theorem cubicTest_ne {q : CubicCoords} (hq : q ≠ 0) : cubicTest q ≠ 0 := by
  intro h
  apply hq
  apply value_injective
  funext p
  simp only [value, ← eval_cubicTest q p, h, map_zero]

/-- Two nonzero cubics are simultaneously nonzero at some point. -/
theorem common_point {q r : CubicCoords} (hq : q ≠ 0) (hr : r ≠ 0) :
    ∃ p, value q p ≠ 0 ∧ value r p ≠ 0 := by
  have h := mul_ne_zero (cubicTest_ne hq) (cubicTest_ne hr)
  rw [Ne, MvPolynomial.funext_iff] at h
  push_neg at h
  obtain ⟨p,hp⟩ := h
  rw [map_mul, eval_cubicTest, eval_cubicTest, map_zero] at hp
  exact ⟨p, left_ne_zero_of_mul hp, right_ne_zero_of_mul hp⟩

set_option maxHeartbeats 1000000 in
private theorem binary_pencil {a b c d : ℂ}
    (h : ∀ t : ℂ, discr a b (t*c) (t*d) = 0) :
    (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0) := by
  unfold discr at h
  have e₁ : b^3*d = 0 := by
    linear_combination (h 2 - h (-2) - 8 * h 1 + 8 * h (-1)) / 48
  have e₂ : b^2*c^2 - 27*a^2*d^2 + 18*a*b*c*d = 0 := by
    linear_combination (h 1 + h (-1)) / 2
  have e₃ : a*c^3 = 0 := by
    linear_combination (2 * h 1 - 2 * h (-1) - h 2 + h (-2)) / 48
  rcases mul_eq_zero.mp e₁ with hb | hd <;> rcases mul_eq_zero.mp e₃ with ha | hc
  · exact Or.inl ⟨ha, pow_eq_zero hb⟩
  · have hb' := pow_eq_zero hb
    have hc' := pow_eq_zero hc
    simp [hb',hc'] at e₂
    exact e₂.imp (fun h => ⟨h,hb'⟩) (fun h => ⟨hc',h⟩)
  · simp [ha,hd] at e₂
    exact e₂.imp (fun h => ⟨ha,h⟩) (fun h => ⟨h,hd⟩)
  · exact Or.inr ⟨pow_eq_zero hc,hd⟩

private theorem part_linear (q r : CubicCoords) (t : ℂ) (X Y : Point) :
    part (value (q + t • r)) X Y = part (value q) X Y + t * part (value r) X Y := by
  simp only [part, value, map_add, map_smul, smul_eq_mul]
  ring

private theorem pencil_restriction {q r : CubicCoords} {L M A B : Form}
    (hq : ∀ p, value q p = L p ^ 2 * M p)
    (hr : ∀ p, value r p = A p ^ 2 * B p)
    (h : ∀ (t : ℂ) (Y X : Point), discr (value (q + t • r) Y) (part (value (q + t • r)) Y X)
      (part (value (q + t • r)) X Y) (value (q + t • r) X) = 0)
    {X Y : Point} (hx : L X = 0) (hy : A Y = 0) :
    (L Y ^ 2 * M Y = 0 ∧ L Y ^ 2 * M X = 0) ∨
    (A X ^ 2 * B Y = 0 ∧ A X ^ 2 * B X = 0) := by
  apply binary_pencil
  intro t
  have v (p : Point) : value (q + t • r) p = value q p + t * value r p := by
    simp only [value, map_add, map_smul, smul_eq_mul]
  simpa only [v, part_linear, part_product hq, part_product hr, hq, hr, hx, hy,
    zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, zero_add, add_zero] using h t Y X

/-- Independent repeated factors would give a binary pencil with
discriminant identically zero and both end members nonzero. -/
theorem same_repeated_factor {q r : CubicCoords} {L M A B : Form}
    (hq : ∀ p, value q p = L p ^ 2 * M p)
    (hr : ∀ p, value r p = A p ^ 2 * B p)
    (h : ∀ (t : ℂ) (Y X : Point), discr (value (q + t • r) Y) (part (value (q + t • r)) Y X)
      (part (value (q + t • r)) X Y) (value (q + t • r) X) = 0)
    {v : Point} (hv : value q v ≠ 0) (hw : value r v ≠ 0) :
    ∃ c : ℂ, A = c • L := by
  rw [hq] at hv
  rw [hr] at hw
  have hl : L v ≠ 0 := fun e => hv (by simp [e])
  have hk (X : Point) (hx : L X = 0) : A X = 0 := by
    by_contra ha
    let Y := v - (A v / A X) • X
    have hy : A Y = 0 := by simp [Y, div_mul_cancel₀ _ ha]
    have hn : L Y ≠ 0 := by simpa [Y,hx] using hl
    have claim (C : Form) (h₁ : C Y = 0) (h₂ : C X = 0) : C v = 0 := by
      simpa [Y,h₂] using h₁
    rcases pencil_restriction hq hr h hx hy with ⟨e,f⟩ | ⟨e,f⟩
    · simp [hn] at e f
      exact right_ne_zero_of_mul hv (claim M e f)
    · simp [ha] at e f
      exact right_ne_zero_of_mul hw (claim B e f)
  refine ⟨A v / L v, LinearMap.ext fun p => ?_⟩
  have e := hk (p - (L p / L v) • v) (by simp [div_mul_cancel₀ _ hl])
  simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at e
  rw [e, LinearMap.smul_apply, smul_eq_mul]
  ring

def coefficients (L : Form) : Directions := ![L ![1,0,0],L ![0,1,0],L ![0,0,1]]

theorem ev_coefficients (L : Form) (p : Point) : evDir p (coefficients L) = L p := by
  rw [form_expansion L p]
  change L ![1,0,0] * p 0 + L ![0,1,0] * p 1 + L ![0,0,1] * p 2 = _
  ring

def square (L : Form) : QuadCoords :=
  let a := coefficients L
  ![a 0^2, 2*a 0*a 1, 2*a 0*a 2, a 1^2, 2*a 1*a 2, a 2^2]

theorem eval_square (L : Form) (p : Point) :
    quadEval (square L) (p 0) (p 1) (p 2) = L p ^ 2 := by
  rw [← ev_coefficients L p]
  let a := coefficients L
  change a 0^2 * p 0^2 + 2*a 0*a 1 * p 0 * p 1 + 2*a 0*a 2 * p 0 * p 2 +
    a 1^2 * p 1^2 + 2*a 1*a 2 * p 1 * p 2 + a 2^2 * p 2^2 =
    (a 0*p 0 + a 1*p 1 + a 2*p 2)^2
  ring

/-- Nonreduced systems have a common double line. -/
theorem fixed_double_line {K : Submodule ℂ CubicCoords} (hk : K ≠ ⊥)
    (h : ∀ q ∈ K, RepeatedLine q) :
    ∃ L : Form, square L ≠ 0 ∧ K ≤ LinearMap.range (timesQuad (square L)) := by
  obtain ⟨q,hq,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨L,M,hm⟩ := h q hq
  refine ⟨L, ?_, ?_⟩
  · obtain ⟨v,hv,_⟩ := common_point hne hne
    intro he
    rw [hm, ← eval_square, he] at hv
    simp [quadEval] at hv
  intro r hr
  by_cases hn : r = 0
  · rw [hn]
    exact Submodule.zero_mem _
  obtain ⟨A,B,hb⟩ := h r hr
  obtain ⟨v,hv,hw⟩ := common_point hne hn
  obtain ⟨c,rfl⟩ := same_repeated_factor hm hb (by
    intro t Y X
    obtain ⟨U,W,he⟩ := h _ (K.add_mem hq (K.smul_mem t hr))
    exact discr_zero he Y X) hv hw
  refine ⟨coefficients (c^2 • B), value_injective ?_⟩
  funext p
  rw [hb]
  unfold value
  rw [eval_times_quad _ _ p, eval_square, ev_coefficients]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  ring

/-- In corank two the residual linear forms through the fixed factor
are precisely the forms vanishing at a single point. -/
theorem residual_pencil {F : Poly} (hi : Function.Injective (quarticContraction F))
    {u : QuadCoords} (hu : u ≠ 0)
    (hk : LinearMap.ker (middle F) ≤ LinearMap.range (timesQuad u))
    (hd : 2 ≤ Module.finrank ℂ (LinearMap.ker (middle F))) :
    ∃ p : Directions, p ≠ 0 ∧ LinearMap.ker (middle F) =
      (LinearMap.ker (evDir p)).map (timesQuad u) ∧ MiddleRank F = 8 := by
  have hn : quarticContraction F u ≠ 0 := by
    intro e
    exact hu (hi (e.trans (map_zero _).symm))
  obtain ⟨a,ha⟩ : ∃ a, quarticContraction F u a ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ext h)
  obtain ⟨i,hi'⟩ : ∃ i, quarticContraction F u a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  let L : Form := (LinearMap.proj i).comp (quarticContraction F u)
  let p := coefficients L
  have he (b : Directions) : evDir p b = quarticContraction F u b i := by
    change evDir (coefficients L) b = L b
    rw [← ev_coefficients L b]
    simp [evDir,mul_comm]
  have hp : p ≠ 0 := by
    intro e
    rw [← he, e] at hi'
    simp [evDir] at hi'
  let W := (LinearMap.ker (evDir p)).map (timesQuad u)
  have hsub : LinearMap.ker (middle F) ≤ W := by
    intro r hr
    obtain ⟨b,rfl⟩ := hk hr
    refine ⟨b, LinearMap.mem_ker.mpr ?_, rfl⟩
    rw [he]
    exact congrFun (LinearMap.mem_ker.mp hr) i
  have hlt : W < LinearMap.range (timesQuad u) := by
    refine lt_of_le_of_ne ?_ ?_
    · rintro _ ⟨b,_,rfl⟩
      exact ⟨b,rfl⟩
    intro h
    have hm : timesQuad u a ∈ W := by
      rw [h]
      exact ⟨a,rfl⟩
    obtain ⟨b,hb,e⟩ := hm
    obtain rfl := timesQuad_injective hu e
    exact hi' ((he _).symm.trans (LinearMap.mem_ker.mp hb))
  have hw := Submodule.finrank_lt_finrank_of_lt hlt
  rw [LinearMap.finrank_range_of_inj (timesQuad_injective hu),
      show Module.finrank ℂ Directions = 3 by simp [Directions]] at hw
  have heq : LinearMap.ker (middle F) = W := by
    by_contra h
    have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hsub h)
    omega
  refine ⟨p,hp,heq,?_⟩
  have hm := (middle F).finrank_range_add_finrank_ker
  rw [show Module.finrank ℂ CubicCoords = 10 by simp [CubicCoords]] at hm
  unfold MiddleRank
  rw [← heq] at hw
  omega

end TernarySextic.Cpx.CubicReduction
