import TernarySextic.Complex.EigenVertex

/-!
# First derivatives at the vertex of a repeated pencil

On the affine chart Y(t) = 1 use the representative P(t) − Y(P(t))t.
For L(p) = 0 the derivative paired against L is the linear coefficient
of P(L) minus L(v) times the value of P(Y) at p.
-/

noncomputable section
namespace TernarySextic.Cpx.EigenExceptional
open CubicReduction QuarticBase

set_option maxHeartbeats 1000000

def jac (P : QuarticColumns) (p Y L v : Directions) : ℂ :=
  pairCubic (P L) (tangent p v) - evDir v L * value (P Y) p

def TransverseAt (F : Poly) (p : Directions) : Prop :=
  ∃ P ∈ gradientLifts F, ∃ Y L M v w : Directions,
    evDir p Y = 1 ∧ evDir p L = 0 ∧ evDir p M = 0 ∧
    evDir v Y = 0 ∧ evDir w Y = 0 ∧
    jac P p Y L v * jac P p Y M w ≠ jac P p Y L w * jac P p Y M v

theorem pair_tangent (q : CubicCoords) (p v : Directions) :
    pairCubic q (tangent p v) = part (value q) p v := by
  simp only [tangent, V, map_sub, map_smul, smul_eq_mul, pair_power, part, value]

theorem quad_tangent (u : QuadCoords) {p L : Directions} (hL : evDir p L = 0)
    (v : Directions) : pairCubic (timesQuad u L) (tangent p v) = quadValue p u * evDir v L := by
  have hv (w : Directions) : value (timesQuad u L) w = quadValue w u * evDir L w := by
    rw [flip]
    exact eval_times_quad u L w
  have e : quadValue (p+v) u + quadValue (p-v) u = 2 * (quadValue p u + quadValue v u) := by
    simp [quadValue, quadEval]
    ring
  rw [pair_tangent, part, hv, hv, hv, map_add, map_sub, flip L p, hL, flip L v]
  linear_combination (evDir v L / 2) * e

theorem common_kernel (A B : Form) : ∃ v : Directions, v ≠ 0 ∧ A v = 0 ∧ B v = 0 := by
  let T := A.prod B
  have hn : LinearMap.ker T ≠ ⊥ := by
    intro h
    have he := T.finrank_range_add_finrank_ker
    have hle := (LinearMap.range T).finrank_le
    rw [h] at he
    simp [Module.finrank_prod] at he hle
    omega
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hh : (A v,B v) = (0,0) := LinearMap.mem_ker.mp hv
  exact ⟨v,hne,congrArg Prod.fst hh,congrArg Prod.snd hh⟩

theorem normalize_test {p Y v : Directions} (hv : v ≠ 0)
    (hY : evDir p Y = 1) (hy : evDir v Y = 0) :
    ∃ L, evDir p L = 0 ∧ evDir v L = 1 := by
  obtain ⟨a,ha⟩ := unit_vector (form_ne hv)
  refine ⟨a - evDir p a • Y,?_,?_⟩
  · rw [map_sub,map_smul,smul_eq_mul,hY,mul_one,sub_self]
  · rw [map_sub,map_smul,ha,hy,smul_zero,sub_zero]

private theorem lift_tangent {F : Poly} (hf : F.IsHomogeneous 6)
    {X : Form} {p : Directions} (hx : X p = 0)
    (hk : LinearMap.ker (middle F) =
      (LinearMap.ker (evDir p)).map (timesQuad (square X))) (v : Directions) :
    ∃ q, middle F q = tangent p v := by
  change tangent p v ∈ LinearMap.range (middle F)
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  obtain ⟨q,rfl⟩ := dual_cubic φ
  have hm : q ∈ LinearMap.ker (middle F) :=
    kernel_of_annihilation hf fun r =>
      (Submodule.mem_dualAnnihilator _).mp hφ _ ⟨r,rfl⟩
  rw [hk] at hm
  obtain ⟨a,ha,rfl⟩ := hm
  rw [quad_tangent _ (LinearMap.mem_ker.mp ha)]
  change quadEval (square X) (p 0) (p 1) (p 2) * _ = 0
  rw [eval_square,hx]
  simp

private theorem sum_product (w : Directions) (b : Fin 3 → Directions) :
    quadValue w (∑ i, product₂ (Pi.single i 1) (b i)) = ∑ i, w i * evDir w (b i) := by
  simp only [map_sum, quadValue_product, evDir_single]

private theorem jac_lift {F : Poly} (hf : F.IsHomogeneous 6)
    {X : Form} {p Y L v : Directions} {d : ℂ} (hx : X p = 0)
    (hY : evDir p Y = 1) (hd : d ≠ 0)
    (hpure : quarticContraction F (square X) = d • fourthPower p)
    (hk : LinearMap.ker (middle F) =
      (LinearMap.ker (evDir p)).map (timesQuad (square X)))
    (hj : ∀ P ∈ gradientLifts F, jac P p Y L v = 0) :
    ∃ (q : CubicCoords) (b : Fin 3 → Directions),
      middle F q = tangent p v ∧
      (∑ i, p i * evDir p (b i)) = evDir v L * d⁻¹ ∧
      ∀ w : Directions, evDir L w * value q w = X w ^ 2 * quad (fun i => evDir (b i)) w := by
  obtain ⟨q,hq⟩ := lift_tangent hf hx hk v
  let k := evDir v L * d⁻¹
  let r := timesQuad (square X) Y
  have hr : middle F r = d • V p := by
    have e := LinearMap.congr_fun hpure Y
    change middle F r = d • (evDir p Y • V p) at e
    rwa [hY,one_smul] at e
  let φ := quarticProduct q L - k • quarticProduct r Y
  have hφ (P : QuarticColumns) (hP : P ∈ gradientLifts F) :
      φ ((middle F).comp P) = 0 := by
    change pairCubic q (middle F (P L)) - k * pairCubic r (middle F (P Y)) = 0
    rw [pair_middle hf q, pair_middle hf r, hq, hr, map_smul, smul_eq_mul]
    change _ - (evDir v L * d⁻¹) * (d * value (P Y) p) = 0
    rw [mul_assoc, inv_mul_cancel_left₀ hd]
    exact hj P hP
  obtain ⟨U,hU,e⟩ := generated_of_dual hf φ hφ
  have hu (i : Fin 3) : ∃ a, evDir p a = 0 ∧ timesQuad (square X) a = U i := by
    have hi : U i ∈ LinearMap.ker (middle F) := hU i
    rw [hk] at hi
    exact hi
  choose a hz ha using hu
  let b (i : Fin 3) := a i + (k * Y i) • Y
  have hb (w : Directions) :
      (∑ i, w i * evDir w (b i)) = (∑ i, w i * evDir w (a i)) + k * evDir w Y ^ 2 := by
    have hw : (∑ i, w i * Y i) = evDir w Y := by
      norm_num [Fin.sum_univ_succ,evDir]
      ring
    calc
      _ = ∑ i, (w i * evDir w (a i) + k * (w i * Y i) * evDir w Y) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold b
        rw [map_add,map_smul,smul_eq_mul]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw]
        ring
  refine ⟨q,b,hq,?_,?_⟩
  · rw [hb,hY]
    simp [hz,k]
  · intro w
    have hw := e w
    simp only [φ,r,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      quarticProduct_eval, eval_times_quad, eval_square, ← ha] at hw
    rw [flip L,quad]
    have hflip (i) := flip (b i) w
    simp_rw [hflip]
    rw [hb]
    have rhs :
        (∑ i, w i * (X w ^ 2 * evDir w (a i))) =
          X w ^ 2 * ∑ i, w i * evDir w (a i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring
    rw [rhs] at hw
    unfold value
    linear_combination hw

private theorem transverse_other_row {F : Poly} (hf : F.IsHomogeneous 6)
    {X : Form} {p Y L v : Directions} {d : ℂ} (hx : X p = 0)
    (hY : evDir p Y = 1) (hd : d ≠ 0)
    (hpure : quarticContraction F (square X) = d • fourthPower p)
    (hk : LinearMap.ker (middle F) =
      (LinearMap.ker (evDir p)).map (timesQuad (square X)))
    (hL : L ≠ 0) (hX : ¬ ∃ c : ℂ, X = c • evDir L)
    (hv : v ≠ 0) (hy : evDir v Y = 0) :
    ∃ P ∈ gradientLifts F, jac P p Y L v ≠ 0 := by
  by_contra! hj
  obtain ⟨q,b,hq,_,he⟩ := jac_lift hf hx hY hd hpure hk hj
  obtain ⟨a,rfl⟩ := square_factor (form_ne hL) he hX
  obtain ⟨M,hM,hm⟩ := normalize_test hv hY hy
  have e := congrArg (pairCubic (timesQuad (product₂ Y Y) M)) hq
  rw [quad_tangent _ hM, quadValue_product, hY, hm] at e
  have ha := LinearMap.congr_fun hpure a
  change middle F (timesQuad (square X) a) = d • (evDir p a • V p) at ha
  rw [ha,map_smul,map_smul] at e
  change d • evDir p a • value (timesQuad (product₂ Y Y) M) p = _ at e
  unfold value at e
  rw [eval_times_quad _ _ p,hM] at e
  simp at e

private theorem lift_X {F : Poly} (hf : F.IsHomogeneous 6)
    {X : Form} {p Y x v : Directions} {d : ℂ} (hx : X p = 0)
    (hY : evDir p Y = 1) (hd : d ≠ 0)
    (hpure : quarticContraction F (square X) = d • fourthPower p)
    (hk : LinearMap.ker (middle F) =
      (LinearMap.ker (evDir p)).map (timesQuad (square X)))
    (hne : X ≠ 0) (he : evDir x = X)
    (hj : ∀ P ∈ gradientLifts F, jac P p Y x v = 0) :
    ∃ A : QuadCoords, middle F (timesQuad A x) = tangent p v ∧
      quadValue p A = X v * d⁻¹ := by
  obtain ⟨q,b,hq,hb,e⟩ := jac_lift hf hx hY hd hpure hk hj
  let A := ∑ i, product₂ (Pi.single i 1) (b i)
  have hA (w : Directions) : quadValue w A = quad (fun i => evDir (b i)) w := by
    rw [quad,sum_product]
    apply Finset.sum_congr rfl
    intro i _
    rw [flip w]
  have hq' : q = timesQuad A x := by
    apply cancel_linear hne
    intro w
    rw [he] at e
    rw [e]
    have hw : value (timesQuad A x) w = quadValue w A * X w := by
      rw [← he, flip]
      exact eval_times_quad A x w
    rw [hw,hA]
    ring
  refine ⟨A,hq' ▸ hq,?_⟩
  rw [sum_product,hb,flip v,he]

private theorem transverse_X_row {F : Poly} (hf : F.IsHomogeneous 6)
    {X : Form} {p Y x : Directions} {d : ℂ} (hx : X p = 0)
    (hY : evDir p Y = 1) (hd : d ≠ 0)
    (hpure : quarticContraction F (square X) = d • fourthPower p)
    (hk : LinearMap.ker (middle F) =
      (LinearMap.ker (evDir p)).map (timesQuad (square X)))
    (hne : X ≠ 0) (he : evDir x = X) :
    ∃ v, evDir v Y = 0 ∧ ∃ P ∈ gradientLifts F, jac P p Y x v ≠ 0 := by
  by_contra! hj
  obtain ⟨u,hu⟩ := unit_vector hne
  let v := u - evDir Y u • p
  have hv : evDir v Y = 0 := by
    rw [flip]
    unfold v
    rw [map_sub,map_smul,smul_eq_mul,flip Y p,hY,mul_one,sub_self]
  have hXv : X v = 1 := by
    unfold v
    rw [map_sub,hu,map_smul,hx,smul_zero,sub_zero]
  obtain ⟨w,hn,hw,hy⟩ := common_kernel X (evDir Y)
  rw [flip] at hy
  obtain ⟨M,hM,hm⟩ := normalize_test hn hY hy
  obtain ⟨A,hA,ha⟩ := lift_X hf hx hY hd hpure hk hne he (hj v hv)
  obtain ⟨B,hB,hb⟩ := lift_X hf hx hY hd hpure hk hne he (hj w hy)
  have e := exchange hf B A M x
  rw [hB,pair_middle hf (timesQuad A x),hA,quad_tangent _ hM,quad_tangent _ hM,
    ha,hb,hXv,hw,hm] at e
  simp [hd] at e

def tangentMap (p : Directions) : Directions →ₗ[ℂ] CubicCoords where
  toFun := tangent p
  map_add' := by
    intro v w
    funext i
    simp only [tangent, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, V_apply]
    ring
  map_smul' := by
    intro c v
    funext i
    simp only [tangent, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, V_apply,
      RingHom.id_apply]
    ring

def jacRow (P : QuarticColumns) (p Y L : Directions) : Form :=
  (pairCubic (P L)).comp (tangentMap p) - value (P Y) p • evDir L

theorem jacRow_apply (P : QuarticColumns) (p Y L v : Directions) :
    jacRow P p Y L v = jac P p Y L v := by
  rw [jacRow,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    smul_eq_mul,flip L v,mul_comm]
  rfl

def jacColumn (P : QuarticColumns) (p Y v : Directions) : Form where
  toFun L := jac P p Y L v
  map_add' := by
    intro a b
    simp only [jac,pair_tangent,part,value,map_add]
    ring
  map_smul' := by
    intro c a
    simp only [jac,pair_tangent,part,value,map_smul,smul_eq_mul,RingHom.id_apply]
    ring

private theorem jac_add (P Q : QuarticColumns) (p Y L v : Directions) :
    jac (P+Q) p Y L v = jac P p Y L v + jac Q p Y L v := by
  simp only [jac,pair_tangent,part,value,LinearMap.add_apply,map_add]
  ring

private theorem singular_vertex {F : Poly} (hf : F.IsHomogeneous 6)
    {X : Form} {p Y : Directions} {d : ℂ} (hx : X p = 0)
    (hY : evDir p Y = 1) (hd : d ≠ 0)
    (hpure : quarticContraction F (square X) = d • fourthPower p)
    (hk : LinearMap.ker (middle F) =
      (LinearMap.ker (evDir p)).map (timesQuad (square X)))
    (hne : X ≠ 0) : TransverseAt F p := by
  let x := coefficients X
  have he : evDir x = X := by
    apply LinearMap.ext
    intro w
    rw [flip]
    exact ev_coefficients X w
  have hx' : evDir p x = 0 := by rw [flip,he,hx]
  obtain ⟨v,hv,P,hP,h₁⟩ := transverse_X_row hf hx hY hd hpure hk hne he
  obtain ⟨L,hL,hpL,hl⟩ := common_kernel (evDir p) (jacColumn P p Y v)
  change jac P p Y L v = 0 at hl
  have hX : ¬ ∃ c : ℂ, X = c • evDir L := by
    rintro ⟨c,hc⟩
    have e : x = c • L := by
      funext i
      rw [← evDir_single x i, he, hc, LinearMap.smul_apply, evDir_single, Pi.smul_apply]
    apply h₁
    change jacColumn P p Y v x = 0
    rw [e,map_smul,show jacColumn P p Y v L = 0 from hl,smul_zero]
  obtain ⟨w,hw,hy,hw'⟩ := common_kernel (evDir Y) (jacRow P p Y x)
  rw [flip] at hy
  rw [jacRow_apply] at hw'
  obtain ⟨Q,hQ,h₂⟩ := transverse_other_row hf hx hY hd hpure hk hL hX hw hy
  by_contra h
  have det (R : QuarticColumns) (hR : R ∈ gradientLifts F) :
      jac R p Y x v * jac R p Y L w = jac R p Y x w * jac R p Y L v :=
    Classical.byContradiction fun e => h ⟨R,hR,Y,x,L,v,w,hY,hx',hpL,hv,hy,e⟩
  have ep := det P hP
  rw [hw',zero_mul] at ep
  have hpw := (mul_eq_zero.mp ep).resolve_left h₁
  have es := det (P+Q) ((gradientLifts F).add_mem hP hQ)
  simp only [jac_add,hl,hw',hpw,zero_add] at es
  apply mul_ne_zero h₁ h₂
  linear_combination es - det Q hQ

private theorem smooth_vertex {F : Poly} {u : QuadCoords} {p Y : Directions}
    (hY : evDir p Y = 1) (hu : quadValue p u ≠ 0)
    (hk : LinearMap.ker (middle F) = (LinearMap.ker (evDir p)).map (timesQuad u)) :
    TransverseAt F p := by
  let P := (timesQuad u).comp (LinearMap.id - (evDir p).smulRight Y)
  have hP : P ∈ gradientLifts F := by
    have e : (middle F).comp P = 0 := by
      apply LinearMap.ext
      intro a
      change P a ∈ LinearMap.ker (middle F)
      rw [hk]
      refine ⟨a - evDir p a • Y,?_,rfl⟩
      change evDir p (a - evDir p a • Y) = 0
      rw [map_sub,map_smul,smul_eq_mul,hY,mul_one,sub_self]
    change (middle F).comp P ∈ Submodule.span ℂ (Set.range fourthPower)
    rw [e]
    exact Submodule.zero_mem _
  have hj (L v : Directions) (hl : evDir p L = 0) :
      jac P p Y L v = quadValue p u * evDir v L := by
    have e : P L = timesQuad u L := by
      change timesQuad u (L - evDir p L • Y) = _
      rw [hl,zero_smul,sub_zero]
    have e' : P Y = 0 := by
      change timesQuad u (Y - evDir p Y • Y) = 0
      rw [hY,one_smul,sub_self,map_zero]
    rw [jac,e,e',quad_tangent _ hl]
    simp [value]
  obtain ⟨v,hv,hy,_⟩ := common_kernel (evDir Y) (evDir Y)
  rw [flip] at hy
  obtain ⟨L,hl,e⟩ := normalize_test hv hY hy
  obtain ⟨w,hw,hy',hw'⟩ := common_kernel (evDir Y) (evDir L)
  rw [flip] at hy' hw'
  obtain ⟨M,hm,e'⟩ := normalize_test hw hY hy'
  refine ⟨P,hP,Y,L,M,v,w,hY,hl,hm,hy,hy',?_⟩
  simp only [hj L v hl,hj M w hm,hj L w hl,e,e',hw',mul_one,mul_zero,zero_mul]
  exact mul_ne_zero hu hu

/-- At the common zero of the residual pencil there is a section with
invertible derivative on the two-dimensional quotient fiber. -/
theorem pencil_transverse {F : Poly} (hf : F.IsHomogeneous 6)
    {X : Form} (hne : X ≠ 0) {p : Directions} (hp : p ≠ 0)
    (hk : LinearMap.ker (middle F) =
      (LinearMap.ker (evDir p)).map (timesQuad (square X))) :
    TransverseAt F p := by
  obtain ⟨Y,hY⟩ := unit_vector (form_ne hp)
  by_cases hx : X p = 0
  · have hu : square X ≠ 0 := by
      intro e
      obtain ⟨v,hv⟩ := unit_vector hne
      have h := eval_square X v
      rw [e,hv] at h
      simp [quadEval] at h
    obtain ⟨d,hd,he⟩ := pencil_pure hf hu hp hk
    exact singular_vertex hf hx hY hd he hk hne
  · refine smooth_vertex hY ?_ hk
    change quadEval (square X) (p 0) (p 1) (p 2) ≠ 0
    rw [eval_square]
    exact pow_ne_zero 2 hx


theorem value_derivative (q : CubicCoords) (p v : Directions) :
    HasDerivAt (fun t : ℂ => value q (p + t • v)) (pairCubic q (tangent p v)) 0 := by
  have expand (t : ℂ) :
      V (p + t • v) = V p + t • tangent p v + t^2 • tangent v p + t^3 • V v := by
    funext i
    simp only [tangent,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,V_apply]
    ring
  let a := pairCubic q (V p)
  let b := pairCubic q (tangent p v)
  let c := pairCubic q (tangent v p)
  let d := pairCubic q (V v)
  have e : (fun t : ℂ => value q (p+t • v)) = fun t => a + t*b + t^2*c + t^3*d := by
    funext t
    change pairCubic q (V (p+t • v)) = _
    rw [expand]
    simp only [a,b,c,d,map_add,map_smul,smul_eq_mul]
  rw [e]
  have ht := hasDerivAt_id' (0 : ℂ)
  simpa [b] using (((hasDerivAt_const (0 : ℂ) a).add
    (ht.mul_const b)).add ((ht.pow 2).mul_const c)).add ((ht.pow 3).mul_const d)

/-- The algebraic first-order test is the complex derivative of the
minor in the chart Y = 1. -/
theorem jac_derivative (P : QuarticColumns) {p Y L v : Directions}
    (hY : evDir p Y = 1) (hL : evDir p L = 0) (hv : evDir v Y = 0) :
    HasDerivAt (fun t : ℂ => eigenMinor P Y L (fourthPower (p + t • v)))
      (jac P p Y L v) 0 := by
  have ev (t : ℂ) (a : Directions) : evDir (p+t • v) a = evDir p a + t * evDir v a := by
    rw [flip, map_add, map_smul, smul_eq_mul, flip a p, flip a v]
  have e : (fun t : ℂ => eigenMinor P Y L (fourthPower (p + t • v))) =
      fun t => value (P L) (p + t • v) - (t * evDir v L) * value (P Y) (p + t • v) := by
    funext t
    rw [eigenMinor_eval, ev, ev, hY, hL, hv, mul_zero, add_zero, zero_add, one_mul]
    rfl
  rw [e]
  have h := (value_derivative (P L) p v).sub
    (((hasDerivAt_id' (0 : ℂ)).mul_const (evDir v L)).mul (value_derivative (P Y) p v))
  simpa [jac] using h

end TernarySextic.Cpx.EigenExceptional
