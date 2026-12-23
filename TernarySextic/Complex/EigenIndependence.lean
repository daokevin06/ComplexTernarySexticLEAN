import TernarySextic.Complex.EigenOpen
import TernarySextic.Complex.Interpolation
import TernarySextic.Complex.Quadric

/-!
# Quadratic relations on the three minors

A relation is a vector of three quadratics. Its cross product with
the coordinate vector gives three cubics. Differentiation at a simple
eigenpoint forces those cubics to vanish at the point. If the nodes
lie on no cubic, the relation is a linear multiple of the radial one.
-/

noncomputable section
namespace TernarySextic.Cpx.EigenIndependence
open CubicReduction EigenExceptional

private def axis (i : Fin 3) : Directions := Pi.single i 1

private def cross (u : EigenMultipliers) (p : Directions) : Directions :=
  ![Quadric.Q u.2.1 p * p 2 - Quadric.Q u.2.2 p * p 1,
    Quadric.Q u.2.2 p * p 0 - Quadric.Q u.1 p * p 2,
    Quadric.Q u.1 p * p 1 - Quadric.Q u.2.1 p * p 0]

private theorem third (a b c : ℂ) : ![a,b,c] 2 = c := rfl

private theorem perpendicular (u : EigenMultipliers) (p : Directions) :
    evDir p (cross u p) = 0 := by
  simp [evDir,cross,third]
  ring

private theorem cross_cubic (u : EigenMultipliers) (i : Fin 3) :
    ∃ q, ∀ p, value q p = cross u p i := by
  let wedge (a b : QuadCoords) (j k : Fin 3) := timesQuad a (axis j) - timesQuad b (axis k)
  have h (a b : QuadCoords) (j k : Fin 3) (p : Directions) :
      value (wedge a b j k) p = Quadric.Q a p * p j - Quadric.Q b p * p k := by
    unfold value wedge axis
    rw [map_sub, eval_times_quad _ _ p, eval_times_quad _ _ p, evDir_single, evDir_single]
  fin_cases i
  · exact ⟨_,h u.2.1 u.2.2 2 1⟩
  · exact ⟨_,h u.2.2 u.1 0 2⟩
  · exact ⟨_,h u.1 u.2.1 1 0⟩

private def residual (P : QuarticColumns) (c : ℂ) (x : Directions) (i : Fin 3) :=
  value (P (axis i)) x - c * x i

private theorem identity {P : QuarticColumns} {u : EigenMultipliers}
    (hu : eigenMultiples P u = 0) (c : ℂ) (x : Directions) :
    ∑ i, cross u x i * residual P c x i = 0 := by
  have e := DFunLike.congr_fun hu (power (x 0) (x 1) (x 2))
  have hx : ![x 0,x 1,x 2] = x := by
    funext i
    fin_cases i <;> rfl
  rw [eigenMultiples_eval,hx,LinearMap.zero_apply] at e
  have a : ![1,0,0] = axis 0 := by
    funext i
    fin_cases i <;> simp [axis,third]
  have b : ![0,1,0] = axis 1 := by
    funext i
    fin_cases i <;> simp [axis,third]
  have d : ![0,0,1] = axis 2 := by
    funext i
    fin_cases i <;> simp [axis,third]
  rw [a,b,d] at e
  simp only [eigenMinor_eval,axis,evDir_single] at e
  simp [Fin.sum_univ_three,cross,residual,Quadric.Q,axis,value,third]
  linear_combination e

private theorem deriv_term {P : QuarticColumns} {p Y : Directions}
    (hp : Eigenpoint P p) (hy : evDir p Y = 1) (u : EigenMultipliers) (v : Directions)
    (i : Fin 3) :
    HasDerivAt (fun t : ℂ => cross u (p+t • v) i *
      residual P (value (P Y) p) (p+t • v) i) (cross u p i * jac P p Y (axis i) v) 0 := by
  obtain ⟨c,hc⟩ := hp
  obtain ⟨q,hq⟩ := cross_cubic u i
  have e : value (P Y) p = c := by rw [value,hc,hy,mul_one]
  have ec : value (P (axis i)) p = c * p i := by rw [value,hc,axis,evDir_single]
  have h : HasDerivAt (fun t : ℂ => (p+t • v) i) (v i) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℂ)).mul_const (v i)).const_add (p i))
  have he := (value_derivative q p v).mul
    ((value_derivative (P (axis i)) p v).sub (h.const_mul c))
  have ha : evDir v (axis i) = v i := evDir_single _ _
  simpa [hq,residual,e,ec,jac,ha,mul_comm] using he

private theorem annihilates {P : QuarticColumns} {u : EigenMultipliers}
    (hu : eigenMultiples P u = 0) {p Y : Directions} (hp : Eigenpoint P p)
    (hy : evDir p Y = 1) (v : Directions) : jacColumn P p Y v (cross u p) = 0 := by
  let c := value (P Y) p
  let f (i : Fin 3) (t : ℂ) := cross u (p+t • v) i * residual P c (p+t • v) i
  have hd := ((deriv_term hp hy u v 0).add (deriv_term hp hy u v 1)).add
    (deriv_term hp hy u v 2)
  have h : (fun t => f 0 t + f 1 t + f 2 t) = fun _ => 0 := by
    funext t
    simpa only [Fin.sum_univ_three] using identity hu c (p+t • v)
  have he : HasDerivAt (fun t => f 0 t + f 1 t + f 2 t)
      (cross u p 0 * jac P p Y (axis 0) v + cross u p 1 * jac P p Y (axis 1) v +
       cross u p 2 * jac P p Y (axis 2) v) 0 := hd
  rw [h] at he
  have ex : cross u p = cross u p 0 • axis 0 + cross u p 1 • axis 1 + cross u p 2 • axis 2 := by
    funext i
    fin_cases i <;> simp [axis]
  rw [ex, map_add, map_add, map_smul, map_smul, map_smul]
  exact he.unique (hasDerivAt_const _ _)

private theorem independent {X A B : Form} {Y L M : Directions}
    (hy : X Y = 1) (hl : X L = 0) (hm : X M = 0)
    (hd : A L * B M ≠ B L * A M) {v : Directions}
    (hx : X v = 0) (ha : A v = 0) (hb : B v = 0) : v = 0 := by
  let T := X.prod (A.prod B)
  have hs : Function.Surjective T := by
    rintro ⟨x,a,b⟩
    let s := a - x * A Y
    let t := b - x * B Y
    let D := A L * B M - B L * A M
    have hn : D ≠ 0 := sub_ne_zero.mpr hd
    let z := x • Y + ((s*B M - t*A M)/D) • L + ((t*A L - s*B L)/D) • M
    refine ⟨z, ?_⟩
    change (X z, A z, B z) = (x,a,b)
    simp only [z, map_add, map_smul, smul_eq_mul, hl, hm, hy,
      mul_one, mul_zero, add_zero, Prod.mk.injEq, true_and]
    constructor <;> field_simp <;> unfold D s t <;> ring
  have hi := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℂ Directions = Module.finrank ℂ (ℂ × ℂ × ℂ) by
      simp [Directions,Module.finrank_prod]) |>.mpr hs
  exact hi (by simp [T,hx,ha,hb])

theorem vanishes {P : QuarticColumns} {u : EigenMultipliers}
    (hu : eigenMultiples P u = 0) {p : Directions} (hp : Eigenpoint P p)
    (hs : NonsingularAt P p) : cross u p = 0 := by
  obtain ⟨Y,L,M,v,w,hy,hl,hm,_,_,hd⟩ := hs
  exact independent hy hl hm hd (perpendicular u p)
    (annihilates hu hp hy v) (annihilates hu hp hy w)

private def firstRow : EigenMultipliers →ₗ[ℂ] Directions where
  toFun u := ![u.1 0,u.1 1,u.1 2]
  map_add' _ _ := by
    funext i
    fin_cases i <;> rfl
  map_smul' _ _ := by
    funext i
    fin_cases i <;> rfl

private theorem coeffs {u : EigenMultipliers} (hf : firstRow u = 0)
    (h : ∀ p, cross u p = 0) : u = 0 := by
  have e : timesQuad u.1 (axis 1) = timesQuad u.2.1 (axis 0) := by
    apply value_injective
    funext p
    unfold value axis
    rw [eval_times_quad _ _ p, eval_times_quad _ _ p, evDir_single, evDir_single]
    exact sub_eq_zero.mp (congrFun (h p) 2)
  have f : timesQuad u.2.2 (axis 0) = timesQuad u.1 (axis 2) := by
    apply value_injective
    funext p
    unfold value axis
    rw [eval_times_quad _ _ p, eval_times_quad _ _ p, evDir_single, evDir_single]
    exact sub_eq_zero.mp (congrFun (h p) 1)
  have h₀ : u.1 0 = 0 := congrFun hf 0
  have h₁ : u.1 1 = 0 := congrFun hf 1
  have h₂ : u.1 2 = 0 := congrFun hf 2
  have h₃ : u.1 3 = 0 := by simpa [axis,timesQuad] using congrFun e 6
  have h₄ : u.1 4 = 0 := by simpa [axis,timesQuad] using congrFun e 7
  have h₅ : u.1 5 = 0 := by simpa [axis,timesQuad] using congrFun e 8
  have h₆ : u.1 = 0 := by
    funext i
    fin_cases i <;> simp [h₀,h₁,h₂,h₃,h₄,h₅]
  have kill (r : QuadCoords) (i : Fin 3) (he : timesQuad r (axis 0) = timesQuad u.1 (axis i)) :
      r = 0 := by
    by_contra hn
    have hz : timesQuad u.1 (axis i) = 0 := by
      rw [h₆]
      funext j
      fin_cases j <;> simp [timesQuad]
    have ha := timesQuad_injective hn (he.trans (hz.trans (map_zero _).symm))
    exact one_ne_zero (by simpa [axis] using congrFun ha 0 : (1 : ℂ) = 0)
  exact Prod.ext h₆ (Prod.ext (kill _ 1 e.symm) (kill _ 2 f))

theorem rank {P : QuarticColumns} {p : Fin 13 → Directions}
    (hp : ∀ i, Eigenpoint P (p i)) (hs : ∀ i, NonsingularAt P (p i))
    (hc : ∀ q, (∀ i, value q (p i) = 0) → q = 0) :
    15 ≤ Module.finrank ℂ (LinearMap.range (eigenMultiples P)) := by
  let K := LinearMap.ker (eigenMultiples P)
  let T := firstRow.comp K.subtype
  have hi : Function.Injective T := by
    intro u w e
    apply sub_eq_zero.mp
    have hz : T (u-w) = 0 := by rw [map_sub,e,sub_self]
    apply Subtype.ext
    apply coeffs hz
    intro x
    funext i
    obtain ⟨q,hq⟩ := cross_cubic (u-w).val i
    have he : q = 0 := hc q (fun j =>
      (hq _).trans (congrFun (vanishes (LinearMap.mem_ker.mp (u-w).property) (hp j) (hs j)) i))
    change cross (u-w).val x i = 0
    rw [← hq,he,value,map_zero]
  have hL := (LinearMap.range T).finrank_le
  rw [LinearMap.finrank_range_of_inj hi,
    show Module.finrank ℂ Directions = 3 by simp [Directions]] at hL
  have ht := (eigenMultiples P).finrank_range_add_finrank_ker
  rw [show Module.finrank ℂ EigenMultipliers = 18 by
    simp [EigenMultipliers,QuadCoords,Module.finrank_prod]] at ht
  unfold K at hL
  omega

theorem bound {F : Poly} (hf : F.IsHomogeneous 6) {P : QuarticColumns}
    (hP : P ∈ gradientLifts F) {p : Fin 13 → Directions} {A : Directions}
    (ha : ∀ i, evDir (p i) A = 1) (hi : Function.Injective p)
    (hp : ∀ i, Eigenpoint P (p i)) (hs : ∀ i, NonsingularAt P (p i))
    (hc : ∀ q, (∀ i, value q (p i) = 0) → q = 0) : Length F 13 := by
  refine length_of_thirteen_eigenpoints hf hP ?_ (rank hp hs hc)
    (Interpolation.interpolate ha hi hc)
  intro i
  have he : ![p i 0,p i 1,p i 2] = p i := by
    funext j
    fin_cases j <;> rfl
  rw [he]
  exact hp i

end TernarySextic.Cpx.EigenIndependence
