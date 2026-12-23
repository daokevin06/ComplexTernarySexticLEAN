import TernarySextic.Complex.EigenOdd
import TernarySextic.Complex.EigenOpen

/-!
# Normalizing thirteen simple eigenpoints

A single radial summand makes all thirteen eigenvalues nonzero in a
common chart. Rescale the points independently. Euler's identity gives
the radial eigenvalue two in the affine Jacobian. Its two remaining
directions are detected by the projective transversality test.
-/

noncomputable section
namespace TernarySextic.Cpx.EigenOdd
open CubicReduction QuarticBase Bezoutian EigenExceptional

private theorem third (a b c : ℂ) : ![a,b,c] 2 = c := rfl

private def push (R : Fin 3 → Directions) (v : Directions) : Directions :=
  fun i => evDir v (R i)

private theorem matrix_det (R : Fin 3 → Directions) :
    (Matrix.of R).det = det (R 0) (R 1) (R 2) := by
  rw [Matrix.det_fin_three]
  simp [det,evDir,Bezoutian.cross,third]
  ring

private theorem det_push (R : Fin 3 → Directions) (u v w : Directions) :
    det (push R u) (push R v) (push R w) = det u v w * det (R 0) (R 1) (R 2) := by
  have he : Matrix.of ![u,v,w] * (Matrix.of R).transpose =
      Matrix.of ![push R u,push R v,push R w] := by
    ext i j
    fin_cases i
    all_goals simp [Matrix.mul_apply,Fin.sum_univ_three,push,evDir,mul_comm]
  have h := Matrix.det_mul (Matrix.of ![u,v,w]) (Matrix.of R).transpose
  rw [he,Matrix.det_transpose,matrix_det,matrix_det,matrix_det] at h
  exact h

def systemOf (P : QuarticColumns) : System := fun j => P (Pi.single j 1)

private def rows (P : QuarticColumns) (p : Directions) :=
  fun i => row (systemOf P) i p p

private theorem entry (P : QuarticColumns) (p v : Directions) (i : Fin 3) :
    push (rows P p) v i = pairCubic (P (Pi.single i 1)) (tangent p v) - v i := by
  have h := (Transverse.diagonal (cubicDiff (P (Pi.single i 1))) p v).unique
    (value_derivative (P (Pi.single i 1)) p v)
  rw [push,rows,row,map_sub,evDir_single,systemOf,h]

private theorem project (P : QuarticColumns) (p v L : Directions) :
    evDir (push (rows P p) v) L = pairCubic (P L) (tangent p v) - evDir v L := by
  have hL : L = L 0 • (Pi.single 0 1 : Directions) +
      L 1 • (Pi.single 1 1 : Directions) + L 2 • (Pi.single 2 1 : Directions) := by
    funext j
    fin_cases j
    all_goals simp
  have hp : P L = L 0 • P (Pi.single 0 1) + L 1 • P (Pi.single 1 1) +
      L 2 • P (Pi.single 2 1) := by
    conv_lhs => rw [hL,map_add,map_add,map_smul,map_smul,map_smul]
  have flipPair (a b : CubicCoords) : pairCubic a b = pairCubic b a := by
    simp [pairCubic,mul_comm]
  rw [flipPair (P L),hp,map_add,map_add,map_smul,map_smul,map_smul,
    flipPair (tangent p v),flipPair (tangent p v),flipPair (tangent p v)]
  change L 0 * push (rows P p) v 0 + L 1 * push (rows P p) v 1 +
    L 2 * push (rows P p) v 2 = _
  rw [entry,entry,entry]
  simp [evDir]
  ring

private theorem radial {P : QuarticColumns} {p : Directions}
    (h : ∀ j, value (systemOf P j) p = p j) :
    push (rows P p) p = (2 : ℂ) • p := by
  have ht : tangent p p = (3 : ℂ) • V p := by
    funext i
    simp only [tangent,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,V_apply]
    ring
  funext i
  rw [entry,ht,map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  change 3 * value (systemOf P i) p - p i = _
  rw [h i]
  ring


private theorem axis_det (u v : Directions) (c : ℂ) :
    det u v ![0,0,c] = c * (u 0 * v 1 - u 1 * v 0) := by
  simp [det,evDir,Bezoutian.cross,third]

private theorem jac_ne_of_axes {Q : QuarticColumns} {x Y L M v w : Directions}
    (hf : ∀ j, value (systemOf Q j) x = x j) (hy : evDir x Y ≠ 0)
    (hl : evDir x L = 0) (hm : evDir x M = 0)
    (h : evDir (push (rows Q x) v) L * evDir (push (rows Q x) w) M ≠
      evDir (push (rows Q x) w) L * evDir (push (rows Q x) v) M) :
    jac (systemOf Q) x x ≠ 0 := by
  let R := rows Q x
  let E : Fin 3 → Directions := ![L,M,Y]
  have he : push E (push R x) = ![0,0,2 * evDir x Y] := by
    rw [show push R x = _ from radial hf]
    have f (a : Directions) : evDir ((2 : ℂ) • x) a = 2 * evDir x a := by
      rw [EigenExceptional.flip,map_smul,smul_eq_mul,EigenExceptional.flip a x]
    funext i
    fin_cases i
    · change evDir ((2 : ℂ) • x) L = 0
      rw [f,hl,mul_zero]
    · change evDir ((2 : ℂ) • x) M = 0
      rw [f,hm,mul_zero]
    · exact f _
  intro hz
  change det (R 0) (R 1) (R 2) = 0 at hz
  have e := det_push E (push R v) (push R w) (push R x)
  rw [det_push R, hz, mul_zero,zero_mul,he,axis_det] at e
  have e' := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) hy))
  rw [mul_comm _ (push E (push R w) 0)] at e'
  exact h e'

theorem jac_of_nonsingular {P : QuarticColumns} {p : Directions}
    (hp : ∀ L, value (P L) p = evDir p L) (hs : NonsingularAt P p) :
    jac (systemOf P) p p ≠ 0 := by
  obtain ⟨Y,L,M,v,w,hy,hl,hm,_,_,hd⟩ := hs
  have hf (i : Fin 3) : value (systemOf P i) p = p i := by
    rw [systemOf,hp,evDir_single]
  have hy' : evDir p Y ≠ 0 := by simp [hy]
  refine jac_ne_of_axes (v := v) (w := w) hf hy' hl hm ?_
  simp only [project]
  simpa only [EigenExceptional.jac,hp Y,hy,mul_one] using hd

private theorem tangent_scale (p v : Directions) (d : ℂ) :
    tangent (d • p) v = d ^ 2 • tangent p v := by
  funext i
  simp only [tangent,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,V_apply]
  ring

private theorem project_shift {P : QuarticColumns} {p : Directions} {u : QuadCoords}
    {e d : ℂ} (h : ∀ L, value (P L) p = e * evDir p L)
    (he : d ^ 2 * (e + quadValue p u) = 1) {Y L : Directions}
    (hy : evDir p Y = 1) (hl : evDir p L = 0) (v : Directions) :
    evDir (push (rows (P + timesQuad u) (d • p)) v) L = d^2 * EigenExceptional.jac P p Y L v := by
  have add (A B t : CubicCoords) : pairCubic (A+B) t = pairCubic A t + pairCubic B t := by
    simp [pairCubic,mul_add,Finset.sum_add_distrib]
  rw [project,tangent_scale,map_smul,smul_eq_mul,LinearMap.add_apply,add,quad_tangent u hl,
    EigenExceptional.jac,h Y,hy,mul_one]
  linear_combination evDir v L * he

private theorem shifted_point {P : QuarticColumns} {p : Directions} {u : QuadCoords}
    {e d : ℂ} (h : ∀ L, value (P L) p = e * evDir p L)
    (he : d ^ 2 * (e + quadValue p u) = 1) (hs : NonsingularAt P p) :
    (∀ j, value (systemOf (P + timesQuad u) j) (d • p) = (d • p) j) ∧
    jac (systemOf (P + timesQuad u)) (d • p) (d • p) ≠ 0 := by
  have hf (j : Fin 3) : value (systemOf (P + timesQuad u) j) (d • p) = (d • p) j := by
    have ht (L : Directions) : value (timesQuad u L) p = quadValue p u * evDir p L :=
      eval_times_quad u L p
    have f (A B : CubicCoords) : value (A+B) p = value A p + value B p :=
      map_add (cubicEval (p 0) (p 1) (p 2)) A B
    rw [systemOf,value_smul,LinearMap.add_apply,f,h,ht,evDir_single,Pi.smul_apply,smul_eq_mul]
    linear_combination d * p j * he
  have hd : d ≠ 0 := by
    rintro rfl
    simp at he
  obtain ⟨Y,L,M,v,w,hy,hl,hm,_,_,hn⟩ := hs
  have f (a : Directions) : evDir (d • p) a = d * evDir p a := by
    rw [EigenExceptional.flip,map_smul,smul_eq_mul,EigenExceptional.flip a p]
  have hy' : evDir (d • p) Y ≠ 0 := by simp [f,hy,hd]
  have hl' : evDir (d • p) L = 0 := by rw [f,hl,mul_zero]
  have hm' : evDir (d • p) M = 0 := by rw [f,hm,mul_zero]
  refine ⟨hf,jac_ne_of_axes (v := v) (w := w) hf hy' hl' hm' ?_⟩
  rw [project_shift h he hy hl,project_shift h he hy hm,
    project_shift h he hy hl,project_shift h he hy hm]
  intro e'
  apply hn
  apply mul_left_cancel₀ (pow_ne_zero 4 hd)
  linear_combination e'

private theorem directions_unique {A : Directions} {p : Points}
    (ha : ∀ i, evDir (p i) A = 1) (hi : Function.Injective p)
    {a b : ℂ} (hb : b ≠ 0) {i j : Fin 13} (h : a • p i = b • p j) : a = b ∧ i = j := by
  have e := congrArg (evDir A) h
  rw [map_smul,map_smul,EigenExceptional.flip A (p i),EigenExceptional.flip A (p j),ha i,ha j,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one] at e
  rw [e] at h
  exact ⟨e,hi (smul_right_injective _ hb h)⟩

/-- Thirteen distinct simple eigenpoints in one affine chart lie on
no nonzero cubic. A simultaneous radial shift avoids all zero eigenvalues. -/
theorem no_cubic_on_chart {P : QuarticColumns} {A : Directions} {p : Points}
    (ha : ∀ i, evDir (p i) A = 1) (hi : Function.Injective p)
    (hp : ∀ i, Eigenpoint P (p i)) (hs : ∀ i, NonsingularAt P (p i))
    (q : CubicCoords) (hq : ∀ i, value q (p i) = 0) : q = 0 := by
  classical
  have h (i : Fin 13) : ∃ e : ℂ, ∀ L, value (P L) (p i) = e * evDir (p i) L := hp i
  choose e he using h
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset (Finset.univ.image (fun i => -e i))
  let u := c • product₂ A A
  have hn (i : Fin 13) : e i + quadValue (p i) u ≠ 0 := by
    intro hz
    apply hc
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ i,?_⟩
    have ht : quadValue (p i) u = c := by simp [u,quadValue_product,ha]
    rw [ht] at hz
    exact (eq_neg_of_add_eq_zero_right hz).symm
  choose d hd using fun i => IsAlgClosed.exists_pow_nat_eq
    (e i + quadValue (p i) u)⁻¹ (by decide : 0 < 2)
  have he' (i : Fin 13) : d i ^ 2 * (e i + quadValue (p i) u) = 1 := by
    rw [hd i,inv_mul_cancel₀ (hn i)]
  have hne (i : Fin 13) : d i ≠ 0 := by
    intro hz
    have e := he' i
    simp [hz] at e
  have e' (i : Fin 13) := shifted_point (he i) (he' i) (hs i)
  refine no_cubic (p := fun i => d i • p i) (q := systemOf (P + timesQuad u))
    (fun i => (e' i).1) ?_ ?_ (fun i => (e' i).2) q ?_
  · intro i j hij
    exact (directions_unique ha hi (hne j) hij).2
  · intro i j hij
    rw [← neg_smul] at hij
    obtain ⟨heq,hij'⟩ := directions_unique ha hi (hne j) hij
    subst j
    apply hne i
    linear_combination -heq / 2
  · intro i
    rw [value_smul,hq i,mul_zero]

end TernarySextic.Cpx.EigenOdd
