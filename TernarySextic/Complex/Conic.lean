import TernarySextic.Complex.Basic

/-!
# Binary sextics and the apolar conic

Adapted from TernarySextic.Conic and TernarySextic.Deformation,
following TernaryQuinticLEAN, Conic and ConicApolar. The interpolation
argument works for truncated complex moments in arbitrary degree. In degree
six the smooth conic requires a binary degree-twelve moment sequence.
-/

noncomputable section
namespace TernarySextic.Cpx

namespace Moments

open Filter

private def nonzero (m : ℕ → ℂ) (n : ℕ) : Prop := ∃ i ≤ n, m i ≠ 0

private def step (m : ℕ → ℂ) (a : ℂ) (i : ℕ) : ℂ := m (i+1) - a*m i

open Polynomial in
private theorem avoid_roots (p : ℂ[X]) (hp : p ≠ 0) :
    ∀ᶠ a : ℂ in cofinite, p.eval a ≠ 0 := by
  rw [eventually_cofinite]
  simp only [not_not]
  exact finite_setOf_isRoot hp

open Polynomial in
private theorem generic_step (m : ℕ → ℂ) (n : ℕ) (hm : nonzero m (n+1)) :
    ∀ᶠ a : ℂ in cofinite,
      nonzero (step m a) n ∧ nonzero (step (step m a) a) n := by
  obtain ⟨i, hi, hpair⟩ : ∃ i ≤ n, m i ≠ 0 ∨ m (i+1) ≠ 0 := by
    obtain ⟨j, hj, h⟩ := hm
    cases j with
    | zero => exact ⟨0, Nat.zero_le _, Or.inl h⟩
    | succ i => exact ⟨i, Nat.le_of_succ_le_succ hj, Or.inr h⟩
  let p : ℂ[X] := C (m (i+1)) - X * C (m i)
  let q : ℂ[X] := C (m (i+2)) - X * C (m (i+1)) - X*p
  have hp : p ≠ 0 := by
    intro h
    have h0 := congrArg (eval 0) h
    have h1 := congrArg (eval 1) h
    simp only [p, eval_sub, eval_mul, eval_X, eval_C, eval_zero] at h0 h1
    rcases hpair with ha | hb
    · apply ha
      linear_combination h0 - h1
    · apply hb
      linear_combination h0
  have hq : q ≠ 0 := by
    intro h
    have h0 := congrArg (eval 0) h
    have h1 := congrArg (eval 1) h
    have hn := congrArg (eval (-1)) h
    simp only [p, q, eval_sub, eval_mul, eval_X, eval_C, eval_zero] at h0 h1 hn
    rcases hpair with ha | hb
    · apply ha
      apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
      linear_combination h1 + hn - 2 * h0
    · apply hb
      apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
      linear_combination hn - h1
  filter_upwards [avoid_roots p hp, avoid_roots q hq] with a ha hb
  exact ⟨⟨i, hi, by simpa only [p, step, eval_sub, eval_mul, eval_X, eval_C] using ha⟩,
         ⟨i, hi, by simpa only [q, p, step, eval_sub, eval_mul, eval_X, eval_C] using hb⟩⟩

/-- Choose a new direction so that the shorter sequence is nonzero and
still separates each of the forbidden directions, including the new one. -/
private theorem choose_node (m : ℕ → ℂ) (s : Finset ℂ) (n : ℕ)
    (hm : nonzero m (n+1)) (hs : ∀ b ∈ s, nonzero (step m b) (n+1)) :
    ∃ a : ℂ, a ∉ s ∧ nonzero (step m a) n ∧
      ∀ b ∈ insert a s, nonzero (step (step m a) b) n := by
  have hg : ∀ᶠ a : ℂ in cofinite, ∀ b ∈ s, nonzero (step (step m b) a) n := by
    apply (eventually_all_finset s).mpr
    intro b hb
    exact (generic_step _ _ (hs b hb)).mono fun _ h => h.1
  obtain ⟨a, ha, ⟨h1, h2⟩, h3⟩ :=
    (s.eventually_cofinite_notMem.and ((generic_step m n hm).and hg)).exists
  refine ⟨a, ha, h1, ?_⟩
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact h2
  · have e : step (step m a) b = step (step m b) a := by
      funext i
      unfold step
      ring
    rw [e]
    exact h3 b hb

/-- Undo one difference. Divide old weights by the differences of the
nodes, then use a new weight to correct the zeroth moment. -/
private theorem restore (n : ℕ) (m : ℕ → ℂ) (a : ℂ) (w t : Fin (n+1) → ℂ)
    (ha : ∀ i, t i ≠ a) (hw : ∀ j ≤ n+1, step m a j = ∑ i, w i * t i ^ j) :
    ∃ v : Fin (n+2) → ℂ, ∀ j ≤ n+2, m j = ∑ i, v i * ((Fin.cons a t : Fin (n+2) → ℂ) i)^j := by
  let z : Fin (n+1) → ℂ := fun i => w i / (t i - a)
  let q : ℕ → ℂ := fun j => ∑ i, z i * t i ^ j
  have hq (j : ℕ) (hj : j ≤ n+1) : q (j+1) - a*q j = m (j+1) - a*m j := by
    change q (j+1) - a*q j = step m a j
    rw [hw j hj]
    unfold q
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi := sub_ne_zero.mpr (ha i)
    unfold z
    rw [pow_succ]
    field_simp
  have hm (j : ℕ) (hj : j ≤ n+2) : m j = (m 0 - q 0)*a^j + q j := by
    induction j with
    | zero =>
      rw [pow_zero]
      ring
    | succ j ih =>
      have eq := hq j (by omega)
      have prev := ih (by omega)
      rw [pow_succ]
      linear_combination a * prev - eq
  refine ⟨Fin.cons (m 0 - q 0) z, ?_⟩
  intro j hj
  rw [Fin.sum_univ_succ]
  simpa only [Fin.cons_zero, Fin.cons_succ, q] using hm j hj

/-- Complex moments of orders zero through n+1, at least one of the first
n+1 nonzero, have a representation on n+1 affine nodes. The extra condition on s permits
avoiding the nodes selected earlier in the recursion. -/
private theorem affine (n : ℕ) (m : ℕ → ℂ) (s : Finset ℂ)
    (hm : nonzero m n) (hs : ∀ b ∈ s, nonzero (step m b) n) :
    ∃ w t : Fin (n+1) → ℂ, (∀ i, t i ∉ s) ∧
      ∀ j ≤ n+1, m j = ∑ i, w i * t i ^ j := by
  induction n generalizing m s with
  | zero =>
    have h0 : m 0 ≠ 0 := by simpa [nonzero] using hm
    refine ⟨fun _ => m 0, fun _ => m 1 / m 0, ?_, ?_⟩
    · intro i hi
      have hn : m 1 - (m 1 / m 0)*m 0 ≠ 0 := by
        simpa [nonzero, step] using hs _ hi
      exact hn (sub_eq_zero.mpr (div_mul_cancel₀ _ h0).symm)
    · intro j hj
      interval_cases j
      · simp
      · simp
        field_simp
  | succ n ih =>
    obtain ⟨a, ha, ham, has⟩ := choose_node m s n hm hs
    obtain ⟨w, t, ht, hw⟩ := ih (step m a) (insert a s) ham has
    have hne (i) : t i ≠ a := fun e => ht i (Finset.mem_insert.mpr (Or.inl e))
    obtain ⟨v, hv⟩ := restore n m a w t hne hw
    refine ⟨v, Fin.cons a t, ?_, hv⟩
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa using ha
    · intro j
      simp only [Fin.cons_succ]
      exact fun h => ht j (Finset.mem_insert.mpr (Or.inr h))

/-- The degree-six binary bound in homogeneous moment coordinates. -/
theorem sextic (m : ℕ → ℂ) :
    ∃ w u v : Fin 6 → ℂ, ∀ j ≤ 6,
      m j = ∑ i, w i * u i ^ (6-j) * v i ^ j := by
  by_cases hm : nonzero m 5
  · obtain ⟨w, t, _, hw⟩ := affine 5 m ∅ hm (by simp)
    refine ⟨w, fun _ => 1, t, ?_⟩
    simpa using hw
  · refine ⟨Fin.cons (m 6) (0 : Fin 5 → ℂ), fun _ => 0, fun _ => 1, ?_⟩
    intro j hj
    rw [Fin.sum_univ_succ]
    by_cases he : j = 6
    · simp [he]
    · have h0 : m j = 0 := by
        by_contra h
        exact hm ⟨j, by omega, h⟩
      simp [h0, zero_pow (show 6 - j ≠ 0 by omega)]

/-- The degree-twelve binary bound in homogeneous moment coordinates. -/
theorem degreeTwelve (m : ℕ → ℂ) :
    ∃ w u v : Fin 12 → ℂ, ∀ j ≤ 12,
      m j = ∑ i, w i * u i ^ (12-j) * v i ^ j := by
  by_cases hm : nonzero m 11
  · obtain ⟨w, t, _, hw⟩ := affine 11 m ∅ hm (by simp)
    refine ⟨w, fun _ => 1, t, ?_⟩
    simpa using hw
  · refine ⟨Fin.cons (m 12) (0 : Fin 11 → ℂ), fun _ => 0, fun _ => 1, ?_⟩
    intro j hj
    rw [Fin.sum_univ_succ]
    by_cases he : j = 12
    · simp [he]
    · have h0 : m j = 0 := by
        by_contra h
        exact hm ⟨j, by omega, h⟩
      simp [h0, zero_pow (show 12 - j ≠ 0 by omega)]

end Moments

open MvPolynomial

/-- A complex linear form in the three polynomial variables. -/
def IsLinearForm (U : Poly) : Prop := ∃ x y z : ℂ, U = lin x y z

theorem combine {U V : Poly} (hu : IsLinearForm U) (hv : IsLinearForm V)
    (a b : ℂ) : IsLinearForm (C a * U + C b * V) := by
  obtain ⟨x,y,z,rfl⟩ := hu
  obtain ⟨p,q,r,rfl⟩ := hv
  refine ⟨a*x+b*p, a*y+b*q, a*z+b*r, ?_⟩
  rw [MvPolynomial.funext_iff]
  intro u
  simp [lin]
  ring

theorem length_one {X : Poly} (hX : IsLinearForm X) (c : ℂ) :
    Length (C c * X ^ 6) 1 := by
  obtain ⟨a,b,d,rfl⟩ := hX
  exact ⟨fun _ => c, fun _ => a, fun _ => b, fun _ => d, by simp⟩

theorem IsLinearForm.shift {X U : Poly} (hx : IsLinearForm X) (hu : IsLinearForm U)
    (t : ℂ) : IsLinearForm (X + C t * U) := by
  simpa using combine hx hu 1 t

namespace ConicApolar

private def act (F : Poly) : List (Fin 3) → Poly
  | [] => F
  | i :: L => act (pderiv i F) L

private def wt : List (Fin 3) → ℕ
  | [] => 0
  | i :: L => i.val + wt L

private theorem wt_le (L : List (Fin 3)) : wt L ≤ 2 * L.length := by
  induction L with
  | nil => simp [wt]
  | cons i L ih =>
    rw [wt, List.length_cons]
    omega

private def path : ℕ → ℕ → List (Fin 3)
  | 0, _ => []
  | n+1, k => (⟨min 2 k, by omega⟩ : Fin 3) :: path n (k-2)

private theorem path_length (n k : ℕ) : (path n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [path, ih]

private theorem path_wt (n k : ℕ) (hk : k ≤ 2*n) : wt (path n k) = k := by
  induction n generalizing k with
  | zero => simp [path, wt, show k = 0 by omega]
  | succ n ih =>
    rw [path, wt, ih (k-2) (by omega)]
    change min 2 k + (k-2) = k
    omega

private theorem commute (F : Poly) (i j : Fin 3) :
    pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hp hq => simp only [map_add, hp, hq]
  | mul_X P k h =>
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, h]
    split_ifs <;> simp
    all_goals ring

private def condition (F : Poly) : Prop :=
  pderiv 0 (pderiv 2 F) = pderiv 1 (pderiv 1 F)

private theorem stable {F : Poly} (h : condition F) (i : Fin 3) : condition (pderiv i F) := by
  unfold condition at h ⊢
  rw [commute F 2 i, commute (pderiv 2 F) 0 i, commute F 1 i, commute (pderiv 1 F) 1 i, h]

set_option maxHeartbeats 1200000 in
private theorem pair {F : Poly} (h : condition F) (i a j b : Fin 3)
    (e : i.val + a.val = j.val + b.val) :
    pderiv a (pderiv i F) = pderiv b (pderiv j F) := by
  have h' : pderiv 2 (pderiv 0 F) = pderiv 1 (pderiv 1 F) := (commute F 2 0).trans h
  unfold condition at h
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num at e <;>
    first | rfl | exact h | exact h.symm | exact h' | exact h'.symm | exact commute _ _ _

/-- Match the first two indices, leaving a common tail of prescribed weight. -/
private theorem same (n : ℕ) (F : Poly) (h : condition F)
    (L K : List (Fin 3)) (hl : L.length = n) (hk : K.length = n) (e : wt L = wt K) :
    act F L = act F K := by
  induction n generalizing F L K with
  | zero =>
    simp only [List.length_eq_zero_iff] at hl hk
    rw [hl, hk]
  | succ n ih =>
    cases L with
    | nil => simp at hl
    | cons i L =>
      cases K with
      | nil => simp at hk
      | cons j K =>
        simp only [List.length_cons, Nat.succ.injEq] at hl hk
        rw [wt, wt] at e
        rw [act, act]
        cases n with
        | zero =>
          simp only [List.length_eq_zero_iff] at hl hk
          subst L
          subst K
          have hij : i = j := Fin.ext (Nat.add_right_cancel e)
          rw [hij]
        | succ n =>
          have hL := wt_le L
          have hK := wt_le K
          let r := min (min (wt L) (wt K)) (2*n)
          have hr : r ≤ 2*n := min_le_right _ _
          let a : Fin 3 := ⟨wt L - r, by
            unfold r
            omega⟩
          let b : Fin 3 := ⟨wt K - r, by
            unfold r
            omega⟩
          have ha : wt L = wt (a :: path n r) := by
            rw [wt, path_wt n r hr]
            change wt L = wt L - r + r
            unfold r
            omega
          have hb : wt K = wt (b :: path n r) := by
            rw [wt, path_wt n r hr]
            change wt K = wt K - r + r
            unfold r
            omega
          have he : i.val + a.val = j.val + b.val := by
            change i.val + (wt L - r) = j.val + (wt K - r)
            unfold r
            omega
          rw [ih _ (stable h i) L (a :: path n r) hl (by simp [path_length]) ha,
              ih _ (stable h j) K (b :: path n r) hk (by simp [path_length]) hb,
              act, act, pair h i a j b he]

/-- Euler's identity makes all partial derivatives of full order jointly
injective on homogeneous forms of that order. -/
private theorem recover (n : ℕ) (F G : Poly) (hf : F.IsHomogeneous n)
    (hg : G.IsHomogeneous n) (e : ∀ L : List (Fin 3), L.length = n →
      eval (0 : Fin 3 → ℂ) (act F L) = eval (0 : Fin 3 → ℂ) (act G L)) : F = G := by
  induction n generalizing F G with
  | zero =>
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hf hg
    have h := e [] rfl
    rw [act, act, hf, hg, eval_C, eval_C] at h
    rw [hf, hg, h]
  | succ n ih =>
    have he (i : Fin 3) : pderiv i F = pderiv i G := by
      apply ih _ _ hf.pderiv hg.pderiv
      intro L hl
      exact e (i :: L) (by simp [hl])
    have ha := hf.sum_X_mul_pderiv
    simp_rw [he] at ha
    rw [hg.sum_X_mul_pderiv, nsmul_eq_mul, nsmul_eq_mul] at ha
    exact mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n) ha.symm

private theorem act_sum {n : ℕ} (L : List (Fin 3)) (P : Fin n → Poly) :
    act (∑ i, P i) L = ∑ i, act (P i) L := by
  induction L generalizing P with
  | nil => simp [act]
  | cons i L ih =>
    simp only [act, map_sum]
    exact ih (fun j => pderiv i (P j))

private theorem diff (i : Fin 3) (w x y z : ℂ) (n : ℕ) :
    pderiv i (C w * lin x y z ^ n) =
      C (w * n * ![x,y,z] i) * lin x y z ^ (n-1) := by
  have hd : pderiv i (lin x y z) = C (![x,y,z] i) := by
    fin_cases i <;> simp [lin]
  rw [pderiv_C_mul, pderiv_pow, hd, map_mul, map_mul, map_natCast]
  ring

private theorem atom (L : List (Fin 3)) (w u v : ℂ) :
    act (C w * lin (u^2) (u*v) (v^2) ^ L.length) L =
      C (w * (L.length.factorial : ℂ) * u^(2*L.length - wt L) * v^(wt L)) := by
  induction L generalizing w with
  | nil => simp [act, wt]
  | cons i L ih =>
    rw [act, List.length_cons, diff, Nat.add_sub_cancel, ih, wt, Nat.factorial_succ]
    have hw := wt_le L
    have e : 2*(L.length+1) - (i.val + wt L) = (2-i.val) + (2*L.length - wt L) := by omega
    rw [e, pow_add, pow_add]
    apply congrArg C
    have base : ![u^2,u*v,v^2] i = u^(2-i.val) * v^i.val := by
      fin_cases i <;> norm_num
    rw [base]
    push_cast
    ring

end ConicApolar

open ConicApolar

/-- The apolar conic equation directly implies length at
most twelve, with all the directions on (u²,uv,v²). -/
theorem conic_apolar {F : Poly} (hh : F.IsHomogeneous 6)
    (hq : pderiv 0 (pderiv 2 F) = pderiv 1 (pderiv 1 F)) : Length F 12 := by
  let m (k : ℕ) := eval (0 : Fin 3 → ℂ) (act F (path 6 k)) / 720
  obtain ⟨w, u, v, hm⟩ := Moments.degreeTwelve m
  refine ⟨w, fun i => u i^2, fun i => u i*v i, fun i => v i^2, ?_⟩
  apply recover 6 _ _ hh
  · apply IsHomogeneous.sum
    intro i _
    have hl : (lin (u i^2) (u i*v i) (v i^2)).IsHomogeneous 1 :=
      ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add
        (isHomogeneous_C_mul_X _ _)
    exact (hl.pow 6).C_mul _
  intro L hl
  have hw : wt L ≤ 12 := by
    have := wt_le L
    omega
  have e := same 6 F hq L (path 6 (wt L)) hl (path_length _ _) (path_wt _ _ hw).symm
  rw [e, act_sum, map_sum]
  have h := hm (wt L) hw
  unfold m at h
  rw [div_eq_iff (by norm_num : (720 : ℂ) ≠ 0)] at h
  rw [h, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have ha := atom L (w i) (u i) (v i)
  rw [hl] at ha
  rw [ha, eval_C]
  norm_num [Nat.factorial]
  ring


/-- Sextic in two arbitrary linear forms with binomial normalization. -/
def binaryForm (m : ℕ → ℂ) (X Y : Poly) : Poly :=
  C (m 0)*X^6 + 6*C (m 1)*X^5*Y + 15*C (m 2)*X^4*Y^2 +
  20*C (m 3)*X^3*Y^3 + 15*C (m 4)*X^2*Y^4 + 6*C (m 5)*X*Y^5 + C (m 6)*Y^6

set_option maxHeartbeats 4000000 in
theorem binary_six (m : ℕ → ℂ) {X Y : Poly}
    (hx : IsLinearForm X) (hy : IsLinearForm Y) :
    Length (binaryForm m X Y) 6 := by
  obtain ⟨w,u,v,hm⟩ := Moments.sextic m
  have he : binaryForm m X Y =
      ∑ i, C (w i) * (C (u i)*X + C (v i)*Y)^6 := by
    rw [MvPolynomial.funext_iff]
    intro p
    unfold binaryForm
    rw [hm 0 (by decide), hm 1 (by decide), hm 2 (by decide), hm 3 (by decide),
        hm 4 (by decide), hm 5 (by decide), hm 6 (by decide)]
    simp [Fin.sum_univ_succ]
    ring
  have h (i : Fin 6) := combine hx hy (u i) (v i)
  unfold IsLinearForm at h
  choose a b c h using h
  refine ⟨w,a,b,c,?_⟩
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]

theorem two_binary_twelve (m n : ℕ → ℂ) {X Y U V : Poly}
    (hx : IsLinearForm X) (hy : IsLinearForm Y)
    (hu : IsLinearForm U) (hv : IsLinearForm V) :
    Length (binaryForm m X Y + binaryForm n U V) 12 :=
  length_add (binary_six m hx hy) (binary_six n hu hv)

namespace ConicApolar

/-! ## The reducible conic with two distinct lines

Sort a full derivative by its three multiplicities. The equation
∂₀∂₁ F = 0 eliminates all mixed entries. The entry with six copies of
index 2 is assigned to the first line, so it is counted exactly once. -/

private def iter (i : Fin 3) : ℕ → Poly → Poly
  | 0, F => F
  | n+1, F => iter i n (pderiv i F)

private theorem iter_zero (i : Fin 3) (n : ℕ) : iter i n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter, ih]

private theorem iter_commute (i j : Fin 3) (n : ℕ) (F : Poly) :
    iter i n (pderiv j F) = pderiv j (iter i n F) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [iter, commute F i j, ih, iter]

private theorem count_total (L : List (Fin 3)) :
    L.count 0 + L.count 1 + L.count 2 = L.length := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    fin_cases i <;> simp <;> omega

private theorem act_sorted (F : Poly) (L : List (Fin 3)) :
    act F L = iter 2 (L.count 2) (iter 1 (L.count 1) (iter 0 (L.count 0) F)) := by
  induction L generalizing F with
  | nil => rfl
  | cons i L ih =>
    rw [act, ih]
    fin_cases i <;> simp [iter, iter_commute]

private theorem mixed_zero {F : Poly} (hq : pderiv 0 (pderiv 1 F) = 0)
    (i j k : ℕ) : iter 2 k (iter 1 (j+1) (iter 0 (i+1) F)) = 0 := by
  rw [iter, iter, ← iter_commute, commute F 1 0, hq, iter_zero, iter_zero, iter_zero]

private theorem split_moments {F : Poly} (hq : pderiv 0 (pderiv 1 F) = 0) :
    ∃ m n : ℕ → ℂ, ∀ L : List (Fin 3), L.length = 6 →
      eval (0 : Fin 3 → ℂ) (act F L) =
        (m (L.count 0) * 0^(L.count 1) + n (L.count 1) * 0^(L.count 0)) * 720 := by
  let m := fun i => eval (0 : Fin 3 → ℂ) (iter 2 (6-i) (iter 0 i F)) / 720
  let n := fun j => if j = 0 then (0 : ℂ)
    else eval (0 : Fin 3 → ℂ) (iter 2 (6-j) (iter 1 j F)) / 720
  refine ⟨m, n, ?_⟩
  intro L hl
  rw [act_sorted]
  have hc := count_total L
  by_cases hj : L.count 1 = 0
  · have e : 6 - L.count 0 = L.count 2 := by omega
    simp [m, n, hj, iter, e]
  by_cases hi : L.count 0 = 0
  · have e : 6 - L.count 1 = L.count 2 := by omega
    simp [m, n, hj, hi, zero_pow hj, iter, e]
  obtain ⟨i, hi'⟩ := Nat.exists_eq_succ_of_ne_zero hi
  obtain ⟨j, hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [zero_pow hj, zero_pow hi, hi', hj', mixed_zero hq]
  simp

private theorem act_add (F G : Poly) (L : List (Fin 3)) :
    act (F+G) L = act F L + act G L := by
  induction L generalizing F G with
  | nil => rfl
  | cons i L ih => simp only [act, map_add, ih]

private theorem atom_moment (L : List (Fin 3)) (w x y z : ℂ) :
    act (C w * lin x y z ^ L.length) L =
      C (w * x^(L.count 0) * y^(L.count 1) * z^(L.count 2) *
        (L.length.factorial : ℂ)) := by
  induction L generalizing w with
  | nil => simp [act]
  | cons i L ih =>
    rw [act, List.length_cons, diff, Nat.add_sub_cancel, ih, Nat.factorial_succ]
    apply congrArg C
    fin_cases i <;> simp [pow_succ] <;> ring

private def atoms (w x y z : Fin 6 → ℂ) : Poly :=
  ∑ i, C (w i) * lin (x i) (y i) (z i) ^ 6

private theorem atoms_homogeneous (w x y z : Fin 6 → ℂ) :
    (atoms w x y z).IsHomogeneous 6 := by
  apply IsHomogeneous.sum
  intro i _
  have hl : (lin (x i) (y i) (z i)).IsHomogeneous 1 :=
    ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add
      (isHomogeneous_C_mul_X _ _)
  exact (hl.pow 6).C_mul _

private theorem eval_atoms (w x y z : Fin 6 → ℂ) (L : List (Fin 3)) (hl : L.length = 6) :
    eval (0 : Fin 3 → ℂ) (act (atoms w x y z) L) =
      (∑ i, w i * x i^(L.count 0) * y i^(L.count 1) * z i^(L.count 2)) * 720 := by
  rw [atoms, act_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have ha := atom_moment L (w i) (x i) (y i) (z i)
  rw [hl] at ha
  rw [ha, eval_C]
  norm_num [Nat.factorial]

private theorem restrict_atom (w u v : ℂ) (a b c : ℕ) (h : a+b+c=6) :
    w*u^(6-a)*v^a*0^b = w*v^a*0^b*u^c := by
  by_cases hb : b = 0
  · rw [show 6-a = c by omega]
    ring
  · simp [zero_pow hb]

end ConicApolar

/-- An apolar product of two distinct coordinate directions costs at
most twelve powers, six supported on each line. -/
theorem split_apolar {F : Poly} (hh : F.IsHomogeneous 6)
    (hq : pderiv 0 (pderiv 1 F) = 0) : Length F 12 := by
  obtain ⟨m,n,hmn⟩ := split_moments hq
  obtain ⟨w,u,v,hm⟩ := Moments.sextic m
  obtain ⟨d,p,q,hn⟩ := Moments.sextic n
  suffices e : F = atoms w v (fun _ => 0) u + atoms d (fun _ => 0) q p by
    rw [e]
    exact length_add (m := 6) (n := 6) ⟨w,v,fun _ => 0,u,rfl⟩ ⟨d,fun _ => 0,q,p,rfl⟩
  apply recover 6 _ _ hh ((atoms_homogeneous w v (fun _ => 0) u).add
    (atoms_homogeneous d (fun _ => 0) q p))
  intro L hl
  have hc := (count_total L).trans hl
  rw [hmn L hl, hm (L.count 0) (by omega), hn (L.count 1) (by omega),
      act_add, map_add, eval_atoms _ _ _ _ L hl, eval_atoms _ _ _ _ L hl, ← add_mul]
  apply congrArg (fun t : ℂ => t * 720)
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact restrict_atom _ _ _ _ _ _ hc
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [restrict_atom (d i) (p i) (q i) (L.count 1) (L.count 0) (L.count 2) (by omega)]
    ring

/-- A sextic independent of the first coordinate costs at most six powers. -/
theorem single_apolar {F : Poly} (hh : F.IsHomogeneous 6) (h : pderiv 0 F = 0) :
    Length F 6 := by
  let m := fun j : ℕ => eval (0 : Fin 3 → ℂ) (iter 2 (6-j) (iter 1 j F)) / 720
  obtain ⟨w,u,v,hm⟩ := Moments.sextic m
  suffices e : F = atoms w (fun _ => 0) v u from ⟨w, fun _ => 0, v, u, e⟩
  apply recover 6 _ _ hh (atoms_homogeneous w (fun _ => 0) v u)
  intro L hl
  have hc := (count_total L).trans hl
  rw [act_sorted, eval_atoms _ _ _ _ L hl]
  by_cases hi : L.count 0 = 0
  · have he : 6 - L.count 1 = L.count 2 := by omega
    have hv := hm (L.count 1) (by omega)
    unfold m at hv
    rw [div_eq_iff (by norm_num : (720 : ℂ) ≠ 0), he] at hv
    rw [hi, iter, hv]
    apply congrArg (fun t : ℂ => t * 720)
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_zero]
    ring
  · obtain ⟨i, hi'⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [hi', iter, h, iter_zero, iter_zero, iter_zero, map_zero]
    simp

/-- The double-line case with zero or pure first derivative. Subtract a
binary tangent sextic and use the binary bound on the residual form. -/
theorem pure_polar {F : Poly} (hh : F.IsHomogeneous 6) (c a b : ℂ)
    (h : pderiv 0 F = C c * lin 0 a b ^ 5) : Length F 12 := by
  let V := lin 0 a b
  let G : Poly := C c * V ^ 5 * X 0
  have hV : V.IsHomogeneous 1 :=
    ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add
      (isHomogeneous_C_mul_X _ _)
  have hG : G.IsHomogeneous 6 := ((hV.pow 5).C_mul c).mul (isHomogeneous_X _ _)
  have hV' : pderiv 0 V = 0 := by simp [V, lin]
  have hG' : pderiv 0 G = C c * V ^ 5 := by
    simp [G, hV']
  have hres : pderiv 0 (F - G) = 0 := by
    rw [map_sub, h, hG']
    exact sub_self _
  have hg : Length G 6 := by
    let m : ℕ → ℂ := fun j => if j = 1 then c / 6 else 0
    have hx : IsLinearForm (X 0) := ⟨1, 0, 0, by simp [lin]⟩
    have hv : IsLinearForm V := ⟨0, a, b, rfl⟩
    have e : G = binaryForm m V (X 0) := by
      rw [MvPolynomial.funext_iff]
      intro x
      simp [G, binaryForm, m]
      ring_nf
      simp
    rw [e]
    exact binary_six m hv hx
  simpa only [sub_add_cancel] using length_add (single_apolar (hh.sub hG) hres) hg

end TernarySextic.Cpx
