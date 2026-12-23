import TernarySextic.Complex.QuadraticProducts
import TernarySextic.Complex.Pencil

/-!
# Base points of the quartic system

A quantitative form of Lemma 2.1 in degree six. Write a base point as
`D F = p⁴`. For two different base points the corresponding quadratics
vanish at each other's point, by symmetry of polarisation. If there were
seven points, the last five quadratics would therefore lie in the
four-dimensional space of quadratics through the first two. They are
independent, since interpolation of five distinct fourth powers is possible by
products of four lines.
-/

noncomputable section
namespace TernarySextic.Cpx

namespace QuarticBase

/-- Apply two linear tests and one quadratic test to a quartic. -/
private def test (a b : Directions) (u : QuadCoords) : Module.Dual ℂ QuarticColumns where
  toFun L := pairCubic (timesQuad u b) (L a)
  map_add' := by
    intro L M
    rw [LinearMap.add_apply, map_add]
  map_smul' := by
    intro c L
    rw [LinearMap.smul_apply, map_smul, RingHom.id_apply]

private theorem test_eval (a b p : Directions) (u : QuadCoords) :
    test a b u (fourthPower p) = evDir p a * (quadValue p u * evDir p b) := by
  change pairCubic (timesQuad u b) (evDir p a • cubicValues (p 0) (p 1) (p 2)) = _
  rw [map_smul, smul_eq_mul, pair_power, eval_times_quad]
  rfl

private theorem exchange {F : Poly} (hf : F.IsHomogeneous 6)
    (a : Directions) (u v : QuadCoords) :
    test a a u (quarticContraction F v) = test a a v (quarticContraction F u) :=
  pair_middle hf (timesQuad u a) (timesQuad v a)

/-- A line with different vanishing behaviour at the two points. -/
def Apart (p q : Directions) : Prop :=
  ∃ a : Directions, evDir p a ≠ 0 ∧ evDir q a = 0

theorem cross_zero {F : Poly} (hf : F.IsHomogeneous 6)
    {p q : Directions} {u v : QuadCoords}
    (hp : quarticContraction F u = fourthPower p)
    (hq : quarticContraction F v = fourthPower q)
    (h : Apart p q) : quadValue p v = 0 := by
  obtain ⟨a,ha,hb⟩ := h
  have e := exchange hf a v u
  rw [hp,hq,test_eval,test_eval,hb,zero_mul] at e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ha)).resolve_right ha

set_option maxHeartbeats 500000 in
private theorem interpolate (r : Fin 5 → Directions)
    (sep : ∀ i j, i ≠ j → Apart (r i) (r j)) (i : Fin 5) :
    ∃ ψ : Module.Dual ℂ QuarticColumns, ψ (fourthPower (r i)) ≠ 0 ∧
      ∀ j, j ≠ i → ψ (fourthPower (r j)) = 0 := by
  let e (i : Fin 5) (k : Fin 4) : Fin 5 := if i = k.castSucc then 4 else k.castSucc
  have ho : ∀ (i : Fin 5) (k : Fin 4), i ≠ e i k := by decide
  have hc : ∀ i j : Fin 5, j ≠ i →
      j = e i 0 ∨ j = e i 1 ∨ j = e i 2 ∨ j = e i 3 := by decide
  have lines (k : Fin 4) : ∃ a, evDir (r i) a ≠ 0 ∧ evDir (r (e i k)) a = 0 :=
    sep i (e i k) (ho i k)
  choose a ha hz using lines
  refine ⟨test (a 0) (a 1) (product₂ (a 2) (a 3)), ?_, ?_⟩
  · rw [test_eval,quadValue_product]
    exact mul_ne_zero (ha 0) (mul_ne_zero (mul_ne_zero (ha 2) (ha 3)) (ha 1))
  · intro j hj
    rw [test_eval,quadValue_product]
    rcases hc i j hj with h | h | h | h <;> rw [h] <;> simp [hz]

private theorem quadValue_surjective {p q : Directions} (hp : Apart p q) (hq : Apart q p) :
    Function.Surjective ((quadValue p).prod (quadValue q)) := by
  obtain ⟨a,ha,ha'⟩ := hp
  obtain ⟨b,hb,hb'⟩ := hq
  rintro ⟨x,y⟩
  refine ⟨(x / (evDir p a * evDir p a)) • product₂ a a +
      (y / (evDir q b * evDir q b)) • product₂ b b, ?_⟩
  apply Prod.ext
  · change quadValue p _ = x
    rw [map_add, map_smul, map_smul, quadValue_product, quadValue_product, hb']
    simp [div_mul_cancel₀ _ (mul_ne_zero ha ha)]
  · change quadValue q _ = y
    rw [map_add, map_smul, map_smul, quadValue_product, quadValue_product, ha']
    simp [div_mul_cancel₀ _ (mul_ne_zero hb hb)]

/-- Lemma 2.1 for sextics, in the stronger form that the base locus of
the quartics has at most six projectively distinct points. -/
theorem at_most_six {F : Poly} (hf : F.IsHomogeneous 6)
    (p : Fin 7 → Directions) (sep : ∀ i j, i ≠ j → Apart (p i) (p j)) :
    ¬ ∀ i, fourthPower (p i) ∈ LinearMap.range (quarticContraction F) := by
  intro h
  have lifts (i : Fin 7) : ∃ u, quarticContraction F u = fourthPower (p i) := h i
  choose d hd using lifts
  let k (i : Fin 5) : Fin 7 := i.succ.succ
  have hk : ∀ i j, i ≠ j → k i ≠ k j := by decide
  have h0 : ∀ i, (0 : Fin 7) ≠ k i := by decide
  have h1 : ∀ i, (1 : Fin 7) ≠ k i := by decide
  let E := (quadValue (p 0)).prod (quadValue (p 1))
  have hs : Function.Surjective E :=
    quadValue_surjective (sep 0 1 (by decide)) (sep 1 0 (by decide))
  have hker (i : Fin 5) : d (k i) ∈ LinearMap.ker E := by
    apply LinearMap.mem_ker.mpr
    exact Prod.ext (cross_zero hf (hd 0) (hd (k i)) (sep _ _ (h0 i)))
      (cross_zero hf (hd 1) (hd (k i)) (sep _ _ (h1 i)))
  let D (i : Fin 5) : LinearMap.ker E := ⟨d (k i), hker i⟩
  have hi : LinearIndependent ℂ D := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    obtain ⟨ψ,hn,hz⟩ := interpolate (fun j => p (k j))
      (fun j l hjl => sep _ _ (hk j l hjl)) i
    let T := (ψ.comp (quarticContraction F)).comp (LinearMap.ker E).subtype
    have he (j : Fin 5) : T (D j) = ψ (fourthPower (p (k j))) := congrArg ψ (hd _)
    have eqn := congrArg T hc
    rw [map_sum, map_zero, Finset.sum_eq_single i] at eqn
    · rw [map_smul,he,smul_eq_mul] at eqn
      exact (mul_eq_zero.mp eqn).resolve_right hn
    · intro j _ hj
      rw [map_smul,he,hz j hj,smul_zero]
    · simp
  have lower := hi.fintype_card_le_finrank
  have upper := E.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,
    show Module.finrank ℂ (ℂ × ℂ) = 2 by simp [Module.finrank_prod],
    show Module.finrank ℂ QuadCoords = 6 by simp [QuadCoords]] at upper
  rw [Fintype.card_fin] at lower
  omega

open MvPolynomial CubicReduction

private theorem not_apart_smul {p q : Directions} (hq : q ≠ 0) (h : ¬ Apart p q) :
    ∃ c : ℂ, p = c • q := by
  obtain ⟨i,hi⟩ : ∃ i, q i ≠ 0 := by
    by_contra! hzero
    exact hq (funext hzero)
  refine ⟨p i / q i, ?_⟩
  funext j
  have e : q i * p j - q j * p i = 0 := by
    by_contra hn
    apply h
    refine ⟨q i • (Pi.single j 1 : Directions) - q j • (Pi.single i 1 : Directions), ?_, ?_⟩
    · rwa [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, evDir_single, evDir_single]
    · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, evDir_single, evDir_single]
      ring
  change p j = p i / q i * q j
  rw [div_mul_eq_mul_div, eq_div_iff hi, mul_comm, mul_comm (p i)]
  exact sub_eq_zero.mp e

theorem fourth_smul (p : Directions) (c : ℂ) :
    fourthPower (c • p) = c^4 • fourthPower p := by
  apply LinearMap.ext
  intro a
  funext i
  change evDir (c • p) a * V (c • p) i = c^4 * (evDir p a * V p i)
  rw [V_apply, V_apply]
  simp [evDir]
  ring

private def quadratic (u : QuadCoords) : Poly :=
  C (u 0) * X 0 ^ 2 + C (u 1) * X 0 * X 1 + C (u 2) * X 0 * X 2 +
  C (u 3) * X 1 ^ 2 + C (u 4) * X 1 * X 2 + C (u 5) * X 2 ^ 2

private theorem eval_quadratic (u : QuadCoords) (p : Directions) :
    eval p (quadratic u) = quadValue p u := by
  simp [quadratic, quadValue, quadEval]

private theorem fourth_nz {p : Directions} (hp : p ≠ 0) : fourthPower p ≠ 0 := by
  intro h
  have h0 := congrFun (LinearMap.congr_fun h ![1,0,0]) 0
  have h1 := congrFun (LinearMap.congr_fun h ![0,1,0]) 6
  have h2 := congrFun (LinearMap.congr_fun h ![0,0,1]) 9
  simp [fourthPower, evDir, cubicValues, cubicAxes] at h0 h1 h2
  apply hp
  funext i
  fin_cases i <;> simp [h0,h1,h2]

private theorem quadratic_ne {F : Poly} (hf : F.IsHomogeneous 6) {u : QuadCoords}
    {p : Directions} (hp : p ≠ 0) (h : quarticContraction F u = fourthPower p) :
    quadratic u ≠ 0 := by
  intro he
  have hz (x y z : ℂ) : quadEval u x y z = 0 := by
    have hy := eval_quadratic u ![x,y,z]
    rw [he, map_zero] at hy
    exact hy.symm
  obtain ⟨n,c,x,y,z,hd⟩ := exists_length hf
  apply fourth_nz hp
  rw [← h, quartic_expansion hd]
  simp [hz]

private theorem different {F : Poly} (hi : Function.Injective (quarticContraction F))
    {p q a : Directions} {u v : QuadCoords} (hp : p ≠ 0) (hq : q ≠ 0)
    (hu : quarticContraction F u = fourthPower p)
    (hv : quarticContraction F v = fourthPower q)
    (hd : quadValue a u = 0) (he : quadValue a v ≠ 0) : Apart p q ∧ Apart q p := by
  constructor
  · by_contra h
    obtain ⟨c,hc⟩ := not_apart_smul hq h
    have nz : c ≠ 0 := by
      rintro rfl
      exact hp (by simpa using hc)
    have heq : u = c^4 • v := hi (by rw [map_smul,hu,hv,hc,fourth_smul])
    rw [heq,map_smul,smul_eq_mul] at hd
    exact mul_ne_zero (pow_ne_zero _ nz) he hd
  · by_contra h
    obtain ⟨c,hc⟩ := not_apart_smul hp h
    have heq : v = c^4 • u := hi (by rw [map_smul,hv,hu,hc,fourth_smul])
    exact he (by rw [heq,map_smul,hd,smul_zero])

/-- Avoid the preimages of all quartic base points, while staying off
any prescribed hypersurface. -/
theorem avoid {F : Poly} (hf : F.IsHomogeneous 6)
    (hi : Function.Injective (quarticContraction F)) {G : Poly} (hg : G ≠ 0) :
    ∃ a : Directions, eval a G ≠ 0 ∧ ∀ p : Directions, p ≠ 0 →
      ∀ u, quarticContraction F u = fourthPower p → quadValue a u ≠ 0 := by
  by_contra h
  push_neg at h
  have many (n : ℕ) : ∃ p : Fin n → Directions, (∀ i j, i ≠ j → Apart (p i) (p j)) ∧
      ∀ i, p i ≠ 0 ∧ ∃ u, quarticContraction F u = fourthPower (p i) := by
    induction n with
    | zero =>
      exact ⟨0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨p,sep,hp⟩ := ih
      choose u hu using fun i => (hp i).2
      have ne : G * ∏ i, quadratic (u i) ≠ 0 :=
        mul_ne_zero hg (Finset.prod_ne_zero_iff.mpr (fun i _ => quadratic_ne hf (hp i).1 (hu i)))
      rw [Ne, MvPolynomial.funext_iff] at ne
      push_neg at ne
      obtain ⟨a,ha⟩ := ne
      rw [map_mul, map_prod, map_zero] at ha
      obtain ⟨b,hb,v,hv,hz⟩ := h a (left_ne_zero_of_mul ha)
      have he (i : Fin n) : quadValue a (u i) ≠ 0 := by
        rw [← eval_quadratic]
        exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha) i (Finset.mem_univ i)
      have cross (i : Fin n) := different hi hb (hp i).1 hv (hu i) hz (he i)
      refine ⟨Fin.cons b p, ?_, ?_⟩
      · intro i j hij
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact (hij rfl).elim
        · exact (cross _).1
        · exact (cross _).2
        · exact sep _ _ (fun e => hij (congrArg Fin.succ e))
      · intro i
        cases i using Fin.cases
        · exact ⟨hb,v,hv⟩
        · exact hp _
  obtain ⟨p,sep,hp⟩ := many 7
  exact at_most_six hf p sep (fun i => (hp i).2)

def shift (F : Poly) (p : Directions) :=
  F - C (1 : ℂ) * lin (p 0) (p 1) (p 2) ^ 6

theorem shift_homogeneous {F : Poly} (hf : F.IsHomogeneous 6) (p : Directions) :
    (shift F p).IsHomogeneous 6 := by
  have hl : (lin (p 0) (p 1) (p 2)).IsHomogeneous 1 :=
    ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add
      (isHomogeneous_C_mul_X _ _)
  exact hf.sub ((hl.pow 6).C_mul _)

theorem length_of_shift {F : Poly} {p : Directions} {n : ℕ} (h : Length (shift F p) n) :
    Length F (n+1) := by
  have h₁ : Length (C (1 : ℂ) * lin (p 0) (p 1) (p 2) ^ 6) 1 := by
    refine ⟨fun _ => 1, fun _ => p 0, fun _ => p 1, fun _ => p 2, ?_⟩
    simp
  simpa only [shift, sub_add_cancel] using length_add h h₁

theorem middle_shift (F : Poly) (p : Directions) (r : CubicCoords) :
    middle (shift F p) r = middle F r - value r p • V p := by
  rw [shift, middle_sub_power, one_mul]
  rfl

theorem quartic_shift (F : Poly) (p : Directions) (u : QuadCoords) :
    quarticContraction (shift F p) u =
      quarticContraction F u - quadValue p u • fourthPower p := by
  apply LinearMap.ext
  intro a
  change middle (shift F p) (timesQuad u a) =
    middle F (timesQuad u a) - quadValue p u • (evDir p a • V p)
  rw [middle_shift, ← mul_smul]
  unfold value
  rw [eval_times_quad]
  rfl

/-- A perturbation off a kernel cubic cuts the middle kernel by one
evaluation functional. -/
theorem ker_shift {F : Poly} (hf : F.IsHomogeneous 6) {q : CubicCoords}
    (hq : middle F q = 0) {p : Directions} (he : value q p ≠ 0) :
    LinearMap.ker (middle (shift F p)) =
      LinearMap.ker (middle F) ⊓ LinearMap.ker (cubicEval (p 0) (p 1) (p 2)) := by
  ext r
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.mem_ker,
    middle_shift, sub_eq_zero]
  change middle F r = value r p • V p ↔ middle F r = 0 ∧ value r p = 0
  constructor
  · intro h
    have e := pair_middle hf q r
    rw [hq,map_zero,h,map_smul,smul_eq_mul] at e
    have hr : value r p = 0 := (mul_eq_zero.mp e).resolve_right he
    exact ⟨by rw [h,hr,zero_smul],hr⟩
  · rintro ⟨ht,hr⟩
    rw [ht,hr,zero_smul]

private theorem point_ne {q : CubicCoords} {p : Directions}
    (he : value q p ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact he (by simp [value_sum,V_apply])

private theorem pure_test (p : Directions) (q : CubicCoords) (a : Directions) :
    pairCubic q (fourthPower p a) = evDir p a * value q p := by
  change pairCubic q (evDir p a • V p) = _
  rw [map_smul,smul_eq_mul]
  rfl

private theorem apolar_test {F : Poly} (hf : F.IsHomogeneous 6) {q : CubicCoords}
    (hq : middle F q = 0) (u : QuadCoords) (a : Directions) :
    pairCubic q (quarticContraction F u a) = 0 := by
  change pairCubic q (middle F (timesQuad u a)) = 0
  rw [pair_middle hf, hq, map_zero]

/-- Subtraction of the sixth power cannot create a new base point.
The kernel cubic would force such a point to coincide with the
perturbation point, and injectivity rules that out. -/
theorem free_shift {F : Poly} (hf : F.IsHomogeneous 6)
    (hi : Function.Injective (quarticContraction F)) {q : CubicCoords}
    (hq : middle F q = 0) {p : Directions} (he : value q p ≠ 0)
    (ha : ∀ y : Directions, y ≠ 0 →
      ∀ u, quarticContraction F u = fourthPower y → quadValue p u ≠ 0) :
    QuarticsFree (shift F p) := by
  intro y hy
  have hn : fourthPower y ∉ LinearMap.range (quarticContraction (shift F p)) := by
    rintro ⟨u,hu⟩
    rw [quartic_shift, sub_eq_iff_eq_add] at hu
    have hd : quadValue p u ≠ 0 := by
      intro h
      exact ha y hy u (by simpa [h] using hu) h
    have hp := point_ne he
    have prop : ¬ Apart p y := by
      rintro ⟨a,hp',hy'⟩
      have e := apolar_test hf hq u a
      rw [hu,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_eq_mul,
        pure_test,pure_test,hy',zero_mul,zero_add] at e
      exact mul_ne_zero hd (mul_ne_zero hp' he) e
    obtain ⟨c,hc⟩ := not_apart_smul hy prop
    have nz : c ≠ 0 := by
      rintro rfl
      exact hp (by simpa using hc)
    have hy' : y = c⁻¹ • p := by rw [hc, inv_smul_smul₀ nz]
    rw [hy',fourth_smul,← add_smul] at hu
    obtain ⟨i,hp'⟩ : ∃ i, p i ≠ 0 := by
      by_contra! h
      exact hp (funext h)
    have e := apolar_test hf hq u (Pi.single i 1)
    rw [hu, LinearMap.smul_apply, map_smul, smul_eq_mul, pure_test, evDir_single] at e
    have hz := (mul_eq_zero.mp e).resolve_right (mul_ne_zero hp' he)
    rw [hz,zero_smul] at hu
    have uz : u = 0 := hi (hu.trans (map_zero _).symm)
    exact hd (by rw [uz,map_zero])
  obtain ⟨φ,hφ,he'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  refine ⟨φ,hφ,?_⟩
  intro u
  have hm : φ (quarticContraction (shift F p) u) ∈
      (LinearMap.range (quarticContraction (shift F p))).map φ := ⟨_,⟨u,rfl⟩,rfl⟩
  rwa [he', Submodule.mem_bot] at hm

/-- Remove all quartic base points with one sixth power. The exceptional
set may be enlarged by any proper hypersurface G. -/
theorem perturb {F : Poly} (hf : F.IsHomogeneous 6)
    (hi : Function.Injective (quarticContraction F)) {q : CubicCoords}
    (hq : middle F q = 0) (hred : ¬ RepeatedLine q) {G : Poly} (hg : G ≠ 0) :
    ∃ p : Directions, eval p G ≠ 0 ∧ value q p ≠ 0 ∧ QuarticsFree (shift F p) ∧
      LinearMap.ker (middle (shift F p)) =
        LinearMap.ker (middle F) ⊓ LinearMap.ker (cubicEval (p 0) (p 1) (p 2)) := by
  have htest : cubicTest q ≠ 0 := by
    apply cubicTest_ne
    rintro rfl
    exact hred ⟨0,0,fun p => by simp [value]⟩
  obtain ⟨p,hp,ha⟩ := avoid hf hi (mul_ne_zero hg htest)
  rw [map_mul, eval_cubicTest] at hp
  have he : value q p ≠ 0 := right_ne_zero_of_mul hp
  exact ⟨p,left_ne_zero_of_mul hp,he,free_shift hf hi hq he ha,ker_shift hf hq he⟩

/-! ## Retaining a reduced kernel cubic

Choose two perturbation points x and z. Take a second kernel cubic r
through x and a translate s of q by r through z. If both are nonreduced,
the pencil s + t r has only finitely many nonreduced members by the
binary discriminant argument. Each of these exceptions imposes one
hypersurface to avoid when choosing the final perturbation point.
-/

private def slice (q r : CubicCoords) (p : Point) : Polynomial ℂ :=
  Polynomial.C (value q p) + Polynomial.X * Polynomial.C (value r p)

private def slicePart (q r : CubicCoords) (x y : Point) : Polynomial ℂ :=
  Polynomial.C ((2 : ℂ)⁻¹) * (slice q r (x+y) - slice q r (x-y)) - slice q r y

private def discriminant (q r : CubicCoords) (x y : Point) : Polynomial ℂ :=
  let a := slice q r x
  let b := slicePart q r x y
  let c := slicePart q r y x
  let d := slice q r y
  b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

private theorem discriminant_eval (q r : CubicCoords) (x y : Point) (t : ℂ) :
    (discriminant q r x y).eval t = discr (value (q+t • r) x)
      (part (value (q+t • r)) x y) (part (value (q+t • r)) y x) (value (q+t • r) y) := by
  simp [discriminant, slicePart, slice, discr, part, value, mul_comm t]

/-- A pencil with a reduced member and two different nonreduced members
has only finitely many nonreduced members. -/
private theorem pencil_exceptions {s r : CubicCoords} (hs : s ≠ 0) (hr : r ≠ 0)
    (hs' : RepeatedLine s) (hr' : RepeatedLine r) {t₀ : ℂ}
    (ht : ¬ RepeatedLine (s+t₀ • r)) :
    ∃ S : Finset ℂ, ∀ t ∉ S, ¬ RepeatedLine (s+t • r) := by
  classical
  have ne : ∃ x y, discriminant s r x y ≠ 0 := by
    by_contra! h
    obtain ⟨L,M,hL⟩ := hs'
    obtain ⟨A,B,hA⟩ := hr'
    obtain ⟨v,hv,hw⟩ := common_point hs hr
    obtain ⟨c,hc⟩ := same_repeated_factor hL hA (by
      intro t x y
      rw [← discriminant_eval, h, Polynomial.eval_zero]) hv hw
    apply ht
    refine ⟨L, M+(t₀*c^2) • B, fun p => ?_⟩
    have e : value (s+t₀ • r) p = value s p + t₀ * value r p := by
      simp [value]
    rw [e,hL,hA,hc,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      smul_eq_mul,smul_eq_mul]
    ring
  obtain ⟨x,y,h⟩ := ne
  have hf := Polynomial.finite_setOf_isRoot h
  refine ⟨hf.toFinset, ?_⟩
  rintro t hnot ⟨L,M,hLM⟩
  apply hnot
  rw [Set.Finite.mem_toFinset]
  change (discriminant s r x y).eval t = 0
  rw [discriminant_eval]
  exact discr_zero hLM x y

private theorem second_cubic {F : Poly} (h : MiddleRank F < 9) (x : Directions) :
    ∃ r : CubicCoords, r ≠ 0 ∧ middle F r = 0 ∧ value r x = 0 := by
  let K := LinearMap.ker (middle F)
  let E := (cubicEval (x 0) (x 1) (x 2)).comp K.subtype
  have hk : 2 ≤ Module.finrank ℂ K := by
    have hd := (middle F).finrank_range_add_finrank_ker
    rw [show Module.finrank ℂ CubicCoords = 10 by simp [CubicCoords]] at hd
    unfold MiddleRank at h
    unfold K
    omega
  by_contra! hn
  have inj : Function.Injective E := by
    intro a b e
    have hab : E (a-b) = 0 := by rw [map_sub,e,sub_self]
    apply sub_eq_zero.mp
    apply Subtype.ext
    by_contra hne
    exact hn (a-b).val hne (LinearMap.mem_ker.mp (a-b).property) hab
  have le := (LinearMap.range E).finrank_le
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_self] at le
  omega

/-- When a reduced kernel cubic is available in minimal degree three,
one perturbation suffices to obtain both a reduced kernel cubic and
a quartic system with empty base locus. -/
theorem reduced_perturb {F : Poly} (hf : F.IsHomogeneous 6)
    (hi : Function.Injective (quarticContraction F)) (h : MiddleRank F < 9)
    {q : CubicCoords} (hq : middle F q = 0) (hred : ¬ RepeatedLine q) :
    ∃ (p : Directions) (s : CubicCoords), middle (shift F p) s = 0 ∧
      ¬ RepeatedLine s ∧ QuarticsFree (shift F p) := by
  classical
  have keep {r : CubicCoords} {p : Directions} (hr : middle F r = 0) (he : value r p = 0) :
      middle (shift F p) r = 0 := by rw [middle_shift,hr,he,zero_smul,sub_zero]
  obtain ⟨x,_,hx,hx',_⟩ := perturb hf hi hq hred (one_ne_zero : (1 : Poly) ≠ 0)
  obtain ⟨r,hr,hr₀,hrx⟩ := second_cubic h x
  by_cases hr' : ¬ RepeatedLine r
  · exact ⟨x,r,keep hr₀ hrx,hr',hx'⟩
  obtain ⟨z,hz,_,hz',_⟩ := perturb hf hi hq hred (cubicTest_ne hr)
  rw [eval_cubicTest] at hz
  let t₀ := value q z / value r z
  let s := q - t₀ • r
  have hs₀ : middle F s = 0 := by simp [s,hq,hr₀]
  have hsz : value s z = 0 := by
    change value r z ≠ 0 at hz
    change cubicEval _ _ _ (q - t₀ • r) = 0
    rw [map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ (value q z) hz).symm
  by_cases hs' : ¬ RepeatedLine s
  · exact ⟨z,s,keep hs₀ hsz,hs',hz'⟩
  have htx (t : ℂ) : value (s+t • r) x = value q x := by
    unfold value at hrx ⊢
    simp [s,hrx]
  have hne (t : ℂ) : s+t • r ≠ 0 := by
    intro e
    exact hx (by rw [← htx t,e,value,map_zero])
  have hs : s ≠ 0 := by simpa using hne 0
  have ht : ¬ RepeatedLine (s+t₀ • r) := by simpa [s] using hred
  obtain ⟨S,hS⟩ := pencil_exceptions hs hr (not_not.mp hs') (not_not.mp hr') ht
  have hg : cubicTest r * ∏ t ∈ S, cubicTest (s+t • r) ≠ 0 :=
    mul_ne_zero (cubicTest_ne hr)
      (Finset.prod_ne_zero_iff.mpr (fun t _ => cubicTest_ne (hne t)))
  obtain ⟨p,hp,_,hp',_⟩ := perturb hf hi hq hred hg
  rw [map_mul,map_prod,eval_cubicTest] at hp
  have hrp : value r p ≠ 0 := left_ne_zero_of_mul hp
  let t := -value s p / value r p
  have htp : value (s+t • r) p = 0 := by
    unfold value
    rw [map_add,map_smul,smul_eq_mul]
    change value s p + (-value s p / value r p) * value r p = 0
    rw [div_mul_cancel₀ _ hrp,add_neg_cancel]
  have hnot : t ∉ S := by
    intro hmem
    have he := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hp) t hmem
    rw [eval_cubicTest] at he
    exact he htp
  exact ⟨p,s+t • r,keep (by simp [hs₀,hr₀]) htp,hS t hnot,hp'⟩

/-- The reduced cubic case of Proposition 2.2 for sextics, conditional
only on the quartic section step. -/
theorem reduced_thirteen (sec : QuarticSection) {F : Poly} (hf : F.IsHomogeneous 6)
    (hi : Function.Injective (quarticContraction F))
    {q : CubicCoords} (hq : middle F q = 0) (hred : ¬ RepeatedLine q) : Length F 13 := by
  by_cases h : 9 ≤ MiddleRank F
  · exact length_mono (reduced_cubic_twelve sec hf hq hred (quartics_free h)) (by decide)
  obtain ⟨p,s,hs,hs',hp⟩ := reduced_perturb hf hi (lt_of_not_ge h) hq hred
  exact length_of_shift (reduced_cubic_twelve sec (shift_homogeneous hf p) hs hs' hp)

end QuarticBase

end TernarySextic.Cpx
