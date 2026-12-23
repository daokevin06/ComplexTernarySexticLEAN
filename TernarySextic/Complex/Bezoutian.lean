import TernarySextic.Complex
import TernarySextic.Complex.Pencil
import TernarySextic.Complex.QuadraticProducts

/-!
# The plane Bézoutian

For a cubic and a quartic, take the determinant of their two divided
differences and the equation of an affine chart. At two different
intersection points this determinant vanishes. On the diagonal it is
the Jacobian. Thus the twelve simple points have degree-five separators.

For the multivariate construction see Brazelton, McKean and Pauli,
_Bézoutians and the A¹-degree_, arXiv:2103.16614, Definition 3.1 and
Proposition 3.3. Their diagonal identity specializes to the Jacobian of
the chart equation, the cubic and the quartic. Here we telescope products
of linear forms and work directly at pairs of points.

The determinant has combined degree five, so one side of every monomial
has degree at most two. Its diagonal evaluation matrix factors through
the six quadratic evaluations on one side and a space of dimension six
on the other. Full rank forces the quadratic evaluations to be injective.
-/

noncomputable section
namespace TernarySextic.Cpx.Bezoutian
open CubicReduction QuarticBase MvPolynomial

def word (l : List Directions) (p : Directions) : ℂ :=
  (l.map (evDir p)).prod

private theorem word_append (l m : List Directions) (p : Directions) :
    word (l ++ m) p = word l p * word m p := by simp [word]

/-- Linear combinations of products of n linear factors, each evaluated
in either the first point or the second. -/
inductive Mixed : ℕ → (Directions → Directions → ℂ) → Prop
  | monomial (l m : List Directions) :
      Mixed (l.length + m.length) (fun x y => word l x * word m y)
  | add {n f g} : Mixed n f → Mixed n g → Mixed n (fun x y => f x y + g x y)
  | scale {n f} (c : ℂ) : Mixed n f → Mixed n (fun x y => c * f x y)

namespace Mixed

private theorem mulWord {n : ℕ} {f : Directions → Directions → ℂ}
    (hf : Mixed n f) (l m : List Directions) :
    Mixed (n + (l.length + m.length)) (fun x y => f x y * (word l x * word m y)) := by
  induction hf with
  | monomial a b =>
    simpa only [List.length_append, word_append, add_assoc, add_left_comm, add_comm,
      mul_assoc, mul_left_comm, mul_comm] using monomial (a ++ l) (b ++ m)
  | add _ _ ha hb => simpa only [add_mul] using ha.add hb
  | scale c _ h => simpa only [mul_assoc] using h.scale c

theorem mul {n k : ℕ} {f g : Directions → Directions → ℂ}
    (hf : Mixed n f) (hg : Mixed k g) :
    Mixed (n+k) (fun x y => f x y * g x y) := by
  induction hg with
  | monomial l m => exact mulWord hf l m
  | add _ _ ha hb => simpa only [mul_add] using ha.add hb
  | scale c _ h => simpa only [mul_left_comm] using h.scale c

theorem sub {n : ℕ} {f g : Directions → Directions → ℂ}
    (hf : Mixed n f) (hg : Mixed n g) :
    Mixed n (fun x y => f x y - g x y) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

private theorem continuous_word (l : List Directions) :
    Continuous (word l) := by
  induction l with
  | nil =>
    change Continuous (fun _ : Directions => (1 : ℂ))
    exact continuous_const
  | cons a l ih =>
    have e : word (a::l) = fun x => evDir x a * word l x := by
      funext x
      simp [word]
    rw [e]
    refine Continuous.mul ?_ ih
    change Continuous (fun p : Directions => a 0*p 0 + a 1*p 1 + a 2*p 2)
    fun_prop

theorem continuous_left {n : ℕ} {f : Directions → Directions → ℂ}
    (hf : Mixed n f) (p : Directions) : Continuous (fun x => f x p) := by
  induction hf with
  | monomial l m => exact (continuous_word l).mul continuous_const
  | add _ _ ha hb => exact ha.add hb
  | scale _ _ h => exact continuous_const.mul h

end Mixed

abbrev Nodes := Fin 12 → Directions

private theorem low {p : Nodes} {A : Directions} (ha : ∀ i, evDir (p i) A = 1)
    (l : List Directions) (hl : l.length ≤ 2) :
    ∃ u : QuadCoords, ∀ i, quadValue (p i) u = word l (p i) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c,l⟩⟩⟩
  · exact ⟨product₂ A A, fun i => by simp [quadValue_product, ha, word]⟩
  · exact ⟨product₂ a A, fun i => by simp [quadValue_product, ha, word]⟩
  · exact ⟨product₂ a b, fun i => by simp [quadValue_product, word]⟩
  · simp at hl

private theorem split {p : Nodes} {A : Directions} (ha : ∀ i, evDir (p i) A = 1)
    {n : ℕ} {f : Directions → Directions → ℂ} (hf : Mixed n f) (hn : n ≤ 5) :
    ∃ u v : Fin 12 → QuadCoords, ∀ i j,
      f (p i) (p j) = quadValue (p i) (u j) + quadValue (p j) (v i) := by
  induction hf with
  | monomial l m =>
    by_cases hl : l.length ≤ 2
    · obtain ⟨w,hw⟩ := low ha l hl
      refine ⟨fun j => word m (p j) • w,0,fun i j => ?_⟩
      simp [hw,mul_comm]
    obtain ⟨w,hw⟩ := low ha m (by omega)
    refine ⟨0,fun i => word l (p i) • w,fun i j => ?_⟩
    simp [hw]
  | add _ _ ih ih' =>
    obtain ⟨u,v,h⟩ := ih hn
    obtain ⟨u',v',h'⟩ := ih' hn
    refine ⟨u+u',v+v',fun i j => ?_⟩
    simp only [h,h',Pi.add_apply,map_add]
    abel
  | scale c _ ih =>
    obtain ⟨u,v,h⟩ := ih hn
    refine ⟨c • u,c • v,fun i j => ?_⟩
    simp [h,mul_add]

def equation (a : Directions) : Poly := lin (a 0) (a 1) (a 2)

theorem equation_eval (p a : Directions) : eval p (equation a) = evDir p a := by
  simp [equation,lin,evDir]

theorem equation_one (a : Directions) : (equation a).IsHomogeneous 1 :=
  ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add
    (isHomogeneous_C_mul_X _ _)

theorem word_poly (l : List Directions) :
    ∃ G : Poly, G.IsHomogeneous l.length ∧ ∀ p, eval p G = word l p := by
  induction l with
  | nil => exact ⟨C 1,by apply isHomogeneous_C,fun p => by simp [word]⟩
  | cons a l ih =>
    obtain ⟨G,hG,he⟩ := ih
    refine ⟨G * equation a,hG.mul (equation_one _),fun p => ?_⟩
    rw [map_mul,he,equation_eval]
    simp [word,mul_comm]

private theorem vector_eta (p : Directions) : ![p 0,p 1,p 2] = p := by
  funext i
  fin_cases i <;> rfl

private theorem realize {p : Nodes} {A : Directions} (ha : ∀ i, evDir (p i) A = 1)
    {n : ℕ} {f : Directions → Directions → ℂ} (hf : Mixed n f) (hn : n ≤ 6) (j : Fin 12) :
    ∃ φ : Module.Dual ℂ Sextics, ∀ i,
      φ (power (p i 0) (p i 1) (p i 2)) = f (p i) (p j) := by
  induction hf with
  | monomial l m =>
    obtain ⟨G,hG,he⟩ := word_poly l
    have hs := hG.mul ((equation_one A).pow (6-l.length))
    simp only [one_mul, Nat.add_sub_of_le (show l.length ≤ 6 by omega)] at hs
    obtain ⟨φ,hφ⟩ := test_of_sextic hs
    refine ⟨word m (p j) • φ,fun i => ?_⟩
    rw [LinearMap.smul_apply,smul_eq_mul,hφ,vector_eta,map_mul,map_pow,
      equation_eval,ha,one_pow,mul_one,he,mul_comm]
  | add _ _ ih ih' =>
    obtain ⟨φ,hφ⟩ := ih hn
    obtain ⟨ψ,hψ⟩ := ih' hn
    exact ⟨φ+ψ,fun i => by rw [LinearMap.add_apply,hφ,hψ]⟩
  | scale c _ ih =>
    obtain ⟨φ,hφ⟩ := ih hn
    exact ⟨c • φ,fun i => by rw [LinearMap.smul_apply,smul_eq_mul,hφ]⟩


private theorem onto_of_diagonal {W : Type} [AddCommGroup W] [Module ℂ W]
    {L : W →ₗ[ℂ] (Fin 12 → ℂ)} {w : Fin 12 → W}
    (hne : ∀ i, L (w i) i ≠ 0) (hz : ∀ i j, i ≠ j → L (w j) i = 0) :
    Function.Surjective L := by
  intro f
  refine ⟨∑ j, (f j / L (w j) j) • w j,?_⟩
  funext i
  rw [map_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · rw [map_smul,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ (hne i)]
  · intro j _ hj
    rw [map_smul,Pi.smul_apply,hz i j (Ne.symm hj),smul_zero]
  · simp

private def both (p : Nodes) (v : Fin 12 → QuadCoords) :
    QuadCoords × Module.Dual ℂ QuadCoords →ₗ[ℂ] (Fin 12 → ℂ) where
  toFun w i := quadValue (p i) w.1 + w.2 (v i)
  map_add' := by
    intro w z
    funext i
    simp
    abel
  map_smul' := by
    intro c w
    funext i
    simp [mul_add]

set_option maxHeartbeats 600000 in
private theorem quadrics_injective {p : Nodes} {A : Directions}
    (ha : ∀ i, evDir (p i) A = 1) {B : Directions → Directions → ℂ}
    (hb : Mixed 5 B) (hn : ∀ i, B (p i) (p i) ≠ 0)
    (hz : ∀ i j, i ≠ j → B (p i) (p j) = 0)
    {u : QuadCoords} (hu : ∀ i, quadValue (p i) u = 0) : u = 0 := by
  obtain ⟨U,V,h⟩ := split ha hb (le_refl _)
  let w (j : Fin 12) := (U j,quadValue (p j))
  have hw (i j : Fin 12) : both p V (w j) i = B (p i) (p j) := (h i j).symm
  have hs : Function.Surjective (both p V) :=
    onto_of_diagonal (w := w) (fun i => by simpa only [hw] using hn i)
      (fun i j hij => by simpa only [hw] using hz i j hij)
  have hd := (both p V).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,
    show Module.finrank ℂ (Fin 12 → ℂ) = 12 by simp,
    show Module.finrank ℂ (QuadCoords × Module.Dual ℂ QuadCoords) = 12 by
      simp [Module.finrank_prod,QuadCoords]] at hd
  have he : Module.finrank ℂ (LinearMap.ker (both p V)) = 0 := by omega
  have hi : Function.Injective (both p V) := by
    apply LinearMap.ker_eq_bot.mp
    by_contra hker
    have hlt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hker)
    rw [he] at hlt
    exact Nat.not_lt_zero _ hlt
  have e : both p V (u,0) = both p V 0 := by
    funext i
    simp [both,hu]
  exact congrArg Prod.fst (hi e)

def cross (a b : Directions) : Directions :=
  ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]

private theorem third (a b c : ℂ) : ![a,b,c] 2 = c := rfl

def det (a b c : Directions) : ℂ := evDir (cross a b) c

theorem cofactor (v a b c : Directions) (i : Fin 3) : v i * det a b c =
    evDir v a * cross b c i + evDir v b * cross c a i + evDir v c * cross a b i := by
  fin_cases i <;> simp [det,evDir,cross,third] <;> ring!

theorem det_zero {v : Directions} (hv : v ≠ 0)
    {a b c : Directions} (ha : evDir v a = 0) (hb : evDir v b = 0) (hc : evDir v c = 0) :
    det a b c = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  suffices he : v i * det a b c = 0 from (mul_eq_zero.mp he).resolve_left hi
  rw [cofactor,ha,hb,hc]
  ring

/-- Divided differences of a form of degree n+1, written as a vector
of n-th degree forms in two points. -/
structure Differences (n : ℕ) (f : Directions → ℂ) where
  d : Directions → Directions → Directions
  degree : ∀ i, Mixed n (fun x y => d x y i)
  formula : ∀ x y, evDir (x-y) (d x y) = f x - f y

variable {q : CubicCoords} {P : Module.Dual ℂ QuarticColumns}

def quartic (P : Module.Dual ℂ QuarticColumns) (p : Directions) : ℂ := P (fourthPower p)

theorem ev_sub (a u v : Directions) : evDir (u-v) a = evDir u a - evDir v a := by
  simp [evDir]
  ring

private theorem mixed_sum {ι : Type} {n : ℕ} (s : Finset ι)
    (f : ι → Directions → Directions → ℂ) (h : ∀ i, Mixed n (f i)) :
    Mixed n (fun x y => ∑ i ∈ s, f i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz := (Mixed.monomial (List.replicate n 0) []).scale 0
    simpa using hz
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (h a).add ih

namespace Differences

def scale {n : ℕ} {f : Directions → ℂ} (D : Differences n f) (c : ℂ) :
    Differences n (fun x => c * f x) where
  d x y := c • D.d x y
  degree i := (D.degree i).scale c
  formula x y := by rw [map_smul,smul_eq_mul,D.formula,mul_sub]

def sum {ι : Type} [Fintype ι] {n : ℕ} (f : ι → Directions → ℂ)
    (D : ∀ i, Differences n (f i)) : Differences n (fun x => ∑ i, f i x) where
  d x y := ∑ i, (D i).d x y
  degree j := by
    simp only [Finset.sum_apply]
    exact mixed_sum _ (fun i x y => (D i).d x y j) (fun i => (D i).degree j)
  formula x y := by
    rw [map_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => (D i).formula x y)

private theorem linear (a : Directions) : Mixed 1 (fun x _ => evDir x a) := by
  simpa [word] using Mixed.monomial [a] []

private theorem right_word (l : List Directions) : Mixed l.length (fun _ y => word l y) := by
  simpa [word] using Mixed.monomial [] l

/-- Telescoping the factors of a monomial. -/
def monomial (a : Directions) (l : List Directions) :
    Differences l.length (word (a :: l)) :=
  match l with
  | [] =>
    { d := fun _ _ => a
      degree := fun i => by simpa [word] using (Mixed.monomial [] []).scale (a i)
      formula := fun x y => by simp [word,ev_sub] }
  | b :: m =>
    let D := monomial b m
    { d := fun x y => word (b::m) y • a + evDir x a • D.d x y
      degree := fun i => by
        have h := ((right_word (b::m)).scale (a i)).add
          (show Mixed (b::m).length (fun x y => evDir x a * D.d x y i) by
            simpa only [List.length_cons, Nat.add_comm 1] using (linear a).mul (D.degree i))
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (a i)] using h
      formula := fun x y => by
        rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,D.formula,ev_sub]
        simp [word]
        ring }

end Differences

private def axis (i : Fin 3) : Directions := Pi.single i 1

private def triple (i : Fin 10) : List Directions :=
  [axis (cubicAxes i).1,axis (cubicAxes i).2.1,axis (cubicAxes i).2.2]

private theorem triple_eval (p : Directions) (i : Fin 10) :
    word (triple i) p = V p i := by
  simp [word,triple,axis,evDir_single,V_apply,mul_assoc]

def cubicDiff (q : CubicCoords) : Differences 2 (value q) := by
  have he : value q = fun p => ∑ i, q i * word (triple i) p := by
    funext p
    simp [value_sum,triple_eval,mul_comm]
  rw [he]
  refine Differences.sum (fun i p => q i * word (triple i) p) ?_
  intro i
  exact (Differences.monomial (axis (cubicAxes i).1)
    [axis (cubicAxes i).2.1,axis (cubicAxes i).2.2]).scale (q i)

def basis (j : Fin 3) (i : Fin 10) : QuarticColumns :=
  (LinearMap.proj j : Form).smulRight (Pi.single i 1)

theorem fourth_expansion (p : Directions) :
    fourthPower p = ∑ j, ∑ i, (p j * V p i) • basis j i := by
  apply LinearMap.ext
  intro a
  funext k
  change evDir p a * V p k = _
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, basis, LinearMap.smulRight_apply, LinearMap.proj_apply]
  simp [Pi.single_apply,mul_ite,Fin.sum_univ_three,evDir]
  ring

def quarticDiff (P : Module.Dual ℂ QuarticColumns) : Differences 3 (quartic P) := by
  have he : quartic P = fun p =>
      ∑ j, ∑ i, P (basis j i) * word (axis j :: triple i) p := by
    funext p
    rw [quartic,fourth_expansion,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h : word (axis j :: triple i) p = p j * V p i := by
      rw [← triple_eval]
      simp [word,axis,evDir_single]
    rw [map_smul,smul_eq_mul,h,mul_comm]
  rw [he]
  refine Differences.sum (fun j p => ∑ i, P (basis j i) * word (axis j :: triple i) p) ?_
  intro j
  refine Differences.sum (fun i p => P (basis j i) * word (axis j :: triple i) p) ?_
  intro i
  exact (Differences.monomial (axis j) (triple i)).scale (P (basis j i))


/-- Twelve distinct simple points of a cubic and a quartic, normalized
in a common affine chart. The last test is the affine Jacobian. -/
structure Transverse (q : CubicCoords) (P : Module.Dual ℂ QuarticColumns) (p : Nodes) where
  A : Directions
  Q : Differences 2 (value q)
  R : Differences 3 (quartic P)
  chart : ∀ i, evDir (p i) A = 1
  distinct : Function.Injective p
  onQ : ∀ i, value q (p i) = 0
  onR : ∀ i, quartic P (p i) = 0
  simple : ∀ i, det A (Q.d (p i) (p i)) (R.d (p i) (p i)) ≠ 0

namespace Transverse
variable {p : Nodes} (T : Transverse q P p)

def B (x y : Directions) : ℂ := det T.A (T.Q.d x y) (T.R.d x y)

theorem degree : Mixed 5 T.B := by
  have m (i j k : Fin 3) :
      Mixed 5 (fun x y => T.R.d x y k *
        (T.A i * T.Q.d x y j - T.A j * T.Q.d x y i)) :=
    (T.R.degree k).mul (((T.Q.degree j).scale (T.A i)).sub ((T.Q.degree i).scale (T.A j)))
  exact ((m 1 2 0).add (m 2 0 1)).add (m 0 1 2)

theorem off_diagonal (i j : Fin 12) (hij : i ≠ j) : T.B (p i) (p j) = 0 := by
  apply det_zero (sub_ne_zero.mpr (T.distinct.ne hij))
  · have h : evDir (p i - p j) T.A = evDir (p i) T.A - evDir (p j) T.A := by
      simp [evDir]
      ring
    rw [h,T.chart,T.chart,sub_self]
  · rw [T.Q.formula,T.onQ,T.onQ,sub_self]
  · rw [T.R.formula,T.onR,T.onR,sub_self]

include T in
theorem separators :
    Function.Surjective (sampleTests (fun i => p i 0) (fun i => p i 1) (fun i => p i 2)) := by
  choose φ hφ using realize T.chart T.degree (by decide)
  apply onto_of_diagonal (w := φ)
  · intro i
    change φ i (power (p i 0) (p i 1) (p i 2)) ≠ 0
    rw [hφ]
    exact T.simple i
  · intro i j hij
    change φ j (power (p i 0) (p i 1) (p i 2)) = 0
    rw [hφ,T.off_diagonal i j hij]


open Filter Topology

private theorem continuous_difference {n : ℕ} {f : Directions → ℂ}
    (D : Differences n f) (x a : Directions) :
    Continuous (fun t : ℂ => evDir a (D.d (x+t • a) x)) := by
  have h (i : Fin 3) : Continuous (fun t : ℂ => D.d (x+t • a) x i) :=
    ((D.degree i).continuous_left x).comp
      (show Continuous (fun t : ℂ => x+t • a) by fun_prop)
  change Continuous (fun t : ℂ => D.d (x+t • a) x 0 * a 0 + D.d (x+t • a) x 1 * a 1 +
    D.d (x+t • a) x 2 * a 2)
  exact (((h 0).mul continuous_const).add ((h 1).mul continuous_const)).add
    ((h 2).mul continuous_const)

/-- On the diagonal, a divided difference gives every directional derivative. -/
theorem diagonal {n : ℕ} {f : Directions → ℂ} (D : Differences n f) (x a : Directions) :
    HasDerivAt (fun t : ℂ => f (x+t • a)) (evDir a (D.d x x)) (0 : ℂ) := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h := (continuous_difference D x a).tendsto (0 : ℂ)
  simp only [zero_smul,add_zero] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have e := D.formula (x+t • a) x
  rw [add_sub_cancel_left] at e
  rw [slope_def_field,sub_zero,zero_smul,add_zero,← e,eq_div_iff (show t ≠ 0 from ht)]
  simp [evDir]
  ring

private theorem difference_line {n : ℕ} {f : Directions → ℂ}
    (D : Differences n f) {x : Directions} (hx : f x = 0) (a : Directions) (t : ℂ) :
    f (x+t • a) = t * evDir a (D.d (x+t • a) x) := by
  have e := D.formula (x+t • a) x
  rw [add_sub_cancel_left,hx,sub_zero] at e
  rw [← e]
  simp [evDir]
  ring

private theorem continuous_V : Continuous V := by
  apply continuous_pi
  intro i
  simp only [V_apply]
  fun_prop

private theorem continuous_quad (u : QuadCoords) : Continuous (fun p => quadValue p u) := by
  change Continuous (fun p : Directions => quadEval u (p 0) (p 1) (p 2))
  unfold quadEval
  fun_prop

set_option maxHeartbeats 800000 in
include T in
private theorem vanish {r : Module.Dual ℂ CubicCoords} {u : QuadCoords}
    (h : ∀ z, value q z * r (V z) + quadValue z u * quartic P z = 0)
    (i : Fin 12) : quadValue (p i) u = 0 := by
  let x := p i
  let a := cross T.A (T.Q.d x x)
  let z := fun t : ℂ => x+t • a
  let g := fun t : ℂ => evDir a (T.Q.d (z t) x) * r (V (z t)) +
    quadValue (z t) u * evDir a (T.R.d (z t) x)
  have cz : Continuous z := by
    unfold z
    fun_prop
  have cg : Continuous g :=
    ((continuous_difference T.Q x a).mul
      (r.continuous_of_finiteDimensional.comp (continuous_V.comp cz))).add
      (((continuous_quad u).comp cz).mul (continuous_difference T.R x a))
  have gz : g =ᶠ[𝓝[≠] (0 : ℂ)] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have e := h (p i+t • a)
    rw [difference_line T.Q (T.onQ i),difference_line T.R (T.onR i)] at e
    have e' : t * g t = 0 := by
      unfold g z x
      linear_combination e
    exact (mul_eq_zero.mp e').resolve_left ht
  have cg0 : Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 (g 0)) :=
    (cg.tendsto _).mono_left nhdsWithin_le_nhds
  have he : g 0 = 0 := tendsto_nhds_unique cg0 (tendsto_const_nhds.congr' gz.symm)
  have ha : evDir a (T.Q.d x x) = 0 := by
    simp [a,evDir,cross,third]
    ring
  simp only [g,z,zero_smul,add_zero,ha,zero_mul,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_right (T.simple i)

private theorem cancel {r : Module.Dual ℂ CubicCoords} (hq : q ≠ 0)
    (h : ∀ z, value q z * r (V z) = 0) : r = 0 := by
  let c : CubicCoords := fun i => r (Pi.single i 1)
  have e (v : CubicCoords) : r v = ∑ i, v i * c i := by
    have hv : ∑ i, v i • (Pi.single i (1 : ℂ) : CubicCoords) = v := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    conv_lhs => rw [← hv,map_sum]
    simp [c]
  have hc : c = 0 := by
    by_contra hn
    obtain ⟨z,hz,hw⟩ := common_point hq hn
    have hv := h z
    rw [e] at hv
    exact mul_ne_zero hz hw hv
  apply LinearMap.ext
  intro v
  rw [e,hc]
  simp

set_option maxHeartbeats 600000 in
include T in
theorem independent (hq : q ≠ 0) : Function.Injective (multiples q P) := by
  suffices h : ∀ w, multiples q P w = 0 → w = 0 by
    intro w w' he
    exact sub_eq_zero.mp (h (w-w') (by rw [map_sub,he,sub_self]))
  intro w hw
  have e (z : Directions) :
      value q z * w.1 (V z) + quadValue z w.2 * quartic P z = 0 := by
    have eq := multiples_eval q P w (z 0) (z 1) (z 2)
    rw [hw,LinearMap.zero_apply,vector_eta] at eq
    exact eq.symm
  have hu : w.2 = 0 :=
    quadrics_injective T.chart T.degree T.simple T.off_diagonal (T.vanish e)
  have hr : w.1 = 0 := cancel hq (fun z => by simpa [hu] using e z)
  exact Prod.ext hr hu

end Transverse

/-- The remaining geometric condition asks only for a transverse quartic
section of the reduced cubic. -/
def SimpleSection : Prop :=
  ∀ (F : Poly) (q : CubicCoords), F.IsHomogeneous 6 → middle F q = 0 →
    ¬ RepeatedLine q → QuarticsFree F →
    ∃ (P : Module.Dual ℂ QuarticColumns) (p : Nodes) (A : Directions),
      (∀ u, P (quarticContraction F u) = 0) ∧
      (∀ i, evDir (p i) A = 1) ∧ Function.Injective p ∧
      (∀ i, value q (p i) = 0) ∧ (∀ i, quartic P (p i) = 0) ∧
      ∀ i, det A ((cubicDiff q).d (p i) (p i)) ((quarticDiff P).d (p i) (p i)) ≠ 0

theorem sectionRanks (s : SimpleSection) : SectionRanks := by
  intro F q hf hq hr hb
  obtain ⟨P,p,A,hP,hA,hi,hc,hQ,hs⟩ := s F q hf hq hr hb
  let T : Transverse q P p := ⟨A,cubicDiff q,quarticDiff P,hA,hi,hc,hQ,hs⟩
  have hn : q ≠ 0 := by
    rintro rfl
    exact hr ⟨0,0,fun p => by simp [value]⟩
  refine ⟨P,fun i => p i 0,fun i => p i 1,fun i => p i 2,hP,T.onQ,?_,
    T.independent hn,T.separators⟩
  intro i
  rw [vector_eta]
  exact T.onR i

end TernarySextic.Cpx.Bezoutian
