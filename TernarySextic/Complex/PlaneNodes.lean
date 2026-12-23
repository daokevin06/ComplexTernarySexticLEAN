import TernarySextic.Complex.PlaneChart
import TernarySextic.Complex.Bezoutian
import TernarySextic.Complex.Perturb

/-!
# Twelve points from a transverse plane section

For each normalized zero z homogenize the second argument of the
Bézoutian as A(x)z. Cramer's rule gives the equations of the ray
through z after multiplication by this separator, modulo the two forms.
The homogeneous count then supplies twelve distinct normalized zeros.
-/

noncomputable section
namespace TernarySextic.Cpx.Bezoutian
open MvPolynomial CubicReduction PlaneCount

theorem word_smul (l : List Directions) (c : ℂ) (z : Directions) :
    word l (c • z) = c^l.length * word l z := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    have e (p : Directions) : word (a::l) p = evDir p a * word l p := by simp [word]
    rw [e,e,ih,List.length_cons,pow_succ]
    simp [evDir]
    ring

theorem homogenize {n : ℕ} {f : Directions → Directions → ℂ} (hf : Mixed n f)
    (A z : Directions) :
    ∃ Q : Poly, Q.IsHomogeneous n ∧ ∀ x, eval x Q = f x (evDir x A • z) := by
  induction hf with
  | monomial l m =>
    obtain ⟨G,hG,h⟩ := word_poly l
    have ha := (equation_one A).pow m.length
    rw [one_mul] at ha
    refine ⟨_, (hG.mul ha).C_mul (word m z),fun x => ?_⟩
    simp only [map_mul,map_pow,eval_C,h,equation_eval,word_smul]
    ring
  | add _ _ ih ih' =>
    obtain ⟨Q,hQ,h⟩ := ih
    obtain ⟨R,hR,k⟩ := ih'
    exact ⟨_,hQ.add hR,fun x => by simp only [map_add,h,k]⟩
  | scale c _ ih =>
    obtain ⟨Q,hQ,h⟩ := ih
    exact ⟨_,hQ.C_mul c,fun x => by simp only [map_mul,eval_C,h]⟩

theorem polynomial {n : ℕ} {f : Directions → ℂ}
    (D : Differences n f) (h : f 0 = 0) :
    ∃ Q : Poly, Q.IsHomogeneous (n+1) ∧ ∀ x, eval x Q = f x := by
  have h₁ (i : Fin 3) : Mixed 1 (fun (x _ : Directions) => x i) := by
    simpa [word,evDir_single] using Mixed.monomial [Pi.single i 1] []
  have h₂ (i : Fin 3) := (D.degree i).mul (h₁ i)
  have hh : Mixed (n+1) (fun x y => evDir x (D.d x y)) := ((h₂ 0).add (h₂ 1)).add (h₂ 2)
  obtain ⟨Q,hQ,e⟩ := homogenize hh 0 0
  refine ⟨Q,hQ,fun x => ?_⟩
  rw [e,smul_zero]
  simpa [h] using D.formula x 0

variable {q : CubicCoords} {P : Module.Dual ℂ QuarticColumns}

theorem value_smul (q : CubicCoords) (c : ℂ) (z : Directions) :
    value q (c • z) = c^3 * value q z := by
  rw [value_sum,value_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [V_apply]
  ring

theorem quartic_smul (P : Module.Dual ℂ QuarticColumns) (c : ℂ) (z : Directions) :
    quartic P (c • z) = c^4 * quartic P z := by
  rw [quartic,quartic,QuarticBase.fourth_smul,map_smul,smul_eq_mul]

def bez (A : Directions) (q : CubicCoords) (P : Module.Dual ℂ QuarticColumns)
    (x y : Directions) := det A ((cubicDiff q).d x y) ((quarticDiff P).d x y)

theorem degree_bez (A : Directions) : Mixed 5 (bez A q P) := by
  have m (i j k : Fin 3) :
      Mixed 5 (fun x y => (quarticDiff P).d x y k *
        (A i * (cubicDiff q).d x y j - A j * (cubicDiff q).d x y i)) :=
    ((quarticDiff P).degree k).mul
      ((((cubicDiff q).degree j).scale (A i)).sub (((cubicDiff q).degree i).scale (A j)))
  exact ((m 1 2 0).add (m 2 0 1)).add (m 0 1 2)

private theorem left_minor (A : Directions) (i : Fin 3) :
    Mixed 2 (fun x y => cross A ((cubicDiff q).d x y) i) := by
  have m (j k : Fin 3) := (((cubicDiff q).degree k).scale (A j)).sub
      (((cubicDiff q).degree j).scale (A k))
  fin_cases i
  · exact m 1 2
  · exact m 2 0
  · exact m 0 1

theorem right_minor (A : Directions) (i : Fin 3) :
    Mixed 3 (fun x y => cross ((quarticDiff P).d x y) A i) := by
  have m (j k : Fin 3) :
      Mixed 3 (fun x y => (quarticDiff P).d x y j * A k - (quarticDiff P).d x y k * A j) := by
    simpa only [mul_comm] using ((((quarticDiff P).degree j).scale (A k)).sub
      (((quarticDiff P).degree k).scale (A j)))
  fin_cases i
  · exact m 1 2
  · exact m 2 0
  · exact m 0 1

private theorem cramer (A z : Directions) (j : Fin 3)
    (ha : evDir z A = 1) (hq : value q z = 0) (hp : quartic P z = 0) (x : Directions) :
    let y := evDir x A • z
    x j * bez A q P x y =
      (value q x * cross ((quarticDiff P).d x y) A j +
      quartic P x * cross A ((cubicDiff q).d x y) j) +
      z j * (evDir x A * bez A q P x y) := by
  intro y
  have e : evDir (x-y) A = 0 := by
    have h : evDir (x-y) A = evDir x A - evDir x A * evDir z A := by
      simp [y,evDir]
      ring
    rw [h,ha,mul_one,sub_self]
  have hq' : value q y = 0 := by
    unfold y
    rw [value_smul,hq,mul_zero]
  have hp' : quartic P y = 0 := by
    unfold y
    rw [quartic_smul,hp,mul_zero]
  have h := cofactor (x-y) A ((cubicDiff q).d x y) ((quarticDiff P).d x y) j
  rw [e,zero_mul,zero_add,(cubicDiff q).formula,(quarticDiff P).formula,
    hq',hp',sub_zero,sub_zero,Pi.sub_apply] at h
  unfold bez
  rw [← h, show y j = evDir x A * z j by rfl]
  ring


/-- Generic transversality in an affine chart. No cardinality condition
is imposed on the zero set. -/
def RegularChart (A : Directions) (q : CubicCoords) (P : Module.Dual ℂ QuarticColumns) : Prop :=
  ∀ x : Directions, x ≠ 0 → value q x = 0 → quartic P x = 0 →
    evDir x A ≠ 0 ∧ det A ((cubicDiff q).d x x) ((quarticDiff P).d x x) ≠ 0

private abbrev Intersection (A : Directions) (q : CubicCoords)
    (P : Module.Dual ℂ QuarticColumns) :=
  {x : Directions // evDir x A = 1 ∧ value q x = 0 ∧ quartic P x = 0}

set_option maxHeartbeats 900000 in
private theorem cardinal {A : Directions} (hn : q ≠ 0) (h : RegularChart A q P)
    [Fintype (Intersection A q P)] : 12 ≤ Fintype.card (Intersection A q P) := by
  obtain ⟨Q,hQ,eQ⟩ := polynomial (cubicDiff q) (by simpa using value_smul q 0 0)
  obtain ⟨R,hR,eR⟩ := polynomial (quarticDiff P) (by simpa using quartic_smul P 0 0)
  have hq : Q ≠ 0 := by
    obtain ⟨x,hx,_⟩ := common_point hn hn
    intro hz
    exact hx (by rw [← eQ,hz,map_zero])
  choose B hB eB using fun z : Intersection A q P =>
    homogenize (degree_bez (q := q) (P := P) A) A z.val
  apply count_by_separators hQ hR hq (equation_one A) hB
  · intro x hx hy hz
    rw [eQ] at hx
    rw [eR] at hy
    by_contra hn'
    obtain ⟨ha,hd⟩ := h x hn' hx hy
    let z : Intersection A q P := ⟨(evDir x A)⁻¹ • x,by
      have e : evDir ((evDir x A)⁻¹ • x) A = (evDir x A)⁻¹ * evDir x A := by
        simp [evDir]
        ring
      rw [e,inv_mul_cancel₀ ha], by rw [value_smul,hx,mul_zero],
      by rw [quartic_smul,hy,mul_zero]⟩
    have he : evDir x A • z.val = x := smul_inv_smul₀ ha x
    have he' := hz z
    rw [eB,he] at he'
    exact hd he'
  · intro z j
    obtain ⟨U,_,hu⟩ := homogenize (right_minor (P := P) A j) A z.val
    obtain ⟨V,_,hv⟩ := homogenize (left_minor (q := q) A j) A z.val
    have e : X j * B z = Q * U + R * V + z.val j • (equation A ^ 1 * B z) := by
      rw [MvPolynomial.funext_iff]
      intro x
      simp only [pow_one,smul_eq_C_mul,map_add,map_mul,eval_C,eval_X,eB,eQ,eR,hu,hv,
        equation_eval]
      exact cramer A z.val j z.property.1 z.property.2.1 z.property.2.2 x
    rw [e]
    refine Expansion.add (Expansion.add (Expansion.equation ?_ U) (Expansion.equation ?_ V))
      (Expansion.scale _ (Expansion.node z 1))
    · simp
    · simp

theorem twelve {A : Directions} (hn : q ≠ 0) (h : RegularChart A q P) :
    ∃ p : Nodes, (∀ i, evDir (p i) A = 1) ∧ Function.Injective p ∧
      (∀ i, value q (p i) = 0) ∧ (∀ i, quartic P (p i) = 0) ∧
      ∀ i, det A ((cubicDiff q).d (p i) (p i)) ((quarticDiff P).d (p i) (p i)) ≠ 0 := by
  classical
  have hE : Nonempty (Fin 12 ↪ Intersection A q P) := by
    by_cases hf : Finite (Intersection A q P)
    · letI := Fintype.ofFinite (Intersection A q P)
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_fin]
      exact cardinal hn h
    letI : Infinite (Intersection A q P) := ⟨hf⟩
    let e : Fin 12 ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
    exact ⟨e.trans (Infinite.natEmbedding _)⟩
  obtain ⟨e⟩ := hE
  refine ⟨fun i => (e i).val,fun i => (e i).property.1,
    Subtype.val_injective.comp e.injective,fun i => (e i).property.2.1,
    fun i => (e i).property.2.2,fun i => ?_⟩
  have hx : (e i).val ≠ 0 := by
    intro he
    have := (e i).property.1
    simp [he,evDir] at this
  exact (h _ hx (e i).property.2.1 (e i).property.2.2).2

/-- The geometric input concerns only the choice of a quartic with a
regular section, containing no points outside one affine chart. -/
def RegularSections : Prop :=
  ∀ (F : Poly) (q : CubicCoords), F.IsHomogeneous 6 → middle F q = 0 →
    ¬ RepeatedLine q → QuarticsFree F →
    ∃ (P : Module.Dual ℂ QuarticColumns) (A : Directions),
      (∀ u, P (quarticContraction F u) = 0) ∧ RegularChart A q P

theorem simple_of_regular (s : RegularSections) : SimpleSection := by
  intro F q hf hq hr hb
  obtain ⟨P,A,hP,h⟩ := s F q hf hq hr hb
  have hn : q ≠ 0 := by
    rintro rfl
    exact hr ⟨0,0,fun p => by simp [value]⟩
  obtain ⟨p,hp,hi,hc,hR,hs⟩ := twelve hn h
  exact ⟨P,p,A,hP,hp,hi,hc,hR,hs⟩

theorem section_of_regular (s : RegularSections) : QuarticSection :=
  quarticSection_of_ranks (sectionRanks (simple_of_regular s))

end TernarySextic.Cpx.Bezoutian
