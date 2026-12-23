import TernarySextic.Complex.Bezoutian
import TernarySextic.Complex.EigenOpen

/-! # Parametric regular values for the cubic and quartic -/

noncomputable section
namespace TernarySextic.Cpx.Bezoutian
open CubicReduction MeasureTheory Filter

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

abbrev Quartic := Module.Dual ℂ QuarticColumns
private abbrev Par (n : ℕ) := Fin n → ℂ

private theorem third_coord (x y z : ℂ) : ![x,y,z] 2 = z := rfl

theorem swap_ev (u v : Directions) : evDir u v = evDir v u := by
  simp [evDir,mul_comm]

private def apolar (F : Poly) : Submodule ℂ Quartic where
  carrier := {P | ∀ u, P (quarticContraction F u) = 0}
  zero_mem' := fun _ => rfl
  add_mem' {P R} hp hr u := by rw [LinearMap.add_apply,hp,hr,add_zero]
  smul_mem' c P hp u := by rw [LinearMap.smul_apply,hp,smul_zero]

private theorem parametrize (F : Poly) :
    ∃ n, ∃ K : Par n →ₗ[ℂ] Quartic, LinearMap.range K = apolar F := by
  let W := apolar F
  let B := (Module.finBasis ℂ W).equivFun
  refine ⟨Module.finrank ℂ W,W.subtype.comp B.symm.toLinearMap,le_antisymm ?_ ?_⟩
  · rintro _ ⟨a,rfl⟩
    exact (B.symm a).property
  · intro P hP
    refine ⟨B ⟨P,hP⟩,?_⟩
    exact congrArg Subtype.val (B.symm_apply_apply ⟨P,hP⟩)

variable {n : ℕ} (K : Par n →ₗ[ℂ] Quartic) (A : Directions) (q : CubicCoords)

private def response (x : Directions) : Module.Dual ℂ (Par n) where
  toFun a := quartic (K a) x
  map_add' := by
    intros
    simp [quartic]
  map_smul' := by
    intros
    simp [quartic]

private def system (z : Directions × Par n) : Directions :=
  ![evDir z.1 A - 1,value q z.1,quartic (K z.2) z.1]

private theorem smooth : ContDiff ℝ 1 (system K A q) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ 1 (fun z : Directions × Par n => evDir z.1 A - 1)
    simp only [evDir,LinearMap.coe_mk,AddHom.coe_mk]
    fun_prop
  · change ContDiff ℝ 1 (fun z : Directions × Par n => value q z.1)
    simp only [value_sum,V_apply]
    apply ContDiff.sum
    intro j _
    fun_prop
  · change ContDiff ℝ 1 (fun z : Directions × Par n => K z.2 (fourthPower z.1))
    simp only [fourth_expansion,map_sum,map_smul,smul_eq_mul,V_apply]
    apply ContDiff.sum
    intro j _
    apply ContDiff.sum
    intro k _
    apply ContDiff.mul
    · fun_prop
    let L : Module.Dual ℂ (Par n) := (LinearMap.applyₗ (R := ℂ) (basis j k)).comp K
    exact ((L.restrictScalars ℝ).toContinuousLinearMap.contDiff).comp contDiff_snd

private def jet (a : Par n) (x v : Directions) : Directions :=
  ![evDir v A,evDir v ((cubicDiff q).d x x),evDir v ((quarticDiff (K a)).d x x)]

private theorem along (a : Par n) (x v : Directions) :
    HasDerivAt (fun t : ℂ => system K A q (x+t • v,a)) (jet K A q a x v) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun t : ℂ => evDir (x+t • v) A - 1) (evDir v A) 0
    have h (t : ℂ) : evDir (x+t • v) A - 1 = (evDir x A - 1) + t * evDir v A := by
      rw [swap_ev,map_add,map_smul,smul_eq_mul,swap_ev A x,swap_ev A v]
      ring
    simp_rw [h]
    simpa using (((hasDerivAt_id' (0 : ℂ)).mul_const (evDir v A)).const_add (evDir x A - 1))
  · exact Transverse.diagonal (cubicDiff q) x v
  · exact Transverse.diagonal (quarticDiff (K a)) x v

private theorem directional (a : Par n) (x v : Directions) :
    fderiv ℝ (system K A q) (x,a) (v,0) = jet K A q a x v := by
  let g := fun t : ℝ => (x + (t : ℂ) • v,a)
  have hg : HasDerivAt g (v,0) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const
      ((v,0) : Directions × Par n)).const_add (x,a)
    simpa [g,Prod.smul_mk,Prod.mk_add_mk,Complex.coe_smul] using h
  have hd : HasFDerivAt (system K A q) (fderiv ℝ (system K A q) (x,a)) (g 0) := by
    rw [show g 0 = (x,a) by simp [g]]
    exact ((smooth K A q).differentiable le_rfl _).hasFDerivAt
  have he := along K A q a x v
  rw [← Complex.ofReal_zero] at he
  funext i
  have h₁ := hasDerivAt_pi.mp (hd.comp_hasDerivAt 0 hg) i
  have h₂ := hasDerivAt_pi.mp he i
  have h₃ := h₂.comp_ofReal
  exact h₁.unique h₃

private def changeParam (x : Directions) : Par n →ₗ[ℂ] Directions where
  toFun b := ![0,0,response K x b]
  map_add' := by
    intro b c
    funext i
    fin_cases i <;> simp [third_coord]
  map_smul' := by
    intro c b
    funext i
    fin_cases i <;> simp [third_coord]

private theorem parameter (a b : Par n) (x : Directions) :
    fderiv ℝ (system K A q) (x,a) (0,b) = changeParam K x b := by
  let L := ((changeParam K x).restrictScalars ℝ).toContinuousLinearMap
  have h₁ : HasFDerivAt (fun c : Par n => (x,c)) (ContinuousLinearMap.inr ℝ Directions (Par n)) a :=
    (hasFDerivAt_const x a).prodMk (hasFDerivAt_id a)
  have h₂ := ((smooth K A q).differentiable le_rfl (x,a)).hasFDerivAt.comp a h₁
  have he : system K A q ∘ (fun c : Par n => (x,c)) = fun c => L c + system K A q (x,0) := by
    funext c i
    change system K A q (x,c) i = (changeParam K x c + system K A q (x,0)) i
    fin_cases i <;> simp [system,changeParam,response,quartic,third_coord]
  rw [he] at h₂
  exact DFunLike.congr_fun (h₂.unique (L.hasFDerivAt.add_const _)) b


private theorem determinant_ne {A B C : Directions}
    (h : Function.Surjective (fun v : Directions =>
      (![evDir v A, evDir v B, evDir v C] : Directions))) : det A B C ≠ 0 := by
  obtain ⟨u,hu⟩ := h ![1,0,0]
  obtain ⟨v,hv⟩ := h ![0,1,0]
  obtain ⟨w,hw⟩ := h ![0,0,1]
  have ua : evDir u A = 1 := congrFun hu 0
  have ub : evDir u B = 0 := congrFun hu 1
  have va : evDir v A = 0 := congrFun hv 0
  have vb : evDir v B = 1 := congrFun hv 1
  have wa : evDir w A = 0 := congrFun hw 0
  have wb : evDir w B = 0 := congrFun hw 1
  have wc : evDir w C = 1 := congrFun hw 2
  intro he
  have hz : cross A B = 0 := by
    funext i
    have e := cofactor w A B C i
    rw [wa,wb,wc,he] at e
    simpa using e.symm
  have e : evDir (cross u v) (cross A B) = evDir u A * evDir v B - evDir u B * evDir v A := by
    simp [evDir,cross,third_coord]
    ring
  simp [hz,ua,ub,va,vb] at e

private theorem radial {x : Directions} (h : value q x = 0) :
    evDir x ((cubicDiff q).d x x) = 0 := by
  have hd := Transverse.diagonal (cubicDiff q) x x
  have e : (fun t : ℂ => value q (x+t • x)) = fun _ => (0 : ℂ) := by
    funext t
    have ht : x+t • x = ((1:ℂ)+t) • x := by rw [add_smul,one_smul]
    rw [ht,EigenExceptional.value_smul,h,mul_zero]
  rw [e] at hd
  exact hd.unique (hasDerivAt_const _ _)

private theorem two_rows {x B : Directions} (ha : evDir x A = 1)
    (hb : evDir x B = 0) (hn : B ≠ 0) (u v : ℂ) :
    ∃ w : Directions, evDir w A = u ∧ evDir w B = v := by
  obtain ⟨i,hi⟩ : ∃ i, B i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  let b := (v / B i) • (Pi.single i 1 : Directions)
  have e : evDir B b = v := by
    unfold b
    rw [map_smul,evDir_single,smul_eq_mul,div_mul_cancel₀ _ hi]
  refine ⟨b + (u - evDir A b) • x,?_,?_⟩
  · rw [swap_ev,map_add,map_smul (evDir A) (u - evDir A b) x,smul_eq_mul,swap_ev A x,ha]
    ring
  · rw [swap_ev,map_add,map_smul (evDir B) (u - evDir A b) x,smul_eq_mul,swap_ev B x,hb,e,
      mul_zero,add_zero]

private theorem can_change {F : Poly} (hF : QuarticsFree F)
    (hK : LinearMap.range K = apolar F) {x : Directions} (hx : x ≠ 0) :
    ∃ c, response K x c ≠ 0 := by
  obtain ⟨P,hP,he⟩ := hF x hx
  have hm : P ∈ LinearMap.range K := by
    rw [hK]
    exact he
  obtain ⟨c,rfl⟩ := hm
  exact ⟨c,hP⟩

private theorem incidence {F : Poly} (hF : QuarticsFree F)
    (hK : LinearMap.range K = apolar F) {x : Directions} (hx : x ≠ 0)
    (ha : evDir x A = 1) (hq : value q x = 0) (hn : (cubicDiff q).d x x ≠ 0) (a : Par n) :
    Function.Surjective (fderiv ℝ (system K A q) (x,a)) := by
  intro u
  obtain ⟨v,hv,hw⟩ := two_rows A ha (radial q hq) hn (u 0) (u 1)
  obtain ⟨c,hc⟩ := can_change K hF hK hx
  let b := ((u 2 - evDir v ((quarticDiff (K a)).d x x)) / response K x c) • c
  have hb : response K x b = u 2 - evDir v ((quarticDiff (K a)).d x x) := by
    unfold b
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hc]
  refine ⟨(v,0)+(0,b),?_⟩
  rw [map_add,directional,parameter]
  funext i
  fin_cases i
  · change evDir v A + 0 = u 0
    rw [hv,add_zero]
  · change evDir v ((cubicDiff q).d x x) + 0 = u 1
    rw [hw,add_zero]
  · change evDir v ((quarticDiff (K a)).d x x) + response K x b = u 2
    rw [hb]
    ring


private theorem regular_ae {F : Poly} (hF : QuarticsFree F)
    (hK : LinearMap.range K = apolar F) (μ : Measure (Par n)) [Measure.IsAddHaarMeasure μ] :
    ∀ᵐ a ∂μ, ∀ x : Directions, evDir x A = 1 → value q x = 0 → quartic (K a) x = 0 →
      (cubicDiff q).d x x ≠ 0 → det A ((cubicDiff q).d x x) ((quarticDiff (K a)).d x x) ≠ 0 := by
  have h := RegularValue.parametric μ (smooth K A q)
  rw [ae_iff]
  apply measure_mono_null _ h
  intro a ha
  by_contra he
  apply ha
  intro x hx hq hp hn
  have hx' : x ≠ 0 := by
    rintro rfl
    simp [evDir] at hx
  have hz : system K A q (x,a) = 0 := by
    funext i
    fin_cases i <;> simp [system,hx,hq,hp,third_coord]
  apply determinant_ne
  by_contra hbad
  apply he
  refine ⟨(x,a),⟨hz,incidence K A q hF hK hx' hx hq hn a,?_⟩,rfl⟩
  intro hs
  apply hbad
  intro u
  obtain ⟨v,hv⟩ := hs u
  exact ⟨v,(directional K A q a x v).symm.trans hv⟩

private theorem avoid_points {F : Poly} (hF : QuarticsFree F)
    (hK : LinearMap.range K = apolar F)
    {s : Set Directions} (hs : s.Finite) :
    ∃ W : Set (Par n), IsOpen W ∧ W.Nonempty ∧
      ∀ a ∈ W, ∀ x ∈ s, x ≠ 0 → quartic (K a) x ≠ 0 := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨Set.univ,isOpen_univ,Set.univ_nonempty,by simp⟩
  | @insert x s hxs hs ih =>
    obtain ⟨W,hw,hn,h⟩ := ih
    by_cases hx : x = 0
    · refine ⟨W,hw,hn,?_⟩
      intro a ha y hy hy'
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact (hy' hx).elim
      · exact h a ha y hy hy'
    obtain ⟨c,hc⟩ := can_change K hF hK hx
    have ho : IsOpen {a | response K x a ≠ 0} :=
      isOpen_ne_fun (response K x).toContinuousLinearMap.continuous continuous_const
    refine ⟨_,hw.inter ho,EigenExceptional.cut_open hw hn (response K x) hc,?_⟩
    intro a ha y hy hy'
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact ha.2
    · exact h a ha.1 y hy hy'

/-- Once the finitely many singular directions and the finite set at
infinity have been specified, choose one apolar quartic regular at
all remaining intersection points. -/
theorem parameter_regular {F : Poly} (hF : QuarticsFree F)
    {s : Set Directions} (hs : s.Finite) :
    ∃ P : Quartic, (∀ u, P (quarticContraction F u) = 0) ∧
      (∀ x ∈ s, x ≠ 0 → quartic P x ≠ 0) ∧
      ∀ x : Directions, evDir x A = 1 → value q x = 0 → quartic P x = 0 →
        (cubicDiff q).d x x ≠ 0 → det A ((cubicDiff q).d x x) ((quarticDiff P).d x x) ≠ 0 := by
  obtain ⟨m,L,hL⟩ := parametrize F
  obtain ⟨W,ho,hn,hW⟩ := avoid_points L hF hL hs
  let μ : Measure (Par m) := Measure.addHaar
  have hpos := (ho.measure_pos μ hn).ne'
  obtain ⟨a,ha,h⟩ :=
    ((frequently_ae_mem_iff.mpr hpos).and_eventually (regular_ae L A q hF hL μ)).exists
  have hm : L a ∈ apolar F := by
    rw [← hL]
    exact ⟨a,rfl⟩
  exact ⟨L a,hm,hW a ha,h⟩

end TernarySextic.Cpx.Bezoutian
