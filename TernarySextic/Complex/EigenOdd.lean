import TernarySextic.Complex.Bezoutian

/-!
# Cubics on the normalized eigenvectors

Subtract the value of the affine Bézoutian at the negative of its
first argument. The surviving terms have odd degree in each argument.
Those with first degree one or three are cubic evaluations on fixed
points. Those with first degree five are linear in the second argument.
The resulting diagonal matrix factors through a space of dimension
ten plus three. This forces injectivity on the ten cubic coefficients.
-/

noncomputable section
namespace TernarySextic.Cpx.EigenOdd
open CubicReduction QuarticBase Bezoutian

abbrev Points := Fin 13 → Directions
abbrev System := Fin 3 → CubicCoords

/-- A sum of homogeneous components of even total degree at most 2n. -/
private inductive Bound : ℕ → (Directions → Directions → ℂ) → Prop
  | basic {n k f} : k ≤ n → Mixed (2*k) f → Bound n f
  | add {n f g} : Bound n f → Bound n g → Bound n (fun x y => f x y + g x y)
  | sub {n f g} : Bound n f → Bound n g → Bound n (fun x y => f x y - g x y)

private theorem Bound.mulBasic {n m k : ℕ} {f g : Directions → Directions → ℂ}
    (hf : Bound n f) (hk : k ≤ m) (hg : Mixed (2*k) g) :
    Bound (n+m) (fun x y => f x y * g x y) := by
  induction hf with
  | basic hl h =>
    exact Bound.basic (Nat.add_le_add hl hk) (by simpa only [Nat.mul_add] using h.mul hg)
  | add _ _ hu hv => simpa only [add_mul] using hu.add hv
  | sub _ _ hu hv => simpa only [sub_mul] using hu.sub hv

private theorem Bound.mul {n m : ℕ} {f g : Directions → Directions → ℂ}
    (hf : Bound n f) (hg : Bound m g) :
    Bound (n+m) (fun x y => f x y * g x y) := by
  induction hg with
  | basic hl h => exact hf.mulBasic hl h
  | add _ _ hu hv => simpa only [mul_add] using hu.add hv
  | sub _ _ hu hv => simpa only [mul_sub] using hu.sub hv

def row (q : System) (j : Fin 3) (x y : Directions) : Directions :=
  (cubicDiff (q j)).d x y - Pi.single j 1

def jac (q : System) (x y : Directions) : ℂ :=
  det (row q 0 x y) (row q 1 x y) (row q 2 x y)

private theorem bounded (q : System) : Bound 3 (jac q) := by
  have b (j k : Fin 3) : Bound 1 (fun x y => row q j x y k) := by
    have h : Mixed 0 (fun _ _ => (Pi.single j 1 : Directions) k) := by
      simpa [word] using (Mixed.monomial [] []).scale ((Pi.single j 1 : Directions) k)
    exact (Bound.basic (k := 1) (le_refl _) ((cubicDiff (q j)).degree k)).sub
      (Bound.basic (k := 0) (by decide) h)
  have m (i j k : Fin 3) : Bound 3 (fun x y => row q 2 x y k *
      (row q 0 x y i * row q 1 x y j - row q 0 x y j * row q 1 x y i)) :=
    (b 2 k).mul (((b 0 i).mul (b 1 j)).sub ((b 0 j).mul (b 1 i)))
  exact ((m 1 2 0).add (m 2 0 1)).add (m 0 1 2)

private theorem vanish {q : System} {x y : Directions} (h : x ≠ y)
    (hx : ∀ j, value (q j) x = x j) (hy : ∀ j, value (q j) y = y j) :
    jac q x y = 0 := by
  have e (j : Fin 3) : evDir (x-y) (row q j x y) = 0 := by
    rw [row,map_sub,(cubicDiff (q j)).formula,hx,hy,evDir_single,Pi.sub_apply,sub_self]
  obtain ⟨i,hi⟩ : ∃ i, (x-y) i ≠ 0 := by
    by_contra! hz
    exact sub_ne_zero.mpr h (funext hz)
  apply mul_left_cancel₀ hi
  rw [jac,cofactor,e,e,e]
  ring

private theorem word_neg (l : List Directions) (p : Directions) :
    word l (-p) = (-1 : ℂ) ^ l.length * word l p := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    have h : evDir (-p) a = -evDir p a := by
      simp [evDir]
      ring
    have e (q : Directions) : word (a::l) q = evDir q a * word l q := by simp [word]
    rw [e,e,h,ih,List.length_cons,pow_succ]
    ring

private theorem cubic_word {p : Points} {q : System}
    (hq : ∀ i j, value (q j) (p i) = p i j) (l : List Directions) (h : l.length ≤ 4) :
    ∃ u : CubicCoords, ∀ i, word l (p i) - word l (-p i) = value u (p i) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e,l⟩⟩⟩⟩⟩
  · exact ⟨0,fun _ => by simp [value,word]⟩
  · refine ⟨(2 : ℂ) • (a 0 • q 0 + a 1 • q 1 + a 2 • q 2),?_⟩
    intro i
    rw [word_neg]
    have he (j : Fin 3) := hq i j
    unfold value at he ⊢
    simp only [map_add,map_smul,smul_eq_mul,he]
    simp [word,evDir]
    ring
  · exact ⟨0,fun i => by rw [word_neg]
                         norm_num [value]⟩
  · refine ⟨(2 : ℂ) • timesQuad (product₂ a b) c,?_⟩
    intro i
    rw [word_neg,value,map_smul,smul_eq_mul,eval_times_quad _ _ (p i)]
    change _ = 2 * (quadValue (p i) (product₂ a b) * evDir (p i) c)
    rw [quadValue_product]
    simp [word]
    ring
  · exact ⟨0,fun i => by rw [word_neg]
                         norm_num [value]⟩
  · simp at h


private def Split (p : Points) (B : Directions → Directions → ℂ) : Prop :=
  ∃ (u : Fin 13 → CubicCoords) (v : Fin 13 → Directions),
    ∀ i j, B (p i) (p j) - B (-p i) (p j) = value (u j) (p i) + evDir (p j) (v i)

private theorem Split.add {p : Points} {B C : Directions → Directions → ℂ}
    (h : Split p B) (k : Split p C) : Split p (fun x y => B x y + C x y) := by
  obtain ⟨u,v,e⟩ := h
  obtain ⟨a,b,d⟩ := k
  refine ⟨u+a,v+b,fun i j => ?_⟩
  simp only [Pi.add_apply,value,map_add] at e d ⊢
  linear_combination e i j + d i j

private theorem Split.scale {p : Points} {B : Directions → Directions → ℂ}
    (h : Split p B) (c : ℂ) : Split p (fun x y => c * B x y) := by
  obtain ⟨u,v,e⟩ := h
  refine ⟨c • u,c • v,fun i j => ?_⟩
  unfold value at e ⊢
  simp only [Pi.smul_apply,map_smul,smul_eq_mul]
  linear_combination c * e i j

private theorem split_mixed {p : Points} {q : System}
    (hq : ∀ i j, value (q j) (p i) = p i j) {n : ℕ}
    {B : Directions → Directions → ℂ} (hb : Mixed n B) (he : Even n) (hn : n ≤ 6) :
    Split p B := by
  induction hb with
  | monomial l m =>
    by_cases hl : l.length ≤ 4
    · obtain ⟨u,hu⟩ := cubic_word hq l hl
      refine ⟨fun j => word m (p j) • u,0,fun i j => ?_⟩
      rw [← sub_mul,hu]
      simp [value,mul_comm]
    have hm : m.length ≤ 1 := by omega
    rcases m with _ | ⟨a, _ | ⟨b,m⟩⟩
    · rw [List.length_nil,Nat.add_zero] at he
      refine ⟨0,0,fun i j => ?_⟩
      change word l (p i) * word [] (p j) - word l (-p i) * word [] (p j) = _
      rw [word_neg,he.neg_one_pow,one_mul,sub_self]
      simp [value]
    · refine ⟨0,fun i => (word l (p i) - word l (-p i)) • a,fun i j => ?_⟩
      rw [← sub_mul,map_smul]
      simp [word,value]
    · simp at hm
  | add _ _ hu hv => exact (hu he hn).add (hv he hn)
  | scale c _ hu => exact (hu he hn).scale c

private theorem split {p : Points} {q : System} (hq : ∀ i j, value (q j) (p i) = p i j)
    {n : ℕ} {B : Directions → Directions → ℂ} (hb : Bound n B) (hn : n ≤ 3) :
    Split p B := by
  induction hb with
  | basic hk h => exact split_mixed hq h (even_two_mul _) (by omega)
  | add _ _ hu hv => exact hu.add hv
  | sub _ _ hu hv =>
    simpa only [neg_one_mul,sub_eq_add_neg] using hu.add (hv.scale (-1))

private def both (p : Points) (v : Fin 13 → Directions) :
    CubicCoords × Module.Dual ℂ Directions →ₗ[ℂ] (Fin 13 → ℂ) where
  toFun w i := value w.1 (p i) + w.2 (v i)
  map_add' := by
    intro w z
    funext i
    simp [value]
    abel
  map_smul' := by
    intro c w
    funext i
    simp [value,mul_add]

private theorem onto {W : Type} [AddCommGroup W] [Module ℂ W]
    {L : W →ₗ[ℂ] (Fin 13 → ℂ)} {w : Fin 13 → W}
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

set_option maxHeartbeats 600000 in
theorem no_cubic {p : Points} {q : System} (h : ∀ i j, value (q j) (p i) = p i j)
    (hi : Function.Injective p) (hs : ∀ i j, -p i ≠ p j)
    (hn : ∀ i, jac q (p i) (p i) ≠ 0) (u : CubicCoords)
    (hu : ∀ i, value u (p i) = 0) : u = 0 := by
  have hm (i : Fin 13) (j : Fin 3) : value (q j) (-p i) = (-p i) j := by
    rw [Pi.neg_apply,← h i j]
    simp [value_sum,V_apply,Finset.sum_neg_distrib]
  obtain ⟨U,V,e⟩ := split h (bounded q) le_rfl
  let w (j : Fin 13) := (U j,evDir (p j))
  have hw (i j : Fin 13) : both p V (w j) i = jac q (p i) (p j) := by
    have hz := vanish (hs i j) (hm i) (h j)
    have he := e i j
    rw [hz,sub_zero] at he
    exact he.symm
  have surj : Function.Surjective (both p V) := by
    apply onto (w := w)
    · intro i
      rw [hw]
      exact hn i
    · intro i j hij
      rw [hw]
      exact vanish (hi.ne hij) (h i) (h j)
  have hd := (both p V).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,
    show Module.finrank ℂ (Fin 13 → ℂ) = 13 by simp,
    show Module.finrank ℂ (CubicCoords × Module.Dual ℂ Directions) = 13 by
      simp [Module.finrank_prod,CubicCoords,Directions]] at hd
  have hk : Module.finrank ℂ (LinearMap.ker (both p V)) = 0 := by omega
  have hi' : Function.Injective (both p V) := by
    apply LinearMap.ker_eq_bot.mp
    by_contra hker
    have hlt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hker)
    rw [hk] at hlt
    exact Nat.not_lt_zero _ hlt
  have he : both p V (u,0) = both p V 0 := by
    funext i
    change value u (p i) + (0 : Module.Dual ℂ Directions) (V i) = _
    rw [hu,map_zero]
    simp
  exact congrArg Prod.fst (hi' he)

end TernarySextic.Cpx.EigenOdd
