import TernarySextic.Complex.Dimension

/-!
# Lifting the binary generators on a double line

The functional attached to a sextic pairs a sixth power with ordinary
evaluation. In these coordinates multiplication of tests is transposed
differentiation, with the factorials absorbed into the pairing.
-/

noncomputable section
namespace TernarySextic.Cpx.DoubleLine
open MvPolynomial

abbrev Dual := Module.Dual ℂ Poly
abbrev Tests (n : ℕ) := PlaneCount.H n

/-- Only the restriction of the functional to degree six matters. -/
def Represents (F : Poly) (L : Dual) : Prop :=
  ∀ (ψ : Dual) (r : Poly), (∀ x y z : ℂ, ψ (lin x y z ^ 6) = eval ![x,y,z] r) →
    L r = ψ F

def pt (x y z : ℂ) : Dual where
  toFun := eval ![x,y,z]
  map_add' := by
    intros
    simp
  map_smul' := by
    intros
    simp [smul_eq_C_mul]

theorem represents_sum {n : ℕ} (c x y z : Fin n → ℂ) :
    Represents (∑ i, C (c i) * lin (x i) (y i) (z i) ^ 6)
      (∑ i, c i • pt (x i) (y i) (z i)) := by
  intro ψ r hr
  rw [LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply, C_mul', map_smul, hr]
  rfl

theorem exists_representative {F : Poly} (hf : F.IsHomogeneous 6) :
    ∃ L : Dual, Represents F L := by
  obtain ⟨n,c,x,y,z,rfl⟩ := exists_length hf
  exact ⟨_, represents_sum c x y z⟩

def Kills (L : Dual) (P : Poly) (d : ℕ) : Prop :=
  ∀ r : Poly, r.IsHomogeneous d → L (P * r) = 0

/-- The transposed equation is solvable if its right hand side vanishes on
the common kernel. Only the space of test vectors has to be finite. -/
theorem solve {V W : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : W →ₗ[ℂ] Module.Dual ℂ V) (b : Module.Dual ℂ V)
    (h : ∀ v : V, (∀ w, A w v = 0) → b v = 0) : ∃ w, A w = b := by
  change b ∈ LinearMap.range A
  by_contra hn
  obtain ⟨φ, hφ, he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  apply hφ
  obtain ⟨v,rfl⟩ := (Module.evalEquiv ℂ V).surjective φ
  apply h v
  intro w
  have hm : A w v ∈ (LinearMap.range A).map (Module.evalEquiv ℂ V v) :=
    ⟨_, ⟨w,rfl⟩, rfl⟩
  rwa [he, Submodule.mem_bot] at hm

private def contract (L : Dual) (P : Poly) (d : ℕ) : Module.Dual ℂ (Tests d) :=
  (L.comp (LinearMap.mulLeft ℂ P)).comp (Tests d).subtype

def pairing (L : Dual) (e d : ℕ) : Tests e →ₗ[ℂ] Module.Dual ℂ (Tests d) where
  toFun U := contract L (X 0 * U.val) d
  map_add' := by
    intro A B
    apply LinearMap.ext
    intro r
    change L (X 0 * (A.val + B.val) * r.val) =
      L (X 0 * A.val * r.val) + L (X 0 * B.val * r.val)
    rw [mul_add, add_mul, map_add]
  map_smul' := by
    intro c A
    apply LinearMap.ext
    intro r
    change L (X 0 * (c • A.val) * r.val) = c • L (X 0 * A.val * r.val)
    rw [mul_smul_comm, smul_mul_assoc, map_smul]

def Orthogonal (L : Dual) (e : ℕ) (r : Poly) : Prop :=
  ∀ U : Poly, U.IsHomogeneous e → L (X 0 * U * r) = 0

theorem lift (L : Dual) (P : Poly) (e d : ℕ)
    (h : ∀ r : Poly, r.IsHomogeneous d → Orthogonal L e r → L (P * r) = 0) :
    ∃ U : Poly, U.IsHomogeneous e ∧ Kills L (P + X 0 * U) d := by
  obtain ⟨U,hU⟩ := solve (pairing L e d) (-(contract L P d)) (by
    intro r hr
    change -L (P * r.val) = 0
    rw [h r.val r.property (fun u hu => hr ⟨u,hu⟩), neg_zero])
  refine ⟨U.val,U.property,?_⟩
  intro r hr
  have he := LinearMap.congr_fun hU ⟨r,hr⟩
  change L (X 0 * U.val * r) = -L (P * r) at he
  rw [add_mul, map_add, he, add_neg_cancel]

/-- The relevant pieces of the binary apolar ideal of the first derivative,
pulled back along reduction modulo X. -/
structure Generators (L : Dual) (P Q : Poly) (a b : ℕ) : Prop where
  degrees : (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 4)
  hP : P.IsHomogeneous a
  hQ : Q.IsHomogeneous b
  nonzero : ∃ t : ℂ, eval ![0,1,t] P ≠ 0
  square : Kills L (X 0 ^ 2) 4
  first : Kills L (X 0 * P) (b - 2)
  second : Kills L (X 0 * Q) (a - 2)
  high : ∀ r : Poly, r.IsHomogeneous (b - 1) → Orthogonal L (a - 1) r →
    ∃ A B : Poly, A.IsHomogeneous (b - 2) ∧ B.IsHomogeneous (b - a - 1) ∧
      r = X 0 * A + P * B
  low : ∀ r : Poly, r.IsHomogeneous (a - 1) → Orthogonal L (b - 1) r →
    ∃ A : Poly, A.IsHomogeneous (a - 2) ∧ r = X 0 * A

/-- Correcting by powers on X = 0 leaves all tests divisible by X unchanged. -/
def OnLine (D : Dual) : Prop := ∀ r : Poly, D (X 0 * r) = 0

theorem lift_pair {L D : Dual} {P Q : Poly} {a b : ℕ}
    (g : Generators L P Q a b) (hD : OnLine D) (hk : Kills (L - D) (P ^ 2) (b - a - 1)) :
    ∃ U V : Poly, U.IsHomogeneous (a - 1) ∧ V.IsHomogeneous (b - 1) ∧
      Kills (L - D) (P + X 0 * U) (b - 1) ∧ Kills (L - D) (Q + X 0 * V) (a - 1) := by
  have off (W r : Poly) : (L - D) (X 0 * W * r) = L (X 0 * W * r) := by
    rw [LinearMap.sub_apply, mul_assoc, hD, sub_zero]
  have orth (e : ℕ) (r : Poly) (hr : Orthogonal (L - D) e r) : Orthogonal L e r := by
    intro W hW
    rw [← off, hr W hW]
  obtain ⟨U, hu, hU⟩ := lift (L - D) P (a - 1) (b - 1) (by
    intro r hr h
    obtain ⟨A,B,hA,hB,rfl⟩ := g.high r hr (orth _ _ h)
    rw [mul_add, map_add, ← mul_assoc P, mul_comm P (X 0), off, g.first A hA,
      ← mul_assoc P, ← pow_two, hk B hB, add_zero])
  obtain ⟨V, hv, hV⟩ := lift (L - D) Q (b - 1) (a - 1) (by
    intro r hr h
    obtain ⟨A,hA,rfl⟩ := g.low r hr (orth _ _ h)
    rw [← mul_assoc, mul_comm Q (X 0), off, g.second A hA])
  exact ⟨U,V,hu,hv,hU,hV⟩


/-- Evaluations on the affine part [0 : 1 : t] of the supporting line. -/
def samples {n : ℕ} (c t : Fin n → ℂ) : Dual :=
  ∑ i, c i • pt 0 1 (t i)

theorem samples_eval {n : ℕ} (c t : Fin n → ℂ) (r : Poly) :
    samples c t r = ∑ i, c i * eval ![0,1,t i] r := by
  rw [samples, LinearMap.sum_apply]
  rfl

theorem samples_onLine {n : ℕ} (c t : Fin n → ℂ) : OnLine (samples c t) := by
  intro r
  simp [samples_eval]

private theorem last_coord {α : Type} (a b c : α) : ![a,b,c] 2 = c := rfl

private theorem shift_eval (P : Poly) (v : Fin 3 → ℂ) (k : ℂ) :
    eval v (bind₁ ![(0 : Poly),1,X 0 + C k] P) = eval ![0,1,v 0 + k] P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add]
  | mul_X P i h =>
    rw [map_mul, map_mul, h, bind₁_X_right, map_mul, eval_X]
    fin_cases i
    · simp
    · simp
    · simp [last_coord]

/-- An arithmetic progression of length three can avoid the zeros of P. -/
theorem three_nodes {P : Poly} (h : ∃ s : ℂ, eval ![0,1,s] P ≠ 0) :
    ∃ t : ℂ, ∀ i : Fin 3, eval ![0,1,(![t,t+1,t-1] i)] P ≠ 0 := by
  obtain ⟨s,hs⟩ := h
  let T (k : ℂ) : Poly := bind₁ ![(0 : Poly),1,X 0 + C k] P
  have hn (k : ℂ) : T k ≠ 0 := by
    intro hz
    have e := shift_eval P ![s-k,0,0] k
    change eval _ (T k) = eval ![0,1,s-k+k] P at e
    rw [hz, map_zero, sub_add_cancel] at e
    exact hs e.symm
  have hprod := mul_ne_zero (hn 0) (mul_ne_zero (hn 1) (hn (-1)))
  rw [Ne, MvPolynomial.funext_iff] at hprod
  push_neg at hprod
  obtain ⟨v,hv⟩ := hprod
  have ev (k : ℂ) : eval v (T k) = eval ![0,1,v 0 + k] P := shift_eval P v k
  rw [map_mul, map_mul, ev, ev, ev, map_zero, add_zero, ← sub_eq_add_neg] at hv
  refine ⟨v 0,?_⟩
  intro i
  fin_cases i
  · exact left_ne_zero_of_mul hv
  · exact left_ne_zero_of_mul (right_ne_zero_of_mul hv)
  · exact right_ne_zero_of_mul (right_ne_zero_of_mul hv)

theorem binary_square (M : Dual)
    (kill : ∀ A : Poly, A.IsHomogeneous 1 → M (X 0 * A) = 0) (x y z : ℂ) :
    M (lin x y z ^ 2) =
      y^2 * M (X 1 ^ 2) + (2*y*z) * M (X 1 * X 2) + z^2 * M (X 2 ^ 2) := by
  let A := C x * lin x (2*y) (2*z)
  have hA : A.IsHomogeneous 1 :=
    (((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add
      (isHomogeneous_C_mul_X _ _)).C_mul _
  have he : lin x y z ^ 2 = X 0 * A + C (y^2) * X 1 ^ 2 +
      C (2*y*z) * (X 1 * X 2) + C (z^2) * X 2 ^ 2 := by
    rw [MvPolynomial.funext_iff]
    intro v
    simp [lin, A]
    ring
  rw [he, map_add, map_add, map_add, kill A hA, zero_add]
  simp only [C_mul', map_smul, smul_eq_mul]

set_option maxHeartbeats 800000 in
private theorem interpolate (M : Dual) (t : ℂ)
    (kill : ∀ A : Poly, A.IsHomogeneous 1 → M (X 0 * A) = 0) :
    ∃ w : Fin 3 → ℂ, ∀ r : Poly, r.IsHomogeneous 2 → M r = samples w ![t,t+1,t-1] r := by
  let u := M (X 1 ^ 2)
  let v := M (X 1 * X 2)
  let w := M (X 2 ^ 2)
  let k := v - t*u
  let j := w - 2*t*v + t^2*u
  let c := ![u-j,(j+k)/2,(j-k)/2]
  refine ⟨c,?_⟩
  intro r hr
  apply sub_eq_zero.mp
  change (M - samples c ![t,t+1,t-1]) r = 0
  apply powers_separate 2 r hr
  rintro _ ⟨x,y,z,rfl⟩
  rw [LinearMap.sub_apply, binary_square M kill, samples_eval, Fin.sum_univ_three]
  simp [lin, last_coord, c, j, k, u, v, w]
  ring

/-- Divide each interpolation weight by the square of the value of P at
its node. The resulting correction acts on degree-six tests. -/
private theorem rescale {L : Dual} {P : Poly} {n d : ℕ} {w t : Fin n → ℂ}
    (ht : ∀ i, eval ![0,1,t i] P ≠ 0)
    (hw : ∀ r : Poly, r.IsHomogeneous d → L (P ^ 2 * r) = samples w t r) :
    ∃ c : Fin n → ℂ, Kills (L - samples c t) (P ^ 2) d := by
  refine ⟨fun i => w i / (eval ![0,1,t i] P)^2,?_⟩
  intro r hr
  rw [LinearMap.sub_apply, sub_eq_zero, hw r hr, samples_eval, samples_eval]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 (ht i))]

theorem correction {L : Dual} {P Q : Poly} {a b : ℕ} (g : Generators L P Q a b) :
    ∃ c t : Fin (b - a) → ℂ, Kills (L - samples c t) (P ^ 2) (b - a - 1) := by
  let M := L.comp (LinearMap.mulLeft ℂ (P ^ 2))
  rcases g.degrees with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨s,hs⟩ := three_nodes g.nonzero
    obtain ⟨w,hw⟩ := interpolate M s (by
      intro A hA
      change L (P ^ 2 * (X 0 * A)) = 0
      rw [show P ^ 2 * (X 0 * A) = X 0 * P * (P * A) by ring]
      exact g.first _ (g.hP.mul hA))
    obtain ⟨c,hc⟩ := rescale (L := L) (d := 2) (w := w) hs hw
    exact ⟨c,_,hc⟩
  · obtain ⟨s,hs⟩ := g.nonzero
    let t : Fin 1 → ℂ := fun _ => s
    let w : Fin 1 → ℂ := fun _ => M 1
    have hw (r : Poly) (hr : r.IsHomogeneous 0) : M r = samples w t r := by
      apply sub_eq_zero.mp
      change (M - samples w t) r = 0
      apply powers_separate 0 r hr
      intro U _
      rw [pow_zero, LinearMap.sub_apply, samples_eval]
      simp [w]
    obtain ⟨c,hc⟩ := rescale (L := L) (P := P) (d := 0) (t := t) (w := w)
      (fun _ => hs) hw
    exact ⟨c,t,hc⟩

/-- The intersection condition, stated only in degree six. Allowing
multiples of X² lets one move both equations without changing apolarity. -/
def Sections (P Q : Poly) (a b : ℕ) : Prop :=
  ∀ U V : Poly, U.IsHomogeneous (a - 1) → V.IsHomogeneous (b - 1) →
    ∃ x y z : Fin (a * b) → ℂ, ∀ ψ : Dual, (∀ i, ψ (lin (x i) (y i) (z i) ^ 6) = 0) →
      ∃ R S T : Poly, R.IsHomogeneous (b - 1) ∧ S.IsHomogeneous (a - 1) ∧
        T.IsHomogeneous 4 ∧ ∀ u v w : ℂ, ψ (lin u v w ^ 6) =
          eval ![u,v,w] ((P + X 0 * U) * R + (Q + X 0 * V) * S + X 0 ^ 2 * T)

/-- The two degree pairs use ten plus three and twelve plus one terms. -/
theorem length_of_generators {F P Q : Poly} {L : Dual} {a b : ℕ}
    (hF : Represents F L) (g : Generators L P Q a b) (hs : Sections P Q a b) :
    Length F 13 := by
  obtain ⟨c,t,hk⟩ := correction g
  have hD := samples_onLine c t
  obtain ⟨U,V,hu,hv,hU,hV⟩ := lift_pair g hD hk
  obtain ⟨x,y,z,hxyz⟩ := hs U V hu hv
  let E := ∑ i, C (c i) * lin 0 1 (t i) ^ 6
  have hE : Represents E (samples c t) := represents_sum c (fun _ => 0) (fun _ => 1) t
  have hr : Represents (F - E) (L - samples c t) := by
    intro ψ r h
    rw [LinearMap.sub_apply, hF ψ r h, hE ψ r h, map_sub]
  have hK : Length (F - E) (a * b) := by
    apply finite_apolarity x y z
    intro ψ hψ
    obtain ⟨R,S,T,hR,hS,hT,he⟩ := hxyz ψ hψ
    rw [← hr ψ _ he, map_add, map_add, hU R hR, hV S hS, zero_add, zero_add,
      LinearMap.sub_apply, g.square T hT, pow_two, mul_assoc, hD, sub_zero]
  have hC : Length E (b - a) := ⟨c,fun _ => 0,fun _ => 1,t,rfl⟩
  have h := length_add hK hC
  have count : a * b + (b - a) = 13 := by
    rcases g.degrees with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · rfl
  rwa [sub_add_cancel, count] at h

end TernarySextic.Cpx.DoubleLine
