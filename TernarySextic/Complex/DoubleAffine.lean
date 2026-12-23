import TernarySextic.Complex.Binary

/-!
# Avoiding critical values of affine pencils

For a pencil q + c p on the line with coprime members and deg p < deg q,
all but finitely many parameters give deg q distinct zeros. The same
argument with p = 1 allows a constant shift on a finite family of lines.
-/

noncomputable section
namespace TernarySextic.Cpx.DoubleLine.Affine
open Polynomial

private theorem coprime {p q : Polynomial ℂ}
    (h : ∀ u : ℂ, p.eval u = 0 → q.eval u ≠ 0) : IsCoprime p q := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ p q).mpr
  intro u
  change p.eval u ≠ 0 ∨ q.eval u ≠ 0
  exact or_iff_not_imp_left.mpr (fun e => h u (not_not.mp e))

private theorem wronskian {p q : Polynomial ℂ} (hd : p.natDegree < q.natDegree)
    (h : ∀ u : ℂ, p.eval u = 0 → q.eval u ≠ 0) :
    q.derivative * p - p.derivative * q ≠ 0 := by
  intro hz
  have hq : q.natDegree ≠ 0 := by omega
  have hq' : q.derivative ≠ 0 := fun e => hq (natDegree_eq_zero_of_derivative_eq_zero e)
  have dv : q ∣ q.derivative := (coprime h).symm.dvd_of_dvd_mul_right
    (show q ∣ q.derivative * p by
      rw [sub_eq_zero.mp hz]
      exact dvd_mul_left _ _)
  exact (natDegree_derivative_lt hq).not_ge (natDegree_le_of_dvd dv hq')

private theorem distinct_roots {f : Polynomial ℂ} {n : ℕ} (hd : f.natDegree = n)
    (hs : ∀ u : ℂ, f.eval u = 0 → f.derivative.eval u ≠ 0) :
    ∃ r : Fin n → ℂ, Function.Injective r ∧ ∀ i, f.eval (r i) = 0 := by
  have sep : f.Separable := coprime hs
  have hc : Fintype.card ↥f.roots.toFinset = n := by
    rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots sep)]
    have e := natDegree_eq_card_roots (IsAlgClosed.splits f)
    simpa [hd] using e.symm
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  intro i
  exact (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp (e i).property))

theorem generic {p q : Polynomial ℂ} (hd : p.natDegree < q.natDegree)
    (h : ∀ u : ℂ, p.eval u = 0 → q.eval u ≠ 0) :
    ∃ s : Finset ℂ, ∀ c ∉ s, ∃ r : Fin q.natDegree → ℂ, Function.Injective r ∧
      ∀ i, (q + C c * p).eval (r i) = 0 ∧ (q + C c * p).derivative.eval (r i) ≠ 0 := by
  classical
  let W := q.derivative * p - p.derivative * q
  refine ⟨W.roots.toFinset.image (fun u => -q.eval u / p.eval u),?_⟩
  intro c hc
  have hs (u : ℂ) (hu : (q + C c * p).eval u = 0) :
      (q + C c * p).derivative.eval u ≠ 0 := by
    intro he
    rw [eval_add,eval_mul,eval_C] at hu
    have hp : p.eval u ≠ 0 := fun hz => h u hz (by simpa [hz] using hu)
    have hq : q.derivative.eval u + c * p.derivative.eval u = 0 := by
      simpa [derivative_mul] using he
    have hw : W.eval u = 0 := by
      unfold W
      rw [eval_sub,eval_mul,eval_mul]
      linear_combination p.eval u * hq - p.derivative.eval u * hu
    apply hc
    refine Finset.mem_image.mpr ⟨u,Multiset.mem_toFinset.mpr
      ((mem_roots (wronskian hd h)).mpr hw),?_⟩
    exact (div_eq_iff hp).mpr (eq_neg_of_add_eq_zero_right hu).symm
  have he : (q + C c * p).natDegree = q.natDegree :=
    natDegree_add_eq_left_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt hd)
  obtain ⟨r,hr,hz⟩ := distinct_roots he hs
  exact ⟨r,hr,fun i => ⟨hz i,hs _ (hz i)⟩⟩


abbrev Vec := Fin 3 → ℂ

def along (x d : Vec) : Poly →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval fun i => C (x i) + C (d i) * X

theorem along_C (x d : Vec) (c : ℂ) :
    along x d (MvPolynomial.C c) = C c := by
  rw [along,MvPolynomial.aeval_C]
  rfl

theorem along_X (x d : Vec) (i : Fin 3) :
    along x d (MvPolynomial.X i) = C (x i) + C (d i) * X :=
  MvPolynomial.aeval_X _ _

def point (x d : Vec) (u : ℂ) : Vec := fun i => x i + d i * u

theorem at_point (x d : Vec) (F : Poly) (u : ℂ) :
    (along x d F).eval u = MvPolynomial.eval (point x d u) F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [along_C,eval_C,MvPolynomial.eval_C]
  | add P Q hp hq => rw [map_add,eval_add,hp,hq,map_add]
  | mul_X P i h =>
    rw [map_mul,eval_mul,h,along_X,eval_add,eval_C,eval_mul,eval_C,eval_X,map_mul,
      MvPolynomial.eval_X]
    rfl

theorem along_degree (x d : Vec) {F : Poly} {n : ℕ} (hf : F.IsHomogeneous n) :
    (along x d F).natDegree ≤ n ∧ (along x d F).coeff n = MvPolynomial.eval d F := by
  induction n generalizing F with
  | zero =>
    rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hf
    rw [hf,along_C,MvPolynomial.eval_C]
    simp
  | succ n ih =>
    have term (i : Fin 3) (G : Poly) (hg : G.IsHomogeneous n) :
        (along x d (MvPolynomial.X i * G)).natDegree ≤ n+1 ∧
        (along x d (MvPolynomial.X i * G)).coeff (n+1) = MvPolynomial.eval d (MvPolynomial.X i * G) := by
      obtain ⟨hd,he⟩ := ih hg
      have h : (along x d (MvPolynomial.X i)).natDegree ≤ 1 := by
        rw [along_X]
        exact natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
      rw [map_mul,show n+1 = 1+n by omega]
      constructor
      · exact natDegree_mul_le.trans (Nat.add_le_add h hd)
      · rw [coeff_mul_add_eq_of_natDegree_le h hd,he,along_X]
        simp
    obtain ⟨A,B,D,hA,hB,hD,e⟩ := decompose hf
    rw [e,map_add,map_add]
    exact ⟨natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (term 0 A hA).1 (term 1 B hB).1) (term 2 D hD).1,
      by rw [coeff_add,coeff_add,(term 0 A hA).2,(term 1 B hB).2,(term 2 D hD).2,map_add,map_add]⟩

theorem degree_eq (x d : Vec) {F : Poly} {n : ℕ} (hf : F.IsHomogeneous n)
    (h : MvPolynomial.eval d F ≠ 0) : (along x d F).natDegree = n := by
  obtain ⟨hd,he⟩ := along_degree x d hf
  apply natDegree_eq_of_le_of_coeff_ne_zero hd
  rwa [he]

theorem along_derivative (x d : Vec) (F : Poly) (u : ℂ) :
    (along x d F).derivative.eval u =
      d 0 * MvPolynomial.eval (point x d u) (MvPolynomial.pderiv 0 F) +
      d 1 * MvPolynomial.eval (point x d u) (MvPolynomial.pderiv 1 F) +
      d 2 * MvPolynomial.eval (point x d u) (MvPolynomial.pderiv 2 F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hp hq =>
    rw [map_add,map_add,eval_add,hp,hq]
    simp only [map_add]
    ring
  | mul_X P i h =>
    rw [map_mul,derivative_mul,eval_add,eval_mul,h,eval_mul,at_point x d P,along_X]
    fin_cases i
    all_goals simp [derivative_mul,point]
    all_goals ring

end TernarySextic.Cpx.DoubleLine.Affine
