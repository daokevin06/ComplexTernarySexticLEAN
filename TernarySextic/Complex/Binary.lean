import TernarySextic.Complex.DoubleLine

/-!
# The high binary kernel from the low one

Divide modulo X by the first generator P, using a point where P is
nonzero. After division the remainder is a fixed power of a line times
a test in the low degree. Transposition then detects this remainder.
-/

noncomputable section
namespace TernarySextic.Cpx.DoubleLine
open MvPolynomial

def line (t : ℂ) : Poly := X 2 - C t * X 1

theorem line_hom (t : ℂ) : (line t).IsHomogeneous 1 :=
  (isHomogeneous_X _ _).sub (isHomogeneous_C_mul_X _ _)

private theorem third (a b c : ℂ) : ![a,b,c] 2 = c := rfl

theorem decompose {r : Poly} {n : ℕ} (hr : r.IsHomogeneous (n + 1)) :
    ∃ A B D : Poly, A.IsHomogeneous n ∧ B.IsHomogeneous n ∧ D.IsHomogeneous n ∧
      r = X 0 * A + X 1 * B + X 2 * D := by
  let u : ℂ := ↑(n + 1)
  have hu : u ≠ 0 := by
    unfold u
    exact_mod_cast Nat.succ_ne_zero n
  let R (i : Fin 3) := C u⁻¹ * pderiv i r
  have hR (i : Fin 3) : (R i).IsHomogeneous n := hr.pderiv.C_mul _
  refine ⟨R 0,R 1,R 2,hR 0,hR 1,hR 2,?_⟩
  have he : X 0 * pderiv 0 r + X 1 * pderiv 1 r + X 2 * pderiv 2 r = C u * r := by
    simpa only [u, Fin.sum_univ_three, nsmul_eq_mul, map_natCast] using hr.sum_X_mul_pderiv
  calc
    r = C u⁻¹ * (C u * r) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
    _ = _ := by
      rw [← he]
      unfold R
      ring

theorem through_point {r : Poly} {n : ℕ} {t : ℂ}
    (hr : r.IsHomogeneous (n + 1)) (hz : eval ![0,1,t] r = 0) :
    ∃ A B : Poly, A.IsHomogeneous n ∧ B.IsHomogeneous n ∧ r = X 0 * A + line t * B := by
  induction n generalizing r with
  | zero =>
    obtain ⟨A,B,D,hA,hB,hD,he⟩ := decompose hr
    have h : (B + C t * D).IsHomogeneous 0 := hB.add (hD.C_mul _)
    have e : eval ![0,1,t] (B + C t * D) = 0 := by
      rw [he] at hz
      simpa [third] using hz
    have hz' : B + C t * D = 0 := by
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
      rw [h, eval_C] at e
      rw [h, e, map_zero]
    refine ⟨A,D,hA,hD,?_⟩
    rw [he, eq_neg_of_add_eq_zero_left hz']
    unfold line
    ring
  | succ n ih =>
    obtain ⟨A,B,D,hA,hB,hD,he⟩ := decompose hr
    have hz' : eval ![0,1,t] (B + C t * D) = 0 := by
      rw [he] at hz
      simpa [third] using hz
    obtain ⟨R,S,hR,hS,he'⟩ := ih (hB.add (hD.C_mul _)) hz'
    have hY : (X 1 : Poly).IsHomogeneous 1 := isHomogeneous_X _ _
    refine ⟨A + R * X 1, D + S * X 1, hA.add (hR.mul hY), hD.add (hS.mul hY), ?_⟩
    calc
      r = X 0 * A + line t * D + X 1 * (B + C t * D) := by
        rw [he]
        unfold line
        ring
      _ = _ := by
        rw [he']
        ring

private theorem divide_once {P r : Poly} {a k : ℕ} {t : ℂ}
    (hp : P.IsHomogeneous (a + 1)) (ht : eval ![0,1,t] P ≠ 0)
    (hr : r.IsHomogeneous (a + 1 + k)) :
    ∃ A B V : Poly, A.IsHomogeneous (a + k) ∧ B.IsHomogeneous k ∧
      V.IsHomogeneous (a + k) ∧ r = X 0 * A + P * B + line t * V := by
  let c := eval ![0,1,t] r / eval ![0,1,t] P
  let B : Poly := C c * X 1 ^ k
  have hB : B.IsHomogeneous k := isHomogeneous_C_mul_X_pow _ _ _
  have h : (r - P * B).IsHomogeneous (a + k + 1) := by
    rw [show a + k + 1 = a + 1 + k by omega]
    exact hr.sub (hp.mul hB)
  have e : eval ![0,1,t] (r - P * B) = 0 := by
    rw [map_sub, map_mul, sub_eq_zero, mul_comm (eval _ P)]
    simpa [B, c] using (div_mul_cancel₀ (eval ![0,1,t] r) ht).symm
  obtain ⟨A,V,hA,hV,he⟩ := through_point h e
  refine ⟨A,B,V,hA,hB,hV,?_⟩
  rw [sub_eq_iff_eq_add.mp he]
  ring

private theorem divide {P r : Poly} {a k : ℕ} {t : ℂ}
    (hp : P.IsHomogeneous (a + 1)) (ht : eval ![0,1,t] P ≠ 0)
    (hr : r.IsHomogeneous (a + 1 + k)) :
    ∃ A B V : Poly, A.IsHomogeneous (a + k) ∧ B.IsHomogeneous k ∧
      V.IsHomogeneous a ∧ r = X 0 * A + P * B + line t ^ (k + 1) * V := by
  induction k generalizing r with
  | zero => simpa only [Nat.zero_add, pow_one] using divide_once (k := 0) hp ht hr
  | succ k ih =>
    obtain ⟨A,B,W,hA,hB,hW,he⟩ := divide_once (k := k + 1) hp ht hr
    rw [show a + (k + 1) = a + 1 + k by omega] at hW
    obtain ⟨R,S,V,hR,hS,hV,he'⟩ := ih hW
    refine ⟨A + R * line t, B + S * line t, V, hA.add (hR.mul (line_hom t)),
      hB.add (hS.mul (line_hom t)), hV, ?_⟩
    rw [he, he', pow_succ (line t) (k + 1)]
    ring

private theorem vanish {L : Dual} {P : Poly} {a k : ℕ}
    (hX : Kills L (X 0 ^ 2) (a + (a + k))) (hP : Kills L (X 0 * P) (a + k))
    {A B U : Poly} (hA : A.IsHomogeneous (a + k)) (hB : B.IsHomogeneous k)
    (hU : U.IsHomogeneous a) (W : Poly) :
    L (X 0 * U * (X 0 * A + P * B + W)) = L (X 0 * U * W) := by
  rw [show X 0 * U * (X 0 * A + P * B + W) =
    X 0 ^ 2 * (U * A) + X 0 * P * (U * B) + X 0 * U * W by ring,
    map_add, map_add, hX _ (hU.mul hA), hP _ (hU.mul hB), zero_add, zero_add]

/-- If there is no binary annihilator in degree a, a degree-(a+1)
annihilator generates the complementary kernel modulo X. -/
theorem high_of_low {L : Dual} {P : Poly} {a k : ℕ} {t : ℂ}
    (hp : P.IsHomogeneous (a + 1)) (ht : eval ![0,1,t] P ≠ 0)
    (hX : Kills L (X 0 ^ 2) (a + (a + k))) (hP : Kills L (X 0 * P) (a + k))
    (ha : 1 ≤ a)
    (low : ∀ v : Poly, v.IsHomogeneous a → Orthogonal L (a + 1 + k) v →
      ∃ A : Poly, A.IsHomogeneous (a - 1) ∧ v = X 0 * A)
    (r : Poly) (hr : r.IsHomogeneous (a + 1 + k)) (ho : Orthogonal L a r) :
    ∃ A B : Poly, A.IsHomogeneous (a + k) ∧ B.IsHomogeneous k ∧ r = X 0 * A + P * B := by
  obtain ⟨A,B,V,hA,hB,hV,he⟩ := divide (k := k) hp ht hr
  have h : Orthogonal L (a + 1 + k) V := by
    intro s hs
    obtain ⟨R,S,U,hR,hS,hU,he'⟩ := divide (k := k) hp ht hs
    have e := ho U hU
    rw [he, vanish hX hP hA hB hU] at e
    rw [mul_right_comm, he', vanish hX hP hR hS hV]
    rw [show X 0 * V * (line t ^ (k + 1) * U) = X 0 * U * (line t ^ (k + 1) * V) by ring, e]
  obtain ⟨D,hD,hVD⟩ := low V hV h
  have hd : (line t ^ (k + 1) * D).IsHomogeneous (a + k) := by
    rw [show a + k = 1 * (k + 1) + (a - 1) by omega]
    exact ((line_hom t).pow _).mul hD
  refine ⟨A + line t ^ (k + 1) * D,B,hA.add hd,hB,?_⟩
  rw [he, hVD]
  ring


/-- A minimal first generator suffices. There is no independent hypothesis
on the complementary kernel. -/
theorem generators_of_minimal {L : Dual} {P Q : Poly} {a b : ℕ}
    (deg : (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 4))
    (hp : P.IsHomogeneous a) (hq : Q.IsHomogeneous b)
    (hn : ∃ t : ℂ, eval ![0,1,t] P ≠ 0)
    (hX : Kills L (X 0 ^ 2) 4)
    (hP : Kills L (X 0 * P) (b - 2))
    (hQ : Kills L (X 0 * Q) (a - 2))
    (low : ∀ r : Poly, r.IsHomogeneous (a - 1) → Orthogonal L (b - 1) r →
      ∃ A : Poly, A.IsHomogeneous (a - 2) ∧ r = X 0 * A) :
    Generators L P Q a b := by
  refine ⟨deg,hp,hq,hn,hX,hP,hQ,?_,low⟩
  obtain ⟨t,ht⟩ := hn
  rcases deg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact high_of_low (a := 1) (k := 2) hp ht hX hP (by decide) low
  · exact high_of_low (a := 2) (k := 0) hp ht hX hP (by decide) low

/-- Every homogeneous test vanishing on the binary chart is a multiple
of X. The exceptional finite set allows division by one linear factor. -/
private theorem binary_zero {n : ℕ} {r : Poly} (hr : r.IsHomogeneous n)
    (s : Finset ℂ) (h : ∀ t ∉ s, eval ![0,1,t] r = 0) :
    r = 0 ∨ ∃ (m : ℕ) (A : Poly), m + 1 = n ∧ A.IsHomogeneous m ∧ r = X 0 * A := by
  classical
  induction n generalizing r s with
  | zero =>
    left
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset s
    have he := h t ht
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hr
    rw [hr, eval_C] at he
    rw [hr, he, map_zero]
  | succ n ih =>
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset s
    obtain ⟨A,B,hA,hB,e⟩ := through_point hr (h t ht)
    have hb : ∀ u ∉ insert t s, eval ![0,1,u] B = 0 := by
      intro u hu
      simp only [Finset.mem_insert, not_or] at hu
      have he := h u hu.2
      rw [e] at he
      simpa [line,third,sub_ne_zero.mpr hu.1] using he
    right
    rcases ih hB _ hb with hz | ⟨m,D,hm,hD,he⟩
    · exact ⟨n,A,rfl,hA,by simpa [hz] using e⟩
    · subst n
      refine ⟨m+1,A + D * line t,rfl,hA.add (hD.mul (line_hom t)),?_⟩
      rw [e, he]
      ring

/-- Every nonzero binary direction has a nonvanishing second generator
when the first generator has minimal degree. -/
theorem second_free {L : Dual} {d b : ℕ} (hd : d + b = 5) (hb : 1 ≤ b)
    (hX : Kills L (X 0 ^ 2) 4)
    (low : ∀ r : Poly, r.IsHomogeneous (d + 1) → Orthogonal L (b - 1) r →
      ∃ A : Poly, A.IsHomogeneous d ∧ r = X 0 * A)
    (y z : ℂ) (hpt : y ≠ 0 ∨ z ≠ 0) :
    ∃ Q : Poly, Q.IsHomogeneous b ∧ Kills L (X 0 * Q) d ∧ eval ![0,y,z] Q ≠ 0 := by
  by_contra! h
  obtain ⟨R,hR⟩ := solve (pairing L d b) ((pt 0 y z).comp (Tests b).subtype) (by
    intro Q hQ
    apply h Q.val Q.property
    intro r hr
    rw [mul_right_comm]
    exact hQ ⟨r,hr⟩)
  have e (Q : Poly) (hQ : Q.IsHomogeneous b) :
      L (X 0 * R.val * Q) = eval ![0,y,z] Q := LinearMap.congr_fun hR ⟨Q,hQ⟩
  obtain ⟨W,hW,hw⟩ : ∃ W : Poly, W.IsHomogeneous b ∧ eval ![0,y,z] W ≠ 0 := by
    rcases hpt with hy | hz
    · exact ⟨X 1 ^ b,isHomogeneous_X_pow _ _,by simpa using pow_ne_zero b hy⟩
    · exact ⟨X 2 ^ b,isHomogeneous_X_pow _ _,by simpa [third] using pow_ne_zero b hz⟩
  have hr : R.val.IsHomogeneous d := R.property
  have hn : ∃ s : ℂ, eval ![0,1,s] R.val ≠ 0 := by
    by_contra! hh
    apply hw
    rw [← e W hW]
    rcases binary_zero hr ∅ (fun t _ => hh t) with hz | ⟨m,A,hm,hA,he⟩
    · simp [hz]
    · rw [he, show X 0 * (X 0 * A) * W = X 0 ^ 2 * (A * W) by ring]
      have hh' : (A * W).IsHomogeneous 4 := by
        rw [show 4 = m + b by omega]
        exact hA.mul hW
      exact hX _ hh'
  let U : Poly := C y * X 2 - C z * X 1
  have hU : U.IsHomogeneous 1 := (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
  have hu : eval ![0,y,z] U = 0 := by simp [U, third, mul_comm]
  obtain ⟨A,_,hA⟩ := low _ (hr.mul hU) (by
    intro S hS
    rw [show X 0 * S * (R.val * U) = X 0 * R.val * (U * S) by ring,
      e (U * S) (by rw [show b = 1 + (b - 1) by omega]
                    exact hU.mul hS), map_mul, hu, zero_mul])
  have hroot (u : ℂ) (hnz : eval ![0,1,u] R.val ≠ 0) : y * u - z = 0 := by
    have he := congrArg (eval ![0,1,u]) hA
    simpa [U,third,hnz] using he
  obtain ⟨s,hs⟩ := three_nodes hn
  have h₀ := hroot s (hs 0)
  have h₁ := hroot (s+1) (hs 1)
  have hy : y = 0 := by linear_combination h₁ - h₀
  simp [hy] at h₀
  simp [hy,h₀] at hpt


private def binaryCubic : (Fin 4 → ℂ) →ₗ[ℂ] Poly where
  toFun v := C (v 0) * X 1 ^ 3 + C (v 1) * (X 1 ^ 2 * X 2) +
    C (v 2) * (X 1 * X 2 ^ 2) + C (v 3) * X 2 ^ 3
  map_add' := by
    intro u v
    simp [add_mul]
    ring
  map_smul' := by
    intro c u
    simp [smul_eq_C_mul]
    ring

private def cubicRows (L : Dual) : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.pi fun i =>
    (L.comp (LinearMap.mulLeft ℂ (X 0 * (![X 1 ^ 2,X 1 * X 2,X 2 ^ 2] i)))).comp binaryCubic

private theorem cubic_value {v : Fin 4 → ℂ} (hv : v ≠ 0) :
    ∃ t : ℂ, eval ![0,1,t] (binaryCubic v) ≠ 0 := by
  by_contra! h
  have e (u : ℂ) : v 0 + v 1 * u + v 2 * u ^ 2 + v 3 * u ^ 3 = 0 := by
    simpa [binaryCubic, third] using h u
  apply hv
  funext i
  change v i = 0
  fin_cases i
  · simpa using e 0
  · change v 1 = 0
    linear_combination -(1/2) * e 0 + e 1 - (1/3) * e (-1) - (1/6) * e 2
  · change v 2 = 0
    linear_combination (1/2) * e (-1) - e 0 + (1/2) * e 1
  · change v 3 = 0
    linear_combination -(1/6) * e (-1) + (1/2) * e 0 - (1/2) * e 1 + (1/6) * e 2

/-- The three quadratic moments impose at most three linear conditions
on the four binary cubic coefficients. -/
theorem exists_cubic {L : Dual} (hX : Kills L (X 0 ^ 2) 4) :
    ∃ P : Poly, P.IsHomogeneous 3 ∧ (∃ t : ℂ, eval ![0,1,t] P ≠ 0) ∧ Kills L (X 0 * P) 2 := by
  obtain ⟨v,hv,h⟩ : ∃ v, cubicRows L v = 0 ∧ v ≠ 0 := by
    by_contra! hn
    have hi : Function.Injective (cubicRows L) := by
      intro u v he
      exact sub_eq_zero.mp (hn (u - v) (by rw [map_sub, he, sub_self]))
    have he := (LinearMap.range (cubicRows L)).finrank_le
    rw [LinearMap.finrank_range_of_inj hi] at he
    simp at he
  let P := binaryCubic v
  have hY : (X 1 : Poly).IsHomogeneous 1 := isHomogeneous_X _ _
  have hZ : (X 2 : Poly).IsHomogeneous 1 := isHomogeneous_X _ _
  have hp : P.IsHomogeneous 3 :=
    (((((hY.pow 3).C_mul (v 0)).add (((hY.pow 2).mul hZ).C_mul (v 1))).add
      ((hY.mul (hZ.pow 2)).C_mul (v 2))).add ((hZ.pow 3).C_mul (v 3)))
  refine ⟨P,hp,cubic_value h,?_⟩
  let M := L.comp (LinearMap.mulLeft ℂ (X 0 * P))
  have hz (A : Poly) (hA : A.IsHomogeneous 1) : M (X 0 * A) = 0 := by
    change L (X 0 * P * (X 0 * A)) = 0
    rw [show X 0 * P * (X 0 * A) = X 0 ^ 2 * (P * A) by ring]
    exact hX _ (hp.mul hA)
  have he (i : Fin 3) : M (![X 1 ^ 2,X 1 * X 2,X 2 ^ 2] i) = 0 := by
    change L (X 0 * P * (![X 1 ^ 2,X 1 * X 2,X 2 ^ 2] i)) = 0
    rw [mul_right_comm]
    exact congrFun hv i
  have h0 : M (X 1 ^ 2) = 0 := he 0
  have h1 : M (X 1 * X 2) = 0 := he 1
  have h2 : M (X 2 ^ 2) = 0 := he 2
  intro r hr
  apply powers_separate 2 r hr M
  rintro _ ⟨x,y,z,rfl⟩
  rw [binary_square M hz, h0, h1, h2]
  ring

private theorem finite_roots {P : Poly} {n : ℕ} (hp : P.IsHomogeneous n)
    (hn : ∃ t : ℂ, eval ![0,1,t] P ≠ 0) :
    ∃ s : Finset ℂ, ∀ t : ℂ, eval ![0,1,t] P = 0 → t ∈ s := by
  classical
  induction n generalizing P with
  | zero =>
    obtain ⟨u,hu⟩ := hn
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
    rw [hp, eval_C] at hu
    refine ⟨∅, ?_⟩
    intro t he
    rw [hp, eval_C] at he
    exact (hu he).elim
  | succ n ih =>
    by_cases he : ∃ t : ℂ, eval ![0,1,t] P = 0
    · obtain ⟨t,ht⟩ := he
      obtain ⟨A,B,_,hB,e⟩ := through_point hp ht
      have ev (u : ℂ) : eval ![0,1,u] P = (u-t) * eval ![0,1,u] B := by
        rw [e]
        simp [line,third]
      obtain ⟨u,hu⟩ := hn
      rw [ev] at hu
      obtain ⟨s,hs⟩ := ih hB ⟨u,right_ne_zero_of_mul hu⟩
      refine ⟨insert t s,?_⟩
      intro v hv
      rw [ev, mul_eq_zero, sub_eq_zero] at hv
      exact Finset.mem_insert.mpr (hv.imp_right (hs v))
    · exact ⟨∅,fun t ht => (he ⟨t,ht⟩).elim⟩

private theorem avoid_scalar {u v c : ℂ} (hu : u ≠ 0) (hc : c ≠ -u / v) :
    u + c*v ≠ 0 := by
  intro h
  by_cases hv : v = 0
  · exact hu (by simpa [hv] using h)
  apply hc
  rw [eq_div_iff hv]
  exact eq_neg_of_add_eq_zero_right h

private theorem second_avoid {L : Dual} {d b : ℕ} (hd : d + b = 5) (hb : 1 ≤ b)
    (hX : Kills L (X 0 ^ 2) 4)
    (low : ∀ r : Poly, r.IsHomogeneous (d + 1) → Orthogonal L (b - 1) r →
      ∃ A : Poly, A.IsHomogeneous d ∧ r = X 0 * A)
    (s : Finset ℂ) :
    ∃ Q : Poly, Q.IsHomogeneous b ∧ Kills L (X 0 * Q) d ∧ eval ![0,0,1] Q ≠ 0 ∧
      ∀ t ∈ s, eval ![0,1,t] Q ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨Q,hQ,hk,he⟩ := second_free hd hb hX low 0 1 (Or.inr one_ne_zero)
    exact ⟨Q,hQ,hk,he,by simp⟩
  | @insert u s _ ih =>
    obtain ⟨Q,hQ,hk,he,hs⟩ := ih
    by_cases hu : eval ![0,1,u] Q = 0
    · obtain ⟨R,hR,hr,hn⟩ := second_free hd hb hX low 1 u (Or.inl one_ne_zero)
      let bad (t : ℂ) := -eval ![0,1,t] Q / eval ![0,1,t] R
      obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset
        (insert 0 (insert (-eval ![0,0,1] Q / eval ![0,0,1] R) (s.image bad)))
      simp only [Finset.mem_insert, not_or] at hc
      refine ⟨Q + C c * R,hQ.add (hR.C_mul _),?_,?_,?_⟩
      · intro A hA
        rw [show X 0 * (Q + C c * R) * A =
          X 0 * Q * A + C c * (X 0 * R * A) by ring, map_add, hk A hA, C_mul',
          map_smul, hr A hA, smul_zero, add_zero]
      · rw [map_add, map_mul, eval_C]
        exact avoid_scalar he hc.2.1
      · intro t ht
        rw [map_add, map_mul, eval_C]
        rcases Finset.mem_insert.mp ht with rfl | ht
        · rw [hu, zero_add]
          exact mul_ne_zero hc.1 hn
        · exact avoid_scalar (hs t ht) (fun e => hc.2.2 (Finset.mem_image.mpr ⟨t,ht,e.symm⟩))
    · exact ⟨Q,hQ,hk,he,by simpa [hu] using hs⟩

/-- The second generator avoids every zero of the first on the binary
projective line. We impose nonvanishing at [0 : 0 : 1] in either case. -/
def DisjointOnLine (P Q : Poly) : Prop :=
  eval ![0,0,1] Q ≠ 0 ∧ ∀ t : ℂ, eval ![0,1,t] P = 0 → eval ![0,1,t] Q ≠ 0

theorem exists_generators {L : Dual} (hX : Kills L (X 0 ^ 2) 4)
    (low : ∀ r : Poly, r.IsHomogeneous 1 → Orthogonal L 4 r →
      ∃ A : Poly, A.IsHomogeneous 0 ∧ r = X 0 * A) :
    ∃ (P Q : Poly) (a b : ℕ), Generators L P Q a b ∧ DisjointOnLine P Q := by
  by_cases h : ∀ r : Poly, r.IsHomogeneous 2 → Orthogonal L 3 r →
      ∃ A : Poly, A.IsHomogeneous 1 ∧ r = X 0 * A
  · obtain ⟨P,hp,hn,hP⟩ := exists_cubic hX
    obtain ⟨s,hs⟩ := finite_roots hp hn
    obtain ⟨Q,hq,hQ,h0,he⟩ := second_avoid (d := 1) (b := 4) rfl (by decide) hX h s
    exact ⟨P,Q,3,4,generators_of_minimal (Or.inr ⟨rfl,rfl⟩) hp hq hn hX hP hQ h,
      h0,fun t ht => he t (hs t ht)⟩
  push_neg at h
  obtain ⟨P,hp,horth,hbad⟩ := h
  have hn : ∃ t : ℂ, eval ![0,1,t] P ≠ 0 := by
    by_contra! hz
    rcases binary_zero hp ∅ (fun t _ => hz t) with h0 | ⟨m,A,hm,hA,he⟩
    · exact hbad 0 (isHomogeneous_zero _ _ _) (by simp [h0])
    · exact hbad A (by simpa [show m = 1 by omega] using hA) he
  have hP : Kills L (X 0 * P) 3 := by
    intro r hr
    rw [mul_right_comm]
    exact horth r hr
  obtain ⟨s,hs⟩ := finite_roots hp hn
  obtain ⟨Q,hq,hQ,h0,he⟩ := second_avoid (d := 0) (b := 5) rfl (by decide) hX low s
  exact ⟨P,Q,2,5,generators_of_minimal (Or.inl ⟨rfl,rfl⟩) hp hq hn hX hP hQ low,
    h0,fun t ht => he t (hs t ht)⟩

/-- The remaining geometric input refers only to pairs of equations. -/
def SectionTheorem : Prop :=
  ∀ (P Q : Poly) (a b : ℕ), ((a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 4)) →
    P.IsHomogeneous a → Q.IsHomogeneous b → DisjointOnLine P Q → Sections P Q a b

theorem length_of_double_line (sections : SectionTheorem) {F : Poly} {L : Dual}
    (hf : Represents F L) (hX : Kills L (X 0 ^ 2) 4)
    (low : ∀ r : Poly, r.IsHomogeneous 1 → Orthogonal L 4 r →
      ∃ A : Poly, A.IsHomogeneous 0 ∧ r = X 0 * A) : Length F 13 := by
  obtain ⟨P,Q,a,b,g,h⟩ := exists_generators hX low
  exact length_of_generators hf g (sections P Q a b g.degrees g.hP g.hQ h)

end TernarySextic.Cpx.DoubleLine
