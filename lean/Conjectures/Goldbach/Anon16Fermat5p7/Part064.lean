import Mathlib.Tactic

open Polynomial
namespace F57D7.Mumford

private abbrev F := ZMod 2
private abbrev P := Polynomial (ZMod 2)

def Reduced (A B : P) : Prop :=
  A.Monic ∧ A.natDegree ≤ 3 ∧ B.degree < (A.natDegree : WithBot ℕ) ∧
  A ∣ B^2 + B + (X^7+1)

noncomputable def A (a b c : F) : P := C a * X^3 + C b * X^2 + C c * X + 1
noncomputable def B (d e f : F) : P := C d * X^2 + C e * X + C f

def Valid (a b c d e f : F) : Prop :=
  d = 0 ∧
  ((a=0 ∧ b=0 ∧ c=0 ∧ e=0 ∧ f=0) ∨
   (a=0 ∧ b=0 ∧ c=1 ∧ e=0) ∨
   (a=0 ∧ b=1 ∧ c=0 ∧ e=1) ∨
   (a=1 ∧ ((b=0 ∧ c=1 ∧ e=0) ∨ (b=1 ∧ c=0 ∧ e=0) ∨ (b=1 ∧ c=1 ∧ e=1))))

abbrev Code := F × F × F × F × F × F
def good (v : Code) : Prop := Valid v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2
instance : DecidablePred good := fun v => by unfold good Valid; infer_instance

theorem count_codes : Fintype.card {v : Code // good v} = 11 := by decide +kernel

private theorem binary : ∀ t : F, t = 0 ∨ t = 1 := by decide +kernel

private theorem curve_poly (d e f : F) :
    B d e f ^ 2 + B d e f + (X^7+1) = X^7+C d*X^4+C (e+d)*X^2+C e*X+1 := by
  unfold B
  rw [CharTwo.add_sq, CharTwo.add_sq, mul_pow, mul_pow,
    ←map_pow,←map_pow,←map_pow, ZMod.pow_card, ZMod.pow_card, ZMod.pow_card, map_add]
  have h : C f + C f = 0 := CharTwo.add_self_eq_zero _
  linear_combination h

private theorem rem_zero {A B Q R : P} (hd : R.natDegree < A.natDegree)
    (he : B = A*Q+R) : A ∣ B ↔ R = 0 := by
  constructor
  · intro h
    have hr : A ∣ R := by
      rw [he] at h
      simpa only [add_sub_cancel_left] using dvd_sub h (dvd_mul_right A Q)
    exact by_contra fun hne => (not_le.mpr hd) (natDegree_le_of_dvd hr hne)
  · intro hr
    rw [he,hr,add_zero]
    exact dvd_mul_right _ _

private theorem degree_three (a b : F) : (A 1 a b).natDegree = 3 := by
  unfold A
  exact natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!) (by simp [coeff_X_pow,coeff_one])

private theorem degree_two (a : F) : (A 0 1 a).natDegree = 2 := by
  unfold A
  simp only [map_zero,zero_mul,zero_add]
  exact natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!) (by simp [coeff_X_pow,coeff_one])

private theorem degree_one : (A 0 0 1).natDegree = 1 := by simp [A]

private def r0 (a b d : F) : F := -a^4+3*a^2*b+a*d-2*a-b^2+1
private def r1 (a b d e : F) : F :=
  -a^4*b+a^3+3*a^2*b^2+a*b*d-4*a*b-b^3+e-d+1
private def r2 (a b d e : F) : F :=
  -a^5+4*a^3*b+a^2*d-3*a^2-3*a*b^2-b*d+2*b+e+d

private theorem cubic_rem (a b d e f : F) :
    A 1 a b ∣ B d e f ^ 2 + B d e f + (X^7+1) ↔
    r0 a b d = 0 ∧ r1 a b d e = 0 ∧ r2 a b d e = 0 := by
  let Q : P := X^4-X^3*C a + X^2*(C a^2-C b) +
    X*(-C a^3+2*C a*C b+C d-1)+C a^4-3*C a^2*C b-C a*C d+2*C a+C b^2
  let R : P := C (r2 a b d e)*X^2+C (r1 a b d e)*X+C (r0 a b d)
  have he : B d e f ^ 2 + B d e f + (X^7+1) = A 1 a b * Q + R := by
    rw [curve_poly]
    dsimp only [A,Q,R,r0,r1,r2]
    simp only [map_one,map_neg,map_add,map_sub,map_mul,map_pow,map_ofNat]
    ring
  have hd : R.natDegree < (A 1 a b).natDegree := by
    rw [degree_three]
    unfold R
    compute_degree!
  rw [rem_zero hd he]
  constructor
  · intro h
    have hx (i : ℕ) := congrArg (fun t : P => t.coeff i) h
    exact ⟨by simpa [R,coeff_X_pow,coeff_X] using hx 0,
      by simpa [R,coeff_X_pow,coeff_X] using hx 1,
      by simpa [R,coeff_X_pow,coeff_X] using hx 2⟩
  · rintro ⟨h0,h1,h2⟩
    simp [R,h0,h1,h2]

private def s0 (a e : F) : F := a^5-4*a^3+3*a-e+1
private def s1 (a e : F) : F := a^6-5*a^4+6*a^2-a*e+e-1

private theorem quadratic_rem (a e f : F) :
    A 0 1 a ∣ B 0 e f ^ 2 + B 0 e f + (X^7+1) ↔ s0 a e = 0 ∧ s1 a e = 0 := by
  let Q : P := X^5-X^4*C a + X^3*(C a^2-1) +
    X^2*(-C a^3+2*C a)+X*(C a^4-3*C a^2+1)-C a^5+4*C a^3-3*C a+C e
  let R : P := C (s1 a e)*X+C (s0 a e)
  have he : B 0 e f ^ 2 + B 0 e f + (X^7+1) = A 0 1 a * Q + R := by
    rw [curve_poly]
    dsimp only [A,Q,R,s0,s1]
    simp only [map_one,map_zero,map_add,map_sub,map_mul,map_pow,map_ofNat]
    ring
  have hd : R.natDegree < (A 0 1 a).natDegree := by
    rw [degree_two]
    unfold R
    compute_degree!
  rw [rem_zero hd he]
  constructor
  · intro h
    have hx (i : ℕ) := congrArg (fun t : P => t.coeff i) h
    exact ⟨by simpa [R,coeff_X] using hx 0, by simpa [R,coeff_X] using hx 1⟩
  · rintro ⟨h0,h1⟩
    simp [R,h0,h1]


private theorem monic (a b c : F) : (A a b c).Monic := by
  have hne : A a b c ≠ 0 := by
    intro h
    have hx := congrArg (Polynomial.eval (0 : F)) h
    simp [A] at hx
  exact (binary _).resolve_left (leadingCoeff_ne_zero.mpr hne)

private theorem B_three (d e f : F) : (B d e f).degree < ((3:ℕ):WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  apply natDegree_le_iff_coeff_eq_zero.mp (show (B d e f).natDegree ≤ 2 by unfold B; compute_degree!)
  omega

private theorem B_two (d e f : F) : (B d e f).degree < ((2:ℕ):WithBot ℕ) ↔ d = 0 := by
  rw [degree_lt_iff_coeff_zero]
  constructor
  · intro h
    simpa [B,coeff_X_pow] using h 2 le_rfl
  · rintro rfl i hi
    apply natDegree_le_iff_coeff_eq_zero.mp (show (B 0 e f).natDegree ≤ 1 by
      simp only [B,map_zero,zero_mul,zero_add]; compute_degree!)
    omega

private theorem B_one (d e f : F) :
    (B d e f).degree < ((1:ℕ):WithBot ℕ) ↔ d = 0 ∧ e = 0 := by
  rw [degree_lt_iff_coeff_zero]
  constructor
  · intro h
    exact ⟨by simpa [B,coeff_X_pow] using h 2 (by decide),by simpa [B,coeff_X_pow] using h 1 le_rfl⟩
  · rintro ⟨rfl,rfl⟩ i hi
    have h : i ≠ 0 := by omega
    simp [B,coeff_C,h]

private theorem B_zero (d e f : F) :
    (B d e f).degree < ((0:ℕ):WithBot ℕ) ↔ d = 0 ∧ e = 0 ∧ f = 0 := by
  rw [degree_lt_iff_coeff_zero]
  constructor
  · intro h
    exact ⟨by simpa [B,coeff_X_pow] using h 2 (by decide),by simpa [B,coeff_X_pow] using h 1 (by decide),
      by simpa [B] using h 0 le_rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩ i _
    simp [B]

private theorem linear_dvd (f : F) :
    A 0 0 1 ∣ B 0 0 f ^ 2 + B 0 0 f + (X^7+1) := by
  rw [curve_poly]
  simp only [A,map_zero,map_one,zero_mul,zero_add,add_zero,one_mul]
  exact ⟨X^6-X^5+X^4-X^3+X^2-X+1,by ring⟩

theorem classify (a b c d e f : F) : Reduced (A a b c) (B d e f) ↔ Valid a b c d e f := by
  unfold Reduced
  rw [and_iff_right (monic a b c)]
  rcases binary a with rfl|rfl
  · rcases binary b with rfl|rfl
    · rcases binary c with rfl|rfl
      · have h : A 0 0 0 = 1 := by simp [A]
        rw [h,natDegree_one,B_zero]
        simp [Valid]
      · rw [degree_one,B_one]
        constructor
        · rintro ⟨_,⟨rfl,rfl⟩,_⟩
          simp [Valid]
        · intro h
          have hd : d = 0 ∧ e = 0 := by simpa [Valid] using h
          obtain ⟨rfl,rfl⟩ := hd
          exact ⟨by decide,⟨rfl,rfl⟩,linear_dvd f⟩
    · rw [degree_two,B_two]
      by_cases hd : d = 0
      · subst d
        rw [quadratic_rem]
        exact (show ∀ c e f : F, (2 ≤ (3:ℕ) ∧ (0:F) = 0 ∧ s0 c e = 0 ∧ s1 c e = 0) ↔
          Valid 0 1 c 0 e f by unfold Valid; decide +kernel) c e f
      · simp [hd,Valid]
  · rw [degree_three,and_iff_right (B_three d e f),cubic_rem]
    have ht : ∀ d e f : F, (3 ≤ (3:ℕ) ∧ r0 b c d = 0 ∧ r1 b c d e = 0 ∧
        r2 b c d e = 0) ↔ Valid 1 b c d e f := by
      simp only [Valid, one_ne_zero, false_and, false_or, true_and, le_refl]
      rcases binary b with rfl|rfl <;> rcases binary c with rfl|rfl <;>
        simp <;> decide +kernel
    exact ht d e f


abbrev Pairs := {t : P × P // Reduced t.1 t.2}

private theorem constant_coeff {p q : P} (h : Reduced p q) : p.coeff 0 = 1 := by
  rcases binary (p.coeff 0) with h0|h1
  · have hx : p.eval 0 = 0 := by rwa [← coeff_zero_eq_eval_zero]
    obtain ⟨v,hv⟩ := h.2.2.2
    have hq := congrArg (Polynomial.eval (0 : F)) hv
    have he : q.eval 0 ^ 2 = q.eval 0 := ZMod.pow_card _
    simp only [eval_add,eval_pow,eval_X,eval_one,eval_mul,hx,he,CharTwo.add_self_eq_zero,
      zero_pow (by decide : (7:ℕ) ≠ 0),zero_add,zero_mul] at hq
    exact (one_ne_zero hq).elim
  · exact h1

private theorem represent {p q : P} (h : Reduced p q) :
    A (p.coeff 3) (p.coeff 2) (p.coeff 1) = p ∧
    B (q.coeff 2) (q.coeff 1) (q.coeff 0) = q := by
  have hp := h.2.1
  have hq : q.natDegree < 3 := by
    by_cases hz : q = 0
    · simp [hz]
    · exact lt_of_lt_of_le ((natDegree_lt_iff_degree_lt hz).mpr h.2.2.1) hp
  constructor
  · symm
    calc
      p = _ := p.as_sum_range_C_mul_X_pow' (show p.natDegree < 4 by omega)
      _ = _ := by
        simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
          constant_coeff h,map_one,pow_zero,pow_one,mul_one,A]
        ring
  · symm
    calc
      q = _ := q.as_sum_range_C_mul_X_pow' hq
      _ = _ := by
        simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
          pow_zero,pow_one,mul_one,B]
        ring

private noncomputable def encode (t : Pairs) : {v : Code // good v} :=
  ⟨(t.val.1.coeff 3,t.val.1.coeff 2,t.val.1.coeff 1,
    t.val.2.coeff 2,t.val.2.coeff 1,t.val.2.coeff 0),by
    obtain ⟨⟨p,q⟩,h⟩ := t
    dsimp only [good]
    apply (classify _ _ _ _ _ _).mp
    rw [(represent h).1,(represent h).2]
    exact h⟩

private noncomputable def decode (v : {v : Code // good v}) : Pairs := by
  obtain ⟨⟨a,b,c,d,e,f⟩,h⟩ := v
  exact ⟨(A a b c,B d e f),(classify _ _ _ _ _ _).mpr h⟩

noncomputable def equivalence : Pairs ≃ {v : Code // good v} where
  toFun := encode
  invFun := decode
  left_inv := by
    rintro ⟨⟨p,q⟩,h⟩
    exact Subtype.ext (Prod.ext (represent h).1 (represent h).2)
  right_inv := by
    rintro ⟨⟨a,b,c,d,e,f⟩,h⟩
    apply Subtype.ext
    change ((A a b c).coeff 3,(A a b c).coeff 2,(A a b c).coeff 1,
      (B d e f).coeff 2,(B d e f).coeff 1,(B d e f).coeff 0) = _
    simp [A,B,coeff_X_pow,coeff_one,coeff_C]

theorem count : Nat.card Pairs = 11 := by
  rw [Nat.card_congr equivalence,Nat.card_eq_fintype_card,count_codes]

end F57D7.Mumford
