import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Binary

/-! The polynomial substitution given by the trace of an invertible variable. -/

noncomputable section
namespace PosSplit
open Polynomial Finset

/-- For degree at most m, this is X^m B(X+X⁻¹). -/
def tsym (m : ℕ) (B : R) : R :=
  MvPolynomial.aeval ![(X : R)^2 + 1, X] (B.homogenize m)

/-- Center the trace substitution in a string of n+1 coefficients. -/
def tpair (n : ℕ) (B : R) : R := (X+1)^(n % 2) * tsym (n/2) B

/-- The trace substitution with the minimal clearing power. -/
def tprime (B : R) : R := tsym B.natDegree B

@[simp] theorem tsym_zero (m : ℕ) : tsym m 0 = 0 := by simp [tsym]

@[simp] theorem tsym_one (m : ℕ) : tsym m 1 = X^m := by simp [tsym]

theorem tsym_add (m : ℕ) (B D : R) : tsym m (B+D) = tsym m B + tsym m D := by
  simp [tsym]

theorem tsym_sub (m : ℕ) (B D : R) : tsym m (B-D) = tsym m B - tsym m D := by
  simp [tsym]

theorem tsym_mul {i j : ℕ} {B D : R} (hb : B.natDegree ≤ i) (hd : D.natDegree ≤ j) :
    tsym (i+j) (B*D) = tsym i B * tsym j D := by
  rw [tsym, homogenize_mul _ _ hb hd, map_mul]
  rfl

theorem tsym_pad {i m : ℕ} {B : R} (hb : B.natDegree ≤ i) (hi : i ≤ m) :
    tsym m B = tsym i B * X^(m-i) := by
  have h := tsym_mul hb (show (1:R).natDegree ≤ m-i by simp)
  rw [Nat.add_sub_of_le hi, mul_one, tsym_one] at h
  exact h

theorem tsym_C_mul_X_pow {i m : ℕ} (hi : i ≤ m) (a : F) :
    tsym m (C a * X^i) = C a * ((X^2+1)^i * X^(m-i)) := by
  rw [tsym, homogenize_C_mul, homogenize_X_pow hi]
  simp [C_eq_algebraMap]

theorem tpair_add (n : ℕ) (B D : R) : tpair n (B+D) = tpair n B + tpair n D := by
  rw [tpair, tsym_add, mul_add]
  rfl

theorem tprime_X : tprime X = (X+1)^2 := by
  have htwo : (2 : R) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C : F →+* R) (show (2:F) = 0 by decide)
  simp [tprime, tsym, homogenize_X (by decide : 1 ≠ 0), add_sq, htwo]

theorem tprime_X_add_one : tprime (X+1) = phi3 := by
  simp [tprime, tsym, homogenize_X (by decide : 1 ≠ 0), phi3, add_right_comm]

end PosSplit

end

/-! Degrees and reflection identities for the trace substitution. -/

noncomputable section
namespace PosSplit
open Polynomial Finset

private lemma reflect_pow_fixed {A : R} {n : ℕ} (ha : A.natDegree ≤ n)
    (hr : reflect n A = A) (i : ℕ) :
    reflect (n*i) (A^i) = A^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hai : (A^i).natDegree ≤ n*i := by rw [natDegree_pow, mul_comm]; gcongr
    rw [Nat.mul_succ, pow_succ, reflect_mul _ _ hai ha, ih, hr]

private lemma deg_two : ((X : R)^2 + 1).natDegree = 2 := by
  simp

private lemma deg_one : ((X : R)+1).natDegree = 1 := by
  simp

private lemma tsym_properties {m : ℕ} {B : R} (hb : B.natDegree ≤ m) :
    (tsym m B).natDegree ≤ 2*m ∧
    reflect (2*m) (tsym m B) = tsym m B ∧ (tsym m B).coeff 0 = B.coeff m := by
  refine induction_with_natDegree_le (fun B : R => (tsym m B).natDegree ≤ 2*m ∧
    reflect (2*m) (tsym m B) = tsym m B ∧ (tsym m B).coeff 0 = B.coeff m)
    m ?_ ?_ ?_ B hb
  · simp
  · intro i a _ hi
    rw [tsym_C_mul_X_pow hi]
    have hdeg : (((X : R)^2+1)^i).natDegree ≤ 2*i := by
      rw [natDegree_pow, deg_two, mul_comm]
    have hdeg' : ((X:R)^(m-i)).natDegree ≤ 2*(m-i) := by rw [natDegree_X_pow]; omega
    refine ⟨(natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_), ?_, ?_⟩
    · omega
    · have href : reflect 2 ((X:R)^2+1) = X^2+1 := by
        simp [add_comm]
      rw [reflect_C_mul, show 2*m = 2*i+2*(m-i) by omega, reflect_mul _ _ hdeg hdeg',
        reflect_pow_fixed deg_two.le href i, reflect_monomial, revAt_le (by omega),
        show 2*(m-i)-(m-i) = m-i by omega]
    · rw [coeff_zero_eq_eval_zero, coeff_C_mul, coeff_X_pow]
      by_cases him : i = m
      · simp [him]
      · simp [Ne.symm him, zero_pow (show m-i ≠ 0 by omega)]
  · rintro A D _ _ ⟨ha,ha',ha''⟩ ⟨hd,hd',hd''⟩
    rw [tsym_add, reflect_add, ha', hd', coeff_add, ha'', hd'', coeff_add]
    exact ⟨(natDegree_add_le _ _).trans (max_le ha hd), rfl, rfl⟩

theorem tsym_degree_le {m : ℕ} {B : R} (hb : B.natDegree ≤ m) :
    (tsym m B).natDegree ≤ 2*m := (tsym_properties hb).1

theorem tsym_reflect {m : ℕ} {B : R} (hb : B.natDegree ≤ m) :
    reflect (2*m) (tsym m B) = tsym m B := (tsym_properties hb).2.1

theorem tsym_coeff_zero {m : ℕ} {B : R} (hb : B.natDegree ≤ m) :
    (tsym m B).coeff 0 = B.coeff m := (tsym_properties hb).2.2

theorem tpair_degree_le {n : ℕ} {B : R} (hb : B.natDegree ≤ n/2) :
    (tpair n B).natDegree ≤ n := by
  unfold tpair
  refine natDegree_mul_le.trans ?_
  rw [natDegree_pow, deg_one]
  have := tsym_degree_le hb
  omega

theorem tpair_reflect {n : ℕ} {B : R} (hb : B.natDegree ≤ n/2) :
    reflect n (tpair n B) = tpair n B := by
  have ha : ((X:R)+1).natDegree ≤ 1 := deg_one.le
  have hd : (((X:R)+1)^(n % 2)).natDegree ≤ 1*(n % 2) := by
    rw [natDegree_pow, deg_one, mul_comm]
  have hr : reflect 1 ((X:R)+1) = X+1 := by simp [add_comm]
  unfold tpair
  conv_lhs => arg 1; rw [show n = 1*(n % 2)+2*(n/2) by omega]
  rw [reflect_mul _ _ hd (tsym_degree_le hb), tsym_reflect hb, reflect_pow_fixed ha hr]

theorem tprime_coeff_zero (P : R) : (tprime P).coeff 0 = P.leadingCoeff :=
  tsym_coeff_zero le_rfl

theorem tprime_ne_zero {P : R} (hp : P ≠ 0) : tprime P ≠ 0 := by
  intro he
  exact hp (leadingCoeff_eq_zero.mp (by rw [← tprime_coeff_zero, he, coeff_zero]))

theorem tprime_degree (P : R) : (tprime P).natDegree = 2 * P.natDegree := by
  by_cases hp : P = 0
  · simp [hp, tprime]
  have hd : P.natDegree ≤ P.natDegree := le_rfl
  refine natDegree_eq_of_le_of_coeff_ne_zero (tsym_degree_le hd) ?_
  rw [← revAt_zero (2*P.natDegree), ← coeff_reflect, tprime, tsym_reflect hd,
    tsym_coeff_zero hd]
  exact leadingCoeff_ne_zero.mpr hp

theorem tprime_reverse (P : R) : (tprime P).reverse = tprime P := by
  rw [reverse, tprime_degree]
  exact tsym_reflect le_rfl

theorem tprime_dvd {A B : R} (h : A ∣ B) : tprime A ∣ tprime B := by
  obtain ⟨C,rfl⟩ := h
  by_cases hA : A = 0
  · simp [hA]
  by_cases hC : C = 0
  · simp [hC, tprime]
  rw [tprime, tprime, natDegree_mul hA hC, tsym_mul le_rfl le_rfl]
  exact dvd_mul_right _ _

end PosSplit

end

/-! Horner evaluation of the trace substitution on binary words. -/

namespace PosSplit.BitPoly
open Polynomial

/-- Read the low bit as the constant term. Each step multiplies the
previous transformed polynomial by X²+1 and inserts the center bit. -/
private def hornerT (m b : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => a)
    (fun k f a =>
      let z := f (a >>> 1)
      ((z <<< 2) ^^^ z) ^^^ ((a &&& 1) <<< (k+1))) m b

/-- Evaluate the centered trace substitution with width n+1. -/
def makeT (n b : ℕ) : ℕ :=
  let d := b.log2
  let z := hornerT d b <<< (n/2-d)
  if n % 2 = 0 then z else (z <<< 1) ^^^ z

private lemma degree_decode_le {b m : ℕ} (hb : b < 2^(m+1)) :
    (decode b).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have h := Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) hk))
  simp [h]

private lemma decode_low (b : ℕ) :
    decode (b &&& 1) = C ((decode b).coeff 0) := by
  ext i
  simp only [coeff_decode, coeff_C, Nat.testBit_and, Bool.and_eq_true,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  by_cases hi : i = 0 <;> simp [hi]

private lemma decode_rec (b : ℕ) :
    decode b = X * decode (b >>> 1) + C ((decode b).coeff 0) := by
  ext i
  cases i with
  | zero => rw [coeff_add, coeff_X_mul_zero, coeff_C, ite_eq_left rfl, zero_add]
  | succ i =>
    rw [coeff_add, coeff_X_mul, coeff_C, ite_eq_right (Nat.succ_ne_zero i), add_zero,
      coeff_decode, coeff_decode, Nat.testBit_shiftRight, add_comm]

private lemma hornerT_eq {m b : ℕ} (hb : b < 2^(m+1)) :
    decode (hornerT m b) = tsym m (decode b) := by
  induction m generalizing b with
  | zero =>
    have h : b = 0 ∨ b = 1 := by norm_num at hb; omega
    rcases h with rfl | rfl <;> simp [hornerT]
  | succ m ih =>
    have hs : b >>> 1 < 2^(m+1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using hb
    change decode (((hornerT m (b >>> 1) <<< 2) ^^^ hornerT m (b >>> 1)) ^^^
        ((b &&& 1) <<< (m+1))) = _
    rw [decode_xor, decode_xor, decode_shiftLeft, decode_shiftLeft, decode_low, ih hs]
    conv_rhs => arg 2; rw [decode_rec b]
    rw [tsym_add, show m+1 = 1+m by omega,
      tsym_mul (show (X : R).natDegree ≤ 1 by simp) (degree_decode_le hs)]
    have hx : tsym 1 X = (X:R)^2+1 := by
      simp [tsym, homogenize_X (by decide : 1 ≠ 0)]
    have hc (r : F) (k : ℕ) : tsym k (C r) = C r * X^k := by
      rw [tsym, homogenize_C]
      simp [C_eq_algebraMap]
    rw [hx, hc, add_comm 1 m]
    ring

theorem makeT_eq {n b : ℕ} (hb : b < 2^(n/2+1)) :
    decode (makeT n b) = tpair n (decode b) := by
  have hd : b.log2 ≤ n/2 := by
    by_cases h : b = 0
    · simp [h]
    · exact Nat.le_of_lt_succ ((Nat.log2_lt h).mpr hb)
  have hz : decode (hornerT b.log2 b <<< (n/2 - b.log2)) = tsym (n/2) (decode b) := by
    rw [decode_shiftLeft, hornerT_eq Nat.lt_log2_self,
      tsym_pad (degree_decode_le Nat.lt_log2_self) hd, mul_comm]
  unfold makeT tpair
  dsimp only
  by_cases he : n % 2 = 0
  · rw [ite_eq_left he, hz, he, pow_zero, one_mul]
  · rw [ite_eq_right he, decode_xor, decode_shiftLeft, hz,
      show n % 2 = 1 by omega, pow_one, pow_one, add_mul, one_mul]

end PosSplit.BitPoly

/-! Vanishing center and injectivity of the trace substitution. -/

namespace PosSplit
open Polynomial

private lemma add_self_eq_zero (a : F) : a + a = 0 := by revert a; decide

theorem tpair_revSum {n : ℕ} {B : R} (hB : B.natDegree ≤ n/2) :
    revSum n (tpair n B) = 0 := by
  rw [revSum, tpair_reflect hB]
  ext i
  rw [coeff_add, coeff_zero, add_self_eq_zero]

theorem tsym_ne_zero {m : ℕ} {B : R} (hB : B.natDegree ≤ m) (hb : B ≠ 0) :
    tsym m B ≠ 0 := by
  rw [tsym_pad (le_refl _) hB]
  exact mul_ne_zero (tprime_ne_zero hb) (pow_ne_zero _ X_ne_zero)

theorem tpair_ne_zero {n : ℕ} {B : R} (hB : B.natDegree ≤ n/2) (hb : B ≠ 0) :
    tpair n B ≠ 0 := by
  have hx : (X:R)+1 ≠ 0 := ne_zero_of_natDegree_gt (n:=0) (by simp)
  exact mul_ne_zero (pow_ne_zero _ hx) (tsym_ne_zero hB hb)

theorem tpair_inj {n : ℕ} {B C : R} (hB : B.natDegree ≤ n/2) (hC : C.natDegree ≤ n/2)
    (h : tpair n B = tpair n C) : B = C := by
  by_contra he
  apply tpair_ne_zero ((natDegree_sub_le B C).trans (max_le hB hC)) (sub_ne_zero.mpr he)
  rw [tpair, tsym_sub, mul_sub]
  exact sub_eq_zero.mpr h

private lemma tsym_coeff_center {m : ℕ} {B : R} (hb : B.coeff 0 = 0)
    (hB : B.natDegree ≤ m) : (tsym m B).coeff m = 0 := by
  by_cases hzero : B = 0
  · simp [hzero]
  obtain ⟨C,rfl⟩ := X_dvd_iff.mpr hb
  rw [natDegree_mul X_ne_zero (right_ne_zero_of_mul hzero), natDegree_X] at hB
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
  have hc : C.natDegree ≤ k := by omega
  rw [tsym_mul (show (X:R).natDegree ≤ 1 by simp) hc,
    show tsym 1 X = (X+1)^2 by simpa only [tprime, natDegree_X] using tprime_X]
  have hx : ((X:R)+1)^2 = X^2+1 := by
    have h2 : (2:R) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero R 2
    rw [add_sq, h2]; ring
  rw [hx, add_mul, one_mul, coeff_add, coeff_X_pow_mul']
  by_cases hk : k = 0
  · rw [ite_eq_right (by omega : ¬2 ≤ 1 + k), coeff_eq_zero_of_natDegree_lt
      (show (tsym k C).natDegree < 1+k by have := tsym_degree_le hc; omega), zero_add]
  · rw [ite_eq_left (by omega : 2 ≤ 1 + k)]
    have he := congrArg (fun A : R => A.coeff (1+k)) (tsym_reflect hc)
    change (reflect (2*k) (tsym k C)).coeff (1+k) = _ at he
    rw [coeff_reflect, revAt_le (by omega), show 2*k-(1+k) = 1+k-2 by omega] at he
    rw [he, add_self_eq_zero]

theorem tpair_coeff_center {n : ℕ} {B : R} (hn : Even n) (hb : B.coeff 0 = 0)
    (hB : B.natDegree ≤ n/2) : (tpair n B).coeff (n/2) = 0 := by
  rw [tpair, Nat.even_iff.mp hn, pow_zero, one_mul]
  exact tsym_coeff_center hb hB

end PosSplit

/-! Every even reciprocal polynomial is a trace substitution. Distinct
irreducibles give coprime substitutions, so one can charge the degree
of each irreducible to half the degree of any common multiple. -/

noncomputable section
namespace PosSplit
open Polynomial Finset

private lemma strip_symmetric {m : ℕ} {D : R}
    (hd : D.natDegree ≤ 2 * (m+1)) (hr : reflect (2*(m+1)) D = D)
    (h0 : D.coeff 0 = 0) :
    ∃ W : R, W.natDegree ≤ 2*m ∧ reflect (2*m) W = W ∧ D = W * X := by
  have ht : D.coeff (2*(m+1)) = 0 := by
    rw [← revAt_zero (2*(m+1)), ← coeff_reflect, hr, h0]
  have hw : D.natDegree ≤ 2*m+1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rcases eq_or_ne i (2*(m+1)) with rfl | he
    · exact ht
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hw' : D.divX.natDegree ≤ 2*m := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    omega
  have he : D.divX * X = D := by simpa [h0] using divX_mul_X_add D
  refine ⟨D.divX, hw', ?_, he.symm⟩
  apply mul_right_cancel₀ (X_ne_zero : (X:R) ≠ 0)
  have hx : (X:R).natDegree ≤ 2 := by simp
  have hxr : reflect 2 (X:R) = X := by
    simpa using (reflect_monomial 2 1 (R:=F))
  calc
    _ = reflect (2*m + 2) (D.divX * X) := by rw [reflect_mul _ _ hw' hx, hxr]
    _ = D := by rw [he, ← Nat.mul_succ, hr]
    _ = _ := he.symm

/-- A symmetric coefficient string of odd length has a polynomial in the
trace as its centered representative, even when the two ends are zero. -/
theorem exists_tsym {m : ℕ} {A : R}
    (hd : A.natDegree ≤ 2*m) (hr : reflect (2*m) A = A) :
    ∃ B : R, B.natDegree ≤ m ∧ tsym m B = A := by
  induction m generalizing A with
  | zero =>
    have ha : A.natDegree = 0 := by omega
    refine ⟨A, ha.le, ?_⟩
    conv => lhs; arg 2; rw [eq_C_of_natDegree_eq_zero ha]
    rw [tsym, homogenize_C]
    simpa [C_eq_algebraMap] using (eq_C_of_natDegree_eq_zero ha).symm
  | succ m ih =>
    let B : R := C (A.coeff 0) * X^(m+1)
    have hb : B.natDegree ≤ m+1 := natDegree_C_mul_X_pow_le _ _
    obtain ⟨W,hw,hwr,he⟩ := strip_symmetric (m:=m) (D := A - tsym (m+1) B)
      ((natDegree_sub_le _ _).trans (max_le hd (tsym_degree_le hb)))
      (by rw [reflect_sub, hr, tsym_reflect hb])
      (by rw [coeff_sub, tsym_coeff_zero hb]; simp [B])
    obtain ⟨V,hv,hve⟩ := ih hw hwr
    refine ⟨V+B,(natDegree_add_le _ _).trans (max_le (by omega) hb), ?_⟩
    rw [tsym_add, tsym_pad hv (Nat.le_succ m), hve, show m.succ - m = 1 by omega, pow_one,
      ← he, sub_add_cancel]

theorem exists_tprime {A : R} (hr : A.reverse = A) (he : Even A.natDegree) :
    ∃ B : R, tprime B = A := by
  by_cases hA : A = 0
  · exact ⟨0, by simp [tprime, hA]⟩
  obtain ⟨m,hm⟩ := he
  rw [← two_mul] at hm
  rw [reverse, hm] at hr
  obtain ⟨B,hb,hh⟩ := exists_tsym hm.le hr
  have h0 : A.coeff 0 ≠ 0 := by
    rw [← hr, coeff_reflect, revAt_zero, ← hm, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hA
  have hbm : B.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hb (by
    rw [← tsym_coeff_zero hb, hh]; exact h0)
  exact ⟨B, by rw [tprime, hbm, hh]⟩

theorem bad_tprime {H : R} (hb : badRev H) :
    ∃ P : R, Irreducible P ∧ tprime P ∣ H := by
  obtain ⟨A,hd,hr,hpos,he⟩ := hb
  obtain ⟨B,hb⟩ := exists_tprime hr he
  rw [← hb, tprime_degree] at hpos
  obtain ⟨P,hp,hpb⟩ := WfDvdMonoid.exists_irreducible_factor
    (show ¬IsUnit B by intro hu; rw [natDegree_eq_zero_of_isUnit hu] at hpos; omega)
    (ne_zero_of_natDegree_gt (show 0 < B.natDegree by omega))
  exact ⟨P,hp,(tprime_dvd hpb).trans (hb.symm ▸ hd)⟩

theorem tprime_coprime_X {P : R} (hp : P ≠ 0) : IsCoprime (tprime P) X := by
  apply IsCoprime.symm
  rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff, tprime_coeff_zero]
  exact leadingCoeff_ne_zero.mpr hp

theorem tprime_dvd_tsym {P B : R} {m : ℕ} (hb : B.natDegree ≤ m) (h : P ∣ B) :
    tprime P ∣ tsym m B := by
  rw [tsym_pad (le_refl _) hb]
  exact dvd_mul_of_dvd_left (tprime_dvd h) _

/-- Homogenizing a Bézout identity at a common degree produces a power
of X. The nonzero constant coefficient lets us cancel that power. -/
theorem tprime_coprime {P Q : R} (hp : P ≠ 0) (hc : IsCoprime P Q) :
    IsCoprime (tprime P) (tprime Q) := by
  rw [← isRelPrime_iff_isCoprime]
  intro D hd hd'
  obtain ⟨U,V,he⟩ := hc
  let m := max (U*P).natDegree (V*Q).natDegree
  have ht : D ∣ tsym m (U*P) := hd.trans
    (tprime_dvd_tsym (le_max_left _ _) (dvd_mul_left _ _))
  have ht' : D ∣ tsym m (V*Q) := hd'.trans
    (tprime_dvd_tsym (le_max_right _ _) (dvd_mul_left _ _))
  have hdX := dvd_add ht ht'
  rw [← tsym_add, he, tsym_one] at hdX
  have hdx : IsCoprime D X := by
    obtain ⟨w, hw⟩ := hd
    exact (show IsCoprime (D*w) X by rw [← hw]; exact tprime_coprime_X hp).of_mul_left_left
  exact hdx.pow_right.isUnit_of_dvd hdX

/-- Every irreducible factor of a transformed prime of degree j has
degree at least j. Pair the factor with its reverse to see this. -/
theorem tprime_degree_le {Q P : R} (hp : Irreducible P) (hq : Irreducible Q)
    (hd : Q ∣ tprime P) : P.natDegree ≤ Q.natDegree := by
  have hq0 : Q.coeff 0 ≠ 0 := by
    intro h0
    exact (irreducible_X.coprime_iff_not_dvd.mp (tprime_coprime_X hp.ne_zero).symm)
      ((X_dvd_iff.mpr h0).trans hd)
  have hqr : Q.reverse.natDegree = Q.natDegree := by
    rw [reverse_natDegree, Nat.eq_zero_of_le_zero (natTrailingDegree_le_of_ne_zero hq0), Nat.sub_zero]
  have hdq : (Q * Q.reverse).natDegree = 2 * Q.natDegree := by
    rw [natDegree_mul hq.ne_zero (mt reverse_eq_zero.mp hq.ne_zero), hqr, two_mul]
  have hr : (Q * Q.reverse).reverse = Q * Q.reverse := by
    rw [reverse_mul_of_domain, show Q.reverse.reverse = Q by
        change reflect Q.reverse.natDegree Q.reverse = Q; rw [hqr, reverse, reflect_reflect], mul_comm]
  obtain ⟨B,hb⟩ := exists_tprime hr (by rw [hdq]; exact even_two_mul _)
  have hbd : B.natDegree = Q.natDegree := by rw [← hb, tprime_degree] at hdq; omega
  rw [← hbd]
  have hb0 : B ≠ 0 := by
    intro he
    rw [he, tprime, tsym_zero] at hb
    exact mul_ne_zero hq.ne_zero (mt reverse_eq_zero.mp hq.ne_zero) hb.symm
  apply natDegree_le_of_dvd _ hb0
  by_contra h
  have hc := tprime_coprime hp.ne_zero (hp.coprime_iff_not_dvd.mpr h)
  exact hq.not_isUnit (hc.isUnit_of_dvd' hd (by rw [hb]; exact dvd_mul_right _ _))

theorem tprime_dvd_tpair_iff {n : ℕ} {B P : R} (hP : Irreducible P)
    (hP2 : 2 ≤ P.natDegree) (hB : B.natDegree ≤ n/2) :
    tprime P ∣ tpair n B ↔ P ∣ B := by
  constructor
  · intro hd
    by_contra he
    have hx : ¬ P ∣ X := by
      intro h
      have := natDegree_le_of_dvd h X_ne_zero
      rw [natDegree_X] at this
      omega
    have hc := tprime_coprime hP.ne_zero (hP.coprime_iff_not_dvd.mpr hx)
    rw [tprime_X, sq] at hc
    have hc' := tprime_coprime hP.ne_zero (hP.coprime_iff_not_dvd.mpr he)
    have hcp : IsCoprime (tprime P) (tpair n B) := by
      rw [tpair, tsym_pad (le_refl _) hB]
      exact hc.of_mul_right_left.pow_right.mul_right
        (hc'.mul_right (tprime_coprime_X hP.ne_zero).pow_right)
    have := natDegree_eq_zero_of_isUnit (hcp.isUnit_of_dvd hd)
    rw [tprime_degree] at this
    omega
  · intro hd
    exact dvd_mul_of_dvd_right (tprime_dvd_tsym hB hd) _

theorem tprime_dvd_revSum {n : ℕ} {G P : R} (hP : Irreducible P)
    (hd : G.natDegree ≤ n) (hp : tprime P ∣ G) : tprime P ∣ revSum n G := by
  apply dvd_add hp
  by_cases hG : G = 0
  · simp [hG]
  obtain ⟨V,rfl⟩ := hp
  rw [natDegree_mul (tprime_ne_zero hP.ne_zero) (right_ne_zero_of_mul hG)] at hd
  have hdv : V.natDegree ≤ n - (tprime P).natDegree := by omega
  have he : n = (tprime P).natDegree + (n-(tprime P).natDegree) := by omega
  rw [he, reflect_mul _ _ le_rfl hdv, ← reverse, tprime_reverse]
  exact dvd_mul_right _ _

private lemma monic_of_ne {P : R} (hP : P ≠ 0) : P.Monic := by
  have hf : ∀ x : F, x ≠ 0 → x = 1 := by decide
  exact Monic.def.mpr (hf _ (leadingCoeff_ne_zero.mpr hP))

theorem degree_budget {D : R} (hD : D ≠ 0) (S : Finset R)
    (hs : ∀ P ∈ S, Irreducible P ∧ tprime P ∣ D) :
    2 * (∑ P ∈ S, P.natDegree) ≤ D.natDegree := by
  have hd : (∏ P ∈ S, tprime P) ∣ D := by
    refine prod_dvd_of_coprime ?_ (fun i hi => (hs i hi).2)
    intro P hp Q hq hne
    have hP := (hs P hp).1
    have hQ := (hs Q hq).1
    apply tprime_coprime hP.ne_zero
    rw [hP.coprime_iff_not_dvd]
    intro hd
    exact hne (eq_of_monic_of_associated (monic_of_ne hP.ne_zero) (monic_of_ne hQ.ne_zero)
      (associated_of_dvd_dvd hd (hP.dvd_symm hQ hd)))
  have h := natDegree_le_of_dvd hd hD
  rw [natDegree_prod S tprime (fun P hp => tprime_ne_zero (hs P hp).1.ne_zero)] at h
  simpa only [tprime_degree, Finset.mul_sum] using h

end PosSplit

end

/-! Byte-wise evaluation of trace substitutions. The Frobenius identity
(X²+1)^8 = X^16+1 makes adjoining a byte a shift and two XORs. -/

namespace PosSplit.BitPoly
open Polynomial

private def byteT (b : ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) b 0 (fun i => makeT 14 (i+1))

private def wordT (b : ℕ) : ℕ :=
  let h := byteT (b >>> 16)
  let z := (byteT ((b >>> 8) &&& 255) <<< 8) ^^^ ((h <<< 16) ^^^ h)
  (byteT (b &&& 255) <<< 16) ^^^ ((z <<< 16) ^^^ z)

/-- Use three bytes for short arguments and Horner for all other arguments. -/
def makeTFast (n b : ℕ) : ℕ :=
  if 46 ≤ n ∧ b < 16777216 then
    let z := wordT b <<< (n/2-23)
    if n % 2 = 0 then z else (z <<< 1) ^^^ z
  else makeT n b

private lemma byteT_eq {b : ℕ} (hb : b < 256) : decode (byteT b) = tsym 7 (decode b) := by
  cases b with
  | zero => simp [byteT]
  | succ b =>
    change decode (makeT 14 (b+1)) = _
    rw [makeT_eq hb, tpair]
    norm_num

private lemma mask8_lt (b : ℕ) : (b &&& 255) < 256 := by
  rw [show 255 = 2^8-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

private lemma shr8_lt {m b : ℕ} (hb : b < 2^(8+m+1)) : b >>> 8 < 2^(m+1) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide), ← pow_add]
  rwa [show m+1+8 = 8+m+1 by omega]

private lemma word_degree_le {b m : ℕ} (hb : b < 2^(m+1)) :
    (decode b).natDegree ≤ m := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  simp [Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) hk))]

private lemma word_split (b : ℕ) :
    decode b = decode (b &&& 255) + X^8 * decode (b >>> 8) := by
  ext i
  rw [show 255 = 2^8-1 by decide, Nat.and_two_pow_sub_one_eq_mod, coeff_add,
    coeff_X_pow_mul', coeff_decode, coeff_decode, Nat.testBit_mod_two_pow]
  rcases lt_or_ge i 8 with hi | hi
  · simp [hi]
  · simp [hi, Nat.not_lt.mpr hi, Nat.testBit_shiftRight, Nat.add_sub_of_le hi]

private lemma tsym_X8 : tsym 8 (X^8) = (X:R)^16 + 1 := by
  have ht := tsym_C_mul_X_pow (m:=8) (i:=8) le_rfl 1
  simp only [C_1, one_mul, Nat.sub_self, pow_zero, mul_one] at ht
  rw [ht, show 8 = 2^3 by decide, add_pow_char_pow (X^2:R) 1 2 3, one_pow, ← pow_mul]
  rfl

private lemma byte_split {m b : ℕ} (hb : b < 2^(8+m+1)) :
    tsym (8+m) (decode b) = X^(m+1) * decode (byteT (b &&& 255)) +
      ((X:R)^16+(1:R)) * tsym m (decode (b >>> 8)) := by
  have hlow : (decode (b &&& 255)).natDegree ≤ 7 := word_degree_le (mask8_lt b)
  have hhi := word_degree_le (shr8_lt hb)
  conv_lhs => arg 2; rw [word_split b]
  rw [tsym_add, tsym_mul (natDegree_X_pow 8).le hhi,
    tsym_pad hlow (by omega : 7 ≤ 8+m), show 8+m-7 = m+1 by omega, tsym_X8,
    byteT_eq (mask8_lt b), mul_comm (tsym _ _)]

private lemma wordT_eq {b : ℕ} (hb : b < 16777216) :
    decode (wordT b) = tsym 23 (decode b) := by
  have hh := shr8_lt (m:=15) hb
  have ht := shr8_lt (m:=7) hh
  have hl : b >>> 16 < 256 := by rw [show 16 = 8+8 by decide, Nat.shiftRight_add]; exact ht
  have h1 := byte_split (m:=15) hb
  have h2 := byte_split (m:=7) hh
  rw [← Nat.shiftRight_add] at h2
  unfold wordT
  dsimp only
  simp only [decode_xor, decode_shiftLeft]
  rw [h1, h2, byteT_eq hl, add_mul, one_mul, add_mul, one_mul]

theorem makeTFast_eq {n b : ℕ} (hb : b < 2^(n/2+1)) :
    decode (makeTFast n b) = tpair n (decode b) := by
  unfold makeTFast
  split_ifs with h he
  · have ht := word_degree_le (m:=23) h.2
    rw [decode_shiftLeft, wordT_eq h.2, tpair, he, pow_zero, one_mul,
      tsym_pad ht (by omega : 23 ≤ n/2), mul_comm]
  · have ht := word_degree_le (m:=23) h.2
    rw [decode_xor, decode_shiftLeft, decode_shiftLeft, wordT_eq h.2, tpair,
      show n % 2 = 1 by omega, pow_one, pow_one, add_mul, one_mul,
      tsym_pad ht (by omega : 23 ≤ n/2), mul_comm (tsym _ _)]
  · exact makeT_eq hb

end PosSplit.BitPoly

/-! Two class bits for excluding reciprocal divisors of degree two. -/

noncomputable section
namespace PosSplit
open Polynomial Finset

def dBit (G : R) : F := G.derivative.eval 1

def pBit (n : ℕ) (G : R) : Bool := decide (revSum n G % phi3 = 0)

@[simp] theorem pBit_eq_true {n : ℕ} {G : R} :
    pBit n G = true ↔ phi3 ∣ revSum n G := by
  rw [pBit, decide_eq_true_eq, EuclideanDomain.mod_eq_zero]

theorem revSum_sub (n : ℕ) (A B : R) :
    revSum n (A-B) = revSum n A - revSum n B := by
  simp only [revSum, reflect_sub]
  abel

theorem not_dvd_lin {f G : R} {n : ℕ} (hf : f.natDegree ≤ n) (hg : G.natDegree ≤ n)
    (hd : dBit f ≠ dBit G) (hp : pBit n f ≠ pBit n G) :
    ¬ (X+1)^2 ∣ f-G ∧ ¬ phi3 ∣ f-G ∧ revSum n (f-G) ≠ 0 := by
  have hlin : ¬ (X+1)^2 ∣ f-G := by
    rintro ⟨Q,hQ⟩
    apply hd
    apply sub_eq_zero.mp
    rw [dBit, dBit, ← eval_sub, ← map_sub, hQ, pow_two, derivative_mul, derivative_mul]
    simp [eval_mul, CharTwo.add_self_eq_zero]
  have hx : ¬ phi3 ∣ revSum n (f-G) := by
    rw [revSum_sub]
    intro h
    apply hp
    have he : phi3 ∣ revSum n f ↔ phi3 ∣ revSum n G := by
      constructor
      · intro hf'
        simpa only [sub_sub_cancel] using dvd_sub hf' h
      · intro hg'
        simpa only [sub_add_cancel] using dvd_add h hg'
    apply Bool.eq_iff_iff.mpr
    rw [pBit_eq_true, pBit_eq_true]
    exact he
  refine ⟨hlin, ?_, fun h => hx (by rw [h]; exact dvd_zero _)⟩
  intro h
  have hP : Irreducible ((X : R)+1) := by
    simpa only [C_1, CharTwo.sub_eq_add] using irreducible_X_sub_C (1 : F)
  have he : (f-G).natDegree ≤ n := (natDegree_sub_le f G).trans (max_le hf hg)
  rw [← tprime_X_add_one] at hx h
  exact hx (tprime_dvd_revSum hP he h)

/-- Nontriviality of the reflected sum detects asymmetry before reduction,
including when reduction removes the leading coefficient. -/
theorem liftH_ne_rev {f : Polynomial ℤ} {G : R} {n : ℕ} (hn : 2 ≤ n) (hf : Good f n)
    (hg : G ∈ primes n) (h : revSum n (red f-G) ≠ 0) :
    (liftH f n G).reverse ≠ liftH f n G := by
  intro hr
  rw [reverse, natDegree_liftH] at hr
  apply h
  rw [← red_liftH hn hf hg, revSum, red, reflect_map, hr, CharTwo.add_self_eq_zero]

end PosSplit

end

/-! The three classification bits, checked using fixed-width binary words.
Reflection swaps adjacent blocks in eight stages. Each of the final tests uses
a folded polynomial, obtained by replacing X^k by 1 at successively smaller k. -/

namespace PosSplit.BitPoly
open Polynomial Finset

private def swapMask (k : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.add (Nat.shiftLeft 1 k) 1)

private def swapStep (k w : ℕ) : ℕ :=
  Nat.xor (Nat.shiftLeft (Nat.land w (swapMask k)) k)
    (Nat.land (Nat.shiftRight w k) (swapMask k))

/-- Reverse the bottom n+1 bits within a 256-bit word. -/
def revWord (n a : ℕ) : ℕ :=
  Nat.shiftRight (swapStep 128 (swapStep 64 (swapStep 32 (swapStep 16
    (swapStep 8 (swapStep 4 (swapStep 2 (swapStep 1 a)))))))) (Nat.sub 255 n)

private def foldStep (k w : ℕ) : ℕ :=
  Nat.xor (Nat.land w (Nat.sub (Nat.shiftLeft 1 k) 1)) (Nat.shiftRight w k)

private def foldCore (p : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
    (fun t f w => f (foldStep (Nat.shiftLeft p t) w))

/-- Reduce a word of length at most 256 modulo X^p-1. -/
def foldWord (p w : ℕ) : ℕ := foldCore p 8 w

private def tagSlice (n d s : ℕ) : ℕ :=
  Nat.land s (Nat.land d (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 ((n-1)/2)) 1) 1))

/-- Check the tag, the value of the derivative at one and the divisibility bit. -/
def pCheck (n a d tagBit derBit : ℕ) (p : Bool) : Bool :=
  n ≤ 255 && a < 2^(n+1) &&
    let s := Nat.xor a (revWord n a)
    let z := foldWord 3 s
    (foldWord 1 (tagSlice n d s) == tagBit) &&
    (Nat.shiftRight (foldWord 2 a) 1 == derBit) &&
    ((z == 0 || z == 7) == p)

private def MaskOK (k : ℕ) : Prop :=
  swapMask k = ((swapMask k <<< (2*k)) ||| (2^k - 1)) % 2^256

private theorem profile_mask_bit {k : ℕ} (h : MaskOK k) (i r : ℕ) (hr : r < 2*k)
    (hi : i*(2*k)+r < 256) :
    (swapMask k).testBit (i*(2*k)+r) = decide (r < k) := by
  change swapMask k = _ at h
  induction i with
  | zero =>
    simp only [zero_mul, zero_add] at *
    rw [h, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one, decide_eq_true hi, decide_eq_false hr.not_ge]
    simp
  | succ i ih =>
    rw [Nat.succ_mul, add_right_comm] at hi ⊢
    rw [h, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one, decide_eq_true hi, decide_eq_true (by omega :
        i * (2 * k) + r + 2 * k ≥ 2 * k), decide_eq_false (by omega :
        ¬ i * (2 * k) + r + 2 * k < k), Nat.add_sub_cancel, ih (by omega)]
    simp

private def ReversedBlocks (a k w : ℕ) : Prop :=
  ∀ i r, r < k → i*k+k ≤ 256 → w.testBit (i*k+r) = a.testBit (i*k+(k-1-r))

private theorem swapStep_ok {a k w : ℕ} (hm : MaskOK k) (h : ReversedBlocks a k w) :
    ReversedBlocks a (2*k) (swapStep k w) := by
  intro i r hr hi
  change (((w &&& swapMask k) <<< k) ^^^ ((w >>> k) &&& swapMask k)).testBit _ = _
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and,
    Nat.testBit_shiftRight, profile_mask_bit hm i r hr (by omega)]
  have he : i*(2*k) = (2*i)*k := by ring
  by_cases hl : r < k
  · rw [decide_eq_true hl]
    have hoff : (swapMask k).testBit (i*(2*k)+r-k) = false ∨ i*(2*k)+r < k := by
      cases i with
      | zero => right; simpa using hl
      | succ i =>
        left
        rw [Nat.succ_mul, show i * (2*k) + 2*k + r - k = i*(2*k)+(k+r) by omega,
          profile_mask_bit hm _ _ (by omega) (by rw [Nat.succ_mul] at hi; omega),
          decide_eq_false (by omega)]
    have hbit := h (2*i+1) r hl (by rw [Nat.add_mul, one_mul]; omega)
    rw [Nat.add_mul, one_mul] at hbit
    rw [show k+(i*(2*k)+r) = 2*i*k+k+r by omega, hbit,
      show i*(2*k) + (2*k-1-r) = 2*i*k+k+(k-1-r) by omega]
    rcases hoff with hoff|hoff
    · simp [hoff]
    · simp [hoff.not_ge]
  · rw [decide_eq_false hl]
    have hbit := h (2*i) (r-k) (by omega) (by omega)
    rw [decide_eq_true (show i*(2*k)+r ≥ k by omega),
      show i*(2*k)+r-k = i*(2*k)+(r-k) by omega, profile_mask_bit hm _ _ (by omega) (by omega),
      decide_eq_true (show r-k < k by omega), he, hbit,
      show k - 1 - (r-k) = 2*k-1-r by omega]
    simp

private theorem mask1 : MaskOK 1 := by unfold MaskOK; decide +kernel
private theorem mask2 : MaskOK 2 := by unfold MaskOK; decide +kernel
private theorem mask4 : MaskOK 4 := by unfold MaskOK; decide +kernel
private theorem mask8 : MaskOK 8 := by unfold MaskOK; decide +kernel
private theorem mask16 : MaskOK 16 := by unfold MaskOK; decide +kernel
private theorem mask32 : MaskOK 32 := by unfold MaskOK; decide +kernel
private theorem mask64 : MaskOK 64 := by unfold MaskOK; decide +kernel
private theorem mask128 : MaskOK 128 := by unfold MaskOK; decide +kernel

private theorem swapStep_last (w : ℕ) : swapStep 128 w < 2^256 := by
  have hm : swapMask 128 < 2^128 := by decide +kernel
  exact Nat.xor_lt_two_pow (Nat.shiftLeft_lt (Nat.and_lt_two_pow w hm))
    (Nat.and_lt_two_pow _ (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by decide))))

theorem revWord_eq {n a : ℕ} (hn : n ≤ 255) (ha : a < 2^(n+1)) :
    decode (revWord n a) = reflect n (decode a) := by
  have hb : ReversedBlocks a 1 a := by
    intro j i hi _
    rw [show i = 0 by omega]
  let w := swapStep 128 (swapStep 64 (swapStep 32 (swapStep 16
    (swapStep 8 (swapStep 4 (swapStep 2 (swapStep 1 a)))))))
  have hw : ReversedBlocks a 256 w :=
    swapStep_ok mask128 (swapStep_ok mask64 (swapStep_ok mask32 (swapStep_ok mask16
      (swapStep_ok mask8 (swapStep_ok mask4 (swapStep_ok mask2 (swapStep_ok mask1 hb)))))))
  ext j
  change (decode (w >>> (255-n))).coeff j = _
  rw [coeff_reflect, coeff_decode, coeff_decode, Nat.testBit_shiftRight]
  by_cases hj : j ≤ n
  · have ht := hw 0 (255-n+j) (by omega) (by decide)
    rw [zero_mul, zero_add, zero_add, show 256 - 1 - (255 - n + j) = n-j by omega] at ht
    rw [revAt_le hj, ht]
  · have hw0 : w < 2^256 := swapStep_last _
    rw [revAt_eq_self_of_lt (by omega),
      Nat.testBit_eq_false_of_lt (hw0.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_eq_false_of_lt (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem split_word (w k : ℕ) :
    decode w = decode (w &&& (2^k - 1)) + X^k * decode (w >>> k) := by
  ext i
  rw [coeff_add, coeff_X_pow_mul', coeff_decode, coeff_decode, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one]
  by_cases hi : i < k
  · simp [hi, hi.not_ge]
  · simp [hi, le_of_not_gt hi, Nat.testBit_shiftRight, Nat.add_sub_of_le (le_of_not_gt hi)]

private theorem fold_step_spec (p t w : ℕ) (hw : w < 2^(p * 2^(t+1))) :
    foldStep (p <<< t) w < 2^(p*2^t) ∧
    (X:R)^p-1 ∣ decode w - decode (foldStep (p <<< t) w) := by
  let k := p*2^t
  have hstep : foldStep (p <<< t) w = (w &&& (2^k - 1)) ^^^ (w >>> k) := by
    rw [Nat.shiftLeft_eq]
    change (w &&& ((1 <<< k) - 1)) ^^^ (w >>> k) = _
    rw [Nat.shiftLeft_eq, one_mul]
  rw [hstep]
  constructor
  · apply Nat.xor_lt_two_pow
    · exact Nat.and_lt_two_pow _ (Nat.sub_lt (by positivity) (by decide))
    · rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      rw [pow_succ, ← mul_assoc, Nat.mul_two] at hw
      exact hw
  · have hdk : (X:R)^p-1 ∣ X^k-1 := by
      have h := sub_dvd_pow_sub_pow ((X:R)^p) 1 (2^t)
      rw [one_pow, ← pow_mul] at h
      exact h
    rw [decode_xor]
    conv_rhs => lhs; rw [split_word w k]
    rw [add_sub_add_left_eq_sub, ← sub_one_mul]
    exact dvd_mul_of_dvd_left hdk _

private theorem fold_core_spec (p t w : ℕ) (hw : w < 2^(p*2^t)) :
    foldCore p t w < 2^p ∧ (X:R)^p-1 ∣ decode w - decode (foldCore p t w) := by
  induction t generalizing w with
  | zero =>
    change w < 2^p ∧ (X:R)^p-1 ∣ decode w - decode w
    simpa using hw
  | succ t ih =>
    obtain ⟨hl, hd⟩ := fold_step_spec p t w hw
    obtain ⟨hl', hd'⟩ := ih _ hl
    refine ⟨hl', ?_⟩
    change (X:R)^p-1 ∣ decode w - decode (foldCore p t (foldStep (p <<< t) w))
    simpa only [sub_add_sub_cancel] using dvd_add hd hd'

theorem foldWord_spec (p : ℕ) (hp : 0 < p) {w : ℕ} (hw : w < 2^256) :
    foldWord p w < 2^p ∧ (X:R)^p-1 ∣ decode w - decode (foldWord p w) :=
  fold_core_spec p 8 w (hw.trans_le (Nat.pow_le_pow_right (by decide) (by norm_num; omega)))

private theorem deg_decode {w n : ℕ} (hw : w < 2^(n+1)) : (decode w).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have hb := Nat.testBit_lt_two_pow (hw.trans_le (Nat.pow_le_pow_right (by decide) hk))
  simp [hb]

private theorem decode_two : decode 2 = X := by
  simpa only [pow_one] using decode_two_pow 1

private theorem decode_three : decode 3 = X+1 := by
  rw [show 3 = (2:ℕ) ^^^ 1 by decide, decode_xor, decode_two, decode_one]

private theorem decode_seven : decode 7 = phi3 := by
  rw [show 7 = (2:ℕ)^2 ^^^ 2 ^^^ 1 by decide, decode_xor, decode_xor, decode_two_pow,
    decode_two, decode_one, phi3]

private theorem dBit_zero {A : R} (h : (X+1)^2 ∣ A) : dBit A = 0 := by
  obtain ⟨Q,rfl⟩ := h
  rw [dBit, pow_two, derivative_mul, derivative_mul]
  simp [eval_mul, CharTwo.add_self_eq_zero]

theorem dBit_tpair (n : ℕ) (C : R) (h0 : C.coeff 0 = 0)
    (hd : C.natDegree ≤ n/2) : dBit (tpair n C) = 0 := by
  apply dBit_zero
  rw [← tprime_X, tpair]
  exact dvd_mul_of_dvd_right (tprime_dvd_tsym hd (X_dvd_iff.mpr h0)) _

theorem profile_add {n : ℕ} {A B Δ : R} (hB : reflect n B = B)
    (_hc : Even n → B.coeff (n/2) = 0) (_hd : B.natDegree ≤ n)
    (he : B.derivative.eval 1 = 0) :
    tag n Δ (A+B) = tag n Δ A ∧ dBit (A+B) = dBit A ∧ pBit n (A+B) = pBit n A := by
  have hh : revSum n (A+B) = revSum n A := by
    rw [revSum, reflect_add, hB, revSum, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  simp only [tag, hh, dBit, map_add, eval_add, he, add_zero, pBit, and_self]

private theorem fold_dBit {a : ℕ} (ha : a < 2^256) :
    dBit (decode a) = ((foldWord 2 a >>> 1 : ℕ) : F) := by
  obtain ⟨hl, hd⟩ := foldWord_spec 2 (by decide) ha
  have hphi : ((X:R)+1)^2 = X^2-1 := by
    rw [pow_two, add_mul, mul_add, one_mul, mul_one, ← add_assoc, add_assoc (X*X : R),
      CharTwo.add_self_eq_zero, add_zero, ← pow_two, CharTwo.sub_eq_add]
  rw [← hphi] at hd
  have he := dBit_zero hd
  rw [dBit, map_sub, eval_sub, sub_eq_zero] at he
  rw [dBit, he]
  generalize foldWord 2 a = z at hl ⊢
  norm_num at hl
  interval_cases z <;>
    simp [decode_two, decode_three, Nat.shiftRight_eq_div_pow]

private theorem fold_phi3 {a : ℕ} (ha : a < 2^256) :
    phi3 ∣ decode a ↔ foldWord 3 a = 0 ∨ foldWord 3 a = 7 := by
  obtain ⟨hl,hd⟩ := foldWord_spec 3 (by decide) ha
  have hphi : phi3 ∣ (X:R)^3 - 1 := ⟨X-1, by rw [phi3]; ring⟩
  have h := hphi.trans hd
  constructor
  · intro hf
    have hz : phi3 ∣ decode (foldWord 3 a) := by
      simpa only [sub_sub_cancel] using dvd_sub hf h
    by_cases hg : decode (foldWord 3 a) = 0
    · exact Or.inl (decode_injective (hg.trans decode_zero.symm))
    obtain ⟨Q, he⟩ := hz
    have hQ : Q ≠ 0 := by intro hq; rw [he, hq, mul_zero] at hg; contradiction
    have hx : (decode (foldWord 3 a)).natDegree ≤ 2 := deg_decode hl
    rw [he, natDegree_mul phi3_ne_zero hQ, natDegree_phi3] at hx
    have hy : Q = 1 := by
      have heq := eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by omega)
      rcases binary_cases (Q.coeff 0) with h0|h1
      · rw [h0, C_0] at heq
        contradiction
      · rwa [h1, C_1] at heq
    right
    apply decode_injective
    rw [he, hy, mul_one, decode_seven]
  · intro hf
    have hz : phi3 ∣ decode (foldWord 3 a) := by
      rcases hf with h0|h7
      · rw [h0, decode_zero]; exact dvd_zero _
      · rw [h7, decode_seven]
    simpa only [sub_add_cancel] using dvd_add h hz

private theorem fold_eval {a : ℕ} (ha : a < 2^256) :
    (decode a).eval 1 = (foldWord 1 a : F) := by
  obtain ⟨hl,hd⟩ := foldWord_spec 1 (by decide) ha
  obtain ⟨Q,hQ⟩ := hd
  have he := congrArg (eval (1 : F)) hQ
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, one_pow, sub_self, zero_mul,
    sub_eq_zero] at he
  rw [he]
  have hb : foldWord 1 a = 0 ∨ foldWord 1 a = 1 := by omega
  rcases hb with h|h <;> simp [h]

private theorem tagSlice_eval (n d s : ℕ) :
    (decode (tagSlice n d s)).eval 1 =
      ∑ i ∈ Icc 1 ((n-1)/2), (decode d).coeff i * (decode s).coeff i := by
  have he : decode (tagSlice n d s) =
      ∑ i ∈ Icc 1 ((n-1)/2), monomial i ((decode d).coeff i * (decode s).coeff i) := by
    ext i
    have ht : tagSlice n d s = s &&& (d &&& ((2^((n-1)/2) - 1) <<< 1)) := by
      change s &&& (d &&& (((1 <<< ((n-1)/2)) - 1) <<< 1)) = _
      rw [Nat.shiftLeft_eq 1, one_mul]
    rw [ht, coeff_decode, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one]
    simp only [finsetSum_coeff, coeff_monomial, Finsupp.single_apply, coeff_decode]
    by_cases hi : 1 ≤ i ∧ i ≤ (n-1)/2
    · have hlt : i-1 < (n-1)/2 := by omega
      cases hS : s.testBit i <;> cases hD : d.testBit i <;> simp [hi, hlt, hS, hD]
    · have hbit : ¬ (i ≥ 1 ∧ i-1 < (n-1)/2) := by omega
      simp [hi, hbit]
  rw [he, eval_finsetSum]
  simp only [eval_monomial, one_pow, mul_one]

theorem pCheck_sound {n a d t e : ℕ} {p : Bool} (h : pCheck n a d t e p = true) :
    (decode a).natDegree ≤ n ∧ tag n (decode d) (decode a) = (t : F) ∧
    dBit (decode a) = (e : F) ∧ pBit n (decode a) = p := by
  have hp : (n ≤ 255 ∧ a < 2^(n+1)) ∧
       ((foldWord 1 (tagSlice n d (a ^^^ revWord n a)) = t ∧
         foldWord 2 a >>> 1 = e) ∧
        ((foldWord 3 (a ^^^ revWord n a) == 0 || foldWord 3 (a ^^^ revWord n a) == 7) = p)) := by
    simp only [pCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact h
  obtain ⟨⟨hn,ha⟩,⟨ht,he⟩,hp⟩ := hp
  have hwa : a < 2^256 := ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hwr : revWord n a < 2^256 :=
    lt_of_le_of_lt (Nat.shiftRight_le _ _) (swapStep_last _)
  have hws := Nat.xor_lt_two_pow hwa hwr
  have hrev : decode (a ^^^ revWord n a) = revSum n (decode a) := by
    rw [decode_xor, revWord_eq hn ha, revSum]
  refine ⟨deg_decode ha, ?_, ?_, ?_⟩
  · have hw : tagSlice n d (a ^^^ revWord n a) < 2^256 :=
      lt_of_le_of_lt Nat.and_le_left hws
    have hx := fold_eval hw
    rw [tagSlice_eval, hrev, ht] at hx
    exact hx
  · rw [fold_dBit hwa, he]
  · apply Bool.eq_iff_iff.mpr
    rw [pBit_eq_true, ← hrev, fold_phi3 hws]
    rw [← hp, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]

end PosSplit.BitPoly

/-! The difference of the two reflection sums is the image of a trace
polynomial having only linear factors and possibly a quadratic factor. -/

namespace PosSplit.BitPoly
open Polynomial

private def linearPow (k : ℕ) : ℕ :=
  Nat.rec 1 (fun _ z => Nat.xor (Nat.shiftLeft z 1) z) k

private def triple (z : ℕ) : ℕ :=
  Nat.xor (Nat.xor (Nat.shiftLeft z 2) (Nat.shiftLeft z 1)) z

private def smallFactors (v : ℕ) (same : Bool) : Bool :=
  let z := trim v
  (z == linearPow z.log2) ||
    (!same && z == triple (linearPow (z.log2 - 2)))

/-- Check separation of two polynomial families. In the same class the
witness may have only linear factors. In different classes it may also
have a single quadratic factor. -/
def sepPair (n a b v : ℕ) (same : Bool) : Bool :=
  let w := a ^^^ b
  n ≤ 255 && w < 2^(n+1) && 0 < v && v < 2^(n/2+1) &&
    smallFactors v same &&
    ((w ^^^ revWord n w) == makeTFast n v)

private theorem linearPow_eq (k : ℕ) : decode (linearPow k) = (X+1)^k := by
  induction k with
  | zero => exact decode_one.trans (pow_zero _).symm
  | succ k ih =>
    change decode ((linearPow k <<< 1) ^^^ linearPow k) = _
    rw [decode_xor, decode_shiftLeft, ih, pow_one, pow_succ' (X+1), add_mul, one_mul]

private theorem triple_eq (z : ℕ) : decode (triple z) = phi3 * decode z := by
  change decode (((z <<< 2) ^^^ (z <<< 1)) ^^^ z) = _
  rw [decode_xor, decode_xor, decode_shiftLeft, decode_shiftLeft,
    pow_one, phi3, add_mul, add_mul, one_mul]

private theorem smallFactors_sound {v : ℕ} {same : Bool} (hv : 0 < v)
    (hs : smallFactors v same = true) {P : R} (hp : Irreducible P)
    (hd : 2 ≤ P.natDegree) (hc : same = true ∨ 3 ≤ P.natDegree) : ¬ P ∣ decode v := by
  have hx : IsCoprime P X := hp.coprime_iff_not_dvd.mpr fun h => by
    have := natDegree_le_of_dvd h X_ne_zero
    rw [natDegree_X] at this
    omega
  have hx1 : IsCoprime P (X+1) := hp.coprime_iff_not_dvd.mpr fun h => by
    have := natDegree_le_of_dvd h Xp1_ne_zero
    rw [natDegree_Xp1] at this
    omega
  obtain ⟨_,k,hk⟩ := trim_spec hv.ne'
  rw [← hp.coprime_iff_not_dvd, hk]
  apply hx.pow_right.mul_right
  simp only [smallFactors, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at hs
  rcases hs with h | ⟨hne,h⟩
  · conv_rhs => arg 1; rw [h]
    rw [linearPow_eq]
    exact hx1.pow_right
  · have h3 : 3 ≤ P.natDegree := hc.resolve_left (by simp [hne])
    have hphi : IsCoprime P phi3 := hp.coprime_iff_not_dvd.mpr fun hdiv => by
      have := natDegree_le_of_dvd hdiv phi3_ne_zero
      rw [natDegree_phi3] at this
      omega
    conv_rhs => arg 1; rw [h]
    rw [triple_eq, linearPow_eq]
    exact hphi.mul_right hx1.pow_right

theorem sepPair_sound {n a b v : ℕ} {same : Bool} (h : sepPair n a b v same = true)
    {P : R} (hp : Irreducible P) (hd : 2 ≤ P.natDegree)
    (hc : same = true ∨ 3 ≤ P.natDegree) :
    ¬ tprime P ∣ revSum n (decode a) + revSum n (decode b) := by
  simp only [sepPair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn,hw⟩,hv⟩,hv'⟩,hs⟩,he⟩ := h
  have he' := congrArg decode he
  rw [decode_xor, revWord_eq hn hw, decode_xor, reflect_add, makeTFast_eq hv'] at he'
  have hsum : revSum n (decode a) + revSum n (decode b) = tpair n (decode v) := by
    rw [revSum, revSum, ← he']
    ac_rfl
  have hdeg : (decode v).natDegree ≤ n/2 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    simp [Nat.testBit_lt_two_pow (hv'.trans_le (Nat.pow_le_pow_right (by decide) hk))]
  rw [hsum, tprime_dvd_tpair_iff hp hd hdeg]
  exact smallFactors_sound hv hs hp hd hc

end PosSplit.BitPoly
