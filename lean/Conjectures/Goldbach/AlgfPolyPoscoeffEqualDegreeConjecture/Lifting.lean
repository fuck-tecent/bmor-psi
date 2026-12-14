import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Foundations

/-! Coefficient restrictions used in the rigidity argument. -/

namespace PosSplit
open Polynomial

def Binary (h : Polynomial ℤ) (n : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i < n → h.coeff i = 1 ∨ h.coeff i = 2

def Edges (a b : ℤ) : Prop :=
  (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨
    (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 4)

end PosSplit

/-! Reversing one factor preserves the coefficient sum and the sum of
squared coefficients. The nonnegative integer quantity (x-1)(x-2)
then controls both the endpoints and the interior coefficients. -/

namespace PosSplit
open Polynomial Finset

private def penalty (x : ℤ) : ℤ := (x - 1) * (x - 2)

private lemma penalty_nonneg (x : ℤ) : 0 ≤ penalty x := by
  unfold penalty
  rcases le_or_gt x 1 with hx | hx
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

private lemma penalty_zero (x : ℤ) : penalty x = 0 ↔ x = 1 ∨ x = 2 := by
  simp [penalty, sub_eq_zero]

private lemma penalty_range {x : ℤ} (hx : penalty x ≤ 6) : -1 ≤ x ∧ x ≤ 4 := by
  unfold penalty at hx
  constructor <;> nlinarith

private lemma ends_of_penalty {a b x y : ℤ} (hc : Edges a b)
    (hp : a * b = x * y) (hle : penalty x + penalty y ≤ penalty a + penalty b) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have h6 : penalty a + penalty b ≤ 6 := by
    rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  obtain ⟨hx, hx'⟩ := penalty_range
    ((le_add_of_nonneg_right (penalty_nonneg y)).trans (hle.trans h6))
  obtain ⟨hy, hy'⟩ := penalty_range
    ((le_add_of_nonneg_left (penalty_nonneg x)).trans (hle.trans h6))
  have he : a = 2 → b = 2 → (x = 1 ∨ x = 2) ∧ (y = 1 ∨ y = 2) := by
    intro ha hb
    rw [ha, hb, (penalty_zero 2).mpr (.inr rfl)] at hle
    rw [← penalty_zero, ← penalty_zero]
    constructor <;> linarith [penalty_nonneg x, penalty_nonneg y]
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    interval_cases x <;> norm_num at hp <;> omega

private lemma coeff_middle {h : Polynomial ℤ} {n : ℕ} (hd : h.natDegree = n) :
    (h * h.reverse).coeff n = ∑ k ∈ range (n+1), h.coeff k ^ 2 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk => ?_
  change h.coeff k * h.reverse.coeff (n-k) = _
  rw [coeff_reverse, hd, revAt_le (Nat.sub_le n k),
    Nat.sub_sub_self (mem_range_succ_iff.mp hk), sq]

private lemma penalty_sum {h : Polynomial ℤ} {n : ℕ} (hd : h.natDegree = n) :
    ∑ i ∈ range (n+1), penalty (h.coeff i) =
      (h * h.reverse).coeff n - 3 * h.eval 1 + ∑ _i ∈ range (n+1), (2:ℤ) := by
  rw [coeff_middle hd, eval_eq_sum_range, hd]
  simp only [one_pow, mul_one, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold penalty; ring

private lemma edge_mul {h : Polynomial ℤ} {n : ℕ} (hd : h.natDegree = n) :
    (h * h.reverse).coeff 0 = h.coeff 0 * h.coeff n := by
  simp [coeff_mul, leadingCoeff, hd]

private lemma penalty_interior {n : ℕ} {h : Polynomial ℤ} :
    (∑ i ∈ range n, penalty (h.coeff (i+1))) = 0 ↔ Binary h (n+1) := by
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => penalty_nonneg _)]
  constructor
  · intro hh k hk hk'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact (penalty_zero _).mp (hh i (mem_range.mpr (by omega)))
  · intro hh i hi
    exact (penalty_zero _).mpr (hh (i+1) (by omega) (Nat.succ_lt_succ (mem_range.mp hi)))

private lemma binary_of_same_sums {h k : Polynomial ℤ} {n : ℕ}
    (hn : 0 < n) (hd : h.natDegree = n) (hd' : k.natDegree = n)
    (hc : Edges (h.coeff 0) (h.coeff n)) (hi : Binary h n)
    (hprod : h * h.reverse = k * k.reverse) (heval : k.eval 1 = h.eval 1) :
    Binary k n ∧ ((k.coeff 0 = h.coeff 0 ∧ k.coeff n = h.coeff n) ∨
                  (k.coeff 0 = h.coeff n ∧ k.coeff n = h.coeff 0)) := by
  have hmul : h.coeff 0 * h.coeff n = k.coeff 0 * k.coeff n := by
    rw [← edge_mul hd, hprod, edge_mul hd']
  have hsame : ∑ i ∈ range (n+1), penalty (h.coeff i) =
      ∑ i ∈ range (n+1), penalty (k.coeff i) := by
    rw [penalty_sum hd, penalty_sum hd', hprod, heval]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [sum_range_succ, sum_range_succ', sum_range_succ _ (m+1), sum_range_succ' _ m,
    penalty_interior.mpr hi] at hsame
  have hnon : 0 ≤ ∑ i ∈ range m, penalty (k.coeff (i+1)) :=
    sum_nonneg (fun _ _ => penalty_nonneg _)
  have he := ends_of_penalty hc hmul (by linarith)
  refine ⟨penalty_interior.mp ?_, he⟩
  rcases he with ⟨h0, hm⟩ | ⟨h0, hm⟩ <;> rw [h0,hm] at hsame <;> linarith

private lemma flip_identities {P Q : Polynomial ℤ}
    (hc : (P * Q).coeff 0 ≠ 0) :
    (P.reverse * Q).natDegree = (P * Q).natDegree ∧
    P * Q * (P * Q).reverse = (P.reverse * Q) * (P.reverse * Q).reverse ∧
    (P.reverse * Q).eval 1 = (P * Q).eval 1 := by
  have hP : P ≠ 0 := fun hp => hc (by simp [hp])
  have hQ : Q ≠ 0 := fun hq => hc (by simp [hq])
  have hp0 : P.coeff 0 ≠ 0 := fun h0 => hc (by simp [coeff_mul, h0])
  have htr := Nat.eq_zero_of_le_zero (natTrailingDegree_le_of_ne_zero hp0)
  have hmir : P.mirror = P.reverse := by rw [mirror, htr, pow_zero, mul_one]
  have hinv : P.reverse.reverse = P := by
    simpa only [hmir, mirror, htr, pow_zero, mul_one, natTrailingDegree_reverse] using
      mirror_mirror P
  refine ⟨?_, ?_, ?_⟩
  · rw [natDegree_mul (mt reverse_eq_zero.mp hP) hQ, natDegree_mul hP hQ,
      reverse_natDegree, htr, Nat.sub_zero]
  · rw [reverse_mul_of_domain, reverse_mul_of_domain, hinv]
    ring
  · rw [eval_mul, eval_mul, ← hmir, mirror_eval_one]

/-- After reversing one factor, only the order of the endpoint values
can change, and each interior coefficient is still in the two-letter set. -/
theorem binary_flip {P Q h : Polynomial ℤ} {n : ℕ}
    (hn : 0 < n) (hd : h.natDegree = n)
    (hc : Edges (h.coeff 0) (h.coeff n)) (hi : Binary h n) (hpq : h = P * Q) :
    (P.reverse * Q).natDegree = n ∧
    h * h.reverse = (P.reverse * Q) * (P.reverse * Q).reverse ∧
    Binary (P.reverse * Q) n ∧
    (((P.reverse * Q).coeff 0 = h.coeff 0 ∧ (P.reverse * Q).coeff n = h.coeff n) ∨
     ((P.reverse * Q).coeff 0 = h.coeff n ∧ (P.reverse * Q).coeff n = h.coeff 0)) := by
  subst h
  have h0 : (P * Q).coeff 0 ≠ 0 := by unfold Edges at hc; omega
  obtain ⟨hdeg, hmul, heval⟩ := flip_identities h0
  have hd' := hdeg.trans hd
  exact ⟨hd', hmul, binary_of_same_sums hn hd hd' hc hi hmul heval⟩

end PosSplit

/-! Rigidity under a single factor reversal.

After aligning the endpoints, the first nonzero coefficient of a difference
of two admissible polynomials is a unit. Multiplicativity of the trailing
coefficient then rules out any third polynomial with the same reciprocal
product. We also exclude nonunit content and record when the resulting
reciprocal factor has odd constant coefficient.
-/

namespace PosSplit
open Polynomial

private lemma rev_degree {p : Polynomial ℤ} {n : ℕ} (hd : p.natDegree = n)
    (hc : p.coeff 0 ≠ 0) : p.reverse.natDegree = n := by
  rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (.inr hc), Nat.sub_zero, hd]

private lemma rev_twice {p : Polynomial ℤ} (hc : p.coeff 0 ≠ 0) :
    p.reverse.reverse = p := by
  change reflect p.reverse.natDegree (reflect p.natDegree p) = p
  rw [rev_degree rfl hc, reflect_reflect]

private lemma rev_low {p : Polynomial ℤ} {n : ℕ} (hd : p.natDegree = n) :
    p.reverse.coeff 0 = p.coeff n := by
  rw [coeff_zero_reverse, leadingCoeff, hd]

private lemma rev_high {p : Polynomial ℤ} {n : ℕ} (hd : p.natDegree = n) :
    p.reverse.coeff n = p.coeff 0 := by
  rw [coeff_reverse, hd, revAt_le le_rfl, Nat.sub_self]

private lemma rev_binary {p : Polynomial ℤ} {n : ℕ}
    (hd : p.natDegree = n) (hb : Binary p n) : Binary p.reverse n := by
  intro i hi hin
  rw [coeff_reverse, hd, revAt_le hin.le]
  exact hb _ (by omega) (by omega)

private lemma binary_diff {x y : Polynomial ℤ} {n : ℕ}
    (dx : x.natDegree = n) (dy : y.natDegree = n)
    (bx : Binary x n) (by' : Binary y n)
    (e0 : x.coeff 0 = y.coeff 0) (en : x.coeff n = y.coeff n)
    (hne : x ≠ y) : (x - y).trailingCoeff.natAbs = 1 := by
  have hle := (natTrailingDegree_le_natDegree (x - y)).trans (natDegree_sub_le x y)
  have ht := trailingCoeff_ne_zero.mpr (sub_ne_zero.mpr hne)
  unfold trailingCoeff at ht ⊢
  rw [coeff_sub] at ht ⊢
  have hz : (x - y).natTrailingDegree ≠ 0 := by
    intro h
    rw [h, e0, sub_self] at ht
    exact ht rfl
  have hn : (x - y).natTrailingDegree ≠ n := by
    intro h
    rw [h, en, sub_self] at ht
    exact ht rfl
  have hi : (x - y).natTrailingDegree < n := by omega
  have h1 := bx _ (Nat.pos_of_ne_zero hz) hi
  have h2 := by' _ (Nat.pos_of_ne_zero hz) hi
  omega

private lemma oriented {x y : Polynomial ℤ} {n : ℕ}
    (dx : x.natDegree = n) (dy : y.natDegree = n)
    (bx : Binary x n) (by' : Binary y n)
    (e0 : x.coeff 0 = y.coeff 0) (en : x.coeff n = y.coeff n)
    (h0 : 1 < x.coeff 0) (hn : 0 < x.coeff n) (hle : x.coeff n ≤ x.coeff 0)
    (hp : y * y.reverse = x * x.reverse) : x = y ∨ x = y.reverse := by
  by_contra! h
  have hx : x.coeff 0 ≠ 0 := by omega
  have hu := binary_diff dx dy bx by' e0 en h.1
  have hv : (x - y.reverse).trailingCoeff.natAbs < (x.coeff 0).natAbs := by
    rcases hle.eq_or_lt with heq | hlt
    · have hy : y.coeff 0 ≠ 0 := by omega
      rw [binary_diff dx (rev_degree dy hy) bx (rev_binary dy by')
        (by rw [rev_low dy]; omega) (by rw [rev_high dy]; omega) h.2]
      omega
    · have hc : (x - y.reverse).coeff 0 ≠ 0 := by
        rw [coeff_sub, rev_low dy]
        omega
      rw [trailingCoeff_eq_coeff_zero hc, coeff_sub, rev_low dy]
      omega
  have hid : (x - y) * (x - y.reverse) = x * (x + x.reverse - y - y.reverse) := by
    linear_combination hp
  have hdvd : x.coeff 0 ∣ (x - y).trailingCoeff * (x - y.reverse).trailingCoeff := by
    rw [← trailingCoeff_mul, hid, trailingCoeff_mul, trailingCoeff_eq_coeff_zero hx]
    exact dvd_mul_right _ _
  have hh := Int.natAbs_le_of_dvd_ne_zero hdvd
    (mul_ne_zero (trailingCoeff_ne_zero.mpr (sub_ne_zero.mpr h.1))
      (trailingCoeff_ne_zero.mpr (sub_ne_zero.mpr h.2)))
  rw [Int.natAbs_mul, hu, one_mul] at hh
  exact hv.not_ge hh

private lemma aligned {x y : Polynomial ℤ} {n : ℕ}
    (dx : x.natDegree = n) (dy : y.natDegree = n)
    (bx : Binary x n) (by' : Binary y n)
    (e0 : x.coeff 0 = y.coeff 0) (en : x.coeff n = y.coeff n)
    (h0 : 0 < x.coeff 0) (hn : 0 < x.coeff n) (hs : 2 < x.coeff 0 + x.coeff n)
    (hp : y * y.reverse = x * x.reverse) : x = y ∨ x = y.reverse := by
  rcases le_or_gt (x.coeff n) (x.coeff 0) with hle | hlt
  · exact oriented dx dy bx by' e0 en (by omega) hn hle hp
  have hy : y.coeff 0 ≠ 0 := by omega
  have hr := oriented (rev_degree dx h0.ne') (rev_degree dy hy)
    (rev_binary dx bx) (rev_binary dy by')
    (by rw [rev_low dx, rev_low dy, en]) (by rw [rev_high dx, rev_high dy, e0])
    (by rw [rev_low dx]; omega) (by rwa [rev_high dx])
    (by rw [rev_high dx, rev_low dx]; exact hlt.le)
    (by rw [rev_twice hy, rev_twice h0.ne', mul_comm, hp, mul_comm])
  rw [rev_twice hy] at hr
  rcases hr with h | h
  · exact .inl (by simpa only [rev_twice h0.ne', rev_twice hy] using congrArg reverse h)
  · exact .inr (by simpa only [rev_twice h0.ne'] using congrArg reverse h)

private lemma flip_unique {x y : Polynomial ℤ} {n : ℕ}
    (dx : x.natDegree = n) (dy : y.natDegree = n)
    (bx : Binary x n) (by' : Binary y n) (he : Edges (y.coeff 0) (y.coeff n))
    (hs : (x.coeff 0 = y.coeff 0 ∧ x.coeff n = y.coeff n) ∨
          (x.coeff 0 = y.coeff n ∧ x.coeff n = y.coeff 0))
    (hp : y * y.reverse = x * x.reverse) : x = y ∨ x = y.reverse := by
  unfold Edges at he
  rcases hs with ⟨e0,en⟩ | ⟨e0,en⟩
  · exact aligned dx dy bx by' e0 en (by omega) (by omega) (by omega) hp
  · have hy : y.coeff 0 ≠ 0 := by omega
    have hr := aligned dx (rev_degree dy hy) bx (rev_binary dy by')
      (by rwa [rev_low dy]) (by rwa [rev_high dy]) (by omega) (by omega) (by omega)
      (by rw [rev_twice hy, mul_comm, hp])
    rw [rev_twice hy] at hr
    exact hr.symm

/-- In every factorization at least one factor is fixed by reversal. -/
theorem rigidity_factor {P Q h : Polynomial ℤ} {n : ℕ}
    (hn : 0 < n) (hd : h.natDegree = n)
    (he : Edges (h.coeff 0) (h.coeff n)) (hb : Binary h n)
    (hpq : h = P * Q) : P.reverse = P ∨ Q.reverse = Q := by
  obtain ⟨dx, hp, bx, hs⟩ := binary_flip hn hd he hb hpq
  have hne : h ≠ 0 := by
    intro hzero
    rw [hzero, natDegree_zero] at hd
    omega
  rw [hpq] at hne
  obtain ⟨hP,hQ⟩ := mul_ne_zero_iff.mp hne
  rcases flip_unique dx hd bx hb he hs hp with h | h
  · rw [hpq] at h
    exact .inl (mul_right_cancel₀ hQ h)
  · rw [hpq, reverse_mul_of_domain] at h
    exact .inr (mul_left_cancel₀ (mt reverse_eq_zero.mp hP) h).symm

/-- Away from the exceptional endpoint pair, a reciprocal divisor has
constant coefficient a unit. When the endpoints coincide, the decisive
coefficient is the first discrepancy between the two orientations of h. -/
private lemma reciprocal_unit {P h : Polynomial ℤ} {n : ℕ}
    (hd : h.natDegree = n) (he : Edges (h.coeff 0) (h.coeff n)) (hb : Binary h n)
    (hrev : h.reverse ≠ h) (h24 : h.coeff 0 = 2 → h.coeff n ≠ 4)
    (hp : P ∣ h) (hp' : P.reverse = P) : IsUnit (P.coeff 0) := by
  obtain ⟨Q,hQ⟩ := hp
  have hc : h.coeff 0 = P.coeff 0 * Q.coeff 0 := by rw [hQ]; simp [coeff_mul]
  by_cases h0 : h.coeff 0 = 1
  · exact isUnit_of_dvd_one ⟨Q.coeff 0, h0.symm.trans hc⟩
  unfold Edges at he
  have hh : h.coeff 0 = 2 := by omega
  have hP : P.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hc
    omega
  have hs : (h - h.reverse).trailingCoeff.natAbs = 1 := by
    by_cases hn : h.coeff n = 2
    · exact binary_diff hd (rev_degree hd (by omega)) hb (rev_binary hd hb)
        (by rw [rev_low hd, hh, hn]) (by rw [rev_high hd, hh, hn]) (Ne.symm hrev)
    · have hdiff : (h - h.reverse).coeff 0 = 1 := by
        rw [coeff_sub, rev_low hd]
        omega
      rw [trailingCoeff_eq_coeff_zero (by omega : (h - h.reverse).coeff 0 ≠ 0), hdiff]
      decide
  have hdvd : P.coeff 0 ∣ (h - h.reverse).trailingCoeff := by
    rw [hQ, reverse_mul_of_domain, hp', ← mul_sub, trailingCoeff_mul,
      trailingCoeff_eq_coeff_zero hP]
    exact dvd_mul_right _ _
  have hl := Int.natAbs_le_of_dvd_ne_zero hdvd (by omega)
  rw [Int.isUnit_iff]
  omega

private lemma reciprocal_degree_pos {P h : Polynomial ℤ} {n : ℕ}
    (hd : h.natDegree = n) (he : Edges (h.coeff 0) (h.coeff n)) (hb : Binary h n)
    (hrev : h.reverse ≠ h)
    (hprim : h.coeff 0 = 2 → h.coeff n = 4 → ∃ i, 0 < i ∧ i < n ∧ h.coeff i = 1)
    (hp : P ∣ h) (hp' : P.reverse = P) (hu : ¬ IsUnit P) : 0 < P.natDegree := by
  by_contra! hle
  have hc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle)
  apply hu
  refine Polynomial.isUnit_iff.mpr ⟨P.coeff 0, ?_, hc.symm⟩
  by_cases h24 : h.coeff 0 = 2 → h.coeff n ≠ 4
  · exact reciprocal_unit hd he hb hrev h24 hp hp'
  push Not at h24
  obtain ⟨i, _, _, hi⟩ := hprim h24.1 h24.2
  obtain ⟨Q,hQ⟩ := hp
  have hmul : h = C (P.coeff 0) * Q := hQ.trans (congrArg (· * Q) hc)
  apply isUnit_of_dvd_one
  exact ⟨Q.coeff i, by rw [← hi, hmul, coeff_C_mul]⟩

/-- Reducibility produces a positive-degree reciprocal divisor. -/
theorem rigidity {n : ℕ} {h : Polynomial ℤ}
    (hn : 0 < n) (hd : h.natDegree = n)
    (he : Edges (h.coeff 0) (h.coeff n)) (hb : Binary h n)
    (hrev : h.reverse ≠ h)
    (hprim : h.coeff 0 = 2 → h.coeff n = 4 → ∃ i, 0 < i ∧ i < n ∧ h.coeff i = 1)
    (hr : ¬ Irreducible h) :
    ∃ P : Polynomial ℤ, P ∣ h ∧ P.reverse = P ∧ 0 < P.natDegree := by
  by_contra hno
  apply hr
  refine ⟨not_isUnit_of_natDegree_pos h (by omega), ?_⟩
  intro P Q hpq
  by_contra! hnu
  rcases rigidity_factor hn hd he hb hpq with hP | hQ
  · have hp : P ∣ h := ⟨Q, hpq⟩
    exact hno ⟨P, hp, hP, reciprocal_degree_pos hd he hb hrev hprim hp hP hnu.1⟩
  · have hq : Q ∣ h := ⟨P, hpq.trans (mul_comm _ _)⟩
    exact hno ⟨Q, hq, hQ, reciprocal_degree_pos hd he hb hrev hprim hq hQ hnu.2⟩

/-- The reciprocal divisor survives reduction modulo two when the
endpoint pair is different from (2,4). -/
theorem rigidity_odd {n : ℕ} {h : Polynomial ℤ}
    (hn : 0 < n) (hd : h.natDegree = n)
    (he : Edges (h.coeff 0) (h.coeff n)) (hb : Binary h n)
    (hrev : h.reverse ≠ h) (h24 : h.coeff 0 = 2 → h.coeff n ≠ 4)
    (hr : ¬ Irreducible h) :
    ∃ P : Polynomial ℤ, P ∣ h ∧ P.reverse = P ∧ 0 < P.natDegree ∧ Odd (P.coeff 0) := by
  obtain ⟨P,hp,hP,hD⟩ := rigidity hn hd he hb hrev (fun e f => (h24 e f).elim) hr
  have hu := Int.isUnit_iff.mp (reciprocal_unit hd he hb hrev h24 hp hP)
  exact ⟨P, hp, hP, hD, Int.odd_iff.mpr (by omega)⟩

end PosSplit

/-! Reduction of reciprocal divisors and the irreducibility test for the binary lift. -/

namespace PosSplit
open Polynomial

/-- A reciprocal polynomial of odd degree vanishes at minus one. -/
theorem eval_neg_one_of_reverse {P : Polynomial ℤ} (hr : P.reverse = P)
    (ho : Odd P.natDegree) : P.eval (-1) = 0 := by
  let _ : Invertible (1 : ℤ) := invertibleOne
  let _ : Invertible (-1 : ℤ) := invertibleNeg 1
  have he := eval₂_reverse_mul_pow (RingHom.id ℤ) (-1 : ℤ) P
  rw [invOf_neg, invOf_one, hr, ho.neg_one_pow, eval₂_id] at he
  omega

/-- Reduction does not change the degree or reciprocity when the end coefficient survives. -/
theorem reverse_red_of_odd {P : Polynomial ℤ} (hr : P.reverse = P)
    (ho : Odd (P.coeff 0)) :
    (red P).natDegree = P.natDegree ∧ (red P).reverse = red P := by
  have hlead : P.leadingCoeff = P.coeff 0 := by
    rw [← coeff_zero_reverse, hr]
  have hn : (red P).natDegree = P.natDegree := by
    apply natDegree_map_eq_iff.mpr
    left
    rw [hlead]
    change (P.coeff 0 : F) ≠ 0
    rw [ho.intCast_zmod_two]
    exact one_ne_zero
  refine ⟨hn, ?_⟩
  rw [reverse, hn, red, reflect_map]
  exact congrArg red hr

/-- A reciprocal divisor of positive degree with odd constant coefficient
forces one of the two obstructions tested by the sieve. -/
theorem badRev_of_factor {h P : Polynomial ℤ} (hm : h.eval (-1) ≠ 0)
    (hd : P ∣ h) (hr : P.reverse = P) (hp : 0 < P.natDegree) (ho : Odd (P.coeff 0)) :
    badRev (red h) := by
  have he : Even P.natDegree := by
    by_contra he
    obtain ⟨Q, rfl⟩ := hd
    apply hm
    rw [eval_mul, eval_neg_one_of_reverse hr (Nat.not_even_iff_odd.mp he), zero_mul]
  obtain ⟨hn, hr'⟩ := reverse_red_of_odd hr ho
  exact ⟨red P, Polynomial.map_dvd _ hd, hr', hn.symm ▸ hp, hn.symm ▸ he⟩

/-- A coprime reduction is enough to exclude reciprocal factors even when
the leading coefficient of the original polynomial vanishes after reduction. -/
theorem no_reciprocal_of_coprime_rev {K : Type*} [Field K] {h P : Polynomial ℤ}
    (h0 : (h.coeff 0 : K) ≠ 0)
    (hc : IsCoprime (h.map (Int.castRingHom K)) (h.reverse.map (Int.castRingHom K)))
    (hd : P ∣ h) (hr : P.reverse = P) (hp : 0 < P.natDegree) : False := by
  have h0P : (P.coeff 0 : K) ≠ 0 := by
    obtain ⟨Q, rfl⟩ := hd
    intro hz
    apply h0
    rw [mul_coeff_zero, Int.cast_mul, hz, zero_mul]
  have hn : (P.map (Int.castRingHom K)).natDegree = P.natDegree := by
    apply natDegree_map_eq_iff.mpr
    left
    rw [← coeff_zero_reverse, hr]
    exact h0P
  have hd' : P ∣ h.reverse := by
    obtain ⟨Q, rfl⟩ := hd
    rw [reverse_mul_of_domain, hr]
    exact dvd_mul_right _ _
  have hu := hc.isUnit_of_dvd' (Polynomial.map_dvd _ hd) (Polynomial.map_dvd _ hd')
  exact hp.ne' (hn.symm.trans (natDegree_eq_zero_of_isUnit hu))

/-- In the binary case the sieve conditions rule out every possible
positive-degree reciprocal divisor. -/
theorem irreducible_of_badRev_free {h : Polynomial ℤ} {n : ℕ}
    (hn : 0 < n) (hd : h.natDegree = n)
    (he : Edges (h.coeff 0) (h.coeff n)) (hb : Binary h n)
    (hrev : h.reverse ≠ h)
    (h24 : h.coeff 0 = 2 → h.coeff n ≠ 4)
    (hm : h.eval (-1) ≠ 0) (hfree : ¬badRev (red h)) : Irreducible h := by
  by_contra hh
  obtain ⟨P, hv, hr, hp, ho⟩ := rigidity_odd hn hd he hb hrev h24 hh
  exact hfree (badRev_of_factor hm hv hr hp ho)

/-- The coprimality test handles the extra pair of endpoints (2,4)
provided that at least one interior coefficient is odd. -/
theorem irreducible_of_coprime_rev {K : Type*} [Field K] {h : Polynomial ℤ} {n : ℕ}
    (hn : 0 < n) (hd : h.natDegree = n)
    (he : Edges (h.coeff 0) (h.coeff n)) (hb : Binary h n)
    (hrev : h.reverse ≠ h)
    (hprim : h.coeff 0 = 2 → h.coeff n = 4 → ∃ i, 0 < i ∧ i < n ∧ h.coeff i = 1)
    (h0 : (h.coeff 0 : K) ≠ 0)
    (hc : IsCoprime (h.map (Int.castRingHom K)) (h.reverse.map (Int.castRingHom K))) :
    Irreducible h := by
  by_contra hh
  obtain ⟨P, hv, hr, hp⟩ := rigidity hn hd he hb hrev hprim hh
  exact no_reciprocal_of_coprime_rev h0 hc hv hr hp

/-- Apply the reciprocal-divisor test to the lift of an admissible binary polynomial. -/
theorem irreducible_liftH {f : Polynomial ℤ} {n : ℕ} {G : R}
    (hn : 4 ≤ n) (hf : Good f n) (hG : Usable f n G) : Irreducible (liftH f n G) := by
  obtain ⟨hp, hfree, hm, hrev⟩ := hG
  have hd := natDegree_liftH f n G
  have h0 : (liftH f n G).coeff 0 = edge0 f := by
    rw [coeff_liftH _ _ _ (Nat.zero_le n)]
    simp only [liftAt, ite_true]
  have ht : (liftH f n G).coeff n = edgeN f n := by
    rw [coeff_liftH _ _ _ le_rfl]
    simp only [liftAt, ite_eq_right (show n ≠ 0 by omega), ite_true]
  have he : Edges (edge0 f) (edgeN f n) := by
    by_cases h : Even (f.coeff 0) <;> by_cases h' : Even (f.coeff n) <;>
      simp [Edges, edge0, edgeN, h, h']
  refine irreducible_of_badRev_free (by omega) hd ?_ ?_ ?_ ?_ hm ?_
  · rwa [h0, ht]
  · intro i hi hil
    rw [coeff_liftH _ _ _ hil.le]
    simp only [liftAt, ite_eq_right hi.ne', ite_eq_right hil.ne]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro h
    have heq : edge0 f = edgeN f n := by
      have heq := coeff_zero_reverse (liftH f n G)
      rwa [h, ← coeff_natDegree, hd, h0, ht] at heq
    have h2 : edge0 f = 2 := by unfold Edges at he; omega
    exact hrev h2 (heq.symm.trans h2) h
  · rw [h0, ht]
    intro _
    unfold edgeN
    split_ifs <;> decide
  · rwa [red_liftH (by omega) hf hp]

end PosSplit

/-! Selecting one of two usable binary polynomial lifts. -/

noncomputable section
namespace PosSplit
open Polynomial Finset

variable {f : Polynomial ℤ} {n : ℕ} {G J : R}

private theorem liftAt_bound (hf : Good f n) (G : R) {k : ℕ} (hk : k ≤ n) :
    1 ≤ liftAt f n G k ∧ liftAt f n G k < f.coeff k := by
  have hfk := hf.2 k hk
  by_cases h0 : k = 0
  · subst k
    simp only [liftAt, ite_true, edge0]
    split <;> omega
  by_cases hN : k = n
  · subst k
    simp only [liftAt, ite_eq_right h0, ite_true, edgeN]
    split
    · rename_i he
      have := Int.even_iff.mp he
      split <;> omega
    · omega
  simp only [liftAt, ite_eq_right h0, ite_eq_right hN]
  split <;> omega

theorem red_complement (hn : 2 ≤ n) (hf : Good f n) (hG : G ∈ primes n) :
    red (f - liftH f n G) = G := by
  have hm : red (f - liftH f n G) = red f - red (liftH f n G) := Polynomial.map_sub _
  rw [hm, red_liftH hn hf hG, sub_sub_cancel]

theorem candidate_liftH (hn : 2 ≤ n) (hf : Good f n) (hG : G ∈ primes n)
    (hi : Irreducible (liftH f n G)) : Candidate f n (liftH f n G) := by
  have hred := red_complement hn hf hG
  have hp := mem_primes.mp hG
  refine ⟨natDegree_liftH _ _ _, ?_, hi, ?_, ?_⟩
  · intro k hk
    rw [coeff_liftH _ _ _ hk]
    exact liftAt_bound hf G hk
  · rw [hred]
    exact (mem_monics.mp hp.1).2
  · rw [hred]
    exact hp.2

theorem split_two_of_irreducible (hn : 2 ≤ n) (hf : Good f n)
    (hs : ∃ k ≤ n, f.coeff k ≤ 6)
    (hG : G ∈ primes n) (hJ : J ∈ primes n) (hne : G ≠ J)
    (hi : Irreducible (liftH f n G)) (hj : Irreducible (liftH f n J)) : Split f n := by
  refine (candidate_liftH hn hf hG hi).split_two (candidate_liftH hn hf hJ hj) hf hs ?_ ?_
  · intro he
    apply hne
    rw [← red_complement hn hf hG, ← red_complement hn hf hJ, he]
  · intro k hk
    rw [coeff_liftH _ _ _ hk, coeff_liftH _ _ _ hk]
    rw [abs_le]
    unfold liftAt
    split_ifs <;> omega

theorem split_one_of_irreducible (hn : 2 ≤ n) (hf : Good f n)
    (hs : f.coeff 0 = 3 ∨ f.coeff n = 3)
    (hG : G ∈ primes n) (hi : Irreducible (liftH f n G)) : Split f n := by
  apply (candidate_liftH hn hf hG hi).split_one hf
  rcases hs with h0 | hN
  · refine ⟨0, ?_⟩
    rw [coeff_liftH _ _ _ (Nat.zero_le n)]
    norm_num [liftAt, edge0, h0, Int.even_iff]
  · refine ⟨n, ?_⟩
    rw [coeff_liftH _ _ _ le_rfl]
    norm_num [liftAt, edgeN, hN, Int.even_iff, show n ≠ 0 by omega]

theorem split_two (hn : 4 ≤ n) (hf : Good f n) (hs : ∃ k ≤ n, f.coeff k ≤ 6)
    (hG : Usable f n G) (hJ : Usable f n J) (hne : G ≠ J) : Split f n :=
  split_two_of_irreducible (by omega) hf hs hG.1 hJ.1 hne
    (irreducible_liftH hn hf hG) (irreducible_liftH hn hf hJ)

theorem split_one (hn : 4 ≤ n) (hf : Good f n) (hs : f.coeff 0 = 3 ∨ f.coeff n = 3)
    (hG : Usable f n G) : Split f n :=
  split_one_of_irreducible (by omega) hf hs hG.1 (irreducible_liftH hn hf hG)

end PosSplit

end
