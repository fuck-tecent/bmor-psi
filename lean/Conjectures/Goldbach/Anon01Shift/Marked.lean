import Mathlib

/- A mark is a distinct prime divisor of n+h in Q.
The row is zero away from the original support, including the left endpoint pm = h.
The discrepancy in the reciprocal weight is confined to repeated divisors. -/


noncomputable section
open Finset
namespace DeltaShift

def sign (n : ℕ) : ℝ := (-1 : ℝ) ^ n.primeFactorsList.length

lemma abs_sign (n : ℕ) : |sign n| = 1 := by
  simp [sign, abs_pow]

lemma sign_mul_prime {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    sign (p * m) = -sign m := by
  have hs := (Nat.perm_primeFactorsList_mul hp.ne_zero hm.ne').length_eq
  rw [List.length_append, Nat.primeFactorsList_prime hp, List.length_singleton] at hs
  rw [sign, hs, pow_add, pow_one, neg_one_mul, sign]

def hits (Q : Finset ℕ) (t : ℕ) : Finset ℕ := Q.filter (fun p => p ∣ t)

def missed (Q : Finset ℕ) (t : ℕ) : Prop := hits Q t = ∅

def repeatSet (Q : Finset ℕ) (X h : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun n => ∃ p ∈ Q, p ^ 2 ∣ n + h)

def density (Q : Finset ℕ) (t : ℕ) : ℝ :=
  ∑ p ∈ hits Q t, 1 / (1 + ((hits Q (t / p)).card : ℝ))

def weight (Q : Finset ℕ) (m : ℕ) : ℝ :=
  -sign m / (1 + ((hits Q m).card : ℝ))

def row (a : ℕ → ℝ) (X h p m : ℕ) : ℝ :=
  if h < p*m ∧ p*m ≤ X+h then a (p*m-h) else 0

def markedSum (a : ℕ → ℝ) (Q : Finset ℕ) (X h M : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 M, weight Q m * ∑ p ∈ Q, row a X h p m

def unmarkedSum (a : ℕ → ℝ) (Q : Finset ℕ) (X h : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 X).filter (fun n => hits Q (n+h) = ∅), a n * sign (n+h)

def corr (a : ℕ → ℝ) (X h : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 X, a n * sign (n+h)

def errorSum (a : ℕ → ℝ) (Q : Finset ℕ) (X h : ℕ) : ℝ :=
  ∑ n ∈ repeatSet Q X h, (1 - density Q (n+h)) * (a n * sign (n+h))

lemma weight_le (Q : Finset ℕ) (m : ℕ) : |weight Q m| ≤ 1 := by
  rw [weight, abs_div, abs_neg, abs_sign, abs_of_pos (by positivity : 0 < 1 + ((hits Q m).card : ℝ))]
  exact div_le_one_of_le₀ (by simp) (by positivity)

lemma mem_hits {Q : Finset ℕ} {p t : ℕ} : p ∈ hits Q t ↔ p ∈ Q ∧ p ∣ t :=
  mem_filter

lemma hits_div {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p) {p t : ℕ}
    (hp : p ∈ hits Q t) : (hits Q t).erase p ⊆ hits Q (t/p) := by
  intro q hq
  obtain ⟨hne, hqt⟩ := mem_erase.mp hq
  obtain ⟨hqQ, hd⟩ := mem_hits.mp hqt
  obtain ⟨hpQ, hpt⟩ := mem_hits.mp hp
  have hc : Nat.Coprime q p := (Nat.coprime_primes (hQ q hqQ) (hQ p hpQ)).mpr hne
  apply mem_hits.mpr
  refine ⟨hqQ,hc.dvd_of_dvd_mul_left ?_⟩
  rw [Nat.mul_div_cancel' hpt]
  exact hd

lemma hits_div_eq {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p) {p t : ℕ}
    (hp : p ∈ hits Q t) (hsq : ¬ p ^ 2 ∣ t) :
    hits Q (t/p) = (hits Q t).erase p := by
  refine Subset.antisymm ?_ (hits_div hQ hp)
  intro q hq
  obtain ⟨hqQ, hd⟩ := mem_hits.mp hq
  have he := Nat.mul_div_cancel' (mem_hits.mp hp).2
  refine mem_erase.mpr ⟨?_,mem_hits.mpr ⟨hqQ,hd.trans (Nat.div_dvd_of_dvd (mem_hits.mp hp).2)⟩⟩
  rintro rfl
  apply hsq
  simpa only [sq, he] using Nat.mul_dvd_mul_left q hd

lemma hit_count {Q : Finset ℕ} {p t : ℕ} (hp : p ∈ hits Q t) :
    ((hits Q t).card : ℝ) = 1 + (((hits Q t).erase p).card : ℝ) := by
  have he := card_erase_add_one hp
  exact_mod_cast (show (hits Q t).card = 1 + ((hits Q t).erase p).card by omega)

lemma density_bounds {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p) (t : ℕ) :
    0 ≤ density Q t ∧ density Q t ≤ 1 := by
  refine ⟨sum_nonneg fun p _ => by positivity, ?_⟩
  by_cases ht : hits Q t = ∅
  · simp [density, ht]
  have hpos : 0 < ((hits Q t).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr ht))
  calc
    density Q t ≤ ∑ _p ∈ hits Q t, 1 / ((hits Q t).card : ℝ) := by
      refine sum_le_sum fun p hp => one_div_le_one_div_of_le hpos ?_
      rw [hit_count hp]
      exact add_le_add_right (Nat.cast_le.mpr (card_le_card (hits_div hQ hp))) _
    _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_one_div, div_self hpos.ne']

lemma density_one {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p) {t : ℕ}
    (ht : hits Q t ≠ ∅) (hsq : ∀ p ∈ Q, ¬ p ^ 2 ∣ t) : density Q t = 1 := by
  have hpos : 0 < ((hits Q t).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr ht))
  calc
    density Q t = ∑ _p ∈ hits Q t, 1 / ((hits Q t).card : ℝ) := by
      refine sum_congr rfl fun p hp => ?_
      rw [hits_div_eq hQ hp (hsq p (mem_hits.mp hp).1), hit_count hp]
    _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_one_div, div_self hpos.ne']

lemma reindex {X h M p : ℕ} (hp : 0 < p) (hM : (X+h)/p ≤ M)
    (F : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 X, if p ∣ n+h then F n ((n+h)/p) else 0) =
      ∑ m ∈ Icc 1 M, if h < p*m ∧ p*m ≤ X+h then F (p*m-h) m else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun n _ => (n+h)/p) (fun m _ => p*m-h) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hi,hd⟩ := mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp,
      (Nat.div_le_div_right (Nat.add_le_add_right hn2 h)).trans hM⟩,?_⟩
    rw [Nat.mul_div_cancel' hd]
    omega
  · intro m hm
    obtain ⟨_,hlo,hhi⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨mem_Icc.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hlo.le]
    exact dvd_mul_right _ _
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2, Nat.add_sub_cancel]
  · intro m hm
    rw [Nat.sub_add_cancel (mem_filter.mp hm).2.1.le, Nat.mul_div_cancel_left _ hp]
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2, Nat.add_sub_cancel]

end DeltaShift
end

noncomputable section
open Finset
namespace DeltaShift

lemma marked_eq (a : ℕ → ℝ) (Q : Finset ℕ) {X h M : ℕ}
    (hQ : ∀ p ∈ Q, Nat.Prime p) (hM : ∀ p ∈ Q, (X+h)/p ≤ M) :
    markedSum a Q X h M = ∑ n ∈ Icc 1 X, density Q (n+h) * (a n * sign (n+h)) := by
  unfold markedSum
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ Q, ∑ n ∈ Icc 1 X,
        if p ∣ n+h then weight Q ((n+h)/p) * a n else 0 := by
      refine sum_congr rfl fun p hp => ?_
      rw [reindex (hQ p hp).pos (hM p hp) (fun n m => weight Q m * a n)]
      refine sum_congr rfl fun m _ => ?_
      unfold row
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_filter, density, sum_mul]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hpQ,hd⟩ := mem_hits.mp hp
      have ht : 0 < n+h := Nat.add_pos_left (mem_Icc.mp hn).1 h
      have hm := Nat.div_pos (Nat.le_of_dvd ht hd) (hQ p hpQ).pos
      have he := sign_mul_prime (hQ p hpQ) hm
      rw [Nat.mul_div_cancel' hd] at he
      rw [weight, he]
      ring

theorem split_identity (a : ℕ → ℝ) (Q : Finset ℕ) {X h M : ℕ}
    (hQ : ∀ p ∈ Q, Nat.Prime p) (hM : ∀ p ∈ Q, (X+h)/p ≤ M) :
    corr a X h = markedSum a Q X h M + unmarkedSum a Q X h + errorSum a Q X h := by
  rw [corr, marked_eq a Q hQ hM, unmarkedSum, errorSum, repeatSet,
    sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : hits Q (n+h) = ∅
  · have hno : ¬ ∃ p ∈ Q, p^2 ∣ n+h := by
      rintro ⟨p,hp,hd⟩
      have ht := mem_hits.mpr (show p ∈ Q ∧ p ∣ n+h from
        ⟨hp, dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd⟩)
      rw [hn] at ht
      exact notMem_empty p ht
    simp [hno, density, hn]
  · rw [ite_eq_right hn]
    by_cases hs : ∃ p ∈ Q, p^2 ∣ n+h
    · rw [ite_eq_left hs]
      ring
    · rw [ite_eq_right hs, density_one hQ hn (fun p hp hd => hs ⟨p,hp,hd⟩)]
      ring

lemma error_sq (a : ℕ → ℝ) (Q : Finset ℕ) (X h : ℕ)
    (hQ : ∀ p ∈ Q, Nat.Prime p) :
    errorSum a Q X h ^ 2 ≤ ((repeatSet Q X h).card : ℝ) * ∑ n ∈ Icc 1 X, a n ^ 2 := by
  unfold errorSum
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (s := repeatSet Q X h) (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
  intro n _
  obtain ⟨h1,h2⟩ := density_bounds hQ (n+h)
  rw [← sq_abs, abs_mul, abs_mul, abs_sign, mul_one, abs_of_nonneg (sub_nonneg.mpr h2)]
  rw [← sq_abs (a n)]
  exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr h2) (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) (by linarith)) 2

end DeltaShift
end

noncomputable section
open Finset
namespace DeltaShift

lemma sparse_reciprocals (Q : Finset ℕ) {W : ℕ} (hW : 0 < W)
    (hQ : ∀ p ∈ Q, W < p) :
    ∑ p ∈ Q, 1 / (p : ℝ)^2 ≤ 1 / (W : ℝ) := by
  let b := W + Q.sup id + 1
  let F := fun i : ℕ => -(1 / ((i : ℝ) - 1))
  have hw : W+1 ≤ b := by unfold b; omega
  have hs : Q ⊆ Ico (W+1) b := by
    intro p hp
    have hh : p ≤ Q.sup id := le_sup (f := id) hp
    exact mem_Ico.mpr ⟨hQ p hp, by unfold b; omega⟩
  calc
    _ ≤ ∑ i ∈ Ico (W+1) b, 1 / (i : ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by positivity)
    _ ≤ ∑ i ∈ Ico (W+1) b, (F (i+1) - F i) := by
      refine sum_le_sum fun i hi => ?_
      have hi2 : (2 : ℝ) ≤ i := by
        have := (mem_Ico.mp hi).1
        exact_mod_cast (show 2 ≤ i by omega)
      have hi1 : 0 < (i:ℝ)-1 := by linarith
      have hi0 : 0 < (i:ℝ) := by linarith
      unfold F
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      linarith
    _ ≤ _ := by
      rw [sum_Ico_sub F hw]
      have hb : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
      have hf : F b ≤ 0 := neg_nonpos.mpr (one_div_nonneg.mpr (by linarith))
      have hl : F (W+1) = -(1 / (W:ℝ)) := by simp [F]
      rw [hl]
      linarith

lemma divisibility_count {X h d : ℕ} (hd : 0 < d) :
    (((Icc 1 X).filter (fun n => d ∣ n+h)).card : ℝ) ≤ ((X:ℝ)+h)/d := by
  let S := (Icc 1 X).filter (fun n => d ∣ n+h)
  have hc : S.card ≤ (Icc 1 ((X+h)/d)).card := by
    refine card_le_card_of_injOn (fun n => (n+h)/d) ?_ ?_
    · intro n hn
      obtain ⟨hi,hdiv⟩ := mem_filter.mp hn
      obtain ⟨h1,h2⟩ := mem_Icc.mp hi
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hd,
        Nat.div_le_div_right (by omega)⟩
    · intro n hn m hm he
      have hn' : d ∣ n+h := (mem_filter.mp hn).2
      have hm' : d ∣ m+h := (mem_filter.mp hm).2
      have hh := congrArg (fun k => d*k) he
      change d*((n+h)/d) = d*((m+h)/d) at hh
      rw [Nat.mul_div_cancel' hn', Nat.mul_div_cancel' hm'] at hh
      exact Nat.add_right_cancel hh
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [← Nat.cast_add]
  exact Nat.cast_div_le

theorem repeat_count (Q : Finset ℕ) {X h W : ℕ} (hW : 0 < W) (hh : h ≤ X)
    (hl : ∀ p ∈ Q, W < p) :
    ((repeatSet Q X h).card : ℝ) ≤ 2 * (X:ℝ) / W := by
  let T (p : ℕ) := (Icc 1 X).filter (fun n => p^2 ∣ n+h)
  have hs : repeatSet Q X h ⊆ Q.biUnion T := by
    intro n hn
    obtain ⟨hi,p,hp,hd⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hi,hd⟩⟩
  calc
    _ ≤ ((∑ p ∈ Q, (T p).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)
    _ ≤ ∑ p ∈ Q, ((X:ℝ)+h) * (1 / (p:ℝ)^2) := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun p hp => ?_
      have hp0 := hW.trans (hl p hp)
      simpa only [T, Nat.cast_pow, mul_one_div] using
        (divisibility_count (X := X) (h := h) (d := p^2) (pow_pos hp0 2))
    _ ≤ 2 * (X:ℝ) / W := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (sparse_reciprocals Q hW hl) (by positivity :
        0 ≤ (X:ℝ)+h)).trans ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith [Nat.cast_le (α := ℝ) |>.mpr hh]) (by positivity)

end DeltaShift
end

noncomputable section
open Finset
namespace DeltaShift

def pairSum (a : ℕ → ℝ) (X h M p q : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 M, row a X h p m * row a X h q m

def off (a : ℕ → ℝ) (Q : Finset ℕ) (X h M : ℕ) : ℝ :=
  ∑ p ∈ Q, ∑ q ∈ Q.erase p, pairSum a X h M p q

def diag (a : ℕ → ℝ) (Q : Finset ℕ) (X h M : ℕ) : ℝ :=
  ∑ p ∈ Q, ∑ m ∈ Icc 1 M, row a X h p m ^ 2

lemma square_expand (a : ℕ → ℝ) (Q : Finset ℕ) (X h M : ℕ) :
    ∑ m ∈ Icc 1 M, (∑ p ∈ Q, row a X h p m)^2 =
      diag a Q X h M + off a Q X h M := by
  calc
    _ = ∑ p ∈ Q, ∑ q ∈ Q, pairSum a X h M p q := by
      simp only [sq, sum_mul, mul_sum, pairSum]
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by
      rw [diag, off, ← sum_add_distrib]
      refine sum_congr rfl fun p hp => ?_
      rw [← add_sum_erase Q (pairSum a X h M p) hp]
      simp only [pairSum, sq]

lemma diag_identity (a : ℕ → ℝ) (Q : Finset ℕ) {X h M : ℕ}
    (hQ : ∀ p ∈ Q, Nat.Prime p) (hM : ∀ p ∈ Q, (X+h)/p ≤ M) :
    diag a Q X h M = ∑ n ∈ Icc 1 X, ((hits Q (n+h)).card : ℝ) * a n ^ 2 := by
  calc
    _ = ∑ p ∈ Q, ∑ n ∈ Icc 1 X, if p ∣ n+h then a n ^ 2 else 0 := by
      refine sum_congr rfl fun p hp => ?_
      rw [reindex (hQ p hp).pos (hM p hp) (fun n _ => a n ^ 2)]
      refine sum_congr rfl fun m _ => ?_
      unfold row
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl

lemma hits_pow {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p) {t : ℕ} (ht : 0 < t) :
    2 ^ (hits Q t).card ≤ t := by
  have hs : hits Q t ⊆ t.primeFactors := by
    intro p hp
    obtain ⟨hpQ,hd⟩ := mem_hits.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hQ p hpQ, hd, ht.ne'⟩
  calc
    _ = ∏ _p ∈ hits Q t, 2 := by rw [prod_const]
    _ ≤ ∏ p ∈ hits Q t, p := prod_le_prod fun p hp => (hQ p (mem_hits.mp hp).1).two_le
    _ ≤ ∏ p ∈ t.primeFactors, p :=
      prod_le_prod_of_subset_of_one_le hs (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
    _ ≤ t := Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd t)

lemma hits_le {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p) {X t : ℕ}
    (hX : 1 ≤ Real.log X) (ht : 0 < t) (h2 : t ≤ 2*X) :
    ((hits Q t).card : ℝ) ≤ 4 * Real.log X := by
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (2:ℝ)^(hits Q t).card ≤ 2*X :=
    by exact_mod_cast (hits_pow hQ ht).trans h2
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_mul (by norm_num) hx.ne'] at hlog
  have hcard : 0 ≤ ((hits Q t).card : ℝ) := Nat.cast_nonneg _
  linarith only [hX,hlog,Real.log_two_lt_d9,
    mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) hcard]

theorem diag_le (a : ℕ → ℝ) (Q : Finset ℕ) {X h M : ℕ}
    (hQ : ∀ p ∈ Q, Nat.Prime p) (hM : ∀ p ∈ Q, (X+h)/p ≤ M)
    (hX : 1 ≤ Real.log X) (hh : h ≤ X) :
    diag a Q X h M ≤ 4 * Real.log X * ∑ n ∈ Icc 1 X, a n ^ 2 := by
  rw [diag_identity a Q hQ hM, mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  exact mul_le_mul_of_nonneg_right (hits_le hQ hX (by omega) (by omega)) (sq_nonneg _)

end DeltaShift
end

noncomputable section
open Finset
namespace DeltaShift

def convolution (a : ℕ → ℝ) (X p q : ℕ) (H : ℤ) : ℝ :=
  ∑ uv ∈ (Icc 1 X ×ˢ Icc 1 X).filter
    (fun uv => (q:ℤ)*uv.1 - (p:ℤ)*uv.2 = H), a uv.1 * a uv.2

def displacement (p q h : ℕ) : ℤ := ((p:ℤ)-q)*h

lemma shift_nonzero {h p q : ℕ} (hh : 1 ≤ h) (hne : p ≠ q) :
    displacement p q h ≠ 0 := by
  unfold displacement
  exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne)) (by omega)

lemma inverse_index {p q h u v : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (he : (q:ℤ)*u - (p:ℤ)*v = displacement p q h) :
    ∃ m : ℕ, p*m = u+h ∧ q*m = v+h := by
  unfold displacement at he
  have hnat : q * (u+h) = p * (v+h) := by
    have hcast : (q:ℤ) * (u+(h:ℤ)) = (p:ℤ) * (v+(h:ℤ)) := by linarith
    exact_mod_cast hcast
  have hd : p ∣ u+h := ((Nat.coprime_primes hp hq).mpr hne).dvd_of_dvd_mul_left
    (show p ∣ q*(u+h) from ⟨v+h,hnat⟩)
  obtain ⟨m,hm⟩ := hd
  refine ⟨m,hm.symm,Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
  rw [← hnat, hm, mul_left_comm]

theorem pair_eq_convolution (a : ℕ → ℝ) {X h M p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hM : (X+h)/p ≤ M) :
    pairSum a X h M p q = convolution a X p q (displacement p q h) := by
  let S := (Icc 1 M).filter (fun m => (h < p*m ∧ p*m ≤ X+h) ∧ (h < q*m ∧ q*m ≤ X+h))
  have he : pairSum a X h M p q = ∑ m ∈ S, a (p*m-h) * a (q*m-h) := by
    unfold S
    rw [pairSum, sum_filter]
    refine sum_congr rfl fun m hm => ?_
    unfold row
    split_ifs <;> simp_all only [zero_mul, mul_zero, and_self, and_true,
      and_false, not_true_eq_false, not_false_eq_true]
  rw [he, convolution]
  refine sum_bij (fun m _ => (p*m-h,q*m-h)) ?_ ?_ ?_ (fun m hm => rfl)
  · intro m hm
    obtain ⟨_,⟨h1,h2⟩,h3,h4⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr (by dsimp; omega),
      mem_Icc.mpr (by dsimp; omega)⟩,?_⟩
    dsimp only [displacement]
    rw [Int.ofNat_sub h1.le, Int.ofNat_sub h3.le, Nat.cast_mul, Nat.cast_mul]
    ring
  · intro m hm m' hm' heq
    have h1 := (mem_filter.mp hm).2.1.1
    have h2 := (mem_filter.mp hm').2.1.1
    have h3 : p*m-h = p*m'-h := congrArg Prod.fst heq
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by omega)
  · rintro ⟨u,v⟩ huv
    obtain ⟨hi,ht⟩ := mem_filter.mp huv
    obtain ⟨hu,hv⟩ := mem_product.mp hi
    obtain ⟨hu1,hu2⟩ := mem_Icc.mp hu
    obtain ⟨hv1,hv2⟩ := mem_Icc.mp hv
    dsimp only at hu1 hu2 hv1 hv2 ht
    obtain ⟨m,hm,hm'⟩ := inverse_index hp hq hne ht
    have hm1 : 1 ≤ m := by
      by_contra! hz
      rw [show m = 0 by omega, mul_zero] at hm
      omega
    have hm2 : m ≤ M := by
      refine le_trans ?_ hM
      rw [Nat.le_div_iff_mul_le hp.pos, mul_comm, hm]
      omega
    refine ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1,hm2⟩,by omega⟩,?_⟩
    rw [hm, hm', Nat.add_sub_cancel, Nat.add_sub_cancel]

end DeltaShift
end
