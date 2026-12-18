import Conjectures.Oeis.A217785Goal3.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-
A217785, irreducibility of 1 + 2X + ... + (n+1)X^n over the rationals.
Mathematical inspiration: TheSil's argument for the derivative of a
geometric sum, https://math.stackexchange.com/questions/3218248/
and https://github.com/TheSil/mse_3218248 (informal exposition).
This formalization is independently written; the shell analysis, determinant
estimate, constants and finite arithmetic certificate are developed here.
The finite ranges below concern only elementary upper bounds, not a finite
test of the desired irreducibility statement.
-/

noncomputable section
namespace ShortSeries
open Real

lemma upper_cert {x y : ℝ} (a b : ℕ) (hx : 0 < x) (_hb : 0 < b)
    (hpow : x^b < (2:ℝ)^a) (hnum : (a:ℝ)*0.6931471808 ≤ b*y) : log x < y := by
  have he := Real.log_lt_log (pow_pos hx _) hpow
  rw [Real.log_pow,Real.log_pow] at he
  have hh : (a:ℝ)*log 2 ≤ a * 0.6931471808 :=
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg a)
  exact lt_of_mul_lt_mul_left (he.trans_le (hh.trans hnum)) (Nat.cast_nonneg _)

lemma lower_cert {x y : ℝ} (a b : ℕ) (_hb : 0 < b)
    (hpow : (2:ℝ)^a < x^b) (hnum : (b:ℝ)*y ≤ a*0.6931471803) : y < log x := by
  have he := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow,Real.log_pow] at he
  have hh : (a:ℝ)*0.6931471803 ≤ a * log 2 :=
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg a)
  exact lt_of_mul_lt_mul_left (hnum.trans_lt (hh.trans_lt he)) (Nat.cast_nonneg _)

lemma log2lo : (0.69:ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
lemma log2hi : log (2:ℝ) < 0.694 := by linarith [Real.log_two_lt_d9]

lemma log2p1hi : log (2.1:ℝ) < 0.75 := by
  apply upper_cert 14 13 <;> norm_num

lemma log3hi : log (3:ℝ) < 1.1 := by
  apply upper_cert 46 29 <;> norm_num

lemma log5lo : (1.6:ℝ) < log 5 := by
  apply lower_cert 37 16 <;> norm_num

lemma log5hi : log (5:ℝ) < 1.61 := by
  apply upper_cert 72 31 <;> norm_num

lemma log7hi : log (7:ℝ) < 1.95 := by
  apply upper_cert 45 16 <;> norm_num

lemma log30lo : (3.4:ℝ) < log 30 := by
  apply lower_cert 157 32 <;> norm_num

lemma log30hi : log (30:ℝ) < 3.41 := by
  apply upper_cert 54 11 <;> norm_num

lemma log60lo : (4.09:ℝ) < log 60 := by
  apply lower_cert 124 21 <;> norm_num

lemma log60hi : log (60:ℝ) < 4.1 := by
  apply upper_cert 65 11 <;> norm_num

lemma log99lo : (4.59:ℝ) < log 99 := by
  apply lower_cert 53 8 <;> norm_num

lemma log99hi : log (99:ℝ) < 4.6 := by
  apply upper_cert 73 11 <;> norm_num

lemma log181lo : (5.19:ℝ) < log 181 := by
  apply lower_cert 307 41 <;> norm_num
  rw [show (307:ℕ) = 154+153 by decide, pow_add]; norm_num

lemma log181hi : log (181:ℝ) < 5.2 := by
  apply upper_cert 15 2 <;> norm_num

lemma log501lo : (6.21:ℝ) < log 501 := by
  apply lower_cert 224 25 <;> norm_num

lemma log501hi : log (501:ℝ) < 6.22 := by
  apply upper_cert 287 32 <;> norm_num
  rw [show (287:ℕ) = 144+143 by decide, pow_add]; norm_num

lemma log1000lo : (6.9:ℝ) < log 1000 := by
  apply lower_cert 229 23 <;> norm_num

lemma log1000hi : log (1000:ℝ) < 7 := by
  apply upper_cert 10 1 <;> norm_num

lemma log4p09lo : (1.4:ℝ) < log 4.09 := by
  apply lower_cert 65 32 <;> norm_num

lemma log4p78lo : (1.56:ℝ) < log 4.78 := by
  apply lower_cert 88 39 <;> norm_num

lemma log5p28lo : (1.66:ℝ) < log 5.28 := by
  apply lower_cert 12 5 <;> norm_num

lemma log5p88lo : (1.77:ℝ) < log 5.88 := by
  apply lower_cert 23 9 <;> norm_num

lemma log6p9lo : (1.93:ℝ) < log 6.9 := by
  apply lower_cert 39 14 <;> norm_num

lemma log7p59lo : (2:ℝ) < log 7.59 := by
  apply lower_cert 26 9 <;> norm_num

lemma log11hi : log (11:ℝ) < 2.4 := by
  apply upper_cert 45 13 <;> norm_num

lemma log13hi : log (13:ℝ) < 2.57 := by
  apply upper_cert 63 17 <;> norm_num

lemma log17hi : log (17:ℝ) < 2.84 := by
  apply upper_cert 45 11 <;> norm_num

lemma log19hi : log (19:ℝ) < 2.95 := by
  apply upper_cert 17 4 <;> norm_num

lemma log23hi : log (23:ℝ) < 3.14 := by
  apply upper_cert 77 17 <;> norm_num

lemma log29hi : log (29:ℝ) < 3.37 := by
  apply upper_cert 175 36 <;> norm_num

lemma log31hi : log (31:ℝ) < 3.44 := by
  apply upper_cert 109 22 <;> norm_num

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset Real
open scoped Classical

variable {n p q : ℕ} {G H : ℤ[X]}

lemma prime_pair_bounds (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (p ≠ 2 → q ≠ 2 → 15 ≤ p*q) ∧ (p ≠ 3 → q ≠ 3 → 10 ≤ p*q) := by
  have hp' := hp.two_le
  have hq' := hq.two_le
  have hp4 : p ≠ 4 := by intro he; rw [he] at hp; revert hp; decide
  have hq4 : q ≠ 4 := by intro he; rw [he] at hq; revert hq; decide
  constructor
  · intro h1 h2
    rcases lt_or_gt_of_ne hne with h|h
    · exact Nat.mul_le_mul (by omega : 3 ≤ p) (by omega : 5 ≤ q)
    · exact Nat.mul_le_mul (by omega : 5 ≤ p) (by omega : 3 ≤ q)
  · intro h1 h2
    rcases lt_or_gt_of_ne hne with h|h
    · exact Nat.mul_le_mul hp' (by omega : 5 ≤ q)
    · exact Nat.mul_le_mul (by omega : 5 ≤ p) hq'

lemma Factor.ct_five (h : Factor n G H) : 5 ≤ ct G := by
  have ha := h.ct_two
  have hb := h.swap.ct_two
  have hn := h.hn
  obtain ⟨p,hp,hb'⟩ := Nat.exists_prime_and_dvd (by omega : ct H ≠ 1)
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd (by omega : n+1 ≠ 1)
  have hpn : p ∣ n := by rw [← h.ct_mul]; exact dvd_mul_of_dvd_right hb' _
  have hqn : ¬ q ∣ n := fun hh => hq.not_dvd_one ((Nat.dvd_add_iff_right hh).mpr hq')
  have hne : p ≠ q := fun he => hqn (he ▸ hpn)
  have hpa : ¬p ∣ ct G := fun ht => hp.not_dvd_one (h.no_common ht (Or.inl hb'))
  have hqa : ¬q ∣ ct G := by
    intro ht
    apply hqn; rw [← h.ct_mul]; exact dvd_mul_of_dvd_left ht _
  have hcp := hp.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
  have hd := hcp.mul_dvd_of_dvd_of_dvd (h.rad_dvd hp (dvd_mul_of_dvd_left hb' _))
    (h.rad_dvd hq (dvd_mul_of_dvd_right hq' _))
  have he : ((p*q:ℕ):ℝ) < (8/3)*ct G*log (ct G) :=
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (h.idx_nz ha)) hd)).trans_lt h.idx_crude
  obtain ⟨h2,h3⟩ := prime_pair_bounds hp hq hne
  by_contra! hs
  rcases (show ct G = 2 ∨ ct G = 3 ∨ ct G = 4 by omega) with e|e|e
  · rw [e] at hpa hqa he
    have h15 : (15:ℝ) ≤ ↑(p*q:ℕ) := by
      exact_mod_cast h2 (fun h' => hpa (h' ▸ dvd_refl _)) (fun h' => hqa (h' ▸ dvd_refl _))
    norm_num at he h15; linarith [log2hi]
  · rw [e] at hpa hqa he
    have h10 : (10:ℝ) ≤ ↑(p*q:ℕ) := by
      exact_mod_cast h3 (fun h' => hpa (h' ▸ dvd_refl _)) (fun h' => hqa (h' ▸ dvd_refl _))
    norm_num at he h10; linarith [log3hi]
  · rw [e] at hpa hqa he
    have h15 : (15:ℝ) ≤ ↑(p*q:ℕ) := by
      exact_mod_cast h2 (fun h' => hpa (by rw [h']; decide)) (fun h' => hqa (by rw [h']; decide))
    have h4 : log 4 = 2 * log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num
    norm_num at he h15; linarith [log2hi]

lemma Factor.thirty (h : Factor n G H) : 30 ≤ n := by
  have ha := h.ct_five
  have hb := h.swap.ct_five
  rw [← h.ct_mul]
  by_cases h5 : ct G = 5
  · have ht : ct H ≠ 5 := by
      intro he
      have hc := h.cop
      rw [h5,he] at hc; revert hc; decide
    rw [h5]; omega
  exact Nat.mul_le_mul (by omega : 6 ≤ ct G) hb

lemma log_primes {N : ℕ} (hn : n ≠ 0) (hs : n.primeFactors ⊆ N.primeFactors) :
    log n = ∑ p ∈ N.primeFactors, (n.factorization p:ℝ) * log p := by
  have he := congrArg (fun z : ℕ => log (z:ℝ)) (Nat.prod_primeFactors_pow_factorization hn)
  rw [Nat.cast_prod,Real.log_prod (fun p h => by
    have hp := (Nat.prime_of_mem_primeFactors h).pos; positivity)] at he
  simp only [Nat.cast_pow, Real.log_pow] at he
  rw [he]
  apply sum_subset hs
  intro p hp hpn
  have hnd : ¬p ∣ n := fun hd => hpn (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp,hd,hn⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hnd,Nat.cast_zero,zero_mul]

lemma log_primes_le (hn : n ≠ 0) (S : Finset ℕ) :
    (∑ p ∈ S, (n.factorization p:ℝ) * log p) ≤ log n := by
  rw [log_primes hn (Subset.refl n.primeFactors)]
  have hsub : S ∩ n.primeFactors ⊆ S := inter_subset_left
  have he : ∑ p ∈ S ∩ n.primeFactors, (n.factorization p:ℝ) * log p =
      ∑ p ∈ S, (n.factorization p:ℝ) * log p := by
    apply sum_subset hsub
    intro p hp h
    have hmem : p ∉ n.primeFactors := fun h' => h (mem_inter.mpr ⟨hp,h'⟩)
    have hz : n.factorization p = 0 := by
      by_cases hpp : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd fun hd => hmem (Nat.mem_primeFactors.mpr
          ⟨hpp,hd,hn⟩)
      · exact Nat.factorization_eq_zero_of_not_prime _ hpp
    rw [hz,Nat.cast_zero,zero_mul]
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p hp _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)))

def N (n : ℕ) := n*(n+1)
def slots (n p : ℕ) := (N n).factorization p / 2
def fee (n p i : ℕ) := (n+1)/p^(2*i+1) - 2

lemma N_pos (hn : 0 < n) : 0 < N n := mul_pos hn (Nat.succ_pos _)

lemma Factor.log_cross (h : Factor n G H) :
    log (cross G H) =
      ∑ p ∈ (N n).primeFactors, ((cross G H).factorization p:ℝ) * log p := by
  apply log_primes h.cross_pos.ne'
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primeFactors.mpr ⟨hpp,h.cross_dvd hpp (Nat.dvd_of_mem_primeFactors hp),
    (N_pos (by have := h.hn;omega)).ne'⟩

lemma cap_sum (p r : ℕ) :
    cap p 0 r = ∑ i ∈ range (r/2), p^(r-(2*i+1)) := by
  induction r using Nat.twoStepInduction with
  | zero => simp [cap]
  | one => simp [cap]
  | more r ih _ =>
    rw [cap, Nat.sub_zero, ih, show (r+2)/2 = r/2+1 by omega, sum_range_succ', add_comm]
    congr 1
    · exact sum_congr rfl fun i _ => by rw [show r+2-(2*(i+1)+1)=r-(2*i+1) by omega]

lemma fee_cap (n p r : ℕ) (hp : p.Prime) :
    (n+1)/p^r * cap p 0 r ≤ ∑ i ∈ range (r/2), (fee n p i + 2) := by
  rw [cap_sum, Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have hr : 2*i+1 ≤ r := by rw [mem_range] at hi; omega
  have hd : (n+1)/p^r * p^(r-(2*i+1)) ≤ (n+1) / p^(2*i+1) := by
    rw [Nat.le_div_iff_mul_le (pow_pos hp.pos _),mul_assoc,← pow_add,Nat.sub_add_cancel hr]
    exact Nat.div_mul_le_self _ _
  unfold fee; omega

lemma Factor.fee_bound (h : Factor n G H) (hp : p ∈ (N n).primeFactors) :
    (cross G H).factorization p ≤ ∑ i ∈ range (slots n p), fee n p i := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hl := h.local_bound hpr (Nat.dvd_of_mem_primeFactors hp)
  have hm : (cross G H).factorization p + 2 * slots n p ≤
      (n+1)/p^((N n).factorization p) * cap p 0 ((N n).factorization p) := by
    unfold slots N; exact_mod_cast hl
  have hh := hm.trans (fee_cap _ _ _ hpr)
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_comm _ 2] at hh
  exact Nat.le_of_add_le_add_right hh

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset Real
open scoped Classical

variable {n p : ℕ} {G H : ℤ[X]}

def paid (n p i : ℕ) : ℕ := if N n % p^(2*i+2) = 0 then fee n p i else 0
def pack (n p : ℕ) : ℕ := paid n p 0 + paid n p 1 + paid n p 2 + paid n p 3
def price (p : ℕ) : ℕ :=
  if p = 2 then 694 else
  if p = 3 then 1100 else
  if p = 5 then 1610 else
  if p = 7 then 1950 else
  if p = 11 then 2400 else
  if p = 13 then 2570 else
  if p = 17 then 2840 else
  if p = 19 then 2950 else
  if p = 23 then 3140 else
  if p = 29 then 3370 else
  if p = 31 then 3440 else
  0

def board : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31}

def bill (n : ℕ) : ℕ :=
  pack n 2 * 694 +
  pack n 3 * 1100 +
  pack n 5 * 1610 +
  pack n 7 * 1950 +
  pack n 11 * 2400 +
  pack n 13 * 2570 +
  pack n 17 * 2840 +
  pack n 19 * 2950 +
  pack n 23 * 3140 +
  pack n 29 * 3370 +
  pack n 31 * 3440

def rate (n : ℕ) : ℕ := if n < 60 then 641 else if n < 99 then 760 else
  if n < 181 then 980 else if n < 501 then 1090 else 1217

lemma small_prime (hp : p.Prime) (hu : p ≤ 31) : p ∈ board := by
  have hh : ∀ i : Fin 32, i.val.Prime → i.val ∈ board := by decide
  exact hh ⟨p, by omega⟩ hp

lemma small_price (hp : p ∈ board) : 1000 * log p ≤ price p := by
  simp [board] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [price]; linarith [log2hi]
  · norm_num [price]; linarith [log3hi]
  · norm_num [price]; linarith [log5hi]
  · norm_num [price]; linarith [log7hi]
  · norm_num [price]; linarith [log11hi]
  · norm_num [price]; linarith [log13hi]
  · norm_num [price]; linarith [log17hi]
  · norm_num [price]; linarith [log19hi]
  · norm_num [price]; linarith [log23hi]
  · norm_num [price]; linarith [log29hi]
  · norm_num [price]; linarith [log31hi]

lemma bill_eq (n : ℕ) : bill n = ∑ p ∈ board, pack n p * price p := by
  simp [board,bill,price,add_assoc]

lemma slot_pay (hp : p ∈ (N n).primeFactors) (hb : n < 1000) :
    (∑ i ∈ range (slots n p), fee n p i) ≤ pack n p := by
  obtain ⟨hpr,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have hn' : 0 < n := by by_contra! he; simp [N,show n = 0 by omega] at hn
  obtain ⟨m,s⟩ := Shape.of_dvd hpr hn' hd
  have hr : slots n p ≤ 4 := by
    by_contra! he
    have h10 : 10 ≤ (N n).factorization p := by unfold slots at he; omega
    have hlo := (Nat.pow_le_pow_left hpr.two_le 10).trans (Nat.pow_le_pow_right hpr.pos h10)
    have hhi : p^(N n).factorization p ≤ n+1 := s.bound
    norm_num at hlo
    omega
  have hsum : ∑ i ∈ range 4, paid n p i = pack n p := by
    simp [pack,sum_range_succ]
  rw [← hsum]
  have he : ∑ i ∈ range (slots n p), fee n p i = ∑ i ∈ range (slots n p), paid n p i := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range,slots] at hi
    have hd' : p^(2*i+2) ∣ N n := (hpr.pow_dvd_iff_le_factorization hn).mpr (by omega)
    rw [paid,ite_eq_left (Nat.mod_eq_zero_of_dvd hd')]
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hr) (fun _ _ _ => Nat.zero_le _)

lemma Factor.slot_board (h : Factor n G H) (hb : n < 1000)
    (hp : p ∈ (N n).primeFactors) (hc : (cross G H).factorization p ≠ 0) : p ∈ board := by
  have hfee := h.fee_bound hp
  have hpos : 0 < slots n p := by
    by_contra! hh
    simp [Nat.eq_zero_of_le_zero hh] at hfee
    exact hc hfee
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨m,s⟩ := Shape.of_dvd hpr (show 0 < n by have := h.hn; omega) hd
  have hr : 2 ≤ (N n).factorization p := by unfold slots at hpos; omega
  have hhi : p^(N n).factorization p ≤ n+1 := s.bound
  apply small_prime hpr
  have hu := (Nat.pow_le_pow_right hpr.pos hr).trans hhi
  by_contra! he; nlinarith

lemma Factor.small_bill (h : Factor n G H) (hb : n < 1000) :
    1000 * log (cross G H) ≤ (bill n:ℝ) := by
  let S := (N n).primeFactors ∩ board
  have he : log (cross G H) = ∑ p ∈ S, ((cross G H).factorization p:ℝ) * log p := by
    rw [h.log_cross]; symm
    apply sum_subset inter_subset_left
    intro p hp hn
    have hz : (cross G H).factorization p = 0 := by
      by_contra hh; exact hn (mem_inter.mpr ⟨hp,h.slot_board hb hp hh⟩)
    rw [hz,Nat.cast_zero,zero_mul]
  rw [he,Finset.mul_sum,bill_eq,Nat.cast_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show S ⊆ board from inter_subset_right) (fun _ _ _ => Nat.cast_nonneg _))
  apply sum_le_sum
  intro p hp
  have hh := (mem_inter.mp hp).1
  have hpp := Nat.prime_of_mem_primeFactors hh
  rw [Nat.cast_mul,mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (small_price (mem_inter.mp hp).2) (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((h.fee_bound hh).trans (slot_pay hh hb))) (Nat.cast_nonneg _)

def auditRange (a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => auditRange a k && decide (bill (a+k) ≤ rate (a+k)*(a+k))

lemma auditRange_ok (a k : ℕ) (ha : auditRange a k = true) {n : ℕ} (h1 : a ≤ n)
    (h2 : n < a+k) : bill n ≤ rate n * n := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [auditRange,Bool.and_eq_true,decide_eq_true_eq] at ha
    by_cases he : n = a+k
    · rw [he]; exact ha.2
    · exact ih ha.1 (by omega)

lemma range_30 : auditRange 30 50 = true := by decide +kernel
lemma range_80 : auditRange 80 50 = true := by decide +kernel
lemma range_130 : auditRange 130 50 = true := by decide +kernel
lemma range_180 : auditRange 180 50 = true := by decide +kernel
lemma range_230 : auditRange 230 50 = true := by decide +kernel
lemma range_280 : auditRange 280 50 = true := by decide +kernel
lemma range_330 : auditRange 330 50 = true := by decide +kernel
lemma range_380 : auditRange 380 50 = true := by decide +kernel
lemma range_430 : auditRange 430 50 = true := by decide +kernel
lemma range_480 : auditRange 480 50 = true := by decide +kernel
lemma range_530 : auditRange 530 50 = true := by decide +kernel
lemma range_580 : auditRange 580 50 = true := by decide +kernel
lemma range_630 : auditRange 630 50 = true := by decide +kernel
lemma range_680 : auditRange 680 50 = true := by decide +kernel
lemma range_730 : auditRange 730 50 = true := by decide +kernel
lemma range_780 : auditRange 780 50 = true := by decide +kernel
lemma range_830 : auditRange 830 50 = true := by decide +kernel
lemma range_880 : auditRange 880 50 = true := by decide +kernel
lemma range_930 : auditRange 930 50 = true := by decide +kernel
lemma range_980 : auditRange 980 20 = true := by decide +kernel

lemma audit_ok (hn : 30 ≤ n) (hu : n < 1000) : bill n ≤ rate n * n := by
  by_cases hh30 : n < 80
  · exact auditRange_ok 30 50 range_30 (by omega) (by omega)
  by_cases hh80 : n < 130
  · exact auditRange_ok 80 50 range_80 (by omega) (by omega)
  by_cases hh130 : n < 180
  · exact auditRange_ok 130 50 range_130 (by omega) (by omega)
  by_cases hh180 : n < 230
  · exact auditRange_ok 180 50 range_180 (by omega) (by omega)
  by_cases hh230 : n < 280
  · exact auditRange_ok 230 50 range_230 (by omega) (by omega)
  by_cases hh280 : n < 330
  · exact auditRange_ok 280 50 range_280 (by omega) (by omega)
  by_cases hh330 : n < 380
  · exact auditRange_ok 330 50 range_330 (by omega) (by omega)
  by_cases hh380 : n < 430
  · exact auditRange_ok 380 50 range_380 (by omega) (by omega)
  by_cases hh430 : n < 480
  · exact auditRange_ok 430 50 range_430 (by omega) (by omega)
  by_cases hh480 : n < 530
  · exact auditRange_ok 480 50 range_480 (by omega) (by omega)
  by_cases hh530 : n < 580
  · exact auditRange_ok 530 50 range_530 (by omega) (by omega)
  by_cases hh580 : n < 630
  · exact auditRange_ok 580 50 range_580 (by omega) (by omega)
  by_cases hh630 : n < 680
  · exact auditRange_ok 630 50 range_630 (by omega) (by omega)
  by_cases hh680 : n < 730
  · exact auditRange_ok 680 50 range_680 (by omega) (by omega)
  by_cases hh730 : n < 780
  · exact auditRange_ok 730 50 range_730 (by omega) (by omega)
  by_cases hh780 : n < 830
  · exact auditRange_ok 780 50 range_780 (by omega) (by omega)
  by_cases hh830 : n < 880
  · exact auditRange_ok 830 50 range_830 (by omega) (by omega)
  by_cases hh880 : n < 930
  · exact auditRange_ok 880 50 range_880 (by omega) (by omega)
  by_cases hh930 : n < 980
  · exact auditRange_ok 930 50 range_930 (by omega) (by omega)
  exact auditRange_ok 980 20 range_980 (by omega) (by omega)

lemma Factor.small_upper (h : Factor n G H) (hb : n < 1000) :
    1000 * log (cross G H) ≤ (rate n:ℝ)*n := by
  apply (h.small_bill hb).trans
  exact_mod_cast audit_ok h.thirty hb

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset Real
open scoped Classical

variable {n p k : ℕ} {G H : ℤ[X]}

def wght (p k : ℕ) := ∑ i ∈ range k, ((p:ℝ)^(2*i+1))⁻¹
def bonus (f : ℕ → ℝ) (p : ℕ) := max (f p) 0 * log p
def f1 (p : ℕ) := (p:ℝ)⁻¹ - 1/8
def f2 (p : ℕ) := (p:ℝ) / ((p:ℝ)^2-1) - 1/10

lemma Factor.wght_bound (h : Factor n G H) (hp : p ∈ (N n).primeFactors) :
    ((cross G H).factorization p:ℝ) ≤ ((n:ℝ)+1)*wght p (slots n p) := by
  apply (Nat.cast_le.mpr (h.fee_bound hp)).trans
  rw [Nat.cast_sum,wght,mul_sum]
  apply sum_le_sum
  intro i _
  have he := (Nat.cast_le.mpr (Nat.sub_le ((n+1)/p^(2*i+1)) 2) :
    (fee n p i:ℝ) ≤ ((↑((n+1)/p^(2*i+1):ℕ)):ℝ))
  apply he.trans
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,div_eq_mul_inv] using
    (Nat.cast_div_le (α := ℝ) (m := n+1) (n := p^(2*i+1)))

lemma wght_first (hp : 2 ≤ p) (k : ℕ) :
    wght p k ≤ (k:ℝ)/8 + max (f1 p) 0 := by
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  induction k with
  | zero => simp [wght]
  | succ k ih =>
    rw [wght,sum_range_succ,← wght,Nat.cast_succ]
    by_cases h0 : k = 0
    · subst k
      have hle := le_max_left (f1 p) 0
      unfold f1 at hle ⊢
      simp only [wght,range_zero,sum_empty,Nat.cast_zero,mul_zero,zero_add,pow_one]
      linarith
    have h8 : (8:ℝ) ≤ (p:ℝ)^(2*k+1) := by
      exact (show (8:ℝ) ≤ 2^3 by norm_num).trans
        ((pow_le_pow_left₀ (by norm_num) hp' 3).trans
          (pow_le_pow_right₀ (by linarith : 1 ≤ (p:ℝ)) (by omega)))
    have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8) h8
    rw [one_div,one_div] at hi
    linarith

lemma wght_second (hp : 2 ≤ p) (k : ℕ) : wght p k ≤ (p:ℝ)/((p:ℝ)^2-1) := by
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hden : 0 < (p:ℝ)^2-1 := by nlinarith
  induction k with
  | zero => simpa [wght] using (div_pos hp0 hden).le
  | succ k ih =>
    have he : wght p (k+1) = wght p k * ((p:ℝ)^2)⁻¹ + (p:ℝ)⁻¹ := by
      rw [wght,wght,sum_range_succ',sum_mul]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [show 2*(i+1)+1=2*i+1+2 by omega,pow_add,mul_inv]
      · simp
    rw [he]
    apply (add_le_add (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ ((p:ℝ)^2)⁻¹))
      (le_refl _)).trans
    exact le_of_eq (by field_simp; ring)

def few : Finset ℕ := {2,3,5,7}

lemma restrict_bonus (n : ℕ) (f : ℕ → ℝ) (hf : ∀ p : ℕ, 11 ≤ p → f p ≤ 0) :
    ∑ p ∈ (N n).primeFactors, bonus f p ≤ ∑ p ∈ few, bonus f p := by
  let S := (N n).primeFactors
  have he : ∑ p ∈ S ∩ few, bonus f p = ∑ p ∈ S, bonus f p := by
    apply sum_subset inter_subset_left
    intro p hp hn
    have hnp : p ∉ few := fun h => hn (mem_inter.mpr ⟨hp,h⟩)
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hu : 11 ≤ p := by
      by_contra! ht
      have hall : ∀ i : Fin 11, i.val.Prime → i.val ∈ few := by decide
      exact hnp (hall ⟨p,ht⟩ hpp)
    rw [bonus,max_eq_right (hf _ hu),zero_mul]
  rw [← he]
  apply sum_le_sum_of_subset_of_nonneg inter_subset_right
  intro p hp _
  have hle : 1 ≤ p := by simp [few] at hp; omega
  exact mul_nonneg (le_max_right _ _) (Real.log_nonneg (by exact_mod_cast hle))

lemma sum_bonus1 (n : ℕ) : ∑ p ∈ (N n).primeFactors, bonus f1 p ≤ 0.65 := by
  apply (restrict_bonus n f1 ?_).trans
  · norm_num [few,bonus,f1,max_def]
    linarith [log2hi,log3hi,log5hi,log7hi]
  · intro p hp
    have hp' : 11 ≤ (p:ℝ) := by exact_mod_cast hp
    rw [f1, sub_nonpos, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma sum_bonus2 (n : ℕ) : ∑ p ∈ (N n).primeFactors, bonus f2 p ≤ 0.96 := by
  apply (restrict_bonus n f2 ?_).trans
  · norm_num [few,bonus,f2,max_def]
    linarith [log2hi,log3hi,log5hi,log7hi]
  · intro p hp
    have hp' : 11 ≤ (p:ℝ) := by exact_mod_cast hp
    rw [f2, sub_nonpos,div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith

lemma Factor.wght_ln (h : Factor n G H) :
    log (cross G H) ≤ ((n:ℝ)+1) *
      ∑ p ∈ (N n).primeFactors, wght p (slots n p) * log p := by
  rw [h.log_cross, mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.wght_bound hp)
    (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos))

lemma Factor.upper_first (h : Factor n G H) :
    log (cross G H) ≤ ((n:ℝ)+1) * (log (N n)/16 + 0.65) := by
  have hn : 0 < n := by have := h.hn; omega
  apply h.wght_ln.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [log_primes (N_pos hn).ne' (Subset.refl (N n).primeFactors),sum_div]
  apply le_trans _ (add_le_add (le_refl _) (sum_bonus1 n))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hlog := Real.log_nonneg (by exact_mod_cast hpr.pos : (1:ℝ) ≤ p)
  have hs : 2*(slots n p:ℝ) ≤ (N n).factorization p := by
    exact_mod_cast (show 2*slots n p ≤ (N n).factorization p by unfold slots; omega)
  have hle := wght_first hpr.two_le (slots n p)
  rw [bonus]
  nlinarith

lemma Factor.split_cost (h : Factor n G H) (hp : p ∈ (N n).primeFactors)
    (hk : 0 < slots n p) :
    1 ≤ (((ct G).factorization p:ℝ)/2 + ((idx G).natAbs.factorization p:ℝ)) := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hmul : N n = ct G * (ct H * (n+1)) := by rw [← mul_assoc,h.ct_mul,N]
  by_cases hd : p ∣ ct H * (n+1)
  · have he := hpr.factorization_pos_of_dvd (h.idx_nz h.ct_two) (h.rad_dvd hpr hd)
    have he' : 1 ≤ ((idx G).natAbs.factorization p:ℝ) := by exact_mod_cast he
    exact he'.trans (le_add_of_nonneg_left (by positivity))
  have hb : ct H * (n+1) ≠ 0 := fun h0 => hd (by rw [h0];exact dvd_zero _)
  have ha : ct G ≠ 0 := by have := h.ct_two; omega
  rw [slots,hmul,Nat.factorization_mul ha hb, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hd,add_zero] at hk
  have he : (2:ℝ) ≤ (ct G).factorization p :=
    by exact_mod_cast (show 2 ≤ (ct G).factorization p by omega)
  exact (show 1 ≤ ((ct G).factorization p:ℝ)/2 by linarith).trans (le_add_of_nonneg_right
    (Nat.cast_nonneg _))

lemma Factor.upper_second (h : Factor n G H) :
    log (cross G H) ≤ ((n:ℝ)+1) *
      ((log (ct G)/2 + log (idx G).natAbs)/10 + 0.96) := by
  apply h.wght_ln.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ha : ct G ≠ 0 := by have := h.ct_two; omega
  have he := add_le_add (div_le_div_of_nonneg_right
      (log_primes_le ha (N n).primeFactors) (by norm_num : (0:ℝ) ≤ 2))
    (log_primes_le (h.idx_nz h.ct_two) (N n).primeFactors)
  apply le_trans _ (add_le_add (div_le_div_of_nonneg_right he
    (by norm_num : (0:ℝ) ≤ 10)) (sum_bonus2 n))
  rw [sum_div, ← sum_add_distrib,sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hlog := Real.log_nonneg (by exact_mod_cast hpr.pos : (1:ℝ) ≤ p)
  have ht : wght p (slots n p) ≤
      (((ct G).factorization p:ℝ)/2 + ((idx G).natAbs.factorization p:ℝ))/10 + max (f2 p) 0 := by
    rcases Nat.eq_zero_or_pos (slots n p) with hz | hk
    · rw [hz,wght,range_zero,sum_empty]
      exact add_nonneg (by positivity) (le_max_right _ _)
    have hu := le_max_left (f2 p) 0
    unfold f2 at hu ⊢
    linarith [wght_second hpr.two_le (slots n p),h.split_cost hp hk]
  rw [bonus]
  linarith [mul_le_mul_of_nonneg_right ht hlog]

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Real Polynomial Finset
open scoped Classical

variable {n : ℕ} {G H : ℤ[X]}

lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y + x/y - 1 := by
  have ht := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at ht
  linarith

lemma tangent_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x * y ≤ log y * y + x - y := by
  have ht := mul_le_mul_of_nonneg_right (tangent hx hy) hy.le
  rw [sub_mul,add_mul,div_mul_cancel₀ _ hy.ne',one_mul] at ht
  exact ht

lemma L_low (hn : 0 < n) : log n + 0.69 ≤ L n := by
  have h0 : 0 < (n:ℝ) := by positivity
  have ht := Real.log_le_log (show 0 < 2*(n:ℝ) by positivity)
    (show 2*(n:ℝ) ≤ 2*n+1 by linarith)
  rw [Real.log_mul (by norm_num) h0.ne'] at ht
  unfold L
  linarith [log2lo]

lemma L_high (hn : 0 < n) {ε : ℝ} (he : 1 ≤ ε*(2*(n:ℝ))) :
    L n ≤ log n + 0.694 + ε := by
  have h0 : 0 < (n:ℝ) := by positivity
  have ht := tangent_mul (show 0 < 2*(n:ℝ)+1 by positivity)
    (show 0 < 2*(n:ℝ) by positivity)
  rw [Real.log_mul (by norm_num) h0.ne'] at ht
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*(n:ℝ))
  unfold L
  nlinarith only [ht,he,mul_le_mul_of_nonneg_right log2hi.le h0.le]

lemma L_large (hn : 30 ≤ n) : L n ≤ log n + 0.711 := by
  have hr : 30 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith [L_high (by omega : 0 < n) (ε := 0.017) (by linarith)]

lemma L_gap (hn : 30 ≤ n) : L n ≤ log n + log (L n) := by
  have ht := log30lo.trans_le (Real.log_le_log (by norm_num)
    (show 30 ≤ (n:ℝ) by exact_mod_cast hn))
  have hs := L_low (by omega : 0 < n)
  have hz := log4p09lo.trans_le (Real.log_le_log (by norm_num)
    (show 4.09 ≤ L n by linarith))
  linarith [L_large hn]

lemma Factor.u_low (h : Factor n G H) : 1.6 ≤ log (ct G) := by
  exact log5lo.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast h.ct_five))

lemma endpoint_half {l : ℝ} (hl : 0 < l) (t : ℝ) :
    endpoint t l (l/2) = t/2 + log l/2 - 3*l/8 := by
  unfold endpoint
  field_simp
  ring

lemma chord {l t u x y a b : ℝ} (hl : 0 < l) (hx : x ≤ u) (hy : u ≤ y)
    (h1 : a*x+b < endpoint t l x) (h2 : a*y+b < endpoint t l y) :
    a*u+b < endpoint t l u := by
  unfold endpoint at *
  rw [div_mul_eq_mul_div, lt_div_iff₀ hl] at h1 h2 ⊢
  by_cases hc : 0 ≤ t+log l-3*(u+x)/2-a*l
  · nlinarith only [h1,mul_nonneg (sub_nonneg.mpr hx) hc]
  · have hv : t+log l-3*(u+y)/2-a*l ≤ 0 := by linarith
    nlinarith only [h2,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy) hv]

lemma cost_aux {x y hi B : ℝ} (hy : 0 < y) (hxy : y ≤ x)
    (hhi : log y < hi) (hb : (2*hi-2-0.69)*y + 1 ≤ (B*y-2)*y) (hb' : 2 ≤ B*y) :
    log x + log (x+1) - log 2 ≤ B*x := by
  have hx := hy.trans_le hxy
  apply le_of_mul_le_mul_right _ hy
  nlinarith only [tangent_mul hx hy,tangent_mul (show 0 < x+1 by positivity) hy,
    mul_le_mul_of_nonneg_right log2lo.le hy.le,mul_le_mul_of_nonneg_right hhi.le hy.le,
    mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hxy),hb]

lemma Factor.close_band (h : Factor n G H) (hd : G.natDegree ≤ H.natDegree)
    (hn : n < 1000) {y lo hi z k B b : ℝ}
    (hy : 0 < y) (hxy : y ≤ (n:ℝ)) (hlo : lo < log y) (hhi : log y < hi)
    (hyz : 0 < lo+0.69) (hz : z < log (lo+0.69)) (hr : (rate n:ℝ) = k)
    (hb : (2*hi-2-0.69)*y + 1 ≤ (B*y-2)*y) (hb' : 2 ≤ B*y)
    (hb0 : b = k/1000+B) (hb1 : 0 ≤ b) (hb2 : b ≤ 1.6)
    (h1 : b*(lo+0.711) < 1.6*(lo+z-2.4)) (h2 : b < lo/8+z/2-3*0.711/8) :
    False := by
  have h0 : 0 < n := by have := h.hn; omega
  have hl := L_pos h0
  have hu := h.small_upper hn
  rw [hr] at hu
  have hc : cost n (cross G H) ≤ b := by
    unfold cost
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),hb0]
    linarith only [hu,cost_aux hy hxy hhi hb hb']
  have ht := hlo.trans_le (Real.log_le_log hy hxy)
  have hz' := hz.trans_le (Real.log_le_log hyz (show lo+0.69 ≤ L n by
    linarith [L_low h0]))
  have hl' := L_large h.thirty
  have hp : 0*1.6+b < endpoint (log n) (L n) 1.6 := by
    unfold endpoint
    rw [div_mul_eq_mul_div,lt_div_iff₀ hl]
    nlinarith only [h1,hz',mul_le_mul_of_nonneg_left hl' hb1,
      mul_nonneg (sub_nonneg.mpr hb2) (sub_nonneg.mpr ht.le)]
  have hq : 0*(L n/2)+b < endpoint (log n) (L n) (L n/2) := by
    rw [endpoint_half hl]
    linarith only [hl',ht,hz',h2]
  have he := chord hl h.u_low (h.log_half hd).le hp hq
  linarith only [he,h.endpoint_le hd (L_gap h.thirty),hc]

lemma Factor.close_small (h : Factor n G H) (hd : G.natDegree ≤ H.natDegree)
    (hn : n < 1000) : False := by
  have hs := h.thirty
  by_cases hh30 : n < 60
  · apply h.close_band hd hn (y := 30) (z := 1.4) (k := 641) (B := 0.206) (b := 0.847)
      (by norm_num) (by exact_mod_cast (show 30 ≤ n by omega)) log30lo log30hi
      (by norm_num) (by convert log4p09lo using 1; norm_num)
      (by have hr : rate n = 641 := by unfold rate; split_ifs; omega
          exact_mod_cast hr) <;> norm_num
  by_cases hh60 : n < 99
  · apply h.close_band hd hn (y := 60) (z := 1.56) (k := 760) (B := 0.126) (b := 0.886)
      (by norm_num) (by exact_mod_cast (show 60 ≤ n by omega)) log60lo log60hi
      (by norm_num) (by convert log4p78lo using 1; norm_num)
      (by have hr : rate n = 760 := by unfold rate; split_ifs; omega
          exact_mod_cast hr) <;> norm_num
  by_cases hh99 : n < 181
  · apply h.close_band hd hn (y := 99) (z := 1.66) (k := 980) (B := 0.087) (b := 1.067)
      (by norm_num) (by exact_mod_cast (show 99 ≤ n by omega)) log99lo log99hi
      (by norm_num) (by convert log5p28lo using 1; norm_num)
      (by have hr : rate n = 980 := by unfold rate; split_ifs; omega
          exact_mod_cast hr) <;> norm_num
  by_cases hh181 : n < 501
  · apply h.close_band hd hn (y := 181) (z := 1.77) (k := 1090) (B := 0.054) (b := 1.144)
      (by norm_num) (by exact_mod_cast (show 181 ≤ n by omega)) log181lo log181hi
      (by norm_num) (by convert log5p88lo using 1; norm_num)
      (by have hr : rate n = 1090 := by unfold rate; split_ifs; omega
          exact_mod_cast hr) <;> norm_num
  · apply h.close_band hd hn (y := 501) (z := 1.93) (k := 1217) (B := 0.024) (b := 1.241)
      (by norm_num) (by exact_mod_cast (show 501 ≤ n by omega)) log501lo log501hi
      (by norm_num) (by convert log6p9lo using 1; norm_num)
      (by have hr : rate n = 1217 := by unfold rate; split_ifs; omega
          exact_mod_cast hr) <;> norm_num
end ShortSeries
end

noncomputable section
namespace ShortSeries
open Real Polynomial Finset
open scoped Classical

variable {n : ℕ} {G H : ℤ[X]}

lemma log_next (hn : 1000 ≤ n) : log ((n:ℝ)+1) ≤ log n + 0.001 := by
  have hr : 1000 ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  apply le_of_mul_le_mul_right _ h0
  linarith [tangent_mul (show 0 < (n:ℝ)+1 by positivity) h0]

lemma log_tiny (hn : 1000 ≤ n) : log n ≤ 0.007*(n:ℝ) := by
  have hr : 1000 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith [tangent (show 0 < (n:ℝ) by linarith) (show (0:ℝ) < 1000 by norm_num),log1000hi]

lemma Factor.big_first (h : Factor n G H) (hn : 1000 ≤ n) :
    cost n (cross G H) ≤ log n/8 + 0.67 := by
  have hr : 1000 ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  have hu := h.upper_first
  unfold N at hu
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Real.log_mul h0.ne' (by positivity)] at hu
  unfold cost
  rw [div_le_iff₀ h0]
  nlinarith only [hu,log_tiny hn,log2lo,log_next hn,hr,
    mul_le_mul_of_nonneg_left (log_next hn) h0.le]

lemma Factor.big_second (h : Factor n G H) (hn : 1000 ≤ n) :
    cost n (cross G H) ≤ log (ct G)/5 + 1.03 := by
  have hr : 1000 ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  have hc : 0 < (ct G:ℝ) := by exact_mod_cast (show 0 < ct G by have := h.ct_five; omega)
  have hu : 0 < log (ct G) := by linarith [h.u_low]
  have ha : 0 < ((idx G).natAbs:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (h.idx_nz h.ct_two)
  have hJ := Real.log_le_log ha (h.idx_sharp hn).le
  rw [Real.log_mul (by positivity) hu.ne',Real.log_mul (by norm_num) hc.ne',
    show (21:ℝ)/10=2.1 by norm_num] at hJ
  have hB : log (idx G).natAbs ≤ 1.5*log (ct G) + 0.45 := by
    linarith only [hJ,tangent hu (show (0:ℝ)<2 by norm_num),log2p1hi,log2hi]
  have hU : log (ct G) ≤ log n := by
    apply Real.log_le_log hc
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < n) (dvd_of_mul_right_eq _ h.ct_mul)
  unfold cost
  rw [div_le_iff₀ h0]
  nlinarith only [h.upper_second,hB,mul_le_mul_of_nonneg_left hB h0.le,
    log_tiny hn,log2lo,log_next hn,hr,hU]

lemma incompatible {t l u c : ℝ} (ht : 6.9 ≤ t) (hl : 0 < l) (hl' : l ≤ t+0.7)
    (hz : 2 ≤ log l) (hu : 1.6 ≤ u) (hu' : u ≤ l/2)
    (h1 : c ≤ t/8+0.67) (h2 : c ≤ u/5+1.03) (he : endpoint t l u ≤ c) :
    False := by
  let v := 0.625*t-1.8
  have hv : 1.6 ≤ v := by unfold v; linarith
  have hA : (1/5)*1.6+1.03 < endpoint t l 1.6 := by
    unfold endpoint
    rw [div_mul_eq_mul_div 1.6 l,lt_div_iff₀ hl]
    linarith
  have hB : t/8+0.67 < endpoint t l (l/2) := by
    rw [endpoint_half hl]
    linarith
  by_cases hw : l/2 ≤ v
  · have hB' : (1/5)*(l/2)+1.03 < endpoint t l (l/2) := by
      unfold v at hw
      linarith
    linarith only [chord hl hu hu' hA hB',he,h2]
  have h18 : t ≤ 18 := by unfold v at hw; linarith
  have hC : t/8+0.67 < endpoint t l v := by
    unfold endpoint
    rw [div_mul_eq_mul_div,lt_div_iff₀ hl]
    have hD : (t/8+0.67)*(t+0.7) < v*(t+2-3*v/2) := by
      unfold v
      nlinarith only [ht,h18,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h18)]
    nlinarith only [hD,mul_le_mul_of_nonneg_left hz (show 0 ≤ v by linarith),
      mul_le_mul_of_nonneg_left hl' (show 0 ≤ t/8+0.67 by linarith)]
  rcases le_total u v with hu₁|hu₂
  · have hC' : (1/5)*v+1.03 < endpoint t l v := by unfold v at *; linarith
    linarith only [chord hl hu hu₁ hA hC',he,h2]
  · have hC' : 0*v+(t/8+0.67) < endpoint t l v := by simpa using hC
    have hB' : 0*(l/2)+(t/8+0.67) < endpoint t l (l/2) := by simpa using hB
    linarith only [chord hl hu₂ hu' hC' hB',he,h1]

lemma Factor.close (h : Factor n G H) (hd : G.natDegree ≤ H.natDegree) : False := by
  by_cases hn : n < 1000
  · exact h.close_small hd hn
  have hn' := le_of_not_gt hn
  have h0 : 0 < n := by omega
  have hr : 1000 ≤ (n:ℝ) := by exact_mod_cast hn'
  have ht := log1000lo.trans_le (Real.log_le_log (by norm_num) hr)
  have hL : L n ≤ log n + 0.7 := by
    linarith [L_high h0 (ε := 0.006) (by linarith)]
  have hz := log7p59lo.trans_le (Real.log_le_log (by norm_num)
    (show 7.59 ≤ L n by linarith [L_low h0]))
  exact incompatible ht.le (L_pos h0) hL hz.le h.u_low (h.log_half hd).le
    (h.big_first hn') (h.big_second hn') (h.endpoint_le hd (L_gap h.thirty))

lemma noFactor (h : Factor n G H) : False := by
  rcases le_total G.natDegree H.natDegree with hd|hd
  · exact h.close hd
  · exact h.swap.close hd

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset
open scoped Classical

def series (n : ℕ) : ℤ[X] :=
  ∑ k ∈ range (n + 1), C (k + 1 : ℤ) * X ^ k

lemma series_coeff (n i : ℕ) :
    (series n).coeff i = if i ≤ n then (i:ℤ)+1 else 0 := by
  unfold series
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,mem_range,Nat.lt_succ_iff]

lemma series_deg (n : ℕ) : (series n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [series_coeff,ite_eq_right (not_le.mpr hi)]
  · rw [series_coeff,ite_eq_left le_rfl]
    omega

lemma rev_coeff (n i : ℕ) :
    (series n).reverse.coeff i = if i ≤ n then (n:ℤ)+1-i else 0 := by
  rw [coeff_reverse,series_deg,series_coeff]
  by_cases hi : i ≤ n
  · rw [revAt_le hi,ite_eq_left (Nat.sub_le _ _),ite_eq_left hi]
    omega
  · rw [revAt_eq_self_of_lt (lt_of_not_ge hi),ite_eq_right hi,ite_eq_right hi]

lemma rev_deg (n : ℕ) : (series n).reverse.natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (reverse_natDegree_le _).trans_eq (series_deg n)
  · rw [rev_coeff,ite_eq_left le_rfl]
    omega

lemma rev_monic (n : ℕ) : (series n).reverse.Monic := by
  rw [Monic,leadingCoeff,rev_deg,rev_coeff,ite_eq_left le_rfl]
  omega

lemma rev_eq (n : ℕ) : tri ℤ (n+1) = (X-C 1)^2 * (series n).reverse := by
  have hex (p : ℤ[X]) : (X-C 1)^2 * p = X^2 * p - C 2 * (X * p) + p := by
    simp only [map_one,map_ofNat]
    ring
  rw [hex]
  ext i
  rw [tri,coeff_add,coeff_add,coeff_sub,coeff_sub,coeff_X_pow,coeff_C_mul_X,coeff_C,
    coeff_X_pow_mul',coeff_C_mul,show (X:ℤ[X])*(series n).reverse =
      X^1 * (series n).reverse by rw [pow_one],coeff_X_pow_mul',rev_coeff,rev_coeff,rev_coeff]
  split_ifs <;> omega

lemma reverse_base_unit {p : ℚ[X]} (hp : p.coeff 0 ≠ 0) (hr : IsUnit p.reverse) :
    IsUnit p := by
  have h0 : p ≠ 0 := by intro he; simp [he] at hp
  have hdeg := natDegree_eq_zero_of_isUnit hr
  rw [reverse_natDegree,natTrailingDegree_eq_zero.mpr (.inr hp),Nat.sub_zero] at hdeg
  rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree h0,hdeg]
  rfl

lemma irreducible_of_rev {p : ℚ[X]} (hp : p.coeff 0 ≠ 0) (hr : Irreducible p.reverse) :
    Irreducible p := by
  refine ⟨fun hu => ?_,fun a b ha => ?_⟩
  · apply hr.not_isUnit
    rw [eq_C_of_degree_eq_zero (degree_eq_zero_of_isUnit hu),reverse_C]
    rwa [← eq_C_of_degree_eq_zero (degree_eq_zero_of_isUnit hu)]
  · rw [ha] at hp hr
    rw [reverse_mul_of_domain] at hr
    have h0 : constantCoeff a * constantCoeff b ≠ 0 := by
      rw [← map_mul]
      exact hp
    have h' := mul_ne_zero_iff.mp h0
    exact (hr.isUnit_or_isUnit rfl).imp (reverse_base_unit h'.1) (reverse_base_unit h'.2)

lemma series_irr (nofac : ∀ {n : ℕ} {G H : ℤ[X]}, Factor n G H → False)
    (n : ℕ) (hn : 1 ≤ n) : Irreducible ((series n).map (Int.castRingHom ℚ)) := by
  have hm := rev_monic n
  have hnd : (series n).reverse ≠ 1 := hm.natDegree_pos.mp (by rw [rev_deg]; omega)
  have hir : Irreducible (series n).reverse := by
    rw [irreducible_of_monic hm hnd]
    intro G H hG hH hf
    by_cases hg : G = 1
    · exact Or.inl hg
    by_cases hh : H = 1
    · exact Or.inr hh
    exact False.elim (nofac (n := n+1) (G := G) (H := H)
      ⟨by omega,hG,hH,hG.natDegree_pos.mpr hg,hH.natDegree_pos.mpr hh,by rw [hf,rev_eq]⟩)
  apply irreducible_of_rev
  · simp [coeff_map,series_coeff]
  · have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
    unfold reverse
    rw [natDegree_map_eq_of_injective hinj,reflect_map]
    exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hir

end ShortSeries
end

theorem Conjectures.Oeis.A217785Goal3 : (
by
  classical
  exact
    let polyS (n : ℕ) : Polynomial ℤ :=
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (k + 1 : ℤ) * Polynomial.X ^ k
    ∀ n : ℕ, 1 ≤ n → Irreducible (Polynomial.map (Int.castRingHom ℚ) (polyS n))
) := by
  exact ShortSeries.series_irr ShortSeries.noFactor
