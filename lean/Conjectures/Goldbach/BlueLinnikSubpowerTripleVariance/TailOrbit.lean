import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.TableHeadBound
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrbitHead
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrbitControl
import Mathlib
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrbitDivisors

/- AliasTailReduction -/
section

/-! Even moments under reduction of the modulus.
The period formula and character normalization follow AliasRam, the
expansion uses the method of AliasTailJCount and the period input is
GoldbachLiLiuResidueLimits in Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8. -/

noncomputable section
namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GoldbachLiLiuResidueLimits
open scoped ComplexConjugate

private theorem repeat_sum {R : Type*} [CommSemiring R] {q : ℕ} (F : ZMod q → R) (k : ℕ) :
    (∑ l ∈ range (tailOrder q * k), F (2^l)) =
      (k:R) * (∑ l ∈ range (tailOrder q), F (2^l)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    have he : (2 : ZMod q) ^ (tailOrder q * k) = 1 := by
      rw [pow_mul, tailOrder, pow_orderOf_eq_one, one_pow]
    exact sum_congr rfl fun l _ => by rw [pow_add, he, one_mul]

private def hits (q h a b : ℕ) : ℝ :=
  ∑ l ∈ range h, if (a:ZMod q) = b + 2^l then (1:ℝ) else 0

private theorem hits_compare {p q : ℕ} (hp : Odd p) (h : p ∣ q) (a b : ℕ) :
    hits q (tailOrder q) a b ≤ hits p (tailOrder p) a b := by
  have hnn : 0 ≤ hits p (tailOrder p) a b :=
    sum_nonneg fun _ _ => by split <;> norm_num
  unfold hits
  by_cases he : ∃ l ∈ range (tailOrder q), (a:ZMod q) = b + 2^l
  · obtain ⟨l, hl, he⟩ := he
    rw [sum_eq_single_of_mem l hl, ite_eq_left he]
    · have ha := congrArg (ZMod.castHom h (ZMod p)) he
      simp only [map_add, map_pow, map_ofNat, map_natCast] at ha
      have hm : l % tailOrder p ∈ range (tailOrder p) :=
        mem_range.mpr (Nat.mod_lt _ (tailOrder_pos hp))
      refine le_trans ?_ (single_le_sum (f := fun s =>
        if (a:ZMod p) = b + 2^s then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) hm)
      rw [tailOrder, pow_mod_orderOf, ite_eq_left ha]
    · intro x hb hbl
      apply ite_eq_right
      intro heb
      apply hbl
      exact pow_injOn_Iio_orderOf (x := (2:ZMod q)) (mem_range.mp hb) (mem_range.mp hl)
        (add_left_cancel (heb.symm.trans he))
  · push Not at he
    rw [sum_eq_zero (fun l hl => ite_eq_right (he l hl))]
    exact hnn

private theorem hits_mul {p q : ℕ} (hp : Odd p) (h : p ∣ q) (a b : ℕ) :
    (tailOrder q : ℝ) * hits q (tailOrder q) a b ≤
      (tailOrder p : ℝ) * hits p (tailOrder q) a b := by
  obtain ⟨m, hm⟩ := tailOrder_dvd h
  have hs : hits p (tailOrder q) a b = (m:ℝ) * hits p (tailOrder p) a b := by
    rw [hm]
    exact repeat_sum (fun z : ZMod p =>
      if (a:ZMod p) = b + z then (1:ℝ) else 0) m
  rw [hs, ← mul_assoc, ← Nat.cast_mul, ← hm]
  exact mul_le_mul_of_nonneg_left (hits_compare hp h a b) (by positivity)

private def osum {q : ℕ} [NeZero q] (h : ℕ) (a : ZMod q) : ℂ :=
  ∑ k ∈ range h, ZMod.stdAddChar (a * 2^k)

private theorem odd_sum {q h : ℕ} [NeZero q] (ho : Odd q) (hh : tailOrder q ∣ h)
    (hh' : 0 < h) (a : ℕ) :
    oddOrbitLimit q a = osum h (a : ZMod q) / (h : ℂ) := by
  let F (k : ℕ) := ZMod.stdAddChar ((a : ZMod q)*2^k)
  have he : F (tailOrder q) = F 0 := by
    unfold F
    rw [tailOrder, pow_orderOf_eq_one, pow_zero]
  have hs := sum_range_succ' F (tailOrder q)
  rw [sum_range_succ, he] at hs
  rw [AliasPack.odd_eq_period ho (h := tailOrder q) rfl, ← add_right_cancel hs]
  obtain ⟨m, hm⟩ := hh
  have hm' : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm; omega
  have he' : osum h (a : ZMod q) = (m:ℂ) * ∑ k ∈ range (tailOrder q), F k := by
    rw [hm]
    exact repeat_sum (fun z : ZMod q => ZMod.stdAddChar ((a : ZMod q)*z)) m
  rw [he', hm, Nat.cast_mul, mul_comm (tailOrder q:ℂ), mul_div_mul_left _ _ (show (m:ℂ) ≠ 0 by exact_mod_cast hm'.ne')]

private def strings (j h : ℕ) : Finset (Fin j → ℕ) :=
  Fintype.piFinset (fun _ => range h)

private def freq {j : ℕ} (s : Fin j → ℕ) : ℕ := ∑ i, 2^(s i)

private theorem freq_sum {q : ℕ} [NeZero q] (a : ZMod q) (j h : ℕ) :
    osum h a ^ j = ∑ s ∈ strings j h, ZMod.stdAddChar (a * (freq s : ZMod q)) := by
  rw [osum, sum_pow']
  refine sum_congr rfl fun s _ => ?_
  rw [freq, Nat.cast_sum, mul_sum]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  induction (univ : Finset (Fin j)) using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

private theorem char_sum {q : ℕ} [NeZero q] (x y l : ℕ) :
    (∑ a : ZMod q, ZMod.stdAddChar (a * (x:ZMod q)) *
        conj (ZMod.stdAddChar (a * (y:ZMod q)) * ZMod.stdAddChar (a * 2^l))) =
      (q:ℂ) * if (x:ZMod q) = y + 2^l then 1 else 0 := by
  simp_rw [← AddChar.map_add_eq_mul, ← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_add, ← mul_sub]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  simp only [sub_eq_zero]
  split <;> simp

private theorem norm_osum {q : ℕ} [NeZero q] (h j : ℕ) (a : ZMod q) :
    ((‖osum h a‖^(2*(j+1)) : ℝ):ℂ) =
      ∑ s ∈ strings (j+1) h, ∑ t ∈ strings j h, ∑ l ∈ range h,
        ZMod.stdAddChar (a * (freq s : ZMod q)) *
        conj (ZMod.stdAddChar (a * (freq t : ZMod q)) * ZMod.stdAddChar (a * 2^l)) := by
  rw [Nat.mul_comm 2, pow_mul, ← norm_pow, Complex.sq_norm, ← Complex.mul_conj]
  conv => lhs; rhs; arg 2; rw [pow_succ]
  rw [freq_sum, freq_sum, osum]
  simp_rw [sum_mul_sum, map_sum, sum_mul, mul_sum]

private theorem osum_moment {q : ℕ} [NeZero q] (h j : ℕ) :
    (∑ a : ZMod q, ‖osum h a‖ ^ (2*(j+1))) = (q:ℝ) *
      ∑ s ∈ strings (j+1) h, ∑ t ∈ strings j h, hits q h (freq s) (freq t) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [norm_osum, hits, Complex.ofReal_sum, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => char_sum _ _ l

private theorem raw_moment {q h : ℕ} (ho : Odd q) (hh : tailOrder q ∣ h)
    (hh' : 0 < h) (j : ℕ) :
    AliasPack.raw q (j+1) / q =
      (∑ s ∈ strings (j+1) h, ∑ t ∈ strings j h, hits q h (freq s) (freq t)) /
        (h:ℝ)^(2*(j+1)) := by
  let : NeZero q := ⟨ho.pos.ne'⟩
  have hsum : (∑ a ∈ range q, ‖osum h (a:ZMod q)‖ ^ (2*(j+1))) =
      ∑ a : ZMod q, ‖osum h a‖ ^ (2*(j+1)) := by
    refine sum_bij (fun a _ => (a : ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb h
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),
        ZMod.val_natCast_of_lt (mem_range.mp hb)] using congrArg ZMod.val h
    · intro a _
      exact ⟨a.val, mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
  unfold AliasPack.raw
  simp_rw [odd_sum ho hh hh', norm_div, Complex.norm_natCast, div_pow]
  rw [← sum_div, hsum, osum_moment]
  have hq := ho.pos
  field_simp

theorem tail_raw_reduction_pow {q p : ℕ} (ho : Odd q) (h : p ∣ q) (j : ℕ) :
    (tailOrder q : ℝ) * (AliasPack.raw q (j+1) / q) ≤
      (tailOrder p : ℝ) * (AliasPack.raw p (j+1) / p) := by
  have hp := ho.of_dvd_nat h
  have hh := tailOrder_pos ho
  rw [raw_moment ho (dvd_refl _) hh, raw_moment hp (tailOrder_dvd h) hh,
    ← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp_rw [mul_sum]
  exact sum_le_sum fun s _ => sum_le_sum fun t _ => hits_mul hp h (freq s) (freq t)

theorem tail_raw_reduction {q p : ℕ} (ho : Odd q) (h : p ∣ q) :
    (tailOrder q : ℝ) * (AliasPack.raw q 2 / q) ≤
      (tailOrder p : ℝ) * (AliasPack.raw p 2 / p) :=
  tail_raw_reduction_pow ho h 1

theorem tail_raw_reduction_three {q p : ℕ} (ho : Odd q) (h : p ∣ q) :
    (tailOrder q : ℝ) * (AliasPack.raw q 3 / q) ≤
      (tailOrder p : ℝ) * (AliasPack.raw p 3 / p) :=
  tail_raw_reduction_pow ho h 2

end GBLin.Alias

end

end

/- AliasTailGain -/
section

/-! A prime factor gives an improved fourth and sixth moment estimate. -/

noncomputable section
namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GoldbachLiLiuResidueLimits

def tailGain (f p : ℕ) : ℝ := min 1 ((f:ℝ) / p + p / (f:ℝ)^2)

def tailCost (u p : ℕ) : ℝ :=
  tailWeight u * (tailWeight p * (0.00035 + 4.735 * tailGain (tailOrder p) p) /
    (Nat.lcm (tailOrder p) (tailOrder u) : ℝ))

theorem tailCost_nonneg (u p : ℕ) : 0 ≤ tailCost u p := by
  have hp := tailWeight_nonneg p
  have hu := tailWeight_nonneg u
  unfold tailCost tailGain
  positivity

private theorem prim_le_raw (q j : ℕ) : AliasPack.prim q j ≤ AliasPack.raw q j :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

theorem tailMoment_mono {j k : ℕ} (q : ℕ) (h : j ≤ k) :
    tailMoment q k ≤ tailMoment q j := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun a _ => ?_) (sq_nonneg _)
  exact pow_le_pow_of_le_one (norm_nonneg _) (oddOrbitLimit_stationary q a).1
    (Nat.mul_le_mul_left _ h)

theorem tailMoment_first {q : ℕ} (ho : Odd q) :
    tailMoment q 1 ≤ tailWeight q / tailOrder q := by
  have hb := prim_le_raw q 1
  rw [AliasPack.raw_one ho (h := tailOrder q) rfl] at hb
  rw [tailMoment, tailWeight, div_right_comm]
  exact div_le_div_of_nonneg_right hb (sq_nonneg _)

private theorem prime_raw {p : ℕ} (ho : Odd p) (hp : p.Prime) :
    (tailOrder p : ℝ) * (AliasPack.raw p 2 / p) ≤
      (tailOrder p : ℝ) / p + p / (tailOrder p : ℝ)^2 := by
  have h₁ : AliasPack.prim 1 2 = 1 := by
    have he : openNumerators 1 = {0} := by decide
    simp [AliasPack.prim, he, oddOrbitLimit_one]
  rw [AliasPack.raw_eq_sum ho, hp.divisors, sum_pair hp.ne_one.symm, h₁]
  have hpp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have ht : (0:ℝ) < tailOrder p := by exact_mod_cast tailOrder_pos ho
  calc
    _ ≤ (tailOrder p : ℝ) * ((1 + (p / (tailOrder p:ℝ) *
          (p / (tailOrder p:ℝ)^2)^1)) / p) := by
        gcongr
        exact AliasPack.prim_bound ho rfl 1
    _ = _ := by field_simp

theorem tailMoment_gain {p q : ℕ} (ho : Odd q) (hp : p.Prime) (h : p ∣ q) :
    tailMoment q 2 ≤ tailWeight q / tailOrder q * tailGain (tailOrder p) p := by
  have hq : (0:ℝ) < q := by exact_mod_cast ho.pos
  have ht : (0:ℝ) < tailOrder q := by exact_mod_cast tailOrder_pos ho
  have hw := div_nonneg (tailWeight_nonneg q) ht.le
  rw [tailGain, mul_min_of_nonneg _ _ hw, mul_one]
  refine le_min ((tailMoment_mono q (by decide : 1 ≤ 2)).trans (tailMoment_first ho)) ?_
  have he := (tail_raw_reduction ho h).trans (prime_raw (ho.of_dvd_nat h) hp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hw)
  calc
    _ ≤ AliasPack.raw q 2 / (q.totient:ℝ)^2 :=
        div_le_div_of_nonneg_right (prim_le_raw q 2) (sq_nonneg _)
    _ = _ := by
      unfold tailWeight
      have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr ho.pos
      field_simp

theorem tail_g_gain {u p : ℕ} (ho : Odd (p*u)) (hp : p.Prime) (hc : p.Coprime u) :
    AliasPack.g (p*u) ≤ tailCost u p := by
  let q := p*u
  have h1 := tailMoment_first ho
  have h2 := tailMoment_gain ho hp (dvd_mul_right p u)
  have h3 := tailMoment_mono (p*u) (by decide : 2 ≤ 3)
  calc
    _ = 0.00035 * tailMoment q 1 + 0.235 * tailMoment q 2 + 4.5 * tailMoment q 3 := by
      unfold q tailMoment AliasPack.g
      ring
    _ ≤ tailWeight q / tailOrder q * (0.00035 + 4.735 * tailGain (tailOrder p) p) := by
      unfold q
      linarith only [h1, h2, h3]
    _ = _ := by
      rw [show q = p*u from rfl, tailOrder_mul hc, tailWeight_mul hc, tailCost]
      ring

end GBLin.Alias

end

end

/- AliasTailEven -/
section

/-! At even order 2h a prime divides the smaller factor 2^h+1.
Pairing odd and even multiples retains the improvement after summation. -/

noncomputable section
namespace GBLin.Alias
open Finset

def tailDiscount (f : ℕ) : ℝ := if Even f then 0.521 else 1

private theorem prod_cost {S : Finset ℕ} {f : ℕ}
    (hS : ∀ p ∈ S, 30000000 < p) (hn : (∏ p ∈ S, p) ≤ 2^f) :
    99 * S.card ≤ 4 * f := by
  have hl : 30000000 ^ S.card ≤ 2^f :=
    (pow_card_le_prod S id 30000000 (fun p hp => (hS p hp).le)).trans hn
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  calc
    _ = (2^99)^S.card := pow_mul _ _ _
    _ ≤ (30000000^4)^S.card := Nat.pow_le_pow_left (by decide) _
    _ = (30000000^S.card)^4 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (2^f)^4 := Nat.pow_le_pow_left hl _
    _ = 2^(4*f) := by rw [← pow_mul, Nat.mul_comm]

private theorem even_factor {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (he : tailOrder p = k+k) : p ∣ 2^k+1 := by
  have hn : ¬ p ∣ 2^k-1 := by
    intro h
    have hd := (tailOrder_dvd_iff p k).mpr h
    rw [he] at hd
    exact (not_le.mpr (by omega)) (Nat.le_of_dvd hk hd)
  have hm : p ∣ 2^(k+k)-1 := (tailOrder_dvd_iff p _).mp (dvd_of_eq he)
  have hpow : 1 ≤ (2:ℕ)^k := one_le_pow₀ (by decide)
  have ha : 2^(k+k)-1 = ((2:ℕ)^k-1)*(2^k+1) := by
    rw [pow_add, Nat.sub_mul, mul_add, mul_one, one_mul]
    have := Nat.mul_le_mul_right (2^k) hpow
    omega
  rw [ha] at hm
  exact (hp.dvd_mul.mp hm).resolve_left hn

theorem discounted_count (S : Finset ℕ) (f : ℕ) (hf : 0 < f)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ 30000000 < p ∧ tailOrder p = f) :
    99 * (S.card:ℝ) ≤ 4 * f * tailDiscount f := by
  have hL (p) (hp : p ∈ S) := (hS p hp).2.1
  have hprod (m : ℕ) (hm : 0 < m) (hd : ∀ p ∈ S, p ∣ m) : (∏ p ∈ S, p) ≤ m := by
    exact Nat.le_of_dvd hm (prod_primes_dvd _ (fun p hp => (hS p hp).1.prime) hd)
  unfold tailDiscount
  split_ifs with h
  · obtain ⟨k,rfl⟩ := h
    have hp : 0 < k := by omega
    have hn : (∏ p ∈ S, p) ≤ 2^(k+1) := by
      refine le_trans (hprod (2^k+1) (by positivity) fun p hp' =>
        even_factor (hS p hp').1 hp (hS p hp').2.2) ?_
      rw [pow_succ]
      have : 1 ≤ (2:ℕ)^k := one_le_pow₀ (by decide)
      omega
    have h' := prod_cost hL hn
    have hx : 1000 * (99 * S.card) ≤ 521 * (4 * (k+k)) := by
      by_cases hz : S.card = 0
      · simp [hz]
      have hk : 24 ≤ k := by omega
      omega
    have hx' : (1000:ℝ) * (99 * S.card) ≤ 521 * (4 * ((k+k:ℕ):ℝ)) := by exact_mod_cast hx
    linarith only [hx']
  · rw [mul_one]
    have hn : (∏ p ∈ S, p) ≤ 2^f := by
      have hpos : 0 < 2^f - (1:ℕ) := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hf.ne')
      exact (hprod _ hpos fun p hp => (tailOrder_dvd_iff p f).mp
        (dvd_of_eq (hS p hp).2.2)).trans (Nat.sub_le _ _)
    exact_mod_cast prod_cost hL hn

end GBLin.Alias

end

end

/- AliasTailEnvelope -/
section

/-! Uniform estimates over the primes of a given order and the
summatory estimate for the resulting decreasing envelope. -/

noncomputable section
namespace GBLin.Alias
open Finset

def tailCut (f : ℕ) : ℝ := 150000/30000000 + min 1 (30000000 / (f:ℝ)^2)
def tailEnvelope (f : ℕ) : ℝ := 0.00035 + 4.735 * tailCut f

theorem tailEnvelope_nonneg (f : ℕ) : 0 ≤ tailEnvelope f := by
  unfold tailEnvelope tailCut
  positivity

theorem tailEnvelope_anti {i j : ℕ} (hi : 0 < i) (h : i ≤ j) :
    tailEnvelope j ≤ tailEnvelope i := by
  unfold tailEnvelope tailCut
  gcongr

private theorem gain_cut {f p : ℕ} (hp : 30000000 < p) (hf : 0 < f)
    (hd : f ≤ 150000) :
    tailGain f p / p ≤ tailCut f / 30000000 := by
  have hp' : (30000000:ℝ) < p := by exact_mod_cast hp
  have hp₀ : (0:ℝ) < p := by linarith
  have hf' : (f:ℝ) ≤ 150000 := by exact_mod_cast hd
  unfold tailGain tailCut
  rw [add_div, ← min_div_div_right (show (0:ℝ) ≤ 30000000 by norm_num),
    ← min_add_add_left]
  refine le_min ?_ ?_
  · calc
      _ ≤ (1:ℝ) / p := div_le_div_of_nonneg_right (min_le_left ..) hp₀.le
      _ ≤ 1 / 30000000 := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by norm_num)
  · calc
      _ ≤ ((f:ℝ)/p + p/(f:ℝ)^2)/p :=
          div_le_div_of_nonneg_right (min_le_right ..) hp₀.le
      _ = (f:ℝ)/p/p + 1/(f:ℝ)^2 := by field_simp
      _ ≤ (150000:ℝ)/30000000/30000000 + 1/(f:ℝ)^2 := by gcongr
      _ = _ := by ring

def tailDiscounted (f : ℕ) : ℝ := tailDiscount f * tailEnvelope f

theorem tail_prime_cost (S : Finset ℕ) (f : ℕ) (hf : 0 < f) (hd : f ≤ 150000)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ 30000000 < p ∧ tailOrder p = f) :
    (∑ p ∈ S, tailWeight p * (0.00035 + 4.735 * tailGain f p)) ≤
      (0.04041/30000000) * f * tailDiscounted f := by
  have hc := discounted_count S f hf hS
  have hh : 0 ≤ (f:ℝ) * tailDiscount f := by
    unfold tailDiscount
    split <;> positivity
  calc
    _ ≤ ∑ _p ∈ S, 1.000001 / 30000000 * tailEnvelope f := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp₁,hp₂,-⟩ := hS p hp
      have hp₃ : (30000000:ℝ) < p := by exact_mod_cast hp₂
      have hm := gain_cut hp₂ hf hd
      have hn : (1:ℝ) / p ≤ 1 / 30000000 := by gcongr
      calc
        _ ≤ 1.000001 / p * (0.00035 + 4.735 * tailGain f p) :=
          mul_le_mul_of_nonneg_right (tail_large_prime hp₁ hp₂)
            (by unfold tailGain; positivity)
        _ ≤ _ := by
          unfold tailEnvelope
          linear_combination (1.000001 * 4.735) * hm + (1.000001 * 0.00035) * hn
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, tailDiscounted, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (tailEnvelope_nonneg f)
      linarith only [hh,hc]

private theorem sum_min :
    (∑ i ∈ range 150000, min 1 (30000000 / ((i:ℝ)+1)^2)) ≤ 5500 + 30000000/5500 := by
  rw [show (150000:ℕ) = 5500 + 144500 from rfl, sum_range_add]
  refine add_le_add ?_ ?_
  · refine le_trans (sum_le_sum fun i _ => min_le_left _ _) ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    norm_num
  · let F (i : ℕ) := -30000000 / (5500 + (i:ℝ))
    refine le_trans (b := ∑ i ∈ range 144500, (F (i+1) - F i)) ?_ ?_
    · refine sum_le_sum fun i _ => (min_le_right _ _).trans ?_
      simp only [F, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      rw [← add_assoc]
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) i]
    · rw [sum_range_sub]
      norm_num [F]

theorem tailEnvelope_sum :
    (∑ i ∈ range 150000, tailEnvelope (i+1)) ≤ 55500 := by
  simp only [tailEnvelope, tailCut, Nat.cast_add, Nat.cast_one, sum_add_distrib,
    ← mul_sum, sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]
  linarith only [sum_min]

private theorem sum_multiple (r m : ℕ) :
    (r:ℝ) * (∑ i ∈ range m, tailEnvelope ((i+1)*r)) ≤
      ∑ i ∈ range (m*r), tailEnvelope (i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, Nat.succ_mul, sum_range_add]
    refine add_le_add ih ?_
    rw [← nsmul_eq_mul, ← card_range r, ← sum_const]
    simp only [card_range]
    refine sum_le_sum fun i hi => tailEnvelope_anti (Nat.succ_pos _) ?_
    have hi' := mem_range.mp hi
    omega

private theorem discounted_sum {r : ℕ} (hr : 0 < r) (m : ℕ) :
    (∑ i ∈ range m, tailDiscounted ((i+1)*r)) +
      (if Even m then 0.2395 * tailEnvelope ((m+1)*r) else 0) ≤
    0.7605 * (∑ i ∈ range m, tailEnvelope ((i+1)*r)) + 0.2395 * tailEnvelope r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, tailDiscounted]
    by_cases he : Even m
    · have hne : ¬ Even (m+1) := by simp [Nat.even_add_one, he]
      rw [ite_eq_left he] at ih
      rw [ite_eq_right hne]
      have hd : tailDiscount ((m+1)*r) ≤ 1 := by
        unfold tailDiscount
        split <;> norm_num
      linarith only [ih,mul_le_mul_of_nonneg_right hd (tailEnvelope_nonneg ((m+1)*r))]
    · have he' : Even (m+1) := by simp [Nat.even_add_one, he]
      rw [ite_eq_right he] at ih
      rw [ite_eq_left he', tailDiscount, ite_eq_left (he'.mul_right r)]
      have ha := tailEnvelope_anti (Nat.mul_pos (Nat.succ_pos m) hr)
        (Nat.mul_le_mul_right r (Nat.le_succ _))
      linarith only [ih,ha]

private theorem envelope_first {r : ℕ} (hr : 0 < r) (hd : r ≤ 150000) :
    (r:ℝ) * tailEnvelope r ≤ 26200 := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hd' : (r:ℝ) ≤ 150000 := by exact_mod_cast hd
  have hc : (r:ℝ) * min 1 (30000000 / (r:ℝ)^2) ≤ 30000000 / r := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hr'.le).trans (le_of_eq ?_)
    field_simp
  unfold tailEnvelope tailCut
  by_cases h : (r:ℝ) ≤ 5500
  · linarith only [mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (30000000 / (r:ℝ)^2))
      hr'.le, h]
  by_cases h' : (r:ℝ) ≤ 6400
  · have hl : (30000000:ℝ) / r ≤ 30000000 / 5500 := by gcongr; linarith
    linarith only [hc, hl, h']
  · have hl : (30000000:ℝ) / r ≤ 30000000 / 6400 := by gcongr; linarith
    linarith only [hc, hl, hd']

theorem tailEnvelope_mult {r : ℕ} (hr : 0 < r) :
    (∑ i ∈ range 150000 with r ∣ i+1, tailDiscounted (i+1)) ≤ 48500 / r := by
  have he : (∑ i ∈ range (150000 / r), tailDiscounted ((i+1)*r)) =
      ∑ i ∈ range 150000 with r ∣ i+1, tailDiscounted (i+1) := by
    have hs (i : ℕ) : (i+1)*r-1+1 = (i+1)*r :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos i) hr)
    refine sum_bij (fun i _ => (i+1)*r-1) ?_ ?_ ?_ ?_
    · intro i hi
      have h := (Nat.le_div_iff_mul_le hr).mp (show i+1 ≤ 150000 / r from mem_range.mp hi)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [hs]; exact dvd_mul_left r _⟩
    · intro i _ j _ he
      have he' := congrArg (· + 1) he
      rw [hs, hs] at he'
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hr he')
    · intro j hj
      obtain ⟨hj₁,hj₂⟩ := mem_filter.mp hj
      obtain ⟨k, hk⟩ := hj₂
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Nat.mul_comm] at hk
        refine ⟨k, mem_range.mpr ((Nat.le_div_iff_mul_le hr).mpr ?_), ?_⟩
        · rw [← hk]
          exact mem_range.mp hj₁
        · rw [← hk, Nat.add_sub_cancel]
    · intro i _
      rw [hs]
  rw [← he, le_div_iff₀' (by positivity : (0:ℝ)<r)]
  by_cases hd : r ≤ 150000
  · have hm := (sum_multiple r (150000/r)).trans (le_trans
      (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.div_mul_le_self _ _))
        (fun i _ _ => tailEnvelope_nonneg (i+1))) tailEnvelope_sum)
    have hn : 0 ≤ (if Even (150000 / r) then
        0.2395 * tailEnvelope ((150000 / r + 1)*r) else 0) := by
      split
      · exact mul_nonneg (by norm_num) (tailEnvelope_nonneg _)
      · exact le_rfl
    have hb := (le_add_of_nonneg_right hn).trans (discounted_sum hr (150000/r))
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) r),
      hm, envelope_first hr hd]
  · rw [Nat.div_eq_of_lt (by omega : 150000 < r), sum_range_zero, mul_zero]
    norm_num

end GBLin.Alias

end

end

/- AliasTailAverage -/
section

/-! Average over the order of the selected large prime. The reciprocal lcm
is converted to a gcd weight and expanded as a sum of totients. -/

noncomputable section
namespace GBLin.Alias
open Finset

private theorem gcd_expand {n : ℕ} (hn : 0 < n) (f : ℕ) :
    (Nat.gcd f n:ℝ) = ∑ r ∈ n.divisors, if r ∣ f then (r.totient:ℝ) else 0 := by
  have he : n.divisors.filter (· ∣ f) = (Nat.gcd f n).divisors := by
    ext r
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have hn₀ := hn.ne'
    have hg := (Nat.gcd_pos_of_pos_right f hn).ne'
    tauto
  rw [← sum_filter, he, ← Nat.cast_sum, Nat.sum_totient]

theorem tail_gcd_sum {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ range 150000, (Nat.gcd (i+1) n:ℝ) * tailDiscounted (i+1)) ≤
      48500 * ∑ r ∈ n.divisors, (r.totient:ℝ) / r := by
  simp_rw [gcd_expand hn, sum_mul, ite_mul, zero_mul]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [← sum_filter, ← mul_sum]
  have hr' := Nat.pos_of_mem_divisors hr
  exact le_trans (mul_le_mul_of_nonneg_left (tailEnvelope_mult hr') (by positivity))
    (le_of_eq (by ring))

private theorem cost_order {u f : ℕ} (hu : Odd u) (hf : 0 < f) (hd : f ≤ 150000)
    (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ 30000000 < p ∧ tailOrder p = f) :
    (∑ p ∈ S, tailCost u p) ≤ tailWeight u / tailOrder u * (0.04041 / 30000000) *
      ((Nat.gcd f (tailOrder u):ℝ) * tailDiscounted f) := by
  let n := tailOrder u
  have hn : 0 < n := tailOrder_pos hu
  have hl : (0:ℝ) < Nat.lcm f n := by exact_mod_cast Nat.lcm_pos hf hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have he : (Nat.gcd f n:ℝ) * Nat.lcm f n = (f:ℝ) * n := by
    exact_mod_cast Nat.gcd_mul_lcm f n
  calc
    _ = ∑ p ∈ S, tailWeight u * (tailWeight p *
          (0.00035 + 4.735 * tailGain f p) / (Nat.lcm f n:ℝ)) := by
        refine sum_congr rfl fun p hp => ?_
        rw [tailCost, (hS p hp).2.2]
    _ ≤ tailWeight u * ((0.04041/30000000) * f * tailDiscounted f /
          (Nat.lcm f n:ℝ)) := by
        rw [← mul_sum, ← sum_div]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (tail_prime_cost S f hf hd hS) hl.le)
          (tailWeight_nonneg _)
    _ = _ := by
        change _ = tailWeight u / n * (0.04041 / 30000000) *
          ((Nat.gcd f n:ℝ) * tailDiscounted f)
        rw [← mul_div_assoc]
        conv => rhs; rw [← mul_div_right_comm, ← mul_div_right_comm]
        rw [div_eq_div_iff hl.ne' hn'.ne']
        linear_combination -(0.04041 / 30000000) * tailWeight u * tailDiscounted f * he

theorem tail_cost_sum {u : ℕ} (hu : Odd u) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ 30000000 < p ∧ tailOrder p ≤ 150000) :
    (∑ p ∈ S, tailCost u p) ≤
      (0.04041 / 30000000 * 48500) * (tailWeight u / tailOrder u *
        (∑ r ∈ (tailOrder u).divisors, (r.totient:ℝ) / r)) := by
  have hpos (p : ℕ) (hp : p ∈ S) : 0 < tailOrder p := by
    have hm := hS p hp
    exact tailOrder_pos (hm.1.odd_of_ne_two (by omega))
  have hmap (p : ℕ) (hp : p ∈ S) : tailOrder p-1 ∈ range 150000 := by
    have hm := hS p hp
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ i ∈ range 150000, ∑ p ∈ S with tailOrder p-1 = i, tailCost u p :=
        (sum_fiberwise_of_maps_to (g := fun p => tailOrder p-1) hmap _).symm
    _ ≤ ∑ i ∈ range 150000, tailWeight u / tailOrder u * (0.04041 / 30000000) *
          ((Nat.gcd (i+1) (tailOrder u):ℝ) * tailDiscounted (i+1)) := by
        refine sum_le_sum fun i hi => cost_order hu (Nat.succ_pos i) (mem_range.mp hi) _ ?_
        intro p hp
        obtain ⟨hp,he⟩ := mem_filter.mp hp
        have h := hpos p hp
        exact ⟨(hS p hp).1, (hS p hp).2.1, by omega⟩
    _ ≤ _ := by
        rw [← mul_sum]
        have hw := tailWeight_nonneg u
        exact le_trans (mul_le_mul_of_nonneg_left (tail_gcd_sum (tailOrder_pos hu))
          (by positivity)) (le_of_eq (by ring))

end GBLin.Alias

end

end

/- AliasTailUnknown -/
section

/-! Remove the denominators having a prime beyond the finite table.
A choice of one such prime gives an injection into a product of two
finite sets. All costs in the larger product are nonnegative. -/

noncomputable section
namespace GBLin.Alias
open Finset

theorem tail_unknown_of_aux
    (haux : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∀ q ∈ S, tailOrder q ≤ 150000) →
      (∑ q ∈ S, tailWeight q / tailOrder q *
        (∑ r ∈ (tailOrder q).divisors, (r.totient:ℝ) / r)) ≤ 2.65)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (ht : ∀ q ∈ S, tailOrder q ≤ 150000) (hk : ∀ q ∈ S, ¬ tailKnown q) :
    (∑ q ∈ S, AliasPack.g q) ≤ 0.000174 := by
  classical
  have hex (q : ℕ) : ∃ p : ℕ, q ∈ S → p.Prime ∧ 30000000 < p ∧ p ∣ q := by
    by_cases hq : q ∈ S
    · have h := hk q hq
      unfold tailKnown at h
      push Not at h
      obtain ⟨p,hp,htp⟩ := h
      exact ⟨p, fun _ => ⟨Nat.prime_of_mem_primeFactors hp,htp,Nat.dvd_of_mem_primeFactors hp⟩⟩
    · exact ⟨0, fun h => (hq h).elim⟩
  choose pick hp using hex
  let remn := fun q => q / pick q
  let tap := fun q => (remn q, pick q)
  let U := S.image remn
  let P := S.image pick
  have he (q : ℕ) (hq : q ∈ S) : pick q * remn q = q := Nat.mul_div_cancel' (hp q hq).2.2
  have hd (q : ℕ) (hq : q ∈ S) : remn q ∣ q := ⟨pick q, by rw [mul_comm, he q hq]⟩
  have hord (d q : ℕ) (hq : q ∈ S) (hdq : d ∣ q) : tailOrder d ≤ 150000 :=
    (Nat.le_of_dvd (tailOrder_pos (hS q hq).1) (tailOrder_dvd hdq)).trans (ht q hq)
  have hU (u : ℕ) (hu : u ∈ U) : Odd u ∧ Squarefree u := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    exact ⟨(hS q hq).1.of_dvd_nat (hd q hq), (hS q hq).2.squarefree_of_dvd (hd q hq)⟩
  have hoU (u : ℕ) (hu : u ∈ U) : tailOrder u ≤ 150000 := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    exact hord _ _ hq (hd q hq)
  have hP (p : ℕ) (h : p ∈ P) : Nat.Prime p ∧ 30000000 < p ∧ tailOrder p ≤ 150000 := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact ⟨(hp q hq).1,(hp q hq).2.1,hord _ _ hq (hp q hq).2.2⟩
  have hi : Set.InjOn tap (S : Set ℕ) := by
    intro x hx y hy hxy
    have hm := congrArg (fun t : ℕ × ℕ => t.2 * t.1) hxy
    exact (he x hx).symm.trans (hm.trans (he y hy))
  have hs : S.image tap ⊆ U ×ˢ P := by
    intro t h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨mem_image_of_mem remn hq,mem_image_of_mem pick hq⟩
  calc
    _ ≤ ∑ t ∈ S.image tap, tailCost t.1 t.2 := by
      rw [sum_image hi]
      refine sum_le_sum fun q hq => ?_
      have hs' : Squarefree (pick q * remn q) := by rw [he q hq]; exact (hS q hq).2
      have ho : Odd (pick q * remn q) := by rw [he q hq]; exact (hS q hq).1
      exact le_trans (le_of_eq (congrArg AliasPack.g (he q hq).symm))
        (tail_g_gain ho (hp q hq).1 (Nat.coprime_of_squarefree_mul hs'))
    _ ≤ ∑ t ∈ U ×ˢ P, tailCost t.1 t.2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => tailCost_nonneg _ _)
    _ ≤ (0.04041 / 30000000 * 48500) *
        (∑ u ∈ U, tailWeight u / tailOrder u *
          (∑ r ∈ (tailOrder u).divisors, (r.totient:ℝ) / r)) := by
      rw [sum_product, mul_sum]
      exact sum_le_sum fun u hu => tail_cost_sum (hU u hu).1 P hP
    _ ≤ _ := by linarith only [haux U hU hoU]

end GBLin.Alias

end

end

/- AliasTailHigh -/
section

/-!
High orders in the weighted primitive moment. The sixth power needed
to absorb the cubic is split between the first and eleventh moments by
a weighted square. It is needed only on the large denominators.
-/

noncomputable section
namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
namespace High

private theorem majorize {y : ℝ} (hy : 0 ≤ y) :
    (7*y+4700*y^2+90000*y^3)/20000 ≤ y + 10*y^6 := by
  have h : 0 ≤ 10*(y^3 + 2*0.574*y^2 + 3*0.574^2*y + 4*0.574^3) - 5.5 := by
    linarith only [pow_nonneg hy 3,pow_nonneg hy 2,hy]
  have h' : 0 ≤ 1 - 0.00035 - 0.235*y - 4.5*y^2 + 10*y^5 := by
    linarith only [mul_nonneg h (sq_nonneg (y-0.574)),sq_nonneg (y-0.574+0.0133608644)]
  linarith only [mul_nonneg hy h']

private theorem scalar {c : ℝ} (hc : 0 < c) {y v : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v) {P : Prop} [Decidable P]
    (hp : ¬P → y ≤ 0.4) :
    (7*y+4700*y^2+90000*y^3)/20000 * (2*v) ≤
      (2*v+10/c*v^2)*y + 10*c*(if P then y^11 else 0) := by
  split_ifs with h
  · have he : 20*y^6*v ≤ 10/c*v^2*y + 10*c*y^11 := by
      field_simp
      linarith only [mul_nonneg hy (sq_nonneg (v - c*y^5))]
    linarith only [mul_le_mul_of_nonneg_right (majorize hy) hv,he]
  have hl : (7*y+4700*y^2+90000*y^3)/20000 ≤ y := by
    have h' : 7+4700*y+90000*y^2 ≤ 20000 := by
      linarith only [hp h,pow_le_pow_left₀ hy (hp h) 2]
    linarith only [mul_le_mul_of_nonneg_right h' hy]
  linarith only [mul_le_mul_of_nonneg_right hl hv,
    mul_nonneg (mul_nonneg (show 0 ≤ 10/c by positivity) (sq_nonneg v)) hy]

private theorem scaled {c : ℝ} (hc : 0 < c) {q : ℕ} (ho : Odd q) (ht : 150000 < tailOrder q)
    {v : ℝ} (hv : 0 ≤ v) :
    (7*AliasPack.prim q 1+4700*AliasPack.prim q 2+90000*AliasPack.prim q 3)/20000 * (2*v) ≤
      (2*v+10/c*v^2)*AliasPack.prim q 1 +
        10*c*(if 2^33 ≤ q then AliasPack.prim q 11 else 0) := by
  have he := sum_le_sum (s:=openNumerators q) (fun a ha =>
    scalar hc (sq_nonneg ‖oddOrbitLimit q a‖) hv (P:=2^33 ≤ q) (by
      intro h
      have hQ : (q:ℝ) < 2^33 := by exact_mod_cast lt_of_not_ge h
      have hT : (150000:ℝ) < tailOrder q := by exact_mod_cast ht
      refine (AliasPack.point_bound ho (h:=tailOrder q) rfl ha).trans ?_
      rw [div_le_iff₀ (by positivity)]
      linarith only [hQ, pow_le_pow_left₀ (show (0:ℝ) ≤ 150000 by norm_num) hT.le 2]))
  simp only [sum_add_distrib,← mul_sum,← sum_mul,← sum_div,sum_ite_irrel,sum_const_zero] at he
  unfold AliasPack.prim
  simpa only [pow_mul,mul_one] using he

private theorem per_q {c : ℝ} (hc : 0 < c) {q : ℕ} (ho : Odd q) (ht : 150000 < tailOrder q) :
    AliasPack.g q / tailLambda q ≤
      2*(tailWeight q / tailOrder q * ((tailOrder q:ℝ)/150000)^(1/4:ℝ)) +
      10/c*(tailWeight q / tailOrder q * ((tailOrder q:ℝ)/150000)^(1/2:ℝ)) +
      10*c*(if 2^33 ≤ q then tailMoment q 11 else 0) := by
  let v := ((tailOrder q:ℝ)/150000)^(1/4:ℝ)
  have hv : 0 ≤ v := by unfold v; positivity
  have hl : (tailLambda q)⁻¹ = 2*v := by
    rw [tailLambda,ite_eq_right (not_le.mpr ht),inv_div,div_eq_mul_inv,
      ← Real.inv_rpow (by positivity),inv_div]
  have hv₂ : ((tailOrder q:ℝ)/150000)^(1/2:ℝ) = v^2 := by
    unfold v
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hp : AliasPack.prim q 1 ≤ (q:ℝ) / tailOrder q := by
    rw [← AliasPack.raw_one ho (h:=tailOrder q) rfl]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have h := (scaled hc ho ht hv).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*v+10/c*v^2 by positivity)) _)
  rw [div_eq_mul_inv,hl,hv₂]
  unfold AliasPack.g tailMoment tailWeight
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right h (sq_nonneg (q.totient:ℝ))).trans_eq ?_)
  · ring
  · split_ifs <;> unfold v <;> ring

end High

theorem tail_high_of_bounds
    (hJ : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∀ q ∈ S, 2^33 ≤ q) → (∑ q ∈ S, tailMoment q 11) ≤ 0.000000381)
    (hquarter : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∀ q ∈ S, 150000 < tailOrder q) →
      (∑ q ∈ S, tailWeight q / tailOrder q * ((tailOrder q:ℝ)/150000)^(1/4:ℝ)) ≤ 0.000158)
    (hhalf : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∀ q ∈ S, 150000 < tailOrder q) →
      (∑ q ∈ S, tailWeight q / tailOrder q * ((tailOrder q:ℝ)/150000)^(1/2:ℝ)) ≤ 0.000170)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (ht : ∀ q ∈ S, 150000 < tailOrder q) :
    (∑ q ∈ S, AliasPack.g q / tailLambda q) ≤ 0.000477 := by
  have hj := hJ (S.filter fun q => 2^33 ≤ q)
    (fun q hq => hS q (mem_filter.mp hq).1) (fun _ hq => (mem_filter.mp hq).2)
  rw [sum_filter] at hj
  refine (sum_le_sum (s:=S) (fun q hq => High.per_q (show (0:ℝ) < 21 by norm_num) (hS q hq).1 (ht q hq))).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  linarith only [hquarter S hS ht,hhalf S hS ht,hj]

theorem tail_high_of_bounds_sharp
    (hJ : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∀ q ∈ S, 2^33 ≤ q) → (∑ q ∈ S, tailMoment q 11) ≤ 0.00000015)
    (hquarter : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∀ q ∈ S, 150000 < tailOrder q) →
      (∑ q ∈ S, tailWeight q / tailOrder q * ((tailOrder q:ℝ)/150000)^(1/4:ℝ)) ≤ 0.000158)
    (hhalf : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∀ q ∈ S, 150000 < tailOrder q) →
      (∑ q ∈ S, tailWeight q / tailOrder q * ((tailOrder q:ℝ)/150000)^(1/2:ℝ)) ≤ 0.000170)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (ht : ∀ q ∈ S, 150000 < tailOrder q) :
    (∑ q ∈ S, AliasPack.g q / tailLambda q) ≤ 0.000417 := by
  have hj := hJ (S.filter fun q => 2^33 ≤ q)
    (fun q hq => hS q (mem_filter.mp hq).1) (fun _ hq => (mem_filter.mp hq).2)
  rw [sum_filter] at hj
  refine (sum_le_sum (s:=S) (fun q hq => High.per_q (show (0:ℝ) < 34 by norm_num) (hS q hq).1 (ht q hq))).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  linarith only [hquarter S hS ht,hhalf S hS ht,hj]

end GBLin.Alias

end

end

/- AliasTailBundle -/
section

/-! Split the weighted moment into the finite table, the omitted-prime
contribution at bounded order, and the high-order contribution. -/

namespace GBLin.Alias
open Finset

theorem tail_moment_of_bounds
    (haux : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∀ q ∈ S, tailOrder q ≤ 150000) →
      (∑ q ∈ S, tailWeight q / tailOrder q *
        (∑ r ∈ (tailOrder q).divisors, (r.totient:ℝ) / r)) ≤ 2.65)
    (hknown : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∀ q ∈ S, 16384 ≤ q) → (∀ q ∈ S, tailOrder q ≤ 150000) →
      (∀ q ∈ S, tailKnown q) → (∑ q ∈ S, AliasPack.g q) ≤ 0.000544)
    (hJ : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∀ q ∈ S, 2^33 ≤ q) → (∑ q ∈ S, tailMoment q 11) ≤ 0.00000015)
    (hquarter : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∀ q ∈ S, 150000 < tailOrder q) →
      (∑ q ∈ S, tailWeight q / tailOrder q * ((tailOrder q:ℝ)/150000)^(1/4:ℝ)) ≤ 0.000158)
    (hhalf : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∀ q ∈ S, 150000 < tailOrder q) →
      (∑ q ∈ S, tailWeight q / tailOrder q * ((tailOrder q:ℝ)/150000)^(1/2:ℝ)) ≤ 0.000170)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (hmin : ∀ q ∈ S, 16384 ≤ q) :
    (∑ q ∈ S, AliasPack.g q / tailLambda q) ≤ 0.001135 := by
  classical
  let B := S.filter fun q => tailOrder q ≤ 150000
  have hB (q : ℕ) (hq : q ∈ B) : q ∈ S ∧ tailOrder q ≤ 150000 := mem_filter.mp hq
  have hsmall : (∑ q ∈ B, AliasPack.g q / tailLambda q) ≤ 0.000544 + 0.000174 := by
    calc
      _ = ∑ q ∈ B, AliasPack.g q := by
        refine sum_congr rfl fun q hq => ?_
        rw [tailLambda, ite_eq_left (hB q hq).2, div_one]
      _ ≤ _ := by
        rw [← sum_filter_add_sum_filter_not B tailKnown]
        refine add_le_add (hknown _ ?_ ?_ ?_ ?_) (tail_unknown_of_aux haux _ ?_ ?_ ?_)
        · exact fun q hq => hS q (hB q (mem_filter.mp hq).1).1
        · exact fun q hq => hmin q (hB q (mem_filter.mp hq).1).1
        · exact fun q hq => (hB q (mem_filter.mp hq).1).2
        · exact fun _ hq => (mem_filter.mp hq).2
        · exact fun q hq => hS q (hB q (mem_filter.mp hq).1).1
        · exact fun q hq => (hB q (mem_filter.mp hq).1).2
        · exact fun _ hq => (mem_filter.mp hq).2
  rw [← sum_filter_add_sum_filter_not S (fun q => tailOrder q ≤ 150000)]
  refine (add_le_add hsmall (tail_high_of_bounds_sharp hJ hquarter hhalf _
    (fun q hq => hS q (mem_filter.mp hq).1)
    (fun q hq => lt_of_not_ge (mem_filter.mp hq).2))).trans ?_
  norm_num

end GBLin.Alias

end

/- AliasTailBinary -/
section

/-! Multiplicity of sums of two and of three powers of two.
Three distinct exponents give at most six permutations. If an exponent
is repeated, one of at most two summands can split, in three positions. -/

namespace GBLin.Alias.Short
open Finset

private theorem pair_max {a b x y : ℕ}
    (h : (2:ℕ)^a + 2^b = 2^x + 2^y) : max a b ≤ max x y := by
  by_contra! hn
  have hm : (2:ℕ)^(max x y + 1) ≤ 2^(max a b) :=
    Nat.pow_le_pow_right (by decide) hn
  rw [pow_succ] at hm
  have ha : (2:ℕ)^x ≤ 2^(max x y) := Nat.pow_le_pow_right (by decide) (le_max_left ..)
  have hb : (2:ℕ)^y ≤ 2^(max x y) := Nat.pow_le_pow_right (by decide) (le_max_right ..)
  have hx : 0 < (2:ℕ)^a := by positivity
  have hy : 0 < (2:ℕ)^b := by positivity
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab] at hm
    omega
  · rw [max_eq_left hab] at hm
    omega

theorem pair_eq {a b x y : ℕ} (h : (2:ℕ)^a + 2^b = 2^x + 2^y) :
    a = x ∧ b = y ∨ a = y ∧ b = x := by
  have hm := le_antisymm (pair_max h) (pair_max h.symm)
  have hi : Function.Injective (fun x : ℕ => (2:ℕ)^x) := Nat.pow_right_injective (by decide)
  rcases le_total a b with hab | hab <;> rcases le_total x y with hxy | hxy
  · have hb : b = y := by omega
    subst b
    exact .inl ⟨hi (Nat.add_right_cancel h), rfl⟩
  · have hb : b = x := by omega
    subst b
    rw [Nat.add_comm (2^x)] at h
    exact .inr ⟨hi (Nat.add_right_cancel h), rfl⟩
  · have ha : a = y := by omega
    subst a
    rw [Nat.add_comm (2^x)] at h
    exact .inr ⟨rfl, hi (Nat.add_left_cancel h)⟩
  · have ha : a = x := by omega
    subst a
    exact .inl ⟨rfl, hi (Nat.add_left_cancel h)⟩

private theorem binary_lt (S T : Finset ℕ) (m : ℕ) (hm : m ∈ T)
    (hs : ∀ i ∈ S, i < m) :
    (∑ i ∈ S, (2:ℕ)^i) < ∑ i ∈ T, (2:ℕ)^i := by
  have hv (k : ℕ) : (∑ i ∈ range k, (2:ℕ)^i) < 2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, pow_succ]; omega
  exact lt_of_le_of_lt (sum_le_sum_of_subset (fun i hi => mem_range.mpr (hs i hi)))
    ((hv m).trans_le (single_le_sum (fun _ _ => Nat.zero_le _) hm))

private theorem binary_inj {S T : Finset ℕ}
    (he : (∑ i ∈ S, (2:ℕ)^i) = ∑ i ∈ T, (2:ℕ)^i) : S = T := by
  let A := S \ T
  let B := T \ S
  have he' : (∑ i ∈ A, (2:ℕ)^i) = ∑ i ∈ B, (2:ℕ)^i := by
    have h₁ : A = S \ (S ∩ T) := by ext; simp [A]
    have h₂ : B = T \ (S ∩ T) := by ext; simp [B]
    rw [h₁, h₂]
    exact Nat.add_right_cancel ((sum_sdiff inter_subset_left).trans
      (he.trans (sum_sdiff inter_subset_right).symm))
  by_cases hu : (A ∪ B).Nonempty
  · let m := (A ∪ B).max' hu
    have hm : m ∈ A ∪ B := max'_mem _ _
    rcases mem_union.mp hm with hm | hm
    · refine False.elim ((binary_lt B A m hm ?_).ne he'.symm)
      intro i hi
      refine lt_of_le_of_ne (le_max' _ _ (mem_union_right A hi)) ?_
      rintro rfl
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hm).1
    · refine False.elim ((binary_lt A B m hm ?_).ne he')
      intro i hi
      refine lt_of_le_of_ne (le_max' _ _ (mem_union_left B hi)) ?_
      rintro rfl
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hm).1
  · ext i
    exact ⟨fun h => by_contra fun h' =>
      hu ⟨i, mem_union_left B (mem_sdiff.mpr ⟨h,h'⟩)⟩,
      fun h => by_contra fun h' => hu ⟨i, mem_union_right A (mem_sdiff.mpr ⟨h,h'⟩)⟩⟩

def digits {j m : ℕ} (s : Fin j → Fin m) (i : Fin j) : ℕ := (s i).val
def value {j m : ℕ} (s : Fin j → Fin m) : ℕ := ∑ i, 2^(digits s i)

private theorem digit_inj {j m : ℕ} : Function.Injective (@digits j m) := by
  intro x y he
  exact funext fun i => Fin.ext (congrFun he i)

private def dup (a b : ℕ) : Finset (Fin 3 → ℕ) :=
  {![a,a,b], ![a,b,a], ![b,a,a]}

private theorem card_dup (a b : ℕ) : (dup a b).card ≤ 3 := by
  unfold dup
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  exact (card_insert_le _ _).trans (by simp)

private theorem repeat_three {m : ℕ} (s : Fin 3 → Fin m)
    (h : ¬ Function.Injective (digits s)) :
    ∃ a b : ℕ, digits s ∈ dup a b ∧ value s = 2^(a+1) + 2^b := by
  unfold value
  rw [Fin.sum_univ_three]
  by_cases h01 : digits s 0 = digits s 1
  · refine ⟨digits s 0,digits s 2,?_,?_⟩
    · have he : digits s = ![digits s 0, digits s 0, digits s 2] := by
        funext i; fin_cases i <;> simp [h01]
      exact mem_insert.mpr (Or.inl he)
    · rw [← h01, pow_succ]; omega
  by_cases h02 : digits s 0 = digits s 2
  · refine ⟨digits s 0,digits s 1,?_,?_⟩
    · have he : digits s = ![digits s 0, digits s 1, digits s 0] := by
        funext i; fin_cases i <;> simp [h02]
      exact mem_insert_of_mem (mem_insert.mpr (Or.inl he))
    · rw [← h02, pow_succ]; omega
  have h12 : digits s 1 = digits s 2 := by
    by_contra h12
    apply h
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨digits s 1,digits s 0,?_,?_⟩
  · have he : digits s = ![digits s 0, digits s 1, digits s 1] := by
      funext i; fin_cases i <;> simp [h12]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr he))
  · rw [← h12, pow_succ]; omega

private theorem noninj_three {m : ℕ} {s : Fin 3 → Fin m} {x y : ℕ}
    (he : value s = 2^x + 2^y) : ¬ Function.Injective (digits s) := by
  intro h
  have hsum : (∑ i ∈ univ.image (digits s), (2:ℕ)^i) = 2^x + 2^y := by
    rw [sum_image h.injOn]; exact he
  have hcard : (univ.image (digits s)).card = 3 := by
    rw [card_image_of_injective _ h,card_univ,Fintype.card_fin]
  by_cases hxy : x = y
  · have ht : (∑ i ∈ ({y+1} : Finset ℕ), (2:ℕ)^i) = 2^x + 2^y := by
      rw [sum_singleton, hxy, pow_succ]; omega
    rw [binary_inj (hsum.trans ht.symm), card_singleton] at hcard
    omega
  · have ht : (∑ i ∈ ({x,y} : Finset ℕ), (2:ℕ)^i) = 2^x + 2^y := sum_pair hxy
    rw [binary_inj (hsum.trans ht.symm), card_pair hxy] at hcard
    omega

private theorem card_perm {j m : ℕ} (s : Fin j → Fin m) (hs : Function.Injective (digits s))
    (hall : ∀ t : Fin j → Fin m, value t = value s → Function.Injective (digits t)) :
    (univ.filter (fun t : Fin j → Fin m => value t = value s)).card ≤ j.factorial := by
  let F (π : Equiv.Perm (Fin j)) := digits s ∘ ⇑π
  refine le_trans (card_le_card_of_injOn (t := univ.image F) digits ?_ digit_inj.injOn)
    (card_image_le.trans (by rw [card_univ, Fintype.card_perm, Fintype.card_fin]))
  intro t ht
  have he : value t = value s := (mem_filter.mp ht).2
  have he' : univ.image (digits t) = univ.image (digits s) := by
    apply binary_inj
    rw [sum_image (hall t he).injOn, sum_image hs.injOn]
    exact he
  have hx (i : Fin j) : ∃ k, digits s k = digits t i := by
    have hm : digits t i ∈ univ.image (digits s) := by
      rw [← he']
      exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨k,-,hk⟩ := mem_image.mp hm
    exact ⟨k,hk⟩
  choose π hπ using hx
  have hb : Function.Bijective π := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
    intro i k hik
    exact hall t he ((hπ i).symm.trans ((congrArg (digits s) hik).trans (hπ k)))
  exact mem_image.mpr ⟨Equiv.ofBijective π hb, mem_univ _, funext hπ⟩

theorem card_two {m : ℕ} (s : Fin 2 → Fin m) :
    (univ.filter (fun t : Fin 2 → Fin m => value t = value s)).card ≤ 2 := by
  let x := digits s 0
  let y := digits s 1
  refine le_trans (card_le_card_of_injOn (t := {![x,y],![y,x]}) digits ?_ digit_inj.injOn)
    ((card_insert_le _ _).trans (by simp))
  intro t ht
  have he : value t = value s := (mem_filter.mp ht).2
  rw [value, value, Fin.sum_univ_two, Fin.sum_univ_two] at he
  rcases pair_eq he with ⟨h0,h1⟩|⟨h0,h1⟩
  · exact mem_insert.mpr (.inl (by funext i; fin_cases i <;> simp [h0,h1,x,y]))
  · exact mem_insert.mpr (.inr (mem_singleton.mpr (by funext i; fin_cases i <;> simp [h0,h1,x,y])))

theorem card_three {m : ℕ} (s : Fin 3 → Fin m) :
    (univ.filter (fun t : Fin 3 → Fin m => value t = value s)).card ≤ 6 := by
  by_cases hs : Function.Injective (digits s)
  · refine card_perm s hs ?_
    intro t he
    by_contra h
    obtain ⟨a,b,-,hab⟩ := repeat_three t h
    exact noninj_three (he.symm.trans hab) hs
  obtain ⟨a,b,-,hab⟩ := repeat_three s hs
  refine le_trans (card_le_card_of_injOn (t := dup a b ∪ dup (b-1) (a+1)) digits ?_
    digit_inj.injOn) ((card_union_le ..).trans (Nat.add_le_add (card_dup ..) (card_dup ..)))
  intro t ht
  have he : value t = value s := (mem_filter.mp ht).2
  obtain ⟨x,y,hxy,hval⟩ := repeat_three t (noninj_three (he.trans hab))
  rcases pair_eq (hval.symm.trans (he.trans hab)) with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · have : x = a := Nat.succ.inj h0
    exact mem_union_left _ (this ▸ h1 ▸ hxy)
  · have : x = b-1 := by omega
    exact mem_union_right _ (this ▸ h1 ▸ hxy)

end GBLin.Alias.Short

end

/- AliasTailJensen -/
section

/-!
Full-period averages as averages of short sliding windows. The
range-to-ZMod reindexing follows GoldbachLiLiuGrid.sum_range_zmod in
Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8.
-/

noncomputable section
open Finset GoldbachLiLiuFourier
namespace GBLin.Alias
namespace Dyad

def win {q : ℕ} [NeZero q] (n : ℕ) (a : ZMod q) : ℂ :=
  ∑ i : Fin n, ZMod.stdAddChar (a * 2^i.val)

theorem range_zmod {R : Type*} [AddCommMonoid R] {q : ℕ} [NeZero q] (f : ZMod q → R) :
    ∑ a ∈ range q, f (a : ZMod q) = ∑ a : ZMod q, f a := by
  apply sum_bij (s := range q) (t := (univ : Finset (ZMod q))) (fun a _ => (a : ZMod q))
  · simp
  · intro a ha b hb hab
    have hval := congrArg ZMod.val hab
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp ha),
      Nat.mod_eq_of_lt (mem_range.mp hb)] using hval
  · intro a _
    exact ⟨a.val, mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
  · intro a _
    rfl

private theorem rotate {t : ℕ} (f : ℕ → ℂ) (hf : ∀ i, f (t+i) = f i) (l : ℕ) :
    (∑ i ∈ range t, f (i+l)) = ∑ i ∈ range t, f i := by
  have h := sum_range_add f t l
  simp_rw [hf] at h
  rw [Nat.add_comm, sum_range_add, add_comm (∑ i ∈ range l, f i)] at h
  simpa only [Nat.add_comm l] using add_right_cancel h

private theorem win_mean {q : ℕ} [NeZero q] (ho : Odd q) (a n : ℕ) :
    (oddOrbitLimit q a) * (n:ℂ) =
      (∑ i ∈ range (tailOrder q), win n ((a:ZMod q) * 2^(i+1))) / (tailOrder q:ℂ) := by
  rw [AliasPack.odd_eq_period ho (h:=tailOrder q) rfl,div_mul_eq_mul_div]
  congr 1
  let f (i : ℕ) := ZMod.stdAddChar ((a:ZMod q) * 2^(i+1))
  have hf (i : ℕ) : f (tailOrder q + i) = f i := by
    unfold f tailOrder
    rw [Nat.add_assoc, pow_add, pow_orderOf_eq_one, one_mul]
  unfold win
  rw [sum_comm]
  symm
  calc
    _ = ∑ _ : Fin n, ∑ i ∈ range (tailOrder q), f i := by
      refine sum_congr rfl fun j _ => ?_
      rw [← rotate f hf j.val]
      refine sum_congr rfl fun i _ => ?_
      unfold f
      rw [mul_assoc, ← pow_add, show i+1+j.val = i+j.val+1 by omega]
    _ = _ := by simp only [f, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (n:ℂ)]

private lemma jensen {n : ℕ} (hn : 0 < n) (f : ℕ → ℂ) (j : ℕ) :
    ‖(∑ i ∈ range n, f i) / (n:ℂ)‖^j ≤ (∑ i ∈ range n, ‖f i‖^j) / n := by
  have h1 : (∑ _ ∈ range n, (n:ℝ)⁻¹) = 1 := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  have h2 := (convexOn_pow (𝕜:=ℝ) j).map_sum_le
    (p:=fun i => ‖f i‖) (fun _ _ => by positivity) h1 (fun i _ => norm_nonneg _)
  simp only [smul_eq_mul, ← mul_sum] at h2
  rw [norm_div,Complex.norm_natCast,div_eq_inv_mul,div_eq_inv_mul]
  exact le_trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) _) h2

theorem raw_moment_win {q : ℕ} [NeZero q] (ho : Odd q) (n j : ℕ) :
    AliasPack.raw q j * (n:ℝ)^(2*j) ≤ ∑ a : ZMod q, ‖win n a‖^(2*j) := by
  unfold AliasPack.raw
  rw [sum_mul]
  calc
    _ ≤ ∑ a ∈ range q,
        (∑ i ∈ range (tailOrder q), ‖win n ((a:ZMod q)*2^(i+1))‖^(2*j)) / (tailOrder q:ℝ) := by
      refine sum_le_sum fun a _ => ?_
      rw [← Complex.norm_natCast n, ← mul_pow, ← norm_mul, win_mean ho]
      exact jensen (tailOrder_pos ho) (fun i => win n ((a:ZMod q)*2^(i+1))) (2*j)
    _ = _ := by
      rw [← sum_div, sum_comm]
      have h (i : ℕ) : (∑ a ∈ range q, ‖win n ((a:ZMod q)*2^(i+1))‖^(2*j)) =
          ∑ a : ZMod q, ‖win n a‖^(2*j) := by
        rw [range_zmod (fun a => ‖win n (a * 2^(i+1))‖^(2*j))]
        let u := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr ho)
        have he : ((u : (ZMod q)ˣ) : ZMod q) = 2 := by
          rw [show u = _ from rfl, ZMod.coe_unitOfCoprime,Nat.cast_ofNat]
        simpa only [Units.mulRight_apply,Units.val_pow_eq_pow_val,he] using
          Equiv.sum_comp (Units.mulRight (u^(i+1))) (fun a : ZMod q => ‖win n a‖^(2*j))
      simp_rw [h]
      rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ (by
        exact_mod_cast (tailOrder_pos ho).ne')]

theorem moment_win {q : ℕ} [NeZero q] (ho : Odd q) (n j : ℕ) :
    AliasPack.prim q j * (n:ℝ)^(2*j) ≤ ∑ a : ZMod q, ‖win n a‖^(2*j) := by
  have hprim : AliasPack.prim q j ≤ AliasPack.raw q j :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  exact (mul_le_mul_of_nonneg_right hprim (by positivity)).trans (raw_moment_win ho n j)

end Dyad
end GBLin.Alias

end

end

/- AliasTailShort -/
section

/-! Short windows for the fourth and sixth moment. The grid computation
follows AliasTailJCount and GoldbachLiLiuGrid.dyadic_pow in
Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8. -/

noncomputable section
namespace GBLin.Alias
open Finset Dyad
open scoped ComplexConjugate

namespace Short

private theorem value_bound {j m : ℕ} (a : Fin j → Fin m) :
    value a ≤ j*2^(m-1) := by
  calc
    _ ≤ ∑ _ : Fin j, (2:ℕ)^(m-1) := by
      refine sum_le_sum fun i _ => Nat.pow_le_pow_right (by decide) ?_
      unfold digits
      have := (a i).isLt
      omega
    _ = _ := by simp

private theorem win_pow {q : ℕ} [NeZero q] (j m : ℕ) (x : ZMod q) :
    win m x ^ j = ∑ a : Fin j → Fin m, ZMod.stdAddChar (x * (value a : ZMod q)) := by
  classical
  unfold win
  rw [Fintype.sum_pow]
  refine sum_congr rfl fun a _ => ?_
  rw [value, Nat.cast_sum, mul_sum]
  simp only [Nat.cast_pow, Nat.cast_ofNat, digits]
  induction (univ : Finset (Fin j)) using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

private theorem win_norm {q : ℕ} [NeZero q] (j m : ℕ) (x : ZMod q) :
    ((‖win m x‖^(2*j):ℝ):ℂ) =
      ∑ a : Fin j → Fin m, ∑ b : Fin j → Fin m,
        ZMod.stdAddChar (x * ((value a : ZMod q) - (value b : ZMod q))) := by
  rw [Nat.mul_comm 2 j,pow_mul,← norm_pow,Complex.sq_norm,← Complex.mul_conj,
    win_pow,map_sum,Finset.sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]

private theorem win_card {q j m : ℕ} [NeZero q] (hs : j * 2^(m-1) < q) :
    (∑ x : ZMod q, ‖win m x‖^(2*j)) =
      ∑ a : Fin j → Fin m,
        (((univ.filter fun b : Fin j → Fin m => value b = value a).card : ℝ) * q) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_sum]
  simp_rw [win_norm, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  simp only [apply_ite Nat.cast, Nat.cast_zero, sub_eq_zero,
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ((value_bound a).trans_lt hs),
    Nat.mod_eq_of_lt ((value_bound b).trans_lt hs), (eq_comm : value b = value a ↔ _)]

theorem raw_bound {q m j c : ℕ} (ho : Odd q) (hm : 0 < m)
    (hs : j * 2^(m-1) < q)
    (hc : ∀ a : Fin j → Fin m,
      (univ.filter fun b : Fin j → Fin m => value b = value a).card ≤ c) :
    AliasPack.raw q j ≤ (q:ℝ) * c / (m:ℝ)^j := by
  let : NeZero q := ⟨ho.pos.ne'⟩
  have h := (raw_moment_win ho m j).trans_eq (win_card hs)
  have h' := h.trans (sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right
    (show (((univ.filter fun b : Fin j → Fin m => value b = value a).card : ℝ)) ≤ c by
      exact_mod_cast hc a) (Nat.cast_nonneg (α := ℝ) q)))
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.mul_comm 2 j,pow_mul] at h'
  rw [le_div_iff₀ (by positivity : (0:ℝ) < (m:ℝ)^j)]
  exact le_of_mul_le_mul_right (h'.trans_eq (by ring) |>.trans' (le_of_eq (by ring)))
    (by positivity : (0:ℝ) < (m:ℝ)^j)

end Short

theorem raw_short_two {q m : ℕ} (ho : Odd q) (hm : 12 ≤ m) (hq : 2^m ≤ q) :
    AliasPack.raw q 2 ≤ (q:ℝ) * 2 / (m:ℝ)^2 := by
  have hs : 2 * 2^(m-1) < q := by
    have h2 : 2 * 2^(m-1) = 2^m := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    obtain ⟨k,hk⟩ := ho
    omega
  simpa only [Nat.cast_ofNat] using Short.raw_bound ho (by omega) hs Short.card_two

theorem raw_short_three {q m : ℕ} (ho : Odd q) (hm : 12 ≤ m) (hq : 2^m * 2 ≤ q) :
    AliasPack.raw q 3 ≤ (q:ℝ) * 6 / (m:ℝ)^3 := by
  have hs : 3 * 2^(m-1) < q := by
    have h2 : 2 * 2^(m-1) = 2^m := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hp : 0 < (2:ℕ)^(m-1) := by positivity
    omega
  simpa only [Nat.cast_ofNat] using Short.raw_bound ho (by omega) hs Short.card_three

end GBLin.Alias

end

end

/- AliasCarryDefs -/
section

/-! Counts of equal sums of two ordered lists of eleven powers of two. -/
namespace GBLin.Alias

def C (n : ℕ) : ℕ :=
  ((Finset.univ : Finset ((Fin 11 → Fin n) × (Fin 11 → Fin n))).filter fun p =>
    (∑ i, 2 ^ (p.1 i).val : ℕ) = ∑ i, 2 ^ (p.2 i).val).card

end GBLin.Alias

end

/- AliasTailJCount -/
section

/-!
The short binary orbit on a grid only sees exact coincidences. The
character expansion uses the argument of GoldbachLiLiuGrid.dyadic_pow
in Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8, with powers starting at 1.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace GBLin.Alias.Dyad

private def freq {n : ℕ} (a : Fin 11 → Fin n) : ℕ := ∑ i, 2^(a i).val

private theorem freq_bound {n : ℕ} (a : Fin 11 → Fin n) :
    freq a ≤ 11*2^(n-1) := by
  calc
    _ ≤ ∑ _ : Fin 11, 2^(n-1) := by
      exact sum_le_sum fun i _ => Nat.pow_le_pow_right (by decide) (by have := (a i).isLt; omega)
    _ = _ := by simp

private theorem char_sum {q : ℕ} [NeZero q] (f : Fin 11 → ZMod q) (s : Finset (Fin 11)) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

private theorem win_pow {q : ℕ} [NeZero q] (n : ℕ) (x : ZMod q) :
    win n x ^ 11 = ∑ a : Fin 11 → Fin n, ZMod.stdAddChar (x * (freq a : ZMod q)) := by
  classical
  unfold win
  rw [Finset.sum_pow']
  simp only [Fintype.piFinset_univ]
  refine sum_congr rfl fun a _ => ?_
  rw [freq,Nat.cast_sum,Finset.mul_sum,char_sum]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

private theorem win_norm {q : ℕ} [NeZero q] (n : ℕ) (x : ZMod q) :
    ((‖win n x‖^(2*11):ℝ):ℂ) =
      ∑ a : (Fin 11 → Fin n) × (Fin 11 → Fin n),
        ZMod.stdAddChar (x * ((freq a.1 : ZMod q) - (freq a.2 : ZMod q))) := by
  rw [Nat.mul_comm 2 11,pow_mul,← norm_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    win_pow,map_sum,Finset.sum_mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]

theorem win_count {q n : ℕ} [NeZero q] (hs : 11 * 2^(n-1) < q) :
    (∑ x : ZMod q, ‖win n x‖^(2*11)) = (C n:ℝ)*q := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  simp_rw [win_norm]
  rw [sum_comm, C,← nsmul_eq_mul,← sum_const, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  change (∑ x : ZMod q, ZMod.stdAddChar (x * ((freq a.1:ZMod q) - (freq a.2:ZMod q)))) =
    if freq a.1 = freq a.2 then (q:ℂ) else 0
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),ZMod.card]
  simp only [apply_ite Nat.cast, Nat.cast_zero, sub_eq_zero,
    ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ((freq_bound a.1).trans_lt hs),
    Nat.mod_eq_of_lt ((freq_bound a.2).trans_lt hs)]

theorem tailMoment_le {q n : ℕ} (ho : Odd q) (hn : 0 < n) (hs : 11 * 2^(n-1) < q) :
    tailMoment q 11 ≤ tailWeight q * ((C n:ℝ)/(n:ℝ)^22) := by
  let : NeZero q := ⟨ho.pos.ne'⟩
  have h := (moment_win ho n 11).trans_eq (win_count hs)
  have h' : AliasPack.prim q 11 ≤ (C n:ℝ)*q/(n:ℝ)^22 := (le_div_iff₀ (by positivity)).mpr h
  exact (div_le_div_of_nonneg_right h' (sq_nonneg (q.totient:ℝ))).trans_eq (by unfold tailWeight; ring)

open GoldbachLiLiuGrid

private theorem grid_win {q : ℕ} [NeZero q] (a n : ℕ) :
    dyadic n ((a:ℝ)/q + 0) = win n ((a:ZMod q)*2) := by
  rw [add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc,← pow_succ', show (a:ZMod q) * 2 ^ (i.val+1) =
    (((a:ℤ) * 2 ^ (i.val+1) : ℤ):ZMod q) by push_cast; rfl, ZMod.stdAddChar_coe]
  unfold phase
  push_cast
  congr 1
  ring

theorem count_eq_integral (n : ℕ) :
    (C n : ℝ) = ∫ t in (0:ℝ)..1, ‖dyadic n t‖^(2*11) := by
  let q := 2*(11*2^n)+1
  have hq : 0 < q := by unfold q; positivity
  have ho : Odd q := ⟨_,rfl⟩
  let : NeZero q := ⟨hq.ne'⟩
  have hsmall : 11*2^n < q := by unfold q; omega
  have hs : 11*2^(n-1) < q :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))) hsmall
  rw [← dyadic_even_grid_moment q n 11 0 hsmall]
  simp_rw [grid_win]
  rw [range_zmod (fun x => ‖win n (x*2)‖^(2*11))]
  let u := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr ho)
  have he : ((u : (ZMod q)ˣ):ZMod q) = 2 := by
    rw [show u = _ from rfl,ZMod.coe_unitOfCoprime,Nat.cast_ofNat]
  have hu := Equiv.sum_comp (Units.mulRight u) (fun x : ZMod q => ‖win n x‖^(2*11))
  simp only [Units.mulRight_apply,he] at hu
  rw [hu,win_count hs,mul_div_cancel_right₀ _ (by positivity)]

end GBLin.Alias.Dyad

end

end

/- AliasTailJSeries -/
section

/-!
Beyond 180 binary powers the exponential moment estimate of
GoldbachLiLiuGrid is sufficient. We optimize its parameter and bound the
entire remaining series by an elementary telescoping difference.
-/

noncomputable section
open Finset GoldbachLiLiuGrid
namespace GBLin.Alias.Dyad

private theorem exp_bound : 4 * (2:ℝ)^11 * ((2*11).factorial:ℝ) * Real.exp 11 ≤
    (10:ℝ)^15 * 22^11 := by
  have h : Real.exp 11 ≤ (2.72:ℝ)^11 := by
    have e : Real.exp 11 = (Real.exp 1)^11 := by simpa only [Nat.cast_ofNat,mul_one] using Real.exp_nat_mul 1 11
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
  refine (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ 4 * (2:ℝ)^11 * ((2*11).factorial:ℝ))).trans ?_
  norm_num [Nat.factorial]

theorem count_upper {n : ℕ} (hn : 0 < n) :
    (C n:ℝ)/(n:ℝ)^22 ≤ (10:ℝ)^15/(n:ℝ)^11 := by
  have hn' : 0 < (n:ℝ) := by positivity
  let t := Real.sqrt (22/(n:ℝ))
  have ht : 0 < t := by unfold t; positivity
  have ht2 : t^2 = 22/(n:ℝ) := Real.sq_sqrt (by positivity)
  have h := continuous_even_moment_le n 11 ht
  rw [← count_eq_integral, pow_mul t 2 11, ht2, show (n:ℝ) * (22/n)/2 = 11 by field_simp; ring] at h
  refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (n:ℝ)^22)).trans ?_
  rw [div_pow]
  field_simp
  rw [mul_comm ((22:ℝ)^11)]
  exact exp_bound

private lemma count_step {n : ℕ} (hn : 0 < n) :
    (C (n+1):ℝ)/((n+1:ℕ):ℝ)^22 ≤ (10:ℝ)^14/(n:ℝ)^10 - (10:ℝ)^14/((n+1:ℕ):ℝ)^10 := by
  refine (count_upper (n:=n+1) (by omega)).trans ?_
  have hn' : 0 < (n:ℝ) := by positivity
  have h0 : 0 ≤ 1/(n:ℝ) := by positivity
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/n by linarith only [h0]) 10
  rw [show (1:ℝ)+1/n = ((n:ℝ)+1)/n by field_simp, div_pow] at h
  norm_num at h
  rw [← div_eq_mul_inv] at h
  have hl : 1 + 10 / ((n:ℝ)+1) ≤ ((n:ℝ)+1)^10/n^10 := by
    refine le_trans ?_ h
    gcongr
    linarith
  push_cast
  calc
    _ = ((1 + 10/((n:ℝ)+1)) - 1) * ((10:ℝ)^14 / ((n:ℝ)+1)^10) := by field_simp; ring
    _ ≤ (((n:ℝ)+1)^10/(n:ℝ)^10 - 1) * ((10:ℝ)^14/((n:ℝ)+1)^10) :=
      mul_le_mul_of_nonneg_right (sub_le_sub hl le_rfl) (by positivity)
    _ = _ := by field_simp

theorem unified_sum {E : ℝ}
    (hc : (∑ n ∈ Icc 30 180, (C n:ℝ)/(n:ℝ)^22) ≤ E)
    (N : ℕ) (hN : 180 ≤ N) :
    (∑ n ∈ Icc 30 N, (C n:ℝ)/(n:ℝ)^22) + (10:ℝ)^14/(N:ℝ)^10 ≤ E + 0.00000000281 := by
  induction N, hN using Nat.le_induction with
  | base =>
    exact add_le_add hc (by norm_num)
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega)]
    linarith only [ih,count_step (n:=n) (by omega)]

end GBLin.Alias.Dyad

end

end

/- AliasTailDyad -/
section

/-!
A uniform dyadic totient estimate for odd denominators. The elementary
comparison product at the odd indices telescopes with quotient
`(k+1)^2 / (k*(k+2))` for `k ≥ 2`.
-/

noncomputable section
open Finset
namespace GBLin.Alias
namespace Dyad

private def excess (p : ℕ) : ℝ := 2 * p / ((p:ℝ)-1)^2

private lemma excess_nonneg (p : ℕ) : 0 ≤ excess p := by
  unfold excess
  positivity

private lemma product_aux (n : ℕ) :
    ∏ k ∈ Icc 1 (n+1), (1 + 1/(2*(k:ℝ)^2)) ≤ 9/4 * ((n:ℝ)+2)/((n:ℝ)+3) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega)]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    push_cast
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]

private lemma product_le (P : Finset ℕ) (hP : ∀ p ∈ P, Odd p ∧ 2 ≤ p) :
    ∏ p ∈ P, (1 + excess p / p) ≤ 9/4 := by
  let N := P.sup id
  have hi (p : ℕ) (hp : p ∈ P) : p/2 ∈ Icc 1 (N+1) := by
    have hN : p ≤ N := le_sup (f:=id) hp
    have hlo := (hP p hp).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun p : ℕ => p/2) ↑P := by
    intro p hp q hq h
    obtain ⟨a,ha⟩ := (hP p hp).1
    obtain ⟨b,hb⟩ := (hP q hq).1
    dsimp only at h
    omega
  let f (k : ℕ) := 1 + 1/(2*(k:ℝ)^2)
  calc
    _ = ∏ k ∈ P.image (fun p => p/2), f k := by
      rw [prod_image hinj]
      apply prod_congr rfl
      intro p hp
      obtain ⟨a,ha⟩ := (hP p hp).1
      have hd : p/2 = a := by omega
      have hap : 0 < a := by have := (hP p hp).2; omega
      rw [hd,ha]
      unfold f excess
      push_cast
      rw [add_sub_cancel_right]
      field_simp
    _ ≤ ∏ k ∈ Icc 1 (N+1), f k := by
      apply prod_le_prod_of_subset_of_one_le₀
      · exact image_subset_iff.mpr hi
      · intro k _
        unfold f
        positivity
      · intro k _ _
        exact le_add_of_nonneg_right (by positivity)
    _ ≤ 9/4 * ((N:ℝ)+2)/((N:ℝ)+3) := product_aux N
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      linarith

private lemma ratio (q : ℕ) (hq : 0 < q) :
    ((q:ℝ) / (q.totient : ℝ))^2 ≤ ∏ p ∈ q.primeFactors, (1 + excess p) := by
  have e : ((q:ℝ) / (q.totient:ℝ)) =
      ∏ p ∈ q.primeFactors, (p:ℝ) / ((p-1:ℕ):ℝ) := by
    rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod]
    have hp : 0 < ∏ p ∈ q.primeFactors, (p-1) := prod_pos fun p h =>
      Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt
    have ht := Nat.totient_pos.mpr hq
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm _ (q.totient:ℝ)]
    exact_mod_cast (Nat.totient_mul_prod_primeFactors q).symm
  rw [e, ← prod_pow]
  apply prod_le_prod₀
  · intro _ _
    positivity
  intro p hp
  have h := (Nat.prime_of_mem_primeFactors hp).one_lt
  have h' : (1:ℝ) < p := by exact_mod_cast h
  rw [Nat.cast_sub h.le,Nat.cast_one]
  unfold excess
  field_simp
  linarith

private lemma mult_sum {N d : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, 0 < q ∧ d ∣ q ∧ N ≤ q ∧ q < 2*N) :
    ∑ q ∈ S, (1:ℝ)/q ≤ 1/(d:ℝ) := by
  rcases S.eq_empty_or_nonempty with hs|hs
  · rw [hs,sum_empty]
    positivity
  let m := S.min' hs
  have hm : m ∈ S := S.min'_mem hs
  obtain ⟨h0,hd,hN,_⟩ := hS m hm
  have hd₀ := Nat.pos_of_dvd_of_pos hd h0
  have hc : S.card ≤ m/d := by
    have h : S.card ≤ (Ico (m/d) (2*(m/d))).card := by
      apply card_le_card_of_injOn (fun q => q/d)
      · intro q hq
        obtain ⟨_,hdq,_,hq'⟩ := hS q hq
        refine mem_Ico.mpr ⟨Nat.div_le_div_right (S.min'_le q hq), ?_⟩
        apply Nat.lt_of_mul_lt_mul_right (a:=d)
        rw [Nat.div_mul_cancel hdq,mul_assoc,Nat.div_mul_cancel hd]
        omega
      · intro q hq r hr e
        have h := congrArg (· * d) e
        rwa [Nat.div_mul_cancel (hS q hq).2.1,Nat.div_mul_cancel (hS r hr).2.1] at h
    rw [Nat.card_Ico] at h
    omega
  calc
    _ ≤ ∑ _ ∈ S, (1:ℝ)/m := by
      refine sum_le_sum fun q hq => div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact_mod_cast S.min'_le q hq
    _ ≤ ((m:ℝ)/d)*(1/m) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans Nat.cast_div_le) (by positivity)
    _ = _ := by field_simp

private lemma sum_ratio {N : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, Odd q ∧ N ≤ q ∧ q < 2*N) :
    (∑ q ∈ S, tailWeight q) ≤ 9/4 := by
  let P := S.biUnion Nat.primeFactors
  have hP (p : ℕ) (hp : p ∈ P) : Odd p ∧ 2 ≤ p := by
    obtain ⟨q,hq,hpq⟩ := mem_biUnion.mp hp
    exact ⟨(hS q hq).1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpq),
      (Nat.prime_of_mem_primeFactors hpq).two_le⟩
  have hm (q : ℕ) (hq : q ∈ S) :
      ((q:ℝ) / (q.totient:ℝ))^2 ≤
        ∑ t ∈ P.powerset, if t ⊆ q.primeFactors then ∏ p ∈ t, excess p else 0 := by
    refine (ratio q (hS q hq).1.pos).trans_eq ?_
    have hqP : q.primeFactors ⊆ P := fun _ hp => mem_biUnion.mpr ⟨q,hq,hp⟩
    have e : P.powerset.filter (fun t => t ⊆ q.primeFactors) = q.primeFactors.powerset := by
      ext t
      simp only [mem_filter,mem_powerset,and_iff_right_iff_imp]
      exact fun ht => ht.trans hqP
    rw [prod_one_add, ← sum_filter, e]
  have hm' (q : ℕ) (hq : q ∈ S) : tailWeight q ≤
      ∑ t ∈ P.powerset, if t ⊆ q.primeFactors then (1:ℝ)/q * ∏ p ∈ t, excess p else 0 := by
    have hp := (hS q hq).1.pos
    have h := mul_le_mul_of_nonneg_left (hm q hq) (show 0 ≤ (1:ℝ)/q by positivity)
    rw [mul_sum] at h
    simp only [mul_ite,mul_zero] at h
    refine le_trans (le_of_eq ?_) h
    unfold tailWeight
    field_simp
  refine (sum_le_sum hm').trans (le_trans ?_ (product_le P hP))
  rw [sum_comm,prod_one_add]
  refine sum_le_sum fun t _ => ?_
  let d := ∏ p ∈ t, p
  have hd (q : ℕ) (h : q ∈ S.filter fun q => t ⊆ q.primeFactors) :
      0 < q ∧ d ∣ q ∧ N ≤ q ∧ q < 2*N := by
    obtain ⟨hq,hsub⟩ := mem_filter.mp h
    exact ⟨(hS q hq).1.pos,(prod_dvd_prod_of_subset _ _ id hsub).trans
      (Nat.prod_primeFactors_dvd q),(hS q hq).2⟩
  rw [← sum_filter, ← sum_mul, prod_div_distrib, ← Nat.cast_prod]
  exact (mul_le_mul_of_nonneg_right (mult_sum hd)
    (prod_nonneg (fun p _ => excess_nonneg p))).trans_eq (by unfold d; ring)

end Dyad

theorem dyad_weight_sharp (S : Finset ℕ) (m : ℕ)
    (hS : ∀ q ∈ S, Odd q ∧ 2^m ≤ q ∧ q < 2^(m+1)) :
    (∑ q ∈ S, tailWeight q) ≤ 9/4 := by
  simp_rw [pow_succ'] at hS
  exact Dyad.sum_ratio hS

theorem dyad_weight (S : Finset ℕ) (m : ℕ)
    (hS : ∀ q ∈ S, Odd q ∧ 2^m ≤ q ∧ q < 2^(m+1)) :
    (∑ q ∈ S, tailWeight q) ≤ 9/2 := (dyad_weight_sharp S m hS).trans (by norm_num)

end GBLin.Alias

end

end

/- AliasTailJBound -/
section

/-!
For the block beginning at `2^(n+3)` the sums of eleven frequencies
below `2^n` cannot wrap modulo any denominator in the block.
-/
noncomputable section
namespace GBLin.Alias
open Finset

theorem Dyad.moment_block (S : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hS : ∀ q ∈ S, Odd q ∧ 2^(n+3) ≤ q ∧ q < 2^(n+3+1)) :
    (∑ q ∈ S, tailMoment q 11) ≤ 9/4 * ((C n:ℝ)/(n:ℝ)^22) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (dyad_weight_sharp S _ hS) (by positivity :
    0 ≤ (C n:ℝ)/(n:ℝ)^22))
  rw [sum_mul]
  refine sum_le_sum fun q hq => Dyad.tailMoment_le (hS q hq).1 hn ?_
  refine lt_of_lt_of_le ?_ (hS q hq).2.1
  rw [show n+3 = n-1+4 by omega, pow_add]
  have h := Nat.two_pow_pos (n-1)
  omega

theorem tail_J_of_carry_general {E : ℝ}
    (hc : (∑ n ∈ Icc 30 180, (C n:ℝ)/(n:ℝ)^22) ≤ E)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (hmin : ∀ q ∈ S, 2^33 ≤ q) :
    (∑ q ∈ S, tailMoment q 11) ≤ 9/4 * (E + 0.00000000281) := by
  let N := 180 + S.sup id
  let d (q : ℕ) := Nat.log 2 q - 3
  have h₀ (q : ℕ) (hq : q ∈ S) : 33 ≤ Nat.log 2 q := by
    simpa only [Nat.log_pow (show 1 < 2 by decide)] using Nat.log_mono_right (b:=2) (hmin q hq)
  have hmap (q : ℕ) (hq : q ∈ S) : d q ∈ Icc 30 N := by
    have hN : q ≤ S.sup id := le_sup (f:=id) hq
    have hh := h₀ q hq
    have h' := Nat.log_le_self 2 q
    unfold d N
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hh := Dyad.unified_sum hc N (by unfold N; omega)
  have htotal := le_trans (le_add_of_nonneg_right (by positivity)) hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left htotal (by norm_num : (0:ℝ) ≤ 9/4))
  rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
  refine sum_le_sum fun n hn => Dyad.moment_block _ (by have := (mem_Icc.mp hn).1; omega) ?_
  intro q hq
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  have hl := h₀ q hq
  have ho := (hS q hq).1
  unfold d at he
  rw [show n+3 = Nat.log 2 q by omega]
  exact ⟨ho,Nat.pow_log_le_self 2 ho.pos.ne',Nat.lt_pow_succ_log_self (by decide) q⟩

theorem tail_J_of_carry
    (hc : (∑ n ∈ Icc 30 180, (C n:ℝ)/(n:ℝ)^22) ≤ 0.00000007)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (hmin : ∀ q ∈ S, 2^33 ≤ q) :
    (∑ q ∈ S, tailMoment q 11) ≤ 0.000000381 := by
  exact (tail_J_of_carry_general hc S hS hmin).trans (by norm_num)

end GBLin.Alias

end

end

/- AliasCarryPack -/
section

/-! Integer digit extraction for evaluating weighted two-variable convolutions. -/
namespace GBLin.Alias.Carry

open Finset

private theorem low_lt {ι : Type} (s : Finset ι) (f e : ι → ℕ)
    {B : ℕ} (h : ∑ t ∈ s, f t < B) (k : ℕ) :
    (∑ t ∈ s, if e t < k then f t * B ^ (e t) else 0) < B ^ k := by
  have hp : 0 < B := Nat.zero_lt_of_lt h
  cases k with
  | zero => simp
  | succ k =>
    calc
      _ ≤ ∑ t ∈ s, f t * B ^ k := by
        refine sum_le_sum fun t _ => ?_
        split
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by omega))
        · exact Nat.zero_le _
      _ < B ^ (k+1) := by
        rw [← sum_mul, pow_succ']
        exact Nat.mul_lt_mul_of_pos_right h (pow_pos hp _)

theorem digit_sum {ι : Type} (s : Finset ι) (f e : ι → ℕ)
    {B : ℕ} (h : ∑ t ∈ s, f t < B) (k : ℕ) :
    (∑ t ∈ s, f t * B ^ (e t)) / B ^ k % B =
      ∑ t ∈ s, if e t = k then f t else 0 := by
  have hp : 0 < B := Nat.zero_lt_of_lt h
  have h0 := low_lt s f e h k
  have h1 : (∑ t ∈ s, if e t = k then f t else 0) < B :=
    lt_of_le_of_lt (sum_le_sum fun t _ => by split <;> simp) h
  have decomp : (∑ t ∈ s, f t * B ^ (e t)) =
      (∑ t ∈ s, if e t < k then f t * B ^ (e t) else 0) +
      B ^ k * ((∑ t ∈ s, if e t = k then f t else 0) +
        B * ∑ t ∈ s, if k < e t then f t * B ^ (e t - (k+1)) else 0) := by
    rw [mul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rcases lt_trichotomy (e t) k with hl | he | hg
    · simp [hl, hl.ne, hl.not_gt]
    · simp [he, mul_comm]
    · simp only [hg.not_gt, hg.ne', hg, ↓reduceIte, zero_add]
      conv_lhs => rw [show e t = k + 1 + (e t - (k + 1)) by omega, pow_add, pow_succ]
      ac_rfl
  rw [decomp, Nat.add_mul_div_left _ _ (pow_pos hp k), Nat.div_eq_of_lt h0, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]

theorem digit_range (x B k m : ℕ) :
    x / B ^ k % B ^ m =
    ∑ r ∈ range m, (x / B ^ (k+r) % B) * B ^ r := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [sum_range_succ, pow_succ, Nat.mod_mul, ih, Nat.div_div_eq_div_mul, ← pow_add]
    rw [mul_comm (B ^ m)]


/-- Each coefficient fits in a base-2^256 digit. Spacing of 23 digits
between rows allows multiplication before truncation to indices below 12. -/
def base : ℕ := 2 ^ 256

def slot (i j : ℕ) : ℕ := i + 23 * j

def pack (f : ℕ → ℕ → ℕ) : ℕ :=
  ∑ j ∈ range 12, ∑ i ∈ range 12, f i j * base ^ slot i j

theorem slot_eq {a b i j : ℕ} (ha : a ≤ 22) (hi : i ≤ 22) :
    slot a b = slot i j ↔ a = i ∧ b = j := by
  unfold slot
  omega

theorem read_pack (f : ℕ → ℕ → ℕ) (h : (∑ j ∈ range 12, ∑ i ∈ range 12, f i j) < base)
    {i j : ℕ} (hi : i < 12) (hj : j < 12) :
    pack f / base ^ slot i j % base = f i j := by
  have h0 : (∑ t ∈ range 12 ×ˢ range 12, f t.2 t.1) < base := by
    simpa only [sum_product] using h
  have h1 := digit_sum _ _ (fun t => slot t.2 t.1) h0 (slot i j)
  simp only [sum_product] at h1
  refine h1.trans ?_
  rw [sum_eq_single_of_mem j (mem_range.mpr hj), sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp
  · intro a ha hne
    have ha' := mem_range.mp ha
    simp [slot_eq (a := a) (i := i) (by omega) (by omega), hne]
  · intro b _ hne
    refine sum_eq_zero fun a ha => ?_
    have ha' := mem_range.mp ha
    simp [slot_eq (a := a) (i := i) (by omega) (by omega), hne]

def many (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.rec 0 (fun j acc => Nat.add acc (f j)) k

theorem many_eq (f : ℕ → ℕ) (k : ℕ) : many f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [many]
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    rfl

def idx (i j : ℕ) : ℕ := Nat.mul 256 (Nat.add i (Nat.mul 23 j))

def shift (i j v : ℕ) : ℕ := Nat.shiftLeft v (idx i j)

theorem pow_idx (i j : ℕ) : 2 ^ idx i j = base ^ slot i j := by
  unfold base
  rw [← pow_mul]
  rfl

theorem shift_eq (i j v : ℕ) : shift i j v = v * base ^ slot i j := by
  change v <<< idx i j = _
  rw [Nat.shiftLeft_eq, pow_idx]

def restrict (v : ℕ) : ℕ :=
  many (fun j => shift 0 j (Nat.mod (Nat.shiftRight v (idx 0 j)) (Nat.shiftLeft 1 3072))) 12

private theorem mask_len (m : ℕ) : 1 <<< (256*m) = base ^ m := by
  rw [Nat.shiftLeft_eq, one_mul, pow_mul, base]

theorem restrict_eq (v : ℕ) :
    restrict v = pack fun i j => v / base ^ slot i j % base := by
  unfold restrict pack
  rw [many_eq]
  refine sum_congr rfl fun j _ => ?_
  rw [shift_eq]
  change (v >>> idx 0 j % (1 <<< 3072)) * base ^ slot 0 j = _
  rw [Nat.shiftRight_eq_div_pow, pow_idx, show 1 <<< 3072 = base ^ 12 from mask_len 12, digit_range, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← pow_add, show slot 0 j + i = slot i j by unfold slot; omega,
    show i + slot 0 j = slot i j by unfold slot; omega]

end GBLin.Alias.Carry

end

/- AliasCarryConv -/
section

/-! Pack a whole bivariate convolution as multiplication of integers.
We use a bound on the sum of *all* coefficients to exclude carries. -/

namespace GBLin.Alias.Carry

open Finset

private theorem isolate (f : ℕ → ℕ → ℕ) {i j a b : ℕ}
    (hi : i < 12) (hj : j < 12) (ha : a < 12) :
    (∑ y ∈ range 12, ∑ x ∈ range 12,
      if slot (a+x) (b+y) = slot i j then f x y else 0) =
      if b ≤ j then (if a ≤ i then f (i-a) (j-b) else 0) else 0 := by
  rw [sum_eq_single_of_mem (j-b) (mem_range.mpr (by omega)),
    sum_eq_single_of_mem (i-a) (mem_range.mpr (by omega))]
  · simp only [slot_eq (a := a+(i-a)) (i := i) (by omega) (by omega)]
    split_ifs <;> first | rfl | omega
  · intro x hx hx'
    have hx0 := mem_range.mp hx
    simp [slot_eq (a := a+x) (i := i) (by omega) (by omega), show a+x ≠ i by omega]
  · intro y _ hy'
    refine sum_eq_zero fun x hx => ?_
    have hx0 := mem_range.mp hx
    simp [slot_eq (a := a+x) (i := i) (by omega) (by omega), show b+y ≠ j by omega]

private theorem cut {i : ℕ} (hi : i < 12) (f : ℕ → ℕ) :
    (∑ a ∈ range 12, if a ≤ i then f a else 0) = ∑ a ∈ range (i+1), f a := by
  rw [← sum_filter]
  have : (range 12).filter (· ≤ i) = range (i+1) := by
    ext
    simp
    omega
  rw [this]

private theorem conv_cell (K F : ℕ → ℕ → ℕ) {i j : ℕ} (hi : i < 12) (hj : j < 12) :
    (∑ b ∈ range 12, ∑ a ∈ range 12, ∑ y ∈ range 12, ∑ x ∈ range 12,
      if slot (a+x) (b+y) = slot i j then K a b * F x y else 0) =
    ∑ b ∈ range (j+1), ∑ a ∈ range (i+1), K a b * F (i-a) (j-b) := by
  rw [← cut hj]
  refine sum_congr rfl fun b _ => ?_
  rw [← cut hi]
  by_cases h : b ≤ j
  · simp only [h, ↓reduceIte]
    refine sum_congr rfl fun a ha => ?_
    simpa only [h, ↓reduceIte] using
      isolate (fun x y => K a b * F x y) (b := b) hi hj (mem_range.mp ha)
  · simp only [h, ↓reduceIte]
    refine sum_eq_zero fun a ha => ?_
    simpa only [h, ↓reduceIte] using
      isolate (fun x y => K a b * F x y) (b := b) hi hj (mem_range.mp ha)

/-- Simultaneous convolution for the 23 possible input carries. -/
def conv (K F : ℕ → ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  ∑ d ∈ range 23, ∑ b ∈ range (j+1), ∑ a ∈ range (i+1),
    K d a b * F d (i-a) (j-b)

private theorem mul_pack (K F : ℕ → ℕ → ℕ) :
    pack K * pack F =
    ∑ b ∈ range 12, ∑ a ∈ range 12, ∑ y ∈ range 12, ∑ x ∈ range 12,
      K a b * F x y * base ^ slot (a+x) (b+y) := by
  unfold pack
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [show slot (a+x) (b+y) = slot a b + slot x y by unfold slot; omega, pow_add]
  ac_rfl

private def box : Finset (ℕ × (ℕ × ℕ) × ℕ × ℕ) := range 23 ×ˢ ((range 12 ×ˢ range 12) ×ˢ (range 12 ×ˢ range 12))

private def gain (K F : ℕ → ℕ → ℕ → ℕ) (t : ℕ × (ℕ × ℕ) × ℕ × ℕ) :=
  K t.1 t.2.1.2 t.2.1.1 * F t.1 t.2.2.2 t.2.2.1

private def col (t : ℕ × (ℕ × ℕ) × ℕ × ℕ) :=
  slot (t.2.1.2 + t.2.2.2) (t.2.1.1 + t.2.2.1)

private theorem gain_size :
    23 * (12*12 * (12*12)) * (39916800 ^ 2 * 180 ^ 22) < base := by decide +kernel

private theorem gain_sum (K F : ℕ → ℕ → ℕ → ℕ)
    (hK : ∀ d a b, K d a b ≤ 39916800 ^ 2)
    (hF : ∀ d x y, F d x y ≤ 180 ^ 22) :
    (∑ t ∈ box, gain K F t) < base := by
  calc
    _ ≤ ∑ _ ∈ box, 39916800 ^ 2 * 180 ^ 22 := by
      exact sum_le_sum fun t _ => Nat.mul_le_mul (hK _ _ _) (hF _ _ _)
    _ < base := by
      simp only [sum_const, smul_eq_mul, box, card_product, card_range]
      exact gain_size

private theorem read_conv (K F : ℕ → ℕ → ℕ → ℕ)
    (hK : ∀ d a b, K d a b ≤ 39916800 ^ 2)
    (hF : ∀ d x y, F d x y ≤ 180 ^ 22)
    {i j : ℕ} (hi : i < 12) (hj : j < 12) :
    (∑ d ∈ range 23, pack (K d) * pack (F d)) / base ^ slot i j % base =
      conv K F i j := by
  have ht := digit_sum box (gain K F) col (gain_sum K F hK hF) (slot i j)
  simp only [box, sum_product, gain, col] at ht
  simp only [mul_pack]
  refine ht.trans ?_
  exact sum_congr rfl fun d _ => conv_cell (K d) (F d) hi hj

theorem pack_conv (K F : ℕ → ℕ → ℕ → ℕ)
    (hK : ∀ d a b, K d a b ≤ 39916800 ^ 2)
    (hF : ∀ d x y, F d x y ≤ 180 ^ 22) :
    restrict (∑ d ∈ range 23, pack (K d) * pack (F d)) = pack (conv K F) := by
  rw [restrict_eq]
  unfold pack
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  exact congrArg (· * base ^ slot i j) (read_conv K F hK hF (mem_range.mp hi) (mem_range.mp hj))

end GBLin.Alias.Carry

end

/- AliasCarryCount -/
section

/-! Binary carries for equal sums of powers of two. The carry is stored with
offset eleven. The two remaining tuple lengths are allowed to differ. -/

namespace GBLin.Alias.Carry

open Finset

def total {i n : ℕ} (x : Fin i → Fin n) : ℕ := ∑ r, 2 ^ (x r).val

def cnt (n i j c : ℕ) : ℕ :=
  ∑ x : Fin i → Fin n, ∑ y : Fin j → Fin n, if c + total x = 11 + total y then 1 else 0

theorem cnt_diag (n : ℕ) : cnt n 11 11 11 = C n := by
  unfold cnt C
  simp only [Nat.add_left_cancel_iff]
  rw [← Fintype.sum_prod_type (fun p : (Fin 11 → Fin n) × (Fin 11 → Fin n) =>
      if total p.1 = total p.2 then 1 else (0 : ℕ)), sum_boole, Nat.cast_id]
  rfl

theorem cnt_le (n i j c : ℕ) : cnt n i j c ≤ n ^ i * n ^ j := by
  unfold cnt
  calc
    _ ≤ ∑ _ : Fin i → Fin n, ∑ _ : Fin j → Fin n, (1 : ℕ) := by
      exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> simp
    _ = _ := by simp

theorem cnt_zero (i j c : ℕ) :
    cnt 0 i j c = if i = 0 ∧ j = 0 ∧ c = 11 then 1 else 0 := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      simp [cnt, total]
    · have h := cnt_le 0 0 j c
      simpa [hj, zero_pow hj] using h
  · have h := cnt_le 0 i j c
    simpa [hi, zero_pow hi] using h

open Polynomial in
private theorem split_tuple (n i : ℕ) (f : ℕ → ℕ) :
    (∑ x : Fin i → Fin (n+1), f (total x)) =
      ∑ a ∈ range (i+1), i.choose a * ∑ x : Fin (i-a) → Fin n, f (a + 2 * total x) := by
  let T : ℕ[X] →+ ℕ :=
    { toFun := fun p => p.sum (fun k c => c * f k)
      map_zero' := by simp
      map_add' := by
        intro p q
        exact sum_add_index p q _ (by simp) (by simp [add_mul]) }
  have hT (d : ℕ) : T (X ^ d) = f d := by
    change (X ^ d : ℕ[X]).sum (fun k c => c * f k) = f d
    rw [X_pow_eq_monomial, sum_monomial_index, one_mul]
    simp
  have h : (∑ x : Fin i → Fin (n+1), (X : ℕ[X]) ^ total x) =
      ∑ a ∈ range (i+1), i.choose a •
        (∑ x : Fin (i-a) → Fin n, (X : ℕ[X]) ^ (a + 2 * total x)) := by
    calc
      _ = (∑ r : Fin (n+1), (X : ℕ[X]) ^ (2 ^ r.val)) ^ i := by
        rw [Fintype.sum_pow]
        simp only [prod_pow_eq_pow_sum, total]
      _ = _ := by
        rw [Fin.sum_univ_succ, add_pow]
        simp only [Fin.val_zero, pow_zero, pow_one, Fin.val_succ]
        refine sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_pow, ← Nat.cast_smul_eq_nsmul ℕ[X], smul_eq_mul, mul_comm _ (i.choose a : ℕ[X])]
        rw [mul_sum]
        congr 1
        refine sum_congr rfl fun x _ => ?_
        simp only [prod_pow_eq_pow_sum, pow_succ', ← mul_sum, ← pow_add, total]
  simpa only [map_sum, map_nsmul, hT, smul_eq_mul] using congrArg T h

private theorem split_pair (n i j : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ x : Fin i → Fin (n+1), ∑ y : Fin j → Fin (n+1), f (total x) (total y)) =
    ∑ a ∈ range (i+1), ∑ b ∈ range (j+1), i.choose a * j.choose b *
      ∑ x : Fin (i-a) → Fin n, ∑ y : Fin (j-b) → Fin n,
        f (a + 2 * total x) (b + 2 * total y) := by
  rw [split_tuple n i (fun s => ∑ y : Fin j → Fin (n+1), f s (total y))]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [split_tuple n j]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_sum, mul_assoc]

private theorem carry_point {a b c : ℕ} (ha : a ≤ 11) (hb : b ≤ 11) (hc : c ≤ 22)
    (x y : ℕ) :
    (if c + (a + 2*x) = 11 + (b + 2*y) then 1 else (0 : ℕ)) =
      ∑ d ∈ range 23, if c + a + 11 = 2*d + b then
        (if d + x = 11 + y then 1 else 0) else 0 := by
  split
  · rename_i h
    let d := (c + a + 11 - b) / 2
    rw [sum_eq_single_of_mem d (mem_range.mpr (by dsimp [d]; omega))]
    · simp [show c + a + 11 = 2*d + b by dsimp [d]; omega,
        show d + x = 11 + y by dsimp [d]; omega]
    · intro u _ hne
      simp [show c + a + 11 ≠ 2*u + b by dsimp [d] at hne; omega]
  · symm
    apply sum_eq_zero
    intro d _
    split <;> [split; skip] <;> omega

theorem cnt_succ (n : ℕ) {i j c : ℕ} (hi : i ≤ 11) (hj : j ≤ 11) (hc : c ≤ 22) :
    cnt (n+1) i j c =
      ∑ a ∈ range (i+1), ∑ b ∈ range (j+1), i.choose a * j.choose b *
        ∑ d ∈ range 23, if c + a + 11 = 2*d + b then cnt n (i-a) (j-b) d else 0 := by
  unfold cnt
  refine (split_pair n i j (fun x y => if c + x = 11 + y then 1 else 0)).trans ?_
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have ha' := Nat.le_trans (Nat.le_of_lt_succ (mem_range.mp ha)) hi
  have hb' := Nat.le_trans (Nat.le_of_lt_succ (mem_range.mp hb)) hj
  apply congrArg (i.choose a * j.choose b * ·)
  simp_rw [carry_point ha' hb' hc]
  simp_rw [sum_comm (s := (univ : Finset (Fin (j-b) → Fin n))) (t := range 23)]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : c + a + 11 = 2*d + b <;> simp [h]

end GBLin.Alias.Carry

end

/- AliasCarryScale -/
section

/-! Exponential generating coefficients with a common factorial denominator.
The normalization turns the two binomial weights into ordinary convolution. -/

namespace GBLin.Alias.Carry

open Finset

def w (i : ℕ) : ℕ := Nat.div 39916800 i.factorial

private theorem w_factorial {i : ℕ} (hi : i ≤ 11) : w i * i.factorial = 39916800 := by
  exact Nat.div_mul_cancel (show i.factorial ∣ 39916800 by
    rw [show 39916800 = Nat.factorial 11 by decide +kernel]
    exact Nat.factorial_dvd_factorial hi)

private theorem w_pair {a i : ℕ} (ha : a ≤ i) (hi : i ≤ 11) :
    w a * w (i-a) = 39916800 * w i * i.choose a := by
  apply Nat.mul_right_cancel (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos (i-a)))
  calc
    _ = (w a * a.factorial) * (w (i-a) * (i-a).factorial) := by ac_rfl
    _ = 39916800 * 39916800 := by rw [w_factorial (ha.trans hi), w_factorial (by omega)]
    _ = 39916800 * (w i * (i.choose a * a.factorial * (i-a).factorial)) := by
      rw [Nat.choose_mul_factorial_mul_factorial ha, w_factorial hi]
    _ = _ := by ac_rfl

private theorem w_small : ∀ i : Fin 12, w i.val ≤ 180 ^ (11 - i.val) := by decide +kernel

private theorem w_mul_le {n : ℕ} (hn : n ≤ 180) (i : ℕ) : w i * n ^ i ≤ 180 ^ 11 := by
  by_cases hi : i < 12
  · calc
      _ ≤ 180 ^ (11-i) * 180 ^ i :=
        Nat.mul_le_mul (w_small ⟨i, hi⟩) (Nat.pow_le_pow_left hn i)
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  · have h : 39916800 < i.factorial :=
      lt_of_lt_of_le (show 39916800 < Nat.factorial 12 by decide +kernel)
        (Nat.factorial_le (by omega))
    have hw : w i = 0 := Nat.div_eq_of_lt h
    simp [hw]

def K (c d a b : ℕ) : ℕ :=
  if c + a + 11 = 2 * d + b then w a * w b else 0

def tab (n d i j : ℕ) : ℕ := w i * w j * cnt n i j d

theorem K_le (c d a b : ℕ) : K c d a b ≤ 39916800 ^ 2 := by
  unfold K
  split
  · rw [sq]
    exact Nat.mul_le_mul (Nat.div_le_self 39916800 a.factorial)
      (Nat.div_le_self 39916800 b.factorial)
  · exact Nat.zero_le _

theorem tab_le {n : ℕ} (hn : n ≤ 180) (d i j : ℕ) : tab n d i j ≤ 180 ^ 22 := by
  calc
    _ ≤ w i * w j * (n ^ i * n ^ j) := Nat.mul_le_mul_left _ (cnt_le n i j d)
    _ = w i * n ^ i * (w j * n ^ j) := by ac_rfl
    _ ≤ 180 ^ 11 * 180 ^ 11 := Nat.mul_le_mul (w_mul_le hn i) (w_mul_le hn j)
    _ = _ := by rw [← pow_add]

private theorem conv_summand (n c d : ℕ) {i j a b : ℕ}
    (hi : i ≤ 11) (hj : j ≤ 11) (ha : a ≤ i) (hb : b ≤ j) :
    K c d a b * tab n d (i-a) (j-b) =
      39916800 ^ 2 * (w i * w j * (i.choose a * j.choose b *
        (if c + a + 11 = 2*d + b then cnt n (i-a) (j-b) d else 0))) := by
  unfold K tab
  split
  · calc
      _ = (w a * w (i-a)) * (w b * w (j-b)) * cnt n (i-a) (j-b) d := by ac_rfl
      _ = _ := by rw [w_pair ha hi, w_pair hb hj, sq]; ac_rfl
  · simp

theorem conv_tab (n : ℕ) {i j c : ℕ} (hi : i ≤ 11) (hj : j ≤ 11) (hc : c ≤ 22) :
    conv (K c) (tab n) i j = 39916800 ^ 2 * tab (n+1) c i j := by
  unfold conv
  rw [sum_comm]
  simp_rw [sum_comm (s := range 23) (t := range (i+1))]
  rw [sum_comm]
  conv_rhs => rw [tab, cnt_succ n hi hj hc]
  simp only [mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun d _ => ?_
  exact conv_summand n c d hi hj (Nat.le_of_lt_succ (mem_range.mp ha))
    (Nat.le_of_lt_succ (mem_range.mp hb))

theorem pack_tab_zero (c : ℕ) :
    pack (tab 0 c) = if c = 11 then 1593350922240000 else 0 := by
  unfold pack
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by decide)),
      sum_eq_single_of_mem 0 (mem_range.mpr (by decide))]
  · by_cases h : c = 11 <;> simp [tab, cnt_zero, h, slot, show w 0 = 39916800 by decide +kernel]
  · intro i _ h
    simp [tab, cnt_zero, h]
  · intro j _ h
    simp [tab, cnt_zero, h]

theorem pack_tab_step {n c : ℕ} (hn : n ≤ 180) (hc : c ≤ 22) :
    restrict (∑ d ∈ range 23, pack (K c d) * pack (tab n d)) =
      39916800 ^ 2 * pack (tab (n+1) c) := by
  rw [pack_conv _ _ (K_le c) (tab_le hn)]
  unfold pack
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [conv_tab n (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj)) hc,
    mul_assoc]

theorem pack_tab_read {n : ℕ} (hn : n ≤ 180) :
    pack (tab n 11) / base ^ slot 11 11 % base = C n := by
  have h : (∑ j ∈ range 12, ∑ i ∈ range 12, tab n 11 i j) < base := by
    calc
      _ ≤ ∑ _j ∈ range 12, ∑ _i ∈ range 12, (180 : ℕ) ^ 22 :=
        sum_le_sum fun j _ => sum_le_sum fun i _ => tab_le hn 11 i j
      _ < base := by simp only [sum_const, smul_eq_mul, card_range]; decide +kernel
  rw [read_pack _ h (by decide) (by decide), tab, cnt_diag, show w 11 = 1 by decide +kernel]
  simp

end GBLin.Alias.Carry

end

/- AliasCarryAlgo -/
section

/-! Evaluation of the carry recursion by exact integer operations. -/
namespace GBLin.Alias.Carry

open Finset

def ker (c d : ℕ) : ℕ :=
  many (fun b => many (fun a =>
    bif Nat.beq (Nat.add (Nat.add c a) 11) (Nat.add (Nat.mul 2 d) b)
    then shift a b (Nat.mul (w a) (w b)) else 0) 12) 12

def layer (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun c => bif Nat.beq c 11 then 1593350922240000 else 0)
    (fun _ f c => Nat.div (restrict (many (fun d => Nat.mul (ker c d) (f d)) 23)) 1593350922240000) n

def val (n : ℕ) : ℕ := Nat.mod (Nat.shiftRight (layer n 11) (idx 11 11)) base

/-- One unit of rounding slack at precision 10^(-15). -/
def tally (n : ℕ) : ℕ := Nat.add 1 (Nat.div (Nat.mul (val n) 1000000000000000) (Nat.pow n 22))

def score : ℕ := many (fun i => tally (Nat.add 30 i)) 151

private theorem ker_eq (c d : ℕ) : ker c d = pack (K c d) := by
  simp only [ker, pack, many_eq, Bool.cond_eq_ite, Nat.beq_eq, shift_eq]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  change (if c + a + 11 = 2*d + b then w a * w b * base ^ slot a b else 0) = _
  unfold K
  split <;> simp

private theorem layer_succ (n c : ℕ) :
    layer (n+1) c = restrict (∑ d ∈ range 23, ker c d * layer n d) / 39916800 ^ 2 := by
  rw [← many_eq]
  rfl

theorem layer_eq {n c : ℕ} (hn : n ≤ 180) (hc : c ≤ 22) : layer n c = pack (tab n c) := by
  induction n generalizing c with
  | zero =>
    rw [pack_tab_zero]
    change (bif Nat.beq c 11 then 1593350922240000 else 0) = _
    simp only [Bool.cond_eq_ite, Nat.beq_eq]
  | succ n ih =>
    have ht : (∑ d ∈ range 23, ker c d * layer n d) =
        ∑ d ∈ range 23, pack (K c d) * pack (tab n d) := by
      refine sum_congr rfl fun d hd => ?_
      rw [ker_eq, ih (by omega) (Nat.le_of_lt_succ (mem_range.mp hd))]
    rw [layer_succ, ht, pack_tab_step (by omega) hc, Nat.mul_div_cancel_left _ (by decide)]

theorem val_eq {n : ℕ} (hn : n ≤ 180) : val n = C n := by
  change (layer n 11 >>> idx 11 11) % base = C n
  rw [Nat.shiftRight_eq_div_pow, pow_idx, layer_eq hn (by decide), pack_tab_read hn]

theorem tally_bound {n : ℕ} (hn : 0 < n) (hn' : n ≤ 180) :
    (C n : ℝ) / (n : ℝ) ^ 22 ≤ (tally n : ℝ) / 1000000000000000 := by
  have h : C n * 1000000000000000 ≤ tally n * n ^ 22 := by
    change C n * 1000000000000000 ≤ (1 + val n * 1000000000000000 / n ^ 22) * n ^ 22
    rw [val_eq hn', add_comm 1, mul_comm _ (n ^ 22)]
    exact (Nat.lt_mul_div_succ _ (pow_pos hn _)).le
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast h

theorem carry_le_score :
    (∑ n ∈ Icc 30 180, (C n : ℝ) / (n : ℝ) ^ 22) ≤ (score : ℝ) / 1000000000000000 := by
  have hi : (Icc 30 180 : Finset ℕ) = Ico 30 181 := by
    ext
    simp
    omega
  have hs : score = ∑ n ∈ Icc 30 180, tally n := by
    rw [hi, sum_Ico_eq_sum_range, score, many_eq]
    rfl
  rw [hs, Nat.cast_sum, Finset.sum_div]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn, hn'⟩ := mem_Icc.mp hn
  exact tally_bound (by omega) hn'

end GBLin.Alias.Carry

end

/- AliasCarry -/
section

/-! Finite moment budget from binary carries, with upward rounding. -/

namespace GBLin.Alias

open Finset

theorem Carry.score_eq : Carry.score = 63167907 := by decide +kernel

theorem carry_sum :
    (∑ n ∈ Icc 30 180, (C n : ℝ) / (n : ℝ) ^ 22) ≤ 0.000000381 / 6 := by
  refine Carry.carry_le_score.trans ?_
  rw [Carry.score_eq]
  norm_num

end GBLin.Alias

end

/- AliasTailJ -/
section

/-! The finite carry certificate and the remaining dyadic series. -/
namespace GBLin.Alias
open Finset

theorem tail_J (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (hmin : ∀ q ∈ S, 2^33 ≤ q) :
    (∑ q ∈ S, tailMoment q 11) ≤ 0.000000381 := by
  exact tail_J_of_carry (carry_sum.trans (by norm_num)) S hS hmin

theorem tail_J_sharp (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (hmin : ∀ q ∈ S, 2^33 ≤ q) :
    (∑ q ∈ S, tailMoment q 11) ≤ 0.00000015 := by
  exact (tail_J_of_carry_general carry_sum S hS hmin).trans (by norm_num)

end GBLin.Alias

end

/- AliasTailJ26 -/
section

/-!
Extension to the preceding seven blocks. The score conversion here
specializes the argument of AliasCarryAlgo.carry_le_score.
-/
namespace GBLin.Alias
open Finset

private def smallScore : ℕ := Carry.many (fun i => Carry.tally (Nat.add 23 i)) 7

private theorem smallScore_eq : smallScore = 927213509 := by decide +kernel

private theorem cost_through_29 :
    (∑ n ∈ Icc 23 29, (C n:ℝ)/(n:ℝ)^22) ≤ 0.000000928 := by
  have hi : (Icc 23 29 : Finset ℕ) = Ico 23 30 := by
    ext
    simp
    omega
  have hs : smallScore = ∑ n ∈ Icc 23 29, Carry.tally n := by
    rw [hi, sum_Ico_eq_sum_range, smallScore, Carry.many_eq]
    rfl
  refine le_trans (b:=(smallScore : ℝ)/1000000000000000) ?_ (by rw [smallScore_eq]; norm_num)
  rw [hs, Nat.cast_sum, Finset.sum_div]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn, hn'⟩ := mem_Icc.mp hn
  exact Carry.tally_bound (by omega) (by omega)

private theorem tail_J26_to_J33
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (hmin : ∀ q ∈ S, 2^26 ≤ q) (hmax : ∀ q ∈ S, q < 2^33) :
    (∑ q ∈ S, tailMoment q 11) ≤ 9/4 * 0.000000928 := by
  let d (q : ℕ) := Nat.log 2 q - 3
  have h₀ (q : ℕ) (hq : q ∈ S) : 26 ≤ Nat.log 2 q := by
    simpa only [Nat.log_pow (show 1 < 2 by decide)] using Nat.log_mono_right (b:=2) (hmin q hq)
  have hmap (q : ℕ) (hq : q ∈ S) : d q ∈ Icc 23 29 := by
    have hh := h₀ q hq
    have he : Nat.log 2 q < 33 := by
      by_contra! e
      exact (hmax q hq).not_ge ((Nat.pow_le_pow_right (show 0 < 2 by decide) e).trans
        (Nat.pow_log_le_self 2 (hS q hq).1.pos.ne'))
    unfold d
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost_through_29 (by norm_num : (0:ℝ) ≤ 9/4))
  rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
  refine sum_le_sum fun n hn => Dyad.moment_block _ (by have := (mem_Icc.mp hn).1; omega) ?_
  intro q hq
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  have hl := h₀ q hq
  have ho := (hS q hq).1
  unfold d at he
  rw [show n+3 = Nat.log 2 q by omega]
  exact ⟨ho,Nat.pow_log_le_self 2 ho.pos.ne',Nat.lt_pow_succ_log_self (by decide) q⟩

theorem tail_J26 (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (hmin : ∀ q ∈ S, 2^26 ≤ q) :
    (∑ q ∈ S, tailMoment q 11) ≤ 0.00000224 := by
  rw [← sum_filter_add_sum_filter_not S (fun q => 2^33 ≤ q)]
  refine (add_le_add (tail_J_sharp _ (fun q hq => hS q (mem_filter.mp hq).1)
    (fun _ hq => (mem_filter.mp hq).2)) (tail_J26_to_J33 _
      (fun q hq => hS q (mem_filter.mp hq).1)
      (fun q hq => hmin q (mem_filter.mp hq).1)
      (fun _ hq => not_le.mp (mem_filter.mp hq).2))).trans (by norm_num)

end GBLin.Alias

end

/- AliasTailMiddleBound -/
section

/-! For orders exceeding ten thousand, a low-degree majorant and
the eleventh moment suffice in place of further table evaluation. -/

namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix

private theorem middle_scalar {y : ℝ} (hy : 0 ≤ y) {P : Prop} [Decidable P]
    (hp : ¬P → y ≤ 0.672) :
    (7*y + 4700*y^2 + 90000*y^3) / 20000 ≤
      2.2*y + 9.1*(if P then y^11 else 0) := by
  split_ifs with h
  · have hrem : 0 ≤ 9.1*(y^8 + 2*0.75*y^7 + 3*0.75^2*y^6 + 4*0.75^3*y^5 +
        5*0.75^4*y^4 + 6*0.75^5*y^3 + 7*0.75^6*y^2 + 8*0.75^7*y + 9*0.75^8) - 7.5 := by
      linarith only [hy, pow_nonneg hy 2, pow_nonneg hy 3, pow_nonneg hy 4,
        pow_nonneg hy 5, pow_nonneg hy 6, pow_nonneg hy 7, pow_nonneg hy 8]
    have h' : 0 ≤ 2.2 - 0.00035 - 0.235*y - 4.5*y^2 + 9.1*y^10 := by
      linarith only [mul_nonneg hrem (sq_nonneg (y-0.75)),
        sq_nonneg (y-0.75-998071/6553600/6),hy]
    linarith only [mul_nonneg hy h']
  · have h' : 7 + 4700*y + 90000*y^2 ≤ 20000*2.2 := by
      linarith only [hp h, pow_le_pow_left₀ hy (hp h) 2]
    linarith only [mul_le_mul_of_nonneg_right h' hy]

private theorem middle_point {q : ℕ} (ho : Odd q) (ht : 10000 < tailOrder q) :
    AliasPack.g q ≤ 2.2 * (tailWeight q / tailOrder q) +
      9.1 * (if 2^26 ≤ q then tailMoment q 11 else 0) := by
  have he := sum_le_sum (s:=openNumerators q) (fun a ha =>
    middle_scalar (sq_nonneg ‖oddOrbitLimit q a‖) (P:=2^26 ≤ q) (by
      intro h
      have hQ : (q:ℝ) < 2^26 := by exact_mod_cast lt_of_not_ge h
      have hT : (10000:ℝ) < tailOrder q := by exact_mod_cast ht
      refine (AliasPack.point_bound ho (h:=tailOrder q) rfl ha).trans ?_
      rw [div_le_iff₀ (by positivity)]
      linarith only [hQ, pow_le_pow_left₀ (show (0:ℝ) ≤ 10000 by norm_num) hT.le 2]))
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_ite_irrel, sum_const_zero] at he
  have hh : (7*AliasPack.prim q 1 + 4700*AliasPack.prim q 2 +
        90000*AliasPack.prim q 3)/20000 ≤
      2.2*AliasPack.prim q 1 + 9.1*(if 2^26 ≤ q then AliasPack.prim q 11 else 0) := by
    unfold AliasPack.prim
    simpa only [pow_mul, mul_one] using he
  refine le_trans ?_ (add_le_add_left
      (mul_le_mul_of_nonneg_left (tailMoment_first ho) (by norm_num : (0:ℝ) ≤ 2.2)) _)
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right hh
    (sq_nonneg (q.totient:ℝ))).trans_eq ?_)
  · unfold AliasPack.g
    ring
  · unfold tailMoment
    split_ifs <;> ring

theorem tail_known_high_of
    (hK : (∑ n ∈ Icc 10001 150000, A n / (n:ℝ)) ≤ 0.000078)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (_hmin : ∀ q ∈ S, 16384 ≤ q) (ht : ∀ q ∈ S, tailOrder q ≤ 150000)
    (hk : ∀ q ∈ S, tailKnown q) (hl : ∀ q ∈ S, 10000 < tailOrder q) :
    (∑ q ∈ S, AliasPack.g q) ≤ 0.000194 := by
  have hmap (q : ℕ) (hq : q ∈ S) : tailOrder q ∈ Icc 10001 150000 :=
    mem_Icc.mpr ⟨hl q hq, ht q hq⟩
  have hsum : (∑ q ∈ S, tailWeight q / tailOrder q) ≤ 0.000078 := by
    refine le_trans ?_ hK
    rw [← sum_fiberwise_of_maps_to hmap]
    refine sum_le_sum fun n _ => ?_
    unfold A
    rw [sum_div]
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (s :=
      S.filter (fun q => tailOrder q = n)) ?_ ?_)
    · exact sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2]
    · intro q hq
      obtain ⟨hQ,hN⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_knownQ.mpr ⟨(hS q hQ).1,(hS q hQ).2,hk q hQ⟩,hN⟩
    · exact fun _ _ _ => div_nonneg (tailWeight_nonneg _) (by positivity)
  have hj := tail_J26 (S.filter fun q => 2^26 ≤ q)
    (fun q hq => hS q (mem_filter.mp hq).1) (fun _ hq => (mem_filter.mp hq).2)
  rw [sum_filter] at hj
  refine (sum_le_sum (s:=S) fun q hq => middle_point (hS q hq).1 (hl q hq)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith only [hsum,hj]

end GBLin.Alias

end
