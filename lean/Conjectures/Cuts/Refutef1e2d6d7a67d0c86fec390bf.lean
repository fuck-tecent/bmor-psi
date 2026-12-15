import Mathlib
import Conjectures.Goldbach.VinogradovThreePrimes
open Finset Filter GoldbachMajorArc
namespace ED
noncomputable section
open scoped Classical
def good (q : ℕ) [NeZero q] := (univ : Finset (ZMod q)).filter fun a => IsUnit a ∧ IsUnit (a+6)
set_option maxHeartbeats 1600000 in
lemma mult {p q : ℕ} [NeZero p] [NeZero q] (h : p.Coprime q) :
    (good (p*q)).card ≤ (good p).card * (good q).card := by
  rw [← card_product]
  let e := ZMod.chineseRemainder h
  apply card_le_card_of_injOn e _ e.injective.injOn
  intro a ha
  obtain ⟨hu,hv⟩ := (mem_filter.mp ha).2
  have h1 := hu.map e
  have h2 := hv.map e
  rw [map_add, map_ofNat] at h2
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1.map (RingHom.fst _ _),h2.map (RingHom.fst _ _)⟩,
    mem_filter.mpr ⟨mem_univ _,h1.map (RingHom.snd _ _),h2.map (RingHom.snd _ _)⟩⟩

set_option maxHeartbeats 1600000 in
lemma onep (p : ℕ) [hp : Fact p.Prime] (h : 6 < p) :
    (1 + 1/(p:ℝ)) * (good p).card ≤ (p.totient:ℝ) := by
  have hn : (6 : ZMod p) ≠ 0 := by
    exact_mod_cast (show (↑(6:ℕ) : ZMod p) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) h)
  have hc : (good p).card + 2 ≤ p := by
    have hd : Disjoint (good p) {0,-6} := by
      simp [disjoint_left, good, isUnit_iff_ne_zero]
      exact fun a ha hb => ⟨ha, fun e => hb (by rw [e, neg_add_cancel])⟩
    have hh := card_le_univ (good p ∪ {0,-6})
    rw [card_union_of_disjoint hd, card_pair (by simpa using hn : (0:ZMod p) ≠ -6), ZMod.card] at hh
    exact hh
  rw [Nat.totient_prime hp.out, Nat.cast_sub (by omega), Nat.cast_one]
  have hc' : ((good p).card : ℝ) + 2 ≤ p := by exact_mod_cast hc
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  rw [add_mul, one_mul, one_div, ← div_eq_inv_mul]
  linarith [(div_le_one hp').mpr (show ((good p).card : ℝ) ≤ p by linarith)]

set_option maxHeartbeats 1600000 in
lemma sparse (K : ℝ) (hk : 0 < K) :
    ∃ (q : ℕ) (_ : NeZero q), K * (good q).card < (q.totient:ℝ) := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c := K + 6) (by intro i; simp)
  intro s
  let t := s.filter fun p => 6 < p.val
  have aux (u : Finset Nat.Primes) (hu : ∀ p ∈ u, 6 < p.val) :
      ∃ (q : ℕ) (_ : NeZero q), q = ∏ p ∈ u, p.val ∧
        (1 + ∑ p ∈ u, 1 / (p.val:ℝ)) * (good q).card ≤ (q.totient:ℝ) := by
    induction u using Finset.induction_on with
    | empty =>
      refine ⟨1,inferInstance,by simp,?_⟩
      have hc := card_le_univ (good 1)
      rw [ZMod.card] at hc
      simpa using (show ((good 1).card : ℝ) ≤ 1 by exact_mod_cast hc)
    | @insert p u hp ih =>
      obtain ⟨q,hq,eq,hb⟩ := ih fun i hi => hu i (mem_insert_of_mem hi)
      letI : Fact p.val.Prime := ⟨p.property⟩
      have hc : p.val.Coprime q := by
        rw [eq, Nat.coprime_prod_right_iff]
        intro r hr
        exact (Nat.coprime_primes p.property r.property).mpr (fun e => hp (Subtype.ext e ▸ hr))
      refine ⟨p.val*q,inferInstance,by rw [prod_insert hp,eq],?_⟩
      rw [sum_insert hp, Nat.totient_mul hc, Nat.cast_mul]
      have ha := onep p.val (hu p (mem_insert_self ..))
      have hm := mult hc
      let z := ∑ i ∈ u, 1 / (i.val:ℝ)
      calc
        _ ≤ ((1 + 1/(p.val:ℝ)) * (1+z)) * ((good p.val).card * ((good q).card:ℝ)) := by
          gcongr
          · change 1 + (1/(p.val:ℝ) + z) ≤ _
            nlinarith [show 0 ≤ 1/(p.val:ℝ)*z by unfold z; positivity]
          · exact_mod_cast hm
        _ ≤ _ := by
          rw [mul_mul_mul_comm]
          exact mul_le_mul ha hb (by positivity) (by positivity)
  obtain ⟨q,hq,_,hb⟩ := aux t fun i hi => (mem_filter.mp hi).2
  have hp : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hh := h q hq
  have hg : (0:ℝ) < (good q).card := pos_of_mul_pos_right (hp.trans_le hh) hk.le
  have ht := (mul_le_mul_iff_left₀ hg).mp (hb.trans hh)
  have hs : (s \ t).card ≤ 6 := by
    rw [← show (Icc 1 6 : Finset ℕ).card = 6 by decide]
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro i hi
    have hi := mem_sdiff.mp hi
    have hi2 : i.val ≤ 6 := le_of_not_gt fun h => hi.2 (mem_filter.mpr ⟨hi.1,h⟩)
    exact mem_Icc.mpr ⟨i.property.one_le,hi2⟩
  rw [← sum_sdiff (filter_subset (fun p : Nat.Primes => 6 < p.val) s)]
  have hh' : ∑ p ∈ s \ t, 1/(p.val:ℝ) ≤ 6 := by
    calc
      _ ≤ ∑ _p ∈ s \ t, (1:ℝ) := sum_le_sum fun p _ => one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (by exact_mod_cast p.property.one_le) |>.trans (by norm_num)
      _ ≤ _ := by simp; exact_mod_cast hs
  change (∑ p ∈ s \ t, 1/(p.val:ℝ)) + (∑ p ∈ t, 1/(p.val:ℝ)) ≤ _
  linarith
-- Bounds adapted from Conjectures.Goldbach.Red2PolylogProgressionPrimeDensity.

set_option maxHeartbeats 1600000 in
lemma pw_nonneg (k : ℕ) : 0 ≤ primeWeight k := by
  unfold primeWeight
  split_ifs with hk
  · exact Real.log_nonneg (by exact_mod_cast hk.one_le)
  · rfl

set_option maxHeartbeats 1600000 in
lemma pw_le (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) : primeWeight k ≤ Real.log n := by
  unfold primeWeight
  split_ifs with hp
  · exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hk)
  · exact Real.log_nonneg (by exact_mod_cast hn)

set_option maxHeartbeats 1600000 in
lemma nat_log_two_le {u : ℕ} (hu : 1 ≤ u) :
    (Nat.log 2 u : ℝ) ≤ 2 * Real.log u := by
  have hL : 0 ≤ Real.log u := Real.log_nonneg (by exact_mod_cast hu)
  have h₂ := Real.log_two_gt_d9
  have h := Real.natLog_le_logb u 2
  simp only [Nat.cast_ofNat, Real.logb] at h
  refine h.trans ((div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr ?_)
  nlinarith only [mul_nonneg hL (show 0 ≤ 2 * Real.log 2 - 1 by linarith)]

set_option maxHeartbeats 1600000 in
lemma scales : ∀ᶠ n : ℕ in atTop, 16 ≤ n ∧ 8 ≤ Real.log n ∧
    (Real.log n)^12 ≤ Real.sqrt n ∧ (3/4 : ℝ)*(n : ℝ) ≤ Chebyshev.theta n := by
  have hpow := (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (12 : ℝ) (s := 1/2) (by norm_num)).filter_mono (show Filter.map (fun n : ℕ => (n : ℝ)) atTop ≤ atTop from tendsto_natCast_atTop_atTop)
  have ht := (Chebyshev.tendsto_theta_div_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_const_lt (show (3/4 : ℝ) < 1 by norm_num)
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 8
  filter_upwards [hpow, ht, hl, eventually_ge_atTop (16 : ℕ)] with n hp ht hl hn
  refine ⟨hn, hl, ?_, ?_⟩
  · have hh : (Real.log (n : ℝ))^((12 : ℕ) : ℝ) ≤ (n : ℝ)^(1/2 : ℝ) := hp
    rw [Real.rpow_natCast] at hh
    simpa only [Real.sqrt_eq_rpow] using hh
  · have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact le_of_lt ((lt_div_iff₀ hnp).mp ht)

set_option maxHeartbeats 1600000 in
lemma count_weight (n q a : ℕ) (hn : 1 ≤ n) :
    (((range n).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ) * Real.log n ≤
      2 * classMass (n+1) q (a % q) + (Real.sqrt n + 1) * Real.log n := by
  classical
  let T := (range n).filter (fun p => p.Prime ∧ p % q = a % q)
  let U := T.filter (fun (p : ℕ) => (p : ℝ) ≤ Real.sqrt n)
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hs : U ⊆ range (⌊Real.sqrt (n : ℝ)⌋₊ + 1) := by
    intro p hp
    have h := (mem_filter.mp hp).2
    exact mem_range.mpr (by have hh := Nat.le_floor h; omega)
  have hc : (U.card : ℝ) ≤ Real.sqrt n + 1 := by
    have h := card_le_card hs
    have hr : (U.card : ℝ) ≤ (⌊Real.sqrt (n : ℝ)⌋₊ : ℝ)+1 := by exact_mod_cast (by simpa using h : U.card ≤ ⌊Real.sqrt (n : ℝ)⌋₊+1)
    linarith [Nat.floor_le (Real.sqrt_nonneg (n : ℝ))]
  have hpoint : ∀ p ∈ T, Real.log (n : ℝ) ≤ 2 * primeWeight p + if p ∈ U then Real.log (n : ℝ) else 0 := by
    intro p hp
    by_cases hu : p ∈ U
    · simp only [hu, ite_true]
      linarith [pw_nonneg p]
    · have h := (mem_filter.mp hp).2.1
      have hlarge : Real.sqrt (n : ℝ) < p := by
        have hh : ¬ (p : ℝ) ≤ Real.sqrt (n : ℝ) := by simpa [U, hp] using hu
        exact lt_of_not_ge hh
      have hlo := Real.log_le_log (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0<n))) hlarge.le
      rw [Real.log_sqrt (Nat.cast_nonneg n)] at hlo
      simp only [hu, ite_false, add_zero, primeWeight, h, ite_true]
      linarith
  have htotal : ∑ p ∈ T, primeWeight p ≤ classMass (n+1) q (a % q) := by
    apply sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => pw_nonneg k)
    intro p hp
    have h := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp h.1; omega), h.2.2⟩
  have hsum := sum_le_sum hpoint
  have huSum : (∑ p ∈ T, if p ∈ U then Real.log (n : ℝ) else 0) = U.card * Real.log (n : ℝ) := by
    rw [← sum_filter]
    have heq : T.filter (fun p => p ∈ U) = U := by
      ext p
      simp [U, and_assoc]
    rw [heq]; simp
  simp only [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hsum
  rw [huSum] at hsum
  have hh := mul_le_mul_of_nonneg_right hc hL
  exact hsum.trans (by linarith)
def P (n r : ℕ) := (range n).filter fun p => Nat.Prime p ∧ r < p
def fiber {q : ℕ} (s : Finset ℕ) (a : ZMod q) := s.filter fun p : ℕ => (p:ZMod q) = a

set_option maxHeartbeats 1600000 in
lemma ap (q r : ℕ) [NeZero q] :
    ∀ᶠ n : ℕ in atTop, ∀ a : ZMod q, IsUnit a →
    (n:ℝ) / q.totient ≤ 2 * (fiber (P n r) a).card * Real.log n ∧
    (fiber (P n 2) a).card * Real.log n ≤ 5 * ((n:ℝ) / q.totient) := by
  obtain ⟨M,hM,x,hx,he⟩ := prime_progression_error 1 1 (by norm_num) (by norm_num)
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    (100 * (M+1) * ((q:ℝ)+1) + r + 10)
  filter_upwards [scales,hl,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x] with n hn hl hx'
  intro a ha
  obtain ⟨hn,h8,hpow,_⟩ := hn
  let L := Real.log (n:ℝ)
  let R := Real.sqrt (n:ℝ)
  change 100 * (M+1) * ((q:ℝ)+1) + r + 10 ≤ L at hl
  have hL : 1 ≤ L := by unfold L; linarith
  have hLp : 0 < L := by linarith
  have hq := NeZero.pos q
  have hf : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hfq : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hqL : (q:ℝ) ≤ L := by nlinarith
  have hfL := hfq.trans hqL
  have hrL : (r:ℝ)+2 ≤ L := by nlinarith
  have hR : L^4 ≤ R := (pow_le_pow_right₀ hL (by decide : 4 ≤ 12)).trans hpow
  have hLR : L ≤ R := le_trans (by simpa using pow_le_pow_right₀ hL (by decide : 1 ≤ 4)) hR
  have hR2 : R^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have hn' : 1 ≤ n := by omega
  have hsmall : 32 * (R*L) ≤ (n:ℝ) / q.totient := by
    apply (le_div_iff₀ hf).mpr
    calc
      _ ≤ 32 * (R*L) * L := by gcongr
      _ = R * (32 * L^2) := by ring
      _ ≤ R * R := by
        have hL8 : 8 ≤ L := h8
        have : 32 * L^2 ≤ L^4 := by nlinarith [show 0 ≤ L^2 * (L^2-32) by apply mul_nonneg (sq_nonneg _); nlinarith]
        exact mul_le_mul_of_nonneg_left (this.trans hR) (by unfold R; positivity)
      _ = _ := by linarith
  have hmain : 8 * (M * n * L⁻¹) ≤ (n:ℝ) / q.totient := by
    rw [le_div_iff₀ hf, show 8 * (M * n * L⁻¹) * q.totient = (8*M*q.totient)*n/L by ring,div_le_iff₀ hLp]
    have hh : 8*M*q.totient ≤ L := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) n)]
  have hcop : a.val.Coprime q := (ZMod.isUnit_iff_coprime _ _).mp (by simpa using ha)
  have hmass := he n q a.val hx' hq (by rw [Real.rpow_one]; exact hqL) a.val_lt hcop
  rw [Real.rpow_neg hLp.le,Real.rpow_one] at hmass
  have hm : (Nat.log 2 n:ℝ) * Real.log q ≤ 2*R*L := by
    have hlg : Real.log q ≤ R := (Real.log_le_self (by positivity : (0:ℝ) ≤ q)).trans (hqL.trans hLR)
    rw [mul_right_comm 2 R L]
    exact mul_le_mul (nat_log_two_le hn') hlg (Real.log_nonneg (by exact_mod_cast hq)) (by positivity)
  change |classMass (n+1) q a.val - (n:ℝ)/q.totient| ≤ M*n*L⁻¹ + _ + 2*R*L at hmass
  have hval (p : ℕ) : (p:ZMod q) = a ↔ p % q = a.val := by
    rw [← (ZMod.val_injective q).eq_iff,ZMod.val_natCast]
  constructor
  · have hc : classMass (n+1) q a.val ≤ ((fiber (P n r) a).card:ℝ)*L + (r+2:ℝ)*L := by
      let S := fiber (P n r) a ∪ range (r+1) ∪ {n}
      have hcard : (S.card:ℝ) ≤ (fiber (P n r) a).card + (r+2:ℝ) := by
        have hs : S.card ≤ (fiber (P n r) a).card + (r+2) := by
          unfold S
          have h := card_union_le (fiber (P n r) a) (range (r+1))
          rw [card_range] at h
          exact (card_union_le _ _).trans (by rw [card_singleton]; omega)
        exact_mod_cast hs
      unfold classMass
      rw [← add_mul]
      calc
        _ ≤ ∑ p ∈ (range (n+1)).filter (fun k => k % q = a.val), if p ∈ S then L else 0 := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hp,hpa⟩ := mem_filter.mp hp
          have hpn := mem_range.mp hp
          split
          · exact pw_le n p hn' (by omega)
          · rename_i h
            have hnp : ¬ p.Prime := by
              intro hpr
              apply h
              simp [S,fiber,P,hval,hpa,hpr]
              omega
            simp [primeWeight,hnp]
        _ ≤ _ := by
          rw [← sum_filter,sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.mpr (card_le_card (fun _ hi => (mem_filter.mp hi).2))) hcard) hLp.le
    change (n:ℝ) / q.totient ≤ 2 * (fiber (P n r) a).card * L
    linarith only [show 0 ≤ R*L by unfold R; positivity,hc,(abs_le.mp hmass).1,hm,hsmall,hmain,mul_le_mul_of_nonneg_right (hrL.trans hLR) hLp.le]
  · have hu := count_weight n q a.val hn'
    rw [Nat.mod_eq_of_lt a.val_lt] at hu
    have hsub : fiber (P n 2) a ⊆ (range n).filter (fun p => p.Prime ∧ p % q = a.val) := by
      intro p hp
      simp only [fiber,P,mem_filter,hval] at hp ⊢
      exact ⟨hp.1.1,hp.1.2.1,hp.2⟩
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) hLp.le).trans
    apply hu.trans
    change 2 * classMass (n+1) q a.val + (R+1)*L ≤ _
    linarith only [(abs_le.mp hmass).2,hm,hsmall,hmain,mul_le_mul_of_nonneg_right (hL.trans hLR) hLp.le,mul_nonneg (hL.trans hLR |>.trans' zero_le_one) hLp.le]

def pairs {q : ℕ} (s : Finset ℕ) (b : ZMod q) :=
  (s ×ˢ s).filter fun z : ℕ × ℕ => (z.1:ZMod q) + z.2 = b

set_option maxHeartbeats 1600000 in
lemma pairSum {q : ℕ} [NeZero q] (s : Finset ℕ) (b : ZMod q) :
    ((pairs s b).card:ℝ) = ∑ a : ZMod q, ((fiber s a).card:ℝ) * (fiber s (b-a)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun z : ℕ × ℕ => (z.1:ZMod q)) (t := univ)
    (fun _ _ => mem_univ _), Nat.cast_sum]
  apply sum_congr rfl
  intro a _
  rw [← Nat.cast_mul, ← card_product]
  congr 2
  ext ⟨x,y⟩
  simp only [pairs, fiber,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨⟨hx,hy⟩,he⟩,ha⟩
    exact ⟨⟨hx,ha⟩,hy,eq_sub_iff_add_eq.mpr (by rw [← ha,add_comm]; exact he)⟩
  · rintro ⟨⟨hx,ha⟩,hy,he⟩
    exact ⟨⟨⟨hx,hy⟩,by rw [ha,he]; abel⟩,ha⟩

set_option maxHeartbeats 1600000 in
lemma nonunit {n q : ℕ} [NeZero q] (a : ZMod q) (ha : ¬IsUnit a) :
    (fiber (P n 2) a).card ≤ q+1 := by
  rw [← card_range (q+1)]
  apply card_le_card
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  have hpr := (mem_filter.mp hp).2.1
  have hdiv : p ∣ q := by
    by_contra hh
    exact ha (he ▸ (ZMod.isUnit_iff_coprime p q).mpr (hpr.coprime_iff_not_dvd.mpr hh))
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (NeZero.pos _) hdiv))

set_option maxHeartbeats 1600000 in
lemma opposite : ∃ (q : ℕ) (_ : NeZero q) (n : ℕ),
    2 * (pairs (P (5*n) 2) (-6:ZMod q)).card < (pairs (P n 20000) (0:ZMod q)).card := by
  obtain ⟨q,hq,hsp⟩ := sparse 10000 (by norm_num)
  have hpos := NeZero.pos q
  have hf : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hpos
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    (500 * q * ((q:ℝ)+1))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ap q 20000)
  obtain ⟨n,⟨hn,h8,hpow,_⟩,hL,hN'⟩ := (scales.and (hl.and (eventually_ge_atTop N))).exists
  refine ⟨q,hq,n,?_⟩
  let L := Real.log (n:ℝ)
  change 500 * q * ((q:ℝ)+1) ≤ L at hL
  have hL8 : 8 ≤ L := h8
  have hLp : 0 < L := by linarith
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  let X := (n:ℝ) / q.totient / L
  have hX : 0 < X := by unfold X; positivity
  have hlo (a : ZMod q) (ha : IsUnit a) : X/2 ≤ (fiber (P n 20000) a).card := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    unfold X
    rw [div_le_iff₀ hLp]
    linarith only [(hN n hN' a ha).1]
  have hhi (a : ZMod q) (ha : IsUnit a) : ((fiber (P (5*n) 2) a).card:ℝ) ≤ 25 * X := by
    have he := (hN (5*n) (by omega) a ha).2
    have hm : L ≤ Real.log ((5*n:ℕ):ℝ) := Real.log_le_log hn0 (by exact_mod_cast (by omega : n ≤ 5*n))
    have ht := (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)).trans he
    push_cast at ht
    unfold X
    rw [← mul_div_assoc, le_div_iff₀ hLp]
    exact ht.trans_eq (by ring)
  have hu : (q.totient:ℝ) ≤ ((univ : Finset (ZMod q)).filter IsUnit).card := by
    exact_mod_cast (show q.totient ≤ ((univ : Finset (ZMod q)).filter IsUnit).card by
      rw [← ZMod.card_units_eq_totient q,← card_univ]
      apply card_le_card_of_injOn (fun u : (ZMod q)ˣ => u.val) _ Units.val_injective.injOn
      exact fun u _ => mem_filter.mpr ⟨mem_univ _,u.isUnit⟩)
  have low : (q.totient:ℝ) * (X/2)^2 ≤ (pairs (P n 20000) (0:ZMod q)).card := by
    rw [pairSum]
    calc
      _ ≤ ∑ _a ∈ (univ : Finset (ZMod q)).filter IsUnit, (X/2)^2 := by
        rw [sum_const,nsmul_eq_mul]
        gcongr
      _ ≤ _ := by
        rw [sum_filter]
        apply sum_le_sum
        intro a _
        split
        · rename_i ha
          rw [sq]
          exact mul_le_mul (hlo a ha) (hlo _ (by simpa using ha.neg)) (by positivity) (by positivity)
        · positivity
  let E := ((q:ℝ)+1) * (5*n)
  have small : 100*q*E ≤ X^2 := by
    unfold X E
    rw [← div_mul_eq_div_div, div_pow]
    have hfL : (q.totient:ℝ) ≤ L := by
      have h : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (500*q*((q:ℝ)+1)) * ((q.totient:ℝ)*L)^2 * n := by ring
      _ ≤ L * (L*L)^2 * n := by gcongr
      _ = L^5 * n := by ring
      _ ≤ (n:ℝ)^2 := by
        have h := (pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 5 ≤ 12)).trans hpow
        have hh : L^5 ≤ (n:ℝ) := by nlinarith [Real.sq_sqrt hn0.le,show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)]
        nlinarith
  have high : ((pairs (P (5*n) 2) (-6:ZMod q)).card:ℝ) ≤ (good q).card * (25*X)^2 + q*E := by
    rw [pairSum]
    have hc (a : ZMod q) : ((fiber (P (5*n) 2) a).card:ℝ) ≤ 5*n := by
      exact_mod_cast (show (fiber (P (5*n) 2) a).card ≤ 5*n by
        exact (card_filter_le ..).trans ((card_filter_le ..).trans (card_range _).le))
    calc
      _ ≤ ∑ a : ZMod q, ((if a ∈ good q then (25*X)^2 else 0) + E) := by
        apply sum_le_sum
        intro a _
        by_cases ha : IsUnit a
        · by_cases hb : IsUnit (-6-a)
          · have hg : a ∈ good q := mem_filter.mpr ⟨mem_univ _,ha,by
              rw [show a+6 = -(-6-a) by abel]; exact hb.neg⟩
            rw [if_pos hg,sq]
            exact (mul_le_mul (hhi a ha) (hhi _ hb) (by positivity) (by positivity)).trans
              (le_add_of_nonneg_right (by unfold E; positivity))
          · apply le_add_of_nonneg_of_le (by split <;> positivity)
            unfold E
            rw [mul_comm ((q:ℝ)+1)]
            exact mul_le_mul (hc a) (by exact_mod_cast nonunit (n:=5*n) _ hb) (by positivity) (by positivity)
        · apply le_add_of_nonneg_of_le (by split <;> positivity)
          exact mul_le_mul (by exact_mod_cast nonunit (n:=5*n) _ ha) (hc _) (by positivity) (by positivity)
      _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [ZMod.card]
  have ht : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hpos
  suffices 2 * ((pairs (P (5*n) 2) (-6:ZMod q)).card:ℝ) < (pairs (P n 20000) (0:ZMod q)).card by exact_mod_cast this
  linarith only [high,low,small,mul_lt_mul_of_pos_right hsp (sq_pos_of_pos hX),mul_le_mul_of_nonneg_right ht (sq_nonneg X)]

def f (i : ℕ) : ℕ := if Nat.Prime (2*i+3) then 1 else 0
def H (m : ℕ) := ∑ i ∈ range (m+1), f i * f (m-i)
def J (m : ℕ) := (range (m+1)).filter fun i => Nat.Prime (2*i+3) ∧ Nat.Prime (2*(m-i)+3)
set_option maxHeartbeats 1600000 in
lemma heq (m : ℕ) : H m = (J m).card := by
  unfold H J
  rw [card_filter]
  apply sum_congr rfl
  intro i _
  unfold f
  split_ifs <;> simp_all

def D (q n : ℕ) := (range n).filter fun d : ℕ => 8192 ≤ d ∧ (2*(d:ZMod q)+6) = 0
def idx (z : ℕ × ℕ) := (z.1+z.2-6)/2
set_option maxHeartbeats 1600000 in
lemma lo (q n : ℕ) :
    (pairs (P n 20000) (0:ZMod q)).card ≤ ∑ d ∈ D q n, H d := by
  let S := pairs (P n 20000) (0:ZMod q)
  have aux (z : ℕ × ℕ) (hz : z ∈ S) :
      idx z ∈ D q n ∧ (z.1-3)/2 ∈ J (idx z) ∧ 2*((z.1-3)/2)+3 = z.1 ∧
      2*idx z+6 = z.1+z.2 := by
    simp only [S,pairs,mem_filter,mem_product,P,mem_range] at hz
    obtain ⟨⟨⟨hx,hp,hx'⟩,hy,hr,hy'⟩,he⟩ := hz
    obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := hr.odd_of_ne_two (by omega)
    have h1 : 2*((z.1-3)/2)+3 = z.1 := by omega
    have h2 : 2*(idx z-(z.1-3)/2)+3 = z.2 := by unfold idx; omega
    have h3 : 2*idx z+6 = z.1+z.2 := by unfold idx; omega
    refine ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_⟩,mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_⟩,h1,h3⟩
    · omega
    · omega
    · have hh := congrArg (fun x : ℕ => (x:ZMod q)) h3
      push_cast at hh
      exact hh.trans he
    · omega
    · rw [h1]; exact hp
    · rw [h2]; exact hr
  rw [card_eq_sum_card_fiberwise (f:=idx) (t:=D q n) (fun z hz => (aux z hz).1)]
  apply sum_le_sum
  intro d _
  rw [heq]
  apply card_le_card_of_injOn (fun z => (z.1-3)/2)
  · intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    rw [← he]
    exact (aux z hz).2.1
  · intro x hx y hy he
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    obtain ⟨hy,hd'⟩ := mem_filter.mp hy
    obtain ⟨h1,h2⟩ := (aux x hx).2.2
    obtain ⟨h3,h4⟩ := (aux y hy).2.2
    change (x.1-3)/2 = (y.1-3)/2 at he
    apply Prod.ext <;> omega

set_option maxHeartbeats 1600000 in
lemma hi (q n : ℕ) :
    (∑ d ∈ D q n, H (2*d)) ≤ (pairs (P (5*n) 2) (-6:ZMod q)).card := by
  let S := pairs (P (5*n) 2) (-6:ZMod q)
  let g := fun z => idx z / 2
  calc
    _ ≤ ∑ d ∈ D q n, (S.filter fun z => g z = d).card := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd,_,he⟩ := mem_filter.mp hd
      have hdn := mem_range.mp hd
      rw [heq]
      apply card_le_card_of_injOn (fun i => (2*i+3,2*(2*d-i)+3))
      · intro i hi
        obtain ⟨hi,hp,hr⟩ := mem_filter.mp hi
        have hid := mem_range.mp hi
        have eq : 2*i+3 + (2*(2*d-i)+3) = 2*(2*d+6)-6 := by omega
        simp only [Finset.mem_coe,mem_filter,S,pairs,P,mem_product,mem_range,g,idx]
        refine ⟨⟨⟨⟨by omega,hp,by omega⟩,by omega,hr,by omega⟩,?_⟩,by omega⟩
        rw [← Nat.cast_add,eq,Nat.cast_sub (by omega)]
        push_cast
        rw [he]
        ring
      · intro i _ j _ he
        have := congrArg Prod.fst he
        dsimp at this
        omega
    _ ≤ _ := by
      simp_rw [card_filter]
      rw [sum_comm]
      simp only [sum_boole]
      exact (sum_le_sum (s:=S) (g:=fun _ => 1) fun z _ => by
        rw [Finset.filter_eq]; split <;> simp).trans (by simp [S])

set_option maxHeartbeats 1600000 in
lemma impossible (h : ∀ t : ℕ, 16384 ≤ t →
    (∑ d ∈ Ico 1 t, if d ∣ t then d*H d else 0) < t*H t) : False := by
  obtain ⟨q,hq,n,hbad⟩ := opposite
  apply (not_le_of_gt hbad)
  apply (lo q n).trans
  apply le_trans _ (Nat.mul_le_mul_left 2 (hi q n))
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have hd' := (mem_filter.mp hd).2.1
  have hh := h (2*d) (by omega)
  have hl := single_le_sum (f:=fun i => if i ∣ 2*d then i*H i else 0)
    (fun i _ => Nat.zero_le _) (show d ∈ Ico 1 (2*d) by rw [mem_Ico]; omega)
  rw [if_pos (dvd_mul_left d 2)] at hl
  have ht := hl.trans hh.le
  rw [show (2*d)*H (2*d) = d*(2*H (2*d)) by ring] at ht
  exact Nat.le_of_mul_le_mul_left ht (by omega)

end
end ED

theorem Conjectures.Cuts.Refutef1e2d6d7a67d0c86fec390bf : ¬ (by
  classical
  exact
    ∀ t : ℕ, 16384 ≤ t →
      let f := fun j : ℕ => if Nat.Prime (2*j+3) then (1:ℕ) else 0
      let h := fun m : ℕ => ∑ i ∈ Finset.range (m+1), f i * f (m-i)
      (∑ d ∈ Finset.Ico 1 t, if d ∣ t then d*h d else 0) < t*h t) := by
  exact ED.impossible
