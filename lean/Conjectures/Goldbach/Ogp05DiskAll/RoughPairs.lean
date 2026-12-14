import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Attenuated

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace PairSieve

/-- Inclusion-exclusion stopped at the prescribed cardinality. -/
def trunc (P : Finset G) (x : G → ℝ) (m : ℕ) : ℝ :=
  ∑ D ∈ P.powerset.filter (fun D => D.card ≤ m), (-1:ℝ)^D.card * ∏ p ∈ D, x p

lemma trunc_insert {P : Finset G} {p : G} (hp : p ∉ P) (x : G → ℝ) (m : ℕ) :
    trunc (insert p P) x (m+1) = trunc P x (m+1) - x p * trunc P x m := by
  unfold trunc
  simp only [sum_filter]
  rw [sum_powerset_insert hp,sub_eq_add_neg,mul_sum,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun D hd => ?_
  have hn := notMem_mono (mem_powerset.mp hd) hp
  simp only [card_insert_of_notMem hn,prod_insert hn,pow_succ,Nat.add_le_add_iff_right]
  split <;> ring

lemma trunc_zero (P : Finset G) (x : G → ℝ) : trunc P x 0 = 1 := by
  have he : P.powerset.filter (fun D => D.card ≤ 0) = {∅} := by
    ext D
    simp only [mem_filter,mem_powerset,Nat.le_zero,card_eq_zero,mem_singleton]
    exact ⟨fun h => h.2,fun h => ⟨h.symm ▸ empty_subset _,h⟩⟩
  rw [trunc,he]
  simp

/-- The parity comparison holds for every real choice in the unit cube. -/
lemma alternate (P : Finset G) (x : G → ℝ) (hx : ∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1)
    (r : ℕ) : (∏ p ∈ P, (1 - x p)) ≤ trunc P x (2*r) ∧
      trunc P x (2*r+1) ≤ (∏ p ∈ P, (1-x p)) := by
  induction P using Finset.induction_on generalizing r with
  | empty => simp [trunc,sum_filter]
  | @insert p P hp ih =>
    have hxp := hx p (mem_insert_self ..)
    have h := ih (fun q hq => hx q (mem_insert_of_mem hq))
    rw [prod_insert hp,trunc_insert hp]
    constructor
    · cases r with
      | zero =>
        rw [mul_zero,trunc_zero]
        refine (mul_le_mul_of_nonneg_right (sub_le_self _ hxp.1)
          (prod_nonneg fun q hq => sub_nonneg.mpr (hx q (mem_insert_of_mem hq)).2)).trans ?_
        rw [one_mul]
        exact (prod_le_one₀ (fun q hq => sub_nonneg.mpr (hx q (mem_insert_of_mem hq)).2)
            fun q hq => sub_le_self _ (hx q (mem_insert_of_mem hq)).1)
      | succ r =>
        rw [show 2 * (r+1) = 2*r+1+1 by omega,trunc_insert hp,sub_mul,one_mul]
        refine sub_le_sub ?_ (mul_le_mul_of_nonneg_left (h r).2 hxp.1)
        simpa only [show 2 * (r+1) = 2*r+1+1 by omega] using (h (r+1)).1
    · rw [sub_mul,one_mul]
      exact sub_le_sub (h r).2 (mul_le_mul_of_nonneg_left (h r).1 hxp.1)

end PairSieve
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace PairSieve

def atom (h n p : G) (b : Bool) : ℝ := if p ∣ n - (if b then -h else 0) then 1 else 0
def twoHits (h n p : G) : ℝ := ∑ b, atom h n p b

lemma hits_eq (h n p : G) : twoHits h n p =
    (if p ∣ n+h then (1:ℝ) else 0) + if p ∣ n then 1 else 0 := by
  simp only [twoHits,atom,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    sub_zero,sub_neg_eq_add]

lemma hits_bounded (h n p : G) (hh : ¬p ∣ h) :
    0 ≤ twoHits h n p ∧ twoHits h n p ≤ 1 := by
  rw [hits_eq]
  split_ifs with hv hn
  · exact False.elim (hh ((dvd_add_right hn).mp hv))
  all_goals norm_num

lemma hits_zero (h n p : G) (h₁ : ¬p ∣ n) (h₂ : ¬p ∣ n+h) : twoHits h n p = 0 := by
  simp [hits_eq,h₁,h₂]

lemma residue_count {X : ℝ} (hx : 1 ≤ X) (S : Finset G)
    (hp : ∀ p ∈ S, IsPrimaryPrime p) (h : G) (b : S → Bool) :
    |(∑ n ∈ disk X, ∏ p : S, atom h n p.val (b p)) - π * X / N (prodG S)| ≤ 43 * √X := by
  let r (p : S) := gcode p.val (if b p then -h else 0)
  have hcop : Pairwise fun p q : S => IsCoprime p.val q.val := by
    intro p q hpq
    exact (coprime_primes (hp _ p.property) (hp _ q.property)).mpr
      (fun e => hpq (Subtype.ext e))
  obtain ⟨w,hw⟩ := joint_code_fiber (fun p : S => p.val) (fun p => (hp _ p.property).ne_zero)
    hcop 0 r
  have htest (n : G) : (∏ p : S, atom h n p.val (b p)) = if prodG S ∣ n-w then 1 else 0 := by
    have hc : prodG S ∣ n-w ↔ ∀ p : S, p.val ∣ n - (if b p then -h else 0) := by
      rw [prodG,← prod_coe_sort,← hw,funext_iff]
      simp only [add_zero,r]
      exact forall_congr' fun p => gcode_eq_iff (hp _ p.property).ne_zero _ _
    split_ifs with hd
    · exact prod_eq_one (fun p _ => ite_eq_left (hc.mp hd p))
    · have hn := mt hc.mpr hd
      push Not at hn
      obtain ⟨p,hp⟩ := hn
      exact prod_eq_zero (mem_univ p) (ite_eq_right hp)
  simp_rw [htest]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h0 := zero_le_one.trans hx
  apply (coset_count h0 (prodG_nz hp) w).trans
  have hs := sqrt_le_sqrt (div_le_self h0 (N_ge (prodG_nz hp)))
  linarith [Real.one_le_sqrt.mpr hx]

def rate (p : G) := 2 / N p
lemma hits_estimate {X : ℝ} (hx : 1 ≤ X) (S : Finset G)
    (hp : ∀ p ∈ S, IsPrimaryPrime p) (h : G) :
    |(∑ n ∈ disk X, ∏ p ∈ S, twoHits h n p) - π*X*(∏ p ∈ S, rate p)| ≤
      43 * √X * 2^S.card := by
  have hsum (n : G) : ∏ p ∈ S, twoHits h n p =
      ∑ b : S → Bool, ∏ p : S, atom h n p.val (b p) := by
    rw [← prod_coe_sort,← Fintype.prod_sum (fun (p : S) b => atom h n p.val b)]
    rfl
  have hn : (Fintype.card (S → Bool) : ℝ) = 2^S.card := by simp
  have he : π*X*(∏ p ∈ S, rate p) = ∑ _b : S → Bool, π*X / N (prodG S) := by
    simp only [rate,prod_div_distrib,prod_const,prodG,N_prod,sum_const,nsmul_eq_mul,card_univ,hn]
    ring
  simp_rw [hsum]
  rw [he,sum_comm,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun b _ => residue_count hx S hp h b)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,hn,mul_comm]

end PairSieve
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace PairSieve

lemma generating (P : Finset G) (x : G → ℝ) (hx : ∀ p ∈ P, 0 ≤ x p) :
    ∑ S ∈ P.powerset, ∏ p ∈ S, x p ≤ exp (∑ p ∈ P, x p) := by
  rw [← prod_one_add,Real.exp_sum]
  exact prod_le_prod₀ (fun p hp => add_nonneg zero_le_one (hx p hp))
    (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)

lemma brun (P : Finset G) (x : G → ℝ) (hx : ∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1) (m : ℕ) :
    trunc P x m ≤ exp (-(∑ p ∈ P, x p)) + exp (3*(∑ p ∈ P, x p) - m) := by
  let A := P.powerset.filter (fun S => S.card ≤ m)
  let B := P.powerset.filter (fun S => ¬S.card ≤ m)
  let g (S : Finset G) := (-1:ℝ)^S.card * ∏ p ∈ S, x p
  let y (p : G) := exp 1 * x p
  have hsum : (trunc P x m + ∑ S ∈ B, g S) = ∏ p ∈ P, (1 - x p) := by
    have he := sum_filter_add_sum_filter_not P.powerset (fun S => S.card ≤ m) g
    refine he.trans ?_
    simp only [sub_eq_add_neg,prod_one_add,prod_neg,g]
  have hprod : ∏ p ∈ P, (1 - x p) ≤ exp (-(∑ p ∈ P, x p)) := by
    rw [← sum_neg_distrib,Real.exp_sum]
    exact prod_le_prod₀ (fun p hp => sub_nonneg.mpr (hx p hp).2)
      (fun p _ => by linarith [Real.add_one_le_exp (-x p)])
  have hy (p) (hp : p ∈ P) := mul_nonneg (exp_pos 1).le (hx p hp).1
  have hcost : -(∑ S ∈ B, g S) ≤ exp (3*(∑ p ∈ P, x p) - m) := by
    rw [← sum_neg_distrib, exp_sub, le_div_iff₀ (exp_pos _),sum_mul]
    calc
      _ ≤ ∑ S ∈ B, ∏ p ∈ S, y p := by
        apply sum_le_sum
        intro S hS
        have hs := mem_powerset.mp (mem_filter.mp hS).1
        have hn : m ≤ S.card := le_of_not_ge (mem_filter.mp hS).2
        have hp := prod_nonneg (s := S) (f := x) (fun _ h => (hx _ (hs h)).1)
        have he : -g S ≤ ∏ p ∈ S, x p := by
          apply (neg_le_abs _).trans
          simp [g,abs_mul,abs_pow,abs_of_nonneg hp]
        simp only [y,prod_mul_distrib,prod_const,← exp_nat_mul,mul_one]
        rw [mul_comm (exp _)]
        exact mul_le_mul he (exp_le_exp.mpr (by exact_mod_cast hn)) (exp_pos _).le hp
      _ ≤ ∑ S ∈ P.powerset, ∏ p ∈ S, y p :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S hS _ =>
          prod_nonneg (fun p h => hy p (mem_powerset.mp hS h))
      _ ≤ _ := by
        apply (generating P y hy).trans
        rw [exp_le_exp]
        simp only [y,← mul_sum]
        exact mul_le_mul_of_nonneg_right (by linarith [exp_one_lt_d9])
          (sum_nonneg fun p hp => (hx p hp).1)
  linarith

lemma trunc_count {P : Finset G} {Z : ℝ} (hz : 1 ≤ Z) (hP : (P.card:ℝ) ≤ exp Z)
    (m : ℕ) :
    ∑ S ∈ P.powerset.filter (fun S => S.card ≤ m), (2:ℝ)^S.card ≤ exp (m*Z + 2) := by
  let y (p : G) := 2 * exp (-Z)
  have hy (p) : 0 ≤ y p := by unfold y; positivity
  rw [exp_add,mul_comm (exp _),← div_le_iff₀ (exp_pos _),div_eq_mul_inv,← exp_neg,sum_mul]
  calc
    _ ≤ ∑ S ∈ P.powerset.filter (fun S => S.card ≤ m), ∏ p ∈ S, y p := by
      apply sum_le_sum
      intro S hS
      simp only [y,prod_const,mul_pow,← exp_nat_mul,mul_neg]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (mem_filter.mp hS).2) (by linarith)))
    _ ≤ ∑ S ∈ P.powerset, ∏ p ∈ S, y p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => prod_nonneg fun p _ => hy p
    _ ≤ _ := by
      apply (generating P y (fun p _ => hy p)).trans
      simp only [y,sum_const,nsmul_eq_mul,exp_le_exp]
      apply (mul_le_mul_of_nonneg_right hP (by positivity : 0 ≤ 2 * exp (-Z))).trans
      rw [mul_left_comm,← exp_add,add_neg_cancel,exp_zero,mul_one]

end PairSieve
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace PairSieve

lemma upper_volume {X Z : ℝ} (hx : 1 ≤ X) (hz : 1 ≤ Z)
    {P : Finset G} (hp : ∀ p ∈ P, IsPrimaryPrime p) (hP : (P.card:ℝ) ≤ exp Z)
    (h : G) (m : ℕ) :
    ∑ n ∈ disk X, trunc P (twoHits h n) m ≤
      π*X*trunc P rate m + 43*√X*exp (m*Z+2) := by
  let A := P.powerset.filter (fun S => S.card ≤ m)
  have h0 := zero_le_one.trans hx
  have he (S : Finset G) (hs : S ∈ A) :
      (∑ n ∈ disk X, (-1:ℝ)^S.card * ∏ p ∈ S, twoHits h n p) ≤
        π*X*((-1:ℝ)^S.card * ∏ p ∈ S, rate p) + 43*√X*2^S.card := by
    have hb := hits_estimate hx S (fun p h => hp p (mem_powerset.mp (mem_filter.mp hs).1 h)) h
    rw [← mul_sum,← sub_le_iff_le_add',mul_left_comm (π * X),← mul_sub]
    apply (le_abs_self _).trans
    rwa [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  unfold trunc
  rw [sum_comm]
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (trunc_count hz hP m) (by positivity))

lemma rate_pair {p : G} (hp : IsPrimaryPrime p) : 0 ≤ rate p ∧ rate p ≤ 1 := by
  have hv : 2 ≤ N p := by rw [N_nat]; exact_mod_cast hp.two_le
  exact ⟨div_nonneg (by norm_num) (N_nn _), (div_le_one (N_pos hp.ne_zero)).mpr hv⟩

lemma sieve {X Z : ℝ} (hx : 1 ≤ X) (hz : 1 ≤ Z) {P : Finset G}
    (hp : ∀ p ∈ P, IsPrimaryPrime p) (hP : (P.card:ℝ) ≤ exp Z)
    {h : G} (hh : ∀ p ∈ P, ¬p ∣ h)
    (A : Finset G) (ha : A ⊆ disk X) (ha' : ∀ n ∈ A, ∀ p ∈ P, ¬p ∣ n ∧ ¬p ∣ n+h)
    (r : ℕ) :
    (A.card:ℝ) ≤ π*X*(exp (-(2 * primeHarmonicMass P)) +
        exp (6 * primeHarmonicMass P - (2*r:ℕ))) + 43*√X*exp ((2*r:ℕ)*Z+2) := by
  have h0 := zero_le_one.trans hx
  have he (n : G) := (alternate P (twoHits h n)
    (fun p hp => hits_bounded _ _ _ (hh _ hp)) r).1
  have ha1 (n) (hn : n ∈ A) : 1 ≤ trunc P (twoHits h n) (2*r) := by
    apply le_trans _ (he n)
    exact le_of_eq (prod_eq_one (fun p hp => by rw [hits_zero h n p
      (ha' n hn p hp).1 (ha' n hn p hp).2,sub_zero])).symm
  have ha0 (n) : 0 ≤ trunc P (twoHits h n) (2*r) := by
    apply le_trans _ (he n)
    exact prod_nonneg fun p hp => sub_nonneg.mpr (hits_bounded _ _ _ (hh _ hp)).2
  have hsum : ∑ p ∈ P, rate p = 2 * primeHarmonicMass P := by
    simp only [rate,harmonic_eq,mul_sum,div_eq_mul_inv]
  have hb := brun P rate (fun _ h => rate_pair (hp _ h)) (2*r)
  rw [hsum,← mul_assoc, show (3:ℝ)*2=6 by norm_num] at hb
  calc
    _ = ∑ _n ∈ A, (1:ℝ) := by simp
    _ ≤ ∑ n ∈ A, trunc P (twoHits h n) (2*r) := sum_le_sum ha1
    _ ≤ ∑ n ∈ disk X, trunc P (twoHits h n) (2*r) :=
      sum_le_sum_of_subset_of_nonneg ha (fun n _ _ => ha0 n)
    _ ≤ _ := (upper_volume hx hz hp hP h (2*r)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl)

end PairSieve
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace PairSieve

def Z (L : ℝ) := L^(19/20 : ℝ)
def full (L : ℝ) := band (padLow L) (Z L)
def pool (L : ℝ) (h : G) := full L \ h.primeFactors
def rough (L : ℝ) (d : G) := ∀ p ∈ full L, ¬p ∣ d

lemma Z_one {L : ℝ} (hl : 1 ≤ L) : 1 ≤ Z L := Real.one_le_rpow hl (by norm_num)
lemma Z_le {L : ℝ} (hl : 1 ≤ L) : Z L ≤ L := Real.rpow_le_self_of_one_le hl (by norm_num)
lemma Z_lt {L : ℝ} (hl : 1 < L) : Z L < minLog L :=
  Real.rpow_lt_rpow_of_exponent_lt hl (by norm_num)

lemma full_large {L : ℝ} (hl : 1 ≤ L) : full L ⊆ largePool L :=
  band_mono le_rfl (Z_le hl)
lemma full_sub {L : ℝ} (hl : 1 ≤ L) : full L ⊆ largePool (Z L) :=
  band_mono (Real.rpow_le_rpow (zero_le_one.trans (Z_one hl)) (Z_le hl)
    (by norm_num : (0:ℝ) ≤ 1/100000)) le_rfl

lemma keep {L : ℝ} {h p : G} (hh : h ≠ 0) (hp : p ∈ pool L h) : ¬p ∣ h := by
  have he := mem_sdiff.mp hp
  exact fun hd => he.2 (mem_primeFactors.mpr ⟨(mem_band.mp he.1).1,hd,hh⟩)

lemma omitted {L : ℝ} (hl : 1000 ≤ L) (ht : 2*log L ≤ padLow L)
    {h : G} (hh : h ≠ 0) (hu : N h ≤ exp (4*L)) :
    primeHarmonicMass (full L ∩ h.primeFactors) ≤ 1 := by
  let H := full L ∩ h.primeFactors
  have hL : 1 ≤ L := by linarith
  have h0 := zero_lt_one.trans_le hL
  have hs : H ⊆ largePool L := inter_subset_left.trans (full_large hL)
  have hp (p) (h : p ∈ H) := large_prime p (hs h)
  have hd : prodG H ∣ h :=
    (prodG_dvd hp h).mpr fun _ h => dvd_of_mem_primeFactors (mem_inter.mp h).2
  have hn := (N_dvd hh hd).trans hu
  have hc : (H.card:ℝ) ≤ 4*L := by
    have hv := (log_le_iff_le_exp (N_pos (prodG_nz hp))).mpr hn
    rw [← logN_prod (show Canonical (prodG H) from canonical_prod hp),prodG_factors hp] at hv
    have h1 : 1 ≤ padLow L := Real.one_le_rpow hL (by norm_num)
    rw [← mul_one (H.card:ℝ),← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum (fun _ hm => h1.trans
      (mem_band.mp (hs hm)).2.1.le)).trans hv
  rw [harmonic_eq]
  apply (sum_le_sum (fun p hp => inv_anti₀ (by positivity : 0 < L^2)
    (large_lower h0 ht p (hs hp)))).trans
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  change (H.card:ℝ) ≤ _
  nlinarith

lemma mass :
    ∀ᶠ L : ℝ in atTop, ∀ h : G, h ≠ 0 → N h ≤ exp (4*L) →
      9/10 * log L ≤ primeHarmonicMass (pool L h) ∧
      primeHarmonicMass (pool L h) ≤ 2 * log L := by
  obtain ⟨K,hK,hk⟩ := band_error
  filter_upwards [eventually_ge_atTop (1000:ℝ), harmonic_full,
    log_tiny (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 1/100000),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*(K+1)))]
      with L hl hm ht hh
  intro h h0 hu
  have hL : 1 ≤ L := by linarith
  have hp := zero_lt_one.trans_le hL
  have h1 : 1 ≤ padLow L := Real.one_le_rpow hL (by norm_num)
  have h2 : padLow L ≤ Z L := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have he : |primeHarmonicMass (full L) - (log (Z L) - log (padLow L))| ≤ K :=
    (hk (padLow L) (Z L) h1 h2).trans (div_le_self hK.le h1)
  rw [Z,padLow,log_rpow hp,log_rpow hp] at he
  have ho := omitted hl ht h0 hu
  have hu' := harmonic_union (pool L h) (full L ∩ h.primeFactors)
  rw [pool,sdiff_union_inter] at hu'
  exact ⟨by unfold pool; linarith [(abs_le.mp he).1],
    (ShiftGraph.mass_le (sdiff_subset.trans ((full_large hL).trans (in_pool hL)))).trans hm⟩

end PairSieve
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

def gain (L c : ℝ) := exp (c*log L)
lemma gain_pos (L c : ℝ) : 0 < gain L c := exp_pos _
lemma gain_add (L c d : ℝ) : gain L c * gain L d = gain L (c+d) := by
  rw [gain,gain,gain,add_mul,exp_add]
lemma gain_pow (L c : ℝ) (k : ℕ) : gain L c ^ k = gain L (k*c) := by
  rw [gain,gain,← exp_nat_mul,mul_assoc]
lemma gain_le {L c d : ℝ} (hl : 1 ≤ L) (h : c ≤ d) : gain L c ≤ gain L d :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (log_nonneg hl))
lemma gain_eq {L : ℝ} (hl : 0 < L) (c : ℝ) : gain L c = L^c := by
  rw [gain, Real.rpow_def_of_pos hl, mul_comm]
lemma gain_one {L : ℝ} (hl : 0 < L) : gain L 1 = L := by rw [gain,one_mul,exp_log hl]
lemma gain_zero (L : ℝ) : gain L 0 = 1 := by simp [gain]
lemma gain_eq_one {L : ℝ} (hl : 1 ≤ L) {c : ℝ} (hc : 0 ≤ c) : 1 ≤ gain L c :=
  (gain_zero L).symm.le.trans (gain_le hl hc)

namespace PairSieve

def order (L : ℝ) := ⌈10*log L⌉₊
lemma order_bds {L : ℝ} (hl : 1 ≤ log L) :
    20*log L ≤ ((2*order L:ℕ):ℝ) ∧ ((2*order L:ℕ):ℝ) ≤ 22*log L := by
  have h₁ := Nat.le_ceil (10*log L)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ 10*log L by linarith)
  unfold order
  push_cast
  constructor <;> linarith

theorem error_control :
    ∀ᶠ L : ℝ in atTop, ∀ X : ℝ, exp (minLog L) ≤ X →
      √X * exp (((2*order L:ℕ):ℝ) * Z L + 2) ≤ X * gain L (-9/5) := by
  filter_upwards [log_tiny (by norm_num : (0:ℝ)<60) (by norm_num : (0:ℝ)<9/200),
    eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 1)] with L ht hl he
  intro X hx
  have hx0 := (exp_pos _).trans_le hx
  have hl0 := zero_lt_one.trans_le hl
  have h1 := Z_one hl
  have h2 := mul_le_mul_of_nonneg_right ht (zero_le_one.trans h1)
  have h3 : L^(9/200:ℝ) * Z L = minLog L := by
    rw [Z,← Real.rpow_add hl0,minLog,show (9/200:ℝ)+19/20 = 199/200 by norm_num]
  rw [h3] at h2
  have h4 := mul_le_mul_of_nonneg_right (order_bds he).2 (zero_le_one.trans h1)
  have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ log L by linarith)
  have h6 := (le_log_iff_exp_le hx0).mpr hx
  rw [← Real.log_le_log_iff (by positivity) (mul_pos hx0 (gain_pos _ _)),log_mul
    (Real.sqrt_pos.mpr hx0).ne' (exp_pos _).ne',log_sqrt hx0.le,log_exp,gain,
    log_mul hx0.ne' (exp_pos _).ne',log_exp]
  linarith

theorem rough_pairs :
    ∀ᶠ L : ℝ in atTop, ∀ X : ℝ, exp (minLog L) ≤ X →
      ∀ h : G, h ≠ 0 → N h ≤ exp (4*L) →
        ∀ A : Finset G, A ⊆ disk X → (∀ n ∈ A, rough L n ∧ rough L (n+h)) →
        (A.card:ℝ) ≤ 51 * X * gain L (-9/5) := by
  filter_upwards [mass,error_control,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_rpow_atTop (show 0 < (19/20:ℝ) by norm_num)).eventually
      (eventually_ge_atTop 1000)] with L hm he hl hlog hz
  intro X hx h hh hu A ha hA
  have hx1 := (one_le_exp (zero_le_one.trans (minLog_one hl))).trans hx
  have hx0 := zero_le_one.trans hx1
  have hp (p) (hp : p ∈ pool L h) := (mem_band.mp (mem_sdiff.mp hp).1).1
  have hc : ((pool L h).card:ℝ) ≤ exp (Z L) :=
    (Nat.cast_le.mpr (card_le_card (sdiff_subset.trans (full_sub hl)))).trans (large_card hz)
  have ht (n) (hn : n ∈ A) (p) (hp : p ∈ pool L h) : ¬p ∣ n ∧ ¬p ∣ n+h :=
    ⟨(hA n hn).1 p (mem_sdiff.mp hp).1,(hA n hn).2 p (mem_sdiff.mp hp).1⟩
  apply (sieve hx1 (Z_one hl) hp hc (fun _ hm => keep hh hm) A ha ht (order L)).trans
  obtain ⟨h₁,h₂⟩ := hm h hh hu
  have ha' : exp (-(2 * primeHarmonicMass (pool L h))) ≤ gain L (-9/5) :=
    exp_le_exp.mpr (by linarith)
  have hb : exp (6 * primeHarmonicMass (pool L h) - ((2*order L:ℕ):ℝ)) ≤ gain L (-9/5) :=
    exp_le_exp.mpr (by linarith [(order_bds hlog).1])
  have hc' := mul_le_mul (mul_le_mul_of_nonneg_right pi_lt_four.le hx0)
    (add_le_add ha' hb) (by positivity) (by positivity)
  rw [mul_assoc 43]
  exact (add_le_add hc' (mul_le_mul_of_nonneg_left (he X hx) (by norm_num : (0:ℝ) ≤ 43))).trans_eq
    (by ring)
