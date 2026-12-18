import Mathlib

-- Prime-power coefficient identities follow the verified TriangleLogSaving.SF5 proof.

namespace FareyCut
open ArithmeticFunction Finset
noncomputable section

def sfU (a p : ℕ) : ℝ := if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2

def sfC (a : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ∏ p ∈ n.primeFactors,
    (-1:ℝ)^(n.factorization p - 1) * (sfU a p - 1),by simp⟩

def v (a q : ℕ) : ℝ :=
  if Squarefree q ∧ Nat.Coprime q a then ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 else 0

lemma sfCp (a : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sfC a (p^(k+1)) = (-1:ℝ)^k * (sfU a p - 1) := by
  simp [sfC,hp.ne_zero,Nat.primeFactors_pow_succ,hp.primeFactors,hp.factorization_pow]

lemma sfCm (a : ℕ) : (sfC a).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [sfC],?_⟩
  intro m n hm hn hc
  simp only [sfC,coe_mk,mul_ne_zero hm hn,hm,hn,↓reduceIte,hc.primeFactors_mul,
    prod_union hc.disjoint_primeFactors,Nat.factorization_mul hm hn,Finsupp.add_apply]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    have he : ¬p ∣ n := by
      intro h
      exact disjoint_left.mp hc.disjoint_primeFactors hp (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp,h,hn⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd he,add_zero]
  · refine prod_congr rfl fun p hp => ?_
    have he : ¬p ∣ m := by
      intro h
      exact disjoint_left.mp hc.symm.disjoint_primeFactors hp (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp,h,hm⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd he,zero_add]

end
end FareyCut


namespace FareyCut
open ArithmeticFunction Finset
noncomputable section

def sqMu : ArithmeticFunction ℝ :=
  ⟨fun d => (moebius d : ℝ)^2, by simp⟩

lemma sqMu_m : sqMu.IsMultiplicative := by
  refine ⟨by simp [sqMu], ?_⟩
  intro m n hc
  simp only [sqMu, coe_mk, isMultiplicative_moebius.map_mul_of_coprime hc,
    Int.cast_mul, mul_pow]

lemma sqMu_p {p : ℕ} (hp : p.Prime) : sqMu p = 1 := by
  norm_num [sqMu, moebius_apply_prime hp]

lemma sqMu_pp {p : ℕ} (hp : p.Prime) (k : ℕ) : sqMu (p^(k+2)) = 0 := by
  simp [sqMu, moebius_apply_prime_pow hp (by omega : k+2 ≠ 0), show k+2 ≠ 1 by omega]

lemma cut_p (a : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (sfC a * sqMu) (p^(k+1)) = sfC a (p^k) + sfC a (p^(k+1)) := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal'
    (fun x y => sfC a x * sqMu y),Nat.sum_divisors_prime_pow hp]
  calc
    _ = ∑ i ∈ range (k+1+1), sfC a (p^(k+1-i))*sqMu (p^i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.pow_div (Nat.le_of_lt_succ (mem_range.mp hi)) hp.pos]
    _ = _ := by
      rw [sum_range_succ',sum_range_succ']
      simp only [sqMu_pp hp, mul_zero, sum_const_zero, pow_one, pow_zero,
        sqMu_p hp, sqMu_m.map_one, Nat.sub_zero, Nat.add_sub_cancel, mul_one, zero_add]

lemma cut_v (a q : ℕ) : v a q = (sfC a * sqMu) q := by
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ q
  · simp [v]
  · intro p k hp
    cases k with
    | zero => simp [v, ((sfCm a).mul sqMu_m).map_one]
    | succ k =>
      rw [cut_p a hp k, sfCp a hp k]
      cases k with
      | zero =>
        have hs : Squarefree p := moebius_ne_zero_iff_squarefree.mp (by
          rw [moebius_apply_prime hp]; norm_num)
        simp only [v, Nat.zero_add,pow_one,hs,true_and,hp.coprime_iff_not_dvd, Nat.totient_prime hp,
          Nat.cast_sub hp.pos,Nat.cast_one,pow_zero,(sfCm a).map_one, sfU]
        by_cases h : p ∣ a <;> simp [h]
      | succ k =>
        have ns : ¬ Squarefree (p^(k+1+1)) := fun h =>
          (show k+1+1 ≠ 1 by omega) ((Nat.squarefree_pow_iff hp.ne_one
            (by omega : k+1+1 ≠ 0)).mp h).2
        rw [sfCp a hp k, v, ite_eq_right (by tauto), pow_succ]
        ring
  · intro m n _ _ hc hm hn
    rw [((sfCm a).mul sqMu_m).map_mul_of_coprime hc, ← hm, ← hn]
    simp only [v, Nat.squarefree_mul hc, Nat.coprime_mul_iff_left,
      Nat.totient_mul hc, Nat.cast_mul, ← div_mul_div_comm, mul_pow]
    split_ifs <;> try simp only [mul_zero,zero_mul]
    all_goals tauto

theorem conv (a q : ℕ) (_ha : 1 ≤ a) (_hq : 1 ≤ q) :
    v a q = ∑ d ∈ q.divisors, sfC a d * (ArithmeticFunction.moebius (q/d) : ℝ)^2 := by
  rw [cut_v,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => sfC a x * sqMu y)]
  rfl

end
end FareyCut


noncomputable section
namespace Sf9Root
open Finset

def c (a n : ℕ) : ℝ :=
  if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p-1) *
      ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2)-1)


set_option maxRecDepth 4000 in
private lemma prime_count (N : ℕ) (hN : 0 < (N:ℝ)) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (4:ℝ)^n.primeFactors.card ≤ C*(n:ℝ)^(1/(N:ℝ):ℝ) := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((4:ℝ)^N)
  refine ⟨4^(M+1),by positivity,fun n hn => ?_⟩
  let s := n.primeFactors.filter (· ≤ M)
  let t := n.primeFactors.filter (fun p => ¬p ≤ M)
  have hcard : s.card+t.card = n.primeFactors.card :=
    card_filter_add_card_filter_not (· ≤ M)
  have hs : s.card ≤ M+1 := by
    rw [← card_range (M+1)]
    exact card_le_card (fun p hp => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2))
  have hd : (∏ p ∈ t, p) ∣ n :=
    dvd_trans (prod_dvd_prod_of_subset t n.primeFactors id (filter_subset ..))
      (Nat.prod_primeFactors_dvd n)
  have ht : ((4:ℝ)^t.card)^N ≤ (n:ℝ) := by
    calc
      _ = ∏ _ ∈ t, (4:ℝ)^N := by rw [prod_const,← pow_mul,← pow_mul,mul_comm]
      _ ≤ ∏ p ∈ t, (p:ℝ) := by
        refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
        exact hM.le.trans (Nat.cast_le.mpr (le_of_not_ge (mem_filter.mp hp).2))
      _ ≤ _ := by rw [← Nat.cast_prod];exact Nat.cast_le.mpr (Nat.le_of_dvd hn hd)
  have htr := Real.rpow_le_rpow (by positivity) ht (show (0:ℝ) ≤ 1/(N:ℝ) by positivity)
  rw [← Real.rpow_natCast_mul (by positivity),show (↑N:ℝ)*(1/(N:ℝ)) = 1 by field_simp,
    Real.rpow_one] at htr
  rw [← hcard,pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hs) htr (by positivity) (by positivity)


private lemma ratio (x : ℝ) (hx : 2 ≤ x) :
    (x/(x-1))^2 ≤ 4 ∧ |(x/(x-1))^2-1| ≤ 6/x := by
  have h1 : 0 < x-1 := by linarith
  have h0 : 0 < x := by linarith
  have ha : 1 ≤ x/(x-1) := (le_div_iff₀ h1).mpr (by linarith)
  have hb : x/(x-1) ≤ 2 := (div_le_iff₀ h1).mpr (by linarith)
  have hd : x/(x-1)-1 ≤ 2/x := by field_simp; linarith
  refine ⟨by nlinarith,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ ha))]
  calc
    _ = (x/(x-1)-1)*(x/(x-1)+1) := by ring
    _ ≤ (2/x)*3 := mul_le_mul hd (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

private def localCost (a p : ℕ) : ℝ :=
  |(if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1|

private def W (a n : ℕ) : ℝ := |c a n| / Real.sqrt (n:ℝ)

private lemma W_eq (a n : ℕ) (hn : n ≠ 0) :
    W a n = (∏ p ∈ n.primeFactors, localCost a p) / Real.sqrt (n:ℝ) := by
  simp only [W,c,ite_eq_right hn,abs_prod,abs_mul,abs_pow,abs_neg,abs_one,
    one_pow,one_mul,localCost]

private lemma W_one (a : ℕ) : W a 1 = 1 := by simp [W_eq a 1 one_ne_zero]

private lemma W_mul (a : ℕ) {x y : ℕ} (h : x.Coprime y) :
    W a (x*y) = W a x * W a y := by
  by_cases hx : x = 0
  · simp [W,hx]
  by_cases hy : y = 0
  · simp [W,hy]
  rw [W_eq _ _ (mul_ne_zero hx hy),W_eq _ _ hx,W_eq _ _ hy,Nat.primeFactors_mul hx hy,
    prod_union h.disjoint_primeFactors,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),div_mul_div_comm]

private lemma W_power (a : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => W a (p^k)) (1 + localCost a p/(Real.sqrt (p:ℝ)-1)) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hr : 1 < Real.sqrt (p:ℝ) := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).2
    (by simpa using (show (1:ℝ) < (p:ℝ) by exact_mod_cast hp.one_lt))
  have hr0 : 0 < Real.sqrt (p:ℝ) := by positivity
  have hg := (hasSum_geometric_of_lt_one (r:=1/Real.sqrt (p:ℝ)) (by positivity)
    ((div_lt_iff₀ hr0).mpr (by simpa only [one_mul] using hr))).mul_left (localCost a p/Real.sqrt (p:ℝ))
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one,pow_zero,W_one,add_sub_cancel_left]
  have hpw (k : ℕ) : Real.sqrt ((p:ℝ)^k) = (Real.sqrt (p:ℝ))^k := by
    induction k with
    | zero => simp
    | succ j hj => rw [pow_succ, Real.sqrt_mul (pow_nonneg hp0.le _), hj, pow_succ]
  have he (k : ℕ) : W a (p^(k+1)) =
      localCost a p/Real.sqrt (p:ℝ)*(1/Real.sqrt (p:ℝ))^k := by
    rw [W_eq _ _ (pow_ne_zero _ hp.ne_zero),Nat.primeFactors_prime_pow (by omega) hp,
      prod_singleton,Nat.cast_pow,hpw,pow_succ,div_pow,one_pow]
    ring
  simp_rw [he]
  convert hg using 1
  field_simp

private def cost (p : ℕ) := 24*(1/(p:ℝ)^(3/2:ℝ))

private lemma cost_sum : Summable cost :=
  (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).mul_left 24

private lemma local_estimate {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime) :
    1+localCost a p/(Real.sqrt (p:ℝ)-1) ≤
      Real.exp (cost p)*(if p ∈ a.primeFactors then 4 else 1) := by
  have h2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have h0 : 0 < (p:ℝ) := by linarith
  have hr : 4/3 ≤ Real.sqrt (p:ℝ) := (Real.le_sqrt (by norm_num)
    h0.le).2 (by linarith)
  have h1 : 0 < Real.sqrt (p:ℝ)-1 := by linarith
  by_cases hpa : p ∣ a
  · have hm := Nat.mem_primeFactors.mpr ⟨hp,hpa,show a ≠ 0 by omega⟩
    simp only [localCost,ite_eq_left hpa,ite_eq_left hm,zero_sub,abs_neg,abs_one]
    have hle : 1/(Real.sqrt (p:ℝ)-1) ≤ 3 := (div_le_iff₀ h1).mpr (by linarith)
    linarith [Real.one_le_exp (show 0 ≤ cost p by unfold cost; positivity)]
  have hm : p ∉ a.primeFactors := fun h => hpa (Nat.mem_primeFactors.mp h).2.1
  simp only [localCost,ite_eq_right hpa,ite_eq_right hm,mul_one]
  refine le_trans ?_ (Real.add_one_le_exp (cost p))
  rw [add_comm 1]
  refine add_le_add_left ((div_le_div_of_nonneg_right (ratio p h2).2 h1.le).trans ?_) _
  have hb : Real.sqrt (p:ℝ)/4 ≤ Real.sqrt (p:ℝ)-1 := by linarith
  have hb' : 0 < Real.sqrt (p:ℝ)/4 := by positivity
  refine (div_le_div_of_nonneg_left (by positivity) hb' hb).trans_eq ?_
  unfold cost
  rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add h0,Real.rpow_one,← Real.sqrt_eq_rpow]
  have hcs : Real.sqrt (p:ℝ) ≠ 0 := by positivity
  field_simp [h0.ne',hcs]
  ring

-- Smooth truncation as in TriangleLogSaving.F01a, with geometric prime-power tails.
private lemma W_bound (a : ℕ) (ha : 1 ≤ a) :
    Summable (W a) ∧ (∑' d, W a d) ≤ Real.exp (∑' p, cost p) * 4^a.primeFactors.card := by
  have hpos (d : ℕ) : 0 ≤ W a d := div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have bound (M : ℕ) : (∑ n ∈ range M, W a (n+1)) ≤
      Real.exp (∑' p, cost p) * 4^a.primeFactors.card := by
    have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
      (W_one a) (@W_mul a) (fun hp => (W_power a hp).summable.norm) (M+1)).2
    let e : ↥(range M) → ↥(Nat.smoothNumbers (M+1)) := fun n =>
      ⟨n.val+1,Nat.mem_smoothNumbers_of_lt (by omega) (Nat.succ_lt_succ (mem_range.mp n.2))⟩
    have he : Function.Injective e :=
      fun _ _ h => Subtype.ext (Nat.succ.inj (congrArg Subtype.val h))
    calc
      _ = ∑ x ∈ (range M).attach.image e, W a x.val := by
        rw [sum_image he.injOn]
        exact (sum_attach (range M) (fun n => W a (n+1))).symm
      _ ≤ ∏ p ∈ (M+1).primesBelow, ∑' k : ℕ, W a (p^k) := by
        rw [← hs.tsum_eq]
        exact hs.summable.sum_le_tsum _ (fun _ _ => hpos _)
      _ ≤ ∏ p ∈ (M+1).primesBelow, Real.exp (cost p)*(if p ∈ a.primeFactors then 4 else 1) := by
        refine prod_le_prod₀ (fun _ _ => tsum_nonneg fun _ => hpos _) fun p hp => ?_
        have h := (Nat.mem_primesBelow.mp hp).2
        rw [(W_power a h).tsum_eq]
        exact local_estimate ha h
      _ ≤ _ := by
        rw [prod_mul_distrib,← Real.exp_sum,← prod_filter,prod_const]
        refine mul_le_mul (Real.exp_le_exp.mpr (cost_sum.sum_le_tsum _
          (fun _ _ => by unfold cost;positivity))) ?_ (by positivity) (by positivity)
        exact pow_le_pow_right₀ (by norm_num)
          (card_le_card (fun _ hp => (mem_filter.mp hp).2))
  have hs := summable_of_sum_range_le (fun n => hpos (n+1)) bound
  have hsum := (summable_nat_add_iff 1).mp hs
  refine ⟨hsum,?_⟩
  rw [hsum.tsum_eq_zero_add,show W a 0 = 0 by simp [W],zero_add]
  exact hs.tsum_le_of_sum_range_le bound


theorem weights (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a D : ℕ), 1 ≤ a → 1 ≤ D →
      Summable (fun d : ℕ => |c a d| / Real.sqrt (d : ℝ)) ∧
      (∑' d : ℕ, |c a d| / Real.sqrt (d : ℝ)) ≤ C * (a : ℝ) ^ ξ ∧
      (∑' d : ℕ, if D < d then |c a d| / (d : ℝ) else 0) ≤
       C * (a : ℝ) ^ ξ / Real.sqrt (D : ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (1/ξ))
  have hN0 : 0 < (N:ℝ) := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hN)
  have hNξ : 1/(N:ℝ) ≤ ξ := (div_le_iff₀ hN0).mpr
    (by simpa only [mul_comm ξ (N:ℝ)] using
      (div_lt_iff₀ hξ).mp ((le_max_right _ _).trans_lt hN) |>.le)
  obtain ⟨C,hC,h⟩ := prime_count N hN0
  let B := Real.exp (∑' p, cost p)
  refine ⟨B*C, by positivity, fun a D ha hD => ?_⟩
  obtain ⟨hs,hb⟩ := W_bound a ha
  have hmain : (∑' d, W a d) ≤ B*C*(a:ℝ)^ξ := by
    calc
      _ ≤ B*4^a.primeFactors.card := hb
      _ ≤ B*(C*(a:ℝ)^(1/(N:ℝ))) := mul_le_mul_of_nonneg_left (h a ha) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ (a:ℝ) by exact_mod_cast ha) hNξ) hC.le)
          (by positivity)
  refine ⟨hs,hmain,?_⟩
  have hD' : 0 < Real.sqrt (D:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hD))
  let T := fun d : ℕ => if D < d then |c a d| / (d:ℝ) else 0
  have hT (d : ℕ) : 0 ≤ T d := by dsimp [T]; split <;> positivity
  have hd (d : ℕ) : T d ≤ W a d / Real.sqrt (D:ℝ) := by
    by_cases hd : D < d
    · have hd' : 0 < Real.sqrt (d:ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hD.trans hd.le)))
      have hr := Real.sqrt_le_sqrt (Nat.cast_le.mpr hd.le)
      unfold W
      simp only [T,ite_eq_left hd]
      have he : (d:ℝ) = Real.sqrt (d:ℝ) * Real.sqrt (d:ℝ) := by
        rw [← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc
        _ = |c a d| / Real.sqrt (d:ℝ) / Real.sqrt (d:ℝ) := by
          rw [div_div, ← he]
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hD' hr
    · simp only [T,ite_eq_right hd]
      unfold W
      positivity
  have hh : Summable (fun d => W a d / Real.sqrt (D:ℝ)) := hs.div_const _
  unfold T at *
  calc
    _ ≤ ∑' d, W a d / Real.sqrt (D:ℝ) :=
      Summable.tsum_le_tsum hd (Summable.of_nonneg_of_le hT hd hh) hh
    _ ≤ _ := by rw [tsum_div_const]; exact div_le_div_of_nonneg_right hmain hD'.le

end Sf9Root
end

theorem Conjectures.TriangleLogSaving.Sf9Cut1 :
let v : ℕ → ℕ → ℝ := fun a q =>
  if Squarefree q ∧ Nat.Coprime q a then ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 else 0
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1 : ℝ) ^ (n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) - 1)
let μ : ℕ → ℝ := fun r => (ArithmeticFunction.moebius r : ℝ)
(∀ (a q : ℕ), 1 ≤ a → 1 ≤ q →
  v a q = ∑ d ∈ q.divisors, c a d * (μ (q / d)) ^ 2) ∧
(∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, 0 < C ∧ ∀ (a D : ℕ), 1 ≤ a → 1 ≤ D →
  Summable (fun d : ℕ => |c a d| / Real.sqrt (d : ℝ)) ∧
  (∑' d : ℕ, |c a d| / Real.sqrt (d : ℝ)) ≤ C * (a : ℝ) ^ ξ ∧
  (∑' d : ℕ, if D < d then |c a d| / (d : ℝ) else 0) ≤
    C * (a : ℝ) ^ ξ / Real.sqrt (D : ℝ)) := by
  intro v c mu
  exact ⟨FareyCut.conv, Sf9Root.weights⟩
