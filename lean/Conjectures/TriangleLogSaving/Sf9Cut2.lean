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
namespace Sf9C2

def mass (u x : ℝ) := ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+u⌋₊, (ArithmeticFunction.moebius n:ℝ)^2
def error (u d x : ℝ) := mass (u/d) (x/d) - 6*(u/d)/Real.pi^2
def B (Z u : ℝ) := u^(1/4:ℝ)+u/Z^(39/100:ℝ)

end Sf9C2
end


noncomputable section
namespace Sf9Q
open Finset

def c (a n : ℕ) : ℝ :=
  if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p-1) *
      ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2)-1)


set_option maxRecDepth 4000 in
private lemma prime_count (N : ℕ) (hN : 0 < (N:ℝ)) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (8:ℝ)^n.primeFactors.card ≤ C*(n:ℝ)^(1/(N:ℝ):ℝ) := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((8:ℝ)^N)
  refine ⟨8^(M+1),by positivity,fun n hn => ?_⟩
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
  have ht : ((8:ℝ)^t.card)^N ≤ (n:ℝ) := by
    calc
      _ = ∏ _ ∈ t, (8:ℝ)^N := by rw [prod_const,← pow_mul,← pow_mul,mul_comm]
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

private def den (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)

private lemma den_eq {x : ℝ} (hx : 0 ≤ x) : den x = x^(1/4:ℝ) := by
  unfold den
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

private lemma den_zero : den 0 = 0 := by simp [den]
private lemma den_one : den 1 = 1 := by simp [den]

private lemma den_ge {x : ℝ} (hx : 2 ≤ x) : 8/7 ≤ den x := by
  unfold den
  apply (Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)).mpr
  apply (Real.le_sqrt (by positivity) (by linarith)).mpr
  norm_num
  linarith

private lemma den_pos {x : ℝ} (hx : 0 < x) : 0 < den x :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)

private lemma den_nonneg (x : ℝ) : 0 ≤ den x := Real.sqrt_nonneg _

private lemma den_mul {x y : ℝ} (hx : 0 ≤ x) : den (x*y) = den x * den y := by
  unfold den
  rw [Real.sqrt_mul hx, Real.sqrt_mul (Real.sqrt_nonneg x)]


private def localCost (a p : ℕ) : ℝ :=
  |(if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1|

private def W (a n : ℕ) : ℝ := |c a n| / den (n:ℝ)

private lemma W_eq (a n : ℕ) (hn : n ≠ 0) :
    W a n = (∏ p ∈ n.primeFactors, localCost a p) / den (n:ℝ) := by
  simp only [W,c,ite_eq_right hn,abs_prod,abs_mul,abs_pow,abs_neg,abs_one,
    one_pow,one_mul,localCost]

private lemma W_one (a : ℕ) : W a 1 = 1 := by simp [W_eq a 1 one_ne_zero,den_one]

private lemma W_mul (a : ℕ) {x y : ℕ} (h : x.Coprime y) :
    W a (x*y) = W a x * W a y := by
  by_cases hx : x = 0
  · simp [W,hx,den_zero]
  by_cases hy : y = 0
  · simp [W,hy,den_zero]
  rw [W_eq _ _ (mul_ne_zero hx hy),W_eq _ _ hx,W_eq _ _ hy,Nat.primeFactors_mul hx hy,
    prod_union h.disjoint_primeFactors,Nat.cast_mul,den_mul (Nat.cast_nonneg _),div_mul_div_comm]

private lemma W_power (a : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => W a (p^k)) (1 + localCost a p/(den (p:ℝ)-1)) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hr : 1 < den (p:ℝ) := lt_of_lt_of_le (by norm_num : (1:ℝ) < 8/7) (den_ge (by exact_mod_cast hp.two_le))
  have hr0 : 0 < den (p:ℝ) := den_pos hp0
  have hg := (hasSum_geometric_of_lt_one (r:=1/den (p:ℝ)) (by positivity)
    ((div_lt_iff₀ hr0).mpr (by simpa only [one_mul] using hr))).mul_left (localCost a p/den (p:ℝ))
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one,pow_zero,W_one,add_sub_cancel_left]
  have hpw (k : ℕ) : den ((p:ℝ)^k) = (den (p:ℝ))^k := by
    induction k with
    | zero => simp [den_one]
    | succ j hj => rw [pow_succ, den_mul (pow_nonneg hp0.le _), hj, pow_succ]
  have he (k : ℕ) : W a (p^(k+1)) =
      localCost a p/den (p:ℝ)*(1/den (p:ℝ))^k := by
    rw [W_eq _ _ (pow_ne_zero _ hp.ne_zero),Nat.primeFactors_prime_pow (by omega) hp,
      prod_singleton,Nat.cast_pow,hpw,pow_succ,div_pow,one_pow]
    ring
  simp_rw [he]
  convert hg using 1
  field_simp

private def cost (p : ℕ) := 48*(1/(p:ℝ)^(5/4:ℝ))

private lemma cost_sum : Summable cost :=
  (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 5/4)).mul_left 48

private lemma local_estimate {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime) :
    1+localCost a p/(den (p:ℝ)-1) ≤
      Real.exp (cost p)*(if p ∈ a.primeFactors then 8 else 1) := by
  have h2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have h0 : 0 < (p:ℝ) := by linarith
  have hr : 8/7 ≤ den (p:ℝ) := den_ge h2
  have h1 : 0 < den (p:ℝ)-1 := by linarith
  by_cases hpa : p ∣ a
  · have hm := Nat.mem_primeFactors.mpr ⟨hp,hpa,show a ≠ 0 by omega⟩
    simp only [localCost,ite_eq_left hpa,ite_eq_left hm,zero_sub,abs_neg,abs_one]
    have hle : 1/(den (p:ℝ)-1) ≤ 7 := (div_le_iff₀ h1).mpr (by linarith)
    linarith [Real.one_le_exp (show 0 ≤ cost p by unfold cost; positivity)]
  have hm : p ∉ a.primeFactors := fun h => hpa (Nat.mem_primeFactors.mp h).2.1
  simp only [localCost,ite_eq_right hpa,ite_eq_right hm,mul_one]
  refine le_trans ?_ (Real.add_one_le_exp (cost p))
  rw [add_comm 1]
  refine add_le_add_left ((div_le_div_of_nonneg_right (ratio p h2).2 h1.le).trans ?_) _
  have hb : den (p:ℝ)/8 ≤ den (p:ℝ)-1 := by linarith
  have hb' : 0 < den (p:ℝ)/8 := div_pos (den_pos h0) (by norm_num)
  refine (div_le_div_of_nonneg_left (by positivity) hb' hb).trans_eq ?_
  unfold cost
  rw [show (5/4:ℝ) = 1+1/4 by norm_num,Real.rpow_add h0,Real.rpow_one,← den_eq h0.le]
  field_simp [h0.ne',(den_pos h0).ne']
  ring

-- Smooth truncation as in TriangleLogSaving.F01a, with geometric prime-power tails.
private lemma W_bound (a : ℕ) (ha : 1 ≤ a) :
    Summable (W a) ∧ (∑' d, W a d) ≤ Real.exp (∑' p, cost p) * 8^a.primeFactors.card := by
  have hpos (d : ℕ) : 0 ≤ W a d := div_nonneg (abs_nonneg _) (den_nonneg _)
  have bound (M : ℕ) : (∑ n ∈ range M, W a (n+1)) ≤
      Real.exp (∑' p, cost p) * 8^a.primeFactors.card := by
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
      _ ≤ ∏ p ∈ (M+1).primesBelow, Real.exp (cost p)*(if p ∈ a.primeFactors then 8 else 1) := by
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
  rw [hsum.tsum_eq_zero_add,show W a 0 = 0 by simp [W,den_zero],zero_add]
  exact hs.tsum_le_of_sum_range_le bound


theorem c_quarter (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, 1 ≤ a →
      Summable (fun d : ℕ => |c a d| / (d : ℝ)^(1/4:ℝ)) ∧
      (∑' d : ℕ, |c a d| / (d : ℝ)^(1/4:ℝ)) ≤ C * (a : ℝ) ^ ξ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (1/ξ))
  have hN0 : 0 < (N:ℝ) := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hN)
  have hNξ : 1/(N:ℝ) ≤ ξ := (div_le_iff₀ hN0).mpr
    (by simpa only [mul_comm ξ (N:ℝ)] using
      (div_lt_iff₀ hξ).mp ((le_max_right _ _).trans_lt hN) |>.le)
  obtain ⟨C,hC,h⟩ := prime_count N hN0
  let B := Real.exp (∑' p, cost p)
  refine ⟨B*C, by positivity, fun a ha => ?_⟩
  have he (d : ℕ) : W a d = |c a d| / (d : ℝ)^(1/4:ℝ) := by
    unfold W
    rw [den_eq (Nat.cast_nonneg _)]
  simp_rw [← he]
  obtain ⟨hs,hb⟩ := W_bound a ha
  refine ⟨hs,hb.trans ?_⟩
  calc
    _ ≤ B*(C*(a:ℝ)^(1/(N:ℝ))) := mul_le_mul_of_nonneg_left (h a ha) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ (a:ℝ) by exact_mod_cast ha) hNξ) hC.le)
        (by positivity)

lemma c_defeq (a d : ℕ) : c a d = FareyCut.sfC a d := rfl

end Sf9Q
end

open Finset
namespace Sf9C2

private lemma cut_mem {x u : ℝ} {d k : ℕ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hd : 0 < d) :
    k ∈ Finset.Ioc ⌊x/(d:ℝ)⌋₊ ⌊x/(d:ℝ)+u/d⌋₊ ↔
      d*k ∈ Finset.Ioc ⌊x⌋₊ ⌊x+u⌋₊ := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  rw [mem_Ioc,mem_Ioc,← add_div, Nat.floor_lt (by positivity : 0 ≤ x/(d:ℝ)),
    Nat.le_floor_iff (by positivity : 0 ≤ (x+u)/(d:ℝ)), Nat.floor_lt hx,
    Nat.le_floor_iff (add_nonneg hx hu),div_lt_iff₀ hd',le_div_iff₀ hd',Nat.cast_mul,mul_comm (k:ℝ)]

private lemma cut_reindex {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) {d : ℕ} (hd : 0 < d) :
    (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊x+u⌋₊).filter (fun n => d ∣ n),
      (ArithmeticFunction.moebius (n/d) : ℝ)^2) = mass (u/(d:ℝ)) (x/(d:ℝ)) := by
  have he : (Finset.Ioc ⌊x⌋₊ ⌊x+u⌋₊).filter (fun n => d ∣ n) =
      (Finset.Ioc ⌊x/(d:ℝ)⌋₊ ⌊x/(d:ℝ)+u/d⌋₊).image (fun k => d*k) := by
    ext n
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨h,⟨k,rfl⟩⟩
      exact ⟨k,(cut_mem hx hu hd).mpr h,rfl⟩
    · rintro ⟨k,h,rfl⟩
      exact ⟨(cut_mem hx hu hd).mp h,dvd_mul_right d k⟩
  rw [he,sum_image]
  · simp only [Nat.mul_div_cancel_left _ hd,mass]
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hd h

theorem finite_window (a N : ℕ) (x u : ℝ) (ha : 1 ≤ a) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hN : ⌊x+u⌋₊ ≤ N) :
    ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+u⌋₊, FareyCut.v a n =
    ∑ d ∈ Finset.Icc 1 N, FareyCut.sfC a d * mass (u/(d:ℝ)) (x/(d:ℝ)) := by
  calc
    _ = ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+u⌋₊,
        ∑ d ∈ Finset.Icc 1 N, if d ∣ n then
          FareyCut.sfC a d * (ArithmeticFunction.moebius (n/d) : ℝ)^2 else 0 := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
      have hn' : 1 ≤ n := by omega
      rw [FareyCut.conv _ _ ha hn',← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext d
      rw [Nat.mem_divisors,mem_filter,mem_Icc]
      constructor
      · rintro ⟨h,_⟩
        have h₁ := Nat.le_of_dvd hn' h
        have h₂ := Nat.pos_of_dvd_of_pos h hn'
        exact ⟨⟨h₂,by omega⟩,h⟩
      · exact fun h => ⟨h.2,by omega⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter,← mul_sum,cut_reindex hx hu (mem_Icc.mp hd).1]

end Sf9C2


open Finset
namespace Sf9C2

private lemma mean_tail_raw {v d u : ℝ} (hu : 0 < u) (hd : u ≤ d) :
    u*(6/Real.pi^2)*|v/d| ≤ |v|/d^(1/4:ℝ)*u^(1/4:ℝ) := by
  have hdp := hu.trans_le hd
  have hpi : 6/Real.pi^2 ≤ 1 := by
    rw [div_le_one (by positivity : 0 < Real.pi^2)]
    nlinarith [Real.pi_gt_three]
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hu.le hpi) (abs_nonneg _)).trans ?_
  rw [abs_div,abs_of_pos hdp]
  have hr : u*d^(1/4:ℝ) ≤ u^(1/4:ℝ)*d := by
    calc
      _ = u^(1/4:ℝ)*u^(3/4:ℝ)*d^(1/4:ℝ) := by
        rw [← Real.rpow_add hu,show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one]
      _ ≤ u^(1/4:ℝ)*d^(3/4:ℝ)*d^(1/4:ℝ) := by gcongr
      _ = _ := by
        rw [mul_assoc,← Real.rpow_add hdp,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hr (abs_nonneg v)]

theorem mean_tail (a : ℕ) (Z u A : ℝ) (hZ : 2 ≤ Z) (hu : 0 < u) (huZ : u ≤ Z/4)
    (hs : Summable (fun d : ℕ => |FareyCut.sfC a d|/(d:ℝ)^(1/4:ℝ)))
    (hb : (∑' d : ℕ, |FareyCut.sfC a d|/(d:ℝ)^(1/4:ℝ)) ≤ A) :
    Summable (fun d : ℕ => FareyCut.sfC a d/(d:ℝ)) ∧
      |u*(6/Real.pi^2)*((∑' d : ℕ, FareyCut.sfC a d/(d:ℝ)) -
       ∑ d ∈ Finset.Icc 1 ⌊5*Z/4⌋₊, FareyCut.sfC a d/(d:ℝ))| ≤ A*B Z u := by
  let q : ℕ → ℝ := fun d => FareyCut.sfC a d/(d:ℝ)
  let w : ℕ → ℝ := fun d => |FareyCut.sfC a d|/(d:ℝ)^(1/4:ℝ)
  let J := Finset.Icc 1 ⌊5*Z/4⌋₊
  have hw (d : ℕ) : 0 ≤ w d := by unfold w; positivity
  have hq : Summable q := by
    refine Summable.of_norm_bounded hs ?_
    intro d
    rcases Nat.eq_zero_or_pos d with h|h
    · subst d; simp [q]
    have hd : (1:ℝ) ≤ d := by exact_mod_cast h
    unfold q
    rw [Real.norm_eq_abs,abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      ((Real.rpow_le_rpow_of_exponent_le hd (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  refine ⟨hq,?_⟩
  let q₀ := fun d => if d ∈ J then q d else 0
  have hq₀ : HasSum q₀ (∑ d ∈ J, q₀ d) := hasSum_sum_of_ne_finset_zero
    (fun d h => ite_eq_right h)
  have he : ∑' d, q₀ d = ∑ d ∈ J, q d :=
    hq₀.tsum_eq.trans (sum_congr rfl (fun d h => ite_eq_left h))
  change |u*(6/Real.pi^2)*((∑' d, q d) - ∑ d ∈ J, q d)| ≤ A*B Z u
  rw [← he,← hq.tsum_sub hq₀.summable,← tsum_mul_left,← Real.norm_eq_abs]
  have h₁ := ((hq.sub hq₀.summable).mul_left (u*(6/Real.pi^2)))
  refine (norm_tsum_le_tsum_norm h₁.norm).trans ?_
  have h₂ (d : ℕ) : ‖u*(6/Real.pi^2)*(q d-q₀ d)‖ ≤ w d * u^(1/4:ℝ) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < u*(6/Real.pi^2))]
    by_cases hd : d ∈ J
    · simp only [q₀,ite_eq_left hd,sub_self,abs_zero,mul_zero]
      exact mul_nonneg (hw d) (by positivity)
    unfold q₀
    rw [ite_eq_right hd,sub_zero]
    rcases Nat.eq_zero_or_pos d with h|h
    · subst d; simp [q,w]
    have hdn : ⌊5*Z/4⌋₊ < d := lt_of_not_ge (fun hl => hd (mem_Icc.mpr ⟨h,hl⟩))
    have hdl := (Nat.floor_lt (show 0 ≤ 5*Z/4 by linarith)).mp hdn
    exact mean_tail_raw hu (by linarith : u ≤ (d:ℝ))
  refine (h₁.norm.tsum_le_tsum h₂ (hs.mul_right (u^(1/4:ℝ)))).trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul hb (le_add_of_nonneg_right (by positivity : 0 ≤ u/Z^(39/100:ℝ)))
    (by positivity) ((tsum_nonneg hw).trans hb)

end Sf9C2


noncomputable section
namespace Sf9C2
open MeasureTheory Finset

lemma mass_measurable (u : ℝ) : Measurable (mass u) := by
  have hf : Measurable (fun x : ℝ => ⌊x⌋₊) := Nat.measurable_floor
  have hg : Measurable (fun x : ℝ => ⌊x+u⌋₊) := hf.comp (measurable_id.add_const u)
  let f : ℕ × ℕ → ℝ := fun p => ∑ n ∈ Finset.Ioc p.1 p.2, (ArithmeticFunction.moebius n:ℝ)^2
  have hm : Measurable f := measurable_of_countable _
  exact hm.comp (hf.prodMk hg)

lemma error_measurable (u d : ℝ) : Measurable (error u d) :=
  ((mass_measurable (u/d)).comp (measurable_id.div_const d)).sub measurable_const

lemma error_sq_integrable (Z u d : ℝ) (_hZ : 2≤Z) (_hu : 0<u) (hd : 0<d) :
    IntegrableOn (fun x => error u d x^2) (Set.Icc (Z/2) Z) := by
  let V : Measure ℝ := volume.restrict (Set.Icc (Z/2) Z)
  let N : ℕ := ⌊(Z+u)/d⌋₊
  let S : ℝ := ∑ n ∈ Finset.range (N+1), (ArithmeticFunction.moebius n:ℝ)^2
  let C : ℝ := |6*(u/d)/Real.pi^2|
  have : IsFiniteMeasure V := Real.isFiniteMeasure_restrict_Icc _ _
  change Integrable (fun x => error u d x^2) V
  apply Integrable.of_bound ((error_measurable u d).pow_const 2).aestronglyMeasurable ((S+C)^2)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
  have hN : ⌊x/d+u/d⌋₊ ≤ N := by
    unfold N
    rw [← add_div]
    exact Nat.floor_mono (div_le_div_of_nonneg_right (add_le_add_left hx.2 u) hd.le)
  have hS : mass (u/d) (x/d) ≤ S := by
    unfold mass S
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn =>
      mem_range.mpr (Nat.lt_succ_of_le ((mem_Ioc.mp hn).2.trans hN)))
      (fun n _ _ => sq_nonneg _)
  have hp : 0 ≤ mass (u/d) (x/d) := by
    unfold mass
    exact Finset.sum_nonneg fun n _ => sq_nonneg _
  have he : |error u d x| ≤ S+C := by
    unfold error C
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hp];linarith)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) he 2

end Sf9C2
end

noncomputable section
namespace Sf9C2
open MeasureTheory

lemma shrinkB {Z u d : ℝ} (hZ : 0 < Z) (hu : 0 < u) (hd : 1 ≤ d) :
    B (Z/2/d) (u/d) ≤ (2*B Z u)/d^(1/4:ℝ) := by
  have hd0 : 0 < d := by linarith
  have h2 : (2:ℝ)^(39/100:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (39/100:ℝ) ≤ 1)
  have hd2 : d^(39/100:ℝ)*d^(1/4:ℝ) ≤ d := by
    rw [← Real.rpow_add hd0]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd
      (by norm_num : (39/100:ℝ)+1/4 ≤ 1)
  have hh : (u/d) / ((Z/2/d)^(39/100:ℝ)) ≤ (2*(u/Z^(39/100:ℝ)))/d^(1/4:ℝ) := by
    rw [Real.div_rpow (by positivity) hd0.le, Real.div_rpow hZ.le (by norm_num)]
    field_simp
    nlinarith only [mul_le_mul h2 hd2 (by positivity) (by norm_num)]
  have h1 : (u/d)^(1/4:ℝ) ≤ 2 * u^(1/4:ℝ) / d^(1/4:ℝ) := by
    rw [Real.div_rpow hu.le hd0.le]
    exact div_le_div_of_nonneg_right (by linarith [show 0 < u^(1/4:ℝ) by positivity]) (by positivity)
  unfold B
  rw [mul_add, add_div]
  exact add_le_add h1 hh

theorem main_d {C₀ Z u d : ℝ} (hc : 0 < C₀)
    (hm : ∀ Z u : ℝ, 2 ≤ Z → 0 < u → u ≤ Z →
        (∫ x in Set.Icc Z (2*Z), (mass u x - 6*u/Real.pi^2)^2) ≤ Z * (C₀ * B Z u)^2)
    (hZ : 2 ≤ Z) (hu : 0 < u) (hu' : u ≤ Z/4) (hd : 1 ≤ d) (hd' : d ≤ Z/4) :
    (∫ x in Set.Icc (Z/2) Z, error u d x ^ 2) ≤ (Z/2)*(2*C₀*B Z u/d^(1/4:ℝ))^2 := by
  have hZ0 : 0 < Z := by linarith
  have hd0 : 0 < d := by linarith
  let X := Z/2/d
  let U := u/d
  let f := fun x => (mass U x - 6*U/Real.pi^2)^2
  have hx : 2 ≤ X := (le_div_iff₀ hd0).mpr (by linarith)
  have hU : 0 < U := div_pos hu hd0
  have hU' : U ≤ X := div_le_div_of_nonneg_right (by linarith) hd0.le
  have he : (∫ x in Set.Icc (Z/2) Z, error u d x ^ 2) = d * (∫ x in Set.Icc X (2*X), f x) := by
    change (∫ x in Set.Icc (Z/2) Z, f (x/d)) = _
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show Z/2 ≤ Z by linarith),
      ← intervalIntegral.integral_of_le (show X ≤ 2*X by linarith),
      intervalIntegral.integral_comp_div f hd0.ne', smul_eq_mul]
    rw [show 2*X = Z/d by unfold X;ring]
  rw [he]
  calc
    _ ≤ d*(X*(C₀*B X U)^2) := mul_le_mul_of_nonneg_left (hm X U hx hU hU') hd0.le
    _ = (Z/2)*(C₀*B X U)^2 := by rw [← mul_assoc]; congr 1; unfold X; field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by unfold B; positivity)
      exact (mul_le_mul_of_nonneg_left (shrinkB hZ0 hu hd) hc.le).trans_eq (by ring)
end Sf9C2
end


open MeasureTheory
namespace Sf9C2
noncomputable section

namespace LargePart

def strip (u d : ℝ) (n : ℕ) : ℝ → ℝ :=
  (Set.Ico ((n:ℝ)*d-u) ((n:ℝ)*d)).indicator (fun _ => (ArithmeticFunction.moebius n:ℝ)^2)

def M (u d x : ℝ) := ∑ n ∈ Finset.Icc 1 4, strip u d n x

theorem mass_eq {Z u d x : ℝ} (_hZ : 2 ≤ Z) (hu : 0 < u) (huZ : u ≤ Z/4)
    (hd : Z/4 < d) (hx : x ∈ Set.Icc (Z/2) Z) : mass (u/d) (x/d) = M u d x := by
  have hd0 : 0 < d := by linarith
  have hx0 : 0 ≤ x := by linarith [hx.1]
  let A := Finset.Ioc ⌊x/d⌋₊ ⌊x/d+u/d⌋₊
  have hh (n : ℕ) : n ∈ A ↔ x ∈ Set.Ico ((n:ℝ)*d-u) ((n:ℝ)*d) := by
    simp only [A,Finset.mem_Ioc,Nat.floor_lt (show 0 ≤ x/d by positivity),
      Nat.le_floor_iff (show 0 ≤ (x+u)/d by positivity),←add_div,div_lt_iff₀ hd0,
      le_div_iff₀ hd0,Set.mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have ha : A ⊆ Finset.Icc 1 4 := by
    intro n hn
    have h := (hh n).mp hn
    have hn0 : (0:ℝ) < n := pos_of_mul_pos_left (lt_of_le_of_lt hx0 h.2) hd0.le
    have hn5 : (n:ℝ) < 5 := (mul_lt_mul_iff_left₀ hd0).mp (by linarith [hx.2,h.1])
    have h1 : 0 < n := by exact_mod_cast hn0
    have h2 : n < 5 := by exact_mod_cast hn5
    exact Finset.mem_Icc.mpr ⟨h1,by omega⟩
  unfold mass M
  calc
    _ = ∑ n ∈ A, strip u d n x := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      rw [strip,Set.indicator_of_mem ((hh n).mp hn)]
    _ = _ := Finset.sum_subset ha (fun n _ hn =>
      Set.indicator_of_notMem (mt (hh n).mpr hn) _)

theorem strip_bounds (u d : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ strip u d n x ∧ strip u d n x ≤ 1 := by
  unfold strip
  by_cases h : x ∈ Set.Ico ((n:ℝ)*d-u) ((n:ℝ)*d)
  · rw [Set.indicator_of_mem h]
    have hμ : |(ArithmeticFunction.moebius n:ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))
    exact ⟨sq_nonneg _, by nlinarith [sq_abs (ArithmeticFunction.moebius n:ℝ), abs_nonneg (ArithmeticFunction.moebius n:ℝ)]⟩
  · rw [Set.indicator_of_notMem h]
    norm_num

theorem bounds (u d x : ℝ) : 0 ≤ M u d x ∧ M u d x ≤ 4 := by
  refine ⟨Finset.sum_nonneg fun n _ => (strip_bounds u d n x).1, ?_⟩
  have h := Finset.sum_le_sum (s:=Finset.Icc 1 4) (fun n _ => (strip_bounds u d n x).2)
  simpa [M,Nat.card_Icc] using h

theorem int_strip (u d : ℝ) (n : ℕ) : Integrable (strip u d n) := by
  exact (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))

theorem int_M (u d : ℝ) : Integrable (M u d) :=
  integrable_finsetSum _ (fun n _ => int_strip u d n)

theorem total (u d : ℝ) (hu : 0 < u) : (∫ x : ℝ, M u d x) ≤ 4*u := by
  unfold M
  rw [integral_finsetSum _ (fun n _ => int_strip u d n)]
  calc
    _ ≤ ∑ _n ∈ Finset.Icc (1:ℕ) 4, u := by
      apply Finset.sum_le_sum
      intro n _
      unfold strip
      rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico, smul_eq_mul,
          sub_sub_cancel, max_eq_left hu.le]
      have hμ : |(ArithmeticFunction.moebius n:ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))
      exact mul_le_of_le_one_right hu.le (by
        nlinarith [sq_abs (ArithmeticFunction.moebius n:ℝ), abs_nonneg (ArithmeticFunction.moebius n:ℝ)])
    _ = _ := by norm_num [Nat.card_Icc]

theorem totalOn {Z u d : ℝ} (hZ : 2 ≤ Z) (hu : 0 < u) (huZ : u ≤ Z/4)
    (hd : Z/4 < d) :
    (∫ x in Set.Icc (Z/2) Z, M u d x) ≤ 8*Z*(u/d) := by
  have hz : 0 < Z := by linarith
  have hd0 : 0 < d := by linarith
  by_cases h : d ≤ 2*Z
  · refine (integral_mono_measure (Measure.restrict_le_self)
      (Filter.Eventually.of_forall (fun x => (bounds u d x).1)) (int_M u d)).trans
      ((total u d hu).trans ?_)
    rw [← mul_div_assoc, le_div_iff₀ hd0]
    nlinarith
  · have hzero : Set.EqOn (M u d) (fun _ => 0) (Set.Icc (Z/2) Z) := by
      intro x hx
      unfold M
      apply Finset.sum_eq_zero
      intro n hn
      unfold strip
      apply Set.indicator_of_notMem
      intro he
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      nlinarith [hx.2,he.1]
    rw [setIntegral_congr_fun measurableSet_Icc hzero, integral_zero]
    positivity

theorem compare {Z u d : ℝ} (hZ : 2 ≤ Z) (hu : 0 < u) (huZ : u ≤ Z/4)
    (hd : Z/4 < d) :
    8 * (8*Z*(u/d)) + (Z-Z/2)*(2*(u/d)) ≤ (Z/2)*(100*B Z u/d^(1/4:ℝ))^2 := by
  have hz : 0 < Z := by linarith
  have hd0 : 0 < d := by linarith
  have h1 : u/d ≤ 1 := (div_le_one hd0).mpr (by linarith)
  have h2 : u/d ≤ (B Z u/d^(1/4:ℝ))^2 := by
    have h3 : u/d ≤ ((u/d)^(1/4:ℝ))^2 := by
      rw [←Real.rpow_mul_natCast (by positivity : 0 ≤ u/d)]
      have h4 := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < u/d) h1
        (show (1/4:ℝ)*(↑(2:ℕ):ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at h4
    rw [Real.div_rpow hu.le hd0.le] at h3
    refine h3.trans ?_
    unfold B
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  rw [mul_div_assoc 100, mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left h2 hz.le, show 0 ≤ Z*(u/d) by positivity]

theorem majorant {Z u d x : ℝ} (hZ : 2 ≤ Z) (hu : 0 < u) (huZ : u ≤ Z/4)
    (hd : Z/4 < d) (hx : x ∈ Set.Icc (Z/2) Z) :
    |error u d x|^2 ≤ 8 * M u d x + 2*(u/d) := by
  have hd0 : 0 < d := by linarith
  have h0 : 0 < u/d := by positivity
  have h1 : u/d ≤ 1 := (div_le_one hd0).mpr (by linarith)
  have h2 : 6*(u/d)/Real.pi^2 ≤ u/d :=
    (div_le_iff₀ (by positivity : 0 < Real.pi^2)).mpr (by
      have hp : 6 ≤ Real.pi^2 := by nlinarith [Real.pi_gt_three]
      nlinarith)
  have h3 : 0 ≤ 6*(u/d)/Real.pi^2 := by positivity
  have h4 : (6*(u/d)/Real.pi^2)^2 ≤ u/d := by nlinarith
  obtain ⟨ha,hb⟩ := bounds u d x
  rw [sq_abs, error, mass_eq hZ hu huZ hd hx]
  nlinarith [sq_nonneg (M u d x + 6*(u/d)/Real.pi^2)]

end LargePart
open LargePart

theorem large (Z u d : ℝ) (hZ : 2 ≤ Z) (hu : 0 < u) (huZ : u ≤ Z/4)
    (hd : Z/4 < d) :
    (∫ x in Set.Icc (Z/2) Z, |error u d x|^2) ≤ (Z/2)*(100*B Z u/d^(1/4:ℝ))^2 := by
  have hM : IntegrableOn (fun x => 8 * M u d x) (Set.Icc (Z/2) Z) :=
    ((int_M u d).const_mul _).integrableOn
  have hC : IntegrableOn (fun _ => 2*(u/d)) (Set.Icc (Z/2) Z) := integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  refine (integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun x => sq_nonneg |error u d x|)) (hM.add hC)
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun x hx =>
      majorant hZ hu huZ hd hx))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hM hC, integral_const_mul, setIntegral_const, Real.volume_real_Icc,
    smul_eq_mul, max_eq_left (by linarith : 0 ≤ Z-Z/2)]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left (totalOn hZ hu huZ hd)
    (by norm_num : (0:ℝ) ≤ 8)) _).trans (compare hZ hu huZ hd)

end
end Sf9C2


namespace Sf9C2
open MeasureTheory Finset

lemma pointwise (S : Finset ℕ) (c q : ℕ → ℝ) (e : ℕ → ℝ → ℝ)
    (hq : ∀ d ∈ S, 0 < q d) (x : ℝ) :
    (∑ d ∈ S, c d * e d x)^2 ≤
      (∑ d ∈ S, |c d| / q d) * ∑ d ∈ S, |c d| * q d * (e d x)^2 := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul S ?_ ?_ ?_
  · intro d hd
    exact div_nonneg (abs_nonneg _) (hq _ hd).le
  · intro d hd
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (hq _ hd).le) (sq_nonneg _)
  intro d hd
  have h := hq _ hd
  apply le_of_eq
  rw [mul_pow, ← sq_abs (c d)]
  field_simp

theorem weighted (S : Finset ℕ) (c q : ℕ → ℝ) (e : ℕ → ℝ → ℝ)
    (μ : Measure ℝ) (M K : ℝ) (hq : ∀ d ∈ S, 0 < q d)
    (hme : ∀ d ∈ S, AEStronglyMeasurable (e d) μ)
    (hi : ∀ d ∈ S, Integrable (fun x => (e d x)^2) μ)
    (hb : ∀ d ∈ S, (∫ x, (e d x)^2 ∂μ) ≤ M*(K/q d)^2) :
    Integrable (fun x => (∑ d ∈ S, c d*e d x)^2) μ ∧
    (∫ x, (∑ d ∈ S, c d*e d x)^2 ∂μ) ≤ M*(K*∑d∈S, |c d|/q d)^2 := by
  let B := ∑ d ∈ S, |c d|/q d
  have hB : 0 ≤ B := sum_nonneg fun d hd => div_nonneg (abs_nonneg _) (hq _ hd).le
  let f := fun (d : ℕ) (x : ℝ) => |c d| * q d * (e d x)^2
  have hf (d) (hd : d ∈ S) : Integrable (f d) μ := (hi d hd).const_mul _
  have hmaj := (integrable_finsetSum S hf).const_mul B
  have hm : AEStronglyMeasurable (fun x => ∑ d ∈ S, c d*e d x) μ :=
    Finset.aestronglyMeasurable_fun_sum S (f := fun d x => c d * e d x)
      fun d hd => (hme d hd).const_mul _
  have hsum : Integrable (fun x => (∑ d ∈ S, c d*e d x)^2) μ :=
    hmaj.mono_nonneg (hm.pow 2) (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall (pointwise S c q e hq))
  refine ⟨hsum,(integral_mono hsum hmaj (pointwise S c q e hq)).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum S hf]
  calc
    _ ≤ B * (∑ d ∈ S, M*K^2*(|c d|/q d)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun d hd => ?_) hB
      dsimp [f]
      rw [integral_const_mul]
      have h := hq d hd
      refine (mul_le_mul_of_nonneg_left (hb d hd)
        (mul_nonneg (abs_nonneg _) h.le)).trans_eq ?_
      field_simp
    _ = _ := by
      rw [← mul_sum]
      dsimp [B]
      ring

end Sf9C2

noncomputable section
namespace Sf9C2
open MeasureTheory Finset

theorem transfer
    (hf : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ Z u : ℝ,
      2 ≤ Z → 0 < u → u ≤ Z →
      (∫ x in Set.Icc Z (2*Z), (mass u x-6*u/Real.pi^2)^2) ≤ Z*(C₀*B Z u)^2)
    (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z u : ℝ) (a : ℕ), 2 ≤ Z → 0 < u → u ≤ Z/4 → 1 ≤ a →
    Summable (fun d : ℕ => FareyCut.sfC a d/(d:ℝ)) ∧
      (∫ x in Set.Icc (Z/2) Z,
        ((∑ n ∈ Ioc ⌊x⌋₊ ⌊x+u⌋₊, FareyCut.v a n) -
          u*(6/Real.pi^2*(∑' d : ℕ, FareyCut.sfC a d/(d:ℝ))))^2) ≤
        (Z/2)*(C*(a:ℝ)^ξ*B Z u)^2 := by
  obtain ⟨C₀,hC₀,hmp⟩ := hf
  obtain ⟨C,hC,hweight⟩ := Sf9Q.c_quarter ξ hξ
  let K : ℝ := max (2*C₀) 100
  have hK : 0 < K := lt_of_lt_of_le (by norm_num : (0:ℝ)<100) (le_max_right ..)
  refine ⟨2*(K+1)*C, by positivity, ?_⟩
  intro Z u a hZ hu huZ ha
  let N : ℕ := ⌊5*Z/4⌋₊
  let S := Icc 1 N
  let μ := volume.restrict (Set.Icc (Z/2) Z)
  let A : ℝ := C*(a:ℝ)^ξ
  let P : ℝ := B Z u
  let E := fun d : ℕ => error u (d:ℝ)
  let q := fun d : ℕ => (d:ℝ)^(1/4:ℝ)
  let c := FareyCut.sfC a
  let e := fun x : ℝ => ∑ d ∈ S, c d*E d x
  let r := u*(6/Real.pi^2) * ((∑' d : ℕ, c d/(d:ℝ)) -
      ∑ d ∈ S, c d/(d:ℝ))
  have hZ' : 0 < Z := by linarith
  have hA : 0 ≤ A := by unfold A; positivity
  have hP : 0 ≤ P := by unfold P B; positivity
  have hs := hweight a ha
  simp_rw [Sf9Q.c_defeq] at hs
  obtain ⟨hs,hbs⟩ := hs
  obtain ⟨hss,hr⟩ := mean_tail a Z u A hZ hu huZ hs hbs
  refine ⟨hss,?_⟩
  have hr' : |r| ≤ A*P := hr
  have hd (d : ℕ) (h : d ∈ S) : 0 < (d:ℝ) :=
    Nat.cast_pos.mpr ((mem_Icc.mp h).1.trans_lt' Nat.zero_lt_one)
  have hq (d : ℕ) (h : d ∈ S) : 0 < q d := Real.rpow_pos_of_pos (hd d h) _
  have hm (d : ℕ) (_h : d ∈ S) : AEStronglyMeasurable (E d) μ :=
    (error_measurable u (d:ℝ)).aestronglyMeasurable
  have hi (d : ℕ) (h : d ∈ S) : Integrable (fun x => (E d x)^2) μ :=
    error_sq_integrable Z u (d:ℝ) hZ hu (hd d h)
  have hper (d : ℕ) (hdS : d ∈ S) :
      (∫ x, (E d x)^2 ∂μ) ≤ (Z/2)*(K*P/q d)^2 := by
    by_cases hx : (d:ℝ) ≤ Z/4
    · have hsmall := main_d hC₀ hmp hZ hu huZ
        (show (1:ℝ) ≤ (d:ℝ) by exact_mod_cast (mem_Icc.mp hdS).1) hx
      refine hsmall.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hP)
          (hq d hdS).le) 2) (by positivity))
    · have hlarge := large Z u (d:ℝ) hZ hu huZ (lt_of_not_ge hx)
      simp only [sq_abs] at hlarge
      refine hlarge.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hP)
          (hq d hdS).le) 2) (by positivity))
  obtain ⟨heInt,hE⟩ := weighted S c q E μ (Z/2) (K*P) hq hm hi hper
  have hsum : (∑ d ∈ S, |c d|/q d) ≤ A :=
    (hs.sum_le_tsum S (fun _ _ => by positivity)).trans hbs
  have hE' : (∫ x, (e x)^2 ∂μ) ≤ (Z/2)*(K*P*A)^2 :=
    hE.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hsum (mul_nonneg hK.le hP)) 2) (by positivity))
  have heq (x : ℝ) (hx : x ∈ Set.Icc (Z/2) Z) :
      (∑ n ∈ Ioc ⌊x⌋₊ ⌊x+u⌋₊, FareyCut.v a n) -
          u*(6/Real.pi^2*(∑' d : ℕ, c d/(d:ℝ))) = e x-r := by
    rw [finite_window a N x u ha (by linarith [hx.1]) hu.le
      (Nat.floor_mono (by linarith [hx.2]))]
    unfold e E error r
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hf' : (∑ d ∈ S, c d * (6*(u/(d:ℝ))/Real.pi^2)) =
        u*(6/Real.pi^2)*(∑ d ∈ S, c d/(d:ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [hf']
    dsimp [c]
    ring
  have hEcm (x : ℝ) : (e x-r)^2 ≤ 2*(e x)^2+2*r^2 := by nlinarith [sq_nonneg (e x+r)]
  have hp1 : Integrable (fun x => 2*(e x)^2) μ := heInt.const_mul 2
  have hp2 : Integrable (fun _ => 2*r^2) μ := by
    change IntegrableOn (fun _ => 2*r^2) (Set.Icc (Z/2) Z)
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hbound : (∫ x, (e x-r)^2 ∂μ) ≤ 2*(∫ x, (e x)^2 ∂μ) + (Z/2)*(2*r^2) := by
    calc
      _ ≤ ∫ x, (2*(e x)^2+2*r^2) ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (hp1.add hp2) (ae_of_all _ hEcm)
      _ = _ := by
        rw [integral_add hp1 hp2, integral_const_mul, integral_const]
        have hm' : μ.real Set.univ = Z/2 := by
          have a : Z/2 ≤ Z := by linarith
          simp only [μ, Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
          rw [← Measure.real, Real.volume_real_Icc_of_le a]
          ring
        rw [hm',smul_eq_mul]
  have hr2 : r^2 ≤ (A*P)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hr' 2
  calc
    _ = ∫ x, (e x-r)^2 ∂μ := setIntegral_congr_fun measurableSet_Icc (fun x hx => by rw [heq x hx])
    _ ≤ 2*(∫ x, (e x)^2 ∂μ)+(Z/2)*(2*r^2) := hbound
    _ ≤ 2*((Z/2)*(K*P*A)^2)+(Z/2)*(2*(A*P)^2) := by
      gcongr
    _ ≤ _ := by
      change 2*((Z/2)*(K*P*A)^2)+(Z/2)*(2*(A*P)^2) ≤ (Z/2)*((2*(K+1)*C)*(a:ℝ)^ξ*P)^2
      rw [show (2*(K+1)*C)*(a:ℝ)^ξ*P = 2*(K+1)*(A*P) by unfold A; ring]
      have h1 : 0 ≤ (A*P)^2 := sq_nonneg _
      have h2 : 2*K^2+2 ≤ (2*(K+1))^2 := by nlinarith [sq_nonneg K,hK.le]
      calc
        _ = (Z/2)*((2*K^2+2)*(A*P)^2) := by ring
        _ ≤ (Z/2)*((2*(K+1))^2*(A*P)^2) := by gcongr
        _ = _ := by ring

end Sf9C2
end

theorem Conjectures.TriangleLogSaving.Sf9Cut2 :
let v : ℕ → ℕ → ℝ := fun a q =>
  if Squarefree q ∧ Nat.Coprime q a then ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 else 0
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1 : ℝ) ^ (n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) - 1)
let m : ℕ → ℝ := fun a => 6 / Real.pi ^ 2 * ∑' d : ℕ, c a d / (d : ℝ)
let μ : ℕ → ℝ := fun r => (ArithmeticFunction.moebius r : ℝ)
(∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (Z u : ℝ), 2 ≤ Z → 0 < u → u ≤ Z →
  let J := fun (x : ℝ) => Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊
  let B := u ^ (1 / 4 : ℝ) + u / Z ^ (39 / 100 : ℝ)
  (∫ x in Set.Icc Z (2 * Z), ((∑ n ∈ J x, (μ n) ^ 2) - 6 * u / Real.pi ^ 2) ^ 2) ≤
    Z * (C₀ * B) ^ 2) →
∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, 0 < C ∧ ∀ (Z u : ℝ) (a : ℕ),
  2 ≤ Z → 0 < u → u ≤ Z / 4 → 1 ≤ a →
  let J := fun (x : ℝ) => Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊
  let B := u ^ (1 / 4 : ℝ) + u / Z ^ (39 / 100 : ℝ)
  Summable (fun d : ℕ => c a d / (d : ℝ)) ∧
  (∫ x in Set.Icc (Z / 2) Z, ((∑ n ∈ J x, v a n) - u * m a) ^ 2) ≤
    (Z / 2) * (C * (a : ℝ) ^ ξ * B) ^ 2 := by
  intro v c m mu hf xi hxi
  exact Sf9C2.transfer hf xi hxi
