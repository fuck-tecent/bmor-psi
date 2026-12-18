import Mathlib
import Conjectures.TriangleLogSaving.F03cV2
import Conjectures.TriangleLogSaving.F02eV2

/- Put x = y/Y and R = N*x.  We truncate the Ramanujan expansion at M = N³.
   For a fixed numerator a, write Q = a/x, L = Q/R, u = Q/q and t = (Q-q)/L.
   Poisson summation isolates the central peak; its exact shape u²·hat(u*t)
   is approximated by hat(t), with error O(1/R) times a summable envelope.
   When the restrictions q ≤ M and a ≤ M*x disagree, the envelope controls
   the discrepancy by a shifted harmonic sum. The subtracted mean is
   negligible by Poisson summation on the whole integer lattice.
   This gives pointwise error O(N^{-1/4}) on the support of W. -/

section
noncomputable section
namespace FreqLift
open FreqBlock MeasureTheory

def v (a q : ℕ) : ℝ :=
  if 0 < q ∧ Squarefree q ∧ Nat.Coprime q a then ((q:ℝ)/(Nat.totient q:ℝ))^2 else 0

def c (a n : ℕ) : ℝ := if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)

def m (a : ℕ) : ℝ := 6 / Real.pi^2 * ∑' d : ℕ, c a d / (d:ℝ)

def hat (Φ : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ z : ℝ, (Φ z:ℂ) * e (-2*Real.pi*z*t)

def H (a : ℕ) (h y : ℝ) := (a:ℝ)*h/y^2

def k (Φ : ℝ → ℝ) (a : ℕ) (h Y y q : ℝ) :=
  hat Φ (((a:ℝ)*Y/y-q)/H a h y)

def U (Φ : ℝ → ℝ) (a : ℕ) (h Y y : ℝ) :=
  (∑' q : ℕ, if q = 0 then (0:ℂ) else ((v a q-m a:ℝ):ℂ)*k Φ a h Y y q) /
   (((a:ℝ)*H a h y:ℝ):ℂ)

lemma hat_eq (Φ : ℝ → ℝ) (t : ℝ) :
    hat Φ t = TriangleP.Φhat (fun x => (Φ x:ℂ)) t := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (Φ x:ℂ)*e _ = (Φ x:ℂ)*_
  unfold e
  congr 2
  push_cast
  ring

lemma rapid (M : ℕ) (Φ : ℝ → ℝ) (hΦ : valid Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖hat Φ t‖ ≤ C/(1+|t|)^M := by
  simp_rw [hat_eq]
  exact ODX.rapid M Φ hΦ

end FreqLift
end
end

section
noncomputable section
namespace FreqLift
open Finset

set_option maxRecDepth 4000 in
private lemma prime_count : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (4:ℝ)^n.primeFactors.card ≤ C*(n:ℝ)^(1/100:ℝ) := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((4:ℝ)^100)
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
  have ht : ((4:ℝ)^t.card)^100 ≤ (n:ℝ) := by
    calc
      _ = ∏ _ ∈ t, (4:ℝ)^100 := by rw [prod_const,← pow_mul,← pow_mul,mul_comm]
      _ ≤ ∏ p ∈ t, (p:ℝ) := by
        refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
        exact hM.le.trans (Nat.cast_le.mpr (le_of_not_ge (mem_filter.mp hp).2))
      _ ≤ _ := by rw [← Nat.cast_prod];exact Nat.cast_le.mpr (Nat.le_of_dvd hn hd)
  have htr := Real.rpow_le_rpow (by positivity) ht (show (0:ℝ) ≤ 1/100 by norm_num)
  rw [← Real.rpow_natCast_mul (by positivity),show (↑(100:ℕ):ℝ)*(1/100) = 1 by norm_num,
    Real.rpow_one] at htr
  rw [← hcard,pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hs) htr (by positivity) (by positivity)


private def totFun : ArithmeticFunction ℝ where
  toFun q := (q.totient:ℝ)
  map_zero' := by simp

private lemma tot_mult : totFun.IsMultiplicative := by
  refine ⟨by simp [totFun],?_⟩
  intro x y h
  change ((x*y).totient:ℝ) = (x.totient:ℝ) * (y.totient:ℝ)
  rw [Nat.totient_mul h,Nat.cast_mul]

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

private lemma v_le (a q : ℕ) : |v a q| ≤ (4:ℝ)^q.primeFactors.card := by
  unfold v
  split_ifs with hv
  · rw [abs_of_nonneg (by positivity)]
    have he : ((q:ℝ)/(q.totient:ℝ))^2 =
        ∏ p ∈ q.primeFactors, ((p:ℝ)/totFun p)^2 := by
      rw [prod_pow,prod_div_distrib,tot_mult.prod_primeFactors hv.2.1,← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree hv.2.1]
      rfl
    rw [he,← prod_const]
    refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun p hp => ?_
    have h := Nat.prime_of_mem_primeFactors hp
    change ((p:ℝ)/(p.totient:ℝ))^2 ≤ 4
    rw [Nat.totient_prime h,Nat.cast_sub h.one_le,Nat.cast_one]
    exact (ratio p (by exact_mod_cast h.two_le)).1
  · rw [abs_zero]; positivity


private def localCost (a p : ℕ) : ℝ :=
  |(if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1|

private def W (a n : ℕ) : ℝ := |c a n/(n:ℝ)|

private lemma W_eq (a n : ℕ) (hn : n ≠ 0) :
    W a n = (∏ p ∈ n.primeFactors, localCost a p)/(n:ℝ) := by
  simp only [W,c,ite_eq_right hn,abs_div,abs_prod,abs_mul,abs_pow,abs_neg,abs_one,
    one_pow,one_mul,Nat.abs_cast,localCost]

private lemma W_one (a : ℕ) : W a 1 = 1 := by simp [W_eq a 1 one_ne_zero]

private lemma W_mul (a : ℕ) {x y : ℕ} (h : x.Coprime y) :
    W a (x*y) = W a x * W a y := by
  by_cases hx : x = 0
  · simp [W,hx]
  by_cases hy : y = 0
  · simp [W,hy]
  rw [W_eq _ _ (mul_ne_zero hx hy),W_eq _ _ hx,W_eq _ _ hy,Nat.primeFactors_mul hx hy,
    prod_union h.disjoint_primeFactors,Nat.cast_mul,div_mul_div_comm]

private lemma W_power (a : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => W a (p^k)) (1+localCost a p/((p:ℝ)-1)) := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  have hg := (hasSum_geometric_of_lt_one (r:=1/(p:ℝ)) (by positivity)
    ((div_lt_iff₀ hp0).mpr (by linarith))).mul_left (localCost a p/(p:ℝ))
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one,pow_zero,W_one,add_sub_cancel_left]
  have he (k : ℕ) : W a (p^(k+1)) = localCost a p/(p:ℝ)*(1/(p:ℝ))^k := by
    rw [W_eq _ _ (pow_ne_zero _ hp.ne_zero),Nat.primeFactors_prime_pow (by omega) hp,
      prod_singleton,Nat.cast_pow,pow_succ,div_pow,one_pow]
    ring
  simp_rw [he]
  convert hg using 1
  field_simp


private def cost (p : ℕ) := 12*(1/(p:ℝ)^2)

private lemma cost_sum : Summable cost :=
  (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left 12

private lemma local_estimate {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime) :
    1+localCost a p/((p:ℝ)-1) ≤ Real.exp (cost p)*(if p ∈ a.primeFactors then 4 else 1) := by
  have h2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h0 : 0 < (p:ℝ) := by linarith
  by_cases hpa : p ∣ a
  · have hm := Nat.mem_primeFactors.mpr ⟨hp,hpa,show a ≠ 0 by omega⟩
    simp only [localCost,ite_eq_left hpa,ite_eq_left hm,zero_sub,abs_neg,abs_one]
    have hle : 1/((p:ℝ)-1) ≤ 1 := (div_le_iff₀ h1).mpr (by linarith)
    linarith [Real.one_le_exp (show 0 ≤ cost p by unfold cost; positivity)]
  have hm : p ∉ a.primeFactors := fun h => hpa (Nat.mem_primeFactors.mp h).2.1
  simp only [localCost,ite_eq_right hpa,ite_eq_right hm,mul_one]
  refine le_trans ?_ (Real.add_one_le_exp (cost p))
  rw [add_comm 1]
  refine add_le_add_left ((div_le_div_of_nonneg_right (ratio p h2).2 h1.le).trans ?_) _
  unfold cost
  field_simp
  linarith

-- Smooth truncation as in TriangleLogSaving.F01a, with geometric prime-power tails.
private lemma W_bound (a : ℕ) (ha : 1 ≤ a) :
    Summable (W a) ∧ (∑' d, W a d) ≤ Real.exp (∑' p, cost p) * 4^a.primeFactors.card := by
  have hpos (d : ℕ) : 0 ≤ W a d := abs_nonneg _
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


theorem arith : ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, 1 ≤ a →
    Summable (fun d : ℕ => |c a d/(d:ℝ)|) ∧ |m a| ≤ C*(a:ℝ)^(1/100:ℝ) ∧
    ∀ q : ℕ, 1 ≤ q → |v a q| ≤ C*(q:ℝ)^(1/100:ℝ) := by
  obtain ⟨C,hC,hc⟩ := prime_count
  let K := |6/Real.pi^2| * Real.exp (∑' p, cost p)
  have hK : 0 ≤ K := by unfold K;positivity
  refine ⟨(K+1)*C,by positivity,fun a ha => ?_⟩
  obtain ⟨hsa,hwa⟩ := W_bound a ha
  refine ⟨hsa,?_,?_⟩
  · have hnorm : Summable (fun d : ℕ => ‖c a d/(d:ℝ)‖) := by
      simp only [Real.norm_eq_abs]
      exact hsa
    have h := norm_tsum_le_tsum_norm hnorm
    simp only [Real.norm_eq_abs] at h
    rw [m,abs_mul]
    calc
      _ ≤ |6/Real.pi^2| * (Real.exp (∑' p, cost p) * 4^a.primeFactors.card) :=
        mul_le_mul_of_nonneg_left (h.trans hwa) (abs_nonneg _)
      _ = K*4^a.primeFactors.card := by unfold K;ring
      _ ≤ (K+1)*(C*(a:ℝ)^(1/100:ℝ)) := mul_le_mul (by linarith) (hc a ha)
        (by positivity) (by positivity)
      _ = _ := by ring
  · intro q hq
    refine (v_le a q).trans ((hc q hq).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC.le (by linarith)) (by positivity)

end FreqLift
end
end

section
namespace FreqLift
open FreqBlock MeasureTheory Filter

private lemma hat_meas (Φ : ℝ → ℝ) (hΦ : valid Φ) : Measurable (hat Φ) := by
  have hc := (hΦ.1 1).continuous
  have hg : Continuous (Function.uncurry (fun t z : ℝ =>
      (Φ z:ℂ)*e (-2*Real.pi*z*t))) := by
    unfold Function.uncurry e
    fun_prop
  exact (StronglyMeasurable.integral_prod_right (ν:=volume) hg.stronglyMeasurable).measurable

private lemma k_meas (Φ : ℝ → ℝ) (hΦ : valid Φ) (a : ℕ) (h Y : ℝ) (q : ℕ) :
    Measurable (fun y => k Φ a h Y y (q:ℝ)) := by
  have hh : Measurable (H a h) := measurable_const.div (measurable_id.pow_const (2:ℕ))
  exact (hat_meas Φ hΦ).comp (show Measurable
    (fun y : ℝ => ((a:ℝ)*Y/y-(q:ℝ))/H a h y) from
      ((measurable_const.div measurable_id).sub measurable_const).div hh)

private lemma quotient_meas (b : ℕ → ℂ) (z : ℕ → ℝ → ℂ) (g : ℝ → ℂ)
    (hz : ∀ q, Measurable (z q)) (hg : Measurable g) :
    Measurable (fun y => (∑' q : ℕ, if q = 0 then (0:ℂ) else b q * z q y) / g y) := by
  refine Measurable.div (Measurable.tsum fun q => ?_) hg
  by_cases hq : q = 0
  · simp only [ite_eq_left hq]
    exact measurable_const
  · simp only [ite_eq_right hq]
    exact measurable_const.mul (hz q)

private lemma U_meas (Φ : ℝ → ℝ) (hΦ : valid Φ) (a : ℕ) (h Y : ℝ) :
    Measurable (U Φ a h Y) := by
  have hh : Measurable (H a h) := measurable_const.div (measurable_id.pow_const (2:ℕ))
  exact quotient_meas (fun q => ((v a q-m a:ℝ):ℂ)) (fun q y => k Φ a h Y y (q:ℝ))
    (fun y => (((a:ℝ)*H a h y:ℝ):ℂ)) (k_meas Φ hΦ a h Y)
    (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hh))

private lemma u_est {A R D B t : ℝ} (hR : 0 < R) (hD : 0 < D)
    (hB : 0 ≤ B) (ht : 0 < t) (h : 2*A ≤ t) :
    B*t * (D/(1+|(A-t)/R|)^3) ≤ B*D*(2*R)^3*(1/t^2) := by
  have hh : t/(2*R) ≤ 1+|(A-t)/R| := by
    have hl : t/(2*R) ≤ -((A-t)/R) := by field_simp;linarith
    linarith [neg_le_abs ((A-t)/R)]
  calc
    _ ≤ B*t * (D/(t/(2*R))^3) := by gcongr
    _ = _ := by field_simp

theorem measurable (Φ : ℝ → ℝ) (hΦ : valid Φ) :
    (∀ a : ℕ, 1 ≤ a → ∀ h Y y : ℝ, 0 < h → 0 < Y → y ∈ Set.Icc (1:ℝ) (3/2) →
      Summable (fun q : ℕ => ‖((v a (q+1)-m a:ℝ):ℂ)*k Φ a h Y y (q+1:ℕ)‖)) ∧
    ∀ a : ℕ, 1 ≤ a → ∀ h Y : ℝ, 0 < h → 0 < Y →
      Measurable (fun y : ℝ => Set.indicator (Set.Icc (1:ℝ) (3/2)) (U Φ a h Y) y) := by
  refine ⟨?_,fun a _ h Y _ _ => (U_meas Φ hΦ a h Y).indicator measurableSet_Icc⟩
  intro a ha h Y y hh _ hy
  have hy0 : 0 < y := by linarith [hy.1]
  have hR : 0 < H a h y := by unfold H;positivity
  obtain ⟨C,hC,hc⟩ := arith
  obtain ⟨D,hD,hd⟩ := rapid 3 Φ hΦ
  have hs := ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))).mul_left
      ((C+|m a|)*D*(2*H a h y)^3)
  refine Summable.of_norm_bounded_eventually hs ?_
  rw [Nat.cofinite_eq_atTop]
  obtain ⟨n,hn⟩ := exists_nat_gt (2*((a:ℝ)*Y/y))
  filter_upwards [eventually_ge_atTop n] with q hq
  let t : ℝ := ((q+1:ℕ):ℝ)
  have ht : 1 ≤ t := by unfold t; exact_mod_cast Nat.succ_pos q
  have ht0 : 0 < t := by linarith
  have ht' : 2*((a:ℝ)*Y/y) ≤ t := hn.le.trans (Nat.cast_le.mpr (by omega))
  have hcoef : |v a (q+1)-m a| ≤ (C+|m a|)*t := by
    rw [add_mul]
    refine (abs_sub _ _).trans (add_le_add
      (((hc a ha).2.2 (q+1) (Nat.succ_pos q)).trans ?_)
      (le_mul_of_one_le_right (abs_nonneg _) ht))
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    exact (Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (1/100:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  rw [norm_norm,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul hcoef (hd _) (norm_nonneg _) (by positivity)).trans
    (u_est hR hD (by positivity) ht0 ht')

end FreqLift
end

section
namespace FreqLift
noncomputable section
open FreqBlock MeasureTheory

lemma scale_price (N R : ℝ) (hN : 1 ≤ N) (hR : N^(3/8:ℝ) ≤ R) :
    1/Real.sqrt N + (N^3)^2*N/(1+R)^40 + (N^3)^(2/100:ℝ)*(1+Real.log (N^3))/R ≤
      63*N^(-1/4:ℝ) := by
  have h : 0 < N := by linarith
  have h0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have h1 : 1/Real.sqrt N ≤ N^(-1/4:ℝ) := by
    rw [one_div, Real.sqrt_eq_rpow, ←Real.rpow_neg h.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have h2 : (N^3)^2*N/(1+R)^40 ≤ N^(-1/4:ℝ) := by
    calc
      _ ≤ (N^3)^2*N/(N^(3/8:ℝ))^40 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) _)
      _ = N^((7:ℝ) - (3/8)*↑(40:ℕ)) := by
        rw [Real.rpow_sub h,Real.rpow_mul_natCast h.le,show (7:ℝ) = ↑(7:ℕ) by norm_num,Real.rpow_natCast]
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hh : 1 + Real.log (N^3) ≤ 61*N^(1/20:ℝ) := by
    rw [Real.log_pow]; push_cast
    linarith [Real.log_le_rpow_div h.le (by norm_num : (0:ℝ)<1/20),
      Real.one_le_rpow hN (by norm_num : (0:ℝ)≤1/20)]
  have h3 : (N^3)^(2/100:ℝ)*(1+Real.log (N^3))/R ≤ 61*N^(-1/4:ℝ) := by
    calc
      _ ≤ (N^3)^(2/100:ℝ)*(61*N^(1/20:ℝ))/R :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) h0.le
      _ ≤ (N^3)^(2/100:ℝ)*(61*N^(1/20:ℝ))/N^(3/8:ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hR
      _ = 61*N^((↑(3:ℕ)*(2/100)+1/20)-3/8:ℝ) := by
        rw [Real.rpow_sub h,Real.rpow_add h,Real.rpow_natCast_mul h.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by norm_num))
        (by norm_num)
  linarith only [h1,h2,h3]


lemma scale_core (N z y : ℝ) (hN : 16^16 ≤ N) (ha : N^(-1/8:ℝ) ≤ z)
    (hb : z ≤ N^(-1/16:ℝ)) (hy : y ∈ Set.Icc (1:ℝ) (3/2)) :
    0 < z ∧ 0 < y/(Real.sqrt N/z) ∧ y/(Real.sqrt N/z) ≤ 1/4 ∧
    3 ≤ N*(y/(Real.sqrt N/z)) ∧ 3 ≤ (1/z^2)/y^2 ∧ (1/z^2)^(3/2:ℝ) ≤ N^(3/8:ℝ) ∧
    N^(3/8:ℝ) ≤ N*(y/(Real.sqrt N/z)) := by
  have h1 : 1 ≤ N := le_trans (by norm_num) hN
  have h : 0 < N := by linarith
  have hz : 0 < z := lt_of_lt_of_le (by positivity) ha
  have hy1 : 1 ≤ y := hy.1
  have hy2 : y ≤ 3/2 := hy.2
  have hy' : 0 < y := by linarith
  have hh : 16 ≤ N^(1/16:ℝ) := by
    have := Real.rpow_le_rpow (by norm_num) hN (by norm_num : (0:ℝ) ≤ 1/16)
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 16)] at this
    norm_num at this
    exact this
  have hz' : z ≤ 1/16 := by
    apply hb.trans
    rw [neg_div,Real.rpow_neg h.le]
    exact (inv_anti₀ (by norm_num) hh).trans_eq (one_div _).symm
  have hs : 1 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by simpa using h1)
  have hR : N^(3/8:ℝ) ≤ N*(y/(Real.sqrt N/z)) := by
    rw [div_div_eq_mul_div, Real.sqrt_eq_rpow]
    calc
      _ = N * (N^(-1/8:ℝ)/N^(1/2:ℝ)) := by
        rw [←Real.rpow_sub h,show (3/8:ℝ) = 1 + (-1/8 - 1/2) by norm_num,Real.rpow_add h,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (ha.trans (le_mul_of_one_le_left hz.le hy1))
          (by positivity)) h.le
  refine ⟨hz,by positivity,?_,?_,?_,?_,hR⟩
  · rw [div_div_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  · exact le_trans (by norm_num : (3:ℝ) ≤ 16) (hh.trans
      ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1:ℝ)/16 ≤ 3/8)).trans hR))
  · rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    have hh' := mul_le_mul (pow_le_pow_left₀ hy'.le hy2 2) (pow_le_pow_left₀ hz.le hz' 2)
      (sq_nonneg z) (by norm_num)
    linarith
  · have hh' : 1/z^2 ≤ N^(1/4:ℝ) := by
      apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by positivity)
        (pow_le_pow_left₀ (by positivity) ha 2)).trans_eq
      rw [one_div,←Real.rpow_mul_natCast h.le,←Real.rpow_neg h.le]
      norm_num
    calc
      _ ≤ (N^(1/4:ℝ))^(3/2:ℝ) := Real.rpow_le_rpow (by positivity) hh' (by norm_num)
      _ = _ := by rw [←Real.rpow_mul h.le]; norm_num


theorem scale : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ (N : ℕ) (z y : ℝ), N₀ ≤ N → (N:ℝ)^(-1/8:ℝ) ≤ z → z ≤ (N:ℝ)^(-1/16:ℝ) →
    y ∈ Set.Icc (1:ℝ) (3/2) →
    let Y := Real.sqrt N/z
    let h := 1/z^2
    let x := y/Y
    let R := (N:ℝ)*x
    let M := (N:ℝ)^3
    0 < z ∧ 0 < x ∧ x ≤ 1/4 ∧ 3 ≤ R ∧ 3 ≤ h/y^2 ∧ h^(3/2:ℝ) ≤ (N:ℝ)^(3/8:ℝ) ∧
    (1/Real.sqrt N + M^2*N/(1+R)^40 + M^(2/100:ℝ)*(1+Real.log M)/R ≤ C*(N:ℝ)^(-1/4:ℝ)) := by
  refine ⟨63, by norm_num,16^16,by norm_num,?_⟩
  intro N z y hN ha hb hy

  have hx : 16^16 ≤ (N:ℝ) := by exact_mod_cast hN
  obtain ⟨hz,hx₁,hx₂,hR,hh,hb',hm⟩ := scale_core N z y hx ha hb hy
  exact ⟨hz,hx₁,hx₂,hR,hh,hb',scale_price _ _ (le_trans (by norm_num) hx) hm⟩

end
end FreqLift
end

section
noncomputable section
namespace FreqLift
open FreqBlock Finset MeasureTheory

private lemma alias_lattice {x y N : ℝ} (hx : 0 < x) (hx' : x ≤ 1/4)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hN : 1 ≤ N) {j : ℤ} (hj : j ≠ 0) :
    (1 + N*x) * (1 + |(j:ℝ)|) ≤ 4*(1+|N*((j:ℝ)-(x-y))|) := by
  have hp : 0 ≤ N := by linarith
  have hjx : x ≤ |(j:ℝ)-(x-y)| := by
    rcases lt_or_gt_of_ne hj with h | h
    · have hj' : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      exact (by linarith : x ≤ -((j:ℝ)-(x-y))).trans (neg_le_abs _)
    · have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
      exact (by linarith : x ≤ (j:ℝ)-(x-y)).trans (le_abs_self _)
  have hh : |(j:ℝ)| ≤ 1 + |(j:ℝ)-(x-y)| := by
    have hz : |x-y| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith [abs_sub_abs_le_abs_sub (j:ℝ) (x-y)]
  rw [abs_mul,abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hh 1)
    (show 0 ≤ 1+N*x by positivity)).trans ?_
  have hd := abs_nonneg ((j:ℝ)-(x-y))
  linarith [mul_le_mul_of_nonneg_left hjx hp,
    mul_le_mul_of_nonneg_right (show x ≤ 1 by linarith) (mul_nonneg hp hd),
    le_mul_of_one_le_left hd hN]

theorem period (Φ : ℝ → ℝ) (hΦ : valid Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x y : ℝ), 1 ≤ N → 0 < x → x ≤ 1/4 → 0 ≤ y → y ≤ 1 →
    ‖peak Φ N (x-y) - (N:ℂ) * hat Φ ((N:ℝ)*(y-x))‖ ≤ C*N/(1+N*x)^40 := by
  obtain ⟨D,hD,hd⟩ := rapid 40 Φ hΦ
  have hlat : 0 < ∑' j, lat j :=
    (show 0 < lat 0 by norm_num [lat]).trans_le
      (lat_sum.le_tsum 0 (fun _ _ => by unfold lat; positivity))
  refine ⟨D*4^40*(∑' j, lat j), by positivity, ?_⟩
  intro N x y hn hx hx' hy hy'
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  let f := fun z => (Φ z : ℂ)
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) f :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr hΦ.1)
  have hz (z : ℝ) (h : z ≤ 0 ∨ 2 < z) : f z = 0 := by
    unfold f
    rw [hΦ.2 z (by rcases h with h|h <;> intro hm <;> linarith [hm.1, hm.2]),
      Complex.ofReal_zero]
  obtain ⟨hs,he⟩ := TriangleP.single f 2 (N:ℝ) (x-y) (by norm_num) hp hc hz
  let w := fun j : ℤ => TriangleP.Φhat f (N*((j:ℝ)-(x-y)))
  have hfin : peak Φ N (x-y) = (N:ℂ) * ∑' j : ℤ, w j := by
    push_cast at he
    refine Eq.trans ?_ he
    rw [tsum_eq_sum (s:=Icc 1 (2*N)) ?_]
    · apply sum_congr rfl
      intro n _
      unfold e f
      push_cast
      congr 2
      ring
    · intro n hn0
      have ho : (n:ℝ)/N ≤ 0 ∨ 2 < (n:ℝ)/N := by
        simp only [mem_Icc] at hn0
        by_cases h : n=0
        · simp [h]
        · right
          rw [lt_div_iff₀ hp]
          exact_mod_cast (show 2*N < n by omega)
      rw [hz _ ho, zero_mul]
  have hw0 : hat Φ ((N:ℝ)*(y-x)) = w 0 := by
    simp only [w,hat_eq,f,Int.cast_zero,zero_sub,neg_sub]
  have hw : Summable w := hs.of_norm
  rw [hfin, hw0, ← mul_sub, hw.tsum_eq_add_tsum_ite 0, add_sub_cancel_left, norm_mul,
    Complex.norm_natCast]
  let u := fun j : ℤ => if j = 0 then (0:ℂ) else w j
  have hb (j : ℤ) : ‖u j‖ ≤ D*4^40/(1+N*x)^40 * lat j := by
    by_cases hj : j = 0
    · simp only [u,hj,ite_true,norm_zero]
      unfold lat
      positivity
    simp only [u,ite_eq_right hj,w]
    refine (show ‖TriangleP.Φhat f (N*((j:ℝ)-(x-y)))‖ ≤ D/(1+|N*((j:ℝ)-(x-y))|)^40 by
      simpa only [hat_eq] using hd (N*((j:ℝ)-(x-y)))).trans ?_
    have hpw := pow_le_pow_left₀ (show 0 ≤ (1+N*x)*(1+|(j:ℝ)|) by positivity)
      (alias_lattice hx hx' hy hy' hn' hj) 40
    rw [mul_pow,mul_pow] at hpw
    have hh : (1+N*x)^40 * (1+|(j:ℝ)|)^4 ≤ 4^40 * (1+|N*((j:ℝ)-(x-y))|)^40 :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
        (le_add_of_nonneg_right (abs_nonneg _)) (by decide : 4 ≤ 40)) (by positivity)) hpw
    unfold lat
    rw [div_mul_div_comm,mul_one,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc D]
    exact mul_le_mul_of_nonneg_left hh hD.le
  have hu : Summable (fun j : ℤ => ‖u j‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hb (lat_sum.mul_left _)
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hu) hp.le).trans ?_
  apply (mul_le_mul_of_nonneg_left (hu.tsum_le_tsum hb (lat_sum.mul_left _)) hp.le).trans_eq
  rw [tsum_mul_left]
  ring

end FreqLift
end
end

section
noncomputable section
namespace FreqBlock
open Finset Filter
open private one_block feeT feeT_succ from Conjectures.TriangleLogSaving.F03cV2
open private shifted shifted_zero shifted_lim shifted_step from Conjectures.TriangleLogSaving.F02eV2

theorem truncate (Φ : ℝ → ℝ) (hΦ : valid Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ x : ℝ,
      ‖F Φ N x - block Φ N 2 (N^3) x‖ ≤ C/Real.sqrt N := by
  obtain ⟨C,hC,hc⟩ := mean_a
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(1:ℝ)) (b:=2)).exists_bound_of_continuousOn
    ((hΦ.1 0).continuous.continuousOn)
  let M := max B 1
  have hm : 0 < M := lt_max_of_lt_right zero_lt_one
  have hM (t : ℝ) : ‖Φ t‖ ≤ M := by
    by_cases h : t ∈ Set.Ioo (1:ℝ) 2
    · exact (hB t ⟨h.1.le,h.2.le⟩).trans (le_max_left _ _)
    · rw [hΦ.2 t h,norm_zero];exact hm.le
  let D := 32*M*Real.sqrt C
  have hd : 0 < D := by unfold D;positivity
  refine ⟨D,hd,?_⟩
  intro N hN x
  let Q := N^3
  let E := D/Real.sqrt N
  have hQ : 1 ≤ Q := Nat.one_le_pow 3 N hN
  have he : 0 < E := by unfold E;positivity
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hstep (j : ℕ) :
      ‖shifted Φ N Q x (j+1) - shifted Φ N Q x j‖ ≤ feeT E j - feeT E (j+1) := by
    rw [shifted_step]
    apply (one_block hΦ hm hM hC hc N (2^j*Q) (by omega) (show 0 < (2:ℕ)^j*Q by positivity) x).trans
    have hb := feeT_succ E he.le j
    have hh : 8*M*Real.sqrt C*N/Real.sqrt ((2^j*Q:ℕ):ℝ) = 1/4*feeT E j := by
      unfold Q E feeT D
      push_cast
      rw [Real.sqrt_mul (by positivity),pow_succ (N:ℝ) 2,Real.sqrt_mul (by positivity),
        Real.sqrt_sq hn.le]
      field_simp
      ring
    rw [hh]
    linarith only [hb]
  have htel (j : ℕ) :
      ‖shifted Φ N Q x j - block Φ N 2 Q x‖ ≤ E - feeT E j := by
    induction j with
    | zero => simp [shifted_zero Φ N Q x hQ,feeT]
    | succ j ih =>
      apply (norm_sub_le_norm_sub_add_norm_sub _ (shifted Φ N Q x j) _).trans
      linarith only [hstep j,ih]
  apply le_of_tendsto ((shifted_lim Φ N Q x hQ).sub_const _).norm
  exact Eventually.of_forall fun j => (htel j).trans (sub_le_self _ (by unfold feeT; positivity))

end FreqBlock
end
end

section
noncomputable section
namespace FreqLift
open Finset

def env (Q L : ℝ) (n : ℕ) := 1/(1+|(Q-((n:ℝ)+1))/L|)^2

private def anti (L t : ℝ) := t/(1+|t|/L)

private lemma anti_le {L : ℝ} (hl : 0 < L) (t : ℝ) : |anti L t| ≤ L := by
  rw [anti,abs_div,abs_of_pos (by positivity : 0 < 1+|t|/L),div_le_iff₀ (by positivity)]
  field_simp
  linarith

private lemma anti_diff {L : ℝ} (hl : 1 ≤ L) (t : ℝ) :
    1/(1+|t/L|)^2 ≤ 2*(anti L (t+1) - anti L t) := by
  have hL : 0 < L := by linarith
  let A := 1+|t+1|/L
  let B := 1+|t|/L
  have ha : 0 < A := by unfold A;positivity
  have hb : 0 < B := by unfold B;positivity
  have hAB : A ≤ 2*B := by
    unfold A B
    field_simp
    linarith [abs_add_le t 1,abs_one (α:=ℝ),abs_nonneg t]
  have h₁ : 1 ≤ (t+1)*B-t*A := by
    have h : t*|t+1| ≤ (t+1)*|t| := by
      rcases le_total 0 t with ht|ht
      · rw [abs_of_nonneg ht,abs_of_nonneg (by linarith : 0 ≤ t+1),mul_comm]
      · rw [abs_of_nonpos ht]
        rcases le_total 0 (t+1) with hu|hu
        · rw [abs_of_nonneg hu]
          nlinarith [mul_nonpos_of_nonpos_of_nonneg ht hu]
        · rw [abs_of_nonpos hu]
          exact le_of_eq (by ring)
    unfold A B
    field_simp
    linarith
  rw [abs_div,abs_of_pos hL]
  change 1/B^2 ≤ 2*((t+1)/A-t/B)
  field_simp
  nlinarith only [hAB,mul_le_mul_of_nonneg_right h₁ hb.le]

lemma env_sum (Q L : ℝ) (hl : 1 ≤ L) :
    Summable (env Q L) ∧ ∑' n : ℕ, env Q L n ≤ 4*L := by
  have hL : 0 < L := by linarith
  let f := fun i : ℕ => -anti L (Q-i)
  have he (n : ℕ) : env Q L n ≤ 2*(f (n+1)-f n) := by
    unfold f env
    rw [neg_sub_neg,Nat.cast_add,Nat.cast_one]
    simpa only [sub_add_eq_sub_sub,sub_add_cancel] using anti_diff hl (Q-(n+1))
  have ht (k : ℕ) : ∑ i ∈ range k, env Q L i ≤ 4*L := by
    apply (sum_le_sum (fun i _ => he i)).trans
    rw [← mul_sum,sum_range_sub]
    unfold f
    linarith [(abs_le.mp (anti_le hL (Q-k))).1,(abs_le.mp (anti_le hL (Q-(0:ℕ)))).2]
  have hs := summable_of_sum_range_le (fun n => by unfold env;positivity) ht
  exact ⟨hs,hs.tsum_le_of_sum_range_le ht⟩

lemma harmonic_shift (M : ℕ) (B : ℝ) (hb : 0 ≤ B) (hu : B ≤ M) :
    ∑ a ∈ Icc 1 M, (1/(a:ℝ)+1/(1+|(a:ℝ)-B|)) ≤ 3*(1+Real.log M) := by
  have hh : ∑ a ∈ Icc 1 M, 1/(a:ℝ) ≤ 1+Real.log M := by
    simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log M
  let r := ⌊B⌋₊
  have hr : r ≤ M := Nat.floor_le_of_le hu
  have hr' : (r:ℝ) ≤ B := Nat.floor_le hb
  have hr'' : B < (r:ℝ)+1 := Nat.lt_floor_add_one _
  let f := fun a : ℕ => 1/(1+|(a:ℝ)-B|)
  let T := Icc 1 M
  have hl : ∑ a ∈ T.filter (fun a => a ≤ r), f a ≤ 1+Real.log M := by
    refine le_trans ?_ hh
    refine sum_le_sum_of_injOn (fun a => r+1-a) ?_ ?_ ?_ (fun i _ _ => by positivity)
    · intro i hi j hj he
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      dsimp only at he
      omega
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      have hi' := (mem_filter.mp hi).2
      have hi'' := (mem_Icc.mp (mem_filter.mp hi).1).1
      rw [mem_Icc];omega
    · intro i hi
      have hi' := (mem_filter.mp hi).2
      have hi'' : (0:ℝ) < ↑(r+1-i) := by exact_mod_cast (show 0 < r+1-i by omega)
      refine one_div_le_one_div_of_le hi'' ?_
      rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
      linarith [neg_le_abs ((i:ℝ)-B)]
  have hrgt : ∑ a ∈ T.filter (fun a => ¬ a ≤ r), f a ≤ 1+Real.log M := by
    refine le_trans ?_ hh
    refine sum_le_sum_of_injOn (fun a => a-r) ?_ ?_ ?_ (fun i _ _ => by positivity)
    · intro i hi j hj he
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      dsimp only at he
      omega
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      have hi' := (mem_filter.mp hi).2
      have hi'' := (mem_Icc.mp (mem_filter.mp hi).1).2
      rw [mem_Icc];omega
    · intro i hi
      have hi' := (mem_filter.mp hi).2
      have hi'' : (0:ℝ) < ↑(i-r) := by exact_mod_cast (show 0 < i-r by omega)
      refine one_div_le_one_div_of_le hi'' ?_
      rw [Nat.cast_sub (by omega)]
      linarith [le_abs_self ((i:ℝ)-B)]
  rw [sum_add_distrib]
  change _ + (∑ a ∈ T, f a) ≤ _
  rw [← sum_filter_add_sum_filter_not T (fun i => i ≤ r) f]
  linarith

end FreqLift
end
end

section
noncomputable section
namespace FreqLift

def rowWeight (A B : ℝ) := 1/A+1/(1+|A-B|)

lemma row_lower {A : ℝ} (hA : 0 < A) (B : ℝ) : 1 ≤ A*rowWeight A B := by
  unfold rowWeight
  rw [mul_add,mul_one_div_cancel hA.ne']
  exact le_add_of_nonneg_right (by positivity)

lemma row_pos {A : ℝ} (hA : 0 < A) (B : ℝ) : 0 < rowWeight A B := by
  unfold rowWeight;positivity

lemma edge_control {M A x R q t : ℝ} (hA : 0 < A) (hx : 0 < x) (hx' : x ≤ 1/4)
    (hr : 3 ≤ R) (hm : R ≤ M*x) (ht : A*t = R*(A-q*x))
    (hd : (q ≤ M ∧ A < q ∧ M*x < A) ∨ ((M < q ∨ q ≤ A) ∧ A ≤ M*x)) :
    R ≤ 2*A*rowWeight A (M*x)*(1+|t|) := by
  have hR : 0 < R := by linarith
  have h₀ := row_lower hA (M*x)
  have h₁ : R*|A-q*x| = A*|t| := by
    have h := congrArg abs ht
    rw [abs_mul,abs_mul,abs_of_pos hA,abs_of_pos hR] at h
    exact h.symm
  by_cases hle : q ≤ A
  · have hqx : q*x ≤ A/2 := (mul_le_mul_of_nonneg_right hle hx.le).trans
      (by nlinarith)
    have hhalf : R ≤ 2*|t| := by
      apply (mul_le_mul_iff_right₀ hA).mp
      linarith only [h₁,mul_le_mul_of_nonneg_left
        (show A/2 ≤ |A-q*x| by linarith [le_abs_self (A-q*x)]) hR.le]
    nlinarith only [hhalf,mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ 1+|t|)]
  have hdist : |A-M*x| ≤ |A-q*x| := by
    rcases hd with ⟨hq,_,ha⟩|⟨hq,ha⟩
    · rw [abs_of_nonneg (by linarith : 0 ≤ A-M*x)]
      linarith [mul_le_mul_of_nonneg_right hq hx.le,le_abs_self (A-q*x)]
    · have hq' : M < q := hq.resolve_right hle
      rw [abs_of_nonpos (by linarith : A-M*x ≤ 0)]
      linarith [mul_le_mul_of_nonneg_right hq'.le hx.le,neg_le_abs (A-q*x)]
  have h₂ : R*|A-M*x| ≤ A*|t| :=
    (mul_le_mul_of_nonneg_left hdist hR.le).trans_eq h₁
  have h₃ : R ≤ A*(1+|t|) := by
    linarith only [hm,h₂,neg_le_abs (A-M*x),
      le_mul_of_one_le_left (abs_nonneg (A-M*x)) (show 1 ≤ R by linarith)]
  have h₄ : R ≤ 2*A*(1/(1+|A-M*x|))*(1+|t|) := by
    rw [mul_one_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  exact h₄.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity : 0 ≤ 1/A))
      (by positivity)) (by positivity))

lemma rpow_growth {q Q L M t : ℝ} (hq : 0 < q)
    (hQ : Q ≤ M^2) (hL : 0 < L) (hL' : L ≤ Q)
    (ht : t = (Q-q)/L) (hm : 1 ≤ M) :
    q^(1/100:ℝ) ≤ M^(2/100:ℝ)*(1+|t|) := by
  have h : q ≤ M^2*(1+|t|) := by
    have ha : t*L = Q-q := (eq_div_iff hL.ne').mp ht
    linarith only [ha,hQ,mul_le_mul_of_nonneg_right (neg_le_abs t) hL.le,
      mul_le_mul_of_nonneg_left (hL'.trans hQ) (abs_nonneg t)]
  have hm' : 0 < M := by linarith
  apply (Real.rpow_le_rpow hq.le h (by norm_num : (0:ℝ) ≤ 1/100)).trans
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul hm'.le]
  push_cast
  rw [show (2:ℝ)*(1/100)=2/100 by norm_num]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le
    (by linarith [abs_nonneg t]) (by norm_num)) (by positivity)

lemma rpow_simple {q M : ℝ} (hq : 0 < q) (hm : 1 ≤ M) (h : q ≤ M) :
    q^(1/100:ℝ) ≤ M^(2/100:ℝ) :=
  (Real.rpow_le_rpow hq.le h (by norm_num : (0:ℝ) ≤ 1/100)).trans
    (Real.rpow_le_rpow_of_exponent_le hm (by norm_num))

end FreqLift
end
end

section
noncomputable section
namespace FreqLift
open FreqBlock Finset

def realTerm (Φ : ℝ → ℝ) (N : ℕ) (x : ℝ) (a q : ℕ) :=
  (((v a q*(N:ℝ)/(q:ℝ)^2:ℝ):ℂ) * hat Φ ((N:ℝ)*((a:ℝ)/q-x)))

def raw (Φ : ℝ → ℝ) (N : ℕ) (x : ℝ) (a n : ℕ) :=
  if n+1 ≤ N^3 ∧ a < n+1 then realTerm Φ N x a (n+1) else (0:ℂ)

lemma raw_sum (Φ : ℝ → ℝ) (N : ℕ) (x : ℝ) (a : ℕ) : Summable (raw Φ N x a) := by
  refine summable_of_ne_finset_zero (s:=range (N^3)) fun n hn => ?_
  simp only [mem_range] at hn
  simp [raw,show ¬n+1 ≤ N^3 by omega]

private lemma raw_eq (Φ : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    (∑ a ∈ Icc 1 (N^3), ∑' n : ℕ, raw Φ N x a n) =
      ∑ p ∈ index 2 (N^3), realTerm Φ N x p.2 p.1 := by
  let M := N^3
  let f := fun q a : ℕ =>
    if a < q ∧ a.Coprime q then realTerm Φ N x a q else (0:ℂ)
  have he (a : ℕ) :
      (∑' n : ℕ, raw Φ N x a n) = ∑ q ∈ Icc 1 M, f q a := by
    have ht : ∑ q ∈ Icc 1 M, f q a = ∑ n ∈ range M, f (n+1) a := by
      change (∑ q ∈ Ico 1 (M+1), f q a) = _
      simpa using (sum_Ico_add' (fun q => f q a) 0 M 1).symm
    rw [ht,tsum_eq_sum (s:=range M)]
    · refine sum_congr rfl fun n hn => ?_
      have hn' : n+1 ≤ N^3 := mem_range.mp hn
      by_cases h : a.Coprime (n+1)
      · simp only [raw,hn',true_and,f]
        split_ifs <;> grind
      · have hh : ¬(n+1).Coprime a := fun h' => h h'.symm
        simp [raw,realTerm,v,f,h,hh]
    · intro n hn
      simp only [mem_range] at hn
      simp [raw,show ¬n+1 ≤ N^3 by unfold M at hn;omega]
  simp_rw [he]
  rw [sum_comm]
  have hi : index 2 M =
      ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun p => p.2 < p.1 ∧ p.2.Coprime p.1) := by
    ext p
    simp only [index,mem_filter,mem_product,mem_Icc,mem_range]
    omega
  rw [hi,sum_filter,sum_product]

lemma coeff_unit (q : ℕ) : FreqBlock.a q ≤ 1 := by
  unfold FreqBlock.a
  split
  · next h =>
    have ht : (1:ℝ) ≤ q.totient := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ ht) |>.trans_eq (by norm_num)
  · norm_num

lemma realTerm_eq (Φ : ℝ → ℝ) (N : ℕ) (x : ℝ) {p : ℕ × ℕ}
    (hp : p ∈ index 2 (N^3)) :
    realTerm Φ N x p.2 p.1 =
      (FreqBlock.a p.1:ℂ)*((N:ℂ)*hat Φ ((N:ℝ)*((p.2:ℝ)/p.1-x))) := by
  obtain ⟨hp',_,_,h⟩ := mem_filter.mp hp
  have hq : 2 ≤ p.1 := (mem_Icc.mp (mem_product.mp hp').1).1
  have hq' : 0 < p.1 := by omega
  have hu : 0 < (p.1:ℝ) := by exact_mod_cast hq'
  have he : v p.2 p.1*(N:ℝ)/(p.1:ℝ)^2 = FreqBlock.a p.1*N := by
    by_cases hs : Squarefree p.1
    · rw [v,FreqBlock.a,ite_eq_left ⟨hq',hs,h.symm⟩,ite_eq_left ⟨hq,hs⟩,div_pow]
      have ht : 0 < p.1.totient := Nat.totient_pos.mpr hq'
      field_simp
    · simp [v,FreqBlock.a,hs]
  rw [realTerm,he,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]

lemma phase_sum (Φ : ℝ → ℝ) (hΦ : valid Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x : ℝ), 1 ≤ N → 0 < x → x ≤ 1/4 →
    ‖F Φ N x - ∑ a ∈ Icc 1 (N^3), ∑' n : ℕ, raw Φ N x a n‖ ≤
      C*(1/Real.sqrt N + ((N:ℝ)^3)^2*N/(1+N*x)^40) := by
  obtain ⟨A,hA,ha⟩ := truncate Φ hΦ
  obtain ⟨B,hB,hb⟩ := period Φ hΦ
  refine ⟨A+B,by positivity,?_⟩
  intro N x hn hx hx'
  rw [raw_eq]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (block Φ N 2 (N^3) x) _).trans
  have hp (p : ℕ × ℕ) (hp : p ∈ index 2 (N^3)) :
      ‖P Φ N p.1 p.2 x - realTerm Φ N x p.2 p.1‖ ≤ B*N/(1+N*x)^40 := by
    rw [P,realTerm_eq Φ N x hp,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (coeff_nn _)]
    apply (mul_le_of_le_one_left (norm_nonneg _) (coeff_unit _)).trans
    have hi := (mem_filter.mp hp).2
    have hq : (0:ℝ)<p.1 := by exact_mod_cast hi.1.trans hi.2.1
    exact hb N x ((p.2:ℝ)/p.1) hn hx hx' (by positivity)
      ((div_le_one hq).mpr (by exact_mod_cast hi.2.1.le))
  have hc : ((index 2 (N^3)).card:ℝ) ≤ ((N:ℝ)^3)^2 := by
    have hcc := card_le_card (filter_subset (fun p : ℕ × ℕ =>
      0 < p.2 ∧ p.2 < p.1 ∧ p.2.Coprime p.1) ((Icc 2 (N^3)) ×ˢ range (N^3)))
    rw [card_product,card_range,Nat.card_Icc] at hcc
    have hs : (index 2 (N^3)).card ≤ (N^3)^2 :=
      hcc.trans (by rw [sq];exact Nat.mul_le_mul_right _ (by omega))
    exact_mod_cast hs
  unfold block
  rw [← sum_sub_distrib]
  apply (add_le_add (ha N hn x) ((norm_sum_le _ _).trans (sum_le_sum hp))).trans
  rw [sum_const,nsmul_eq_mul]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by positivity :
      0 ≤ B*N/(1+N*x)^40))).trans
  rw [mul_add (A+B)]
  refine add_le_add ?_ ?_
  · rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [← mul_div_assoc,← mul_div_assoc]
    have ht : (0:ℝ) ≤ A*((N:ℝ)^3)^2*N := by positivity
    exact div_le_div_of_nonneg_right (by nlinarith only [ht]) (by positivity)

end FreqLift
end
end

section
noncomputable section
namespace FreqLift
open FreqBlock Finset

lemma shift_bound {M R A L w t b C D : ℝ} {f g : ℂ}
    (hC : 0 < C) (hD : 0 < D) (hm : 0 < M) (hr : 0 < R)
    (ha : 0 < A) (hl : 0 < L) (hw : 1 ≤ A*w)
    (hb : |b| ≤ C*M) (he : ‖f-g‖ ≤ D/R/(1+|t|)^2) :
    ‖((b/(A*L):ℝ):ℂ)*f - ((b/(A*L):ℝ):ℂ)*g‖ ≤
    (C*D*M/R*w/L)*(1/(1+|t|)^2) := by
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_pos (by positivity : 0 < A*L)]
  apply (mul_le_mul (div_le_div_of_nonneg_right hb (by positivity)) he
    (norm_nonneg _) (by positivity)).trans
  field_simp
  linarith only [hw]

lemma edge_bound {M R A L w t b C D : ℝ} {g : ℂ}
    (hC : 0 < C) (hD : 0 < D) (hm : 0 < M) (hr : 0 < R)
    (ha : 0 < A) (hl : 0 < L) (hw : R ≤ 2*A*w*(1+|t|))
    (hb : |b| ≤ C*M*(1+|t|)) (he : ‖g‖ ≤ D/(1+|t|)^4) :
    ‖((b/(A*L):ℝ):ℂ)*g‖ ≤
    (2*C*D*M/R*w/L)*(1/(1+|t|)^2) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_pos (by positivity : 0 < A*L)]
  apply (mul_le_mul (div_le_div_of_nonneg_right hb (by positivity)) he
    (norm_nonneg _) (by positivity)).trans
  field_simp
  linarith only [hw]

def modelTerm (Φ : ℝ → ℝ) (a : ℕ) (Q L : ℝ) (n : ℕ) :=
  ((v a (n+1)/((a:ℝ)*L):ℝ):ℂ)*hat Φ ((Q-((n:ℝ)+1))/L)

lemma model_eq {N a n : ℕ} {x R Q L : ℝ} (Φ : ℝ → ℝ)
    (ha : 1 ≤ a) (hx : 0 < x) (hr : R = (N:ℝ)*x) (hq : Q*x = a) (hl : L*R = Q)
    (hl' : 0 < L) :
    let q := (n:ℝ)+1
    let t := (Q-q)/L
    let u := Q/q
    realTerm Φ N x a (n+1) = ((v a (n+1)/((a:ℝ)*L):ℝ):ℂ)*
      (((u^2:ℝ):ℂ)*hat Φ (u*t)) := by
  intro q t u
  have hap : 0 < (a:ℝ) := by exact_mod_cast ha
  have hqp : 0 < q := by unfold q;positivity
  have hN : L*((N:ℝ)*x) = Q := by rw [← hr,hl]
  have h₁ : (N:ℝ)*((a:ℝ)/q-x) = u*t := by
    unfold u t
    rw [← hq,← hN]
    field_simp
  have h₂ : v a (n+1)*(N:ℝ)/q^2 = v a (n+1)/((a:ℝ)*L)*u^2 := by
    unfold u
    field_simp
    rw [← hq,← hN]
    ring
  rw [realTerm,Nat.cast_add,Nat.cast_one,h₁,h₂,Complex.ofReal_mul,mul_assoc]

end FreqLift
end
end

section
noncomputable section
namespace FreqLift
open FreqBlock Finset

lemma model_diff (Φ : ℝ → ℝ) (hΦ : valid Φ)
    (hlin : ∃ C : ℝ, 0 < C ∧ ∀ t R u : ℝ, 3 ≤ R → 0 < u → (u-1)*R = u*t →
      ‖((u^2:ℝ):ℂ)*hat Φ (u*t)-hat Φ t‖ ≤ C/R/(1+|t|)^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N a : ℕ) (x Q L : ℝ), 1 ≤ N → 1 ≤ a → a ≤ N^3 →
     0 < x → x ≤ 1/4 → 3 ≤ N*x → 1 ≤ L → Q*x = a → L*(N*x) = Q →
     let M := (N:ℝ)^3
     ∀ n : ℕ, ‖raw Φ N x a n - (if (a:ℝ) ≤ M*x then modelTerm Φ a Q L n else 0)‖ ≤
     (C*M^(2/100:ℝ)/(N*x)*rowWeight a (M*x)/L)*env Q L n := by
  obtain ⟨C,hC,hc⟩ := arith
  obtain ⟨D,hD,hd⟩ := rapid 4 Φ hΦ
  obtain ⟨J,hJ,hj⟩ := hlin
  refine ⟨C*J+2*C*D,by positivity,?_⟩
  intro N a x Q L hn ha ha' hx hx' hr hl hq hu M n
  let R := (N:ℝ)*x
  let w := rowWeight a (M*x)
  let q := (n:ℝ)+1
  let t := (Q-q)/L
  let u := Q/q
  let E := M^(2/100:ℝ)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hM : 1 ≤ M := one_le_pow₀ hN
  have hM' : 0 < M := by linarith
  have hL : 0 < L := by linarith
  have hR : 0 < R := by unfold R;positivity
  have hQ : 0 < Q := hu ▸ mul_pos hL hR
  have hA : 0 < (a:ℝ) := by exact_mod_cast ha
  have hq' : 0 < q := by unfold q;positivity
  have hu' : 0 < u := div_pos hQ hq'
  have he : 0 < E := by unfold E;positivity
  have hw : 0 < w := row_pos hA _
  have hm : R ≤ M*x := mul_le_mul_of_nonneg_right
    (le_self_pow₀ hN (by decide : (3:ℕ) ≠ 0)) hx.le
  have hQ' : Q ≤ M^2 := by
    have hle : (a:ℝ) ≤ M := by unfold M;exact_mod_cast ha'
    have hxx : 1 ≤ M*x := le_trans (by linarith : 1 ≤ R) hm
    apply (mul_le_mul_iff_left₀ hx).mp
    rw [hq,sq,mul_assoc]
    exact hle.trans (le_mul_of_one_le_right hM'.le hxx)
  have ht : (a:ℝ)*t = R*(a-q*x) := by
    unfold t
    rw [← hq,← hu]
    unfold R
    field_simp
  have hut : (u-1)*R = u*t := by
    unfold u t R
    rw [← hu]
    field_simp
  have hvq : |v a (n+1)| ≤ C*q^(1/100:ℝ) := by
    simpa only [q,Nat.cast_add,Nat.cast_one] using (hc a ha).2.2 (n+1) (by omega)
  have henv : 0 ≤ env Q L n := by unfold env;positivity
  let mid := if n+1 ≤ N^3 ∧ a < n+1 then modelTerm Φ a Q L n else 0
  have hfirst : ‖raw Φ N x a n - mid‖ ≤ (C*J*E/R*w/L)*env Q L n := by
    by_cases h : n+1 ≤ N^3 ∧ a < n+1
    · have hqM : q ≤ M := by unfold q M;exact_mod_cast h.1
      have hv : |v a (n+1)| ≤ C*E :=
        hvq.trans (mul_le_mul_of_nonneg_left (rpow_simple hq' hM hqM) hC.le)
      rw [raw,ite_eq_left h,model_eq Φ ha hx rfl hq hu hL]
      unfold mid
      rw [ite_eq_left h]
      exact shift_bound hC hJ he hR hA hL (row_lower hA _) hv (hj t R u hr hu' hut)
    · simp only [raw,mid,ite_eq_right h,sub_self,norm_zero]
      positivity
  have hsecond :
      ‖mid - (if (a:ℝ) ≤ M*x then modelTerm Φ a Q L n else 0)‖ ≤
      (2*C*D*E/R*w/L)*env Q L n := by
    have hmiss (h : (q ≤ M ∧ (a:ℝ)<q ∧ M*x<a) ∨ ((M<q ∨ q≤a) ∧ (a:ℝ)≤M*x)) :
        ‖modelTerm Φ a Q L n‖ ≤ (2*C*D*E/R*w/L)*env Q L n := by
      have hv : |v a (n+1)| ≤ C*E*(1+|t|) := by
        rw [mul_assoc]
        have hLQ : L ≤ Q := hu ▸ le_mul_of_one_le_right hL.le (by linarith)
        exact hvq.trans (mul_le_mul_of_nonneg_left
          (rpow_growth hq' hQ' hL hLQ rfl hM) hC.le)
      exact edge_bound hC hD he hR hA hL (edge_control hA hx hx' hr hm ht h) hv (hd t)
    unfold mid
    split_ifs with hc' he' he'
    · rw [sub_self,norm_zero]; positivity
    · rw [sub_zero]
      apply hmiss
      refine Or.inl ⟨?_,?_,lt_of_not_ge he'⟩
      · unfold q M;exact_mod_cast hc'.1
      · unfold q;exact_mod_cast hc'.2
    · rw [zero_sub,norm_neg]
      apply hmiss
      refine Or.inr ⟨?_,he'⟩
      unfold q M
      exact_mod_cast (show N^3 < n+1 ∨ n+1 ≤ a by omega)
    · rw [sub_self,norm_zero]; positivity
  apply (norm_sub_le_norm_sub_add_norm_sub _ mid _).trans
  exact (add_le_add hfirst hsecond).trans_eq (by unfold w R E;ring)

end FreqLift
end
end

section
open FreqBlock MeasureTheory
namespace FreqLift

lemma hat_decay_deriv (Φ : ℝ → ℝ) (hΦ : valid Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, DifferentiableAt ℝ (hat Φ) t ∧
      ‖deriv (hat Φ) t‖ ≤ C/(1+|t|)^4 := by
  let f := fun x : ℝ => (Φ x:ℂ)
  let g := fun x : ℝ => x * Φ x
  have hg : valid g := by
    refine ⟨fun n => contDiff_id.mul (hΦ.1 n), fun x hx => ?_⟩
    unfold g
    rw [hΦ.2 x hx, mul_zero]
  have hfc : Continuous f := Complex.continuous_ofReal.comp (hΦ.1 0).continuous
  have hs : Integrable f := hfc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(1:ℝ)) (b:=2))
      (by
        intro x hx
        by_contra h
        exact hx (by unfold f; rw [hΦ.2 x (fun q => h (Set.Ioo_subset_Icc_self q)),Complex.ofReal_zero])))
  have hs' : Integrable (fun x : ℝ => x • f x) :=
    (continuous_id.smul hfc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(1:ℝ)) (b:=2))
      (by
        intro x hx
        by_contra h
        apply hx
        change x • (Φ x:ℂ) = 0
        rw [hΦ.2 x (fun q => h (Set.Ioo_subset_Icc_self q)),Complex.ofReal_zero,smul_zero]))
  have he : hat Φ = FourierTransform.fourier f := by
    funext t
    rw [Real.fourier_eq', hat_eq]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [show inner ℝ x t = t*x from rfl,smul_eq_mul,mul_comm _ (f x)]
    unfold f
    congr 2
    push_cast
    ring
  let c : ℂ := -2 * Real.pi * Complex.I
  obtain ⟨D,hD,hgD⟩ := rapid 4 _ hg
  refine ⟨(1+‖c‖)*D,by positivity,?_⟩
  intro t
  have hd := Real.hasDerivAt_fourier hs hs' t
  have hform : FourierTransform.fourier (fun x : ℝ => (-2*(Real.pi:ℂ)*Complex.I*(x:ℂ)) • f x) t =
      c * hat g t := by
    rw [Real.fourier_eq',hat_eq]
    unfold TriangleP.Φhat
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [show inner ℝ x t = t*x from rfl,smul_eq_mul,smul_eq_mul]
    unfold f g c
    push_cast
    ring_nf
  rw [← he,hform] at hd
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,norm_mul,mul_div_assoc]
  exact mul_le_mul (by linarith) (hgD t) (norm_nonneg _) (by positivity)
end FreqLift

namespace FreqLift

lemma bounds_of_linear {f : ℝ → ℂ} {C D : ℝ} (hc : 0 < C) (hd : 0 < D)
    (hf : ∀ t : ℝ, ‖f t‖ ≤ C/(1+|t|)^3)
    (hdf : ∀ t : ℝ, DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ D/(1+|t|)^4)
    (t R u : ℝ) (hR : 3 ≤ R) (hu : 0 < u) (he : (u-1)*R = u*t) :
    ‖((u^2:ℝ):ℂ)*f (u*t)-f t‖ ≤ (64*C+64*D)/R/(1+|t|)^2 := by
  let x := 1+|t|
  let y := 1+|u*t|
  have hr : 0 < R := by linarith
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hab : |u-1| *R = |u*t| := by
    rw [← he, abs_mul,abs_of_pos hr]
  have hut : |u*t| = u*|t| := by rw [abs_mul,abs_of_pos hu]
  have hty : u*x ≤ 2*y := by
    have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ R by linarith) (abs_nonneg (u-1))
    unfold x y
    linarith [le_abs_self (u-1), abs_nonneg (u*t)]
  change _ ≤ (64*C+64*D)/R/x^2
  by_cases hsmall : 1/2 ≤ u ∧ u ≤ 2
  · have hu1 := hsmall.1
    have hu2 := hsmall.2
    have hseg : ∀ v ∈ Set.uIcc t (u*t), x ≤ 2 * (1+|v|) := by
      intro v hv
      unfold x
      rcases Set.mem_uIcc.mp hv with h|h <;> rcases le_total t 0 with ht|ht
      · rw [abs_of_nonpos ht]
        linarith [mul_le_mul_of_nonpos_right hu1 ht, h.2,neg_le_abs v]
      · rw [abs_of_nonneg ht]
        linarith [h.1,le_abs_self v]
      · rw [abs_of_nonpos ht]
        linarith [h.2,neg_le_abs v]
      · rw [abs_of_nonneg ht]
        linarith [mul_le_mul_of_nonneg_right hu1 ht,h.1,le_abs_self v]
    have hxy : x ≤ 2*y := hseg _ Set.right_mem_uIcc
    have hbd : ∀ v ∈ Set.uIcc t (u*t), ‖deriv f v‖ ≤ 16*D/x^4 := by
      intro v hv
      refine (hdf v).2.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le (hseg v hv) 4) hd.le).trans_eq
        (by ring)
    have hdiff := (convex_uIcc t (u*t)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (hdf v).1.hasDerivAt.hasDerivWithinAt) hbd Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs] at hdiff
    have hdist : |u-1| ≤ 2*x/R := by
      rw [le_div_iff₀ hr]
      unfold x
      linarith [mul_le_mul_of_nonneg_right hu2 (abs_nonneg t)]
    have hdis2 : |u*t-t| ≤ 2*x/R*x := by
      rw [show u*t-t=(u-1)*t by ring, abs_mul]
      exact mul_le_mul hdist (by unfold x;linarith) (abs_nonneg _) (by positivity)
    have hfirst : ‖((u^2:ℝ):ℂ)*f (u*t)-f (u*t)‖ ≤ 48*C/R/x^2 := by
      rw [← sub_one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        norm_mul,Complex.norm_real,Real.norm_eq_abs, show u^2-1=(u-1)*(u+1) by ring,
        abs_mul,abs_of_pos (show 0 < u+1 by linarith)]
      have hnorm : ‖f (u*t)‖ ≤ 8*C/x^3 := by
        refine (hf (u*t)).trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy 3) hc.le).trans_eq
          (by unfold y; ring)
      have hu3 : u+1 ≤ 3 := by linarith
      exact (mul_le_mul (mul_le_mul hdist hu3 (by positivity) (by positivity)) hnorm
        (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring_nf)
    have hsecond : ‖f (u*t)-f t‖ ≤ 32*D/R/x^2 := by
      exact hdiff.trans ((mul_le_mul_of_nonneg_left hdis2 (by positivity)).trans_eq
        (by field_simp; ring_nf))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f (u*t)) _).trans
      ((add_le_add hfirst hsecond).trans ?_)
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hr.le) (sq_nonneg _)
  · have huu : 1/2 ≤ |u-1| := by
      rcases lt_or_ge u (1/2) with h|h
      · linarith [neg_le_abs (u-1)]
      · have : 2 < u := lt_of_not_ge fun h' => hsmall ⟨h,h'⟩
        linarith [le_abs_self (u-1)]
    have huy : R ≤ 2*y := by
      unfold y
      linarith [mul_le_mul_of_nonneg_right huu hr.le]
    have hux : R ≤ 2*x := by
      unfold x
      rcases lt_or_ge u (1/2) with h|h
      · linarith [mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) (abs_nonneg t),
          mul_le_mul_of_nonneg_right huu hr.le]
      · have : 2 < u := lt_of_not_ge fun h' => hsmall ⟨h,h'⟩
        apply le_of_mul_le_mul_left _ hu
        rw [abs_of_pos (show 0 < u-1 by linarith)] at hab
        linarith [mul_le_mul_of_nonneg_right this.le hr.le]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg u)]
    have h1 : u^2*‖f (u*t)‖ ≤ 8*C/R/x^2 := by
      refine (mul_le_mul_of_nonneg_left (hf _) (sq_nonneg u)).trans ?_
      change u^2*(C/y^3) ≤ _
      rw [← mul_div_assoc,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
      have huq := pow_le_pow_left₀ (by positivity) hty 2
      have hq := mul_le_mul huq huy hr.le (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left hq hc.le]
    have h2 : ‖f t‖ ≤ 2*C/R/x^2 := by
      refine (hf _).trans ?_
      change C/x^3 ≤ _
      rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hux (by positivity : 0 ≤ C*x^2)]
    refine (add_le_add h1 h2).trans ?_
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hr.le) (sq_nonneg _)
end FreqLift

namespace FreqLift

theorem linear (Φ : ℝ → ℝ) (hΦ : valid Φ) : ∃ C : ℝ, 0 < C ∧ ∀ t R u : ℝ, 3 ≤ R →
    0 < u → (u-1)*R = u*t →
    ‖((u^2:ℝ):ℂ)*hat Φ (u*t)-hat Φ t‖ ≤ C/R/(1+|t|)^2 := by
  obtain ⟨C,hc,hf⟩ := rapid 3 _ hΦ
  obtain ⟨D,hd,hdf⟩ := hat_decay_deriv _ hΦ
  exact ⟨64*C+64*D,by positivity,bounds_of_linear hc hd hf hdf⟩

end FreqLift
end

section
namespace FreqLift
noncomputable section
open FreqBlock MeasureTheory

lemma cancel_lattice (Φ : ℝ → ℝ) (hΦ : valid Φ) (Q L : ℝ) (hL : 3 ≤ L) :
    let a := fun q : ℤ => hat Φ ((Q+(q:ℝ))/L)
    Summable (fun q => ‖a q‖) ∧ ∑' q : ℤ, a q = 0 := by
  let f := fun x => (Φ x:ℂ)
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) f :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr hΦ.1)
  have hz (x : ℝ) (hx : x ≤ 0 ∨ 2 < x) : f x = 0 := by
    unfold f
    rw [hΦ.2 x (by rcases hx with h|h <;> intro hm <;> linarith [hm.1,hm.2]),
      Complex.ofReal_zero]
  have hp : 0 < L⁻¹ := inv_pos.mpr (by linarith)
  obtain ⟨hs,he⟩ := TriangleP.single f 2 L⁻¹ (-Q) (by norm_num) hp hc hz
  have he' (n : ℕ) : f ((n:ℝ) / L⁻¹) = 0 := by
    apply hz
    rw [div_inv_eq_mul]
    rcases n with _|n
    · left; simp
    · right
      have hn : (1:ℝ) ≤ ↑(n+1) := by norm_num
      exact lt_of_lt_of_le (by linarith : 2 < L) (le_mul_of_one_le_left (by linarith) hn)
  simp_rw [he',zero_mul,tsum_zero] at he
  have hn : (↑L⁻¹:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have eq (q : ℤ) : hat Φ ((Q+(q:ℝ))/L) = TriangleP.Φhat f (L⁻¹*((q:ℝ)- -Q)) := by
    rw [hat_eq,show (Q+(q:ℝ))/L = L⁻¹*((q:ℝ)- -Q) by ring]
  dsimp only
  simp_rw [eq]
  exact ⟨hs,(mul_eq_zero.mp he.symm).resolve_left hn⟩

lemma cancel_split (a : ℤ → ℂ) (hs : Summable (fun q => ‖a q‖))
    (he : ∑' q, a q = 0) :
    Summable (fun n : ℕ => ‖a (-((n+1:ℕ):ℤ))‖) ∧ Summable (fun n : ℕ => ‖a (n:ℤ)‖) ∧
    (∑' n : ℕ, a (-((n+1:ℕ):ℤ))) = -∑' n : ℕ, a (n:ℤ) := by
  have hp : Summable (fun n : ℕ => ‖a (n:ℤ)‖) := hs.comp_injective Int.ofNat_injective
  have hm : Summable (fun n : ℕ => ‖a (-(n:ℤ))‖) :=
    hs.comp_injective (i:=fun n : ℕ => -(n:ℤ)) (by intro i j h; simpa using h)
  refine ⟨(summable_nat_add_iff 1).mpr hm,hp,?_⟩
  rw [Summable.tsum_of_nat_of_neg hp.of_norm hm.of_norm, hm.of_norm.tsum_eq_zero_add] at he
  simp only [Nat.cast_zero,neg_zero] at he
  linear_combination (norm := module) he


lemma cancel_decay {L C Q : ℝ} (hL : 3 ≤ L) (hQ : 0 < Q) (hC : 0 < C)
    (a : ℕ → ℝ) (hs : Summable a)
    (ha : ∀ n : ℕ, a n ≤ C/(1+|(Q+(n:ℝ))/L|)^18) :
    (∑' n : ℕ, a n) ≤ 2*C*L/(1+Q/L)^16 := by
  have h : 0 < L := by linarith
  let d := 2*C*L/(1+Q/L)^16
  let f := fun n : ℕ => d * (L/(L+n))
  have hd : 0 < d := by unfold d; positivity
  have step (n : ℕ) : a n ≤ f n - f (n+1) := by
    apply (ha n).trans
    rw [abs_of_pos (by positivity : 0 < (Q+(n:ℝ))/L)]
    calc
      _ ≤ C / ((1+Q/L)^16 * (1+n/L)^2) := by
        apply div_le_div_of_nonneg_left hC.le (by positivity)
        rw [show (18:ℕ) = 16+2 by norm_num,pow_add]
        have eq : (Q+(n:ℝ))/L = Q/L+n/L := add_div _ _ _
        rw [eq]
        gcongr <;> first | exact le_add_of_nonneg_right (by positivity) | exact le_add_of_nonneg_left (by positivity)
      _ = d * (L / (2*(L+n)^2)) := by unfold d; field_simp
      _ ≤ f n - f (n+1) := by
        unfold f
        rw [←mul_sub]
        apply mul_le_mul_of_nonneg_left _ hd.le
        push_cast
        field_simp
        linarith [show (0:ℝ) ≤ n by positivity]
  apply hs.tsum_le_of_sum_range_le
  intro n
  apply (Finset.sum_le_sum fun i _ => step i).trans
  rw [Finset.sum_range_sub']
  have hf : f 0 = d := by simp [f,h.ne']
  rw [hf]
  exact sub_le_self _ (by unfold f; positivity)


theorem cancel (Φ : ℝ → ℝ) (hΦ : valid Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q L : ℝ, 0 < Q → 3 ≤ L →
    Summable (fun q : ℕ => ‖hat Φ ((Q-((q:ℝ)+1))/L)‖) ∧
    ‖∑' q : ℕ, hat Φ ((Q-((q:ℝ)+1))/L)‖ ≤ C * L / (1+Q/L)^16 := by
  obtain ⟨C,hC,hb⟩ := rapid 18 Φ hΦ
  refine ⟨2*C,by positivity,?_⟩
  intro Q L hQ hL
  let a := fun q : ℤ => hat Φ ((Q+(q:ℝ))/L)
  obtain ⟨hs,he⟩ := cancel_lattice Φ hΦ Q L hL
  obtain ⟨hm,hp,eq⟩ := cancel_split a hs he
  have em (q : ℕ) : a (-((q+1:ℕ):ℤ)) = hat Φ ((Q-((q:ℝ)+1))/L) := by
    simp [a,sub_eq_add_neg]
  simp_rw [em] at hm eq
  refine ⟨hm,?_⟩
  rw [eq,norm_neg]
  apply (norm_tsum_le_tsum_norm hp).trans
  apply cancel_decay hL hQ hC _ hp
  intro n
  simpa only [a,Int.cast_natCast] using hb ((Q+(n:ℝ))/L)

end
end FreqLift
end

section
noncomputable section
namespace FreqLift
open FreqBlock Finset

private lemma diff_sum {f g : ℕ → ℂ} (hf : Summable f)
    {C Q L : ℝ} (hc : 0 ≤ C) (hl : 1 ≤ L)
    (h : ∀ n, ‖f n-g n‖ ≤ C/L*env Q L n) :
    ‖(∑' n, f n) - (∑' n, g n)‖ ≤ 4*C := by
  have hL : 0 < L := by linarith
  obtain ⟨he,hh⟩ := env_sum Q L hl
  have hb := he.mul_left (C/L)
  have hd : Summable (fun n => ‖f n-g n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) h hb
  have hg : Summable g := by
    have hk := hf.sub hd.of_norm
    simpa only [sub_sub_cancel] using hk
  rw [← hf.tsum_sub hg]
  apply (norm_tsum_le_tsum_norm hd).trans
  apply (hd.tsum_le_tsum h hb).trans
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C/L)).trans_eq (by field_simp)

lemma center_cost {A M R C : ℝ} (ha : 0 < A) (ha' : A ≤ M) (hm : 1 ≤ M)
    (hr : 3 ≤ R) (hc : 0 < C) (B : ℝ) :
    C*A^(1/100:ℝ)/A/(1+R)^16 ≤ C*M^(2/100:ℝ)/R*rowWeight A B := by
  have hR : 0 < R := by linarith
  have hM : 0 < M := by linarith
  have h₁ := rpow_simple ha hm ha'
  have h₂ : R ≤ (1+R)^16 := le_trans (by linarith : R ≤ 1+R)
    (le_self_pow₀ (by linarith) (by decide))
  calc
    _ ≤ C*M^(2/100:ℝ)/A/(1+R)^16 :=
       div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h₁ hc.le) ha.le) (by positivity)
    _ ≤ C*M^(2/100:ℝ)/A/R := div_le_div_of_nonneg_left (by positivity) hR h₂
    _ = C*M^(2/100:ℝ)/R*(1/A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma model_sum (Φ : ℝ → ℝ) (hΦ : valid Φ)
    (hcenter : ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (h Y y : ℝ), 1 ≤ a → 0 < h → 0 < Y →
      y ∈ Set.Icc (1:ℝ) (3/2) → let Q := (a:ℝ)*Y/y; let L := H a h y; 3 ≤ L →
      ‖(∑' n : ℕ, modelTerm Φ a Q L n) - U Φ a h Y y‖ ≤ C*(a:ℝ)^(1/100:ℝ)/(a:ℝ)/(1+Q/L)^16) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (h Y y x : ℝ), 1 ≤ N → 0 < h → 0 < Y →
      y ∈ Set.Icc (1:ℝ) (3/2) → 3 ≤ h/y^2 → x = y/Y → Y^2 = h*N →
      0 < x → x ≤ 1/4 → 3 ≤ N*x →
      let M := (N:ℝ)^3
      ‖(∑ a ∈ Icc 1 (N^3), ∑' n : ℕ, raw Φ N x a n)
          - ∑ a ∈ Icc 1 ⌊M*x⌋₊, U Φ a h Y y‖ ≤ C*M^(2/100:ℝ)*(1+Real.log M)/(N*x) := by
  obtain ⟨C,hC,hc⟩ := model_diff Φ hΦ (linear Φ hΦ)
  obtain ⟨D,hD,hd⟩ := hcenter
  refine ⟨3*(4*C+D),by positivity,?_⟩
  intro N h Y y x hn hh hy hy' hl hxy hyh hx hx' hr M
  have hY : 0 < y := lt_of_lt_of_le zero_lt_one hy'.1
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hm : 1 ≤ M := one_le_pow₀ hn'
  have hM : 0 < M := by linarith
  let E := M^(2/100:ℝ)
  let R := (N:ℝ)*x
  let B := M*x
  have he : 0 < E := by unfold E;positivity
  have hR : 0 < R := by unfold R;positivity
  have hB : 0 ≤ B := by unfold B;positivity
  have hB' : B ≤ ((N^3:ℕ):ℝ) := by
    rw [Nat.cast_pow]
    exact mul_le_of_le_one_right hM.le (by linarith)
  have hi : Icc 1 ⌊M*x⌋₊ = (Icc 1 (N^3)).filter (fun a : ℕ => (a:ℝ) ≤ B) := by
    ext a
    simp only [mem_Icc,mem_filter,Nat.le_floor_iff (show 0 ≤ M*x from hB)]
    exact ⟨fun h => ⟨⟨h.1,by exact_mod_cast (h.2.trans hB')⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have hj (a : ℕ) (hmem : a ∈ Icc 1 (N^3)) :
      ‖(∑' n, raw Φ N x a n) - (if (a:ℝ) ≤ B then U Φ a h Y y else 0)‖ ≤
        (4*C+D)*E/R*rowWeight a B := by
    obtain ⟨ha,ha'⟩ := mem_Icc.mp hmem
    have haR : (0:ℝ) < a := by exact_mod_cast ha
    have haM : (a:ℝ) ≤ M := by unfold M;exact_mod_cast ha'
    let Q := (a:ℝ)*Y/y
    let L := H a h y
    have hl' : 3 ≤ L := by
      unfold L H
      rw [mul_div_assoc]
      exact hl.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast ha))
    have hq : Q*x = a := by rw [hxy];unfold Q;field_simp
    have hlu : L*R = Q := by
      unfold L R H Q
      rw [hxy]
      field_simp
      nlinarith only [hyh]
    let g := fun n => if (a:ℝ) ≤ B then modelTerm Φ a Q L n else 0
    have hw := row_pos haR B
    have h₁ : ‖(∑' n, raw Φ N x a n) - ∑' n, g n‖ ≤ 4*(C*E/R*rowWeight a B) :=
      diff_sum (raw_sum _ _ _ _) (by positivity) (by linarith : 1 ≤ L)
        (hc N a x Q L hn ha ha' hx hx' hr (by linarith) hq hlu)
    have h₂ : ‖(∑' n, g n) - (if (a:ℝ) ≤ B then U Φ a h Y y else 0)‖ ≤ D*E/R*rowWeight a B := by
      by_cases haB : (a:ℝ) ≤ B
      · simp only [g,ite_eq_left haB]
        have hqo : Q/L = R := (div_eq_iff (by linarith : L ≠ 0)).mpr (by rw [mul_comm,hlu])
        have hb := hd a h Y y ha hh hy hy' hl'
        change ‖(∑' n, modelTerm Φ a Q L n) - U Φ a h Y y‖ ≤ D*(a:ℝ)^(1/100:ℝ)/(a:ℝ)/(1+Q/L)^16 at hb
        rw [hqo] at hb
        exact hb.trans (center_cost haR haM hm hr hD B)
      · simp only [g,ite_eq_right haB,tsum_zero,sub_zero,norm_zero]
        positivity
    apply (norm_sub_le_norm_sub_add_norm_sub _ (∑' n, g n) _).trans
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  rw [hi,sum_filter,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hj).trans
  rw [← mul_sum]
  have h₃ : (∑ a ∈ Icc 1 (N^3), rowWeight a B) ≤ 3*(1+Real.log M) := by
    simpa only [Nat.cast_pow,rowWeight,M] using harmonic_shift (N^3) B hB hB'
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (4*C+D)*E/R)).trans_eq
    (by unfold E R;ring)

end FreqLift
end
end

section
namespace FreqLift
open FreqBlock

theorem center (Φ : ℝ → ℝ) (hΦ : valid Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (h Y y : ℝ), 1 ≤ a → 0 < h → 0 < Y →
    y ∈ Set.Icc (1:ℝ) (3/2) → let Q := (a:ℝ)*Y/y; let L := H a h y;
    3 ≤ L → ‖(∑' n : ℕ, modelTerm Φ a Q L n) - U Φ a h Y y‖ ≤
    C*(a:ℝ)^(1/100:ℝ)/(a:ℝ)/(1+Q/L)^16 := by
  obtain ⟨C,hC,hc⟩ := arith
  obtain ⟨D,hD,hd⟩ := cancel Φ hΦ
  refine ⟨C*D,by positivity,?_⟩
  intro a h Y y ha hh hY hy Q L hL
  have ha0 : 0 < (a:ℝ) := by exact_mod_cast ha
  have hy0 : 0 < y := by linarith [hy.1]
  have hQ : 0 < Q := by unfold Q;positivity
  have hL' : 0 < L := by linarith
  let g := fun n : ℕ => hat Φ ((Q-((n:ℝ)+1))/L)
  let u := fun n : ℕ => if n = 0 then (0:ℂ) else ((v a n-m a:ℝ):ℂ)*k Φ a h Y y n
  let b : ℂ := ((a:ℝ)*L:ℝ)
  have hu : Summable (fun n : ℕ => u (n+1)) := by
    simpa only [u,Nat.succ_ne_zero,ite_false] using
      ((measurable Φ hΦ).1 a ha h Y y hh hY hy).of_norm
  have hu' : Summable u := (summable_nat_add_iff 1).mp hu
  obtain ⟨hg,hg'⟩ := hd Q L hQ hL
  have he (n : ℕ) : modelTerm Φ a Q L n =
      u (n+1)/b + (m a:ℂ)*g n/b := by
    simp only [u,b,g,modelTerm,k,Nat.succ_ne_zero,ite_false,Nat.cast_add,Nat.cast_one,
      Complex.ofReal_sub,Complex.ofReal_div]
    change _ = (((v a (n+1):ℂ)-(m a:ℂ))*g n)/b + (m a:ℂ)*g n/b
    unfold g b
    ring
  have heU : U Φ a h Y y = (∑' n, u (n+1))/b := by
    change (∑' n, u n)/b = _
    rw [hu'.tsum_eq_zero_add,show u 0 = 0 by simp [u],zero_add]
  simp_rw [he,heU]
  rw [Summable.tsum_add (hu.div_const b) ((hg.of_norm.mul_left (m a:ℂ)).div_const b),
    tsum_div_const,tsum_div_const,tsum_mul_left,add_sub_cancel_left,norm_div,norm_mul,
    Complex.norm_real,Real.norm_eq_abs]
  have hb : ‖b‖ = (a:ℝ)*L := by
    rw [show b = (((a:ℝ)*L:ℝ):ℂ) by rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [hb]
  refine (div_le_div_of_nonneg_right (mul_le_mul (hc a ha).2.1 hg' (norm_nonneg _)
    (by positivity)) (by positivity)).trans ?_
  field_simp
  exact le_rfl

end FreqLift
end

section
namespace FreqLift
noncomputable section
open FreqBlock MeasureTheory

lemma measurableCut (n : ℝ → ℕ) (hn : Measurable n) (f : ℕ → ℝ → ℂ)
    (hm : ∀ a : ℕ, 1 ≤ a → Measurable (Set.indicator (Set.Icc (1:ℝ) (3/2)) (f a))) :
    Measurable (Set.indicator (Set.Icc (1:ℝ) (3/2))
      (fun y : ℝ => ∑ a ∈ Finset.Icc 1 (n y), f a y)) := by
  let B := Set.Icc (1:ℝ) (3/2)
  let g : ℕ × ℝ → ℂ := fun p => ∑ a ∈ Finset.Icc 1 p.1, B.indicator (f a) p.2
  have h : Measurable g := by
    apply measurable_from_prod_countable_right
    intro i
    exact Finset.measurable_sum (f:=fun a => B.indicator (f a)) (Finset.Icc 1 i)
      (fun a ha => hm a (Finset.mem_Icc.mp ha).1)
  have eq : B.indicator (fun y : ℝ => ∑ a ∈ Finset.Icc 1 (n y), f a y) =
      (fun y : ℝ => g (n y,y)) := by
    funext y
    by_cases hy : y ∈ B
    · simp [g,Set.indicator_of_mem hy]
    · simp [g,Set.indicator_of_notMem hy]
  rw [eq]
  exact h.comp (hn.prodMk measurable_id)

lemma totalBound (W : ℝ → ℝ) (R V : ℝ → ℂ) (c : ℝ)
    (hc : Continuous W)
    (hw : ∀ t : ℝ, (t ∉ Set.Ioo (1:ℝ) (3/2) → W t = 0) ∧ 0 ≤ W t ∧ W t ≤ 1)
    (hr : Continuous R)
    (hv : Measurable (Set.indicator (Set.Icc (1:ℝ) (3/2)) V))
    (hb : ∀ y ∈ Set.Icc (1:ℝ) (3/2), ‖R y-V y‖ ≤ c) :
    let D : ℝ → ℝ := fun y => W y*‖R y-V y‖^2
    Integrable D ∧ (∫ y : ℝ, D y) ≤ c^2 := by
  let B := Set.Icc (1:ℝ) (3/2)
  intro D
  have hz (y : ℝ) (hy : y ∉ B) : W y = 0 :=
    (hw y).1 (fun h => hy (Set.Ioo_subset_Icc_self h))
  have hm : Measurable D := by
    have eq : D = (fun y => W y*‖R y-B.indicator V y‖^2) := by
      funext y
      by_cases hy : y ∈ B
      · simp [D,Set.indicator_of_mem hy]
      · simp [D,hz y hy]
    rw [eq]
    exact hc.measurable.mul ((hr.measurable.sub hv).norm.pow_const _)
  have hI : Integrable (B.indicator (fun _ => c^2)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
  have hle (y : ℝ) : D y ≤ B.indicator (fun _ => c^2) y := by
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      exact (mul_le_of_le_one_left (sq_nonneg _) (hw y).2.2).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hb y hy) _)
    · simp [D,hz y hy,Set.indicator_of_notMem hy]
  have hd : Integrable D := by
    apply hI.mono' hm.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ D y from mul_nonneg (hw y).2.1 (sq_nonneg _))]
    exact hle y
  refine ⟨hd, (integral_mono hd hI hle).trans ?_⟩
  unfold B
  rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,Real.volume_real_Icc]
  exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num)


theorem total (Φ W : ℝ → ℝ) (hs : ∀ n : ℕ, ContDiff ℝ n W)
    (hw : ∀ t : ℝ, (t ∉ Set.Ioo (1:ℝ) (3/2) → W t = 0) ∧ 0 ≤ W t ∧ W t ≤ 1)
    (hm : ∀ a : ℕ, 1 ≤ a → ∀ h Y : ℝ, 0 < h → 0 < Y →
      Measurable (fun y : ℝ => Set.indicator (Set.Icc (1:ℝ) (3/2)) (U Φ a h Y) y))
    (hP : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N : ℕ) (z y : ℝ), N₀ ≤ N →
      (N:ℝ)^(-1/8:ℝ) ≤ z → z ≤ (N:ℝ)^(-1/16:ℝ) → y ∈ Set.Icc (1:ℝ) (3/2) →
      let Y := Real.sqrt N/z
      let h := 1/z^2
      ‖F Φ N (y/Y) - ∑ a ∈ Finset.Icc 1 ⌊y*(N:ℝ)^3/Y⌋₊, U Φ a h Y y‖ ≤ C*(N:ℝ)^(-1/4:ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N : ℕ) (z : ℝ), N₀ ≤ N →
    (N:ℝ)^(-1/8:ℝ) ≤ z → z ≤ (N:ℝ)^(-1/16:ℝ) →
    let h := 1/z^2
    let Y := Real.sqrt N/z
    let R : ℝ → ℂ := fun y => F Φ N (y/Y)
    let V : ℝ → ℂ := fun y => ∑ a ∈ Finset.Icc 1 ⌊y*(N:ℝ)^3/Y⌋₊, U Φ a h Y y
    let D : ℝ → ℝ := fun y => W y*‖R y-V y‖^2
    MeasureTheory.Integrable D ∧ h^(3/2:ℝ)*(∫ y : ℝ, D y) ≤ ε := by

  obtain ⟨C,hC,N₁,hN₁,hb⟩ := hP
  obtain ⟨_,_,N₂,_,hh⟩ := scale
  intro ε hε
  have hl : Filter.Tendsto (fun n : ℕ => C^2 * (n:ℝ)^(-(1/8):ℝ)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (C^2)
  obtain ⟨N₃,ht⟩ := Filter.eventually_atTop.1 (hl.eventually (gt_mem_nhds hε))
  refine ⟨N₁+N₂+N₃,by omega,?_⟩
  intro N z hN ha hu h Y R V D
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hz : 0 < z := lt_of_lt_of_le (by positivity) ha
  have hY : 0 < Y := by unfold Y; positivity
  have hp : 0 < h := by unfold h; positivity
  have hr : Continuous R := by unfold R F e;fun_prop
  have hv : Measurable (Set.indicator (Set.Icc (1:ℝ) (3/2)) V) := by
    exact measurableCut (fun y => ⌊y*(N:ℝ)^3/Y⌋₊)
      (Measurable.nat_floor (by fun_prop)) (fun a => U Φ a h Y)
      (fun a ha => hm a ha h Y hp hY)
  have hhd : h^(3/2:ℝ) ≤ (N:ℝ)^(3/8:ℝ) :=
    (hh N z 1 (by omega) ha hu (by norm_num)).2.2.2.2.2.1
  obtain ⟨hi,hs'⟩ := totalBound W R V (C*(N:ℝ)^(-1/4:ℝ)) (hs 0).continuous hw hr hv
    (fun y hy => hb N z y (by omega) ha hu hy)
  refine ⟨hi,?_⟩
  calc
    _ ≤ h^(3/2:ℝ) * (C*(N:ℝ)^(-1/4:ℝ))^2 := mul_le_mul_of_nonneg_left hs' (by positivity)
    _ ≤ (N:ℝ)^(3/8:ℝ) * (C*(N:ℝ)^(-1/4:ℝ))^2 :=
      mul_le_mul_of_nonneg_right hhd (sq_nonneg _)
    _ = C^2*(N:ℝ)^(-(1/8):ℝ) := by
      rw [mul_pow,←Real.rpow_mul_natCast hn.le,mul_left_comm,←Real.rpow_add hn]
      norm_num
    _ ≤ ε := (show C^2 * (N:ℝ)^(-(1/8):ℝ) < ε from ht N (by omega)).le

end
end FreqLift
end

namespace FreqLift
open FreqBlock Finset

lemma pointwise (Φ : ℝ → ℝ) (hΦ : valid Φ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N : ℕ) (z y : ℝ), N₀ ≤ N →
    (N:ℝ)^(-1/8:ℝ) ≤ z → z ≤ (N:ℝ)^(-1/16:ℝ) → y ∈ Set.Icc (1:ℝ) (3/2) →
    let Y := Real.sqrt N/z
    let h := 1/z^2
    ‖F Φ N (y/Y) - ∑ a ∈ Finset.Icc 1 ⌊y*(N:ℝ)^3/Y⌋₊, U Φ a h Y y‖ ≤ C*(N:ℝ)^(-1/4:ℝ) := by
  obtain ⟨A,hA,ha⟩ := phase_sum Φ hΦ
  obtain ⟨B,hB,hb⟩ := model_sum Φ hΦ (center Φ hΦ)
  obtain ⟨C,hC,N₀,hN₀,hc⟩ := scale
  refine ⟨(A+B)*C,by positivity,N₀,hN₀,?_⟩
  intro N z y hn hz hz' hy Y h
  let x := y/Y
  let M := (N:ℝ)^3
  let R := (N:ℝ)*x
  have hn' : 1 ≤ N := by omega
  have hm : 1 ≤ M := one_le_pow₀ (by exact_mod_cast hn')
  obtain ⟨hz0,hx,hx',hr,hl,_,he⟩ := hc N z y hn hz hz' hy
  have ht : Y^2 = h*N := by
    unfold Y h
    rw [div_pow,Real.sq_sqrt (by positivity)]
    ring
  have hY : 0 < Y := by unfold Y;positivity
  have hh : 0 < h := by unfold h;positivity
  have h₁ := ha N x hn' hx hx'
  have h₂ := hb N h Y y x hn' hh hY hy hl rfl ht hx hx' hr
  rw [show y*(N:ℝ)^3/Y=M*x by unfold M x;ring]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ a ∈ Icc 1 (N^3), ∑' n, raw Φ N x a n) _).trans
  apply (add_le_add h₁ h₂).trans
  let s := 1/Real.sqrt N + M^2*N/(1+R)^40
  let t := M^(2/100:ℝ)*(1+Real.log M)/R
  have hR : 0 < R := by unfold R x;positivity
  have hs : 0 ≤ s := by unfold s;positivity
  have ht' : 0 ≤ t := by
    unfold t
    have := Real.log_nonneg hm
    positivity
  change A*s+B*M^(2/100:ℝ)*(1+Real.log M)/R ≤ _
  rw [show B*M^(2/100:ℝ)*(1+Real.log M)/R = B*t by unfold t;ring,mul_assoc (A+B)]
  change s+t ≤ C*(N:ℝ)^(-1/4:ℝ) at he
  linarith only [mul_le_mul_of_nonneg_left he (add_nonneg hA.le hB.le),
    mul_nonneg hA.le ht',mul_nonneg hB.le hs]

end FreqLift

open FreqLift in
theorem Conjectures.TriangleLogSaving.SF1V2 :
∀ Φ W : ℝ → ℝ, (∀ order : ℕ, ContDiff ℝ order Φ) → (∀ order : ℕ, ContDiff ℝ order W) →
 (∀ x : ℝ, (x ∉ Set.Ioo (1:ℝ) 2 → Φ x = 0) ∧
   (x ∉ Set.Ioo (1:ℝ) (3/2) → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1) →
 (∃ x, Φ x ≠ 0) → (∃ x, 0 < W x) →
let v : ℕ → ℕ → ℝ := fun a q =>
  if 0 < q ∧ Squarefree q ∧ Nat.Coprime q a then ((q:ℝ)/(Nat.totient q:ℝ))^2 else 0
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
let m : ℕ → ℝ := fun a => 6 / Real.pi^2 * ∑' d : ℕ, c a d / (d:ℝ)
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let F : ℝ → ℂ := fun x => ∫ z : ℝ, (Φ z:ℂ)*e (-2*Real.pi*z*x)
let H : ℕ → ℝ → ℝ → ℝ := fun a h y => (a:ℝ)*h/y^2
let k : ℕ → ℝ → ℝ → ℝ → ℝ → ℂ := fun a h Y y q =>
  F (((a:ℝ)*Y/y-q)/H a h y)
(∀ a : ℕ, 1 ≤ a → Summable (fun d : ℕ => |c a d/(d:ℝ)|) ∧
  ∀ h Y y : ℝ, 0 < h → 0 < Y → y ∈ Set.Icc (1:ℝ) (3/2) →
   Summable (fun q : ℕ => ‖((v a (q+1)-m a:ℝ):ℂ)*k a h Y y (q+1:ℕ)‖)) ∧
(let U : ℕ → ℝ → ℝ → ℝ → ℂ := fun a h Y y =>
  (∑' q : ℕ, if q = 0 then (0:ℂ) else ((v a q-m a:ℝ):ℂ)*k a h Y y q) /
   (((a:ℝ)*H a h y:ℝ):ℂ)
let C₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
let divSum : ℕ → ℝ := fun n => ∏ p ∈ n.primeFactors, if 2 < p then 1 + 1 / ((p:ℝ)-2) else 1
let S : ℕ → ℝ := fun n => if 2 ∣ n then 2*C₂*divSum n else 0
∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N : ℕ) (z : ℝ), N₀ ≤ N →
 (N:ℝ)^(-1/8:ℝ) ≤ z → z ≤ (N:ℝ)^(-1/16:ℝ) →
 let h := 1/z^2
 let Y := Real.sqrt N/z
 let R : ℝ → ℂ := fun y =>
   ∑ n ∈ Finset.Icc 1 (2*N), ((Φ ((n:ℝ)/(N:ℝ))*(S n-1):ℝ):ℂ)*e (2*Real.pi*(n:ℝ)*y/Y)
 let V : ℝ → ℂ := fun y => ∑ a ∈ Finset.Icc 1 ⌊y*(N:ℝ)^3/Y⌋₊, U a h Y y
 let D : ℝ → ℝ := fun y => W y*‖R y-V y‖^2
 MeasureTheory.Integrable D ∧ h^(3/2:ℝ)*(∫ y : ℝ, D y) ≤ ε) := by
  intro Φ W hΦ hw hz _ _
  have hv : FreqBlock.valid Φ := ⟨hΦ,fun x => (hz x).1⟩
  obtain ⟨_,_,ha⟩ := arith
  obtain ⟨hs,hm⟩ := FreqLift.measurable Φ hv
  refine ⟨fun a h => ⟨(ha a h).1,hs a h⟩,?_⟩
  intro U' C₂' divSum' S' ε hε
  obtain ⟨N₀,hN₀,h⟩ := total Φ W hw (fun x => (hz x).2) hm (pointwise Φ hv) ε hε
  refine ⟨N₀,hN₀,?_⟩
  intro N z hn hz' hz'' H' Y' R' V' D'
  have hr : R' = fun y => FreqBlock.F Φ N (y/Y') := by
    funext y
    unfold R' FreqBlock.F
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_div_assoc (2*Real.pi*(n:ℝ)) y Y']
    rfl
  unfold D'
  rw [hr]
  exact h N z hn hz' hz''
