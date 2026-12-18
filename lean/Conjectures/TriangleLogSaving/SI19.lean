import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset MeasureTheory
noncomputable section
open Filter Topology Real
private def mwHyp : Prop := (letI := Classical.propDecidable;
∃ M γ C : ℝ, 0 < C ∧
  Filter.Tendsto
    (fun K : ℕ => (Finset.sum (Finset.Icc 1 K) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (K : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ N : ℕ, 3 ≤ N →
    |(Finset.sum ((Finset.Icc 2 N).filter Nat.Prime) (fun p : ℕ => Real.log (p : ℝ) / (p : ℝ))) -
      Real.log (N : ℝ)| ≤ C ∧
    |(Finset.sum ((Finset.Icc 2 N).filter Nat.Prime) (fun p : ℕ => (1 : ℝ) / (p : ℝ))) -
      (Real.log (Real.log (N : ℝ)) + M)| ≤ C / Real.log (N : ℝ) ∧
    |(Finset.prod ((Finset.Icc 2 N).filter Nat.Prime) (fun p : ℕ => (1 : ℝ) - 1 / (p : ℝ))) -
      Real.exp (-γ) / Real.log (N : ℝ)| ≤ C / (Real.log (N : ℝ)) ^ 2)

private def mwE (x : ℝ) := Complex.exp (Complex.I * (x:ℂ))
private def mwA {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) :=
  χ (n : ZMod q) * mwE (τ*log n)
private lemma mwNorm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) :
    ‖mwA χ τ n‖ ≤ 1 := by
  rw [mwA,norm_mul,(show ∀ x : ℝ, ‖mwE x‖ = 1 by intro x; simp [mwE,Complex.norm_exp]) _,mul_one]
  exact DirichletCharacter.norm_le_one χ _
private def mwPr (D : ℕ) := (Icc 2 D).filter Nat.Prime
private def mwSum (D : ℕ) := ∑ p ∈ mwPr D, 1/(p:ℝ)

private lemma mwFactors {K q D : ℕ} (hq : 0 < q) (hk : q ≤ K) (hd : log K ≤ (D:ℝ)) :
    (∑ p ∈ q.primeFactors, 1/(p:ℝ)) ≤ mwSum D + 2 := by
  have hc : (q.primeFactors.card:ℝ) ≤ 2*log K := by
    have hprod := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
    have hp : (0:ℝ) < ∏ p ∈ q.primeFactors, (p:ℝ) :=
      prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hl := log_le_log hp (show (∏ p ∈ q.primeFactors, (p:ℝ)) ≤ K by
      rw [← Nat.cast_prod];exact Nat.cast_le.mpr (hprod.trans hk))
    rw [Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)] at hl
    have h := sum_le_sum (s:=q.primeFactors) (f:=fun _ => (1:ℝ)/2)
      (g:=fun p : ℕ => log (p:ℝ)) (fun p hp =>
        (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ log 2).trans
          (log_le_log (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)))
    rw [sum_const,nsmul_eq_mul] at h
    linarith
  rw [← sum_filter_add_sum_filter_not q.primeFactors (fun p => p ≤ D)]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg _ (by intros;positivity)
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h).two_le,h'⟩,
      Nat.prime_of_mem_primeFactors h⟩
  refine (sum_le_sum (g:=fun _ => 1/((D:ℝ)+1)) ?_).trans ?_
  · intro p hp
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast
      (show D+1 ≤ p from Nat.lt_of_not_le (mem_filter.mp hp).2))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  exact (Nat.cast_le.mpr (card_filter_le _ _) : (↑(q.primeFactors.filter fun p => ¬p ≤ D).card:ℝ)
    ≤ q.primeFactors.card).trans (by linarith)

private lemma mwSmall (H : mwHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 2 ≤ log K → 1 ≤ log (log K) →
      let D := ⌈log K^6⌉₊
      3 ≤ D ∧ log K ≤ (D:ℝ) ∧ mwSum D ≤ log (log (log K)) + C := by
  classical
  obtain ⟨M,γ,C,hc,_,h⟩ := H
  refine ⟨|M|+C+7,by positivity,?_⟩
  intro K hk hl D
  have hp : 0 < log K := by linarith
  have h1 : 64 ≤ log K^6 := by nlinarith [pow_le_pow_left₀ (by norm_num) hk 6]
  have hd : log K^6 ≤ (D:ℝ) := Nat.le_ceil _
  have hD : 3 ≤ D := by exact_mod_cast (by linarith : (3:ℝ) ≤ D)
  have he : log K ≤ (D:ℝ) := (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ log K) (by decide : 1 ≤ 6) : log K ≤ log K^6).trans hd
  refine ⟨hD,he,?_⟩
  have h2 : 1 ≤ log D := hl.trans (Real.log_le_log hp he)
  have h3 : (D:ℝ) ≤ log K^7 := by
    have hj : (D:ℝ) < log K^6+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ log K^6 by positivity)]
  have h4 := log_le_log (by linarith : (0:ℝ) < D) h3
  rw [Real.log_pow] at h4
  norm_num at h4
  have h5 := log_le_log (by linarith : 0 < log D) h4
  rw [Real.log_mul (by norm_num) (by linarith)] at h5
  have hi : ∀ d : DecidablePred Nat.Prime, @Finset.filter ℕ Nat.Prime d (Icc 2 D) = mwPr D := by
    intro d
    unfold mwPr
    congr 1
  have h6 := (abs_le.mp (h D hD).2.1).2
  rw [hi] at h6
  change mwSum D - (log (log D)+M) ≤ C/log D at h6
  linarith [le_abs_self M,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7),
    div_le_self hc.le h2]

private def ixP (K q : ℕ) := (mwPr K).filter fun p => ⌈log K^6⌉₊ < p ∧ ¬p ∣ q
private lemma ixMass (H : mwHyp) : ∀ᶠ K : ℕ in atTop, 2 ≤ log K ∧
    ∀ q : ℕ, 0 < q → q ≤ K →
    log (log K)/2 + 12 ≤ ∑ p ∈ ixP K q, 1/(p:ℝ) := by
  obtain ⟨C,hC,hS⟩ := mwSmall H
  obtain ⟨M,γ,A,ha,_,h⟩ := H
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl := tendsto_log_atTop.comp ht
  filter_upwards [eventually_ge_atTop 3,ht.eventually (eventually_ge_atTop 2),
    hl.eventually (eventually_ge_atTop (100 + 10*(C+A+|M|))),
    hl.eventually (Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ)<1/10))] with K hk h1 h2 h3
  change 2 ≤ log K at h1
  change 100 + 10*(C+A+|M|) ≤ log (log K) at h2
  change ‖log (log (log K))‖ ≤ 1/10*‖log (log K)‖ at h3
  have hl' : 1 ≤ log (log K) := by linarith [abs_nonneg M]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ log (log K))] at h3
  refine ⟨h1,?_⟩
  intro q hq hqk
  let D := ⌈log K^6⌉₊
  have h4 := hS K h1 hl'
  have h5 := mwFactors hq hqk h4.2.1
  have h6 : mwSum K ≤ (∑ p ∈ ixP K q, 1/(p:ℝ)) + (mwSum D + ∑ p ∈ q.primeFactors, 1/(p:ℝ)) := by
    have hs : mwPr K ⊆ ixP K q ∪ (mwPr D ∪ q.primeFactors) := by
      intro p hp
      have hpr := (mem_filter.mp hp).2
      by_cases hpd : p ≤ D
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le,hpd⟩,hpr⟩))
      by_cases hdiv : p ∣ q
      · exact mem_union_right _ (mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr,hdiv,hq.ne'⟩))
      exact mem_union_left _ (mem_filter.mpr ⟨hp,lt_of_not_ge hpd,hdiv⟩)
    have hh (s t : Finset ℕ) : (∑ p ∈ s ∪ t, 1/(p:ℝ)) ≤
        (∑ p ∈ s, 1/(p:ℝ)) + ∑ p ∈ t, 1/(p:ℝ) :=
      (le_add_of_nonneg_right (sum_nonneg (s:=s ∩ t) (f:=fun p : ℕ => 1/(p:ℝ)) (by intros;positivity))).trans_eq
        sum_union_inter
    exact (sum_le_sum_of_subset_of_nonneg hs (by intros;positivity)).trans
      ((hh _ _).trans (add_le_add le_rfl (hh _ _)))
  have h7 : -(A/log K) ≤ mwSum K - (log (log K)+M) := by
    have hi : ∀ d : DecidablePred Nat.Prime, @Finset.filter ℕ Nat.Prime d (Icc 2 K) = mwPr K := by
      intro d;unfold mwPr;congr 1
    have h8 := (abs_le.mp (h K hk).2.1).1
    rw [hi] at h8
    exact h8
  have h8 : mwSum D ≤ log (log (log K)) + C := h4.2.2
  change _ ≤ mwSum D + 2 at h5
  linarith [abs_nonneg M,div_le_self ha.le (by linarith : 1 ≤ log K),neg_le_abs M,
    le_abs_self (log (log (log K)))]

private abbrev ixX (K : ℕ) := Fin (K+1) → ℝ
private def ixB (K : ℕ) := Set.Icc (0:ixX K) 1
private def ixAng {K : ℕ} (x : ixX K) (p : ℕ) :=
  if h : p < K+1 then 2*π*x ⟨p,h⟩ else 0
private def ixR (z : ℂ) (a : ℝ) := (mwE a * star z).re
private lemma ixRC (z : ℂ) : Continuous (ixR z) := by
  unfold ixR mwE;fun_prop
private lemma ixRN (z : ℂ) (a : ℝ) (hz : ‖z‖ ≤ 1) : |ixR z a| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_star,show ‖mwE a‖ = 1 by simp [mwE,Complex.norm_exp],one_mul]
  exact hz

private lemma ixOne (z : ℂ) (a : ℝ) :
    (∫ x in Set.Icc (0:ℝ) 1, (1+a*ixR z (2*π*x))) = 1 := by
  have hp : 2*π ≠ 0 := by positivity
  have hi : IntervalIntegrable (fun x => ixR z (2*π*x)) volume 0 1 :=
    ((ixRC z).comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (ixR z) hp]
  have h (x : ℝ) : ixR z x = cos x * (star z).re - sin x * (star z).im := by
    rw [ixR,mwE,mul_comm Complex.I,Complex.mul_re,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  simp_rw [h]
  rw [intervalIntegral.integral_sub (f:=fun x => cos x*(star z).re) (g:=fun x => sin x*(star z).im) ((continuous_cos.mul continuous_const).intervalIntegrable _ _)
        ((continuous_sin.mul continuous_const).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,integral_cos,integral_sin]
  simp

private def ixW (K q : ℕ) (z : ℕ → ℂ) (x : ixX K) :=
  ∏ p ∈ ixP K q, (1+(log K/p)*ixR (z p) (ixAng x p))

private lemma ixWI (K q : ℕ) (z : ℕ → ℂ) : (∫ x in ixB K, ixW K q z x) = 1 := by
  let F (p : ℕ) (y : ℝ) := if p ∈ ixP K q then 1+(log K/p)*ixR (z p) (2*π*y) else 1
  have hi (p : ℕ) : (∫ y in Set.Icc (0:ℝ) 1, F p y) = 1 := by
    by_cases hp : p ∈ ixP K q
    · simp only [F,ite_eq_left hp];exact ixOne _ _
    · simp [F,hp,Real.volume_real_Icc]
  have he (x : ixX K) : ixW K q z x = ∏ i : Fin (K+1), F i (x i) := by
    rw [prod_fin_eq_prod_range]
    have hs : ixP K q ⊆ range (K+1) := by
      intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2)
    rw [← prod_subset hs (fun p hp h => by simp [F,h,mem_range.mp hp])]
    exact prod_congr rfl fun p hp => by simp [F,hp,ixAng,mem_range.mp (hs hp)]
  simp_rw [he]
  rw [ixB,← Set.pi_univ_Icc,volume_pi,Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i : Fin (K+1) => F i)]
  simp [hi]

private lemma ixA {K q p : ℕ} (hk : 2 ≤ log K) (hp : p ∈ ixP K q) :
    0 < (p:ℝ) ∧ 0 ≤ log K/p ∧ log K/p ≤ 1/2 ∧ 2*(log K/p)^2 ≤ 1/p := by
  have h : log K^6 ≤ (p:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (mem_filter.mp hp).2.1.le)
  have h1 : 2*log K^2 ≤ (p:ℝ) := by
    have h2 := pow_le_pow_right₀ (show 1 ≤ log K by linarith) (by decide : 3 ≤ 6)
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg (log K))]
  have h2 : 0 < (p:ℝ) := by nlinarith
  have h3 : 0 ≤ log K := by linarith
  refine ⟨h2,by positivity,?_,?_⟩
  · rw [div_le_iff₀ h2];nlinarith
  · field_simp;linarith

private lemma ixLog {a r : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/2) (hr : |r| ≤ 1) :
    0 < 1+a*r ∧ a*r-2*a^2 ≤ log (1+a*r) := by
  have hr' := abs_le.mp hr
  have hp : 1/2 ≤ 1+a*r := by nlinarith
  have h : 0 < 1+a*r := by linarith
  refine ⟨h,le_trans ?_ (one_sub_inv_le_log_of_pos h)⟩
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ h]
  have hh : (a*r)^2 ≤ a^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [hr'.1,hr'.2])
  nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg a)]

private def ixSum (K q : ℕ) (z : ℕ → ℂ) (x : ixX K) :=
  ∑ p ∈ ixP K q, ixR (z p) (ixAng x p)/(p:ℝ)
private lemma ixPos {K q : ℕ} (hk : 2 ≤ log K) {z : ℕ → ℂ} (hz : ∀ p, ‖z p‖ ≤ 1)
    (x : ixX K) {p : ℕ} (hp : p ∈ ixP K q) :
    0 < 1+log K/p*ixR (z p) (ixAng x p) :=
  (ixLog (ixA hk hp).2.1 (ixA hk hp).2.2.1 (ixRN _ _ (hz p))).1

private lemma ixBig {K q : ℕ} (hk : 2 ≤ log K) (hk' : 1 ≤ K)
    {z : ℕ → ℂ} (hz : ∀ p, ‖z p‖ ≤ 1) (x : ixX K) (hs : 10 ≤ ixSum K q z x) :
    (K:ℝ)^8 ≤ ixW K q z x := by
  have he : (∑ p ∈ ixP K q, 1/(p:ℝ)) ≤ 1+log K := by
    refine le_trans ?_ (harmonic_le_one_add_log K)
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    simp only [Rat.cast_inv,Rat.cast_natCast,one_div]
    apply sum_le_sum_of_subset_of_nonneg _ (by intros;positivity)
    intro p hp
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact mem_Icc.mpr ⟨by omega,h2⟩
  apply (log_le_log_iff (by positivity) (prod_pos (fun p hp => ixPos hk hz x hp))).mp
  rw [Real.log_pow,Real.log_prod (fun p hp => (ixPos hk hz x hp).ne')]
  norm_num
  calc
    _ ≤ log K * ixSum K q z x - (∑ p ∈ ixP K q, 1/(p:ℝ)) := by nlinarith
    _ ≤ _ := by
      rw [ixSum,mul_sum,← sum_sub_distrib]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨_,ha,hb,hc⟩ := ixA hk hp
      refine le_trans ?_ (ixLog ha hb (ixRN _ (ixAng x p) (hz p))).2
      rw [← mul_div_assoc,div_mul_eq_mul_div]
      exact sub_le_sub_left hc _


private lemma ixAngC {K : ℕ} (p : ℕ) : Continuous (fun x : ixX K => ixAng x p) := by
  unfold ixAng
  split <;> fun_prop
private lemma ixWC (K q : ℕ) (z : ℕ → ℂ) : Continuous (ixW K q z) := by
  refine continuous_finsetProd _ fun p _ => ?_
  exact continuous_const.add (continuous_const.mul ((ixRC _).comp (ixAngC p)))
private def ixBad (K q : ℕ) (z : ℕ → ℂ) := {x : ixX K | (K:ℝ)^8 ≤ ixW K q z x}
private def ixVol (K : ℕ) : Measure (ixX K) := volume.restrict (ixB K)
private lemma ixBadB {K q : ℕ} (hk : 2 ≤ log K) (hk' : 1 ≤ K) {z : ℕ → ℂ} (hz : ∀ p, ‖z p‖ ≤ 1) :
    (ixVol K).real (ixBad K q z) ≤ 1/(K:ℝ)^8 := by
  have hn : 0 ≤ᵐ[ixVol K] ixW K q z :=
    Eventually.of_forall fun x => (prod_pos fun p hp => ixPos hk hz x hp).le
  have hi : Integrable (ixW K q z) (ixVol K) := (ixWC K q z).integrableOn_Icc
  have h := mul_meas_ge_le_integral_of_nonneg hn hi ((K:ℝ)^8)
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact h.trans_eq (ixWI K q z)

private lemma ixEN (a b : ℝ) : ‖mwE a - mwE b‖ ≤ |a-b| := by
  have h : mwE a - mwE b = (mwE (a-b)-1)*mwE b := by
    unfold mwE
    rw [sub_mul,one_mul,← Complex.exp_add,Complex.ofReal_sub]
    ring_nf
  rw [h,norm_mul,show ‖mwE b‖ = 1 by simp [mwE,Complex.norm_exp],mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma ixLip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a b x : ℝ)
    {p : ℕ} (hp : 1 ≤ p) :
    ixR (mwA χ a p) x/(p:ℝ) - ixR (mwA χ b p) x/(p:ℝ) ≤ |a-b| := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (0:ℝ) < p := by linarith
  rw [← sub_div,div_le_iff₀ h1,ixR,ixR,← Complex.sub_re,← mul_sub,← star_sub]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_star,show ‖mwE x‖ = 1 by simp [mwE,Complex.norm_exp],one_mul,
    mwA,mwA,← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans
    ((ixEN _ _).trans ?_)
  rw [← sub_mul,abs_mul,abs_of_nonneg (log_nonneg h)]
  exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos h1]) (abs_nonneg _)


private def ixGrid (K : ℕ) (t : ℝ) (n : ℕ) := t-10*K+n/(K:ℝ)
private def ixRange (K : ℕ) := range (20*K^2+1)
private lemma ixNet {K : ℕ} (h : 1 ≤ K) {t τ : ℝ} (ht : |τ-t| ≤ 10*K) :
    ∃ n ∈ ixRange K, |τ-ixGrid K t n| ≤ 1/K := by
  have hk : 0 < (K:ℝ) := by positivity
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  let v := (τ-(t-10*K))*K
  have hv : 0 ≤ v := mul_nonneg (by linarith) hk.le
  have hv' : v ≤ 20*(K:ℝ)^2 := by unfold v;nlinarith
  refine ⟨⌊v⌋₊,mem_range.mpr (Nat.lt_succ_of_le ?_),?_⟩
  · exact_mod_cast (Nat.floor_le hv).trans hv'
  rw [ixGrid,abs_le]
  have h1 := Nat.floor_le hv
  have h2 := Nat.lt_floor_add_one v
  generalize ⌊v⌋₊ = n at h1 h2 ⊢
  unfold v at h1 h2
  constructor <;> field_simp <;> linarith

private def ixDist (K q : ℕ) (z : ℕ → ℂ) (x : ixX K) :=
  ∑ p ∈ Icc 2 K, if p.Prime ∧ ¬ p ∣ q then (1-ixR (z p) (ixAng x p))/(p:ℝ) else 0
private lemma ixDC (K q : ℕ) (z : ℕ → ℂ) : Continuous (ixDist K q z) := by
  refine continuous_finsetSum _ fun p _ => ?_
  split
  · exact (continuous_const.sub ((ixRC _).comp (ixAngC p))).div_const _
  · exact continuous_const

private lemma ixDetect {K q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hk : 2 ≤ log K) (hk' : 1 ≤ K)
    (hm : log (log K)/2+12 ≤ ∑ p ∈ ixP K q, 1/(p:ℝ))
    (t τ : ℝ) (ht : |τ-t| ≤ 10*K) (x : ixX K)
    (hx : ixDist K q (mwA χ τ) x < log (log K)/2) :
    ∃ n ∈ ixRange K, x ∈ ixBad K q (mwA χ (ixGrid K t n)) := by
  have hs : ixP K q ⊆ Icc 2 K := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1
  have h1 : (∑ p ∈ ixP K q, 1/(p:ℝ)) - ixSum K q (mwA χ τ) x ≤ ixDist K q (mwA χ τ) x := by
    rw [ixSum,← sum_sub_distrib,ixDist]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
    · refine sum_le_sum fun p hp => ?_
      rw [ite_eq_left (show p.Prime ∧ ¬p ∣ q from
        ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2.2⟩),sub_div]
    · intro p _ _
      split
      · exact div_nonneg (sub_nonneg.mpr (abs_le.mp (ixRN _ _ (mwNorm χ τ p))).2) (by positivity)
      · exact le_rfl
  obtain ⟨n,hn,hτ⟩ := ixNet hk' ht
  refine ⟨n,hn,ixBig hk hk' (mwNorm _ _) x ?_⟩
  have h2 : ixSum K q (mwA χ τ) x - ixSum K q (mwA χ (ixGrid K t n)) x ≤ 1 := by
    rw [ixSum,ixSum,← sum_sub_distrib]
    refine (sum_le_sum fun p hp => (ixLip χ τ (ixGrid K t n) (ixAng x p)
      (show 1 ≤ p by have := (mem_Icc.mp (hs hp)).1;omega)).trans hτ).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_one (by positivity)]
    have h3 := card_le_card hs
    rw [Nat.card_Icc] at h3
    exact_mod_cast (show (ixP K q).card ≤ K by omega)
  linarith

private def ixBadQ (K : ℕ) (t : ℝ) (j : ℕ) :=
  ⋃ χ ∈ (univ : Finset (DirichletCharacter ℂ (j+1))),
    ⋃ n ∈ ixRange K, ixBad K (j+1) (mwA χ (ixGrid K t n))
private def ixAll (K : ℕ) (t : ℝ) := ⋃ j ∈ range K, ixBadQ K t j

private lemma ixQB {K : ℕ} (hk : 2 ≤ log K) (hk' : 1 ≤ K) (t : ℝ) {j : ℕ} (hj : j ∈ range K) :
    (ixVol K).real (ixBadQ K t j) ≤ (K:ℝ)*((20*(K:ℝ)^2+1)*(1/(K:ℝ)^8)) := by
  have hc : (Fintype.card (DirichletCharacter ℂ (j+1)):ℝ) ≤ K := by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    exact Nat.cast_le.mpr ((Nat.totient_le _).trans (mem_range.mp hj))
  unfold ixBadQ
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ (j+1), (20*(K:ℝ)^2+1)*(1/(K:ℝ)^8) := by
      refine sum_le_sum fun χ _ => ?_
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (sum_le_sum fun n _ => ixBadB (q:=j+1) hk hk' (mwNorm χ (ixGrid K t n))).trans_eq ?_
      rw [sum_const,ixRange,card_range,nsmul_eq_mul]
      push_cast;rfl
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

private lemma ixAllB {K : ℕ} (hk : 2 ≤ log K) (hk' : 1 ≤ K) (t : ℝ) :
    (ixVol K).real (ixAll K t) ≤ 21/(K:ℝ) := by
  unfold ixAll
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum fun j hj => ixQB hk hk' t hj).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  have h : (1:ℝ) ≤ K := by exact_mod_cast hk'
  field_simp
  nlinarith [one_le_pow₀ h (n:=5),pow_le_pow_right₀ h (by decide : 2 ≤ 5)]


private def ixFar (K : ℕ) (t : ℝ) (x : ixX K) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ),
    q ≤ K → χ.IsPrimitive → |τ-t| ≤ 10*(K:ℝ) →
    log (log K)/2 ≤ ixDist K q (mwA χ τ) x
private lemma ixClosed (K : ℕ) (t : ℝ) : IsClosed {x | ixFar K t x} := by
  unfold ixFar
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun q => isClosed_iInter fun hq => isClosed_iInter fun χ =>
    isClosed_iInter fun τ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const (ixDC K q (mwA χ τ))

private lemma ixCover {K : ℕ} (hk : 2 ≤ log K) (hk' : 1 ≤ K)
    (hm : ∀ q : ℕ, 0 < q → q ≤ K → log (log K)/2+12 ≤ ∑ p ∈ ixP K q, 1/(p:ℝ)) (t : ℝ) :
    Set.univ \ {x | ixFar K t x} ⊆ ixAll K t := by
  intro x hx
  by_contra hn
  apply hx.2
  intro q hq χ τ hqk _ ht
  cases q with
  | zero => exact (hq.out rfl).elim
  | succ j =>
    by_contra! h
    obtain ⟨n,hn',he⟩ := ixDetect χ hk hk' (hm (j+1) (Nat.succ_pos _) hqk) t τ ht x h
    exact hn (Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr hqk,
      Set.mem_iUnion₂.mpr ⟨χ,mem_univ _,Set.mem_iUnion₂.mpr ⟨n,hn',he⟩⟩⟩)

private lemma ixResult (H : mwHyp) (ε : ℝ) (he : 0 < ε) :
    ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K →
      MeasurableSet {x ∈ ixB K | ixFar K t x} ∧
      1-ε ≤ (volume {x ∈ ixB K | ixFar K t x}).toReal := by
  obtain ⟨K₀,hK⟩ := eventually_atTop.mp ((ixMass H).and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (21/ε))))
  refine ⟨max 100 K₀,le_max_left _ _,?_⟩
  intro K t h
  have hk : 1 ≤ K := by omega
  obtain ⟨⟨h1,h2⟩,h3⟩ := hK K (by omega)
  have h4 : 21/(K:ℝ) ≤ ε := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ he).mp h3
  have hm := (ixClosed K t).measurableSet
  refine ⟨measurableSet_Icc.inter hm,?_⟩
  have hv : ixVol K Set.univ = 1 := by
    rw [ixVol,Measure.restrict_apply_univ,ixB,Real.volume_Icc_pi]
    simp
  haveI : IsFiniteMeasure (ixVol K) := ⟨by rw [hv];simp⟩
  have h5 := (measureReal_mono (μ:=ixVol K) (ixCover h1 hk h2 t)).trans ((ixAllB h1 hk t).trans h4)
  rw [measureReal_sdiff (Set.subset_univ _) hm,
      show (ixVol K).real Set.univ = 1 by simp [Measure.real,hv],
      ixVol,measureReal_restrict_apply hm,Set.inter_comm] at h5
  change 1-ε ≤ volume.real (ixB K ∩ {x | ixFar K t x})
  linarith



set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SI19 : (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
let l := 2*Real.sqrt t
let b := Real.log K
(∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let far : (ℕ → ℝ) → ℝ → Prop := fun s u =>
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ),
    q ≤ K → χ.IsPrimitive → |τ-t| ≤ 10*(K:ℝ) →
    u ≤ ∑ p ∈ Finset.Icc 2 K, if p.Prime ∧ ¬ p ∣ q then
      (1-(e (s p) * star (χ (p : ZMod q)*e (τ*Real.log p))).re)/(p:ℝ) else 0
let α : (Fin (K+1) → ℝ) → ℕ → ℝ := fun x p => if h : p < K+1 then 2*Real.pi*x ⟨p,h⟩ else 0
let B := Set.Icc (0:(Fin (K+1) → ℝ)) 1
let D := {x ∈ B | far (α x) (Real.log b/2)}
MeasurableSet D ∧ 1-ε ≤ (MeasureTheory.volume D).toReal) := by
  intro ε he
  obtain ⟨K₀,h₀,h⟩ := ixResult Conjectures.Goldbach.Mertens1874ThreePrimeTheorems ε he
  refine ⟨K₀,h₀,?_⟩
  intro K t hk _ l b _ e far α B D
  exact h K t hk
