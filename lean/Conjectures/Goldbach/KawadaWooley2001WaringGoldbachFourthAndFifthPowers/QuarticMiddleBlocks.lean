import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.CubicWeyl
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticTerminalMoment
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticWeightEndpoint
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevEnvelope

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset MeasureTheory QuarticDifference QuarticPruning QuarticFirstRepeated QuarticMonomial QuarticWeight
open AnalyticNumberTheory.ExponentialSums
open AnalyticNumberTheory.AdditiveNumberTheory (continuous_e)
open scoped Classical

/-- The same rational arc gives w₄(q) on each of two different block lengths,
provided the local remainder q is absorbed by the block length. -/
theorem inner_block_bound :
    ∃ C : ℝ, 0<C ∧ ∀ (q a : ℕ), 0<q → a.Coprime q → ∀ (Y β : ℝ),
      1 ≤ Y → (q:ℝ)^(3/2:ℝ) ≤ Y → |β| *Y^3*q ≤ 1/64 →
      ‖block Y ((a:ℝ)/q+β)‖ ≤ C*w4 q*Y := by
  obtain ⟨D,hD,hd⟩ := major_estimate (show (0:ℝ)<1/8 by norm_num)
  refine ⟨128+D,by linarith,?_⟩
  intro q a hq ha Y β hY hqY hb
  let _ : NeZero q := ⟨hq.ne'⟩
  have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hy : 0<Y := by linarith
  have h := hd a ⌊Y⌋₊ (L Y) Y β ha hy (Nat.lt_floor_add_one _).le
    (by rw [ends hy.le];exact Nat.floor_le (by positivity)) hb
  rw [←eq_sum hy.le] at h
  norm_num at h
  have hg := (w4_bounds hq).1
  have he : (q:ℝ) ≤ w4 q*Y := by
    calc
      (q:ℝ) = (q:ℝ)^(-(1/2):ℝ)*(q:ℝ)^(3/2:ℝ) := by
        rw [←Real.rpow_add hqr];norm_num
      _ ≤ w4 q*Y := mul_le_mul hg hqY (by positivity) (w4_nonneg _)
  have ht : 128*w4 q*Y/(1+|β| *Y^4) ≤ 128*w4 q*Y :=
    div_le_self (by have := w4_nonneg q;positivity) (le_add_of_nonneg_right (by positivity))
  linarith only [h,ht,mul_le_mul_of_nonneg_left he hD.le]

private theorem kernel_cont (P W : ℝ) : Continuous (shortKernel P W) := by
  rw [show shortKernel P W = fun β => ∑ z ∈ shifts P W, e (β*(cubicPhase (z.1:ℤ) z.2:ℝ))
    from funext (kernel_eq_cubic P W)]
  exact continuous_finsetSum _ (fun _ _ => continuous_e.comp (continuous_id.mul continuous_const))

/-- Prune the excess above the minor-arc threshold on a positive rational half-arc
for every denominator. This uses the cubic Weyl bound with exponent 3/4. -/
theorem positive_kernel_excess {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (q H a : ℕ), 0<q → 0<H → a.Coprime q →
      ∀ (P W B X T : ℝ), 0<P → 0≤B → (q:ℝ)≤X → (H:ℝ)≤X →
        ⌊cutoff P W⌋ ≤ (H:ℤ) → B*H*P^2*q ≤ 1/100 →
        ∀ (f : ℝ → ℂ), Continuous f → (∀ β ∈ Set.Icc 0 B, ‖f β‖ ≤ T) →
        (∫ β in (0:ℝ)..B, max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*X^(3/4+ε))*‖f β‖^2) ≤
          C*(q:ℝ)^(-1/4+ε)*T^2*((q.divisors.card:ℝ)*(1+Real.log H)*Real.log (1+B*H*P^3)/P^2) := by
  obtain ⟨C,hC,hk⟩ := CubicWeyl.kernel_weyl_major hε
  refine ⟨C,hC,?_⟩
  intro q H a hq hH hcop P W B X T hp hB hqX hHX hcut hsmall f hf hT
  let _ : NeZero q := ⟨hq.ne'⟩
  let d (β : ℝ) := ∑ n ∈ Icc 1 H,(q.gcd n:ℝ)*P/(1+β*n*P^3)
  have hd : ContinuousOn d (Set.uIcc 0 B) := by
    apply continuousOn_finsetSum
    intro n _
    have hg : Continuous (fun β : ℝ => 1+β*(n:ℝ)*P^3) :=
      continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const)
    apply continuousOn_const.div hg.continuousOn
    intro β hβ
    rw [Set.uIcc_of_le hB] at hβ
    have := hβ.1
    positivity
  have hkc : Continuous (fun β : ℝ => max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*X^(3/4+ε))*‖f β‖^2) :=
    (continuous_const.max (((kernel_cont P W).comp (continuous_const.add continuous_id)).norm.sub continuous_const)).mul (hf.norm.pow 2)
  let c := C*(q:ℝ)^(-1/4+ε)*T^2
  have hc : 0 ≤ c := by dsimp [c];positivity
  have hle : ∀ β ∈ Set.Icc 0 B,
      max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*X^(3/4+ε))*‖f β‖^2 ≤ c*d β := by
    intro β hβ
    have hβp := hβ.1
    have hβs : β*H*P^2*q ≤ 1/100 := by apply le_trans _ hsmall;gcongr;exact hβ.2
    have he := hk (a:ℤ) (by simpa using hcop) hH hp hβp hqX hHX hcut hβs
    push_cast at he
    have hn : 0 ≤ d β := sum_nonneg (fun n _ => by positivity)
    have hc' : 0 ≤ C*(q:ℝ)^(-1/4+ε) := by positivity
    have hex : max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*X^(3/4+ε)) ≤ (C*(q:ℝ)^(-1/4+ε))*d β := by
      apply max_le (mul_nonneg hc' hn)
      dsimp [d];linarith only [he]
    apply (mul_le_mul hex (pow_le_pow_left₀ (norm_nonneg _) (hT _ hβ) 2) (by positivity) (mul_nonneg hc' hn)).trans_eq
    dsimp [c]
    ring
  calc
    _ ≤ ∫ β in (0:ℝ)..B,c*d β :=
      intervalIntegral.integral_mono_on hB (hkc.intervalIntegrable _ _) ((continuousOn_const.mul hd).intervalIntegrable) hle
    _ = c*(∫ β in (0:ℝ)..B,d β) := intervalIntegral.integral_const_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (local_pruning_integral hq hH hp hB) hc

/-- Denominator summation for the cubic main term and two controlled
quartic blocks. The exponent 3/4 is the endpoint of the fourth w₄ moment. -/
theorem denominator_weight {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℕ, 2 ≤ Q →
      (∑ q ∈ Ico 1 Q,(q:ℝ)*(q:ℝ)^(-1/4+ε)*(q.divisors.card:ℝ)*(w4 q)^4) ≤
        C*(Q:ℝ)^(2*ε)*Real.log Q := by
  obtain ⟨K,hK,hdiv⟩ := card_divisors_le_rpow hε
  obtain ⟨L,hL,hweight⟩ := weight_moment_endpoint (η := (3/4:ℝ)) (by norm_num) (by norm_num)
  refine ⟨K*L,mul_nonneg hK.le hL,?_⟩
  intro Q hQ
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast (by omega : 0<Q)
  let A := K*(Q:ℝ)^(2*ε)
  have hA : 0 ≤ A := by dsimp [A];positivity
  have hw' : ∀ q : ℕ, 0 ≤ weightMoment (3/4) 4 q := fun q => by
    dsimp [weightMoment];have := w4_nonneg q;positivity
  have he (q : ℕ) (hq : q ∈ Ico 1 Q) :
      (q:ℝ)*(q:ℝ)^(-1/4+ε)*(q.divisors.card:ℝ)*(w4 q)^4 ≤ A*weightMoment (3/4) 4 q := by
    obtain ⟨h1,h2⟩ := mem_Ico.mp hq
    have hq' : 0 < (q:ℝ) := by exact_mod_cast h1
    have hpow : (q:ℝ)*(q:ℝ)^(-1/4+ε)=(q:ℝ)^(3/4:ℝ)*(q:ℝ)^ε := by
      conv_lhs => lhs; rw [←Real.rpow_one (q:ℝ)]
      rw [←Real.rpow_add hq',←Real.rpow_add hq']
      congr 1
      ring
    rw [hpow]
    have hle := Real.rpow_le_rpow (Nat.cast_nonneg q) (show (q:ℝ) ≤ Q by exact_mod_cast h2.le) hε.le
    calc
      _ ≤ ((q:ℝ)^(3/4:ℝ)*(Q:ℝ)^ε)*(K*(Q:ℝ)^ε)*(w4 q)^4 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hle (by positivity))
          ((hdiv q h1).trans (mul_le_mul_of_nonneg_left hle hK.le)) (by positivity) (by positivity)
      _ = _ := by
        dsimp [A,weightMoment]
        rw [show 2*ε=ε+ε by ring,Real.rpow_add hQ']
        norm_num
        ring
  calc
    _ ≤ ∑ q ∈ Ico 1 Q,A*weightMoment (3/4) 4 q := sum_le_sum he
    _ = A*(∑ q ∈ Ico 1 Q,weightMoment (3/4) 4 q) := (mul_sum ..).symm
    _ ≤ A*(∑ q ∈ range Q,weightMoment (3/4) 4 q) := by
      apply mul_le_mul_of_nonneg_left _ hA
      exact sum_le_sum_of_subset_of_nonneg (fun q hq => mem_range.mpr (mem_Ico.mp hq).2)
       (fun q _ _ => hw' q)
    _ ≤ A*(L*Real.log Q) := by
      apply mul_le_mul_of_nonneg_left _ hA
      have h := hweight Q hQ
      norm_num at h
      exact h
    _ = _ := by dsimp [A];ring

/-- Sum the genuine outer major-arc excess over every reduced numerator and
every denominator below Q. The two local block bounds contribute w₄(q)^4. -/
theorem sum_kernel_excess {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∃ K : ℝ, 0≤K ∧ ∀ (H Q : ℕ), 0<H → 2≤Q →
    ∀ (P W X U T : ℝ) (B : ℕ → ℝ) (f : ℕ → ℕ → ℝ → ℂ),
      0<P → 0≤U → 0≤T → (Q:ℝ)≤X → (H:ℝ)≤X → ⌊cutoff P W⌋ ≤ (H:ℤ) →
      (∀ q ∈ Ico 1 Q, 0≤B q ∧ B q≤U ∧ B q*H*P^2*q≤1/100) →
      (∀ q a, Continuous (f q a)) →
      (∀ q ∈ Ico 1 Q, ∀ a ∈ range q, a.Coprime q → ∀ β ∈ Set.Icc 0 (B q),
        ‖f q a β‖ ≤ T*(w4 q)^2) →
      (∑ q ∈ Ico 1 Q,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in (0:ℝ)..B q, max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*X^(3/4+ε))*‖f q a β‖^2) ≤
      K*T^2*(Q:ℝ)^(2*ε)*Real.log Q*(1+Real.log H)*Real.log (1+U*H*P^3)/P^2 := by
  obtain ⟨C,hC,hpnt⟩ := positive_kernel_excess hε
  obtain ⟨L,hL,hsum⟩ := denominator_weight hε
  refine ⟨C,hC,C*L,mul_nonneg hC.le hL,?_⟩
  intro H Q hH hQ P W X U T B f hP hU hT hQX hHX hcut hB hf hnorm
  let A := C*T^2*(1+Real.log H)*Real.log (1+U*H*P^3)/P^2
  have hl : 0≤Real.log H := Real.log_natCast_nonneg _
  have hlog : 0≤Real.log (1+U*H*P^3) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hA : 0 ≤ A := by dsimp [A];positivity
  let J (q a : ℕ) := ∫ β in (0:ℝ)..B q,
    max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*X^(3/4+ε))*‖f q a β‖^2
  have hb (q : ℕ) (hq : q ∈ Ico 1 Q) :
      (∑ a ∈ (range q).filter (fun a => a.Coprime q),J q a) ≤
        (q:ℝ)*((q:ℝ)^(-1/4+ε)*(q.divisors.card:ℝ)*(w4 q)^4)*A := by
    obtain ⟨hq1,hq2⟩ := mem_Ico.mp hq
    obtain ⟨hB0,hBU,hsmall⟩ := hB q hq
    let F := (q:ℝ)^(-1/4+ε)*(q.divisors.card:ℝ)*(w4 q)^4
    have hF : 0 ≤ F := by dsimp [F];positivity
    have hzero : 0≤C*(q:ℝ)^(-1/4+ε)*(T*(w4 q)^2)^2 := by positivity
    have hp' (a : ℕ) (ha : a ∈ (range q).filter (fun a => a.Coprime q)) : J q a ≤ F*A := by
      obtain ⟨ha,hcop⟩ := mem_filter.mp ha
      have hqX : (q:ℝ) ≤ X := (show (q:ℝ)≤Q by exact_mod_cast hq2.le).trans hQX
      apply (hpnt q H a hq1 hH hcop P W _ X (T*(w4 q)^2) hP hB0 hqX hHX hcut hsmall
        _ (hf q a) (hnorm q hq a ha hcop)).trans
      have hlog' : Real.log (1+B q*H*P^3) ≤ Real.log (1+U*H*P^3) := by
        apply Real.log_le_log (by positivity);gcongr
      calc
        _ ≤ C*(q:ℝ)^(-1/4+ε)*(T*(w4 q)^2)^2*((q.divisors.card:ℝ)*(1+Real.log H)*Real.log (1+U*H*P^3)/P^2) := by gcongr
        _ = F*A := by dsimp [F,A];ring
    calc
      _ ≤ ∑ _ ∈ (range q).filter (fun a => a.Coprime q),F*A := sum_le_sum hp'
      _ = (((range q).filter (fun a => a.Coprime q)).card:ℝ)*(F*A) := by simp
      _ ≤ (q:ℝ)*(F*A) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hF hA)
        exact_mod_cast (card_filter_le ..).trans_eq (card_range q)
      _ = _ := by ring
  change (∑ q ∈ Ico 1 Q,∑ a ∈ (range q).filter (fun a => a.Coprime q),J q a) ≤ _
  calc
    _ ≤ ∑ q ∈ Ico 1 Q,(q:ℝ)*((q:ℝ)^(-1/4+ε)*(q.divisors.card:ℝ)*(w4 q)^4)*A :=
      sum_le_sum hb
    _ = (∑ q ∈ Ico 1 Q,(q:ℝ)*(q:ℝ)^(-1/4+ε)*(q.divisors.card:ℝ)*(w4 q)^4)*A := by
      rw [sum_mul];apply sum_congr rfl;intro q _;ring
    _ ≤ (L*(Q:ℝ)^(2*ε)*Real.log Q)*A := mul_le_mul_of_nonneg_right (hsum _ hQ) hA
    _ = _ := by dsimp [A];ring

/-- The complete small-denominator region for either outer quartic extension.
The remaining tail g is arbitrary and bounded by T. Both specified dyadic
scales are in [P^(9/16),P^(13/16)]. -/
theorem outer_small_denominators {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∃ K : ℝ, 0≤K ∧ ∀ (H Q : ℕ), 0<H → 2≤Q →
    ∀ (P W Y Z T : ℝ) (g : ℝ → ℂ),
      1≤P → (H:ℝ)≤P^(1/2:ℝ) → (Q:ℝ)≤P^(3/8:ℝ) → ⌊cutoff P W⌋≤(H:ℤ) →
      P^(9/16:ℝ)≤Y → Y≤P^(13/16:ℝ) → P^(9/16:ℝ)≤Z → Z≤P^(13/16:ℝ) →
      0≤T → Continuous g → (∀ x, ‖g x‖≤T) →
      (∑ q ∈ Ico 1 Q,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in (0:ℝ)..1/(100*P^3),
          max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*P^(3/4+ε))*
            ‖block Y ((a:ℝ)/q+β)*block Z ((a:ℝ)/q+β)*g ((a:ℝ)/q+β)‖^2) ≤
      K*(Y*Z*T)^2*(Q:ℝ)^(2*ε)*Real.log Q*(1+Real.log H)*Real.log (1+(H:ℝ)/100)/P^2 := by
  obtain ⟨C,hC,K,hK,hs⟩ := sum_kernel_excess hε
  obtain ⟨L,hL,hb⟩ := inner_block_bound
  refine ⟨C,hC,K*L^4,by positivity,?_⟩
  intro H Q hH hQ P W Y Z T g hP hHP hQP hcut hY hY' hZ hZ' hT hg hnorm
  have hp : 0<P := by linarith
  let U := 1/(100*P^3)
  let f (q a : ℕ) (β : ℝ) :=
    block Y ((a:ℝ)/q+β)*block Z ((a:ℝ)/q+β)*g ((a:ℝ)/q+β)
  have hPpow (r : ℝ) (hr : r≤1) : P^r≤P := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP hr
  have hsm (q : ℕ) (hq : q ∈ Ico 1 Q) : (q:ℝ)≤P^(3/8:ℝ) :=
    (show (q:ℝ) ≤ Q by exact_mod_cast (mem_Ico.mp hq).2.le).trans hQP
  have hU : 0≤U := by dsimp [U];positivity
  have hB (q : ℕ) (hq : q ∈ Ico 1 Q) : U*H*P^2*q ≤ 1/100 := by
    have hh : (H:ℝ)*q≤P := by
      calc _ ≤ P^(1/2:ℝ)*P^(3/8:ℝ) := by gcongr;exact hsm q hq
           _ ≤ P := by rw [←Real.rpow_add hp];apply hPpow;norm_num
    dsimp [U]
    field_simp
    nlinarith only [hh,mul_le_mul_of_nonneg_right hh (sq_nonneg P)]
  have hblock {V : ℝ} (h₁ : P^(9/16:ℝ)≤V) (h₂ : V≤P^(13/16:ℝ))
      {q a : ℕ} (hq : q∈Ico 1 Q) (ha : a.Coprime q) {β : ℝ} (hβ : β∈Set.Icc 0 U) :
      ‖block V ((a:ℝ)/q+β)‖ ≤ L*w4 q*V := by
    have h1 : 1≤V := (Real.one_le_rpow hP (by norm_num : 0≤(9/16:ℝ))).trans h₁
    apply hb q a (mem_Ico.mp hq).1 ha V β h1
    · calc
        _ ≤ (P^(3/8:ℝ))^(3/2:ℝ) := Real.rpow_le_rpow (by positivity) (hsm _ hq) (by norm_num)
        _ = P^(9/16:ℝ) := by rw [←Real.rpow_mul hp.le];norm_num
        _ ≤ _ := h₁
    · have hβ' := hβ.2
      rw [abs_of_nonneg hβ.1]
      calc
        _ ≤ U*(P^(13/16:ℝ))^3*P^(3/8:ℝ) := by gcongr;exact hsm _ hq
        _ ≤ 1/64 := by
          have he : (P^(13/16:ℝ))^3*P^(3/8:ℝ)≤P^3 := by
            rw [←Real.rpow_natCast (P^(13/16:ℝ)) 3,←Real.rpow_mul hp.le,←Real.rpow_add hp,←Real.rpow_natCast P 3]
            apply Real.rpow_le_rpow_of_exponent_le hP;norm_num
          dsimp [U]
          field_simp
          nlinarith [show 0 ≤ P^3 by positivity]
  have hf (q a : ℕ) : Continuous (f q a) := by
    have hc (R : ℝ) : Continuous (block R) := AnalyticNumberTheory.AdditiveNumberTheory.continuous_genExpSum ..
    exact (((hc Y).mul (hc Z)).mul hg).comp (continuous_const.add continuous_id)
  have hY0 := (Real.rpow_pos_of_pos hp (9/16:ℝ)).trans_le hY
  have hZ0 := (Real.rpow_pos_of_pos hp (9/16:ℝ)).trans_le hZ
  have ht (q : ℕ) (hq : q∈Ico 1 Q) (a : ℕ) (_ : a∈range q) (ha : a.Coprime q) (β : ℝ)
      (hβ : β∈Set.Icc 0 U) : ‖f q a β‖ ≤ (L^2*Y*Z*T)*(w4 q)^2 := by
    dsimp [f];rw [norm_mul,norm_mul]
    calc
      _ ≤ (L*w4 q*Y)*(L*w4 q*Z)*T := by
        apply mul_le_mul _ (hnorm _) (norm_nonneg _) (by have := w4_nonneg q;positivity)
        exact mul_le_mul (hblock hY hY' hq ha hβ) (hblock hZ hZ' hq ha hβ) (norm_nonneg _)
          (by have := w4_nonneg q;positivity)
      _ = _ := by ring
  apply (hs H Q hH hQ P W P U (L^2*Y*Z*T) (fun _ => U) f hp hU (by positivity)
    (hQP.trans (hPpow _ (by norm_num))) (hHP.trans (hPpow _ (by norm_num))) hcut
    (fun q hq => ⟨hU,le_rfl,hB q hq⟩) hf ht).trans_eq
  have hu : U*H*P^3=(H:ℝ)/100 := by dsimp [U];field_simp
  rw [hu];ring

/-- Outside the central interval of width 1/(100 P³), the completed kernel
itself is of minor-arc size for the two outer extensions, where H ≪ P^(1/4).
This estimate holds for every denominator q≤P on the local rational arcs. -/
theorem large_displacement {ε D : ℝ} (hε : 0<ε) (hD : 1≤D) :
    ∃ C : ℝ, 0<C ∧ ∀ (P W β : ℝ) (q H a : ℕ), 1≤P → 0<q → 0<H → a.Coprime q →
      (q:ℝ)≤P → (H:ℝ)≤P → (H:ℝ)≤D*P^(1/4:ℝ) → ⌊cutoff P W⌋≤(H:ℤ) →
      0≤β → β*H*P^2*q≤1/100 → 1≤100*(β*P^3) →
      ‖shortKernel P W ((a:ℝ)/q+β)‖ ≤ C*P^(1+ε) := by
  let η := min (ε/4) (1/8)
  have hη : 0<η := lt_min (by positivity) (by norm_num)
  have hηε : η≤ε/4 := min_le_left ..
  have hη' : η ≤ (1/8:ℝ) := min_le_right ..
  obtain ⟨C,hC,hk⟩ := CubicWeyl.kernel_weyl_major hη
  obtain ⟨L,hL,hdiv⟩ := card_divisors_le_rpow hη
  refine ⟨C*(100*L*(1+1/η)+D),by positivity,?_⟩
  intro P W β q H a hP hq hH hcop hqP hHP hH' hcut hβ hsmall hfar
  let _ : NeZero q := ⟨hq.ne'⟩
  have hp : 0<P := by linarith
  have hqr : (1:ℝ)≤q := by exact_mod_cast hq
  have hpr := Real.one_le_rpow hP hη.le
  have hτ : (q.divisors.card:ℝ) ≤ L*P^η :=
    (hdiv _ hq).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hqP hη.le) hL.le)
  have hl : 1+Real.log H ≤ (1+1/η)*P^η := by
    have hb := Real.log_le_rpow_div hp.le hη
    have hl' := Real.log_le_log (show 0<(H:ℝ) by exact_mod_cast hH) hHP
    calc
      _ ≤ P^η+P^η/η := add_le_add hpr (hl'.trans hb)
      _ = _ := by ring
  have hd := sum_gcd_damped (H := H) hq (show 0≤β*P^3 by positivity)
  have hfrac : (H:ℝ)/(1+β*P^3*H) ≤ 100 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_right hfar (show 0 ≤ (H:ℝ) by positivity)]
  have he : (∑ h ∈ Icc 1 H,(q.gcd h:ℝ)*P/(1+β*h*P^3)) ≤
      P*(100*(L*P^η)*((1+1/η)*P^η)) := by
    calc
      _ = P*∑ h ∈ Icc 1 H,(q.gcd h:ℝ)/(1+(β*P^3)*h) := by
        rw [mul_sum];apply sum_congr rfl;intro h _;ring
      _ ≤ P*(((H:ℝ)/(1+β*P^3*H))*(q.divisors.card:ℝ)*(1+Real.log H)) :=
        mul_le_mul_of_nonneg_left hd hp.le
      _ ≤ _ := by
        have hlog := Real.log_natCast_nonneg H
        have hbase : 0≤(H:ℝ)/(1+β*P^3*H) := by positivity
        gcongr
  have hqpow : (q:ℝ)^(-1/4+η) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hqr
    linarith
  have hsum : 0 ≤ ∑ h ∈ Icc 1 H,(q.gcd h:ℝ)*P/(1+β*h*P^3) := sum_nonneg (fun _ _ => by positivity)
  have hw := hk (a:ℤ) (by simpa using hcop) hH hp hβ hqP hHP hcut hsmall
  push_cast at hw
  apply hw.trans
  have he' : (q:ℝ)^(-1/4+η)*(∑ h ∈ Icc 1 H,(q.gcd h:ℝ)*P/(1+β*h*P^3)) ≤
      (100*L*(1+1/η))*P^(1+ε) := by
    apply (mul_le_of_le_one_left hsum hqpow).trans
    apply he.trans
    have hpp : P*P^η*P^η≤P^(1+ε) := by
      calc
        _ = P^(1+η+η) := by rw [Real.rpow_add hp,Real.rpow_add hp,Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hP (by linarith)
    calc
      _ = (100*L*(1+1/η))*(P*P^η*P^η) := by ring
      _ ≤ _ := by gcongr
  have herr : (H:ℝ)*P^(3/4+η)≤D*P^(1+ε) := by
    apply (mul_le_mul_of_nonneg_right hH' (by positivity)).trans
    rw [mul_assoc,←Real.rpow_add hp]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Real.rpow_le_rpow_of_exponent_le hP;linarith
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add he' herr) hC.le]

end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset MeasureTheory QuarticDifference QuarticPruning QuarticFirstRepeated QuarticMonomial QuarticWeight

/-- Sum the rational-arc kernel excess with an arbitrary denominator-dependent
bound on the remaining exponential sums. This retains the local errors. -/
theorem kernel_excess_of_caps {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (H Q : ℕ), 0<H → 0<Q →
    ∀ (P W X U : ℝ) (B T : ℕ → ℝ) (f : ℕ → ℕ → ℝ → ℂ),
      0<P → 0≤U → (Q:ℝ)≤X → (H:ℝ)≤X → ⌊cutoff P W⌋ ≤ (H:ℤ) →
      (∀ q ∈ Ico 1 Q, 0≤B q ∧ B q≤U ∧ B q*H*P^2*q≤1/100) →
      (∀ q a, Continuous (f q a)) →
      (∀ q ∈ Ico 1 Q, ∀ a ∈ range q, a.Coprime q → ∀ β ∈ Set.Icc 0 (B q),
        ‖f q a β‖ ≤ T q) →
      (∑ q ∈ Ico 1 Q,∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ β in (0:ℝ)..B q, max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*X^(3/4+ε))*‖f q a β‖^2) ≤
        (∑ q ∈ Ico 1 Q,(q:ℝ)^(3/4+ε)*(q.divisors.card:ℝ)*(T q)^2)*
          (C*(1+Real.log H)*Real.log (1+U*H*P^3)/P^2) := by
  obtain ⟨C,hC,hpnt⟩ := positive_kernel_excess hε
  refine ⟨C,hC,?_⟩
  intro H Q hH hQ P W X U B T f hP hU hQX hHX hcut hB hf hnorm
  let A := C*(1+Real.log H)*Real.log (1+U*H*P^3)/P^2
  have hl : 0≤Real.log H := Real.log_natCast_nonneg _
  have hlog : 0≤Real.log (1+U*H*P^3) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hA : 0 ≤ A := by dsimp [A];positivity
  let J (q a : ℕ) := ∫ β in (0:ℝ)..B q,
    max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*H*X^(3/4+ε))*‖f q a β‖^2
  change (∑ q ∈ Ico 1 Q,∑ a ∈ (range q).filter (fun a => a.Coprime q),J q a) ≤ _*A
  rw [sum_mul]
  apply sum_le_sum
  intro q hq
  obtain ⟨hq1,hq2⟩ := mem_Ico.mp hq
  have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr hq1
  obtain ⟨hB0,hBU,hsmall⟩ := hB q hq
  let F := (q:ℝ)^(-1/4+ε)*(q.divisors.card:ℝ)*(T q)^2
  have hF : 0 ≤ F := by dsimp [F];positivity
  have hp' (a : ℕ) (ha : a ∈ (range q).filter (fun a => a.Coprime q)) : J q a ≤ F*A := by
    obtain ⟨ha,hcop⟩ := mem_filter.mp ha
    have hqX : (q:ℝ) ≤ X := (show (q:ℝ)≤Q by exact_mod_cast hq2.le).trans hQX
    apply (hpnt q H a hq1 hH hcop P W _ X (T q) hP hB0 hqX hHX hcut hsmall
      _ (hf q a) (hnorm q hq a ha hcop)).trans
    have hlog' : Real.log (1+B q*H*P^3) ≤ Real.log (1+U*H*P^3) := by
      apply Real.log_le_log (by positivity);gcongr
    calc
      _ ≤ C*(q:ℝ)^(-1/4+ε)*(T q)^2*((q.divisors.card:ℝ)*(1+Real.log H)*Real.log (1+U*H*P^3)/P^2) := by gcongr
      _ = F*A := by dsimp [F,A];ring
  calc
    _ ≤ ∑ _ ∈ (range q).filter (fun a => a.Coprime q),F*A := sum_le_sum hp'
    _ = (((range q).filter (fun a => a.Coprime q)).card:ℝ)*(F*A) := by simp
    _ ≤ (q:ℝ)*(F*A) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hF hA)
      exact_mod_cast (card_filter_le ..).trans_eq (card_range q)
    _ = _ := by
      dsimp only [F]
      rw [show (3/4+ε:ℝ)=1+(-1/4+ε) by ring,Real.rpow_add hqr 1 (-1/4+ε),Real.rpow_one]
      ring
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset QuarticWeight
open AnalyticNumberTheory.ExponentialSums (card_divisors_le_rpow)

/-- Uniform denominator sums for the one-error and two-error terms in the
product of the two local quartic block approximations, including prime powers. -/
theorem weighted_block_errors {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ Q : ℕ, 2≤Q →
      (∑ q ∈ Ico 1 Q,(q:ℝ)^(3/4+ε)*(q.divisors.card:ℝ)*(q:ℝ)^(2*(7/8+ε))*(w4 q)^2)
        ≤ K*(Q:ℝ)^(5/2+5*ε) ∧
      (∑ q ∈ Ico 1 Q,(q:ℝ)^(3/4+ε)*(q.divisors.card:ℝ)*(q:ℝ)^(4*(7/8+ε)))
        ≤ K*(Q:ℝ)^(21/4+6*ε) := by
  obtain ⟨D,hD,hd⟩ := card_divisors_le_rpow hε
  obtain ⟨L,hL,hw⟩ := sum_weight_sq hε
  refine ⟨D*(1+L),by positivity,?_⟩
  intro Q hQ
  have hQ0 : 0<Q := by omega
  have hQr : 0<(Q:ℝ) := Nat.cast_pos.mpr hQ0
  have hp (j : ℝ) (hj : 0≤j) (q : ℕ) (hq : q ∈ Ico 1 Q) :
      (q:ℝ)^(3/4+ε)*(q.divisors.card:ℝ)*(q:ℝ)^(j*(7/8+ε)) ≤ D*(Q:ℝ)^(3/4+2*ε+j*(7/8+ε)) := by
    obtain ⟨h1,h2⟩ := mem_Ico.mp hq
    have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr h1
    have hle : (q:ℝ) ≤ Q := by exact_mod_cast h2.le
    calc
      _ ≤ (q:ℝ)^(3/4+ε)*(D*(q:ℝ)^ε)*(q:ℝ)^(j*(7/8+ε)) := by
        gcongr
        exact hd q h1
      _ = D*(q:ℝ)^(3/4+2*ε+j*(7/8+ε)) := by
        rw [show (3/4+2*ε+j*(7/8+ε):ℝ)=(3/4+ε)+ε+j*(7/8+ε) by ring,
          Real.rpow_add hqr ((3/4+ε)+ε) (j*(7/8+ε)), Real.rpow_add hqr (3/4+ε) ε]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hqr.le hle (by positivity)) hD.le
  constructor
  · let X := (Q:ℝ)^(3/4+2*ε+2*(7/8+ε))
    have hx : 0≤X := by dsimp [X]; positivity
    calc
      _ ≤ ∑ q ∈ Ico 1 Q,(D*X)*(w4 q)^2 := sum_le_sum (fun q hq => mul_le_mul_of_nonneg_right (hp 2 (by norm_num) q hq) (sq_nonneg _))
      _ = D*X*(∑ q ∈ Ico 1 Q,(w4 q)^2) := (mul_sum ..).symm
      _ ≤ D*X*(L*(Q:ℝ)^ε) := mul_le_mul_of_nonneg_left (hw Q hQ0) (by positivity)
      _ = (D*L)*(Q:ℝ)^(5/2+5*ε) := by
        dsimp only [X]
        rw [show (5/2+5*ε:ℝ)=(3/4+2*ε+2*(7/8+ε))+ε by ring,Real.rpow_add hQr (3/4+2*ε+2*(7/8+ε)) ε]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith : D*L≤D*(1+L)) (by positivity)
  · let X := (Q:ℝ)^(3/4+2*ε+4*(7/8+ε))
    have hx : 0≤X := by dsimp [X]; positivity
    calc
      _ ≤ ∑ _q ∈ Ico 1 Q,D*X := sum_le_sum (hp 4 (by norm_num))
      _ = ((Ico 1 Q).card:ℝ)*(D*X) := by simp
      _ ≤ (Q:ℝ)*(D*X) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hD.le hx)
        exact_mod_cast (show (Ico 1 Q).card≤Q by rw [Nat.card_Ico];omega)
      _ = D*(Q:ℝ)^(21/4+6*ε) := by
        dsimp only [X]
        rw [show (21/4+6*ε:ℝ)=1+(3/4+2*ε+4*(7/8+ε)) by ring,Real.rpow_add hQr 1 (3/4+2*ε+4*(7/8+ε)),Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hD.le hL] : D≤D*(1+L)) (by positivity)
end KawadaWooley.QuarticOuterArcs
end
end

section
noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset QuarticWeight QuarticMonomial QuarticFirstRepeated

/-- Pointwise dyadic quartic estimate retaining the full rational error,
with no squarefreeness restriction on q. -/
theorem block_with_error {ε : ℝ} (hε : 0<ε) :
    ∃ D : ℝ, 0<D ∧ ∀ q a : ℕ, 0<q → a.Coprime q →
    ∀ Y β : ℝ, 0<Y → |β| *Y^3*q≤1/64 →
      ‖block Y ((a:ℝ)/q+β)‖ ≤ D*(w4 q*Y+(q:ℝ)^(7/8+ε)) := by
  obtain ⟨C,hC,h⟩ := major_estimate hε
  refine ⟨128+C,by positivity,?_⟩
  intro q a hq ha Y β hY hb
  let _ : NeZero q := ⟨hq.ne'⟩
  have hw := w4_nonneg q
  have h₁ := h a ⌊Y⌋₊ (L Y) Y β ha hY (Nat.lt_floor_add_one _).le
    (by rw [ends hY.le];exact Nat.floor_le (by positivity)) hb
  rw [←eq_sum hY.le] at h₁
  have h₂ : 128*w4 q*Y/(1+|β| *Y^4) ≤ 128*w4 q*Y :=
    div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
  have he := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) q) (7/8+ε)
  nlinarith only [h₁,h₂,he,mul_nonneg hC.le (mul_nonneg hw hY.le)]

private theorem cap_sq (w u Y Z : ℝ) :
    ((w*Y+u)*(w*Z+u))^2 ≤ 4*(w^4*(Y*Z)^2+u^2*w^2*(Y^2+Z^2)+u^4) := by
  have hx : (w*Y+u)^2 ≤ 2*((w*Y)^2+u^2) := by nlinarith [sq_nonneg (w*Y-u)]
  have hy : (w*Z+u)^2 ≤ 2*((w*Z)^2+u^2) := by nlinarith [sq_nonneg (w*Z-u)]
  rw [mul_pow]
  exact (mul_le_mul hx hy (sq_nonneg _) (by positivity)).trans_eq (by ring)

/-- The all-denominator cost of the product of two local block bounds.
The last two terms are the costs of one and two rational error factors. -/
theorem double_block_sum {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ Q : ℕ, 2≤Q → ∀ Y Z : ℝ,
      (∑ q ∈ Ico 1 Q,(q:ℝ)^(3/4+ε)*(q.divisors.card:ℝ)*
        ((w4 q*Y+(q:ℝ)^(7/8+ε))*(w4 q*Z+(q:ℝ)^(7/8+ε)))^2) ≤
      K*((Q:ℝ)^(2*ε)*Real.log Q*(Y*Z)^2+(Q:ℝ)^(5/2+5*ε)*(Y^2+Z^2)+(Q:ℝ)^(21/4+6*ε)) := by
  obtain ⟨D,hD,hd⟩ := denominator_weight hε
  obtain ⟨E,hE,he⟩ := weighted_block_errors hε
  refine ⟨4*(D+E),by positivity,?_⟩
  intro Q hQ Y Z
  let A := fun q : ℕ => (q:ℝ)^(3/4+ε)*(q.divisors.card:ℝ)
  let u := fun q : ℕ => (q:ℝ)^(7/8+ε)
  let I := Ico 1 Q
  have ha (q : ℕ) : 0≤A q := by dsimp [A];positivity
  have hmain : (∑ q ∈ I,A q*(w4 q)^4) ≤ D*(Q:ℝ)^(2*ε)*Real.log Q := by
    apply le_trans _ (hd Q hQ)
    apply sum_le_sum
    intro q hq
    have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr (mem_Ico.mp hq).1
    dsimp only [A]
    rw [show (3/4+ε:ℝ)=1+(-1/4+ε) by ring,Real.rpow_add hqr 1 (-1/4+ε),Real.rpow_one]
  have hu (q : ℕ) (j : ℕ) : (u q)^j = (q:ℝ)^((j:ℝ)*(7/8+ε)) := by
    rw [mul_comm (j:ℝ),Real.rpow_mul (Nat.cast_nonneg _),Real.rpow_natCast]
  obtain ⟨h₂,h₄⟩ := he Q hQ
  have h₁ : (∑ q ∈ I,A q*(u q)^2*(w4 q)^2) ≤ E*(Q:ℝ)^(5/2+5*ε) := by
    simpa only [A,hu,Nat.cast_ofNat,I] using h₂
  have h₃ : (∑ q ∈ I,A q*(u q)^4) ≤ E*(Q:ℝ)^(21/4+6*ε) := by
    simpa only [A,hu,Nat.cast_ofNat,I] using h₄
  change (∑ q ∈ I,A q*((w4 q*Y+u q)*(w4 q*Z+u q))^2) ≤ _
  calc
    _ ≤ ∑ q ∈ I,4*(A q*(w4 q)^4*(Y*Z)^2+A q*(u q)^2*(w4 q)^2*(Y^2+Z^2)+A q*(u q)^4) := by
      apply sum_le_sum
      intro q _
      exact (mul_le_mul_of_nonneg_left (cap_sq ..) (ha q)).trans_eq (by ring)
    _ = 4*((∑ q ∈ I,A q*(w4 q)^4)*(Y*Z)^2+(∑ q ∈ I,A q*(u q)^2*(w4 q)^2)*(Y^2+Z^2)+∑ q ∈ I,A q*(u q)^4) := by
      rw [←mul_sum]
      simp only [sum_add_distrib,sum_mul]
    _ ≤ 4*(D*(Q:ℝ)^(2*ε)*Real.log Q*(Y*Z)^2+E*(Q:ℝ)^(5/2+5*ε)*(Y^2+Z^2)+E*(Q:ℝ)^(21/4+6*ε)) := by gcongr
    _ ≤ _ := by
      have hl := Real.log_natCast_nonneg Q
      have hp := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) Q)
      nlinarith only [mul_nonneg hE.le (mul_nonneg (mul_nonneg (hp (2*ε)) hl) (sq_nonneg (Y*Z))),
        mul_nonneg hD (mul_nonneg (hp (5/2+5*ε)) (add_nonneg (sq_nonneg Y) (sq_nonneg Z))),
        mul_nonneg hD (hp (21/4+6*ε))]
end KawadaWooley.QuarticOuterArcs
end
end
