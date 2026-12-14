import Conjectures.TwinPrimes.RefinedChenCount1715218.PrimePack042

noncomputable section
namespace Chen1715.Prime

open Filter Finset ArithmeticFunction
open Goldbach.Dyadic2k.HighModulus
open private Goldbach.Dyadic2k.HighModulus.r3_absMass_divisorPower_totient_sum
  from Conjectures.TwinPrimes.RefinedChenCount1715218.MergePack034

def evenEndpoint (X : ℕ) := X + X % 2

theorem evenEndpoint_even (X : ℕ) : Even (evenEndpoint X) := by
  rw [Nat.even_iff]
  unfold evenEndpoint
  omega

theorem evenEndpoint_bounds (X : ℕ) : X ≤ evenEndpoint X ∧ evenEndpoint X ≤ X+1 := by
  unfold evenEndpoint
  omega

private theorem odd_range_eq (X : ℕ) :
    (Ico 1 (evenEndpoint X)).filter Odd = (range (X+1)).filter Odd := by
  ext n
  simp only [mem_filter,mem_Ico,mem_range,Nat.odd_iff,evenEndpoint]
  omega

def apDifference (X q : ℕ) : ℝ :=
  ∑ n ∈ (range (X+1)).filter (fun n => q ∣ n + 2),
    ((if Odd n then vonMangoldt n else 0) - logPrimeWeight n)

theorem logError_decomp (X q : ℕ) (hq : 0 < q) :
    logError X q = centered (evenEndpoint X) q vonMangoldt +
      (hbNumer (evenEndpoint X) q / q.totient + ((evenEndpoint X : ℝ) - X) / q.totient) -
      apDifference X q := by
  unfold logError logMass centered hbNumer hbKernel apDifference
  simp only [← dvd_shift_iff hq, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
    ← sum_filter, filter_filter, ← sum_mul, div_eq_mul_inv]
  have hfirst : (Ico 1 (evenEndpoint X)).filter (fun n => Odd n ∧ q ∣ n+2) =
      (range (X+1)).filter (fun n => q ∣ n+2 ∧ Odd n) := by
    rw [← filter_filter, odd_range_eq, filter_filter]
    exact filter_congr fun n _ => and_comm
  rw [hfirst]
  ring

private theorem shifted_divisor_weight {n J : ℕ}
    (Q : Finset ℕ) (c : ℕ → ℝ) (hc : ∀ q ∈ Q, |c q| ≤ (J+1:ℝ)*(q.divisors.card:ℝ)^J) :
    (∑ q ∈ Q with q ∣ n + 2, |c q|) ≤ (J+1:ℝ)*((n+2:ℕ).divisors.card:ℝ)^(J+1) := by
  let D := (n+2:ℕ).divisors
  have hd : Q.filter (fun q => q ∣ n+2) ⊆ D := fun q hq =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2, by omega⟩
  calc
    _ ≤ ∑ q ∈ Q with q ∣ n+2, (J+1:ℝ)*((n+2:ℕ).divisors.card:ℝ)^J := by
      refine sum_le_sum fun q hq => (hc _ (mem_filter.mp hq).1).trans ?_
      have hcard := card_le_card (Nat.divisors_subset_of_dvd (by omega : n+2 ≠ 0) (mem_filter.mp hq).2)
      gcongr
    _ ≤ ∑ _q ∈ D, (J+1:ℝ)*((n+2:ℕ).divisors.card:ℝ)^J :=
      sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => by positivity)
    _ = _ := by unfold D; rw [sum_const,nsmul_eq_mul,pow_succ]; ring

private theorem logWeight_le (n : ℕ) : logPrimeWeight n ≤ vonMangoldt n := by
  by_cases hn : n.Prime
  · simp [logPrimeWeight, hn, vonMangoldt_apply_prime hn]
  · simp [logPrimeWeight, hn]

private theorem odd_deletion_mass {X : ℕ} (hX : 1 ≤ X) :
    ∑ n ∈ range (X+1), |(if Odd n then vonMangoldt n else 0) - logPrimeWeight n| ≤
      2*Real.sqrt X*Real.log X + Real.log 2 := by
  have hrow (n : ℕ) : |(if Odd n then vonMangoldt n else 0) - logPrimeWeight n| ≤
      (vonMangoldt n - logPrimeWeight n) + (if n = 2 then Real.log 2 else 0) := by
    by_cases hn : Odd n
    · simp [hn, abs_of_nonneg (sub_nonneg.mpr (logWeight_le n))]
      split <;> simp [Real.log_nonneg]
    by_cases hpr : n.Prime
    · have h₂ : n = 2 := hpr.eq_two_or_odd.resolve_right (fun h => hn (Nat.odd_iff.mpr h))
      subst n
      simp [hn, logPrimeWeight, Nat.prime_two, vonMangoldt_apply_prime Nat.prime_two, abs_of_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
    · simp [hn, hpr, logPrimeWeight]
      split <;> positivity
  refine (sum_le_sum (fun n _ => hrow n)).trans ?_
  rw [sum_add_distrib,sum_sub_distrib]
  have hs : (∑ n ∈ range (X+1), vonMangoldt n) - (∑ n ∈ range (X+1), logPrimeWeight n) =
      Chebyshev.psi X - Chebyshev.theta X := by
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
      Nat.range_succ_eq_Icc_zero, sum_filter]
    rfl
  rw [hs]
  refine add_le_add (Chebyshev.psi_sub_theta_le (by exact_mod_cast hX)) ?_
  rw [sum_ite_eq']
  split <;> simp [Real.log_nonneg]

private theorem deletion_power (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H X : ℕ, 1 ≤ X → X+2 ≤ H → 1 ≤ Real.log H →
      ∀ (Q : Finset ℕ) (c : ℕ → ℝ),
        (∀ q ∈ Q, |c q| ≤ (J+1:ℝ)*(q.divisors.card:ℝ)^J) →
        |weightedError Q c (apDifference X)| ≤ C * (H : ℝ)^(3/4:ℝ) * Real.log H := by
  let B := 4*(J+1)
  have hB : 0 < B := by unfold B; omega
  let K : ℝ := ((B:ℝ)^(2^B:ℕ))^(J+1)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨3*(J+1:ℝ)*K, by positivity, ?_⟩
  intro H X hX hHX hl Q c hc
  have hH : 0 < H := by omega
  have hh : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  let g (n : ℕ) : ℝ := (if Odd n then vonMangoldt n else 0) - logPrimeWeight n
  have he : weightedError Q c (apDifference X) =
      ∑ n ∈ range (X+1), g n * (∑ q ∈ Q with q ∣ n+2,c q) := by
    unfold weightedError apDifference
    simp only [sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    refine sum_congr rfl fun q _ => ?_
    by_cases h : q ∣ n+2 <;> simp [h,g,mul_comm]
  have hcoef (n : ℕ) (hn : n ∈ range (X+1)) :
      |∑ q ∈ Q with q ∣ n+2, c q| ≤ (J+1:ℝ)*K*(H:ℝ)^(1/4:ℝ) := by
    have hnH : n+2 ≤ H := by have := mem_range.mp hn; omega
    have hb := shifted_divisor_weight (n := n) Q c hc
    refine ((abs_sum_le_sum_abs _ _).trans hb).trans ?_
    have ht := card_divisors_le_rpow B (n+2) hB (by omega)
    have hpow : ((n+2:ℕ).divisors.card:ℝ)^(J+1) ≤ K*(H:ℝ)^(1/4:ℝ) := by
      have hcast : (n+2:ℕ) ≤ H := hnH
      calc
        _ ≤ (((B:ℝ)^(2^B:ℕ))*(H:ℝ)^(1/(B:ℝ)))^(J+1) := by
          refine (pow_le_pow_left₀ (by positivity) (ht.trans ?_) _)
          gcongr
        _ = _ := by
          rw [mul_pow, ← Real.rpow_natCast ((H:ℝ)^(1/(B:ℝ))),
            ← Real.rpow_mul (zero_le_one.trans hh)]
          congr 2
          dsimp [B]
          push_cast
          field_simp
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring)
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ range (X+1), |g n| * ((J+1:ℝ)*K*(H:ℝ)^(1/4:ℝ)) := by
      apply sum_le_sum
      intro n hn
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hcoef n hn) (abs_nonneg _)
    _ ≤ (2*Real.sqrt X*Real.log X+Real.log 2)*((J+1:ℝ)*K*(H:ℝ)^(1/4:ℝ)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (odd_deletion_mass hX) (by positivity)
    _ ≤ (3*Real.sqrt H*Real.log H)*((J+1:ℝ)*K*(H:ℝ)^(1/4:ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hXH : (X:ℝ) ≤ H := by exact_mod_cast (show X ≤ H by omega)
      have hlX : Real.log X ≤ Real.log H := Real.log_le_log (by positivity) hXH
      have hsX := Real.sqrt_le_sqrt hXH
      have h₂ : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ H by omega))
      have hs := Real.one_le_sqrt.mpr hh
      have h := mul_le_mul hsX hlX (Real.log_natCast_nonneg _) (Real.sqrt_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right hs (Real.log_natCast_nonneg H)]
    _ = _ := by
      rw [Real.sqrt_eq_rpow, show (3/4:ℝ) = 1/2+1/4 by norm_num,
        Real.rpow_add (zero_lt_one.trans_le hh)]
      ring

private theorem hbNumer_scale :
    ∃ C : ℝ, 0 < C ∧ ∀ {H L q : ℕ}, 2 ≤ L → L ≤ H → Even L → 0 < q → q ≤ H →
      |hbNumer L q| ≤ C * Real.sqrt H * Real.log H^2 := by
  obtain ⟨C,hC,h⟩ := hb_twisted_bound LFunction_eq_zero_re
  refine ⟨16*C, by positivity, ?_⟩
  intro H L q hL hLH hEven hq hqH
  have : NeZero (2*q) := ⟨by positivity⟩
  have hmain := h (2*q) 1 L hL
  rw [← hbNumer_twist hEven, Complex.norm_real, Real.norm_eq_abs, Nat.cast_mul, Nat.cast_ofNat,
    ← mul_assoc (2:ℝ), show (2:ℝ)*2=4 by norm_num] at hmain
  have h₂ : (2:ℝ) ≤ H := by exact_mod_cast hL.trans hLH
  have hLp : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hu : (q:ℝ) ≤ H := by exact_mod_cast hqH
  have hv : (L:ℝ) ≤ H := by exact_mod_cast hLH
  have harg : 4*(q:ℝ)*L ≤ (H:ℝ)^4 := by
    calc
      _ ≤ 4 * (H:ℝ) * H := by gcongr
      _ = 4*(H:ℝ)^2 := by ring
      _ ≤ (H:ℝ)^2 * (H:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  have hl : Real.log (4*(q:ℝ)*L) ≤ 4*Real.log H :=
    (Real.log_le_log (by positivity) harg).trans_eq (by rw [Real.log_pow]; norm_num)
  have h₀ : 0 ≤ Real.log (4*(q:ℝ)*L) := Real.log_nonneg (by nlinarith)
  refine hmain.trans ?_
  calc
    _ ≤ C*Real.sqrt H*(4*Real.log H)^2 := by gcongr
    _ = _ := by ring

private theorem principal_power (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H X : ℕ, 2 ≤ X → X+2 ≤ H → 1 ≤ Real.log H →
      ∀ (Q : Finset ℕ) (c : ℕ → ℝ), ModulusBound H J Q c →
        |weightedError Q c (fun q => hbNumer (evenEndpoint X) q / q.totient +
            ((evenEndpoint X : ℝ)-X)/q.totient)| ≤
          C * Real.sqrt H * (1+Real.log H)^(2+2*2^J) := by
  obtain ⟨C,hC,h⟩ := hbNumer_scale
  refine ⟨(J+1:ℝ)*(C+1), by positivity, ?_⟩
  intro H X hX hHX hlog Q c hb
  let L := evenEndpoint X
  have hXL : X ≤ L := (evenEndpoint_bounds X).1
  have hLH : L ≤ H := by have := (evenEndpoint_bounds X).2; omega
  have hL : 2 ≤ L := hX.trans hXL
  have hHr : (2 : ℝ) ≤ H := by exact_mod_cast (hL.trans hLH)
  have hqH (q : ℕ) (hq : q ∈ Q) : q ≤ H := by
    have h' := (hb.1 q hq).2.trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (H:ℝ))
        (by norm_num : (5815/10000:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
    exact_mod_cast h'
  have hδ : |(L:ℝ)-X| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hXL))]
    have hL' := (evenEndpoint_bounds X).2
    have hh : (L:ℝ) ≤ (X:ℝ)+1 := by exact_mod_cast hL'
    linarith
  have hbound (q : ℕ) (hq : q ∈ Q) :
      |hbNumer L q + ((L:ℝ)-X)| ≤ (C+1) * Real.sqrt H * (1+Real.log H)^2 := by
    have ht := h hL hLH (evenEndpoint_even X) (hb.1 q hq).1.pos (hqH q hq)
    have hup : C*Real.sqrt H*Real.log H^2 ≤ C*Real.sqrt H*(1+Real.log H)^2 := by
      gcongr; linarith
    have hmain : 1 ≤ Real.sqrt H*(1+Real.log H)^2 :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith)) (one_le_pow₀ (by linarith))
    refine (abs_add_le _ _).trans ?_
    have hh := ht.trans hup
    nlinarith only [hh,hδ,hmain]
  have hs : Q ⊆ Ioc 0 H := fun q hq => mem_Ioc.mpr ⟨(hb.1 q hq).1.pos,hqH q hq⟩
  have hsum := (sum_le_sum_of_subset_of_nonneg hs
    (fun q _ _ => show 0 ≤ (q.divisors.card:ℝ)^J / q.totient by positivity)).trans
      (Goldbach.Dyadic2k.HighModulus.r3_absMass_divisorPower_totient_sum (by omega : 0 < H) J)
  unfold weightedError
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let K := (J+1:ℝ)*(C+1)*Real.sqrt H*(1+Real.log H)^2
  calc
    _ ≤ ∑ q ∈ Q, K*((q.divisors.card:ℝ)^J/q.totient) := by
      apply sum_le_sum
      intro q hq
      change |c q * (hbNumer L q / q.totient + ((L:ℝ)-X)/q.totient)| ≤ _
      rw [← add_div,abs_mul,abs_div,abs_of_nonneg (by positivity : 0 ≤ (q.totient:ℝ))]
      refine (mul_le_mul (hb.2 q hq)
        (div_le_div_of_nonneg_right (hbound q hq) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
      unfold K
      ring
    _ ≤ K*(1+Real.log H)^(2*2^J) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by simp [K,pow_add]; ring

private theorem absorb_power_log (N A : ℕ) {C ε γ : ℝ}
    (hC : 0 < C) (hε : 0 < ε) (hγ : γ < 1) :
    ∀ᶠ H : ℝ in atTop,
      C*H^γ*(1+Real.log H)^N ≤ ε*(H/Real.log H^A) := by
  have hs := abl_eventually_logPower_mul_le_rpow (N+A) (C := C*2^N/ε)
    (by positivity) (η := 1-γ) (sub_pos.mpr hγ)
  filter_upwards [hs, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (1:ℝ)] with H h hL hH
  have hl : 0 < Real.log H := Real.log_pos hH
  have h₂ : 1+Real.log H ≤ 2*Real.log H := by linarith
  calc
    _ ≤ C*H^γ*(2*Real.log H)^N := by gcongr
    _ ≤ _ := by
      rw [← mul_div_assoc, le_div_iff₀ (pow_pos hl _)]
      have hp := mul_le_mul_of_nonneg_left h (show 0 ≤ ε*H^γ by positivity)
      convert hp using 1
      · rw [mul_pow]
        field_simp; simp only [pow_add]
      · rw [mul_assoc, ← Real.rpow_add (zero_lt_one.trans hH), add_sub_cancel, Real.rpow_one]

private theorem principal_saving (J A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, 2 ≤ X → X+2 ≤ H →
      ∀ (Q : Finset ℕ) (c : ℕ → ℝ), ModulusBound H J Q c →
        |weightedError Q c (fun q => hbNumer (evenEndpoint X) q / q.totient +
            ((evenEndpoint X : ℝ)-X)/q.totient)| ≤ ε*((H:ℝ)/Real.log H^A) := by
  obtain ⟨C,hC,hp⟩ := principal_power J
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (absorb_power_log (2+2*2^J) A hC hε
      (γ := 1/2) (by norm_num)),
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1]
    with H hs hlog X hX hHX Q c hb
  exact (hp H X hX hHX hlog Q c hb).trans (by simpa only [Real.sqrt_eq_rpow] using hs)

private theorem deletion_saving (J A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, 1 ≤ X → X+2 ≤ H → ∀ (Q : Finset ℕ) (c : ℕ → ℝ),
      (∀ q ∈ Q, |c q| ≤ (J+1:ℝ)*(q.divisors.card:ℝ)^J) →
      |weightedError Q c (apDifference X)| ≤ ε*((H:ℝ)/Real.log H^A) := by
  obtain ⟨C,hC,hd⟩ := deletion_power J
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (absorb_power_log 1 A hC hε (γ := 3/4) (by norm_num)),
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1]
    with H hs hlog X hX hHX Q c hc
  refine (hd H X hX hHX hlog Q c hc).trans ?_
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (show 0 ≤ C*(H:ℝ)^(3/4:ℝ) by positivity)).trans (by simpa only [pow_one] using hs)

 
theorem dyadic_logError_saving {eligible : ℕ → Finset ℕ → (ℕ → ℝ) → Prop}
    (h : TypeII eligible) (A J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ X : ℕ, 2 ≤ X → X+2 ≤ 2^k →
      ∀ (Q : Finset ℕ) (c : ℕ → ℝ), eligible k Q c → ModulusBound (2^k) J Q c →
      |weightedError Q c (logError X)| ≤ ε * (((2^k:ℕ):ℝ)/Real.log ((2^k:ℕ):ℝ)^A) := by
  have he : 0 < ε/3 := by positivity
  have hk : Tendsto (fun k : ℕ => (2 : ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [mangoldtSourceSaving h A J _ he, hk.eventually (principal_saving J A he),
    hk.eventually (deletion_saving J A he)] with k hm hp hd X hX hHX Q c hel hB
  have hL : evenEndpoint X < 2^k := by have := (evenEndpoint_bounds X).2; omega
  have hmain := hm _ hL Q c hel hB
  have hprincipal := hp X hX hHX Q c hB
  have hdelete := hd X (by omega) hHX Q c hB.2
  unfold signedCentered at hmain
  have heq : weightedError Q c (logError X) =
      weightedError Q c (fun q => centered (evenEndpoint X) q vonMangoldt) +
      weightedError Q c (fun q => hbNumer (evenEndpoint X) q / q.totient +
        ((evenEndpoint X:ℝ)-X)/q.totient) - weightedError Q c (apDifference X) := by
    unfold weightedError
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun q hq => by
      rw [logError_decomp X q (hB.1 q hq).1.pos]
      ring
  rw [heq]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add hmain hprincipal)) hdelete).trans_eq (by ring))

def scaleIndex (X : ℕ) : ℕ := Nat.log 2 (X+1) + 1

theorem scaleIndex_bounds {X : ℕ} (hX : 1 ≤ X) :
    X+2 ≤ 2^(scaleIndex X) ∧ 2^(scaleIndex X) ≤ 4*X := by
  have h₁ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X+1)
  have h₂ := Nat.pow_log_le_self 2 (show X+1 ≠ 0 by omega)
  refine ⟨by unfold scaleIndex; omega, ?_⟩
  unfold scaleIndex
  rw [pow_succ]
  omega

theorem scaleIndex_tendsto : Tendsto scaleIndex atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop ((2:ℕ)^k)] with X hX
  have h : k ≤ Nat.log 2 (X+1) :=
    Nat.le_log_of_pow_le (by decide) (hX.trans (by omega))
  unfold scaleIndex
  omega

 
theorem logError_saving {eligible : ℕ → Finset ℕ → (ℕ → ℝ) → Prop}
    (h : TypeII eligible) (A J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (Q : Finset ℕ) (c : ℕ → ℝ),
      eligible (scaleIndex X) Q c → ModulusBound (2^scaleIndex X) J Q c →
      |weightedError Q c (logError X)| ≤ ε * ((X:ℝ)/Real.log X^A) := by
  have he : 0 < ε/4 := by positivity
  filter_upwards [scaleIndex_tendsto.eventually (dyadic_logError_saving h A J he),
    eventually_ge_atTop (2:ℕ)] with X hp hX Q c hel hB
  have h₄ := scaleIndex_bounds (by omega : 1 ≤ X)
  have h := hp X hX h₄.1 Q c hel hB
  have hX' : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlogX := Real.log_pos hX'
  have hXH : (X:ℝ) ≤ ((2^(scaleIndex X):ℕ):ℝ) := by exact_mod_cast (by omega : X ≤ 2^scaleIndex X)
  have hlogH := Real.log_le_log (zero_lt_one.trans hX') hXH
  refine h.trans ?_
  calc
    _ ≤ (ε/4) * ((4*(X:ℝ))/Real.log X^A) := by
      have h₄' : ((2^(scaleIndex X):ℕ):ℝ) ≤ 4*(X:ℝ) := by exact_mod_cast h₄.2
      exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) h₄' (pow_pos hlogX _) (pow_le_pow_left₀ hlogX.le hlogH _)) he.le
    _ = _ := by ring

 
theorem error_saving_of_split {eligible : ℕ → Finset ℕ → (ℕ → ℝ) → Prop} {E : ℕ → ℕ → ℝ}
    (A J : ℕ) {σ ε : ℝ} (hε : 0 < ε)
    (hhigh : ∀ᶠ X : ℕ in atTop, ∀ (Q : Finset ℕ) (c : ℕ → ℝ),
      eligible (scaleIndex X) Q c → ModulusBound (2^scaleIndex X) J Q c →
      |weightedError Q c (E X)| ≤ (ε/2) * ((X:ℝ)/Real.log X^A))
    (hlow : ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ) (w : ℕ → ℝ),
      (∀ q ∈ S, Odd q ∧ (q : ℝ) ≤ (X : ℝ) ^ σ) →
      (∀ q ∈ S, |w q| ≤ (q.divisors.card : ℝ) ^ J) →
      ∑ q ∈ S, |w q| * |E X q| ≤ (X:ℝ)/Real.log X^(A+1)) :
    ∀ᶠ X : ℕ in atTop, ∀ (Q : Finset ℕ) (c : ℕ → ℝ),
      eligible (scaleIndex X) (Q.filter (fun q : ℕ => (X:ℝ)^σ < q)) c →
      ModulusBound (2^scaleIndex X) J Q c →
      |weightedError Q c (E X)| ≤ ε * ((X:ℝ)/Real.log X^A) := by
  classical
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hhigh, hlow,
    ht.eventually_ge_atTop (2*(J+1:ℝ)/ε)]
    with X hHigh hLow hlog Q c hel hb
  let lo := Q.filter fun q : ℕ => (q:ℝ) ≤ (X:ℝ)^σ
  let hi := Q.filter fun q : ℕ => (X:ℝ)^σ < q
  let K : ℝ := J + 1
  have hK : 0 < K := by unfold K; positivity
  have hlog' : 2*K/ε ≤ Real.log X := hlog
  have hlog₀ : 0 < Real.log X := (by positivity : 0 < 2*K/ε).trans_le hlog'
  have hhigh := hHigh hi c hel
    ⟨fun q hq => hb.1 q (mem_filter.mp hq).1,fun q hq => hb.2 q (mem_filter.mp hq).1⟩
  have hlow := hLow lo (fun q => c q/K)
    (fun q hq => ⟨(hb.1 q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩) (by
      intro q hq
      rw [abs_div,abs_of_pos hK,div_le_iff₀ hK,mul_comm]
      exact hb.2 q (mem_filter.mp hq).1)
  have hcoef : |weightedError lo c (E X)| ≤ K*((X:ℝ)/Real.log X^(A+1)) := by
    unfold weightedError
    apply (abs_sum_le_sum_abs _ _).trans
    have hs := mul_le_mul_of_nonneg_left hlow hK.le
    rw [mul_sum] at hs
    convert hs using 1
    apply sum_congr rfl
    intro q _
    rw [abs_mul,abs_div,abs_of_pos hK]
    field_simp
  have hcoeff : K*((X:ℝ)/Real.log X^(A+1)) ≤ (ε/2)*((X:ℝ)/Real.log X^A) := by
    have hh := (div_le_iff₀ hε).mp hlog'
    have hK' : K / Real.log X ≤ ε/2 :=
      (div_le_iff₀ hlog₀).mpr (by nlinarith only [hh])
    calc
      _ = (K / Real.log X) * ((X:ℝ)/Real.log X^A) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK' (by positivity)
  have hsplit : weightedError lo c (E X) + weightedError hi c (E X) =
      weightedError Q c (E X) := by
    simpa only [weightedError,lo,hi,not_le] using
      (sum_filter_add_sum_filter_not Q (fun q : ℕ => (q:ℝ) ≤ (X:ℝ)^σ)
        (fun q => c q*E X q))
  rw [← hsplit]
  exact (abs_add_le _ _).trans ((add_le_add (hcoef.trans hcoeff) hhigh).trans_eq (by ring))

 
theorem logError_saving_of_split {eligible : ℕ → Finset ℕ → (ℕ → ℝ) → Prop}
    (h : TypeII eligible) (A J : ℕ) {σ ε : ℝ} (hσ : σ < 1/2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (Q : Finset ℕ) (c : ℕ → ℝ),
      eligible (scaleIndex X) (Q.filter (fun q : ℕ => (X:ℝ)^σ < q)) c →
      ModulusBound (2^scaleIndex X) J Q c →
      |weightedError Q c (logError X)| ≤ ε * ((X:ℝ)/Real.log X^A) :=
  error_saving_of_split A J hε (logError_saving h A J (half_pos hε))
    (logDistributionBelowHalf (A+1) J hσ)

end Chen1715.Prime
end
