import Conjectures.Goldbach.FrontierMedcoreSiegelBand
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.PrimeArcSum

section
namespace KawadaWooley
open Finset Filter
noncomputable section

def progressionError (A M P : ℝ) : ℝ :=
  M*(2*P)*(Real.log (P/2))^(-A) + 2*(Real.log (2*P))^2 +
    2*Real.sqrt (2*P)*Real.log (2*P) + 1

private theorem classMass_eq (q b N : ℕ) (hb : b < q) :
    WaveSW.classMass (N+1) q b = ∑ n ∈ Icc 0 N, classPrimeLog q b n := by
  unfold WaveSW.classMass
  rw [Nat.range_succ_eq_Icc_zero,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime <;> by_cases ha : n % q = b <;>
    simp [classPrimeLog,WaveSW.primeWeight,Nat.mod_eq_of_lt hb,hp,ha]

theorem class_mass_dyadic (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ P : ℝ in atTop, ∀ q b : ℕ, 0 < q → (q : ℝ) ≤ P →
      (q : ℝ) ≤ (Real.log (P/2))^B → b < q → b.Coprime q →
      ∀ x ∈ Set.Icc P (2*P), ‖(∑ n ∈ Icc 0 ⌊x⌋₊, classPrimeLog q b n) - x/q.totient‖ ≤
        progressionError A M P := by
  obtain ⟨M,hM,x₀,hx₀,hAP⟩ := WaveSW.prime_progression_error A B hA hB
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_ge_atTop (max (2*x₀) 6)] with P hP q b hq hqP hqlog hb hcop x hx
  have hP' := (le_max_right (2*x₀) 6).trans hP
  have hP0 : 0 < P := by linarith
  let N := ⌊x⌋₊
  have hx0 : 0 ≤ x := hP0.le.trans hx.1
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hxN : x < (N : ℝ)+1 := Nat.lt_floor_add_one _
  have hhalf : P/2 ≤ (N : ℝ) := by linarith [hx.1]
  have hN : x₀ ≤ (N : ℝ) := by linarith [(le_max_left (2*x₀) 6).trans hP]
  have hN2 : (N : ℝ) ≤ 2*P := hNx.trans hx.2
  have hL : 0 < Real.log (P/2) := Real.log_pos (by linarith)
  have hLN : Real.log (P/2) ≤ Real.log N := Real.log_le_log (by linarith) hhalf
  have hnu : 1 ≤ N := by exact_mod_cast (hx₀.trans_le hN).le
  have huL := Real.log_le_log (zero_lt_one.trans (hx₀.trans_le hN)) hN2
  have h2L := hL.le.trans (hLN.trans huL)
  have hM' := hAP N q b hN hq (hqlog.trans (Real.rpow_le_rpow hL.le hLN hB.le)) hb hcop
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hround : |(N : ℝ)/q.totient - x/q.totient| ≤ 1 := by
    rw [← sub_div,abs_div,abs_of_nonpos (sub_nonpos.mpr hNx),abs_of_pos (zero_lt_one.trans_le hφ),
      div_le_one (zero_lt_one.trans_le hφ)]
    linarith
  have ht1 : M*N*(Real.log N)^(-A) ≤ M*(2*P)*(Real.log (P/2))^(-A) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hN2 hM.le)
      (Real.rpow_le_rpow_of_nonpos hL hLN (neg_nonpos.mpr hA.le))
      (Real.rpow_nonneg (hL.le.trans hLN) _) (by positivity)
  have ht2 : (Nat.log 2 N : ℝ)*Real.log q ≤ 2*(Real.log (2*P))^2 := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hqL := Real.log_le_log (zero_lt_one.trans_le hq1) (hqP.trans (by linarith : P ≤ 2*P))
    have hc := mul_le_mul ((WaveSW.nat_log_two_le hnu).trans (by linarith : 2*Real.log N ≤ 2*Real.log (2*P)))
      hqL (Real.log_nonneg hq1) (by positivity)
    linarith
  have ht3 : 2*Real.sqrt N*Real.log N ≤ 2*Real.sqrt (2*P)*Real.log (2*P) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN2) (by positivity)) huL
      (hL.le.trans hLN) (by positivity)
  change ‖(∑ n ∈ Icc 0 N, classPrimeLog q b n) - x/q.totient‖ ≤ _
  rw [← classMass_eq q b N hb,Real.norm_eq_abs]
  unfold progressionError
  linarith only [abs_sub_le (WaveSW.classMass (N+1) q b) ((N : ℝ)/q.totient) (x/q.totient),
    hM',hround,ht1,ht2,ht3]

theorem dyadic_prime_arc_approximation (m : ℕ) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ P : ℝ in atTop, ∀ q a : ℕ, 0 < q → (q : ℝ) ≤ P →
      (q : ℝ) ≤ (Real.log (P/2))^B → ∀ β : ℝ,
      ‖(∑ n ∈ primeDyadic P, oscillation m ((a : ℝ)/q + β) n) -
        KawadaGauss.unitGauss (m+1) q a / (q.totient : ℂ) * modelIntegral m P β‖ ≤
      (q : ℝ) * (progressionError A M P * (3 + 2*Real.pi*|β| * (m+1 : ℝ)*(2*P)^m*P)) := by
  obtain ⟨M,hM,hh⟩ := class_mass_dyadic A B hA hB
  refine ⟨M,hM,?_⟩
  filter_upwards [hh,eventually_ge_atTop (max 6 (Real.exp 1))] with P hp hP q a hq hqP hqB β
  have hP6 := (le_max_left 6 (Real.exp 1)).trans hP
  have hp1 : 1 < P := by linarith
  have hlog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le (by linarith)).mpr ((le_max_right 6 _).trans hP)
  have hL : 0 < Real.log (P/2) := Real.log_pos (by linarith)
  have h2L : 0 ≤ Real.log (2*P) := Real.log_nonneg (by linarith)
  apply sum_prime_arc_error m q a P β _ hq hqP
  · unfold progressionError
    positivity
  · intro r hr hcop
    exact class_sum_from_prefix m q r P β _ hp1 hlog (hp q r hq hqP hqB hr hcop)

end
end KawadaWooley
end

section
namespace KawadaWooley
open Filter Finset
noncomputable section

theorem eventual_log_power_le_sqrt (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^k ≤ Real.sqrt x := by
  have hh := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0:ℝ)<1/2)).bound zero_lt_one
  filter_upwards [hh,eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  change ‖(Real.log x)^(k : ℝ)‖ ≤ 1 * ‖x^(1/2 : ℝ)‖ at hx
  rw [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx1) k),
    one_mul,Real.norm_of_nonneg (Real.rpow_nonneg hx0 _),← Real.sqrt_eq_rpow] at hx
  exact hx

private theorem shifted_logs {P : ℝ} (hP : 4 ≤ P) :
    Real.log P ≤ 2*Real.log (P/2) ∧ Real.log (2*P) ≤ 2*Real.log P := by
  have hp0 : 0 < P := by linarith
  have hL := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (show 2^2 ≤ P by linarith)
  rw [Real.log_pow] at hL
  norm_num at hL
  rw [Real.log_div hp0.ne' (by norm_num),Real.log_mul (by norm_num) hp0.ne']
  constructor <;> linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]

/-- For any requested logarithmic saving the unweighted residue-class error
has that saving on its dyadic interval. -/
theorem eventual_progressionError (k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ P : ℝ in atTop, progressionError k M P * (Real.log P)^k ≤
      (2^(k+1)*M + 17)*P := by
  filter_upwards [eventual_log_power_le_sqrt (k+2),eventually_ge_atTop (4 : ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with P hslow hP hlog
  let L := Real.log P
  have hp0 : 0 < P := by linarith
  have hl : 1 ≤ L := hlog
  have hl0 : 0 ≤ L := zero_le_one.trans hl
  have hroot : Real.sqrt P ≤ P := (Real.sqrt_le_iff).mpr ⟨hp0.le,by nlinarith⟩
  have hs2 : Real.sqrt (2*P) ≤ 2 * Real.sqrt P := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩) (Real.sqrt_nonneg _)
  have hshift := shifted_logs hP
  have hlog2P : 0 ≤ Real.log (2*P) := Real.log_nonneg (by linarith)
  have hhalf : 0 < Real.log (P/2) := Real.log_pos (by linarith)
  have hLP : L^k ≤ Real.sqrt P :=
    (pow_le_pow_right₀ hl (by omega : k ≤ k+2)).trans hslow
  have hLP' : L^(k+1) ≤ Real.sqrt P :=
    (pow_le_pow_right₀ hl (by omega : k+1 ≤ k+2)).trans hslow
  have h1 : ((Real.log (P/2))^(-(k:ℝ)))*L^k ≤ 2^k := by
    rw [Real.rpow_neg hhalf.le, Real.rpow_natCast,← div_eq_inv_mul, div_le_iff₀ (pow_pos hhalf _),← mul_pow]
    exact pow_le_pow_left₀ hl0 hshift.1 _
  have h2 : (Real.log (2*P))^2 * L^k ≤ 4*P := by
    calc
      _ ≤ (2*L)^2 * L^k := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hlog2P hshift.2 _) (pow_nonneg hl0 _)
      _ = 4*L^(k+2) := by ring
      _ ≤ 4*P := by linarith [hslow.trans hroot]
  have h3 : (Real.sqrt (2*P)*Real.log (2*P))*L^k ≤ 4*P := by
    calc
      _ ≤ ((2*Real.sqrt P)*(2*L))*L^k := mul_le_mul_of_nonneg_right
        (mul_le_mul hs2 hshift.2 hlog2P (by positivity)) (pow_nonneg hl0 _)
      _ = 4*(Real.sqrt P*L^(k+1)) := by ring
      _ ≤ 4*(Real.sqrt P*Real.sqrt P) := by gcongr
      _ = 4*P := by rw [Real.mul_self_sqrt hp0.le]
  have hmain := mul_le_mul_of_nonneg_left h1 (show 0 ≤ M*(2*P) by positivity)
  unfold progressionError
  change (_ + _ + _ + 1)*L^k ≤ _
  rw [pow_succ (2 : ℝ) k]
  linarith only [hmain,h2,h3,hLP.trans hroot]

theorem polylog_prime_arc (m b d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop, ∀ q a : ℕ, 0 < q → (q : ℝ) ≤ (Real.log P)^b →
      ∀ β : ℝ, |β| * P^(m+1) ≤ (Real.log P)^b →
      ‖(∑ n ∈ primeDyadic P, oscillation m ((a : ℝ)/q + β) n) -
        KawadaGauss.unitGauss (m+1) q a / (q.totient : ℂ) * modelIntegral m P β‖ * (Real.log P)^d ≤ C*P := by
  let k := b+b+d+1
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by dsimp [k]; omega)
  obtain ⟨M,hM,hAP⟩ := dyadic_prime_arc_approximation m k (b+1 : ℕ) hk (by positivity)
  let K : ℝ := 2*Real.pi*(m+1 : ℝ)*2^m
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨(3+K)*(2^(k+1)*M+17),by positivity,?_⟩
  filter_upwards [hAP,eventual_progressionError k hM.le,eventual_log_power_le_sqrt b,
    eventually_ge_atTop (4 : ℝ), Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (max 1 (2*2^(b:ℕ))))] with P hAP hE hb hP hL q a hq hqL β hβ
  let L := Real.log P
  have h1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 := zero_le_one.trans h1
  have hP0 : 0 < P := by linarith
  have hqP : (q : ℝ) ≤ P := (hqL.trans hb).trans ((Real.sqrt_le_iff).mpr ⟨hP0.le,by nlinarith⟩)
  have hhl : 0 < Real.log (P/2) := Real.log_pos (by linarith)
  have hhalf := (shifted_logs hP).1
  have ha2 : (2 : ℝ)^b ≤ Real.log (P/2) := by linarith [(le_max_right 1 (2*(2:ℝ)^b)).trans hL]
  have hqB : (q : ℝ) ≤ (Real.log (P/2))^((b+1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast,pow_succ]
    calc
      _ ≤ L^b := hqL
      _ ≤ (2*Real.log (P/2))^b := pow_le_pow_left₀ hL0 hhalf _
      _ ≤ _ := by rw [mul_pow,mul_comm]; exact mul_le_mul_of_nonneg_left ha2 (pow_nonneg hhl.le _)
  have herr := hAP q a hq hqP hqB β
  have he0 : 0 ≤ progressionError k M P := by
    have h2 : 0 ≤ Real.log (2*P) := Real.log_nonneg (by linarith)
    unfold progressionError
    positivity
  have hf : 3+2*Real.pi*|β| * (m+1 : ℝ)*(2*P)^m*P ≤ (3+K)*L^b := by
    have h' := mul_le_mul_of_nonneg_left hβ hK.le
    have h3 := one_le_pow₀ (n := b) h1
    dsimp [K,L] at *
    rw [mul_pow]
    rw [pow_succ] at h'
    linarith
  have hs := mul_le_mul_of_nonneg_right
    (herr.trans (mul_le_mul hqL (mul_le_mul_of_nonneg_left hf he0) (by positivity) (pow_nonneg hL0 _)))
    (pow_nonneg hL0 d)
  calc
    _ ≤ L^b * (progressionError k M P * ((3+K)*L^b)) * L^d := hs
    _ = (3+K) * (progressionError k M P * L^(b+b+d)) := by rw [pow_add,pow_add]; ring
    _ ≤ (3+K) * (progressionError k M P * L^k) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by dsimp [k]; omega)) he0
    _ ≤ _ := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hE (show 0 ≤ 3+K by positivity)

end
end KawadaWooley
end
