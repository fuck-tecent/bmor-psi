import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.LogEstimates
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMoments
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticInversion

section
namespace KawadaPrimeWindow
open Finset Filter MeasureTheory KawadaWooley KawadaGauss
noncomputable section

/-- A quintic semiprime row permits a variable lower cutoff inside its dyadic block. -/
def primes (A B : ℝ) := (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime

def model (m : ℕ) (A B β : ℝ) := ∫ x in A..B, logPhase m β x

def rowClass (m q a : ℕ) (A B β : ℝ) := ∑ n ∈ (primes A B).filter
    (fun n => n % q = a % q), KawadaWooley.oscillation m β n

private def oscillationDeriv (m : ℕ) (β x : ℝ) : ℂ :=
  2*(Real.pi : ℂ)*Complex.I*(β : ℂ)*(m+1 : ℂ)*(x : ℂ)^m * KawadaWooley.oscillation m β x

private theorem oscillation_deriv (m : ℕ) (β x : ℝ) :
    HasDerivAt (KawadaWooley.oscillation m β) (oscillationDeriv m β x) x := by
  have hd := ((hasDerivAt_pow (m+1) x).const_mul β).ofReal_comp
  have h := (hd.const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp
  convert h using 1
  · rfl
  · simp [KawadaWooley.oscillation,oscillationDeriv,phase]
    ring

private def logPhaseDeriv (m : ℕ) (β x : ℝ) : ℂ :=
  oscillationDeriv m β x / (Real.log x : ℂ) -
    KawadaWooley.oscillation m β x * (x : ℂ)⁻¹ / (Real.log x : ℂ)^2

private theorem logPhase_deriv (m : ℕ) (β : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (logPhase m β) (logPhaseDeriv m β x) x := by
  have hlog := (Real.hasDerivAt_log ((show 0 < x by linarith).ne')).ofReal_comp
  have hne : (Real.log x : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hx).ne'
  have h := (oscillation_deriv m β x).div hlog hne
  convert h using 1
  · rfl
  · unfold logPhaseDeriv
    push_cast
    field_simp

private theorem norm_oscillation (m : ℕ) (β x : ℝ) : ‖KawadaWooley.oscillation m β x‖=1 := by
  have hh (y : ℝ) : ‖phase y‖ = 1 := by simp [phase,Complex.norm_exp]
  exact hh _

private theorem variation (m : ℕ) {P A B E β : ℝ} (hA : P ≤ A) (hAB : A ≤ B) (hB : B ≤ 2*P) (hP : 1 < P) (hlogP : 1 ≤ Real.log P)
    (w : ℕ → ℂ) (d : ℂ)
    (herr : ∀ x ∈ Set.Icc P (2*P), ‖(∑ n ∈ Icc 0 ⌊x⌋₊, w n) - d*x‖ ≤ E) :
    ‖(∑ n ∈ Ioc ⌊A⌋₊ ⌊B⌋₊, logPhase m β n * w n) -
      d * ∫ x in A..B, logPhase m β x‖ ≤
        E*(3 + 2*Real.pi*|β| * (m+1 : ℝ)*(2*P)^m*P) := by
  have hp : 0 < P := by linarith
  let C := 2*Real.pi*|β| * (m+1 : ℝ)*(2*P)^m
  have hlog (x : ℝ) (hx : x ∈ Set.Icc P (2*P)) : 1 ≤ Real.log x :=
    hlogP.trans (Real.log_le_log hp hx.1)
  have hne (x : ℝ) (hx : x ∈ Set.Icc P (2*P)) : (Real.log x : ℂ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (hlog x hx)).ne'
  have hoContinuous : Continuous (KawadaWooley.oscillation m β) := by unfold KawadaWooley.oscillation phase; fun_prop
  have hdContinuous : Continuous (oscillationDeriv m β) := by unfold oscillationDeriv; fun_prop
  have hlContinuous : ContinuousOn (fun x : ℝ => (Real.log x : ℂ)) (Set.Icc P (2*P)) := by
    apply Complex.continuous_ofReal.comp_continuousOn
    exact Real.continuousOn_log.mono (fun x hx => (hp.trans_le hx.1).ne')
  have hg : ContinuousOn (logPhaseDeriv m β) (Set.Icc P (2*P)) := by
    unfold logPhaseDeriv
    apply (hdContinuous.continuousOn.div hlContinuous hne).sub
    apply ContinuousOn.div _ (hlContinuous.pow 2) (fun x hx => pow_ne_zero _ (hne x hx))
    apply hoContinuous.continuousOn.mul
    exact Complex.continuous_ofReal.continuousOn.inv₀ (fun x hx => by exact_mod_cast (hp.trans_le hx.1).ne')
  have hf (x : ℝ) (hx : x ∈ Set.Icc P (2*P)) : ‖logPhase m β x‖ ≤ 1 := by
    rw [logPhase,norm_div,norm_oscillation,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans (hlog x hx))]
    exact (div_le_one (zero_lt_one.trans_le (hlog x hx))).mpr (hlog x hx)
  have hK (x : ℝ) (hx : x ∈ Set.Icc P (2*P)) : ‖logPhaseDeriv m β x‖ ≤ C + P⁻¹ := by
    have hx0 := hp.trans_le hx.1
    have hlog' := hlog x hx
    have hlog0 := zero_lt_one.trans_le hlog'
    apply (norm_sub_le _ _).trans
    simp only [oscillationDeriv,norm_div,norm_mul,norm_pow,norm_inv,norm_oscillation,
      Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos hx0,
      abs_of_pos hlog0,mul_one,one_mul,show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hm : ‖(m+1 : ℂ)‖ = (m+1 : ℝ) := by
      rw [← Nat.cast_add_one,Complex.norm_natCast]; push_cast; rfl
    rw [hm]
    apply add_le_add
    · apply (div_le_self (by positivity) hlog').trans
      dsimp [C]
      gcongr
      exact hx.2
    · exact (div_le_self (by positivity) (one_le_pow₀ hlog')).trans
        (inv_anti₀ hp hx.1)

  have hsub : Set.Icc A B ⊆ Set.Icc P (2*P) := Set.Icc_subset_Icc hA hB
  have h := dyadic_abel_error (hp.le.trans hA) hAB w d (logPhase m β) (logPhaseDeriv m β)
    (fun x hx => logPhase_deriv m β (hP.trans_le (hsub hx).1)) (hg.mono hsub)
    (fun x hx => hf x (hsub hx)) (fun x hx => hK x (hsub hx)) (fun x hx => herr x (hsub hx))
  apply h.trans
  have hE := (norm_nonneg _).trans (herr A ⟨hA,hAB.trans hB⟩)
  apply mul_le_mul_of_nonneg_left _ hE
  have hc : 0 ≤ C+P⁻¹ := by dsimp [C]; positivity
  have hlen : B-A ≤ P := by linarith
  apply (add_le_add (le_refl (2*1)) (mul_le_mul_of_nonneg_left hlen hc)).trans_eq
  dsimp [C]
  field_simp
  ring

private theorem class_bound (m q a : ℕ) (P A B β E : ℝ) (hA : P ≤ A) (hAB : A ≤ B) (hB : B ≤ 2*P) (hp1 : 1 < P) (hlog : 1 ≤ Real.log P)
    (hclass : ∀ x ∈ Set.Icc P (2*P), ‖(∑ n ∈ Icc 0 ⌊x⌋₊, classPrimeLog q a n) - x/q.totient‖ ≤ E) :
    ‖rowClass m q a A B β - (q.totient : ℂ)⁻¹ * model m A B β‖ ≤
      E*(3 + 2*Real.pi*|β| * (m+1 : ℝ)*(2*P)^m*P) := by
  let w (n : ℕ) : ℂ := (classPrimeLog q a n : ℂ)
  have hsum : rowClass m q a A B β = ∑ n ∈ Ioc ⌊A⌋₊ ⌊B⌋₊, logPhase m β n * w n := by
    unfold rowClass primes
    rw [filter_filter,sum_filter]
    apply sum_congr rfl
    intro n hn
    have hn1 : (1 : ℝ) < n := (hp1.trans_le hA).trans ((Nat.floor_lt (by linarith)).mp (mem_Ioc.mp hn).1)
    have hn0 : (Real.log n : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hn1).ne'
    by_cases h : n.Prime ∧ n % q = a % q
    · simp only [w,classPrimeLog,logPhase,if_pos h]
      exact (div_mul_cancel₀ _ hn0).symm
    · simp [w,classPrimeLog,h]
  rw [hsum,model]
  apply variation m hA hAB hB hp1 hlog w _
  intro x hx
  have he : (∑ n ∈ Icc 0 ⌊x⌋₊, w n) - (q.totient : ℂ)⁻¹*x =
      ((↑((∑ n ∈ Icc 0 ⌊x⌋₊, classPrimeLog q a n) - x/q.totient) : ℂ)) := by
    push_cast
    dsimp [w]
    ring
  rw [he,Complex.norm_real]
  exact hclass x hx

private theorem oscillation_split (m q a n r : ℕ) (hq : 0 < q)
    (hr : n % q = r % q) (β : ℝ) :
    KawadaWooley.oscillation m ((a : ℝ)/q + β) n =
      KawadaWooley.oscillation m ((a : ℝ)/q) r * KawadaWooley.oscillation m β n := by
  have : NeZero q := ⟨hq.ne'⟩
  have hc : (n : ZMod q) = r := (ZMod.natCast_eq_natCast_iff ..).mpr hr
  have he (x : ℕ) : KawadaWooley.oscillation m ((a : ℝ)/q) x =
      ZMod.stdAddChar ((a : ZMod q)*(x : ZMod q)^(m+1)) := by
    have h := stdAddChar_eq_phase (q := q) ((a : ℤ)*(x : ℤ)^(m+1))
    push_cast at h
    rw [h]
    unfold KawadaWooley.oscillation
    congr 1
    ring
  have hsplit : KawadaWooley.oscillation m ((a : ℝ)/q + β) n =
      KawadaWooley.oscillation m ((a : ℝ)/q) n * KawadaWooley.oscillation m β n := by
    unfold KawadaWooley.oscillation phase
    rw [add_mul,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [hsplit,he,he,hc]

/-- For moduli at most the lower endpoint only reduced residue classes occur. -/
private theorem decomposition (m q a : ℕ) (P B β : ℝ) (hq : 0 < q) (hP : q ≤ P) :
    (∑ n ∈ primes P B, KawadaWooley.oscillation m ((a : ℝ)/q + β) n) =
      ∑ r ∈ (range q).filter (fun r => Nat.Coprime r q),
        KawadaWooley.oscillation m ((a : ℝ)/q) r * rowClass m q r P B β := by
  have hmap : ∀ n ∈ primes P B, n % q ∈ (range q).filter (fun r => Nat.Coprime r q) := by
    intro n hn
    obtain ⟨hn,hprime⟩ := mem_filter.mp hn
    have hp : P < n := (Nat.floor_lt ((Nat.cast_nonneg q).trans hP)).mp (mem_Ioc.mp hn).1
    have hqn : q < n := by exact_mod_cast hP.trans_lt hp
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),?_⟩
    have hc : n.Coprime q := hprime.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd hq h).not_gt hqn)
    change Nat.gcd (n % q) q = 1
    rw [← Nat.gcd_rec]
    exact hc.symm
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun r hr => ?_
  have hrq := mem_range.mp (mem_filter.mp hr).1
  unfold rowClass
  rw [Nat.mod_eq_of_lt hrq,mul_sum]
  exact sum_congr rfl fun n hn => oscillation_split m q a n r hq
    ((mem_filter.mp hn).2.trans (Nat.mod_eq_of_lt hrq).symm) β

private theorem sum_bound (m q a : ℕ) (P B β E : ℝ) (hq : 0 < q) (hP : q ≤ P) (hE : 0 ≤ E)
    (h : ∀ r < q, Nat.Coprime r q →
      ‖rowClass m q r P B β - (q.totient : ℂ)⁻¹ * model m P B β‖ ≤ E) :
    ‖(∑ n ∈ primes P B, KawadaWooley.oscillation m ((a : ℝ)/q + β) n) -
      unitGauss (m+1) q a / (q.totient : ℂ) * model m P B β‖ ≤ (q : ℝ)*E := by
  let T := (range q).filter (fun r => Nat.Coprime r q)
  let f (r : ℕ) := KawadaWooley.oscillation m ((a : ℝ)/q) r
  let I := (q.totient : ℂ)⁻¹ * model m P B β
  have he : unitGauss (m+1) q a / (q.totient : ℂ) * model m P B β = ∑ r ∈ T, f r * I := by
    change (∑ r ∈ T, f r) / _ * _ = _
    rw [← sum_mul]
    simp [I,div_eq_mul_inv,mul_assoc]
  rw [decomposition m q a P B β hq hP,he]
  change ‖(∑ r ∈ T, f r * rowClass m q r P B β) - (∑ r ∈ T, f r * I)‖ ≤ _
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ T, E := by
      apply sum_le_sum
      intro r hr
      have hf : ‖f r‖ = 1 := (show ∀ y : ℝ, ‖phase y‖ = 1 from fun y => by simp [phase,Complex.norm_exp]) _
      rw [← mul_sub,norm_mul,hf,one_mul]
      exact h r (mem_range.mp (mem_filter.mp hr).1) (mem_filter.mp hr).2
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hE
      exact_mod_cast (card_filter_le _ _).trans (card_range q).le

theorem window_prime_arc_approximation (m : ℕ) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ P : ℝ in atTop, ∀ q a : ℕ, 0 < q → (q : ℝ) ≤ P →
      (q : ℝ) ≤ (Real.log (P/2))^B → ∀ β U V : ℝ, P ≤ U → U ≤ V → V ≤ 2*P →
      ‖(∑ n ∈ primes U V, KawadaWooley.oscillation m ((a : ℝ)/q + β) n) -
        KawadaGauss.unitGauss (m+1) q a / (q.totient : ℂ) * model m U V β‖ ≤
      (q : ℝ) * (progressionError A M P * (3 + 2*Real.pi*|β| * (m+1 : ℝ)*(2*P)^m*P)) := by
  obtain ⟨M,hM,hh⟩ := class_mass_dyadic A B hA hB
  refine ⟨M,hM,?_⟩
  filter_upwards [hh,eventually_ge_atTop (max 6 (Real.exp 1))] with P hp hP q a hq hqP hqB β U V hU hUV hV
  have hP6 := (le_max_left 6 (Real.exp 1)).trans hP
  have hp1 : 1 < P := by linarith
  have hlog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le (by linarith)).mpr ((le_max_right 6 _).trans hP)
  have hL : 0 < Real.log (P/2) := Real.log_pos (by linarith)
  have h2L : 0 ≤ Real.log (2*P) := Real.log_nonneg (by linarith)
  apply sum_bound m q a U V β _ hq (hqP.trans hU)
  · unfold progressionError
    positivity
  · intro r hr hcop
    exact class_bound m q r P U V β _ hU hUV hV hp1 hlog (hp q r hq hqP hqB hr hcop)

private theorem shifted_logs {P : ℝ} (hP : 4 ≤ P) :
    Real.log P ≤ 2*Real.log (P/2) ∧ Real.log (2*P) ≤ 2*Real.log P := by
  have hp0 : 0 < P := by linarith
  have hL := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (show 2^2 ≤ P by linarith)
  rw [Real.log_pow] at hL
  norm_num at hL
  rw [Real.log_div hp0.ne' (by norm_num),Real.log_mul (by norm_num) hp0.ne']
  constructor <;> linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]

theorem polylog_prime_window (m b d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop, ∀ q a : ℕ, 0 < q → (q : ℝ) ≤ (Real.log P)^b →
      ∀ β U V : ℝ, P ≤ U → U ≤ V → V ≤ 2*P → |β| * P^(m+1) ≤ (Real.log P)^b →
      ‖(∑ n ∈ primes U V, KawadaWooley.oscillation m ((a : ℝ)/q + β) n) -
        KawadaGauss.unitGauss (m+1) q a / (q.totient : ℂ) * model m U V β‖ * (Real.log P)^d ≤ C*P := by
  let k := b+b+d+1
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by dsimp [k]; omega)
  obtain ⟨M,hM,hAP⟩ := window_prime_arc_approximation m k (b+1 : ℕ) hk (by positivity)
  let K : ℝ := 2*Real.pi*(m+1 : ℝ)*2^m
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨(3+K)*(2^(k+1)*M+17),by positivity,?_⟩
  filter_upwards [hAP,eventual_progressionError k hM.le,eventual_log_power_le_sqrt b,
    eventually_ge_atTop (4 : ℝ), Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (max 1 (2*2^(b:ℕ))))] with P hAP hE hb hP hL q a hq hqL β U V hU hUV hV hβ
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
  have herr := hAP q a hq hqP hqB β U V hU hUV hV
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
end KawadaPrimeWindow
end

section
namespace KawadaQuinticRows
open Filter Finset KawadaPrimeWindow KawadaWooley KawadaGauss
open KawadaQuinticIntegral KawadaQuinticInversion KawadaQuinticMoments
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.ExponentialSums
noncomputable section

def gauss (q a : ℕ) : ℂ := unitGauss 5 q a/(q.totient:ℂ)

/-- A uniform quintic version of (7.11) valid on every subinterval of a
dyadic row, also when the row size depends on the smaller prime. -/
theorem scaled_window (b d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop, ∀ R U V : ℝ, P^(1/5:ℝ) ≤ R →
      R ≤ U → U ≤ V → V ≤ 2*R → ∀ q a : ℕ, 0 < q → (q:ℝ) ≤ (Real.log P)^b →
      ∀ β : ℝ, |β| *R^5 ≤ (Real.log P)^b →
      ‖(∑ p ∈ primes U V, KawadaWooley.oscillation 4 ((a:ℝ)/q+β) p) -
        gauss q a * KawadaPrimeWindow.model 4 U V β‖ ≤ C*R/(Real.log P)^d := by
  obtain ⟨C,hC,h⟩ := polylog_prime_window 4 (b+1) d
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.1 h
  refine ⟨5^d*C,by positivity,?_⟩
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).eventually
      (eventually_ge_atTop R₀),eventually_gt_atTop (1:ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (5*5^b:ℝ))] with
      P hR₀' hp hbig R U V hR hU hUV hV q a hq hqL β hβ
  have hp0 := zero_lt_one.trans hp
  have hl := Real.log_pos hp
  have hR0 := (Real.rpow_pos_of_pos hp0 (1/5:ℝ)).trans_le hR
  have hcmp : Real.log P ≤ 5*Real.log R := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hp0 (1/5:ℝ)) hR
    rw [Real.log_rpow hp0] at hh
    linarith
  have hlR : 0 < Real.log R := by linarith
  have hpow : (Real.log P)^b ≤ (Real.log R)^(b+1) := by
    apply (pow_le_pow_left₀ hl.le hcmp b).trans
    rw [mul_pow,pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith : 5^b ≤ Real.log R) (pow_nonneg hlR.le _)
  have happ := hR₀ R (hR₀'.trans hR) q a hq (hqL.trans hpow) β U V hU hUV hV (hβ.trans hpow)
  let E := ‖(∑ p ∈ primes U V, KawadaWooley.oscillation 4 ((a:ℝ)/q+β) p) -
    gauss q a*KawadaPrimeWindow.model 4 U V β‖
  change E*(Real.log R)^d ≤ C*R at happ
  apply (le_div_iff₀ (pow_pos hl _)).mpr
  have hpows := pow_le_pow_left₀ hl.le hcmp d
  rw [mul_pow] at hpows
  calc E*(Real.log P)^d ≤ E*(5^d*(Real.log R)^d) := mul_le_mul_of_nonneg_left hpows (norm_nonneg _)
       _ = 5^d*(E*(Real.log R)^d) := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left happ (by positivity)).trans_eq (by ring)

private theorem gauss_phase_eq_e (x : ℝ) : KawadaGauss.phase x = AnalyticNumberTheory.AdditiveNumberTheory.e x := by
  unfold KawadaGauss.phase AnalyticNumberTheory.AdditiveNumberTheory.e
  congr 1
  ring

theorem kernel_eq (b x : ℝ) : KawadaQuinticInversion.phase b (x^5) = KawadaWooley.oscillation 4 b x := by
  simp only [KawadaQuinticInversion.phase,Real.fourierChar_apply,KawadaWooley.oscillation,gauss_phase_eq_e,AnalyticNumberTheory.AdditiveNumberTheory.e]
  push_cast
  congr 1
  ring

theorem fifth_eq (A : Finset ℕ) (x : ℝ) :
    fifth A x = ∑ p ∈ A, KawadaWooley.oscillation 4 x p := by
  simp only [fifth,genExpSum,KawadaWooley.oscillation,gauss_phase_eq_e,one_mul,Int.cast_pow,Int.cast_natCast]

theorem dyadic_eq (R b : ℝ) : dyadicIntegral R b = KawadaPrimeWindow.model 4 R (2*R) b := by
  unfold dyadicIntegral KawadaPrimeWindow.model logPhase
  exact intervalIntegral.integral_congr (fun x _ => congrArg (fun t : ℂ => t/(Real.log x:ℂ)) (kernel_eq b x))

/-- Equation (7.12) simultaneously for every one of the twenty prime variables. -/
theorem prime_blocks (b d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop, ∀ i : Fin 20, ∀ q a : ℕ, 0 < q →
      (q:ℝ) ≤ (Real.log P)^b → ∀ β : ℝ, |β| ≤ (Real.log P)^b/P^5 →
      ‖fifth (primeDyadic (scales P i)) ((a:ℝ)/q+β) -
        gauss q a*dyadicIntegral (scales P i) β‖ ≤ C*scales P i/(Real.log P)^d := by
  obtain ⟨C,hC,hh⟩ := scaled_window b d
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,eventually_ge_atTop (32:ℝ)] with P h hP i q a hq hqL β hβ
  let R := scales P i
  obtain ⟨hlo,hhi⟩ := sieve_scale_bounds hP i
  have hlow : P^(1/5:ℝ) ≤ R := Real.rpow_le_rpow_of_exponent_le (by linarith) (exponent_bounds i).1
  have h₁ : |β| *R^5 ≤ (Real.log P)^b :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ scales P i) hhi 5) (abs_nonneg β)).trans
      ((le_div_iff₀ (by positivity : (0:ℝ)<P^5)).mp hβ)
  rw [fifth_eq,dyadic_eq]
  exact h R R (2*R) hlow le_rfl (by dsimp [R]; linarith) le_rfl q a hq hqL β h₁

/-- Multiplication by a unit permutes every complete fifth-power sum. -/
theorem gauss_mul_unit {q : ℕ} (hq : 0 < q) (a m : ℕ) (hm : m.Coprime q) :
    gauss q (a*m^5) = gauss q a := by
  letI : NeZero q := ⟨hq.ne'⟩
  let u := ZMod.unitOfCoprime m hm
  unfold gauss
  rw [unitGauss_eq_char,unitGauss_eq_char]
  apply congrArg (fun z : ℂ => z/(q.totient:ℂ))
  unfold unitGaussChar
  push_cast
  have hh (r : (ZMod q)ˣ) : (a:ZMod q)*(m:ZMod q)^5*(r:ZMod q)^5 =
      (a:ZMod q)*((u*r:(ZMod q)ˣ):ZMod q)^5 := by
    simp [u,mul_pow,mul_assoc]
  simp_rw [hh]
  exact Equiv.sum_comp (Equiv.mulLeft u) (fun r : (ZMod q)ˣ => ZMod.stdAddChar ((a:ZMod q)*(r:ZMod q)^5))

end
end KawadaQuinticRows
end
