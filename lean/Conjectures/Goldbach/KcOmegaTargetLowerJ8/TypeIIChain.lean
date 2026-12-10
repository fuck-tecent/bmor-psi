import Conjectures.Goldbach.KcOmegaTargetLowerJ8.Bands
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2Assembly

/-!
Uniform Type II bilinear remainder bound for every 7-chain `s ∈ Chains7 N`
in `L-goldbach-kc-omega-target-lower-j8`.
-/

namespace KcOmegaLowerJ8

open Finset Filter ArithmeticFunction KcThm26 Complex
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section

def sharpCut (N : ℕ) : ℝ := Real.exp ((Real.log (N : ℝ)) ^ (99 / 100 : ℝ))
def Ucut (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (3 / 50 : ℝ)⌋₊
def Vcut (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊
def sevenTwistVal : ℝ := 8747 / 25

def supported (N a b n : ℕ) : Prop :=
  a < n ∧ n ≤ b ∧ n.Coprime N ∧ ∀ p ∈ n.primeFactors, sharpCut N < (p : ℝ)

def clipped (N a b : ℕ) (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if supported N a b n then g n else 0

def muC (m : ℕ) : ℂ := ((ArithmeticFunction.moebius m : ℤ) : ℂ)
def phase (t : ℝ) (n : ℕ) : ℂ := (n : ℂ) ^ (Complex.I * (t : ℂ))

def alphaMode (N a b : ℕ) (t : ℝ) (m : ℕ) : ℂ :=
  clipped N a b muC m * phase t m

def normalizedBeta (N u v : ℕ) (t : ℝ) (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  (((Real.log (N : ℝ)) ^ (-(99 / 100 : ℝ)) : ℝ) : ℂ) * clipped N u v g n * phase t n

def bilinearSumChain (N : ℕ) (lam : ℕ → ℝ) (I₁ I₂ : Finset ℕ) (α β c : ℕ → ℂ) : ℂ :=
  ∑ m ∈ I₁, ∑ n ∈ I₂, α m * β n * ∑ a ∈ divisorMarks N 7 lam (N - m * n), c ((N - m * n) / a)

def boxTermChain (N a b u v : ℕ) (lam : ℕ → ℝ) (g c : ℕ → ℂ) (m n : ℕ) : ℂ :=
  clipped N a b muC m * clipped N u v g n *
    ∑ A ∈ divisorMarks N 7 lam (N - m * n), c ((N - m * n) / A)

def tail (V n : ℕ) : ℝ :=
  ∑ m ∈ n.divisors.filter (V < ·), vonMangoldt m

def betaTail (N n : ℕ) : ℂ := (tail (Vcut N) n : ℝ)

def Rough (Z n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ Z → ¬ p ∣ n

def roughInd (Z v : ℕ) : ℝ :=
  if Rough Z v then 1 else 0

def tailTerm (N Z _U V : ℕ) (fam : Finset ℕ) (d r : ℕ) : ℝ :=
  (μ d : ℝ) * tail V r * roughInd Z (d * r) * primeCenterF N fam (d * r)

def remaining (N Z : ℕ) (fam : Finset ℕ) : ℝ :=
  ∑ d ∈ Finset.Ioc (Ucut N) N, ∑ r ∈ Finset.Ioc (Vcut N) N,
    tailTerm N Z (Ucut N) (Vcut N) fam d r

def chainScales (N : ℕ) : ℕ :=
  ⌈14 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) / Real.log 2⌉₊ + 1

/-! ### External theorem interfaces (instantiated in the entry glue file) -/

def SevenBlocksStmt : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    ∀ lam : ℕ → ℝ, Family N 7 lam (91105 / 4) (1 / 1000) →
    ∀ M B a b u v : ℕ, Ranges N (3 / 100) (1 / 32) M B a b u v →
    ∀ α β : ℕ → ℂ, Coeffs N (1 / 100) (99 / 100) a b u v α β →
    (∀ n ∈ Finset.Ioc u v, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n →
      Real.exp ((Real.log (N : ℝ)) ^ (99 / 100 : ℝ)) < (p : ℝ)) →
    CondM N (869 / 200) sevenTwistVal M α →
    HypP N (869 / 200) sevenTwistVal (lam 1) →
    ∀ Y : ℕ, 1 ≤ Y → (AY N 7 lam Y).Nonempty →
      QY N 7 lam bump0 (Finset.Ioc a b) (Finset.Ioc u v) α β Y ≤
        K * ((M : ℝ) * (B : ℝ)) * (Y : ℝ) * (Real.log (N : ℝ)) ^ (-(26 / 5) : ℝ)

def SmallTwistsStmt : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ (M a b : ℕ),
    (N : ℝ) ^ (3 / 100 : ℝ) ≤ (M : ℝ) → M ≤ N → M ≤ a → b ≤ 2 * M →
    ∀ t : ℝ, |t| ≤ (Real.log (N : ℝ)) ^ (34 : ℝ) →
      CondM N (869 / 200) sevenTwistVal M (alphaMode N a b t)

def PrimeTwistStmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (a b : ℕ),
    χ ≠ 1 → 3 ≤ a → a ≤ b → 1 ≤ Real.log (a : ℝ) →
    ‖∑ p ∈ (Finset.Icc a b).filter Nat.Prime,
        χ (p : ZMod q) * (p : ℂ) ^ (Complex.I * (t : ℂ))‖ ≤
      (2 + (|t| + 1) * (Real.log (b : ℝ) - Real.log (a : ℝ))) *
        (C * Real.sqrt (b : ℝ) * (Real.log (2 * (q : ℝ) * (b : ℝ))) ^ 2)

def BoxHeight2Stmt : Prop :=
  ∀ᶠ N : ℕ in atTop, let L := Real.log (N : ℝ)
    ∀ (s r : Finset ℕ) (f : ℕ → ℕ → ℂ) (B : ℝ), 0 ≤ B →
    (∀ m ∈ s, 1 ≤ m) → (∀ n ∈ r, 1 ≤ n) → (∀ m ∈ s, ∀ n ∈ r, m * n ≤ N) →
    ((s.card : ℝ) * (r.card : ℝ) ≤ 4 * (N : ℝ)) →
    (∀ m ∈ s, ∀ n ∈ r, ‖f m n‖ ≤ L ^ (2 : ℝ)) →
    (∀ t : ℝ, |t| ≤ L ^ (3 * (2 : ℝ) + 28) →
      ‖∑ m ∈ s, ∑ n ∈ r, f m n *
          ((m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤ B) →
    ‖∑ m ∈ s, ∑ n ∈ r, (if N ≤ 4 * (m * n) ∧ 4 * (m * n) ≤ 3 * N then f m n else 0)‖ ≤
      L ^ (1 / 100 : ℝ) * B + 32 * (N : ℝ) * L ^ (-7 : ℝ)

def SpectralCoverStmt : Prop :=
  ∀ᶠ N : ℕ in atTop,
    ∀ (f : ℕ → ℕ → ℂ) (E : ℝ), 0 ≤ E →
    (∀ d ∈ Finset.Ioc (Ucut N) N, ∀ r ∈ Finset.Ioc (Vcut N) N,
      ¬ (N ≤ 4 * (d * r) ∧ 4 * (d * r) ≤ 3 * N) → f d r = 0) →
    (∀ a b u v : ℕ, Ucut N ≤ a → b ≤ N → Vcut N ≤ u → v ≤ N →
      Ranges N (3 / 100) (1 / 32) a u a b u v →
      ‖∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc u v, f d r‖ ≤ E) →
    ‖∑ d ∈ Finset.Ioc (Ucut N) N, ∑ r ∈ Finset.Ioc (Vcut N) N, f d r‖ ≤
      256 * (Real.log (N : ℝ) / Real.log 2 + 1) * E

/-! ### 1. Elementary coefficient and mode lemmas -/

lemma phase_norm {n : ℕ} (hn : 0 < n) (t : ℝ) : ‖phase t n‖ = 1 := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [phase, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn']
  simp

lemma muC_norm (n : ℕ) : ‖muC n‖ ≤ 1 := by
  rw [muC, Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

lemma betaTail_bound {N n : ℕ} (hn : n ≤ N) (hp : 0 < n) : ‖betaTail N n‖ ≤ Real.log (N : ℝ) := by
  have h0 : 0 ≤ tail (Vcut N) n := Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
  rw [betaTail, Complex.norm_real, Real.norm_of_nonneg h0]
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => vonMangoldt_nonneg)).trans
  rw [vonMangoldt_sum]
  exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hn)

lemma mode_coeffs_chain {N a b u v : ℕ} (hL : 1 ≤ Real.log (N : ℝ))
    (g : ℕ → ℂ) (hg : ∀ n ∈ Finset.Ioc u v, ‖g n‖ ≤ Real.log (N : ℝ)) (t : ℝ) :
    Coeffs N (1 / 100) (99 / 100) a b u v (alphaMode N a b t) (normalizedBeta N u v t g) ∧
    (∀ n ∈ Finset.Ioc u v, normalizedBeta N u v t g n ≠ 0 →
      ∀ p : ℕ, p.Prime → p ∣ n → sharpCut N < (p : ℝ)) := by
  let L := Real.log (N : ℝ)
  have hp : 0 < L := by dsimp [L]; linarith
  have hlc : 1 ≤ L ^ (1 / 100 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have zeroA (m : ℕ) (hm : ¬ supported N a b m) : alphaMode N a b t m = 0 := by
    simp [alphaMode, clipped, hm]
  have zeroB (n : ℕ) (hn : ¬ supported N u v n) : normalizedBeta N u v t g n = 0 := by
    simp [normalizedBeta, clipped, hn]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m
    by_cases hm : supported N a b m
    · rw [alphaMode, clipped, ite_eq_left hm, norm_mul, phase_norm (by have := hm.1; omega), mul_one]
      exact (muC_norm m).trans hlc
    · rw [zeroA m hm, norm_zero]; exact zero_le_one.trans hlc
  · intro n
    by_cases hn : supported N u v n
    · rw [normalizedBeta, clipped, ite_eq_left hn, norm_mul, norm_mul,
        phase_norm (by have := hn.1; omega), mul_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
      change L ^ (-(99 / 100 : ℝ)) * ‖g n‖ ≤ L ^ (1 / 100 : ℝ)
      apply (mul_le_mul_of_nonneg_left (hg n (Finset.mem_Ioc.mpr ⟨hn.1, hn.2.1⟩))
        (Real.rpow_nonneg hp.le _)).trans
      change L ^ (-(99 / 100 : ℝ)) * L ≤ L ^ (1 / 100 : ℝ)
      nth_rw 2 [← Real.rpow_one L]
      rw [← Real.rpow_add hp]; norm_num
    · rw [zeroB n hn, norm_zero]; exact zero_le_one.trans hlc
  · intro m hm
    apply zeroA; intro hs
    apply hm
    refine ⟨hs.1, hs.2.1, ?_, hs.2.2.1⟩
    by_cases he : m = 1
    · exact Or.inl he
    · exact Or.inr (hs.2.2.2 _ (Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime he, Nat.minFac_dvd m, by have := hs.1; omega⟩))
  · intro n hn; exact zeroB n (fun h => hn ⟨h.1, h.2.1, h.2.2.1⟩)
  · intro n hn hb p hpp hd
    by_contra! hc
    exact hb (zeroB n (fun h => hc.not_gt (h.2.2.2 p
      (Nat.mem_primeFactors.mpr ⟨hpp, hd, by have := (Finset.mem_Ioc.mp hn).1; omega⟩))))

lemma mode_identity_chain {N a b u v : ℕ} (hL : 0 < Real.log (N : ℝ)) (lam : ℕ → ℝ)
    (g c : ℕ → ℂ) (t : ℝ) :
    ∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc u v,
        boxTermChain N a b u v lam g c m n * (phase t m * phase t n) =
      (((Real.log (N : ℝ)) ^ (99 / 100 : ℝ) : ℝ) : ℂ) *
        bilinearSumChain N lam (Finset.Ioc a b) (Finset.Ioc u v)
          (alphaMode N a b t) (normalizedBeta N u v t g) c := by
  let w := (Real.log (N : ℝ)) ^ (99 / 100 : ℝ)
  have hw : (w : ℂ) * (((Real.log (N : ℝ)) ^ (-(99 / 100 : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hL]; norm_num
  unfold bilinearSumChain
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold boxTermChain alphaMode normalizedBeta
  change _ = (w : ℂ) * _
  linear_combination
    -(clipped N a b muC m * clipped N u v g n *
      (∑ A ∈ divisorMarks N 7 lam (N - m * n), c ((N - m * n) / A)) *
      (phase t m * phase t n)) * hw

/-! ### 2. General `HypP` for all `lam1 ∈ [(91105/4) * log log N, (log N)^(1/1000)]` -/

theorem hypP_general (hPT : PrimeTwistStmt) :
    ∀ᶠ N : ℕ in atTop, ∀ lam₁ : ℝ,
      (91105 / 4 : ℝ) * Real.log (Real.log (N : ℝ)) ≤ lam₁ →
      lam₁ ≤ (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) →
      HypP N (869 / 200) sevenTwistVal lam₁ := by
  obtain ⟨C, hC, h⟩ := hPT
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ (869 / 200 : ℝ) ≤ (n : ℝ) := by
    have hf := (isLittleO_log_rpow_rpow_atTop (869 / 200 : ℝ) (by norm_num : (0 : ℝ) < 1)).bound zero_lt_one
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hf, eventually_ge_atTop (2 : ℕ)]
      with n hn h2
    change ‖(Real.log (n : ℝ)) ^ (869 / 200 : ℝ)‖ ≤ 1 * ‖(n : ℝ) ^ (1 : ℝ)‖ at hn
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg _) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)] using hn
  have hcutN : ∀ᶠ N : ℕ in atTop, Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ)) ≤ (N : ℝ) := by
    filter_upwards [hl.eventually (eventually_rpow_le_rpow (c := 2) (a := 1 / 1000) (b := 1)
      (by norm_num)), eventually_ge_atTop (1 : ℕ)] with N hle hN
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    change 2 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) at hle
    rw [Real.rpow_one] at hle
    exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log hNp)
  filter_upwards [hl.eventually_ge_atTop (max 100 (1024 * C)), hcutN, hpow,
    eventually_ge_atTop (4 : ℕ)] with N hL hcut hqN hN
  let L := Real.log (N : ℝ)
  change max 100 (1024 * C) ≤ L at hL
  have hL100 : 100 ≤ L := (le_max_left ..).trans hL
  have hLC : 1024 * C ≤ L := (le_max_right ..).trans hL
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hA : sevenTwistVal = 8747 / 25 := rfl
  have hAl : 1 ≤ L ^ sevenTwistVal := Real.one_le_rpow hL1 (by rw [hA]; norm_num)
  intro lam₁ hlam_lo hlam_hi κ hk hkL _ χ hχ t ht P hlo hhi a b ha hb
  have hlo' : L ^ (91105 / 4 : ℝ) / 2 ≤ P := by
    have hexp : L ^ (91105 / 4 : ℝ) ≤ Real.exp lam₁ := by
      rw [Real.rpow_def_of_pos hLp]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith
  have hx : P ≤ (N : ℝ) :=
    hhi.trans ((Real.exp_le_exp.mpr (by linarith)).trans hcut)
  have hlower : 100 ≤ L ^ (91105 / 4 : ℝ) :=
    hL100.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 : ℝ) ≤ 91105 / 4))
  have hp0 : 0 < P := by linarith
  by_cases hab : a ≤ b
  swap
  · rw [Finset.Icc_eq_empty hab]
    simpa using mul_nonneg hp0.le (Real.rpow_nonneg (Real.log_natCast_nonneg N) (-sevenTwistVal))
  have ha3 : 3 ≤ a := by exact_mod_cast (by linarith : (3 : ℝ) ≤ (a : ℝ))
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hla : 1 ≤ Real.log (a : ℝ) := by
    have h10 : Real.exp 1 ≤ (a : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h10
  have hlg : Real.log (b : ℝ) - Real.log (a : ℝ) ≤ 1 := by
    have hr : (b : ℝ) ≤ 2 * (a : ℝ) := by linarith
    have ha0 : (0 : ℝ) < (a : ℝ) := by positivity
    have hh := Real.log_le_log hbpos hr
    rw [Real.log_mul (by norm_num) ha0.ne'] at hh
    linarith only [hh, Real.log_two_lt_d9]
  have hbound := h χ t a b hχ ha3 hab hla
  have hfactor : 2 + (|t| + 1) * (Real.log (b : ℝ) - Real.log (a : ℝ)) ≤ 4 * L ^ sevenTwistVal := by
    linarith only [mul_le_of_le_one_right (by positivity : 0 ≤ |t| + 1) hlg, ht, hAl]
  have hqn : (κ : ℝ) ≤ (N : ℝ) := hkL.trans hqN
  have hlog_mod : Real.log (2 * ((N * κ : ℕ) : ℝ) * (b : ℝ)) ≤ 4 * L := by
    have harg : 2 * ((N * κ : ℕ) : ℝ) * (b : ℝ) ≤ (N : ℝ) ^ 4 := by
      push_cast
      calc 2 * ((N : ℝ) * (κ : ℝ)) * (b : ℝ)
          ≤ 2 * ((N : ℝ) * (N : ℝ)) * (2 * (N : ℝ)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hqn hNpos.le) (by norm_num))
              (by linarith) (by positivity) (by positivity)
        _ ≤ (N : ℝ) ^ 4 := by
            have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            nlinarith only [mul_le_mul_of_nonneg_right h4 (pow_nonneg hNpos.le 3)]
    calc Real.log (2 * ((N * κ : ℕ) : ℝ) * (b : ℝ))
        ≤ Real.log ((N : ℝ) ^ 4) := Real.log_le_log (by positivity) harg
      _ = 4 * L := by rw [Real.log_pow]; norm_num [L]
  have hlog0 : 0 ≤ Real.log (2 * ((N * κ : ℕ) : ℝ) * (b : ℝ)) := Real.log_nonneg (by
    have hk1 : (1 : ℝ) ≤ ((N * κ : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ N * κ)
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    nlinarith only [one_le_mul_of_one_le_of_one_le hk1 hb1])
  have hsqrt : Real.sqrt (b : ℝ) ≤ 2 * Real.sqrt P := by
    have hbnn := Real.sqrt_nonneg (b : ℝ)
    have hpnn := Real.sqrt_nonneg P
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg b : 0 ≤ (b : ℝ)), Real.sq_sqrt hp0.le, hb,
      hp0, hbnn, hpnn, sq_nonneg (Real.sqrt (b : ℝ) + 2 * Real.sqrt P)]
  have hbpow : L ^ (2 * sevenTwistVal + 3) ≤ Real.sqrt P := by
    apply (Real.le_sqrt (Real.rpow_nonneg hLp.le _) hp0.le).mpr
    have hbig : 2 * L ^ (2 * (2 * sevenTwistVal + 3)) ≤ L ^ (91105 / 4 : ℝ) := by
      calc 2 * L ^ (2 * (2 * sevenTwistVal + 3))
          ≤ L ^ (1 : ℝ) * L ^ (2 * (2 * sevenTwistVal + 3)) := by
            rw [Real.rpow_one]; gcongr; linarith
        _ = L ^ (1 + 2 * (2 * sevenTwistVal + 3)) := by rw [Real.rpow_add hLp]
        _ ≤ L ^ (91105 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hA]; norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le]; push_cast
    rw [mul_comm (2 * sevenTwistVal + 3)]
    linarith only [hbig, hlo']
  have hsave : (128 * C) * L ^ (2 * sevenTwistVal + 2) ≤ Real.sqrt P := by
    calc (128 * C) * L ^ (2 * sevenTwistVal + 2)
        ≤ L * L ^ (2 * sevenTwistVal + 2) := by gcongr; linarith
      _ = L ^ (2 * sevenTwistVal + 3) := by
          nth_rw 1 [← Real.rpow_one L]
          rw [← Real.rpow_add hLp]
          congr 1; ring
      _ ≤ Real.sqrt P := hbpow
  change _ ≤ P * L ^ (-sevenTwistVal)
  apply hbound.trans
  calc (2 + (|t| + 1) * (Real.log (b : ℝ) - Real.log (a : ℝ))) *
          (C * Real.sqrt (b : ℝ) * (Real.log (2 * ((N * κ : ℕ) : ℝ) * (b : ℝ))) ^ 2)
      ≤ (4 * L ^ sevenTwistVal) * (C * (2 * Real.sqrt P) * (4 * L) ^ 2) :=
        mul_le_mul hfactor (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hC.le)
          (pow_le_pow_left₀ hlog0 hlog_mod 2) (sq_nonneg _) (by positivity))
          (by positivity) (by positivity)
    _ = Real.sqrt P * ((128 * C) * L ^ (2 * sevenTwistVal + 2)) * L ^ (-sevenTwistVal) := by
        rw [Real.rpow_add hLp, show 2 * sevenTwistVal = sevenTwistVal + sevenTwistVal by ring,
          Real.rpow_add hLp, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          Real.rpow_neg hLp.le]
        field_simp
        norm_num
    _ ≤ Real.sqrt P * Real.sqrt P * L ^ (-sevenTwistVal) := by gcongr
    _ = P * L ^ (-sevenTwistVal) := by rw [Real.mul_self_sqrt hp0.le]

/-! ### 3. Weighted Cauchy-Schwarz with `cm` and per-chain uniform mode estimate -/

lemma cauchy_scale_cm {m N : ℕ} (hL : 1 < Real.log (N : ℝ)) (lam : ℕ → ℝ) (η : ℝ → ℝ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) (hY : 1 ≤ Y) :
    ‖∑ q ∈ Finset.Icc 1 N, cm m N q * SY N 7 lam η I₁ I₂ α β Y q‖ ^ 2 ≤
      ((Real.log 4 + 4) * Real.log (N : ℝ) * ((N : ℝ) / (Y : ℝ)) *
        (∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ))) * QY N 7 lam η I₁ I₂ α β Y := by
  set S := fun q => SY N 7 lam η I₁ I₂ α β Y q
  set T := (Finset.Icc 1 N).filter (fun q => q * Y ≤ N)
  have hvan : ∀ q, ¬ (q * Y ≤ N) → S q = 0 := by
    intro q hq
    simp only [S, SY]
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero ?_
    intro n hn
    exfalso
    rw [Finset.mem_filter] at hn
    have haY : Y ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have h1 : a * q ≤ N := by rw [← hn.2]; exact Nat.sub_le _ _
    have h2 : q * Y ≤ a * q := by rw [mul_comm q Y]; exact Nat.mul_le_mul_right q haY
    exact hq (le_trans h2 h1)
  have hsplit : ∑ q ∈ Finset.Icc 1 N, cm m N q * S q = ∑ q ∈ T, cm m N q * S q := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h
    · rfl
    · rw [hvan q h, mul_zero]
  have hTsub : T ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hcut : T ⊆ Finset.Icc 1 (N / Y) := by
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, (Nat.le_div_iff_mul_le hY).mpr h2⟩
  have hcm : ∑ q ∈ T, ‖cm m N q‖ ^ 2 ≤
      (Real.log 4 + 4) * Real.log (N : ℝ) * ((N : ℝ) / (Y : ℝ)) *
        (∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcut (fun _ _ _ => sq_nonneg _)).trans
      (cm_l2_moment hL hY)
  have hnorm : ‖∑ q ∈ T, cm m N q * S q‖ ≤ ∑ q ∈ T, ‖cm m N q‖ * ‖S q‖ := by
    simpa only [norm_mul] using norm_sum_le T (fun q => cm m N q * S q)
  have hsub : ∑ q ∈ T, ‖S q‖ ^ 2 ≤ QY N 7 lam η I₁ I₂ α β Y :=
    Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun _ _ _ => sq_nonneg _)
  rw [hsplit]
  apply (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
  apply (Finset.sum_mul_sq_le_sq_mul_sq T (fun q => ‖cm m N q‖) (fun q => ‖S q‖)).trans
  exact mul_le_mul hcm hsub (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hcm)

lemma scale_sum_cm {m N J : ℕ} {lam : ℕ → ℝ} {I₁ I₂ : Finset ℕ} {α β : ℕ → ℂ} {K E : ℝ}
    (hL : 1 < Real.log (N : ℝ)) (hK : 0 ≤ K)
    (hmn : ∀ m' ∈ I₁, ∀ n ∈ I₂, m' * n < N)
    (hA : ∀ a, 1 ≤ a → a ≤ N → InA N 7 lam a → 2 ≤ a ∧ a ≤ 2 ^ J)
    (hQ : ∀ j ∈ Finset.range J, (AY N 7 lam (2 ^ j)).Nonempty →
      QY N 7 lam bump0 I₁ I₂ α β (2 ^ j) ≤ K * (N : ℝ) * ((2 ^ j : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ (-E)) :
    ‖bilinearSumChain N lam I₁ I₂ α β (cm m N)‖ ≤
      (J : ℝ) * (Real.sqrt ((Real.log 4 + 4) * K) * Real.sqrt (∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ)) *
        (N : ℝ) * (Real.log (N : ℝ)) ^ ((1 - E) / 2)) := by
  let L := Real.log (N : ℝ)
  have hp : 0 < L := by dsimp [L]; linarith
  let Md := ∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ)
  have hMd : 0 ≤ Md := Finset.sum_nonneg fun _ _ => by positivity
  let K' := (Real.log 4 + 4) * K
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  have hde := decomp N 7 lam J I₁ I₂ α β (cm m N) (divisorMarks N 7 lam)
    (fun u a => by simp only [divisorMarks, Finset.mem_filter]) hmn hA
  change ‖∑ m' ∈ I₁, ∑ n ∈ I₂, _‖ ≤ _
  rw [hde]
  apply (norm_sum_le _ _).trans
  have hs : ∀ j ∈ Finset.range J,
      ‖∑ q ∈ Finset.Icc 1 N, cm m N q * SY N 7 lam bump0 I₁ I₂ α β (2 ^ j) q‖ ≤
        Real.sqrt K' * Real.sqrt Md * (N : ℝ) * L ^ ((1 - E) / 2) := by
    intro j hj
    have hr : 0 ≤ Real.sqrt K' * Real.sqrt Md * (N : ℝ) * L ^ ((1 - E) / 2) := by positivity
    by_cases hne : (AY N 7 lam (2 ^ j)).Nonempty
    swap
    · simpa only [fun q => SY_empty N 7 lam bump0 I₁ I₂ α β _ q hne, mul_zero,
        Finset.sum_const_zero, norm_zero] using hr
    have hy : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
    have hy' : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hcs := cauchy_scale_cm (m := m) hL lam bump0 I₁ I₂ α β (2 ^ j) hy
    have hform := hQ j hj hne
    have hpow : (L ^ ((1 - E) / 2)) ^ 2 = L * L ^ (-E) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le,
        show ((1 - E) / 2) * (2 : ℕ) = 1 + (-E) by push_cast; ring,
        Real.rpow_add hp, Real.rpow_one]
    have hbd : ‖∑ q ∈ Finset.Icc 1 N, cm m N q * SY N 7 lam bump0 I₁ I₂ α β (2 ^ j) q‖ ^ 2 ≤
        (Real.sqrt K' * Real.sqrt Md * (N : ℝ) * L ^ ((1 - E) / 2)) ^ 2 := by
      calc _ ≤ ((Real.log 4 + 4) * L * ((N : ℝ) / ((2 ^ j : ℕ) : ℝ)) * Md) *
              (K * (N : ℝ) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E)) :=
            hcs.trans (mul_le_mul_of_nonneg_left hform (by positivity))
        _ = K' * Md * (N : ℝ) ^ 2 * (L * L ^ (-E)) := by dsimp [K']; field_simp
        _ = (Real.sqrt K' * Real.sqrt Md * (N : ℝ) * L ^ ((1 - E) / 2)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK', Real.sq_sqrt hMd, hpow]
    exact le_of_sq_le_sq hbd hr
  calc _ ≤ ∑ _j ∈ Finset.range J, Real.sqrt K' * Real.sqrt Md * (N : ℝ) * L ^ ((1 - E) / 2) :=
        Finset.sum_le_sum hs
    _ = _ := by simp [K', Md, L]

lemma chainScales_cover {N : ℕ} (hL : 1 < Real.log (N : ℝ)) {s : Finset ℕ} (hs : s ∈ Chains7 N)
    {a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (hInA : InA N 7 (lamOf N s) a) :
    2 ≤ a ∧ a ≤ 2 ^ chainScales N := by
  have ha : a ∈ AJ N s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, hInA⟩
  have haP := AJ_props hL hs ha
  refine ⟨haP.2.1, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil : 14 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) / Real.log 2 ≤ (chainScales N : ℝ) := by
    unfold chainScales
    have h1 := Nat.le_ceil (14 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) / Real.log 2)
    push_cast
    linarith
  have hexp : 14 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) ≤ (chainScales N : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).mp hceil
  have h2pow : Real.exp (14 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ)) ≤ ((2 ^ chainScales N : ℕ) : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by linarith)
  exact_mod_cast haP.2.2.2.2.2.2.trans h2pow

lemma chainScales_upper :
    ∀ᶠ N : ℕ in atTop, (chainScales N : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 500 : ℝ) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually (eventually_rpow_le_rpow (c := 14 / Real.log 2 + 2)
    (a := 1 / 1000) (b := 1 / 500) (by norm_num)), hlog.eventually_ge_atTop 1] with N h hL
  let L := Real.log (N : ℝ)
  change 1 ≤ L at hL
  change (14 / Real.log 2 + 2) * L ^ (1 / 1000 : ℝ) ≤ L ^ (1 / 500 : ℝ) at h
  have h1 : 1 ≤ L ^ (1 / 1000 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hfl : (⌈14 * L ^ (1 / 1000 : ℝ) / Real.log 2⌉₊ : ℝ) ≤ 14 * L ^ (1 / 1000 : ℝ) / Real.log 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  unfold chainScales
  push_cast
  calc (⌈14 * L ^ (1 / 1000 : ℝ) / Real.log 2⌉₊ : ℝ) + 1
      ≤ 14 * L ^ (1 / 1000 : ℝ) / Real.log 2 + 2 := by linarith
    _ ≤ (14 / Real.log 2 + 2) * L ^ (1 / 1000 : ℝ) := by
        rw [add_mul, div_mul_eq_mul_div]; linarith
    _ ≤ L ^ (1 / 500 : ℝ) := h

theorem uniform_modes_chain (hSB : SevenBlocksStmt) (hST : SmallTwistsStmt) (hPT : PrimeTwistStmt)
    (m : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Chains7 N, ∀ a b u v : ℕ, Ranges N (3 / 100) (1 / 32) a u a b u v →
      ∀ g : ℕ → ℂ, (∀ n ∈ Finset.Ioc u v, ‖g n‖ ≤ Real.log (N : ℝ)) →
      ∀ t : ℝ, |t| ≤ (Real.log (N : ℝ)) ^ (34 : ℝ) →
        ‖∑ m' ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc u v,
            boxTermChain N a b u v (lamOf N s) g (cm m N) m' n * (phase t m' * phase t n)‖ ≤
          κ * Real.sqrt (∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ)) * (N : ℝ) *
            (Real.log (N : ℝ)) ^ (-(11 / 10 : ℝ)) := by
  obtain ⟨K, hK, hsb⟩ := hSB
  let κ := Real.sqrt ((Real.log 4 + 4) * K)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ, hκ, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hsb, hST, hypP_general hPT, family_lamOf, chainScales_upper,
    hlog.eventually_gt_atTop 1, eventually_ge_atTop (2 : ℕ)]
    with N hb hS hP hFam hJ hL hN
  let L := Real.log (N : ℝ)
  change 1 < L at hL
  have hp : 0 < L := by dsimp [L]; linarith
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  intro s hs a b u v hr g hg t ht
  obtain ⟨had, hud, hmin, hmax, haa, hb', huu, hv', hprod⟩ := hr
  have hu1 : (1 : ℝ) ≤ (u : ℝ) :=
    (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num : (0 : ℝ) ≤ 3 / 100)).trans hud
  have haN : a ≤ N := by
    exact_mod_cast ((by nlinarith only [mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg a)] :
      (a : ℝ) ≤ (a : ℝ) * (u : ℝ)).trans hmax)
  have hF := hFam s hs
  have hco := mode_coeffs_chain (a := a) (b := b) hL.le g hg t
  have hcm := hS a a b had haN haa hb' t ht
  have hPs : HypP N (869 / 200) sevenTwistVal (lamOf N s 1) :=
    hP (lamOf N s 1) hF.1 (lamOf_bounds hL.le hs le_rfl (by omega)).2
  have hq := hb (lamOf N s) hF a u a b u v ⟨had, hud, hmin, hmax, haa, hb', huu, hv', hprod⟩
    (alphaMode N a b t) (normalizedBeta N u v t g) hco.1 hco.2 hcm hPs
  have hmn : ∀ m' ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc u v, m' * n < N := by
    intro m' hm' n hn
    exact_mod_cast ((hprod m' hm' n hn).trans_lt
      (by nlinarith only [hN'] : (1 - (1 / 32 : ℝ)) * (N : ℝ) < (N : ℝ)))
  have hA : ∀ a', 1 ≤ a' → a' ≤ N → InA N 7 (lamOf N s) a' → 2 ≤ a' ∧ a' ≤ 2 ^ chainScales N :=
    fun a' h1 h2 hIn => chainScales_cover hL hs h1 h2 hIn
  have hh := scale_sum_cm (m := m) (N := N) (J := chainScales N) (lam := lamOf N s)
    (α := alphaMode N a b t) (β := normalizedBeta N u v t g) (E := 26 / 5) hL hK.le hmn hA (by
      intro j _ hAY
      have h1 := hq (2 ^ j) (Nat.one_le_pow _ _ (by decide)) hAY
      exact h1.trans (by gcongr))
  rw [mode_identity_chain hp, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  let Md := ∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ)
  have hMd_nn : 0 ≤ Real.sqrt Md := Real.sqrt_nonneg _
  apply (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hp.le _)).trans
  change L ^ (99 / 100 : ℝ) * ((chainScales N : ℝ) *
    (κ * Real.sqrt Md * (N : ℝ) * L ^ ((1 - (26 / 5 : ℝ)) / 2))) ≤ _
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ (by positivity))
    (Real.rpow_nonneg hp.le _)).trans
  have hexp_eq : L ^ (99 / 100 : ℝ) * L ^ (1 / 500 : ℝ) * L ^ ((1 - (26 / 5 : ℝ)) / 2) =
      L ^ (-(277 / 250 : ℝ)) := by
    rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
  have hexp_le : L ^ (-(277 / 250 : ℝ)) ≤ L ^ (-(11 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
  calc L ^ (99 / 100 : ℝ) * (L ^ (1 / 500 : ℝ) *
          (κ * Real.sqrt Md * (N : ℝ) * L ^ ((1 - (26 / 5 : ℝ)) / 2)))
      = (κ * Real.sqrt Md * (N : ℝ)) *
          (L ^ (99 / 100 : ℝ) * L ^ (1 / 500 : ℝ) * L ^ ((1 - (26 / 5 : ℝ)) / 2)) := by ring
    _ = (κ * Real.sqrt Md * (N : ℝ)) * L ^ (-(277 / 250 : ℝ)) := by rw [hexp_eq]
    _ ≤ (κ * Real.sqrt Md * (N : ℝ)) * L ^ (-(11 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = κ * Real.sqrt Md * (N : ℝ) * L ^ (-(11 / 10 : ℝ)) := by ring

/-! ### 4. From uniform modes to `|remaining N Z (EJ m N s)|` per chain -/

lemma coprime_below_cofactor_local {N v e q t : ℕ} (he : e.Coprime N) (hq : q.Prime)
    (hs : e * q = N - v) (ht : t ∣ v) (ht0 : 0 < t) (htq : t < q) : t.Coprime N := by
  apply Nat.coprime_of_dvd
  intro p hp hpt hpn
  have hd : p ∣ e * q := hs ▸ Nat.dvd_sub hpn (hpt.trans ht)
  rcases hp.dvd_mul.mp hd with hpe | hpq
  · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpe, hpn⟩) he
  · have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    subst p
    exact (not_le_of_gt htq) (Nat.le_of_dvd ht0 hpt)

lemma pair_below_cofactor_local {N e d r q : ℕ} (hsize : N ≤ 4 * (e * q)) (hcenter : d * r ≤ N)
    (hd : 4 * e < d) (hr : 4 * e < r) : d < q ∧ r < q := by
  have dpos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hd
  have rpos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) hr
  have get : ∀ {x y : ℕ}, 0 < x → 4 * e < y → x * y ≤ N → x < q := by
    intro x y hx hy hxy
    by_contra! h
    have h1 : 4 * e * q ≤ 4 * e * x := Nat.mul_le_mul_left _ h
    have h2 : x * (4 * e) < x * y := Nat.mul_lt_mul_of_pos_left hy hx
    have h3 : N ≤ 4 * e * q := by simpa only [Nat.mul_assoc] using hsize
    rw [Nat.mul_comm x (4 * e)] at h2
    omega
  exact ⟨get dpos hr hcenter, get rpos hd (by simpa only [Nat.mul_comm r d] using hcenter)⟩

lemma rough_iff_sharp {N n : ℕ} (hn : 0 < n) :
    Rough ⌊sharpCut N⌋₊ n ↔ ∀ p ∈ n.primeFactors, sharpCut N < (p : ℝ) := by
  constructor
  · intro h p hp
    by_contra! he
    exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.le_floor he) (Nat.dvd_of_mem_primeFactors hp)
  · intro h p hp pl pd
    exact (not_lt_of_ge ((Nat.le_floor_iff (Real.exp_pos _).le).mp pl))
      (h p (Nat.mem_primeFactors.mpr ⟨hp, pd, hn.ne'⟩))

lemma rough_mul_local (Z d r : ℕ) : roughInd Z (d * r) = roughInd Z d * roughInd Z r := by
  have heq : Rough Z (d * r) ↔ Rough Z d ∧ Rough Z r := by
    constructor
    · intro h
      exact ⟨fun p hp hz hd => h p hp hz (dvd_mul_of_dvd_left hd r),
        fun p hp hz hr => h p hp hz (dvd_mul_of_dvd_right hr d)⟩
    · rintro ⟨hd, hr⟩ p hp hz hdv
      exact (hp.dvd_mul.mp hdv).elim (hd p hp hz) (hr p hp hz)
  by_cases hd : Rough Z d <;> by_cases hr : Rough Z r <;> simp [roughInd, heq, hd, hr]

lemma tailTerm_eq_boxTermChain {m N a b u v d r : ℕ} (hL : 1 < Real.log (N : ℝ))
    (hcut : ∀ s ∈ Chains7 N, ∀ e ∈ EJ m N s, ∀ q : ℕ, N ≤ 4 * (e * q) → bandCut N < (q : ℝ))
    (h4e : ∀ s ∈ Chains7 N, ∀ e ∈ EJ m N s, 4 * e ≤ Ucut N)
    (hUV : Ucut N ≤ Vcut N)
    {s : Finset ℕ} (hs : s ∈ Chains7 N)
    (hdU : Ucut N < d) (hrV : Vcut N < r)
    (hd : d ∈ Finset.Ioc a b) (hr : r ∈ Finset.Ioc u v) :
    (tailTerm N ⌊sharpCut N⌋₊ (Ucut N) (Vcut N) (EJ m N s) d r : ℂ) =
      if N ≤ 4 * (d * r) ∧ 4 * (d * r) ≤ 3 * N then
        boxTermChain N a b u v (lamOf N s) (betaTail N) (cm m N) d r
      else 0 := by
  have hdp : 0 < d := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hd).1
  have hrp : 0 < r := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hr).1
  have hcf := primeCenterF_eq_divisorMarks_cm hL hcut hs (d * r)
  by_cases hwin : N ≤ 4 * (d * r) ∧ 4 * (d * r) ≤ 3 * N
  · rw [ite_eq_left hwin] at hcf ⊢
    unfold boxTermChain
    rw [← hcf]
    by_cases hF : primeCenterF N (EJ m N s) (d * r) = 0
    · simp [tailTerm, hF]
    -- Extract a witness e ∈ EJ m N s to deduce d.Coprime N and r.Coprime N
    have hcop_dr : d.Coprime N ∧ r.Coprime N := by
      rw [primeCenterF, ite_eq_left hwin] at hF
      obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hF
      have hcond : e ∣ N - d * r ∧ ((N - d * r) / e).Prime := by
        by_contra hc; exact hne (ite_eq_right hc)
      have hecop : e.Coprime N := (EJ_props hL hs he).2.2.2.1
      set q := (N - d * r) / e
      have heq : e * q = N - d * r := Nat.mul_div_cancel' hcond.1
      have hsize : N ≤ 4 * (e * q) := by omega
      have hcen : d * r ≤ N := by omega
      have h4d : 4 * e < d := (h4e s hs e he).trans_lt hdU
      have h4r : 4 * e < r := ((h4e s hs e he).trans hUV).trans_lt hrV
      have hlt := pair_below_cofactor_local hsize hcen h4d h4r
      exact ⟨coprime_below_cofactor_local hecop hcond.2 heq (dvd_mul_right d r) hdp hlt.1,
        coprime_below_cofactor_local hecop hcond.2 heq (dvd_mul_left r d) hrp hlt.2⟩
    have eq₁ : clipped N a b muC d = muC d * (roughInd ⌊sharpCut N⌋₊ d : ℝ) := by
      by_cases r1 : Rough ⌊sharpCut N⌋₊ d
      · have s1 : supported N a b d :=
          ⟨(Finset.mem_Ioc.mp hd).1, (Finset.mem_Ioc.mp hd).2, hcop_dr.1, (rough_iff_sharp hdp).mp r1⟩
        simp [clipped, s1, roughInd, r1]
      · have s1 : ¬ supported N a b d := fun h => r1 ((rough_iff_sharp hdp).mpr h.2.2.2)
        simp [clipped, s1, roughInd, r1]
    have eq₂ : clipped N u v (betaTail N) r = betaTail N r * (roughInd ⌊sharpCut N⌋₊ r : ℝ) := by
      by_cases r2 : Rough ⌊sharpCut N⌋₊ r
      · have s2 : supported N u v r :=
          ⟨(Finset.mem_Ioc.mp hr).1, (Finset.mem_Ioc.mp hr).2, hcop_dr.2, (rough_iff_sharp hrp).mp r2⟩
        simp [clipped, s2, roughInd, r2]
      · have s2 : ¬ supported N u v r := fun h => r2 ((rough_iff_sharp hrp).mpr h.2.2.2)
        simp [clipped, s2, roughInd, r2]
    rw [eq₁, eq₂, tailTerm, rough_mul_local]
    unfold muC betaTail
    push_cast
    ring
  · simp [tailTerm, primeCenterF, hwin]

theorem remaining_chain_bound (hSB : SevenBlocksStmt) (hST : SmallTwistsStmt)
    (hPT : PrimeTwistStmt) (hBH : BoxHeight2Stmt) (hSC : SpectralCoverStmt) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Chains7 N,
        |remaining N ⌊sharpCut N⌋₊ (EJ m N s)| ≤
          C * (Real.sqrt (∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ)) + 1) * (N : ℝ) *
            (Real.log (N : ℝ)) ^ (-(9 / 100 : ℝ)) := by
  obtain ⟨κ, hκ, hmodes⟩ := uniform_modes_chain hSB hST hPT m
  let Kbox := max κ 32
  have hKbox : 0 < Kbox := lt_of_lt_of_le hκ (le_max_left _ _)
  let C := 256 * (1 / Real.log 2 + 1) * Kbox
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h4N : ∀ᶠ N : ℕ in atTop, 4 * (N : ℝ) ^ (1 / 100 : ℝ) ≤ (Ucut N : ℝ) := by
    have hgr := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 5
    filter_upwards [hgr, eventually_ge_atTop (2 : ℕ)] with N h5 hN
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (3 / 50 : ℝ))
    have hprod : 5 * (N : ℝ) ^ (1 / 100 : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ) := by
      calc 5 * (N : ℝ) ^ (1 / 100 : ℝ)
          ≤ (N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = (N : ℝ) ^ (3 / 50 : ℝ) := by rw [← Real.rpow_add hNp]; norm_num
    change 4 * (N : ℝ) ^ (1 / 100 : ℝ) ≤ (⌊(N : ℝ) ^ (3 / 50 : ℝ)⌋₊ : ℝ)
    linarith
  filter_upwards [hmodes, hBH, hSC, EJ_eventually_bounds m, h4N, hlog.eventually_gt_atTop 1,
    eventually_ge_atTop (2 : ℕ)] with N hM hB hS hEJ h4U hL hN
  let L := Real.log (N : ℝ)
  change 1 < L at hL
  have hp : 0 < L := by linarith
  have hUV : Ucut N ≤ Vcut N :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num))
  have h4e : ∀ s ∈ Chains7 N, ∀ e ∈ EJ m N s, 4 * e ≤ Ucut N := by
    intro s hs e he
    have he100 := (hEJ.2 s hs e he).2.1
    exact_mod_cast (show 4 * (e : ℝ) ≤ (Ucut N : ℝ) by linarith)
  have hcut : ∀ s ∈ Chains7 N, ∀ e ∈ EJ m N s, ∀ q : ℕ, N ≤ 4 * (e * q) → bandCut N < (q : ℝ) :=
    fun s hs e he q hq => ((hEJ.2 s hs e he).2.2.2.2 q hq).2
  intro s hs
  let Md := ∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ)
  have hMd_nn : 0 ≤ Real.sqrt Md := Real.sqrt_nonneg _
  let Ebox := Kbox * (Real.sqrt Md + 1) * (N : ℝ) * L ^ (-(109 / 100 : ℝ))
  have hEbox : 0 ≤ Ebox := by dsimp [Ebox]; positivity
  have hbox_est : ∀ a b u v : ℕ, Ucut N ≤ a → b ≤ N → Vcut N ≤ u → v ≤ N →
      Ranges N (3 / 100) (1 / 32) a u a b u v →
      ‖∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc u v,
          (tailTerm N ⌊sharpCut N⌋₊ (Ucut N) (Vcut N) (EJ m N s) d r : ℂ)‖ ≤ Ebox := by
    intro a b u v haU hbN huV hvN hr
    have hr_orig := hr
    obtain ⟨_, _, _, hmax, _, hb', _, hv', hprod⟩ := hr
    have hrew : (∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc u v,
        (tailTerm N ⌊sharpCut N⌋₊ (Ucut N) (Vcut N) (EJ m N s) d r : ℂ)) =
        ∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc u v,
          (if N ≤ 4 * (d * r) ∧ 4 * (d * r) ≤ 3 * N then
            boxTermChain N a b u v (lamOf N s) (betaTail N) (cm m N) d r else 0) := by
      refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun r hr' => ?_
      have hdU : Ucut N < d := lt_of_le_of_lt haU (Finset.mem_Ioc.mp hd).1
      have hrV : Vcut N < r := lt_of_le_of_lt huV (Finset.mem_Ioc.mp hr').1
      exact tailTerm_eq_boxTermChain hL hcut h4e hUV hs hdU hrV hd hr'
    rw [hrew]
    have hmn : ∀ d ∈ Finset.Ioc a b, ∀ r ∈ Finset.Ioc u v, d * r ≤ N := by
      intro d hd r hr'
      exact_mod_cast ((hprod d hd r hr').trans
        (by nlinarith only [Nat.cast_nonneg (α := ℝ) N] : (1 - (1 / 32 : ℝ)) * (N : ℝ) ≤ (N : ℝ)))
    have hcard : ((Finset.Ioc a b).card : ℝ) * ((Finset.Ioc u v).card : ℝ) ≤ 4 * (N : ℝ) := by
      simp only [Nat.card_Ioc]
      have h1 : ((b - a : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast (Nat.sub_le b a).trans hb'
      have h2 : ((v - u : ℕ) : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast (Nat.sub_le v u).trans hv'
      exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)).trans (by nlinarith only [hmax])
    have hg : ∀ r ∈ Finset.Ioc u v, ‖betaTail N r‖ ≤ L := by
      intro r hr'
      exact betaTail_bound ((Finset.mem_Ioc.mp hr').2.trans hvN)
        (Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hr').1)
    have hsup : ∀ d ∈ Finset.Ioc a b, ∀ r ∈ Finset.Ioc u v,
        ‖boxTermChain N a b u v (lamOf N s) (betaTail N) (cm m N) d r‖ ≤ L ^ (2 : ℝ) := by
      intro d _ r hr'
      have hm1 : ‖clipped N a b muC d‖ ≤ 1 := by
        by_cases hh : supported N a b d
        · simpa only [clipped, ite_eq_left hh] using muC_norm d
        · simp [clipped, hh]
      have hr1 : ‖clipped N u v (betaTail N) r‖ ≤ L := by
        by_cases hh : supported N u v r
        · simpa only [clipped, ite_eq_left hh] using hg r hr'
        · simp [clipped, hh]; linarith
      have hdm1 : ‖∑ A ∈ divisorMarks N 7 (lamOf N s) (N - d * r), cm m N ((N - d * r) / A)‖ ≤ L :=
        divisorMarks_cm_norm_le hL hs (Nat.sub_le N (d * r))
      rw [boxTermChain, norm_mul, norm_mul, Real.rpow_two]
      calc ‖clipped N a b muC d‖ * ‖clipped N u v (betaTail N) r‖ *
              ‖∑ A ∈ divisorMarks N 7 (lamOf N s) (N - d * r), cm m N ((N - d * r) / A)‖
          ≤ (1 * L) * L :=
            mul_le_mul (mul_le_mul hm1 hr1 (norm_nonneg _) zero_le_one) hdm1 (norm_nonneg _)
              (by positivity)
        _ = L ^ 2 := by ring
    have hmode : ∀ t : ℝ, |t| ≤ L ^ (3 * (2 : ℝ) + 28) →
        ‖∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc u v,
            boxTermChain N a b u v (lamOf N s) (betaTail N) (cm m N) d r *
              ((d : ℂ) ^ (Complex.I * (t : ℂ)) * (r : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤
          κ * Real.sqrt Md * (N : ℝ) * L ^ (-(11 / 10 : ℝ)) := by
      intro t ht
      have ht' : |t| ≤ L ^ (34 : ℝ) := by simpa only [show 3 * (2 : ℝ) + 28 = 34 by norm_num] using ht
      exact hM s hs a b u v hr_orig (betaTail N) hg t ht'
    have hperron := hB (Finset.Ioc a b) (Finset.Ioc u v)
      (boxTermChain N a b u v (lamOf N s) (betaTail N) (cm m N))
      (κ * Real.sqrt Md * (N : ℝ) * L ^ (-(11 / 10 : ℝ))) (by positivity)
      (fun _ x => Nat.zero_lt_of_lt (Finset.mem_Ioc.mp x).1)
      (fun _ x => Nat.zero_lt_of_lt (Finset.mem_Ioc.mp x).1)
      hmn hcard hsup hmode
    apply hperron.trans
    have he1 : L ^ (1 / 100 : ℝ) * L ^ (-(11 / 10 : ℝ)) = L ^ (-(109 / 100 : ℝ)) := by
      rw [← Real.rpow_add hp]; norm_num
    have he2 : L ^ (-7 : ℝ) ≤ L ^ (-(109 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
    have hκK : κ ≤ Kbox := le_max_left _ _
    have h32K : (32 : ℝ) ≤ Kbox := le_max_right _ _
    have hNN : 0 ≤ (N : ℝ) * L ^ (-(109 / 100 : ℝ)) := by positivity
    calc L ^ (1 / 100 : ℝ) * (κ * Real.sqrt Md * (N : ℝ) * L ^ (-(11 / 10 : ℝ))) +
            32 * (N : ℝ) * L ^ (-7 : ℝ)
        = κ * Real.sqrt Md * ((N : ℝ) * (L ^ (1 / 100 : ℝ) * L ^ (-(11 / 10 : ℝ)))) +
            32 * (N : ℝ) * L ^ (-7 : ℝ) := by ring
      _ ≤ Kbox * Real.sqrt Md * ((N : ℝ) * L ^ (-(109 / 100 : ℝ))) +
            Kbox * ((N : ℝ) * L ^ (-(109 / 100 : ℝ))) := by
          rw [he1]
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκK hMd_nn) hNN
          · calc 32 * (N : ℝ) * L ^ (-7 : ℝ)
                ≤ 32 * (N : ℝ) * L ^ (-(109 / 100 : ℝ)) :=
                  mul_le_mul_of_nonneg_left he2 (by positivity)
              _ ≤ Kbox * ((N : ℝ) * L ^ (-(109 / 100 : ℝ))) := by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h32K hNN
      _ = Ebox := by dsimp [Ebox]; ring
  have hsupp : ∀ d ∈ Finset.Ioc (Ucut N) N, ∀ r ∈ Finset.Ioc (Vcut N) N,
      ¬ (N ≤ 4 * (d * r) ∧ 4 * (d * r) ≤ 3 * N) →
      (tailTerm N ⌊sharpCut N⌋₊ (Ucut N) (Vcut N) (EJ m N s) d r : ℂ) = 0 := by
    intro d _ r _ hnot
    simp [tailTerm, primeCenterF, hnot]
  have hcov := hS (fun d r => (tailTerm N ⌊sharpCut N⌋₊ (Ucut N) (Vcut N) (EJ m N s) d r : ℂ))
    Ebox hEbox hsupp hbox_est
  have hnorm_eq : ‖∑ d ∈ Finset.Ioc (Ucut N) N, ∑ r ∈ Finset.Ioc (Vcut N) N,
      (tailTerm N ⌊sharpCut N⌋₊ (Ucut N) (Vcut N) (EJ m N s) d r : ℂ)‖ =
      |remaining N ⌊sharpCut N⌋₊ (EJ m N s)| := by
    unfold remaining
    simp only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq] at hcov
  apply hcov.trans
  have hπ : L / Real.log 2 + 1 ≤ (1 / Real.log 2 + 1) * L := by
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]; linarith
  have hexp : L * L ^ (-(109 / 100 : ℝ)) = L ^ (-(9 / 100 : ℝ)) := by
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hp]; norm_num
  calc 256 * (L / Real.log 2 + 1) * Ebox
      ≤ 256 * ((1 / Real.log 2 + 1) * L) * Ebox :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hπ (by norm_num)) hEbox
    _ = C * (Real.sqrt Md + 1) * (N : ℝ) * (L * L ^ (-(109 / 100 : ℝ))) := by
        dsimp [C, Ebox]; ring
    _ = C * (Real.sqrt Md + 1) * (N : ℝ) * L ^ (-(9 / 100 : ℝ)) := by rw [hexp]

end
end KcOmegaLowerJ8
