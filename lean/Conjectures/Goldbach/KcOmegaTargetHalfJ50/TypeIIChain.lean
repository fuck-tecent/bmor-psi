import Conjectures.Goldbach.KcOmegaTargetHalfJ50.Bands
import Conjectures.Goldbach.KcOmegaTargetHalfJ50.KBlocks
import Conjectures.Goldbach.KcOmegaTargetHalfJ50.WindowBoxes
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2Assembly

/-!
Uniform Type II bilinear remainder bound over all chains `J ∈ Chains N k` (`7 ≤ k ≤ 25`)
for general window `[η N, (1 - η) N]` (`0 < η ≤ 1/4`) and uniform slack `g = gVal j`.
-/

namespace KcOmegaHalfJ50

open Finset Filter ArithmeticFunction KcThm26 Complex
open KcOmegaHalfJ50.Beta25 KcOmegaHalfJ50.KBlocks KcOmegaHalfJ50.WindowBoxes
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section

def sharpCutZ (ζ : ℝ) (N : ℕ) : ℝ := Real.exp ((Real.log (N : ℝ)) ^ ζ)

def supportedZ (ζ : ℝ) (N a b n : ℕ) : Prop :=
  a < n ∧ n ≤ b ∧ n.Coprime N ∧ ∀ p ∈ n.primeFactors, sharpCutZ ζ N < (p : ℝ)

def clippedZ (ζ : ℝ) (N a b : ℕ) (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if supportedZ ζ N a b n then g n else 0

def muC (m : ℕ) : ℂ := ((ArithmeticFunction.moebius m : ℤ) : ℂ)
def phase (t : ℝ) (n : ℕ) : ℂ := (n : ℂ) ^ (Complex.I * (t : ℂ))

def alphaModeZ (ζ : ℝ) (N a b : ℕ) (t : ℝ) (m : ℕ) : ℂ :=
  clippedZ ζ N a b muC m * phase t m

def normalizedBetaZ (ζ : ℝ) (N u v : ℕ) (t : ℝ) (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  (((Real.log (N : ℝ)) ^ (-ζ) : ℝ) : ℂ) * clippedZ ζ N u v g n * phase t n

def bilinearSumChain (N k : ℕ) (lam : ℕ → ℝ) (I₁ I₂ : Finset ℕ) (α β c : ℕ → ℂ) : ℂ :=
  ∑ m ∈ I₁, ∑ n ∈ I₂, α m * β n * ∑ a ∈ divisorMarks N k lam (N - m * n), c ((N - m * n) / a)

def boxTermChainZ (ζ : ℝ) (N k a b u v : ℕ) (lam : ℕ → ℝ) (g c : ℕ → ℂ) (m n : ℕ) : ℂ :=
  clippedZ ζ N a b muC m * clippedZ ζ N u v g n *
    ∑ A ∈ divisorMarks N k lam (N - m * n), c ((N - m * n) / A)

def tail (V n : ℕ) : ℝ :=
  ∑ m ∈ n.divisors.filter (V < ·), vonMangoldt m

def betaTail (N n : ℕ) : ℂ := (tail (Vcut N) n : ℝ)

def Rough (Z n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ Z → ¬ p ∣ n

def roughInd (Z v : ℕ) : ℝ :=
  if Rough Z v then 1 else 0

def tailTermW (N Z _U V : ℕ) (η : ℝ) (fam : Finset ℕ) (d r : ℕ) : ℝ :=
  (μ d : ℝ) * tail V r * roughInd Z (d * r) * primeWindowF N η fam (d * r)

def remainingW (N Z : ℕ) (η : ℝ) (fam : Finset ℕ) : ℝ :=
  ∑ d ∈ Finset.Ioc (Ucut N) N, ∑ r ∈ Finset.Ioc (Vcut N) N,
    tailTermW N Z (Ucut N) (Vcut N) η fam d r

def chainScalesK (k N : ℕ) : ℕ :=
  ⌈2 * (Real.log (N : ℝ)) ^ (thetaK k) / Real.log 2⌉₊ + 1

/-- Uniform lower scale threshold covering `kB0` and `4 * kTwist + 20` for all `k ∈ [7, 25]`. -/
def B0Max (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 7 25,
    (max 0 (max (kB0 k (thetaK k) (gVal j)) (4 * kTwist k (thetaK k) (gVal j) + 20)) + 100)

/-! ### External theorem interfaces (supplied in entry glue file) -/

def SmallTwistsStmt : Prop :=
  ∀ {δ A₀ A₁ G₀ ζ : ℝ},
    0 < δ → δ ≤ 1 / 2 → 0 < A₀ → 0 < A₁ → 0 < G₀ → 0 < ζ → ζ < 1 →
    ∀ᶠ N : ℕ in atTop, ∀ (M a b : ℕ),
      (N : ℝ) ^ δ ≤ (M : ℝ) → M ≤ N → M ≤ a → b ≤ 2 * M →
      ∀ t : ℝ, |t| ≤ (Real.log (N : ℝ)) ^ G₀ →
        CondM N A₀ A₁ M (alphaModeZ ζ N a b t)

def PrimeTwistStmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (a b : ℕ),
    χ ≠ 1 → 3 ≤ a → a ≤ b → 1 ≤ Real.log (a : ℝ) →
    ‖∑ p ∈ (Finset.Icc a b).filter Nat.Prime,
        χ (p : ZMod q) * (p : ℂ) ^ (Complex.I * (t : ℂ))‖ ≤
      (2 + (|t| + 1) * (Real.log (b : ℝ) - Real.log (a : ℝ))) *
        (C * Real.sqrt (b : ℝ) * (Real.log (2 * (q : ℝ) * (b : ℝ))) ^ 2)

/-! ### 1. Elementary parameter and mode lemmas -/

lemma gVal_le_kg {j k : ℕ} (hk : 7 ≤ k) : gVal j ≤ kg k (thetaK k) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hden : (0 : ℝ) < 2 * (k : ℝ) + 4 := by linarith
  have h1 : gVal j ≤ 1 / 1000000 := gVal_le_ppm j
  unfold kg
  refine le_min (by linarith) ?_
  rw [thetaK_eq]
  have hnum : ((k : ℝ) - 6) - (2 * (k : ℝ) + 4) * (((k : ℝ) - 6) / (2 * (k : ℝ) + 4) - 1 / 10000) =
      (2 * (k : ℝ) + 4) / 10000 := by
    field_simp [hden.ne']
    ring
  rw [hnum, div_div, le_div_iff₀ (by positivity)]
  nlinarith

lemma kA0_pos_of_k {j k : ℕ} (hj : 1 ≤ j) (hk : k ∈ Finset.Icc 7 25) :
    0 < kA0 k (thetaK k) (gVal j) := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  have hEp := kEPure_gt_three hk1 (thetaK_pos hk1 hk2) (gVal_pos hj) (gVal_le_kg hk1)
  unfold kA0; linarith

lemma kTwist_pos_of_k {j k : ℕ} (hj : 1 ≤ j) (hk : k ∈ Finset.Icc 7 25) :
    0 < kTwist k (thetaK k) (gVal j) := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  have hg0 := gVal_pos hj
  have hg1 := gVal_le_ppm j
  have hEp := kEPure_gt_three hk1 (thetaK_pos hk1 hk2) hg0 (gVal_le_kg hk1)
  have hA0 := kA0_pos_of_k hj hk
  have hE0 : 0 < kE0 k (thetaK k) (gVal j) := by unfold kE0; linarith
  have hE : 0 < kE k (thetaK k) (gVal j) := by unfold kE kZeta kC; linarith
  have hC : 0 < kC (gVal j) := hg0
  unfold kTwist KcThm26.majorTwist
  dsimp only
  linarith

lemma kB0_le_B0Max {j k : ℕ} (hk : k ∈ Finset.Icc 7 25) :
    kB0 k (thetaK k) (gVal j) ≤ B0Max j := by
  have hterm : kB0 k (thetaK k) (gVal j) ≤
      max 0 (max (kB0 k (thetaK k) (gVal j)) (4 * kTwist k (thetaK k) (gVal j) + 20)) + 100 := by
    have h1 := le_max_left (kB0 k (thetaK k) (gVal j)) (4 * kTwist k (thetaK k) (gVal j) + 20)
    have h2 := le_max_right (0 : ℝ) (max (kB0 k (thetaK k) (gVal j)) (4 * kTwist k (thetaK k) (gVal j) + 20))
    linarith
  refine hterm.trans (Finset.single_le_sum
    (f := fun m => max 0 (max (kB0 m (thetaK m) (gVal j)) (4 * kTwist m (thetaK m) (gVal j) + 20)) + 100)
    (fun m _ => by
      have h0 : (0 : ℝ) ≤ max 0 (max (kB0 m (thetaK m) (gVal j)) (4 * kTwist m (thetaK m) (gVal j) + 20)) :=
        le_max_left _ _
      linarith) hk)

lemma twist_le_B0Max {j k : ℕ} (hk : k ∈ Finset.Icc 7 25) :
    4 * kTwist k (thetaK k) (gVal j) + 20 ≤ B0Max j := by
  have hterm : 4 * kTwist k (thetaK k) (gVal j) + 20 ≤
      max 0 (max (kB0 k (thetaK k) (gVal j)) (4 * kTwist k (thetaK k) (gVal j) + 20)) + 100 := by
    have h1 := le_max_right (kB0 k (thetaK k) (gVal j)) (4 * kTwist k (thetaK k) (gVal j) + 20)
    have h2 := le_max_right (0 : ℝ) (max (kB0 k (thetaK k) (gVal j)) (4 * kTwist k (thetaK k) (gVal j) + 20))
    linarith
  refine hterm.trans (Finset.single_le_sum
    (f := fun m => max 0 (max (kB0 m (thetaK m) (gVal j)) (4 * kTwist m (thetaK m) (gVal j) + 20)) + 100)
    (fun m _ => by
      have h0 : (0 : ℝ) ≤ max 0 (max (kB0 m (thetaK m) (gVal j)) (4 * kTwist m (thetaK m) (gVal j) + 20)) :=
        le_max_left _ _
      linarith) hk)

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

lemma mode_coeffs_chainZ {g : ℝ} (hg0 : 0 < g) {N a b u v : ℕ} (hL : 1 ≤ Real.log (N : ℝ))
    (f : ℕ → ℂ) (hf : ∀ n ∈ Finset.Ioc u v, ‖f n‖ ≤ Real.log (N : ℝ)) (t : ℝ) :
    Coeffs N (kC g) (kZeta g) a b u v
      (alphaModeZ (kZeta g) N a b t) (normalizedBetaZ (kZeta g) N u v t f) ∧
    (∀ n ∈ Finset.Ioc u v, normalizedBetaZ (kZeta g) N u v t f n ≠ 0 →
      ∀ p : ℕ, p.Prime → p ∣ n → sharpCutZ (kZeta g) N < (p : ℝ)) := by
  let L := Real.log (N : ℝ)
  have hp : 0 < L := by dsimp [L]; linarith
  have hlc : 1 ≤ L ^ (kC g) := Real.one_le_rpow hL hg0.le
  have zeroA (m : ℕ) (hm : ¬ supportedZ (kZeta g) N a b m) : alphaModeZ (kZeta g) N a b t m = 0 := by
    simp [alphaModeZ, clippedZ, hm]
  have zeroB (n : ℕ) (hn : ¬ supportedZ (kZeta g) N u v n) : normalizedBetaZ (kZeta g) N u v t f n = 0 := by
    simp [normalizedBetaZ, clippedZ, hn]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m
    by_cases hm : supportedZ (kZeta g) N a b m
    · rw [alphaModeZ, clippedZ, ite_eq_left hm, norm_mul, phase_norm (by have := hm.1; omega), mul_one]
      exact (muC_norm m).trans hlc
    · rw [zeroA m hm, norm_zero]; exact zero_le_one.trans hlc
  · intro n
    by_cases hn : supportedZ (kZeta g) N u v n
    · rw [normalizedBetaZ, clippedZ, ite_eq_left hn, norm_mul, norm_mul,
        phase_norm (by have := hn.1; omega), mul_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
      change L ^ (-(kZeta g)) * ‖f n‖ ≤ L ^ (kC g)
      apply (mul_le_mul_of_nonneg_left (hf n (Finset.mem_Ioc.mpr ⟨hn.1, hn.2.1⟩))
        (Real.rpow_nonneg hp.le _)).trans
      change L ^ (-(kZeta g)) * L ≤ L ^ (kC g)
      nth_rw 2 [← Real.rpow_one L]
      rw [← Real.rpow_add hp]
      apply Real.rpow_le_rpow_of_exponent_le hL
      unfold kZeta kC; linarith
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

lemma mode_identity_chainZ {ζ : ℝ} {N k a b u v : ℕ} (hL : 0 < Real.log (N : ℝ)) (lam : ℕ → ℝ)
    (g c : ℕ → ℂ) (t : ℝ) :
    ∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc u v,
        boxTermChainZ ζ N k a b u v lam g c m n * (phase t m * phase t n) =
      (((Real.log (N : ℝ)) ^ ζ : ℝ) : ℂ) *
        bilinearSumChain N k lam (Finset.Ioc a b) (Finset.Ioc u v)
          (alphaModeZ ζ N a b t) (normalizedBetaZ ζ N u v t g) c := by
  let w := (Real.log (N : ℝ)) ^ ζ
  have hw : (w : ℂ) * (((Real.log (N : ℝ)) ^ (-ζ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hL, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]
  unfold bilinearSumChain
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold boxTermChainZ alphaModeZ normalizedBetaZ
  change _ = (w : ℂ) * _
  linear_combination
    -(clippedZ ζ N a b muC m * clippedZ ζ N u v g n *
      (∑ A ∈ divisorMarks N k lam (N - m * n), c ((N - m * n) / A)) *
      (phase t m * phase t n)) * hw

/-! ### 2. General `HypP` for arbitrary `A0, A1 > 0` and `lam₁ ∈ [(4*A1 + 20) log log N, (log N)^(1/2)]` -/

theorem hypP_general_k (hPT : PrimeTwistStmt) {A0 A1 : ℝ} (hA0 : 0 < A0) (hA1 : 0 < A1) :
    ∀ᶠ N : ℕ in atTop, ∀ lam₁ : ℝ,
      (4 * A1 + 20) * Real.log (Real.log (N : ℝ)) ≤ lam₁ →
      lam₁ ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) →
      HypP N A0 A1 lam₁ := by
  obtain ⟨C, hC, h⟩ := hPT
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ A0 ≤ (n : ℝ) := by
    have hf := (isLittleO_log_rpow_rpow_atTop A0 (by norm_num : (0 : ℝ) < 1)).bound zero_lt_one
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hf, eventually_ge_atTop (2 : ℕ)]
      with n hn _
    change ‖(Real.log (n : ℝ)) ^ A0‖ ≤ 1 * ‖(n : ℝ) ^ (1 : ℝ)‖ at hn
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg _) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)] using hn
  have hcutN : ∀ᶠ N : ℕ in atTop, Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) ≤ (N : ℝ) := by
    filter_upwards [hl.eventually (eventually_rpow_le_rpow (c := 2) (a := 1 / 2) (b := 1)
      (by norm_num)), eventually_ge_atTop (1 : ℕ)] with N hle hN
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    change 2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) at hle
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
  have hAl : 1 ≤ L ^ A1 := Real.one_le_rpow hL1 hA1.le
  intro lam₁ hlam_lo hlam_hi κ hk hkL _ χ hχ t ht P hlo hhi a b ha hb
  have hlo' : L ^ (4 * A1 + 20) / 2 ≤ P := by
    have hexp : L ^ (4 * A1 + 20) ≤ Real.exp lam₁ := by
      rw [Real.rpow_def_of_pos hLp]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith
  have hx : P ≤ (N : ℝ) :=
    hhi.trans ((Real.exp_le_exp.mpr (by linarith)).trans hcut)
  have hlower : 100 ≤ L ^ (4 * A1 + 20) :=
    hL100.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : (1 : ℝ) ≤ 4 * A1 + 20))
  have hp0 : 0 < P := by linarith
  by_cases hab : a ≤ b
  swap
  · rw [Finset.Icc_eq_empty hab]
    simpa using mul_nonneg hp0.le (Real.rpow_nonneg (Real.log_natCast_nonneg N) (-A1))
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
  have hfactor : 2 + (|t| + 1) * (Real.log (b : ℝ) - Real.log (a : ℝ)) ≤ 4 * L ^ A1 := by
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
  have hbpow : L ^ (2 * A1 + 3) ≤ Real.sqrt P := by
    apply (Real.le_sqrt (Real.rpow_nonneg hLp.le _) hp0.le).mpr
    have hbig : 2 * L ^ (2 * (2 * A1 + 3)) ≤ L ^ (4 * A1 + 20) := by
      calc 2 * L ^ (2 * (2 * A1 + 3))
          ≤ L ^ (1 : ℝ) * L ^ (2 * (2 * A1 + 3)) := by
            rw [Real.rpow_one]; gcongr; linarith
        _ = L ^ (1 + 2 * (2 * A1 + 3)) := by rw [Real.rpow_add hLp]
        _ ≤ L ^ (4 * A1 + 20) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le]; push_cast
    rw [mul_comm (2 * A1 + 3)]
    linarith only [hbig, hlo']
  have hsave : (128 * C) * L ^ (2 * A1 + 2) ≤ Real.sqrt P := by
    calc (128 * C) * L ^ (2 * A1 + 2)
        ≤ L * L ^ (2 * A1 + 2) := by gcongr; linarith
      _ = L ^ (2 * A1 + 3) := by
          nth_rw 1 [← Real.rpow_one L]
          rw [← Real.rpow_add hLp]
          congr 1; ring
      _ ≤ Real.sqrt P := hbpow
  change _ ≤ P * L ^ (-A1)
  apply hbound.trans
  calc (2 + (|t| + 1) * (Real.log (b : ℝ) - Real.log (a : ℝ))) *
          (C * Real.sqrt (b : ℝ) * (Real.log (2 * ((N * κ : ℕ) : ℝ) * (b : ℝ))) ^ 2)
      ≤ (4 * L ^ A1) * (C * (2 * Real.sqrt P) * (4 * L) ^ 2) :=
        mul_le_mul hfactor (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hC.le)
          (pow_le_pow_left₀ hlog0 hlog_mod 2) (sq_nonneg _) (by positivity))
          (by positivity) (by positivity)
    _ = Real.sqrt P * ((128 * C) * L ^ (2 * A1 + 2)) * L ^ (-A1) := by
        rw [Real.rpow_add hLp, show 2 * A1 = A1 + A1 by ring,
          Real.rpow_add hLp, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          Real.rpow_neg hLp.le]
        field_simp
        norm_num
    _ ≤ Real.sqrt P * Real.sqrt P * L ^ (-A1) := by gcongr
    _ = P * L ^ (-A1) := by rw [Real.mul_self_sqrt hp0.le]

/-! ### 3. Weighted Cauchy-Schwarz with `cJlog` and per-chain uniform mode estimate -/

lemma cauchy_scale_cJlog {j N k : ℕ} (J : Finset ℕ) (hL : 1 < Real.log (N : ℝ)) (lam : ℕ → ℝ)
    (ηb : ℝ → ℝ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) (hY : 1 ≤ Y) :
    ‖∑ q ∈ Finset.Icc 1 N, cJlog j N k J q * SY N k lam ηb I₁ I₂ α β Y q‖ ^ 2 ≤
      ((Real.log 4 + 4) * Real.log (N : ℝ) * ((N : ℝ) / (Y : ℝ)) *
        (∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ))) * QY N k lam ηb I₁ I₂ α β Y := by
  set S := fun q => SY N k lam ηb I₁ I₂ α β Y q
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
  have hsplit : ∑ q ∈ Finset.Icc 1 N, cJlog j N k J q * S q = ∑ q ∈ T, cJlog j N k J q * S q := by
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
  have hcm : ∑ q ∈ T, ‖cJlog j N k J q‖ ^ 2 ≤
      (Real.log 4 + 4) * Real.log (N : ℝ) * ((N : ℝ) / (Y : ℝ)) *
        (∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcut (fun _ _ _ => sq_nonneg _)).trans
      (cJlog_l2_moment J hL hY)
  have hnorm : ‖∑ q ∈ T, cJlog j N k J q * S q‖ ≤ ∑ q ∈ T, ‖cJlog j N k J q‖ * ‖S q‖ := by
    simpa only [norm_mul] using norm_sum_le T (fun q => cJlog j N k J q * S q)
  have hsub : ∑ q ∈ T, ‖S q‖ ^ 2 ≤ QY N k lam ηb I₁ I₂ α β Y :=
    Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun _ _ _ => sq_nonneg _)
  rw [hsplit]
  apply (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
  apply (Finset.sum_mul_sq_le_sq_mul_sq T (fun q => ‖cJlog j N k J q‖) (fun q => ‖S q‖)).trans
  exact mul_le_mul hcm hsub (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hcm)

lemma scale_sum_cJlog {j N k Msc : ℕ} (J : Finset ℕ) {lam : ℕ → ℝ} {I₁ I₂ : Finset ℕ}
    {α β : ℕ → ℂ} {K E : ℝ}
    (hL : 1 < Real.log (N : ℝ)) (hK : 0 ≤ K)
    (hmn : ∀ m' ∈ I₁, ∀ n ∈ I₂, m' * n < N)
    (hA : ∀ a, 1 ≤ a → a ≤ N → InA N k lam a → 2 ≤ a ∧ a ≤ 2 ^ Msc)
    (hQ : ∀ m ∈ Finset.range Msc, (AY N k lam (2 ^ m)).Nonempty →
      QY N k lam bump0 I₁ I₂ α β (2 ^ m) ≤ K * (N : ℝ) * ((2 ^ m : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ (-E)) :
    ‖bilinearSumChain N k lam I₁ I₂ α β (cJlog j N k J)‖ ≤
      (Msc : ℝ) * (Real.sqrt ((Real.log 4 + 4) * K) * Real.sqrt (∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ)) *
        (N : ℝ) * (Real.log (N : ℝ)) ^ ((1 - E) / 2)) := by
  let L := Real.log (N : ℝ)
  have hp : 0 < L := by dsimp [L]; linarith
  let Md := ∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ)
  have hMd : 0 ≤ Md := Finset.sum_nonneg fun _ _ => by positivity
  let K' := (Real.log 4 + 4) * K
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  have hde := decomp N k lam Msc I₁ I₂ α β (cJlog j N k J) (divisorMarks N k lam)
    (fun u a => by simp only [divisorMarks, Finset.mem_filter]) hmn hA
  change ‖∑ m' ∈ I₁, ∑ n ∈ I₂, _‖ ≤ _
  rw [hde]
  apply (norm_sum_le _ _).trans
  have hs : ∀ m ∈ Finset.range Msc,
      ‖∑ q ∈ Finset.Icc 1 N, cJlog j N k J q * SY N k lam bump0 I₁ I₂ α β (2 ^ m) q‖ ≤
        Real.sqrt K' * Real.sqrt Md * (N : ℝ) * L ^ ((1 - E) / 2) := by
    intro m hm
    have hr : 0 ≤ Real.sqrt K' * Real.sqrt Md * (N : ℝ) * L ^ ((1 - E) / 2) := by positivity
    by_cases hne : (AY N k lam (2 ^ m)).Nonempty
    swap
    · simpa only [fun q => SY_empty N k lam bump0 I₁ I₂ α β _ q hne, mul_zero,
        Finset.sum_const_zero, norm_zero] using hr
    have hy : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
    have hy' : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have hcs := cauchy_scale_cJlog (j := j) (k := k) J hL lam bump0 I₁ I₂ α β (2 ^ m) hy
    have hform := hQ m hm hne
    have hpow : (L ^ ((1 - E) / 2)) ^ 2 = L * L ^ (-E) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le,
        show ((1 - E) / 2) * (2 : ℕ) = 1 + (-E) by push_cast; ring,
        Real.rpow_add hp, Real.rpow_one]
    have hbd : ‖∑ q ∈ Finset.Icc 1 N, cJlog j N k J q * SY N k lam bump0 I₁ I₂ α β (2 ^ m) q‖ ^ 2 ≤
        (Real.sqrt K' * Real.sqrt Md * (N : ℝ) * L ^ ((1 - E) / 2)) ^ 2 := by
      calc _ ≤ ((Real.log 4 + 4) * L * ((N : ℝ) / ((2 ^ m : ℕ) : ℝ)) * Md) *
              (K * (N : ℝ) * ((2 ^ m : ℕ) : ℝ) * L ^ (-E)) :=
            hcs.trans (mul_le_mul_of_nonneg_left hform (by positivity))
        _ = K' * Md * (N : ℝ) ^ 2 * (L * L ^ (-E)) := by dsimp [K']; field_simp
        _ = (Real.sqrt K' * Real.sqrt Md * (N : ℝ) * L ^ ((1 - E) / 2)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK', Real.sq_sqrt hMd, hpow]
    exact le_of_sq_le_sq hbd hr
  calc _ ≤ ∑ _m ∈ Finset.range Msc, Real.sqrt K' * Real.sqrt Md * (N : ℝ) * L ^ ((1 - E) / 2) :=
        Finset.sum_le_sum hs
    _ = _ := by simp [K', Md, L]

lemma AJ_le_exp_thetaK {j N k : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    (hk : k ∈ Finset.Icc 7 25) {J : Finset ℕ} (hJ : J ∈ Chains N k)
    {a : ℕ} (ha : a ∈ AJ N J) :
    (a : ℝ) ≤ Real.exp (2 * (Real.log (N : ℝ)) ^ (thetaK k)) := by
  obtain ⟨hpow, _⟩ := Finset.mem_filter.mp hJ
  obtain ⟨hJsub, _⟩ := Finset.mem_powersetCard.mp hpow
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
  have hf' := Fintype.mem_piFinset.mp hf
  have hsum_two : ∀ B : ℕ, ∑ i ∈ Finset.range (B + 1), ((2 : ℕ) ^ i : ℝ) ≤ 2 * ((2 : ℕ) ^ B : ℝ) := by
    intro B; induction B with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, pow_succ]; push_cast at *; linarith
  have hsubR : J ⊆ Finset.range (Bk N k + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (hJsub hi)).2)
  have hsumJ : ∑ i : J, ((2 : ℕ) ^ (i : ℕ) : ℝ) ≤ 2 * ((2 : ℕ) ^ (Bk N k) : ℝ) := by
    rw [Finset.sum_coe_sort]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubR (fun _ _ _ => by positivity)).trans (hsum_two (Bk N k))
  rw [Nat.cast_prod]
  calc ∏ i : J, (f i : ℝ) ≤ ∏ i : J, Real.exp (((2 : ℕ) ^ (i : ℕ) : ℝ) * lamBase N) :=
         Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
           (fun i _ => (Finset.mem_filter.mp (hf' i)).2.2.2.1)
    _ = Real.exp ((∑ i : J, ((2 : ℕ) ^ (i : ℕ) : ℝ)) * lamBase N) := by
         rw [Finset.sum_mul, Real.exp_sum]
    _ ≤ Real.exp (2 * (((2 : ℕ) ^ (Bk N k) : ℝ) * lamBase N)) := by
         apply Real.exp_le_exp.mpr
         have hlam0 : 0 ≤ lamBase N := by linarith [hS.hlam1]
         have := mul_le_mul_of_nonneg_right hsumJ hlam0
         linarith
    _ ≤ Real.exp (2 * (Real.log (N : ℝ)) ^ (thetaK k)) := by
         apply Real.exp_le_exp.mpr; linarith [hS.hBk_upper k hk]

lemma chainScalesK_cover {j N k : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    (hk : k ∈ Finset.Icc 7 25) {J : Finset ℕ} (hJ : J ∈ Chains N k)
    {a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (hInA : InA N k (lamOf N J) a) :
    2 ≤ a ∧ a ≤ 2 ^ chainScalesK k N := by
  have ha : a ∈ AJ N J := by
    rw [AJ_eq_InA hS hk hJ]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, hInA⟩
  have haP := AJ_props hS hk hJ ha
  refine ⟨haP.2.1, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil : 2 * (Real.log (N : ℝ)) ^ (thetaK k) / Real.log 2 ≤ (chainScalesK k N : ℝ) := by
    unfold chainScalesK
    have h1 := Nat.le_ceil (2 * (Real.log (N : ℝ)) ^ (thetaK k) / Real.log 2)
    push_cast; linarith
  have hexp : 2 * (Real.log (N : ℝ)) ^ (thetaK k) ≤ (chainScalesK k N : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).mp hceil
  have h2pow : Real.exp (2 * (Real.log (N : ℝ)) ^ (thetaK k)) ≤ ((2 ^ chainScalesK k N : ℕ) : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by linarith)
  exact_mod_cast (AJ_le_exp_thetaK hS hk hJ ha).trans h2pow

lemma chainScalesK_upper {k N : ℕ} (hk : k ∈ Finset.Icc 7 25) (hL : 1 ≤ Real.log (N : ℝ)) :
    (chainScalesK k N : ℝ) ≤ (2 / Real.log 2 + 2) * (Real.log (N : ℝ)) ^ (thetaK k) := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  have hθ0 := thetaK_pos hk1 hk2
  have h1 : 1 ≤ (Real.log (N : ℝ)) ^ (thetaK k) := Real.one_le_rpow hL hθ0.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfl : (⌈2 * (Real.log (N : ℝ)) ^ (thetaK k) / Real.log 2⌉₊ : ℝ) ≤
      2 * (Real.log (N : ℝ)) ^ (thetaK k) / Real.log 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  unfold chainScalesK
  push_cast
  calc (⌈2 * (Real.log (N : ℝ)) ^ (thetaK k) / Real.log 2⌉₊ : ℝ) + 1
      ≤ 2 * (Real.log (N : ℝ)) ^ (thetaK k) / Real.log 2 + 2 := by linarith
    _ ≤ (2 / Real.log 2 + 2) * (Real.log (N : ℝ)) ^ (thetaK k) := by
        rw [add_mul, div_mul_eq_mul_div]; linarith

lemma lamOf_one_le_half {j N k : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    (hk : k ∈ Finset.Icc 7 25) {J : Finset ℕ} (hJ : J ∈ Chains N k) :
    lamOf N J 1 ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨hpow, _⟩ := Finset.mem_filter.mp hJ
  obtain ⟨hJsub, hJcard⟩ := Finset.mem_powersetCard.mp hpow
  have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
  simp only [lamOf, le_refl, show 1 ≤ J.card by omega, and_self, dite_eq_left]
  let idx := J.orderEmbOfFin rfl ⟨0, by omega⟩
  have hidx_mem : idx ∈ J := Finset.orderEmbOfFin_mem J rfl ⟨0, by omega⟩
  have hidx_le : idx - 1 ≤ Bk N 25 := by
    have h1 := (Finset.mem_Icc.mp (hJsub hidx_mem)).2
    have h2 := Bk_le_Bk25 hS hk
    omega
  have hpow2 : ((2 : ℕ) ^ (idx - 1) : ℝ) ≤ ((2 : ℕ) ^ (Bk N 25) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hidx_le
  have hhalf : ((2 : ℕ) ^ (Bk N 25) : ℝ) * lamBase N ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) :=
    Real.exp_le_exp.mp hS.hBk_half
  exact (mul_le_mul_of_nonneg_right hpow2 (by linarith [hS.hlam1])).trans hhalf

lemma family_of_ge_B0 {N k : ℕ} {lam : ℕ → ℝ} {B0 B1 θ2 : ℝ}
    (hF : Family N k lam B1 θ2) (hB : B0 ≤ B1) (hL2 : 0 ≤ Real.log (Real.log (N : ℝ))) :
    Family N k lam B0 θ2 :=
  ⟨(mul_le_mul_of_nonneg_right hB hL2).trans hF.1, hF.2.1, hF.2.2⟩

theorem uniform_modes_chain_k (hST : SmallTwistsStmt) (hPT : PrimeTwistStmt)
    {j k : ℕ} (hj : 1 ≤ j) (hk : k ∈ Finset.Icc 7 25) {η : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ J ∈ Chains N k, ∀ a b u v : ℕ, Ranges N (3 / 100) (η / 8) a u a b u v →
      ∀ f : ℕ → ℂ, (∀ n ∈ Finset.Ioc u v, ‖f n‖ ≤ Real.log (N : ℝ)) →
      ∀ t : ℝ, |t| ≤ (Real.log (N : ℝ)) ^ (34 : ℝ) →
        ‖∑ m' ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc u v,
            boxTermChainZ (zetaVal j) N k a b u v (lamOf N J) f (cJlog j N k J) m' n *
              (phase t m' * phase t n)‖ ≤
          κ * Real.sqrt (∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ)) * (N : ℝ) *
            (Real.log (N : ℝ)) ^ (zetaVal j + thetaK k + (1 - kE k (thetaK k) (gVal j)) / 2) := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  have hθ0 := thetaK_pos hk1 hk2
  have hθb := thetaK_lt_bound hk1 hk2
  have hg0 := gVal_pos hj
  have hgkg := gVal_le_kg (j := j) hk1
  have hηc0 : 0 < η / 8 := by linarith
  have hηc2 : η / 8 ≤ 1 / 2 := by linarith
  obtain ⟨K, hK, hkb⟩ := k_blocks hk1 hθ0 hθb hg0 hgkg (δ := 3 / 100) (ηc := η / 8)
    (by norm_num) (by norm_num) hηc0 hηc2
  have hA0 := kA0_pos_of_k hj hk
  have hA1 := kTwist_pos_of_k hj hk
  have hζb := zetaVal_bounds hj
  have hst := hST (δ := 3 / 100) (A₀ := kA0 k (thetaK k) (gVal j))
    (A₁ := kTwist k (thetaK k) (gVal j)) (G₀ := 34) (ζ := zetaVal j)
    (by norm_num) (by norm_num) hA0 hA1 (by norm_num) (by linarith [hζb.1]) hζb.2
  have hpt := hypP_general_k hPT hA0 hA1
  let κ := (2 / Real.log 2 + 2) * Real.sqrt ((Real.log 4 + 4) * K)
  have hκ : 0 < κ := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [κ]; positivity
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hkb, hst, hpt, eventually_nested_scales hj (B0Max j) hη0 hη4]
    with N hb hS hP hNS
  let L := Real.log (N : ℝ)
  have hL : 1 < L := by dsimp [L]; linarith [hNS.hL2]
  have hp : 0 < L := by linarith
  have hN' : (0 : ℝ) < (N : ℝ) := by have := hNS.hN2; positivity
  intro J hJ a b u v hr f hf t ht
  obtain ⟨had, hud, hmin, hmax, haa, hb', huu, hv', hprod⟩ := hr
  have hu1 : (1 : ℝ) ≤ (u : ℝ) :=
    (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by have := hNS.hN2; omega))
      (by norm_num : (0 : ℝ) ≤ 3 / 100)).trans hud
  have haN : a ≤ N := by
    exact_mod_cast ((by nlinarith only [mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg a)] :
      (a : ℝ) ≤ (a : ℝ) * (u : ℝ)).trans hmax)
  have hF_big : Family N k (lamOf N J) (B0Max j) (thetaK k) := family_lamOf hNS hk hJ
  have hF : Family N k (lamOf N J) (kB0 k (thetaK k) (gVal j)) (thetaK k) :=
    family_of_ge_B0 hF_big (kB0_le_B0Max hk) (by linarith [hNS.hL2_pos])
  have hζeq : kZeta (gVal j) = zetaVal j := rfl
  have hco := mode_coeffs_chainZ (a := a) (b := b) hg0 hL.le f hf t
  rw [hζeq] at hco
  have hcm := hS a a b had haN haa hb' t ht
  have hlam1_lo : (4 * kTwist k (thetaK k) (gVal j) + 20) * Real.log (Real.log (N : ℝ)) ≤ lamOf N J 1 :=
    (mul_le_mul_of_nonneg_right (twist_le_B0Max hk) (by linarith [hNS.hL2_pos])).trans hF_big.1
  have hPs : HypP N (kA0 k (thetaK k) (gVal j)) (kTwist k (thetaK k) (gVal j)) (lamOf N J 1) :=
    hP (lamOf N J 1) hlam1_lo (lamOf_one_le_half hNS hk hJ)
  have hq := hb (lamOf N J) hF a u a b u v ⟨had, hud, hmin, hmax, haa, hb', huu, hv', hprod⟩
    (alphaModeZ (zetaVal j) N a b t) (normalizedBetaZ (zetaVal j) N u v t f)
    (by rw [hζeq]; exact hco.1) (by intro n hn hne p hpp hd; rw [hζeq]; exact hco.2 n hn hne p hpp hd) hcm hPs
  have hmn : ∀ m' ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc u v, m' * n < N := by
    intro m' hm' n hn
    exact_mod_cast ((hprod m' hm' n hn).trans_lt
      (by nlinarith only [hN', hηc0] : (1 - η / 8) * (N : ℝ) < (N : ℝ)))
  have hA : ∀ a', 1 ≤ a' → a' ≤ N → InA N k (lamOf N J) a' → 2 ≤ a' ∧ a' ≤ 2 ^ chainScalesK k N :=
    fun a' h1 h2 hIn => chainScalesK_cover hNS hk hJ h1 h2 hIn
  have hh := scale_sum_cJlog (j := j) (N := N) (k := k) (Msc := chainScalesK k N) J
    (lam := lamOf N J) (α := alphaModeZ (zetaVal j) N a b t)
    (β := normalizedBetaZ (zetaVal j) N u v t f) (E := kE k (thetaK k) (gVal j))
    hL hK.le hmn hA (by
      intro m _ hAY
      have h1 := hq (2 ^ m) (Nat.one_le_pow _ _ (by decide)) hAY
      exact h1.trans (by gcongr))
  rw [mode_identity_chainZ hp, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  let Md := ∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ)
  have hMd_nn : 0 ≤ Real.sqrt Md := Real.sqrt_nonneg _
  apply (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hp.le _)).trans
  have hJ_ub := chainScalesK_upper hk hL.le
  have hpow_comb : L ^ (zetaVal j) * L ^ (thetaK k) * L ^ ((1 - kE k (thetaK k) (gVal j)) / 2) =
      L ^ (zetaVal j + thetaK k + (1 - kE k (thetaK k) (gVal j)) / 2) := by
    rw [← Real.rpow_add hp, ← Real.rpow_add hp]
  calc L ^ (zetaVal j) * ((chainScalesK k N : ℝ) *
          (Real.sqrt ((Real.log 4 + 4) * K) * Real.sqrt Md * (N : ℝ) *
            L ^ ((1 - kE k (thetaK k) (gVal j)) / 2)))
      ≤ L ^ (zetaVal j) * (((2 / Real.log 2 + 2) * L ^ (thetaK k)) *
          (Real.sqrt ((Real.log 4 + 4) * K) * Real.sqrt Md * (N : ℝ) *
            L ^ ((1 - kE k (thetaK k) (gVal j)) / 2))) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ_ub (by positivity))
          (Real.rpow_nonneg hp.le _)
    _ = κ * Real.sqrt Md * (N : ℝ) *
          (L ^ (zetaVal j) * L ^ (thetaK k) * L ^ ((1 - kE k (thetaK k) (gVal j)) / 2)) := by
        dsimp [κ]; ring
    _ = κ * Real.sqrt Md * (N : ℝ) *
          L ^ (zetaVal j + thetaK k + (1 - kE k (thetaK k) (gVal j)) / 2) := by rw [hpow_comb]

/-! ### 4. From uniform modes to `|remainingW N (Zcut j N) η (EJtr j N k J)|` and total sum -/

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

lemma rough_iff_sharpZ {ζ : ℝ} {N n : ℕ} (hn : 0 < n) :
    Rough ⌊sharpCutZ ζ N⌋₊ n ↔ ∀ p ∈ n.primeFactors, sharpCutZ ζ N < (p : ℝ) := by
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

lemma cJlog_im_zero (j N k : ℕ) (J : Finset ℕ) (m : ℕ) : (cJlog j N k J m).im = 0 := by
  unfold cJlog
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  split_ifs
  · exact Complex.ofReal_im _
  · simp

lemma primeWindowF_eq_marks_complex {j N k : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    (hη0 : 0 < η) (hk : k ∈ Finset.Icc 7 25) {J : Finset ℕ} (hJ : J ∈ Chains N k)
    {v : ℕ} (hv_lo : loWin N η ≤ v) (hv_hi : v ≤ hiWin N η) :
    (primeWindowF N η (EJtr j N k J) v : ℂ) =
      ∑ a ∈ divisorMarks N k (lamOf N J) (N - v), cJlog j N k J ((N - v) / a) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, primeWindowF_eq_marks hS hη0 hk hJ hv_lo hv_hi]
  · rw [Complex.ofReal_im, Complex.im_sum]
    symm; exact Finset.sum_eq_zero fun a _ => cJlog_im_zero j N k J _

lemma tailTermW_eq_boxTermChainZ {j N k a b u v d r : ℕ} {B0 η : ℝ}
    (hS : NestedScales j N B0 η) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hk : k ∈ Finset.Icc 7 25) {J : Finset ℕ} (hJ : J ∈ Chains N k)
    (hUe : (N : ℝ) ^ (1 / 100 : ℝ) < η * (Ucut N : ℝ))
    (hUV : Ucut N ≤ Vcut N)
    (hdU : Ucut N < d) (hrV : Vcut N < r)
    (hd : d ∈ Finset.Ioc a b) (hr : r ∈ Finset.Ioc u v) :
    (tailTermW N (Zcut j N) (Ucut N) (Vcut N) η (EJtr j N k J) d r : ℂ) =
      if loWin N η ≤ d * r ∧ d * r ≤ hiWin N η then
        boxTermChainZ (zetaVal j) N k a b u v (lamOf N J) (betaTail N) (cJlog j N k J) d r
      else 0 := by
  have hdp : 0 < d := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hd).1
  have hrp : 0 < r := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hr).1
  have hUpos : 0 < Ucut N := by
    have h1 : (0 : ℝ) < (N : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos (by have := hS.hN2; positivity) _
    have h2 : (0 : ℝ) < (Ucut N : ℝ) := by nlinarith
    exact_mod_cast h2
  by_cases hwin : loWin N η ≤ d * r ∧ d * r ≤ hiWin N η
  · rw [ite_eq_left hwin]
    unfold boxTermChainZ
    rw [← primeWindowF_eq_marks_complex hS hη0 hk hJ hwin.1 hwin.2]
    by_cases hF : primeWindowF N η (EJtr j N k J) (d * r) = 0
    · simp [tailTermW, hF]
    have hcop_dr : d.Coprime N ∧ r.Coprime N := by
      rw [primeWindowF, ite_eq_left hwin] at hF
      obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hF
      have hcond : e ∣ N - d * r ∧ ((N - d * r) / e).Prime := by
        by_contra hc; exact hne (ite_eq_right hc)
      have heP := EJtr_props hS hk hJ he
      set q := (N - d * r) / e
      have heq : e * q = N - d * r := Nat.mul_div_cancel' hcond.1
      have hdrN : d * r ≤ N := hwin.2.trans (by have := hS.hWin_ord.2.2; omega)
      have hhi : (hiWin N η : ℝ) ≤ (1 - η) * (N : ℝ) := Nat.floor_le (by
        have := hS.hN2; nlinarith)
      have hNv_ge : η * (N : ℝ) ≤ ((N - d * r : ℕ) : ℝ) := by
        have hdrR : ((d * r : ℕ) : ℝ) ≤ (hiWin N η : ℝ) := by exact_mod_cast hwin.2
        rw [Nat.cast_sub hdrN]; linarith
      have hlt_Uq : N < Ucut N * q := by
        have he_lt : (e : ℝ) < η * (Ucut N : ℝ) := heP.2.1.trans_lt hUe
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hcond.2.pos
        have hprodR : ((e * q : ℕ) : ℝ) < η * (Ucut N : ℝ) * (q : ℝ) := by
          rw [Nat.cast_mul]; exact mul_lt_mul_of_pos_right he_lt hqpos
        have hN_lt : η * (N : ℝ) < η * ((Ucut N : ℝ) * (q : ℝ)) := by
          rw [← heq] at hNv_ge; linarith
        have hN_lt' : (N : ℝ) < ((Ucut N * q : ℕ) : ℝ) := by
          rw [Nat.cast_mul]; nlinarith
        exact_mod_cast hN_lt'
      have hdq : d < q := by
        have h1 : d * Ucut N < d * r := Nat.mul_lt_mul_of_pos_left (hUV.trans_lt hrV) hdp
        have h2 : d * Ucut N < q * Ucut N := lt_trans (lt_of_lt_of_le h1 hdrN) (Nat.mul_comm q (Ucut N) ▸ hlt_Uq)
        exact Nat.lt_of_mul_lt_mul_right h2
      have hrq : r < q := by
        have h1 : Ucut N * r < d * r := Nat.mul_lt_mul_of_pos_right hdU hrp
        have h2 : Ucut N * r < Ucut N * q := lt_trans (lt_of_lt_of_le h1 hdrN) hlt_Uq
        exact Nat.lt_of_mul_lt_mul_left h2
      exact ⟨coprime_below_cofactor_local heP.2.2.1 hcond.2 heq (dvd_mul_right d r) hdp hdq,
        coprime_below_cofactor_local heP.2.2.1 hcond.2 heq (dvd_mul_left r d) hrp hrq⟩
    have hZeq : Zcut j N = ⌊sharpCutZ (zetaVal j) N⌋₊ := rfl
    have eq₁ : clippedZ (zetaVal j) N a b muC d = muC d * (roughInd (Zcut j N) d : ℝ) := by
      by_cases r1 : Rough (Zcut j N) d
      · have s1 : supportedZ (zetaVal j) N a b d :=
          ⟨(Finset.mem_Ioc.mp hd).1, (Finset.mem_Ioc.mp hd).2, hcop_dr.1,
            (rough_iff_sharpZ hdp).mp (hZeq ▸ r1)⟩
        simp [clippedZ, s1, roughInd, r1]
      · have s1 : ¬ supportedZ (zetaVal j) N a b d :=
          fun h => r1 (hZeq.symm ▸ (rough_iff_sharpZ hdp).mpr h.2.2.2)
        simp [clippedZ, s1, roughInd, r1]
    have eq₂ : clippedZ (zetaVal j) N u v (betaTail N) r =
        betaTail N r * (roughInd (Zcut j N) r : ℝ) := by
      by_cases r2 : Rough (Zcut j N) r
      · have s2 : supportedZ (zetaVal j) N u v r :=
          ⟨(Finset.mem_Ioc.mp hr).1, (Finset.mem_Ioc.mp hr).2, hcop_dr.2,
            (rough_iff_sharpZ hrp).mp (hZeq ▸ r2)⟩
        simp [clippedZ, s2, roughInd, r2]
      · have s2 : ¬ supportedZ (zetaVal j) N u v r :=
          fun h => r2 (hZeq.symm ▸ (rough_iff_sharpZ hrp).mpr h.2.2.2)
        simp [clippedZ, s2, roughInd, r2]
    rw [eq₁, eq₂, tailTermW, rough_mul_local]
    unfold muC betaTail
    push_cast
    ring
  · simp [tailTermW, primeWindowF, hwin]

theorem remaining_chain_bound_k (hST : SmallTwistsStmt) (hPT : PrimeTwistStmt)
    {j k : ℕ} (hj : 1 ≤ j) (hk : k ∈ Finset.Icc 7 25) {η : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ J ∈ Chains N k,
        |remainingW N (Zcut j N) η (EJtr j N k J)| ≤
          C * (Real.sqrt (∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ)) + 1) * (N : ℝ) *
            (Real.log (N : ℝ)) ^ (-(3 * gVal j)) := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  have hg0 := gVal_pos hj
  have hg1 : gVal j ≤ 1 := (gVal_le_ppm j).trans (by norm_num)
  have hsave := kSaving_lower hk1 hg0 (gVal_le_kg hk1)
  obtain ⟨κ, hκ, hmodes⟩ := uniform_modes_chain_k hST hPT hj hk hη0 hη4
  obtain ⟨Ccov, hCcov, hSC⟩ := spectral_cover_window hη0 hη4
  have hBH := box_with_height_window hη0 hη4 hg0 hg1 (d := 2) (by norm_num)
  let Kbox := max κ 32
  have hKbox : 0 < Kbox := lt_of_lt_of_le hκ (le_max_left _ _)
  let C := Ccov * (1 / Real.log 2 + 1) * Kbox
  have hC : 0 < C := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  have hUe : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / 100 : ℝ) < η * (Ucut N : ℝ) := by
    have hgr := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop (2 / η)
    filter_upwards [hgr, eventually_ge_atTop (2 : ℕ)] with N h2 hN
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (3 / 50 : ℝ))
    have hmul : 2 < η * (N : ℝ) ^ (1 / 20 : ℝ) := by
      have := (div_lt_iff₀ hη0).mp h2
      dsimp only [Function.comp_apply] at this
      linarith
    have hprod : 2 * (N : ℝ) ^ (1 / 100 : ℝ) < η * (N : ℝ) ^ (3 / 50 : ℝ) := by
      calc 2 * (N : ℝ) ^ (1 / 100 : ℝ)
          < (η * (N : ℝ) ^ (1 / 20 : ℝ)) * (N : ℝ) ^ (1 / 100 : ℝ) :=
            mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hNp _)
        _ = η * ((N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ)) := by ring
        _ = η * (N : ℝ) ^ (3 / 50 : ℝ) := by rw [← Real.rpow_add hNp]; norm_num
    unfold Ucut
    nlinarith
  filter_upwards [hmodes, hBH, hSC, eventually_nested_scales hj (B0Max j) hη0 hη4, hUe]
    with N hM hB hS hNS hUeN
  let L := Real.log (N : ℝ)
  have hL : 1 < L := by dsimp [L]; linarith [hNS.hL2]
  have hp : 0 < L := by linarith
  have hUV : Ucut N ≤ Vcut N :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ N by have := hNS.hN2; omega)) (by norm_num))
  let αexp := zetaVal j + thetaK k + (1 - kE k (thetaK k) (gVal j)) / 2
  have hα_bound : αexp + gVal j ≤ -(1 + 3 * gVal j) := by
    dsimp [αexp]; unfold kZeta at hsave; unfold zetaVal at *; linarith
  intro J hJ
  let Md := ∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ)
  have hMd_nn : 0 ≤ Real.sqrt Md := Real.sqrt_nonneg _
  let Ebox := Kbox * (Real.sqrt Md + 1) * (N : ℝ) * L ^ (-(1 + 3 * gVal j))
  have hEbox : 0 ≤ Ebox := by dsimp [Ebox]; positivity
  have hbox_est : ∀ a b u v : ℕ, Ucut N ≤ a → b ≤ N → Vcut N ≤ u → v ≤ N →
      Ranges N (3 / 100) (η / 8) a u a b u v →
      ‖∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc u v,
          (tailTermW N (Zcut j N) (Ucut N) (Vcut N) η (EJtr j N k J) d r : ℂ)‖ ≤ Ebox := by
    intro a b u v haU hbN huV hvN hr
    have hr_orig := hr
    obtain ⟨_, _, _, hmax, _, hb', _, hv', hprod⟩ := hr
    have hrew : (∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc u v,
        (tailTermW N (Zcut j N) (Ucut N) (Vcut N) η (EJtr j N k J) d r : ℂ)) =
        ∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc u v,
          (if loWin N η ≤ d * r ∧ d * r ≤ hiWin N η then
            boxTermChainZ (zetaVal j) N k a b u v (lamOf N J) (betaTail N) (cJlog j N k J) d r else 0) := by
      refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun r hr' => ?_
      have hdU : Ucut N < d := lt_of_le_of_lt haU (Finset.mem_Ioc.mp hd).1
      have hrV : Vcut N < r := lt_of_le_of_lt huV (Finset.mem_Ioc.mp hr').1
      exact tailTermW_eq_boxTermChainZ hNS hη0 hη4 hk hJ hUeN hUV hdU hrV hd hr'
    rw [hrew]
    have hmn : ∀ d ∈ Finset.Ioc a b, ∀ r ∈ Finset.Ioc u v, d * r ≤ N := by
      intro d hd r hr'
      exact_mod_cast ((hprod d hd r hr').trans
        (by nlinarith only [Nat.cast_nonneg (α := ℝ) N, hη0] : (1 - η / 8) * (N : ℝ) ≤ (N : ℝ)))
    have hmn_lt : ∀ d ∈ Finset.Ioc a b, ∀ r ∈ Finset.Ioc u v, d * r < N := by
      intro d hd r hr'
      have hNp : (0 : ℝ) < (N : ℝ) := by have := hNS.hN2; positivity
      exact_mod_cast ((hprod d hd r hr').trans_lt
        (by nlinarith only [hNp, hη0] : (1 - η / 8) * (N : ℝ) < (N : ℝ)))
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
        ‖boxTermChainZ (zetaVal j) N k a b u v (lamOf N J) (betaTail N) (cJlog j N k J) d r‖ ≤ L ^ (2 : ℝ) := by
      intro d hd r hr'
      have hm1 : ‖clippedZ (zetaVal j) N a b muC d‖ ≤ 1 := by
        by_cases hh : supportedZ (zetaVal j) N a b d
        · simpa only [clippedZ, ite_eq_left hh] using muC_norm d
        · simp [clippedZ, hh]
      have hr1 : ‖clippedZ (zetaVal j) N u v (betaTail N) r‖ ≤ L := by
        by_cases hh : supportedZ (zetaVal j) N u v r
        · simpa only [clippedZ, ite_eq_left hh] using hg r hr'
        · simp [clippedZ, hh]; linarith
      have hw1 : 1 ≤ N - d * r := by have := hmn_lt d hd r hr'; omega
      have hdm1 : ‖∑ A ∈ divisorMarks N k (lamOf N J) (N - d * r), cJlog j N k J ((N - d * r) / A)‖ ≤ L :=
        divisorMarks_cJlog_norm_le hj hNS hk hJ hw1 (Nat.sub_le N (d * r))
      rw [boxTermChainZ, norm_mul, norm_mul, Real.rpow_two]
      calc ‖clippedZ (zetaVal j) N a b muC d‖ * ‖clippedZ (zetaVal j) N u v (betaTail N) r‖ *
              ‖∑ A ∈ divisorMarks N k (lamOf N J) (N - d * r), cJlog j N k J ((N - d * r) / A)‖
          ≤ (1 * L) * L :=
            mul_le_mul (mul_le_mul hm1 hr1 (norm_nonneg _) zero_le_one) hdm1 (norm_nonneg _)
              (by positivity)
        _ = L ^ 2 := by ring
    have hmode : ∀ t : ℝ, |t| ≤ L ^ (3 * (2 : ℝ) + 28) →
        ‖∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc u v,
            boxTermChainZ (zetaVal j) N k a b u v (lamOf N J) (betaTail N) (cJlog j N k J) d r *
              ((d : ℂ) ^ (Complex.I * (t : ℂ)) * (r : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤
          κ * Real.sqrt Md * (N : ℝ) * L ^ αexp := by
      intro t ht
      have ht' : |t| ≤ L ^ (34 : ℝ) := by simpa only [show 3 * (2 : ℝ) + 28 = 34 by norm_num] using ht
      exact hM J hJ a b u v hr_orig (betaTail N) hg t ht'
    have hperron := hB (Finset.Ioc a b) (Finset.Ioc u v)
      (boxTermChainZ (zetaVal j) N k a b u v (lamOf N J) (betaTail N) (cJlog j N k J))
      (κ * Real.sqrt Md * (N : ℝ) * L ^ αexp) (by positivity)
      (fun _ x => Nat.zero_lt_of_lt (Finset.mem_Ioc.mp x).1)
      (fun _ x => Nat.zero_lt_of_lt (Finset.mem_Ioc.mp x).1)
      hmn hcard hsup hmode
    apply hperron.trans
    have he1 : L ^ (gVal j) * L ^ αexp ≤ L ^ (-(1 + 3 * gVal j)) := by
      rw [← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
    have he2 : L ^ (-7 : ℝ) ≤ L ^ (-(1 + 3 * gVal j)) :=
      Real.rpow_le_rpow_of_exponent_le hL.le (by linarith [gVal_le_ppm j])
    have hκK : κ ≤ Kbox := le_max_left _ _
    have h32K : (32 : ℝ) ≤ Kbox := le_max_right _ _
    have hNN : 0 ≤ (N : ℝ) * L ^ (-(1 + 3 * gVal j)) := by positivity
    calc L ^ (gVal j) * (κ * Real.sqrt Md * (N : ℝ) * L ^ αexp) + 32 * (N : ℝ) * L ^ (-7 : ℝ)
        = κ * Real.sqrt Md * ((N : ℝ) * (L ^ (gVal j) * L ^ αexp)) + 32 * (N : ℝ) * L ^ (-7 : ℝ) := by ring
      _ ≤ Kbox * Real.sqrt Md * ((N : ℝ) * L ^ (-(1 + 3 * gVal j))) +
            Kbox * ((N : ℝ) * L ^ (-(1 + 3 * gVal j))) := by
          apply add_le_add
          · calc κ * Real.sqrt Md * ((N : ℝ) * (L ^ (gVal j) * L ^ αexp))
                ≤ κ * Real.sqrt Md * ((N : ℝ) * L ^ (-(1 + 3 * gVal j))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he1 (Nat.cast_nonneg _)) (by positivity)
              _ ≤ Kbox * Real.sqrt Md * ((N : ℝ) * L ^ (-(1 + 3 * gVal j))) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκK hMd_nn) hNN
          · calc 32 * (N : ℝ) * L ^ (-7 : ℝ)
                ≤ 32 * (N : ℝ) * L ^ (-(1 + 3 * gVal j)) :=
                  mul_le_mul_of_nonneg_left he2 (by positivity)
              _ ≤ Kbox * ((N : ℝ) * L ^ (-(1 + 3 * gVal j))) := by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h32K hNN
      _ = Ebox := by dsimp [Ebox]; ring
  have hsupp : ∀ d ∈ Finset.Ioc (Ucut N) N, ∀ r ∈ Finset.Ioc (Vcut N) N,
      ¬ (loWin N η ≤ d * r ∧ d * r ≤ hiWin N η) →
      (tailTermW N (Zcut j N) (Ucut N) (Vcut N) η (EJtr j N k J) d r : ℂ) = 0 := by
    intro d _ r _ hnot
    simp [tailTermW, primeWindowF, hnot]
  have hcov := hS (fun d r => (tailTermW N (Zcut j N) (Ucut N) (Vcut N) η (EJtr j N k J) d r : ℂ))
    Ebox hEbox hsupp hbox_est
  have hnorm_eq : ‖∑ d ∈ Finset.Ioc (Ucut N) N, ∑ r ∈ Finset.Ioc (Vcut N) N,
      (tailTermW N (Zcut j N) (Ucut N) (Vcut N) η (EJtr j N k J) d r : ℂ)‖ =
      |remainingW N (Zcut j N) η (EJtr j N k J)| := by
    unfold remainingW
    simp only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq] at hcov
  apply hcov.trans
  have hπ : L / Real.log 2 + 1 ≤ (1 / Real.log 2 + 1) * L := by
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]; linarith
  have hexp : L * L ^ (-(1 + 3 * gVal j)) = L ^ (-(3 * gVal j)) := by
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hp]
    congr 1; ring
  calc Ccov * (L / Real.log 2 + 1) * Ebox
      ≤ Ccov * ((1 / Real.log 2 + 1) * L) * Ebox :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hπ hCcov.le) hEbox
    _ = C * (Real.sqrt Md + 1) * (N : ℝ) * (L * L ^ (-(1 + 3 * gVal j))) := by
        dsimp [C, Ebox]; ring
    _ = C * (Real.sqrt Md + 1) * (N : ℝ) * L ^ (-(3 * gVal j)) := by rw [hexp]

/-- Total Type II remainder summed over all `7 ≤ k ≤ 25` and `J ∈ Chains N k` is `o(N)`. -/
theorem remaining_total_bound (hM : mertensWindowStmt) (hST : SmallTwistsStmt) (hPT : PrimeTwistStmt)
    {j : ℕ} (hj : 1 ≤ j) {η δ : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k,
        |remainingW N (Zcut j N) η (EJtr j N k J)| ≤ δ * (N : ℝ) := by
  have hall : ∀ k ∈ Finset.Icc 7 25, ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ J ∈ Chains N k, |remainingW N (Zcut j N) η (EJtr j N k J)| ≤
        C * (Real.sqrt (∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ)) + 1) * (N : ℝ) *
          (Real.log (N : ℝ)) ^ (-(3 * gVal j)) := fun k hk =>
    remaining_chain_bound_k hST hPT hj hk hη0 hη4
  choose Cf hCf_pos hCf_ev using hall
  let Cmax : ℝ := ∑ k ∈ Finset.Icc 7 25, if hk : k ∈ Finset.Icc 7 25 then Cf k hk else 0
  have hCmax_pos : 0 < Cmax := by
    have h7 : (7 : ℕ) ∈ Finset.Icc 7 25 := by decide
    have h1 := hCf_pos 7 h7
    have h2 : (if hk : (7 : ℕ) ∈ Finset.Icc 7 25 then Cf 7 hk else 0) ≤ Cmax :=
      Finset.single_le_sum (f := fun k => if hk : k ∈ Finset.Icc 7 25 then Cf k hk else 0)
        (fun k hk => by rw [dif_pos hk]; exact (hCf_pos k hk).le) h7
    simp only [h7, dite_true] at h2
    linarith
  have hCf_le : ∀ k (hk : k ∈ Finset.Icc 7 25), Cf k hk ≤ Cmax := fun k hk => by
    have h2 : (if hk' : k ∈ Finset.Icc 7 25 then Cf k hk' else 0) ≤ Cmax :=
      Finset.single_le_sum (f := fun k' => if hk' : k' ∈ Finset.Icc 7 25 then Cf k' hk' else 0)
        (fun k' hk' => by rw [dif_pos hk']; exact (hCf_pos k' hk').le) hk
    simpa only [hk, dite_true] using h2
  have hev_all : ∀ᶠ N : ℕ in atTop, ∀ k ∈ Finset.Icc 7 25, ∀ J ∈ Chains N k,
      |remainingW N (Zcut j N) η (EJtr j N k J)| ≤
        Cmax * (Real.sqrt (∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ)) + 1) * (N : ℝ) *
          (Real.log (N : ℝ)) ^ (-(3 * gVal j)) := by
    have hf : ∀ᶠ N : ℕ in atTop, ∀ k ∈ Finset.Icc 7 25, ∀ J ∈ Chains N k,
        |remainingW N (Zcut j N) η (EJtr j N k J)| ≤
          (if hk : k ∈ Finset.Icc 7 25 then Cf k hk else 0) *
            (Real.sqrt (∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ)) + 1) * (N : ℝ) *
            (Real.log (N : ℝ)) ^ (-(3 * gVal j)) := by
      rw [Filter.eventually_all_finset]
      intro k hk
      filter_upwards [hCf_ev k hk] with N hN J hJ
      simpa only [hk, dite_true] using hN J hJ
    filter_upwards [hf] with N hN k hk J hJ
    have h1 := hN k hk J hJ
    simp only [hk, dite_true] at h1
    apply h1.trans
    have hle := hCf_le k hk
    have hnn : 0 ≤ (Real.sqrt (∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ)) + 1) * (N : ℝ) *
        (Real.log (N : ℝ)) ^ (-(3 * gVal j)) := by
      have hLnn : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
      positivity
    nlinarith
  -- Show 38 * Cmax * (2 * L2)^(j + 25) * L^(-(3 * gVal j)) ≤ δ eventually
  let Mexp : ℕ := j + 25
  have hMexp : 0 < Mexp := by dsimp [Mexp]; omega
  let Dconst : ℝ := 38 * Cmax * (2 : ℝ) ^ Mexp / δ + 1
  have hDconst : 0 < Dconst := by dsimp [Dconst]; positivity
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hdecay : ∀ᶠ N : ℕ in atTop,
      38 * Cmax * (2 * Real.log (Real.log (N : ℝ))) ^ Mexp *
        (Real.log (N : ℝ)) ^ (-(3 * gVal j)) ≤ δ := by
    have hg0 := gVal_pos hj
    have hpow : ∀ᶠ L : ℝ in atTop, Dconst * (Real.log L) ^ Mexp ≤ L ^ (3 * gVal j) := by
      have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (3 * gVal j) / (Mexp : ℝ) by positivity)).bound
        (show 0 < 1 / Dconst ^ (1 / (Mexp : ℝ)) by positivity)
      filter_upwards [h1, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)]
        with L hL hlog1 h1L
      have hLp : 0 < L := by linarith
      have hMp : (0 : ℝ) < (Mexp : ℝ) := by exact_mod_cast hMexp
      simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Real.log L by linarith),
        abs_of_nonneg (Real.rpow_nonneg hLp.le _)] at hL
      have hpt := pow_le_pow_left₀ (show 0 ≤ Real.log L by linarith) hL Mexp
      rw [mul_pow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hLp.le,
        div_mul_cancel₀ _ hMp.ne'] at hpt
      have hconst : (1 / Dconst ^ (1 / (Mexp : ℝ))) ^ Mexp = 1 / Dconst := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hDconst.le,
          one_div_mul_cancel hMp.ne', Real.rpow_one, one_div]
      rw [hconst] at hpt
      have hmul := mul_le_mul_of_nonneg_left hpt hDconst.le
      calc Dconst * (Real.log L) ^ Mexp ≤ Dconst * (1 / Dconst * L ^ (3 * gVal j)) := hmul
        _ = L ^ (3 * gVal j) := by field_simp
    filter_upwards [hlog.eventually hpow, hlog.eventually_ge_atTop (4 : ℝ)] with N hN hL4
    let L := Real.log (N : ℝ)
    let L2 := Real.log L
    change 4 ≤ L at hL4
    have hLp : 0 < L := by linarith
    have hL2nn : 0 ≤ L2 := Real.log_nonneg (by linarith)
    rw [mul_pow, Real.rpow_neg hLp.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hLp _)]
    have hDle : 38 * Cmax * (2 : ℝ) ^ Mexp / δ ≤ Dconst := by dsimp [Dconst]; linarith
    have hmul := (mul_le_mul_of_nonneg_right hDle (pow_nonneg hL2nn Mexp)).trans hN
    have hmul2 := (div_le_iff₀ hδ).mp (by
      calc 38 * Cmax * (2 : ℝ) ^ Mexp * L2 ^ Mexp / δ
          = (38 * Cmax * (2 : ℝ) ^ Mexp / δ) * L2 ^ Mexp := by ring
        _ ≤ L ^ (3 * gVal j) := hmul)
    linarith
  filter_upwards [hev_all, DJtr_inv_sum_le hM j, eventually_nested_scales hj (B0Max j) hη0 hη4, hdecay]
    with N hRem hDJ hNS hDec
  let L := Real.log (N : ℝ)
  let L2 := Real.log L
  have h2L2 : 1 ≤ 2 * L2 := by dsimp [L2, L]; linarith [hNS.hL2_pos]
  have hper_k : ∀ k ∈ Finset.Icc 7 25,
      ∑ J ∈ Chains N k, |remainingW N (Zcut j N) η (EJtr j N k J)| ≤
        2 * Cmax * (2 * L2) ^ Mexp * (N : ℝ) * L ^ (-(3 * gVal j)) := by
    intro k hk
    have hper_J : ∀ J ∈ Chains N k,
        |remainingW N (Zcut j N) η (EJtr j N k J)| ≤
          2 * Cmax * (2 * L2) ^ j * (N : ℝ) * L ^ (-(3 * gVal j)) := by
      intro J hJ
      have h1 := hRem k hk J hJ
      have hMd : ∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ) ≤ (2 * L2) ^ j := hDJ k hk J hJ
      have hpow1 : (1 : ℝ) ≤ (2 * L2) ^ j := one_le_pow₀ h2L2
      have hsqrt : Real.sqrt (∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ)) ≤ (2 * L2) ^ j :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have hadd : Real.sqrt (∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ)) + 1 ≤ 2 * (2 * L2) ^ j := by linarith
      have hLnn : 0 ≤ L ^ (-(3 * gVal j)) := Real.rpow_nonneg (by linarith [hNS.hL2]) _
      calc |remainingW N (Zcut j N) η (EJtr j N k J)|
          ≤ Cmax * (Real.sqrt (∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ)) + 1) * (N : ℝ) * L ^ (-(3 * gVal j)) := h1
        _ ≤ Cmax * (2 * (2 * L2) ^ j) * (N : ℝ) * L ^ (-(3 * gVal j)) := by
            have := mul_le_mul_of_nonneg_left hadd hCmax_pos.le
            have := mul_le_mul_of_nonneg_right this (mul_nonneg (Nat.cast_nonneg N) hLnn)
            linarith
        _ = 2 * Cmax * (2 * L2) ^ j * (N : ℝ) * L ^ (-(3 * gVal j)) := by ring
    have hCh : ((Chains N k).card : ℝ) ≤ (2 * L2) ^ 25 :=
      (Chains_card_le hNS hk).trans (pow_le_pow_right₀ h2L2 (Finset.mem_Icc.mp hk).2)
    calc ∑ J ∈ Chains N k, |remainingW N (Zcut j N) η (EJtr j N k J)|
        ≤ ∑ _J ∈ Chains N k, (2 * Cmax * (2 * L2) ^ j * (N : ℝ) * L ^ (-(3 * gVal j))) :=
          Finset.sum_le_sum hper_J
      _ = ((Chains N k).card : ℝ) * (2 * Cmax * (2 * L2) ^ j * (N : ℝ) * L ^ (-(3 * gVal j))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * L2) ^ 25 * (2 * Cmax * (2 * L2) ^ j * (N : ℝ) * L ^ (-(3 * gVal j))) :=
          mul_le_mul_of_nonneg_right hCh (by
            have hLnn : 0 ≤ L ^ (-(3 * gVal j)) := Real.rpow_nonneg (by linarith [hNS.hL2]) _
            positivity)
      _ = 2 * Cmax * ((2 * L2) ^ j * (2 * L2) ^ 25) * (N : ℝ) * L ^ (-(3 * gVal j)) := by ring
      _ = 2 * Cmax * (2 * L2) ^ Mexp * (N : ℝ) * L ^ (-(3 * gVal j)) := by
          rw [← pow_add]
  calc ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, |remainingW N (Zcut j N) η (EJtr j N k J)|
      ≤ ∑ _k ∈ Finset.Icc 7 25, (2 * Cmax * (2 * L2) ^ Mexp * (N : ℝ) * L ^ (-(3 * gVal j))) :=
        Finset.sum_le_sum hper_k
    _ = ((Finset.Icc 7 25).card : ℝ) * (2 * Cmax * (2 * L2) ^ Mexp * (N : ℝ) * L ^ (-(3 * gVal j))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (38 * Cmax * (2 * L2) ^ Mexp * L ^ (-(3 * gVal j))) * (N : ℝ) := by
        rw [Nat.card_Icc]; norm_num; ring
    _ ≤ δ * (N : ℝ) := mul_le_mul_of_nonneg_right hDec (Nat.cast_nonneg N)

end
end KcOmegaHalfJ50
