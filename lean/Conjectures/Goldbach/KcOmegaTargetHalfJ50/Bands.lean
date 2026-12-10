import Mathlib
import Conjectures.Goldbach.KcOmegaTargetHalfJ50.Beta25
import Conjectures.Goldbach.KcOmegaNestedWeightV2
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2Defs

namespace KcOmegaHalfJ50
open Finset Filter ArithmeticFunction KcOmegaHalfJ50.Beta25
open scoped BigOperators Classical
noncomputable section

/-- Mertens second theorem interface (supplied in entry glue from `BinaryShiftShortMixedEnergy`). -/
def mertensWindowStmt : Prop :=
  ∃ (C M : ℝ), 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      (Real.log (Real.log x) + M)| ≤ C / Real.log x

/-- Twin-prime constant `C₂`. -/
def C2 : ℝ :=
  ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

/-- Singular series factor `S(K)`. -/
def S0 (K : ℕ) : ℝ :=
  2 * C2 * ∏ p ∈ K.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Squarefree `j`-almost-prime Goldbach count `π_{j,b}(N)`. -/
def piJb (j N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p =>
    Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card

theorem C2_pos : 0 < C2 := by
  let f : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
  have hf : Summable f := by
    have major := (Real.summable_one_div_nat_add_rpow (-1) 2).2 (by norm_num)
    refine Summable.of_nonneg_of_le ?_ ?_ major
    · intro p; dsimp [f]; split_ifs <;> positivity
    · intro p
      simp only [Real.rpow_two, sq_abs, ← sub_eq_add_neg]
      dsimp [f]; split_ifs <;> first | exact le_rfl | positivity
  have hfac : ∀ p : ℕ, (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) = 1 + -f p := by
    intro p; dsimp [f]; split_ifs <;> ring
  have hpos : ∀ p : ℕ, 0 < (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
    intro p
    split_ifs with h
    · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
      have hsq : 1 < ((p : ℝ) - 1) ^ 2 := by nlinarith
      exact sub_pos.mpr ((div_lt_one (by linarith)).2 hsq)
    · norm_num
  unfold C2
  rw [← Real.rexp_tsum_eq_tprod hpos]
  · exact Real.exp_pos _
  · simpa only [hfac] using Real.summable_log_one_add_of_summable hf.neg

theorem S0_ge_two_C2 (K : ℕ) : 2 * C2 ≤ S0 K := by
  unfold S0
  apply le_mul_of_one_le_right (by positivity [C2_pos])
  have hones : (∏ _p ∈ K.primeFactors.filter (fun p => 2 < p), (1 : ℝ)) = 1 := by simp
  apply hones.symm.le.trans
  refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_
  have hp2 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact (one_le_div (by linarith)).2 (by linarith)

theorem S0_pos (K : ℕ) : 0 < S0 K :=
  lt_of_lt_of_le (by positivity [C2_pos]) (S0_ge_two_C2 K)

theorem S0_mul_coprime_ge {N e : ℕ} (hN : 2 ≤ N) (he : 1 ≤ e) (hcop : e.Coprime N) :
    S0 N ≤ S0 (N * e) := by
  unfold S0
  rw [Nat.primeFactors_mul (by omega) (by omega), Finset.filter_union]
  have hdisj : Disjoint (N.primeFactors.filter (fun p => 2 < p))
      (e.primeFactors.filter (fun p => 2 < p)) := by
    rw [Finset.disjoint_left]
    intro p hpN hpe
    have h1 : p ∣ N := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpN).1
    have h2 : p ∣ e := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpe).1
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpN).1
    exact hpr.ne_one (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd h2 h1))
  rw [Finset.prod_union hdisj, ← mul_assoc]
  apply le_mul_of_one_le_right (S0_pos N).le
  have hones : (∏ _p ∈ e.primeFactors.filter (fun p => 2 < p), (1 : ℝ)) = 1 := by simp
  apply hones.symm.le.trans
  refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_
  have hp2 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact (one_le_div (by linarith)).2 (by linarith)

/-! ### 1. Nested K = 25 system matching `KcOmegaNestedWeightV2` -/

def gVal (j : ℕ) : ℝ := min (1 / (10000 * (j : ℝ))) (1 / 1000000)
def zetaVal (j : ℕ) : ℝ := 1 - gVal j
def Zcut (j N : ℕ) : ℕ := ⌊Real.exp ((Real.log (N : ℝ)) ^ (zetaVal j))⌋₊
def lamBase (N : ℕ) : ℝ := (Real.log (Real.log (N : ℝ))) ^ 2

def Bk (N k : ℕ) : ℕ :=
  ⌊Real.log ((Real.log (N : ℝ)) ^ (thetaK k) / lamBase N) / Real.log 2⌋₊

lemma gVal_pos {j : ℕ} (hj : 1 ≤ j) : 0 < gVal j := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  unfold gVal
  exact lt_min (by positivity) (by norm_num)

lemma gVal_le_ppm (j : ℕ) : gVal j ≤ 1 / 1000000 := min_le_right _ _

lemma gVal_mul_j_le {j : ℕ} (hj : 1 ≤ j) : (j : ℝ) * gVal j ≤ 1 / 10000 := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hle : gVal j ≤ 1 / (10000 * (j : ℝ)) := min_le_left _ _
  calc (j : ℝ) * gVal j ≤ (j : ℝ) * (1 / (10000 * (j : ℝ))) :=
         mul_le_mul_of_nonneg_left hle hj0.le
       _ = 1 / 10000 := by field_simp

lemma zetaVal_bounds {j : ℕ} (hj : 1 ≤ j) : (99 / 100 : ℝ) < zetaVal j ∧ zetaVal j < 1 := by
  have h0 := gVal_pos hj
  have h1 := gVal_le_ppm j
  unfold zetaVal
  constructor <;> linarith

/-- Exact `KcOmegaNestedWeightV2` prime bands `P_i`. -/
def Pblock (N i : ℕ) : Finset ℕ :=
  (Finset.range (Nat.floor (Real.exp (((2 : ℕ) ^ i : ℝ) * lamBase N)) + 1)).filter
    (fun p => Nat.Prime p ∧
      Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lamBase N) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lamBase N) ∧
      ¬ ((p : ℤ) ∣ (N : ℤ)))

/-- Exact `KcOmegaNestedWeightV2` band divisor counts `ω_i(n)`. -/
def omegaB (N i n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧
    Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lamBase N) < (p : ℝ) ∧
    (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lamBase N) ∧
    ¬ ((p : ℤ) ∣ (N : ℤ)) ∧ p ∣ n)).card

def HnB (N n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Bk N 25)).filter (fun i => 1 ≤ omegaB N i n)

def gsB (H : Finset ℕ) (t : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (sInf {h : ℕ | h ∈ H})
    (fun _ gt => sInf {h : ℕ | h ∈ H ∧ gt + 3 ≤ h}) t

def typB (N : ℕ) (H : Finset ℕ) (k : ℕ) : Prop :=
  (∀ t ∈ Finset.range k, gsB H t ∈ H) ∧ gsB H (k - 1) ≤ Bk N k

def typfamB (N : ℕ) (H : Finset ℕ) : Prop :=
  ∃ k ∈ Finset.Icc 7 25, typB N H k

def Chains (N k : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 (Bk N k)).powersetCard k).filter
    (fun J => ∀ i ∈ J, ∀ j' ∈ J, i ≠ j' → 3 ≤ i - j' ∨ 3 ≤ j' - i)

def AJ (N : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (Fintype.piFinset (fun i : J => Pblock N i)).image (fun f => ∏ i : J, f i)

def ZJ (N k : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Bk N k)).filter (fun i => (∀ j' ∈ J, i < j' ∨ j' + 3 ≤ i) ∧ ∃ j' ∈ J, i < j')

def cstar (j N k : ℕ) (J : Finset ℕ) (d : ℕ) : ℝ :=
  if Squarefree d ∧ d.primeFactors.card + k = j - 1 ∧
      Nat.Coprime d (Int.natAbs (N : ℤ)) ∧ (d : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) ∧
      (∀ i ∈ J ∪ ZJ N k J, omegaB N i d = 0) ∧
      (∀ k' ∈ Finset.Icc 7 (k - 1), ¬ typB N (J ∪ HnB N d) k')
  then 1 else 0

def cJ (j N k : ℕ) (J : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (m + 1),
    if 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) ∧ d ∣ m ∧ Nat.Prime (m / d) ∧
        (N : ℝ) ^ (1 / 2 : ℝ) < ((m / d : ℕ) : ℝ)
    then cstar j N k J d else 0

def Wfull (j N n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k,
    ∑ a ∈ (AJ N J).filter (fun a => a ∣ n), cJ j N k J (n / a)

/-- Truncated `Zcut`-smooth cofactor set `DJtr j N k J`. -/
def DJtr (j N k : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 200 : ℝ)⌋₊).filter
    (fun d => cstar j N k J d = 1 ∧ ∀ p ∈ d.primeFactors, p ≤ Zcut j N)

def EJtr (j N k : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (AJ N J ×ˢ DJtr j N k J).image (fun t => t.1 * t.2)

def cJtr (j N k : ℕ) (J : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ d ∈ DJtr j N k J,
    if d ∣ m ∧ Nat.Prime (m / d) ∧ (N : ℝ) ^ (1 / 2 : ℝ) < ((m / d : ℕ) : ℝ)
    then 1 else 0

def cJlog (j N k : ℕ) (J : Finset ℕ) (m : ℕ) : ℂ :=
  ∑ d ∈ DJtr j N k J,
    if d ∣ m ∧ Nat.Prime (m / d) ∧ (N : ℝ) ^ (1 / 2 : ℝ) < ((m / d : ℕ) : ℝ)
    then (Real.log ((m / d : ℕ) : ℝ) : ℂ) else 0

def Wtr (j N n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k,
    ∑ a ∈ (AJ N J).filter (fun a => a ∣ n), cJtr j N k J (n / a)

/-- Scale sequence `λ_t` (`1 ≤ t ≤ J.card`) attached to a chain `J`. -/
def lamOf (N : ℕ) (J : Finset ℕ) (t : ℕ) : ℝ :=
  if h : 1 ≤ t ∧ t ≤ J.card then
    ((2 : ℕ) ^ ((J.orderEmbOfFin rfl ⟨t - 1, by omega⟩) - 1) : ℝ) * lamBase N
  else 0

def divisorMarks (N k : ℕ) (lam : ℕ → ℝ) (u : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun a => KcThm26.InA N k lam a ∧ a ∣ u)

/-- Integer window endpoints for `[η N, (1 - η) N]`. -/
def loWin (N : ℕ) (η : ℝ) : ℕ := ⌈η * (N : ℝ)⌉₊
def hiWin (N : ℕ) (η : ℝ) : ℕ := ⌊(1 - η) * (N : ℝ)⌋₊

def loSample (N : ℕ) (η : ℝ) (e : ℕ) : ℕ := (N - hiWin N η - 1) / e
def hiSample (N : ℕ) (η : ℝ) (e : ℕ) : ℕ := (N - loWin N η) / e

def primeWindowF (N : ℕ) (η : ℝ) (fam : Finset ℕ) (v : ℕ) : ℝ :=
  if loWin N η ≤ v ∧ v ≤ hiWin N η then
    ∑ e ∈ fam, if e ∣ N - v ∧ ((N - v) / e).Prime then Real.log (((N - v) / e : ℕ) : ℝ) else 0
  else 0

/-! ### 2. Asymptotic scale conditions -/

lemma eventually_rpow_le_rpow {c a b : ℝ} (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, c * x ^ a ≤ x ^ b := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop (max c 1)
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with x hx hpos
  have hc : c ≤ x ^ (b - a) := (le_max_left _ _).trans hx
  calc c * x ^ a ≤ x ^ (b - a) * x ^ a := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hpos.le a)
       _ = x ^ b := by rw [← Real.rpow_add hpos, sub_add_cancel]

lemma eventually_log_sq_le_rpow {c a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, c * (Real.log x) ^ 2 ≤ x ^ a := by
  have h1 := (isLittleO_log_rpow_atTop (show 0 < a / 2 by linarith)).bound
    (show 0 < 1 / (max c 1) by positivity)
  filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hpos : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  change ‖Real.log x‖ ≤ (1 / max c 1) * ‖x ^ (a / 2)‖ at hx
  rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)] at hx
  have hM : 1 ≤ max c 1 := le_max_right _ _
  have hsq : (Real.log x) ^ 2 ≤ (1 / max c 1) ^ 2 * x ^ a := by
    calc (Real.log x) ^ 2 ≤ ((1 / max c 1) * x ^ (a / 2)) ^ 2 :=
           pow_le_pow_left₀ hlog0 hx 2
         _ = (1 / max c 1) ^ 2 * (x ^ (a / 2) * x ^ (a / 2)) := by ring
         _ = (1 / max c 1) ^ 2 * x ^ a := by rw [← Real.rpow_add hpos]; congr 2; ring
  have hcM : c * (1 / max c 1) ^ 2 ≤ 1 := by
    have h1' : c ≤ max c 1 := le_max_left _ _
    have h2' : max c 1 ≤ (max c 1) ^ 2 := by nlinarith
    have hposM : 0 < (max c 1) ^ 2 := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    exact (div_le_one hposM).mpr (h1'.trans h2')
  by_cases hc0 : 0 ≤ c
  · calc c * (Real.log x) ^ 2 ≤ c * ((1 / max c 1) ^ 2 * x ^ a) :=
           mul_le_mul_of_nonneg_left hsq hc0
         _ = (c * (1 / max c 1) ^ 2) * x ^ a := by ring
         _ ≤ 1 * x ^ a := mul_le_mul_of_nonneg_right hcM (Real.rpow_nonneg hpos.le a)
         _ = x ^ a := one_mul _
  · have hclt : c < 0 := lt_of_not_ge hc0
    nlinarith [sq_nonneg (Real.log x), Real.rpow_nonneg hpos.le a]

structure NestedScales (j N : ℕ) (B0 η : ℝ) : Prop where
  hN2 : 2 ≤ N
  hL2 : 2 ≤ Real.log (N : ℝ)
  hL2_pos : 2 ≤ Real.log (Real.log (N : ℝ))
  hlam1 : 1 ≤ lamBase N
  hB0_le : B0 * Real.log (Real.log (N : ℝ)) ≤ lamBase N
  hBk_ge : ∀ k ∈ Finset.Icc 7 25, k ≤ Bk N k
  hBk_mono : ∀ k ∈ Finset.Icc 7 24, Bk N k ≤ Bk N (k + 1)
  hBk_upper : ∀ k ∈ Finset.Icc 7 25, ((2 : ℕ) ^ (Bk N k) : ℝ) * lamBase N ≤ (Real.log (N : ℝ)) ^ (thetaK k)
  hBk_half : Real.exp (((2 : ℕ) ^ (Bk N 25) : ℝ) * lamBase N) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 : ℝ))
  hNest_ineq : Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 5 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ)
  hA_cap : Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) ≤ (N : ℝ) ^ (1 / 200 : ℝ)
  hA_Z : Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) ≤ (Zcut j N : ℝ)
  hZ_prod : ((Zcut j N : ℝ)) ^ (j - 1) ≤ (N : ℝ) ^ (1 / 200 : ℝ)
  hBk_log : ∀ k ∈ Finset.Icc 7 25, (Bk N k : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ))
  hWin_q : (N : ℝ) ^ (1 / 2 : ℝ) < (η * (N : ℝ) - 2) / (N : ℝ) ^ (1 / 100 : ℝ)
  hWin_ord : 1 ≤ loWin N η ∧ loWin N η ≤ hiWin N η ∧ hiWin N η + 1 ≤ N

theorem eventually_nested_scales {j : ℕ} (hj : 1 ≤ j) (B0 : ℝ) {η : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∀ᶠ N : ℕ in atTop, NestedScales j N B0 η := by
  have hl : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl2 : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hl
  have hθ7 : 0 < thetaK 7 := thetaK_pos (by decide) (by decide)
  have hζ := zetaVal_bounds hj
  have hlam_small : ∀ᶠ N : ℕ in atTop,
      ((2 : ℕ) ^ 26 : ℝ) * lamBase N ≤ (Real.log (N : ℝ)) ^ (thetaK 7) := by
    filter_upwards [hl.eventually (eventually_log_sq_le_rpow (c := ((2 : ℕ) ^ 26 : ℝ)) hθ7)] with N h
    exact h
  have hhalf_cap : ∀ᶠ N : ℕ in atTop,
      2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) ≤ (Real.log (N : ℝ)) / 200 := by
    filter_upwards [hl.eventually (eventually_rpow_le_rpow (c := 400) (a := 1 / 2) (b := 1) (by norm_num))] with N h
    rw [Real.rpow_one] at h; linarith
  have hhalf_Z : ∀ᶠ N : ℕ in atTop,
      2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) + 1 ≤ (Real.log (N : ℝ)) ^ (zetaVal j) := by
    have h1 := hl.eventually (eventually_rpow_le_rpow (c := 3) (a := 1 / 2) (b := zetaVal j) (by linarith [hζ.1]))
    filter_upwards [h1, hl.eventually_ge_atTop (1 : ℝ)] with N h hL1
    have hge1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    linarith
  have hZ_cap : ∀ᶠ N : ℕ in atTop,
      ((j : ℝ) - 1) * (Real.log (N : ℝ)) ^ (zetaVal j) ≤ (Real.log (N : ℝ)) / 200 := by
    filter_upwards [hl.eventually (eventually_rpow_le_rpow (c := 200 * ((j : ℝ) + 1)) (a := zetaVal j) (b := 1) hζ.2)] with N h
    rw [Real.rpow_one] at h
    have hrnn : 0 ≤ (Real.log (N : ℝ)) ^ (zetaVal j) := Real.rpow_nonneg (Real.log_natCast_nonneg N) _
    nlinarith
  have hWin : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 / 2 : ℝ) < (η * (N : ℝ) - 2) / (N : ℝ) ^ (1 / 100 : ℝ) := by
    have hp := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 49 / 100)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [hp.eventually_gt_atTop (2 / η), eventually_ge_atTop (⌈4 / η⌉₊ + 2)] with N hN1 hN2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN4 : 4 / η ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈4 / η⌉₊ ≤ N))
    have hηN : 2 ≤ (η / 2) * (N : ℝ) := by
      have := (div_le_iff₀ hη0).mp hN4; linarith
    have hbig : 2 / η < (N : ℝ) ^ (49 / 100 : ℝ) := hN1
    have hmul : 2 < η * (N : ℝ) ^ (49 / 100 : ℝ) := by
      have := (div_lt_iff₀ hη0).mp hbig; linarith
    have hpow : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) = (N : ℝ) ^ (51 / 100 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hsplit : (N : ℝ) ^ (51 / 100 : ℝ) * (N : ℝ) ^ (49 / 100 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    rw [lt_div_iff₀ (Real.rpow_pos_of_pos hNpos _), hpow]
    have hhalfN : (N : ℝ) ^ (51 / 100 : ℝ) < (η / 2) * (N : ℝ) := by
      calc (N : ℝ) ^ (51 / 100 : ℝ) = (N : ℝ) ^ (51 / 100 : ℝ) * 1 := (mul_one _).symm
        _ < (N : ℝ) ^ (51 / 100 : ℝ) * ((η / 2) * (N : ℝ) ^ (49 / 100 : ℝ)) := by
            apply mul_lt_mul_of_pos_left (by linarith) (Real.rpow_pos_of_pos hNpos _)
        _ = (η / 2) * ((N : ℝ) ^ (51 / 100 : ℝ) * (N : ℝ) ^ (49 / 100 : ℝ)) := by ring
        _ = (η / 2) * (N : ℝ) := by rw [hsplit]
    linarith
  filter_upwards [eventually_ge_atTop (max 10 (⌈4 / η⌉₊ + 4)), hl.eventually_ge_atTop (4 : ℝ),
    hl2.eventually_ge_atTop (max (max B0 4) 2), hlam_small, hhalf_cap, hhalf_Z, hZ_cap, hWin] with
    N hN hL4 hL2 hlamS hhc hhZ hZc hW
  have hN2 : 2 ≤ N := by have := (le_max_left _ _).trans hN; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL2' : 2 ≤ Real.log (N : ℝ) := by linarith
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hL2_ge2 : 2 ≤ Real.log (Real.log (N : ℝ)) := (le_max_right _ _).trans hL2
  have hL2_geB : B0 ≤ Real.log (Real.log (N : ℝ)) := (le_max_left _ _).trans ((le_max_left _ _).trans hL2)
  have hlam1 : 1 ≤ lamBase N := by unfold lamBase; nlinarith
  have hB0_le : B0 * Real.log (Real.log (N : ℝ)) ≤ lamBase N := by unfold lamBase; nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBk_ge : ∀ k ∈ Finset.Icc 7 25, k ≤ Bk N k := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hθ_mono : thetaK 7 ≤ thetaK k := by
      have : ∀ m, 7 ≤ m → m ≤ 25 → thetaK 7 ≤ thetaK m := by
        intro m hm1 hm2
        induction m with
        | zero => omega
        | succ r ih =>
          by_cases hr : r = 6
          · subst hr; exact le_rfl
          · exact (ih (by omega) (by omega)).trans (thetaK_mono (by omega) (by omega)).le
      exact this k hk1 hk2
    have hpow : ((2 : ℕ) ^ k : ℝ) * lamBase N ≤ (Real.log (N : ℝ)) ^ (thetaK k) := by
      calc ((2 : ℕ) ^ k : ℝ) * lamBase N
          ≤ ((2 : ℕ) ^ 26 : ℝ) * lamBase N :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
              (by linarith)
        _ ≤ (Real.log (N : ℝ)) ^ (thetaK 7) := hlamS
        _ ≤ (Real.log (N : ℝ)) ^ (thetaK k) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hθ_mono
    have hdiv : ((2 : ℕ) ^ k : ℝ) ≤ (Real.log (N : ℝ)) ^ (thetaK k) / lamBase N :=
      (le_div_iff₀ (by linarith)).mpr hpow
    have hlog := Real.log_le_log (by positivity) hdiv
    rw [Real.log_pow, Nat.cast_ofNat] at hlog
    exact Nat.le_floor ((le_div_iff₀ hlog2_pos).mpr hlog)
  have hBk_mono : ∀ k ∈ Finset.Icc 7 24, Bk N k ≤ Bk N (k + 1) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ hlog2_pos.le
    apply Real.log_le_log (by positivity)
    apply div_le_div_of_nonneg_right _ (by linarith)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (thetaK_mono hk1 hk2).le
  have hBk_upper : ∀ k ∈ Finset.Icc 7 25,
      ((2 : ℕ) ^ (Bk N k) : ℝ) * lamBase N ≤ (Real.log (N : ℝ)) ^ (thetaK k) := by
    intro k hk
    have hge0 : 0 ≤ Real.log ((Real.log (N : ℝ)) ^ (thetaK k) / lamBase N) / Real.log 2 := by
      have hk_ge := hBk_ge k hk
      by_contra hneg
      push Not at hneg
      have hz : Bk N k = 0 := Nat.floor_eq_zero.mpr (by linarith)
      have := (Finset.mem_Icc.mp hk).1
      omega
    have hfl : (Bk N k : ℝ) * Real.log 2 ≤ Real.log ((Real.log (N : ℝ)) ^ (thetaK k) / lamBase N) :=
      (le_div_iff₀ hlog2_pos).mp (Nat.floor_le hge0)
    have hexp := Real.exp_le_exp.mpr hfl
    rw [Real.exp_log (by positivity), mul_comm (Bk N k : ℝ),
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast] at hexp
    have hmul := (le_div_iff₀ (by linarith : 0 < lamBase N)).mp hexp
    simpa [Nat.cast_pow] using hmul
  have hBk_half : Real.exp (((2 : ℕ) ^ (Bk N 25) : ℝ) * lamBase N) ≤
      Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    exact (hBk_upper 25 (by decide)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) thetaK_25_lt_half.le)
  have hA_cap : Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) ≤ (N : ℝ) ^ (1 / 200 : ℝ) := by
    rw [Real.rpow_def_of_pos hNpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hNest_ineq : Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 5 : ℝ) <
      (N : ℝ) ^ (1 / 2 : ℝ) := by
    calc Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 5 : ℝ)
        ≤ (N : ℝ) ^ (1 / 200 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_right hA_cap (by positivity)
      _ = (N : ℝ) ^ (41 / 200 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
      _ < (N : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < N)) (by norm_num)
  have hA_Z : Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) ≤ (Zcut j N : ℝ) := by
    have he1 : (1 : ℝ) + Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) ≤
        Real.exp ((Real.log (N : ℝ)) ^ (zetaVal j)) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hge1 : (1 : ℝ) ≤ Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) :=
        Real.one_le_exp (by positivity)
      calc 1 + Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ))
          ≤ 2 * Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) := by linarith
        _ ≤ Real.exp 1 * Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
        _ = Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) + 1) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((Real.log (N : ℝ)) ^ (zetaVal j)) := Real.exp_le_exp.mpr hhZ
    have hfl := Nat.lt_floor_add_one (Real.exp ((Real.log (N : ℝ)) ^ (zetaVal j)))
    unfold Zcut; linarith
  have hZ_prod : ((Zcut j N : ℝ)) ^ (j - 1) ≤ (N : ℝ) ^ (1 / 200 : ℝ) := by
    have hZle : (Zcut j N : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (zetaVal j)) :=
      Nat.floor_le (Real.exp_pos _).le
    calc ((Zcut j N : ℝ)) ^ (j - 1)
        ≤ (Real.exp ((Real.log (N : ℝ)) ^ (zetaVal j))) ^ (j - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hZle (j - 1)
      _ = Real.exp (((j - 1 : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ (zetaVal j)) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((Real.log (N : ℝ)) / 200) := by
          apply Real.exp_le_exp.mpr
          rw [Nat.cast_sub hj, Nat.cast_one]
          exact hZc
      _ = (N : ℝ) ^ (1 / 200 : ℝ) := by rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
  have hBk_log : ∀ k ∈ Finset.Icc 7 25, (Bk N k : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
    intro k hk
    have hθle : thetaK k ≤ 1 / 2 := by
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hk2 := (Finset.mem_Icc.mp hk).2
      have : ∀ m, 7 ≤ m → m ≤ 25 → thetaK m ≤ thetaK 25 := by
        intro m hm1 hm2
        obtain ⟨d, hd⟩ : ∃ d, 25 = m + d := ⟨25 - m, by omega⟩
        induction d generalizing m with
        | zero => simp at hd; rw [hd]
        | succ r ih =>
          have hstep := (thetaK_mono (by omega : 7 ≤ m) (by omega : m ≤ 24)).le
          exact hstep.trans (ih (m + 1) (by omega) (by omega) (by omega))
      exact (this k hk1 hk2).trans thetaK_25_lt_half.le
    have hnum : Real.log ((Real.log (N : ℝ)) ^ (thetaK k) / lamBase N) ≤
        Real.log (Real.log (N : ℝ)) := by
      apply Real.log_le_log (by positivity)
      calc (Real.log (N : ℝ)) ^ (thetaK k) / lamBase N
          ≤ (Real.log (N : ℝ)) ^ (thetaK k) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hlam1
        _ = (Real.log (N : ℝ)) ^ (thetaK k) := div_one _
        _ ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = Real.log (N : ℝ) := Real.rpow_one _
    have hfl : (Bk N k : ℝ) ≤ Real.log ((Real.log (N : ℝ)) ^ (thetaK k) / lamBase N) / Real.log 2 := by
      by_cases h0 : 0 ≤ Real.log ((Real.log (N : ℝ)) ^ (thetaK k) / lamBase N) / Real.log 2
      · exact Nat.floor_le h0
      · push Not at h0
        have hz : Bk N k = 0 := Nat.floor_eq_zero.mpr (by linarith)
        have := hBk_ge k hk; have := (Finset.mem_Icc.mp hk).1; omega
    have hl2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc (Bk N k : ℝ) ≤ Real.log (Real.log (N : ℝ)) / Real.log 2 :=
           hfl.trans (div_le_div_of_nonneg_right hnum hlog2_pos.le)
      _ ≤ Real.log (Real.log (N : ℝ)) / (1 / 2) :=
           div_le_div_of_nonneg_left (by linarith) (by norm_num) hl2_half
      _ = 2 * Real.log (Real.log (N : ℝ)) := by ring
  have hWin_ord : 1 ≤ loWin N η ∧ loWin N η ≤ hiWin N η ∧ hiWin N η + 1 ≤ N := by
    have hN4 : 4 / η ≤ (N : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (show ⌈4 / η⌉₊ ≤ N by have := (le_max_right _ _).trans hN; omega))
    have hηN : 4 ≤ η * (N : ℝ) := by have := (div_le_iff₀ hη0).mp hN4; linarith
    have hlo1 : 1 ≤ loWin N η := by
      unfold loWin; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    have hlo_ub : (loWin N η : ℝ) ≤ η * (N : ℝ) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have hhi_lb : (1 - η) * (N : ℝ) - 1 ≤ (hiWin N η : ℝ) := by
      have := Nat.lt_floor_add_one ((1 - η) * (N : ℝ)); unfold hiWin; linarith
    have hhi_ub : (hiWin N η : ℝ) ≤ (1 - η) * (N : ℝ) := Nat.floor_le (by nlinarith)
    refine ⟨hlo1, ?_, ?_⟩
    · have : (loWin N η : ℝ) ≤ (hiWin N η : ℝ) := by nlinarith
      exact_mod_cast this
    · have : ((hiWin N η + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
      exact_mod_cast this
  exact ⟨hN2, hL2', hL2_ge2, hlam1, hB0_le, hBk_ge, hBk_mono, hBk_upper, hBk_half,
    hNest_ineq, hA_cap, hA_Z, hZ_prod, hBk_log, hW, hWin_ord⟩

/-! ### 3. Applying `KcOmegaNestedWeightV2` and chain/multiplier bridges -/

theorem nested_weight_spec {j N : ℕ} {B0 η : ℝ} (hj : 1 ≤ j) (hS : NestedScales j N B0 η)
    {n : ℕ} (hn1 : 1 ≤ n) (hn3 : (n : ℝ) ≤ 3 * (N : ℝ)) :
    ((Wfull j N n = 0 ∨ Wfull j N n = 1) ∧
      (Wfull j N n ≠ 0 → Squarefree n ∧ n.primeFactors.card = j)) ∧
    (∀ d0 q : ℕ, n = d0 * q → Nat.Prime q → (N : ℝ) ^ (1 / 2 : ℝ) < (q : ℝ) →
      (d0 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) → Nat.Coprime d0 (Int.natAbs (N : ℤ)) →
      Squarefree d0 → d0.primeFactors.card = j - 1 → typfamB N (HnB N d0) →
      (∀ i ∈ Finset.Icc 1 (Bk N 25), omegaB N i d0 ≤ 1) → Wfull j N n = 1) := by
  have hb : (N : ℤ) ≠ 0 := by have := hS.hN2; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by have := hS.hN2; positivity
  exact Conjectures.Goldbach.KcOmegaNestedWeightV2 (N : ℤ) (N : ℝ) (lamBase N) 25 (Bk N) j
    hb (by simp) hS.hlam1 (by decide) hj hNpos hS.hBk_ge hS.hBk_mono hS.hBk_half hS.hNest_ineq
    n hn1 hn3

lemma cstar_nonneg (j N k : ℕ) (J : Finset ℕ) (d : ℕ) : 0 ≤ cstar j N k J d := by
  unfold cstar; split_ifs <;> norm_num

lemma cJtr_nonneg (j N k : ℕ) (J : Finset ℕ) (m : ℕ) : 0 ≤ cJtr j N k J m :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma cJtr_le_cJ {j N k : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    (J : Finset ℕ) (m : ℕ) : cJtr j N k J m ≤ cJ j N k J m := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by have := hS.hN2; omega)
  have hpow : (N : ℝ) ^ (1 / 200 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : cJtr j N k J 0 = 0 := by
      unfold cJtr; refine Finset.sum_eq_zero fun d _ => ?_; simp [Nat.not_prime_zero]
    rw [h0]
    unfold cJ
    exact Finset.sum_nonneg fun d _ => by split_ifs; exact cstar_nonneg ..; exact le_rfl
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    unfold cJtr cJ
    let f : ℕ → ℝ := fun d =>
      if d ∣ m ∧ Nat.Prime (m / d) ∧ (N : ℝ) ^ (1 / 2 : ℝ) < ((m / d : ℕ) : ℝ) then 1 else 0
    let g : ℕ → ℝ := fun d =>
      if 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) ∧ d ∣ m ∧ Nat.Prime (m / d) ∧
          (N : ℝ) ^ (1 / 2 : ℝ) < ((m / d : ℕ) : ℝ)
      then cstar j N k J d else 0
    have hsub : (DJtr j N k J).filter (fun d => d ∣ m) ⊆ Finset.range (m + 1) := by
      intro d hd
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hmpos (Finset.mem_filter.mp hd).2))
    calc (∑ d ∈ DJtr j N k J, f d)
        = ∑ d ∈ (DJtr j N k J).filter (fun d => d ∣ m), f d := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hd : d ∣ m <;> simp [f, hd]
      _ ≤ ∑ d ∈ (DJtr j N k J).filter (fun d => d ∣ m), g d := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨hdJ, hdvd⟩ := Finset.mem_filter.mp hd
          obtain ⟨hdIcc, hc1, _⟩ := Finset.mem_filter.mp hdJ
          obtain ⟨hd1, hdhi⟩ := Finset.mem_Icc.mp hdIcc
          have hd5 : (d : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
            ((by exact_mod_cast hdhi : (d : ℝ) ≤ (⌊(N : ℝ) ^ (1 / 200 : ℝ)⌋₊ : ℝ)).trans
              (Nat.floor_le (by positivity))).trans hpow
          dsimp only [f, g]
          by_cases hc : d ∣ m ∧ Nat.Prime (m / d) ∧ (N : ℝ) ^ (1 / 2 : ℝ) < ((m / d : ℕ) : ℝ)
          · rw [ite_eq_left hc, ite_eq_left ⟨hd1, hd5, hc⟩, hc1]
          · rw [ite_eq_right hc]; split_ifs; exact cstar_nonneg ..; exact le_rfl
      _ ≤ ∑ d ∈ Finset.range (m + 1), g d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => by
            dsimp only [g]; split_ifs; exact cstar_nonneg ..; exact le_rfl

lemma Wtr_nonneg (j N n : ℕ) : 0 ≤ Wtr j N n :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => cJtr_nonneg ..

lemma Wtr_le_Wfull {j N : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η) (n : ℕ) :
    Wtr j N n ≤ Wfull j N n :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum fun _ _ => cJtr_le_cJ hS _ _

lemma Wtr_le_one {j N : ℕ} {B0 η : ℝ} (hj : 1 ≤ j) (hS : NestedScales j N B0 η)
    {n : ℕ} (hn1 : 1 ≤ n) (hn3 : (n : ℝ) ≤ 3 * (N : ℝ)) :
    Wtr j N n ≤ 1 ∧ (Wtr j N n ≠ 0 → Squarefree n ∧ n.primeFactors.card = j) := by
  have hspec := (nested_weight_spec hj hS hn1 hn3).1
  have hle := Wtr_le_Wfull hS n
  have hnn := Wtr_nonneg j N n
  have hW1 : Wfull j N n ≤ 1 := by rcases hspec.1 with h0 | h1 <;> linarith
  refine ⟨hle.trans hW1, fun hne => hspec.2 ?_⟩
  intro h0
  rw [h0] at hle
  exact hne (le_antisymm hle hnn)

/-! ### 4. Chain `Family` and `AJ = InA` identities -/

lemma Pblock_disjoint {N i₁ i₂ : ℕ} (hlam : 1 ≤ lamBase N) (hne : i₁ ≠ i₂) :
    Disjoint (Pblock N i₁) (Pblock N i₂) := by
  have hlt : ∀ a b : ℕ, a < b → Disjoint (Pblock N a) (Pblock N b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro p ha hb
    have h1 := (Finset.mem_filter.mp ha).2.2.2.1
    have h2 := (Finset.mem_filter.mp hb).2.2.1
    have hpow : ((2 : ℕ) ^ a : ℝ) ≤ ((2 : ℕ) ^ (b - 1) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hle : Real.exp (((2 : ℕ) ^ a : ℝ) * lamBase N) ≤
        Real.exp (((2 : ℕ) ^ (b - 1) : ℝ) * lamBase N) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpow (by linarith))
    linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt i₁ i₂ h
  · exact (hlt i₂ i₁ h).symm

lemma family_lamOf {j N k : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    (hk : k ∈ Finset.Icc 7 25) {J : Finset ℕ} (hJ : J ∈ Chains N k) :
    KcThm26.Family N k (lamOf N J) B0 (thetaK k) := by
  obtain ⟨hpow, hgap⟩ := Finset.mem_filter.mp hJ
  obtain ⟨hJsub, hJcard⟩ := Finset.mem_powersetCard.mp hpow
  have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
  let e : Fin J.card ↪o ℕ := J.orderEmbOfFin rfl
  have he_mem : ∀ t : Fin J.card, e t ∈ J := fun t => Finset.orderEmbOfFin_mem J rfl t
  have he_Icc : ∀ t : Fin J.card, 1 ≤ e t ∧ e t ≤ Bk N k := fun t => Finset.mem_Icc.mp (hJsub (he_mem t))
  refine ⟨?_, ?_, ?_⟩
  · -- B0 * log (log N) ≤ lamOf N J 1
    simp only [lamOf, le_refl, show 1 ≤ J.card by omega, and_self, dite_eq_left]
    have h1 : (1 : ℝ) ≤ ((2 : ℕ) ^ (e ⟨0, by omega⟩ - 1) : ℝ) := by
      exact_mod_cast Nat.one_le_pow _ 2 (by decide)
    exact hS.hB0_le.trans (le_mul_of_one_le_left (by linarith [hS.hlam1]) h1)
  · -- lamOf N J k ≤ (log N)^(thetaK k)
    simp only [lamOf, hk1, show k ≤ J.card by omega, and_self, dite_eq_left]
    have hle : e ⟨k - 1, by omega⟩ - 1 ≤ Bk N k := by have := (he_Icc ⟨k - 1, by omega⟩).2; omega
    have hpow2 : ((2 : ℕ) ^ (e ⟨k - 1, by omega⟩ - 1) : ℝ) ≤ ((2 : ℕ) ^ (Bk N k) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hle
    exact (mul_le_mul_of_nonneg_right hpow2 (by linarith [hS.hlam1])).trans (hS.hBk_upper k hk)
  · -- 7 * lamOf N J t ≤ lamOf N J (t + 1)
    intro t ht1 htk
    have ht' : 1 ≤ t ∧ t ≤ J.card := ⟨ht1, by omega⟩
    have ht1' : 1 ≤ t + 1 ∧ t + 1 ≤ J.card := ⟨by omega, by omega⟩
    simp only [lamOf, ht', ht1']
    let u : Fin J.card := ⟨t - 1, by omega⟩
    let v : Fin J.card := ⟨t, by omega⟩
    have huv : u < v := by simp [u, v]; omega
    have hlt : e u < e v := e.strictMono huv
    have hsep : e u + 3 ≤ e v := by
      rcases hgap (e u) (he_mem u) (e v) (he_mem v) hlt.ne with h1 | h2 <;> omega
    have hu1 : 1 ≤ e u := (he_Icc u).1
    have hdiff : e u - 1 + 3 ≤ e v - 1 := by omega
    have hpow8 : (7 : ℝ) * ((2 : ℕ) ^ (e u - 1) : ℝ) ≤ ((2 : ℕ) ^ (e v - 1) : ℝ) := by
      have h8 : 8 * 2 ^ (e u - 1) ≤ 2 ^ (e v - 1) := by
        calc 8 * 2 ^ (e u - 1) = 2 ^ (e u - 1 + 3) := by rw [pow_add]; ring
          _ ≤ 2 ^ (e v - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hdiff
      have h8R : (8 : ℝ) * ((2 : ℕ) ^ (e u - 1) : ℝ) ≤ ((2 : ℕ) ^ (e v - 1) : ℝ) := by
        exact_mod_cast h8
      have hpos : (0 : ℝ) ≤ ((2 : ℕ) ^ (e u - 1) : ℝ) := by positivity
      linarith
    have hlam0 : 0 ≤ lamBase N := by linarith [hS.hlam1]
    have hmul := mul_le_mul_of_nonneg_right hpow8 hlam0
    simpa [u, v, Nat.add_sub_cancel, mul_assoc] using hmul

lemma Pblock_subset_Icc {j N i : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    (hi : i ≤ Bk N 25) {p : ℕ} (hp : p ∈ Pblock N i) : 1 ≤ p ∧ p ≤ N := by
  obtain ⟨_, hpr, _, hup, _⟩ := Finset.mem_filter.mp hp
  have hpow : ((2 : ℕ) ^ i : ℝ) ≤ ((2 : ℕ) ^ (Bk N 25) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have hNpos : (0 : ℝ) < (N : ℝ) := by have := hS.hN2; positivity
  have hleN : (p : ℝ) ≤ (N : ℝ) := calc
    (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lamBase N) := hup
    _ ≤ Real.exp (((2 : ℕ) ^ (Bk N 25) : ℝ) * lamBase N) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpow (by linarith [hS.hlam1]))
    _ ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) := hS.hBk_half
    _ ≤ Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg (by linarith [hS.hL2] : (0 : ℝ) ≤ Real.log (N : ℝ)) (1 / 2 : ℝ)])
    _ ≤ (N : ℝ) ^ (1 / 200 : ℝ) := hS.hA_cap
    _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := hS.hN2; omega)) (by norm_num)
    _ = (N : ℝ) := Real.rpow_one _
  exact ⟨hpr.one_le, by exact_mod_cast hleN⟩

lemma Bk_le_Bk25 {j N k : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    (hk : k ∈ Finset.Icc 7 25) : Bk N k ≤ Bk N 25 := by
  have hstep : ∀ d m : ℕ, 7 ≤ m → m + d ≤ 25 → Bk N m ≤ Bk N (m + d) := by
    intro d
    induction d with
    | zero => intro m _ _; simp
    | succ r ih =>
      intro m hm1 hm2
      have h1 : Bk N m ≤ Bk N (m + r) := ih m hm1 (by omega)
      have h2 : Bk N (m + r) ≤ Bk N (m + r + 1) :=
        hS.hBk_mono (m + r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simpa only [Nat.add_assoc] using h1.trans h2
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  have h := hstep (25 - k) k hk1 (by omega)
  rwa [Nat.add_sub_of_le hk2] at h

private lemma orderEmbOfFin_cast {J : Finset ℕ} {m n : ℕ} (hm : J.card = m) (hn : J.card = n)
    (t : Fin m) : J.orderEmbOfFin hn ⟨t.val, by omega⟩ = J.orderEmbOfFin hm t := by
  subst hm; subst hn; rfl

lemma markSet_eq_Pblock {j N k : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    (hk : k ∈ Finset.Icc 7 25) {J : Finset ℕ} (hJ : J ∈ Chains N k) (t : Fin k) :
    KcThm26.markSet N k (lamOf N J) t =
      Pblock N (J.orderEmbOfFin (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ).1).2 t) := by
  obtain ⟨hpow, _⟩ := Finset.mem_filter.mp hJ
  obtain ⟨hJsub, hJcard⟩ := Finset.mem_powersetCard.mp hpow
  let idx := J.orderEmbOfFin hJcard t
  have hidx_mem : idx ∈ J := Finset.orderEmbOfFin_mem J hJcard t
  have hidx_Icc := Finset.mem_Icc.mp (hJsub hidx_mem)
  have hidx_eq : J.orderEmbOfFin rfl ⟨t.val, by omega⟩ = idx :=
    orderEmbOfFin_cast hJcard rfl t
  have hlam : lamOf N J ((t : ℕ) + 1) = ((2 : ℕ) ^ (idx - 1) : ℝ) * lamBase N := by
    simp only [lamOf, show 1 ≤ (t : ℕ) + 1 by omega, show (t : ℕ) + 1 ≤ J.card by omega,
      and_self, dite_eq_left, Nat.add_sub_cancel, hidx_eq]
  have h2lam : 2 * (((2 : ℕ) ^ (idx - 1) : ℝ) * lamBase N) = ((2 : ℕ) ^ idx : ℝ) * lamBase N := by
    rw [← mul_assoc]
    congr 1
    have hpow2 : 2 * (2 : ℕ) ^ (idx - 1) = (2 : ℕ) ^ idx := by
      conv_rhs => rw [show idx = (idx - 1) + 1 by omega, pow_succ']
    exact_mod_cast hpow2
  ext p
  change p ∈ KcThm26.markSet N k (lamOf N J) t ↔ p ∈ Pblock N idx
  simp only [KcThm26.markSet, Pblock, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range,
    hlam, h2lam, Int.natCast_dvd_natCast]
  constructor
  · rintro ⟨⟨_, _⟩, hpr, hnd, hlo, hup⟩
    have hlt : p < ⌊Real.exp (((2 : ℕ) ^ idx : ℝ) * lamBase N)⌋₊ + 1 :=
      Nat.lt_succ_of_le (Nat.le_floor hup)
    exact ⟨hlt, hpr, hlo, hup, hnd⟩
  · rintro ⟨_, hpr, hlo, hup, hnd⟩
    have hhi : idx ≤ Bk N 25 := hidx_Icc.2.trans (Bk_le_Bk25 hS hk)
    have hlt : p < ⌊Real.exp (((2 : ℕ) ^ idx : ℝ) * lamBase N)⌋₊ + 1 :=
      Nat.lt_succ_of_le (Nat.le_floor hup)
    have hIcc := Pblock_subset_Icc hS hhi (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hlt, hpr, hlo, hup,
        Int.natCast_dvd_natCast.not.mpr hnd⟩)
    exact ⟨hIcc, hpr, hnd, hlo, hup⟩

lemma AJ_eq_InA {j N k : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    (hk : k ∈ Finset.Icc 7 25) {J : Finset ℕ} (hJ : J ∈ Chains N k) :
    AJ N J = (Finset.Icc 1 N).filter (KcThm26.InA N k (lamOf N J)) := by
  obtain ⟨hpow, _⟩ := Finset.mem_filter.mp hJ
  obtain ⟨hJsub, hJcard⟩ := Finset.mem_powersetCard.mp hpow
  let e : Fin k ↪o ℕ := J.orderEmbOfFin hJcard
  have he_mem : ∀ t : Fin k, e t ∈ J := fun t => Finset.orderEmbOfFin_mem J hJcard t
  have he_surj : ∀ i : J, ∃ t : Fin k, e t = i.val := fun i => by
    have : i.val ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact i.property
    exact this
  ext a
  constructor
  · intro ha
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
    have hf' := Fintype.mem_piFinset.mp hf
    let g : Fin k → ℕ := fun t => f ⟨e t, he_mem t⟩
    have hg_mark : ∀ t : Fin k, g t ∈ KcThm26.markSet N k (lamOf N J) t := fun t => by
      rw [markSet_eq_Pblock hS hk hJ t]; exact hf' ⟨e t, he_mem t⟩
    have hginj : Function.Injective g := by
      intro t₁ t₂ hgt
      by_contra hne
      have hd := Pblock_disjoint hS.hlam1 (e.injective.ne hne)
      change f ⟨e t₁, he_mem t₁⟩ = f ⟨e t₂, he_mem t₂⟩ at hgt
      exact Finset.disjoint_left.mp hd (hf' ⟨e t₁, he_mem t₁⟩) (hgt ▸ hf' ⟨e t₂, he_mem t₂⟩)
    have hprod : ∏ i : J, f i = ∏ t : Fin k, g t := by
      symm
      refine Fintype.prod_equiv (J.orderIsoOfFin hJcard).toEquiv _ _ fun t => rfl
    have hprimes : ∀ p ∈ (Finset.univ : Finset (Fin k)).image g, p.Prime := by
      intro p hp
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp (hf' ⟨e t, he_mem t⟩)).2.1
    have hpf : (∏ t : Fin k, g t).primeFactors = (Finset.univ : Finset (Fin k)).image g := by
      rw [← Finset.prod_image (f := fun p : ℕ => p) (fun x _ y _ h => hginj h)]
      exact Nat.primeFactors_prod hprimes
    have hsq : Squarefree (∏ t : Fin k, g t) := by
      have ht := Nat.squarefree_prod_primeFactors (∏ t : Fin k, g t)
      rwa [hpf, Finset.prod_image (f := fun p : ℕ => p) (fun x _ y _ h => hginj h)] at ht
    have hcard : (∏ t : Fin k, g t).primeFactors.card = k := by
      rw [hpf, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
    have hleN : 1 ≤ ∏ t : Fin k, g t ∧ ∏ t : Fin k, g t ≤ N := by
      have hpos : 1 ≤ ∏ t : Fin k, g t := Finset.one_le_prod fun t _ =>
        (Finset.mem_filter.mp (hf' ⟨e t, he_mem t⟩)).2.1.one_le
      have hsum_two : ∀ B : ℕ, ∑ i ∈ Finset.range (B + 1), ((2 : ℕ) ^ i : ℝ) ≤ 2 * ((2 : ℕ) ^ B : ℝ) := by
        intro B; induction B with
        | zero => norm_num
        | succ m ih => rw [Finset.sum_range_succ, pow_succ]; push_cast at *; linarith
      have hsubR : J ⊆ Finset.range (Bk N 25 + 1) := fun i hi =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp (hJsub hi)).2.trans (Bk_le_Bk25 hS hk)))
      have hsumJ : ∑ i : J, ((2 : ℕ) ^ (i : ℕ) : ℝ) ≤ 2 * ((2 : ℕ) ^ (Bk N 25) : ℝ) := by
        rw [Finset.sum_coe_sort]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsubR (fun _ _ _ => by positivity)).trans
          (hsum_two (Bk N 25))
      have hprodR : ((∏ i : J, f i : ℕ) : ℝ) ≤ (N : ℝ) := by
        rw [Nat.cast_prod]
        calc ∏ i : J, (f i : ℝ) ≤ ∏ i : J, Real.exp (((2 : ℕ) ^ (i : ℕ) : ℝ) * lamBase N) :=
               Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
                 (fun i _ => (Finset.mem_filter.mp (hf' i)).2.2.2.1)
          _ = Real.exp ((∑ i : J, ((2 : ℕ) ^ (i : ℕ) : ℝ)) * lamBase N) := by
               rw [Finset.sum_mul, Real.exp_sum]
          _ ≤ Real.exp (2 * (((2 : ℕ) ^ (Bk N 25) : ℝ) * lamBase N)) := by
               apply Real.exp_le_exp.mpr
               have h0 : 0 ≤ lamBase N := by linarith [hS.hlam1]
               have := mul_le_mul_of_nonneg_right hsumJ h0
               linarith
          _ ≤ Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) := by
               apply Real.exp_le_exp.mpr
               have := Real.exp_le_exp.mp hS.hBk_half
               linarith
          _ ≤ (N : ℝ) ^ (1 / 200 : ℝ) := hS.hA_cap
          _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
               (by exact_mod_cast (show 1 ≤ N by have := hS.hN2; omega)) (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      rw [hprod] at hprodR
      exact ⟨hpos, by exact_mod_cast hprodR⟩
    rw [hprod]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hleN, hsq, hcard, fun t => ?_⟩
    have hsing : ((∏ s : Fin k, g s).primeFactors.filter
        (fun l => l ∈ KcThm26.markSet N k (lamOf N J) t)) = {g t} := by
      ext p
      simp only [Finset.mem_filter, hpf, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨s, rfl⟩, hpm⟩
        by_contra hne
        have hs' : s ≠ t := fun h => hne (congrArg g h)
        rw [markSet_eq_Pblock hS hk hJ t] at hpm
        exact Finset.disjoint_left.mp (Pblock_disjoint hS.hlam1 (e.injective.ne hs'))
          (hf' ⟨e s, he_mem s⟩) hpm
      · rintro rfl; exact ⟨⟨t, rfl⟩, hg_mark t⟩
    rw [hsing, Finset.card_singleton]
  · intro ha
    obtain ⟨_, hsq, hcard, hmarks⟩ := Finset.mem_filter.mp ha
    have hall : ∀ t : Fin k, ∃ p ∈ a.primeFactors, p ∈ KcThm26.markSet N k (lamOf N J) t := by
      intro t
      have hpos : 0 < (a.primeFactors.filter (fun l => l ∈ KcThm26.markSet N k (lamOf N J) t)).card := by
        rw [hmarks t]; norm_num
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
    choose g hg_pf hg_mark using hall
    have hginj : Function.Injective g := by
      intro t₁ t₂ hgt
      by_contra hne
      have h1 := hg_mark t₁; have h2 := hg_mark t₂
      rw [markSet_eq_Pblock hS hk hJ t₁] at h1
      rw [markSet_eq_Pblock hS hk hJ t₂, ← hgt] at h2
      exact Finset.disjoint_left.mp (Pblock_disjoint hS.hlam1 (e.injective.ne hne)) h1 h2
    have hpf : a.primeFactors = (Finset.univ : Finset (Fin k)).image g := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro p hp; obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hp; exact hg_pf t
      · rw [Finset.card_image_of_injective _ hginj, hcard, Finset.card_univ, Fintype.card_fin]
    have hprod : a = ∏ t : Fin k, g t := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq, hpf,
        Finset.prod_image (fun x _ y _ h => hginj h)]
    let iso := J.orderIsoOfFin hJcard
    let f : J → ℕ := fun i => g (iso.symm i)
    refine Finset.mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
    · have hmark := hg_mark (iso.symm i)
      rw [markSet_eq_Pblock hS hk hJ (iso.symm i)] at hmark
      have heq : J.orderEmbOfFin hJcard (iso.symm i) = i.val := by
        change (iso (iso.symm i) : ℕ) = i.val; simp
      rwa [heq] at hmark
    · rw [hprod]
      symm
      refine Fintype.prod_equiv iso.toEquiv _ _ fun t => by simp [f]

lemma divisorMarks_eq_AJ_filter {j N k : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    (hk : k ∈ Finset.Icc 7 25) {J : Finset ℕ} (hJ : J ∈ Chains N k) (u : ℕ) :
    divisorMarks N k (lamOf N J) u = (AJ N J).filter (fun a => a ∣ u) := by
  rw [AJ_eq_InA hS hk hJ, divisorMarks, Finset.filter_filter]

/-! ### 5. Properties of `AJ`, `DJtr`, `EJtr`, uniqueness, and `piJb` bound -/

lemma AJ_props {j N k : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    (hk : k ∈ Finset.Icc 7 25) {J : Finset ℕ} (hJ : J ∈ Chains N k)
    {a : ℕ} (ha : a ∈ AJ N J) :
    Squarefree a ∧ 2 ≤ a ∧ a ≤ N ∧ a.primeFactors.card = k ∧ a.Coprime N ∧
      (a : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ) ∧
      (∀ p ∈ a.primeFactors, p ≤ Zcut j N ∧ ∃ i ∈ J, p ∈ Pblock N i) := by
  obtain ⟨hpow, _⟩ := Finset.mem_filter.mp hJ
  obtain ⟨hJsub, hJcard⟩ := Finset.mem_powersetCard.mp hpow
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
  have hf' := Fintype.mem_piFinset.mp hf
  have hinj : Function.Injective f := by
    intro i₁ i₂ heq
    by_contra hne
    exact Finset.disjoint_left.mp (Pblock_disjoint hS.hlam1 (Subtype.coe_ne_coe.mpr hne))
      (hf' i₁) (heq ▸ hf' i₂)
  have hpr : ∀ p ∈ (Finset.univ : Finset J).image f, p.Prime := by
    intro p hp; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp (hf' i)).2.1
  have hpf : (∏ i : J, f i).primeFactors = (Finset.univ : Finset J).image f := by
    rw [← Finset.prod_image (f := fun p : ℕ => p) (fun x _ y _ h => hinj h)]
    exact Nat.primeFactors_prod hpr
  have hsq : Squarefree (∏ i : J, f i) := by
    have ht := Nat.squarefree_prod_primeFactors (∏ i : J, f i)
    rwa [hpf, Finset.prod_image (f := fun p : ℕ => p) (fun x _ y _ h => hinj h)] at ht
  have hcard : (∏ i : J, f i).primeFactors.card = k := by
    rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hJcard]
  have hsum_two : ∀ B : ℕ, ∑ i ∈ Finset.range (B + 1), ((2 : ℕ) ^ i : ℝ) ≤ 2 * ((2 : ℕ) ^ B : ℝ) := by
    intro B; induction B with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, pow_succ]; push_cast at *; linarith
  have hsubR : J ⊆ Finset.range (Bk N 25 + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp (hJsub hi)).2.trans (Bk_le_Bk25 hS hk)))
  have hsumJ : ∑ i : J, ((2 : ℕ) ^ (i : ℕ) : ℝ) ≤ 2 * ((2 : ℕ) ^ (Bk N 25) : ℝ) := by
    rw [Finset.sum_coe_sort]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubR (fun _ _ _ => by positivity)).trans (hsum_two (Bk N 25))
  have hcap : ((∏ i : J, f i : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ) := by
    rw [Nat.cast_prod]
    calc ∏ i : J, (f i : ℝ) ≤ ∏ i : J, Real.exp (((2 : ℕ) ^ (i : ℕ) : ℝ) * lamBase N) :=
           Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
             (fun i _ => (Finset.mem_filter.mp (hf' i)).2.2.2.1)
      _ = Real.exp ((∑ i : J, ((2 : ℕ) ^ (i : ℕ) : ℝ)) * lamBase N) := by
           rw [Finset.sum_mul, Real.exp_sum]
      _ ≤ Real.exp (2 * (((2 : ℕ) ^ (Bk N 25) : ℝ) * lamBase N)) := by
           apply Real.exp_le_exp.mpr
           have h0 : 0 ≤ lamBase N := by linarith [hS.hlam1]
           have := mul_le_mul_of_nonneg_right hsumJ h0; linarith
      _ ≤ Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) := by
           apply Real.exp_le_exp.mpr; have := Real.exp_le_exp.mp hS.hBk_half; linarith
      _ ≤ (N : ℝ) ^ (1 / 200 : ℝ) := hS.hA_cap
  have hleN : ∏ i : J, f i ≤ N := by
    have h1 : (N : ℝ) ^ (1 / 200 : ℝ) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ (1 / 200 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
             Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := hS.hN2; omega)) (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast (hcap.trans h1)
  have hJne : J.Nonempty := Finset.card_pos.mp (by have := (Finset.mem_Icc.mp hk).1; omega)
  obtain ⟨i0, hi0⟩ := hJne
  have h2 : 2 ≤ ∏ i : J, f i := by
    have hpos : 0 < ∏ i : J, f i := Finset.prod_pos fun i _ => (Finset.mem_filter.mp (hf' i)).2.1.pos
    have hdvd : f ⟨i0, hi0⟩ ∣ ∏ i : J, f i := Finset.dvd_prod_of_mem f (Finset.mem_univ _)
    exact (Finset.mem_filter.mp (hf' ⟨i0, hi0⟩)).2.1.two_le.trans (Nat.le_of_dvd hpos hdvd)
  have hcop : (∏ i : J, f i).Coprime N := by
    refine Nat.Coprime.prod_left fun i _ => ?_
    have hm := (Finset.mem_filter.mp (hf' i)).2
    exact hm.1.coprime_iff_not_dvd.mpr (Int.natCast_dvd_natCast.not.mp hm.2.2.2)
  have hpZ : ∀ p ∈ (∏ i : J, f i).primeFactors, p ≤ Zcut j N ∧ ∃ i ∈ J, p ∈ Pblock N i := by
    intro p hp
    rw [hpf] at hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    have hi25 : (i : ℕ) ≤ Bk N 25 := (Finset.mem_Icc.mp (hJsub i.property)).2.trans (Bk_le_Bk25 hS hk)
    have hpow : ((2 : ℕ) ^ (i : ℕ) : ℝ) ≤ ((2 : ℕ) ^ (Bk N 25) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hi25
    have hleZ : (f i : ℝ) ≤ (Zcut j N : ℝ) := calc
      (f i : ℝ) ≤ Real.exp (((2 : ℕ) ^ (i : ℕ) : ℝ) * lamBase N) := (Finset.mem_filter.mp (hf' i)).2.2.2.1
      _ ≤ Real.exp (((2 : ℕ) ^ (Bk N 25) : ℝ) * lamBase N) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpow (by linarith [hS.hlam1]))
      _ ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) := hS.hBk_half
      _ ≤ Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg (by linarith [hS.hL2] : (0 : ℝ) ≤ Real.log (N : ℝ)) (1 / 2 : ℝ)])
      _ ≤ (Zcut j N : ℝ) := hS.hA_Z
    exact ⟨by exact_mod_cast hleZ, i.val, i.property, hf' i⟩
  exact ⟨hsq, h2, hleN, hcard, hcop, hcap, hpZ⟩

lemma DJtr_props {j N k : ℕ} {J : Finset ℕ} {d : ℕ} (hd : d ∈ DJtr j N k J) :
    1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ) ∧ Squarefree d ∧ d.primeFactors.card + k = j - 1 ∧
      d.Coprime N ∧ (∀ i ∈ J, omegaB N i d = 0) ∧ (∀ p ∈ d.primeFactors, p ≤ Zcut j N) := by
  obtain ⟨hIcc, hc1, hpZ⟩ := Finset.mem_filter.mp hd
  obtain ⟨hd1, hdhi⟩ := Finset.mem_Icc.mp hIcc
  have hcond : Squarefree d ∧ d.primeFactors.card + k = j - 1 ∧
      Nat.Coprime d (Int.natAbs (N : ℤ)) ∧ (d : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) ∧
      (∀ i ∈ J ∪ ZJ N k J, omegaB N i d = 0) ∧
      (∀ k' ∈ Finset.Icc 7 (k - 1), ¬ typB N (J ∪ HnB N d) k') := by
    by_contra hnot
    unfold cstar at hc1
    rw [ite_eq_right hnot] at hc1
    norm_num at hc1
  have hd200 : (d : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ) :=
    (by exact_mod_cast hdhi : (d : ℝ) ≤ (⌊(N : ℝ) ^ (1 / 200 : ℝ)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  refine ⟨hd1, hd200, hcond.1, hcond.2.1, ?_, fun i hi => hcond.2.2.2.2.1 i (Finset.mem_union_left _ hi), hpZ⟩
  simpa using hcond.2.2.1

lemma not_dvd_of_omegaB_zero {N i d p : ℕ} (hd : 0 < d) (h0 : omegaB N i d = 0)
    (hp : p ∈ Pblock N i) : ¬ p ∣ d := by
  intro hdvd
  have hmem : p ∈ (Finset.range (d + 1)).filter (fun q => Nat.Prime q ∧
      Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lamBase N) < (q : ℝ) ∧
      (q : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lamBase N) ∧
      ¬ ((q : ℤ) ∣ (N : ℤ)) ∧ q ∣ d) := by
    obtain ⟨_, hpr, hlo, hup, hnd⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hd hdvd)),
      hpr, hlo, hup, hnd, hdvd⟩
  have hpos : 0 < omegaB N i d := Finset.card_pos.mpr ⟨p, hmem⟩
  omega

lemma EJtr_unique_factor {j N k : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    (hk : k ∈ Finset.Icc 7 25) {J : Finset ℕ} (hJ : J ∈ Chains N k)
    {a₁ a₂ d₁ d₂ : ℕ} (ha₁ : a₁ ∈ AJ N J) (ha₂ : a₂ ∈ AJ N J)
    (hd₁ : d₁ ∈ DJtr j N k J) (hd₂ : d₂ ∈ DJtr j N k J) (heq : a₁ * d₁ = a₂ * d₂) :
    a₁ = a₂ ∧ d₁ = d₂ := by
  have haP₁ := AJ_props hS hk hJ ha₁
  have haP₂ := AJ_props hS hk hJ ha₂
  have hdP₁ := DJtr_props hd₁
  have hdP₂ := DJtr_props hd₂
  have hpf_eq : (a₁ * d₁).primeFactors = (a₂ * d₂).primeFactors := congrArg Nat.primeFactors heq
  rw [Nat.primeFactors_mul (by omega) (by omega), Nat.primeFactors_mul (by omega) (by omega)] at hpf_eq
  have ha_pf : a₁.primeFactors = a₂.primeFactors := by
    ext p
    constructor
    · intro hp
      obtain ⟨_, i, hiJ, hpi⟩ := haP₁.2.2.2.2.2.2 p hp
      have hmem : p ∈ a₂.primeFactors ∪ d₂.primeFactors := hpf_eq ▸ Finset.mem_union_left _ hp
      rcases Finset.mem_union.mp hmem with hpa | hpd
      · exact hpa
      · exfalso
        exact not_dvd_of_omegaB_zero (by omega) (hdP₂.2.2.2.2.2.1 i hiJ) hpi
          (Nat.dvd_of_mem_primeFactors hpd)
    · intro hp
      obtain ⟨_, i, hiJ, hpi⟩ := haP₂.2.2.2.2.2.2 p hp
      have hmem : p ∈ a₁.primeFactors ∪ d₁.primeFactors := hpf_eq.symm ▸ Finset.mem_union_left _ hp
      rcases Finset.mem_union.mp hmem with hpa | hpd
      · exact hpa
      · exfalso
        exact not_dvd_of_omegaB_zero (by omega) (hdP₁.2.2.2.2.2.1 i hiJ) hpi
          (Nat.dvd_of_mem_primeFactors hpd)
  have ha_eq : a₁ = a₂ := by
    rw [← Nat.prod_primeFactors_of_squarefree haP₁.1, ha_pf, Nat.prod_primeFactors_of_squarefree haP₂.1]
  subst ha_eq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < a₁) heq⟩

lemma EJtr_props {j N k : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    (hk : k ∈ Finset.Icc 7 25) {J : Finset ℕ} (hJ : J ∈ Chains N k)
    {e : ℕ} (he : e ∈ EJtr j N k J) :
    1 ≤ e ∧ (e : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) ∧ e.Coprime N ∧
      ∀ p ∈ e.primeFactors, p ≤ Zcut j N := by
  obtain ⟨⟨a, d⟩, had, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨ha, hd⟩ := Finset.mem_product.mp had
  have haP := AJ_props hS hk hJ ha
  have hdP := DJtr_props hd
  have hNpos : (0 : ℝ) < (N : ℝ) := by have := hS.hN2; positivity
  refine ⟨by nlinarith [haP.2.1, hdP.1], ?_, haP.2.2.2.2.1.mul_left hdP.2.2.2.2.1, ?_⟩
  · rw [Nat.cast_mul]
    calc (a : ℝ) * (d : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ) * (N : ℝ) ^ (1 / 200 : ℝ) :=
           mul_le_mul haP.2.2.2.2.2.1 hdP.2.1 (Nat.cast_nonneg _) (by positivity)
      _ = (N : ℝ) ^ (1 / 100 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  · intro p hp
    rw [Nat.primeFactors_mul (by omega) (by omega)] at hp
    rcases Finset.mem_union.mp hp with hpa | hpd
    · exact (haP.2.2.2.2.2.2 p hpa).1
    · exact hdP.2.2.2.2.2.2 p hpd

lemma primeWindowF_eq_marks {j N k : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    (_hη0 : 0 < η) (hk : k ∈ Finset.Icc 7 25) {J : Finset ℕ} (hJ : J ∈ Chains N k)
    {v : ℕ} (hv_lo : loWin N η ≤ v) (hv_hi : v ≤ hiWin N η) :
    primeWindowF N η (EJtr j N k J) v =
      (∑ a ∈ divisorMarks N k (lamOf N J) (N - v), cJlog j N k J ((N - v) / a)).re := by
  have hvN : v ≤ N := hv_hi.trans (by have := hS.hWin_ord.2.2; omega)
  have hNv_lo : η * (N : ℝ) - 2 ≤ ((N - v : ℕ) : ℝ) := by
    have hhi : (hiWin N η : ℝ) ≤ (1 - η) * (N : ℝ) := Nat.floor_le (by
      have h1 : 1 ≤ loWin N η := hS.hWin_ord.1
      have h2 : loWin N η ≤ hiWin N η := hS.hWin_ord.2.1
      have h3 : hiWin N η + 1 ≤ N := hS.hWin_ord.2.2
      have hlo_ge : η * (N : ℝ) ≤ (loWin N η : ℝ) := Nat.le_ceil _
      have hhi_lt : (hiWin N η : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : hiWin N η < N)
      have hlo_le : (loWin N η : ℝ) ≤ (hiWin N η : ℝ) := by exact_mod_cast h2
      linarith)
    have hvR : (v : ℝ) ≤ (hiWin N η : ℝ) := by exact_mod_cast hv_hi
    rw [Nat.cast_sub hvN]; linarith
  have hq_big : ∀ e ∈ EJtr j N k J, e ∣ N - v → (N : ℝ) ^ (1 / 2 : ℝ) < (((N - v) / e : ℕ) : ℝ) := by
    intro e he hdvd
    have heP := EJtr_props hS hk hJ he
    have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast heP.1
    rw [Nat.cast_div hdvd hepos.ne']
    calc (N : ℝ) ^ (1 / 2 : ℝ) < (η * (N : ℝ) - 2) / (N : ℝ) ^ (1 / 100 : ℝ) := hS.hWin_q
      _ ≤ ((N - v : ℕ) : ℝ) / (e : ℝ) := by
          apply div_le_div₀ (by linarith [hS.hWin_q, Real.rpow_pos_of_pos (by have := hS.hN2; positivity : (0 : ℝ) < N) (1 / 2 : ℝ)])
            hNv_lo hepos heP.2.1
  unfold primeWindowF
  rw [ite_eq_left ⟨hv_lo, hv_hi⟩, divisorMarks_eq_AJ_filter hS hk hJ, Complex.re_sum]
  rw [EJtr, Finset.sum_image]
  · rw [Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    by_cases had : a ∣ N - v
    · rw [ite_eq_left had]
      unfold cJlog
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have he_mem : a * d ∈ EJtr j N k J :=
        Finset.mem_image.mpr ⟨(a, d), Finset.mem_product.mpr ⟨ha, hd⟩, rfl⟩
      have hdvd_iff : a * d ∣ N - v ↔ d ∣ (N - v) / a := by
        constructor
        · intro h; exact (Nat.dvd_div_iff_mul_dvd had).mpr (by simpa [mul_comm] using h)
        · intro h; exact mul_comm d a ▸ (Nat.dvd_div_iff_mul_dvd had).mp h
      by_cases hcond : a * d ∣ N - v ∧ ((N - v) / (a * d)).Prime
      · have hbig := hq_big (a * d) he_mem hcond.1
        have hcond' : d ∣ (N - v) / a ∧ (((N - v) / a) / d).Prime ∧
            (N : ℝ) ^ (1 / 2 : ℝ) < ((((N - v) / a) / d : ℕ) : ℝ) := by
          rw [Nat.div_div_eq_div_mul]; exact ⟨hdvd_iff.mp hcond.1, hcond.2, hbig⟩
        rw [ite_eq_left hcond, ite_eq_left hcond', Complex.ofReal_re, Nat.div_div_eq_div_mul]
      · have hcond' : ¬ (d ∣ (N - v) / a ∧ (((N - v) / a) / d).Prime ∧
            (N : ℝ) ^ (1 / 2 : ℝ) < ((((N - v) / a) / d : ℕ) : ℝ)) := by
          rintro ⟨h1, h2, _⟩
          rw [Nat.div_div_eq_div_mul] at h2
          exact hcond ⟨hdvd_iff.mpr h1, h2⟩
        rw [ite_eq_right hcond, ite_eq_right hcond', Complex.zero_re]
    · rw [ite_eq_right had]
      refine Finset.sum_eq_zero fun d _ => ?_
      have hnd : ¬ a * d ∣ N - v := fun h => had ((dvd_mul_right a d).trans h)
      simp [hnd]
  · intro x hx y hy heq
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
    have h := EJtr_unique_factor hS hk hJ hx1 hy1 hx2 hy2 heq
    exact Prod.ext h.1 h.2

lemma cJlog_norm_le_cJtr {j N k : ℕ} (J : Finset ℕ) {m : ℕ} (hm : m ≤ N) :
    ‖cJlog j N k J m‖ ≤ Real.log (N : ℝ) * cJtr j N k J m := by
  unfold cJlog cJtr
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases hc : d ∣ m ∧ Nat.Prime (m / d) ∧ (N : ℝ) ^ (1 / 2 : ℝ) < ((m / d : ℕ) : ℝ)
  · rw [ite_eq_left hc, ite_eq_left hc, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_log (by exact_mod_cast hc.2.1.pos)
      (by exact_mod_cast (Nat.div_le_self m d).trans hm)
  · rw [ite_eq_right hc, ite_eq_right hc, norm_zero, mul_zero]

lemma divisorMarks_cJlog_norm_le {j N k : ℕ} {B0 η : ℝ} (hj : 1 ≤ j) (hS : NestedScales j N B0 η)
    (hk : k ∈ Finset.Icc 7 25) {J : Finset ℕ} (hJ : J ∈ Chains N k)
    {w : ℕ} (hw1 : 1 ≤ w) (hwN : w ≤ N) :
    ‖∑ a ∈ divisorMarks N k (lamOf N J) w, cJlog j N k J (w / a)‖ ≤ Real.log (N : ℝ) := by
  rw [divisorMarks_eq_AJ_filter hS hk hJ]
  have hstep1 : ‖∑ a ∈ (AJ N J).filter (fun a => a ∣ w), cJlog j N k J (w / a)‖ ≤
      Real.log (N : ℝ) * ∑ a ∈ (AJ N J).filter (fun a => a ∣ w), cJtr j N k J (w / a) := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
      cJlog_norm_le_cJtr J ((Nat.div_le_self w a).trans hwN))
  have hstep2 : ∑ a ∈ (AJ N J).filter (fun a => a ∣ w), cJtr j N k J (w / a) ≤ Wtr j N w := by
    let F : ℕ → ℝ := fun k' =>
      ∑ J' ∈ Chains N k', ∑ a ∈ (AJ N J').filter (fun a => a ∣ w), cJtr j N k' J' (w / a)
    have hinner : ∑ a ∈ (AJ N J).filter (fun a => a ∣ w), cJtr j N k J (w / a) ≤ F k :=
      Finset.single_le_sum (f := fun J' => ∑ a ∈ (AJ N J').filter (fun a => a ∣ w), cJtr j N k J' (w / a))
        (fun J' _ => Finset.sum_nonneg fun _ _ => cJtr_nonneg ..) hJ
    have houter : F k ≤ ∑ k' ∈ Finset.Icc 7 25, F k' :=
      Finset.single_le_sum (f := F)
        (fun k' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => cJtr_nonneg ..) hk
    exact hinner.trans houter
  have hW := (Wtr_le_one hj hS hw1 (by
    have : (w : ℝ) ≤ (N : ℝ) := by exact_mod_cast hwN
    linarith)).1
  calc ‖∑ a ∈ (AJ N J).filter (fun a => a ∣ w), cJlog j N k J (w / a)‖
      ≤ Real.log (N : ℝ) * Wtr j N w := hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by linarith [hS.hL2]))
    _ ≤ Real.log (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hW (by linarith [hS.hL2])
    _ = Real.log (N : ℝ) := mul_one _

theorem sum_primeWindowF_le_piJb {j N : ℕ} {B0 η : ℝ} (hj : 1 ≤ j) (hS : NestedScales j N B0 η)
    (hη0 : 0 < η) :
    ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k,
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        Real.log (p : ℝ) * primeWindowF N η (EJtr j N k J) p ≤
      (Real.log (N : ℝ)) ^ 2 * (piJb j N : ℝ) := by
  have hLnn : 0 ≤ Real.log (N : ℝ) := by linarith [hS.hL2]
  have hswap :
      (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k,
        ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          Real.log (p : ℝ) * primeWindowF N η (EJtr j N k J) p) =
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) *
        (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, primeWindowF N η (EJtr j N k J) p) := by
    have h2 : ∀ k ∈ Finset.Icc 7 25,
        (∑ J ∈ Chains N k, ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          Real.log (p : ℝ) * primeWindowF N η (EJtr j N k J) p) =
        ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ∑ J ∈ Chains N k,
          Real.log (p : ℝ) * primeWindowF N η (EJtr j N k J) p := fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [← Finset.mul_sum]
  rw [hswap]
  let S := (Finset.range N).filter (fun p =>
    Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)
  have hbound : ∀ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      Real.log (p : ℝ) *
        (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, primeWindowF N η (EJtr j N k J) p) ≤
      if p ∈ S then (Real.log (N : ℝ)) ^ 2 else 0 := by
    intro p hp
    obtain ⟨hpIcc, hpr⟩ := Finset.mem_filter.mp hp
    by_cases hwin : loWin N η ≤ p ∧ p ≤ hiWin N η
    · have hpN : p < N := by have := hS.hWin_ord.2.2; omega
      have hNp1 : 1 ≤ N - p := by omega
      have hNp3 : ((N - p : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
        have : (N - p : ℕ) ≤ N := Nat.sub_le N p
        have : ((N - p : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
        linarith
      have hinner : (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, primeWindowF N η (EJtr j N k J) p) ≤
          Real.log (N : ℝ) * Wtr j N (N - p) := by
        unfold Wtr
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun J hJ => ?_
        rw [primeWindowF_eq_marks hS hη0 hk hJ hwin.1 hwin.2,
          divisorMarks_eq_AJ_filter hS hk hJ, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        exact (Complex.re_le_norm _).trans
          (cJlog_norm_le_cJtr J ((Nat.div_le_self (N - p) a).trans (Nat.sub_le N p)))
      have hW := Wtr_le_one hj hS hNp1 hNp3
      by_cases hW0 : Wtr j N (N - p) = 0
      · rw [hW0, mul_zero] at hinner
        have hnonpos : Real.log (p : ℝ) *
            (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, primeWindowF N η (EJtr j N k J) p) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.log_natCast_nonneg p) hinner
        split_ifs <;> linarith [sq_nonneg (Real.log (N : ℝ))]
      · have hmemS : p ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hpN, hpr, (hW.2 hW0).1, (hW.2 hW0).2⟩
        rw [ite_eq_left hmemS]
        have hlogp : Real.log (p : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hpN.le)
        calc Real.log (p : ℝ) *
              (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, primeWindowF N η (EJtr j N k J) p)
            ≤ Real.log (p : ℝ) * (Real.log (N : ℝ) * Wtr j N (N - p)) :=
              mul_le_mul_of_nonneg_left hinner (Real.log_natCast_nonneg p)
          _ ≤ Real.log (N : ℝ) * (Real.log (N : ℝ) * 1) := by
              apply mul_le_mul hlogp (mul_le_mul_of_nonneg_left hW.1 hLnn)
                (mul_nonneg hLnn (Wtr_nonneg ..)) hLnn
          _ = (Real.log (N : ℝ)) ^ 2 := by ring
    · have hz : ∀ k ∈ Finset.Icc 7 25, ∀ J ∈ Chains N k, primeWindowF N η (EJtr j N k J) p = 0 := by
        intro k _ J _; unfold primeWindowF; simp [hwin]
      rw [Finset.sum_eq_zero (fun k hk => Finset.sum_eq_zero (hz k hk)), mul_zero]
      split_ifs <;> positivity
  calc (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) *
          (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, primeWindowF N η (EJtr j N k J) p))
      ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, if p ∈ S then (Real.log (N : ℝ)) ^ 2 else 0 :=
        Finset.sum_le_sum hbound
    _ = ∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter (· ∈ S), (Real.log (N : ℝ)) ^ 2 := by
        conv_rhs => rw [Finset.sum_filter]
    _ ≤ ∑ _p ∈ S, (Real.log (N : ℝ)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2)
          (fun _ _ _ => sq_nonneg _)
    _ = (Real.log (N : ℝ)) ^ 2 * (piJb j N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

/-! ### 6. L2 moment of `cJlog`, `DJtr` mass upper bound, and `Chains` cardinality -/

lemma cJlog_unique_d {N u : ℕ} (hu : u ≤ N)
    {d₁ d₂ : ℕ}
    (h₁ : d₁ ∣ u ∧ Nat.Prime (u / d₁) ∧ (N : ℝ) ^ (1 / 2 : ℝ) < ((u / d₁ : ℕ) : ℝ))
    (h₂ : d₂ ∣ u ∧ Nat.Prime (u / d₂) ∧ (N : ℝ) ^ (1 / 2 : ℝ) < ((u / d₂ : ℕ) : ℝ)) :
    d₁ = d₂ := by
  let q₁ := u / d₁
  let q₂ := u / d₂
  have hqeq : q₁ = q₂ := by
    by_contra hne
    have hcop : q₁.Coprime q₂ := (Nat.coprime_primes h₁.2.1 h₂.2.1).mpr hne
    have hd1 : q₁ ∣ u := Nat.div_dvd_of_dvd h₁.1
    have hd2 : q₂ ∣ u := Nat.div_dvd_of_dvd h₂.1
    have hprod : q₁ * q₂ ∣ u := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
    have hupos : 0 < u := Nat.pos_of_ne_zero (fun h => by subst h; exact Nat.not_prime_zero (by simpa using h₁.2.1))
    have hle : q₁ * q₂ ≤ N := (Nat.le_of_dvd hupos hprod).trans hu
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := lt_of_lt_of_le hupos hu; exact_mod_cast this
    have hgt : (N : ℝ) < ((q₁ * q₂ : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      calc (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
             rw [← Real.rpow_add hNpos]; norm_num
        _ < (q₁ : ℝ) * (q₂ : ℝ) := mul_lt_mul'' h₁.2.2 h₂.2.2 (by positivity) (by positivity)
    exact hgt.not_ge (by exact_mod_cast hle)
  have h1 := Nat.mul_div_cancel' h₁.1
  have h2 := Nat.mul_div_cancel' h₂.1
  change d₁ * q₁ = u at h1
  change d₂ * q₂ = u at h2
  rw [hqeq] at h1
  exact Nat.eq_of_mul_eq_mul_right h₂.2.1.pos (h1.trans h2.symm)

lemma cJlog_norm_sq_eq {j N k u : ℕ} (J : Finset ℕ) (hu : u ≤ N) :
    ‖cJlog j N k J u‖ ^ 2 = ∑ d ∈ DJtr j N k J,
      if d ∣ u ∧ Nat.Prime (u / d) ∧ (N : ℝ) ^ (1 / 2 : ℝ) < ((u / d : ℕ) : ℝ)
      then (Real.log ((u / d : ℕ) : ℝ)) ^ 2 else 0 := by
  by_cases hex : ∃ d ∈ DJtr j N k J,
      d ∣ u ∧ Nat.Prime (u / d) ∧ (N : ℝ) ^ (1 / 2 : ℝ) < ((u / d : ℕ) : ℝ)
  · obtain ⟨d0, hd0, hcond⟩ := hex
    have hval : cJlog j N k J u = (Real.log ((u / d0 : ℕ) : ℝ) : ℂ) := by
      unfold cJlog
      rw [Finset.sum_eq_single d0]
      · rw [ite_eq_left hcond]
      · intro d _ hne
        have : ¬ (d ∣ u ∧ Nat.Prime (u / d) ∧ (N : ℝ) ^ (1 / 2 : ℝ) < ((u / d : ℕ) : ℝ)) :=
          fun hc => hne (cJlog_unique_d hu hc hcond)
        rw [ite_eq_right this]
      · intro h; exact (h hd0).elim
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    symm
    rw [Finset.sum_eq_single d0]
    · rw [ite_eq_left hcond]
    · intro d _ hne
      have : ¬ (d ∣ u ∧ Nat.Prime (u / d) ∧ (N : ℝ) ^ (1 / 2 : ℝ) < ((u / d : ℕ) : ℝ)) :=
        fun hc => hne (cJlog_unique_d hu hc hcond)
      rw [ite_eq_right this]
    · intro h; exact (h hd0).elim
  · push Not at hex
    have hval : cJlog j N k J u = 0 := by
      unfold cJlog
      refine Finset.sum_eq_zero fun d hd => ?_
      have hnot : ¬ (d ∣ u ∧ Nat.Prime (u / d) ∧ (N : ℝ) ^ (1 / 2 : ℝ) < ((u / d : ℕ) : ℝ)) := by
        rintro ⟨h1, h2, h3⟩; exact (hex d hd h1 h2).not_gt h3
      rw [ite_eq_right hnot]
    rw [hval, norm_zero, zero_pow two_ne_zero]
    symm
    refine Finset.sum_eq_zero fun d hd => ?_
    have hnot : ¬ (d ∣ u ∧ Nat.Prime (u / d) ∧ (N : ℝ) ^ (1 / 2 : ℝ) < ((u / d : ℕ) : ℝ)) := by
      rintro ⟨h1, h2, h3⟩; exact (hex d hd h1 h2).not_gt h3
    rw [ite_eq_right hnot]

lemma chebyshev_theta_le (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) ≤ (Real.log 4 + 4) * (n : ℝ) := by
  have h1 : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) ≤
      ∑ q ∈ Finset.Icc 1 n, vonMangoldt q := by
    calc ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)
        = ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, vonMangoldt p :=
          Finset.sum_congr rfl fun p hp => (vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
      _ ≤ ∑ q ∈ Finset.Icc 1 n, vonMangoldt q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg)
  have hpsi : ∑ q ∈ Finset.Icc 1 n, vonMangoldt q ≤ (Real.log 4 + 4) * (n : ℝ) := by
    simpa [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc] using
      Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  exact h1.trans hpsi

theorem cJlog_l2_moment {j N k Y : ℕ} (J : Finset ℕ) (hL : 1 < Real.log (N : ℝ)) (_hY : 1 ≤ Y) :
    ∑ u ∈ Finset.Icc 1 (N / Y), ‖cJlog j N k J u‖ ^ 2 ≤
      (Real.log 4 + 4) * Real.log (N : ℝ) * ((N : ℝ) / (Y : ℝ)) *
        (∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ)) := by
  have hlog : 0 ≤ Real.log (N : ℝ) := by linarith
  have hstep1 : ∑ u ∈ Finset.Icc 1 (N / Y), ‖cJlog j N k J u‖ ^ 2 ≤
      Real.log (N : ℝ) * ∑ d ∈ DJtr j N k J,
        ∑ u ∈ (Finset.Icc 1 (N / Y)).filter (fun u => d ∣ u ∧ (u / d).Prime),
          Real.log ((u / d : ℕ) : ℝ) := by
    have hsq : ∀ u ∈ Finset.Icc 1 (N / Y),
        ‖cJlog j N k J u‖ ^ 2 = ∑ d ∈ DJtr j N k J,
          if d ∣ u ∧ Nat.Prime (u / d) ∧ (N : ℝ) ^ (1 / 2 : ℝ) < ((u / d : ℕ) : ℝ)
          then (Real.log ((u / d : ℕ) : ℝ)) ^ 2 else 0 := fun u hu =>
      cJlog_norm_sq_eq J ((Finset.mem_Icc.mp hu).2.trans (Nat.div_le_self N Y))
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have huN : u ≤ N := (Finset.mem_Icc.mp hu).2.trans (Nat.div_le_self N Y)
    by_cases h1 : d ∣ u ∧ (u / d).Prime
    · rw [ite_eq_left h1]
      by_cases h2 : (N : ℝ) ^ (1 / 2 : ℝ) < ((u / d : ℕ) : ℝ)
      · rw [ite_eq_left ⟨h1.1, h1.2, h2⟩, sq]
        have hle : Real.log ((u / d : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by exact_mod_cast h1.2.pos)
            (by exact_mod_cast (Nat.div_le_self u d).trans huN)
        exact mul_le_mul_of_nonneg_right hle (Real.log_natCast_nonneg _)
      · have hnot : ¬ (d ∣ u ∧ (u / d).Prime ∧ (N : ℝ) ^ (1 / 2 : ℝ) < ((u / d : ℕ) : ℝ)) :=
          fun hc => h2 hc.2.2
        rw [ite_eq_right hnot]
        exact mul_nonneg hlog (Real.log_natCast_nonneg _)
    · have hnot : ¬ (d ∣ u ∧ (u / d).Prime ∧ (N : ℝ) ^ (1 / 2 : ℝ) < ((u / d : ℕ) : ℝ)) :=
        fun hc => h1 ⟨hc.1, hc.2.1⟩
      rw [ite_eq_right h1, ite_eq_right hnot, mul_zero]
  have hinner : ∀ d ∈ DJtr j N k J,
      ∑ u ∈ (Finset.Icc 1 (N / Y)).filter (fun u => d ∣ u ∧ (u / d).Prime),
        Real.log ((u / d : ℕ) : ℝ) ≤
      (Real.log 4 + 4) * ((N : ℝ) / (Y : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by
    intro d hd
    have hdpos : 0 < d := (DJtr_props hd).1
    have hbij : ∑ u ∈ (Finset.Icc 1 (N / Y)).filter (fun u => d ∣ u ∧ (u / d).Prime),
          Real.log ((u / d : ℕ) : ℝ) =
        ∑ q ∈ (Finset.Icc 1 ((N / Y) / d)).filter Nat.Prime, Real.log (q : ℝ) := by
      refine Finset.sum_bij (fun u _ => u / d) ?_ ?_ ?_ ?_
      · intro u hu
        obtain ⟨hIcc, hdvd, hq⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨hq.one_le, Nat.div_le_div_right (Finset.mem_Icc.mp hIcc).2⟩, hq⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (Finset.mem_filter.mp hu₁).2.1
        have h2 := (Finset.mem_filter.mp hu₂).2.1
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
      · intro q hq
        obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hq
        refine ⟨d * q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right d q, ?_⟩,
          Nat.mul_div_cancel_left q hdpos⟩
        · exact Nat.mul_pos hdpos hpr.pos
        · exact Nat.mul_comm q d ▸ (Nat.le_div_iff_mul_le hdpos).mp (Finset.mem_Icc.mp hIcc).2
        · rwa [Nat.mul_div_cancel_left q hdpos]
      · intro _ _; rfl
    rw [hbij]
    have hch := chebyshev_theta_le ((N / Y) / d)
    have hdiv : (((N / Y) / d : ℕ) : ℝ) ≤ ((N : ℝ) / (Y : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by
      have h1 : (((N / Y) / d : ℕ) : ℝ) ≤ ((N / Y : ℕ) : ℝ) / (d : ℝ) :=
        Nat.cast_div_le
      have h2 : ((N / Y : ℕ) : ℝ) ≤ (N : ℝ) / (Y : ℝ) := Nat.cast_div_le
      calc (((N / Y) / d : ℕ) : ℝ) ≤ ((N / Y : ℕ) : ℝ) / (d : ℝ) := h1
        _ ≤ ((N : ℝ) / (Y : ℝ)) / (d : ℝ) := div_le_div_of_nonneg_right h2 (by positivity)
        _ = ((N : ℝ) / (Y : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by ring
    calc ∑ q ∈ (Finset.Icc 1 ((N / Y) / d)).filter Nat.Prime, Real.log (q : ℝ)
        ≤ (Real.log 4 + 4) * (((N / Y) / d : ℕ) : ℝ) := hch
      _ ≤ (Real.log 4 + 4) * (((N : ℝ) / (Y : ℝ)) * ((1 : ℝ) / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (Real.log 4 + 4) * ((N : ℝ) / (Y : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by ring
  calc ∑ u ∈ Finset.Icc 1 (N / Y), ‖cJlog j N k J u‖ ^ 2
      ≤ Real.log (N : ℝ) * ∑ d ∈ DJtr j N k J,
          ((Real.log 4 + 4) * ((N : ℝ) / (Y : ℝ)) * ((1 : ℝ) / (d : ℝ))) :=
        hstep1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) hlog)
    _ = (Real.log 4 + 4) * Real.log (N : ℝ) * ((N : ℝ) / (Y : ℝ)) *
          (∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ)) := by
        rw [← Finset.mul_sum]; ring

lemma Chains_card_le {j N k : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    (hk : k ∈ Finset.Icc 7 25) :
    ((Chains N k).card : ℝ) ≤ (2 * Real.log (Real.log (N : ℝ))) ^ k := by
  have h1 : (Chains N k).card ≤ (Bk N k) ^ k := by
    calc (Chains N k).card
        ≤ ((Finset.Icc 1 (Bk N k)).powersetCard k).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = Nat.choose (Bk N k) k := by rw [Finset.card_powersetCard, Nat.card_Icc]; simp
      _ ≤ (Bk N k) ^ k := (Nat.choose_le_descFactorial (Bk N k) k).trans (Nat.descFactorial_le_pow (Bk N k) k)
  calc ((Chains N k).card : ℝ) ≤ ((Bk N k : ℝ)) ^ k := by exact_mod_cast h1
    _ ≤ (2 * Real.log (Real.log (N : ℝ))) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hS.hBk_log k hk) k

theorem DJtr_inv_sum_le (hM : mertensWindowStmt) (j : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ k ∈ Finset.Icc 7 25, ∀ J ∈ Chains N k,
      ∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ) ≤ (2 * Real.log (Real.log (N : ℝ))) ^ j := by
  obtain ⟨C, M, hC, hMert⟩ := hM
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl2 := Real.tendsto_log_atTop.comp hl
  filter_upwards [eventually_ge_atTop (4 : ℕ), hl.eventually_ge_atTop (max 2 C),
    hl2.eventually_ge_atTop (max (|M| + 2) 2)] with N hN hL hL2
  intro k hk J _
  change max 2 C ≤ Real.log (N : ℝ) at hL
  change max (|M| + 2) 2 ≤ Real.log (Real.log (N : ℝ)) at hL2
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hmert := hMert (N : ℝ) hN2
  rw [Nat.floor_natCast] at hmert
  have hLpos : 0 < Real.log (N : ℝ) := by linarith [(le_max_left _ _).trans hL]
  have hCL : C / Real.log (N : ℝ) ≤ 1 := (div_le_one hLpos).mpr ((le_max_right _ _).trans hL)
  have hsumP : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      2 * Real.log (Real.log (N : ℝ)) := by
    have h1 := (abs_sub_le_iff.mp hmert).1
    have hM2 : |M| + 2 ≤ Real.log (Real.log (N : ℝ)) := (le_max_left _ _).trans hL2
    have hMle : M ≤ |M| := le_abs_self M
    linarith
  let r := j - 1 - k
  have hmap : DJtr j N k J ⊆ (((Finset.Icc 1 N).filter Nat.Prime).powersetCard r).image (fun s => ∏ p ∈ s, p) := by
    intro d hd
    have hdP := DJtr_props hd
    have hdleN : d ≤ N := by
      have h1 : (N : ℝ) ^ (1 / 200 : ℝ) ≤ (N : ℝ) := by
        calc (N : ℝ) ^ (1 / 200 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
               Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      exact_mod_cast hdP.2.1.trans h1
    refine Finset.mem_image.mpr ⟨d.primeFactors, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
      Nat.prod_primeFactors_of_squarefree hdP.2.2.1⟩
    · intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, (Nat.le_of_dvd (by omega) hdvd).trans hdleN⟩, hpr⟩
    · dsimp [r]; omega
  have hsum_le : ∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ) ≤
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ r := by
    calc ∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ (((Finset.Icc 1 N).filter Nat.Prime).powersetCard r).image (fun s => ∏ p ∈ s, p),
            (1 : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by positivity)
      _ ≤ ∑ s ∈ ((Finset.Icc 1 N).filter Nat.Prime).powersetCard r,
            (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin r => (Finset.Icc 1 N).filter Nat.Prime),
            ∏ i : Fin r, (1 : ℝ) / (f i : ℝ) := by
          let P := (Finset.Icc 1 N).filter Nat.Prime
          let emb : Finset ℕ → (Fin r → ℕ) := fun s =>
            if h : s.card = r then fun i => s.orderEmbOfFin h i else fun _ => 0
          have hemb_mem : ∀ s ∈ P.powersetCard r, emb s ∈ Fintype.piFinset (fun _ : Fin r => P) := by
            intro s hs
            have hc := (Finset.mem_powersetCard.mp hs).2
            simp only [emb, dite_eq_left hc]
            exact Fintype.mem_piFinset.mpr fun i =>
              (Finset.mem_powersetCard.mp hs).1 (Finset.orderEmbOfFin_mem s hc i)
          have hemb_inj : Set.InjOn emb (P.powersetCard r : Set (Finset ℕ)) := by
            intro s₁ hs₁ s₂ hs₂ heq
            have hc₁ := (Finset.mem_powersetCard.mp hs₁).2
            have hc₂ := (Finset.mem_powersetCard.mp hs₂).2
            simp only [emb, dite_eq_left hc₁, dite_eq_left hc₂] at heq
            ext p
            have hr₁ : p ∈ s₁ ↔ p ∈ Set.range (s₁.orderEmbOfFin hc₁) := by
              rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
            have hr₂ : p ∈ s₂ ↔ p ∈ Set.range (s₂.orderEmbOfFin hc₂) := by
              rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
            rw [hr₁, hr₂]
            change (∃ i, s₁.orderEmbOfFin hc₁ i = p) ↔ ∃ i, s₂.orderEmbOfFin hc₂ i = p
            simp [congrFun heq]
          calc ∑ s ∈ P.powersetCard r, (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)
              = ∑ s ∈ P.powersetCard r, ∏ i : Fin r, (1 : ℝ) / (emb s i : ℝ) := by
                refine Finset.sum_congr rfl fun s hs => ?_
                have hc := (Finset.mem_powersetCard.mp hs).2
                simp only [emb, dite_eq_left hc, one_div, Finset.prod_inv_distrib, Nat.cast_prod]
                congr 1
                rw [← Finset.prod_image (f := fun p : ℕ => (p : ℝ))
                  (fun x _ y _ h => (s.orderEmbOfFin hc).injective h)]
                congr 1
                ext p
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                have : p ∈ Set.range (s.orderEmbOfFin hc) ↔ p ∈ s := by
                  rw [Finset.range_orderEmbOfFin]; rfl
                exact this.symm
            _ = ∑ f ∈ (P.powersetCard r).image emb, ∏ i : Fin r, (1 : ℝ) / (f i : ℝ) :=
                (Finset.sum_image (f := fun g : Fin r → ℕ => ∏ i : Fin r, (1 : ℝ) / (g i : ℝ)) hemb_inj).symm
            _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin r => P), ∏ i : Fin r, (1 : ℝ) / (f i : ℝ) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
                intro f hf
                obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hf
                exact hemb_mem s hs
      _ = (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ r := by
          rw [← Finset.prod_univ_sum (t := fun _ : Fin r => (Finset.Icc 1 N).filter Nat.Prime)
            (f := fun _ p => (1 : ℝ) / (p : ℝ))]
          simp
  have h2L2 : 1 ≤ 2 * Real.log (Real.log (N : ℝ)) := by
    have := (le_max_right _ _).trans hL2; linarith
  calc ∑ d ∈ DJtr j N k J, (1 : ℝ) / (d : ℝ)
      ≤ (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ r := hsum_le
    _ ≤ (2 * Real.log (Real.log (N : ℝ))) ^ r :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsumP r
    _ ≤ (2 * Real.log (Real.log (N : ℝ))) ^ j :=
        pow_le_pow_right₀ h2L2 (by dsimp [r]; omega)

end
end KcOmegaHalfJ50
