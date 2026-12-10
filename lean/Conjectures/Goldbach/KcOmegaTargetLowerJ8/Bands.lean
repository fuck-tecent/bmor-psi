import Mathlib
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2Defs

/-!
Disjoint prime bands, global uniqueness, L2 moment of the composite cofactor weight,
and Mertens reciprocal mass bounds for `L-goldbach-kc-omega-target-lower-j8`.
-/

namespace KcOmegaLowerJ8

open Finset Filter ArithmeticFunction
open scoped BigOperators Classical

noncomputable section

/-- Mertens second theorem interface (supplied in the entry file from `BinaryShiftShortMixedEnergy`). -/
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

theorem C2_pos : 0 < C2 := by
  let f : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
  have hf : Summable f := by
    have major := (Real.summable_one_div_nat_add_rpow (-1) 2).2 (by norm_num)
    refine Summable.of_nonneg_of_le ?_ ?_ major
    · intro p
      dsimp [f]
      split_ifs <;> positivity
    · intro p
      simp only [Real.rpow_two, sq_abs, ← sub_eq_add_neg]
      dsimp [f]
      split_ifs <;> first | exact le_rfl | positivity
  have hfac : ∀ p : ℕ, (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) = 1 + -f p := by
    intro p
    dsimp [f]
    split_ifs <;> ring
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

/-- Base scale `λ₀ = (log N)^(1/2000)`. -/
def lam0 (N : ℕ) : ℝ :=
  (Real.log (N : ℝ)) ^ (1 / 2000 : ℝ)

/-- Upper band cutoff `exp(2 * (log N)^(1/1000))`. -/
def bandCut (N : ℕ) : ℝ :=
  Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ))

/-- Number of dyadic scales fitting between `lam0` and `(log N)^(1/1000)`. -/
def BN (N : ℕ) : ℕ :=
  ⌊((1 / 2000 : ℝ) * Real.log (Real.log (N : ℝ))) / Real.log 2⌋₊

/-- Family of 7-element chains of separated band indices. -/
def Chains7 (N : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (BN N / 3)).powersetCard 7

/-- The `t`-th band exponent (`1 ≤ t ≤ 7`) associated to a chain `s`. -/
def chainIdx (s : Finset ℕ) (t : ℕ) : ℕ :=
  if h : 1 ≤ t ∧ t ≤ s.card then
    3 * (s.orderEmbOfFin rfl ⟨t - 1, by omega⟩) + 1
  else 0

/-- The scale sequence `λ_t` associated to a 7-chain `s`. -/
def lamOf (N : ℕ) (s : Finset ℕ) (t : ℕ) : ℝ :=
  if 1 ≤ t ∧ t ≤ 7 then (2 : ℝ) ^ (chainIdx s t) * lam0 N else 0

/-- Lower prime reservoir `P_d(N)`: primes in `((log N)^2, exp(λ₀)]` not dividing `N`. -/
def Pd (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun p =>
    Nat.Prime p ∧ ¬ (p ∣ N) ∧ (Real.log (N : ℝ)) ^ 2 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (lam0 N))

/-- Products of `m` distinct primes from `P_d(N)`. -/
def Dm (m N : ℕ) : Finset ℕ :=
  ((Pd N).powersetCard m).image (fun s => ∏ p ∈ s, p)

/-- 7-fold marked multipliers for chain `s`. -/
def AJ (N : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (KcThm26.InA N 7 (lamOf N s))

/-- Composite multipliers `e = a * d` for chain `s`. -/
def EJ (m N : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (AJ N s ×ˢ Dm m N).image (fun t => t.1 * t.2)

/-- Divisor marks matching `GoldbachPowers113.divisorMarks`. -/
def divisorMarks (N k : ℕ) (lam : ℕ → ℝ) (u : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun a => KcThm26.InA N k lam a ∧ a ∣ u)

/-- Prime central weight matching `GoldbachPreparation.TypeICenter.primeCenterF`. -/
def primeCenterF (N : ℕ) (fam : Finset ℕ) (v : ℕ) : ℝ :=
  if N ≤ 4 * v ∧ 4 * v ≤ 3 * N then
    ∑ a ∈ fam, if a ∣ N - v ∧ ((N - v) / a).Prime then Real.log (((N - v) / a : ℕ) : ℝ) else 0
  else 0

/-- Composite cofactor weight `c_m(u)` for Type II summation. -/
def cm (m N u : ℕ) : ℂ :=
  ∑ d ∈ Dm m N,
    if d ∣ u ∧ (u / d).Prime ∧ bandCut N < ((u / d : ℕ) : ℝ)
    then (Real.log ((u / d : ℕ) : ℝ) : ℂ) else 0

/-! ### 1. Properties of chains and `lamOf` -/

lemma mem_Chains7 {N : ℕ} {s : Finset ℕ} (hs : s ∈ Chains7 N) :
    s ⊆ Finset.range (BN N / 3) ∧ s.card = 7 :=
  Finset.mem_powersetCard.mp hs

lemma chainIdx_mem {N : ℕ} {s : Finset ℕ} (hs : s ∈ Chains7 N) {t : ℕ} (ht1 : 1 ≤ t) (ht7 : t ≤ 7) :
    ∃ u ∈ s, chainIdx s t = 3 * u + 1 := by
  have hcard : s.card = 7 := (mem_Chains7 hs).2
  refine ⟨s.orderEmbOfFin rfl ⟨t - 1, by omega⟩, Finset.orderEmbOfFin_mem s rfl _, ?_⟩
  simp [chainIdx, ht1, show t ≤ s.card by omega]

lemma chainIdx_range {N : ℕ} {s : Finset ℕ} (hs : s ∈ Chains7 N) {t : ℕ} (ht1 : 1 ≤ t) (ht7 : t ≤ 7) :
    1 ≤ chainIdx s t ∧ chainIdx s t ≤ BN N := by
  obtain ⟨u, hu, heq⟩ := chainIdx_mem hs ht1 ht7
  have huB : u < BN N / 3 := Finset.mem_range.mp ((mem_Chains7 hs).1 hu)
  rw [heq]
  omega

lemma chainIdx_step {N : ℕ} {s : Finset ℕ} (hs : s ∈ Chains7 N) {t : ℕ} (ht1 : 1 ≤ t) (ht7 : t < 7) :
    chainIdx s t + 3 ≤ chainIdx s (t + 1) := by
  have hcard : s.card = 7 := (mem_Chains7 hs).2
  have h1 : 1 ≤ t ∧ t ≤ s.card := ⟨ht1, by omega⟩
  have h2 : 1 ≤ t + 1 ∧ t + 1 ≤ s.card := ⟨by omega, by omega⟩
  simp only [chainIdx, h1, h2, and_self, ↓reduceDIte]
  have hlt : (⟨t - 1, by omega⟩ : Fin s.card) < ⟨t + 1 - 1, by omega⟩ := by
    change t - 1 < t + 1 - 1
    omega
  have hstrict := (s.orderEmbOfFin rfl).strictMono hlt
  omega

lemma two_pow_BN_mul_lam0 {N : ℕ} (hL : 1 ≤ Real.log (N : ℝ)) :
    (2 : ℝ) ^ (BN N) * lam0 N ≤ (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) := by
  let L := Real.log (N : ℝ)
  have hLp : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBN : (BN N : ℝ) ≤ ((1 / 2000 : ℝ) * Real.log L) / Real.log 2 :=
    Nat.floor_le (by positivity)
  have hexp : (BN N : ℝ) * Real.log 2 ≤ (1 / 2000 : ℝ) * Real.log L :=
    (le_div_iff₀ hlog2).mp hBN
  have h2pow : (2 : ℝ) ^ (BN N) ≤ L ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos hLp]
    exact Real.exp_le_exp.mpr (by linarith)
  calc (2 : ℝ) ^ (BN N) * lam0 N
      ≤ L ^ (1 / 2000 : ℝ) * L ^ (1 / 2000 : ℝ) :=
        mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hLp.le _)
    _ = L ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_add hLp]; norm_num

lemma lamOf_bounds {N : ℕ} (hL : 1 ≤ Real.log (N : ℝ)) {s : Finset ℕ} (hs : s ∈ Chains7 N)
    {t : ℕ} (ht1 : 1 ≤ t) (ht7 : t ≤ 7) :
    2 * lam0 N ≤ lamOf N s t ∧ lamOf N s t ≤ (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) := by
  have hlam0 : 0 ≤ lam0 N := Real.rpow_nonneg (by linarith : 0 ≤ Real.log (N : ℝ)) _
  obtain ⟨hlo, hhi⟩ := chainIdx_range hs ht1 ht7
  simp only [lamOf, ht1, ht7, and_self, ↓reduceIte]
  constructor
  · have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (chainIdx s t) := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlo)
    exact mul_le_mul_of_nonneg_right h2 hlam0
  · calc (2 : ℝ) ^ (chainIdx s t) * lam0 N
        ≤ (2 : ℝ) ^ (BN N) * lam0 N :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hhi) hlam0
      _ ≤ (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) := two_pow_BN_mul_lam0 hL

lemma lamOf_sep {N : ℕ} (hL : 1 ≤ Real.log (N : ℝ)) {s : Finset ℕ} (hs : s ∈ Chains7 N)
    {t : ℕ} (ht1 : 1 ≤ t) (ht7 : t < 7) :
    7 * lamOf N s t ≤ lamOf N s (t + 1) := by
  have hlam0 : 0 ≤ lam0 N := Real.rpow_nonneg (by linarith : 0 ≤ Real.log (N : ℝ)) _
  have hstep := chainIdx_step hs ht1 ht7
  simp only [lamOf, ht1, ht7.le, show 1 ≤ t + 1 by omega, show t + 1 ≤ 7 by omega, and_self, ↓reduceIte]
  have hpow : (7 : ℝ) * (2 : ℝ) ^ (chainIdx s t) ≤ (2 : ℝ) ^ (chainIdx s (t + 1)) := by
    calc (7 : ℝ) * (2 : ℝ) ^ (chainIdx s t)
        ≤ (2 : ℝ) ^ 3 * (2 : ℝ) ^ (chainIdx s t) := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (chainIdx s t) := by positivity
          nlinarith
      _ = (2 : ℝ) ^ (chainIdx s t + 3) := by rw [pow_add]; ring
      _ ≤ (2 : ℝ) ^ (chainIdx s (t + 1)) := pow_le_pow_right₀ (by norm_num) hstep
  calc 7 * ((2 : ℝ) ^ (chainIdx s t) * lam0 N)
      = (7 * (2 : ℝ) ^ (chainIdx s t)) * lam0 N := by ring
    _ ≤ (2 : ℝ) ^ (chainIdx s (t + 1)) * lam0 N := mul_le_mul_of_nonneg_right hpow hlam0

lemma eventually_log_le_mul_rpow {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, c * Real.log L ≤ L ^ b := by
  have h := (isLittleO_log_rpow_atTop hb).bound (show 0 < 1 / c by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL h1
  have hlp : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg h1
  simp only [Real.norm_eq_abs, abs_of_nonneg hlog,
    abs_of_nonneg (Real.rpow_nonneg hlp.le b)] at hL
  have hmul := mul_le_mul_of_nonneg_left hL hc.le
  calc c * Real.log L ≤ c * (1 / c * L ^ b) := hmul
    _ = L ^ b := by field_simp

lemma eventually_rpow_le_rpow {c a b : ℝ} (hab : a < b) :
    ∀ᶠ L : ℝ in atTop, c * L ^ a ≤ L ^ b := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop c
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL h1
  have hlp : 0 < L := by linarith
  have ha : 0 ≤ L ^ a := Real.rpow_nonneg hlp.le a
  calc c * L ^ a ≤ L ^ (b - a) * L ^ a := mul_le_mul_of_nonneg_right hL ha
    _ = L ^ b := by rw [← Real.rpow_add hlp, sub_add_cancel]

theorem family_lamOf :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Chains7 N, KcThm26.Family N 7 (lamOf N s) (91105 / 4) (1 / 1000) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually_ge_atTop 1,
    hlog.eventually (eventually_log_le_mul_rpow (c := 91105 / 8) (b := 1 / 2000) (by norm_num) (by norm_num))]
    with N hL hbig
  intro s hs
  refine ⟨?_, (lamOf_bounds hL hs (by omega) le_rfl).2, fun i hi1 hi7 => lamOf_sep hL hs hi1 hi7⟩
  have h1 := (lamOf_bounds hL hs le_rfl (by omega)).1
  change (91105 / 8 : ℝ) * Real.log (Real.log (N : ℝ)) ≤ lam0 N at hbig
  linarith

/-! ### 2. Disjoint prime bands and element structure -/

lemma dyadic_band_disjoint {x : ℝ} (hx : 0 < x) {u v : ℕ} (huv : u ≠ v) {p : ℝ}
    (hu : Real.exp ((2 : ℝ) ^ (3 * u + 1) * x) < p ∧ p ≤ Real.exp (2 * ((2 : ℝ) ^ (3 * u + 1) * x)))
    (hv : Real.exp ((2 : ℝ) ^ (3 * v + 1) * x) < p ∧ p ≤ Real.exp (2 * ((2 : ℝ) ^ (3 * v + 1) * x))) :
    False := by
  have hsep : ∀ a b : ℕ, a < b →
      2 * ((2 : ℝ) ^ (3 * a + 1) * x) ≤ (2 : ℝ) ^ (3 * b + 1) * x := by
    intro a b hab
    have hpow : (2 : ℝ) ^ (3 * a + 2) ≤ (2 : ℝ) ^ (3 * b + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have heq : 2 * ((2 : ℝ) ^ (3 * a + 1) * x) = (2 : ℝ) ^ (3 * a + 2) * x := by
      rw [show 3 * a + 2 = (3 * a + 1) + 1 by omega, pow_succ]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hpow hx.le
  rcases lt_or_gt_of_ne huv with h | h
  · have hle : Real.exp (2 * ((2 : ℝ) ^ (3 * u + 1) * x)) ≤ Real.exp ((2 : ℝ) ^ (3 * v + 1) * x) :=
      Real.exp_le_exp.mpr (hsep u v h)
    linarith [hu.2, hv.1]
  · have hle : Real.exp (2 * ((2 : ℝ) ^ (3 * v + 1) * x)) ≤ Real.exp ((2 : ℝ) ^ (3 * u + 1) * x) :=
      Real.exp_le_exp.mpr (hsep v u h)
    linarith [hv.2, hu.1]

lemma markSet_lamOf_disjoint {N : ℕ} (hL : 1 < Real.log (N : ℝ)) {s : Finset ℕ} (hs : s ∈ Chains7 N)
    {i j : Fin 7} (hij : i ≠ j) :
    Disjoint (KcThm26.markSet N 7 (lamOf N s) i) (KcThm26.markSet N 7 (lamOf N s) j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have hpi' := (Finset.mem_filter.mp hpi).2
  have hpj' := (Finset.mem_filter.mp hpj).2
  have hcard : s.card = 7 := (mem_Chains7 hs).2
  have hi1 : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ 7 := ⟨by omega, by omega⟩
  have hj1 : 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ 7 := ⟨by omega, by omega⟩
  have hlam0 : 0 < lam0 N := Real.rpow_pos_of_pos (by linarith) _
  let ui : ℕ := s.orderEmbOfFin rfl ⟨i.val, by omega⟩
  let uj : ℕ := s.orderEmbOfFin rfl ⟨j.val, by omega⟩
  have hui : lamOf N s ((i : ℕ) + 1) = (2 : ℝ) ^ (3 * ui + 1) * lam0 N := by
    simp only [lamOf, hi1.1, hi1.2, and_self, ↓reduceIte, chainIdx,
      show (i : ℕ) + 1 ≤ s.card by omega, ↓reduceDIte, Nat.add_sub_cancel, ui]
  have huj : lamOf N s ((j : ℕ) + 1) = (2 : ℝ) ^ (3 * uj + 1) * lam0 N := by
    simp only [lamOf, hj1.1, hj1.2, and_self, ↓reduceIte, chainIdx,
      show (j : ℕ) + 1 ≤ s.card by omega, ↓reduceDIte, Nat.add_sub_cancel, uj]
  have hne : ui ≠ uj := by
    intro h
    have heq := (s.orderEmbOfFin rfl).injective h
    exact hij (Fin.ext (by simpa using congrArg Fin.val heq))
  rw [hui] at hpi'
  rw [huj] at hpj'
  exact dyadic_band_disjoint hlam0 hne hpi'.2.2 hpj'.2.2

lemma sqf_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) : Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs a ha) (hs b hb)).mpr hab)
  · intro p hp
    exact (hs p hp).prime.irreducible.squarefree

lemma primeFactors_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, p).primeFactors = s :=
  Nat.primeFactors_prod hs

lemma Dm_props {m N d : ℕ} (hd : d ∈ Dm m N) :
    Squarefree d ∧ 1 ≤ d ∧ d.primeFactors.card = m ∧ d.Coprime N ∧
      (∀ p ∈ d.primeFactors, p ∈ Pd N) ∧ (d : ℝ) ≤ Real.exp ((m : ℝ) * lam0 N) := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨htsub, htcard⟩ := Finset.mem_powersetCard.mp ht
  have hpr : ∀ p ∈ t, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (htsub hp)).2.1
  have hsq : Squarefree (∏ p ∈ t, p) := sqf_prod_primes hpr
  have hpf : (∏ p ∈ t, p).primeFactors = t := primeFactors_prod_primes hpr
  have hpos : 1 ≤ ∏ p ∈ t, p := Finset.one_le_prod fun p hp => (hpr p hp).one_le
  have hcop : (∏ p ∈ t, p).Coprime N := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    exact (hpr p hp).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp (htsub hp)).2.2.1
  have hbound : ((∏ p ∈ t, p : ℕ) : ℝ) ≤ Real.exp ((m : ℝ) * lam0 N) := by
    rw [Nat.cast_prod]
    calc ∏ p ∈ t, (p : ℝ)
        ≤ ∏ _p ∈ t, Real.exp (lam0 N) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
            (fun p hp => (Finset.mem_filter.mp (htsub hp)).2.2.2.2)
      _ = (Real.exp (lam0 N)) ^ t.card := by simp
      _ = Real.exp ((m : ℝ) * lam0 N) := by rw [htcard, ← Real.exp_nat_mul]
  exact ⟨hsq, hpos, by rw [hpf, htcard], hcop, fun p hp => htsub (hpf ▸ hp), hbound⟩

lemma AJ_exists_primes {N : ℕ} (hL : 1 < Real.log (N : ℝ)) {s : Finset ℕ} (hs : s ∈ Chains7 N)
    {a : ℕ} (ha : a ∈ AJ N s) :
    ∃ r : Fin 7 → ℕ, (∀ i, r i ∈ KcThm26.markSet N 7 (lamOf N s) i) ∧
      Function.Injective r ∧ a.primeFactors = Finset.univ.image r ∧ a = ∏ i, r i := by
  obtain ⟨_, hsq, hcard, hmarks⟩ := Finset.mem_filter.mp ha
  have hall : ∀ i : Fin 7, ∃ p ∈ a.primeFactors, p ∈ KcThm26.markSet N 7 (lamOf N s) i := by
    intro i
    have hpos : 0 < (a.primeFactors.filter (fun ℓ => ℓ ∈ KcThm26.markSet N 7 (lamOf N s) i)).card := by
      rw [hmarks i]; norm_num
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  choose r hmem hmark using hall
  have hinj : Function.Injective r := by
    intro i j hij
    by_contra hne
    have h1 := hmark i
    rw [hij] at h1
    exact Finset.disjoint_left.mp (markSet_lamOf_disjoint hL hs hne) h1 (hmark j)
  have hpf : a.primeFactors = Finset.univ.image r := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      exact hmem i
    · rw [Finset.card_image_of_injective _ hinj, hcard]; simp
  have hprod : a = ∏ i, r i := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq, hpf,
      Finset.prod_image (fun x _ y _ h => hinj h)]
  exact ⟨r, hmark, hinj, hpf, hprod⟩

lemma AJ_props {N : ℕ} (hL : 1 < Real.log (N : ℝ)) {s : Finset ℕ} (hs : s ∈ Chains7 N)
    {a : ℕ} (ha : a ∈ AJ N s) :
    Squarefree a ∧ 2 ≤ a ∧ a ≤ N ∧ a.primeFactors.card = 7 ∧ a.Coprime N ∧
      (∀ p ∈ a.primeFactors, Real.exp (lam0 N) < (p : ℝ) ∧ (p : ℝ) ≤ bandCut N) ∧
      (a : ℝ) ≤ Real.exp (14 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ)) := by
  obtain ⟨hIcc, hsq, hcard, _⟩ := Finset.mem_filter.mp ha
  obtain ⟨r, hmark, _, hpf, hprod⟩ := AJ_exists_primes hL hs ha
  have hlam0 : 0 < lam0 N := Real.rpow_pos_of_pos (by linarith) _
  have hrp : ∀ i : Fin 7, (r i).Prime ∧ ¬ (r i ∣ N) ∧
      Real.exp (lam0 N) < (r i : ℝ) ∧ (r i : ℝ) ≤ bandCut N := by
    intro i
    have hm := (Finset.mem_filter.mp (hmark i)).2
    have hlb := lamOf_bounds hL.le hs (t := (i : ℕ) + 1) (by omega) (by omega)
    refine ⟨hm.1, hm.2.1, ?_, ?_⟩
    · exact (Real.exp_lt_exp.mpr (by linarith)).trans hm.2.2.1
    · exact hm.2.2.2.trans (Real.exp_le_exp.mpr (by linarith))
  have h2 : 2 ≤ a := by
    have h0 := (hrp 0).1.two_le
    have hdvd : r 0 ∣ a := hprod ▸ Finset.dvd_prod_of_mem r (Finset.mem_univ 0)
    have hapos : 0 < a := (Finset.mem_Icc.mp hIcc).1
    exact h0.trans (Nat.le_of_dvd hapos hdvd)
  have hcop : a.Coprime N := by
    rw [hprod]
    exact Nat.Coprime.prod_left fun i _ => (hrp i).1.coprime_iff_not_dvd.mpr (hrp i).2.1
  have hpf_range : ∀ p ∈ a.primeFactors, Real.exp (lam0 N) < (p : ℝ) ∧ (p : ℝ) ≤ bandCut N := by
    intro p hp
    rw [hpf] at hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact (hrp i).2.2
  have hbound : (a : ℝ) ≤ Real.exp (14 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ)) := by
    rw [hprod, Nat.cast_prod]
    calc ∏ i : Fin 7, (r i : ℝ)
        ≤ ∏ _i : Fin 7, bandCut N :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hrp i).2.2.2)
      _ = (Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ))) ^ 7 := by simp [bandCut]
      _ = Real.exp (14 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  exact ⟨hsq, h2, (Finset.mem_Icc.mp hIcc).2, hcard, hcop, hpf_range, hbound⟩

lemma AJ_coprime_Dm {m N : ℕ} (hL : 1 < Real.log (N : ℝ)) {s : Finset ℕ} (hs : s ∈ Chains7 N)
    {a d : ℕ} (ha : a ∈ AJ N s) (hd : d ∈ Dm m N) : a.Coprime d := by
  have ha' := AJ_props hL hs ha
  have hd' := Dm_props hd
  apply Nat.coprime_of_dvd
  intro p hpr hpa hpd
  have h1 := ha'.2.2.2.2.2.1 p (Nat.mem_primeFactors.mpr ⟨hpr, hpa, by omega⟩)
  have h2 := (Finset.mem_filter.mp (hd'.2.2.2.2.1 p (Nat.mem_primeFactors.mpr ⟨hpr, hpd, by omega⟩))).2.2.2.2
  linarith

lemma EJ_props {m N : ℕ} (hL : 1 < Real.log (N : ℝ)) {s : Finset ℕ} (hs : s ∈ Chains7 N)
    {e : ℕ} (he : e ∈ EJ m N s) :
    Squarefree e ∧ 2 ≤ e ∧ e.primeFactors.card = m + 7 ∧ e.Coprime N ∧
      (∀ p ∈ e.primeFactors, (p : ℝ) ≤ bandCut N) ∧
      (e : ℝ) ≤ Real.exp ((14 + (m : ℝ)) * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ)) := by
  obtain ⟨⟨a, d⟩, had, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨ha, hd⟩ := Finset.mem_product.mp had
  have ha' := AJ_props hL hs ha
  have hd' := Dm_props hd
  have hcop : a.Coprime d := AJ_coprime_Dm hL hs ha hd
  have hsq : Squarefree (a * d) := (Nat.squarefree_mul hcop).mpr ⟨ha'.1, hd'.1⟩
  have h2 : 2 ≤ a * d := by nlinarith [ha'.2.1, hd'.2.1]
  have hdisj : Disjoint a.primeFactors d.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpa hpd
    have h1 := ha'.2.2.2.2.2.1 p hpa
    have h2 := (Finset.mem_filter.mp (hd'.2.2.2.2.1 p hpd)).2.2.2.2
    linarith
  have hpf : (a * d).primeFactors = a.primeFactors ∪ d.primeFactors :=
    Nat.primeFactors_mul (by omega) (by omega)
  have hcard : (a * d).primeFactors.card = m + 7 := by
    rw [hpf, Finset.card_union_of_disjoint hdisj, ha'.2.2.2.1, hd'.2.2.1]; omega
  have hcopN : (a * d).Coprime N := ha'.2.2.2.2.1.mul_left hd'.2.2.2.1
  have hlam0_le : lam0 N ≤ (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
  have hlam0_pos : 0 < lam0 N := Real.rpow_pos_of_pos (by linarith) _
  have hpf_le : ∀ p ∈ (a * d).primeFactors, (p : ℝ) ≤ bandCut N := by
    intro p hp
    rw [hpf] at hp
    rcases Finset.mem_union.mp hp with hpa | hpd
    · exact (ha'.2.2.2.2.2.1 p hpa).2
    · have hle := (Finset.mem_filter.mp (hd'.2.2.2.2.1 p hpd)).2.2.2.2
      exact hle.trans (Real.exp_le_exp.mpr (by linarith))
  have hbound : ((a * d : ℕ) : ℝ) ≤ Real.exp ((14 + (m : ℝ)) * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ)) := by
    rw [Nat.cast_mul]
    calc (a : ℝ) * (d : ℝ)
        ≤ Real.exp (14 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ)) * Real.exp ((m : ℝ) * lam0 N) :=
          mul_le_mul ha'.2.2.2.2.2.2 hd'.2.2.2.2.2 (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (14 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) + (m : ℝ) * lam0 N) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp ((14 + (m : ℝ)) * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
  exact ⟨hsq, h2, hcard, hcopN, hpf_le, hbound⟩

/-- All asymptotic size bounds for multipliers `e ∈ EJ m N s`. -/
theorem EJ_eventually_bounds (m : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      1 < Real.log (N : ℝ) ∧
      ∀ s ∈ Chains7 N, ∀ e ∈ EJ m N s,
        1 ≤ e ∧ (e : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) ∧ e.Coprime N ∧
        (∀ p ∈ e.primeFactors, p ≤ ⌊Real.exp ((Real.log (N : ℝ)) ^ (99 / 100 : ℝ))⌋₊) ∧
        (∀ q : ℕ, N ≤ 4 * (e * q) →
          ⌊Real.exp ((Real.log (N : ℝ)) ^ (99 / 100 : ℝ))⌋₊ < q ∧ bandCut N < (q : ℝ)) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hr1 := hlog.eventually (eventually_rpow_le_rpow (c := 100 * (14 + (m : ℝ))) (a := 1 / 1000) (b := 1)
    (by norm_num))
  have hr2 := hlog.eventually (eventually_rpow_le_rpow (c := 14 + (m : ℝ) + 2) (a := 1 / 1000) (b := 99 / 100)
    (by norm_num))
  have hr3 := hlog.eventually (eventually_rpow_le_rpow (c := 4) (a := 99 / 100) (b := 1)
    (by norm_num))
  have hN4 : ∀ᶠ N : ℕ in atTop, (4 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop 4
  filter_upwards [hlog.eventually_gt_atTop 2, hr1, hr2, hr3, hN4, eventually_ge_atTop (16 : ℕ)]
    with N hL h1 h2 h3 h4 hN
  change 2 < Real.log (N : ℝ) at hL
  change (4 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) at h4
  have hL1 : 1 < Real.log (N : ℝ) := by linarith
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLp : 0 < Real.log (N : ℝ) := by linarith
  have h1' : (14 + (m : ℝ)) * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) ≤ (1 / 100 : ℝ) * Real.log (N : ℝ) := by
    change 100 * (14 + (m : ℝ)) * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) at h1
    rw [Real.rpow_one] at h1
    linarith
  have h2' : (14 + (m : ℝ) + 2) * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) ≤ (Real.log (N : ℝ)) ^ (99 / 100 : ℝ) := h2
  have h3' : (Real.log (N : ℝ)) ^ (99 / 100 : ℝ) ≤ (1 / 4 : ℝ) * Real.log (N : ℝ) := by
    change 4 * (Real.log (N : ℝ)) ^ (99 / 100 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) at h3
    rw [Real.rpow_one] at h3
    linarith
  have hZ_le_N14 : Real.exp ((Real.log (N : ℝ)) ^ (99 / 100 : ℝ)) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos hNp]
    exact Real.exp_le_exp.mpr (by linarith)
  have hcut_le_Z : bandCut N ≤ Real.exp ((Real.log (N : ℝ)) ^ (99 / 100 : ℝ)) := by
    unfold bandCut
    apply Real.exp_le_exp.mpr
    have hpos : 0 ≤ (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hLp.le _
    nlinarith
  refine ⟨hL1, fun s hs e he => ?_⟩
  have he' := EJ_props hL1 hs he
  have heN100 : (e : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
    refine he'.2.2.2.2.2.trans ?_
    rw [Real.rpow_def_of_pos hNp]
    exact Real.exp_le_exp.mpr (by linarith)
  have heN14 : (e : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    heN100.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num))
  refine ⟨by omega, heN100, he'.2.2.2.1, ?_, ?_⟩
  · intro p hp
    exact Nat.le_floor ((he'.2.2.2.2.1 p hp).trans hcut_le_Z)
  · intro q hq
    have hgt : Real.exp ((Real.log (N : ℝ)) ^ (99 / 100 : ℝ)) < (q : ℝ) := by
      by_contra! hle
      have hqN14 : (q : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := hle.trans hZ_le_N14
      have heq : (e : ℝ) * (q : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        calc (e : ℝ) * (q : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul heN14 hqN14 (Nat.cast_nonneg _) (by positivity)
          _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hNp]; norm_num
      have hprod : 4 * ((e : ℝ) * (q : ℝ)) < (N : ℝ) := by
        have hsq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
          rw [← Real.rpow_add hNp]; norm_num
        calc 4 * ((e : ℝ) * (q : ℝ)) ≤ 4 * (N : ℝ) ^ (1 / 2 : ℝ) := by linarith
          _ < (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
              mul_lt_mul_of_pos_right h4 (Real.rpow_pos_of_pos hNp _)
          _ = (N : ℝ) := hsq
      have hqR : (N : ℝ) ≤ 4 * ((e : ℝ) * (q : ℝ)) := by exact_mod_cast hq
      linarith
    exact ⟨(Nat.floor_lt (Real.exp_pos _).le).mpr hgt, hcut_le_Z.trans_lt hgt⟩

/-! ### 3. Global uniqueness and `cm` bounds -/

lemma global_unique {m N : ℕ} (hL : 1 < Real.log (N : ℝ))
    {s s' : Finset ℕ} (hs : s ∈ Chains7 N) (hs' : s' ∈ Chains7 N)
    {a a' d d' q q' : ℕ} (ha : a ∈ AJ N s) (ha' : a' ∈ AJ N s')
    (hd : d ∈ Dm m N) (hd' : d' ∈ Dm m N)
    (hq : q.Prime) (hq' : q'.Prime) (hql : bandCut N < (q : ℝ)) (hql' : bandCut N < (q' : ℝ))
    (heq : a * d * q = a' * d' * q') :
    s = s' ∧ a = a' ∧ d = d' ∧ q = q' := by
  have haP := AJ_props hL hs ha
  have haP' := AJ_props hL hs' ha'
  have hdP := Dm_props hd
  have hdP' := Dm_props hd'
  have hlam0_pos : 0 < lam0 N := Real.rpow_pos_of_pos (by linarith) _
  have hlam0_le : lam0 N ≤ (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
  have hcut_gt : Real.exp (lam0 N) < bandCut N := by
    unfold bandCut
    exact Real.exp_lt_exp.mpr (by linarith)
  have hpf_eq : (a * d * q).primeFactors = (a' * d' * q').primeFactors := congrArg Nat.primeFactors heq
  have hpf_split : ∀ (x y z : ℕ), 1 ≤ x → 1 ≤ y → z.Prime →
      (x * y * z).primeFactors = x.primeFactors ∪ y.primeFactors ∪ {z} := by
    intro x y z hx hy hz
    rw [Nat.primeFactors_mul (Nat.mul_ne_zero (by omega) (by omega)) hz.ne_zero,
      Nat.primeFactors_mul (by omega) (by omega), hz.primeFactors]
  rw [hpf_split a d q (by omega) hdP.2.1 hq, hpf_split a' d' q' (by omega) hdP'.2.1 hq'] at hpf_eq
  -- First show q = q' by filtering to > bandCut N
  have hq_eq : q = q' := by
    have hmem : q ∈ (a'.primeFactors ∪ d'.primeFactors ∪ {q'}) := by
      rw [← hpf_eq]; simp
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rcases Finset.mem_union.mp h1 with hpa | hpd
      · linarith [(haP'.2.2.2.2.2.1 q hpa).2]
      · have hle := (Finset.mem_filter.mp (hdP'.2.2.2.2.1 q hpd)).2.2.2.2
        linarith
    · exact Finset.mem_singleton.mp h2
  -- Next show d.primeFactors = d'.primeFactors by filtering to ≤ exp(lam0 N)
  have hd_pf : d.primeFactors = d'.primeFactors := by
    ext p
    constructor
    · intro hpd
      have hle := (Finset.mem_filter.mp (hdP.2.2.2.2.1 p hpd)).2.2.2.2
      have hmem : p ∈ (a'.primeFactors ∪ d'.primeFactors ∪ {q'}) := by
        rw [← hpf_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hpd)
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_union.mp h1 with hpa | hpd'
        · linarith [(haP'.2.2.2.2.2.1 p hpa).1]
        · exact hpd'
      · rw [Finset.mem_singleton.mp h2] at hle; linarith
    · intro hpd'
      have hle := (Finset.mem_filter.mp (hdP'.2.2.2.2.1 p hpd')).2.2.2.2
      have hmem : p ∈ (a.primeFactors ∪ d.primeFactors ∪ {q}) := by
        rw [hpf_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hpd')
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_union.mp h1 with hpa | hpd
        · linarith [(haP.2.2.2.2.2.1 p hpa).1]
        · exact hpd
      · rw [Finset.mem_singleton.mp h2] at hle; linarith
  have hd_eq : d = d' := by
    rw [← Nat.prod_primeFactors_of_squarefree hdP.1, hd_pf, Nat.prod_primeFactors_of_squarefree hdP'.1]
  have ha_eq : a = a' := by
    subst hq_eq hd_eq
    have hpos : 0 < d * q := Nat.mul_pos hdP.2.1 hq.pos
    exact Nat.eq_of_mul_eq_mul_right hpos (by simpa [Nat.mul_assoc] using heq)
  -- Finally show s = s' by disjoint dyadic bands
  have hs_eq : s = s' := by
    subst ha_eq
    obtain ⟨r, hmark, _, hpf_a, _⟩ := AJ_exists_primes hL hs ha
    obtain ⟨r', hmark', _, hpf_a', _⟩ := AJ_exists_primes hL hs' ha'
    have hsub : ∀ (s₁ s₂ : Finset ℕ) (hs₁ : s₁ ∈ Chains7 N) (hs₂ : s₂ ∈ Chains7 N)
        (r₁ r₂ : Fin 7 → ℕ),
        (∀ i, r₁ i ∈ KcThm26.markSet N 7 (lamOf N s₁) i) →
        (∀ i, r₂ i ∈ KcThm26.markSet N 7 (lamOf N s₂) i) →
        Finset.univ.image r₁ = Finset.univ.image r₂ → s₁ ⊆ s₂ := by
      intro s₁ s₂ hs₁ hs₂ r₁ r₂ hm₁ hm₂ himg u hu
      have hc₁ : s₁.card = 7 := (mem_Chains7 hs₁).2
      have hc₂ : s₂.card = 7 := (mem_Chains7 hs₂).2
      let k : Fin s₁.card := (s₁.orderIsoOfFin rfl).symm ⟨u, hu⟩
      have hk : s₁.orderEmbOfFin rfl k = u := by
        change ((s₁.orderIsoOfFin rfl) ((s₁.orderIsoOfFin rfl).symm ⟨u, hu⟩) : ℕ) = u
        simp
      let i : Fin 7 := ⟨k.val, by omega⟩
      have hri : r₁ i ∈ Finset.univ.image r₂ := by rw [← himg]; exact Finset.mem_image_of_mem r₁ (Finset.mem_univ i)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hri
      have h1 := (Finset.mem_filter.mp (hm₁ i)).2.2.2
      have h2 := (Finset.mem_filter.mp (hm₂ j)).2.2.2
      have hl1 : lamOf N s₁ ((i : ℕ) + 1) = (2 : ℝ) ^ (3 * u + 1) * lam0 N := by
        have hku : s₁.orderEmbOfFin rfl ⟨i.val, by omega⟩ = u := by
          convert hk
        simp only [lamOf, show 1 ≤ (i : ℕ) + 1 by omega, show (i : ℕ) + 1 ≤ 7 by omega, and_self,
          ↓reduceIte, chainIdx, show (i : ℕ) + 1 ≤ s₁.card by omega, ↓reduceDIte, Nat.add_sub_cancel, hku]
      let v : ℕ := s₂.orderEmbOfFin rfl ⟨j.val, by omega⟩
      have hv : v ∈ s₂ := Finset.orderEmbOfFin_mem s₂ rfl _
      have hl2 : lamOf N s₂ ((j : ℕ) + 1) = (2 : ℝ) ^ (3 * v + 1) * lam0 N := by
        simp only [lamOf, show 1 ≤ (j : ℕ) + 1 by omega, show (j : ℕ) + 1 ≤ 7 by omega, and_self,
          ↓reduceIte, chainIdx, show (j : ℕ) + 1 ≤ s₂.card by omega, ↓reduceDIte, Nat.add_sub_cancel, v]
      rw [hl1] at h1
      rw [hl2, hj] at h2
      by_cases huv : u = v
      · exact huv ▸ hv
      · exact (dyadic_band_disjoint hlam0_pos huv h1 h2).elim
    have himg : Finset.univ.image r = Finset.univ.image r' := hpf_a.symm.trans hpf_a'
    exact Finset.Subset.antisymm (hsub s s' hs hs' r r' hmark hmark' himg)
      (hsub s' s hs' hs r' r hmark' hmark himg.symm)
  exact ⟨hs_eq, ha_eq, hd_eq, hq_eq⟩

lemma mul_inj_AJ_Dm {m N : ℕ} (hL : 1 < Real.log (N : ℝ)) {s : Finset ℕ} (hs : s ∈ Chains7 N)
    {a₁ a₂ d₁ d₂ : ℕ} (ha₁ : a₁ ∈ AJ N s) (ha₂ : a₂ ∈ AJ N s)
    (hd₁ : d₁ ∈ Dm m N) (hd₂ : d₂ ∈ Dm m N) (heq : a₁ * d₁ = a₂ * d₂) :
    a₁ = a₂ ∧ d₁ = d₂ := by
  have haP₁ := AJ_props hL hs ha₁
  have haP₂ := AJ_props hL hs ha₂
  have hdP₁ := Dm_props hd₁
  have hdP₂ := Dm_props hd₂
  have hpf_eq : (a₁ * d₁).primeFactors = (a₂ * d₂).primeFactors := congrArg Nat.primeFactors heq
  rw [Nat.primeFactors_mul (by omega) (by omega), Nat.primeFactors_mul (by omega) (by omega)] at hpf_eq
  have hd_pf : d₁.primeFactors = d₂.primeFactors := by
    ext p
    constructor
    · intro hp
      have hle := (Finset.mem_filter.mp (hdP₁.2.2.2.2.1 p hp)).2.2.2.2
      have hmem : p ∈ a₂.primeFactors ∪ d₂.primeFactors := hpf_eq ▸ Finset.mem_union_right _ hp
      rcases Finset.mem_union.mp hmem with hpa | hpd
      · linarith [(haP₂.2.2.2.2.2.1 p hpa).1]
      · exact hpd
    · intro hp
      have hle := (Finset.mem_filter.mp (hdP₂.2.2.2.2.1 p hp)).2.2.2.2
      have hmem : p ∈ a₁.primeFactors ∪ d₁.primeFactors := hpf_eq.symm ▸ Finset.mem_union_right _ hp
      rcases Finset.mem_union.mp hmem with hpa | hpd
      · linarith [(haP₁.2.2.2.2.2.1 p hpa).1]
      · exact hpd
  have hd_eq : d₁ = d₂ := by
    rw [← Nat.prod_primeFactors_of_squarefree hdP₁.1, hd_pf, Nat.prod_primeFactors_of_squarefree hdP₂.1]
  subst hd_eq
  exact ⟨Nat.eq_of_mul_eq_mul_right hdP₁.2.1 heq, rfl⟩

lemma cm_unique_d {m N u : ℕ} (hL : 1 < Real.log (N : ℝ))
    {d₁ d₂ : ℕ} (hd₁ : d₁ ∈ Dm m N) (hd₂ : d₂ ∈ Dm m N)
    (h₁ : d₁ ∣ u ∧ (u / d₁).Prime ∧ bandCut N < ((u / d₁ : ℕ) : ℝ))
    (h₂ : d₂ ∣ u ∧ (u / d₂).Prime ∧ bandCut N < ((u / d₂ : ℕ) : ℝ)) : d₁ = d₂ := by
  have hdP₁ := Dm_props hd₁
  have hdP₂ := Dm_props hd₂
  have hlam0_pos : 0 < lam0 N := Real.rpow_pos_of_pos (by linarith) _
  have hlam0_le : lam0 N ≤ (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
  have hcut_gt : Real.exp (lam0 N) < bandCut N := by
    unfold bandCut; exact Real.exp_lt_exp.mpr (by linarith)
  have heq : d₁ * (u / d₁) = d₂ * (u / d₂) := by
    rw [Nat.mul_div_cancel' h₁.1, Nat.mul_div_cancel' h₂.1]
  have hpf := congrArg Nat.primeFactors heq
  rw [Nat.primeFactors_mul (by omega) h₁.2.1.ne_zero,
    Nat.primeFactors_mul (by omega) h₂.2.1.ne_zero,
    h₁.2.1.primeFactors, h₂.2.1.primeFactors] at hpf
  have hd_pf : d₁.primeFactors = d₂.primeFactors := by
    ext p
    constructor
    · intro hp
      have hle := (Finset.mem_filter.mp (hdP₁.2.2.2.2.1 p hp)).2.2.2.2
      have hmem : p ∈ d₂.primeFactors ∪ {u / d₂} := hpf ▸ Finset.mem_union_left _ hp
      rcases Finset.mem_union.mp hmem with hpd | hpq
      · exact hpd
      · rw [Finset.mem_singleton.mp hpq] at hle; linarith [h₂.2.2]
    · intro hp
      have hle := (Finset.mem_filter.mp (hdP₂.2.2.2.2.1 p hp)).2.2.2.2
      have hmem : p ∈ d₁.primeFactors ∪ {u / d₁} := hpf.symm ▸ Finset.mem_union_left _ hp
      rcases Finset.mem_union.mp hmem with hpd | hpq
      · exact hpd
      · rw [Finset.mem_singleton.mp hpq] at hle; linarith [h₁.2.2]
  rw [← Nat.prod_primeFactors_of_squarefree hdP₁.1, hd_pf, Nat.prod_primeFactors_of_squarefree hdP₂.1]

lemma cm_norm_sq_eq {m N u : ℕ} (hL : 1 < Real.log (N : ℝ)) :
    ‖cm m N u‖ ^ 2 = ∑ d ∈ Dm m N,
      if d ∣ u ∧ (u / d).Prime ∧ bandCut N < ((u / d : ℕ) : ℝ)
      then (Real.log ((u / d : ℕ) : ℝ)) ^ 2 else 0 := by
  by_cases hex : ∃ d ∈ Dm m N, d ∣ u ∧ (u / d).Prime ∧ bandCut N < ((u / d : ℕ) : ℝ)
  · obtain ⟨d₀, hd₀, hcond⟩ := hex
    have hcm : cm m N u = (Real.log ((u / d₀ : ℕ) : ℝ) : ℂ) := by
      unfold cm
      rw [Finset.sum_eq_single d₀]
      · rw [ite_eq_left hcond]
      · intro d hd hne
        have : ¬ (d ∣ u ∧ (u / d).Prime ∧ bandCut N < ((u / d : ℕ) : ℝ)) := fun hc =>
          hne (cm_unique_d hL hd hd₀ hc hcond)
        rw [ite_eq_right this]
      · intro h; exact (h hd₀).elim
    rw [hcm, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    symm
    rw [Finset.sum_eq_single d₀]
    · rw [ite_eq_left hcond]
    · intro d hd hne
      have : ¬ (d ∣ u ∧ (u / d).Prime ∧ bandCut N < ((u / d : ℕ) : ℝ)) := fun hc =>
        hne (cm_unique_d hL hd hd₀ hc hcond)
      rw [ite_eq_right this]
    · intro h; exact (h hd₀).elim
  · push_neg at hex
    have hcm : cm m N u = 0 := by
      unfold cm
      refine Finset.sum_eq_zero fun d hd => ?_
      have : ¬ (d ∣ u ∧ (u / d).Prime ∧ bandCut N < ((u / d : ℕ) : ℝ)) := by
        rintro ⟨h1, h2, h3⟩; exact (hex d hd h1 h2).not_gt h3
      simp [this]
    rw [hcm, norm_zero, zero_pow two_ne_zero]
    symm
    refine Finset.sum_eq_zero fun d hd => ?_
    have : ¬ (d ∣ u ∧ (u / d).Prime ∧ bandCut N < ((u / d : ℕ) : ℝ)) := by
      rintro ⟨h1, h2, h3⟩; exact (hex d hd h1 h2).not_gt h3
    simp [this]

lemma cm_norm_le {m N u : ℕ} (hL : 1 < Real.log (N : ℝ)) (hu : u ≤ N) :
    ‖cm m N u‖ ≤ Real.log (N : ℝ) := by
  have hsq := cm_norm_sq_eq (m := m) (u := u) hL
  by_cases hex : ∃ d ∈ Dm m N, d ∣ u ∧ (u / d).Prime ∧ bandCut N < ((u / d : ℕ) : ℝ)
  · obtain ⟨d₀, hd₀, hcond⟩ := hex
    have hcm : cm m N u = (Real.log ((u / d₀ : ℕ) : ℝ) : ℂ) := by
      unfold cm
      rw [Finset.sum_eq_single d₀]
      · rw [ite_eq_left hcond]
      · intro d hd hne
        have : ¬ (d ∣ u ∧ (u / d).Prime ∧ bandCut N < ((u / d : ℕ) : ℝ)) := fun hc =>
          hne (cm_unique_d hL hd hd₀ hc hcond)
        rw [ite_eq_right this]
      · intro h; exact (h hd₀).elim
    rw [hcm, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_log (by exact_mod_cast hcond.2.1.pos)
      (by exact_mod_cast (Nat.div_le_self u d₀).trans hu)
  · push_neg at hex
    have hcm : cm m N u = 0 := by
      unfold cm
      refine Finset.sum_eq_zero fun d hd => ?_
      have : ¬ (d ∣ u ∧ (u / d).Prime ∧ bandCut N < ((u / d : ℕ) : ℝ)) := by
        rintro ⟨h1, h2, h3⟩; exact (hex d hd h1 h2).not_gt h3
      simp [this]
    rw [hcm, norm_zero]
    linarith

lemma divisorMarks_cm_norm_le {m N w : ℕ} (hL : 1 < Real.log (N : ℝ))
    {s : Finset ℕ} (hs : s ∈ Chains7 N) (hw : w ≤ N) :
    ‖∑ a ∈ divisorMarks N 7 (lamOf N s) w, cm m N (w / a)‖ ≤ Real.log (N : ℝ) := by
  have hsub : ∀ a ∈ divisorMarks N 7 (lamOf N s) w, a ∈ AJ N s ∧ a ∣ w := by
    intro a ha
    obtain ⟨hIcc, hInA, hdvd⟩ := Finset.mem_filter.mp ha
    exact ⟨Finset.mem_filter.mpr ⟨hIcc, hInA⟩, hdvd⟩
  by_cases hex : ∃ a ∈ divisorMarks N 7 (lamOf N s) w, cm m N (w / a) ≠ 0
  · obtain ⟨a₀, ha₀, hne₀⟩ := hex
    obtain ⟨d₀, hd₀, hcond₀⟩ : ∃ d ∈ Dm m N, d ∣ (w / a₀) ∧ ((w / a₀) / d).Prime ∧
        bandCut N < (((w / a₀) / d : ℕ) : ℝ) := by
      by_contra hnone
      push_neg at hnone
      apply hne₀
      unfold cm
      refine Finset.sum_eq_zero fun d hd => ?_
      have : ¬ (d ∣ (w / a₀) ∧ ((w / a₀) / d).Prime ∧ bandCut N < (((w / a₀) / d : ℕ) : ℝ)) := by
        rintro ⟨h1, h2, h3⟩; exact (hnone d hd h1 h2).not_gt h3
      simp [this]
    have hsum : ∑ a ∈ divisorMarks N 7 (lamOf N s) w, cm m N (w / a) = cm m N (w / a₀) := by
      rw [Finset.sum_eq_single a₀]
      · intro a ha hne
        by_contra hne_a
        obtain ⟨d, hd, hcond⟩ : ∃ d ∈ Dm m N, d ∣ (w / a) ∧ ((w / a) / d).Prime ∧
            bandCut N < (((w / a) / d : ℕ) : ℝ) := by
          by_contra hnone
          push_neg at hnone
          apply hne_a
          unfold cm
          refine Finset.sum_eq_zero fun d' hd' => ?_
          have : ¬ (d' ∣ (w / a) ∧ ((w / a) / d').Prime ∧ bandCut N < (((w / a) / d' : ℕ) : ℝ)) := by
            rintro ⟨h1, h2, h3⟩; exact (hnone d' hd' h1 h2).not_gt h3
          simp [this]
        have heq₁ : a * d * ((w / a) / d) = w := by
          rw [Nat.mul_assoc, Nat.mul_div_cancel' hcond.1, Nat.mul_div_cancel' (hsub a ha).2]
        have heq₀ : a₀ * d₀ * ((w / a₀) / d₀) = w := by
          rw [Nat.mul_assoc, Nat.mul_div_cancel' hcond₀.1, Nat.mul_div_cancel' (hsub a₀ ha₀).2]
        have hu := global_unique hL hs hs (hsub a ha).1 (hsub a₀ ha₀).1 hd hd₀
          hcond.2.1 hcond₀.2.1 hcond.2.2 hcond₀.2.2 (heq₁.trans heq₀.symm)
        exact hne hu.2.1
      · intro h; exact (h ha₀).elim
    rw [hsum]
    exact cm_norm_le hL ((Nat.div_le_self w a₀).trans hw)
  · push_neg at hex
    rw [Finset.sum_eq_zero hex, norm_zero]
    linarith

theorem cm_l2_moment {m N Y : ℕ} (hL : 1 < Real.log (N : ℝ)) (hY : 1 ≤ Y) :
    ∑ u ∈ Finset.Icc 1 (N / Y), ‖cm m N u‖ ^ 2 ≤
      (Real.log 4 + 4) * Real.log (N : ℝ) * ((N : ℝ) / (Y : ℝ)) *
        (∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ)) := by
  have hlog : 0 ≤ Real.log (N : ℝ) := by linarith
  have hstep1 : ∑ u ∈ Finset.Icc 1 (N / Y), ‖cm m N u‖ ^ 2 ≤
      Real.log (N : ℝ) * ∑ d ∈ Dm m N,
        ∑ u ∈ (Finset.Icc 1 (N / Y)).filter (fun u => d ∣ u ∧ (u / d).Prime),
          Real.log ((u / d : ℕ) : ℝ) := by
    simp_rw [cm_norm_sq_eq (m := m) hL]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have huN : u ≤ N := (Finset.mem_Icc.mp hu).2.trans (Nat.div_le_self N Y)
    by_cases h1 : d ∣ u ∧ (u / d).Prime
    · rw [ite_eq_left h1]
      by_cases h2 : bandCut N < ((u / d : ℕ) : ℝ)
      · rw [ite_eq_left ⟨h1.1, h1.2, h2⟩, sq]
        have hle : Real.log ((u / d : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by exact_mod_cast h1.2.pos)
            (by exact_mod_cast (Nat.div_le_self u d).trans huN)
        exact mul_le_mul_of_nonneg_right hle (Real.log_natCast_nonneg _)
      · have hnot : ¬ (d ∣ u ∧ (u / d).Prime ∧ bandCut N < ((u / d : ℕ) : ℝ)) := fun hc => h2 hc.2.2
        rw [ite_eq_right hnot]
        exact mul_nonneg hlog (Real.log_natCast_nonneg _)
    · have hnot : ¬ (d ∣ u ∧ (u / d).Prime ∧ bandCut N < ((u / d : ℕ) : ℝ)) := fun hc => h1 ⟨hc.1, hc.2.1⟩
      rw [ite_eq_right h1, ite_eq_right hnot, mul_zero]
  have hinner : ∀ d ∈ Dm m N,
      ∑ u ∈ (Finset.Icc 1 (N / Y)).filter (fun u => d ∣ u ∧ (u / d).Prime),
        Real.log ((u / d : ℕ) : ℝ) ≤
      (Real.log 4 + 4) * ((N : ℝ) / (Y : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by
    intro d hd
    have hdpos : 0 < d := (Dm_props hd).2.1
    have hbij : ∑ u ∈ (Finset.Icc 1 (N / Y)).filter (fun u => d ∣ u ∧ (u / d).Prime),
        Real.log ((u / d : ℕ) : ℝ) ≤
        ∑ q ∈ Finset.Icc 1 ((N / Y) / d), vonMangoldt q := by
      have himg : (Finset.Icc 1 (N / Y)).filter (fun u => d ∣ u ∧ (u / d).Prime) =
          ((Finset.Icc 1 ((N / Y) / d)).filter Nat.Prime).image (fun q => d * q) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hu1, huNY⟩, hdu, hq⟩
          refine ⟨u / d, ⟨⟨hq.one_le, Nat.div_le_div_right huNY⟩, hq⟩, Nat.mul_div_cancel' hdu⟩
        · rintro ⟨q, ⟨⟨hq1, hqle⟩, hq⟩, rfl⟩
          rw [Nat.mul_div_cancel_left q hdpos]
          refine ⟨⟨Nat.mul_pos hdpos hq1, ?_⟩, dvd_mul_right d q, hq⟩
          calc d * q ≤ d * ((N / Y) / d) := Nat.mul_le_mul_left d hqle
            _ ≤ N / Y := Nat.mul_div_le (N / Y) d
      rw [himg, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hdpos h)]
      calc ∑ q ∈ (Finset.Icc 1 ((N / Y) / d)).filter Nat.Prime, Real.log (((d * q) / d : ℕ) : ℝ)
          = ∑ q ∈ (Finset.Icc 1 ((N / Y) / d)).filter Nat.Prime, vonMangoldt q := by
            refine Finset.sum_congr rfl fun q hq => ?_
            rw [Nat.mul_div_cancel_left q hdpos, vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2]
        _ ≤ ∑ q ∈ Finset.Icc 1 ((N / Y) / d), vonMangoldt q :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => vonMangoldt_nonneg)
    have hpsi : ∑ q ∈ Finset.Icc 1 ((N / Y) / d), vonMangoldt q ≤
        (Real.log 4 + 4) * (((N / Y) / d : ℕ) : ℝ) := by
      simpa [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc] using
        Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg ((N / Y) / d) : 0 ≤ (((N / Y) / d : ℕ) : ℝ))
    have hdiv : (((N / Y) / d : ℕ) : ℝ) ≤ ((N : ℝ) / (Y : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by
      rw [Nat.div_div_eq_div_mul]
      calc ((N / (Y * d) : ℕ) : ℝ) ≤ (N : ℝ) / ((Y * d : ℕ) : ℝ) := Nat.cast_div_le
        _ = ((N : ℝ) / (Y : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by push_cast; ring
    exact hbij.trans (hpsi.trans ((mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ Real.log 4 + 4)).trans_eq
      (mul_assoc _ _ _).symm))
  calc ∑ u ∈ Finset.Icc 1 (N / Y), ‖cm m N u‖ ^ 2
      ≤ Real.log (N : ℝ) * ∑ d ∈ Dm m N, (Real.log 4 + 4) * ((N : ℝ) / (Y : ℝ)) * ((1 : ℝ) / (d : ℝ)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) hlog)
    _ = (Real.log 4 + 4) * Real.log (N : ℝ) * ((N : ℝ) / (Y : ℝ)) * (∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ)) := by
        rw [← Finset.mul_sum]; ring

/-! ### 4. Identities linking `primeCenterF`, `divisorMarks`, `cm`, and `piJb` -/

theorem primeCenterF_eq_divisorMarks_cm {m N : ℕ} (hL : 1 < Real.log (N : ℝ))
    (hcut : ∀ s ∈ Chains7 N, ∀ e ∈ EJ m N s, ∀ q : ℕ, N ≤ 4 * (e * q) → bandCut N < (q : ℝ))
    {s : Finset ℕ} (hs : s ∈ Chains7 N) (v : ℕ) :
    (primeCenterF N (EJ m N s) v : ℂ) =
      if N ≤ 4 * v ∧ 4 * v ≤ 3 * N then
        ∑ a ∈ divisorMarks N 7 (lamOf N s) (N - v), cm m N ((N - v) / a)
      else 0 := by
  by_cases hwin : N ≤ 4 * v ∧ 4 * v ≤ 3 * N
  · rw [primeCenterF, ite_eq_left hwin, ite_eq_left hwin]
    unfold EJ
    have hinj : Set.InjOn (fun t : ℕ × ℕ => t.1 * t.2) (AJ N s ×ˢ Dm m N : Finset (ℕ × ℕ)) := by
      rintro ⟨a₁, d₁⟩ h₁ ⟨a₂, d₂⟩ h₂ heq
      obtain ⟨ha₁, hd₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
      obtain ⟨ha₂, hd₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
      obtain ⟨ha, hd⟩ := mul_inj_AJ_Dm hL hs ha₁ ha₂ hd₁ hd₂ heq
      exact Prod.ext ha hd
    rw [Finset.sum_image hinj, Finset.sum_product, Complex.ofReal_sum]
    have hdm : divisorMarks N 7 (lamOf N s) (N - v) = (AJ N s).filter (fun a => a ∣ N - v) := by
      ext a; simp only [divisorMarks, AJ, Finset.mem_filter]; tauto
    rw [hdm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hapos : 0 < a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    by_cases hadvd : a ∣ N - v
    · rw [ite_eq_left hadvd, Complex.ofReal_sum]
      unfold cm
      refine Finset.sum_congr rfl fun d hd => ?_
      have he_mem : a * d ∈ EJ m N s :=
        Finset.mem_image.mpr ⟨(a, d), Finset.mem_product.mpr ⟨ha, hd⟩, rfl⟩
      have hdvd_iff : a * d ∣ N - v ↔ d ∣ (N - v) / a := by
        rw [Nat.dvd_div_iff_mul_dvd hadvd]
      rw [Nat.div_div_eq_div_mul]
      by_cases h1 : a * d ∣ N - v ∧ ((N - v) / (a * d)).Prime
      · have hqbig : bandCut N < (((N - v) / (a * d) : ℕ) : ℝ) := by
          apply hcut s hs (a * d) he_mem ((N - v) / (a * d))
          rw [Nat.mul_div_cancel' h1.1]; omega
        rw [ite_eq_left h1, ite_eq_left ⟨hdvd_iff.mp h1.1, h1.2, hqbig⟩]
      · have hnot : ¬ (d ∣ (N - v) / a ∧ ((N - v) / (a * d)).Prime ∧
            bandCut N < (((N - v) / (a * d) : ℕ) : ℝ)) := by
          rintro ⟨hd1, hp, _⟩; exact h1 ⟨hdvd_iff.mpr hd1, hp⟩
        rw [ite_eq_right h1, ite_eq_right hnot, Complex.ofReal_zero]
    · rw [ite_eq_right hadvd, Complex.ofReal_sum]
      refine Finset.sum_eq_zero fun d _ => ?_
      have hnot : ¬ (a * d ∣ N - v ∧ ((N - v) / (a * d)).Prime) := fun h =>
        hadvd ((dvd_mul_right a d).trans h.1)
      rw [ite_eq_right hnot, Complex.ofReal_zero]
  · simp [primeCenterF, hwin]

theorem sum_chains_primeCenterF_bound {m N : ℕ} (hL : 1 < Real.log (N : ℝ))
    (hcut : ∀ s ∈ Chains7 N, ∀ e ∈ EJ m N s, ∀ q : ℕ, N ≤ 4 * (e * q) → bandCut N < (q : ℝ))
    (v : ℕ) (hv : v ∈ Finset.Icc 1 N) :
    (∑ s ∈ Chains7 N, primeCenterF N (EJ m N s) v) ≤ Real.log (N : ℝ) ∧
    (0 < ∑ s ∈ Chains7 N, primeCenterF N (EJ m N s) v →
      v < N ∧ Squarefree (N - v) ∧ (N - v).primeFactors.card = m + 8) := by
  have hlog : 0 ≤ Real.log (N : ℝ) := by linarith
  have hvN : v ≤ N := (Finset.mem_Icc.mp hv).2
  by_cases hwin : N ≤ 4 * v ∧ 4 * v ≤ 3 * N
  · have hterm_nn : ∀ s ∈ Chains7 N, 0 ≤ primeCenterF N (EJ m N s) v := by
      intro s _
      rw [primeCenterF, ite_eq_left hwin]
      refine Finset.sum_nonneg fun e _ => ?_
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    have hex_witness : ∀ s ∈ Chains7 N, primeCenterF N (EJ m N s) v ≠ 0 →
        ∃ a ∈ AJ N s, ∃ d ∈ Dm m N, a * d ∣ N - v ∧ ((N - v) / (a * d)).Prime ∧
          bandCut N < (((N - v) / (a * d) : ℕ) : ℝ) ∧
          primeCenterF N (EJ m N s) v = Real.log (((N - v) / (a * d) : ℕ) : ℝ) := by
      intro s hs hne
      rw [primeCenterF, ite_eq_left hwin] at hne ⊢
      obtain ⟨e₀, he₀, hte₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hcond₀ : e₀ ∣ N - v ∧ ((N - v) / e₀).Prime := by
        by_contra hc; exact hte₀ (ite_eq_right hc)
      obtain ⟨⟨a₀, d₀⟩, had₀, rfl⟩ := Finset.mem_image.mp he₀
      obtain ⟨ha₀, hd₀⟩ := Finset.mem_product.mp had₀
      have hq₀ : bandCut N < (((N - v) / (a₀ * d₀) : ℕ) : ℝ) := by
        apply hcut s hs (a₀ * d₀) he₀ ((N - v) / (a₀ * d₀))
        rw [Nat.mul_div_cancel' hcond₀.1]; omega
      refine ⟨a₀, ha₀, d₀, hd₀, hcond₀.1, hcond₀.2, hq₀, ?_⟩
      rw [Finset.sum_eq_single (a₀ * d₀)]
      · simp [hcond₀]
      · intro e he hne_e
        by_cases hc : e ∣ N - v ∧ ((N - v) / e).Prime
        · exfalso
          obtain ⟨⟨a, d⟩, had, rfl⟩ := Finset.mem_image.mp he
          obtain ⟨ha, hd⟩ := Finset.mem_product.mp had
          have hq : bandCut N < (((N - v) / (a * d) : ℕ) : ℝ) := by
            apply hcut s hs (a * d) he ((N - v) / (a * d))
            rw [Nat.mul_div_cancel' hc.1]; omega
          have heq : a * d * ((N - v) / (a * d)) = a₀ * d₀ * ((N - v) / (a₀ * d₀)) := by
            rw [Nat.mul_div_cancel' hc.1, Nat.mul_div_cancel' hcond₀.1]
          have hu := global_unique hL hs hs ha ha₀ hd hd₀ hc.2 hcond₀.2 hq hq₀ heq
          exact hne_e (by rw [hu.2.1, hu.2.2.1])
        · simp [hc]
      · intro h; exact (h he₀).elim
    by_cases hpos : 0 < ∑ s ∈ Chains7 N, primeCenterF N (EJ m N s) v
    · obtain ⟨s₀, hs₀, hne₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      obtain ⟨a₀, ha₀, d₀, hd₀, hdvd₀, hqp₀, hqbig₀, hval₀⟩ := hex_witness s₀ hs₀ hne₀
      have hsum_eq : ∑ s ∈ Chains7 N, primeCenterF N (EJ m N s) v =
          Real.log (((N - v) / (a₀ * d₀) : ℕ) : ℝ) := by
        rw [Finset.sum_eq_single s₀]
        · exact hval₀
        · intro s hs hne_s
          by_contra hnz
          obtain ⟨a, ha, d, hd, hdvd, hqp, hqbig, _⟩ := hex_witness s hs hnz
          have heq : a * d * ((N - v) / (a * d)) = a₀ * d₀ * ((N - v) / (a₀ * d₀)) := by
            rw [Nat.mul_div_cancel' hdvd, Nat.mul_div_cancel' hdvd₀]
          have hu := global_unique hL hs hs₀ ha ha₀ hd hd₀ hqp hqp₀ hqbig hqbig₀ heq
          exact hne_s hu.1
        · intro h; exact (h hs₀).elim
      have hleL : Real.log (((N - v) / (a₀ * d₀) : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast hqp₀.pos)
          (by exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sub_le N v))
      have he₀_mem : a₀ * d₀ ∈ EJ m N s₀ :=
        Finset.mem_image.mpr ⟨(a₀, d₀), Finset.mem_product.mpr ⟨ha₀, hd₀⟩, rfl⟩
      have heP := EJ_props hL hs₀ he₀_mem
      set q₀ := (N - v) / (a₀ * d₀)
      have hNsub : N - v = (a₀ * d₀) * q₀ := (Nat.mul_div_cancel' hdvd₀).symm
      have hcop_eq : (a₀ * d₀).Coprime q₀ := by
        rw [Nat.coprime_comm]
        apply hqp₀.coprime_iff_not_dvd.mpr
        intro hq_dvd
        have hmem : q₀ ∈ (a₀ * d₀).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hqp₀, hq_dvd, by omega⟩
        linarith [heP.2.2.2.2.1 q₀ hmem]
      have hsq : Squarefree (N - v) := by
        rw [hNsub]
        exact (Nat.squarefree_mul hcop_eq).mpr ⟨heP.1, hqp₀.squarefree⟩
      have hcard : (N - v).primeFactors.card = m + 8 := by
        rw [hNsub, Nat.primeFactors_mul (by omega) hqp₀.ne_zero, hqp₀.primeFactors]
        have hnotmem : q₀ ∉ (a₀ * d₀).primeFactors := fun hm => by
          linarith [heP.2.2.2.2.1 q₀ hm]
        rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hnotmem,
          heP.2.2.1]
      have hvlt : v < N := by
        have hNpos : 0 < N := by
          have := (Finset.mem_Icc.mp hv).1; omega
        omega
      exact ⟨hsum_eq ▸ hleL, fun _ => ⟨hvlt, hsq, hcard⟩⟩
    · have hsum0 : ∑ s ∈ Chains7 N, primeCenterF N (EJ m N s) v ≤ 0 := not_lt.mp hpos
      exact ⟨hsum0.trans hlog, fun h => (hpos h).elim⟩
  · have hzero : ∑ s ∈ Chains7 N, primeCenterF N (EJ m N s) v = 0 := by
      refine Finset.sum_eq_zero fun s _ => by simp [primeCenterF, hwin]
    rw [hzero]
    exact ⟨hlog, fun h => (lt_irrefl _ h).elim⟩

theorem sum_chains_piJb_bound {m N Z : ℕ} (hL : 1 < Real.log (N : ℝ)) (hN : 1 ≤ N)
    (hcut : ∀ s ∈ Chains7 N, ∀ e ∈ EJ m N s, ∀ q : ℕ, N ≤ 4 * (e * q) → bandCut N < (q : ℝ)) :
    (∑ s ∈ Chains7 N, ∑ v ∈ Finset.Icc 1 N,
        vonMangoldt v * (if ∀ p : ℕ, p.Prime → p ≤ Z → ¬ p ∣ v then (1 : ℝ) else 0) *
          primeCenterF N (EJ m N s) v) ≤
      (Real.log (N : ℝ)) ^ 2 *
        ((((Finset.range N).filter (fun p =>
          Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = m + 8)).card : ℕ) : ℝ) +
      2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  let L := Real.log (N : ℝ)
  have hL0 : 0 ≤ L := by dsimp [L]; linarith
  let W : ℕ → ℝ := fun v => ∑ s ∈ Chains7 N, primeCenterF N (EJ m N s) v
  let rInd : ℕ → ℝ := fun v => if ∀ p : ℕ, p.Prime → p ≤ Z → ¬ p ∣ v then (1 : ℝ) else 0
  have hrInd : ∀ v, 0 ≤ rInd v ∧ rInd v ≤ 1 := fun v => by dsimp [rInd]; split_ifs <;> norm_num
  have hWnn : ∀ v, 0 ≤ W v := fun v => Finset.sum_nonneg fun s _ => by
    unfold primeCenterF
    split_ifs
    · refine Finset.sum_nonneg fun e _ => ?_
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    · exact le_rfl
  rw [Finset.sum_comm]
  have hrew : (∑ v ∈ Finset.Icc 1 N, ∑ s ∈ Chains7 N, vonMangoldt v * rInd v * primeCenterF N (EJ m N s) v) =
      ∑ v ∈ Finset.Icc 1 N, vonMangoldt v * rInd v * W v :=
    Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
  rw [hrew]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime]
  apply add_le_add
  · -- Prime part
    let good := (Finset.range N).filter (fun p =>
      Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = m + 8)
    have hpt : ∀ v ∈ (Finset.Icc 1 N).filter Nat.Prime,
        vonMangoldt v * rInd v * W v ≤ if v ∈ good then L ^ 2 else 0 := by
      intro v hv
      obtain ⟨hvI, hvp⟩ := Finset.mem_filter.mp hv
      have hWb := sum_chains_primeCenterF_bound hL hcut v hvI
      by_cases hWp : 0 < W v
      · obtain ⟨hvlt, hsq, hcard⟩ := hWb.2 hWp
        have hmem : v ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvlt, hvp, hsq, hcard⟩
        rw [ite_eq_left hmem]
        have hLam : vonMangoldt v ≤ L := by
          rw [vonMangoldt_apply_prime hvp]
          exact Real.log_le_log (by exact_mod_cast hvp.pos) (by exact_mod_cast (Finset.mem_Icc.mp hvI).2)
        have h1 : vonMangoldt v * rInd v ≤ L :=
          (mul_le_of_le_one_right vonMangoldt_nonneg (hrInd v).2).trans hLam
        calc vonMangoldt v * rInd v * W v ≤ L * L :=
              mul_le_mul h1 hWb.1 (hWnn v) hL0
          _ = L ^ 2 := (sq L).symm
      · have hW0 : W v = 0 := le_antisymm (not_lt.mp hWp) (hWnn v)
        rw [hW0, mul_zero]
        split_ifs <;> positivity
    calc ∑ v ∈ (Finset.Icc 1 N).filter Nat.Prime, vonMangoldt v * rInd v * W v
        ≤ ∑ v ∈ (Finset.Icc 1 N).filter Nat.Prime, if v ∈ good then L ^ 2 else 0 :=
          Finset.sum_le_sum hpt
      _ = ∑ v ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter (fun v => v ∈ good), L ^ 2 := by
          rw [← Finset.sum_filter]
      _ ≤ ∑ _v ∈ good, L ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => (Finset.mem_filter.mp hv).2)
            (fun _ _ _ => sq_nonneg L)
      _ = L ^ 2 * (good.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · -- Non-prime part
    have hnon : ∀ v ∈ (Finset.Icc 1 N).filter (fun v => ¬ Nat.Prime v),
        vonMangoldt v * rInd v * W v ≤ L * vonMangoldt v := by
      intro v hv
      have hvI := (Finset.mem_filter.mp hv).1
      have hWb := (sum_chains_primeCenterF_bound hL hcut v hvI).1
      calc vonMangoldt v * rInd v * W v
          ≤ vonMangoldt v * 1 * L :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hrInd v).2 vonMangoldt_nonneg) hWb (hWnn v)
              (by positivity [vonMangoldt_nonneg (n := v)])
        _ = L * vonMangoldt v := by ring
    have hsub : (Finset.Icc 1 N).filter (fun v => ¬ Nat.Prime v) =
        (Finset.Ioc 0 N).filter (fun v => ¬ Nat.Prime v) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, h2⟩, h3⟩
    have hpsi : ∑ v ∈ (Finset.Ioc 0 N).filter (fun v => ¬ Nat.Prime v), vonMangoldt v ≤
        2 * Real.sqrt (N : ℝ) * L := by
      have h1 := Chebyshev.psi_sub_theta_eq_sum_not_prime (N : ℝ)
      rw [Nat.floor_natCast] at h1
      have h2 := Chebyshev.psi_sub_theta_le (x := (N : ℝ)) (by exact_mod_cast hN)
      linarith
    calc ∑ v ∈ (Finset.Icc 1 N).filter (fun v => ¬ Nat.Prime v), vonMangoldt v * rInd v * W v
        ≤ ∑ v ∈ (Finset.Icc 1 N).filter (fun v => ¬ Nat.Prime v), L * vonMangoldt v :=
          Finset.sum_le_sum hnon
      _ = L * ∑ v ∈ (Finset.Ioc 0 N).filter (fun v => ¬ Nat.Prime v), vonMangoldt v := by
          rw [← Finset.mul_sum, hsub]
      _ ≤ L * (2 * Real.sqrt (N : ℝ) * L) := mul_le_mul_of_nonneg_left hpsi hL0
      _ = 2 * Real.sqrt (N : ℝ) * L ^ 2 := by ring

/-! ### 5. Mertens reciprocal mass bounds -/

private lemma sum_inv_divisors_le {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (hy : 3 ≤ y)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ∣ N ∧ y < (p : ℝ)) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ Real.log (N : ℝ) / (y * Real.log y) := by
  have hy0 : 0 < y := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hterm : ∀ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ Real.log (p : ℝ) / (y * Real.log y) := by
    intro p hp
    have hyp := (hS p hp).2.2
    have hlog : Real.log y ≤ Real.log (p : ℝ) := Real.log_le_log hy0 hyp.le
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    calc 1 * (y * Real.log y) ≤ (p : ℝ) * Real.log (p : ℝ) := by
          rw [one_mul]; exact mul_le_mul hyp.le hlog hlogy.le (by linarith)
      _ = Real.log (p : ℝ) * (p : ℝ) := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : S ⊆ N.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hS p hp).1, (hS p hp).2.1, by omega⟩
  calc ∑ p ∈ S, Real.log (p : ℝ)
      ≤ ∑ p ∈ N.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Real.log ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ Real.log (N : ℝ) := by
        apply Real.log_le_log
        · exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
            (Nat.prime_of_mem_primeFactors hp).ne_zero)
        · exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)

private lemma sum_inv_interval_eq {N : ℕ} {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hyN : y ≤ (N : ℝ)) :
    (∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y),
      (1 : ℝ) / (p : ℝ)) =
    (∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
    (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,
      (Finset.mem_Icc.mp hI).2.trans (Nat.floor_mono hxy)⟩, hpr⟩
  have hset : (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y) =
      (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨h1, _⟩, hpr, hlt, hle⟩
      refine ⟨⟨⟨h1, Nat.le_floor hle⟩, hpr⟩, fun h => ?_⟩
      exact ((Nat.floor_lt (by linarith : 0 ≤ x)).2 hlt).not_ge h.1.2
    · rintro ⟨⟨⟨h1, hle⟩, hpr⟩, hnot⟩
      have hleR : (p : ℝ) ≤ y := (Nat.le_floor_iff (by linarith)).mp hle
      have hlt : x < (p : ℝ) := (Nat.floor_lt (by linarith : 0 ≤ x)).1
        (lt_of_not_ge fun h => hnot ⟨⟨h1, h⟩, hpr⟩)
      exact ⟨⟨h1, by exact_mod_cast hleR.trans hyN⟩, hpr, hlt, hleR⟩
  rw [hset, eq_sub_iff_add_eq]
  exact Finset.sum_sdiff hsub

private lemma sum_inv_interval_bound {C M : ℝ} (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log x) + M)| ≤ C / Real.log x)
    {N : ℕ} {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hyN : y ≤ (N : ℝ)) :
    |(∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y),
        (1 : ℝ) / (p : ℝ)) - (Real.log (Real.log y) - Real.log (Real.log x))| ≤
      2 * C / Real.log x := by
  rw [sum_inv_interval_eq hx hxy hyN]
  have hx1 := hM x hx
  have hy1 := hM y (hx.trans hxy)
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hdiv : C / Real.log y ≤ C / Real.log x :=
    div_le_div_of_nonneg_left hC.le hlx (Real.log_le_log (by linarith) hxy)
  rw [abs_le] at hx1 hy1 ⊢
  constructor <;> linarith [show 2 * C / Real.log x = C / Real.log x + C / Real.log x by ring]

private lemma sum_inv_interval_coprime_bound {C M : ℝ} (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log x) + M)| ≤ C / Real.log x)
    {N : ℕ} (hN : 1 ≤ N) {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) (hyN : y ≤ (N : ℝ)) :
    |(∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ N) ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y),
        (1 : ℝ) / (p : ℝ)) - (Real.log (Real.log y) - Real.log (Real.log x))| ≤
      2 * C / Real.log x + Real.log (N : ℝ) / (x * Real.log x) := by
  let Q := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y)
  let P := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ N) ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y)
  have hPQ : P = Q.filter (fun p => ¬ p ∣ N) := by
    ext p; simp only [P, Q, Finset.mem_filter]; tauto
  have hsplit : ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ Q.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ) := by
    rw [hPQ, add_comm]; exact (Finset.sum_filter_add_sum_filter_not Q _ _).symm
  have hdiv_le : ∑ p ∈ Q.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ) ≤
      Real.log (N : ℝ) / (x * Real.log x) := by
    apply sum_inv_divisors_le hN hx
    intro p hp
    have hq := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    exact ⟨hq.1, (Finset.mem_filter.mp hp).2, hq.2.1⟩
  have hdiv_nn : 0 ≤ ∑ p ∈ Q.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hQbd := sum_inv_interval_bound hC hM (by linarith) hxy hyN
  rw [abs_le] at hQbd ⊢
  constructor <;> linarith

theorem sum_inv_markSet_lower (hMert : mertensWindowStmt) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Chains7 N, ∀ i : Fin 7,
      Real.log 2 / 2 ≤ ∑ p ∈ KcThm26.markSet N 7 (lamOf N s) i, (1 : ℝ) / (p : ℝ) := by
  obtain ⟨C, M, hC, hM⟩ := hMert
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlam0_tend : Tendsto (fun N : ℕ => lam0 N) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2000)).comp hlog
  have hcut_le_N : ∀ᶠ N : ℕ in atTop, bandCut N ≤ (N : ℝ) := by
    filter_upwards [hlog.eventually (eventually_rpow_le_rpow (c := 2) (a := 1 / 1000) (b := 1)
      (by norm_num)), eventually_ge_atTop (1 : ℕ)] with N h hN
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    unfold bandCut
    change 2 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) at h
    rw [Real.rpow_one] at h
    calc Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ))
        ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr h
      _ = (N : ℝ) := Real.exp_log hNp
  have hdiv_clean : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) / Real.exp (lam0 N) ≤ Real.log 2 / 4 := by
    have h1 := hlog.eventually (eventually_log_le_mul_rpow (c := 2) (b := 1 / 2000)
      (by norm_num) (by norm_num))
    have h2 := hlam0_tend.eventually_ge_atTop (2 * max 1 (Real.log (4 / Real.log 2)))
    filter_upwards [hlog.eventually_gt_atTop 1, h1, h2] with N hL h1' h2'
    change 1 < Real.log (N : ℝ) at hL
    have hLp : 0 < Real.log (N : ℝ) := by linarith
    have hsum : Real.log (4 / Real.log 2) + Real.log (Real.log (N : ℝ)) ≤ lam0 N := by
      have hm : Real.log (4 / Real.log 2) ≤ (1 / 2) * lam0 N := by
        have := le_max_right 1 (Real.log (4 / Real.log 2)); linarith
      have hl : Real.log (Real.log (N : ℝ)) ≤ (1 / 2) * lam0 N := by
        change 2 * Real.log (Real.log (N : ℝ)) ≤ lam0 N at h1'; linarith
      linarith
    have hexp : (4 / Real.log 2) * Real.log (N : ℝ) ≤ Real.exp (lam0 N) := by
      rw [← Real.exp_log (show 0 < 4 / Real.log 2 by positivity),
        ← Real.exp_log hLp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr hsum
    rw [div_le_iff₀ (Real.exp_pos _)]
    have := mul_le_mul_of_nonneg_left hexp (show 0 ≤ Real.log 2 / 4 by positivity)
    calc Real.log (N : ℝ) = (Real.log 2 / 4) * ((4 / Real.log 2) * Real.log (N : ℝ)) := by
          field_simp
      _ ≤ (Real.log 2 / 4) * Real.exp (lam0 N) := this
  filter_upwards [hlog.eventually_ge_atTop 2, hlam0_tend.eventually_ge_atTop (max 4 (8 * C / Real.log 2)),
    hcut_le_N, hdiv_clean, eventually_ge_atTop (2 : ℕ)] with N hL hlam hcut hdiv hN
  change 2 ≤ Real.log (N : ℝ) at hL
  have hL1 : 1 ≤ Real.log (N : ℝ) := by linarith
  intro s hs i
  let l := lamOf N s ((i : ℕ) + 1)
  have hlb := lamOf_bounds hL1 hs (t := (i : ℕ) + 1) (by omega) (by omega)
  have hl_ge : 2 * lam0 N ≤ l := hlb.1
  have hl_le : l ≤ (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) := hlb.2
  have hl4 : 4 ≤ l := by linarith [(le_max_left 4 _).trans hlam]
  have hlC : 8 * C / Real.log 2 ≤ l := by
    have := (le_max_right 4 _).trans hlam
    linarith [show 0 ≤ 8 * C / Real.log 2 by positivity]
  have hx3 : 3 ≤ Real.exp l := by
    have : Real.exp 1 ≤ Real.exp l := Real.exp_le_exp.mpr (by linarith)
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact h2.trans (Real.exp_le_exp.mpr (by linarith))
  have hxy : Real.exp l ≤ Real.exp (2 * l) := Real.exp_le_exp.mpr (by linarith)
  have hyN : Real.exp (2 * l) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith)).trans hcut
  have hbd := sum_inv_interval_coprime_bound hC hM (by omega) hx3 hxy hyN
  have hdiff : Real.log (Real.log (Real.exp (2 * l))) - Real.log (Real.log (Real.exp l)) = Real.log 2 := by
    rw [Real.log_exp, Real.log_exp, Real.log_mul (by norm_num) (by linarith)]; ring
  rw [hdiff, Real.log_exp] at hbd
  have he1 : 2 * C / l ≤ Real.log 2 / 4 := by
    rw [div_le_iff₀ (by linarith : 0 < l)]
    have := (div_le_iff₀ hl2).mp hlC
    linarith
  have he2 : Real.log (N : ℝ) / (Real.exp l * l) ≤ Real.log 2 / 4 := by
    have hexp_mono : Real.exp (lam0 N) ≤ Real.exp l * l := by
      calc Real.exp (lam0 N) ≤ Real.exp l := Real.exp_le_exp.mpr (by linarith [(le_max_left 4 _).trans hlam])
        _ ≤ Real.exp l * l := le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)
    calc Real.log (N : ℝ) / (Real.exp l * l)
        ≤ Real.log (N : ℝ) / Real.exp (lam0 N) :=
          div_le_div_of_nonneg_left (by linarith) (Real.exp_pos _) hexp_mono
      _ ≤ Real.log 2 / 4 := hdiv
  have hlo := (abs_le.mp hbd).1
  change Real.log 2 / 2 ≤ ∑ p ∈ KcThm26.markSet N 7 (lamOf N s) i, (1 : ℝ) / (p : ℝ)
  unfold KcThm26.markSet
  dsimp only [l] at hlo he1 he2
  linarith

private lemma sum_inv_prod_piFinset_le (k N : ℕ) (P : Fin k → Finset ℕ) (A : Finset ℕ)
    (hprime : ∀ i, ∀ p ∈ P i, Nat.Prime p)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (P i) (P j))
    (hmem : ∀ f ∈ Fintype.piFinset P, (∏ i, f i) ∈ A) :
    ∏ i : Fin k, (∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := by
  have hinj : ∀ f ∈ Fintype.piFinset P, Function.Injective f := by
    intro f hf i j hij
    by_contra hne
    have hi := Fintype.mem_piFinset.mp hf i
    have hj := Fintype.mem_piFinset.mp hf j
    rw [hij] at hi
    exact Finset.disjoint_left.mp (hdisj i j hne) hi hj
  have hprod_inj : Set.InjOn (fun f : Fin k → ℕ => ∏ i, f i) (Fintype.piFinset P) := by
    intro f₁ hf₁ f₂ hf₂ heq
    dsimp only at heq
    have hpf₁ : (∏ i, f₁ i).primeFactors = Finset.univ.image f₁ := by
      have hp1 : ∏ i, f₁ i = ∏ p ∈ Finset.univ.image f₁, p :=
        (Finset.prod_image (f := fun p : ℕ => p) (s := Finset.univ) (fun x _ y _ h => hinj f₁ hf₁ h)).symm
      rw [hp1]
      exact Nat.primeFactors_prod fun p hp => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
        exact hprime i _ (Fintype.mem_piFinset.mp hf₁ i)
    have hpf₂ : (∏ i, f₂ i).primeFactors = Finset.univ.image f₂ := by
      have hp2 : ∏ i, f₂ i = ∏ p ∈ Finset.univ.image f₂, p :=
        (Finset.prod_image (f := fun p : ℕ => p) (s := Finset.univ) (fun x _ y _ h => hinj f₂ hf₂ h)).symm
      rw [hp2]
      exact Nat.primeFactors_prod fun p hp => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
        exact hprime i _ (Fintype.mem_piFinset.mp hf₂ i)
    have himg : Finset.univ.image f₁ = Finset.univ.image f₂ := by
      rw [← hpf₁, heq, hpf₂]
    funext i
    have hfi : f₁ i ∈ Finset.univ.image f₂ := by rw [← himg]; exact Finset.mem_image_of_mem f₁ (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hfi
    by_cases hij : j = i
    · exact (hij ▸ hj).symm
    · exfalso
      exact Finset.disjoint_left.mp (hdisj j i hij)
        (Fintype.mem_piFinset.mp hf₂ j) (hj ▸ Fintype.mem_piFinset.mp hf₁ i)
  have hsub : (Fintype.piFinset P).image (fun f => ∏ i, f i) ⊆ A := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
    exact hmem f hf
  calc ∏ i : Fin k, ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
      = ∑ f ∈ Fintype.piFinset P, ∏ i : Fin k, (1 : ℝ) / (f i : ℝ) :=
        Finset.prod_univ_sum (t := P) (f := fun _ p => (1 : ℝ) / (p : ℝ))
    _ = ∑ f ∈ Fintype.piFinset P, (1 : ℝ) / ((∏ i : Fin k, f i : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
    _ = ∑ a ∈ ((Fintype.piFinset P).image (fun f => ∏ i, f i) : Finset ℕ), (1 : ℝ) / (a : ℝ) :=
        (Finset.sum_image (f := fun a : ℕ => (1 : ℝ) / (a : ℝ)) hprod_inj).symm
    _ ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

theorem sum_inv_AJ_lower (hMert : mertensWindowStmt) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Chains7 N,
      (Real.log 2 / 2) ^ 7 ≤ ∑ a ∈ AJ N s, (1 : ℝ) / (a : ℝ) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hprod_le_N : ∀ᶠ N : ℕ in atTop,
      Real.exp (14 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ)) ≤ (N : ℝ) := by
    filter_upwards [hlog.eventually (eventually_rpow_le_rpow (c := 14) (a := 1 / 1000) (b := 1)
      (by norm_num)), eventually_ge_atTop (1 : ℕ)] with N h hN
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    change 14 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) at h
    rw [Real.rpow_one] at h
    calc Real.exp (14 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ))
        ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr h
      _ = (N : ℝ) := Real.exp_log hNp
  filter_upwards [sum_inv_markSet_lower hMert, hlog.eventually_gt_atTop 1, hprod_le_N]
    with N hmark hL hprodN
  change 1 < Real.log (N : ℝ) at hL
  intro s hs
  let P : Fin 7 → Finset ℕ := KcThm26.markSet N 7 (lamOf N s)
  have hdisj : ∀ i j : Fin 7, i ≠ j → Disjoint (P i) (P j) :=
    fun i j hij => markSet_lamOf_disjoint hL hs hij
  have hprime : ∀ i, ∀ p ∈ P i, Nat.Prime p := fun i p hp => (Finset.mem_filter.mp hp).2.1
  have hinj : ∀ f ∈ Fintype.piFinset P, Function.Injective f := by
    intro f hf i j hij
    by_contra hne
    have hi := Fintype.mem_piFinset.mp hf i
    have hj := Fintype.mem_piFinset.mp hf j
    rw [hij] at hi
    exact Finset.disjoint_left.mp (hdisj i j hne) hi hj
  have hmem : ∀ f ∈ Fintype.piFinset P, (∏ i, f i) ∈ AJ N s := by
    intro f hf
    have hpr : ∀ p ∈ Finset.univ.image f, Nat.Prime p := by
      intro p hp
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      exact hprime i _ (Fintype.mem_piFinset.mp hf i)
    have hpeq : ∏ i, f i = ∏ p ∈ Finset.univ.image f, p :=
      (Finset.prod_image (f := fun p : ℕ => p) (s := Finset.univ) (fun x _ y _ h => hinj f hf h)).symm
    have hpf : (∏ i, f i).primeFactors = Finset.univ.image f := by
      rw [hpeq, Nat.primeFactors_prod hpr]
    have hleN : ∏ i, f i ≤ N := by
      have hfi : ∀ i : Fin 7, (f i : ℝ) ≤ bandCut N := by
        intro i
        have hm := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)).2.2.2.2
        have hl := (lamOf_bounds hL.le hs (t := (i : ℕ) + 1) (by omega) (by omega)).2
        exact hm.trans (Real.exp_le_exp.mpr (by linarith))
      have hR : ((∏ i, f i : ℕ) : ℝ) ≤ (N : ℝ) := by
        rw [Nat.cast_prod]
        calc ∏ i : Fin 7, (f i : ℝ) ≤ ∏ _i : Fin 7, bandCut N :=
              Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hfi i)
          _ = (bandCut N) ^ 7 := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = Real.exp (14 * (Real.log (N : ℝ)) ^ (1 / 1000 : ℝ)) := by
              rw [bandCut, ← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (N : ℝ) := hprodN
      exact_mod_cast hR
    have h1 : 1 ≤ ∏ i, f i := Finset.one_le_prod fun i _ =>
      (hprime i _ (Fintype.mem_piFinset.mp hf i)).one_le
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hleN⟩, ?_, ?_, ?_⟩
    · rw [hpeq]; exact sqf_prod_primes hpr
    · rw [hpf, Finset.card_image_of_injective _ (hinj f hf)]; simp
    · intro i
      have hfilt : (Finset.univ.image f).filter (fun ℓ => ℓ ∈ P i) = {f i} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨j, rfl⟩, hj⟩
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj j i (fun h => hne (h ▸ rfl)))
            (Fintype.mem_piFinset.mp hf j) hj
        · rintro rfl; exact ⟨⟨i, rfl⟩, Fintype.mem_piFinset.mp hf i⟩
      rw [hpf, hfilt]; simp
  calc (Real.log 2 / 2) ^ 7
      = ∏ _i : Fin 7, (Real.log 2 / 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i : Fin 7, ∑ p ∈ P i, (1 : ℝ) / (p : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hmark s hs i)
    _ ≤ ∑ a ∈ AJ N s, (1 : ℝ) / (a : ℝ) :=
        sum_inv_prod_piFinset_le 7 N P (AJ N s) hprime hdisj hmem

theorem sum_inv_Pd_bounds (hMert : mertensWindowStmt) :
    ∀ᶠ N : ℕ in atTop,
      (1 / 3000 : ℝ) * Real.log (Real.log (N : ℝ)) ≤ ∑ p ∈ Pd N, (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ Pd N, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
  obtain ⟨C, M, hC, hM⟩ := hMert
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hL2 := Real.tendsto_log_atTop.comp hlog
  have hL2_small := hL2.eventually (eventually_log_le_mul_rpow (c := 20000) (b := 1)
    (by norm_num) (by norm_num))
  have hlam_big := hlog.eventually (eventually_log_le_mul_rpow (c := 4) (b := 1 / 2000)
    (by norm_num) (by norm_num))
  have hexp_le_N : ∀ᶠ N : ℕ in atTop, Real.exp (lam0 N) ≤ (N : ℝ) := by
    filter_upwards [hlog.eventually (eventually_rpow_le_rpow (c := 1) (a := 1 / 2000) (b := 1)
      (by norm_num)), eventually_ge_atTop (1 : ℕ)] with N h hN
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    change 1 * (Real.log (N : ℝ)) ^ (1 / 2000 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) at h
    rw [one_mul, Real.rpow_one] at h
    exact (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log hNp)
  filter_upwards [hlog.eventually_ge_atTop 10,
    hL2.eventually_ge_atTop (max 20000 (max (20000 * Real.log 2 + 40000) (12000 * C + 12000))),
    hL2_small, hlam_big, hexp_le_N, eventually_ge_atTop (4 : ℕ)]
    with N hL hL2g hL2s hlam hexpN hN
  let L := Real.log (N : ℝ)
  let L2 := Real.log L
  change 10 ≤ L at hL
  change max 20000 (max (20000 * Real.log 2 + 40000) (12000 * C + 12000)) ≤ L2 at hL2g
  have hL10 : 10 ≤ L := hL
  have hL2_20000 : 20000 ≤ L2 := (le_max_left ..).trans hL2g
  have hL2_log2 : 20000 * Real.log 2 + 40000 ≤ L2 :=
    (le_max_left ..).trans ((le_max_right ..).trans hL2g)
  have hL2_C : 12000 * C + 12000 ≤ L2 :=
    (le_max_right ..).trans ((le_max_right ..).trans hL2g)
  have hx3 : 3 ≤ L ^ 2 := by nlinarith
  have hxy : L ^ 2 ≤ Real.exp (lam0 N) := by
    rw [← Real.exp_log (show 0 < L ^ 2 by positivity), Real.log_pow]
    apply Real.exp_le_exp.mpr
    change 4 * L2 ≤ lam0 N at hlam
    push_cast; linarith
  have hbd := sum_inv_interval_coprime_bound hC hM (by omega) hx3 hxy hexpN
  have hlog_x : Real.log (L ^ 2) = 2 * L2 := by
    rw [Real.log_pow]; push_cast; rfl
  have hlog_y : Real.log (Real.exp (lam0 N)) = lam0 N := Real.log_exp _
  have hdiff : Real.log (Real.log (Real.exp (lam0 N))) - Real.log (Real.log (L ^ 2)) =
      (1 / 2000 : ℝ) * L2 - Real.log 2 - Real.log L2 := by
    rw [hlog_y, hlog_x, Real.log_mul (by norm_num) (by linarith)]
    unfold lam0
    rw [Real.log_rpow (by linarith : 0 < L)]
    ring
  rw [hdiff, hlog_x] at hbd
  have hlogL2 : Real.log L2 ≤ L2 / 20000 := by
    change 20000 * Real.log L2 ≤ L2 ^ (1 : ℝ) at hL2s
    rw [Real.rpow_one] at hL2s
    linarith
  have he1 : 2 * C / (2 * L2) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have he2 : L / (L ^ 2 * (2 * L2)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have habs := abs_le.mp hbd
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogL2_nn : 0 ≤ Real.log L2 := Real.log_nonneg (by linarith)
  change (1 / 3000 : ℝ) * L2 ≤ ∑ p ∈ Pd N, (1 : ℝ) / (p : ℝ) ∧
    ∑ p ∈ Pd N, (1 : ℝ) / (p : ℝ) ≤ L2
  unfold Pd
  constructor <;> linarith [habs.1, habs.2]

/-- Elementary symmetric polynomial identity: `(k+1) * e_{k+1}(P) = ∑_{s ∈ P.powersetCard k} (∏_{p ∈ s} f p) * ∑_{q ∈ P \ s} f q`. -/
private lemma elemSymm_step (P : Finset ℕ) (f : ℕ → ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * (∑ t ∈ P.powersetCard (k + 1), ∏ p ∈ t, f p) =
      ∑ s ∈ P.powersetCard k, (∏ p ∈ s, f p) * ∑ q ∈ P \ s, f q := by
  have hlhs : ((k + 1 : ℕ) : ℝ) * (∑ t ∈ P.powersetCard (k + 1), ∏ p ∈ t, f p) =
      ∑ x ∈ (P.powersetCard (k + 1)).sigma (fun t => t), ∏ p ∈ x.1, f p := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    dsimp only
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp ht).2, nsmul_eq_mul]
  have hrhs : (∑ s ∈ P.powersetCard k, (∏ p ∈ s, f p) * ∑ q ∈ P \ s, f q) =
      ∑ y ∈ (P.powersetCard k).sigma (fun s => P \ s), (∏ p ∈ y.1, f p) * f y.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun x _ => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨ht, hq⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ht
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hsub, ?_⟩,
      Finset.mem_sdiff.mpr ⟨hsub hq, Finset.notMem_erase _ _⟩⟩
    rw [Finset.card_erase_of_mem hq, hcard]; omega
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨_, hq₁⟩ := Finset.mem_sigma.mp hx₁
    obtain ⟨_, hq₂⟩ := Finset.mem_sigma.mp hx₂
    rcases x₁ with ⟨t₁, q₁⟩; rcases x₂ with ⟨t₂, q₂⟩
    dsimp only at hq₁ hq₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨her, rfl⟩
    have ht : t₁ = t₂ := by
      rw [← Finset.insert_erase hq₁, ← Finset.insert_erase hq₂, her]
    subst ht; rfl
  · intro y hy
    obtain ⟨hs, hq⟩ := Finset.mem_sigma.mp hy
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨hqP, hqns⟩ := Finset.mem_sdiff.mp hq
    refine ⟨⟨insert y.2 y.1, y.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hqP hsub, by rw [Finset.card_insert_of_notMem hqns, hcard]⟩,
      Finset.mem_insert_self _ _⟩, ?_⟩
    simp [Finset.erase_insert hqns]
  · intro x hx
    obtain ⟨_, hq⟩ := Finset.mem_sigma.mp hx
    rw [← Finset.mul_prod_erase x.1 f hq, mul_comm]

theorem sum_inv_Dm_bounds (hMert : mertensWindowStmt) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * (Real.log (Real.log (N : ℝ))) ^ m ≤ ∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ) ∧
      ∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ m := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hL2 := Real.tendsto_log_atTop.comp hlog
  refine ⟨(1 / 6000 : ℝ) ^ m / (Nat.factorial m : ℝ), by positivity, ?_⟩
  filter_upwards [sum_inv_Pd_bounds hMert, hlog.eventually_ge_atTop (max 2 (6000 * (m : ℝ))),
    hL2.eventually_ge_atTop 1] with N hPd hL hL2g
  let L := Real.log (N : ℝ)
  let L2 := Real.log L
  have hL2_ge1 : 1 ≤ L2 := hL2g
  have hL_ge2 : 2 ≤ L := (le_max_left ..).trans hL
  have hL_m : 6000 * (m : ℝ) ≤ L := (le_max_right ..).trans hL
  have hS1_lo : (1 / 3000 : ℝ) * L2 ≤ ∑ p ∈ Pd N, (1 : ℝ) / (p : ℝ) := hPd.1
  have hS1_hi : ∑ p ∈ Pd N, (1 : ℝ) / (p : ℝ) ≤ L2 := hPd.2
  have hDm_eq : ∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ) =
      ∑ s ∈ (Pd N).powersetCard m, ∏ p ∈ s, (1 : ℝ) / (p : ℝ) := by
    unfold Dm
    have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) ((Pd N).powersetCard m) := by
      intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      have hpr₁ : ∀ p ∈ s₁, Nat.Prime p := fun p hp =>
        (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hs₁).1 hp)).2.1
      have hpr₂ : ∀ p ∈ s₂, Nat.Prime p := fun p hp =>
        (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hs₂).1 hp)).2.1
      have h1 := primeFactors_prod_primes hpr₁
      have h2 := primeFactors_prod_primes hpr₂
      rw [heq] at h1
      exact h1.symm.trans h2
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
  rw [hDm_eq]
  have hrec : ∀ k : ℕ, k ≤ m →
      ((1 / 6000 : ℝ) * L2) ^ k / (Nat.factorial k : ℝ) ≤
        ∑ s ∈ (Pd N).powersetCard k, ∏ p ∈ s, (1 : ℝ) / (p : ℝ) ∧
      ∑ s ∈ (Pd N).powersetCard k, ∏ p ∈ s, (1 : ℝ) / (p : ℝ) ≤ L2 ^ k / (Nat.factorial k : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hkm
      obtain ⟨ihlo, ihhi⟩ := ih (by omega)
      have hstep := elemSymm_step (Pd N) (fun p => (1 : ℝ) / (p : ℝ)) k
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hsdiff_lo : ∀ s ∈ (Pd N).powersetCard k,
          (1 / 6000 : ℝ) * L2 ≤ ∑ q ∈ Pd N \ s, (1 : ℝ) / (q : ℝ) := by
        intro s hs
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
        have hsum_eq : ∑ q ∈ Pd N \ s, (1 : ℝ) / (q : ℝ) =
            (∑ p ∈ Pd N, (1 : ℝ) / (p : ℝ)) - ∑ q ∈ s, (1 : ℝ) / (q : ℝ) :=
          eq_sub_of_add_eq (Finset.sum_sdiff hsub)
        rw [hsum_eq]
        have hs_le : ∑ q ∈ s, (1 : ℝ) / (q : ℝ) ≤ (k : ℝ) / L ^ 2 := by
          calc ∑ q ∈ s, (1 : ℝ) / (q : ℝ)
              ≤ ∑ _q ∈ s, (1 : ℝ) / L ^ 2 := by
                refine Finset.sum_le_sum fun q hq => ?_
                have hqL2 := (Finset.mem_filter.mp (hsub hq)).2.2.2.1
                exact div_le_div_of_nonneg_left zero_le_one (by positivity) hqL2.le
            _ = (k : ℝ) / L ^ 2 := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div]
        have hk_le : (k : ℝ) / L ^ 2 ≤ (1 / 6000 : ℝ) * L2 := by
          have hkR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
          have hL_le : L ≤ L ^ 2 := by nlinarith
          have hkmL : 6000 * (k : ℝ) ≤ L ^ 2 := by linarith
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith
      have hsdiff_hi : ∀ s ∈ (Pd N).powersetCard k,
          ∑ q ∈ Pd N \ s, (1 : ℝ) / (q : ℝ) ≤ L2 := fun s _ =>
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)).trans hS1_hi
      have hlo_mul : ((k + 1 : ℕ) : ℝ) * (((1 / 6000 : ℝ) * L2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) ≤
          ∑ s ∈ (Pd N).powersetCard k, (∏ p ∈ s, (1 : ℝ) / (p : ℝ)) * ∑ q ∈ Pd N \ s, (1 : ℝ) / (q : ℝ) := by
        calc ((k + 1 : ℕ) : ℝ) * (((1 / 6000 : ℝ) * L2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
            = (((1 / 6000 : ℝ) * L2) ^ k / (Nat.factorial k : ℝ)) * ((1 / 6000 : ℝ) * L2) := by
              rw [hfac, pow_succ]; field_simp
          _ ≤ (∑ s ∈ (Pd N).powersetCard k, ∏ p ∈ s, (1 : ℝ) / (p : ℝ)) * ((1 / 6000 : ℝ) * L2) :=
              mul_le_mul_of_nonneg_right ihlo (by positivity)
          _ = ∑ s ∈ (Pd N).powersetCard k, (∏ p ∈ s, (1 : ℝ) / (p : ℝ)) * ((1 / 6000 : ℝ) * L2) :=
              Finset.sum_mul _ _ _
          _ ≤ _ := Finset.sum_le_sum fun s hs =>
              mul_le_mul_of_nonneg_left (hsdiff_lo s hs)
                (Finset.prod_nonneg fun _ _ => by positivity)
      have hhi_mul : (∑ s ∈ (Pd N).powersetCard k, (∏ p ∈ s, (1 : ℝ) / (p : ℝ)) * ∑ q ∈ Pd N \ s, (1 : ℝ) / (q : ℝ)) ≤
          ((k + 1 : ℕ) : ℝ) * (L2 ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
        calc (∑ s ∈ (Pd N).powersetCard k, (∏ p ∈ s, (1 : ℝ) / (p : ℝ)) * ∑ q ∈ Pd N \ s, (1 : ℝ) / (q : ℝ))
            ≤ ∑ s ∈ (Pd N).powersetCard k, (∏ p ∈ s, (1 : ℝ) / (p : ℝ)) * L2 :=
              Finset.sum_le_sum fun s hs =>
                mul_le_mul_of_nonneg_left (hsdiff_hi s hs)
                  (Finset.prod_nonneg fun _ _ => by positivity)
          _ = (∑ s ∈ (Pd N).powersetCard k, ∏ p ∈ s, (1 : ℝ) / (p : ℝ)) * L2 :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (L2 ^ k / (Nat.factorial k : ℝ)) * L2 :=
              mul_le_mul_of_nonneg_right ihhi (by linarith)
          _ = ((k + 1 : ℕ) : ℝ) * (L2 ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
              rw [hfac, pow_succ]; field_simp
      rw [← hstep] at hlo_mul hhi_mul
      exact ⟨le_of_mul_le_mul_left hlo_mul hk1, le_of_mul_le_mul_left hhi_mul hk1⟩
  obtain ⟨hlo, hhi⟩ := hrec m le_rfl
  constructor
  · simpa [mul_pow, div_mul_eq_mul_div] using hlo
  · refine hhi.trans ?_
    exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos m)

theorem Chains7_card_bounds :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * (Real.log (Real.log (N : ℝ))) ^ 7 ≤ ((Chains7 N).card : ℝ) ∧
      ((Chains7 N).card : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 7 := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hL2 := Real.tendsto_log_atTop.comp hlog
  refine ⟨(1 / 20000 : ℝ) ^ 7 / (Nat.factorial 7 : ℝ), by positivity, ?_⟩
  filter_upwards [hL2.eventually_ge_atTop 400000] with N hL2g
  let L2 := Real.log (Real.log (N : ℝ))
  change 400000 ≤ L2 at hL2g
  have hL2_pos : 0 < L2 := by linarith
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hBN_lo : (1 / 2000 : ℝ) * L2 - 1 ≤ (BN N : ℝ) := by
    have hfl := Nat.lt_floor_add_one (((1 / 2000 : ℝ) * L2) / Real.log 2)
    have hdiv : (1 / 2000 : ℝ) * L2 ≤ ((1 / 2000 : ℝ) * L2) / Real.log 2 :=
      le_div_self (by positivity) hlog2_pos hlog2_lt.le
    change ((1 / 2000 : ℝ) * L2) / Real.log 2 < (BN N : ℝ) + 1 at hfl
    linarith
  have hBN_hi : (BN N : ℝ) ≤ (1 / 1000 : ℝ) * L2 := by
    have hfl : (BN N : ℝ) ≤ ((1 / 2000 : ℝ) * L2) / Real.log 2 :=
      Nat.floor_le (by positivity)
    have hdiv : ((1 / 2000 : ℝ) * L2) / Real.log 2 ≤ (1 / 1000 : ℝ) * L2 := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith
    exact hfl.trans hdiv
  set K := BN N / 3
  have hK_lo : (1 / 10000 : ℝ) * L2 ≤ (K : ℝ) := by
    have h3 : (BN N : ℝ) ≤ 3 * (K : ℝ) + 2 := by
      exact_mod_cast (by omega : BN N ≤ 3 * K + 2)
    linarith
  have hK_ge14 : 14 ≤ K := by
    have : (14 : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast this
  have hK_hi : (K : ℝ) ≤ L2 := by
    have : (K : ℝ) ≤ (BN N : ℝ) := by exact_mod_cast Nat.div_le_self (BN N) 3
    linarith
  have hcard : (Chains7 N).card = K.choose 7 := by
    simp [Chains7, K]
  rw [hcard]
  have hcho_lo : ((K - 6 : ℕ) : ℝ) ^ 7 ≤ (Nat.factorial 7 : ℝ) * (K.choose 7 : ℝ) := by
    have hdesc : K.descFactorial 7 = Nat.factorial 7 * K.choose 7 :=
      Nat.descFactorial_eq_factorial_mul_choose K 7
    have hge : (K - 6) ^ 7 ≤ K.descFactorial 7 := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
      have h0 : K - 6 ≤ K := by omega
      have h1 : K - 6 ≤ K - 1 := by omega
      have h2 : K - 6 ≤ K - 2 := by omega
      have h3 : K - 6 ≤ K - 3 := by omega
      have h4 : K - 6 ≤ K - 4 := by omega
      have h5 : K - 6 ≤ K - 5 := by omega
      calc (K - 6) ^ 7 = (K - 6) * ((K - 6) * ((K - 6) * ((K - 6) * ((K - 6) * ((K - 6) * (K - 6)))))) := by ring
        _ ≤ (K - 6) * ((K - 5) * ((K - 4) * ((K - 3) * ((K - 2) * ((K - 1) * K))))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h5 (Nat.mul_le_mul h4
              (Nat.mul_le_mul h3 (Nat.mul_le_mul h2 (Nat.mul_le_mul h1 h0)))))
    exact_mod_cast hge.trans_eq hdesc
  have hcho_hi : (K.choose 7 : ℝ) ≤ (K : ℝ) ^ 7 := by
    have hdesc : K.choose 7 ≤ K.descFactorial 7 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos 7)
    have hle : K.descFactorial 7 ≤ K ^ 7 := Nat.descFactorial_le_pow K 7
    exact_mod_cast hdesc.trans hle
  constructor
  · have hKm6 : (1 / 20000 : ℝ) * L2 ≤ ((K - 6 : ℕ) : ℝ) := by
      have : ((K - 6 : ℕ) : ℝ) = (K : ℝ) - 6 := by
        rw [Nat.cast_sub (by omega : 6 ≤ K)]; norm_num
      rw [this]; linarith
    have hpow : ((1 / 20000 : ℝ) * L2) ^ 7 ≤ ((K - 6 : ℕ) : ℝ) ^ 7 :=
      pow_le_pow_left₀ (by positivity) hKm6 7
    rw [mul_pow] at hpow
    change (1 / 20000 : ℝ) ^ 7 / (Nat.factorial 7 : ℝ) * L2 ^ 7 ≤ (K.choose 7 : ℝ)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial 7 : ℝ)),
      mul_comm (K.choose 7 : ℝ)]
    exact hpow.trans hcho_lo
  · exact hcho_hi.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hK_hi 7)

theorem total_EJ_mass_lower (hMert : mertensWindowStmt) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * (Real.log (Real.log (N : ℝ))) ^ (m + 7) ≤
        ∑ s ∈ Chains7 N, ∑ e ∈ EJ m N s, (1 : ℝ) / (e : ℝ) := by
  obtain ⟨c_d, hc_d, hDm⟩ := sum_inv_Dm_bounds hMert m
  obtain ⟨c_7, hc_7, hCh⟩ := Chains7_card_bounds
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let c := c_7 * (Real.log 2 / 2) ^ 7 * c_d
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [sum_inv_AJ_lower hMert, hDm, hCh, hlog.eventually_gt_atTop 1] with N hAJ hD hC hL
  let L2 := Real.log (Real.log (N : ℝ))
  have hL2_nn : 0 ≤ L2 := Real.log_nonneg hL.le
  have hper : ∀ s ∈ Chains7 N,
      (Real.log 2 / 2) ^ 7 * (c_d * L2 ^ m) ≤ ∑ e ∈ EJ m N s, (1 : ℝ) / (e : ℝ) := by
    intro s hs
    have hinj : Set.InjOn (fun t : ℕ × ℕ => t.1 * t.2) (AJ N s ×ˢ Dm m N : Finset (ℕ × ℕ)) := by
      rintro ⟨a₁, d₁⟩ h₁ ⟨a₂, d₂⟩ h₂ heq
      obtain ⟨ha₁, hd₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
      obtain ⟨ha₂, hd₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
      obtain ⟨ha, hd⟩ := mul_inj_AJ_Dm hL hs ha₁ ha₂ hd₁ hd₂ heq
      exact Prod.ext ha hd
    have heq : ∑ e ∈ EJ m N s, (1 : ℝ) / (e : ℝ) =
        (∑ a ∈ AJ N s, (1 : ℝ) / (a : ℝ)) * (∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ)) := by
      unfold EJ
      rw [Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Nat.cast_mul]; field_simp
    rw [heq]
    exact mul_le_mul (hAJ s hs) hD.1 (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  calc c * L2 ^ (m + 7)
      = (c_7 * L2 ^ 7) * ((Real.log 2 / 2) ^ 7 * (c_d * L2 ^ m)) := by
        dsimp [c]; rw [pow_add]; ring
    _ ≤ ((Chains7 N).card : ℝ) * ((Real.log 2 / 2) ^ 7 * (c_d * L2 ^ m)) :=
        mul_le_mul_of_nonneg_right hC.1 (by positivity)
    _ = ∑ _s ∈ Chains7 N, ((Real.log 2 / 2) ^ 7 * (c_d * L2 ^ m)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ Chains7 N, ∑ e ∈ EJ m N s, (1 : ℝ) / (e : ℝ) :=
        Finset.sum_le_sum hper

end
end KcOmegaLowerJ8
