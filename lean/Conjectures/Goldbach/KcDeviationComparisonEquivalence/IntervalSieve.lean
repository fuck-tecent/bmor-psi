import Mathlib
import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.Goldbach.KcDeviationComparisonEquivalence.SingularWheel

namespace KcDev.IntervalSieve

open scoped BigOperators ComplexConjugate
open Finset Filter OAI.Problem337 KcDev.SingularWheel

noncomputable section

/-! ### 1D Shifted-Interval Brun-Titchmarsh via CentralSieveUpper -/

def invDensity : ArithmeticFunction ℝ where
  toFun d := if d = 0 then 0 else (d : ℝ)⁻¹
  map_zero' := by simp

@[simp] theorem invDensity_apply {d : ℕ} (hd : d ≠ 0) : invDensity d = (d : ℝ)⁻¹ := by
  simp [invDensity, hd]

theorem invDensity_isMultiplicative : invDensity.IsMultiplicative := by
  constructor
  · simp [invDensity]
  · intro a b _
    by_cases ha : a = 0
    · simp [ha, invDensity]
    by_cases hb : b = 0
    · simp [hb, invDensity]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp [invDensity, ha, hb, hab, mul_comm]

theorem invDensity_prime_pos {p : ℕ} (hp : Nat.Prime p) : 0 < invDensity p := by
  rw [invDensity_apply hp.ne_zero]
  exact inv_pos.mpr (by exact_mod_cast hp.pos)

theorem invDensity_prime_lt_one {p : ℕ} (hp : Nat.Prime p) : invDensity p < 1 := by
  rw [invDensity_apply hp.ne_zero]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

def wgt1 (p : ℕ) : ℝ := invDensity p * (1 - invDensity p)⁻¹

theorem wgt1_pos {p : ℕ} (hp : Nat.Prime p) : 0 < wgt1 p := by
  unfold wgt1
  have h1 := invDensity_prime_pos hp
  have h2 := invDensity_prime_lt_one hp
  exact mul_pos h1 (inv_pos.mpr (by linarith))

theorem one_add_wgt1_eq {p : ℕ} (hp : Nat.Prime p) :
    1 + wgt1 p = (1 - (p : ℝ)⁻¹)⁻¹ := by
  unfold wgt1
  rw [invDensity_apply hp.ne_zero]
  have hne : 1 - (p : ℝ)⁻¹ ≠ 0 := by
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    linarith
  field_simp [hne]
  ring

theorem wgt1_ratio {p : ℕ} (hp : Nat.Prime p) :
    wgt1 p / (1 + wgt1 p) = (p : ℝ)⁻¹ := by
  rw [one_add_wgt1_eq hp]
  unfold wgt1
  rw [invDensity_apply hp.ne_zero]
  have hne : 1 - (p : ℝ)⁻¹ ≠ 0 := by
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    linarith
  field_simp [hne]

def denom1 (y z : ℕ) : ℝ :=
  ∑ d ∈ (primorial y).divisors, if d ≤ z then
    invDensity d * ∏ p ∈ d.primeFactors, (1 - invDensity p)⁻¹ else 0

theorem denom1_as_sum (y z : ℕ) :
    denom1 y z = ∑ t ∈ y.primesLE.powerset,
      if (∏ p ∈ t, p) ≤ z then ∏ p ∈ t, wgt1 p else 0 := by
  classical
  let P := primorial y
  have hprime (t : Finset ℕ) (ht : t ∈ y.primesLE.powerset) : ∀ p ∈ t, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_powerset.mp ht hp)
  have hfac (t : Finset ℕ) (ht : t ∈ y.primesLE.powerset) : (∏ p ∈ t, p).primeFactors = t :=
    Nat.primeFactors_prod (hprime t ht)
  have hmap : P.divisors = y.primesLE.powerset.image (fun t => ∏ p ∈ t, p) := by
    ext d
    constructor
    · intro hd
      have hsq := (squarefree_primorial y).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
      have hmono := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) (primorial_ne_zero y)
      rw [primeFactors_primorial] at hmono
      exact Finset.mem_image.mpr ⟨d.primeFactors, Finset.mem_powerset.mpr hmono,
        Nat.prod_primeFactors_of_squarefree hsq⟩
    · intro hd
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
      exact Nat.mem_divisors.mpr
        ⟨Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht), primorial_ne_zero y⟩
  unfold denom1
  change (∑ d ∈ P.divisors, _) = _
  rw [hmap, Finset.sum_image (fun a ha b hb hh =>
    (hfac a ha).symm.trans ((congrArg Nat.primeFactors hh).trans (hfac b hb)))]
  refine Finset.sum_congr rfl fun t ht => ?_
  split_ifs
  · rw [hfac t ht, invDensity_isMultiplicative.map_prod_of_prime t (hprime t ht)]
    exact (Finset.prod_mul_distrib).symm
  · rfl

theorem retained1 {y : ℕ} (hy : 2 ≤ y) :
    Real.log ((y : ℝ) + 1) ≤ 2 * denom1 y (y ^ 8) := by
  let T := y.primesLE.powerset
  let W : Finset ℕ → ℝ := fun t => ∏ p ∈ t, wgt1 p
  let M1 : ℝ := ∏ p ∈ y.primesLE, (1 + wgt1 p)
  have hM1_ge : Real.log ((y : ℝ) + 1) ≤ M1 := by
    refine (CentralSelberg.harmonic_product y).trans_eq ?_
    refine Finset.prod_congr rfl fun p hp => ?_
    exact (one_add_wgt1_eq (Nat.prime_of_mem_primesLE hp)).symm
  have wp (t : Finset ℕ) (ht : t ∈ T) : 0 ≤ W t :=
    Finset.prod_nonneg fun p hp => (wgt1_pos (Nat.prime_of_mem_primesLE (Finset.mem_powerset.mp ht hp))).le
  have htotal : (∑ t ∈ T, W t) = M1 := (Finset.prod_one_add _).symm
  have hheavy (t : Finset ℕ) (ht : t ∈ T) :
      (if y ^ 8 < (∏ p ∈ t, p) then W t else 0) * (8 * Real.log (y : ℝ)) ≤
        W t * Real.log ((∏ p ∈ t, p : ℕ) : ℝ) := by
    have hip : 0 < ∏ p ∈ t, p := Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primesLE (Finset.mem_powerset.mp ht hp)).pos
    split_ifs with hl
    · refine mul_le_mul_of_nonneg_left ?_ (wp t ht)
      have hlog := Real.log_le_log (show (0 : ℝ) < ((y ^ 8 : ℕ) : ℝ) by positivity)
        (show ((y ^ 8 : ℕ) : ℝ) ≤ ((∏ p ∈ t, p : ℕ) : ℝ) by exact_mod_cast hl.le)
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using hlog
    · rw [zero_mul]
      exact mul_nonneg (wp t ht) (Real.log_nonneg (by exact_mod_cast hip))
  have hmean := CentralSelberg.powerset_moment y.primesLE wgt1 (fun p => Real.log (p : ℝ))
    (fun p hp => (wgt1_pos (Nat.prime_of_mem_primesLE hp)).le)
  have hsumlog (t : Finset ℕ) (ht : t ∈ T) :
      Real.log ((∏ p ∈ t, p : ℕ) : ℝ) = ∑ p ∈ t, Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_powerset.mp ht hp)).ne_zero
  have hbound : (∑ p ∈ y.primesLE, wgt1 p / (1 + wgt1 p) * Real.log (p : ℝ)) ≤ 4 * Real.log (y : ℝ) := by
    calc
      ∑ p ∈ y.primesLE, wgt1 p / (1 + wgt1 p) * Real.log (p : ℝ)
        = ∑ p ∈ y.primesLE, Real.log (p : ℝ) / (p : ℝ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [wgt1_ratio (Nat.prime_of_mem_primesLE hp), inv_mul_eq_div]
      _ ≤ 2 * Real.log (y : ℝ) := CentralSelberg.weighted_harmonic y (by omega)
      _ ≤ 4 * Real.log (y : ℝ) := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ (y : ℝ) by exact_mod_cast (show 1 ≤ y by omega))
          linarith
  have hM1_nonneg : 0 ≤ M1 := Finset.prod_nonneg fun p hp => by
    linarith [wgt1_pos (Nat.prime_of_mem_primesLE hp)]
  have hmoment : (∑ t ∈ T, W t * Real.log ((∏ p ∈ t, p : ℕ) : ℝ)) ≤ M1 * (4 * Real.log (y : ℝ)) := by
    calc
      ∑ t ∈ T, W t * Real.log ((∏ p ∈ t, p : ℕ) : ℝ)
        = ∑ t ∈ y.primesLE.powerset, (∏ p ∈ t, wgt1 p) * (∑ p ∈ t, Real.log (p : ℝ)) :=
          Finset.sum_congr rfl fun t ht => by rw [hsumlog t ht]
      _ = M1 * ∑ p ∈ y.primesLE, wgt1 p / (1 + wgt1 p) * Real.log (p : ℝ) := hmean
      _ ≤ M1 * (4 * Real.log (y : ℝ)) := mul_le_mul_of_nonneg_left hbound hM1_nonneg
  have hdiff : (∑ t ∈ T, if y ^ 8 < (∏ p ∈ t, p) then W t else 0) = M1 - denom1 y (y ^ 8) := by
    rw [← htotal, denom1_as_sum y (y ^ 8), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (∏ p ∈ t, p) ≤ y ^ 8
    · simp [h, not_lt.mpr h, W]
    · have hgt : y ^ 8 < ∏ p ∈ t, p := lt_of_not_ge h
      simp [h, hgt, W]
  have hh := (Finset.sum_le_sum hheavy).trans hmoment
  rw [← Finset.sum_mul, hdiff] at hh
  have hl : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hM1_le : M1 ≤ 2 * denom1 y (y ^ 8) := by
    apply le_of_mul_le_mul_right (a := Real.log (y : ℝ)) _ hl
    linarith only [hh]
  exact hM1_ge.trans hM1_le

theorem brun_titchmarsh_1d :
    ∃ L0 : ℕ, 4 ≤ L0 ∧ ∀ a L : ℕ, L0 ≤ L →
      (((Finset.Ico a (a + L)).filter Nat.Prime).card : ℝ) ≤ 100 * (L : ℝ) / Real.log (L : ℝ) := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp CentralSelberg.scales
  refine ⟨max X 4, le_max_right _ _, ?_⟩
  intro a L hL
  have hL4 : 4 ≤ L := (le_max_right _ _).trans hL
  have hLlog1 : 1 ≤ Real.log (L : ℝ) := by
    have h4 : Real.exp 1 ≤ (L : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
      linarith
    simpa using Real.log_le_log (Real.exp_pos 1) h4
  have hLlogpos : 0 < Real.log (L : ℝ) := by linarith
  obtain ⟨y, hy2, hlogL, herr⟩ := hX L ((le_max_left _ _).trans hL)
  let P := primorial y
  let A := Finset.Ico a (a + L)
  let s := PrimePairSieve.imageSieve A id P (squarefree_primorial y) invDensity
    invDensity_isMultiplicative (fun p hp _ => invDensity_prime_pos hp)
    (fun p hp _ => invDensity_prime_lt_one hp)
  have hnorm_eq : SelbergOptimal.normalizer s (y ^ 8) = denom1 y (y ^ 8) := by
    unfold SelbergOptimal.normalizer denom1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  have hrem_bound : ∀ r1 ∈ P.divisors, ∀ r2 ∈ P.divisors,
      |s.rem (Nat.lcm r1 r2)| ≤ (2 : ℝ) ^ r1.primeFactors.card * (2 : ℝ) ^ r2.primeFactors.card := by
    intro r1 hr1 r2 hr2
    have hd0 : Nat.lcm r1 r2 ≠ 0 :=
      Nat.lcm_ne_zero (Nat.pos_of_mem_divisors hr1).ne' (Nat.pos_of_mem_divisors hr2).ne'
    let : NeZero (Nat.lcm r1 r2) := ⟨hd0⟩
    have hrem : s.rem (Nat.lcm r1 r2) =
        ((A.filter (fun x => Nat.lcm r1 r2 ∣ x)).card : ℝ) -
          (L : ℝ) * ((Finset.univ.filter (fun x : ZMod (Nat.lcm r1 r2) => x = 0)).card : ℝ) /
            (Nat.lcm r1 r2 : ℝ) := by
      rw [PrimePairSieve.imageSieve_rem, invDensity_apply hd0]
      have hcardA : A.card = L := by dsimp [A]; rw [Nat.card_Ico, Nat.add_sub_cancel_left]
      have hcard0 : (Finset.univ.filter (fun x : ZMod (Nat.lcm r1 r2) => x = 0)).card = 1 := by
        have : Finset.univ.filter (fun x : ZMod (Nat.lcm r1 r2) => x = 0) = {0} := by ext x; simp
        rw [this, Finset.card_singleton]
      rw [hcardA, hcard0]
      simp [div_eq_mul_inv, mul_comm]
    have hfilt : A.filter (fun x => Nat.lcm r1 r2 ∣ x) =
        A.filter (fun x : ℕ => (x : ZMod (Nat.lcm r1 r2)) = 0) := by
      refine Finset.filter_congr fun x _ => (ZMod.natCast_eq_zero_iff x _).symm
    have hdisc := zmod_predicate_Ico_discrepancy (Nat.lcm r1 r2)
      (fun x : ZMod (Nat.lcm r1 r2) => x = 0) a L
    have hcard0 : (Finset.univ.filter (fun x : ZMod (Nat.lcm r1 r2) => x = 0)).card = 1 := by
      have : Finset.univ.filter (fun x : ZMod (Nat.lcm r1 r2) => x = 0) = {0} := by ext x; simp
      rw [this, Finset.card_singleton]
    rw [hrem, hfilt]
    refine hdisc.trans ?_
    rw [hcard0, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r1.primeFactors.card := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ r2.primeFactors.card := one_le_pow₀ (by norm_num)
    nlinarith
  have hz1 : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hsieve := SelbergOptimal.siftedSum_le_log_error s hz1 hrem_bound
  rw [hnorm_eq, PrimePairSieve.imageSieve_siftedSum] at hsieve
  have hmass : s.totalMass = (L : ℝ) := by
    simp [s, PrimePairSieve.imageSieve, A, Nat.card_Ico]
  rw [hmass] at hsieve
  have hsub : A.filter Nat.Prime ⊆ A.filter (fun x => P.Coprime x) ∪ P.primeFactors := by
    intro p hp
    obtain ⟨hpA, hpr⟩ := Finset.mem_filter.mp hp
    by_cases hdvd : p ∣ P
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, primorial_ne_zero y⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hpA, (hpr.coprime_iff_not_dvd.mpr hdvd).symm⟩)
  have hcard_le : ((A.filter Nat.Prime).card : ℝ) ≤
      ((A.filter (fun x => P.Coprime x)).card : ℝ) + (y : ℝ) := by
    have h1 : (A.filter Nat.Prime).card ≤ (A.filter (fun x => P.Coprime x)).card + P.primeFactors.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : P.primeFactors.card ≤ y := by
      rw [primeFactors_primorial]
      have hsuby : y.primesLE ⊆ Finset.Icc 1 y := fun p hp =>
        Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, (Nat.mem_primesLE.mp hp).1⟩
      exact (Finset.card_le_card hsuby).trans_eq (by simp)
    exact_mod_cast (h1.trans (Nat.add_le_add_left h2 _))
  have hDpos : 0 < denom1 y (y ^ 8) := by
    rw [← hnorm_eq]
    exact SelbergOptimal.normalizer_pos s hz1
  have hDlow : Real.log (L : ℝ) ≤ 64 * denom1 y (y ^ 8) := by
    have hret := retained1 hy2
    linarith
  have hmain : (L : ℝ) / denom1 y (y ^ 8) ≤ 64 * (L : ℝ) / Real.log (L : ℝ) := by
    rw [div_le_div_iff₀ hDpos hLlogpos]
    have hL0 : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith
  have herr_div : ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ) ≤
      18 * (L : ℝ) / Real.log (L : ℝ) := by
    have hsq : Real.log (L : ℝ) ≤ (Real.log (L : ℝ)) ^ 2 := by nlinarith
    have h1 : (((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ)) *
        Real.log (L : ℝ) ≤ 18 * (L : ℝ) := by
      have hnonneg : 0 ≤ ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ) := by
        have : 0 ≤ Real.log ((y ^ 8 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hz1)
        positivity
      have hle2 : ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ) ≤
          ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) y]
      calc
        (((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ)) * Real.log (L : ℝ)
          ≤ (((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ)) *
              (Real.log (L : ℝ)) ^ 2 :=
            mul_le_mul hle2 hsq hLlogpos.le (by linarith)
        _ ≤ 18 * (L : ℝ) := herr
    exact (le_div_iff₀ hLlogpos).mpr h1
  have h82 : 64 * (L : ℝ) / Real.log (L : ℝ) + 18 * (L : ℝ) / Real.log (L : ℝ) ≤
      100 * (L : ℝ) / Real.log (L : ℝ) := by
    have hnn : 0 ≤ (L : ℝ) / Real.log (L : ℝ) := by positivity
    rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]
    linarith
  dsimp only [A, id] at hsieve hcard_le
  linarith

/-! ### 2D Shifted-Interval Prime-Pair Upper Sieve via CentralSieveUpper -/

theorem shifted_root_count_eq (d r : ℕ) [NeZero r] :
    (Finset.univ.filter (fun x : ZMod r => x * (x + (d : ZMod r)) = 0)).card =
      goldbachSieveRootCount d r := by
  rw [goldbachSieveRootCount_eq_filter_card]
  refine Finset.card_bij (fun x _ => -x) ?_ ?_ ?_
  · intro x hx
    have h0 : x * (x + (d : ZMod r)) = 0 := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    calc
      (-x) * ((d : ZMod r) - (-x)) = -(x * (x + (d : ZMod r))) := by ring
      _ = 0 := by rw [h0, neg_zero]
  · intro x1 _ x2 _ h
    exact neg_inj.mp h
  · intro y hy
    have h0 : y * ((d : ZMod r) - y) = 0 := (Finset.mem_filter.mp hy).2
    refine ⟨-y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, neg_neg y⟩
    calc
      (-y) * ((-y) + (d : ZMod r)) = -(y * ((d : ZMod r) - y)) := by ring
      _ = 0 := by rw [h0, neg_zero]

theorem shifted_prime_pairs_2d :
    ∃ L0 : ℕ, 4 ≤ L0 ∧ ∀ a L d : ℕ, L0 ≤ L → 0 < d → 2 ∣ d →
      (((Finset.Ico a (a + L)).filter (fun m => Nat.Prime m ∧ Nat.Prime (m + d))).card : ℝ) ≤
        4114 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp CentralSelberg.scales
  refine ⟨max X 4, le_max_right _ _, ?_⟩
  intro a L d hL hdpos hd2
  have hL4 : 4 ≤ L := (le_max_right _ _).trans hL
  have hLlogpos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  obtain ⟨y, hy2, hlogL, herr⟩ := hX L ((le_max_left _ _).trans hL)
  let P := primorial y
  let A := Finset.Ico a (a + L)
  let s := PrimePairSieve.imageSieve A (fun x => x * (x + d)) P (squarefree_primorial y)
    (goldbachSieveDensity d) (goldbachSieveDensity_isMultiplicative d)
    (fun p hp _ => goldbachSieveDensity_prime_pos d p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one d p hp (fun _ => hd2))
  have hnorm_eq : SelbergOptimal.normalizer s (y ^ 8) =
      GoldbachSelberg.denominator d P (y ^ 8) := by
    unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  have hrem_bound : ∀ r1 ∈ P.divisors, ∀ r2 ∈ P.divisors,
      |s.rem (Nat.lcm r1 r2)| ≤ (2 : ℝ) ^ r1.primeFactors.card * (2 : ℝ) ^ r2.primeFactors.card := by
    intro r1 hr1 r2 hr2
    have hr10 : r1 ≠ 0 := (Nat.pos_of_mem_divisors hr1).ne'
    have hr20 : r2 ≠ 0 := (Nat.pos_of_mem_divisors hr2).ne'
    let : NeZero r1 := ⟨hr10⟩
    let : NeZero r2 := ⟨hr20⟩
    let : NeZero (Nat.lcm r1 r2) := ⟨Nat.lcm_ne_zero hr10 hr20⟩
    have hrem : |s.rem (Nat.lcm r1 r2)| ≤ (goldbachSieveRootCount d (Nat.lcm r1 r2) : ℝ) := by
      rw [PrimePairSieve.imageSieve_rem]
      have hcardA : A.card = L := by dsimp [A]; rw [Nat.card_Ico, Nat.add_sub_cancel_left]
      have hfilt : A.filter (fun x => Nat.lcm r1 r2 ∣ x * (x + d)) =
          A.filter (fun x : ℕ => (x : ZMod (Nat.lcm r1 r2)) * ((x : ZMod (Nat.lcm r1 r2)) + (d : ZMod (Nat.lcm r1 r2))) = 0) := by
        refine Finset.filter_congr fun x _ => ?_
        rw [← Nat.cast_add, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      rw [hfilt, hcardA, goldbachSieveDensity_apply]
      have hdisc := zmod_predicate_Ico_discrepancy (Nat.lcm r1 r2)
        (fun x : ZMod (Nat.lcm r1 r2) => x * (x + (d : ZMod (Nat.lcm r1 r2))) = 0) a L
      rw [shifted_root_count_eq d (Nat.lcm r1 r2)] at hdisc
      convert hdisc using 2
      ring
    have ha2 := goldbachSieveRootCount_le_two_pow d r1
      ((squarefree_primorial y).squarefree_of_dvd (Nat.dvd_of_mem_divisors hr1))
    have hb2 := goldbachSieveRootCount_le_two_pow d r2
      ((squarefree_primorial y).squarefree_of_dvd (Nat.dvd_of_mem_divisors hr2))
    calc
      |s.rem (Nat.lcm r1 r2)| ≤ (goldbachSieveRootCount d (Nat.lcm r1 r2) : ℝ) := hrem
      _ ≤ (goldbachSieveRootCount d r1 : ℝ) * (goldbachSieveRootCount d r2 : ℝ) := by
          exact_mod_cast goldbachSieveRootCount_lcm_le d r1 r2
      _ ≤ (2 : ℝ) ^ r1.primeFactors.card * (2 : ℝ) ^ r2.primeFactors.card := by
          exact_mod_cast Nat.mul_le_mul ha2 hb2
  have hz1 : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hsieve := SelbergOptimal.siftedSum_le_log_error s hz1 hrem_bound
  rw [hnorm_eq, PrimePairSieve.imageSieve_siftedSum] at hsieve
  have hmass : s.totalMass = (L : ℝ) := by
    simp [s, PrimePairSieve.imageSieve, A, Nat.card_Ico]
  rw [hmass] at hsieve
  have hsub : A.filter (fun m => Nat.Prime m ∧ Nat.Prime (m + d)) ⊆
      A.filter (fun x => P.Coprime (x * (x + d))) ∪
        (P.primeFactors ∪ P.primeFactors.image (fun p => p - d)) := by
    intro m hm
    obtain ⟨hmA, hpm, hpmd⟩ := Finset.mem_filter.mp hm
    by_cases h1 : m ∣ P
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨hpm, h1, primorial_ne_zero y⟩))
    by_cases h2 : m + d ∣ P
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ?_))
      exact ⟨m + d, Nat.mem_primeFactors.mpr ⟨hpmd, h2, primorial_ne_zero y⟩, Nat.add_sub_cancel m d⟩
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmA, ?_⟩)
      exact (hpm.coprime_iff_not_dvd.mpr h1).symm.mul_right (hpmd.coprime_iff_not_dvd.mpr h2).symm
  have hcard_le : ((A.filter (fun m => Nat.Prime m ∧ Nat.Prime (m + d))).card : ℝ) ≤
      ((A.filter (fun x => P.Coprime (x * (x + d)))).card : ℝ) + 2 * (y : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (P.primeFactors ∪ P.primeFactors.image (fun p => p - d)).card ≤ 2 * P.primeFactors.card := by
      have hu := Finset.card_union_le P.primeFactors (P.primeFactors.image (fun p => p - d))
      have hi := Finset.card_image_le (s := P.primeFactors) (f := fun p => p - d)
      omega
    have h3 : P.primeFactors.card ≤ y := by
      rw [primeFactors_primorial]
      have hsuby : y.primesLE ⊆ Finset.Icc 1 y := fun p hp =>
        Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, (Nat.mem_primesLE.mp hp).1⟩
      exact (Finset.card_le_card hsuby).trans_eq (by simp)
    exact_mod_cast (h1.trans (Nat.add_le_add_left (h2.trans (by omega)) _))
  let D := GoldbachSelberg.denominator d P (y ^ 8)
  have hD : 0 < D := GoldbachSelberg.denominator_pos d P hd2 (squarefree_primorial y) hz1
  have hsing := CentralSelberg.singular_one_le d
  have hDen : (Real.log (L : ℝ)) ^ 2 ≤ 4096 * CentralSelberg.singular d * D := by
    have hsq := pow_le_pow_left₀ hLlogpos.le hlogL 2
    have hEu := CentralSelberg.euler_mass d y hd2 hdpos
    have hcut := CentralSelberg.retained d y hd2 hy2
    change _ ≤ 2 * CentralSelberg.singular d * CentralSelberg.mass d y at hEu
    change CentralSelberg.mass d y ≤ 2 * D at hcut
    nlinarith only [hsq, hEu, mul_le_mul_of_nonneg_left hcut (a := CentralSelberg.singular d) (by linarith)]
  have hmain : (L : ℝ) / D ≤ 4096 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 := by
    rw [div_le_div_iff₀ hD (sq_pos_of_pos hLlogpos)]
    have hL0 : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith
  have herr_div : ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ) ≤
      18 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hLlogpos)]
    have hL0 : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    have h18 : 18 * (L : ℝ) ≤ 18 * (L : ℝ) * CentralSelberg.singular d := by nlinarith
    exact herr.trans h18
  dsimp only [A] at hcard_le
  have hsum4114 : 4096 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 +
      18 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 =
      4114 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 := by ring
  linarith

/-! ### Finite Parseval identities and continuous Cauchy-Schwarz -/

def ePhase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ePhase_neg (x : ℝ) : ePhase (-x) = conj (ePhase x) := by
  unfold ePhase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem ePhase_sub (x y : ℝ) : ePhase (x - y) = ePhase x * conj (ePhase y) := by
  rw [sub_eq_add_neg, ePhase_add, ePhase_neg]

theorem norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ePhase_int (j : ℤ) : ePhase (j : ℝ) = 1 := by
  unfold ePhase
  convert Complex.exp_int_mul_two_pi_mul_I j using 2
  push_cast
  ring

theorem continuous_ePhase_mul (c : ℝ) : Continuous (fun α : ℝ => ePhase (c * α)) := by
  unfold ePhase
  fun_prop

theorem integral_ePhase_int (j : ℤ) :
    (∫ α in (0 : ℝ)..1, ePhase ((j : ℝ) * α)) = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · subst hj
    simp [ePhase]
  · rw [ite_eq_right hj]
    let c : ℂ := ((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      apply mul_ne_zero _ Complex.I_ne_zero
      exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (Int.cast_ne_zero.mpr hj)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (ePhase ((j : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun z : ℂ => c * z) c (x : ℂ) := by
        simpa using (hasDerivAt_id (x : ℂ)).const_mul c
      have h2 : HasDerivAt (fun z : ℂ => Complex.exp (c * z)) (Complex.exp (c * (x : ℂ)) * c) (x : ℂ) :=
        (Complex.hasDerivAt_exp (c * (x : ℂ))).comp (x : ℂ) h1
      have h3 : HasDerivAt (fun z : ℂ => Complex.exp (c * z) / c) (Complex.exp (c * (x : ℂ)) * c / c) (x : ℂ) :=
        h2.div_const c
      have h4 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (Complex.exp (c * (x : ℂ)) * c / c) x :=
        h3.comp_ofReal
      convert h4 using 1
      rw [mul_div_cancel_right₀ _ hc]
      unfold ePhase
      congr 1
      dsimp [c]
      push_cast
      ring
    have hint : IntervalIntegrable (fun α : ℝ => ePhase ((j : ℝ) * α)) MeasureTheory.volume 0 1 :=
      (continuous_ePhase_mul (j : ℝ)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp c = 1 := by
      simpa [ePhase, c, mul_comm, mul_left_comm, mul_assoc] using ePhase_int j
    simp [h1]

theorem integral_ePhase_int_centered (j : ℤ) :
    (∫ α in (-(1 / 2) : ℝ)..(1 / 2), ePhase ((j : ℝ) * α)) = if j = 0 then 1 else 0 := by
  have hp : Function.Periodic (fun t : ℝ => ePhase ((j : ℝ) * t)) 1 := by
    intro t
    dsimp only
    rw [mul_add, mul_one, ePhase_add, ePhase_int, mul_one]
  have hshift := hp.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
  norm_num only [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, zero_add] at hshift
  rw [hshift]
  exact integral_ePhase_int j

theorem parseval_finset_int (s : Finset ℤ) (c : ℤ → ℂ) :
    (∫ α in (0 : ℝ)..1, ‖∑ j ∈ s, c j * ePhase ((j : ℝ) * α)‖ ^ 2) = ∑ j ∈ s, ‖c j‖ ^ 2 := by
  have hcast : ((∫ α in (0 : ℝ)..1, ‖∑ j ∈ s, c j * ePhase ((j : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
      ∫ α in (0 : ℝ)..1, ((‖∑ j ∈ s, c j * ePhase ((j : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) := by
    exact (intervalIntegral.integral_ofReal (f := fun α : ℝ => ‖∑ j ∈ s, c j * ePhase ((j : ℝ) * α)‖ ^ 2)).symm
  have hexpand : ∀ α : ℝ,
      ((‖∑ j ∈ s, c j * ePhase ((j : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
        ∑ j ∈ s, ∑ k ∈ s, c j * conj (c k) * ePhase (((j - k : ℤ) : ℝ) * α) := by
    intro α
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← ePhase_neg]
    push_cast
    rw [sub_mul, sub_eq_add_neg, ePhase_add, ← neg_mul]
    ring
  have hint_eq : (∫ α in (0 : ℝ)..1, ((‖∑ j ∈ s, c j * ePhase ((j : ℝ) * α)‖ ^ 2 : ℝ) : ℂ)) =
      ∑ j ∈ s, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [intervalIntegral.integral_finsetSum]
      · calc
          ∑ k ∈ s, ∫ α in (0 : ℝ)..1, c j * conj (c k) * ePhase (((j - k : ℤ) : ℝ) * α)
            = ∑ k ∈ s, c j * conj (c k) * ∫ α in (0 : ℝ)..1, ePhase (((j - k : ℤ) : ℝ) * α) := by
              refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
          _ = ∑ k ∈ s, if k = j then c j * conj (c k) else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [integral_ePhase_int (j - k)]
              by_cases hkj : k = j
              · subst hkj; simp
              · have hne : j - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hkj)
                simp [hkj, hne]
          _ = c j * conj (c j) := by simp [hj]
          _ = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow]; exact Complex.mul_conj' (c j)
      · intro k _
        exact (continuous_const.mul (continuous_ePhase_mul ((j - k : ℤ) : ℝ))).intervalIntegrable 0 1
    · intro j _
      exact (continuous_finsetSum s fun k _ =>
        continuous_const.mul (continuous_ePhase_mul ((j - k : ℤ) : ℝ))).intervalIntegrable 0 1
  have hreal := congrArg Complex.re (hcast.trans hint_eq)
  simpa [← Complex.ofReal_pow] using hreal

theorem parseval_finset_nat (s : Finset ℕ) (c : ℕ → ℂ) :
    (∫ α in (0 : ℝ)..1, ‖∑ k ∈ s, c k * ePhase ((k : ℝ) * α)‖ ^ 2) = ∑ k ∈ s, ‖c k‖ ^ 2 := by
  let sZ : Finset ℤ := s.image (fun k : ℕ => (k : ℤ))
  let cZ : ℤ → ℂ := fun j => if 0 ≤ j then c j.toNat else 0
  have hsum_eq : ∀ α : ℝ,
      (∑ k ∈ s, c k * ePhase ((k : ℝ) * α)) = ∑ j ∈ sZ, cZ j * ePhase ((j : ℝ) * α) := by
    intro α
    dsimp [sZ]
    rw [Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [cZ]
  simp_rw [hsum_eq]
  rw [parseval_finset_int sZ cZ]
  dsimp [sZ]
  rw [Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [cZ]

theorem integral_mul_sq_le_continuous {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (0 : ℝ)..1, f x * g x) ^ 2 ≤
      (∫ x in (0 : ℝ)..1, (f x) ^ 2) * (∫ x in (0 : ℝ)..1, (g x) ^ 2) := by
  let A := ∫ x in (0 : ℝ)..1, (f x) ^ 2
  let B := ∫ x in (0 : ℝ)..1, f x * g x
  let C := ∫ x in (0 : ℝ)..1, (g x) ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (t * f x + g x) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
    have hexp : ∀ x : ℝ, (t * f x + g x) ^ 2 = t ^ 2 * (f x) ^ 2 + (2 * t) * (f x * g x) + (g x) ^ 2 := by
      intro x; ring
    have hif : IntervalIntegrable (fun x => t ^ 2 * (f x) ^ 2) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hf.pow 2)).intervalIntegrable 0 1
    have him : IntervalIntegrable (fun x => (2 * t) * (f x * g x)) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hf.mul hg)).intervalIntegrable 0 1
    have hig : IntervalIntegrable (fun x => (g x) ^ 2) MeasureTheory.volume 0 1 :=
      (hg.pow 2).intervalIntegrable 0 1
    simp_rw [hexp] at hnn
    rw [intervalIntegral.integral_add (hif.add him) hig, intervalIntegral.integral_add hif him,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
  rcases eq_or_lt_of_le hA0 with hAeq | hApos
  · have hB0 : B = 0 := by
      by_contra hBne
      have hq := hquad (-(C + 1) / (2 * B))
      rw [← hAeq, mul_zero, zero_add] at hq
      have h2B : 2 * B ≠ 0 := mul_ne_zero (by norm_num) hBne
      have hsim : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
        field_simp [h2B]
        ring
      linarith
    change B ^ 2 ≤ A * C
    rw [hB0, ← hAeq]
    norm_num
  · have hq := hquad (-B / A)
    have hsim : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']
      ring
    rw [hsim, div_nonneg_iff] at hq
    rcases hq with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-! ### Short-interval prime sum and fourth moment of SW -/

def WFin (M h : ℝ) : Finset ℕ :=
  Finset.Ico (Nat.floor M - Nat.floor h) (Nat.floor M - Nat.floor h + (2 * Nat.floor h + 2))

def SW (M h : ℝ) (α : ℝ) : ℂ :=
  ∑ m ∈ WFin M h, (w m : ℂ) * ePhase ((m : ℝ) * α)

theorem sum_w_Ico_le_of_long {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ M0 : ℝ, 16 ≤ M0 ∧ ∀ M : ℝ, M0 ≤ M →
      ∀ a L : ℕ, (M ^ (θ / 2) ≤ (L : ℝ)) → ((a + L : ℕ) : ℝ) ≤ 3 * M →
        (∑ m ∈ Finset.Ico a (a + L), w m) ≤ (400 / θ) * (L : ℝ) := by
  obtain ⟨L0, hL04, hBT⟩ := brun_titchmarsh_1d
  have h1 : Tendsto (fun M : ℝ => M ^ (θ / 2)) atTop atTop := tendsto_rpow_atTop (by linarith)
  have hev1 := h1.eventually_ge_atTop (max (L0 : ℝ) 4)
  have hev2 := eventually_ge_atTop (16 : ℝ)
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨max M1 16, le_max_right _ _, ?_⟩
  intro M hM a L hLlow haL
  obtain ⟨hML0, _⟩ := hM1 M ((le_max_left _ _).trans hM)
  have hM16 : 16 ≤ M := (le_max_right _ _).trans hM
  have hMpos : 0 < M := by linarith
  have hLL0 : L0 ≤ L := by
    have : (L0 : ℝ) ≤ (L : ℝ) := (le_max_left _ _).trans (hML0.trans hLlow)
    exact_mod_cast this
  have hL4 : (4 : ℝ) ≤ (L : ℝ) := (le_max_right _ _).trans (hML0.trans hLlow)
  have hlogLpos : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
  have hlog3M : Real.log (3 * M) ≤ (4 / θ) * Real.log (L : ℝ) := by
    have hlogM : 2 ≤ Real.log M := by
      have : Real.exp 2 ≤ M := by
        have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      simpa using Real.log_le_log (Real.exp_pos 2) this
    have h3 : Real.log 3 ≤ Real.log M := Real.log_le_log (by norm_num) (by linarith)
    have hlogL_ge : (θ / 2) * Real.log M ≤ Real.log (L : ℝ) := by
      rw [← Real.log_rpow hMpos]
      exact Real.log_le_log (Real.rpow_pos_of_pos hMpos _) hLlow
    rw [Real.log_mul (by norm_num) hMpos.ne']
    have hmul : (4 / θ) * ((θ / 2) * Real.log M) = 2 * Real.log M := by
      field_simp [hθ0.ne']; ring
    have hmono := mul_le_mul_of_nonneg_left hlogL_ge (show (0 : ℝ) ≤ 4 / θ by positivity)
    linarith
  calc
    ∑ m ∈ Finset.Ico a (a + L), w m
      = ∑ m ∈ (Finset.Ico a (a + L)).filter Nat.Prime, Real.log (m : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => rfl
    _ ≤ ∑ _m ∈ (Finset.Ico a (a + L)).filter Nat.Prime, Real.log (3 * M) := by
        refine Finset.sum_le_sum fun m hm => ?_
        obtain ⟨hmI, hpr⟩ := Finset.mem_filter.mp hm
        have hm_lt : m < a + L := (Finset.mem_Ico.mp hmI).2
        have hm_le : (m : ℝ) ≤ 3 * M := (show (m : ℝ) ≤ ((a + L : ℕ) : ℝ) by exact_mod_cast hm_lt.le).trans haL
        exact Real.log_le_log (by exact_mod_cast hpr.pos) hm_le
    _ = (((Finset.Ico a (a + L)).filter Nat.Prime).card : ℝ) * Real.log (3 * M) := by simp
    _ ≤ (100 * (L : ℝ) / Real.log (L : ℝ)) * ((4 / θ) * Real.log (L : ℝ)) := by
        refine mul_le_mul (hBT a L hLL0) hlog3M (Real.log_nonneg (by linarith)) (by positivity)
    _ = (400 / θ) * (L : ℝ) := by field_simp [hlogLpos.ne']; ring

theorem sum_w_Ico_le_h {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ M0 : ℝ, 16 ≤ M0 ∧ ∀ M : ℝ, M0 ≤ M →
      ∀ a L : ℕ, (L : ℝ) ≤ 2 * M ^ θ → ((a + L : ℕ) : ℝ) ≤ 3 * M →
        (∑ m ∈ Finset.Ico a (a + L), w m) ≤ (800 / θ + 1) * M ^ θ := by
  obtain ⟨M1, hM1_16, hlong⟩ := sum_w_Ico_le_of_long hθ0 hθ1
  have hsmall : Tendsto (fun M : ℝ => Real.log (3 * M) / M ^ (θ / 2)) atTop (nhds 0) := by
    have h1 : Tendsto (fun M : ℝ => Real.log M / M ^ (θ / 2)) atTop (nhds 0) := by
      simpa using (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < θ / 2 by linarith)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun M : ℝ => Real.log 3 / M ^ (θ / 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith))
    have hadd := h2.add h1
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    rw [Real.log_mul (by norm_num) hM.ne', add_div]
  have hev := hsmall.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨M2, hM2⟩ := eventually_atTop.mp hev
  refine ⟨max M1 (max M2 16), le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro M hM a L hL2h haL
  have hM1 : M1 ≤ M := (le_max_left _ _).trans hM
  have hM2' : M2 ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM16 : 16 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hMpos : 0 < M := by linarith
  by_cases hlen : M ^ (θ / 2) ≤ (L : ℝ)
  · have h1 := hlong M hM1 a L hlen haL
    have h2 : (400 / θ) * (L : ℝ) ≤ (400 / θ) * (2 * M ^ θ) :=
      mul_le_mul_of_nonneg_left hL2h (by positivity)
    have h3 : 0 ≤ M ^ θ := Real.rpow_nonneg hMpos.le θ
    have h400 : (400 / θ) * (2 * M ^ θ) = (800 / θ) * M ^ θ := by ring
    linarith
  · push Not at hlen
    have hlt : Real.log (3 * M) < M ^ (θ / 2) := (div_lt_one (Real.rpow_pos_of_pos hMpos _)).mp (hM2 M hM2')
    have htriv : ∑ m ∈ Finset.Ico a (a + L), w m ≤ (L : ℝ) * Real.log (3 * M) := by
      calc
        ∑ m ∈ Finset.Ico a (a + L), w m
          ≤ ∑ _m ∈ Finset.Ico a (a + L), Real.log (3 * M) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmlt : m < a + L := (Finset.mem_Ico.mp hm).2
            exact w_le_log ((show (m : ℝ) ≤ ((a + L : ℕ) : ℝ) by exact_mod_cast hmlt.le).trans haL) (by linarith)
        _ = (L : ℝ) * Real.log (3 * M) := by simp [Nat.card_Ico]
    have hprod : (L : ℝ) * Real.log (3 * M) ≤ M ^ θ := by
      have hsq : M ^ (θ / 2) * M ^ (θ / 2) = M ^ θ := by
        rw [← Real.rpow_add hMpos]; ring_nf
      have hnn : 0 ≤ Real.log (3 * M) := Real.log_nonneg (by linarith)
      have hm1 : (L : ℝ) * Real.log (3 * M) ≤ M ^ (θ / 2) * M ^ (θ / 2) :=
        mul_le_mul hlen.le hlt.le hnn (Real.rpow_nonneg hMpos.le _)
      linarith
    have hpos : 0 ≤ (800 / θ) * M ^ θ := by positivity
    linarith

theorem SW_fourth_moment {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C_W : ℝ, 0 < C_W ∧ ∃ M0 : ℝ, 16 ≤ M0 ∧ ∀ M : ℝ, M0 ≤ M →
      let h := M ^ θ
      (∫ α in (0 : ℝ)..1, ‖SW M h α‖ ^ 4) ≤ C_W * h ^ 3 := by
  obtain ⟨L01, _, hBT1⟩ := brun_titchmarsh_1d
  obtain ⟨L02, _, hBT2⟩ := shifted_prime_pairs_2d
  let L0 := max L01 L02
  let C_W : ℝ := (200000 / (θ ^ 2)) ^ 2 * (Real.exp 18 + 2)
  have hCWpos : 0 < C_W := by positivity
  have hh_top : Tendsto (fun M : ℝ => M ^ θ) atTop atTop := tendsto_rpow_atTop hθ0
  have hrat : Tendsto (fun M : ℝ => M ^ θ / M) atTop (nhds 0) := by
    have ht := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 - θ by linarith)
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    rw [show -(1 - θ) = θ - 1 by ring, Real.rpow_sub hM, Real.rpow_one]
  have hlog2 : Tendsto (fun M : ℝ => (Real.log (3 * M)) ^ 2 / M ^ θ) atTop (nhds 0) := by
    have h1 : Tendsto (fun M : ℝ => Real.log M / M ^ (θ / 2)) atTop (nhds 0) := by
      simpa using (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < θ / 2 by linarith)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun M : ℝ => Real.log 3 / M ^ (θ / 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith))
    have hsq := (h2.add h1).pow 2
    simp only [zero_add, zero_pow (by norm_num : 2 ≠ 0)] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with M hM
    have hMpos : 0 < M := by linarith
    have hden : (M ^ (θ / 2)) ^ 2 = M ^ θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
      norm_num
    rw [Real.log_mul (by norm_num) hMpos.ne', ← add_div, div_pow, hden]
  have hev1 := hh_top.eventually_ge_atTop (max (L0 : ℝ) 16)
  have hev2 := hrat.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))
  have hev3 := hlog2.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp (hev1.and (hev2.and hev3))
  refine ⟨C_W, hCWpos, max M1 16, le_max_right _ _, ?_⟩
  intro M hM h
  obtain ⟨h1, h2, h3⟩ := hM1 M ((le_max_left _ _).trans hM)
  have hM16 : 16 ≤ M := (le_max_right _ _).trans hM
  have hMpos : 0 < M := by linarith
  have hh16 : 16 ≤ h := (le_max_right _ _).trans h1
  have hhL0 : (L0 : ℝ) ≤ h := (le_max_left _ _).trans h1
  have hhpos : 0 < h := by linarith
  have hhM : h ≤ M / 10 := by
    have : h / M < 1 / 10 := h2
    rw [div_lt_div_iff₀ hMpos (by norm_num)] at this
    linarith
  let H := Nat.floor h
  let aW := Nat.floor M - H
  let LW := 2 * H + 2
  have hLW_ge_h : h ≤ (LW : ℝ) := by
    have hfl : h - 1 < (H : ℝ) := by linarith [Nat.lt_floor_add_one h]
    have hLWR : (LW : ℝ) = 2 * (H : ℝ) + 2 := by dsimp [LW]; push_cast; ring
    linarith
  have hLW_le_3h : (LW : ℝ) ≤ 3 * h := by
    have hfl : (H : ℝ) ≤ h := Nat.floor_le hhpos.le
    have hLWR : (LW : ℝ) = 2 * (H : ℝ) + 2 := by dsimp [LW]; push_cast; ring
    linarith
  have hLWL01 : L01 ≤ LW := by
    have : (L01 : ℝ) ≤ (LW : ℝ) := (by exact_mod_cast le_max_left L01 L02 : (L01 : ℝ) ≤ L0).trans (hhL0.trans hLW_ge_h)
    exact_mod_cast this
  have hLWL02 : L02 ≤ LW := by
    have : (L02 : ℝ) ≤ (LW : ℝ) := (by exact_mod_cast le_max_right L01 L02 : (L02 : ℝ) ≤ L0).trans (hhL0.trans hLW_ge_h)
    exact_mod_cast this
  have haW_gt2 : 2 < aW := by
    have hH_le : (H : ℝ) ≤ M / 10 := (Nat.floor_le hhpos.le).trans hhM
    have hMfl : M - 1 < (Nat.floor M : ℝ) := by linarith [Nat.lt_floor_add_one M]
    have : (2 : ℝ) < (Nat.floor M : ℝ) - (H : ℝ) := by linarith
    have hle : H ≤ Nat.floor M := by exact_mod_cast (show (H : ℝ) ≤ (Nat.floor M : ℝ) by linarith)
    have hsub : ((Nat.floor M - H : ℕ) : ℝ) = (Nat.floor M : ℝ) - (H : ℝ) := Nat.cast_sub hle
    exact_mod_cast (by linarith : (2 : ℝ) < ((Nat.floor M - H : ℕ) : ℝ))
  have haW_add_le : ((aW + LW : ℕ) : ℝ) ≤ 3 * M := by
    have hflM : (Nat.floor M : ℝ) ≤ M := Nat.floor_le hMpos.le
    have hflH : (H : ℝ) ≤ h := Nat.floor_le hhpos.le
    have hle : H ≤ Nat.floor M := by
      have : (H : ℝ) ≤ (Nat.floor M : ℝ) := by linarith [Nat.lt_floor_add_one M]
      exact_mod_cast this
    have hcast : ((aW + LW : ℕ) : ℝ) = (Nat.floor M : ℝ) - (H : ℝ) + (2 * (H : ℝ) + 2) := by
      dsimp [aW, LW]
      rw [Nat.cast_add, Nat.cast_sub hle]
      push_cast
      ring
    linarith
  have hlogLWpos : 0 < Real.log (LW : ℝ) := Real.log_pos (by linarith)
  have hlog3M_le : Real.log (3 * M) ≤ (2 / θ) * Real.log (LW : ℝ) := by
    have hlogM : 2 ≤ Real.log M := by
      have : Real.exp 2 ≤ M := by
        have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      simpa using Real.log_le_log (Real.exp_pos 2) this
    have h3 : Real.log 3 ≤ Real.log M := Real.log_le_log (by norm_num) (by linarith)
    have hlogLW_ge : θ * Real.log M ≤ Real.log (LW : ℝ) := by
      rw [← Real.log_rpow hMpos]
      exact Real.log_le_log hhpos hLW_ge_h
    rw [Real.log_mul (by norm_num) hMpos.ne']
    have hmul : (2 / θ) * (θ * Real.log M) = 2 * Real.log M := by field_simp [hθ0.ne']
    have hmono := mul_le_mul_of_nonneg_left hlogLW_ge (show (0 : ℝ) ≤ 2 / θ by positivity)
    linarith
  let W := WFin M h
  have hW_eq : W = Finset.Ico aW (aW + LW) := rfl
  let rW : ℤ → ℝ := fun d =>
    ∑ m ∈ W, ∑ k ∈ W, if (m : ℤ) - (k : ℤ) = d then w m * w k else 0
  have hnorm4 : ∀ α : ℝ,
      ‖SW M h α‖ ^ 4 = ‖∑ d ∈ Finset.Icc (-(LW : ℤ)) (LW : ℤ), (rW d : ℂ) * ePhase ((d : ℝ) * α)‖ ^ 2 := by
    intro α
    have hsq : ((‖SW M h α‖ ^ 2 : ℝ) : ℂ) =
        ∑ d ∈ Finset.Icc (-(LW : ℤ)) (LW : ℤ), (rW d : ℂ) * ePhase ((d : ℝ) * α) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      unfold SW
      rw [map_sum, Finset.sum_mul]
      calc
        ∑ m ∈ W, (w m : ℂ) * ePhase ((m : ℝ) * α) *
            ∑ k ∈ W, conj ((w k : ℂ) * ePhase ((k : ℝ) * α))
          = ∑ m ∈ W, ∑ k ∈ W, ((w m * w k : ℝ) : ℂ) * ePhase ((((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * α) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_mul, Complex.conj_ofReal, ← ePhase_neg]
            push_cast
            rw [sub_mul, sub_eq_add_neg, ePhase_add, ← neg_mul]
            ring
        _ = ∑ m ∈ W, ∑ k ∈ W, ∑ d ∈ Finset.Icc (-(LW : ℤ)) (LW : ℤ),
              if (m : ℤ) - (k : ℤ) = d then ((w m * w k : ℝ) : ℂ) * ePhase ((d : ℝ) * α) else 0 := by
            refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun k hk => ?_
            have hmI := Finset.mem_Ico.mp hm
            have hkI := Finset.mem_Ico.mp hk
            have hmem : (m : ℤ) - (k : ℤ) ∈ Finset.Icc (-(LW : ℤ)) (LW : ℤ) := by
              rw [Finset.mem_Icc]; omega
            simp [hmem]
        _ = ∑ d ∈ Finset.Icc (-(LW : ℤ)) (LW : ℤ), (rW d : ℂ) * ePhase ((d : ℝ) * α) := by
            rw [Finset.sum_comm]
            have hcomm : ∀ m ∈ W, ∑ d ∈ Finset.Icc (-(LW : ℤ)) (LW : ℤ),
                ∑ k ∈ W, (if (m : ℤ) - (k : ℤ) = d then ((w m * w k : ℝ) : ℂ) * ePhase ((d : ℝ) * α) else 0) =
                ∑ k ∈ W, ∑ d ∈ Finset.Icc (-(LW : ℤ)) (LW : ℤ),
                  if (m : ℤ) - (k : ℤ) = d then ((w m * w k : ℝ) : ℂ) * ePhase ((d : ℝ) * α) else 0 :=
              fun _ _ => Finset.sum_comm
            have := Finset.sum_congr rfl (fun m hm => (hcomm m hm).symm)
            rw [Finset.sum_comm]
            rw [this, Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            dsimp [rW]
            rw [Complex.ofReal_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Complex.ofReal_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> simp
    have hnorm := congrArg (fun z : ℂ => ‖z‖ ^ 2) hsq
    simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul] using hnorm
  simp_rw [hnorm4]
  rw [parseval_finset_int]
  have hnorm_rW : ∀ d : ℤ, ‖(rW d : ℂ)‖ ^ 2 = (rW d) ^ 2 := fun d => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_rW]
  have hrW_symm : ∀ d : ℤ, rW (-d) = rW d := by
    intro d
    dsimp [rW]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    have hiff : (k : ℤ) - (m : ℤ) = -d ↔ (m : ℤ) - (k : ℤ) = d := by omega
    by_cases h1 : (m : ℤ) - (k : ℤ) = d
    · rw [ite_eq_left (hiff.mpr h1), ite_eq_left h1, mul_comm]
    · rw [ite_eq_right (fun h => h1 (hiff.mp h)), ite_eq_right h1]
  have hsplit_sum : ∑ d ∈ Finset.Icc (-(LW : ℤ)) (LW : ℤ), (rW d) ^ 2 =
      (rW 0) ^ 2 + 2 * ∑ d ∈ Finset.Icc 1 LW, (rW (d : ℤ)) ^ 2 := by
    let negS := (Finset.Icc 1 LW).image (fun d : ℕ => -(d : ℤ))
    let posS := (Finset.Icc 1 LW).image (fun d : ℕ => (d : ℤ))
    have hU : Finset.Icc (-(LW : ℤ)) (LW : ℤ) = insert 0 (negS ∪ posS) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image, negS, posS]
      constructor
      · intro ⟨hlo, hhi⟩
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · right; left
          refine ⟨(-x).toNat, ?_, ?_⟩ <;> omega
        · left; rfl
        · right; right
          refine ⟨x.toNat, ?_, ?_⟩ <;> omega
      · rintro (rfl | ⟨d, ⟨hd1, hdL⟩, rfl⟩ | ⟨d, ⟨hd1, hdL⟩, rfl⟩) <;> omega
    have h0not : (0 : ℤ) ∉ negS ∪ posS := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, negS, posS]
      rintro (⟨d, ⟨hd1, _⟩, h⟩ | ⟨d, ⟨hd1, _⟩, h⟩) <;> omega
    have hdisj : Disjoint negS posS := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_Icc, negS, posS]
      rintro x ⟨d1, ⟨h1, _⟩, rfl⟩ ⟨d2, ⟨h2, _⟩, h⟩
      omega
    rw [hU, Finset.sum_insert h0not, Finset.sum_union hdisj]
    have hneg_sum : ∑ x ∈ negS, (rW x) ^ 2 = ∑ d ∈ Finset.Icc 1 LW, (rW (d : ℤ)) ^ 2 := by
      dsimp [negS]
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun d _ => by rw [hrW_symm]
    have hpos_sum : ∑ x ∈ posS, (rW x) ^ 2 = ∑ d ∈ Finset.Icc 1 LW, (rW (d : ℤ)) ^ 2 := by
      dsimp [posS]
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
    rw [hneg_sum, hpos_sum]
    ring
  rw [hsplit_sum]
  have hrW0 : 0 ≤ rW 0 ∧ rW 0 ≤ (1200 / θ ^ 2) * h * Real.log (LW : ℝ) := by
    have heq0 : rW 0 = ∑ m ∈ W, (w m) ^ 2 := by
      dsimp [rW]
      refine Finset.sum_congr rfl fun m hm => ?_
      have : ∀ k ∈ W, (if (m : ℤ) - (k : ℤ) = 0 then w m * w k else 0) =
          if k = m then (w m) ^ 2 else 0 := by
        intro k _
        by_cases hkm : k = m
        · subst hkm; simp [sq]
        · have hne : (m : ℤ) - (k : ℤ) ≠ 0 := by omega
          simp [hkm, hne]
      rw [Finset.sum_congr rfl this]
      simp [hm]
    rw [heq0]
    refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
    calc
      ∑ m ∈ W, (w m) ^ 2
        = ∑ m ∈ W.filter Nat.Prime, (Real.log (m : ℝ)) ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ => by unfold w; split_ifs <;> simp
      _ ≤ ∑ _m ∈ W.filter Nat.Prime, (Real.log (3 * M)) ^ 2 := by
          refine Finset.sum_le_sum fun m hm => ?_
          obtain ⟨hmW, hpr⟩ := Finset.mem_filter.mp hm
          have hmlt : m < aW + LW := (Finset.mem_Ico.mp hmW).2
          have hmle : (m : ℝ) ≤ 3 * M := (show (m : ℝ) ≤ ((aW + LW : ℕ) : ℝ) by exact_mod_cast hmlt.le).trans haW_add_le
          exact pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hpr.one_le))
            (Real.log_le_log (by exact_mod_cast hpr.pos) hmle) 2
      _ = ((W.filter Nat.Prime).card : ℝ) * (Real.log (3 * M)) ^ 2 := by simp
      _ ≤ (100 * (LW : ℝ) / Real.log (LW : ℝ)) * ((2 / θ) * Real.log (LW : ℝ)) ^ 2 := by
          refine mul_le_mul (hBT1 aW LW hLWL01)
            (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog3M_le 2) (sq_nonneg _) (by positivity)
      _ = (400 / θ ^ 2) * (LW : ℝ) * Real.log (LW : ℝ) := by
          field_simp [hlogLWpos.ne', hθ0.ne']; ring
      _ ≤ (400 / θ ^ 2) * (3 * h) * Real.log (LW : ℝ) := by gcongr
      _ = (1200 / θ ^ 2) * h * Real.log (LW : ℝ) := by ring
  have hrW0_sq : (rW 0) ^ 2 ≤ (1200 / θ ^ 2) ^ 2 * h ^ 3 := by
    have hlogLW_le : (Real.log (LW : ℝ)) ^ 2 ≤ h := by
      have h1 : Real.log (LW : ℝ) ≤ Real.log (3 * M) :=
        Real.log_le_log (by positivity) (by linarith)
      have h2 : (Real.log (LW : ℝ)) ^ 2 ≤ (Real.log (3 * M)) ^ 2 :=
        pow_le_pow_left₀ hlogLWpos.le h1 2
      have h3' : (Real.log (3 * M)) ^ 2 < h := (div_lt_one hhpos).mp h3
      linarith
    have hsq := pow_le_pow_left₀ hrW0.1 hrW0.2 2
    calc
      (rW 0) ^ 2 ≤ ((1200 / θ ^ 2) * h * Real.log (LW : ℝ)) ^ 2 := hsq
      _ = (1200 / θ ^ 2) ^ 2 * h ^ 2 * (Real.log (LW : ℝ)) ^ 2 := by ring
      _ ≤ (1200 / θ ^ 2) ^ 2 * h ^ 2 * h := by gcongr
      _ = (1200 / θ ^ 2) ^ 2 * h ^ 3 := by ring
  have hrWd : ∀ d ∈ Finset.Icc 1 LW,
      0 ≤ rW (d : ℤ) ∧ rW (d : ℤ) ≤ (50000 / θ ^ 2) * h * CentralSelberg.singular d := by
    intro d hd
    obtain ⟨hd1, hdL⟩ := Finset.mem_Icc.mp hd
    have hr_nonneg : 0 ≤ rW (d : ℤ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs
        · exact mul_nonneg (w_nonneg _) (w_nonneg _)
        · rfl
    refine ⟨hr_nonneg, ?_⟩
    have hrew : rW (d : ℤ) = ∑ k ∈ W, if k + d ∈ W then w (k + d) * w k else 0 := by
      dsimp [rW]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcond : ∀ m ∈ W, (if (m : ℤ) - (k : ℤ) = (d : ℤ) then w m * w k else 0) =
          if m = k + d then w m * w k else 0 := by
        intro m _
        by_cases hmk : m = k + d
        · subst hmk; simp
        · have hne : (m : ℤ) - (k : ℤ) ≠ (d : ℤ) := by omega
          simp [hmk, hne]
      rw [Finset.sum_congr rfl hcond]
      by_cases hkd : k + d ∈ W
      · simp [hkd]
      · simp [hkd]
    rw [hrew]
    by_cases hd2 : 2 ∣ d
    · have hsing0 : 0 ≤ CentralSelberg.singular d := by linarith [CentralSelberg.singular_one_le d]
      calc
        ∑ k ∈ W, (if k + d ∈ W then w (k + d) * w k else 0)
          ≤ ∑ k ∈ W.filter (fun k => Nat.Prime k ∧ Nat.Prime (k + d)), (Real.log (3 * M)) ^ 2 := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun k hk => ?_
            by_cases hkd : k + d ∈ W
            · rw [ite_eq_left hkd]
              by_cases hpr : Nat.Prime k ∧ Nat.Prime (k + d)
              · rw [ite_eq_left hpr]
                have hklt : k < aW + LW := (Finset.mem_Ico.mp hk).2
                have hkdlt : k + d < aW + LW := (Finset.mem_Ico.mp hkd).2
                have h1 : w (k + d) ≤ Real.log (3 * M) :=
                  w_le_log ((show ((k + d : ℕ) : ℝ) ≤ ((aW + LW : ℕ) : ℝ) by exact_mod_cast hkdlt.le).trans haW_add_le) (by linarith)
                have h2 : w k ≤ Real.log (3 * M) :=
                  w_le_log ((show (k : ℝ) ≤ ((aW + LW : ℕ) : ℝ) by exact_mod_cast hklt.le).trans haW_add_le) (by linarith)
                rw [sq]
                exact mul_le_mul h1 h2 (w_nonneg k) (Real.log_nonneg (by linarith))
              · rw [ite_eq_right hpr]
                by_cases hpk : Nat.Prime k
                · have hnp : ¬ Nat.Prime (k + d) := fun h => hpr ⟨hpk, h⟩
                  simp [w, hnp]
                · simp [w, hpk]
            · rw [ite_eq_right hkd]
              split_ifs <;> positivity
        _ = ((W.filter (fun k => Nat.Prime k ∧ Nat.Prime (k + d))).card : ℝ) * (Real.log (3 * M)) ^ 2 := by
            simp
        _ ≤ (4114 * (LW : ℝ) * CentralSelberg.singular d / (Real.log (LW : ℝ)) ^ 2) *
              ((2 / θ) * Real.log (LW : ℝ)) ^ 2 := by
            refine mul_le_mul (hBT2 aW LW d hLWL02 (by omega) hd2)
              (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog3M_le 2) (sq_nonneg _) (by positivity)
        _ = (16456 / θ ^ 2) * (LW : ℝ) * CentralSelberg.singular d := by
            field_simp [hlogLWpos.ne', hθ0.ne']; ring
        _ ≤ (16456 / θ ^ 2) * (3 * h) * CentralSelberg.singular d := by
            gcongr
        _ ≤ (50000 / θ ^ 2) * h * CentralSelberg.singular d := by
            have hfac : 0 ≤ h * CentralSelberg.singular d / θ ^ 2 := by positivity
            have hL1 : (16456 / θ ^ 2) * (3 * h) * CentralSelberg.singular d =
                49368 * (h * CentralSelberg.singular d / θ ^ 2) := by ring
            have hR1 : (50000 / θ ^ 2) * h * CentralSelberg.singular d =
                50000 * (h * CentralSelberg.singular d / θ ^ 2) := by ring
            linarith
    · have hzero : ∀ k ∈ W, (if k + d ∈ W then w (k + d) * w k else 0) = 0 := by
        intro k hk
        split_ifs with hkd
        · have hkgt2 : 2 < k := lt_of_lt_of_le haW_gt2 (Finset.mem_Ico.mp hk).1
          by_cases hpk : Nat.Prime k
          · have hkodd : ¬ 2 ∣ k := by
              intro h2k
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpk).mp h2k
              omega
            have h2kd : 2 ∣ k + d := by omega
            have hnp : ¬ Nat.Prime (k + d) := by
              intro hpkd
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpkd).mp h2kd
              omega
            simp [w, hnp]
          · simp [w, hpk]
        · rfl
      rw [Finset.sum_eq_zero hzero]
      have := CentralSelberg.singular_one_le d
      positivity
  have hsum_pos : 2 * ∑ d ∈ Finset.Icc 1 LW, (rW (d : ℤ)) ^ 2 ≤
      2 * ((50000 / θ ^ 2) ^ 2 * h ^ 2) * (Real.exp 18 * (3 * h)) := by
    calc
      2 * ∑ d ∈ Finset.Icc 1 LW, (rW (d : ℤ)) ^ 2
        ≤ 2 * ∑ d ∈ Finset.Icc 1 LW, ((50000 / θ ^ 2) * h * CentralSelberg.singular d) ^ 2 := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun d hd => pow_le_pow_left₀ (hrWd d hd).1 (hrWd d hd).2 2) (by norm_num)
      _ = 2 * ((50000 / θ ^ 2) ^ 2 * h ^ 2) * ∑ d ∈ Finset.Icc 1 LW, (CentralSelberg.singular d) ^ 2 := by
          rw [mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ 2 * ((50000 / θ ^ 2) ^ 2 * h ^ 2) * (Real.exp 18 * (LW : ℝ)) := by
          gcongr
          exact sum_Icc_one_singular_sq_le LW
      _ ≤ 2 * ((50000 / θ ^ 2) ^ 2 * h ^ 2) * (Real.exp 18 * (3 * h)) := by
          gcongr
  dsimp [C_W]
  have hpow3 : 0 ≤ h ^ 3 := by positivity
  have hθ2 : 0 < θ ^ 2 := sq_pos_of_pos hθ0
  have he18 : 0 < Real.exp 18 := Real.exp_pos 18
  have hconst : (1200 / θ ^ 2) ^ 2 + 6 * (50000 / θ ^ 2) ^ 2 * Real.exp 18 ≤
      (200000 / θ ^ 2) ^ 2 * (Real.exp 18 + 2) := by
    have h1 : (1200 / θ ^ 2) ^ 2 ≤ (200000 / θ ^ 2) ^ 2 := by
      gcongr; norm_num
    have h2 : 6 * (50000 / θ ^ 2) ^ 2 ≤ (200000 / θ ^ 2) ^ 2 := by
      have : (6 : ℝ) * 50000 ^ 2 ≤ 200000 ^ 2 := by norm_num
      rw [div_pow, div_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right this (by positivity)
    nlinarith
  calc
    (rW 0) ^ 2 + 2 * ∑ d ∈ Finset.Icc 1 LW, (rW (d : ℤ)) ^ 2
      ≤ (1200 / θ ^ 2) ^ 2 * h ^ 3 + 2 * ((50000 / θ ^ 2) ^ 2 * h ^ 2) * (Real.exp 18 * (3 * h)) := by
        exact add_le_add hrW0_sq hsum_pos
    _ = ((1200 / θ ^ 2) ^ 2 + 6 * (50000 / θ ^ 2) ^ 2 * Real.exp 18) * h ^ 3 := by ring
    _ ≤ (200000 / θ ^ 2) ^ 2 * (Real.exp 18 + 2) * h ^ 3 := by gcongr

end
end KcDev.IntervalSieve
