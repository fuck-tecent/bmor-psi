import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropEnv

/-!
# Dropped-Region Model Upper Bounds (Part 1: U1, U2, U7, U8, U34, U5, U9)

Proves upper bounds on `droppedD1`, `droppedD2`, `droppedD7`, `droppedD8`, `droppedD34`,
`droppedD5`, and `droppedD9` at `maynardDecimalCutoffs X` from `DropEnv X η`, matching
`DropCert.totalU1`, `totalU2`, `totalU7`, `totalU8`, `totalU34`, `totalU5`, `totalU9`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators Topology
open Finset Filter

section DecimalCutoffs

/-- Base-10 Maynard cutoffs at `θ₁ = 3601 / 10000`, `θ₂ = 4249 / 10000` for `X ≥ 2 ^ 40`. -/
noncomputable def maynardDecimalCutoffs (X : ℕ) (hX : 2 ^ 40 ≤ X) : HarmanCutoffs :=
  maynardParamCutoffs (3601 / 10000) (4249 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    X (by omega)
    (by
      have hbase : ((2 : ℝ) ^ (40 : ℕ)) ≤ (X : ℝ) := by exact_mod_cast hX
      have h1 : (2 : ℝ) ≤ ((2 : ℝ) ^ (40 : ℕ)) ^ ((4249 : ℝ) / 10000 - 3601 / 10000) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hexp : (1 : ℝ) ≤ (40 : ℝ) * ((4249 : ℝ) / 10000 - 3601 / 10000) := by norm_num
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ ((40 : ℝ) * ((4249 : ℝ) / 10000 - 3601 / 10000)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      have h2 : ((2 : ℝ) ^ (40 : ℕ)) ^ ((4249 : ℝ) / 10000 - 3601 / 10000) ≤
          (X : ℝ) ^ ((4249 : ℝ) / 10000 - 3601 / 10000) :=
        Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      linarith)
    (by
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have hbase : ((2 : ℝ) ^ (40 : ℕ)) ≤ (X : ℝ) := by exact_mod_cast hX
      have hfac : (8 : ℝ) ≤ (X : ℝ) ^ ((751 : ℝ) / 10000) := by
        have h1 : (8 : ℝ) ≤ ((2 : ℝ) ^ (40 : ℕ)) ^ ((751 : ℝ) / 10000) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          have hexp : (3 : ℝ) ≤ (40 : ℝ) * ((751 : ℝ) / 10000) := by norm_num
          calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ ((40 : ℝ) * ((751 : ℝ) / 10000)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        exact le_trans h1 (Real.rpow_le_rpow (by positivity) hbase (by norm_num))
      have hsq_ge : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      have hsq_le : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) (by positivity), sq]
        exact_mod_cast Nat.sqrt_le X
      have hprod : (X : ℝ) ^ ((1 : ℝ) - 4249 / 10000) =
          (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((751 : ℝ) / 10000) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      nlinarith)

lemma maynardDecimalCutoffs_X (X : ℕ) (hX : 2 ^ 40 ≤ X) :
    (maynardDecimalCutoffs X hX).X = X := rfl

lemma maynardDecimalCutoffs_z1 (X : ℕ) (hX : 2 ^ 40 ≤ X) :
    (maynardDecimalCutoffs X hX).z₁ = natPowX X DropCert.GAP := by
  unfold maynardDecimalCutoffs maynardParamCutoffs natPowX DropCert.GAP DropCert.C
  congr 2; norm_num

lemma maynardDecimalCutoffs_z2 (X : ℕ) (hX : 2 ^ 40 ≤ X) :
    (maynardDecimalCutoffs X hX).z₂ = natPowX X DropCert.TH1 := by
  unfold maynardDecimalCutoffs maynardParamCutoffs natPowX DropCert.TH1 DropCert.C
  congr 2; norm_num

lemma maynardDecimalCutoffs_z3 (X : ℕ) (hX : 2 ^ 40 ≤ X) :
    (maynardDecimalCutoffs X hX).z₃ = natPowX X DropCert.TH2 := by
  unfold maynardDecimalCutoffs maynardParamCutoffs natPowX DropCert.TH2 DropCert.C
  congr 2; norm_num

lemma maynardDecimalCutoffs_z4 (X : ℕ) (hX : 2 ^ 40 ≤ X) :
    (maynardDecimalCutoffs X hX).z₄ = natPowX X (DropCert.C / 2) + 1 := by
  unfold maynardDecimalCutoffs maynardParamCutoffs natPowX
  dsimp only
  congr 1
  have hhalf : ((DropCert.C / 2 : ℕ) : ℝ) / (DropCert.C : ℝ) = (1 : ℝ) / 2 := by
    unfold DropCert.C; norm_num
  rw [hhalf, ← Real.sqrt_eq_rpow]
  symm
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg _)]
  constructor
  · rw [Real.le_sqrt (by positivity) (by positivity), sq]
    exact_mod_cast Nat.sqrt_le X
  · rw [Real.sqrt_lt' (by positivity), sq]
    have := Nat.lt_succ_sqrt X
    exact_mod_cast (by nlinarith : X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1))

lemma maynardDecimalCutoffs_z5 (X : ℕ) (hX : 2 ^ 40 ≤ X) :
    (maynardDecimalCutoffs X hX).z₅ = natPowX X DropCert.Z5 := by
  unfold maynardDecimalCutoffs maynardParamCutoffs natPowX DropCert.Z5 DropCert.C
  congr 2; norm_num

lemma maynardDecimalCutoffs_z6 (X : ℕ) (hX : 2 ^ 40 ≤ X) :
    (maynardDecimalCutoffs X hX).z₆ = natPowX X DropCert.Z6 := by
  unfold maynardDecimalCutoffs maynardParamCutoffs natPowX DropCert.Z6 DropCert.C
  congr 2; norm_num

end DecimalCutoffs

section ElementaryTailHelpers

/-- Trivial upper bound `siftSum oneWeight X d z ≤ X / d` for `1 ≤ d`. -/
lemma siftSum_oneWeight_le_div {X d z : ℕ} (hd : 1 ≤ d) :
    siftSum oneWeight X d z ≤ (X : ℝ) / (d : ℝ) := by
  rw [siftSum_oneWeight]
  have hsub : siftSet X d z ⊆ Finset.Icc 1 (X / d) := by
    intro n hn
    rcases mem_siftSet.mp hn with ⟨h1, _, hdn, _⟩
    have hle : n ≤ X / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
    exact Finset.mem_Icc.mpr ⟨h1, hle⟩
  have hcard : (siftSet X d z).card ≤ X / d := by
    calc (siftSet X d z).card ≤ (Finset.Icc 1 (X / d)).card := Finset.card_le_card hsub
      _ = X / d := by simp
  have hdiv : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hd)]
    exact_mod_cast Nat.div_mul_le_self X d
  exact le_trans (by exact_mod_cast hcard) hdiv

/-- Harmonic sum bound `∑_{n=1}^X 1/n ≤ 2 * log X` for `X ≥ 10000`. -/
lemma sum_inv_Icc_le {X : ℕ} (hX : 10000 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) ≤ 2 * Real.log (X : ℝ) := by
  have hharm : ∀ m : ℕ, 1 ≤ m →
      ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; simp
      · have hk1 : 1 ≤ k := by omega
        have hstep : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hstep, Finset.sum_insert (by simp)]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ))
          rw [Real.log_div hk_pos.ne' (by positivity)] at h1
          have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
            push_cast; field_simp; ring
          linarith
        linarith [ih hk1]
  have h1 := hharm X (by omega)
  have hlogX : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have h2 : Real.exp 1 ≤ (X : ℝ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hX3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 3 ≤ X)
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) h2
  linarith

/-- Any `1 ≤ m ≤ X` has `m.primeFactors.card ≤ 2 * log X` for `X ≥ 10000`. -/
lemma card_primeFactors_le_two_log {X m : ℕ} (hX : 10000 ≤ X) (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    (m.primeFactors.card : ℝ) ≤ 2 * Real.log (X : ℝ) := by
  have h2pow : 2 ^ m.primeFactors.card ≤ m := by
    have h1 : ∏ p ∈ m.primeFactors, 2 ≤ ∏ p ∈ m.primeFactors, p :=
      Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    rw [Finset.prod_const] at h1
    exact le_trans h1 (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m))
  have hle : (2 : ℝ) ^ m.primeFactors.card ≤ (X : ℝ) := by
    exact_mod_cast le_trans h2pow hmX
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at hlog
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9 |> le_of_lt
  have hnn : (0 : ℝ) ≤ (m.primeFactors.card : ℝ) := Nat.cast_nonneg _
  nlinarith only [hlog, hlog2, hnn]

/-- Any `S ⊆ Finset.Icc 1 X` satisfies `∑ p ∈ S, 1/p ≤ 2 * log X`. -/
lemma sum_inv_subset_Icc_le {X : ℕ} (hX : 10000 ≤ X) {S : Finset ℕ} (hS : ∀ p ∈ S, 1 ≤ p ∧ p ≤ X) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (X : ℝ) := by
  have hsub : S ⊆ Finset.Icc 1 X := fun p hp => Finset.mem_Icc.mpr (hS p hp)
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (sum_inv_Icc_le hX)

/-- Single-point `q = q₀` (with `q₀ ≥ natPowX X GAP`) tail bound for a 1-variable outer prime sum. -/
lemma tail_1var_point_le {X : ℕ} {η : ℝ} (env : DropEnv X η) {q₀ : ℕ}
    (hq₀ : natPowX X DropCert.GAP ≤ q₀) {S : Finset ℕ} (hS : ∀ p ∈ S, 1 ≤ p ∧ p ≤ X)
    (z : ℕ → ℕ) :
    ∑ p ∈ S, siftSum oneWeight X (p * q₀) (z p) ≤ η * (X : ℝ) / Real.log (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by have := env.hX; omega : 0 < X)
  have hlogX : 1 ≤ 2 * Real.log (X : ℝ) := by
    have h1 := env.hlogX; have h2 := env.hη; have h3 := env.hη_small
    have : (10000 : ℝ) / η ≥ 10000000 := by
      rw [ge_iff_le, le_div_iff₀ h2]; nlinarith only [h2, h3]
    linarith
  have hgap_pos : 0 < natPowX X DropCert.GAP := by
    by_contra h0
    have h0' : natPowX X DropCert.GAP = 0 := by omega
    have hlt := rpow_lt_natPowX_succ X DropCert.GAP
    rw [h0'] at hlt
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ ((DropCert.GAP : ℝ) / (DropCert.C : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast (by have := env.hX; omega : 1 ≤ X)) (by positivity)
    linarith
  have hq₀_pos : 1 ≤ q₀ := by omega
  have h1 : ∑ p ∈ S, siftSum oneWeight X (p * q₀) (z p) ≤
      ((X : ℝ) / (q₀ : ℝ)) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp1 := (hS p hp).1
    have hle := siftSum_oneWeight_le_div (X := X) (d := p * q₀) (z := z p) (Nat.mul_pos hp1 hq₀_pos)
    have heq : (X : ℝ) / ((p * q₀ : ℕ) : ℝ) = ((X : ℝ) / (q₀ : ℝ)) * ((1 : ℝ) / (p : ℝ)) := by
      push_cast; ring
    linarith
  have h2 : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ (2 * Real.log (X : ℝ)) ^ 3 := by
    have hsum := sum_inv_subset_Icc_le env.hX hS
    have hsq : 1 ≤ (2 * Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogX]
    have hcub : 2 * Real.log (X : ℝ) ≤ (2 * Real.log (X : ℝ)) ^ 3 := by nlinarith only [hlogX, hsq]
    linarith
  have h3 : (X : ℝ) / (q₀ : ℝ) ≤ (X : ℝ) / (natPowX X DropCert.GAP : ℝ) :=
    div_le_div_of_nonneg_left hX_pos.le (by exact_mod_cast hgap_pos) (by exact_mod_cast hq₀)
  have h4 := mul_le_mul h3 h2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  exact le_trans h1 (le_trans h4 env.hz1_tail)

/-- Peeling one outer `primeIoc (natPowX X a0) (natPowX X a1)` variable into `mulV (logUbN a0 a1) B`. -/
lemma peel_primeIoc_mulV {X a0 a1 B : ℕ} {η c : ℝ} (env : DropEnv X η)
    (ha0 : DropCert.GAP ≤ a0) (hlt : a0 < a1) (ha1 : a1 ≤ DropCert.C) (hc : 0 ≤ c)
    {f : ℕ → ℝ}
    (hf : ∀ p ∈ primeIoc (natPowX X a0) (natPowX X a1),
      f p ≤ c * ((X : ℝ) / ((p : ℝ) * Real.log (X : ℝ))) * ((B : ℝ) / (DropCert.V : ℝ))) :
    ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1), f p ≤
      c * (1 + η) * ((X : ℝ) / Real.log (X : ℝ)) *
        ((DropCert.mulV (DropCert.logUbN a0 a1) B : ℝ) / (DropCert.V : ℝ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by have := env.hX; omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by have := env.hη; positivity) env.hlogX
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have h1 : ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1), f p ≤
      (c * ((X : ℝ) / Real.log (X : ℝ)) * ((B : ℝ) / (DropCert.V : ℝ))) *
        ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1), (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_le := hf p hp
    have heq : c * ((X : ℝ) / ((p : ℝ) * Real.log (X : ℝ))) * ((B : ℝ) / (DropCert.V : ℝ)) =
        (c * ((X : ℝ) / Real.log (X : ℝ)) * ((B : ℝ) / (DropCert.V : ℝ))) * ((1 : ℝ) / (p : ℝ)) := by
      ring
    linarith
  have h2 := env.hprime_inv a0 a1 ha0 hlt ha1
  have h3 := mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ c * ((X : ℝ) / Real.log (X : ℝ)) * ((B : ℝ) / (DropCert.V : ℝ)))
  have h4 := mulV_ge (DropCert.logUbN a0 a1) B
  have h5 : ((B : ℝ) / (DropCert.V : ℝ)) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) ≤
      (DropCert.mulV (DropCert.logUbN a0 a1) B : ℝ) / (DropCert.V : ℝ) := by
    rw [mul_comm]; exact h4
  have h6 := mul_le_mul_of_nonneg_left h5
    (by have := env.hη; positivity : 0 ≤ c * (1 + η) * ((X : ℝ) / Real.log (X : ℝ)))
  have heq : (c * ((X : ℝ) / Real.log (X : ℝ)) * ((B : ℝ) / (DropCert.V : ℝ))) *
        ((1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) =
      c * (1 + η) * ((X : ℝ) / Real.log (X : ℝ)) *
        (((B : ℝ) / (DropCert.V : ℝ)) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) := by
    ring
  linarith

/-- Splitting `primeIco (natPowX X blo) (natPowX X bhi + 1)` into `primeIoc` plus the single point `natPowX X blo`. -/
lemma sum_filter_le_primeIoc_add_point {X lo hi : ℕ} {P : ℕ → Prop} [DecidablePred P]
    {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ (primeIco (natPowX X lo) (natPowX X hi + 1)).filter P, f q ≤
      ∑ q ∈ (primeIoc (natPowX X lo) (natPowX X hi)).filter P, f q +
        (if P (natPowX X lo) then f (natPowX X lo) else 0) := by
  have hsub : (primeIco (natPowX X lo) (natPowX X hi + 1)).filter P ⊆
      insert (natPowX X lo) ((primeIoc (natPowX X lo) (natPowX X hi)).filter P) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_ico, hPq⟩
    rcases Finset.mem_filter.mp hq_ico with ⟨hIco, hpr⟩
    rcases Finset.mem_Ico.mp hIco with ⟨hge, hlt⟩
    rw [Finset.mem_insert]
    by_cases heq : q = natPowX X lo
    · exact Or.inl heq
    · exact Or.inr (Finset.mem_filter.mpr ⟨mem_primeIoc.mpr ⟨by omega, by omega, hpr⟩, hPq⟩)
  by_cases hP0 : P (natPowX X lo)
  · simp only [hP0, ↓reduceIte]
    have hnot : natPowX X lo ∉ (primeIoc (natPowX X lo) (natPowX X hi)).filter P := by
      simp [mem_primeIoc]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hf q)
    rw [Finset.sum_insert hnot] at h1
    linarith
  · simp only [hP0, ↓reduceIte, add_zero]
    have hsub' : (primeIco (natPowX X lo) (natPowX X hi + 1)).filter P ⊆
        (primeIoc (natPowX X lo) (natPowX X hi)).filter P := by
      intro q hq
      have hm := hsub hq
      rw [Finset.mem_insert] at hm
      rcases hm with rfl | h'
      · exact absurd (Finset.mem_filter.mp hq).2 hP0
      · exact h'
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun q _ _ => hf q)

/-- Integer product bound: `natPowX X a ≤ q` when `natPowX X (a + b) ≤ p * q` and `p ≤ natPowX X b`. -/
lemma natPowX_le_of_mul_ge_natPowX {X a b p q : ℕ} (hX : 1 ≤ X) (hp : p ≤ natPowX X b)
    (hp_pos : 0 < p) (hmul : natPowX X (a + b) ≤ p * q) :
    natPowX X a ≤ q := by
  by_contra hlt
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hq : q + 1 ≤ natPowX X a := by omega
  have hqr : ((q + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((a : ℝ) / (DropCert.C : ℝ)) :=
    le_trans (by exact_mod_cast hq) (natPowX_le_rpow X a)
  have hpr : (p : ℝ) ≤ (X : ℝ) ^ ((b : ℝ) / (DropCert.C : ℝ)) := le_rpow_of_le_natPowX hp
  have h1 : ((q + 1 : ℕ) : ℝ) * (p : ℝ) ≤ (X : ℝ) ^ (((a + b : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
    have hm := mul_le_mul hqr hpr (by positivity) (by positivity)
    rw [← Real.rpow_add hX_pos] at hm
    have heq : (a : ℝ) / (DropCert.C : ℝ) + (b : ℝ) / (DropCert.C : ℝ) =
        ((a + b : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
    rwa [heq] at hm
  have hnat : (q + 1) * p ≤ natPowX X (a + b) := by
    unfold natPowX
    exact Nat.le_floor (by exact_mod_cast h1)
  have hlt2 : p * q < (q + 1) * p := by nlinarith
  omega

/-- Integer cube/square bound: `natPowX X a ≤ q` when `natPowX X (2 * a + b) ≤ p * q * q` and `p ≤ natPowX X b`. -/
lemma natPowX_le_of_mul_sq_ge_natPowX {X a b p q : ℕ} (hX : 1 ≤ X) (hp : p ≤ natPowX X b)
    (hmul : natPowX X (2 * a + b) ≤ p * q * q) :
    natPowX X a ≤ q := by
  by_contra hlt
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hq : q + 1 ≤ natPowX X a := by omega
  have hqr : ((q + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((a : ℝ) / (DropCert.C : ℝ)) :=
    le_trans (by exact_mod_cast hq) (natPowX_le_rpow X a)
  have hpr : (p : ℝ) ≤ (X : ℝ) ^ ((b : ℝ) / (DropCert.C : ℝ)) := le_rpow_of_le_natPowX hp
  have h1 : (p : ℝ) * ((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) ≤
      (X : ℝ) ^ (((2 * a + b : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
    have hm := mul_le_mul (mul_le_mul hpr hqr (by positivity) (by positivity)) hqr
      (by positivity) (by positivity)
    rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
    have heq : (b : ℝ) / (DropCert.C : ℝ) + (a : ℝ) / (DropCert.C : ℝ) + (a : ℝ) / (DropCert.C : ℝ) =
        ((2 * a + b : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
    rwa [heq] at hm
  have hnat : p * (q + 1) * (q + 1) ≤ natPowX X (2 * a + b) := by
    unfold natPowX
    exact Nat.le_floor (by exact_mod_cast h1)
  have hp0 : 1 ≤ p := by
    by_contra hp0'
    have : p = 0 := by omega
    subst this; simp at hmul
    have hfl : 1 ≤ natPowX X (2 * a + b) := by
      unfold natPowX
      exact Nat.le_floor (by push_cast; exact Real.one_le_rpow (by exact_mod_cast hX) (by positivity))
    omega
  nlinarith

/-- Upper bound `q ≤ natPowX X ((C - a0 + 1) / 2)` when `natPowX X a0 < p` and `p * q * q < X`. -/
lemma le_natPowX_half_of_mul_sq_lt {X a0 p q : ℕ} (hX : 1 ≤ X) (ha0 : a0 ≤ DropCert.C)
    (hp : natPowX X a0 < p) (hlt : p * q * q < X) :
    q ≤ natPowX X ((DropCert.C - a0 + 1) / 2) := by
  by_contra hgt
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hq : (X : ℝ) ^ ((((DropCert.C - a0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ)) < (q : ℝ) :=
    rpow_lt_of_natPowX_lt (by omega)
  have hp' : (X : ℝ) ^ ((a0 : ℝ) / (DropCert.C : ℝ)) < (p : ℝ) := rpow_lt_of_natPowX_lt hp
  have hm := mul_lt_mul'' (mul_lt_mul'' hp' hq (by positivity) (by positivity)) hq
    (by positivity) (by positivity)
  rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
  have hexp : (1 : ℝ) ≤ (a0 : ℝ) / (DropCert.C : ℝ) +
      ((((DropCert.C - a0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ)) +
      ((((DropCert.C - a0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
    have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
    rw [← add_div, ← add_div, one_le_div hC_pos]
    have hnat : DropCert.C ≤ a0 + (DropCert.C - a0 + 1) / 2 + (DropCert.C - a0 + 1) / 2 := by omega
    have hr : (DropCert.C : ℝ) ≤ ((a0 + (DropCert.C - a0 + 1) / 2 + (DropCert.C - a0 + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hr; linarith
  have hX_le : (X : ℝ) ≤ (X : ℝ) ^ ((a0 : ℝ) / (DropCert.C : ℝ) +
      ((((DropCert.C - a0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ)) +
      ((((DropCert.C - a0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ))) := by
    conv_lhs => rw [← Real.rpow_one (X : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hexp
  have hlt_r : (p : ℝ) * (q : ℝ) * (q : ℝ) < (X : ℝ) := by exact_mod_cast hlt
  linarith

/-- Upper bound `q ≤ natPowX X (b - a0)` when `natPowX X a0 < p` and `p * q < natPowX X b` (or `< X`). -/
lemma le_natPowX_sub_of_mul_lt_natPowX {X a0 b p q : ℕ} (hX : 1 ≤ X) (ha0 : a0 ≤ b)
    (hp : natPowX X a0 < p) (hlt : p * q < natPowX X b) :
    q ≤ natPowX X (b - a0) := by
  by_contra hgt
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hq : (X : ℝ) ^ (((b - a0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < (q : ℝ) :=
    rpow_lt_of_natPowX_lt (by omega)
  have hp' : (X : ℝ) ^ ((a0 : ℝ) / (DropCert.C : ℝ)) < (p : ℝ) := rpow_lt_of_natPowX_lt hp
  have hm := mul_lt_mul'' hp' hq (by positivity) (by positivity)
  rw [← Real.rpow_add hX_pos] at hm
  have heq : (a0 : ℝ) / (DropCert.C : ℝ) + ((b - a0 : ℕ) : ℝ) / (DropCert.C : ℝ) =
      (b : ℝ) / (DropCert.C : ℝ) := by
    rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le ha0]
  rw [heq] at hm
  have hfl := natPowX_le_rpow X b
  have hlt_r : (p : ℝ) * (q : ℝ) < (natPowX X b : ℝ) := by exact_mod_cast hlt
  linarith

/-- Upper bound `q ≤ natPowX X ((b - a0 + 1) / 2)` when `natPowX X a0 < p` and `p * q * q < natPowX X b`. -/
lemma le_natPowX_half_sub_of_mul_sq_lt_natPowX {X a0 b p q : ℕ} (hX : 1 ≤ X) (ha0 : a0 ≤ b)
    (hp : natPowX X a0 < p) (hlt : p * q * q < natPowX X b) :
    q ≤ natPowX X ((b - a0 + 1) / 2) := by
  by_contra hgt
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hq : (X : ℝ) ^ ((((b - a0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ)) < (q : ℝ) :=
    rpow_lt_of_natPowX_lt (by omega)
  have hp' : (X : ℝ) ^ ((a0 : ℝ) / (DropCert.C : ℝ)) < (p : ℝ) := rpow_lt_of_natPowX_lt hp
  have hm := mul_lt_mul'' (mul_lt_mul'' hp' hq (by positivity) (by positivity)) hq
    (by positivity) (by positivity)
  rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
  have hexp : (b : ℝ) / (DropCert.C : ℝ) ≤ (a0 : ℝ) / (DropCert.C : ℝ) +
      ((((b - a0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ)) +
      ((((b - a0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
    have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hC_pos.le
    have hnat : b ≤ a0 + (b - a0 + 1) / 2 + (b - a0 + 1) / 2 := by omega
    have hr : (b : ℝ) ≤ ((a0 + (b - a0 + 1) / 2 + (b - a0 + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hr; linarith
  have hb_le := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX : (1 : ℝ) ≤ (X : ℝ)) hexp
  have hfl := natPowX_le_rpow X b
  have hlt_r : (p : ℝ) * (q : ℝ) * (q : ℝ) < (natPowX X b : ℝ) := by exact_mod_cast hlt
  linarith

/-- Grid-interval partitioning for `lastFac`: sums `siftSum oneWeight X (d * p) p` over
`p ∈ primeIoc (natPowX X blo) (natPowX X bhi)` with `d * p * p < X` via `n` uniform subintervals. -/
lemma sum_grid_lastFac_le {X d d0 d1 blo bhi n : ℕ} {η : ℝ} (env : DropEnv X η)
    (hn : 0 < n) (hblo_gap : DropCert.GAP ≤ blo) (hbhi_C : bhi ≤ DropCert.C) (hblt : blo < bhi)
    (hd0 : (X : ℝ) ^ ((d0 : ℝ) / (DropCert.C : ℝ)) < (d : ℝ))
    (hd1 : (d : ℝ) ≤ (X : ℝ) ^ ((d1 : ℝ) / (DropCert.C : ℝ))) :
    ∑ p ∈ (primeIoc (natPowX X blo) (natPowX X bhi)).filter (fun p => d * p * p < X),
        siftSum oneWeight X (d * p) p ≤
      (1 + η) ^ 2 * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) *
        (((∑ i ∈ Finset.range n,
          DropCert.lastFacN (DropCert.gridPt blo bhi n i) (DropCert.gridPt blo bhi n (i + 1))
            (d0 + DropCert.gridPt blo bhi n i) (d1 + DropCert.gridPt blo bhi n (i + 1))) : ℕ) : ℝ) /
          (DropCert.V : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by have := env.hX; omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by have := env.hη; positivity) env.hlogX
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_trans (Real.rpow_pos_of_pos hX_pos _) hd0
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  let f : ℕ → ℝ := fun p => if d * p * p < X then siftSum oneWeight X (d * p) p else 0
  have hf_nn : ∀ p, 0 ≤ f p := fun p => by
    dsimp [f]; split_ifs
    · exact siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X (d * p) p
    · exact le_refl 0
  have hfilt : ∑ p ∈ (primeIoc (natPowX X blo) (natPowX X bhi)).filter (fun p => d * p * p < X),
        siftSum oneWeight X (d * p) p =
      ∑ p ∈ primeIoc (natPowX X blo) (natPowX X bhi), f p := by
    rw [Finset.sum_filter]
  rw [hfilt]
  have hpart := sum_primeIoc_partition (X := X) (n := n) (pt := DropCert.gridPt blo bhi n)
    (fun i _ => gridPt_mono hblt.le (Nat.le_succ i)) f hf_nn
  rw [gridPt_zero hn, gridPt_self] at hpart
  have hstep : ∀ i ∈ Finset.range n,
      ∑ p ∈ primeIoc (natPowX X (DropCert.gridPt blo bhi n i))
          (natPowX X (DropCert.gridPt blo bhi n (i + 1))), f p ≤
        (1 + η) ^ 2 * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) *
          ((DropCert.lastFacN (DropCert.gridPt blo bhi n i) (DropCert.gridPt blo bhi n (i + 1))
            (d0 + DropCert.gridPt blo bhi n i) (d1 + DropCert.gridPt blo bhi n (i + 1)) : ℝ) /
            (DropCert.V : ℝ)) := by
    intro i _
    let b0 := DropCert.gridPt blo bhi n i
    let b1 := DropCert.gridPt blo bhi n (i + 1)
    by_cases hlt : b0 < b1
    · rw [← Finset.sum_filter]
      exact env.hlastFac d d0 d1 b0 b1
        (le_trans hblo_gap (gridPt_ge_lo hblt.le)) hlt
        (le_trans (gridPt_le_hi hblt.le) hbhi_C) hd0 hd1
    · have hge : b1 ≤ b0 := by omega
      rw [primeIoc_empty_of_ge (natPowX_mono (by have := env.hX; omega) hge), Finset.sum_empty]
      have := env.hη; positivity
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum] at hsum
  have heq : (1 + η) ^ 2 * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) *
        (∑ i ∈ Finset.range n,
          (DropCert.lastFacN (DropCert.gridPt blo bhi n i) (DropCert.gridPt blo bhi n (i + 1))
            (d0 + DropCert.gridPt blo bhi n i) (d1 + DropCert.gridPt blo bhi n (i + 1)) : ℝ) /
            (DropCert.V : ℝ)) =
      (1 + η) ^ 2 * ((X : ℝ) / ((d : ℝ) * Real.log (X : ℝ))) *
        (((∑ i ∈ Finset.range n,
          DropCert.lastFacN (DropCert.gridPt blo bhi n i) (DropCert.gridPt blo bhi n (i + 1))
            (d0 + DropCert.gridPt blo bhi n i) (d1 + DropCert.gridPt blo bhi n (i + 1))) : ℕ) : ℝ) /
          (DropCert.V : ℝ) := by
    rw [← Finset.sum_div, ← Nat.cast_sum]; ring
  linarith

end ElementaryTailHelpers

section TwoDimRegions

/-- Generic 2D `lastFac` region bound matching `cellU1`, `cellU7`, `cellU8`. -/
private lemma bound_2d_lastFac_region {X aLo aHi nA nB : ℕ} {η : ℝ} (env : DropEnv X η)
    (hnA : 0 < nA) (hnB : 0 < nB)
    (haLo_gap : DropCert.GAP ≤ aLo) (haHi_C : aHi ≤ DropCert.C) (haLt : aLo < aHi)
    (bloFn bhiFn : ℕ → ℕ → ℕ)
    (hblo_gap : ∀ a0 a1, DropCert.GAP ≤ bloFn a0 a1)
    (hbhi_C : ∀ a0 a1, a1 ≤ DropCert.C → bhiFn a0 a1 ≤ DropCert.C)
    (S : Finset (ℕ × ℕ))
    (hS_sub : ∀ x ∈ S, x.1 ∈ primeIoc (natPowX X aLo) (natPowX X aHi) ∧
      x.2.Prime ∧ x.1 * x.2 * x.2 < X ∧
      ∀ a0 a1, aLo ≤ a0 → a1 ≤ aHi →
        x.1 ∈ primeIoc (natPowX X a0) (natPowX X a1) →
        natPowX X (bloFn a0 a1) ≤ x.2 ∧ x.2 ≤ natPowX X (bhiFn a0 a1)) :
    ∑ x ∈ S, siftSum oneWeight X (x.1 * x.2) x.2 ≤
      (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) *
        (((∑ ia ∈ Finset.range nA,
            let a0 := DropCert.gridPt aLo aHi nA ia
            let a1 := DropCert.gridPt aLo aHi nA (ia + 1)
            let blo := bloFn a0 a1
            let bhi := bhiFn a0 a1
            if blo < bhi then
              ∑ ib ∈ Finset.range nB,
                let b0 := DropCert.gridPt blo bhi nB ib
                let b1 := DropCert.gridPt blo bhi nB (ib + 1)
                DropCert.mulV (DropCert.logUbN a0 a1)
                  (DropCert.lastFacN b0 b1 (a0 + b0) (a1 + b1))
            else 0) : ℕ) : ℝ) / (DropCert.V : ℝ) +
      (nA : ℝ) * (η * (X : ℝ) / Real.log (X : ℝ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by have := env.hX; omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by have := env.hη; positivity) env.hlogX
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  -- Group `S` by `x.1 = p`
  let fP : ℕ → ℝ := fun p =>
    ∑ q ∈ (S.filter (fun x => x.1 = p)).image Prod.snd, siftSum oneWeight X (p * q) q
  have hgroup : ∑ x ∈ S, siftSum oneWeight X (x.1 * x.2) x.2 =
      ∑ p ∈ primeIoc (natPowX X aLo) (natPowX X aHi), fP p := by
    have h1 : ∑ x ∈ S, siftSum oneWeight X (x.1 * x.2) x.2 =
        ∑ p ∈ primeIoc (natPowX X aLo) (natPowX X aHi),
          ∑ x ∈ S.filter (fun x => x.1 = p), siftSum oneWeight X (x.1 * x.2) x.2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => (hS_sub x hx).1)]
    rw [h1]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [fP]
    symm
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    · intro a ha b hb hab
      have ha1 := (Finset.mem_filter.mp ha).2
      have hb1 := (Finset.mem_filter.mp hb).2
      exact Prod.ext (ha1.trans hb1.symm) hab
  rw [hgroup]
  have hfP_nn : ∀ p, 0 ≤ fP p := fun p =>
    Finset.sum_nonneg fun q _ => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X (p * q) q
  have hpart := sum_primeIoc_partition (X := X) (n := nA) (pt := DropCert.gridPt aLo aHi nA)
    (fun i _ => gridPt_mono haLt.le (Nat.le_succ i)) fP hfP_nn
  rw [gridPt_zero hnA, gridPt_self] at hpart
  have hcell : ∀ ia ∈ Finset.range nA,
      ∑ p ∈ primeIoc (natPowX X (DropCert.gridPt aLo aHi nA ia))
          (natPowX X (DropCert.gridPt aLo aHi nA (ia + 1))), fP p ≤
        (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) *
          (((let a0 := DropCert.gridPt aLo aHi nA ia
             let a1 := DropCert.gridPt aLo aHi nA (ia + 1)
             let blo := bloFn a0 a1
             let bhi := bhiFn a0 a1
             if blo < bhi then
               ∑ ib ∈ Finset.range nB,
                 let b0 := DropCert.gridPt blo bhi nB ib
                 let b1 := DropCert.gridPt blo bhi nB (ib + 1)
                 DropCert.mulV (DropCert.logUbN a0 a1)
                   (DropCert.lastFacN b0 b1 (a0 + b0) (a1 + b1))
             else 0) : ℕ) : ℝ) / (DropCert.V : ℝ) +
        η * (X : ℝ) / Real.log (X : ℝ) := by
    intro ia _
    let a0 := DropCert.gridPt aLo aHi nA ia
    let a1 := DropCert.gridPt aLo aHi nA (ia + 1)
    let blo := bloFn a0 a1
    let bhi := bhiFn a0 a1
    have ha0_ge : aLo ≤ a0 := gridPt_ge_lo haLt.le
    have ha1_le : a1 ≤ aHi := gridPt_le_hi haLt.le
    by_cases ha_lt : a0 < a1
    · have hpt_bound : ∀ p ∈ primeIoc (natPowX X a0) (natPowX X a1),
          fP p ≤
            (∑ q ∈ (primeIoc (natPowX X blo) (natPowX X bhi)).filter (fun q => p * q * q < X),
                siftSum oneWeight X (p * q) q) +
            siftSum oneWeight X (p * natPowX X blo) (natPowX X blo) := by
        intro p hp
        dsimp [fP]
        have hsub : (S.filter (fun x => x.1 = p)).image Prod.snd ⊆
            (primeIco (natPowX X blo) (natPowX X bhi + 1)).filter (fun q => p * q * q < X) := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
          rcases Finset.mem_filter.mp hx with ⟨hxS, hxp⟩
          have hx_info := hS_sub x hxS
          have hbounds := hx_info.2.2.2 a0 a1 ha0_ge ha1_le (by rwa [hxp])
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
            ⟨hbounds.1, Nat.lt_succ_of_le hbounds.2⟩, hx_info.2.1⟩, ?_⟩
          rw [← hxp]; exact hx_info.2.2.1
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
          siftSum_nonneg (w := oneWeight) (fun _ => by unfold oneWeight; norm_num) X (p * q) q
        have h2 := sum_filter_le_primeIoc_add_point (X := X) (lo := blo) (hi := bhi)
          (P := fun q => p * q * q < X) (f := fun q => siftSum oneWeight X (p * q) q)
          (fun q => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X (p * q) q)
        have hite : (if p * natPowX X blo * natPowX X blo < X then
            siftSum oneWeight X (p * natPowX X blo) (natPowX X blo) else 0) ≤
            siftSum oneWeight X (p * natPowX X blo) (natPowX X blo) := by
          split_ifs
          · exact le_refl _
          · exact siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X (p * natPowX X blo) (natPowX X blo)
        linarith
      have hsum_split : ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1), fP p ≤
          (∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1),
            ∑ q ∈ (primeIoc (natPowX X blo) (natPowX X bhi)).filter (fun q => p * q * q < X),
              siftSum oneWeight X (p * q) q) +
          ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1),
            siftSum oneWeight X (p * natPowX X blo) (natPowX X blo) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hpt_bound
      have htail : ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1),
          siftSum oneWeight X (p * natPowX X blo) (natPowX X blo) ≤
          η * (X : ℝ) / Real.log (X : ℝ) := by
        refine tail_1var_point_le env
          (natPowX_mono (by have := env.hX; omega) (hblo_gap a0 a1)) ?_ _
        intro p hp
        rcases mem_primeIoc.mp hp with ⟨_, hhi, hpr⟩
        have hleX : natPowX X a1 ≤ X := by
          have h1 : (natPowX X a1 : ℝ) ≤ (X : ℝ) ^ ((a1 : ℝ) / (DropCert.C : ℝ)) := natPowX_le_rpow X a1
          have h2 : (X : ℝ) ^ ((a1 : ℝ) / (DropCert.C : ℝ)) ≤ (X : ℝ) := by
            conv_rhs => rw [← Real.rpow_one (X : ℝ)]
            refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by have := env.hX; omega : 1 ≤ X)) ?_
            rw [div_le_one (by unfold DropCert.C; norm_num)]
            exact_mod_cast le_trans ha1_le haHi_C
          exact_mod_cast le_trans h1 h2
        exact ⟨hpr.one_le, le_trans hhi hleX⟩
      by_cases hb_lt : blo < bhi
      · have hif : (let a0 := DropCert.gridPt aLo aHi nA ia
             let a1 := DropCert.gridPt aLo aHi nA (ia + 1)
             let blo := bloFn a0 a1
             let bhi := bhiFn a0 a1
             if blo < bhi then
               ∑ ib ∈ Finset.range nB,
                 let b0 := DropCert.gridPt blo bhi nB ib
                 let b1 := DropCert.gridPt blo bhi nB (ib + 1)
                 DropCert.mulV (DropCert.logUbN a0 a1)
                   (DropCert.lastFacN b0 b1 (a0 + b0) (a1 + b1))
             else 0) =
            ∑ ib ∈ Finset.range nB,
              let b0 := DropCert.gridPt blo bhi nB ib
              let b1 := DropCert.gridPt blo bhi nB (ib + 1)
              DropCert.mulV (DropCert.logUbN a0 a1)
                (DropCert.lastFacN b0 b1 (a0 + b0) (a1 + b1)) := if_pos hb_lt
        rw [hif]
        have hmain : ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1),
            ∑ q ∈ (primeIoc (natPowX X blo) (natPowX X bhi)).filter (fun q => p * q * q < X),
              siftSum oneWeight X (p * q) q ≤
            (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) *
              (((∑ ib ∈ Finset.range nB,
                let b0 := DropCert.gridPt blo bhi nB ib
                let b1 := DropCert.gridPt blo bhi nB (ib + 1)
                DropCert.mulV (DropCert.logUbN a0 a1)
                  (DropCert.lastFacN b0 b1 (a0 + b0) (a1 + b1))) : ℕ) : ℝ) / (DropCert.V : ℝ) := by
          have hinner : ∀ p ∈ primeIoc (natPowX X a0) (natPowX X a1),
              ∑ q ∈ (primeIoc (natPowX X blo) (natPowX X bhi)).filter (fun q => p * q * q < X),
                  siftSum oneWeight X (p * q) q ≤
                (1 + η) ^ 2 * ((X : ℝ) / ((p : ℝ) * Real.log (X : ℝ))) *
                  (((∑ ib ∈ Finset.range nB,
                    DropCert.lastFacN (DropCert.gridPt blo bhi nB ib)
                      (DropCert.gridPt blo bhi nB (ib + 1))
                      (a0 + DropCert.gridPt blo bhi nB ib)
                      (a1 + DropCert.gridPt blo bhi nB (ib + 1))) : ℕ) : ℝ) / (DropCert.V : ℝ) := by
            intro p hp
            have hpb := mem_primeIoc_natPowX_bounds hp
            exact sum_grid_lastFac_le env hnB (hblo_gap a0 a1)
              (hbhi_C a0 a1 (le_trans ha1_le haHi_C)) hb_lt hpb.1 hpb.2
          have hpeel := peel_primeIoc_mulV env
            (le_trans haLo_gap ha0_ge) ha_lt (le_trans ha1_le haHi_C)
            (by have := env.hη; positivity : 0 ≤ (1 + η) ^ 2)
            (B := ∑ ib ∈ Finset.range nB,
              DropCert.lastFacN (DropCert.gridPt blo bhi nB ib)
                (DropCert.gridPt blo bhi nB (ib + 1))
                (a0 + DropCert.gridPt blo bhi nB ib)
                (a1 + DropCert.gridPt blo bhi nB (ib + 1)))
            (fun p hp => by
              have h := hinner p hp
              simpa only [mul_div_assoc] using h)
          -- Note: mulV la (∑ B_i) ≤ ∑ mulV la B_i because cdiv is subadditive? Wait:
          -- Actually we can avoid subadditivity by swapping sums over `p` and `ib`!
          -- Wait: `cdiv (a + b) V ≤ cdiv a V + cdiv b V` IS ALWAYS TRUE! Let's prove it in 2 lines!
          have hcdiv_add : ∀ x y : ℕ, DropCert.cdiv (x + y) DropCert.V ≤
              DropCert.cdiv x DropCert.V + DropCert.cdiv y DropCert.V := fun x y => by
            unfold DropCert.cdiv DropCert.V; omega
          have hmulV_sum : ∀ (g : ℕ → ℕ) (m : ℕ),
              DropCert.mulV (DropCert.logUbN a0 a1) (∑ ib ∈ Finset.range m, g ib) ≤
                ∑ ib ∈ Finset.range m, DropCert.mulV (DropCert.logUbN a0 a1) (g ib) := by
            intro g m
            induction m with
            | zero => unfold DropCert.mulV DropCert.cdiv DropCert.V; simp
            | succ k ih =>
              rw [Finset.sum_range_succ, Finset.sum_range_succ]
              unfold DropCert.mulV
              rw [mul_add]
              exact le_trans (hcdiv_add _ _) (Nat.add_le_add_right ih _)
          have hle_sum : ((DropCert.mulV (DropCert.logUbN a0 a1)
              (∑ ib ∈ Finset.range nB,
                DropCert.lastFacN (DropCert.gridPt blo bhi nB ib)
                  (DropCert.gridPt blo bhi nB (ib + 1))
                  (a0 + DropCert.gridPt blo bhi nB ib)
                  (a1 + DropCert.gridPt blo bhi nB (ib + 1))) : ℕ) : ℝ) ≤
              ((∑ ib ∈ Finset.range nB,
                DropCert.mulV (DropCert.logUbN a0 a1)
                  (DropCert.lastFacN (DropCert.gridPt blo bhi nB ib)
                    (DropCert.gridPt blo bhi nB (ib + 1))
                    (a0 + DropCert.gridPt blo bhi nB ib)
                    (a1 + DropCert.gridPt blo bhi nB (ib + 1))) : ℕ) : ℝ) := by
            exact_mod_cast hmulV_sum _ nB
          have hpow : (1 + η) ^ 2 * (1 + η) = (1 + η) ^ 3 := by ring
          have hm := div_le_div_of_nonneg_right hle_sum hV_pos.le
          have hm2 := mul_le_mul_of_nonneg_left hm
            (by have := env.hη; positivity : 0 ≤ (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)))
          rw [hpow] at hpeel
          have hfin := le_trans hpeel hm2
          simpa only [mul_div_assoc] using hfin
        exact le_trans hsum_split (add_le_add hmain htail)
      · have hif : (let a0 := DropCert.gridPt aLo aHi nA ia
             let a1 := DropCert.gridPt aLo aHi nA (ia + 1)
             let blo := bloFn a0 a1
             let bhi := bhiFn a0 a1
             if blo < bhi then
               ∑ ib ∈ Finset.range nB,
                 let b0 := DropCert.gridPt blo bhi nB ib
                 let b1 := DropCert.gridPt blo bhi nB (ib + 1)
                 DropCert.mulV (DropCert.logUbN a0 a1)
                   (DropCert.lastFacN b0 b1 (a0 + b0) (a1 + b1))
             else 0) = 0 := if_neg hb_lt
        rw [hif, Nat.cast_zero, mul_zero, zero_div, zero_add]
        have hemp : primeIoc (natPowX X blo) (natPowX X bhi) = ∅ :=
          primeIoc_empty_of_ge (natPowX_mono (by have := env.hX; omega) (by omega))
        simp only [hemp, Finset.filter_empty, Finset.sum_empty, Finset.sum_const_zero, zero_add] at hsum_split
        exact le_trans hsum_split htail
    · rw [primeIoc_empty_of_ge (natPowX_mono (by have := env.hX; omega) (by omega)), Finset.sum_empty]
      have := env.hη; positivity
  have hsum := Finset.sum_le_sum hcell
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hcast : ∑ ia ∈ Finset.range nA,
        (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) *
          (((let a0 := DropCert.gridPt aLo aHi nA ia
             let a1 := DropCert.gridPt aLo aHi nA (ia + 1)
             let blo := bloFn a0 a1
             let bhi := bhiFn a0 a1
             if blo < bhi then
               ∑ ib ∈ Finset.range nB,
                 let b0 := DropCert.gridPt blo bhi nB ib
                 let b1 := DropCert.gridPt blo bhi nB (ib + 1)
                 DropCert.mulV (DropCert.logUbN a0 a1)
                   (DropCert.lastFacN b0 b1 (a0 + b0) (a1 + b1))
             else 0) : ℕ) : ℝ) / (DropCert.V : ℝ) =
      (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) *
        (((∑ ia ∈ Finset.range nA,
            let a0 := DropCert.gridPt aLo aHi nA ia
            let a1 := DropCert.gridPt aLo aHi nA (ia + 1)
            let blo := bloFn a0 a1
            let bhi := bhiFn a0 a1
            if blo < bhi then
              ∑ ib ∈ Finset.range nB,
                let b0 := DropCert.gridPt blo bhi nB ib
                let b1 := DropCert.gridPt blo bhi nB (ib + 1)
                DropCert.mulV (DropCert.logUbN a0 a1)
                  (DropCert.lastFacN b0 b1 (a0 + b0) (a1 + b1))
            else 0) : ℕ) : ℝ) / (DropCert.V : ℝ) := by
    rw [← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum]
  linarith

/-- Region 1 (`droppedD1`) bound matching `DropCert.totalU1`. -/
theorem droppedD1_le {X : ℕ} (hX : 2 ^ 40 ≤ X) {η : ℝ} (env : DropEnv X η) :
    droppedD1 (maynardDecimalCutoffs X hX) ≤
      (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) *
        ((DropCert.totalU1 : ℝ) / (DropCert.V : ℝ)) +
      64 * (η * (X : ℝ) / Real.log (X : ℝ)) := by
  let C := maynardDecimalCutoffs X hX
  have hX1 : 1 ≤ X := by omega
  have hS : ∀ x ∈ reg1 C, x.1 ∈ primeIoc (natPowX X (DropCert.Z6 / 2)) (natPowX X DropCert.TH1) ∧
      x.2.Prime ∧ x.1 * x.2 * x.2 < X ∧
      ∀ a0 a1, DropCert.Z6 / 2 ≤ a0 → a1 ≤ DropCert.TH1 →
        x.1 ∈ primeIoc (natPowX X a0) (natPowX X a1) →
        natPowX X (max DropCert.GAP (DropCert.Z6 - a1)) ≤ x.2 ∧
        x.2 ≤ natPowX X (min a1 ((DropCert.C - a0 + 1) / 2)) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hpair, hlt, hz6⟩
    rcases mem_pairSet.mp hpair with ⟨hp, hq⟩
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, hp_pr⟩
    rcases Finset.mem_filter.mp hq with ⟨hq_ico, hq_pr⟩
    rcases Finset.mem_Ico.mp hp_ico with ⟨_, hp_lt⟩
    rcases Finset.mem_Ico.mp hq_ico with ⟨hq_ge, hq_lt⟩
    rw [maynardDecimalCutoffs_z1] at hq_ge
    rw [maynardDecimalCutoffs_z2] at hp_lt
    rw [maynardDecimalCutoffs_z6] at hz6
    have hp_gt : natPowX X (DropCert.Z6 / 2) < x.1 := by
      by_contra hle
      have h1 : (x.1 : ℝ) ≤ (X : ℝ) ^ (((DropCert.Z6 / 2 : ℕ) : ℝ) / (DropCert.C : ℝ)) :=
        le_rpow_of_le_natPowX (by omega)
      have hsq : (x.1 : ℝ) * (x.1 : ℝ) ≤ (X : ℝ) ^ ((DropCert.Z6 : ℝ) / (DropCert.C : ℝ)) := by
        have hm := mul_le_mul h1 h1 (by positivity) (by positivity)
        have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
        rw [← Real.rpow_add hX_pos] at hm
        have hexp : ((DropCert.Z6 / 2 : ℕ) : ℝ) / (DropCert.C : ℝ) +
            ((DropCert.Z6 / 2 : ℕ) : ℝ) / (DropCert.C : ℝ) ≤ (DropCert.Z6 : ℝ) / (DropCert.C : ℝ) := by
          unfold DropCert.Z6 DropCert.C; norm_num
        exact le_trans hm (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) hexp)
      have hnat : x.1 * x.1 ≤ natPowX X DropCert.Z6 := by
        unfold natPowX; exact Nat.le_floor (by exact_mod_cast hsq)
      nlinarith
    refine ⟨mem_primeIoc.mpr ⟨hp_gt, by omega, hp_pr⟩, hq_pr, hlt, fun a0 a1 ha0 ha1 hpa => ?_⟩
    rcases mem_primeIoc.mp hpa with ⟨hpa_lo, hpa_hi, _⟩
    constructor
    · by_cases hmx : DropCert.GAP ≤ DropCert.Z6 - a1
      · rw [Nat.max_eq_right hmx]
        have hsum : DropCert.Z6 - a1 + a1 = DropCert.Z6 := by
          simp only [DropCert.Z6, DropCert.TH1] at ha1 ⊢; omega
        exact natPowX_le_of_mul_ge_natPowX hX1 hpa_hi hp_pr.pos (by rw [hsum]; exact hz6)
      · rw [Nat.max_eq_left (by omega)]; exact hq_ge
    · by_cases hmn : a1 ≤ (DropCert.C - a0 + 1) / 2
      · rw [Nat.min_eq_left hmn]; omega
      · rw [Nat.min_eq_right (by omega)]
        have ha0_le_a1 : a0 ≤ a1 := by
          by_contra hgt
          have : natPowX X a1 ≤ natPowX X a0 := natPowX_mono hX1 (by omega)
          omega
        exact le_natPowX_half_of_mul_sq_lt hX1
          (by simp only [DropCert.TH1, DropCert.C] at ha0 ha1 ⊢; omega) hpa_lo hlt
  have hb := bound_2d_lastFac_region env (nA := 64) (nB := 16)
    (aLo := DropCert.Z6 / 2) (aHi := DropCert.TH1)
    (by norm_num) (by norm_num)
    (by unfold DropCert.GAP DropCert.Z6; norm_num)
    (by unfold DropCert.TH1 DropCert.C; norm_num)
    (by unfold DropCert.Z6 DropCert.TH1; norm_num)
    (fun _ a1 => max DropCert.GAP (DropCert.Z6 - a1))
    (fun a0 a1 => min a1 ((DropCert.C - a0 + 1) / 2))
    (fun _ _ => le_max_left _ _)
    (fun _ _ ha1 => le_trans (min_le_left _ _) ha1)
    (reg1 C) hS
  have htot : (∑ ia ∈ Finset.range 64,
      let a0 := DropCert.gridPt (DropCert.Z6 / 2) DropCert.TH1 64 ia
      let a1 := DropCert.gridPt (DropCert.Z6 / 2) DropCert.TH1 64 (ia + 1)
      let blo := max DropCert.GAP (DropCert.Z6 - a1)
      let bhi := min a1 ((DropCert.C - a0 + 1) / 2)
      if blo < bhi then
        ∑ ib ∈ Finset.range 16,
          let b0 := DropCert.gridPt blo bhi 16 ib
          let b1 := DropCert.gridPt blo bhi 16 (ib + 1)
          DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.lastFacN b0 b1 (a0 + b0) (a1 + b1))
      else 0) = DropCert.totalU1 := by
    unfold DropCert.totalU1
    rw [DropCert.sumPow2_zero_eq_range]
    have h64 : (2 : ℕ) ^ 6 = 64 := by norm_num
    rw [h64]
    refine Finset.sum_congr rfl fun ia _ => ?_
    unfold DropCert.cellU1
    dsimp only
    split_ifs
    · rw [DropCert.sumPow2_zero_eq_range]
      have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
      rw [h16]
    · rfl
  rw [htot] at hb
  unfold droppedD1
  have hCX : (maynardDecimalCutoffs X hX).X = X := rfl
  rw [hCX]
  have heq : (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) * (DropCert.totalU1 : ℝ) / (DropCert.V : ℝ) =
      (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) * ((DropCert.totalU1 : ℝ) / (DropCert.V : ℝ)) := by ring
  push_cast at hb
  linarith

/-- Region 7 (`droppedD7`) bound matching `DropCert.totalU7`. -/
theorem droppedD7_le {X : ℕ} (hX : 2 ^ 40 ≤ X) {η : ℝ} (env : DropEnv X η) :
    droppedD7 (maynardDecimalCutoffs X hX) ≤
      (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) *
        ((DropCert.totalU7 : ℝ) / (DropCert.V : ℝ)) +
      385 * (η * (X : ℝ) / Real.log (X : ℝ)) := by
  let C := maynardDecimalCutoffs X hX
  have hX1 : 1 ≤ X := by omega
  -- Split off `x.1 = C.z₃ = natPowX X TH2` (at most 1 prime `p = z₃`)
  let S_hi := (reg7 C).filter (fun x => natPowX X DropCert.TH2 < x.1)
  let S_eq := (reg7 C).filter (fun x => x.1 = natPowX X DropCert.TH2)
  have hsplit : droppedD7 C ≤
      (∑ x ∈ S_hi, siftSum oneWeight X (x.1 * x.2) x.2) +
      (∑ x ∈ S_eq, siftSum oneWeight X (x.1 * x.2) x.2) := by
    unfold droppedD7
    rw [← Finset.sum_union (by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [S_hi, S_eq, Finset.mem_filter] at h1 h2; omega)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
      (fun x _ _ => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X (x.1 * x.2) x.2)
    rw [Finset.mem_union]
    rcases Finset.mem_filter.mp hx with ⟨hpair, _, _⟩
    have hp_ge := (Finset.mem_Ico.mp (Finset.mem_filter.mp (mem_pairSet.mp hpair).1).1).1
    rw [maynardDecimalCutoffs_z3] at hp_ge
    by_cases heq : x.1 = natPowX X DropCert.TH2
    · exact Or.inr (Finset.mem_filter.mpr ⟨hx, heq⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx, by omega⟩)
  have htail_eq : ∑ x ∈ S_eq, siftSum oneWeight X (x.1 * x.2) x.2 ≤
      η * (X : ℝ) / Real.log (X : ℝ) := by
    have hbij : ∑ x ∈ S_eq, siftSum oneWeight X (x.1 * x.2) x.2 =
        ∑ q ∈ S_eq.image Prod.snd, siftSum oneWeight X (q * natPowX X DropCert.TH2) q := by
      symm
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2, mul_comm]
      · intro a ha b hb hab
        exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab
    rw [hbij]
    refine tail_1var_point_le env
      (natPowX_mono hX1 (by unfold DropCert.GAP DropCert.TH2; norm_num)) ?_ id
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hx).1 with ⟨hpair, hlt, _⟩
    have hq_pr := (Finset.mem_filter.mp (mem_pairSet.mp hpair).2).2
    have hleX : x.2 ≤ X := by
      have hp1 : 1 ≤ x.1 := (Finset.mem_filter.mp (mem_pairSet.mp hpair).1).2.one_le
      have h1 : x.2 ≤ x.1 * x.2 := Nat.le_mul_of_pos_left x.2 hp1
      have h2 : x.1 * x.2 ≤ x.1 * x.2 * x.2 := Nat.le_mul_of_pos_right _ hq_pr.one_le
      exact le_trans h1 (le_trans h2 hlt.le)
    exact ⟨hq_pr.one_le, hleX⟩
  have hS : ∀ x ∈ S_hi, x.1 ∈ primeIoc (natPowX X DropCert.TH2) (natPowX X (DropCert.C / 2)) ∧
      x.2.Prime ∧ x.1 * x.2 * x.2 < X ∧
      ∀ a0 a1, DropCert.TH2 ≤ a0 → a1 ≤ DropCert.C / 2 →
        x.1 ∈ primeIoc (natPowX X a0) (natPowX X a1) →
        natPowX X (max DropCert.GAP (DropCert.Z6 - a1)) ≤ x.2 ∧
        x.2 ≤ natPowX X (min a1 ((DropCert.C - a0 + 1) / 2)) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hx7, hp_gt⟩
    rcases Finset.mem_filter.mp hx7 with ⟨hpair, hlt, hz6⟩
    rcases mem_pairSet.mp hpair with ⟨hp, hq⟩
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, hp_pr⟩
    rcases Finset.mem_filter.mp hq with ⟨hq_ico, hq_pr⟩
    rcases Finset.mem_Ico.mp hp_ico with ⟨_, hp_lt⟩
    rcases Finset.mem_Ico.mp hq_ico with ⟨hq_ge, hq_lt⟩
    rw [maynardDecimalCutoffs_z1] at hq_ge
    rw [maynardDecimalCutoffs_z4] at hp_lt
    rw [maynardDecimalCutoffs_z6] at hz6
    refine ⟨mem_primeIoc.mpr ⟨hp_gt, by omega, hp_pr⟩, hq_pr, hlt, fun a0 a1 ha0 ha1 hpa => ?_⟩
    rcases mem_primeIoc.mp hpa with ⟨hpa_lo, hpa_hi, _⟩
    constructor
    · by_cases hmx : DropCert.GAP ≤ DropCert.Z6 - a1
      · rw [Nat.max_eq_right hmx]
        have hsum : DropCert.Z6 - a1 + a1 = DropCert.Z6 := by
          simp only [DropCert.Z6, DropCert.C] at ha1 ⊢; omega
        exact natPowX_le_of_mul_ge_natPowX hX1 hpa_hi hp_pr.pos (by rw [hsum]; exact hz6)
      · rw [Nat.max_eq_left (by omega)]; exact hq_ge
    · by_cases hmn : a1 ≤ (DropCert.C - a0 + 1) / 2
      · rw [Nat.min_eq_left hmn]; omega
      · rw [Nat.min_eq_right (by omega)]
        have ha0_le_a1 : a0 ≤ a1 := by
          by_contra hgt
          have : natPowX X a1 ≤ natPowX X a0 := natPowX_mono hX1 (by omega)
          omega
        exact le_natPowX_half_of_mul_sq_lt hX1
          (by simp only [DropCert.C] at ha1 ⊢; omega) hpa_lo hlt
  have hb := bound_2d_lastFac_region env (nA := 384) (nB := 32)
    (aLo := DropCert.TH2) (aHi := DropCert.C / 2)
    (by norm_num) (by norm_num)
    (by unfold DropCert.GAP DropCert.TH2; norm_num)
    (by unfold DropCert.C; norm_num)
    (by unfold DropCert.TH2 DropCert.C; norm_num)
    (fun _ a1 => max DropCert.GAP (DropCert.Z6 - a1))
    (fun a0 a1 => min a1 ((DropCert.C - a0 + 1) / 2))
    (fun _ _ => le_max_left _ _)
    (fun _ _ ha1 => le_trans (min_le_left _ _) ha1)
    S_hi hS
  have htot : (∑ ia ∈ Finset.range 384,
      let a0 := DropCert.gridPt DropCert.TH2 (DropCert.C / 2) 384 ia
      let a1 := DropCert.gridPt DropCert.TH2 (DropCert.C / 2) 384 (ia + 1)
      let blo := max DropCert.GAP (DropCert.Z6 - a1)
      let bhi := min a1 ((DropCert.C - a0 + 1) / 2)
      if blo < bhi then
        ∑ ib ∈ Finset.range 32,
          let b0 := DropCert.gridPt blo bhi 32 ib
          let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
          DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.lastFacN b0 b1 (a0 + b0) (a1 + b1))
      else 0) = DropCert.totalU7 := by
    unfold DropCert.totalU7
    simp only [DropCert.sumPow2_eq_finset_sum]
    have h6 : (2 : ℕ) ^ 6 = 64 := by norm_num
    rw [h6]
    have hcon : (∑ i ∈ Finset.Ico 0 64, DropCert.cellU7 i) +
        (∑ i ∈ Finset.Ico 64 128, DropCert.cellU7 i) +
        (∑ i ∈ Finset.Ico 128 192, DropCert.cellU7 i) +
        (∑ i ∈ Finset.Ico 192 256, DropCert.cellU7 i) +
        (∑ i ∈ Finset.Ico 256 320, DropCert.cellU7 i) +
        (∑ i ∈ Finset.Ico 320 384, DropCert.cellU7 i) =
        ∑ i ∈ Finset.range 384, DropCert.cellU7 i := by
      rw [Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 64) (by omega : 64 ≤ 128),
          Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 128) (by omega : 128 ≤ 192),
          Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 192) (by omega : 192 ≤ 256),
          Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 256) (by omega : 256 ≤ 320),
          Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 320) (by omega : 320 ≤ 384),
          Nat.Ico_zero_eq_range]
    have h64a : 0 + 64 = 64 := rfl
    have h128 : 64 + 64 = 128 := rfl
    have h192 : 128 + 64 = 192 := rfl
    have h256 : 192 + 64 = 256 := rfl
    have h320 : 256 + 64 = 320 := rfl
    have h384 : 320 + 64 = 384 := rfl
    rw [h64a, h128, h192, h256, h320, h384, hcon]
    refine Finset.sum_congr rfl fun ia _ => ?_
    unfold DropCert.cellU7; dsimp only
    split_ifs
    · rw [DropCert.sumPow2_zero_eq_range]
      have h32 : (2 : ℕ) ^ 5 = 32 := by norm_num
      rw [h32]
    · rfl
  rw [htot] at hb
  have heq : (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) * (DropCert.totalU7 : ℝ) / (DropCert.V : ℝ) =
      (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) * ((DropCert.totalU7 : ℝ) / (DropCert.V : ℝ)) := by ring
  push_cast at hb
  linarith

/-- Region 8 (`droppedD8`) bound matching `DropCert.totalU8`. -/
theorem droppedD8_le {X : ℕ} (hX : 2 ^ 40 ≤ X) {η : ℝ} (env : DropEnv X η) :
    droppedD8 (maynardDecimalCutoffs X hX) ≤
      (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) *
        ((DropCert.totalU8 : ℝ) / (DropCert.V : ℝ)) +
      385 * (η * (X : ℝ) / Real.log (X : ℝ)) := by
  let C := maynardDecimalCutoffs X hX
  have hX1 : 1 ≤ X := by omega
  let S_hi := (reg8 C).filter (fun x => natPowX X DropCert.TH2 < x.1)
  let S_eq := (reg8 C).filter (fun x => x.1 = natPowX X DropCert.TH2)
  have hsplit : droppedD8 C ≤
      (∑ x ∈ S_hi, siftSum oneWeight X (x.1 * x.2) x.2) +
      (∑ x ∈ S_eq, siftSum oneWeight X (x.1 * x.2) x.2) := by
    unfold droppedD8
    rw [← Finset.sum_union (by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [S_hi, S_eq, Finset.mem_filter] at h1 h2; omega)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
      (fun x _ _ => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X (x.1 * x.2) x.2)
    rw [Finset.mem_union]
    rcases Finset.mem_filter.mp hx with ⟨hpair, _, _, _, _⟩
    have hp_ge := (Finset.mem_Ico.mp (Finset.mem_filter.mp (mem_pairSet.mp hpair).1).1).1
    rw [maynardDecimalCutoffs_z3] at hp_ge
    by_cases heq : x.1 = natPowX X DropCert.TH2
    · exact Or.inr (Finset.mem_filter.mpr ⟨hx, heq⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx, by omega⟩)
  have htail_eq : ∑ x ∈ S_eq, siftSum oneWeight X (x.1 * x.2) x.2 ≤
      η * (X : ℝ) / Real.log (X : ℝ) := by
    have hbij : ∑ x ∈ S_eq, siftSum oneWeight X (x.1 * x.2) x.2 =
        ∑ q ∈ S_eq.image Prod.snd, siftSum oneWeight X (q * natPowX X DropCert.TH2) q := by
      symm
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2, mul_comm]
      · intro a ha b hb hab
        exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab
    rw [hbij]
    refine tail_1var_point_le env
      (natPowX_mono hX1 (by unfold DropCert.GAP DropCert.TH2; norm_num)) ?_ id
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hx).1 with ⟨hpair, hlt, _, _, _⟩
    have hq_pr := (Finset.mem_filter.mp (mem_pairSet.mp hpair).2).2
    have hleX : x.2 ≤ X := by
      have hp1 : 1 ≤ x.1 := (Finset.mem_filter.mp (mem_pairSet.mp hpair).1).2.one_le
      have h1 : x.2 ≤ x.1 * x.2 := Nat.le_mul_of_pos_left x.2 hp1
      have h2 : x.1 * x.2 ≤ x.1 * x.2 * x.2 := Nat.le_mul_of_pos_right _ hq_pr.one_le
      exact le_trans h1 (le_trans h2 hlt.le)
    exact ⟨hq_pr.one_le, hleX⟩
  have hS : ∀ x ∈ S_hi, x.1 ∈ primeIoc (natPowX X DropCert.TH2) (natPowX X (DropCert.C / 2)) ∧
      x.2.Prime ∧ x.1 * x.2 * x.2 < X ∧
      ∀ a0 a1, DropCert.TH2 ≤ a0 → a1 ≤ DropCert.C / 2 →
        x.1 ∈ primeIoc (natPowX X a0) (natPowX X a1) →
        natPowX X (max DropCert.GAP (max (DropCert.TH2 - a1) ((DropCert.Z6 - a1) / 2))) ≤ x.2 ∧
        x.2 ≤ natPowX X (min a1 (min (DropCert.Z5 - a0) ((DropCert.C - a0 + 1) / 2))) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hx8, hp_gt⟩
    rcases Finset.mem_filter.mp hx8 with ⟨hpair, hlt, hz3, hz5, hz6⟩
    rcases mem_pairSet.mp hpair with ⟨hp, hq⟩
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, hp_pr⟩
    rcases Finset.mem_filter.mp hq with ⟨hq_ico, hq_pr⟩
    rcases Finset.mem_Ico.mp hp_ico with ⟨_, hp_lt⟩
    rcases Finset.mem_Ico.mp hq_ico with ⟨hq_ge, hq_lt⟩
    rw [maynardDecimalCutoffs_z1] at hq_ge
    rw [maynardDecimalCutoffs_z4] at hp_lt
    rw [maynardDecimalCutoffs_z3] at hz3
    rw [maynardDecimalCutoffs_z5] at hz5
    rw [maynardDecimalCutoffs_z6] at hz6
    refine ⟨mem_primeIoc.mpr ⟨hp_gt, by omega, hp_pr⟩, hq_pr, hlt, fun a0 a1 ha0 ha1 hpa => ?_⟩
    rcases mem_primeIoc.mp hpa with ⟨hpa_lo, hpa_hi, _⟩
    have ha0_le_a1 : a0 ≤ a1 := by
      by_contra hgt
      have : natPowX X a1 ≤ natPowX X a0 := natPowX_mono hX1 (by omega)
      omega
    have hq_th2 : natPowX X (DropCert.TH2 - a1) ≤ x.2 := by
      have : DropCert.TH2 - a1 = 0 := by simp only [DropCert.TH2] at ha0 ⊢; omega
      rw [this]
      have h1 : natPowX X 0 = 1 := by unfold natPowX; simp
      rw [h1]; exact hq_pr.one_le
    have hq_z6 : natPowX X ((DropCert.Z6 - a1) / 2) ≤ x.2 := by
      have hle : 2 * ((DropCert.Z6 - a1) / 2) + a1 ≤ DropCert.Z6 := by
        simp only [DropCert.Z6, DropCert.C] at ha1 ⊢; omega
      exact natPowX_le_of_mul_sq_ge_natPowX hX1 hpa_hi (le_trans (natPowX_mono hX1 hle) hz6)
    have hq_z5 : x.2 ≤ natPowX X (DropCert.Z5 - a0) :=
      le_natPowX_sub_of_mul_lt_natPowX hX1 (by simp only [DropCert.Z5, DropCert.C] at ha1 ⊢; omega) hpa_lo hz5
    have hq_half : x.2 ≤ natPowX X ((DropCert.C - a0 + 1) / 2) :=
      le_natPowX_half_of_mul_sq_lt hX1 (by simp only [DropCert.C] at ha1 ⊢; omega) hpa_lo hlt
    constructor
    · by_cases h1 : DropCert.GAP ≤ max (DropCert.TH2 - a1) ((DropCert.Z6 - a1) / 2)
      · rw [Nat.max_eq_right h1]
        by_cases h2 : DropCert.TH2 - a1 ≤ (DropCert.Z6 - a1) / 2
        · rw [Nat.max_eq_right h2]; exact hq_z6
        · rw [Nat.max_eq_left (by omega)]; exact hq_th2
      · rw [Nat.max_eq_left (by omega)]; exact hq_ge
    · by_cases h1 : a1 ≤ min (DropCert.Z5 - a0) ((DropCert.C - a0 + 1) / 2)
      · rw [Nat.min_eq_left h1]; omega
      · rw [Nat.min_eq_right (by omega)]
        by_cases h2 : DropCert.Z5 - a0 ≤ (DropCert.C - a0 + 1) / 2
        · rw [Nat.min_eq_left h2]; exact hq_z5
        · rw [Nat.min_eq_right (by omega)]; exact hq_half
  have hb := bound_2d_lastFac_region env (nA := 384) (nB := 32)
    (aLo := DropCert.TH2) (aHi := DropCert.C / 2)
    (by norm_num) (by norm_num)
    (by unfold DropCert.GAP DropCert.TH2; norm_num)
    (by unfold DropCert.C; norm_num)
    (by unfold DropCert.TH2 DropCert.C; norm_num)
    (fun _ a1 => max DropCert.GAP (max (DropCert.TH2 - a1) ((DropCert.Z6 - a1) / 2)))
    (fun a0 a1 => min a1 (min (DropCert.Z5 - a0) ((DropCert.C - a0 + 1) / 2)))
    (fun _ _ => le_max_left _ _)
    (fun _ _ ha1 => le_trans (min_le_left _ _) ha1)
    S_hi hS
  have htot : (∑ ia ∈ Finset.range 384,
      let a0 := DropCert.gridPt DropCert.TH2 (DropCert.C / 2) 384 ia
      let a1 := DropCert.gridPt DropCert.TH2 (DropCert.C / 2) 384 (ia + 1)
      let blo := max DropCert.GAP (max (DropCert.TH2 - a1) ((DropCert.Z6 - a1) / 2))
      let bhi := min a1 (min (DropCert.Z5 - a0) ((DropCert.C - a0 + 1) / 2))
      if blo < bhi then
        ∑ ib ∈ Finset.range 32,
          let b0 := DropCert.gridPt blo bhi 32 ib
          let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
          DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.lastFacN b0 b1 (a0 + b0) (a1 + b1))
      else 0) = DropCert.totalU8 := by
    unfold DropCert.totalU8
    simp only [DropCert.sumPow2_eq_finset_sum]
    have h6 : (2 : ℕ) ^ 6 = 64 := by norm_num
    rw [h6]
    have hcon : (∑ i ∈ Finset.Ico 0 64, DropCert.cellU8 i) +
        (∑ i ∈ Finset.Ico 64 128, DropCert.cellU8 i) +
        (∑ i ∈ Finset.Ico 128 192, DropCert.cellU8 i) +
        (∑ i ∈ Finset.Ico 192 256, DropCert.cellU8 i) +
        (∑ i ∈ Finset.Ico 256 320, DropCert.cellU8 i) +
        (∑ i ∈ Finset.Ico 320 384, DropCert.cellU8 i) =
        ∑ i ∈ Finset.range 384, DropCert.cellU8 i := by
      rw [Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 64) (by omega : 64 ≤ 128),
          Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 128) (by omega : 128 ≤ 192),
          Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 192) (by omega : 192 ≤ 256),
          Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 256) (by omega : 256 ≤ 320),
          Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 320) (by omega : 320 ≤ 384),
          Nat.Ico_zero_eq_range]
    have h64a : 0 + 64 = 64 := rfl
    have h128 : 64 + 64 = 128 := rfl
    have h192 : 128 + 64 = 192 := rfl
    have h256 : 192 + 64 = 256 := rfl
    have h320 : 256 + 64 = 320 := rfl
    have h384 : 320 + 64 = 384 := rfl
    rw [h64a, h128, h192, h256, h320, h384, hcon]
    refine Finset.sum_congr rfl fun ia _ => ?_
    unfold DropCert.cellU8; dsimp only
    split_ifs
    · rw [DropCert.sumPow2_zero_eq_range]
      have h32 : (2 : ℕ) ^ 5 = 32 := by norm_num
      rw [h32]
    · rfl
  rw [htot] at hb
  have heq : (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) * (DropCert.totalU8 : ℝ) / (DropCert.V : ℝ) =
      (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) * ((DropCert.totalU8 : ℝ) / (DropCert.V : ℝ)) := by ring
  push_cast at hb
  linarith

/-- Region 2 (`droppedD2`) bound matching `DropCert.totalU2`. -/
theorem droppedD2_le {X : ℕ} (hX : 2 ^ 40 ≤ X) {η : ℝ} (env : DropEnv X η) :
    droppedD2 (maynardDecimalCutoffs X hX) ≤
      (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) *
        ((DropCert.totalU2 : ℝ) / (DropCert.V : ℝ)) +
      384 * (η * (X : ℝ) / Real.log (X : ℝ)) := by
  let C := maynardDecimalCutoffs X hX
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by have := env.hη; positivity) env.hlogX
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hS : ∀ x ∈ reg2 C, x.1 ∈ primeIoc (natPowX X (DropCert.Z6 / 3)) (natPowX X DropCert.TH1) ∧
      x.2.Prime ∧ x.1 * x.2 * x.2 < X ∧
      ∀ a0 a1, DropCert.Z6 / 3 ≤ a0 → a1 ≤ DropCert.TH1 →
        x.1 ∈ primeIoc (natPowX X a0) (natPowX X a1) →
        natPowX X (max DropCert.GAP (max (DropCert.TH2 - a1) ((DropCert.Z6 - a1) / 2))) ≤ x.2 ∧
        x.2 ≤ natPowX X (min a1 (min (DropCert.Z5 - a0) ((DropCert.C - a0 + 1) / 2))) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hpair, hlt, hz3, hz5, hz6⟩
    rcases mem_pairSet.mp hpair with ⟨hp, hq⟩
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, hp_pr⟩
    rcases Finset.mem_filter.mp hq with ⟨hq_ico, hq_pr⟩
    rcases Finset.mem_Ico.mp hp_ico with ⟨_, hp_lt⟩
    rcases Finset.mem_Ico.mp hq_ico with ⟨hq_ge, hq_lt⟩
    rw [maynardDecimalCutoffs_z1] at hq_ge
    rw [maynardDecimalCutoffs_z2] at hp_lt
    rw [maynardDecimalCutoffs_z3] at hz3
    rw [maynardDecimalCutoffs_z5] at hz5
    rw [maynardDecimalCutoffs_z6] at hz6
    have hp_gt : natPowX X (DropCert.Z6 / 3) < x.1 := by
      by_contra hle
      have h1 : (x.1 : ℝ) ≤ (X : ℝ) ^ (((DropCert.Z6 / 3 : ℕ) : ℝ) / (DropCert.C : ℝ)) :=
        le_rpow_of_le_natPowX (by omega)
      have hcub : (x.1 : ℝ) * (x.1 : ℝ) * (x.1 : ℝ) ≤ (X : ℝ) ^ ((DropCert.Z6 : ℝ) / (DropCert.C : ℝ)) := by
        have hm := mul_le_mul (mul_le_mul h1 h1 (by positivity) (by positivity)) h1
          (by positivity) (by positivity)
        rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
        have hexp : ((DropCert.Z6 / 3 : ℕ) : ℝ) / (DropCert.C : ℝ) +
            ((DropCert.Z6 / 3 : ℕ) : ℝ) / (DropCert.C : ℝ) +
            ((DropCert.Z6 / 3 : ℕ) : ℝ) / (DropCert.C : ℝ) ≤ (DropCert.Z6 : ℝ) / (DropCert.C : ℝ) := by
          unfold DropCert.Z6 DropCert.C; norm_num
        exact le_trans hm (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) hexp)
      have hnat : x.1 * x.1 * x.1 ≤ natPowX X DropCert.Z6 := by
        unfold natPowX; exact Nat.le_floor (by exact_mod_cast hcub)
      nlinarith
    refine ⟨mem_primeIoc.mpr ⟨hp_gt, by omega, hp_pr⟩, hq_pr, hlt, fun a0 a1 ha0 ha1 hpa => ?_⟩
    rcases mem_primeIoc.mp hpa with ⟨hpa_lo, hpa_hi, _⟩
    have ha0_le_a1 : a0 ≤ a1 := by
      by_contra hgt
      have : natPowX X a1 ≤ natPowX X a0 := natPowX_mono hX1 (by omega)
      omega
    have hq_th2 : natPowX X (DropCert.TH2 - a1) ≤ x.2 := by
      have hsum : DropCert.TH2 - a1 + a1 = DropCert.TH2 := by
        simp only [DropCert.TH1, DropCert.TH2] at ha1 ⊢; omega
      exact natPowX_le_of_mul_ge_natPowX hX1 hpa_hi hp_pr.pos (by rw [hsum]; exact hz3)
    have hq_z6 : natPowX X ((DropCert.Z6 - a1) / 2) ≤ x.2 := by
      have hle : 2 * ((DropCert.Z6 - a1) / 2) + a1 ≤ DropCert.Z6 := by
        simp only [DropCert.Z6, DropCert.TH1] at ha1 ⊢; omega
      exact natPowX_le_of_mul_sq_ge_natPowX hX1 hpa_hi (le_trans (natPowX_mono hX1 hle) hz6)
    have hq_z5 : x.2 ≤ natPowX X (DropCert.Z5 - a0) :=
      le_natPowX_sub_of_mul_lt_natPowX hX1 (by simp only [DropCert.Z5, DropCert.TH1] at ha1 ⊢; omega) hpa_lo hz5
    have hq_half : x.2 ≤ natPowX X ((DropCert.C - a0 + 1) / 2) :=
      le_natPowX_half_of_mul_sq_lt hX1 (by simp only [DropCert.C, DropCert.TH1] at ha1 ⊢; omega) hpa_lo hlt
    constructor
    · by_cases h1 : DropCert.GAP ≤ max (DropCert.TH2 - a1) ((DropCert.Z6 - a1) / 2)
      · rw [Nat.max_eq_right h1]
        by_cases h2 : DropCert.TH2 - a1 ≤ (DropCert.Z6 - a1) / 2
        · rw [Nat.max_eq_right h2]; exact hq_z6
        · rw [Nat.max_eq_left (by omega)]; exact hq_th2
      · rw [Nat.max_eq_left (by omega)]; exact hq_ge
    · by_cases h1 : a1 ≤ min (DropCert.Z5 - a0) ((DropCert.C - a0 + 1) / 2)
      · rw [Nat.min_eq_left h1]; omega
      · rw [Nat.min_eq_right (by omega)]
        by_cases h2 : DropCert.Z5 - a0 ≤ (DropCert.C - a0 + 1) / 2
        · rw [Nat.min_eq_left h2]; exact hq_z5
        · rw [Nat.min_eq_right (by omega)]; exact hq_half
  let fP : ℕ → ℝ := fun p =>
    ∑ q ∈ ((reg2 C).filter (fun x => x.1 = p)).image Prod.snd,
      siftSum oneWeight X (p * q) (Nat.sqrt (X / (p * q)) + 1)
  have hgroup : droppedD2 C = ∑ p ∈ primeIoc (natPowX X (DropCert.Z6 / 3)) (natPowX X DropCert.TH1), fP p := by
    unfold droppedD2
    have hCX : C.X = X := rfl
    rw [hCX, ← Finset.sum_fiberwise_of_maps_to (fun x hx => (hS x hx).1)]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [fP]; symm
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    · intro a ha b hb hab
      exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab
  rw [hgroup]
  have hfP_nn : ∀ p, 0 ≤ fP p := fun p =>
    Finset.sum_nonneg fun q _ => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X (p * q) _
  have hpart := sum_primeIoc_partition (X := X) (n := 384)
    (pt := DropCert.gridPt (DropCert.Z6 / 3) DropCert.TH1 384)
    (fun i _ => gridPt_mono (by unfold DropCert.Z6 DropCert.TH1; norm_num) (Nat.le_succ i)) fP hfP_nn
  rw [gridPt_zero (by norm_num), gridPt_self] at hpart
  have hcell : ∀ ia ∈ Finset.range 384,
      ∑ p ∈ primeIoc (natPowX X (DropCert.gridPt (DropCert.Z6 / 3) DropCert.TH1 384 ia))
          (natPowX X (DropCert.gridPt (DropCert.Z6 / 3) DropCert.TH1 384 (ia + 1))), fP p ≤
        (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) * ((DropCert.cellU2 ia : ℝ) / (DropCert.V : ℝ)) +
        η * (X : ℝ) / Real.log (X : ℝ) := by
    intro ia _
    let a0 := DropCert.gridPt (DropCert.Z6 / 3) DropCert.TH1 384 ia
    let a1 := DropCert.gridPt (DropCert.Z6 / 3) DropCert.TH1 384 (ia + 1)
    let blo := max DropCert.GAP (max (DropCert.TH2 - a1) ((DropCert.Z6 - a1) / 2))
    let bhi := min a1 (min (DropCert.Z5 - a0) ((DropCert.C - a0 + 1) / 2))
    have ha0_ge : DropCert.Z6 / 3 ≤ a0 := gridPt_ge_lo (by unfold DropCert.Z6 DropCert.TH1; norm_num)
    have ha1_le : a1 ≤ DropCert.TH1 := gridPt_le_hi (by unfold DropCert.Z6 DropCert.TH1; norm_num)
    by_cases ha_lt : a0 < a1
    · have hsum_split : ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1), fP p ≤
          (∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1),
            ∑ q ∈ (primeIoc (natPowX X blo) (natPowX X bhi)).filter (fun q => p * q * q < X),
              siftSum oneWeight X (p * q) (Nat.sqrt (X / (p * q)) + 1)) +
          ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1),
            siftSum oneWeight X (p * natPowX X blo) (Nat.sqrt (X / (p * natPowX X blo)) + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p hp => ?_
        dsimp [fP]
        have hsub : ((reg2 C).filter (fun x => x.1 = p)).image Prod.snd ⊆
            (primeIco (natPowX X blo) (natPowX X bhi + 1)).filter (fun q => p * q * q < X) := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
          rcases Finset.mem_filter.mp hx with ⟨hxS, hxp⟩
          have hx_info := hS x hxS
          have hbounds := hx_info.2.2.2 a0 a1 ha0_ge ha1_le (by rwa [hxp])
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
            ⟨hbounds.1, Nat.lt_succ_of_le hbounds.2⟩, hx_info.2.1⟩, ?_⟩
          rw [← hxp]; exact hx_info.2.2.1
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
          siftSum_nonneg (w := oneWeight) (fun _ => by unfold oneWeight; norm_num) X (p * q) (Nat.sqrt (X / (p * q)) + 1)
        have h2 := sum_filter_le_primeIoc_add_point (X := X) (lo := blo) (hi := bhi)
          (P := fun q => p * q * q < X)
          (f := fun q => siftSum oneWeight X (p * q) (Nat.sqrt (X / (p * q)) + 1))
          (fun q => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X (p * q) _)
        have hite : (if p * natPowX X blo * natPowX X blo < X then
            siftSum oneWeight X (p * natPowX X blo) (Nat.sqrt (X / (p * natPowX X blo)) + 1) else 0) ≤
            siftSum oneWeight X (p * natPowX X blo) (Nat.sqrt (X / (p * natPowX X blo)) + 1) := by
          split_ifs
          · exact le_refl _
          · exact siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _
        linarith
      have htail : ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1),
          siftSum oneWeight X (p * natPowX X blo) (Nat.sqrt (X / (p * natPowX X blo)) + 1) ≤
          η * (X : ℝ) / Real.log (X : ℝ) := by
        refine tail_1var_point_le env (natPowX_mono hX1 (le_max_left _ _)) ?_ _
        intro p hp
        rcases mem_primeIoc.mp hp with ⟨_, hhi, hpr⟩
        have hleX : natPowX X a1 ≤ X := by
          have h1 := natPowX_le_rpow X a1
          have h2 : (X : ℝ) ^ ((a1 : ℝ) / (DropCert.C : ℝ)) ≤ (X : ℝ) := by
            conv_rhs => rw [← Real.rpow_one (X : ℝ)]
            refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) ?_
            rw [div_le_one (by unfold DropCert.C; norm_num)]
            exact_mod_cast (by simp only [DropCert.TH1, DropCert.C] at ha1_le ⊢; omega : a1 ≤ DropCert.C)
          exact_mod_cast le_trans h1 h2
        exact ⟨hpr.one_le, le_trans hhi hleX⟩
      have hcellU2_eq : DropCert.cellU2 ia =
          if blo < bhi then
            DropCert.sumPow2 (fun ib =>
              let b0 := DropCert.gridPt blo bhi 32 ib
              let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
              if b0 < b1 then
                let remLo := max b0 (if a1 + b1 < DropCert.C then DropCert.C - a1 - b1 else 0)
                DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.cdiv (DropCert.logUbN b0 b1 * DropCert.C) remLo)
              else 0) 5 0
          else 0 := rfl
      rw [hcellU2_eq]
      by_cases hb_lt : blo < bhi
      · simp only [hb_lt, ↓reduceIte]
        rw [DropCert.sumPow2_zero_eq_range]
        have h32 : (2 : ℕ) ^ 5 = 32 := by norm_num
        rw [h32]
        have hinner : ∀ p ∈ primeIoc (natPowX X a0) (natPowX X a1),
            ∑ q ∈ (primeIoc (natPowX X blo) (natPowX X bhi)).filter (fun q => p * q * q < X),
                siftSum oneWeight X (p * q) (Nat.sqrt (X / (p * q)) + 1) ≤
              (1 + η) ^ 2 * ((X : ℝ) / ((p : ℝ) * Real.log (X : ℝ))) *
                (((∑ ib ∈ Finset.range 32,
                  let b0 := DropCert.gridPt blo bhi 32 ib
                  let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
                  if b0 < b1 then
                    DropCert.cdiv (DropCert.logUbN b0 b1 * DropCert.C)
                      (max b0 (if a1 + b1 < DropCert.C then DropCert.C - a1 - b1 else 0))
                  else 0) : ℕ) : ℝ) / (DropCert.V : ℝ) := by
          intro p hp
          have hp_pr := (mem_primeIoc.mp hp).2.2
          have hpb := mem_primeIoc_natPowX_bounds hp
          let fq : ℕ → ℝ := fun q => if p * q * q < X then
            siftSum oneWeight X (p * q) (Nat.sqrt (X / (p * q)) + 1) else 0
          rw [Finset.sum_filter]
          have hpart_q := sum_primeIoc_partition (X := X) (n := 32) (pt := DropCert.gridPt blo bhi 32)
            (fun i _ => gridPt_mono hb_lt.le (Nat.le_succ i)) fq (fun q => by
              dsimp [fq]; split_ifs
              · exact siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _
              · exact le_refl 0)
          rw [gridPt_zero (by norm_num), gridPt_self] at hpart_q
          have hqstep : ∀ ib ∈ Finset.range 32,
              ∑ q ∈ primeIoc (natPowX X (DropCert.gridPt blo bhi 32 ib))
                  (natPowX X (DropCert.gridPt blo bhi 32 (ib + 1))), fq q ≤
                (1 + η) ^ 2 * ((X : ℝ) / ((p : ℝ) * Real.log (X : ℝ))) *
                  (((let b0 := DropCert.gridPt blo bhi 32 ib
                     let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
                     if b0 < b1 then
                       DropCert.cdiv (DropCert.logUbN b0 b1 * DropCert.C)
                         (max b0 (if a1 + b1 < DropCert.C then DropCert.C - a1 - b1 else 0))
                     else 0) : ℕ) : ℝ) / (DropCert.V : ℝ) := by
            intro ib _
            let b0 := DropCert.gridPt blo bhi 32 ib
            let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
            by_cases hltb : b0 < b1
            · have hif : (let b0 := DropCert.gridPt blo bhi 32 ib
                     let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
                     if b0 < b1 then
                       DropCert.cdiv (DropCert.logUbN b0 b1 * DropCert.C)
                         (max b0 (if a1 + b1 < DropCert.C then DropCert.C - a1 - b1 else 0))
                     else 0) =
                    DropCert.cdiv (DropCert.logUbN b0 b1 * DropCert.C)
                      (max b0 (if a1 + b1 < DropCert.C then DropCert.C - a1 - b1 else 0)) := if_pos hltb
              rw [hif, ← Finset.sum_filter]
              have hsq := env.hsift_sq p a1 b0 b1 hp_pr.pos
                (le_trans (le_max_left _ _) (gridPt_ge_lo hb_lt.le)) hltb
                (le_trans (gridPt_le_hi hb_lt.le) (le_trans (min_le_left _ _)
                  (by simp only [DropCert.TH1, DropCert.C] at ha1_le ⊢; omega))) hpb.2
              simpa only [← mul_div_assoc] using hsq
            · have hif : (let b0 := DropCert.gridPt blo bhi 32 ib
                     let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
                     if b0 < b1 then
                       DropCert.cdiv (DropCert.logUbN b0 b1 * DropCert.C)
                         (max b0 (if a1 + b1 < DropCert.C then DropCert.C - a1 - b1 else 0))
                     else 0) = 0 := if_neg hltb
              rw [hif, Nat.cast_zero, mul_zero, zero_div]
              rw [primeIoc_empty_of_ge (natPowX_mono hX1 (by omega)), Finset.sum_empty]
          have hqsum := Finset.sum_le_sum hqstep
          rw [← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum] at hqsum
          linarith
        have hpeel := peel_primeIoc_mulV env
          (le_trans (by unfold DropCert.GAP DropCert.Z6; norm_num) ha0_ge) ha_lt
          (le_trans ha1_le (by unfold DropCert.TH1 DropCert.C; norm_num))
          (by have := env.hη; positivity : 0 ≤ (1 + η) ^ 2)
          (B := ∑ ib ∈ Finset.range 32,
            let b0 := DropCert.gridPt blo bhi 32 ib
            let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
            if b0 < b1 then
              DropCert.cdiv (DropCert.logUbN b0 b1 * DropCert.C)
                (max b0 (if a1 + b1 < DropCert.C then DropCert.C - a1 - b1 else 0))
            else 0)
          (fun p hp => by
            have h := hinner p hp
            simpa only [mul_div_assoc] using h)
        have hcdiv_add : ∀ x y : ℕ, DropCert.cdiv (x + y) DropCert.V ≤
            DropCert.cdiv x DropCert.V + DropCert.cdiv y DropCert.V := fun x y => by
          unfold DropCert.cdiv DropCert.V; omega
        have hmulV_sum : ∀ (g : ℕ → ℕ) (m : ℕ),
            DropCert.mulV (DropCert.logUbN a0 a1) (∑ ib ∈ Finset.range m, g ib) ≤
              ∑ ib ∈ Finset.range m, DropCert.mulV (DropCert.logUbN a0 a1) (g ib) := by
          intro g m
          induction m with
          | zero => unfold DropCert.mulV DropCert.cdiv DropCert.V; simp
          | succ k ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            unfold DropCert.mulV
            rw [mul_add]
            exact le_trans (hcdiv_add _ _) (Nat.add_le_add_right ih _)
        have hmulV0 : DropCert.mulV (DropCert.logUbN a0 a1) 0 = 0 := by
          unfold DropCert.mulV DropCert.cdiv DropCert.V; simp
        have hsum_eq : ∑ ib ∈ Finset.range 32,
            DropCert.mulV (DropCert.logUbN a0 a1)
              (let b0 := DropCert.gridPt blo bhi 32 ib
               let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
               if b0 < b1 then
                 DropCert.cdiv (DropCert.logUbN b0 b1 * DropCert.C)
                   (max b0 (if a1 + b1 < DropCert.C then DropCert.C - a1 - b1 else 0))
               else 0) =
            ∑ ib ∈ Finset.range 32,
              (let b0 := DropCert.gridPt blo bhi 32 ib
               let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
               if b0 < b1 then
                 DropCert.mulV (DropCert.logUbN a0 a1)
                   (DropCert.cdiv (DropCert.logUbN b0 b1 * DropCert.C)
                     (max b0 (if a1 + b1 < DropCert.C then DropCert.C - a1 - b1 else 0)))
               else 0) := by
          refine Finset.sum_congr rfl fun ib _ => ?_
          dsimp only
          by_cases hltb : DropCert.gridPt blo bhi 32 ib < DropCert.gridPt blo bhi 32 (ib + 1)
          · simp only [hltb, ↓reduceIte]
          · simp only [hltb, ↓reduceIte, hmulV0]
        have hle_sum : ((DropCert.mulV (DropCert.logUbN a0 a1)
            (∑ ib ∈ Finset.range 32,
              let b0 := DropCert.gridPt blo bhi 32 ib
              let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
              if b0 < b1 then
                DropCert.cdiv (DropCert.logUbN b0 b1 * DropCert.C)
                  (max b0 (if a1 + b1 < DropCert.C then DropCert.C - a1 - b1 else 0))
              else 0) : ℕ) : ℝ) ≤
            ((∑ ib ∈ Finset.range 32,
              let b0 := DropCert.gridPt blo bhi 32 ib
              let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
              if b0 < b1 then
                DropCert.mulV (DropCert.logUbN a0 a1)
                  (DropCert.cdiv (DropCert.logUbN b0 b1 * DropCert.C)
                    (max b0 (if a1 + b1 < DropCert.C then DropCert.C - a1 - b1 else 0)))
              else 0 : ℕ) : ℝ) := by
          rw [← hsum_eq]; exact_mod_cast hmulV_sum _ 32
        have hpow : (1 + η) ^ 2 * (1 + η) = (1 + η) ^ 3 := by ring
        rw [hpow] at hpeel
        have hm := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle_sum hV_pos.le)
          (by have := env.hη; positivity : 0 ≤ (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)))
        have hfin : ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1),
            ∑ q ∈ (primeIoc (natPowX X blo) (natPowX X bhi)).filter (fun q => p * q * q < X),
              siftSum oneWeight X (p * q) (Nat.sqrt (X / (p * q)) + 1) ≤
            (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) *
              (((∑ ib ∈ Finset.range 32,
                let b0 := DropCert.gridPt blo bhi 32 ib
                let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
                if b0 < b1 then
                  DropCert.mulV (DropCert.logUbN a0 a1)
                    (DropCert.cdiv (DropCert.logUbN b0 b1 * DropCert.C)
                      (max b0 (if a1 + b1 < DropCert.C then DropCert.C - a1 - b1 else 0)))
                else 0 : ℕ) : ℝ) / (DropCert.V : ℝ)) :=
          le_trans hpeel hm
        exact le_trans hsum_split (add_le_add hfin htail)
      · simp only [hb_lt, ↓reduceIte, Nat.cast_zero, zero_div, mul_zero, zero_add]
        have hemp : primeIoc (natPowX X blo) (natPowX X bhi) = ∅ :=
          primeIoc_empty_of_ge (natPowX_mono hX1 (by omega))
        simp only [hemp, Finset.filter_empty, Finset.sum_empty, Finset.sum_const_zero, zero_add] at hsum_split
        exact le_trans hsum_split htail
    · rw [primeIoc_empty_of_ge (natPowX_mono hX1 (by omega)), Finset.sum_empty]
      have := env.hη; positivity
  have hsum := Finset.sum_le_sum hcell
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have htot : ∑ ia ∈ Finset.range 384, DropCert.cellU2 ia = DropCert.totalU2 := by
    unfold DropCert.totalU2
    simp only [DropCert.sumPow2_eq_finset_sum]
    have h6 : (2 : ℕ) ^ 6 = 64 := by norm_num
    rw [h6]
    have h64a : 0 + 64 = 64 := rfl
    have h128 : 64 + 64 = 128 := rfl
    have h192 : 128 + 64 = 192 := rfl
    have h256 : 192 + 64 = 256 := rfl
    have h320 : 256 + 64 = 320 := rfl
    have h384 : 320 + 64 = 384 := rfl
    rw [h64a, h128, h192, h256, h320, h384]
    rw [Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 64) (by omega : 64 ≤ 128),
        Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 128) (by omega : 128 ≤ 192),
        Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 192) (by omega : 192 ≤ 256),
        Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 256) (by omega : 256 ≤ 320),
        Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 320) (by omega : 320 ≤ 384),
        Nat.Ico_zero_eq_range]
  have hcast : ∑ ia ∈ Finset.range 384,
      (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) * ((DropCert.cellU2 ia : ℝ) / (DropCert.V : ℝ)) =
      (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) * ((DropCert.totalU2 : ℝ) / (DropCert.V : ℝ)) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum, htot]
  push_cast at hsum
  linarith

end TwoDimRegions

end Maynard2019PrimesMissingDecimalDigit
