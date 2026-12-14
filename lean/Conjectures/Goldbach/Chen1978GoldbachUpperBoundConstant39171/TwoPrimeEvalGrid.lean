import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.TwoPrimeEvalAux

/-!
# 2D Fine-Grid Machinery and Error Bounds for Wu (2004) Lemma 5.2

Provides the exponent-parameterized fine grid `gridAlphaA` / `gridTopIdxA`, double-insertion
validity lemmas for `FactorSpec.insertTwo`, `GridReady2` / `exists_gridReady2`, and uniform
error bounds for top strips, diagonal cells, and bad `ThetaTerm` pairs (`p ∣ d` or `p < d̄^a`).
-/

open scoped BigOperators Classical
open Finset Filter Topology

namespace Chen1978

/-! ### 1. Exponent-Parameterized Fine Grid and Double Insertion Validity -/

noncomputable def gridAlphaA (N : ℕ) (Vbar a : ℝ) (j : ℕ) : ℝ :=
  Vbar ^ a * (Δgrid N) ^ j

noncomputable def gridTopIdxA (N : ℕ) (Vbar a b : ℝ) : ℕ :=
  ⌊(b - a) * Real.log Vbar / Real.log (Δgrid N)⌋₊

lemma gridAlphaA_zero (N : ℕ) (Vbar a : ℝ) :
    gridAlphaA N Vbar a 0 = Vbar ^ a := by
  simp [gridAlphaA]

lemma gridAlphaA_succ (N : ℕ) (Vbar a : ℝ) (j : ℕ) :
    gridAlphaA N Vbar a (j + 1) = gridAlphaA N Vbar a j * Δgrid N := by
  unfold gridAlphaA; rw [pow_succ]; ring

lemma gridAlphaA_div_Δ (N : ℕ) (hN : 2 ≤ N) (Vbar a : ℝ) (j : ℕ) :
    gridAlphaA N Vbar a (j + 1) / Δgrid N = gridAlphaA N Vbar a j := by
  rw [gridAlphaA_succ, mul_div_cancel_right₀ _ (Δgrid_pos hN).ne']

lemma gridAlphaA_pos {N : ℕ} (hN : 2 ≤ N) {Vbar a : ℝ} (hV : 0 < Vbar) (j : ℕ) :
    0 < gridAlphaA N Vbar a j :=
  mul_pos (Real.rpow_pos_of_pos hV a) (pow_pos (Δgrid_pos hN) j)

lemma gridAlphaA_strictMono {N : ℕ} (hN : 2 ≤ N) {Vbar a : ℝ} (hV : 0 < Vbar) :
    StrictMono (gridAlphaA N Vbar a) := fun i j hij => by
  unfold gridAlphaA
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (Δgrid_gt_one hN) hij)
    (Real.rpow_pos_of_pos hV a)

lemma gridAlphaA_le_of_le_top {N : ℕ} (hN : 2 ≤ N) {Vbar a b : ℝ}
    (hV1 : 1 < Vbar) (hab : a < b) {j : ℕ} (hj : j ≤ gridTopIdxA N Vbar a b) :
    gridAlphaA N Vbar a j ≤ Vbar ^ b := by
  have hlogV : 0 < Real.log Vbar := Real.log_pos hV1
  have hlogΔ : 0 < Real.log (Δgrid N) := Real.log_pos (Δgrid_gt_one hN)
  have hdiff_pos : 0 < b - a := sub_pos.mpr hab
  have hj_le : (j : ℝ) ≤ (b - a) * Real.log Vbar / Real.log (Δgrid N) :=
    (by exact_mod_cast hj : (j : ℝ) ≤ (gridTopIdxA N Vbar a b : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hj_mul : (j : ℝ) * Real.log (Δgrid N) ≤ (b - a) * Real.log Vbar :=
    (le_div_iff₀ hlogΔ).mp hj_le
  have hα_pos : 0 < gridAlphaA N Vbar a j := gridAlphaA_pos hN (by linarith) j
  rw [← Real.log_le_log_iff hα_pos (Real.rpow_pos_of_pos (by linarith) b)]
  unfold gridAlphaA
  rw [Real.log_mul (Real.rpow_pos_of_pos (by linarith) a).ne' (pow_pos (Δgrid_pos hN) j).ne',
    Real.log_rpow (by linarith), Real.log_pow, Real.log_rpow (by linarith)]
  linarith

lemma gridAlphaA_top_mul_Δ_gt {N : ℕ} (hN : 2 ≤ N) {Vbar a b : ℝ} (hV1 : 1 < Vbar) :
    Vbar ^ b < gridAlphaA N Vbar a (gridTopIdxA N Vbar a b) * Δgrid N := by
  have hlogΔ : 0 < Real.log (Δgrid N) := Real.log_pos (Δgrid_gt_one hN)
  have hlt : (b - a) * Real.log Vbar / Real.log (Δgrid N) <
      (gridTopIdxA N Vbar a b : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmul : (b - a) * Real.log Vbar <
      ((gridTopIdxA N Vbar a b : ℝ) + 1) * Real.log (Δgrid N) := (div_lt_iff₀ hlogΔ).mp hlt
  have hrhs_pos : 0 < gridAlphaA N Vbar a (gridTopIdxA N Vbar a b) * Δgrid N :=
    mul_pos (gridAlphaA_pos hN (by linarith) _) (Δgrid_pos hN)
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos (by linarith) b) hrhs_pos, ← gridAlphaA_succ]
  unfold gridAlphaA
  rw [Real.log_mul (Real.rpow_pos_of_pos (by linarith) a).ne' (pow_pos (Δgrid_pos hN) _).ne',
    Real.log_rpow (by linarith), Real.log_pow, Real.log_rpow (by linarith)]
  push_cast; linarith

lemma primeBand_gridA_biUnion {N : ℕ} (hN : 2 ≤ N) {Vbar a : ℝ} (hV : 0 < Vbar)
    {lo hi : ℕ} (hlo : 1 ≤ lo) (hle : lo ≤ hi) :
    (Finset.Icc lo hi).biUnion (fun j =>
        primeBand N (gridAlphaA N Vbar a j / Δgrid N) (gridAlphaA N Vbar a j)) =
      primeBand N (gridAlphaA N Vbar a (lo - 1)) (gridAlphaA N Vbar a hi) := by
  have hsm := gridAlphaA_strictMono hN hV (a := a)
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_Icc, primeBand, Finset.mem_filter]
  constructor
  · rintro ⟨j, ⟨hloj, hjhi⟩, hI, hpP, hp2, hpnd, hplo, hphi⟩
    have hj1 : j = (j - 1) + 1 := by omega
    rw [hj1, gridAlphaA_div_Δ N hN] at hplo
    exact ⟨hI, hpP, hp2, hpnd, (hsm.monotone (by omega : lo - 1 ≤ j - 1)).trans hplo,
      lt_of_lt_of_le hphi (hsm.monotone hjhi)⟩
  · rintro ⟨hI, hpP, hp2, hpnd, hplo, hphi⟩
    have hex : ∃ j ∈ Finset.Icc lo hi,
        gridAlphaA N Vbar a (j - 1) ≤ (p : ℝ) ∧ (p : ℝ) < gridAlphaA N Vbar a j := by
      clear hI hpP hp2 hpnd
      induction hi, hle using Nat.le_induction with
      | base => exact ⟨lo, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, hplo, hphi⟩
      | succ m hm ih =>
        by_cases hlt : (p : ℝ) < gridAlphaA N Vbar a m
        · obtain ⟨j, hjI, hjlo, hjhi⟩ := ih hlt
          exact ⟨j, Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hjI).1, (Finset.mem_Icc.mp hjI).2.trans (Nat.le_succ m)⟩,
            hjlo, hjhi⟩
        · push Not at hlt
          exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simpa using hlt, hphi⟩
    obtain ⟨j, hjI, hjlo, hjhi⟩ := hex
    rcases Finset.mem_Icc.mp hjI with ⟨hloj, hjhi'⟩
    have hj1 : j = (j - 1) + 1 := by omega
    refine ⟨j, ⟨hloj, hjhi'⟩, hI, hpP, hp2, hpnd, ?_, hjhi⟩
    rw [hj1, gridAlphaA_div_Δ N hN]
    exact hjlo

lemma primeBand_gridA_pairwiseDisjoint {N : ℕ} (hN : 2 ≤ N) {Vbar a : ℝ} (hV : 0 < Vbar)
    (lo hi : ℕ) (hlo : 1 ≤ lo) :
    ((Finset.Icc lo hi : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j => primeBand N (gridAlphaA N Vbar a j / Δgrid N) (gridAlphaA N Vbar a j)) := by
  have hsm := gridAlphaA_strictMono hN hV (a := a)
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
  have h1 := (Finset.mem_filter.mp hp₁).2.2.2.2
  have h2 := (Finset.mem_filter.mp hp₂).2.2.2.2
  have h1a : gridAlphaA N Vbar a (j₁ - 1) ≤ (p : ℝ) := by
    have := h1.1; rw [show j₁ = (j₁ - 1) + 1 by omega, gridAlphaA_div_Δ N hN] at this; exact this
  have h2a : gridAlphaA N Vbar a (j₂ - 1) ≤ (p : ℝ) := by
    have := h2.1; rw [show j₂ = (j₂ - 1) + 1 by omega, gridAlphaA_div_Δ N hN] at this; exact this
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : gridAlphaA N Vbar a j₁ ≤ gridAlphaA N Vbar a (j₂ - 1) := hsm.monotone (by omega)
    linarith [h1.2, h2a]
  · have : gridAlphaA N Vbar a j₂ ≤ gridAlphaA N Vbar a (j₁ - 1) := hsm.monotone (by omega)
    linarith [h2.2, h1a]

lemma sum_gridA_primeBand_eq {N : ℕ} (hN : 2 ≤ N) {Vbar a : ℝ} (hV : 0 < Vbar)
    {lo hi : ℕ} (hlo : 1 ≤ lo) (hle : lo ≤ hi) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc lo hi,
      ∑ p ∈ primeBand N (gridAlphaA N Vbar a j / Δgrid N) (gridAlphaA N Vbar a j), g p =
    ∑ p ∈ primeBand N (gridAlphaA N Vbar a (lo - 1)) (gridAlphaA N Vbar a hi), g p := by
  rw [← Finset.sum_biUnion (primeBand_gridA_pairwiseDisjoint hN hV lo hi hlo),
    primeBand_gridA_biUnion hN hV hlo hle]

lemma primeBand_subset_primeBinY {N : ℕ} {V a b lo hi : ℝ}
    (hlo : V ^ a ≤ lo) (hhi : hi ≤ V ^ b) :
    primeBand N lo hi ⊆ primeBinY V a b := fun p hp => by
  rcases Finset.mem_filter.mp hp with ⟨_, hpP, _, _, hplo, hphi⟩
  exact mem_primeBinY_iff.mpr ⟨hpP, hlo.trans hplo, lt_of_lt_of_le hphi hhi⟩

lemma primeBand_subset_Ico_primes {N : ℕ} {lo hi hi' : ℝ} (hhi : hi ≤ hi') :
    primeBand N lo hi ⊆ (Finset.Ico (Nat.ceil lo) (Nat.ceil hi')).filter Nat.Prime := fun p hp => by
  rcases Finset.mem_filter.mp hp with ⟨_, hpP, _, _, hplo, hphi⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
    ⟨Nat.ceil_le.mpr hplo, Nat.lt_ceil.mpr (lt_of_lt_of_le hphi hhi)⟩, hpP⟩

lemma Wlevel_succ_le_Vbar_tenth {k N : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N) :
    Wlevel (k + 1) N ≤ (Qlevel N / spec.Vs.prod) ^ (1 / 10 : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hV_ge_W : Wlevel k N ≤ Qlevel N / spec.Vs.prod := spec.Vbar_ge_W hN1
  have hW1 : 1 ≤ Wlevel k N := Wlevel_ge_one k hN1
  have h1 : Wlevel (k + 1) N ≤ (Wlevel k N) ^ (1 / 10 : ℝ) := by
    unfold Wlevel
    rw [← Real.rpow_mul hNpos.le]
    refine Real.rpow_le_rpow_of_exponent_le hN1R ?_
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega, pow_succ]
    have hδ0 : 0 ≤ δ₀ ^ (1 + k) := pow_nonneg δ₀_pos.le _
    have hδ10 : δ₀ ≤ 1 / 10 := δ₀_lt_tenth.le
    nlinarith
  exact h1.trans (Real.rpow_le_rpow (by linarith) hV_ge_W (by norm_num))

lemma Wlevel_succ2_le_succ {k N : ℕ} (hN : 1 ≤ N) :
    Wlevel (k + 2) N ≤ Wlevel (k + 1) N := by
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  unfold Wlevel
  refine Real.rpow_le_rpow_of_exponent_le hN1R ?_
  rw [show 1 + (k + 2) = (1 + (k + 1)) + 1 by omega, pow_succ]
  have hδ0 : 0 ≤ δ₀ ^ (1 + (k + 1)) := pow_nonneg δ₀_pos.le _
  have hδ1 : δ₀ ≤ 1 := by unfold δ₀; norm_num
  nlinarith

lemma gridAlphaA_ge_W_succ {k N : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N)
    {a : ℝ} (ha : 1 / 5 ≤ a) (j : ℕ) :
    Wlevel (k + 1) N ≤ gridAlphaA N (Qlevel N / spec.Vs.prod) a j := by
  have hN1 : 1 ≤ N := by omega
  have hV1 : 1 ≤ Qlevel N / spec.Vs.prod := (Wlevel_ge_one k hN1).trans (spec.Vbar_ge_W hN1)
  have h1 := Wlevel_succ_le_Vbar_tenth hN spec
  have h2 : (Qlevel N / spec.Vs.prod) ^ (1 / 10 : ℝ) ≤ (Qlevel N / spec.Vs.prod) ^ a :=
    Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have h3 : (Qlevel N / spec.Vs.prod) ^ a ≤ gridAlphaA N (Qlevel N / spec.Vs.prod) a j := by
    unfold gridAlphaA
    exact le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) a)
      (one_le_pow₀ (Δgrid_gt_one hN).le)
  exact (h1.trans h2).trans h3

lemma gridAlphaA_ge_W_succ2 {k N : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N)
    {a : ℝ} (ha : 1 / 5 ≤ a) (j : ℕ) :
    Wlevel (k + 2) N ≤ gridAlphaA N (Qlevel N / spec.Vs.prod) a j :=
  (Wlevel_succ2_le_succ (by omega)).trans (gridAlphaA_ge_W_succ hN spec ha j)

lemma gridAlphaA_insertOne_prod_le {k N : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N)
    {a b : ℝ} (hab : a < b) (hb : b ≤ 4 / 5) {j : ℕ}
    (hj : j ≤ gridTopIdxA N (Qlevel N / spec.Vs.prod) a b) :
    spec.Vs.prod * gridAlphaA N (Qlevel N / spec.Vs.prod) a j * Wlevel (k + 1) N ≤ Qlevel N := by
  have hN1 : 1 ≤ N := by omega
  have hprod_pos : 0 < spec.Vs.prod :=
    List.prod_pos fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  set Vbar := Qlevel N / spec.Vs.prod
  have hV1 : 1 < Vbar := lt_of_lt_of_le
    (by unfold Wlevel; exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < N)) (pow_pos δ₀_pos _))
    (spec.Vbar_ge_W hN1)
  have hα_le : gridAlphaA N Vbar a j ≤ Vbar ^ b := gridAlphaA_le_of_le_top hN hV1 hab hj
  have hW_le : Wlevel (k + 1) N ≤ Vbar ^ (1 / 10 : ℝ) := Wlevel_succ_le_Vbar_tenth hN spec
  have hmul : gridAlphaA N Vbar a j * Wlevel (k + 1) N ≤ Vbar := by
    calc gridAlphaA N Vbar a j * Wlevel (k + 1) N
        ≤ Vbar ^ b * Vbar ^ (1 / 10 : ℝ) :=
          mul_le_mul hα_le hW_le (Wlevel_pos (k + 1) hN1).le (Real.rpow_nonneg (by linarith) b)
      _ = Vbar ^ (b + 1 / 10) := (Real.rpow_add (by linarith) b (1 / 10)).symm
      _ ≤ Vbar ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1.le (by linarith)
      _ = Vbar := Real.rpow_one _
  calc spec.Vs.prod * gridAlphaA N Vbar a j * Wlevel (k + 1) N
      = spec.Vs.prod * (gridAlphaA N Vbar a j * Wlevel (k + 1) N) := by ring
    _ ≤ spec.Vs.prod * Vbar := mul_le_mul_of_nonneg_left hmul hprod_pos.le
    _ = Qlevel N := mul_div_cancel₀ _ hprod_pos.ne'

lemma gridAlphaA_insertTwo_prod_le {k N : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N)
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hb12 : b₁ + b₂ ≤ 4 / 5)
    {j m : ℕ} (hj : j ≤ gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁)
    (hm : m ≤ gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂) :
    spec.Vs.prod * gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ j *
      gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ m * Wlevel (k + 2) N ≤ Qlevel N := by
  have hN1 : 1 ≤ N := by omega
  have hprod_pos : 0 < spec.Vs.prod :=
    List.prod_pos fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  set Vbar := Qlevel N / spec.Vs.prod
  have hV1 : 1 < Vbar := lt_of_lt_of_le
    (by unfold Wlevel; exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < N)) (pow_pos δ₀_pos _))
    (spec.Vbar_ge_W hN1)
  have hα_le : gridAlphaA N Vbar a₁ j ≤ Vbar ^ b₁ := gridAlphaA_le_of_le_top hN hV1 hab₁ hj
  have hβ_le : gridAlphaA N Vbar a₂ m ≤ Vbar ^ b₂ := gridAlphaA_le_of_le_top hN hV1 hab₂ hm
  have hW_le : Wlevel (k + 2) N ≤ Vbar ^ (1 / 10 : ℝ) :=
    (Wlevel_succ2_le_succ hN1).trans (Wlevel_succ_le_Vbar_tenth hN spec)
  have hαβ_le : gridAlphaA N Vbar a₁ j * gridAlphaA N Vbar a₂ m ≤ Vbar ^ (b₁ + b₂) := by
    calc gridAlphaA N Vbar a₁ j * gridAlphaA N Vbar a₂ m
        ≤ Vbar ^ b₁ * Vbar ^ b₂ :=
          mul_le_mul hα_le hβ_le (gridAlphaA_pos hN (by linarith) m).le (Real.rpow_nonneg (by linarith) b₁)
      _ = Vbar ^ (b₁ + b₂) := (Real.rpow_add (by linarith) b₁ b₂).symm
  have hmul : gridAlphaA N Vbar a₁ j * gridAlphaA N Vbar a₂ m * Wlevel (k + 2) N ≤ Vbar := by
    calc gridAlphaA N Vbar a₁ j * gridAlphaA N Vbar a₂ m * Wlevel (k + 2) N
        ≤ Vbar ^ (b₁ + b₂) * Vbar ^ (1 / 10 : ℝ) :=
          mul_le_mul hαβ_le hW_le (Wlevel_pos (k + 2) hN1).le (Real.rpow_nonneg (by linarith) _)
      _ = Vbar ^ (b₁ + b₂ + 1 / 10) := (Real.rpow_add (by linarith) (b₁ + b₂) (1 / 10)).symm
      _ ≤ Vbar ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1.le (by linarith)
      _ = Vbar := Real.rpow_one _
  calc spec.Vs.prod * gridAlphaA N Vbar a₁ j * gridAlphaA N Vbar a₂ m * Wlevel (k + 2) N
      = spec.Vs.prod * (gridAlphaA N Vbar a₁ j * gridAlphaA N Vbar a₂ m * Wlevel (k + 2) N) := by ring
    _ ≤ spec.Vs.prod * Vbar := mul_le_mul_of_nonneg_left hmul hprod_pos.le
    _ = Qlevel N := mul_div_cancel₀ _ hprod_pos.ne'

/-! ### 2. Uniform 2D Grid Readiness (`GridReady2`) and `dBar` Band Bounds -/

structure GridReady2 (k N : ℕ) (spec : FactorSpec k N) (a₁ b₁ a₂ b₂ δ : ℝ) : Prop where
  hlogN_ge4 : 4 ≤ Real.log (N : ℝ)
  hV_gt1 : 1 < Qlevel N / spec.Vs.prod
  hV_le_N : Qlevel N / spec.Vs.prod ≤ (N : ℝ)
  hV_ge_N : (N : ℝ) ^ (δ₀ ^ (1 + k)) ≤ Qlevel N / spec.Vs.prod
  hlog_ratio : 10 * ((k : ℝ) + 12) * Real.log (Δgrid N) / Real.log (Qlevel N / spec.Vs.prod) ≤ δ
  hr₁_ge : k + 2 ≤ gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁
  hr₂_ge : k + 2 ≤ gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂
  hα0_ge_N : (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) ≤ gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ 0
  hβ0_ge_N : (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) ≤ gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ 0
  hα0_ge4 : 4 ≤ gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ 0
  hβ0_ge4 : 4 ≤ gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ 0
  hαr_le_V : gridAlphaA N (Qlevel N / spec.Vs.prod) a₁
      (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁) ≤ (Qlevel N / spec.Vs.prod) ^ b₁
  hβr_le_V : gridAlphaA N (Qlevel N / spec.Vs.prod) a₂
      (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂) ≤ (Qlevel N / spec.Vs.prod) ^ b₂
  hαr_mul_le_N : gridAlphaA N (Qlevel N / spec.Vs.prod) a₁
      (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁) * (Δgrid N) ^ (k + 1) ≤ (N : ℝ)
  hβr_mul_le_N : gridAlphaA N (Qlevel N / spec.Vs.prod) a₂
      (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂) * (Δgrid N) ^ (k + 1) ≤ (N : ℝ)
  hα0_mul_le_N : gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ 0 * (Δgrid N) ^ k ≤ (N : ℝ)
  hβ0_mul_le_N : gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ 0 * (Δgrid N) ^ k ≤ (N : ℝ)

lemma exists_gridReady2 (k : ℕ) {a₁ b₁ a₂ b₂ δ : ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ < b₁) (ha₂ : 1 / 5 ≤ a₂) (hab₂ : a₂ < b₂)
    (hb12 : b₁ + b₂ ≤ 4 / 5) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ N_grid : ℕ, 4 ≤ N_grid ∧ ∀ N : ℕ, N_grid ≤ N → ∀ spec : FactorSpec k N,
      GridReady2 k N spec a₁ b₁ a₂ b₂ δ := by
  set α_w : ℝ := δ₀ ^ (1 + k)
  have hαw_pos : 0 < α_w := pow_pos δ₀_pos _
  set α_p : ℝ := α_w / 10
  have hαp_pos : 0 < α_p := by dsimp [α_p]; positivity
  set d_min : ℝ := min (b₁ - a₁) (b₂ - a₂)
  have hd_pos : 0 < d_min := lt_min (sub_pos.mpr hab₁) (sub_pos.mpr hab₂)
  set L_grid : ℝ := max (max 4 ((10 * ((k : ℝ) + 12) / (α_w * δ)) + 1))
    (max ((((k : ℝ) + 3) / (d_min * α_w)) + 1) (Real.log 4 / α_p + 1))
  set N_grid : ℕ := max 4 (Nat.ceil (Real.exp L_grid))
  refine ⟨N_grid, le_max_left _ _, fun N hN spec => ?_⟩
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_ge_L : L_grid ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp L_grid ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
    calc L_grid = Real.log (Real.exp L_grid) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hlogN_ge4 : 4 ≤ Real.log (N : ℝ) :=
    ((le_max_left 4 _).trans (le_max_left _ _)).trans hlogN_ge_L
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by linarith
  set Vbar : ℝ := Qlevel N / spec.Vs.prod
  have hV_ge_N : (N : ℝ) ^ α_w ≤ Vbar := spec.Vbar_ge_W hN1
  have hV_le_N : Vbar ≤ (N : ℝ) := by
    have hV1 : 1 ≤ spec.Vs.prod := by
      have h1 : ∀ l : List ℝ, (∀ x ∈ l, 1 ≤ x) → 1 ≤ l.prod := fun l => by
        induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro h; simp only [List.prod_cons]
          have := h a List.mem_cons_self
          have := ih fun x hx => h x (List.mem_cons_of_mem a hx); nlinarith
      exact h1 spec.Vs fun V hV => (Wlevel_ge_one k hN1).trans (spec.ge_W V hV)
    exact (div_le_self (Qlevel_pos hN1).le hV1).trans (Qlevel_le_self hN1)
  have hV_gt1 : 1 < Vbar := lt_of_lt_of_le (Real.one_lt_rpow hNgt1 hαw_pos) hV_ge_N
  have hlogV_ge : α_w * Real.log (N : ℝ) ≤ Real.log Vbar := by
    calc α_w * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ α_w) := (Real.log_rpow hNpos α_w).symm
      _ ≤ Real.log Vbar := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hV_ge_N
  have hlogV_pos : 0 < Real.log Vbar := Real.log_pos hV_gt1
  have hlogΔ_pos : 0 < Real.log (Δgrid N) := Real.log_pos (Δgrid_gt_one hN2)
  have hlogΔ_le : Real.log (Δgrid N) ≤ 1 / (Real.log (N : ℝ)) ^ 4 := log_Δgrid_le hN2
  have hlog_ratio : 10 * ((k : ℝ) + 12) * Real.log (Δgrid N) / Real.log Vbar ≤ δ := by
    have h1 : 10 * ((k : ℝ) + 12) / (α_w * δ) ≤ Real.log (N : ℝ) := by
      have := ((le_max_right 4 _).trans (le_max_left _ _)).trans hlogN_ge_L; linarith
    have h2 : 10 * ((k : ℝ) + 12) / (α_w * δ) ≤ (Real.log (N : ℝ)) ^ 5 :=
      h1.trans (le_self_pow₀ hlogN_ge1 (by omega : 5 ≠ 0))
    have h3 : 10 * ((k : ℝ) + 12) ≤ δ * (α_w * (Real.log (N : ℝ)) ^ 5) := by
      have := (div_le_iff₀ (mul_pos hαw_pos hδ0)).mp h2; linarith
    rw [div_le_iff₀ hlogV_pos]
    calc 10 * ((k : ℝ) + 12) * Real.log (Δgrid N)
        ≤ 10 * ((k : ℝ) + 12) * (1 / (Real.log (N : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hlogΔ_le (by positivity)
      _ = 10 * ((k : ℝ) + 12) / (Real.log (N : ℝ)) ^ 4 := by ring
      _ ≤ (δ * (α_w * (Real.log (N : ℝ)) ^ 5)) / (Real.log (N : ℝ)) ^ 4 :=
          div_le_div_of_nonneg_right h3 (by positivity)
      _ = δ * (α_w * Real.log (N : ℝ)) := by field_simp [hlogN_pos.ne']
      _ ≤ δ * Real.log Vbar := mul_le_mul_of_nonneg_left hlogV_ge hδ0.le
  have hmk_r : ∀ a b : ℝ, d_min ≤ b - a → k + 2 ≤ gridTopIdxA N Vbar a b := fun a b hd => by
    have h1 : ((k : ℝ) + 3) / (d_min * α_w) ≤ Real.log (N : ℝ) := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hlogN_ge_L; linarith
    have h2 : ((k : ℝ) + 3) / (d_min * α_w) ≤ (Real.log (N : ℝ)) ^ 5 :=
      h1.trans (le_self_pow₀ hlogN_ge1 (by omega : 5 ≠ 0))
    have hmul : (k : ℝ) + 3 ≤ d_min * (α_w * (Real.log (N : ℝ)) ^ 5) := by
      have := (div_le_iff₀ (mul_pos hd_pos hαw_pos)).mp h2; linarith
    have h3 : (k : ℝ) + 2 ≤ (b - a) * Real.log Vbar / Real.log (Δgrid N) := by
      rw [le_div_iff₀ hlogΔ_pos]
      calc ((k : ℝ) + 2) * Real.log (Δgrid N)
          ≤ ((k : ℝ) + 3) * (1 / (Real.log (N : ℝ)) ^ 4) :=
            mul_le_mul (by linarith) hlogΔ_le hlogΔ_pos.le (by positivity)
        _ ≤ d_min * (α_w * (Real.log (N : ℝ)) ^ 5) * (1 / (Real.log (N : ℝ)) ^ 4) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = d_min * (α_w * Real.log (N : ℝ)) := by field_simp [hlogN_pos.ne']
        _ ≤ (b - a) * Real.log Vbar :=
            mul_le_mul hd hlogV_ge (mul_nonneg hαw_pos.le hlogN_pos.le) (by linarith)
    exact Nat.le_floor (by push_cast; exact h3)
  have hr₁_ge : k + 2 ≤ gridTopIdxA N Vbar a₁ b₁ := hmk_r a₁ b₁ (min_le_left _ _)
  have hr₂_ge : k + 2 ≤ gridTopIdxA N Vbar a₂ b₂ := hmk_r a₂ b₂ (min_le_right _ _)
  have hmk_a0_N : ∀ a : ℝ, 1 / 5 ≤ a → (N : ℝ) ^ α_p ≤ gridAlphaA N Vbar a 0 := fun a ha => by
    rw [gridAlphaA_zero]
    calc (N : ℝ) ^ α_p = ((N : ℝ) ^ α_w) ^ (1 / 10 : ℝ) := by
          dsimp [α_p]; rw [← Real.rpow_mul hNpos.le]; congr 1; ring
      _ ≤ Vbar ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hV_ge_N (by norm_num)
      _ ≤ Vbar ^ a := Real.rpow_le_rpow_of_exponent_le hV_gt1.le (by linarith)
  have hα0_ge_N := hmk_a0_N a₁ ha₁
  have hβ0_ge_N := hmk_a0_N a₂ ha₂
  have h4_le_Nα : (4 : ℝ) ≤ (N : ℝ) ^ α_p := by
    have h1 : Real.log 4 / α_p ≤ Real.log (N : ℝ) := by
      have := ((le_max_right _ _).trans (le_max_right _ _)).trans hlogN_ge_L; linarith
    have h2 : Real.log 4 ≤ Real.log ((N : ℝ) ^ α_p) := by
      rw [Real.log_rpow hNpos]; linarith [(div_le_iff₀ hαp_pos).mp h1]
    exact (Real.log_le_log_iff (by norm_num) (by positivity)).mp h2
  have hα0_ge4 : 4 ≤ gridAlphaA N Vbar a₁ 0 := h4_le_Nα.trans hα0_ge_N
  have hβ0_ge4 : 4 ≤ gridAlphaA N Vbar a₂ 0 := h4_le_Nα.trans hβ0_ge_N
  have hαr_le_V := gridAlphaA_le_of_le_top hN2 hV_gt1 hab₁ (le_refl (gridTopIdxA N Vbar a₁ b₁))
  have hβr_le_V := gridAlphaA_le_of_le_top hN2 hV_gt1 hab₂ (le_refl (gridTopIdxA N Vbar a₂ b₂))
  have hΔ1 : (Δgrid N) ^ (k + 1) ≤ Real.exp 1 := by
    have h1' : 10 * ((k : ℝ) + 12) / (α_w * δ) ≤ Real.log (N : ℝ) := by
      have := ((le_max_right 4 _).trans (le_max_left _ _)).trans hlogN_ge_L; linarith
    have hαw_le1 : α_w ≤ 1 := pow_le_one₀ δ₀_pos.le (by unfold δ₀; norm_num)
    have h2' : 10 * ((k : ℝ) + 12) ≤ Real.log (N : ℝ) := by
      have hαδ_le1 : α_w * δ ≤ 1 := by nlinarith only [hαw_le1, hδ1, hδ0, hαw_pos]
      have h3' := (div_le_iff₀ (mul_pos hαw_pos hδ0)).mp h1'
      nlinarith only [h3', hαδ_le1, hlogN_pos]
    have h4 : 10 * ((k : ℝ) + 12) ≤ (Real.log (N : ℝ)) ^ 4 :=
      h2'.trans (le_self_pow₀ hlogN_ge1 (by omega : 4 ≠ 0))
    have hkk : ((k + 1 : ℕ) : ℝ) ≤ 10 * ((k : ℝ) + 12) := by push_cast; linarith
    have hlog_le1 : ((k + 1 : ℕ) : ℝ) * Real.log (Δgrid N) ≤ 1 := by
      calc ((k + 1 : ℕ) : ℝ) * Real.log (Δgrid N)
          ≤ 10 * ((k : ℝ) + 12) * (1 / (Real.log (N : ℝ)) ^ 4) :=
            mul_le_mul hkk hlogΔ_le hlogΔ_pos.le (by positivity)
        _ = 10 * ((k : ℝ) + 12) / (Real.log (N : ℝ)) ^ 4 := by ring
        _ ≤ 1 := (div_le_one (by positivity)).mpr h4
    rw [← Real.log_le_log_iff (pow_pos (Δgrid_pos hN2) _) (Real.exp_pos 1), Real.log_pow, Real.log_exp]
    exact hlog_le1
  have hexp_le : Real.exp 1 ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
    rw [← Real.log_le_log_iff (Real.exp_pos 1) (Real.rpow_pos_of_pos hNpos _),
      Real.log_exp, Real.log_rpow hNpos]
    linarith
  have hmk_mul_N : ∀ a b : ℝ, 1 / 5 ≤ a → a < b → b ≤ 3 / 5 →
      gridAlphaA N Vbar a (gridTopIdxA N Vbar a b) * (Δgrid N) ^ (k + 1) ≤ (N : ℝ) :=
    fun a b _ hab hb35 => by
      have hr_V := gridAlphaA_le_of_le_top hN2 hV_gt1 hab (le_refl (gridTopIdxA N Vbar a b))
      have h1 : Vbar ^ b ≤ (N : ℝ) ^ (3 / 5 : ℝ) :=
        (Real.rpow_le_rpow (by linarith) hV_le_N (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le hNgt1.le hb35)
      calc gridAlphaA N Vbar a (gridTopIdxA N Vbar a b) * (Δgrid N) ^ (k + 1)
          ≤ Vbar ^ b * Real.exp 1 :=
            mul_le_mul hr_V hΔ1 (pow_nonneg (Δgrid_pos hN2).le _) (by positivity)
        _ ≤ (N : ℝ) ^ (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) :=
            mul_le_mul h1 hexp_le (Real.exp_pos 1).le (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hαr_mul_le_N := hmk_mul_N a₁ b₁ ha₁ hab₁ (by linarith)
  have hβr_mul_le_N := hmk_mul_N a₂ b₂ ha₂ hab₂ (by linarith)
  have hα0_mul_le_N : gridAlphaA N Vbar a₁ 0 * (Δgrid N) ^ k ≤ (N : ℝ) :=
    (mul_le_mul ((gridAlphaA_strictMono hN2 (by linarith)).monotone (Nat.zero_le _))
      (pow_le_pow_right₀ (Δgrid_gt_one hN2).le (Nat.le_succ k))
      (pow_nonneg (Δgrid_pos hN2).le _) (gridAlphaA_pos hN2 (by linarith) _).le).trans hαr_mul_le_N
  have hβ0_mul_le_N : gridAlphaA N Vbar a₂ 0 * (Δgrid N) ^ k ≤ (N : ℝ) :=
    (mul_le_mul ((gridAlphaA_strictMono hN2 (by linarith)).monotone (Nat.zero_le _))
      (pow_le_pow_right₀ (Δgrid_gt_one hN2).le (Nat.le_succ k))
      (pow_nonneg (Δgrid_pos hN2).le _) (gridAlphaA_pos hN2 (by linarith) _).le).trans hβr_mul_le_N
  exact ⟨hlogN_ge4, hV_gt1, hV_le_N, hV_ge_N, hlog_ratio, hr₁_ge, hr₂_ge,
    hα0_ge_N, hβ0_ge_N, hα0_ge4, hβ0_ge4, hαr_le_V, hβr_le_V,
    hαr_mul_le_N, hβr_mul_le_N, hα0_mul_le_N, hβ0_mul_le_N⟩

lemma dBar_gridA_bands {k N d : ℕ} {a b : ℝ}
    (hN2 : 2 ≤ N) (ha : 1 / 5 ≤ a) (hab : a < b) (hb : b ≤ 4 / 5)
    (spec : FactorSpec k N) (hV_gt1 : 1 < Qlevel N / spec.Vs.prod)
    (hr_ge : k + 2 ≤ gridTopIdxA N (Qlevel N / spec.Vs.prod) a b)
    (hw : sigmaWeight N spec.Vs d ≠ 0) :
    let Vbar := Qlevel N / spec.Vs.prod
    let α := gridAlphaA N Vbar a
    let r := gridTopIdxA N Vbar a b
    α 0 ≤ (dBar N d) ^ a ∧ (dBar N d) ^ a ≤ α k ∧
    α k ≤ α r ∧ α r ≤ (dBar N d) ^ b ∧ (dBar N d) ^ b ≤ α r * (Δgrid N) ^ (k + 1) := by
  intro Vbar α r
  have hdb := spec.dBar_bounds hN2 hw
  have hΔk1 : 1 ≤ (Δgrid N) ^ k := one_le_pow₀ (Δgrid_gt_one hN2).le
  have hαr_le_V : α r ≤ Vbar ^ b := gridAlphaA_le_of_le_top hN2 hV_gt1 hab le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [α]; rw [gridAlphaA_zero]
    exact Real.rpow_le_rpow (by linarith) hdb.1 (by linarith)
  · calc (dBar N d) ^ a
        ≤ (Vbar * (Δgrid N) ^ k) ^ a := Real.rpow_le_rpow (by linarith [hdb.1]) hdb.2 (by linarith)
      _ = Vbar ^ a * ((Δgrid N) ^ k) ^ a := Real.mul_rpow (by linarith) (pow_nonneg (Δgrid_pos hN2).le _)
      _ ≤ Vbar ^ a * (Δgrid N) ^ k :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hΔk1 (by linarith))
            (Real.rpow_nonneg (by linarith) a)
  · have hr_k : k + 2 ≤ r := hr_ge
    exact (gridAlphaA_strictMono hN2 (by linarith)).monotone (by omega)
  · exact hαr_le_V.trans (Real.rpow_le_rpow (by linarith) hdb.1 (by linarith))
  · have htop := gridAlphaA_top_mul_Δ_gt hN2 hV_gt1 (a := a) (b := b)
    calc (dBar N d) ^ b
        ≤ (Vbar * (Δgrid N) ^ k) ^ b := Real.rpow_le_rpow (by linarith [hdb.1]) hdb.2 (by linarith)
      _ = Vbar ^ b * ((Δgrid N) ^ k) ^ b := Real.mul_rpow (by linarith) (pow_nonneg (Δgrid_pos hN2).le _)
      _ ≤ (α r * Δgrid N) * (Δgrid N) ^ k :=
          mul_le_mul htop.le (Real.rpow_le_self_of_one_le hΔk1 (by linarith))
            (Real.rpow_nonneg (pow_nonneg (Δgrid_pos hN2).le _) b)
            (mul_nonneg (gridAlphaA_pos hN2 (by linarith) r).le (Δgrid_pos hN2).le)
      _ = α r * (Δgrid N) ^ (k + 1) := by rw [pow_succ']; ring

/-! ### 3. Two-Prime `siftCount` Splitting, Top-Strip, Diagonal, and Bad `ThetaTerm` Bounds -/

lemma siftCount_twoPrime_le_ThetaTerm {k N d p₁ p₂ : ℕ} {z : ℝ}
    (hN : 4 ≤ N) (spec : FactorSpec k N) (hd : d ∈ Finset.Icc 1 N)
    (hw : sigmaWeight N spec.Vs d ≠ 0) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) :
    siftCount N (d * p₁ * p₂) z ≤
      ((Real.log (N : ℝ)) ^ 2 / ((p₁ : ℝ) * (p₂ : ℝ))) * ThetaTerm N d := by
  have hN2 : 2 ≤ N := by omega
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁.pos
  have hp₂_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp₂.pos
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hT_ge := ThetaTerm_ge_N_div hN spec hd hw
  calc siftCount N (d * p₁ * p₂) z
      ≤ (N : ℝ) / ((d * p₁ * p₂ : ℕ) : ℝ) :=
        siftCount_le_N_div hN (Nat.mul_pos (Nat.mul_pos hd1 hp₁.pos) hp₂.pos) z
    _ = ((N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) *
          ((Real.log (N : ℝ)) ^ 2 / ((p₁ : ℝ) * (p₂ : ℝ))) := by
        rw [Nat.cast_mul, Nat.cast_mul]
        field_simp [hd_pos.ne', hp₁_pos.ne', hp₂_pos.ne', hlogN.ne']
    _ ≤ ThetaTerm N d * ((Real.log (N : ℝ)) ^ 2 / ((p₁ : ℝ) * (p₂ : ℝ))) :=
        mul_le_mul_of_nonneg_right hT_ge (by positivity)
    _ = ((Real.log (N : ℝ)) ^ 2 / ((p₁ : ℝ) * (p₂ : ℝ))) * ThetaTerm N d := mul_comm _ _

lemma sum_rect_siftCount_le {k N d : ℕ} {S₁ S₂ : Finset ℕ} (z : ℕ → ℕ → ℝ)
    (hN : 4 ≤ N) (spec : FactorSpec k N) (hd : d ∈ Finset.Icc 1 N)
    (hw : sigmaWeight N spec.Vs d ≠ 0)
    (hS₁ : ∀ p ∈ S₁, p.Prime) (hS₂ : ∀ p ∈ S₂, p.Prime) :
    ∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂, siftCount N (d * p₁ * p₂) (z p₁ p₂) ≤
      (Real.log (N : ℝ)) ^ 2 * ThetaTerm N d *
        ((∑ p₁ ∈ S₁, (1 : ℝ) / (p₁ : ℝ)) * (∑ p₂ ∈ S₂, (1 : ℝ) / (p₂ : ℝ))) := by
  calc ∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂, siftCount N (d * p₁ * p₂) (z p₁ p₂)
      ≤ ∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂,
          ((Real.log (N : ℝ)) ^ 2 / ((p₁ : ℝ) * (p₂ : ℝ))) * ThetaTerm N d :=
        Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ =>
          siftCount_twoPrime_le_ThetaTerm hN spec hd hw (hS₁ p₁ hp₁) (hS₂ p₂ hp₂)
    _ = (Real.log (N : ℝ)) ^ 2 * ThetaTerm N d *
          ((∑ p₁ ∈ S₁, (1 : ℝ) / (p₁ : ℝ)) * (∑ p₂ ∈ S₂, (1 : ℝ) / (p₂ : ℝ))) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        simp only [div_eq_mul_inv, mul_inv]; ring

lemma sum_diag_siftCount_le {k N d r : ℕ} {Vbar a B_thin : ℝ} (z : ℕ → ℕ → ℝ)
    (hN : 4 ≤ N) (spec : FactorSpec k N) (hd : d ∈ Finset.Icc 1 N)
    (hw : sigmaWeight N spec.Vs d ≠ 0) (hV : 0 < Vbar) (hr1 : 1 ≤ r)
    (hB : ∀ j ∈ Finset.Icc 1 r,
      ∑ p ∈ primeBand N (gridAlphaA N Vbar a j / Δgrid N) (gridAlphaA N Vbar a j),
        (1 : ℝ) / (p : ℝ) ≤ B_thin)
    (htot : ∑ p ∈ primeBand N (gridAlphaA N Vbar a 0) (gridAlphaA N Vbar a r),
      (1 : ℝ) / (p : ℝ) ≤ 3) :
    ∑ j ∈ Finset.Icc 1 r,
      ∑ p₁ ∈ primeBand N (gridAlphaA N Vbar a j / Δgrid N) (gridAlphaA N Vbar a j),
        ∑ p₂ ∈ primeBand N (gridAlphaA N Vbar a j / Δgrid N) (gridAlphaA N Vbar a j),
          siftCount N (d * p₁ * p₂) (z p₁ p₂) ≤
      3 * B_thin * (Real.log (N : ℝ)) ^ 2 * ThetaTerm N d := by
  have hN2 : 2 ≤ N := by omega
  have hT_nn : 0 ≤ ThetaTerm N d := ThetaTerm_nonneg hN2 spec hw
  have hstep1 :
      ∑ j ∈ Finset.Icc 1 r,
        ∑ p₁ ∈ primeBand N (gridAlphaA N Vbar a j / Δgrid N) (gridAlphaA N Vbar a j),
          ∑ p₂ ∈ primeBand N (gridAlphaA N Vbar a j / Δgrid N) (gridAlphaA N Vbar a j),
            siftCount N (d * p₁ * p₂) (z p₁ p₂) ≤
      ∑ j ∈ Finset.Icc 1 r,
        (Real.log (N : ℝ)) ^ 2 * ThetaTerm N d *
          (B_thin * ∑ p₁ ∈ primeBand N (gridAlphaA N Vbar a j / Δgrid N) (gridAlphaA N Vbar a j),
            (1 : ℝ) / (p₁ : ℝ)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have h1 := sum_rect_siftCount_le
      (S₁ := primeBand N (gridAlphaA N Vbar a j / Δgrid N) (gridAlphaA N Vbar a j))
      (S₂ := primeBand N (gridAlphaA N Vbar a j / Δgrid N) (gridAlphaA N Vbar a j))
      z hN spec hd hw
      (fun p hp => (Finset.mem_filter.mp hp).2.1) (fun p hp => (Finset.mem_filter.mp hp).2.1)
    have hnn : 0 ≤ ∑ p₁ ∈ primeBand N (gridAlphaA N Vbar a j / Δgrid N) (gridAlphaA N Vbar a j),
        (1 : ℝ) / (p₁ : ℝ) := Finset.sum_nonneg fun p _ => by positivity
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) hT_nn))
    rw [mul_comm B_thin]
    exact mul_le_mul_of_nonneg_left (hB j hj) hnn
  have hB_nn : 0 ≤ B_thin := (Finset.sum_nonneg fun p _ => by positivity).trans
    (hB 1 (Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩))
  calc _ ≤ (Real.log (N : ℝ)) ^ 2 * ThetaTerm N d * (B_thin *
          ∑ j ∈ Finset.Icc 1 r,
            ∑ p₁ ∈ primeBand N (gridAlphaA N Vbar a j / Δgrid N) (gridAlphaA N Vbar a j),
              (1 : ℝ) / (p₁ : ℝ)) := by
        refine hstep1.trans_eq ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = (Real.log (N : ℝ)) ^ 2 * ThetaTerm N d * (B_thin *
          ∑ p₁ ∈ primeBand N (gridAlphaA N Vbar a 0) (gridAlphaA N Vbar a r),
            (1 : ℝ) / (p₁ : ℝ)) := by
        rw [sum_gridA_primeBand_eq hN2 hV le_rfl hr1]
    _ ≤ (Real.log (N : ℝ)) ^ 2 * ThetaTerm N d * (B_thin * 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htot hB_nn)
          (mul_nonneg (sq_nonneg _) hT_nn)
    _ = 3 * B_thin * (Real.log (N : ℝ)) ^ 2 * ThetaTerm N d := by ring

/-- Split a rectangle `siftCount` sum into the interior `r₁ × r₂` fine-grid sum plus two thin top strips. -/
lemma twoPrime_split_rect_siftCount {N d r₁ r₂ : ℕ} {Vbar a₁ a₂ lo₁ hi₁ lo₂ hi₂ : ℝ}
    (hN2 : 2 ≤ N) (hV : 0 < Vbar) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hα0 : gridAlphaA N Vbar a₁ 0 ≤ lo₁) (hαr_N : gridAlphaA N Vbar a₁ r₁ ≤ (N : ℝ))
    (hβ0 : gridAlphaA N Vbar a₂ 0 ≤ lo₂) (hβr_N : gridAlphaA N Vbar a₂ r₂ ≤ (N : ℝ))
    (z : ℕ → ℕ → ℝ) :
    let α := gridAlphaA N Vbar a₁
    let β := gridAlphaA N Vbar a₂
    ∑ p₁ ∈ siftBand N d lo₁ hi₁, ∑ p₂ ∈ siftBand N d lo₂ hi₂, siftCount N (d * p₁ * p₂) (z p₁ p₂) ≤
      (∑ j ∈ Finset.Icc 1 r₁, ∑ m ∈ Finset.Icc 1 r₂,
        ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
          ∑ p₂ ∈ primeBand N (β m / Δgrid N) (β m), siftCount N (d * p₁ * p₂) (z p₁ p₂)) +
      (∑ p₁ ∈ siftBand N d (α r₁) hi₁, ∑ p₂ ∈ siftBand N d lo₂ hi₂,
        siftCount N (d * p₁ * p₂) (z p₁ p₂)) +
      (∑ p₁ ∈ siftBand N d lo₁ hi₁, ∑ p₂ ∈ siftBand N d (β r₂) hi₂,
        siftCount N (d * p₁ * p₂) (z p₁ p₂)) := by
  intro α β
  set B₁ := siftBand N d lo₁ hi₁
  set B₂ := siftBand N d lo₂ hi₂
  have hsp1 : ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂, siftCount N (d * p₁ * p₂) (z p₁ p₂) =
      (∑ p₁ ∈ B₁.filter (fun p : ℕ => (p : ℝ) < α r₁),
        ∑ p₂ ∈ B₂, siftCount N (d * p₁ * p₂) (z p₁ p₂)) +
      (∑ p₁ ∈ B₁.filter (fun p : ℕ => ¬ (p : ℝ) < α r₁),
        ∑ p₂ ∈ B₂, siftCount N (d * p₁ * p₂) (z p₁ p₂)) :=
    (Finset.sum_filter_add_sum_filter_not B₁ (fun p : ℕ => (p : ℝ) < α r₁) _).symm
  have htop1 :
      ∑ p₁ ∈ B₁.filter (fun p : ℕ => ¬ (p : ℝ) < α r₁),
        ∑ p₂ ∈ B₂, siftCount N (d * p₁ * p₂) (z p₁ p₂) ≤
      ∑ p₁ ∈ siftBand N d (α r₁) hi₁, ∑ p₂ ∈ B₂, siftCount N (d * p₁ * p₂) (z p₁ p₂) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => siftCount_nonneg _ _ _
    rcases Finset.mem_filter.mp hp with ⟨hpB, hge⟩
    rcases mem_siftBand.mp hpB with ⟨hpP, hp2, hpnd, _, hhi⟩
    exact mem_siftBand.mpr ⟨hpP, hp2, hpnd, le_of_not_gt hge, hhi⟩
  have hsp2 :
      ∑ p₁ ∈ B₁.filter (fun p : ℕ => (p : ℝ) < α r₁),
        ∑ p₂ ∈ B₂, siftCount N (d * p₁ * p₂) (z p₁ p₂) =
      (∑ p₁ ∈ B₁.filter (fun p : ℕ => (p : ℝ) < α r₁),
        ∑ p₂ ∈ B₂.filter (fun p : ℕ => (p : ℝ) < β r₂), siftCount N (d * p₁ * p₂) (z p₁ p₂)) +
      (∑ p₁ ∈ B₁.filter (fun p : ℕ => (p : ℝ) < α r₁),
        ∑ p₂ ∈ B₂.filter (fun p : ℕ => ¬ (p : ℝ) < β r₂), siftCount N (d * p₁ * p₂) (z p₁ p₂)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p₁ _ =>
      (Finset.sum_filter_add_sum_filter_not B₂ (fun p : ℕ => (p : ℝ) < β r₂) _).symm
  have htop2 :
      ∑ p₁ ∈ B₁.filter (fun p : ℕ => (p : ℝ) < α r₁),
        ∑ p₂ ∈ B₂.filter (fun p : ℕ => ¬ (p : ℝ) < β r₂), siftCount N (d * p₁ * p₂) (z p₁ p₂) ≤
      ∑ p₁ ∈ B₁, ∑ p₂ ∈ siftBand N d (β r₂) hi₂, siftCount N (d * p₁ * p₂) (z p₁ p₂) := by
    have hsub₂ : B₂.filter (fun p : ℕ => ¬ (p : ℝ) < β r₂) ⊆ siftBand N d (β r₂) hi₂ := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpB, hge⟩
      rcases mem_siftBand.mp hpB with ⟨hpP, hp2, hpnd, _, hhi⟩
      exact mem_siftBand.mpr ⟨hpP, hp2, hpnd, le_of_not_gt hge, hhi⟩
    refine (Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum_of_subset_of_nonneg hsub₂
      fun _ _ _ => siftCount_nonneg _ _ _).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => siftCount_nonneg _ _ _
  have hsub₁_pb : B₁.filter (fun p : ℕ => (p : ℝ) < α r₁) ⊆ primeBand N (α 0) (α r₁) := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hpB, hlt⟩
    rcases mem_siftBand.mp hpB with ⟨hpP, hp2, hpnd, hlo, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hpP.one_le, by exact_mod_cast (lt_of_lt_of_le hlt hαr_N).le⟩,
      hpP, hp2, fun h => hpnd (dvd_mul_of_dvd_left h d), hα0.trans hlo, hlt⟩
  have hsub₂_pb : B₂.filter (fun p : ℕ => (p : ℝ) < β r₂) ⊆ primeBand N (β 0) (β r₂) := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hpB, hlt⟩
    rcases mem_siftBand.mp hpB with ⟨hpP, hp2, hpnd, hlo, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hpP.one_le, by exact_mod_cast (lt_of_lt_of_le hlt hβr_N).le⟩,
      hpP, hp2, fun h => hpnd (dvd_mul_of_dvd_left h d), hβ0.trans hlo, hlt⟩
  have hmain :
      ∑ p₁ ∈ B₁.filter (fun p : ℕ => (p : ℝ) < α r₁),
        ∑ p₂ ∈ B₂.filter (fun p : ℕ => (p : ℝ) < β r₂), siftCount N (d * p₁ * p₂) (z p₁ p₂) ≤
      ∑ j ∈ Finset.Icc 1 r₁, ∑ m ∈ Finset.Icc 1 r₂,
        ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
          ∑ p₂ ∈ primeBand N (β m / Δgrid N) (β m), siftCount N (d * p₁ * p₂) (z p₁ p₂) := by
    have h1 :
        ∑ p₁ ∈ B₁.filter (fun p : ℕ => (p : ℝ) < α r₁),
          ∑ p₂ ∈ B₂.filter (fun p : ℕ => (p : ℝ) < β r₂), siftCount N (d * p₁ * p₂) (z p₁ p₂) ≤
        ∑ p₁ ∈ primeBand N (α 0) (α r₁), ∑ p₂ ∈ primeBand N (β 0) (β r₂),
          siftCount N (d * p₁ * p₂) (z p₁ p₂) := by
      refine (Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum_of_subset_of_nonneg hsub₂_pb
        fun _ _ _ => siftCount_nonneg _ _ _).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub₁_pb fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => siftCount_nonneg _ _ _
    refine h1.trans_eq ?_
    rw [← sum_gridA_primeBand_eq hN2 hV le_rfl hr₁ (a := a₁)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner : ∀ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
        ∑ p₂ ∈ primeBand N (β 0) (β r₂), siftCount N (d * p₁ * p₂) (z p₁ p₂) =
        ∑ m ∈ Finset.Icc 1 r₂, ∑ p₂ ∈ primeBand N (β m / Δgrid N) (β m),
          siftCount N (d * p₁ * p₂) (z p₁ p₂) := fun p₁ _ =>
      (sum_gridA_primeBand_eq hN2 hV le_rfl hr₂ (a := a₂) _).symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  linarith

/-- Split a triangle `siftCount` sum (`p₁ < p₂`) into off-diagonal fine-grid cells, diagonal cells,
and two thin top strips. -/
lemma twoPrime_split_tri_siftCount {N d r : ℕ} {Vbar a lo hi : ℝ}
    (hN2 : 2 ≤ N) (hV : 0 < Vbar) (hr : 1 ≤ r)
    (hα0 : gridAlphaA N Vbar a 0 ≤ lo) (hαr_N : gridAlphaA N Vbar a r ≤ (N : ℝ))
    (z : ℕ → ℕ → ℝ) :
    let α := gridAlphaA N Vbar a
    ∑ p₁ ∈ siftBand N d lo hi, ∑ p₂ ∈ (siftBand N d lo hi).filter (p₁ < ·),
        siftCount N (d * p₁ * p₂) (z p₁ p₂) ≤
      (∑ j ∈ Finset.Icc 1 r, ∑ m ∈ Finset.Icc (j + 1) r,
        ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
          ∑ p₂ ∈ primeBand N (α m / Δgrid N) (α m), siftCount N (d * p₁ * p₂) (z p₁ p₂)) +
      (∑ j ∈ Finset.Icc 1 r,
        ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
          ∑ p₂ ∈ primeBand N (α j / Δgrid N) (α j), siftCount N (d * p₁ * p₂) (z p₁ p₂)) +
      (∑ p₁ ∈ siftBand N d (α r) hi, ∑ p₂ ∈ siftBand N d lo hi,
        siftCount N (d * p₁ * p₂) (z p₁ p₂)) +
      (∑ p₁ ∈ siftBand N d lo hi, ∑ p₂ ∈ siftBand N d (α r) hi,
        siftCount N (d * p₁ * p₂) (z p₁ p₂)) := by
  intro α
  set B := siftBand N d lo hi
  have hsp1 : ∑ p₁ ∈ B, ∑ p₂ ∈ B.filter (p₁ < ·), siftCount N (d * p₁ * p₂) (z p₁ p₂) =
      (∑ p₁ ∈ B.filter (fun p : ℕ => (p : ℝ) < α r),
        ∑ p₂ ∈ B.filter (p₁ < ·), siftCount N (d * p₁ * p₂) (z p₁ p₂)) +
      (∑ p₁ ∈ B.filter (fun p : ℕ => ¬ (p : ℝ) < α r),
        ∑ p₂ ∈ B.filter (p₁ < ·), siftCount N (d * p₁ * p₂) (z p₁ p₂)) :=
    (Finset.sum_filter_add_sum_filter_not B (fun p : ℕ => (p : ℝ) < α r) _).symm
  have htop1 :
      ∑ p₁ ∈ B.filter (fun p : ℕ => ¬ (p : ℝ) < α r),
        ∑ p₂ ∈ B.filter (p₁ < ·), siftCount N (d * p₁ * p₂) (z p₁ p₂) ≤
      ∑ p₁ ∈ siftBand N d (α r) hi, ∑ p₂ ∈ B, siftCount N (d * p₁ * p₂) (z p₁ p₂) := by
    refine (Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ => siftCount_nonneg _ _ _).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => siftCount_nonneg _ _ _
    rcases Finset.mem_filter.mp hp with ⟨hpB, hge⟩
    rcases mem_siftBand.mp hpB with ⟨hpP, hp2, hpnd, _, hhi⟩
    exact mem_siftBand.mpr ⟨hpP, hp2, hpnd, le_of_not_gt hge, hhi⟩
  have hsp2 :
      ∑ p₁ ∈ B.filter (fun p : ℕ => (p : ℝ) < α r),
        ∑ p₂ ∈ B.filter (p₁ < ·), siftCount N (d * p₁ * p₂) (z p₁ p₂) =
      (∑ p₁ ∈ B.filter (fun p : ℕ => (p : ℝ) < α r),
        ∑ p₂ ∈ (B.filter (p₁ < ·)).filter (fun p : ℕ => (p : ℝ) < α r),
          siftCount N (d * p₁ * p₂) (z p₁ p₂)) +
      (∑ p₁ ∈ B.filter (fun p : ℕ => (p : ℝ) < α r),
        ∑ p₂ ∈ (B.filter (p₁ < ·)).filter (fun p : ℕ => ¬ (p : ℝ) < α r),
          siftCount N (d * p₁ * p₂) (z p₁ p₂)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p₁ _ =>
      (Finset.sum_filter_add_sum_filter_not (B.filter (p₁ < ·)) (fun p : ℕ => (p : ℝ) < α r) _).symm
  have htop2 :
      ∑ p₁ ∈ B.filter (fun p : ℕ => (p : ℝ) < α r),
        ∑ p₂ ∈ (B.filter (p₁ < ·)).filter (fun p : ℕ => ¬ (p : ℝ) < α r),
          siftCount N (d * p₁ * p₂) (z p₁ p₂) ≤
      ∑ p₁ ∈ B, ∑ p₂ ∈ siftBand N d (α r) hi, siftCount N (d * p₁ * p₂) (z p₁ p₂) := by
    have hsub2 : ∀ p₁ : ℕ, (B.filter (p₁ < ·)).filter (fun p : ℕ => ¬ (p : ℝ) < α r) ⊆
        siftBand N d (α r) hi := fun p₁ p₂ hp₂ => by
      rcases Finset.mem_filter.mp hp₂ with ⟨hp₂', hge⟩
      rcases mem_siftBand.mp (Finset.mem_filter.mp hp₂').1 with ⟨hpP, hp2, hpnd, _, hhi⟩
      exact mem_siftBand.mpr ⟨hpP, hp2, hpnd, le_of_not_gt hge, hhi⟩
    refine (Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum_of_subset_of_nonneg (hsub2 p₁)
      fun _ _ _ => siftCount_nonneg _ _ _).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => siftCount_nonneg _ _ _
  have hsub_pb : B.filter (fun p : ℕ => (p : ℝ) < α r) ⊆ primeBand N (α 0) (α r) := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hpB, hlt⟩
    rcases mem_siftBand.mp hpB with ⟨hpP, hp2, hpnd, hlo, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hpP.one_le, by exact_mod_cast (lt_of_lt_of_le hlt hαr_N).le⟩,
      hpP, hp2, fun h => hpnd (dvd_mul_of_dvd_left h d), hα0.trans hlo, hlt⟩
  have hmain :
      ∑ p₁ ∈ B.filter (fun p : ℕ => (p : ℝ) < α r),
        ∑ p₂ ∈ (B.filter (p₁ < ·)).filter (fun p : ℕ => (p : ℝ) < α r),
          siftCount N (d * p₁ * p₂) (z p₁ p₂) ≤
      (∑ j ∈ Finset.Icc 1 r, ∑ m ∈ Finset.Icc (j + 1) r,
        ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
          ∑ p₂ ∈ primeBand N (α m / Δgrid N) (α m), siftCount N (d * p₁ * p₂) (z p₁ p₂)) +
      (∑ j ∈ Finset.Icc 1 r,
        ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
          ∑ p₂ ∈ primeBand N (α j / Δgrid N) (α j), siftCount N (d * p₁ * p₂) (z p₁ p₂)) := by
    have h1 :
        ∑ p₁ ∈ B.filter (fun p : ℕ => (p : ℝ) < α r),
          ∑ p₂ ∈ (B.filter (p₁ < ·)).filter (fun p : ℕ => (p : ℝ) < α r),
            siftCount N (d * p₁ * p₂) (z p₁ p₂) ≤
        ∑ p₁ ∈ primeBand N (α 0) (α r),
          ∑ p₂ ∈ (primeBand N (α 0) (α r)).filter (p₁ < ·),
            siftCount N (d * p₁ * p₂) (z p₁ p₂) := by
      have hsub2 : ∀ p₁ : ℕ, (B.filter (p₁ < ·)).filter (fun p : ℕ => (p : ℝ) < α r) ⊆
          (primeBand N (α 0) (α r)).filter (p₁ < ·) := fun p₁ p₂ hp₂ => by
        rcases Finset.mem_filter.mp hp₂ with ⟨hp₂', hlt⟩
        rcases Finset.mem_filter.mp hp₂' with ⟨hp₂B, h12⟩
        exact Finset.mem_filter.mpr ⟨hsub_pb (Finset.mem_filter.mpr ⟨hp₂B, hlt⟩), h12⟩
      refine (Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum_of_subset_of_nonneg (hsub2 p₁)
        fun _ _ _ => siftCount_nonneg _ _ _).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_pb fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => siftCount_nonneg _ _ _
    refine h1.trans ?_
    rw [← sum_gridA_primeBand_eq hN2 hV le_rfl hr (a := a), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjr⟩
    have hinner : ∀ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
        ∑ p₂ ∈ (primeBand N (α 0) (α r)).filter (p₁ < ·), siftCount N (d * p₁ * p₂) (z p₁ p₂) ≤
        (∑ m ∈ Finset.Icc (j + 1) r, ∑ p₂ ∈ primeBand N (α m / Δgrid N) (α m),
          siftCount N (d * p₁ * p₂) (z p₁ p₂)) +
        ∑ p₂ ∈ primeBand N (α j / Δgrid N) (α j), siftCount N (d * p₁ * p₂) (z p₁ p₂) :=
      fun p₁ hp₁ => by
        have hp₁_lo : α (j - 1) ≤ (p₁ : ℝ) := by
          have := (Finset.mem_filter.mp hp₁).2.2.2.2.1
          dsimp only [α] at this ⊢
          rwa [show j = (j - 1) + 1 by omega, gridAlphaA_div_Δ N hN2] at this
        have hsub2 : (primeBand N (α 0) (α r)).filter (p₁ < ·) ⊆
            primeBand N (α (j - 1)) (α r) := fun p₂ hp₂ => by
          rcases Finset.mem_filter.mp hp₂ with ⟨hp₂B, h12⟩
          rcases Finset.mem_filter.mp hp₂B with ⟨hI, hpP, hp2, hpndN, _, hhi⟩
          have h12R : (p₁ : ℝ) < (p₂ : ℝ) := by exact_mod_cast h12
          exact Finset.mem_filter.mpr ⟨hI, hpP, hp2, hpndN, hp₁_lo.trans h12R.le, hhi⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub2
          (f := fun p₂ => siftCount N (d * p₁ * p₂) (z p₁ p₂)) fun _ _ _ => siftCount_nonneg _ _ _
        refine hle.trans_eq ?_
        rw [← sum_gridA_primeBand_eq hN2 hV hj1 hjr (a := a)]
        have hIcc : Finset.Icc j r = insert j (Finset.Icc (j + 1) r) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hj_not : j ∉ Finset.Icc (j + 1) r := by simp [Finset.mem_Icc]
        rw [hIcc, Finset.sum_insert hj_not, add_comm]
    refine (Finset.sum_le_sum hinner).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := primeBand N (α j / Δgrid N) (α j))
      (t := Finset.Icc (j + 1) r)]
  linarith

/-- Helper: factored bound on the 4 bad-pair indicators over `primeBand × primeBand`. -/
private lemma twoPrime_Theta_bad_sum_le {k N d : ℕ} {a₁ b₁ a₂ b₂ δ M B_strip : ℝ}
    (hN2 : 2 ≤ N) (hM : 0 < M)
    (spec : FactorSpec k N) (hgr : GridReady2 k N spec a₁ b₁ a₂ b₂ δ)
    (hd : d ∈ Finset.Icc 1 N) (hw : sigmaWeight N spec.Vs d ≠ 0)
    (hrec1 : ∑ p ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ 0)
        (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁)),
        (1 : ℝ) / (p : ℝ) ≤ 3)
    (hrec2 : ∑ p ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ 0)
        (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂)),
        (1 : ℝ) / (p : ℝ) ≤ 3)
    (hstrip1 : ∑ p ∈ (Finset.Ico (Nat.ceil (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ 0))
        (Nat.ceil (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ 0 * (Δgrid N) ^ k))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ≤ B_strip)
    (hstrip2 : ∑ p ∈ (Finset.Ico (Nat.ceil (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ 0))
        (Nat.ceil (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ 0 * (Δgrid N) ^ k))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ≤ B_strip) :
    let Vbar := Qlevel N / spec.Vs.prod
    let α := gridAlphaA N Vbar a₁
    let β := gridAlphaA N Vbar a₂
    let r₁ := gridTopIdxA N Vbar a₁ b₁
    let r₂ := gridTopIdxA N Vbar a₂ b₂
    ∑ p₁ ∈ primeBand N (α 0) (α r₁), ∑ p₂ ∈ primeBand N (β 0) (β r₂),
      (((if p₁ ∣ d then (1 : ℝ) else 0) + (if p₂ ∣ d then 1 else 0) +
        (if (p₁ : ℝ) < α k then 1 else 0) + (if (p₂ : ℝ) < β k then 1 else 0)) *
       (20 * M * ThetaTerm N d * ((1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ))))) ≤
      (120 * M * ((k : ℝ) / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) + B_strip)) * ThetaTerm N d := by
  intro Vbar α β r₁ r₂
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hT_nn : 0 ≤ ThetaTerm N d := ThetaTerm_nonneg hN2 spec hw
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  have hcard_d : d.primeFactors.card ≤ k :=
    (sigmaWeight_primeFactors_card_le hN2 spec.Vs hVpos hw).trans spec.len_le
  have hNα_pos : 0 < (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) := Real.rpow_pos_of_pos hNpos _
  set P₁ := primeBand N (α 0) (α r₁)
  set P₂ := primeBand N (β 0) (β r₂)
  have hdvd1 : ∑ p ∈ P₁.filter (fun p : ℕ => p ∣ d), (1 : ℝ) / (p : ℝ) ≤
      (k : ℝ) / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) := by
    have hsub : P₁.filter (fun p : ℕ => p ∣ d) ⊆ d.primeFactors := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpB, hpd⟩
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpB).2.1, hpd, by omega⟩
    calc ∑ p ∈ P₁.filter (fun p : ℕ => p ∣ d), (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ P₁.filter (fun p : ℕ => p ∣ d), (1 : ℝ) / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) :=
          Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_left zero_le_one hNα_pos
            (hgr.hα0_ge_N.trans (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.2.2.1)
      _ = ((P₁.filter (fun p : ℕ => p ∣ d)).card : ℝ) * (1 / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10)) := by
          simp [nsmul_eq_mul]
      _ ≤ (k : ℝ) * (1 / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hsub).trans hcard_d)
            (by positivity)
      _ = (k : ℝ) / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) := by ring
  have hdvd2 : ∑ p ∈ P₂.filter (fun p : ℕ => p ∣ d), (1 : ℝ) / (p : ℝ) ≤
      (k : ℝ) / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) := by
    have hsub : P₂.filter (fun p : ℕ => p ∣ d) ⊆ d.primeFactors := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpB, hpd⟩
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpB).2.1, hpd, by omega⟩
    calc ∑ p ∈ P₂.filter (fun p : ℕ => p ∣ d), (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ P₂.filter (fun p : ℕ => p ∣ d), (1 : ℝ) / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) :=
          Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_left zero_le_one hNα_pos
            (hgr.hβ0_ge_N.trans (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.2.2.1)
      _ = ((P₂.filter (fun p : ℕ => p ∣ d)).card : ℝ) * (1 / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10)) := by
          simp [nsmul_eq_mul]
      _ ≤ (k : ℝ) * (1 / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hsub).trans hcard_d)
            (by positivity)
      _ = (k : ℝ) / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) := by ring
  have hlow1 : ∑ p ∈ P₁.filter (fun p : ℕ => (p : ℝ) < α k), (1 : ℝ) / (p : ℝ) ≤ B_strip := by
    have hsub : P₁.filter (fun p : ℕ => (p : ℝ) < α k) ⊆
        (Finset.Ico (Nat.ceil (α 0)) (Nat.ceil (α 0 * (Δgrid N) ^ k))).filter Nat.Prime := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpB, hlt⟩
      rcases Finset.mem_filter.mp hpB with ⟨_, hpP, _, _, hlo, _⟩
      have hαk_eq : α k = α 0 * (Δgrid N) ^ k := by dsimp only [α, gridAlphaA]; ring
      rw [hαk_eq] at hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hlo, Nat.lt_ceil.mpr hlt⟩, hpP⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hstrip1
  have hlow2 : ∑ p ∈ P₂.filter (fun p : ℕ => (p : ℝ) < β k), (1 : ℝ) / (p : ℝ) ≤ B_strip := by
    have hsub : P₂.filter (fun p : ℕ => (p : ℝ) < β k) ⊆
        (Finset.Ico (Nat.ceil (β 0)) (Nat.ceil (β 0 * (Δgrid N) ^ k))).filter Nat.Prime := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpB, hlt⟩
      rcases Finset.mem_filter.mp hpB with ⟨_, hpP, _, _, hlo, _⟩
      have hβk_eq : β k = β 0 * (Δgrid N) ^ k := by dsimp only [β, gridAlphaA]; ring
      rw [hβk_eq] at hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hlo, Nat.lt_ceil.mpr hlt⟩, hpP⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hstrip2
  have hprod_sum : ∀ (f₁ f₂ : ℕ → ℝ),
      (∑ p₁ ∈ P₁, f₁ p₁) * (∑ p₂ ∈ P₂, f₂ p₂) = ∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂, f₁ p₁ * f₂ p₂ := fun f₁ f₂ => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p₁ _ => Finset.mul_sum _ _ _
  have hfilt : ∀ (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P],
      ∑ p ∈ S.filter P, (1 : ℝ) / (p : ℝ) =
      ∑ p ∈ S, (if P p then (1 : ℝ) else 0) * (1 / (p : ℝ)) := fun S P _ => by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  have hfactor :
      ∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂,
        (((if p₁ ∣ d then (1 : ℝ) else 0) + (if p₂ ∣ d then 1 else 0) +
          (if (p₁ : ℝ) < α k then 1 else 0) + (if (p₂ : ℝ) < β k then 1 else 0)) *
         (20 * M * ThetaTerm N d * ((1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ))))) =
      20 * M * ThetaTerm N d *
        ((∑ p₁ ∈ P₁.filter (fun p : ℕ => p ∣ d), (1 : ℝ) / (p₁ : ℝ)) *
          (∑ p₂ ∈ P₂, (1 : ℝ) / (p₂ : ℝ)) +
         (∑ p₁ ∈ P₁, (1 : ℝ) / (p₁ : ℝ)) *
          (∑ p₂ ∈ P₂.filter (fun p : ℕ => p ∣ d), (1 : ℝ) / (p₂ : ℝ)) +
         (∑ p₁ ∈ P₁.filter (fun p : ℕ => (p : ℝ) < α k), (1 : ℝ) / (p₁ : ℝ)) *
          (∑ p₂ ∈ P₂, (1 : ℝ) / (p₂ : ℝ)) +
         (∑ p₁ ∈ P₁, (1 : ℝ) / (p₁ : ℝ)) *
          (∑ p₂ ∈ P₂.filter (fun p : ℕ => (p : ℝ) < β k), (1 : ℝ) / (p₂ : ℝ))) := by
    rw [hfilt P₁ (fun p : ℕ => p ∣ d), hfilt P₂ (fun p : ℕ => p ∣ d),
      hfilt P₁ (fun p : ℕ => (p : ℝ) < α k), hfilt P₂ (fun p : ℕ => (p : ℝ) < β k),
      hprod_sum, hprod_sum, hprod_sum, hprod_sum]
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
  rw [hfactor]
  have hnn1 : 0 ≤ ∑ p ∈ P₁, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hnn2 : 0 ≤ ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hnn_d1 : 0 ≤ ∑ p ∈ P₁.filter (fun p : ℕ => p ∣ d), (1 : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hnn_d2 : 0 ≤ ∑ p ∈ P₂.filter (fun p : ℕ => p ∣ d), (1 : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hnn_l1 : 0 ≤ ∑ p ∈ P₁.filter (fun p : ℕ => (p : ℝ) < α k), (1 : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hnn_l2 : 0 ≤ ∑ p ∈ P₂.filter (fun p : ℕ => (p : ℝ) < β k), (1 : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hB_nn : 0 ≤ B_strip := hnn_l1.trans hlow1
  have ht1 : (∑ p₁ ∈ P₁.filter (fun p : ℕ => p ∣ d), (1 : ℝ) / (p₁ : ℝ)) *
      (∑ p₂ ∈ P₂, (1 : ℝ) / (p₂ : ℝ)) ≤ 3 * ((k : ℝ) / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10)) := by
    have := mul_le_mul hdvd1 hrec2 hnn2 (by positivity); linarith
  have ht2 : (∑ p₁ ∈ P₁, (1 : ℝ) / (p₁ : ℝ)) *
      (∑ p₂ ∈ P₂.filter (fun p : ℕ => p ∣ d), (1 : ℝ) / (p₂ : ℝ)) ≤
      3 * ((k : ℝ) / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10)) :=
    mul_le_mul hrec1 hdvd2 hnn_d2 (by norm_num)
  have ht3 : (∑ p₁ ∈ P₁.filter (fun p : ℕ => (p : ℝ) < α k), (1 : ℝ) / (p₁ : ℝ)) *
      (∑ p₂ ∈ P₂, (1 : ℝ) / (p₂ : ℝ)) ≤ 3 * B_strip := by
    have := mul_le_mul hlow1 hrec2 hnn2 hB_nn; linarith
  have ht4 : (∑ p₁ ∈ P₁, (1 : ℝ) / (p₁ : ℝ)) *
      (∑ p₂ ∈ P₂.filter (fun p : ℕ => (p : ℝ) < β k), (1 : ℝ) / (p₂ : ℝ)) ≤ 3 * B_strip :=
    mul_le_mul hrec1 hlow2 hnn_l2 (by norm_num)
  calc 20 * M * ThetaTerm N d * _
      ≤ 20 * M * ThetaTerm N d *
          (6 * ((k : ℝ) / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) + B_strip)) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hM.le) hT_nn)
    _ = (120 * M * ((k : ℝ) / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) + B_strip)) * ThetaTerm N d := by ring

/-- Unified per-`d` bound converting a 2D fine-grid `ThetaTerm` sum over any strictly-ordered
index subset `J ⊆ Icc 1 r₁ ×ˢ Icc 1 r₂` into the good `siftBand` sum plus a uniform error bound
for bad pairs (`p₁ ∣ d`, `p₂ ∣ d`, `p₁ < d̄^{a₁}`, `p₂ < d̄^{a₂}`). -/
lemma twoPrime_Theta_grid_le {k N d : ℕ} {a₁ b₁ a₂ b₂ δ M B_strip : ℝ}
    (hN2 : 2 ≤ N) (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ < b₁) (ha₂ : 1 / 5 ≤ a₂) (hab₂ : a₂ < b₂)
    (hb12 : b₁ + b₂ ≤ 4 / 5) (hM : 0 < M)
    (spec : FactorSpec k N) (hgr : GridReady2 k N spec a₁ b₁ a₂ b₂ δ)
    (hd : d ∈ Finset.Icc 1 N) (hw : sigmaWeight N spec.Vs d ≠ 0)
    (J : Finset (ℕ × ℕ))
    (hJ_sub : J ⊆ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁) ×ˢ
        Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂))
    (hJ_lt : ∀ jm ∈ J,
      ∀ p₁ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ jm.1 / Δgrid N)
          (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ jm.1),
      ∀ p₂ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ jm.2 / Δgrid N)
          (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ jm.2), p₁ < p₂)
    (c : ℕ → ℕ → ℝ) (hc_bd : ∀ jm ∈ J, 0 ≤ c jm.1 jm.2 ∧ c jm.1 jm.2 ≤ M)
    (g : ℝ → ℝ → ℝ)
    (hg_nn : ∀ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
      ∀ p₂ ∈ siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂), p₁ < p₂ →
        0 ≤ g (Real.log (p₁ : ℝ) / Real.log (dBar N d)) (Real.log (p₂ : ℝ) / Real.log (dBar N d)))
    (hc_le_g : ∀ jm ∈ J,
      ∀ p₁ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ jm.1 / Δgrid N)
          (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ jm.1),
      ∀ p₂ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ jm.2 / Δgrid N)
          (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ jm.2),
        ¬ p₁ ∣ d → ¬ p₂ ∣ d → (dBar N d) ^ a₁ ≤ (p₁ : ℝ) → (dBar N d) ^ a₂ ≤ (p₂ : ℝ) →
        c jm.1 jm.2 ≤
          g (Real.log (p₁ : ℝ) / Real.log (dBar N d)) (Real.log (p₂ : ℝ) / Real.log (dBar N d)))
    (hrec1 : ∑ p ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ 0)
        (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁)),
        (1 : ℝ) / (p : ℝ) ≤ 3)
    (hrec2 : ∑ p ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ 0)
        (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂)),
        (1 : ℝ) / (p : ℝ) ≤ 3)
    (hstrip1 : ∑ p ∈ (Finset.Ico (Nat.ceil (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ 0))
        (Nat.ceil (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ 0 * (Δgrid N) ^ k))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ≤ B_strip)
    (hstrip2 : ∑ p ∈ (Finset.Ico (Nat.ceil (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ 0))
        (Nat.ceil (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ 0 * (Δgrid N) ^ k))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ≤ B_strip) :
    let Vbar := Qlevel N / spec.Vs.prod
    let α := gridAlphaA N Vbar a₁
    let β := gridAlphaA N Vbar a₂
    let r₁ := gridTopIdxA N Vbar a₁ b₁
    let r₂ := gridTopIdxA N Vbar a₂ b₂
    ∑ jm ∈ J, ∑ p₁ ∈ primeBand N (α jm.1 / Δgrid N) (α jm.1),
        ∑ p₂ ∈ primeBand N (β jm.2 / Δgrid N) (β jm.2),
          c jm.1 jm.2 * ThetaTerm N (d * p₁ * p₂) ≤
      (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
        ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂)).filter (p₁ < ·),
          g (Real.log (p₁ : ℝ) / Real.log (dBar N d)) (Real.log (p₂ : ℝ) / Real.log (dBar N d)) /
            (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
              (1 - Real.log (p₁ : ℝ) / Real.log (dBar N d) -
                Real.log (p₂ : ℝ) / Real.log (dBar N d)))) * ThetaTerm N d +
      (120 * M * ((k : ℝ) / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) + B_strip)) * ThetaTerm N d := by
  intro Vbar α β r₁ r₂
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hV_gt1 : 1 < Vbar := hgr.hV_gt1
  have hdb := spec.dBar_bounds hN2 hw
  have hdBar_gt1 : 1 < dBar N d := lt_of_lt_of_le hV_gt1 hdb.1
  have hlog_d_pos : 0 < Real.log (dBar N d) := Real.log_pos hdBar_gt1
  have hT_nn : 0 ≤ ThetaTerm N d := ThetaTerm_nonneg hN2 spec hw
  have hr₁_ge : k + 2 ≤ r₁ := hgr.hr₁_ge
  have hr₂_ge : k + 2 ≤ r₂ := hgr.hr₂_ge
  have hr₁_ge1 : 1 ≤ r₁ := by omega
  have hr₂_ge1 : 1 ≤ r₂ := by omega
  obtain ⟨hα0_d, hd_αk, hαk_r, hαr_d, _⟩ :=
    dBar_gridA_bands hN2 ha₁ hab₁ (by linarith) spec hV_gt1 hgr.hr₁_ge hw
  obtain ⟨hβ0_d, hd_βk, hβk_r, hβr_d, _⟩ :=
    dBar_gridA_bands hN2 ha₂ hab₂ (by linarith) spec hV_gt1 hgr.hr₂_ge hw
  set S₁ := siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁)
  set S₂ := siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂)
  set P₁ := primeBand N (α 0) (α r₁)
  set P₂ := primeBand N (β 0) (β r₂)
  let G_good : ℕ → ℕ → ℝ := fun p₁ p₂ =>
    if p₁ ∈ S₁ ∧ p₂ ∈ S₂ ∧ p₁ < p₂ then
      g (Real.log (p₁ : ℝ) / Real.log (dBar N d)) (Real.log (p₂ : ℝ) / Real.log (dBar N d)) /
        (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
          (1 - Real.log (p₁ : ℝ) / Real.log (dBar N d) -
            Real.log (p₂ : ℝ) / Real.log (dBar N d))) * ThetaTerm N d
    else 0
  let G_bad : ℕ → ℕ → ℝ := fun p₁ p₂ =>
    ((if p₁ ∣ d then (1 : ℝ) else 0) + (if p₂ ∣ d then 1 else 0) +
     (if (p₁ : ℝ) < α k then 1 else 0) + (if (p₂ : ℝ) < β k then 1 else 0)) *
    (20 * M * ThetaTerm N d * ((1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ))))
  have hG_good_nn : ∀ p₁ p₂, 0 ≤ G_good p₁ p₂ := fun p₁ p₂ => by
    dsimp [G_good]
    split_ifs with h
    · rcases h with ⟨hp₁, hp₂, h12⟩
      have hg0 := hg_nn p₁ hp₁ p₂ hp₂ h12
      have h1 := mem_siftBand.mp hp₁
      have h2 := mem_siftBand.mp hp₂
      have ht := log_div_log_mem_Ico_of_mem_primeBinY hdBar_gt1 (siftBand_subset_primeBinY hp₁)
      have hu := log_div_log_mem_Ico_of_mem_primeBinY hdBar_gt1 (siftBand_subset_primeBinY hp₂)
      have hp₁2R : (2 : ℝ) < (p₁ : ℝ) := by exact_mod_cast h1.2.1
      have hp₂2R : (2 : ℝ) < (p₂ : ℝ) := by exact_mod_cast h2.2.1
      exact mul_nonneg (div_nonneg hg0
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))) hT_nn
    · exact le_rfl
  have hG_bad_nn : ∀ p₁ p₂, 0 ≤ G_bad p₁ p₂ := fun p₁ p₂ => by
    dsimp [G_bad]
    refine mul_nonneg (by split_ifs <;> linarith) ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM.le) hT_nn)
      (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
        (div_nonneg zero_le_one (Nat.cast_nonneg _)))
  have hpw : ∀ jm ∈ J,
      ∑ p₁ ∈ primeBand N (α jm.1 / Δgrid N) (α jm.1),
        ∑ p₂ ∈ primeBand N (β jm.2 / Δgrid N) (β jm.2),
          c jm.1 jm.2 * ThetaTerm N (d * p₁ * p₂) ≤
      ∑ p₁ ∈ primeBand N (α jm.1 / Δgrid N) (α jm.1),
        ∑ p₂ ∈ primeBand N (β jm.2 / Δgrid N) (β jm.2),
          (G_good p₁ p₂ + G_bad p₁ p₂) := fun jm hjm => by
    rcases Finset.mem_product.mp (hJ_sub hjm) with ⟨hjI, hmI⟩
    rcases Finset.mem_Icc.mp hjI with ⟨hj1, hjr⟩
    rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmr⟩
    refine Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ => ?_
    have h12 : p₁ < p₂ := hJ_lt jm hjm p₁ hp₁ p₂ hp₂
    rcases Finset.mem_filter.mp hp₁ with ⟨_, hp₁P, hp₁2, hp₁ndN, hp₁lo, hp₁hi⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨_, hp₂P, hp₂2, hp₂ndN, hp₂lo, hp₂hi⟩
    have hp₁_lo0 : α 0 ≤ (p₁ : ℝ) := by
      have h1 : α (jm.1 - 1) ≤ (p₁ : ℝ) := by
        dsimp only [α] at hp₁lo ⊢
        rwa [show jm.1 = (jm.1 - 1) + 1 by omega, gridAlphaA_div_Δ N hN2] at hp₁lo
      exact ((gridAlphaA_strictMono hN2 (by linarith)).monotone (Nat.zero_le _)).trans h1
    have hp₂_lo0 : β 0 ≤ (p₂ : ℝ) := by
      have h1 : β (jm.2 - 1) ≤ (p₂ : ℝ) := by
        dsimp only [β] at hp₂lo ⊢
        rwa [show jm.2 = (jm.2 - 1) + 1 by omega, gridAlphaA_div_Δ N hN2] at hp₂lo
      exact ((gridAlphaA_strictMono hN2 (by linarith)).monotone (Nat.zero_le _)).trans h1
    have hp₁_hi : (p₁ : ℝ) < α r₁ :=
      lt_of_lt_of_le hp₁hi ((gridAlphaA_strictMono hN2 (by linarith)).monotone hjr)
    have hp₂_hi : (p₂ : ℝ) < β r₂ :=
      lt_of_lt_of_le hp₂hi ((gridAlphaA_strictMono hN2 (by linarith)).monotone hmr)
    have hp₁4 : (4 : ℝ) ≤ (p₁ : ℝ) := hgr.hα0_ge4.trans hp₁_lo0
    have hp₂4 : (4 : ℝ) ≤ (p₂ : ℝ) := hgr.hβ0_ge4.trans hp₂_lo0
    have hprod_le : (p₁ : ℝ) * (p₂ : ℝ) ≤ (dBar N d) ^ (4 / 5 : ℝ) := by
      calc (p₁ : ℝ) * (p₂ : ℝ)
          ≤ α r₁ * β r₂ :=
            mul_le_mul hp₁_hi.le hp₂_hi.le (Nat.cast_nonneg _) (gridAlphaA_pos hN2 (by linarith) _).le
        _ ≤ Vbar ^ b₁ * Vbar ^ b₂ :=
            mul_le_mul hgr.hαr_le_V hgr.hβr_le_V (gridAlphaA_pos hN2 (by linarith) _).le
              (Real.rpow_nonneg (by linarith) b₁)
        _ = Vbar ^ (b₁ + b₂) := (Real.rpow_add (by linarith) b₁ b₂).symm
        _ ≤ Vbar ^ (4 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV_gt1.le hb12
        _ ≤ (dBar N d) ^ (4 / 5 : ℝ) := Real.rpow_le_rpow (by linarith) hdb.1 (by norm_num)
    have hdBar12_gt1 : 1 < dBar N (d * p₁ * p₂) := by
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      unfold dBar; rw [Nat.cast_mul, Nat.cast_mul, one_lt_div (by positivity)]
      have h1 : (dBar N d) ^ (4 / 5 : ℝ) < dBar N d := by
        calc (dBar N d) ^ (4 / 5 : ℝ) < (dBar N d) ^ (1 : ℝ) :=
              Real.rpow_lt_rpow_of_exponent_lt hdBar_gt1 (by norm_num)
          _ = dBar N d := Real.rpow_one _
      have h2 := mul_lt_mul_of_pos_left (lt_of_le_of_lt hprod_le h1) hdpos
      have hd_eq : (d : ℝ) * dBar N d = Qlevel N := by
        unfold dBar; exact mul_div_cancel₀ _ hdpos.ne'
      linarith [show (d : ℝ) * ((p₁ : ℝ) * (p₂ : ℝ)) = (d : ℝ) * (p₁ : ℝ) * (p₂ : ℝ) by ring]
    have hTdp_nn : 0 ≤ ThetaTerm N (d * p₁ * p₂) := by
      unfold ThetaTerm
      have := PrimeBV.li2_nonneg (N : ℝ)
      have := (ChenCore.singularFactor_pos N (d * p₁ * p₂)).le
      have := Real.log_pos hdBar12_gt1
      positivity
    by_cases hgood : ¬ p₁ ∣ d ∧ ¬ p₂ ∣ d ∧ (dBar N d) ^ a₁ ≤ (p₁ : ℝ) ∧ (dBar N d) ^ a₂ ≤ (p₂ : ℝ)
    · rcases hgood with ⟨hnd1, hnd2, hlo1, hlo2⟩
      have hp₁nd : ¬ p₁ ∣ N * d := by rw [hp₁P.dvd_mul]; rintro (h | h) <;> [exact hp₁ndN h; exact hnd1 h]
      have hp₂nd : ¬ p₂ ∣ N * d := by rw [hp₂P.dvd_mul]; rintro (h | h) <;> [exact hp₂ndN h; exact hnd2 h]
      have hp₁S : p₁ ∈ S₁ := mem_siftBand.mpr ⟨hp₁P, hp₁2, hp₁nd, hlo1, lt_of_lt_of_le hp₁_hi hαr_d⟩
      have hp₂S : p₂ ∈ S₂ := mem_siftBand.mpr ⟨hp₂P, hp₂2, hp₂nd, hlo2, lt_of_lt_of_le hp₂_hi hβr_d⟩
      have hT_eq := ThetaTerm_mul_two_primes_eq hN2 hd1 hp₁P hp₁2 hp₁nd hp₂P hp₂2 hp₂nd h12.ne hdBar12_gt1
      have hcg := hc_le_g jm hjm p₁ hp₁ p₂ hp₂ hnd1 hnd2 hlo1 hlo2
      have hle_good : c jm.1 jm.2 * ThetaTerm N (d * p₁ * p₂) ≤ G_good p₁ p₂ := by
        dsimp [G_good]
        simp only [hp₁S, hp₂S, h12, and_self, ↓reduceIte]
        calc c jm.1 jm.2 * ThetaTerm N (d * p₁ * p₂)
            ≤ g (Real.log (p₁ : ℝ) / Real.log (dBar N d))
                (Real.log (p₂ : ℝ) / Real.log (dBar N d)) * ThetaTerm N (d * p₁ * p₂) :=
              mul_le_mul_of_nonneg_right hcg hTdp_nn
          _ = _ := by rw [hT_eq]; ring
      linarith [hG_bad_nn p₁ p₂]
    · have hbad_ind : 1 ≤ (if p₁ ∣ d then (1 : ℝ) else 0) + (if p₂ ∣ d then 1 else 0) +
          (if (p₁ : ℝ) < α k then 1 else 0) + (if (p₂ : ℝ) < β k then 1 else 0) := by
        by_cases h1 : p₁ ∣ d
        · simp only [h1, ↓reduceIte]; split_ifs <;> linarith
        · by_cases h2 : p₂ ∣ d
          · simp only [h1, h2, ↓reduceIte]; split_ifs <;> linarith
          · by_cases h3 : (p₁ : ℝ) < (dBar N d) ^ a₁
            · have h3' : (p₁ : ℝ) < α k := lt_of_lt_of_le h3 hd_αk
              simp only [h1, h2, h3', ↓reduceIte]; split_ifs <;> linarith
            · push Not at h3
              have h4 : (p₂ : ℝ) < (dBar N d) ^ a₂ := by
                by_contra h4'; push Not at h4'; exact hgood ⟨h1, h2, h3, h4'⟩
              have h4' : (p₂ : ℝ) < β k := lt_of_lt_of_le h4 hd_βk
              simp only [h1, h2, h4', ↓reduceIte]; split_ifs <;> linarith
      have hT_le := ThetaTerm_mul_two_primes_le hN2 hd1 hp₁P hp₁4 hp₂P hp₂4 hdBar_gt1 hprod_le
      have hle_bad : c jm.1 jm.2 * ThetaTerm N (d * p₁ * p₂) ≤ G_bad p₁ p₂ := by
        have hstep1 : c jm.1 jm.2 * ThetaTerm N (d * p₁ * p₂) ≤
            20 * M * ThetaTerm N d * ((1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ))) := by
          calc c jm.1 jm.2 * ThetaTerm N (d * p₁ * p₂)
              ≤ M * ThetaTerm N (d * p₁ * p₂) := mul_le_mul_of_nonneg_right (hc_bd jm hjm).2 hTdp_nn
            _ ≤ M * ((20 / ((p₁ : ℝ) * (p₂ : ℝ))) * ThetaTerm N d) :=
                mul_le_mul_of_nonneg_left hT_le hM.le
            _ = 20 * M * ThetaTerm N d * ((1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ))) := by
                simp only [div_eq_mul_inv, mul_inv]; ring
        dsimp [G_bad]
        exact hstep1.trans (le_mul_of_one_le_left
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM.le) hT_nn) (by positivity)) hbad_ind)
      linarith [hG_good_nn p₁ p₂]
  have hcollapse :
      ∑ jm ∈ J, ∑ p₁ ∈ primeBand N (α jm.1 / Δgrid N) (α jm.1),
        ∑ p₂ ∈ primeBand N (β jm.2 / Δgrid N) (β jm.2), (G_good p₁ p₂ + G_bad p₁ p₂) ≤
      (∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂, G_good p₁ p₂) + ∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂, G_bad p₁ p₂ := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hJ_sub (f := fun jm : ℕ × ℕ =>
      ∑ p₁ ∈ primeBand N (α jm.1 / Δgrid N) (α jm.1),
        ∑ p₂ ∈ primeBand N (β jm.2 / Δgrid N) (β jm.2), (G_good p₁ p₂ + G_bad p₁ p₂))
      (fun _ _ _ => Finset.sum_nonneg fun p₁ _ => Finset.sum_nonneg fun p₂ _ => by
        linarith [hG_good_nn p₁ p₂, hG_bad_nn p₁ p₂])
    refine h1.trans_eq ?_
    rw [Finset.sum_product]
    have h2 : ∀ j ∈ Finset.Icc 1 r₁,
        ∑ m ∈ Finset.Icc 1 r₂,
          ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
            ∑ p₂ ∈ primeBand N (β m / Δgrid N) (β m), (G_good p₁ p₂ + G_bad p₁ p₂) =
        ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
          ∑ p₂ ∈ P₂, (G_good p₁ p₂ + G_bad p₁ p₂) := fun j _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p₁ _ => sum_gridA_primeBand_eq hN2 (by linarith) le_rfl hr₂_ge1 _
    rw [Finset.sum_congr rfl h2, sum_gridA_primeBand_eq hN2 (by linarith) le_rfl hr₁_ge1]
    simp_rw [Finset.sum_add_distrib]
    rfl
  have hgood_bound :
      ∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂, G_good p₁ p₂ ≤
      (∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂.filter (p₁ < ·),
        g (Real.log (p₁ : ℝ) / Real.log (dBar N d)) (Real.log (p₂ : ℝ) / Real.log (dBar N d)) /
          (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
            (1 - Real.log (p₁ : ℝ) / Real.log (dBar N d) -
              Real.log (p₂ : ℝ) / Real.log (dBar N d)))) * ThetaTerm N d := by
    have hP₁ : ∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂, G_good p₁ p₂ =
        ∑ p₁ ∈ P₁ ∩ S₁, ∑ p₂ ∈ P₂ ∩ (S₂.filter (p₁ < ·)), G_good p₁ p₂ := by
      have h1 : ∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂, G_good p₁ p₂ =
          ∑ p₁ ∈ P₁.filter (· ∈ S₁), ∑ p₂ ∈ P₂, G_good p₁ p₂ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        split_ifs with hp₁
        · rfl
        · exact Finset.sum_eq_zero fun p₂ _ => by
            dsimp [G_good]; exact ite_eq_right_iff.mpr fun h => False.elim (hp₁ h.1)
      rw [h1, ← Finset.filter_mem_eq_inter]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      split_ifs with hp₂
      · rfl
      · dsimp [G_good]
        exact ite_eq_right_iff.mpr fun ⟨_, h2, h12⟩ =>
          False.elim (hp₂ (Finset.mem_filter.mpr ⟨h2, h12⟩))
    rw [hP₁]
    have hle : ∑ p₁ ∈ P₁ ∩ S₁, ∑ p₂ ∈ P₂ ∩ S₂.filter (p₁ < ·), G_good p₁ p₂ ≤
        ∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂.filter (p₁ < ·), G_good p₁ p₂ :=
      (Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ => hG_good_nn _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => hG_good_nn _ _)
    refine hle.trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂S, h12⟩
    dsimp [G_good]; simp only [hp₁, hp₂S, h12, and_self, ↓reduceIte]
  have hbad_bound := twoPrime_Theta_bad_sum_le hN2 hM spec hgr hd hw hrec1 hrec2 hstrip1 hstrip2
  have hsum_pw := Finset.sum_le_sum hpw
  linarith

end Chen1978
