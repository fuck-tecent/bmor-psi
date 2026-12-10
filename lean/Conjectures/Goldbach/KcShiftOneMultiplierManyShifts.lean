import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Vaughan
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.SigmaPrimes
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Lem51
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Lem52
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.CutoffHelpers
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.UnifDefs
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.ContrU
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.TransferU
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.BadU
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.Prop33U
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.ExciseU
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.L93SabsU
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.Prop34U
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.SquareU
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.PerronU
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.B5U
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.PerAU
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.LhsU
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.Cor73U

/-!
# Corollary 1.6 (one multiplier for many shifts)

Assembles the uniform-in-shift (`0 < |N| ≤ (log x)^β`) sharp Corollary 7.3
(`KcShiftUnif.cor73SharpU`) from our uniform-in-`N` Type I and Type II modules, and
deduces `Conjectures.Goldbach.KcShiftOneMultiplierManyShifts` by taking the union of
per-shift Markov exceptional sets over all nonzero even shifts `|h| ≤ (log x)^β`.
-/

namespace KcShiftOneMultiplierProof

open Finset Filter KcShiftUnif

noncomputable section

/-- Assembled uniform-in-`N` Proposition 3.4 (minor arcs). -/
theorem prop34hU_assembled : Prop34hUStmt :=
  prop34hU_of_blocks excise_shiftU lem93ShiftU sdSumU
    minBadShiftU minTransferShiftU minContrShiftU KcShiftTII.lem51 KcShiftTII.lem52

/-- Assembled uniform-in-`N` Type II part of Proposition 7.1. -/
theorem typeIIPartU_assembled : TypeIIPartUStmt :=
  typeIIPartU_core
    (perronSigmaU (thm23hSigmaU_assemble squareSigmaU prop33hU prop34hU_assembled))
    KcShiftP71.sigma_primes

/-- Assembled uniform-in-`N` sharp Proposition 7.1 (non-trivial regime). -/
theorem prop71SharpU_assembled : Prop71UStmt :=
  prop71SharpU_of_blocks KcShiftP71.vaughanRough lhsU typeIIPartU_assembled typeIPartU

/-- Assembled uniform-in-`N` sharp Corollary 7.3. -/
theorem cor73SharpU_assembled : Cor73UStmt :=
  cor73SharpU_of_prop71 prop71SharpU_assembled

private lemma card_Hset_le (M : ℕ) :
    (((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun h : ℤ => h ≠ 0 ∧ Even h)).card : ℝ) ≤
      2 * (M : ℝ) := by
  have hsub : (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun h : ℤ => h ≠ 0 ∧ Even h) ⊆
      (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0 := by
    intro h hh
    have hm := Finset.mem_filter.mp hh
    exact Finset.mem_erase.mpr ⟨hm.2.1, hm.1⟩
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard1 : ((Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0).card = 2 * M := by
    rw [Finset.card_erase_of_mem h0mem, Int.card_Icc]
    omega
  have hcard : ((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun h : ℤ => h ≠ 0 ∧ Even h)).card ≤
      2 * M :=
    (Finset.card_le_card hsub).trans (le_of_eq hcard1)
  exact_mod_cast hcard

private lemma mem_Hset_of_natAbs_le {L β : ℝ} {h : ℤ} (h0 : h ≠ 0) (he : Even h)
    (hle : (h.natAbs : ℝ) ≤ L ^ β) :
    h ∈ (Finset.Icc (-(Nat.floor (L ^ β) : ℤ)) (Nat.floor (L ^ β) : ℤ)).filter
      (fun z : ℤ => z ≠ 0 ∧ Even z) := by
  have hnat : h.natAbs ≤ Nat.floor (L ^ β) := Nat.le_floor hle
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, h0, he⟩ <;> omega

private lemma sum_biUnion_le_sum_sum {α β' : Type*} [DecidableEq α]
    (s : Finset β') (t : β' → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ b ∈ s, ∑ a ∈ t b, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hb]
    have hun : ∑ a ∈ t b ∪ s.biUnion t, f a ≤ ∑ a ∈ t b, f a + ∑ a ∈ s.biUnion t, f a := by
      have h1 := Finset.sum_union_inter (s₁ := t b) (s₂ := s.biUnion t) (f := f)
      have h2 : 0 ≤ ∑ a ∈ t b ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ => hf a
      linarith
    linarith

private lemma Sa_neg_eq (h : ℤ) (a : ℕ) :
    KcShiftP71.Sa (-h) a = KcShiftP71.Sa h a := by
  unfold KcShiftP71.Sa KcShiftP71.Ser
  rw [Int.natAbs_neg]

end

end KcShiftOneMultiplierProof

set_option maxHeartbeats 2400000 in
theorem Conjectures.Goldbach.KcShiftOneMultiplierManyShifts : (let mult := fun (k : ℕ) (B x : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i; let mset := fun (k : ℕ) (B x : ℝ) => @Finset.filter ℕ (mult k B x) (Classical.decPred (mult k B x)) (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1)); let S := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Sa := fun (N : ℤ) (a : ℕ) => S N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let cnt := fun (x : ℝ) (N : ℤ) (a : ℕ) => @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) (Classical.decPred _) (Finset.range (Nat.floor x + 1)); ∀ k : ℕ, 7 ≤ k → ∀ β γ : ℝ, 0 < β → β < γ → γ ≤ 1 → γ < ((k : ℝ) - 6) / 4 → ∃ B₂ : ℝ, 2 ≤ B₂ ∧ ∀ B : ℝ, B₂ ≤ B → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∃ E : Finset ℕ, E ⊆ mset k B x ∧ (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ C * (Real.log x) ^ (-((γ - β) / 2)) ∧ ∀ a ∈ mset k B x, a ∉ E → ∀ h : ℤ, h ≠ 0 → Even h → (h.natAbs : ℝ) ≤ (Real.log x) ^ β → |(((cnt x (-h) a).card : ℝ)) - Sa h a * x / ((a : ℝ) * (Real.log x) ^ 2)| ≤ C * (Real.log x) ^ (-((γ - β) / 2)) * (Sa h a * x / ((a : ℝ) * (Real.log x) ^ 2))) := by
  classical
  dsimp only
  intro k hk7 β γ hβ0 hβγ hγ1 hγk
  have hk7R : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
  have hβ1 : β < 1 := lt_of_lt_of_le hβγ hγ1
  have hγ0 : 0 < γ := lt_trans hβ0 hβγ
  let δ : ℝ := ((k : ℝ) - 6) / 4 - γ
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  let ε : ℝ := min (min (1 / 100 : ℝ) (δ / (10 * (k : ℝ) + 20))) ((1 - β) / 4)
  have hε0 : 0 < ε := by
    dsimp [ε]
    refine lt_min (lt_min (by norm_num) ?_) (by linarith)
    exact div_pos hδ0 (by linarith)
  have hε100 : ε ≤ 1 / 100 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_δ : ε ≤ δ / (10 * (k : ℝ) + 20) := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_β : ε ≤ (1 - β) / 4 := min_le_right _ _
  let θ₂ : ℝ := ε
  let ζ : ℝ := 1 - ε
  let ι : ℝ := 1 - 3 * ε
  let ϱ : ℝ := 1 - 3 / 2 * ε
  let Cpar : ℝ := ε
  let Epar : ℝ := 5 + 2 * γ + δ
  let B₀ : ℝ := KcShiftSharp.B071S θ₂ ζ ι ϱ Cpar Epar k
  let B₂ : ℝ := max 2 B₀
  refine ⟨B₂, le_max_left 2 B₀, ?_⟩
  intro B hB
  have hB2 : 2 ≤ B := le_trans (le_max_left 2 B₀) hB
  have hB₀B : B₀ ≤ B := le_trans (le_max_right 2 B₀) hB
  have hθ₂0 : 0 < θ₂ := hε0
  have hθ₂h : θ₂ < 1 / 2 := by dsimp [θ₂]; linarith
  have hθ₂ζ : θ₂ < ζ := by dsimp [θ₂, ζ]; linarith
  have hζ1 : ζ < 1 := by dsimp [ζ]; linarith
  have hζh : 1 / 2 < ζ := by dsimp [ζ]; linarith
  have hβζ : β < ζ := by dsimp [ζ]; linarith
  have hι0 : 0 < ι := by dsimp [ι]; linarith
  have hθιϱ : θ₂ + ι < ϱ := by dsimp [θ₂, ι, ϱ]; linarith
  have hϱ1 : ϱ < 1 - θ₂ := by dsimp [θ₂, ϱ]; linarith
  have hCp0 : 0 < Cpar := hε0
  have hEp0 : 0 < Epar := by dsimp [Epar]; linarith
  have hF_eq : Epar + 4 * Cpar - 2 * ζ = 3 + 2 * γ + δ + 6 * ε := by
    dsimp [Epar, Cpar, ζ]; ring
  have hF0 : Epar + 4 * Cpar - 2 * ζ > 0 := by rw [hF_eq]; linarith
  have hF32 : 3 / 2 ≤ Epar + 4 * Cpar - 2 * ζ := by rw [hF_eq]; linarith
  have hnt : 3 / 2 - Cpar - Epar / 2 < 1 := by dsimp [Cpar, Epar]; linarith
  have h3k12 : (3 * (k : ℝ) + 12) * ε < 2 * δ := by
    have hden : 0 < 10 * (k : ℝ) + 20 := by linarith
    have h1 : (10 * (k : ℝ) + 20) * ε ≤ δ := (le_div_iff₀ hden).mp hε_δ |> fun h => by linarith
    nlinarith only [h1, hε0, hδ0, hk7R]
  have h2F : 2 * (Epar + 4 * Cpar - 2 * ζ) < ι * (k : ℝ) := by
    rw [hF_eq]
    have hδ_def : 4 * γ + 4 * δ = (k : ℝ) - 6 := by dsimp [δ]; ring
    dsimp [ι]
    nlinarith only [hδ_def, h3k12, hδ0]
  have hFϱ : (Epar + 4 * Cpar - 2 * ζ) + ϱ < ι * (k : ℝ) := by
    have hF_gt_ϱ : ϱ < Epar + 4 * Cpar - 2 * ζ := by rw [hF_eq]; dsimp [ϱ]; linarith
    linarith only [h2F, hF_gt_ϱ]
  have hHypU : KcShiftUnif.Hyp71U β θ₂ ζ ι ϱ Cpar Epar k :=
    ⟨⟨hθ₂0, hθ₂h, hθ₂ζ, hζ1, hι0, hθιϱ, hϱ1, hCp0, hEp0, hF0, by omega, h2F, hFϱ⟩,
      hβ0, hβ1, hβζ, hζh, hF32, hnt⟩
  obtain ⟨C₀, hC₀, x₁, hx₁3, hCor73⟩ := KcShiftOneMultiplierProof.cor73SharpU_assembled
    β θ₂ ζ ι ϱ Cpar Epar k hHypU (γ + 1) (by linarith)
  let M : ℝ := ((7 : ℝ) ^ k - 1) * B / 3
  have h7k_ge1 : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hM0 : 0 ≤ M := by dsimp [M]; nlinarith only [h7k_ge1, hB2]
  let K_scl : ℝ := (((7 : ℝ) ^ k - 1) * B / 6) / Real.log 2 + 3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_scl_pos : 0 < K_scl := by
    dsimp [K_scl]
    have hnum : 0 ≤ ((7 : ℝ) ^ k - 1) * B / 6 := by nlinarith only [h7k_ge1, hB2]
    have hdiv : 0 ≤ (((7 : ℝ) ^ k - 1) * B / 6) / Real.log 2 := div_nonneg hnum hlog2_pos.le
    linarith only [hdiv]
  have h7km1_pos : (0 : ℝ) < (7 : ℝ) ^ (k - 1) * B := by
    have : (0 : ℝ) < (7 : ℝ) ^ (k - 1) := by positivity
    nlinarith only [this, hB2]
  let η : ℝ := (γ - β) / 2
  have hη0 : 0 < η := by dsimp [η]; linarith
  have hη_lt1 : η < 1 := by dsimp [η]; linarith
  have hev_lamk : ∀ᶠ L : ℝ in Filter.atTop, (7 : ℝ) ^ (k - 1) * B * Real.log L ≤ L ^ θ₂ := by
    have h := (isLittleO_log_rpow_atTop hθ₂0).bound
      (show (0 : ℝ) < 1 / ((7 : ℝ) ^ (k - 1) * B) by positivity)
    filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hL0 : 0 < L := by linarith only [hL1]
    rw [Real.norm_of_nonneg (Real.log_nonneg hL1),
      Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hL
    have hmul := mul_le_mul_of_nonneg_left hL h7km1_pos.le
    have hcan : (7 : ℝ) ^ (k - 1) * B * (1 / ((7 : ℝ) ^ (k - 1) * B) * L ^ θ₂) = L ^ θ₂ := by
      field_simp [h7km1_pos.ne']
    linarith only [hmul, hcan]
  have hev_err1 : ∀ᶠ L : ℝ in Filter.atTop,
      C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(δ / 2 + ε)))) ≤ 1 / 2 := by
    have ht := (KcShiftUnif.Cutoff.rpow_neg_mul_log_sq_tendsto
      (show (0 : ℝ) < δ / 2 + ε by linarith)).const_mul (C₀ * K_scl)
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with L hL
    linarith only [hL]
  have hev_err2 : ∀ᶠ L : ℝ in Filter.atTop, C₀ * L ^ (-(1 : ℝ)) ≤ 1 / 2 := by
    have ht : Filter.Tendsto (fun L : ℝ => C₀ * L ^ (-(1 : ℝ))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop one_pos).const_mul C₀
    filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with L hL
    exact hL.le
  have hev_δlog : ∀ᶠ L : ℝ in Filter.atTop,
      (M + 8) * Real.log L / L ≤ (1 / 4 : ℝ) * L ^ (-η) := by
    have hsub : 0 < 1 - η := by linarith
    have h := (isLittleO_log_rpow_atTop hsub).bound
      (show (0 : ℝ) < (1 / 4 : ℝ) / (M + 8) by positivity)
    filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hL0 : 0 < L := by linarith only [hL1]
    rw [Real.norm_of_nonneg (Real.log_nonneg hL1),
      Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hL
    have hM8 : 0 < M + 8 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hL hM8.le
    have hcan : (M + 8) * ((1 / 4 : ℝ) / (M + 8) * L ^ (1 - η)) = (1 / 4 : ℝ) * L ^ (1 - η) := by
      field_simp [hM8.ne']
    rw [hcan] at hmul
    rw [div_le_iff₀ hL0]
    have hpow : (1 / 4 : ℝ) * L ^ (-η) * L = (1 / 4 : ℝ) * L ^ (1 - η) := by
      have h1 : L ^ (-η) * L = L ^ (1 - η) := by
        rw [show L ^ (-η) * L = L ^ (-η) * L ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hL0]
        congr 1; ring
      linarith [show (1 / 4 : ℝ) * L ^ (-η) * L = (1 / 4 : ℝ) * (L ^ (-η) * L) by ring, h1]
    linarith only [hmul, hpow]
  have hev_Lη : ∀ᶠ L : ℝ in Filter.atTop, L ^ (-η) ≤ 1 / 4 ∧ 6 / L ≤ L ^ (-η) := by
    have h1 : Filter.Tendsto (fun L : ℝ => L ^ (-η)) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hη0
    have h2 : Filter.Tendsto (fun L : ℝ => 6 * L ^ (-(1 - η))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 - η by linarith)).const_mul 6
    filter_upwards [h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
      h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      Filter.eventually_ge_atTop (1 : ℝ)] with L hL1 hL2 hLge1
    have hL0 : 0 < L := by linarith
    refine ⟨hL1.le, ?_⟩
    have hpow : 6 / L = (6 * L ^ (-(1 - η))) * L ^ (-η) := by
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_add hL0]
      have : -(1 - η) + -η = -(1 : ℝ) := by ring
      rw [this, Real.rpow_neg_one]
    rw [hpow]
    have hnn := Real.rpow_nonneg hL0.le (-η)
    nlinarith only [hL2, hnn]
  have hev_L : ∀ᶠ L : ℝ in Filter.atTop,
      Real.exp 1 ≤ L ∧ (7 : ℝ) ^ (k - 1) * B * Real.log L ≤ L ^ θ₂ ∧
      C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(δ / 2 + ε)))) ≤ 1 / 2 ∧
      C₀ * L ^ (-(1 : ℝ)) ≤ 1 / 2 ∧
      (M + 8) * Real.log L / L ≤ (1 / 4 : ℝ) * L ^ (-η) ∧
      L ^ (-η) ≤ 1 / 4 ∧ 6 / L ≤ L ^ (-η) :=
    (Filter.eventually_ge_atTop (Real.exp 1)).and
      (hev_lamk.and (hev_err1.and (hev_err2.and (hev_δlog.and hev_Lη))))
  have hev_Lx := Real.tendsto_log_atTop.eventually hev_L
  have hev_xsmall : ∀ᶠ x : ℝ in Filter.atTop,
      (Real.log x) ^ β ≤ (x / (Real.log x) ^ 3) / 2 ∧
      2 * (Real.log x) ^ (M + 3) ≤ x := by
    have h1 := (KcShiftUnif.Cutoff.log_rpow_div_self_tendsto (β + 3)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    have h2 := (KcShiftUnif.Cutoff.log_rpow_div_self_tendsto (M + 3)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [h1, h2, Filter.eventually_ge_atTop (Real.exp 4)] with x hx1 hx2 hxe4
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe4
    have hL4 : 4 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe4
    have hL0 : 0 < Real.log x := by linarith
    constructor
    · have hlt := (div_lt_iff₀ hx0).mp hx1
      have hadd : (Real.log x) ^ (β + 3) = (Real.log x) ^ β * (Real.log x) ^ (3 : ℕ) := by
        rw [Real.rpow_add hL0, Real.rpow_ofNat]
      rw [hadd] at hlt
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
      nlinarith only [hlt]
    · have hlt := (div_lt_iff₀ hx0).mp hx2
      linarith only [hlt]
  obtain ⟨x₃, hx₃⟩ := Filter.eventually_atTop.mp (hev_Lx.and hev_xsmall)
  let x₀ : ℝ := max x₁ (max x₃ (Real.exp 4))
  refine ⟨(10 : ℝ), by norm_num, x₀, ?_, ?_⟩
  · exact le_trans hx₁3 (le_max_left _ _)
  intro x hx
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : x₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxe4 : Real.exp 4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe4
  have hxe2 : Real.exp 2 ≤ x :=
    le_trans (Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 4)) hxe4
  obtain ⟨⟨hLe1, hlamk_le, herr1, herr2, hδlog_le, hLη_q, h6L_le⟩, hLβ_small, h2LM3⟩ := hx₃ x hx3
  set L : ℝ := Real.log x with hLdef
  have hL4 : 4 ≤ L := (Real.le_log_iff_exp_le hxpos).mpr hxe4
  have hL0 : 0 < L := by linarith only [hL4]
  have hlogL1 : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).mpr hLe1
  let u₀ : ℝ := x / L ^ 3
  have hu₀_pos : 0 < u₀ := by dsimp [u₀]; positivity
  have hu₀_le_x : u₀ ≤ x := by
    dsimp [u₀]
    have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ (by linarith only [hL4])
    exact div_le_self hxpos.le hL3
  let lam : ℕ → ℝ := fun i => (7 : ℝ) ^ (i - 1) * B * Real.log L
  have hlam1 : B₀ * Real.log L ≤ lam 1 := by
    dsimp [lam]; simp only [pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right hB₀B (by linarith only [hlogL1])
  have hlamk : lam k ≤ L ^ θ₂ := hlamk_le
  have hlam_step : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1) := by
    intro i hi1 hik
    dsimp [lam]
    have hi_eq : (7 : ℝ) ^ i = 7 * (7 : ℝ) ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      rw [pow_succ']
    rw [hi_eq]; exact le_of_eq (by ring)
  have hAset_eq := KcShiftUnif.Cutoff.mset_eq_Aset (k := k) (by omega) hB2 hxe2
  have hScl_le : KcShiftP71.Scl71 k lam ≤ K_scl * Real.log L := by
    unfold KcShiftP71.Scl71
    have hsum_eq : ∑ i ∈ Finset.Icc 1 k, lam i = (((7 : ℝ) ^ k - 1) * B / 6) * Real.log L := by
      have hfactor : ∑ i ∈ Finset.Icc 1 k, lam i =
          (∑ i ∈ Finset.Icc 1 k, (7 : ℝ) ^ (i - 1)) * (B * Real.log L) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; dsimp [lam]; ring
      rw [hfactor, KcShiftUnif.Cutoff.sum_seven_pow_Icc]; ring
    rw [hsum_eq]; dsimp [K_scl]
    have h1 : (((7 : ℝ) ^ k - 1) * B / 6) * Real.log L / Real.log 2 =
        (((7 : ℝ) ^ k - 1) * B / 6) / Real.log 2 * Real.log L := by ring
    rw [h1]; nlinarith only [hlogL1]
  have hexp_eq : (5 / 2 : ℝ) - Cpar - Epar / 2 = -γ + -(δ / 2 + ε) := by
    dsimp [Cpar, Epar]; ring
  have hLpow1 : L ^ ((5 / 2 : ℝ) - Cpar - Epar / 2) = L ^ (-γ) * L ^ (-(δ / 2 + ε)) := by
    rw [hexp_eq, Real.rpow_add hL0]
  have hLpow2 : L ^ (-(γ + 1)) = L ^ (-γ) * L ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  let Rw := fun (N : ℤ) (a : ℕ) (u v : ℝ) =>
    ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
      ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧
            (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0
  have hL1_unif : ∀ h : ℤ, h ≠ 0 → Even h → (h.natAbs : ℝ) ≤ L ^ β →
      ∑ a ∈ (Finset.range (Nat.ceil (L ^ M) + 1)).filter
        (fun a => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧
          (∀ i : Fin k, L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧
            (f i : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i),
        |Rw (-h) a u₀ x - KcShiftP71.Sa h a * (x - u₀) / (a : ℝ)| ≤ x * L ^ (-γ) := by
    intro h hh0 hhe hhle
    have hnh0 : (-h : ℤ) ≠ 0 := neg_ne_zero.mpr hh0
    have hnhe : Even (-h) := hhe.neg
    have hnhle : ((-h).natAbs : ℝ) ≤ L ^ β := by rwa [Int.natAbs_neg]
    have hcor := hCor73 x hx1 (-h) hnh0 hnhe hnhle lam hlam1 hlamk hlam_step
      (fun _ => u₀) (fun _ => x) (fun _ _ => ⟨hu₀_pos.le, hu₀_le_x, le_rfl⟩)
    dsimp only at hcor hAset_eq
    have hAeq : KcShiftP71.Aset71 k lam =
        (Finset.range (Nat.ceil (L ^ M) + 1)).filter
          (fun a => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧
            (∀ i : Fin k, L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧
              (f i : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i) := by
      rw [← hAset_eq]
      ext a
      simp only [KcShiftP71.Aset71, KcShiftP71.InA71, KcShiftP71.markSet71, Finset.mem_filter,
        L, lam]
    rw [hAeq] at hcor
    have hcor' : ∑ a ∈ (Finset.range (Nat.ceil (L ^ M) + 1)).filter
          (fun a => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧
            (∀ i : Fin k, L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧
              (f i : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i),
          |Rw (-h) a u₀ x - KcShiftP71.Sa h a * (x - u₀) / (a : ℝ)| ≤
        C₀ * (KcShiftP71.Scl71 k lam * x * L ^ (5 / 2 - Cpar - Epar / 2) * Real.log L +
          x * L ^ (-(γ + 1))) := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) hcor
      rw [KcShiftOneMultiplierProof.Sa_neg_eq]
    have hterm1 : KcShiftP71.Scl71 k lam * x *
        L ^ ((5 / 2 : ℝ) - Cpar - Epar / 2) * Real.log L ≤
        x * L ^ (-γ) * (K_scl * ((Real.log L) ^ 2 * L ^ (-(δ / 2 + ε)))) := by
      rw [hLpow1]
      have hnn : 0 ≤ x * (L ^ (-γ) * L ^ (-(δ / 2 + ε))) * Real.log L := by positivity
      calc KcShiftP71.Scl71 k lam * x * (L ^ (-γ) * L ^ (-(δ / 2 + ε))) * Real.log L
          = KcShiftP71.Scl71 k lam * (x * (L ^ (-γ) * L ^ (-(δ / 2 + ε))) * Real.log L) := by ring
        _ ≤ (K_scl * Real.log L) * (x * (L ^ (-γ) * L ^ (-(δ / 2 + ε))) * Real.log L) :=
            mul_le_mul_of_nonneg_right hScl_le hnn
        _ = x * L ^ (-γ) * (K_scl * ((Real.log L) ^ 2 * L ^ (-(δ / 2 + ε)))) := by ring
    have hterm2 : x * L ^ (-(γ + 1)) = x * L ^ (-γ) * L ^ (-(1 : ℝ)) := by rw [hLpow2]; ring
    have hcomb : C₀ * (KcShiftP71.Scl71 k lam * x *
          L ^ ((5 / 2 : ℝ) - Cpar - Epar / 2) * Real.log L + x * L ^ (-(γ + 1))) ≤
        x * L ^ (-γ) * (C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(δ / 2 + ε)))) + C₀ * L ^ (-(1 : ℝ))) := by
      have hadd := add_le_add hterm1 hterm2.le
      have hmul := mul_le_mul_of_nonneg_left hadd hC₀.le
      have hring : C₀ * (x * L ^ (-γ) * (K_scl * ((Real.log L) ^ 2 * L ^ (-(δ / 2 + ε)))) +
            x * L ^ (-γ) * L ^ (-(1 : ℝ))) =
          x * L ^ (-γ) * (C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(δ / 2 + ε)))) +
            C₀ * L ^ (-(1 : ℝ))) := by ring
      exact hmul.trans_eq hring
    have hsum_le1 : C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(δ / 2 + ε)))) + C₀ * L ^ (-(1 : ℝ)) ≤ 1 := by
      linarith only [herr1, herr2]
    have hfinal := mul_le_mul_of_nonneg_left hsum_le1 (show 0 ≤ x * L ^ (-γ) by positivity)
    rw [mul_one] at hfinal
    exact le_trans hcor' (le_trans hcomb hfinal)
  let msetx := (Finset.range (Nat.ceil (L ^ M) + 1)).filter
    (fun a => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧
      (∀ i : Fin k, L ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧
        (f i : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i)
  have hmset_bounds : ∀ a ∈ msetx, 1 ≤ a ∧ (a : ℝ) ≤ L ^ M := by
    intro a ha
    obtain ⟨f, hfp, hfI, rfl⟩ := (Finset.mem_filter.mp ha).2
    refine ⟨Finset.one_le_prod fun i _ => (hfp i).one_le, ?_⟩
    rw [Nat.cast_prod]
    calc ∏ i : Fin k, ((f i : ℕ) : ℝ)
        ≤ ∏ i : Fin k, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) :=
          Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hfI i).2)
      _ = L ^ (∑ i : Fin k, 2 * (7 : ℝ) ^ (i : ℕ) * B) := (Real.rpow_sum_of_pos hL0 _ _).symm
      _ = L ^ M := by
          congr 1; dsimp [M]
          rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (7 : ℝ) ^ i * B) k,
            ← Finset.sum_mul, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
          ring
  let Mh : ℕ := Nat.floor (L ^ β)
  let Hset : Finset ℤ := (Finset.Icc (-(Mh : ℤ)) (Mh : ℤ)).filter (fun h : ℤ => h ≠ 0 ∧ Even h)
  let Eh : ℤ → Finset ℕ := fun h => msetx.filter
    (fun a => L ^ (-η) * (KcShiftP71.Sa h a * x / (a : ℝ)) <
      |Rw (-h) a u₀ x - KcShiftP71.Sa h a * (x - u₀) / (a : ℝ)|)
  let E : Finset ℕ := Hset.biUnion Eh
  have hE_sub : E ⊆ msetx := by
    intro a ha
    obtain ⟨h, _, haEh⟩ := Finset.mem_biUnion.mp ha
    exact (Finset.mem_filter.mp haEh).1
  have hEh_recip : ∀ h ∈ Hset, ∑ a ∈ Eh h, (1 : ℝ) / (a : ℝ) ≤ L ^ (-((γ + β) / 2)) := by
    intro h hh
    have hh_f := (Finset.mem_filter.mp hh)
    have hhI := Finset.mem_Icc.mp hh_f.1
    have hhle : (h.natAbs : ℝ) ≤ L ^ β := by
      have hnat : h.natAbs ≤ Mh := by omega
      exact le_trans (by exact_mod_cast hnat) (Nat.floor_le (Real.rpow_nonneg hL0.le _))
    have hL1h := hL1_unif h hh_f.2.1 hh_f.2.2 hhle
    have hmarkov : L ^ (-η) * x * (∑ a ∈ Eh h, (1 : ℝ) / (a : ℝ)) ≤ x * L ^ (-γ) := by
      rw [Finset.mul_sum]
      calc ∑ a ∈ Eh h, L ^ (-η) * x * (1 / (a : ℝ))
          ≤ ∑ a ∈ Eh h, |Rw (-h) a u₀ x - KcShiftP71.Sa h a * (x - u₀) / (a : ℝ)| := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hlt := (Finset.mem_filter.mp ha).2
            have hSa1 : (1 : ℝ) ≤ KcShiftP71.Sa h a := KcShiftUnif.Cutoff.Sa_ge_one h a
            have ha0 : (0 : ℝ) < (a : ℝ) := by
              exact_mod_cast (hmset_bounds a (Finset.filter_subset _ _ ha)).1
            have hcmp : L ^ (-η) * x * (1 / (a : ℝ)) ≤
                L ^ (-η) * (KcShiftP71.Sa h a * x / (a : ℝ)) := by
              have h1 : x * (1 / (a : ℝ)) ≤ KcShiftP71.Sa h a * x / (a : ℝ) := by
                have e1 : x * (1 / (a : ℝ)) = 1 * (x / (a : ℝ)) := by ring
                have e2 : KcShiftP71.Sa h a * x / (a : ℝ) = KcShiftP71.Sa h a * (x / (a : ℝ)) := by ring
                nlinarith only [hSa1, show 0 ≤ x / (a : ℝ) by positivity, e1, e2]
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL0.le _)
            exact hcmp.trans hlt.le
        _ ≤ ∑ a ∈ msetx, |Rw (-h) a u₀ x - KcShiftP71.Sa h a * (x - u₀) / (a : ℝ)| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
        _ ≤ x * L ^ (-γ) := hL1h
    have hLsplit : L ^ (-γ) = L ^ (-η) * L ^ (-((γ + β) / 2)) := by
      rw [← Real.rpow_add hL0]; congr 1; dsimp [η]; ring
    have hpos : 0 < L ^ (-η) * x := mul_pos (Real.rpow_pos_of_pos hL0 _) hxpos
    have hmul : L ^ (-η) * x * (∑ a ∈ Eh h, (1 : ℝ) / (a : ℝ)) ≤
        L ^ (-η) * x * L ^ (-((γ + β) / 2)) := by
      calc L ^ (-η) * x * (∑ a ∈ Eh h, (1 : ℝ) / (a : ℝ))
          ≤ x * L ^ (-γ) := hmarkov
        _ = L ^ (-η) * x * L ^ (-((γ + β) / 2)) := by rw [hLsplit]; ring
    exact le_of_mul_le_mul_left hmul hpos
  have hE_recip : ∑ a ∈ E, (1 : ℝ) / (a : ℝ) ≤ 10 * L ^ (-η) := by
    have hsum1 : ∑ a ∈ E, (1 : ℝ) / (a : ℝ) ≤ ∑ h ∈ Hset, ∑ a ∈ Eh h, (1 : ℝ) / (a : ℝ) :=
      KcShiftOneMultiplierProof.sum_biUnion_le_sum_sum Hset Eh (fun a => (1 : ℝ) / (a : ℝ))
        (fun a => by positivity)
    have hsum2 : ∑ h ∈ Hset, ∑ a ∈ Eh h, (1 : ℝ) / (a : ℝ) ≤
        (Hset.card : ℝ) * L ^ (-((γ + β) / 2)) := by
      calc ∑ h ∈ Hset, ∑ a ∈ Eh h, (1 : ℝ) / (a : ℝ)
          ≤ ∑ _h ∈ Hset, L ^ (-((γ + β) / 2)) := Finset.sum_le_sum hEh_recip
        _ = (Hset.card : ℝ) * L ^ (-((γ + β) / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hHcard : (Hset.card : ℝ) ≤ 2 * L ^ β := by
      have h1 := KcShiftOneMultiplierProof.card_Hset_le Mh
      have h2 : (Mh : ℝ) ≤ L ^ β := Nat.floor_le (Real.rpow_nonneg hL0.le _)
      linarith
    have hpow : L ^ β * L ^ (-((γ + β) / 2)) = L ^ (-η) := by
      rw [← Real.rpow_add hL0]; congr 1; dsimp [η]; ring
    have h2le : 2 * L ^ (-η) ≤ 10 * L ^ (-η) := by
      have := Real.rpow_nonneg hL0.le (-η); linarith
    calc ∑ a ∈ E, (1 : ℝ) / (a : ℝ)
        ≤ (Hset.card : ℝ) * L ^ (-((γ + β) / 2)) := hsum1.trans hsum2
      _ ≤ (2 * L ^ β) * L ^ (-((γ + β) / 2)) :=
          mul_le_mul_of_nonneg_right hHcard (Real.rpow_nonneg hL0.le _)
      _ = 2 * L ^ (-η) := by rw [mul_assoc, hpow]
      _ ≤ 10 * L ^ (-η) := h2le
  refine ⟨E, hE_sub, hE_recip, ?_⟩
  intro a ha_mem ha_notE h hh0 hhe hhle
  have hh_mem : h ∈ Hset := KcShiftOneMultiplierProof.mem_Hset_of_natAbs_le hh0 hhe hhle
  have ha_notEh : a ∉ Eh h := fun hc => ha_notE (Finset.mem_biUnion.mpr ⟨h, hh_mem, hc⟩)
  have hnot_lt : |Rw (-h) a u₀ x - KcShiftP71.Sa h a * (x - u₀) / (a : ℝ)| ≤
      L ^ (-η) * (KcShiftP71.Sa h a * x / (a : ℝ)) := by
    by_contra hlt
    push Not at hlt
    exact ha_notEh (Finset.mem_filter.mpr ⟨ha_mem, hlt⟩)
  obtain ⟨ha1, haM⟩ := hmset_bounds a ha_mem
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hSa1 : (1 : ℝ) ≤ KcShiftP71.Sa h a := KcShiftUnif.Cutoff.Sa_ge_one h a
  have hN_small : ((-h).natAbs : ℝ) ≤ u₀ / 2 := by
    rw [Int.natAbs_neg]; exact hhle.trans hLβ_small
  let cnt_all := @Finset.filter ℕ
    (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - (-h) = (a : ℤ) * (q : ℤ))
    (Classical.decPred _) (Finset.range (Nat.floor x + 1))
  let cnt_lo := cnt_all.filter (fun p : ℕ => (p : ℝ) < u₀)
  let cnt_hi := cnt_all.filter (fun p : ℕ => u₀ ≤ (p : ℝ))
  have hcard_split : (cnt_all.card : ℝ) = (cnt_lo.card : ℝ) + (cnt_hi.card : ℝ) := by
    have hdisj : Disjoint cnt_lo cnt_hi := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      linarith
    have hunion : cnt_lo ∪ cnt_hi = cnt_all := by
      ext p; simp only [cnt_lo, cnt_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro h1; rcases lt_or_ge (p : ℝ) u₀ with hlt | hge
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr ⟨h1, hge⟩
    have hnat : cnt_all.card = cnt_lo.card + cnt_hi.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    exact_mod_cast hnat
  have hlo_bound : (cnt_lo.card : ℝ) ≤ 3 * (KcShiftP71.Sa h a * x / ((a : ℝ) * L ^ 2)) / L := by
    have h1 := KcShiftUnif.Cutoff.cnt_lo_card_le (x := x) (N := -h) ha1 hu₀_pos.le
    have ha_le_u₀ : (a : ℝ) ≤ u₀ := by
      have hM3 : L ^ (M + 3) = L ^ M * L ^ (3 : ℕ) := by rw [Real.rpow_add hL0, Real.rpow_ofNat]
      rw [show u₀ = x / L ^ 3 from rfl, le_div_iff₀ (by positivity)]
      have : (a : ℝ) * L ^ 3 ≤ L ^ M * L ^ 3 :=
        mul_le_mul_of_nonneg_right haM (by positivity)
      linarith only [this, hM3, h2LM3, show (0 : ℝ) < L ^ (M + 3) by positivity]
    have hdiv1 : (1 : ℝ) ≤ u₀ / (a : ℝ) := (one_le_div ha0).mpr ha_le_u₀
    have h2 : (u₀ + ((-h).natAbs : ℝ)) / (a : ℝ) + 1 ≤ 3 * (u₀ / (a : ℝ)) := by
      have h2a : (u₀ + ((-h).natAbs : ℝ)) / (a : ℝ) ≤ (2 * u₀) / (a : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hN_small, hu₀_pos]) ha0.le
      have h2b : (2 * u₀) / (a : ℝ) = 2 * (u₀ / (a : ℝ)) := by ring
      linarith only [hdiv1, h2a, h2b]
    have h3 : u₀ / (a : ℝ) = (x / ((a : ℝ) * L ^ 2)) / L := by
      dsimp [u₀]; field_simp [ha0.ne', hL0.ne']
    have h4 : x / ((a : ℝ) * L ^ 2) ≤ KcShiftP71.Sa h a * x / ((a : ℝ) * L ^ 2) := by
      have hnn : 0 ≤ x / ((a : ℝ) * L ^ 2) := by positivity
      have hEq : KcShiftP71.Sa h a * x / ((a : ℝ) * L ^ 2) =
          KcShiftP71.Sa h a * (x / ((a : ℝ) * L ^ 2)) := by ring
      nlinarith only [hSa1, hnn, hEq]
    have h1' : (cnt_lo.card : ℝ) ≤ (u₀ + ((-h).natAbs : ℝ)) / (a : ℝ) + 1 := h1
    have h5 := div_le_div_of_nonneg_right h4 hL0.le
    have hring : 3 * ((KcShiftP71.Sa h a * x / ((a : ℝ) * L ^ 2)) / L) =
        3 * (KcShiftP71.Sa h a * x / ((a : ℝ) * L ^ 2)) / L := by ring
    linarith only [h1', h2, h3, h5, hring]
  let δ_log : ℝ := (M + 8) * Real.log L / L
  have hδ_half : δ_log ≤ 1 / 2 := by
    have : δ_log ≤ (1 / 4 : ℝ) * L ^ (-η) := hδlog_le
    linarith only [this, hLη_q]
  have hlog2_le : Real.log 2 ≤ Real.log L := by
    have := Real.log_two_lt_d9; linarith only [this, hlogL1]
  have hRw_cmp := KcShiftUnif.Cutoff.Rw_between_cnt_hi (x := x) (N := -h)
    hxe4 ha1 haM hM0 rfl hN_small ⟨by linarith only [hL4], hlogL1, hlog2_le⟩
    rfl hδ_half
  dsimp only at hRw_cmp
  let M_main : ℝ := KcShiftP71.Sa h a * x / ((a : ℝ) * L ^ 2)
  have hM_main_pos : 0 < M_main := by dsimp [M_main]; positivity
  have hL2_pos : 0 < L ^ 2 := by positivity
  have hM_L2 : M_main * L ^ 2 = KcShiftP71.Sa h a * x / (a : ℝ) := by
    dsimp [M_main]; field_simp [ha0.ne', hL0.ne']
  have hu₀_err : KcShiftP71.Sa h a * u₀ / (a : ℝ) ≤ (1 / L) * (M_main * L ^ 2) := by
    rw [hM_L2]; dsimp [u₀]
    have hL3 : L ≤ L ^ 3 := by
      have h1 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL4]
      nlinarith only [h1, hL4]
    have h1 : x / L ^ 3 ≤ x / L := div_le_div_of_nonneg_left hxpos.le hL0 hL3
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ KcShiftP71.Sa h a / (a : ℝ) by positivity)
    have hEq1 : KcShiftP71.Sa h a / (a : ℝ) * (x / L ^ 3) =
        KcShiftP71.Sa h a * (x / L ^ 3) / (a : ℝ) := by ring
    have hEq2 : KcShiftP71.Sa h a / (a : ℝ) * (x / L) =
        1 / L * (KcShiftP71.Sa h a * x / (a : ℝ)) := by ring
    linarith only [h2, hEq1, hEq2]
  have h1L_le : 1 / L ≤ L ^ (-η) := by
    have h6' : 6 / L ≤ L ^ (-η) := h6L_le
    have h16 : 1 / L ≤ 6 / L := div_le_div_of_nonneg_right (by norm_num) hL0.le
    linarith only [h6', h16]
  have hRw_err : |Rw (-h) a u₀ x - M_main * L ^ 2| ≤ 2 * L ^ (-η) * (M_main * L ^ 2) := by
    have hsplit : Rw (-h) a u₀ x - M_main * L ^ 2 =
        (Rw (-h) a u₀ x - KcShiftP71.Sa h a * (x - u₀) / (a : ℝ)) -
          KcShiftP71.Sa h a * u₀ / (a : ℝ) := by
      rw [hM_L2]; ring
    rw [hsplit]
    have htri : |(Rw (-h) a u₀ x - KcShiftP71.Sa h a * (x - u₀) / (a : ℝ)) -
          KcShiftP71.Sa h a * u₀ / (a : ℝ)| ≤
        |Rw (-h) a u₀ x - KcShiftP71.Sa h a * (x - u₀) / (a : ℝ)| +
          |KcShiftP71.Sa h a * u₀ / (a : ℝ)| := by
      simpa [sub_eq_add_neg, abs_neg] using
        abs_add_le (Rw (-h) a u₀ x - KcShiftP71.Sa h a * (x - u₀) / (a : ℝ))
          (-(KcShiftP71.Sa h a * u₀ / (a : ℝ)))
    have habs_u₀ : |KcShiftP71.Sa h a * u₀ / (a : ℝ)| = KcShiftP71.Sa h a * u₀ / (a : ℝ) :=
      abs_of_nonneg (by positivity)
    rw [habs_u₀] at htri
    rw [← hM_L2] at hnot_lt
    have h3 : (1 / L) * (M_main * L ^ 2) ≤ L ^ (-η) * (M_main * L ^ 2) :=
      mul_le_mul_of_nonneg_right h1L_le (by positivity)
    linarith only [htri, hnot_lt, hu₀_err, h3]
  have hη_nn : 0 ≤ L ^ (-η) := Real.rpow_nonneg hL0.le _
  have hδ_nn : 0 ≤ δ_log := by dsimp [δ_log]; positivity
  have hcnt_hi_lo : (1 - 3 * L ^ (-η)) * M_main ≤ (cnt_hi.card : ℝ) := by
    have h1 : (1 - 2 * L ^ (-η)) * (M_main * L ^ 2) ≤ Rw (-h) a u₀ x := by
      have := (abs_le.mp hRw_err).1; linarith only [this]
    have h2 : (1 - 2 * L ^ (-η)) * (M_main * L ^ 2) ≤ (1 + δ_log) * L ^ 2 * (cnt_hi.card : ℝ) :=
      le_trans h1 hRw_cmp.2
    have h3 : (1 - 2 * L ^ (-η)) * M_main ≤ (1 + δ_log) * (cnt_hi.card : ℝ) := by
      have : (1 - 2 * L ^ (-η)) * M_main * L ^ 2 ≤ (1 + δ_log) * (cnt_hi.card : ℝ) * L ^ 2 := by
        linarith only [h2]
      exact le_of_mul_le_mul_right this hL2_pos
    have h4 : (1 - 3 * L ^ (-η)) * (1 + δ_log) ≤ 1 - 2 * L ^ (-η) := by
      have hδ4 : δ_log ≤ (1 / 4 : ℝ) * L ^ (-η) := hδlog_le
      have hLq' : L ^ (-η) ≤ 1 / 4 := hLη_q
      nlinarith only [hδ4, hδ_nn, hη_nn, hLq']
    have h5 : (1 - 3 * L ^ (-η)) * (1 + δ_log) * M_main ≤ (1 + δ_log) * (cnt_hi.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right h4 hM_main_pos.le) h3
    have h6 : (1 + δ_log) * ((1 - 3 * L ^ (-η)) * M_main) ≤ (1 + δ_log) * (cnt_hi.card : ℝ) := by
      linarith only [h5]
    exact le_of_mul_le_mul_left h6 (by linarith only [hδ_nn])
  have hcnt_hi_hi : (cnt_hi.card : ℝ) ≤ (1 + 6 * L ^ (-η)) * M_main := by
    have h1 : Rw (-h) a u₀ x ≤ (1 + 2 * L ^ (-η)) * (M_main * L ^ 2) := by
      have := (abs_le.mp hRw_err).2; linarith only [this]
    have h2 : (1 - δ_log) * L ^ 2 * (cnt_hi.card : ℝ) ≤ (1 + 2 * L ^ (-η)) * (M_main * L ^ 2) :=
      le_trans hRw_cmp.1 h1
    have h3 : (1 - δ_log) * (cnt_hi.card : ℝ) ≤ (1 + 2 * L ^ (-η)) * M_main := by
      have : (1 - δ_log) * (cnt_hi.card : ℝ) * L ^ 2 ≤ (1 + 2 * L ^ (-η)) * M_main * L ^ 2 := by
        linarith only [h2]
      exact le_of_mul_le_mul_right this hL2_pos
    have h4 : 1 + 2 * L ^ (-η) ≤ (1 - δ_log) * (1 + 6 * L ^ (-η)) := by
      have hδ4 : δ_log ≤ (1 / 4 : ℝ) * L ^ (-η) := hδlog_le
      have hLq' : L ^ (-η) ≤ 1 / 4 := hLη_q
      nlinarith only [hδ4, hδ_nn, hη_nn, hLq']
    have h5 : (1 - δ_log) * (cnt_hi.card : ℝ) ≤ (1 - δ_log) * ((1 + 6 * L ^ (-η)) * M_main) := by
      have := mul_le_mul_of_nonneg_right h4 hM_main_pos.le
      linarith only [h3, this]
    exact le_of_mul_le_mul_left h5 (by linarith only [hδ_half])
  have hlo_nn : 0 ≤ (cnt_lo.card : ℝ) := Nat.cast_nonneg _
  have hlo_le2 : (cnt_lo.card : ℝ) ≤ L ^ (-η) * M_main := by
    have h1 : 3 * M_main / L = (3 / L) * M_main := by ring
    have h2 : 3 / L ≤ L ^ (-η) := by
      have h6' : 6 / L ≤ L ^ (-η) := h6L_le
      have h36 : 3 / L ≤ 6 / L := div_le_div_of_nonneg_right (by norm_num) hL0.le
      linarith only [h6', h36]
    have h3 := mul_le_mul_of_nonneg_right h2 hM_main_pos.le
    linarith only [hlo_bound, h1, h3]
  have hcnt_abs : |(cnt_all.card : ℝ) - M_main| ≤ 7 * L ^ (-η) * M_main := by
    rw [abs_le, hcard_split]
    constructor <;> nlinarith only [hcnt_hi_lo, hcnt_hi_hi, hlo_nn, hlo_le2, hM_main_pos, hη_nn]
  have hmul := mul_le_mul_of_nonneg_right (show (7 : ℝ) ≤ 10 by norm_num)
    (show 0 ≤ L ^ (-η) * M_main by positivity)
  have hfinal_bound : |(cnt_all.card : ℝ) - M_main| ≤ 10 * L ^ (-η) * M_main := by
    linarith only [hcnt_abs, hmul]
  simpa only [cnt_all, M_main, KcShiftP71.Sa, KcShiftP71.Ser, L, η] using hfinal_bound
