import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M5RandGraph
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound.Stages

/-!
# Module M6: Bounded-Pattern Estimate via Thin Trace Graphs & Constraint Graph

Owner: Builder F.
Imports: `Core`, `M5RandGraph`, and private submodules under `M6PatternBound/`.
Provides:
- `bounded_pattern_wop`: Alon-Hoory-Linial Moore bound, thin trace graphs, pieces,
  comparison maps, constraint graph, propagation lemma, weight bins, multi-stage
  vertex budget, and union bound showing that for a fixed `ε ∈ (0, 1]` depending
  only on `D`, for every `(K0, C, I)` and all large `r`, the probability that
  `configGraph D r Φ` admits a violating `PairedPathSystem` is `< 1 / 4`.
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section FinalAssembly

private lemma real_log_le_four_rpow_quarter (x : ℝ) (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

private lemma dirichletQ_ge_of_pow_le (k0 M L : ℕ) (hL : M ^ (2 * k0 + 2) ≤ L) :
    M ≤ dirichletQ k0 L := by
  unfold dirichletQ
  apply Nat.le_floor
  have hpow : (M : ℝ) ^ (2 * k0 + 2 : ℕ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hpos : (0 : ℝ) < 2 * (k0 : ℝ) + 2 := by positivity
  have hexp : (M : ℝ) = ((M : ℝ) ^ (2 * (k0 : ℝ) + 2)) ^ (1 / (2 * (k0 : ℝ) + 2)) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg M), mul_one_div_cancel (ne_of_gt hpos), Real.rpow_one]
  rw [hexp]
  apply Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg M) _) _ (by positivity)
  rw [show (2 * (k0 : ℝ) + 2) = ((2 * k0 + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  exact hpow

private lemma sqrt_ge_of_sq_le (M L : ℕ) (hL : M * M ≤ L) :
    (M : ℝ) ≤ Real.sqrt (L : ℝ) := by
  have h1 : (M : ℝ) * (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  rw [← Real.sqrt_mul_self (Nat.cast_nonneg M)]
  exact Real.sqrt_le_sqrt h1

private lemma rpow_quarter_le_self {x : ℝ} (hx : 1 ≤ x) : x ^ (1 / 4 : ℝ) ≤ x := by
  calc x ^ (1 / 4 : ℝ)
      ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ = x := Real.rpow_one x

private lemma rpow_three_quarters_mul_le (M L : ℕ) (hL : M ^ 4 ≤ L) (hL1 : 1 ≤ L) :
    (M : ℝ) * (L : ℝ) ^ (3 / 4 : ℝ) ≤ (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hpow : (M : ℝ) ^ (4 : ℕ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hM_le : (M : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ) := by
    have hexp : (M : ℝ) = ((M : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg M)]
      norm_num
    rw [hexp]
    apply Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg M) _) _ (by norm_num)
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hpow
  calc (M : ℝ) * (L : ℝ) ^ (3 / 4 : ℝ)
      ≤ (L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg (le_of_lt hL_pos) _)
    _ = (L : ℝ) ^ ((1 / 4 : ℝ) + (3 / 4 : ℝ)) := (Real.rpow_add hL_pos _ _).symm
    _ = (L : ℝ) := by norm_num

private lemma rpow_quarter_mul_le (M L : ℕ) (hL : M ^ 4 ≤ L) (hL1 : 1 ≤ L) :
    (M : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ) ≤ (L : ℝ) := by
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hle : (L : ℝ) ^ (1 / 4 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
  calc (M : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ)
      ≤ (M : ℝ) * (L : ℝ) ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg M)
    _ ≤ (L : ℝ) := rpow_three_quarters_mul_le M L hL hL1

private lemma girthScale_ge_eventually (D : TwoPartDesign) (c : ℝ) (hc0 : 0 < c) (L0 : ℕ) :
    ∃ R : ℕ, ∀ r ≥ R, L0 ≤ girthScale D r c := by
  let N : ℕ := Nat.ceil (Real.exp ((L0 : ℝ) / c))
  obtain ⟨R, hR⟩ := D.hn_tendsto N
  refine ⟨R, fun r hr => ?_⟩
  unfold girthScale
  apply Nat.le_floor
  have hnr : (N : ℝ) ≤ (D.n r : ℝ) := by
    have := hR r hr
    unfold TwoPartDesign.n
    exact_mod_cast this
  have hexp_le : Real.exp ((L0 : ℝ) / c) ≤ (D.n r : ℝ) := le_trans (Nat.le_ceil _) hnr
  have hlog : (L0 : ℝ) / c ≤ Real.log (D.n r : ℝ) := by
    calc (L0 : ℝ) / c
        = Real.log (Real.exp ((L0 : ℝ) / c)) := (Real.log_exp _).symm
      _ ≤ Real.log (D.n r : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
  have hmul := (div_le_iff₀ hc0).mp hlog
  linarith

private noncomputable def weightedPatternEquiv (D : TwoPartDesign) (K0 C_nat I L : ℕ) :
    WeightedPattern D K0 C_nat I L ≃
      Σ bp : PatternBlueprint K0 C_nat I L, BpPiece bp → Fin (dBinMax D L) where
  toFun wp := ⟨wp.bp, wp.dBin⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instFintypeWeightedPattern (D : TwoPartDesign) (K0 C_nat I L : ℕ) :
    Fintype (WeightedPattern D K0 C_nat I L) :=
  Fintype.ofEquiv _ (weightedPatternEquiv D K0 C_nat I L).symm

private noncomputable def logCardWP (D : TwoPartDesign) (K0 C_nat I L : ℕ) (C : ℝ) : ℝ :=
  Real.log (blueprintBaseConst K0 C_nat I : ℝ) +
  ((s0Const K0 C_nat + 3 * I : ℕ) : ℝ) * Real.log ((C_nat * L + 1 : ℕ) : ℝ) +
  (2 * C * Real.sqrt (L : ℝ)) * Real.log (dBinMax D L : ℝ)

private lemma card_valid_weighted_patterns_le (D : TwoPartDesign) {K0 C_nat I L : ℕ} {C ε : ℝ}
    (hK0 : 1 ≤ K0) (hQ4 : 4 ≤ dirichletQ (k0Const K0 C_nat I) L)
    [DecidablePred (fun wp : WeightedPattern D K0 C_nat I L => wp.IsValid C ε)] :
    ((Finset.univ.filter (fun wp : WeightedPattern D K0 C_nat I L => wp.IsValid C ε)).card : ℝ) ≤
      Real.exp (logCardWP D K0 C_nat I L C) := by
  let _ : DecidablePred (fun bp : PatternBlueprint K0 C_nat I L => bp.IsValid C ε) :=
    Classical.decPred _
  let ValidWPs := Finset.univ.filter (fun wp : WeightedPattern D K0 C_nat I L => wp.IsValid C ε)
  let ValidBPs := Finset.univ.filter (fun bp : PatternBlueprint K0 C_nat I L => bp.IsValid C ε)
  let SigSet : Finset (Σ bp : PatternBlueprint K0 C_nat I L, BpPiece bp → Fin (dBinMax D L)) :=
    ValidBPs.sigma (fun _ => Finset.univ)
  have hcard_nat : ValidWPs.card ≤ ∑ bp ∈ ValidBPs, Fintype.card (BpPiece bp → Fin (dBinMax D L)) := by
    have hinj : ValidWPs.card ≤ SigSet.card := by
      refine Finset.card_le_card_of_injOn (weightedPatternEquiv D K0 C_nat I L) ?_ ?_
      · intro wp hwp
        have hval := (Finset.mem_filter.mp hwp).2
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval.1⟩, Finset.mem_univ _⟩
      · intro w₁ _ w₂ _ heq
        exact (weightedPatternEquiv D K0 C_nat I L).injective heq
    rw [Finset.card_sigma] at hinj
    exact hinj
  have hB_pos : (0 : ℝ) < (blueprintBaseConst K0 C_nat I : ℝ) := by
    exact_mod_cast blueprintBaseConst_pos K0 C_nat I
  have hCL_pos : (0 : ℝ) < ((C_nat * L + 1 : ℕ) : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (dBinMax D L : ℝ) := by unfold dBinMax; positivity
  have hbp_le : (ValidBPs.card : ℝ) ≤
      (blueprintBaseConst K0 C_nat I : ℝ) *
        ((C_nat * L + 1 : ℕ) : ℝ) ^ (s0Const K0 C_nat + 3 * I) := by
    have h1 : ValidBPs.card ≤ Fintype.card (PatternBlueprint K0 C_nat I L) :=
      Finset.card_le_univ _
    have h2 : ValidBPs.card ≤
        blueprintBaseConst K0 C_nat I * (C_nat * L + 1) ^ (s0Const K0 C_nat + 3 * I) :=
      le_trans h1 (card_patternBlueprint_le K0 C_nat I L)
    exact_mod_cast h2
  calc (ValidWPs.card : ℝ)
      ≤ ∑ bp ∈ ValidBPs, (Fintype.card (BpPiece bp → Fin (dBinMax D L)) : ℝ) := by
        exact_mod_cast hcard_nat
    _ ≤ ∑ _bp ∈ ValidBPs, (dBinMax D L : ℝ) ^ (2 * C * Real.sqrt (L : ℝ)) :=
        Finset.sum_le_sum (fun bp hbp => card_dBin_le bp (Finset.mem_filter.mp hbp).2 hK0 hQ4)
    _ = (ValidBPs.card : ℝ) * (dBinMax D L : ℝ) ^ (2 * C * Real.sqrt (L : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((blueprintBaseConst K0 C_nat I : ℝ) *
          ((C_nat * L + 1 : ℕ) : ℝ) ^ (s0Const K0 C_nat + 3 * I)) *
          (dBinMax D L : ℝ) ^ (2 * C * Real.sqrt (L : ℝ)) :=
        mul_le_mul_of_nonneg_right hbp_le (Real.rpow_nonneg (le_of_lt hd_pos) _)
    _ = Real.exp (logCardWP D K0 C_nat I L C) := by
        unfold logCardWP
        rw [Real.exp_add, Real.exp_add, Real.exp_log hB_pos,
          mul_comm _ (Real.log ((C_nat * L + 1 : ℕ) : ℝ)), ← Real.rpow_def_of_pos hCL_pos,
          Real.rpow_natCast,
          mul_comm _ (Real.log (dBinMax D L : ℝ)), ← Real.rpow_def_of_pos hd_pos]

private lemma exists_good_stage {D : TwoPartDesign} {r K0 C_nat I L : ℕ} {C : ℝ}
    (wp : WeightedPattern D K0 C_nat I L) (hwp : wp.IsValid C (chosenEps D))
    (hK0 : 1 ≤ K0) (hQ4 : 4 ≤ dirichletQ (k0Const K0 C_nat I) L) (hL : 1 ≤ L)
    (hsum_err : sumErrTerm D K0 C_nat I L C wp.bp.pieceLen ≤ (3 * D.δ / 16) * (L : ℝ)) :
    ∃ j ∈ Finset.Icc 1 wp.bp.jStar,
      stageNPlus D r wp j ≤ Real.exp (-(D.δ / (4 * (jMaxConst K0 C_nat : ℝ))) * (L : ℝ)) := by
  let bp := wp.bp
  have hv := hwp.1
  let jMax := jMaxConst K0 C_nat
  let γ : ℝ := D.δ / (4 * (jMax : ℝ))
  have hjMax_pos : (0 : ℝ) < (jMax : ℝ) := by exact_mod_cast jMaxConst_pos K0 C_nat hK0
  have hsum := sum_log_stageNPlus_le (r := r) wp hwp hK0 hQ4
  have hunp : Real.log (1 / D.wMin) * ((bp.totalLen : ℝ) - (bp.pairedLen : ℝ)) ≤
      (D.δ / 16) * (bp.totalLen : ℝ) := by
    have hlogw := log_inv_wMin_nonneg D
    have heps := chosenEps_mul_log_inv_wMin_le D
    calc Real.log (1 / D.wMin) * ((bp.totalLen : ℝ) - (bp.pairedLen : ℝ))
        ≤ Real.log (1 / D.wMin) * (chosenEps D * (bp.totalLen : ℝ)) :=
          mul_le_mul_of_nonneg_left hv.unpaired_le hlogw
      _ = (chosenEps D * Real.log (1 / D.wMin)) * (bp.totalLen : ℝ) := by ring
      _ ≤ (D.δ / 16) * (bp.totalLen : ℝ) :=
          mul_le_mul_of_nonneg_right heps (Nat.cast_nonneg _)
  have hL_le_H : (L : ℝ) ≤ (bp.totalLen : ℝ) := by exact_mod_cast hv.totalLen_ge
  have hsum_neg : ∑ j ∈ Finset.Icc 1 bp.jStar, Real.log (stageNPlus D r wp j) ≤
      -(D.δ / 4) * (L : ℝ) := by
    have hδ := D.hδ_pos
    nlinarith
  have hjStar_pos : 1 ≤ bp.jStar := jStar_pos_of_valid hv hL
  have hs_ne : (Finset.Icc 1 bp.jStar).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hjStar_pos⟩⟩
  have hs_card : (Finset.Icc 1 bp.jStar).card = bp.jStar := by rw [Nat.card_Icc]; omega
  have hjStar_le : bp.jStar ≤ jMax := by
    unfold PatternBlueprint.jStar
    exact Finset.sup_le (fun ci _ => hv.chainMult_le ci)
  have hlog_ex : ∃ j ∈ Finset.Icc 1 bp.jStar, Real.log (stageNPlus D r wp j) ≤ -γ * (L : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hlt : ∑ _j ∈ Finset.Icc 1 bp.jStar, (-γ * (L : ℝ)) <
        ∑ j ∈ Finset.Icc 1 bp.jStar, Real.log (stageNPlus D r wp j) :=
      Finset.sum_lt_sum_of_nonempty hs_ne hnot
    rw [Finset.sum_const, hs_card, nsmul_eq_mul] at hlt
    have hprod_le : (bp.jStar : ℝ) * γ ≤ D.δ / 4 := by
      have hjr : (bp.jStar : ℝ) ≤ (jMax : ℝ) := by exact_mod_cast hjStar_le
      have hγ_pos : 0 ≤ γ := div_nonneg (le_of_lt D.hδ_pos) (by positivity)
      calc (bp.jStar : ℝ) * γ
          ≤ (jMax : ℝ) * γ := mul_le_mul_of_nonneg_right hjr hγ_pos
        _ = D.δ / 4 := by
            dsimp only [γ]
            have hne : (jMax : ℝ) ≠ 0 := ne_of_gt hjMax_pos
            field_simp
    have hlow : -(D.δ / 4) * (L : ℝ) ≤ (bp.jStar : ℝ) * (-γ * (L : ℝ)) := by
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      nlinarith
    linarith
  obtain ⟨j, hj_mem, hj_log⟩ := hlog_ex
  refine ⟨j, hj_mem, ?_⟩
  rw [← Real.exp_log (stageNPlus_pos D r wp j)]
  exact Real.exp_le_exp.mpr hj_log

private lemma realization_yields_valid_weighted_pattern
    (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    {K0 I L : ℕ} {C ε : ℝ}
    (hK0 : 1 ≤ K0) (hC : 1 ≤ C) (hL3 : 3 ≤ L)
    (hQ4 : 4 ≤ dirichletQ (k0Const K0 (Nat.ceil C) I) L)
    (hsqrt_h0 : (D.h0 : ℝ) + 1 ≤ Real.sqrt (L : ℝ))
    (hsqrt_δ : 2 + 2 / D.δ ≤ Real.sqrt (L : ℝ))
    (hΦ : Φ ∈ GirthConfigs D r L)
    (P : PairedPathSystem (configGraph D r Φ) (Sum.inr (D.xB r)) K0 C I ε L) :
    ∃ wp : WeightedPattern D K0 (Nat.ceil C) I L,
      wp.IsValid C ε ∧
      wp.Realizes D r Φ (by have := (wp.bp.pieceLen_large hK0 hQ4).2.1; linarith) := by
  have hG : GirthGe (configGraph D r Φ) L := by
    simp only [GirthConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hΦ
    exact hΦ
  obtain ⟨bp, hv, ⟨R⟩⟩ := extract_blueprint D r Φ hK0 hC hL3 hG P
  obtain ⟨ht16, ht8, _, _, _⟩ := bp.pieceLen_large hK0 hQ4
  have ht1 : 1 ≤ bp.pieceLen := by linarith
  have hspec := bp.pieceLen_spec (by omega) (by omega)
  have ht_h0 : (D.h0 : ℝ) + 1 ≤ bp.pieceLen := le_trans hsqrt_h0 hspec.1
  have ht_δ : 2 + 2 / D.δ ≤ bp.pieceLen := le_trans hsqrt_δ hspec.1
  have ht_le_L : bp.pieceLen ≤ (L : ℝ) := by
    have hQ1 : (1 : ℝ) ≤ (dirichletQ (k0Const K0 (Nat.ceil C) I) L : ℝ) := by
      have : 1 ≤ dirichletQ (k0Const K0 (Nat.ceil C) I) L := by omega
      exact_mod_cast this
    calc bp.pieceLen
        ≤ (L : ℝ) / (dirichletQ (k0Const K0 (Nat.ceil C) I) L : ℝ) := hspec.2.1
      _ ≤ (L : ℝ) / 1 := div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by norm_num) hQ1
      _ = (L : ℝ) := div_one _
  have hbin_bounds : ∀ β : BpPiece bp,
      D.δ * bp.pieceLen / 2 ≤ (weightBin D (pieceWord bp ht1 R.ℓ β) : ℝ) ∧
      (weightBin D (pieceWord bp ht1 R.ℓ β) : ℝ) ≤ bp.pieceLen * Real.log (1 / D.wMin) := by
    intro β
    have hlen := bp.pieceLenNat_bounds ht1 β
    have hred := pieceWord_reduced bp ht1 R.ℓ_adm β
    exact (weight_bins_bound D ht_h0 ht_δ ht8 hlen.1 hlen.2).1 _ hred
  have hbin_lt : ∀ β : BpPiece bp, weightBin D (pieceWord bp ht1 R.ℓ β) < dBinMax D L := by
    intro β
    have hhi := (hbin_bounds β).2
    have hlogw := log_inv_wMin_nonneg D
    have hle_L : (weightBin D (pieceWord bp ht1 R.ℓ β) : ℝ) ≤ (L : ℝ) * Real.log (1 / D.wMin) :=
      le_trans hhi (mul_le_mul_of_nonneg_right ht_le_L hlogw)
    have hlt_fl : (L : ℝ) * Real.log (1 / D.wMin) <
        (Nat.floor ((L : ℝ) * Real.log (1 / D.wMin)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hlt_r : (weightBin D (pieceWord bp ht1 R.ℓ β) : ℝ) < (dBinMax D L : ℝ) := by
      unfold dBinMax; push_cast; linarith
    exact_mod_cast hlt_r
  let wp : WeightedPattern D K0 (Nat.ceil C) I L :=
    ⟨bp, fun β => ⟨weightBin D (pieceWord bp ht1 R.ℓ β), hbin_lt β⟩⟩
  refine ⟨wp, ⟨hv, fun β => hbin_bounds β⟩, ⟨R, R.ℓ_adm, fun _ => rfl⟩⟩

private lemma sumErrTerm_le_margin {D : TwoPartDesign} {K0 C_nat I L : ℕ} {C t : ℝ}
    (hC : 1 ≤ C) (hL1 : 1 ≤ L) (ht16 : 16 ≤ t)
    (ht_lo : Real.sqrt (L : ℝ) ≤ t)
    (ht_hi : t ≤ (L : ℝ) / (dirichletQ (k0Const K0 C_nat I) L : ℝ))
    (hQ_pos : (0 : ℝ) < (dirichletQ (k0Const K0 C_nat I) L : ℝ))
    (hS3 : 64 * C / 3 ≤ Real.sqrt (L : ℝ))
    (hS4 : 128 * C * Real.log (1 / D.wMin) / (3 * D.δ) ≤ Real.sqrt (L : ℝ))
    (hQ2 : 22 * (T0Const K0 C_nat : ℝ) ≤ (dirichletQ (k0Const K0 C_nat I) L : ℝ))
    (hQ3 : 4096 * (k0Const K0 C_nat I : ℝ) * Real.log (1 / D.wMin) / (3 * D.δ) ≤
      (dirichletQ (k0Const K0 C_nat I) L : ℝ)) :
    sumErrTerm D K0 C_nat I L C t ≤ (3 * D.δ / 16) * (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
  have hsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hL_pos)
  have hL_div_t : (L : ℝ) / t ≤ Real.sqrt (L : ℝ) := by
    calc (L : ℝ) / t
        ≤ (L : ℝ) / Real.sqrt (L : ℝ) := div_le_div_of_nonneg_left (le_of_lt hL_pos) hsqrt_pos ht_lo
      _ = Real.sqrt (L : ℝ) := by
          rw [div_eq_iff (ne_of_gt hsqrt_pos), hsq]
  have hlogW_nn : 0 ≤ Real.log (1 / D.wMin) := log_inv_wMin_nonneg D
  have hδ := D.hδ_pos
  have hA1 : (D.δ / 2) * (2 * C * (L : ℝ) / t) ≤ (3 * D.δ / 64) * (L : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hS3 (le_of_lt hsqrt_pos)
    have hC_sqrt : C * Real.sqrt (L : ℝ) ≤ (3 / 64 : ℝ) * (L : ℝ) := by
      linarith only [hm, hsq]
    have h1 : 2 * C * (L : ℝ) / t ≤ 2 * C * Real.sqrt (L : ℝ) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hL_div_t (by linarith only [hC])
    nlinarith only [hδ, hC_sqrt, h1]
  have hA2 : (D.δ / 2) * ((T0Const K0 C_nat : ℝ) * (t + 1)) ≤ (3 * D.δ / 64) * (L : ℝ) := by
    have ht1 : t + 1 ≤ 2 * ((L : ℝ) / (dirichletQ (k0Const K0 C_nat I) L : ℝ)) := by
      linarith only [ht16, ht_hi]
    have hT0_nn : (0 : ℝ) ≤ (T0Const K0 C_nat : ℝ) := Nat.cast_nonneg _
    have hT0_div : (T0Const K0 C_nat : ℝ) * ((L : ℝ) / (dirichletQ (k0Const K0 C_nat I) L : ℝ)) ≤
        (3 / 64 : ℝ) * (L : ℝ) := by
      rw [← mul_div_assoc, div_le_iff₀ hQ_pos]
      nlinarith only [hQ2, hL_pos, hT0_nn]
    have hm := mul_le_mul_of_nonneg_left ht1 hT0_nn
    nlinarith only [hδ, hm, hT0_div]
  have hA3 : Real.log (1 / D.wMin) * (64 * (k0Const K0 C_nat I : ℝ) * t) ≤ (3 * D.δ / 64) * (L : ℝ) := by
    have h3δ : 0 < 3 * D.δ := by linarith only [hδ]
    have hm := (div_le_iff₀ h3δ).mp hQ3
    have hdiv : 64 * (k0Const K0 C_nat I : ℝ) * Real.log (1 / D.wMin) *
        ((L : ℝ) / (dirichletQ (k0Const K0 C_nat I) L : ℝ)) ≤ (3 * D.δ / 64) * (L : ℝ) := by
      rw [← mul_div_assoc, div_le_iff₀ hQ_pos]
      nlinarith only [hm, hL_pos]
    have hcoeff_nn : 0 ≤ Real.log (1 / D.wMin) * (64 * (k0Const K0 C_nat I : ℝ)) := by positivity
    calc Real.log (1 / D.wMin) * (64 * (k0Const K0 C_nat I : ℝ) * t)
        = (Real.log (1 / D.wMin) * (64 * (k0Const K0 C_nat I : ℝ))) * t := by ring
      _ ≤ (Real.log (1 / D.wMin) * (64 * (k0Const K0 C_nat I : ℝ))) *
            ((L : ℝ) / (dirichletQ (k0Const K0 C_nat I) L : ℝ)) :=
          mul_le_mul_of_nonneg_left ht_hi hcoeff_nn
      _ = 64 * (k0Const K0 C_nat I : ℝ) * Real.log (1 / D.wMin) *
            ((L : ℝ) / (dirichletQ (k0Const K0 C_nat I) L : ℝ)) := by ring
      _ ≤ (3 * D.δ / 64) * (L : ℝ) := hdiv
  have hA4 : Real.log (1 / D.wMin) * (C * (L : ℝ) / (t - 1)) ≤ (3 * D.δ / 64) * (L : ℝ) := by
    have htm1 : t / 2 ≤ t - 1 := by linarith only [ht16]
    have hfrac : C * (L : ℝ) / (t - 1) ≤ 2 * C * Real.sqrt (L : ℝ) := by
      calc C * (L : ℝ) / (t - 1)
          ≤ C * (L : ℝ) / (t / 2) := div_le_div_of_nonneg_left (by positivity) (by linarith only [ht16]) htm1
        _ = 2 * C * ((L : ℝ) / t) := by ring
        _ ≤ 2 * C * Real.sqrt (L : ℝ) := mul_le_mul_of_nonneg_left hL_div_t (by linarith only [hC])
    have h3δ : 0 < 3 * D.δ := by linarith only [hδ]
    have hS4_mul := (div_le_iff₀ h3δ).mp hS4
    have hm := mul_le_mul_of_nonneg_right hS4_mul (le_of_lt hsqrt_pos)
    have hm' : 128 * C * Real.log (1 / D.wMin) * Real.sqrt (L : ℝ) ≤ 3 * D.δ * (L : ℝ) := by
      calc 128 * C * Real.log (1 / D.wMin) * Real.sqrt (L : ℝ)
          ≤ Real.sqrt (L : ℝ) * (3 * D.δ) * Real.sqrt (L : ℝ) := hm
        _ = 3 * D.δ * (Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ)) := by ring
        _ = 3 * D.δ * (L : ℝ) := by rw [hsq]
    have hlw_step := mul_le_mul_of_nonneg_left hfrac hlogW_nn
    linarith only [hm', hlw_step]
  unfold sumErrTerm
  linarith only [hA1, hA2, hA3, hA4]

private lemma unionErr_le_margin {D : TwoPartDesign} {K0 C_nat I L r M4 M5 : ℕ} {C γ t : ℝ}
    (hC : 1 ≤ C) (hL1 : 1 ≤ L) (ht16 : 16 ≤ t) (hγ_pos : 0 < γ)
    (ht_lo : Real.sqrt (L : ℝ) ≤ t)
    (ht_hi : t ≤ (L : ℝ) / (dirichletQ (k0Const K0 C_nat I) L : ℝ))
    (hQ_pos : (0 : ℝ) < (dirichletQ (k0Const K0 C_nat I) L : ℝ))
    (hr1 : 2 * C / γ ≤ (r : ℝ) + 1)
    (hB3_in : 8 * (Real.log 4 + Real.log (blueprintBaseConst K0 C_nat I : ℝ) +
      (s0Const K0 C_nat : ℝ) * Real.log (1 / D.pMin)) / γ ≤ (L : ℝ))
    (hM4_pow : M4 ^ 4 ≤ L)
    (hM4_ge : 32 * ((s0Const K0 C_nat + 3 * I : ℕ) : ℝ) * ((C_nat + 1 : ℕ) : ℝ) / γ ≤ (M4 : ℝ))
    (hM5_pow : M5 ^ 4 ≤ L)
    (hM5_ge : 64 * C * (Real.log (1 / D.wMin) + 1) / γ ≤ (M5 : ℝ))
    (hQ4_le : 16 * (s0Const K0 C_nat : ℝ) * Real.log (Fintype.card (SignedLetter D.S) : ℝ) / γ ≤
      (dirichletQ (k0Const K0 C_nat I) L : ℝ))
    (hQ5_le : 32 * C * Real.log (Fintype.card (SignedLetter D.S) : ℝ) / γ ≤
      (dirichletQ (k0Const K0 C_nat I) L : ℝ))
    (hS5_le : 128 * C * Real.log (Fintype.card (SignedLetter D.S) : ℝ) / γ ≤ Real.sqrt (L : ℝ)) :
    logCardWP D K0 C_nat I L C +
      stageErrExp D r K0 C_nat L C (γ / 8) t
        (1 / (dirichletQ (k0Const K0 C_nat I) L : ℝ) + 2 / t) +
      Real.log 4 ≤ (7 / 8 : ℝ) * γ * (L : ℝ) := by
  let k0 := k0Const K0 C_nat I
  let s0 := s0Const K0 C_nat
  let logT := Real.log (Fintype.card (SignedLetter D.S) : ℝ)
  let logW := Real.log (1 / D.wMin)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
  have hsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hL_pos)
  have hL_div_t : (L : ℝ) / t ≤ Real.sqrt (L : ℝ) := by
    calc (L : ℝ) / t
        ≤ (L : ℝ) / Real.sqrt (L : ℝ) := div_le_div_of_nonneg_left (le_of_lt hL_pos) hsqrt_pos ht_lo
      _ = Real.sqrt (L : ℝ) := by rw [div_eq_iff (ne_of_gt hsqrt_pos), hsq]
  have hlogT_nn : 0 ≤ logT := by
    have h5 : (5 : ℝ) ≤ (Fintype.card (SignedLetter D.S) : ℝ) := by
      exact_mod_cast card_signedLetter_ge_five D
    exact Real.log_nonneg (by linarith only [h5])
  have hlogW_nn : 0 ≤ logW := log_inv_wMin_nonneg D
  have hB2 : C * (L : ℝ) / (4 * ((r : ℝ) + 1)) ≤ (γ / 8) * (L : ℝ) := by
    have hmul := (div_le_iff₀ hγ_pos).mp hr1
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ((r : ℝ) + 1))]
    nlinarith only [hmul, hL_pos]
  have hB3 : Real.log 4 + Real.log (blueprintBaseConst K0 C_nat I : ℝ) +
      (s0 : ℝ) * Real.log (1 / D.pMin) ≤ (γ / 8) * (L : ℝ) := by
    have hmul := (div_le_iff₀ hγ_pos).mp hB3_in
    linarith only [hmul]
  have hB4 : ((s0 + 3 * I : ℕ) : ℝ) * Real.log ((C_nat * L + 1 : ℕ) : ℝ) ≤ (γ / 8) * (L : ℝ) := by
    have hCL_le : ((C_nat * L + 1 : ℕ) : ℝ) ≤ ((C_nat + 1 : ℕ) : ℝ) * (L : ℝ) := by
      have : C_nat * L + 1 ≤ (C_nat + 1) * L := by nlinarith only [hL1]
      exact_mod_cast this
    have hC1_ge1 : (1 : ℝ) ≤ ((C_nat + 1 : ℕ) : ℝ) := by
      have : 1 ≤ C_nat + 1 := by omega
      exact_mod_cast this
    have hlog_bd : Real.log ((C_nat * L + 1 : ℕ) : ℝ) ≤
        4 * ((C_nat + 1 : ℕ) : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ) := by
      calc Real.log ((C_nat * L + 1 : ℕ) : ℝ)
          ≤ Real.log (((C_nat + 1 : ℕ) : ℝ) * (L : ℝ)) := Real.log_le_log (by positivity) hCL_le
        _ ≤ 4 * (((C_nat + 1 : ℕ) : ℝ) * (L : ℝ)) ^ (1 / 4 : ℝ) :=
            real_log_le_four_rpow_quarter _ (by positivity)
        _ = 4 * (((C_nat + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ)) := by
            rw [Real.mul_rpow (by positivity) (le_of_lt hL_pos)]
        _ ≤ 4 * (((C_nat + 1 : ℕ) : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ)) := by
            gcongr; exact rpow_quarter_le_self hC1_ge1
        _ = 4 * ((C_nat + 1 : ℕ) : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ) := by ring
    have hM4_bd := rpow_quarter_mul_le M4 L hM4_pow hL1
    have hM4_mul := (div_le_iff₀ hγ_pos).mp hM4_ge
    have hrp_nn : 0 ≤ (L : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (le_of_lt hL_pos) _
    have hm1 := mul_le_mul_of_nonneg_left hlog_bd (Nat.cast_nonneg (s0 + 3 * I))
    have hm2 := mul_le_mul_of_nonneg_right hM4_mul hrp_nn
    nlinarith only [hγ_pos, hM4_bd, hm1, hm2]
  have hB5 : (2 * C * Real.sqrt (L : ℝ)) * Real.log (dBinMax D L : ℝ) ≤ (γ / 8) * (L : ℝ) := by
    have hd_pos : (0 : ℝ) < (dBinMax D L : ℝ) := by unfold dBinMax; positivity
    have hd_le : (dBinMax D L : ℝ) ≤ (logW + 1) * (L : ℝ) := by
      unfold dBinMax; push_cast
      have hfl : (Nat.floor ((L : ℝ) * logW) : ℝ) ≤ (L : ℝ) * logW :=
        Nat.floor_le (mul_nonneg (le_of_lt hL_pos) hlogW_nn)
      have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      linarith only [hfl, hL1r]
    have hAw_ge1 : (1 : ℝ) ≤ logW + 1 := by linarith only [hlogW_nn]
    have hlog_bd : Real.log (dBinMax D L : ℝ) ≤ 4 * (logW + 1) * (L : ℝ) ^ (1 / 4 : ℝ) := by
      calc Real.log (dBinMax D L : ℝ)
          ≤ Real.log ((logW + 1) * (L : ℝ)) := Real.log_le_log hd_pos hd_le
        _ ≤ 4 * ((logW + 1) * (L : ℝ)) ^ (1 / 4 : ℝ) :=
            real_log_le_four_rpow_quarter _ (by positivity)
        _ = 4 * ((logW + 1) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ)) := by
            rw [Real.mul_rpow (by linarith only [hlogW_nn]) (le_of_lt hL_pos)]
        _ ≤ 4 * ((logW + 1) * (L : ℝ) ^ (1 / 4 : ℝ)) := by
            gcongr; exact rpow_quarter_le_self hAw_ge1
        _ = 4 * (logW + 1) * (L : ℝ) ^ (1 / 4 : ℝ) := by ring
    have hsqrt_mul : Real.sqrt (L : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ) = (L : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]; norm_num
    have hM5_bd := rpow_three_quarters_mul_le M5 L hM5_pow hL1
    have hM5_mul := (div_le_iff₀ hγ_pos).mp hM5_ge
    have hrp34_nn : 0 ≤ (L : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (le_of_lt hL_pos) _
    have hm1 : (2 * C * Real.sqrt (L : ℝ)) * Real.log (dBinMax D L : ℝ) ≤
        8 * C * (logW + 1) * (L : ℝ) ^ (3 / 4 : ℝ) := by
      calc (2 * C * Real.sqrt (L : ℝ)) * Real.log (dBinMax D L : ℝ)
          ≤ (2 * C * Real.sqrt (L : ℝ)) * (4 * (logW + 1) * (L : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_bd (by positivity)
        _ = 8 * C * (logW + 1) * (Real.sqrt (L : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = 8 * C * (logW + 1) * (L : ℝ) ^ (3 / 4 : ℝ) := by rw [hsqrt_mul]
    have hm2 := mul_le_mul_of_nonneg_right hM5_mul hrp34_nn
    nlinarith only [hγ_pos, hM5_bd, hm1, hm2]
  have hB6 : (s0 : ℝ) * (t + 1) * logT ≤ (γ / 8) * (L : ℝ) := by
    have hQ4_mul := (div_le_iff₀ hγ_pos).mp hQ4_le
    have ht1 : t + 1 ≤ 2 * ((L : ℝ) / (dirichletQ k0 L : ℝ)) := by linarith only [ht16, ht_hi]
    have hcoeff_nn : 0 ≤ (s0 : ℝ) * logT := by positivity
    have hdiv : 2 * (s0 : ℝ) * logT * ((L : ℝ) / (dirichletQ k0 L : ℝ)) ≤ (γ / 8) * (L : ℝ) := by
      rw [← mul_div_assoc, div_le_iff₀ hQ_pos]
      nlinarith only [hQ4_mul, hL_pos]
    calc (s0 : ℝ) * (t + 1) * logT
        = ((s0 : ℝ) * logT) * (t + 1) := by ring
      _ ≤ ((s0 : ℝ) * logT) * (2 * ((L : ℝ) / (dirichletQ k0 L : ℝ))) :=
          mul_le_mul_of_nonneg_left ht1 hcoeff_nn
      _ = 2 * (s0 : ℝ) * logT * ((L : ℝ) / (dirichletQ k0 L : ℝ)) := by ring
      _ ≤ (γ / 8) * (L : ℝ) := hdiv
  have hB7 : (2 * C * (L : ℝ) / t) *
      ((1 / (dirichletQ k0 L : ℝ) + 2 / t) * t + 2) * logT ≤ (γ / 8) * (L : ℝ) := by
    have hrew : (2 * C * (L : ℝ) / t) * ((1 / (dirichletQ k0 L : ℝ) + 2 / t) * t + 2) * logT =
        2 * C * logT * ((L : ℝ) / (dirichletQ k0 L : ℝ)) +
        8 * C * logT * ((L : ℝ) / t) := by
      have htne : t ≠ 0 := by linarith only [ht16]
      have hQne : (dirichletQ k0 L : ℝ) ≠ 0 := ne_of_gt hQ_pos
      field_simp; ring
    rw [hrew]
    have h7a : 2 * C * logT * ((L : ℝ) / (dirichletQ k0 L : ℝ)) ≤ (γ / 16) * (L : ℝ) := by
      have hQ5_mul := (div_le_iff₀ hγ_pos).mp hQ5_le
      rw [← mul_div_assoc, div_le_iff₀ hQ_pos]
      nlinarith only [hQ5_mul, hL_pos]
    have h7b : 8 * C * logT * ((L : ℝ) / t) ≤ (γ / 16) * (L : ℝ) := by
      have hS5_mul := (div_le_iff₀ hγ_pos).mp hS5_le
      have hm1 := mul_le_mul_of_nonneg_right hS5_mul (le_of_lt hsqrt_pos)
      have hm1' : 128 * C * logT * Real.sqrt (L : ℝ) ≤ γ * (L : ℝ) := by
        calc 128 * C * logT * Real.sqrt (L : ℝ)
            ≤ Real.sqrt (L : ℝ) * γ * Real.sqrt (L : ℝ) := hm1
          _ = γ * (Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ)) := by ring
          _ = γ * (L : ℝ) := by rw [hsq]
      have hm2 := mul_le_mul_of_nonneg_left hL_div_t (by positivity : 0 ≤ 8 * C * logT)
      linarith only [hm1', hm2]
    linarith only [h7a, h7b]
  unfold logCardWP stageErrExp
  linarith only [hB2, hB3, hB4, hB5, hB6, hB7]

private lemma exists_threshold_L0 (D : TwoPartDesign) (K0 I : ℕ) (C : ℝ)
    (hK0 : 1 ≤ K0) (hC : 1 ≤ C) :
    let C_nat := Nat.ceil C
    let jMax := jMaxConst K0 C_nat
    let γ := D.δ / (4 * (jMax : ℝ))
    let η := γ / 8
    ∃ (L0 R_r : ℕ), ∀ (L r : ℕ), L0 ≤ L → R_r ≤ r →
      3 ≤ L ∧
      4 ≤ dirichletQ (k0Const K0 C_nat I) L ∧
      (D.h0 : ℝ) + 1 ≤ Real.sqrt (L : ℝ) ∧
      2 + 2 / D.δ ≤ Real.sqrt (L : ℝ) ∧
      (∀ t : ℝ, Real.sqrt (L : ℝ) ≤ t →
        t ≤ (L : ℝ) / (dirichletQ (k0Const K0 C_nat I) L : ℝ) → 16 ≤ t →
        sumErrTerm D K0 C_nat I L C t ≤ (3 * D.δ / 16) * (L : ℝ) ∧
        logCardWP D K0 C_nat I L C +
          stageErrExp D r K0 C_nat L C η t
            (1 / (dirichletQ (k0Const K0 C_nat I) L : ℝ) + 2 / t) +
          Real.log 4 ≤ (7 / 8 : ℝ) * γ * (L : ℝ)) := by
  dsimp only
  let C_nat := Nat.ceil C
  let k0 := k0Const K0 C_nat I
  let s0 := s0Const K0 C_nat
  let T0 := T0Const K0 C_nat
  let jMax := jMaxConst K0 C_nat
  let γ : ℝ := D.δ / (4 * (jMax : ℝ))
  let logT : ℝ := Real.log (Fintype.card (SignedLetter D.S) : ℝ)
  let logW : ℝ := Real.log (1 / D.wMin)
  let logP : ℝ := Real.log (1 / D.pMin)
  let B : ℕ := blueprintBaseConst K0 C_nat I
  have hjMax_pos : (0 : ℝ) < (jMax : ℝ) := by exact_mod_cast jMaxConst_pos K0 C_nat hK0
  have hγ_pos : 0 < γ := div_pos D.hδ_pos (by positivity)
  let R_r : ℕ := Nat.ceil (2 * C / γ) + 1
  let Q1 : ℕ := 4
  let Q2 : ℕ := 22 * T0 + 1
  let Q3 : ℕ := Nat.ceil (4096 * (k0 : ℝ) * logW / (3 * D.δ)) + 1
  let Q4 : ℕ := Nat.ceil (16 * (s0 : ℝ) * logT / γ) + 1
  let Q5 : ℕ := Nat.ceil (32 * C * logT / γ) + 1
  let Q_req : ℕ := max Q1 (max Q2 (max Q3 (max Q4 Q5)))
  let S1 : ℕ := D.h0 + 1
  let S2 : ℕ := Nat.ceil (2 + 2 / D.δ)
  let S3 : ℕ := Nat.ceil (64 * C / 3) + 1
  let S4 : ℕ := Nat.ceil (128 * C * logW / (3 * D.δ)) + 1
  let S5 : ℕ := Nat.ceil (128 * C * logT / γ) + 1
  let S_req : ℕ := max S1 (max S2 (max S3 (max S4 S5)))
  let M4 : ℕ := Nat.ceil (32 * ((s0 + 3 * I : ℕ) : ℝ) * ((C_nat + 1 : ℕ) : ℝ) / γ)
  let M5 : ℕ := Nat.ceil (64 * C * (logW + 1) / γ)
  let M_req : ℕ := max M4 M5
  let L_lin : ℕ := max 3 (Nat.ceil (8 * (Real.log 4 + Real.log (B : ℝ) + (s0 : ℝ) * logP) / γ) + 1)
  let L0 : ℕ := max L_lin (max (Q_req ^ (2 * k0 + 2)) (max (S_req * S_req) (M_req ^ 4)))
  refine ⟨L0, R_r, fun L r hL hr => ?_⟩
  have hL_lin : L_lin ≤ L := le_trans (le_max_left _ _) hL
  have hL_Q : Q_req ^ (2 * k0 + 2) ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
  have hL_S : S_req * S_req ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
  have hL_M : M_req ^ 4 ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
  have hL3 : 3 ≤ L := le_trans (le_max_left _ _) hL_lin
  have hL1 : 1 ≤ L := by omega
  have hQ_ge : Q_req ≤ dirichletQ k0 L := dirichletQ_ge_of_pow_le k0 Q_req L hL_Q
  have hQ4 : 4 ≤ dirichletQ k0 L := le_trans (le_max_left _ _) hQ_ge
  have hQ_pos : (0 : ℝ) < (dirichletQ k0 L : ℝ) := by
    have : 1 ≤ dirichletQ k0 L := by omega
    exact_mod_cast this
  have hS_ge : (S_req : ℝ) ≤ Real.sqrt (L : ℝ) := sqrt_ge_of_sq_le S_req L hL_S
  have hsqrt_h0 : (D.h0 : ℝ) + 1 ≤ Real.sqrt (L : ℝ) := by
    have h1 : (S1 : ℝ) ≤ (S_req : ℝ) := by exact_mod_cast (le_max_left S1 _)
    have h2 : (D.h0 : ℝ) + 1 = (S1 : ℝ) := by dsimp only [S1]; push_cast; ring
    linarith only [h1, h2, hS_ge]
  have hsqrt_δ : 2 + 2 / D.δ ≤ Real.sqrt (L : ℝ) := by
    have h1 : (S2 : ℝ) ≤ (S_req : ℝ) := by
      exact_mod_cast (le_trans (le_max_left S2 _) (le_max_right S1 _))
    exact le_trans (Nat.le_ceil _) (le_trans h1 hS_ge)
  have hS3 : 64 * C / 3 ≤ Real.sqrt (L : ℝ) := by
    have h1 : (S3 : ℝ) ≤ (S_req : ℝ) := by
      exact_mod_cast (le_trans (le_max_left S3 _) (le_trans (le_max_right S2 _) (le_max_right S1 _)))
    have h2 : 64 * C / 3 ≤ (S3 : ℝ) := by
      dsimp only [S3]; push_cast; linarith only [Nat.le_ceil (64 * C / 3)]
    linarith only [h1, h2, hS_ge]
  have hS4 : 128 * C * logW / (3 * D.δ) ≤ Real.sqrt (L : ℝ) := by
    have h1 : (S4 : ℝ) ≤ (S_req : ℝ) := by
      exact_mod_cast (le_trans (le_max_left S4 _)
        (le_trans (le_max_right S3 _) (le_trans (le_max_right S2 _) (le_max_right S1 _))))
    have h2 : 128 * C * logW / (3 * D.δ) ≤ (S4 : ℝ) := by
      dsimp only [S4]; push_cast; linarith only [Nat.le_ceil (128 * C * logW / (3 * D.δ))]
    linarith only [h1, h2, hS_ge]
  have hS5 : 128 * C * logT / γ ≤ Real.sqrt (L : ℝ) := by
    have h1 : (S5 : ℝ) ≤ (S_req : ℝ) := by
      exact_mod_cast (le_trans (le_max_right S4 _)
        (le_trans (le_max_right S3 _) (le_trans (le_max_right S2 _) (le_max_right S1 _))))
    have h2 : 128 * C * logT / γ ≤ (S5 : ℝ) := by
      dsimp only [S5]; push_cast; linarith only [Nat.le_ceil (128 * C * logT / γ)]
    linarith only [h1, h2, hS_ge]
  have hQ2 : 22 * (T0 : ℝ) ≤ (dirichletQ k0 L : ℝ) := by
    have h1 : Q2 ≤ dirichletQ k0 L := le_trans (le_trans (le_max_left Q2 _) (le_max_right Q1 _)) hQ_ge
    have h2 : (Q2 : ℝ) ≤ (dirichletQ k0 L : ℝ) := by exact_mod_cast h1
    dsimp only [Q2] at h2; push_cast at h2; linarith only [h2]
  have hQ3 : 4096 * (k0 : ℝ) * logW / (3 * D.δ) ≤ (dirichletQ k0 L : ℝ) := by
    have h1 : Q3 ≤ dirichletQ k0 L :=
      le_trans (le_trans (le_max_left Q3 _) (le_trans (le_max_right Q2 _) (le_max_right Q1 _))) hQ_ge
    have h2 : (Q3 : ℝ) ≤ (dirichletQ k0 L : ℝ) := by exact_mod_cast h1
    dsimp only [Q3] at h2; push_cast at h2
    linarith only [h2, Nat.le_ceil (4096 * (k0 : ℝ) * logW / (3 * D.δ))]
  have hQ4_le : 16 * (s0 : ℝ) * logT / γ ≤ (dirichletQ k0 L : ℝ) := by
    have h1 : Q4 ≤ dirichletQ k0 L :=
      le_trans (le_trans (le_max_left Q4 _)
        (le_trans (le_max_right Q3 _) (le_trans (le_max_right Q2 _) (le_max_right Q1 _)))) hQ_ge
    have h2 : (Q4 : ℝ) ≤ (dirichletQ k0 L : ℝ) := by exact_mod_cast h1
    dsimp only [Q4] at h2; push_cast at h2
    linarith only [h2, Nat.le_ceil (16 * (s0 : ℝ) * logT / γ)]
  have hQ5_le : 32 * C * logT / γ ≤ (dirichletQ k0 L : ℝ) := by
    have h1 : Q5 ≤ dirichletQ k0 L :=
      le_trans (le_trans (le_max_right Q4 _)
        (le_trans (le_max_right Q3 _) (le_trans (le_max_right Q2 _) (le_max_right Q1 _)))) hQ_ge
    have h2 : (Q5 : ℝ) ≤ (dirichletQ k0 L : ℝ) := by exact_mod_cast h1
    dsimp only [Q5] at h2; push_cast at h2
    linarith only [h2, Nat.le_ceil (32 * C * logT / γ)]
  have hr1 : 2 * C / γ ≤ (r : ℝ) + 1 := by
    have h1 : (R_r : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp only [R_r] at h1; push_cast at h1
    linarith only [h1, Nat.le_ceil (2 * C / γ)]
  have hB3_in : 8 * (Real.log 4 + Real.log (B : ℝ) + (s0 : ℝ) * logP) / γ ≤ (L : ℝ) := by
    have h1 : Nat.ceil (8 * (Real.log 4 + Real.log (B : ℝ) + (s0 : ℝ) * logP) / γ) + 1 ≤ L :=
      le_trans (le_max_right _ _) hL_lin
    have h2 : (Nat.ceil (8 * (Real.log 4 + Real.log (B : ℝ) + (s0 : ℝ) * logP) / γ) : ℝ) + 1 ≤ (L : ℝ) := by
      exact_mod_cast h1
    linarith only [h2, Nat.le_ceil (8 * (Real.log 4 + Real.log (B : ℝ) + (s0 : ℝ) * logP) / γ)]
  have hM4_pow : M4 ^ 4 ≤ L := le_trans (Nat.pow_le_pow_left (le_max_left M4 M5) 4) hL_M
  have hM5_pow : M5 ^ 4 ≤ L := le_trans (Nat.pow_le_pow_left (le_max_right M4 M5) 4) hL_M
  refine ⟨hL3, hQ4, hsqrt_h0, hsqrt_δ, fun t ht_lo ht_hi ht16 => ⟨?_, ?_⟩⟩
  · exact sumErrTerm_le_margin hC hL1 ht16 ht_lo ht_hi hQ_pos hS3 hS4 hQ2 hQ3
  · exact unionErr_le_margin hC hL1 ht16 hγ_pos ht_lo ht_hi hQ_pos hr1 hB3_in
      hM4_pow (Nat.le_ceil _) hM5_pow (Nat.le_ceil _) hQ4_le hQ5_le hS5

end FinalAssembly

/-- Bounded-pattern estimate: fixed `ε ∈ (0, 1]` chosen before `(K0, C, I)`. -/
theorem bounded_pattern_wop (D : TwoPartDesign) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < cStar D) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (K0 : ℕ) (C : ℝ) (I : ℕ), 1 ≤ K0 → 1 ≤ C →
        ∃ R : ℕ, ∀ r ≥ R,
          let L := girthScale D r c
          letI := Classical.decPred (fun Φ : ConfigSpace D r =>
            Nonempty (PairedPathSystem (configGraph D r Φ) (Sum.inr (D.xB r)) K0 C I ε L))
          (((GirthConfigs D r L).filter (fun Φ =>
            Nonempty (PairedPathSystem (configGraph D r Φ) (Sum.inr (D.xB r)) K0 C I ε L))).card : ℝ) <
            (1 / 4 : ℝ) * ((GirthConfigs D r L).card : ℝ) := by
  refine ⟨chosenEps D, chosenEps_pos D, chosenEps_le_one D, ?_⟩
  intro K0 C I hK0 hC
  let C_nat : ℕ := Nat.ceil C
  let jMax : ℕ := jMaxConst K0 C_nat
  let γ : ℝ := D.δ / (4 * (jMax : ℝ))
  let η : ℝ := γ / 8
  have hjMax_pos : (0 : ℝ) < (jMax : ℝ) := by exact_mod_cast jMaxConst_pos K0 C_nat hK0
  have hγ_pos : 0 < γ := div_pos D.hδ_pos (by positivity)
  have hη_pos : 0 < η := by positivity
  obtain ⟨L0, R_r, hThresh⟩ := exists_threshold_L0 D K0 I C hK0 hC
  obtain ⟨R_L0, hR_L0⟩ := girthScale_ge_eventually D c hc0 L0
  obtain ⟨R_ne, hR_ne⟩ := M5RandGraph.girth_configs_nonempty D c hc0 hc1
  obtain ⟨R_pr, hR_pr⟩ := M5RandGraph.conditioned_prescriptions D c hc0 hc1 C (by linarith) η hη_pos
  refine ⟨max R_r (max R_L0 (max R_ne R_pr)), fun r hr => ?_⟩
  dsimp only
  have hr_r : R_r ≤ r := le_trans (le_max_left _ _) hr
  have hr_L0 : R_L0 ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr)
  have hr_ne : R_ne ≤ r :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr))
  have hr_pr : R_pr ≤ r :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr))
  set L := girthScale D r c
  have hL_ge : L0 ≤ L := hR_L0 r hr_L0
  obtain ⟨hL3, hQ4, hsqrt_h0, hsqrt_δ, hErr⟩ := hThresh L r hL_ge hr_r
  have hL1 : 1 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hΩ_ne : (GirthConfigs D r L).Nonempty := hR_ne r hr_ne
  have hΩ_pos : (0 : ℝ) < ((GirthConfigs D r L).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hΩ_ne
  have hpresc := hR_pr r hr_pr
  let _ : DecidableEq (ConfigSpace D r) := Classical.decEq _
  let _ : DecidablePred (fun Φ : ConfigSpace D r =>
      Nonempty (PairedPathSystem (configGraph D r Φ) (Sum.inr (D.xB r)) K0 C I (chosenEps D) L)) :=
    Classical.decPred _
  let _ : DecidablePred (fun wp : WeightedPattern D K0 C_nat I L => wp.IsValid C (chosenEps D)) :=
    Classical.decPred _
  let htOf : ∀ wp : WeightedPattern D K0 C_nat I L, 1 ≤ wp.bp.pieceLen :=
    fun wp => by have := (wp.bp.pieceLen_large hK0 hQ4).2.1; linarith
  let _ : ∀ wp : WeightedPattern D K0 C_nat I L,
      DecidablePred (fun Φ : ConfigSpace D r => wp.Realizes D r Φ (htOf wp)) :=
    fun _ => Classical.decPred _
  let Ω := GirthConfigs D r L
  let ValidWPs := Finset.univ.filter (fun wp : WeightedPattern D K0 C_nat I L => wp.IsValid C (chosenEps D))
  -- Union bound over all valid weighted patterns
  have hsub :
      (Ω.filter (fun Φ =>
        Nonempty (PairedPathSystem (configGraph D r Φ) (Sum.inr (D.xB r)) K0 C I (chosenEps D) L))) ⊆
      ValidWPs.biUnion (fun wp => Ω.filter (fun Φ => wp.Realizes D r Φ (htOf wp))) := by
    intro Φ hΦ
    rw [Finset.mem_filter] at hΦ
    rw [Finset.mem_biUnion]
    rcases hΦ.2 with ⟨P⟩
    obtain ⟨wp, hwp_val, hwp_real⟩ :=
      realization_yields_valid_weighted_pattern D r Φ hK0 hC hL3 hQ4 hsqrt_h0 hsqrt_δ hΦ.1 P
    exact ⟨wp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwp_val⟩,
      Finset.mem_filter.mpr ⟨hΦ.1, hwp_real⟩⟩
  have hunion :
      (((Ω.filter (fun Φ =>
        Nonempty (PairedPathSystem (configGraph D r Φ) (Sum.inr (D.xB r)) K0 C I (chosenEps D) L))).card) : ℝ) ≤
      ∑ wp ∈ ValidWPs, ((Ω.filter (fun Φ => wp.Realizes D r Φ (htOf wp))).card : ℝ) := by
    have hnat :
        (Ω.filter (fun Φ =>
          Nonempty (PairedPathSystem (configGraph D r Φ) (Sum.inr (D.xB r)) K0 C I (chosenEps D) L))).card ≤
        ∑ wp ∈ ValidWPs, (Ω.filter (fun Φ => wp.Realizes D r Φ (htOf wp))).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    exact_mod_cast hnat
  -- Per-pattern Markov bound at a minimizing stage `j`
  have hper_wp : ∀ wp ∈ ValidWPs,
      ((Ω.filter (fun Φ => wp.Realizes D r Φ (htOf wp))).card : ℝ) ≤
      (Ω.card : ℝ) * Real.exp (-logCardWP D K0 C_nat I L C - Real.log 4 - (γ / 8) * (L : ℝ)) := by
    intro wp hwp_mem
    have hwp_val : wp.IsValid C (chosenEps D) := (Finset.mem_filter.mp hwp_mem).2
    obtain ⟨ht16, _, _, _, _⟩ := wp.bp.pieceLen_large hK0 hQ4
    have hspec := wp.bp.pieceLen_spec (le_trans (by decide : 1 ≤ 4) hQ4) hL1
    have ht_h0 : (D.h0 : ℝ) + 1 ≤ wp.bp.pieceLen := le_trans hsqrt_h0 hspec.1
    have ht_δ : 2 + 2 / D.δ ≤ wp.bp.pieceLen := le_trans hsqrt_δ hspec.1
    obtain ⟨hsum_err, herr_bd⟩ := hErr wp.bp.pieceLen hspec.1 hspec.2.1 ht16
    obtain ⟨j, _, hj_N⟩ := exists_good_stage (r := r) wp hwp_val hK0 hQ4 hL1 hsum_err
    have hmarkov : ((Ω.filter (fun Φ => wp.Realizes D r Φ (htOf wp))).card : ℝ) ≤
        ∑ Φ ∈ Ω, ((StagePairs D r Φ wp (htOf wp) j).card : ℝ) := by
      have hnat : (Ω.filter (fun Φ => wp.Realizes D r Φ (htOf wp))).card ≤
          ∑ Φ ∈ Ω, (StagePairs D r Φ wp (htOf wp) j).card := by
        calc (Ω.filter (fun Φ => wp.Realizes D r Φ (htOf wp))).card
            = ∑ _Φ ∈ Ω.filter (fun Φ => wp.Realizes D r Φ (htOf wp)), 1 := by simp
          _ ≤ ∑ Φ ∈ Ω.filter (fun Φ => wp.Realizes D r Φ (htOf wp)),
                (StagePairs D r Φ wp (htOf wp) j).card :=
              Finset.sum_le_sum (fun Φ hΦ =>
                realizes_implies_stagePairs_pos D r Φ wp (htOf wp) j (Finset.mem_filter.mp hΦ).2)
          _ ≤ ∑ Φ ∈ Ω, (StagePairs D r Φ wp (htOf wp) j).card :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      exact_mod_cast hnat
    have hexp_bd := stage_expectation_bound wp hwp_val.1 hK0 hQ4 ht_h0 ht_δ j hpresc
    have hkap_eq : wp.bp.pieceKappa =
        1 / (dirichletQ (k0Const K0 C_nat I) L : ℝ) + 2 / wp.bp.pieceLen := rfl
    calc ((Ω.filter (fun Φ => wp.Realizes D r Φ (htOf wp))).card : ℝ)
        ≤ ∑ Φ ∈ Ω, ((StagePairs D r Φ wp (htOf wp) j).card : ℝ) := hmarkov
      _ ≤ (Ω.card : ℝ) *
          Real.exp (stageErrExp D r K0 C_nat L C η wp.bp.pieceLen wp.bp.pieceKappa) *
          stageNPlus D r wp j := hexp_bd
      _ ≤ (Ω.card : ℝ) *
          Real.exp (stageErrExp D r K0 C_nat L C η wp.bp.pieceLen wp.bp.pieceKappa) *
          Real.exp (-γ * (L : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hj_N (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
      _ = (Ω.card : ℝ) *
          Real.exp (stageErrExp D r K0 C_nat L C η wp.bp.pieceLen wp.bp.pieceKappa - γ * (L : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (Ω.card : ℝ) *
          Real.exp (-logCardWP D K0 C_nat I L C - Real.log 4 - (γ / 8) * (L : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          apply Real.exp_le_exp.mpr
          rw [hkap_eq]
          linarith
  -- Combine union bound with `card_valid_weighted_patterns_le`
  have hcard_wp : (ValidWPs.card : ℝ) ≤ Real.exp (logCardWP D K0 C_nat I L C) :=
    card_valid_weighted_patterns_le D hK0 hQ4
  have hstrict : Real.exp (-Real.log 4 - (γ / 8) * (L : ℝ)) < (1 / 4 : ℝ) := by
    have hlt : -Real.log 4 - (γ / 8) * (L : ℝ) < -Real.log 4 := by
      have : 0 < (γ / 8) * (L : ℝ) := by positivity
      linarith
    calc Real.exp (-Real.log 4 - (γ / 8) * (L : ℝ))
        < Real.exp (-Real.log 4) := Real.exp_lt_exp.mpr hlt
      _ = (Real.exp (Real.log 4))⁻¹ := Real.exp_neg _
      _ = (1 / 4 : ℝ) := by rw [Real.exp_log (by norm_num), one_div]
  calc (((Ω.filter (fun Φ =>
          Nonempty (PairedPathSystem (configGraph D r Φ) (Sum.inr (D.xB r)) K0 C I (chosenEps D) L))).card) : ℝ)
      ≤ ∑ wp ∈ ValidWPs, ((Ω.filter (fun Φ => wp.Realizes D r Φ (htOf wp))).card : ℝ) := hunion
    _ ≤ ∑ _wp ∈ ValidWPs,
          ((Ω.card : ℝ) * Real.exp (-logCardWP D K0 C_nat I L C - Real.log 4 - (γ / 8) * (L : ℝ))) :=
        Finset.sum_le_sum hper_wp
    _ = (ValidWPs.card : ℝ) *
          ((Ω.card : ℝ) * Real.exp (-logCardWP D K0 C_nat I L C - Real.log 4 - (γ / 8) * (L : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (logCardWP D K0 C_nat I L C) *
          ((Ω.card : ℝ) * Real.exp (-logCardWP D K0 C_nat I L C - Real.log 4 - (γ / 8) * (L : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_wp (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
    _ = (Ω.card : ℝ) * Real.exp (-Real.log 4 - (γ / 8) * (L : ℝ)) := by
        have : Real.exp (logCardWP D K0 C_nat I L C) *
            Real.exp (-logCardWP D K0 C_nat I L C - Real.log 4 - (γ / 8) * (L : ℝ)) =
            Real.exp (-Real.log 4 - (γ / 8) * (L : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination (Ω.card : ℝ) * this
    _ < (Ω.card : ℝ) * (1 / 4 : ℝ) := mul_lt_mul_of_pos_left hstrict hΩ_pos
    _ = (1 / 4 : ℝ) * (Ω.card : ℝ) := mul_comm _ _

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound
