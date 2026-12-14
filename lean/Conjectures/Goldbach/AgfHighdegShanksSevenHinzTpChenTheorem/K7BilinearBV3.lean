import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7BilinearBV2

/-!
# Bilinear Bombieri-Vinogradov on `𝓞 K7` - Part 3

Bounds on the separated 3D logarithmic box sums:
1. Large conductors (`L₀ < CMGold.nrm c ≤ Q / CMGold.nrm (kPrimaryLcm g h)`) via dyadic
   blocking and `dyadic_bilinear_large_sieve_box`.
2. Small conductors (`1 < CMGold.nrm c ≤ L₀`) via the 3D box Siegel-Walfisz hypothesis
   for `h = 1` and prime-support unit injectivity (`spanI_injOn_embBox`) for `h ≠ 1`.
-/

namespace Shanks7

open NumberField Finset Complex Real
open scoped BigOperators Classical

noncomputable section

/-! ### Section 1: Dyadic conductor blocking -/

lemma sum_over_dyadic_blocks {Q L_lo : ℕ} (hlo : 1 ≤ L_lo) (f : 𝓞 K7 → ℝ)
    (hf : ∀ c, 0 ≤ f c) :
    ∑ c ∈ (kPrimaryBall Q).filter (fun c => L_lo < CMGold.nrm c), f c ≤
      ∑ k ∈ (Finset.range (Nat.log 2 Q + 1)).filter (fun k => L_lo * 2 ^ k ≤ Q),
        ∑ c ∈ (kPrimaryBall (2 * (L_lo * 2 ^ k))).filter
            (fun c => L_lo * 2 ^ k ≤ CMGold.nrm c), f c := by
  let K_idx := (Finset.range (Nat.log 2 Q + 1)).filter (fun k => L_lo * 2 ^ k ≤ Q)
  let block (k : ℕ) : Finset (𝓞 K7) :=
    (kPrimaryBall (2 * (L_lo * 2 ^ k))).filter (fun c => L_lo * 2 ^ k ≤ CMGold.nrm c)
  have hsub : (kPrimaryBall Q).filter (fun c => L_lo < CMGold.nrm c) ⊆ K_idx.biUnion block := by
    intro c hc
    rcases Finset.mem_filter.1 hc with ⟨hcB, hgt⟩
    rcases mem_kPrimaryBall.1 hcB with ⟨hcp, hcQ⟩
    let q := CMGold.nrm c / L_lo
    have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hlo).2 (by omega)
    have hq_ne : q ≠ 0 := by omega
    have hqQ : q ≤ Q := (Nat.div_le_self _ _).trans hcQ
    let k := Nat.log 2 q
    have hk_le_q : 2 ^ k ≤ q := Nat.pow_log_le_self 2 hq_ne
    have hq_lt : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have hk_range : k < Nat.log 2 Q + 1 :=
      Nat.lt_succ_of_le (Nat.log_mono_right hqQ)
    have hLk_le_c : L_lo * 2 ^ k ≤ CMGold.nrm c :=
      (Nat.mul_le_mul_left L_lo hk_le_q).trans (Nat.mul_div_le (CMGold.nrm c) L_lo)
    have hc_le_2Lk : CMGold.nrm c ≤ 2 * (L_lo * 2 ^ k) := by
      have h1 : CMGold.nrm c < L_lo * (q + 1) := by
        have hrem : CMGold.nrm c = L_lo * q + CMGold.nrm c % L_lo := (Nat.div_add_mod _ _).symm
        have hmod : CMGold.nrm c % L_lo < L_lo := Nat.mod_lt _ hlo
        rw [mul_add, mul_one]; omega
      have h2 : L_lo * (q + 1) ≤ L_lo * 2 ^ (k + 1) := Nat.mul_le_mul_left L_lo hq_lt
      have h3 : L_lo * 2 ^ (k + 1) = 2 * (L_lo * 2 ^ k) := by rw [pow_succ]; ring
      omega
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk_range,
      hLk_le_c.trans hcQ⟩, Finset.mem_filter.2 ⟨mem_kPrimaryBall.2 ⟨hcp, hc_le_2Lk⟩, hLk_le_c⟩⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => hf c).trans
    (sum_biUnion_le_sum fun _ _ c _ => hf c)

lemma nat_log2_add_one_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (Q : ℝ) + 1) := by
  have hQ0 : Q ≠ 0 := by omega
  have hpow : (2 : ℝ) ^ (Nat.log 2 Q) ≤ (Q : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hQ0
  have hlog : (Nat.log 2 Q : ℝ) * Real.log 2 ≤ Real.log (Q : ℝ) := by
    have := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
    rwa [Real.log_pow] at this
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_two_gt_d9
    linarith
  have hnat : (Nat.log 2 Q : ℝ) ≤ 2 * Real.log (Q : ℝ) := by
    have hnn : (0 : ℝ) ≤ (Nat.log 2 Q : ℝ) := Nat.cast_nonneg _
    nlinarith
  push_cast
  linarith

/-! ### Section 2: Large-conductor bound on separated 3D boxes -/

/-- Piece 2: Large-conductor bound (`L₀ < nrm c ≤ Q / nrm (kPrimaryLcm g h)`) on the separated
3D logarithmic boxes, summed over all `g, h ∈ kPrimaryBall Q` and `j ∈ gridIdx J`. -/
private lemma separated_large_cond_per_kj {L U : InfinitePlace K7 → ℝ}
    {S δ c_lo c_hi C_α C_β Δ : ℝ}
    (hS : 2 ≤ S) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi) (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hLU : ∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ (3 / 2 : ℝ) * L v ∧ U v ≤ c_hi * S)
    {Q L₀ L_k : ℕ} (hQ : 1 ≤ Q) (hL₀ : 1 ≤ L₀)
    {α β : 𝓞 K7 → ℂ}
    (hα : ∀ m, ‖α m‖ ≤ C_α * (kTau m : ℝ))
    (hβ : ∀ k, ‖β k‖ ≤ C_β * (Real.log S + 1))
    {g h : 𝓞 K7} (hgB : g ∈ kPrimaryBall Q) (hhB : h ∈ kPrimaryBall Q)
    (hLk_ge_L0 : L₀ ≤ L_k) (hLk_le_Qgh : L_k ≤ Q / CMGold.nrm (kPrimaryLcm g h))
    (j : InfinitePlace K7 → ℕ) :
    let R := 1 + Δ
    let K_M := max (cmax7 / cmin7) (c_hi / cmin7 ^ 2)
    (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
      ∑ c ∈ (kPrimaryBall (2 * L_k)).filter (fun c => L_k ≤ CMGold.nrm c),
        (1 / (kPhi c : ℝ)) *
          (if hc : c = 0 then 0 else
            letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
            ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
              ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
              ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖) ≤
    (10 ^ 4 * kLSBoxC * K_M ^ 5 * (12 * kBallConst) ^ 2 *
      C_α * C_β * (Real.log S + 1) ^ 3) *
    (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
    ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ)) := by
  intro R K_M
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hSpos : 0 < S := by linarith
  have hR1 : (1 : ℝ) ≤ R := by dsimp only [R]; linarith
  have hR2 : R ≤ 2 := by dsimp only [R]; linarith
  have hL1 : (1 : ℝ) ≤ Real.log S + 1 := by linarith [Real.log_nonneg hS1]
  have hL0pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL₀
  have hKM1 : (1 : ℝ) ≤ K_M := le_trans cmin7_le_cmax7_div (le_max_left _ _)
  have hKM_pos : 0 < K_M := zero_lt_one.trans_le hKM1
  have hKM_ratio : cmax7 / cmin7 ≤ K_M := le_max_left _ _
  have hKM_hi : c_hi / cmin7 ^ 2 ≤ K_M := le_max_right _ _
  have hgp : IsPrimary g := (mem_kPrimaryBall.1 hgB).1
  have hhp : IsPrimary h := (mem_kPrimaryBall.1 hhB).1
  have hg0 : g ≠ 0 := isPrimary_ne_zero hgp
  have hh0 : h ≠ 0 := isPrimary_ne_zero hhp
  have hl0 : kPrimaryLcm g h ≠ 0 := kPrimaryLcm_ne_zero hg0 hh0
  have hGpos : (0 : ℝ) < (CMGold.nrm g : ℝ) := by exact_mod_cast (nrm_pos_iff g).2 hg0
  have hHpos : (0 : ℝ) < (CMGold.nrm h : ℝ) := by exact_mod_cast (nrm_pos_iff h).2 hh0
  have htaug1 : (1 : ℝ) ≤ (kTau g : ℝ) := by
    have : 1 ∈ kDivisors g := mem_kDivisors.2 ⟨hg0, isPrimary_one, one_dvd g⟩
    exact_mod_cast Finset.card_pos.2 ⟨1, this⟩
  have htauh1 : (1 : ℝ) ≤ (kTau h : ℝ) := by
    have : 1 ∈ kDivisors h := mem_kDivisors.2 ⟨hh0, isPrimary_one, one_dvd h⟩
    exact_mod_cast Finset.card_pos.2 ⟨1, this⟩
  set Qgh := Q / CMGold.nrm (kPrimaryLcm g h)
  have hLk1 : 1 ≤ L_k := hL₀.trans hLk_ge_L0
  have hLk_pos : (0 : ℝ) < (L_k : ℝ) := by exact_mod_cast hLk1
  by_cases hMemp : kBoxM S δ g R j = ∅
  · have h0 : ∑ c ∈ (kPrimaryBall (2 * L_k)).filter (fun c => L_k ≤ CMGold.nrm c),
        (1 / (kPhi c : ℝ)) * (if hc : c = 0 then 0 else
          letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
          ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
            ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
            ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      split_ifs <;> simp [hMemp]
    rw [h0, mul_zero]
    have := kLSBoxC_pos; have := kBallConst_pos; positivity
  by_cases hKemp : kBoxK L U S δ g h R j = ∅
  · have h0 : ∑ c ∈ (kPrimaryBall (2 * L_k)).filter (fun c => L_k ≤ CMGold.nrm c),
        (1 / (kPhi c : ℝ)) * (if hc : c = 0 then 0 else
          letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
          ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
            ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
            ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      split_ifs <;> simp [hKemp]
    rw [h0, mul_zero]
    have := kLSBoxC_pos; have := kBallConst_pos; positivity
  obtain ⟨m0', hm0'⟩ := Finset.nonempty_iff_ne_empty.2 hMemp
  obtain ⟨k0', hk0'⟩ := Finset.nonempty_iff_ne_empty.2 hKemp
  have hm0'S : m0' ∈ kShiftedBoxM S δ g := (Finset.mem_filter.1 hm0').1
  have hm0'_box := (Finset.mem_filter.1 hm0').2
  have hm0'_ne : m0' ≠ 0 := kShiftedBoxM_ne_zero hS1 hδ2 hg0 hm0'S
  have hm0_spec := (mem_kShiftedBoxM hS1 hδ2 hg0).1 hm0'S
  set m0 := g * m0'
  set M_j := CMGold.nrm m0'
  have hMj1 : 1 ≤ M_j := (nrm_pos_iff m0').2 hm0'_ne
  have hMj_pos : (0 : ℝ) < (M_j : ℝ) := by exact_mod_cast hMj1
  have hm0_nrm : (CMGold.nrm m0 : ℝ) = (CMGold.nrm g : ℝ) * (M_j : ℝ) := by
    dsimp only [m0, M_j]; rw [CMGold.nrm_mul]; push_cast; ring
  -- Bound `kBoxM` embeddings by `R_M`
  let R_M : ℝ := R * K_M * (M_j : ℝ) ^ (1 / (3 : ℝ))
  have hRM1 : 1 ≤ R_M := by
    dsimp only [R_M]
    have hMjr : (1 : ℝ) ≤ (M_j : ℝ) ^ (1 / (3 : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hMj1) (by norm_num)
    have h1 := mul_le_mul hR1 hKM1 zero_le_one (by linarith only [hR1])
    have h2 : (1 : ℝ) ≤ (M_j : ℝ) ^ (1 / (3 : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hMj1) (by norm_num)
    nlinarith only [h1, h2]
  have hsM : ∀ m' ∈ kBoxM S δ g R j, ∀ v, |realVal m' v| ≤ R_M := by
    intro m' hm' v
    have hm'S : m' ∈ kShiftedBoxM S δ g := (Finset.mem_filter.1 hm').1
    have hm'b := (Finset.mem_filter.1 hm').2 v
    have hpos := kShiftedBoxM_realVal_pos hS1 hδ2 hgp hm'S v
    rw [abs_of_pos hpos]
    have hm0'_le : realVal m0' v ≤ (cmax7 / cmin7) * (M_j : ℝ) ^ (1 / (3 : ℝ)) := by
      have hgb := (realVal_bounds_of_isPrimary hgp v).1
      have hmb := (realVal_bounds_of_isPrimary hm0_spec.1 v).2
      have hmul : realVal m0 v = realVal g v * realVal m0' v := realVal_mul g m0' v
      have h1 : (cmin7 * (CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ))) * realVal m0' v ≤
          cmax7 * ((CMGold.nrm g : ℝ) * (M_j : ℝ)) ^ (1 / (3 : ℝ)) := by
        rw [← hm0_nrm]
        calc (cmin7 * (CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ))) * realVal m0' v
            ≤ realVal g v * realVal m0' v :=
              mul_le_mul_of_nonneg_right hgb (kShiftedBoxM_realVal_pos hS1 hδ2 hgp hm0'S v).le
          _ = realVal m0 v := hmul.symm
          _ ≤ cmax7 * (CMGold.nrm m0 : ℝ) ^ (1 / (3 : ℝ)) := hmb
      rw [Real.mul_rpow hGpos.le hMj_pos.le] at h1
      have hdenom_pos : 0 < cmin7 * (CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ)) := by
        have := cmin7_pos; positivity
      rw [← le_div_iff₀' hdenom_pos] at h1
      refine h1.trans_eq ?_
      have hg13 : (CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ)) ≠ 0 := (by positivity : (0 : ℝ) < _).ne'
      field_simp [cmin7_pos.ne', hg13]
    calc realVal m' v ≤ mLo S δ g * R ^ (j v + 1) := hm'b.2.le
      _ = R * (mLo S δ g * R ^ (j v)) := by rw [pow_succ]; ring
      _ ≤ R * realVal m0' v := mul_le_mul_of_nonneg_left (hm0'_box v).1 (by linarith)
      _ ≤ R * ((cmax7 / cmin7) * (M_j : ℝ) ^ (1 / (3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hm0'_le (by linarith)
      _ ≤ R * (K_M * (M_j : ℝ) ^ (1 / (3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKM_ratio (by positivity))
            (by linarith)
      _ = R_M := by ring
  -- Bound `kBoxK` embeddings by `R_K`
  let Y : ℝ := S ^ 3 / ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ))
  have hYpos : 0 < Y := div_pos (by positivity) (mul_pos hGpos hHpos)
  let R_K : ℝ := K_M * (Y / (M_j : ℝ)) ^ (1 / (3 : ℝ))
  have hKLo_pos : ∀ v, 0 < kBoxKLo L S δ g h R j v := fun v => by
    unfold kBoxKLo
    have hLv : 0 < L v := lt_of_lt_of_le (mul_pos hlo hSpos) (hLU v).1
    have hgv := realVal_pos_of_isPrimary hgp v
    have hhv := realVal_pos_of_isPrimary hhp v
    have hmLo := mLo_pos (δ := δ) hSpos hg0
    positivity
  have hKHi_le : ∀ v, kBoxKHi U S δ g h R j v ≤ R_K := fun v => by
    unfold kBoxKHi
    have hgv := realVal_pos_of_isPrimary hgp v
    have hhv := realVal_pos_of_isPrimary hhp v
    have hm0'v := kShiftedBoxM_realVal_pos hS1 hδ2 hgp hm0'S v
    have h1 : U v / (realVal g v * (mLo S δ g * R ^ (j v + 1)) * realVal h v) ≤
        U v / (realVal m0 v * realVal h v) := by
      have hUv : 0 < U v := (lt_of_lt_of_le (mul_pos hlo hSpos) (hLU v).1).trans_le (hLU v).2.1
      refine div_le_div_of_nonneg_left hUv.le (mul_pos (realVal_pos_of_isPrimary hm0_spec.1 v) hhv) ?_
      dsimp only [m0]; rw [realVal_mul]
      have hle := (hm0'_box v).2.le
      have hgh := mul_pos hgv hhv
      nlinarith only [hle, hgh]
    have h2 : cmin7 ^ 2 * ((CMGold.nrm m0 : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ)) ≤
        realVal m0 v * realVal h v := by
      rw [Real.mul_rpow (by rw [hm0_nrm]; positivity) hHpos.le]
      have hcmin := cmin7_pos
      calc cmin7 ^ 2 * ((CMGold.nrm m0 : ℝ) ^ (1 / (3 : ℝ)) * (CMGold.nrm h : ℝ) ^ (1 / (3 : ℝ)))
          = (cmin7 * (CMGold.nrm m0 : ℝ) ^ (1 / (3 : ℝ))) *
            (cmin7 * (CMGold.nrm h : ℝ) ^ (1 / (3 : ℝ))) := by ring
        _ ≤ realVal m0 v * realVal h v :=
            mul_le_mul (realVal_bounds_of_isPrimary hm0_spec.1 v).1
              (realVal_bounds_of_isPrimary hhp v).1 (by positivity)
              (realVal_pos_of_isPrimary hm0_spec.1 v).le
    have h3 : U v / (realVal m0 v * realVal h v) ≤
        (c_hi / cmin7 ^ 2) * (S / ((CMGold.nrm m0 : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ))) := by
      have hcmin := cmin7_pos
      calc U v / (realVal m0 v * realVal h v)
          ≤ (c_hi * S) / (cmin7 ^ 2 * ((CMGold.nrm m0 : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ))) :=
            div_le_div₀ (by positivity) (hLU v).2.2.2 (by rw [hm0_nrm]; positivity) h2
        _ = (c_hi / cmin7 ^ 2) * (S / ((CMGold.nrm m0 : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ))) := by
            ring
    have hS_eq : S / ((CMGold.nrm m0 : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ)) =
        (Y / (M_j : ℝ)) ^ (1 / (3 : ℝ)) := by
      dsimp only [Y]
      rw [hm0_nrm, div_div, Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast S 3, ← Real.rpow_mul hSpos.le]
      norm_num
      congr 2; ring
    rw [hS_eq] at h3
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right hKM_hi (by positivity)))
  have hRK1 : 1 ≤ R_K := by
    have hk0'_ne : k0' ≠ 0 := embBox_ne_zero hKLo_pos hk0'
    have hn1 : (1 : ℝ) ≤ (CMGold.nrm k0' : ℝ) := by exact_mod_cast (nrm_pos_iff k0').2 hk0'_ne
    have hnb := (embBox_nrm_bounds hKLo_pos hk0').2
    have hprod : ∏ v : InfinitePlace K7, kBoxKHi U S δ g h R j v ≤ R_K ^ 3 := by
      rw [← prod_const_infinitePlace]
      exact Finset.prod_le_prod₀ (fun v _ =>
        (hKLo_pos v).le.trans (((mem_embBox.1 hk0') v).1.trans ((mem_embBox.1 hk0') v).2))
        (fun v _ => hKHi_le v)
    have h3 : (1 : ℝ) ^ 3 ≤ R_K ^ 3 := by
      have h1 := hn1.trans (hnb.trans hprod)
      linarith only [h1]
    by_contra hlt
    push Not at hlt
    have hRK_nn : 0 ≤ R_K := by dsimp only [R_K]; positivity
    have hlt3 : R_K ^ 3 < 1 := by nlinarith only [hlt, hRK_nn, sq_nonneg R_K]
    linarith only [h3, hlt3]
  have hsK : ∀ k' ∈ kBoxK L U S δ g h R j, ∀ v, |realVal k' v| ≤ R_K := by
    intro k' hk' v
    have hbv := (mem_embBox.1 hk') v
    rw [abs_of_pos ((hKLo_pos v).trans_le hbv.1)]
    exact hbv.2.trans (hKHi_le v)
  -- Apply `dyadic_bilinear_large_sieve_box`
  have hls := dyadic_bilinear_large_sieve_box L_k hLk1 R_M R_K hRM1 hRK1
    (kBoxM S δ g R j) (kBoxK L U S δ g h R j) hsM hsK (fun m' => α (g * m')) (fun k' => β (h * k'))
  -- Bound L2 norms on `kBoxM` and `kBoxK`
  have hL2_M : ∑ m' ∈ kBoxM S δ g R j, ‖α (g * m')‖ ^ 2 ≤
      (C_α * (kTau g : ℝ)) ^ 2 * (8 * (M_j : ℝ)) *
        (12 * kBallConst * (Real.log S + 1)) ^ 4 := by
    have h1 : ∑ m' ∈ kBoxM S δ g R j, ‖α (g * m')‖ ^ 2 ≤
        (C_α * (kTau g : ℝ)) ^ 2 * ∑ m' ∈ kBoxM S δ g R j, (kTau (primary m') : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m' hm' => ?_
      have hm'_ne : m' ≠ 0 := kShiftedBoxM_ne_zero hS1 hδ2 hg0 (Finset.mem_filter.1 hm').1
      have htm : (kTau (g * m') : ℝ) ≤ (kTau g : ℝ) * (kTau (primary m') : ℝ) := by
        rw [kTau_primary]; exact_mod_cast kTau_mul_le hg0 hm'_ne
      calc ‖α (g * m')‖ ^ 2 ≤ (C_α * (kTau (g * m') : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hα _) 2
        _ ≤ (C_α * ((kTau g : ℝ) * (kTau (primary m') : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left htm (by linarith)) 2
        _ = (C_α * (kTau g : ℝ)) ^ 2 * (kTau (primary m') : ℝ) ^ 2 := by ring
    refine h1.trans ?_
    have hmaps : ∀ m' ∈ kBoxM S δ g R j, primary m' ∈ kPrimaryBall (8 * M_j) := by
      intro m' hm'
      have hm'S := (Finset.mem_filter.1 hm').1
      have hm'_ne : m' ≠ 0 := kShiftedBoxM_ne_zero hS1 hδ2 hg0 hm'S
      refine mem_kPrimaryBall.2 ⟨isPrimary_primary hm'_ne, ?_⟩
      rw [nrm_primary]
      have hnrm_r : (CMGold.nrm m' : ℝ) ≤ (8 * M_j : ℕ) := by
        rw [← prod_realVal_of_pos (kShiftedBoxM_realVal_pos hS1 hδ2 hgp hm'S)]
        have hprod : ∏ v : InfinitePlace K7, realVal m' v ≤
            ∏ v : InfinitePlace K7, (2 * realVal m0' v) := by
          refine Finset.prod_le_prod₀
            (fun v _ => (kShiftedBoxM_realVal_pos hS1 hδ2 hgp hm'S v).le) (fun v _ => ?_)
          have hb := (Finset.mem_filter.1 hm').2 v
          calc realVal m' v ≤ mLo S δ g * R ^ (j v + 1) := hb.2.le
            _ = R * (mLo S δ g * R ^ (j v)) := by rw [pow_succ]; ring
            _ ≤ 2 * realVal m0' v :=
                mul_le_mul hR2 (hm0'_box v).1 (by have := mLo_pos (δ := δ) hSpos hg0; positivity) (by norm_num)
        rw [Finset.prod_mul_distrib, prod_const_infinitePlace,
          prod_realVal_of_pos (kShiftedBoxM_realVal_pos hS1 hδ2 hgp hm0'S)] at hprod
        push_cast; linarith
      exact_mod_cast hnrm_r
    have hinj : ∀ m1 ∈ kBoxM S δ g R j, ∀ m2 ∈ kBoxM S δ g R j,
        primary m1 = primary m2 → m1 = m2 := fun m1 hm1 m2 hm2 heq =>
      primary_injOn_kShiftedBoxM hS1 hδ2 hg0
        (Finset.mem_filter.1 hm1).1 (Finset.mem_filter.1 hm2).1 heq
    have hsum_le := sum_le_sum_of_injOn_nonneg primary hmaps hinj
      (fun _ _ => by positivity) (f := fun z => (kTau z : ℝ) ^ 2)
    have hmom := sum_kTau_pow_le 2 (show 1 ≤ 8 * M_j by omega)
    have h8Mj_le : ((8 * M_j : ℕ) : ℝ) ≤ S ^ 6 := by
      have h1 : (M_j : ℝ) ≤ S ^ 3 := by
        have hle := hm0_spec.2.2
        have hG1 : (1 : ℝ) ≤ (CMGold.nrm g : ℝ) := by exact_mod_cast (nrm_pos_iff g).2 hg0
        have hMj_le_m0 : (M_j : ℝ) ≤ (CMGold.nrm m0 : ℝ) := by
          rw [hm0_nrm]; nlinarith only [hG1, hMj_pos]
        have hS3 : S ^ (3 * (1 - δ)) ≤ S ^ 3 := by
          rw [← Real.rpow_natCast S 3]
          exact Real.rpow_le_rpow_of_exponent_le hS1 (by push_cast; linarith)
        exact hMj_le_m0.trans (hle.trans hS3)
      have h8S3 : (8 : ℝ) ≤ S ^ 3 := by nlinarith only [hS, sq_nonneg S]
      push_cast
      calc 8 * (M_j : ℝ) ≤ S ^ 3 * S ^ 3 := mul_le_mul h8S3 h1 hMj_pos.le (by positivity)
        _ = S ^ 6 := by ring
    have hlog8 : Real.log ((8 * M_j : ℕ) : ℝ) + 1 ≤ 6 * (Real.log S + 1) := by
      have hpos : (0 : ℝ) < ((8 * M_j : ℕ) : ℝ) := by exact_mod_cast (show 0 < 8 * M_j by omega)
      have hlg := Real.log_le_log hpos h8Mj_le
      rw [Real.log_pow, show ((6 : ℕ) : ℝ) = 6 by norm_num] at hlg
      linarith only [hlg]
    have hbase_nn : 0 ≤ 2 * kBallConst * (Real.log ((8 * M_j : ℕ) : ℝ) + 1) := by
      have := kBallConst_pos
      have hge1 : (1 : ℝ) ≤ ((8 * M_j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 8 * M_j by omega)
      have := Real.log_nonneg hge1
      positivity
    have hbase_le : 2 * kBallConst * (Real.log ((8 * M_j : ℕ) : ℝ) + 1) ≤
        12 * kBallConst * (Real.log S + 1) := by
      have hkb := kBallConst_pos; nlinarith only [hlog8, hkb]
    have h22 : (2 ^ 2 : ℕ) = 4 := by norm_num
    have htau2_le : ∑ m' ∈ kBoxM S δ g R j, (kTau (primary m') : ℝ) ^ 2 ≤
        (8 * (M_j : ℝ)) * (12 * kBallConst * (Real.log S + 1)) ^ 4 := by
      refine hsum_le.trans (hmom.trans ?_)
      rw [h22]
      have hcast : ((8 * M_j : ℕ) : ℝ) = 8 * (M_j : ℝ) := by push_cast; rfl
      rw [← hcast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nn hbase_le 4) (Nat.cast_nonneg _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left htau2_le (sq_nonneg _)
  have hL2_K : ∑ k' ∈ kBoxK L U S δ g h R j, ‖β (h * k')‖ ^ 2 ≤
      (C_β * (Real.log S + 1)) ^ 2 * (1024 * K_M ^ 3 * (Y / (M_j : ℝ))) := by
    have hcard : ((kBoxK L U S δ g h R j).card : ℝ) ≤ 1024 * K_M ^ 3 * (Y / (M_j : ℝ)) := by
      have hLUk : ∀ v, kBoxKLo L S δ g h R j v ≤ kBoxKHi U S δ g h R j v ∧
          kBoxKHi U S δ g h R j v - kBoxKLo L S δ g h R j v ≤ R_K := fun v =>
        ⟨((mem_embBox.1 hk0') v).1.trans ((mem_embBox.1 hk0') v).2,
          by linarith [hKHi_le v, hKLo_pos v]⟩
      have happ := (abs_le.1 (card_embBox_approx (zero_le_one.trans hRK1) hLUk)).2
      have hvol : ∏ v : InfinitePlace K7, (kBoxKHi U S δ g h R j v - kBoxKLo L S δ g h R j v) ≤
          R_K ^ 3 := by
        rw [← prod_const_infinitePlace]
        exact Finset.prod_le_prod₀ (fun v _ => sub_nonneg.2 (hLUk v).1) (fun v _ => (hLUk v).2)
      have hRK3 : R_K ^ 3 = K_M ^ 3 * (Y / (M_j : ℝ)) := by
        dsimp only [R_K]
        rw [mul_pow, ← Real.rpow_natCast ((Y / (M_j : ℝ)) ^ (1 / (3 : ℝ))) 3,
          ← Real.rpow_mul (by positivity)]
        norm_num
      have h12 : 1 + R_K ^ 2 ≤ 2 * R_K ^ 3 := by nlinarith only [hRK1, sq_nonneg R_K]
      have hRK3_nn : 0 ≤ R_K ^ 3 := by positivity
      have hcard_RK : ((kBoxK L U S δ g h R j).card : ℝ) ≤ 1024 * R_K ^ 3 := by
        change ((embBox (kBoxKLo L S δ g h R j) (kBoxKHi U S δ g h R j)).card : ℝ) ≤ 1024 * R_K ^ 3
        have hdiv : (∏ v : InfinitePlace K7, (kBoxKHi U S δ g h R j v - kBoxKLo L S δ g h R j v)) / 7 ≤ R_K ^ 3 :=
          (div_le_div_of_nonneg_right hvol (by norm_num)).trans (div_le_self hRK3_nn (by norm_num : (1 : ℝ) ≤ 7))
        linarith only [happ, h12, hdiv, hRK3_nn]
      rw [hRK3, ← mul_assoc] at hcard_RK
      exact hcard_RK
    calc ∑ k' ∈ kBoxK L U S δ g h R j, ‖β (h * k')‖ ^ 2
        ≤ ∑ _k' ∈ kBoxK L U S δ g h R j, (C_β * (Real.log S + 1)) ^ 2 :=
          Finset.sum_le_sum fun k' _ => pow_le_pow_left₀ (norm_nonneg _) (hβ _) 2
      _ = ((kBoxK L U S δ g h R j).card : ℝ) * (C_β * (Real.log S + 1)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1024 * K_M ^ 3 * (Y / (M_j : ℝ))) * (C_β * (Real.log S + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = (C_β * (Real.log S + 1)) ^ 2 * (1024 * K_M ^ 3 * (Y / (M_j : ℝ))) := by ring
  -- Bound the two square roots from `dyadic_bilinear_large_sieve_box`
  have hRM3 : R_M ^ 3 ≤ 8 * K_M ^ 3 * (M_j : ℝ) := by
    dsimp only [R_M]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((M_j : ℝ) ^ (1 / (3 : ℝ))) 3,
      ← Real.rpow_mul hMj_pos.le]
    norm_num
    have hR3 : R ^ 3 ≤ 8 := by nlinarith only [hR1, hR2, sq_nonneg R]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR3 (by positivity)) hMj_pos.le
  have hRK3 : R_K ^ 3 = K_M ^ 3 * (Y / (M_j : ℝ)) := by
    dsimp only [R_K]
    rw [mul_pow, ← Real.rpow_natCast ((Y / (M_j : ℝ)) ^ (1 / (3 : ℝ))) 3,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hsq_M : Real.sqrt (((2 * L_k : ℝ) ^ 2 + R_M ^ 3) * ∑ m' ∈ kBoxM S δ g R j, ‖α (g * m')‖ ^ 2) ≤
      (12 * K_M ^ (3 / (2 : ℝ)) * C_α * (kTau g : ℝ) * (12 * kBallConst * (Real.log S + 1)) ^ 2) *
      (((L_k : ℝ) + Real.sqrt (M_j : ℝ)) * Real.sqrt (M_j : ℝ)) := by
    have h1 : Real.sqrt ((2 * L_k : ℝ) ^ 2 + R_M ^ 3) ≤
        4 * K_M ^ (3 / (2 : ℝ)) * ((L_k : ℝ) + Real.sqrt (M_j : ℝ)) := by
      have ha := sqrt_add_le_add_sqrt (sq_nonneg (2 * L_k : ℝ)) (pow_nonneg (zero_le_one.trans hRM1) 3)
      rw [Real.sqrt_sq (by positivity)] at ha
      have hb : Real.sqrt (R_M ^ 3) ≤ 4 * K_M ^ (3 / (2 : ℝ)) * Real.sqrt (M_j : ℝ) := by
        calc Real.sqrt (R_M ^ 3) ≤ Real.sqrt (8 * K_M ^ 3 * (M_j : ℝ)) := Real.sqrt_le_sqrt hRM3
          _ = Real.sqrt 8 * Real.sqrt (K_M ^ 3) * Real.sqrt (M_j : ℝ) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
          _ ≤ 4 * K_M ^ (3 / (2 : ℝ)) * Real.sqrt (M_j : ℝ) := by
              have h8 : Real.sqrt 8 ≤ 4 := by
                calc Real.sqrt 8 ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
                  _ = 4 := Real.sqrt_sq (by norm_num)
              have hK32 : Real.sqrt (K_M ^ 3) = K_M ^ (3 / (2 : ℝ)) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hKM_pos.le]; norm_num
              rw [hK32]; gcongr
      have hK32_ge1 : (1 : ℝ) ≤ K_M ^ (3 / (2 : ℝ)) := Real.one_le_rpow hKM1 (by norm_num)
      nlinarith only [ha, hb, hLk_pos, hK32_ge1]
    have h2 : Real.sqrt (∑ m' ∈ kBoxM S δ g R j, ‖α (g * m')‖ ^ 2) ≤
        3 * C_α * (kTau g : ℝ) * (12 * kBallConst * (Real.log S + 1)) ^ 2 * Real.sqrt (M_j : ℝ) := by
      refine (Real.sqrt_le_sqrt hL2_M).trans ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
      have h4_eq : (12 * kBallConst * (Real.log S + 1)) ^ 4 =
          ((12 * kBallConst * (Real.log S + 1)) ^ 2) ^ 2 := by ring
      have := kBallConst_pos
      rw [h4_eq, Real.sqrt_sq (by positivity)]
      have h8 : Real.sqrt 8 ≤ 3 := by
        calc Real.sqrt 8 ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 3 := Real.sqrt_sq (by norm_num)
      have hnn : 0 ≤ C_α * (kTau g : ℝ) * Real.sqrt (M_j : ℝ) *
          (12 * kBallConst * (Real.log S + 1)) ^ 2 := by
        have := kBallConst_pos; positivity
      calc C_α * (kTau g : ℝ) * (Real.sqrt 8 * Real.sqrt (M_j : ℝ)) *
            (12 * kBallConst * (Real.log S + 1)) ^ 2
          = Real.sqrt 8 * (C_α * (kTau g : ℝ) * Real.sqrt (M_j : ℝ) *
              (12 * kBallConst * (Real.log S + 1)) ^ 2) := by ring
        _ ≤ 3 * (C_α * (kTau g : ℝ) * Real.sqrt (M_j : ℝ) *
              (12 * kBallConst * (Real.log S + 1)) ^ 2) :=
            mul_le_mul_of_nonneg_right h8 hnn
        _ = _ := by ring
    rw [Real.sqrt_mul (by positivity)]
    calc Real.sqrt ((2 * L_k : ℝ) ^ 2 + R_M ^ 3) * Real.sqrt (∑ m' ∈ kBoxM S δ g R j, ‖α (g * m')‖ ^ 2)
        ≤ (4 * K_M ^ (3 / (2 : ℝ)) * ((L_k : ℝ) + Real.sqrt (M_j : ℝ))) *
          (3 * C_α * (kTau g : ℝ) * (12 * kBallConst * (Real.log S + 1)) ^ 2 * Real.sqrt (M_j : ℝ)) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have hsq_K : Real.sqrt (((2 * L_k : ℝ) ^ 2 + R_K ^ 3) * ∑ k' ∈ kBoxK L U S δ g h R j, ‖β (h * k')‖ ^ 2) ≤
      (64 * K_M ^ 3 * C_β * (Real.log S + 1)) *
      (((L_k : ℝ) + Real.sqrt (Y / (M_j : ℝ))) * Real.sqrt (Y / (M_j : ℝ))) := by
    have h1 : Real.sqrt ((2 * L_k : ℝ) ^ 2 + R_K ^ 3) ≤
        2 * K_M ^ (3 / (2 : ℝ)) * ((L_k : ℝ) + Real.sqrt (Y / (M_j : ℝ))) := by
      have ha := sqrt_add_le_add_sqrt (sq_nonneg (2 * L_k : ℝ)) (pow_nonneg (zero_le_one.trans hRK1) 3)
      rw [Real.sqrt_sq (by positivity), hRK3, Real.sqrt_mul (by positivity)] at ha
      have hK32 : Real.sqrt (K_M ^ 3) = K_M ^ (3 / (2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hKM_pos.le]; norm_num
      rw [hK32] at ha
      have hK32_ge1 : (1 : ℝ) ≤ K_M ^ (3 / (2 : ℝ)) := Real.one_le_rpow hKM1 (by norm_num)
      have hsq_nn := Real.sqrt_nonneg (Y / (M_j : ℝ))
      rw [hRK3]
      nlinarith only [ha, hLk_pos, hsq_nn, hK32_ge1]
    have h2 : Real.sqrt (∑ k' ∈ kBoxK L U S δ g h R j, ‖β (h * k')‖ ^ 2) ≤
        32 * K_M ^ (3 / (2 : ℝ)) * C_β * (Real.log S + 1) * Real.sqrt (Y / (M_j : ℝ)) := by
      refine (Real.sqrt_le_sqrt hL2_K).trans ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1024)]
      have h1024 : Real.sqrt 1024 = 32 := by
        rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hK32 : Real.sqrt (K_M ^ 3) = K_M ^ (3 / (2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hKM_pos.le]; norm_num
      rw [h1024, hK32]; ring_nf; exact le_rfl
    rw [Real.sqrt_mul (by positivity)]
    have hK3 : K_M ^ (3 / (2 : ℝ)) * K_M ^ (3 / (2 : ℝ)) = K_M ^ 3 := by
      rw [← Real.rpow_add hKM_pos, show (3 / (2 : ℝ)) + (3 / (2 : ℝ)) = (3 : ℕ) by norm_num,
        Real.rpow_natCast]
    calc Real.sqrt ((2 * L_k : ℝ) ^ 2 + R_K ^ 3) *
          Real.sqrt (∑ k' ∈ kBoxK L U S δ g h R j, ‖β (h * k')‖ ^ 2)
        ≤ (2 * K_M ^ (3 / (2 : ℝ)) * ((L_k : ℝ) + Real.sqrt (Y / (M_j : ℝ)))) *
          (32 * K_M ^ (3 / (2 : ℝ)) * C_β * (Real.log S + 1) * Real.sqrt (Y / (M_j : ℝ))) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = (64 * (K_M ^ (3 / (2 : ℝ)) * K_M ^ (3 / (2 : ℝ))) * C_β * (Real.log S + 1)) *
          (((L_k : ℝ) + Real.sqrt (Y / (M_j : ℝ))) * Real.sqrt (Y / (M_j : ℝ))) := by ring
      _ = _ := by rw [hK3]
  -- Combine the 4 terms with `(1 / kPhi (kPrimaryLcm g h)) * kTau g`
  have h4terms :
      (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) *
        ((1 / (L_k : ℝ)) *
          (((L_k : ℝ) + Real.sqrt (M_j : ℝ)) * Real.sqrt (M_j : ℝ)) *
          (((L_k : ℝ) + Real.sqrt (Y / (M_j : ℝ))) * Real.sqrt (Y / (M_j : ℝ)))) ≤
      2 * (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
        ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ)) := by
    have hsqrt_MY : Real.sqrt (M_j : ℝ) * Real.sqrt (Y / (M_j : ℝ)) = Real.sqrt Y := by
      rw [← Real.sqrt_mul hMj_pos.le, mul_div_cancel₀ Y hMj_pos.ne']
    have hsqrt_Y : Real.sqrt Y = S ^ (3 / (2 : ℝ)) / Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) := by
      dsimp only [Y]
      rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow (S ^ 3),
        ← Real.rpow_natCast S 3, ← Real.rpow_mul hSpos.le]
      norm_num
    have hexpand :
        (1 / (L_k : ℝ)) *
          (((L_k : ℝ) + Real.sqrt (M_j : ℝ)) * Real.sqrt (M_j : ℝ)) *
          (((L_k : ℝ) + Real.sqrt (Y / (M_j : ℝ))) * Real.sqrt (Y / (M_j : ℝ))) =
        (L_k : ℝ) * Real.sqrt Y + Real.sqrt (M_j : ℝ) * Real.sqrt Y +
          Y / Real.sqrt (M_j : ℝ) + Y / (L_k : ℝ) := by
      have hYeq : Real.sqrt (Y / (M_j : ℝ)) * Real.sqrt Y = Y / Real.sqrt (M_j : ℝ) := by
        rw [Real.sqrt_div hYpos.le, ← mul_div_right_comm, Real.mul_self_sqrt hYpos.le]
      calc (1 / (L_k : ℝ)) *
            (((L_k : ℝ) + Real.sqrt (M_j : ℝ)) * Real.sqrt (M_j : ℝ)) *
            (((L_k : ℝ) + Real.sqrt (Y / (M_j : ℝ))) * Real.sqrt (Y / (M_j : ℝ)))
          = (1 / (L_k : ℝ)) * (((L_k : ℝ) + Real.sqrt (M_j : ℝ)) * ((L_k : ℝ) + Real.sqrt (Y / (M_j : ℝ)))) *
            (Real.sqrt (M_j : ℝ) * Real.sqrt (Y / (M_j : ℝ))) := by ring
        _ = (1 / (L_k : ℝ)) * (((L_k : ℝ) + Real.sqrt (M_j : ℝ)) * ((L_k : ℝ) + Real.sqrt (Y / (M_j : ℝ)))) *
            Real.sqrt Y := by rw [hsqrt_MY]
        _ = (L_k : ℝ) * Real.sqrt Y + Real.sqrt (M_j : ℝ) * Real.sqrt Y +
            Real.sqrt (Y / (M_j : ℝ)) * Real.sqrt Y +
            (Real.sqrt (M_j : ℝ) * Real.sqrt (Y / (M_j : ℝ))) * Real.sqrt Y / (L_k : ℝ) := by
            field_simp [hLk_pos.ne']; ring
        _ = (L_k : ℝ) * Real.sqrt Y + Real.sqrt (M_j : ℝ) * Real.sqrt Y +
            Y / Real.sqrt (M_j : ℝ) + Y / (L_k : ℝ) := by
            rw [hYeq, hsqrt_MY, Real.mul_self_sqrt hYpos.le]
    rw [hexpand]
    have hl_nrm_pos : (0 : ℝ) < (CMGold.nrm (kPrimaryLcm g h) : ℝ) := by
      exact_mod_cast (nrm_pos_iff _).2 hl0
    have hphi_l_ge1 : (1 : ℝ) ≤ (kPhi (kPrimaryLcm g h) : ℝ) := by exact_mod_cast kPhi_pos hl0
    have hinv_phi_1 : 1 / (kPhi (kPrimaryLcm g h) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ hphi_l_ge1 (by linarith)
    have hinv_phi_g : 1 / (kPhi (kPrimaryLcm g h) : ℝ) ≤
        (kTau g : ℝ) / Real.sqrt (CMGold.nrm g : ℝ) := by
      have h1 : (kPhi g : ℝ) ≤ (kPhi (kPrimaryLcm g h) : ℝ) := by
        exact_mod_cast kPhi_le_of_dvd hl0 (dvd_kPrimaryLcm_left hg0)
      have h2 : Real.sqrt (kPhi g : ℝ) ≤ (kPhi (kPrimaryLcm g h) : ℝ) := by
        have hg1 : (1 : ℝ) ≤ (kPhi g : ℝ) := by exact_mod_cast kPhi_pos hg0
        have := Real.sqrt_le_sqrt (show (kPhi g : ℝ) ≤ (kPhi g : ℝ) ^ 2 by nlinarith only [hg1])
        rw [Real.sqrt_sq (by linarith only [hg1])] at this
        exact this.trans h1
      exact (one_div_le_one_div_of_le (Real.sqrt_pos.2 (by exact_mod_cast kPhi_pos hg0)) h2).trans
        (inv_sqrt_kPhi_le hg0)
    have hinv_phi_h : 1 / (kPhi (kPrimaryLcm g h) : ℝ) ≤
        (kTau h : ℝ) / Real.sqrt (CMGold.nrm h : ℝ) := by
      have h1 : (kPhi h : ℝ) ≤ (kPhi (kPrimaryLcm g h) : ℝ) := by
        exact_mod_cast kPhi_le_of_dvd hl0 (dvd_kPrimaryLcm_right hh0)
      have h2 : Real.sqrt (kPhi h : ℝ) ≤ (kPhi (kPrimaryLcm g h) : ℝ) := by
        have hh1 : (1 : ℝ) ≤ (kPhi h : ℝ) := by exact_mod_cast kPhi_pos hh0
        have := Real.sqrt_le_sqrt (show (kPhi h : ℝ) ≤ (kPhi h : ℝ) ^ 2 by nlinarith only [hh1])
        rw [Real.sqrt_sq (by linarith only [hh1])] at this
        exact this.trans h1
      exact (one_div_le_one_div_of_le (Real.sqrt_pos.2 (by exact_mod_cast kPhi_pos hh0)) h2).trans
        (inv_sqrt_kPhi_le hh0)
    have hLk_bound : (L_k : ℝ) ≤ (Q : ℝ) / Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) := by
      have h1 : (L_k : ℝ) ≤ (Qgh : ℝ) := by exact_mod_cast hLk_le_Qgh
      have h2 : (Qgh : ℝ) ≤ (Q : ℝ) / (CMGold.nrm (kPrimaryLcm g h) : ℝ) := by
        rw [le_div_iff₀ hl_nrm_pos]
        exact_mod_cast Nat.div_mul_le_self Q (CMGold.nrm (kPrimaryLcm g h))
      exact (h1.trans h2).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg Q)
        (Real.sqrt_pos.2 (mul_pos hGpos hHpos)) (sqrt_nrm_mul_le_nrm_kPrimaryLcm hg0 hh0))
    have hMj_upper : Real.sqrt (M_j : ℝ) ≤ S ^ (3 * (1 - δ) / 2) / Real.sqrt (CMGold.nrm g : ℝ) := by
      have h1 : (M_j : ℝ) ≤ S ^ (3 * (1 - δ)) / (CMGold.nrm g : ℝ) := by
        rw [le_div_iff₀ hGpos, mul_comm, ← hm0_nrm]; exact hm0_spec.2.2
      calc Real.sqrt (M_j : ℝ) ≤ Real.sqrt (S ^ (3 * (1 - δ)) / (CMGold.nrm g : ℝ)) :=
            Real.sqrt_le_sqrt h1
        _ = S ^ (3 * (1 - δ) / 2) / Real.sqrt (CMGold.nrm g : ℝ) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hSpos.le]
            congr 2; ring
    have hMj_lower : S ^ (3 * δ / 2) / Real.sqrt (CMGold.nrm g : ℝ) ≤ Real.sqrt (M_j : ℝ) := by
      have h1 : S ^ (3 * δ) / (CMGold.nrm g : ℝ) ≤ (M_j : ℝ) := by
        rw [div_le_iff₀ hGpos, mul_comm (M_j : ℝ), ← hm0_nrm]; exact hm0_spec.2.1
      calc S ^ (3 * δ / 2) / Real.sqrt (CMGold.nrm g : ℝ)
          = Real.sqrt (S ^ (3 * δ) / (CMGold.nrm g : ℝ)) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow (S ^ (3 * δ)),
              ← Real.rpow_mul hSpos.le]
            congr 2; ring
        _ ≤ Real.sqrt (M_j : ℝ) := Real.sqrt_le_sqrt h1
    have htau_le : (kTau g : ℝ) ≤ (kTau g : ℝ) ^ 2 * (kTau h : ℝ) := by
      have htg2 : (kTau g : ℝ) ≤ (kTau g : ℝ) ^ 2 := by nlinarith only [htaug1]
      nlinarith only [htg2, htaug1, htauh1]
    have hT1 : (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) * ((L_k : ℝ) * Real.sqrt Y) ≤
        (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
          ((Q : ℝ) * S ^ (3 / (2 : ℝ))) := by
      have hsne : Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.2 (mul_pos hGpos hHpos)).ne'
      calc (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) * ((L_k : ℝ) * Real.sqrt Y)
          ≤ 1 * ((kTau g : ℝ) ^ 2 * (kTau h : ℝ)) *
            (((Q : ℝ) / Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ))) *
              (S ^ (3 / (2 : ℝ)) / Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)))) := by
            rw [← hsqrt_Y]; gcongr
        _ = _ := by
            field_simp [hGpos.ne', hHpos.ne', hsne]
            exact (Real.sq_sqrt (mul_pos hGpos hHpos).le).symm
    have hT2 : (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) *
          (Real.sqrt (M_j : ℝ) * Real.sqrt Y) ≤
        (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
          S ^ (3 - 3 * δ / 2) := by
      have hSexp : S ^ (3 * (1 - δ) / 2) * S ^ (3 / (2 : ℝ)) = S ^ (3 - 3 * δ / 2) := by
        rw [← Real.rpow_add hSpos]; congr 1; ring
      have htg2 : (kTau g : ℝ) ≤ (kTau g : ℝ) ^ 2 := by nlinarith only [htaug1]
      calc (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) * (Real.sqrt (M_j : ℝ) * Real.sqrt Y)
          ≤ ((kTau h : ℝ) / Real.sqrt (CMGold.nrm h : ℝ)) * (kTau g : ℝ) ^ 2 *
            ((S ^ (3 * (1 - δ) / 2) / Real.sqrt (CMGold.nrm g : ℝ)) *
              (S ^ (3 / (2 : ℝ)) / (Real.sqrt (CMGold.nrm g : ℝ) * Real.sqrt (CMGold.nrm h : ℝ)))) := by
            rw [hsqrt_Y, Real.sqrt_mul hGpos.le]; gcongr
        _ = ((kTau g : ℝ) ^ 2 * (kTau h : ℝ) * (S ^ (3 * (1 - δ) / 2) * S ^ (3 / (2 : ℝ)))) /
            ((Real.sqrt (CMGold.nrm g : ℝ) * Real.sqrt (CMGold.nrm g : ℝ)) *
              (Real.sqrt (CMGold.nrm h : ℝ) * Real.sqrt (CMGold.nrm h : ℝ))) := by ring
        _ = _ := by
            rw [hSexp, Real.mul_self_sqrt hGpos.le, Real.mul_self_sqrt hHpos.le]; ring
    have hT3 : (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) * (Y / Real.sqrt (M_j : ℝ)) ≤
        (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
          S ^ (3 - 3 * δ / 2) := by
      have hSexp : S ^ 3 / S ^ (3 * δ / 2) = S ^ (3 - 3 * δ / 2) := by
        rw [← Real.rpow_natCast S 3, ← Real.rpow_sub hSpos]; congr 1
      have hdiv : Y / Real.sqrt (M_j : ℝ) ≤
          Y / (S ^ (3 * δ / 2) / Real.sqrt (CMGold.nrm g : ℝ)) :=
        div_le_div_of_nonneg_left hYpos.le (by positivity) hMj_lower
      have h1 : (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) * (Y / Real.sqrt (M_j : ℝ)) ≤
          ((kTau g : ℝ) / Real.sqrt (CMGold.nrm g : ℝ)) * (kTau g : ℝ) *
            (Y / (S ^ (3 * δ / 2) / Real.sqrt (CMGold.nrm g : ℝ))) := by
        gcongr
      refine h1.trans ?_
      dsimp only [Y]
      have hsG : Real.sqrt (CMGold.nrm g : ℝ) ≠ 0 := (Real.sqrt_pos.2 hGpos).ne'
      have hS3d : S ^ (3 * δ / 2) ≠ 0 := (by positivity : (0 : ℝ) < _).ne'
      have hsimp : ((kTau g : ℝ) / Real.sqrt (CMGold.nrm g : ℝ)) * (kTau g : ℝ) *
          (S ^ 3 / ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) /
            (S ^ (3 * δ / 2) / Real.sqrt (CMGold.nrm g : ℝ))) =
          ((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * (1 / (CMGold.nrm h : ℝ)) *
            (S ^ 3 / S ^ (3 * δ / 2)) := by
        field_simp [hsG, hGpos.ne', hHpos.ne', hS3d]
      rw [hsimp, hSexp]
      have : 1 / (CMGold.nrm h : ℝ) ≤ (kTau h : ℝ) / (CMGold.nrm h : ℝ) :=
        div_le_div_of_nonneg_right htauh1 hHpos.le
      gcongr
    have hT4 : (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) * (Y / (L_k : ℝ)) ≤
        (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
          (S ^ 3 / (L₀ : ℝ)) := by
      have hLk_ge : (L₀ : ℝ) ≤ (L_k : ℝ) := by exact_mod_cast hLk_ge_L0
      have hdiv : Y / (L_k : ℝ) ≤ Y / (L₀ : ℝ) :=
        div_le_div_of_nonneg_left hYpos.le hL0pos hLk_ge
      calc (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) * (Y / (L_k : ℝ))
          ≤ 1 * ((kTau g : ℝ) ^ 2 * (kTau h : ℝ)) * (Y / (L₀ : ℝ)) := by gcongr
        _ = _ := by dsimp only [Y]; ring
    have hexp4 : (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) *
        ((L_k : ℝ) * Real.sqrt Y + Real.sqrt (M_j : ℝ) * Real.sqrt Y +
          Y / Real.sqrt (M_j : ℝ) + Y / (L_k : ℝ)) =
        (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) * ((L_k : ℝ) * Real.sqrt Y) +
        (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) * (Real.sqrt (M_j : ℝ) * Real.sqrt Y) +
        (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) * (Y / Real.sqrt (M_j : ℝ)) +
        (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) * (Y / (L_k : ℝ)) := by ring
    rw [hexp4]
    have hX_nn : 0 ≤ ((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ)) := by positivity
    have hA_nn : 0 ≤ (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
        ((Q : ℝ) * S ^ (3 / (2 : ℝ))) := mul_nonneg hX_nn (by positivity)
    have hC_nn : 0 ≤ (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
        (S ^ 3 / (L₀ : ℝ)) := mul_nonneg hX_nn (by positivity)
    linarith only [hT1, hT2, hT3, hT4, hA_nn, hC_nn]
  have hK45 : K_M ^ (3 / (2 : ℝ)) * K_M ^ 3 ≤ K_M ^ 5 := by
    rw [← Real.rpow_natCast K_M 3, ← Real.rpow_add hKM_pos, ← Real.rpow_natCast K_M 5]
    exact Real.rpow_le_rpow_of_exponent_le hKM1 (by norm_num)
  calc (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
        ∑ c ∈ (kPrimaryBall (2 * L_k)).filter (fun c => L_k ≤ CMGold.nrm c),
          (1 / (kPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
              ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
                ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖)
      ≤ (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
        ((kLSBoxC / (L_k : ℝ)) *
          Real.sqrt (((2 * L_k : ℝ) ^ 2 + R_M ^ 3) * ∑ m' ∈ kBoxM S δ g R j, ‖α (g * m')‖ ^ 2) *
          Real.sqrt (((2 * L_k : ℝ) ^ 2 + R_K ^ 3) * ∑ k' ∈ kBoxK L U S δ g h R j, ‖β (h * k')‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hls (by positivity)
    _ ≤ (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
        ((kLSBoxC / (L_k : ℝ)) *
          ((12 * K_M ^ (3 / (2 : ℝ)) * C_α * (kTau g : ℝ) * (12 * kBallConst * (Real.log S + 1)) ^ 2) *
            (((L_k : ℝ) + Real.sqrt (M_j : ℝ)) * Real.sqrt (M_j : ℝ))) *
          ((64 * K_M ^ 3 * C_β * (Real.log S + 1)) *
            (((L_k : ℝ) + Real.sqrt (Y / (M_j : ℝ))) * Real.sqrt (Y / (M_j : ℝ))))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hsq_M (by have := kLSBoxC_pos; positivity))
            hsq_K (Real.sqrt_nonneg _) (by have := kLSBoxC_pos; have := kBallConst_pos; positivity))
          (by positivity)
    _ = (768 * kLSBoxC * (K_M ^ (3 / (2 : ℝ)) * K_M ^ 3) * (12 * kBallConst) ^ 2 *
          C_α * C_β * (Real.log S + 1) ^ 3) *
        ((1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) *
          ((1 / (L_k : ℝ)) *
            (((L_k : ℝ) + Real.sqrt (M_j : ℝ)) * Real.sqrt (M_j : ℝ)) *
            (((L_k : ℝ) + Real.sqrt (Y / (M_j : ℝ))) * Real.sqrt (Y / (M_j : ℝ))))) := by ring
    _ ≤ (768 * kLSBoxC * (K_M ^ (3 / (2 : ℝ)) * K_M ^ 3) * (12 * kBallConst) ^ 2 *
          C_α * C_β * (Real.log S + 1) ^ 3) *
        (2 * (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
          ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ))) :=
        mul_le_mul_of_nonneg_left h4terms (by have := kLSBoxC_pos; have := kBallConst_pos; positivity)
    _ = (1536 * kLSBoxC * (K_M ^ (3 / (2 : ℝ)) * K_M ^ 3) * (12 * kBallConst) ^ 2 *
          C_α * C_β * (Real.log S + 1) ^ 3) *
        (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
        ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ)) := by ring
    _ ≤ _ := by
        have h1536 : (1536 : ℝ) ≤ 10 ^ 4 := by norm_num
        have := kLSBoxC_pos; have := kBallConst_pos
        gcongr

lemma separated_large_cond_bound {L U : InfinitePlace K7 → ℝ}
    {S δ c_lo c_hi C_α C_β Δ : ℝ}
    (hS : 2 ≤ S) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi) (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hLU : ∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ (3 / 2 : ℝ) * L v ∧ U v ≤ c_hi * S)
    {Q L₀ : ℕ} (hQ : 1 ≤ Q) (hL₀ : 1 ≤ L₀) (hQS : (Q : ℝ) ≤ S ^ 3)
    {α β : 𝓞 K7 → ℂ}
    (hα : ∀ m, ‖α m‖ ≤ C_α * (kTau m : ℝ))
    (hβ : ∀ k, ‖β k‖ ≤ C_β * (Real.log S + 1))
    (J : ℕ) :
    let R := 1 + Δ
    let K_M := max (cmax7 / cmin7) (c_hi / cmin7 ^ 2)
    let C_lg := 10 ^ 5 * kLSBoxC * K_M ^ 5 * (12 * kBallConst) ^ 10
    ∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q,
      (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
        ∑ c ∈ (kPrimaryBall (Q / CMGold.nrm (kPrimaryLcm g h))).filter
            (fun c => L₀ < CMGold.nrm c),
          (1 / (kPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
              ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                ∑ j ∈ gridIdx J,
                  ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
                  ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖) ≤
    C_lg * C_α * C_β * (J : ℝ) ^ 3 * (Real.log S + 1) ^ 10 *
      ((Q : ℝ) * S ^ (3 / (2 : ℝ)) +
       S ^ (3 - 3 * δ / 2) +
       S ^ 3 / (L₀ : ℝ)) := by
  intro R K_M C_lg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hSpos : 0 < S := by linarith
  have hR1 : (1 : ℝ) ≤ R := by dsimp only [R]; linarith
  have hR2 : R ≤ 2 := by dsimp only [R]; linarith
  have hL1 : (1 : ℝ) ≤ Real.log S + 1 := by linarith [Real.log_nonneg hS1]
  have hL0pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL₀
  have hKM1 : (1 : ℝ) ≤ K_M := le_trans cmin7_le_cmax7_div (le_max_left _ _)
  have hKM_pos : 0 < K_M := zero_lt_one.trans_le hKM1
  have hKM_ratio : cmax7 / cmin7 ≤ K_M := le_max_left _ _
  have hKM_hi : c_hi / cmin7 ^ 2 ≤ K_M := le_max_right _ _
  have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ 3 * (Real.log S + 1) := by
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    have hlog := Real.log_le_log hQpos hQS
    rw [Real.log_pow] at hlog; push_cast at hlog; linarith
  have hper_gh : ∀ g ∈ kPrimaryBall Q, ∀ h ∈ kPrimaryBall Q,
      (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
        ∑ c ∈ (kPrimaryBall (Q / CMGold.nrm (kPrimaryLcm g h))).filter
            (fun c => L₀ < CMGold.nrm c),
          (1 / (kPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
              ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                ∑ j ∈ gridIdx J,
                  ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
                  ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖) ≤
      (10 ^ 5 * kLSBoxC * K_M ^ 5 * (12 * kBallConst) ^ 4 *
        C_α * C_β * (J : ℝ) ^ 3 * (Real.log S + 1) ^ 4) *
      (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
      ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ)) := by
    intro g hgB h hhB
    have hgp : IsPrimary g := (mem_kPrimaryBall.1 hgB).1
    have hhp : IsPrimary h := (mem_kPrimaryBall.1 hhB).1
    have hg0 : g ≠ 0 := isPrimary_ne_zero hgp
    have hh0 : h ≠ 0 := isPrimary_ne_zero hhp
    have hl0 : kPrimaryLcm g h ≠ 0 := kPrimaryLcm_ne_zero hg0 hh0
    have hGpos : (0 : ℝ) < (CMGold.nrm g : ℝ) := by exact_mod_cast (nrm_pos_iff g).2 hg0
    have hHpos : (0 : ℝ) < (CMGold.nrm h : ℝ) := by exact_mod_cast (nrm_pos_iff h).2 hh0
    have htaug1 : (1 : ℝ) ≤ (kTau g : ℝ) := by
      have : 1 ∈ kDivisors g := mem_kDivisors.2 ⟨hg0, isPrimary_one, one_dvd g⟩
      exact_mod_cast Finset.card_pos.2 ⟨1, this⟩
    have htauh1 : (1 : ℝ) ≤ (kTau h : ℝ) := by
      have : 1 ∈ kDivisors h := mem_kDivisors.2 ⟨hh0, isPrimary_one, one_dvd h⟩
      exact_mod_cast Finset.card_pos.2 ⟨1, this⟩
    set Qgh := Q / CMGold.nrm (kPrimaryLcm g h) with hQgh_def
    by_cases hQgh0 : Qgh = 0
    · have hemp : (kPrimaryBall Qgh).filter (fun c => L₀ < CMGold.nrm c) = ∅ := by
        ext c; simp only [hQgh0, Finset.mem_filter, mem_kPrimaryBall, Finset.notMem_empty,
          iff_false]
        intro ⟨⟨_, hc0⟩, hgt⟩; omega
      rw [hemp, Finset.sum_empty, mul_zero]
      have := kLSBoxC_pos; have := kBallConst_pos; positivity
    have hQgh1 : 1 ≤ Qgh := Nat.pos_of_ne_zero hQgh0
    let f_c (c : 𝓞 K7) : ℝ :=
      (1 / (kPhi c : ℝ)) *
        (if hc : c = 0 then 0 else
          letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
          ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
            ∑ j ∈ gridIdx J,
              ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
              ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖)
    have hf_nn : ∀ c, 0 ≤ f_c c := fun c => by
      dsimp only [f_c]
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · exact le_rfl
      · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hdyad := sum_over_dyadic_blocks (Q := Qgh) hL₀ f_c hf_nn
    let K_idx := (Finset.range (Nat.log 2 Qgh + 1)).filter (fun k => L₀ * 2 ^ k ≤ Qgh)
    -- Bound each dyadic block `k ∈ K_idx` and each cell `j ∈ gridIdx J`
    have hper_kj : ∀ k ∈ K_idx, ∀ j ∈ gridIdx J,
        (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
          ∑ c ∈ (kPrimaryBall (2 * (L₀ * 2 ^ k))).filter (fun c => L₀ * 2 ^ k ≤ CMGold.nrm c),
            (1 / (kPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
                ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                  ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
                  ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖) ≤
        (10 ^ 4 * kLSBoxC * K_M ^ 5 * (12 * kBallConst) ^ 2 *
          C_α * C_β * (Real.log S + 1) ^ 3) *
        (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
        ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ)) :=
      fun k hkK j _ => separated_large_cond_per_kj hS hδ hδ2 hlo hhi hCα hCβ hΔ hΔ1 hLU
        hQ hL₀ hα hβ hgB hhB (Nat.le_mul_of_pos_right L₀ (pow_pos (by norm_num) k))
        (Finset.mem_filter.1 hkK).2 j
    -- Swap sums over `j` and `c`, then sum over `j ∈ gridIdx J` and `k ∈ K_idx`
    have hcardK : (K_idx.card : ℝ) ≤ 6 * (Real.log S + 1) := by
      have h1 : K_idx.card ≤ Nat.log 2 Qgh + 1 :=
        (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
      have h2 : (K_idx.card : ℝ) ≤ ((Nat.log 2 Qgh + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((Nat.log 2 Qgh + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (Qgh : ℝ) + 1) :=
        nat_log2_add_one_le hQgh1
      have hQgh_le : (Qgh : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.div_le_self Q _
      have hQgh_pos : (0 : ℝ) < (Qgh : ℝ) := by exact_mod_cast hQgh1
      have h4 : Real.log (Qgh : ℝ) + 1 ≤ 3 * (Real.log S + 1) :=
        (add_le_add (Real.log_le_log hQgh_pos hQgh_le) le_rfl).trans hlogQ_le
      linarith
    have hswap_k : ∀ k ∈ K_idx,
        (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
          ∑ c ∈ (kPrimaryBall (2 * (L₀ * 2 ^ k))).filter (fun c => L₀ * 2 ^ k ≤ CMGold.nrm c), f_c c =
        ∑ j ∈ gridIdx J, (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
          ∑ c ∈ (kPrimaryBall (2 * (L₀ * 2 ^ k))).filter (fun c => L₀ * 2 ^ k ≤ CMGold.nrm c),
            (1 / (kPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
                ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                  ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
                  ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖) := by
      intro k _
      have h1 : ∀ c : 𝓞 K7, f_c c = ∑ j ∈ gridIdx J, (1 / (kPhi c : ℝ)) *
          (if hc : c = 0 then 0 else
            letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
            ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
              ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
              ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖) := by
        intro c
        dsimp only [f_c]
        split_ifs with hc
        · simp
        · rw [Finset.sum_comm, Finset.mul_sum]
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
    calc (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
          ∑ c ∈ (kPrimaryBall Qgh).filter (fun c => L₀ < CMGold.nrm c), f_c c
        ≤ (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
          ∑ k ∈ K_idx, ∑ c ∈ (kPrimaryBall (2 * (L₀ * 2 ^ k))).filter
            (fun c => L₀ * 2 ^ k ≤ CMGold.nrm c), f_c c :=
          mul_le_mul_of_nonneg_left hdyad (by positivity)
      _ = ∑ k ∈ K_idx, (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
            ∑ c ∈ (kPrimaryBall (2 * (L₀ * 2 ^ k))).filter
              (fun c => L₀ * 2 ^ k ≤ CMGold.nrm c), f_c c := Finset.mul_sum _ _ _
      _ = ∑ k ∈ K_idx, ∑ j ∈ gridIdx J, (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
            ∑ c ∈ (kPrimaryBall (2 * (L₀ * 2 ^ k))).filter (fun c => L₀ * 2 ^ k ≤ CMGold.nrm c),
              (1 / (kPhi c : ℝ)) *
                (if hc : c = 0 then 0 else
                  letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
                  ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                    ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
                    ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖) :=
          Finset.sum_congr rfl hswap_k
      _ ≤ ∑ _k ∈ K_idx, ∑ _j ∈ gridIdx J,
            ((10 ^ 4 * kLSBoxC * K_M ^ 5 * (12 * kBallConst) ^ 2 *
              C_α * C_β * (Real.log S + 1) ^ 3) *
            (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
            ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ))) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j hj => hper_kj k hk j hj
      _ = (K_idx.card : ℝ) * ((gridIdx J).card : ℝ) *
            ((10 ^ 4 * kLSBoxC * K_M ^ 5 * (12 * kBallConst) ^ 2 *
              C_α * C_β * (Real.log S + 1) ^ 3) *
            (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
            ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (6 * (Real.log S + 1)) * (J : ℝ) ^ 3 *
            ((10 ^ 4 * kLSBoxC * K_M ^ 5 * (12 * kBallConst) ^ 2 *
              C_α * C_β * (Real.log S + 1) ^ 3) *
            (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
            ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ))) := by
          rw [card_gridIdx]; push_cast
          have := kLSBoxC_pos; have := kBallConst_pos
          gcongr
      _ ≤ _ := by
          have h6_le : (6 * 10 ^ 4 : ℝ) ≤ 10 ^ 5 * (12 * kBallConst) ^ 2 := by
            have h12 : (12 : ℝ) ≤ 12 * kBallConst := by linarith [one_le_kBallConst]
            nlinarith
          have hnn : 0 ≤ kLSBoxC * K_M ^ 5 * (12 * kBallConst) ^ 2 *
              C_α * C_β * (J : ℝ) ^ 3 * (Real.log S + 1) ^ 4 *
              (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
              ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ)) := by
            have := kLSBoxC_pos; have := kBallConst_pos; positivity
          calc (6 * (Real.log S + 1)) * (J : ℝ) ^ 3 *
                ((10 ^ 4 * kLSBoxC * K_M ^ 5 * (12 * kBallConst) ^ 2 *
                  C_α * C_β * (Real.log S + 1) ^ 3) *
                (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
                ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ)))
              = (6 * 10 ^ 4) * (kLSBoxC * K_M ^ 5 * (12 * kBallConst) ^ 2 *
                  C_α * C_β * (J : ℝ) ^ 3 * (Real.log S + 1) ^ 4 *
                  (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
                  ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ))) := by ring
            _ ≤ (10 ^ 5 * (12 * kBallConst) ^ 2) * _ := mul_le_mul_of_nonneg_right h6_le hnn
            _ = _ := by ring
  -- Sum over `g, h ∈ kPrimaryBall Q`
  have hsum_g : ∑ g ∈ kPrimaryBall Q, (kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ) ≤
      (12 * kBallConst * (Real.log S + 1)) ^ 4 := by
    have h1 := sum_kTau_pow_div_nrm_le 2 hQ
    have hbase : 2 * kBallConst * (Real.log (Q : ℝ) + 1) ≤ 12 * kBallConst * (Real.log S + 1) := by
      have := kBallConst_pos; nlinarith
    have hnn : 0 ≤ 2 * kBallConst * (Real.log (Q : ℝ) + 1) := by
      have := kBallConst_pos
      have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
      have := Real.log_nonneg this
      positivity
    refine h1.trans ?_
    rw [show (2 ^ 2 : ℕ) = 4 by norm_num]
    exact pow_le_pow_left₀ hnn hbase 4
  have hsum_h : ∑ h ∈ kPrimaryBall Q, (kTau h : ℝ) / (CMGold.nrm h : ℝ) ≤
      (12 * kBallConst * (Real.log S + 1)) ^ 2 := by
    have h1 := sum_kTau_pow_div_nrm_le 1 hQ
    simp only [pow_one] at h1
    have hbase : 2 * kBallConst * (Real.log (Q : ℝ) + 1) ≤ 12 * kBallConst * (Real.log S + 1) := by
      have := kBallConst_pos; nlinarith
    have hnn : 0 ≤ 2 * kBallConst * (Real.log (Q : ℝ) + 1) := by
      have := kBallConst_pos
      have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
      have := Real.log_nonneg this
      positivity
    exact h1.trans (pow_le_pow_left₀ hnn hbase 2)
  calc ∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q,
        (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
          ∑ c ∈ (kPrimaryBall (Q / CMGold.nrm (kPrimaryLcm g h))).filter
              (fun c => L₀ < CMGold.nrm c),
            (1 / (kPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
                ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                  ∑ j ∈ gridIdx J,
                    ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
                    ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖)
      ≤ ∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q,
          ((10 ^ 5 * kLSBoxC * K_M ^ 5 * (12 * kBallConst) ^ 4 *
            C_α * C_β * (J : ℝ) ^ 3 * (Real.log S + 1) ^ 4) *
          (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
          ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ))) :=
        Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun h hh => hper_gh g hg h hh
    _ = (10 ^ 5 * kLSBoxC * K_M ^ 5 * (12 * kBallConst) ^ 4 *
          C_α * C_β * (J : ℝ) ^ 3 * (Real.log S + 1) ^ 4) *
        ((∑ g ∈ kPrimaryBall Q, (kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) *
          (∑ h ∈ kPrimaryBall Q, (kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
        ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ)) := by
        rw [Finset.sum_mul_sum]
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (10 ^ 5 * kLSBoxC * K_M ^ 5 * (12 * kBallConst) ^ 4 *
          C_α * C_β * (J : ℝ) ^ 3 * (Real.log S + 1) ^ 4) *
        ((12 * kBallConst * (Real.log S + 1)) ^ 4 *
          (12 * kBallConst * (Real.log S + 1)) ^ 2) *
        ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ)) := by
        have := kLSBoxC_pos; have := kBallConst_pos
        have hmul := mul_le_mul hsum_g hsum_h
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by positivity))
          (by positivity)
    _ = C_lg * C_α * C_β * (J : ℝ) ^ 3 * (Real.log S + 1) ^ 10 *
        ((Q : ℝ) * S ^ (3 / (2 : ℝ)) + S ^ (3 - 3 * δ / 2) + S ^ 3 / (L₀ : ℝ)) := by
        dsimp only [C_lg]; ring

/-! ### Section 3: Small-conductor bound on separated 3D boxes -/

/-- Piece 3: Small-conductor bound (`1 < nrm c ≤ L₀`) on the separated 3D logarithmic boxes,
splitting `h = 1` (Siegel-Walfisz) and `h ≠ 1` (at most 1 unit term by `spanI_injOn_embBox`). -/
private lemma small_cond_sum_c_bound {L₀ : ℕ} (M_val : ℝ) (hMnn : 0 ≤ M_val)
    (f : (c : 𝓞 K7) → CMGold.QChar c → ℝ)
    (hf : ∀ c ∈ (kPrimaryBall L₀).filter (fun c => 1 < CMGold.nrm c),
      ∀ χ : CMGold.QChar c, CMGold.qIsPrimitive χ → f c χ ≤ M_val)
    (hf_nn : ∀ c, ∀ χ : CMGold.QChar c, 0 ≤ f c χ)
    (N_c : ℕ) :
    ∑ c ∈ (kPrimaryBall N_c).filter (fun c => 1 < CMGold.nrm c ∧ CMGold.nrm c ≤ L₀),
      (1 / (kPhi c : ℝ)) *
        (if hc : c = 0 then 0 else
          letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
          ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive, f c χ) ≤
    kBallConst * (L₀ : ℝ) * M_val := by
  have hsub : (kPrimaryBall N_c).filter (fun c => 1 < CMGold.nrm c ∧ CMGold.nrm c ≤ L₀) ⊆
      (kPrimaryBall L₀).filter (fun c => 1 < CMGold.nrm c) := by
    intro c hc
    rcases Finset.mem_filter.1 hc with ⟨hcB, hgt, hle⟩
    exact Finset.mem_filter.2 ⟨mem_kPrimaryBall.2 ⟨(mem_kPrimaryBall.1 hcB).1, hle⟩, hgt⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => by
    refine mul_nonneg (by positivity) ?_
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ => hf_nn _ _).trans ?_
  calc ∑ c ∈ (kPrimaryBall L₀).filter (fun c => 1 < CMGold.nrm c),
        (1 / (kPhi c : ℝ)) * (if hc : c = 0 then 0 else
          letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
          ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive, f c χ)
      ≤ ∑ _c ∈ (kPrimaryBall L₀).filter (fun c => 1 < CMGold.nrm c), M_val := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hc0 : c ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 (Finset.mem_filter.1 hc).1).1
        have hphi_pos : (0 : ℝ) < (kPhi c : ℝ) := by exact_mod_cast kPhi_pos hc0
        simp only [hc0, ↓reduceDIte]
        let _ : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc0
        have hcard : (((Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive).card : ℝ) ≤
            (kPhi c : ℝ) := by
          have h1 := Finset.card_filter_le (Finset.univ : Finset (CMGold.QChar c)) CMGold.qIsPrimitive
          rw [Finset.card_univ, CMGold.card_qChar_eq_qTotient hc0, qTotient_eq_kPhi hc0] at h1
          exact_mod_cast h1
        calc (1 / (kPhi c : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive, f c χ
            ≤ (1 / (kPhi c : ℝ)) *
              ∑ _χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive, M_val :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun χ hχ => hf c hc χ (Finset.mem_filter.1 hχ).2) (by positivity)
          _ = (1 / (kPhi c : ℝ)) *
              ((((Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive).card : ℝ) * M_val) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (1 / (kPhi c : ℝ)) * ((kPhi c : ℝ) * M_val) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hMnn) (by positivity)
          _ = M_val := by field_simp [hphi_pos.ne']
    _ = (((kPrimaryBall L₀).filter (fun c => 1 < CMGold.nrm c)).card : ℝ) * M_val := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((kPrimaryBall L₀).card : ℝ) * M_val :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hMnn
    _ ≤ (kBallConst * (L₀ : ℝ)) * M_val :=
        mul_le_mul_of_nonneg_right (card_kPrimaryBall_le L₀) hMnn

private lemma separated_small_cond_h1 {L U : InfinitePlace K7 → ℝ}
    {S δ c_lo c_hi C_α C_sw B E Δ : ℝ}
    (hS : 2 ≤ S) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi) (hCα : 1 ≤ C_α) (hCsw : 1 ≤ C_sw)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hLU : ∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ (3 / 2 : ℝ) * L v ∧ U v ≤ c_hi * S)
    {Q L₀ : ℕ} (hL₀_le : (L₀ : ℝ) ≤ (Real.log S) ^ B)
    {α β : 𝓞 K7 → ℂ}
    (hα : ∀ m, ‖α m‖ ≤ C_α * (kTau m : ℝ))
    (hsw : ∀ S' : ℝ, S ^ δ ≤ S' → S' ≤ S → ∀ L' U' : InfinitePlace K7 → ℝ,
      (∀ v, c_lo / (2 * cmax7) * S' ≤ L' v ∧ L' v ≤ U' v ∧ U' v < 2 * L' v ∧
        U' v ≤ (2 * c_hi / cmin7) * S') →
      ∀ c : 𝓞 K7, c ≠ 0 → (CMGold.nrm c : ℝ) ≤ (Real.log S) ^ B →
      ∀ χ : CMGold.QChar c, χ ≠ 1 →
        ‖∑ k ∈ embBox L' U', β k * CMGold.qCharEval χ k‖ ≤ C_sw * S' ^ 3 / (Real.log S) ^ E)
    (J : ℕ) {g : 𝓞 K7} (hgB : g ∈ kPrimaryBall Q) :
    let R := 1 + Δ
    (1 / (kPhi (kPrimaryLcm g 1) : ℝ)) *
      ∑ c ∈ (kPrimaryBall (Q / CMGold.nrm (kPrimaryLcm g 1))).filter
          (fun c => 1 < CMGold.nrm c ∧ CMGold.nrm c ≤ L₀),
        (1 / (kPhi c : ℝ)) *
          (if hc : c = 0 then 0 else
            letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
            ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
              ∑ j ∈ gridIdx J,
                ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
                ‖∑ k' ∈ kBoxK L U S δ g 1 R j, β (1 * k') * CMGold.qCharEval χ k'‖) ≤
    8 * kBallConst * (12 * kBallConst) ^ 2 * C_α * C_sw * (L₀ : ℝ) * (Real.log S + 1) ^ 2 *
      ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * (S ^ 3 / (Real.log S) ^ E) := by
  intro R
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hSpos : 0 < S := by linarith
  have hR1 : 1 < R := by dsimp only [R]; linarith
  have hR2 : R ≤ 2 := by dsimp only [R]; linarith
  have hL1 : (1 : ℝ) ≤ Real.log S + 1 := by linarith [Real.log_nonneg hS1]
  have hlogS_pos : 0 < Real.log S := Real.log_pos (by linarith)
  have hgp : IsPrimary g := (mem_kPrimaryBall.1 hgB).1
  have hg0 : g ≠ 0 := isPrimary_ne_zero hgp
  have hGpos : (0 : ℝ) < (CMGold.nrm g : ℝ) := by exact_mod_cast (nrm_pos_iff g).2 hg0
  have hl0 : kPrimaryLcm g 1 ≠ 0 := kPrimaryLcm_ne_zero hg0 one_ne_zero
  have hinv_phi1 : 1 / (kPhi (kPrimaryLcm g 1) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast kPhi_pos hl0) (by exact_mod_cast (kPhi_pos hl0).le)
  have hM_bound : ∀ c ∈ (kPrimaryBall L₀).filter (fun c => 1 < CMGold.nrm c),
      ∀ χ : CMGold.QChar c, CMGold.qIsPrimitive χ →
      ∑ j ∈ gridIdx J,
        ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
        ‖∑ k' ∈ kBoxK L U S δ g 1 R j, β (1 * k') * CMGold.qCharEval χ k'‖ ≤
      8 * (12 * kBallConst) ^ 2 * C_α * C_sw * (Real.log S + 1) ^ 2 *
        ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * (S ^ 3 / (Real.log S) ^ E) := by
    intro c hc χ hprim
    rcases Finset.mem_filter.1 hc with ⟨hcB, hgt1⟩
    rcases mem_kPrimaryBall.1 hcB with ⟨hcp, hcL0⟩
    have hc0 : c ≠ 0 := isPrimary_ne_zero hcp
    have hχne1 : χ ≠ 1 := qIsPrimitive_ne_one_of_one_lt_nrm hprim hgt1
    have hc_le : (CMGold.nrm c : ℝ) ≤ (Real.log S) ^ B :=
      (by exact_mod_cast hcL0 : (CMGold.nrm c : ℝ) ≤ (L₀ : ℝ)).trans hL₀_le
    have hper_j : ∀ j ∈ gridIdx J,
        ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
        ‖∑ k' ∈ kBoxK L U S δ g 1 R j, β (1 * k') * CMGold.qCharEval χ k'‖ ≤
        (8 * C_sw * (S ^ 3 / (Real.log S) ^ E)) *
          ∑ m' ∈ kBoxM S δ g R j, ‖α (g * m')‖ / ((CMGold.nrm g : ℝ) * (CMGold.nrm m' : ℝ)) := by
      intro j _
      by_cases hMemp : kBoxM S δ g R j = ∅
      · simp [hMemp]
      by_cases hKemp : kBoxK L U S δ g 1 R j = ∅
      · simp only [hKemp, Finset.sum_empty, norm_zero, mul_zero]
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
      obtain ⟨m0', hm0'⟩ := Finset.nonempty_iff_ne_empty.2 hMemp
      obtain ⟨k0', hk0'⟩ := Finset.nonempty_iff_ne_empty.2 hKemp
      have hm0'S := (Finset.mem_filter.1 hm0').1
      have hm0'_box := (Finset.mem_filter.1 hm0').2
      have hm0_spec := (mem_kShiftedBoxM hS1 hδ2 hg0).1 hm0'S
      set m0 := g * m0'
      have hm0_pos : (0 : ℝ) < (CMGold.nrm m0 : ℝ) := by
        exact_mod_cast (nrm_pos_iff m0).2 (isPrimary_ne_zero hm0_spec.1)
      let S_j : ℝ := S / (CMGold.nrm m0 : ℝ) ^ (1 / (3 : ℝ))
      have hSj_ge : S ^ δ ≤ S_j := by
        dsimp only [S_j]
        have h1 : (CMGold.nrm m0 : ℝ) ^ (1 / (3 : ℝ)) ≤ S ^ (1 - δ) := by
          have h' := Real.rpow_le_rpow hm0_pos.le hm0_spec.2.2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rwa [← Real.rpow_mul hSpos.le, show (3 * (1 - δ)) * (1 / (3 : ℝ)) = 1 - δ by ring] at h'
        calc S ^ δ = S / S ^ (1 - δ) := by
              have h1 : S / S ^ (1 - δ) = S ^ (1 : ℝ) / S ^ (1 - δ) := by rw [Real.rpow_one]
              rw [h1, ← Real.rpow_sub hSpos]; congr 1; ring
          _ ≤ S / (CMGold.nrm m0 : ℝ) ^ (1 / (3 : ℝ)) :=
              div_le_div_of_nonneg_left hSpos.le (by positivity) h1
      have hSj_le : S_j ≤ S := by
        dsimp only [S_j]
        have h1 : (1 : ℝ) ≤ (CMGold.nrm m0 : ℝ) ^ (1 / (3 : ℝ)) :=
          Real.one_le_rpow (by exact_mod_cast (nrm_pos_iff m0).2 (isPrimary_ne_zero hm0_spec.1))
            (by norm_num)
        exact div_le_self hSpos.le h1
      have hbox_cond : ∀ v, c_lo / (2 * cmax7) * S_j ≤ kBoxKLo L S δ g 1 R j v ∧
          kBoxKLo L S δ g 1 R j v ≤ kBoxKHi U S δ g 1 R j v ∧
          kBoxKHi U S δ g 1 R j v < 2 * kBoxKLo L S δ g 1 R j v ∧
          kBoxKHi U S δ g 1 R j v ≤ (2 * c_hi / cmin7) * S_j := by
        intro v
        have hgv := realVal_pos_of_isPrimary hgp v
        have hm0v := realVal_pos_of_isPrimary hm0_spec.1 v
        have hmb := realVal_bounds_of_isPrimary hm0_spec.1 v
        have hLv : 0 < L v := lt_of_lt_of_le (mul_pos hlo hSpos) (hLU v).1
        have hUv : 0 < U v := hLv.trans_le (hLU v).2.1
        have hmul_eq : realVal m0 v = realVal g v * realVal m0' v := realVal_mul g m0' v
        have hlo_ge : c_lo / (2 * cmax7) * S_j ≤ kBoxKLo L S δ g 1 R j v := by
          unfold kBoxKLo
          rw [realVal_one, mul_one]
          have h1 : realVal g v * (mLo S δ g * R ^ (j v)) ≤ realVal m0 v := by
            rw [hmul_eq]; exact mul_le_mul_of_nonneg_left (hm0'_box v).1 hgv.le
          have h2 : L v / realVal m0 v ≤ L v / (realVal g v * (mLo S δ g * R ^ (j v))) :=
            div_le_div_of_nonneg_left hLv.le (by have := mLo_pos (δ := δ) hSpos hg0; positivity) h1
          have h3 : (c_lo / cmax7) * S_j ≤ L v / realVal m0 v := by
            dsimp only [S_j]
            calc (c_lo / cmax7) * (S / (CMGold.nrm m0 : ℝ) ^ (1 / (3 : ℝ)))
                = (c_lo * S) / (cmax7 * (CMGold.nrm m0 : ℝ) ^ (1 / (3 : ℝ))) := by ring
              _ ≤ L v / realVal m0 v :=
                  div_le_div₀ hLv.le (hLU v).1 hm0v hmb.2
          have h4 : c_lo / (2 * cmax7) * S_j ≤ (c_lo / cmax7) * S_j := by
            have hSj_nn : 0 ≤ S_j := by dsimp only [S_j]; positivity
            have hcmax := cmax7_pos
            have : c_lo / (2 * cmax7) ≤ c_lo / cmax7 :=
              div_le_div_of_nonneg_left hlo.le hcmax (by linarith)
            exact mul_le_mul_of_nonneg_right this hSj_nn
          exact h4.trans (h3.trans h2)
        have hle_lu : kBoxKLo L S δ g 1 R j v ≤ kBoxKHi U S δ g 1 R j v :=
          ((mem_embBox.1 hk0') v).1.trans ((mem_embBox.1 hk0') v).2
        have hlt2 : kBoxKHi U S δ g 1 R j v < 2 * kBoxKLo L S δ g 1 R j v := by
          unfold kBoxKHi kBoxKLo
          rw [realVal_one, mul_one, mul_one, pow_succ]
          have hd1 : 0 < realVal g v * (mLo S δ g * R ^ (j v)) := by
            have := mLo_pos (δ := δ) hSpos hg0; positivity
          have hd2 : 0 < realVal g v * (mLo S δ g * (R ^ (j v) * R)) := by
            have := mLo_pos (δ := δ) hSpos hg0; positivity
          have h1 : U v / (realVal g v * (mLo S δ g * (R ^ (j v) * R))) ≤
              U v / (realVal g v * (mLo S δ g * R ^ (j v))) := by
            refine div_le_div_of_nonneg_left hUv.le hd1 ?_
            have hRge1 : 1 ≤ R := hR1.le
            have hpow_pos : 0 < R ^ (j v) := pow_pos (by linarith) _
            nlinarith [mul_pos hgv (mLo_pos (δ := δ) hSpos hg0)]
          have h2 : U v / (realVal g v * (mLo S δ g * R ^ (j v))) <
              2 * (L v / (realVal g v * (mLo S δ g * R ^ (j v)))) := by
            rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hd1]
            linarith [(hLU v).2.2.1]
          exact h1.trans_lt h2
        have hhi_le : kBoxKHi U S δ g 1 R j v ≤ (2 * c_hi / cmin7) * S_j := by
          unfold kBoxKHi
          rw [realVal_one, mul_one]
          have h1 : realVal m0 v ≤ realVal g v * (mLo S δ g * R ^ (j v + 1)) := by
            rw [hmul_eq]; exact mul_le_mul_of_nonneg_left (hm0'_box v).2.le hgv.le
          have h2 : U v / (realVal g v * (mLo S δ g * R ^ (j v + 1))) ≤ U v / realVal m0 v :=
            div_le_div_of_nonneg_left hUv.le hm0v h1
          have h3 : U v / realVal m0 v ≤ (c_hi / cmin7) * S_j := by
            dsimp only [S_j]
            have hcmin := cmin7_pos
            calc U v / realVal m0 v
                ≤ (c_hi * S) / (cmin7 * (CMGold.nrm m0 : ℝ) ^ (1 / (3 : ℝ))) :=
                  div_le_div₀ (by positivity) (hLU v).2.2.2 (by positivity) hmb.1
              _ = (c_hi / cmin7) * (S / (CMGold.nrm m0 : ℝ) ^ (1 / (3 : ℝ))) := by ring
          have h4 : (c_hi / cmin7) * S_j ≤ (2 * c_hi / cmin7) * S_j := by
            have hSj_nn : 0 ≤ S_j := by dsimp only [S_j]; positivity
            have hcmin := cmin7_pos
            have : c_hi / cmin7 ≤ 2 * c_hi / cmin7 :=
              div_le_div_of_nonneg_right (by linarith) hcmin.le
            exact mul_le_mul_of_nonneg_right this hSj_nn
          exact h2.trans (h3.trans h4)
        exact ⟨hlo_ge, hle_lu, hlt2, hhi_le⟩
      have hK_sw := hsw S_j hSj_ge hSj_le _ _ hbox_cond c hc0 hc_le χ hχne1
      simp only [one_mul]
      have hSj3 : S_j ^ 3 = S ^ 3 / (CMGold.nrm m0 : ℝ) := by
        dsimp only [S_j]
        rw [div_pow, ← Real.rpow_natCast ((CMGold.nrm m0 : ℝ) ^ (1 / (3 : ℝ))) 3,
          ← Real.rpow_mul hm0_pos.le]
        norm_num
      rw [hSj3] at hK_sw
      have hM_le : ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
          (1 / (CMGold.nrm m0 : ℝ)) ≤
          8 * ∑ m' ∈ kBoxM S δ g R j, ‖α (g * m')‖ / ((CMGold.nrm g : ℝ) * (CMGold.nrm m' : ℝ)) := by
        have htri : ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ ≤
            ∑ m' ∈ kBoxM S δ g R j, ‖α (g * m')‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m' _ => ?_)
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (CMGold.norm_qCharEval_le_one hc0 χ m')
        refine (mul_le_mul_of_nonneg_right htri (by positivity)).trans ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun m' hm' => ?_
        have hm'S := (Finset.mem_filter.1 hm').1
        have hm'_ne : m' ≠ 0 := kShiftedBoxM_ne_zero hS1 hδ2 hg0 hm'S
        have hm'pos : (0 : ℝ) < (CMGold.nrm m' : ℝ) := by exact_mod_cast (nrm_pos_iff m').2 hm'_ne
        have hnrm_le : (CMGold.nrm m' : ℝ) ≤ 8 * (CMGold.nrm m0' : ℝ) := by
          rw [← prod_realVal_of_pos (kShiftedBoxM_realVal_pos hS1 hδ2 hgp hm'S),
            ← prod_realVal_of_pos (kShiftedBoxM_realVal_pos hS1 hδ2 hgp hm0'S)]
          have hprod : ∏ v : InfinitePlace K7, realVal m' v ≤
              ∏ v : InfinitePlace K7, (2 * realVal m0' v) := by
            refine Finset.prod_le_prod₀
              (fun v _ => (kShiftedBoxM_realVal_pos hS1 hδ2 hgp hm'S v).le) (fun v _ => ?_)
            have hb := (Finset.mem_filter.1 hm').2 v
            calc realVal m' v ≤ mLo S δ g * R ^ (j v + 1) := hb.2.le
              _ = R * (mLo S δ g * R ^ (j v)) := by rw [pow_succ]; ring
              _ ≤ 2 * realVal m0' v :=
                  mul_le_mul hR2 (hm0'_box v).1 (by have := mLo_pos (δ := δ) hSpos hg0; positivity) (by norm_num)
          rw [Finset.prod_mul_distrib, prod_const_infinitePlace] at hprod
          linarith
        have hgm_le : (CMGold.nrm g : ℝ) * (CMGold.nrm m' : ℝ) ≤ 8 * (CMGold.nrm m0 : ℝ) := by
          dsimp only [m0]; rw [CMGold.nrm_mul]; push_cast; nlinarith
        calc ‖α (g * m')‖ * (1 / (CMGold.nrm m0 : ℝ))
            = 8 * (‖α (g * m')‖ / (8 * (CMGold.nrm m0 : ℝ))) := by ring
          _ ≤ 8 * (‖α (g * m')‖ / ((CMGold.nrm g : ℝ) * (CMGold.nrm m' : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hGpos hm'pos) hgm_le)
                (by norm_num)
      calc ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
            ‖∑ k' ∈ kBoxK L U S δ g 1 R j, β k' * CMGold.qCharEval χ k'‖
          ≤ ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
            (C_sw * (S ^ 3 / (CMGold.nrm m0 : ℝ)) / (Real.log S) ^ E) :=
            mul_le_mul_of_nonneg_left hK_sw (norm_nonneg _)
        _ = (C_sw * (S ^ 3 / (Real.log S) ^ E)) *
            (‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
              (1 / (CMGold.nrm m0 : ℝ))) := by ring
        _ ≤ (C_sw * (S ^ 3 / (Real.log S) ^ E)) *
            (8 * ∑ m' ∈ kBoxM S δ g R j, ‖α (g * m')‖ / ((CMGold.nrm g : ℝ) * (CMGold.nrm m' : ℝ))) :=
            mul_le_mul_of_nonneg_left hM_le (by positivity)
        _ = _ := by ring
    have hdisj : Set.PairwiseDisjoint (gridIdx J : Set (InfinitePlace K7 → ℕ))
        (fun j => kBoxM S δ g R j) := fun j1 _ j2 _ hne => kBoxM_disjoint hSpos hg0 hR1 hne
    have hbiUnion_sub : (gridIdx J).biUnion (fun j => kBoxM S δ g R j) ⊆ kShiftedBoxM S δ g := by
      intro m' hm'
      rcases Finset.mem_biUnion.1 hm' with ⟨_, _, hmj⟩
      exact (Finset.mem_filter.1 hmj).1
    have hsum_m' : ∑ m' ∈ kShiftedBoxM S δ g,
          ‖α (g * m')‖ / ((CMGold.nrm g : ℝ) * (CMGold.nrm m' : ℝ)) ≤
        C_α * ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * (12 * kBallConst * (Real.log S + 1)) ^ 2 := by
      have h1 : ∑ m' ∈ kShiftedBoxM S δ g,
            ‖α (g * m')‖ / ((CMGold.nrm g : ℝ) * (CMGold.nrm m' : ℝ)) ≤
          C_α * ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) *
            ∑ m' ∈ kShiftedBoxM S δ g, (kTau (primary m') : ℝ) / (CMGold.nrm (primary m') : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m' hm' => ?_
        have hm'_ne : m' ≠ 0 := kShiftedBoxM_ne_zero hS1 hδ2 hg0 hm'
        rw [kTau_primary, nrm_primary]
        have htm : (kTau (g * m') : ℝ) ≤ (kTau g : ℝ) * (kTau m' : ℝ) := by
          exact_mod_cast kTau_mul_le hg0 hm'_ne
        calc ‖α (g * m')‖ / ((CMGold.nrm g : ℝ) * (CMGold.nrm m' : ℝ))
            ≤ (C_α * (kTau (g * m') : ℝ)) / ((CMGold.nrm g : ℝ) * (CMGold.nrm m' : ℝ)) :=
              div_le_div_of_nonneg_right (hα _) (by positivity)
          _ ≤ (C_α * ((kTau g : ℝ) * (kTau m' : ℝ))) / ((CMGold.nrm g : ℝ) * (CMGold.nrm m' : ℝ)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htm (by linarith)) (by positivity)
          _ = C_α * ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * ((kTau m' : ℝ) / (CMGold.nrm m' : ℝ)) := by ring
      refine h1.trans ?_
      let N_S := ⌊S ^ 3⌋₊
      have hNS1 : 1 ≤ N_S := Nat.le_floor (by norm_num; exact one_le_pow₀ hS1)
      have hmaps : ∀ m' ∈ kShiftedBoxM S δ g, primary m' ∈ kPrimaryBall N_S := by
        intro m' hm'
        have hm'_ne : m' ≠ 0 := kShiftedBoxM_ne_zero hS1 hδ2 hg0 hm'
        have hspec := (mem_kShiftedBoxM hS1 hδ2 hg0).1 hm'
        refine mem_kPrimaryBall.2 ⟨isPrimary_primary hm'_ne, ?_⟩
        rw [nrm_primary]
        refine Nat.le_floor ?_
        have hG1 : (1 : ℝ) ≤ (CMGold.nrm g : ℝ) := by exact_mod_cast (nrm_pos_iff g).2 hg0
        have hm'_le : (CMGold.nrm m' : ℝ) ≤ (CMGold.nrm (g * m') : ℝ) := by
          rw [CMGold.nrm_mul]; push_cast; nlinarith [show (0 : ℝ) ≤ (CMGold.nrm m' : ℝ) from Nat.cast_nonneg _]
        have hS3 : S ^ (3 * (1 - δ)) ≤ S ^ 3 := by
          rw [← Real.rpow_natCast S 3]
          exact Real.rpow_le_rpow_of_exponent_le hS1 (by push_cast; linarith)
        exact hm'_le.trans (hspec.2.2.trans hS3)
      have hsum_le := sum_le_sum_of_injOn_nonneg primary hmaps
        (primary_injOn_kShiftedBoxM hS1 hδ2 hg0) (fun _ _ => by positivity)
        (f := fun z => (kTau z : ℝ) / (CMGold.nrm z : ℝ))
      have hmom := sum_kTau_pow_div_nrm_le 1 hNS1
      simp only [pow_one] at hmom
      have hlogNS : Real.log (N_S : ℝ) + 1 ≤ 3 * (Real.log S + 1) := by
        have hNSpos : (0 : ℝ) < (N_S : ℝ) := by exact_mod_cast hNS1
        have hNSle : (N_S : ℝ) ≤ S ^ 3 := Nat.floor_le (by positivity)
        have hlg := Real.log_le_log hNSpos hNSle
        rw [Real.log_pow] at hlg; push_cast at hlg; linarith
      have hbase_nn : 0 ≤ 2 * kBallConst * (Real.log (N_S : ℝ) + 1) := by
        have := kBallConst_pos
        have : (1 : ℝ) ≤ (N_S : ℝ) := by exact_mod_cast hNS1
        have := Real.log_nonneg this
        positivity
      have hbase_le : 2 * kBallConst * (Real.log (N_S : ℝ) + 1) ≤ 12 * kBallConst * (Real.log S + 1) := by
        have := kBallConst_pos; nlinarith
      exact mul_le_mul_of_nonneg_left
        (hsum_le.trans (hmom.trans (pow_le_pow_left₀ hbase_nn hbase_le 2))) (by positivity)
    calc ∑ j ∈ gridIdx J,
          ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
          ‖∑ k' ∈ kBoxK L U S δ g 1 R j, β (1 * k') * CMGold.qCharEval χ k'‖
        ≤ ∑ j ∈ gridIdx J,
            (8 * C_sw * (S ^ 3 / (Real.log S) ^ E)) *
              ∑ m' ∈ kBoxM S δ g R j, ‖α (g * m')‖ / ((CMGold.nrm g : ℝ) * (CMGold.nrm m' : ℝ)) :=
          Finset.sum_le_sum hper_j
      _ = (8 * C_sw * (S ^ 3 / (Real.log S) ^ E)) *
          ∑ m' ∈ (gridIdx J).biUnion (fun j => kBoxM S δ g R j),
            ‖α (g * m')‖ / ((CMGold.nrm g : ℝ) * (CMGold.nrm m' : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_biUnion hdisj]
      _ ≤ (8 * C_sw * (S ^ 3 / (Real.log S) ^ E)) *
          ∑ m' ∈ kShiftedBoxM S δ g,
            ‖α (g * m')‖ / ((CMGold.nrm g : ℝ) * (CMGold.nrm m' : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hbiUnion_sub fun _ _ _ => by positivity)
            (by positivity)
      _ ≤ (8 * C_sw * (S ^ 3 / (Real.log S) ^ E)) *
          (C_α * ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * (12 * kBallConst * (Real.log S + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_m' (by positivity)
      _ = _ := by ring
  have hc_sum := small_cond_sum_c_bound
    (8 * (12 * kBallConst) ^ 2 * C_α * C_sw * (Real.log S + 1) ^ 2 *
      ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * (S ^ 3 / (Real.log S) ^ E))
    (by have := kBallConst_pos; positivity)
    (fun c χ => ∑ j ∈ gridIdx J,
      ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
      ‖∑ k' ∈ kBoxK L U S δ g 1 R j, β (1 * k') * CMGold.qCharEval χ k'‖)
    hM_bound (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Q / CMGold.nrm (kPrimaryLcm g 1))
  calc (1 / (kPhi (kPrimaryLcm g 1) : ℝ)) * _
      ≤ 1 * (kBallConst * (L₀ : ℝ) *
          (8 * (12 * kBallConst) ^ 2 * C_α * C_sw * (Real.log S + 1) ^ 2 *
            ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * (S ^ 3 / (Real.log S) ^ E))) :=
        mul_le_mul hinv_phi1 hc_sum
          (Finset.sum_nonneg fun c _ => mul_nonneg (by positivity) (by
            split_ifs
            · exact le_rfl
            · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                mul_nonneg (norm_nonneg _) (norm_nonneg _)))
          zero_le_one
    _ = _ := by ring

private lemma separated_small_cond_hne1 {L U : InfinitePlace K7 → ℝ}
    {S δ c_lo c_hi C_α C_β Δ : ℝ}
    (hS : 2 ≤ S) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hlo : 0 < c_lo) (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β)
    (hΔ : 0 < Δ)
    (hLU : ∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ (3 / 2 : ℝ) * L v ∧ U v ≤ c_hi * S)
    {Q L₀ : ℕ}
    {α β : 𝓞 K7 → ℂ}
    (hα : ∀ m, ‖α m‖ ≤ C_α * (kTau m : ℝ))
    (hβ : ∀ k, ‖β k‖ ≤ C_β * (Real.log S + 1))
    (hβ_prime : ∀ k, β k ≠ 0 → Prime k)
    (J : ℕ) {g h : 𝓞 K7} (hgB : g ∈ kPrimaryBall Q) (hhB : h ∈ kPrimaryBall Q) (hh_ne1 : h ≠ 1) :
    let R := 1 + Δ
    (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
      ∑ c ∈ (kPrimaryBall (Q / CMGold.nrm (kPrimaryLcm g h))).filter
          (fun c => 1 < CMGold.nrm c ∧ CMGold.nrm c ≤ L₀),
        (1 / (kPhi c : ℝ)) *
          (if hc : c = 0 then 0 else
            letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
            ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
              ∑ j ∈ gridIdx J,
                ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
                ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖) ≤
    kBallConst * (12 * kBallConst) ^ 2 * C_α * C_β * (L₀ : ℝ) * (Real.log S + 1) ^ 3 *
      ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * (1 / (kPhi h : ℝ)) * S ^ (3 * (1 - δ)) := by
  intro R
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hSpos : 0 < S := by linarith
  have hR1 : 1 < R := by dsimp only [R]; linarith
  have hL1 : (1 : ℝ) ≤ Real.log S + 1 := by linarith [Real.log_nonneg hS1]
  have hgp : IsPrimary g := (mem_kPrimaryBall.1 hgB).1
  have hhp : IsPrimary h := (mem_kPrimaryBall.1 hhB).1
  have hg0 : g ≠ 0 := isPrimary_ne_zero hgp
  have hh0 : h ≠ 0 := isPrimary_ne_zero hhp
  have hGpos : (0 : ℝ) < (CMGold.nrm g : ℝ) := by exact_mod_cast (nrm_pos_iff g).2 hg0
  have hl0 : kPrimaryLcm g h ≠ 0 := kPrimaryLcm_ne_zero hg0 hh0
  have hnot_u : ¬ IsUnit h := fun hu =>
    hh_ne1 ((primary_eq_self hhp).symm.trans (primary_eq_one_iff_isUnit.2 hu))
  have hinv_phi_h : 1 / (kPhi (kPrimaryLcm g h) : ℝ) ≤ 1 / (kPhi h : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast kPhi_pos hh0)
      (by exact_mod_cast kPhi_le_of_dvd hl0 (dvd_kPrimaryLcm_right hh0))
  have hM_bound : ∀ c ∈ (kPrimaryBall L₀).filter (fun c => 1 < CMGold.nrm c),
      ∀ χ : CMGold.QChar c, CMGold.qIsPrimitive χ →
      ∑ j ∈ gridIdx J,
        ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
        ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖ ≤
      (12 * kBallConst) ^ 2 * C_α * C_β * (Real.log S + 1) ^ 3 *
        ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * S ^ (3 * (1 - δ)) := by
    intro c hc χ _
    have hc0 : c ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 (Finset.mem_filter.1 hc).1).1
    have hK_le : ∀ j ∈ gridIdx J,
        ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖ ≤
        C_β * (Real.log S + 1) := by
      intro j _
      let F := (kBoxK L U S δ g h R j).filter (fun k' => β (h * k') ≠ 0)
      have hF_eq : ∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k' =
          ∑ k' ∈ F, β (h * k') * CMGold.qCharEval χ k' := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k' _ => ?_
        by_cases h0 : β (h * k') = 0
        · simp [h0]
        · simp [h0]
      rw [hF_eq]
      have hF_card : F.card ≤ 1 := by
        refine Finset.card_le_one.2 fun k1 hk1 k2 hk2 => ?_
        have hp1 : Prime (h * k1) := hβ_prime _ (Finset.mem_filter.1 hk1).2
        have hp2 : Prime (h * k2) := hβ_prime _ (Finset.mem_filter.1 hk2).2
        have hu1 : IsUnit k1 := (hp1.irreducible.isUnit_or_isUnit rfl).resolve_left hnot_u
        have hu2 : IsUnit k2 := (hp2.irreducible.isUnit_or_isUnit rfl).resolve_left hnot_u
        have hspan : CMGold.spanI k1 = CMGold.spanI k2 := by
          rw [CMGold.spanI, CMGold.spanI,
            Ideal.span_singleton_eq_top.2 hu1, Ideal.span_singleton_eq_top.2 hu2]
        have hLo_pos : ∀ v, 0 < kBoxKLo L S δ g h R j v := fun v => by
          unfold kBoxKLo
          have hLv : 0 < L v := lt_of_lt_of_le (mul_pos hlo hSpos) (hLU v).1
          have hgv := realVal_pos_of_isPrimary hgp v
          have hhv := realVal_pos_of_isPrimary hhp v
          have hmLo := mLo_pos (δ := δ) hSpos hg0
          positivity
        have hHi_lt2 : ∀ v, kBoxKHi U S δ g h R j v < 2 * kBoxKLo L S δ g h R j v := fun v => by
          unfold kBoxKHi kBoxKLo
          rw [pow_succ]
          have hLv : 0 < L v := lt_of_lt_of_le (mul_pos hlo hSpos) (hLU v).1
          have hUv : 0 < U v := hLv.trans_le (hLU v).2.1
          have hgv := realVal_pos_of_isPrimary hgp v
          have hhv := realVal_pos_of_isPrimary hhp v
          have hd1 : 0 < realVal g v * (mLo S δ g * R ^ (j v)) * realVal h v := by
            have := mLo_pos (δ := δ) hSpos hg0; positivity
          have h1 : U v / (realVal g v * (mLo S δ g * (R ^ (j v) * R)) * realVal h v) ≤
              U v / (realVal g v * (mLo S δ g * R ^ (j v)) * realVal h v) := by
            refine div_le_div_of_nonneg_left hUv.le hd1 ?_
            have hRge1 : 1 ≤ R := hR1.le
            have hpow_pos : 0 < R ^ (j v) := pow_pos (by linarith) _
            nlinarith [mul_pos (mul_pos hgv hhv) (mLo_pos (δ := δ) hSpos hg0)]
          have h2 : U v / (realVal g v * (mLo S δ g * R ^ (j v)) * realVal h v) <
              2 * (L v / (realVal g v * (mLo S δ g * R ^ (j v)) * realVal h v)) := by
            rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hd1]
            linarith [(hLU v).2.2.1]
          exact h1.trans_lt h2
        exact spanI_injOn_embBox hLo_pos hHi_lt2
          (Finset.mem_filter.1 hk1).1 (Finset.mem_filter.1 hk2).1 hspan
      calc ‖∑ k' ∈ F, β (h * k') * CMGold.qCharEval χ k'‖
          ≤ ∑ k' ∈ F, ‖β (h * k') * CMGold.qCharEval χ k'‖ := norm_sum_le _ _
        _ ≤ ∑ _k' ∈ F, (C_β * (Real.log S + 1)) := by
            refine Finset.sum_le_sum fun k' _ => ?_
            rw [norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _)
              (CMGold.norm_qCharEval_le_one hc0 χ k')).trans (hβ _)
        _ = (F.card : ℝ) * (C_β * (Real.log S + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (C_β * (Real.log S + 1)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hF_card) (by positivity)
        _ = C_β * (Real.log S + 1) := one_mul _
    have hdisj : Set.PairwiseDisjoint (gridIdx J : Set (InfinitePlace K7 → ℕ))
        (fun j => kBoxM S δ g R j) := fun j1 _ j2 _ hne => kBoxM_disjoint hSpos hg0 hR1 hne
    have hbiUnion_sub : (gridIdx J).biUnion (fun j => kBoxM S δ g R j) ⊆ kShiftedBoxM S δ g := by
      intro m' hm'
      rcases Finset.mem_biUnion.1 hm' with ⟨_, _, hmj⟩
      exact (Finset.mem_filter.1 hmj).1
    have hsum_m' : ∑ m' ∈ kShiftedBoxM S δ g, ‖α (g * m')‖ ≤
        C_α * ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * S ^ (3 * (1 - δ)) *
          (12 * kBallConst * (Real.log S + 1)) ^ 2 := by
      by_cases hSemp : kShiftedBoxM S δ g = ∅
      · rw [hSemp, Finset.sum_empty]; have := kBallConst_pos; positivity
      obtain ⟨m1', hm1'⟩ := Finset.nonempty_iff_ne_empty.2 hSemp
      have hm1_spec := (mem_kShiftedBoxM hS1 hδ2 hg0).1 hm1'
      have hG_le : (CMGold.nrm g : ℝ) ≤ S ^ (3 * (1 - δ)) := by
        have hm1_ne : m1' ≠ 0 := kShiftedBoxM_ne_zero hS1 hδ2 hg0 hm1'
        have hm1_ge1 : (1 : ℝ) ≤ (CMGold.nrm m1' : ℝ) := by exact_mod_cast (nrm_pos_iff m1').2 hm1_ne
        have : (CMGold.nrm g : ℝ) ≤ (CMGold.nrm (g * m1') : ℝ) := by
          rw [CMGold.nrm_mul]; push_cast; nlinarith
        exact this.trans hm1_spec.2.2
      let N_g := ⌊S ^ (3 * (1 - δ)) / (CMGold.nrm g : ℝ)⌋₊
      have hNg1 : 1 ≤ N_g := Nat.le_floor ((one_le_div hGpos).2 hG_le)
      have h1 : ∑ m' ∈ kShiftedBoxM S δ g, ‖α (g * m')‖ ≤
          C_α * (kTau g : ℝ) * ∑ m' ∈ kShiftedBoxM S δ g, (kTau (primary m') : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m' hm' => ?_
        have hm'_ne : m' ≠ 0 := kShiftedBoxM_ne_zero hS1 hδ2 hg0 hm'
        rw [kTau_primary]
        have htm : (kTau (g * m') : ℝ) ≤ (kTau g : ℝ) * (kTau m' : ℝ) := by
          exact_mod_cast kTau_mul_le hg0 hm'_ne
        exact (hα _).trans ((mul_le_mul_of_nonneg_left htm (by linarith)).trans_eq (by ring))
      have hmaps : ∀ m' ∈ kShiftedBoxM S δ g, primary m' ∈ kPrimaryBall N_g := by
        intro m' hm'
        have hm'_ne : m' ≠ 0 := kShiftedBoxM_ne_zero hS1 hδ2 hg0 hm'
        have hspec := (mem_kShiftedBoxM hS1 hδ2 hg0).1 hm'
        refine mem_kPrimaryBall.2 ⟨isPrimary_primary hm'_ne, ?_⟩
        rw [nrm_primary]
        refine Nat.le_floor ((le_div_iff₀ hGpos).2 ?_)
        have : (CMGold.nrm m' : ℝ) * (CMGold.nrm g : ℝ) = (CMGold.nrm (g * m') : ℝ) := by
          rw [CMGold.nrm_mul]; push_cast; ring
        rw [this]; exact hspec.2.2
      have hsum_le := sum_le_sum_of_injOn_nonneg primary hmaps
        (primary_injOn_kShiftedBoxM hS1 hδ2 hg0) (fun _ _ => by positivity)
        (f := fun z => (kTau z : ℝ))
      have hmom := sum_kTau_pow_le 1 hNg1
      simp only [pow_one] at hmom
      have hNg_le : (N_g : ℝ) ≤ S ^ (3 * (1 - δ)) / (CMGold.nrm g : ℝ) :=
        Nat.floor_le (by positivity)
      have hNg_le_S3 : (N_g : ℝ) ≤ S ^ 3 := by
        have hG1 : (1 : ℝ) ≤ (CMGold.nrm g : ℝ) := by exact_mod_cast (nrm_pos_iff g).2 hg0
        have hS3 : S ^ (3 * (1 - δ)) ≤ S ^ 3 := by
          rw [← Real.rpow_natCast S 3]
          exact Real.rpow_le_rpow_of_exponent_le hS1 (by push_cast; linarith)
        exact hNg_le.trans ((div_le_self (by positivity) hG1).trans hS3)
      have hlogNg : Real.log (N_g : ℝ) + 1 ≤ 3 * (Real.log S + 1) := by
        have hNgpos : (0 : ℝ) < (N_g : ℝ) := by exact_mod_cast hNg1
        have hlg := Real.log_le_log hNgpos hNg_le_S3
        rw [Real.log_pow] at hlg; push_cast at hlg; linarith
      have hbase_nn : 0 ≤ 2 * kBallConst * (Real.log (N_g : ℝ) + 1) := by
        have := kBallConst_pos
        have : (1 : ℝ) ≤ (N_g : ℝ) := by exact_mod_cast hNg1
        have := Real.log_nonneg this
        positivity
      have hbase_le : 2 * kBallConst * (Real.log (N_g : ℝ) + 1) ≤ 12 * kBallConst * (Real.log S + 1) := by
        have := kBallConst_pos; nlinarith
      calc ∑ m' ∈ kShiftedBoxM S δ g, ‖α (g * m')‖
          ≤ C_α * (kTau g : ℝ) * ((N_g : ℝ) * (2 * kBallConst * (Real.log (N_g : ℝ) + 1)) ^ 2) :=
            h1.trans (mul_le_mul_of_nonneg_left (hsum_le.trans hmom) (by positivity))
        _ ≤ C_α * (kTau g : ℝ) *
            ((S ^ (3 * (1 - δ)) / (CMGold.nrm g : ℝ)) * (12 * kBallConst * (Real.log S + 1)) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hNg_le (pow_le_pow_left₀ hbase_nn hbase_le 2) (sq_nonneg _) (by positivity))
              (by positivity)
        _ = _ := by ring
    calc ∑ j ∈ gridIdx J,
          ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
          ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖
        ≤ ∑ j ∈ gridIdx J,
            (∑ m' ∈ kBoxM S δ g R j, ‖α (g * m')‖) * (C_β * (Real.log S + 1)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have htri : ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ ≤
              ∑ m' ∈ kBoxM S δ g R j, ‖α (g * m')‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m' _ => ?_)
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) (CMGold.norm_qCharEval_le_one hc0 χ m')
          exact mul_le_mul htri (hK_le j hj) (norm_nonneg _)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ = (∑ m' ∈ (gridIdx J).biUnion (fun j => kBoxM S δ g R j), ‖α (g * m')‖) *
          (C_β * (Real.log S + 1)) := by
          rw [← Finset.sum_mul, Finset.sum_biUnion hdisj]
      _ ≤ (∑ m' ∈ kShiftedBoxM S δ g, ‖α (g * m')‖) * (C_β * (Real.log S + 1)) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg hbiUnion_sub fun _ _ _ => norm_nonneg _)
            (by positivity)
      _ ≤ (C_α * ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * S ^ (3 * (1 - δ)) *
            (12 * kBallConst * (Real.log S + 1)) ^ 2) * (C_β * (Real.log S + 1)) :=
          mul_le_mul_of_nonneg_right hsum_m' (by positivity)
      _ = _ := by ring
  have hc_sum := small_cond_sum_c_bound
    ((12 * kBallConst) ^ 2 * C_α * C_β * (Real.log S + 1) ^ 3 *
      ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * S ^ (3 * (1 - δ)))
    (by have := kBallConst_pos; positivity)
    (fun c χ => ∑ j ∈ gridIdx J,
      ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
      ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖)
    hM_bound (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Q / CMGold.nrm (kPrimaryLcm g h))
  calc (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * _
      ≤ (1 / (kPhi h : ℝ)) * (kBallConst * (L₀ : ℝ) *
          ((12 * kBallConst) ^ 2 * C_α * C_β * (Real.log S + 1) ^ 3 *
            ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * S ^ (3 * (1 - δ)))) :=
        mul_le_mul hinv_phi_h hc_sum
          (Finset.sum_nonneg fun c _ => mul_nonneg (by positivity) (by
            split_ifs
            · exact le_rfl
            · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                mul_nonneg (norm_nonneg _) (norm_nonneg _)))
          (by have := kBallConst_pos; positivity)
    _ = _ := by ring

lemma separated_small_cond_bound {L U : InfinitePlace K7 → ℝ}
    {S δ c_lo c_hi C_α C_β C_sw B E Δ : ℝ}
    (hS : 2 ≤ S) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi) (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β) (hCsw : 1 ≤ C_sw)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hLU : ∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ (3 / 2 : ℝ) * L v ∧ U v ≤ c_hi * S)
    {Q L₀ : ℕ} (hQ : 1 ≤ Q) (_hL₀ : 1 ≤ L₀) (hQS : (Q : ℝ) ≤ S ^ 3)
    (hL₀_le : (L₀ : ℝ) ≤ (Real.log S) ^ B)
    {α β : 𝓞 K7 → ℂ}
    (hα : ∀ m, ‖α m‖ ≤ C_α * (kTau m : ℝ))
    (hβ : ∀ k, ‖β k‖ ≤ C_β * (Real.log S + 1))
    (hβ_prime : ∀ k, β k ≠ 0 → Prime k)
    (hsw : ∀ S' : ℝ, S ^ δ ≤ S' → S' ≤ S → ∀ L' U' : InfinitePlace K7 → ℝ,
      (∀ v, c_lo / (2 * cmax7) * S' ≤ L' v ∧ L' v ≤ U' v ∧ U' v < 2 * L' v ∧
        U' v ≤ (2 * c_hi / cmin7) * S') →
      ∀ c : 𝓞 K7, c ≠ 0 → (CMGold.nrm c : ℝ) ≤ (Real.log S) ^ B →
      ∀ χ : CMGold.QChar c, χ ≠ 1 →
        ‖∑ k ∈ embBox L' U', β k * CMGold.qCharEval χ k‖ ≤ C_sw * S' ^ 3 / (Real.log S) ^ E)
    (J : ℕ) :
    let R := 1 + Δ
    let C_sm := 10 * kBallConst * (12 * kBallConst) ^ 6
    ∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q,
      (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
        ∑ c ∈ (kPrimaryBall (Q / CMGold.nrm (kPrimaryLcm g h))).filter
            (fun c => 1 < CMGold.nrm c ∧ CMGold.nrm c ≤ L₀),
          (1 / (kPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
              ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                ∑ j ∈ gridIdx J,
                  ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
                  ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖) ≤
    C_sm * C_α * (C_sw + C_β) * (L₀ : ℝ) * (Real.log S + 1) ^ 7 *
      (S ^ 3 / (Real.log S) ^ E + S ^ (3 * (1 - δ))) := by
  intro R C_sm
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hSpos : 0 < S := by linarith
  have hR1 : 1 < R := by dsimp only [R]; linarith
  have hR2 : R ≤ 2 := by dsimp only [R]; linarith
  have hL1 : (1 : ℝ) ≤ Real.log S + 1 := by linarith [Real.log_nonneg hS1]
  have hlogS_pos : 0 < Real.log S := Real.log_pos (by linarith)
  have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ 3 * (Real.log S + 1) := by
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    have hlog := Real.log_le_log hQpos hQS
    rw [Real.log_pow] at hlog; push_cast at hlog; linarith
  -- Sum over `c` and primitive `χ` is bounded by `(kPrimaryBall L₀).card ≤ kBallConst * L₀`
  have hper_g_h1 := fun (g : 𝓞 K7) (hgB : g ∈ kPrimaryBall Q) =>
    separated_small_cond_h1 hS hδ hδ2 hlo hhi hCα hCsw hΔ hΔ1 hLU hL₀_le hα hsw J hgB
  have hper_gh_ne1 := fun (g : 𝓞 K7) (hgB : g ∈ kPrimaryBall Q) (h : 𝓞 K7)
      (hhB : h ∈ kPrimaryBall Q) (hh_ne1 : h ≠ 1) =>
    separated_small_cond_hne1 (L₀ := L₀) hS hδ hδ2 hlo hCα hCβ hΔ hLU hα hβ hβ_prime J hgB hhB hh_ne1
  -- Combine `h = 1` and `h ≠ 1` and sum over `g, h ∈ kPrimaryBall Q`
  have h1_mem : (1 : 𝓞 K7) ∈ kPrimaryBall Q :=
    mem_kPrimaryBall.2 ⟨isPrimary_one, by rw [nrm_one]; exact hQ⟩
  have hsum_g_tau : ∑ g ∈ kPrimaryBall Q, (kTau g : ℝ) / (CMGold.nrm g : ℝ) ≤
      (12 * kBallConst * (Real.log S + 1)) ^ 2 := by
    have h1 := sum_kTau_pow_div_nrm_le 1 hQ
    simp only [pow_one] at h1
    have hbase : 2 * kBallConst * (Real.log (Q : ℝ) + 1) ≤ 12 * kBallConst * (Real.log S + 1) := by
      have := kBallConst_pos; nlinarith
    have hnn : 0 ≤ 2 * kBallConst * (Real.log (Q : ℝ) + 1) := by
      have := kBallConst_pos
      have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
      have := Real.log_nonneg this
      positivity
    exact h1.trans (pow_le_pow_left₀ hnn hbase 2)
  have hsum_h_phi : ∑ h ∈ kPrimaryBall Q, (1 : ℝ) / (kPhi h : ℝ) ≤
      (12 * kBallConst * (Real.log S + 1)) ^ 2 := by
    have h1 := sum_inv_kPhi_le hQ
    have hbase : 2 * kBallConst * (Real.log (Q : ℝ) + 1) ≤ 12 * kBallConst * (Real.log S + 1) := by
      have := kBallConst_pos; nlinarith
    have hnn : 0 ≤ 2 * kBallConst * (Real.log (Q : ℝ) + 1) := by
      have := kBallConst_pos
      have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
      have := Real.log_nonneg this
      positivity
    exact h1.trans (pow_le_pow_left₀ hnn hbase 2)
  have hsplit_h : ∀ g ∈ kPrimaryBall Q,
      ∑ h ∈ kPrimaryBall Q,
        (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
          ∑ c ∈ (kPrimaryBall (Q / CMGold.nrm (kPrimaryLcm g h))).filter
              (fun c => 1 < CMGold.nrm c ∧ CMGold.nrm c ≤ L₀),
            (1 / (kPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
                ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                  ∑ j ∈ gridIdx J,
                    ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
                    ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖) ≤
      8 * kBallConst * (12 * kBallConst) ^ 2 * C_α * C_sw * (L₀ : ℝ) * (Real.log S + 1) ^ 2 *
        ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * (S ^ 3 / (Real.log S) ^ E) +
      kBallConst * (12 * kBallConst) ^ 4 * C_α * C_β * (L₀ : ℝ) * (Real.log S + 1) ^ 5 *
        ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * S ^ (3 * (1 - δ)) := by
    intro g hgB
    rw [← Finset.add_sum_erase _ _ h1_mem]
    refine add_le_add (hper_g_h1 g hgB) ?_
    calc ∑ h ∈ (kPrimaryBall Q).erase 1, _
        ≤ ∑ h ∈ (kPrimaryBall Q).erase 1,
            (kBallConst * (12 * kBallConst) ^ 2 * C_α * C_β * (L₀ : ℝ) * (Real.log S + 1) ^ 3 *
              ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * (1 / (kPhi h : ℝ)) * S ^ (3 * (1 - δ))) :=
          Finset.sum_le_sum fun h hh =>
            hper_gh_ne1 g hgB h (Finset.mem_of_mem_erase hh) (Finset.ne_of_mem_erase hh)
      _ ≤ ∑ h ∈ kPrimaryBall Q,
            (kBallConst * (12 * kBallConst) ^ 2 * C_α * C_β * (L₀ : ℝ) * (Real.log S + 1) ^ 3 *
              ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * (1 / (kPhi h : ℝ)) * S ^ (3 * (1 - δ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => by have := kBallConst_pos; positivity)
      _ = (kBallConst * (12 * kBallConst) ^ 2 * C_α * C_β * (L₀ : ℝ) * (Real.log S + 1) ^ 3 *
            ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * S ^ (3 * (1 - δ))) *
          ∑ h ∈ kPrimaryBall Q, (1 : ℝ) / (kPhi h : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
      _ ≤ (kBallConst * (12 * kBallConst) ^ 2 * C_α * C_β * (L₀ : ℝ) * (Real.log S + 1) ^ 3 *
            ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * S ^ (3 * (1 - δ))) *
          (12 * kBallConst * (Real.log S + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_h_phi (by have := kBallConst_pos; positivity)
      _ = _ := by ring
  calc ∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q,
        (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
          ∑ c ∈ (kPrimaryBall (Q / CMGold.nrm (kPrimaryLcm g h))).filter
              (fun c => 1 < CMGold.nrm c ∧ CMGold.nrm c ≤ L₀),
            (1 / (kPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
                ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                  ∑ j ∈ gridIdx J,
                    ‖∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m'‖ *
                    ‖∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k'‖)
      ≤ ∑ g ∈ kPrimaryBall Q,
          (8 * kBallConst * (12 * kBallConst) ^ 2 * C_α * C_sw * (L₀ : ℝ) * (Real.log S + 1) ^ 2 *
            ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * (S ^ 3 / (Real.log S) ^ E) +
          kBallConst * (12 * kBallConst) ^ 4 * C_α * C_β * (L₀ : ℝ) * (Real.log S + 1) ^ 5 *
            ((kTau g : ℝ) / (CMGold.nrm g : ℝ)) * S ^ (3 * (1 - δ))) :=
        Finset.sum_le_sum hsplit_h
    _ = (8 * kBallConst * (12 * kBallConst) ^ 2 * C_α * C_sw * (L₀ : ℝ) * (Real.log S + 1) ^ 2 *
          (S ^ 3 / (Real.log S) ^ E) +
        kBallConst * (12 * kBallConst) ^ 4 * C_α * C_β * (L₀ : ℝ) * (Real.log S + 1) ^ 5 *
          S ^ (3 * (1 - δ))) *
        ∑ g ∈ kPrimaryBall Q, (kTau g : ℝ) / (CMGold.nrm g : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
    _ ≤ (8 * kBallConst * (12 * kBallConst) ^ 2 * C_α * C_sw * (L₀ : ℝ) * (Real.log S + 1) ^ 2 *
          (S ^ 3 / (Real.log S) ^ E) +
        kBallConst * (12 * kBallConst) ^ 4 * C_α * C_β * (L₀ : ℝ) * (Real.log S + 1) ^ 5 *
          S ^ (3 * (1 - δ))) *
        (12 * kBallConst * (Real.log S + 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_g_tau (by have := kBallConst_pos; positivity)
    _ ≤ C_sm * C_α * (C_sw + C_β) * (L₀ : ℝ) * (Real.log S + 1) ^ 7 *
        (S ^ 3 / (Real.log S) ^ E + S ^ (3 * (1 - δ))) := by
        dsimp only [C_sm]
        have h12_ge1 : (1 : ℝ) ≤ 12 * kBallConst := by linarith [one_le_kBallConst]
        have h12_46 : (12 * kBallConst) ^ 4 ≤ (12 * kBallConst) ^ 6 :=
          pow_le_pow_right₀ h12_ge1 (by norm_num)
        have hL47 : (Real.log S + 1) ^ 4 ≤ (Real.log S + 1) ^ 7 :=
          pow_le_pow_right₀ hL1 (by norm_num)
        have hpart1 : 8 * kBallConst * (12 * kBallConst) ^ 4 * C_α * C_sw * (L₀ : ℝ) *
            (Real.log S + 1) ^ 4 * (S ^ 3 / (Real.log S) ^ E) ≤
            10 * kBallConst * (12 * kBallConst) ^ 6 * C_α * (C_sw + C_β) * (L₀ : ℝ) *
              (Real.log S + 1) ^ 7 * (S ^ 3 / (Real.log S) ^ E) := by
          have h810 : (8 : ℝ) ≤ 10 := by norm_num
          have hsw_le : C_sw ≤ C_sw + C_β := by linarith
          have := kBallConst_pos
          gcongr
        have hpart2 : kBallConst * (12 * kBallConst) ^ 6 * C_α * C_β * (L₀ : ℝ) *
            (Real.log S + 1) ^ 7 * S ^ (3 * (1 - δ)) ≤
            10 * kBallConst * (12 * kBallConst) ^ 6 * C_α * (C_sw + C_β) * (L₀ : ℝ) *
              (Real.log S + 1) ^ 7 * S ^ (3 * (1 - δ)) := by
          have h110 : (1 : ℝ) ≤ 10 := by norm_num
          have hβ_le : C_β ≤ C_sw + C_β := by linarith
          have := kBallConst_pos
          calc kBallConst * (12 * kBallConst) ^ 6 * C_α * C_β * (L₀ : ℝ) *
                (Real.log S + 1) ^ 7 * S ^ (3 * (1 - δ))
              = 1 * kBallConst * (12 * kBallConst) ^ 6 * C_α * C_β * (L₀ : ℝ) *
                (Real.log S + 1) ^ 7 * S ^ (3 * (1 - δ)) := by ring
            _ ≤ 10 * kBallConst * (12 * kBallConst) ^ 6 * C_α * (C_sw + C_β) * (L₀ : ℝ) *
                (Real.log S + 1) ^ 7 * S ^ (3 * (1 - δ)) := by gcongr
        have hsum_eq :
            (8 * kBallConst * (12 * kBallConst) ^ 2 * C_α * C_sw * (L₀ : ℝ) * (Real.log S + 1) ^ 2 *
              (S ^ 3 / (Real.log S) ^ E) +
            kBallConst * (12 * kBallConst) ^ 4 * C_α * C_β * (L₀ : ℝ) * (Real.log S + 1) ^ 5 *
              S ^ (3 * (1 - δ))) *
            (12 * kBallConst * (Real.log S + 1)) ^ 2 =
            8 * kBallConst * (12 * kBallConst) ^ 4 * C_α * C_sw * (L₀ : ℝ) *
              (Real.log S + 1) ^ 4 * (S ^ 3 / (Real.log S) ^ E) +
            kBallConst * (12 * kBallConst) ^ 6 * C_α * C_β * (L₀ : ℝ) *
              (Real.log S + 1) ^ 7 * S ^ (3 * (1 - δ)) := by ring
        rw [hsum_eq]
        linarith

end

end Shanks7
