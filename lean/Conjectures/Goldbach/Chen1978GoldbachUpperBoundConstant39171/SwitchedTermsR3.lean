import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.WeightedInequalities
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.MertensAndRough
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedSieveCore
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedTermsBase
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedTermsAux

open scoped BigOperators Classical
open Finset Filter

namespace Chen1978

/-!
# Evaluation of All Eight `r = 3` Switched Terms (`Ω₃` and `Γ₉..Γ₁₅`)

Proves a single unified master theorem `switched_r3_master_upper` covering all four
interval-ordering shapes `(same12, same23) ∈ Bool × Bool`, and instantiates it for
`Omega3` and `Gamma9..Gamma15` (including the degenerate boundary cases `κ₁ = s'` and `s = κ₃`).
-/

private lemma siftBand_subset_primeBinY {N d : ℕ} {Y a b : ℝ} :
    siftBand N d (Y ^ a) (Y ^ b) ⊆ primeBinY Y a b := by
  intro p hp
  rcases mem_siftBand.mp hp with ⟨hpP, _, _, hlo, hhi⟩
  exact mem_primeBinY_iff.mpr ⟨hpP, hlo, hhi⟩

private lemma r3_arg_ge_rpow_74 (k : ℕ) {b₁ b₂ b₃ : ℝ}
    (_hb1 : 0 ≤ b₁) (_hb2 : 0 ≤ b₂) (hb3_0 : 0 ≤ b₃) (hb3_1 : b₃ ≤ 1)
    (hmin : (7 / 4 : ℝ) * b₂ ≤ 2 - b₁ - b₂ - b₃) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ spec : FactorSpec k N, ∀ d : ℕ,
      sigmaWeight N spec.Vs d ≠ 0 →
      ∀ p₁ p₂ p₃ : ℕ, 1 ≤ p₁ → 1 ≤ p₂ → 1 ≤ p₃ →
        (p₁ : ℝ) < (dBar N d) ^ b₁ → (p₂ : ℝ) < (dBar N d) ^ b₂ → (p₃ : ℝ) < Pmax N spec.Vs b₃ →
        (p₂ : ℝ) ^ (7 / 4 : ℝ) ≤ (N : ℝ) / ((d : ℝ) * ((p₁ * p₂ : ℕ) : ℝ) * (p₃ : ℝ)) := by
  set N₁ : ℕ := max 4 (Nat.ceil ((2 : ℝ) ^ ((k : ℝ) / (2 * δ₀))))
  refine ⟨N₁, le_max_left _ _, fun N hN spec d hd p₁ p₂ p₃ hp1 hp2 hp3 h1 h2 h3 => ?_⟩
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  obtain ⟨hd1, _, _, _, _, _⟩ := sigmaWeight_support hN2 spec.Vs hVpos hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1
  have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp2
  have hp3_pos : (0 : ℝ) < (p₃ : ℝ) := by exact_mod_cast hp3
  have hY_ge1 : 1 ≤ dBar N d := (Wlevel_ge_one k hN1).trans (dBar_ge_W hN2 spec hd)
  have hY_pos : 0 < dBar N d := by linarith
  have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
    have he : Real.exp 1 ≤ (N : ℝ) :=
      le_trans (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4) (by exact_mod_cast hN4)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hΔle2 : Δgrid N ≤ 2 := by
    unfold Δgrid
    have h1' : 1 / (Real.log (N : ℝ)) ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hlogN1
    linarith
  have hΔk_le_Nδ : (Δgrid N) ^ k ≤ (N : ℝ) ^ (2 * δ₀) := by
    have hNge : (2 : ℝ) ^ ((k : ℝ) / (2 * δ₀)) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
    have h2δ : 0 < 2 * δ₀ := by linarith [δ₀_pos]
    have h2k : (2 : ℝ) ^ k ≤ (N : ℝ) ^ (2 * δ₀) := by
      calc (2 : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ)) := (Real.rpow_natCast 2 k).symm
        _ = ((2 : ℝ) ^ ((k : ℝ) / (2 * δ₀))) ^ (2 * δ₀) := by
            rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ h2δ.ne']
        _ ≤ (N : ℝ) ^ (2 * δ₀) := Real.rpow_le_rpow (by positivity) hNge h2δ.le
    exact (pow_le_pow_left₀ (Δgrid_pos hN2).le hΔle2 k).trans h2k
  have hP_hi := (Pmax_bounds_of_support hN2 spec hd hb3_0 hb3_1).2
  have hp3_le : (p₃ : ℝ) ≤ (dBar N d) ^ b₃ * (Δgrid N) ^ k := h3.le.trans hP_hi
  have hprod_le : ((p₁ * p₂ : ℕ) : ℝ) * (p₃ : ℝ) ≤
      (dBar N d) ^ (b₁ + b₂ + b₃) * (Δgrid N) ^ k := by
    rw [Nat.cast_mul]
    have h12 : (p₁ : ℝ) * (p₂ : ℝ) ≤ (dBar N d) ^ b₁ * (dBar N d) ^ b₂ :=
      mul_le_mul h1.le h2.le hp2_pos.le (Real.rpow_nonneg hY_pos.le _)
    have h123 : (p₁ : ℝ) * (p₂ : ℝ) * (p₃ : ℝ) ≤
        ((dBar N d) ^ b₁ * (dBar N d) ^ b₂) * ((dBar N d) ^ b₃ * (Δgrid N) ^ k) :=
      mul_le_mul h12 hp3_le hp3_pos.le (by positivity)
    refine h123.trans_eq ?_
    rw [← mul_assoc, ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]
  have hNd_ge : (dBar N d) ^ (2 : ℝ) * (N : ℝ) ^ (2 * δ₀) ≤ (N : ℝ) / (d : ℝ) := by
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hY_leQ : dBar N d ≤ Qlevel N := div_le_self (Qlevel_pos hN1).le hd_ge1
    have hQ_mul : Qlevel N * (N : ℝ) ^ (2 * δ₀) = (N : ℝ) ^ ((1 / 2 : ℝ) + δ₀) := by
      unfold Qlevel; rw [← Real.rpow_add hNpos]; congr 1; ring
    have hN_eq : (N : ℝ) = Qlevel N * (N : ℝ) ^ ((1 / 2 : ℝ) + δ₀) := by
      unfold Qlevel; rw [← Real.rpow_add hNpos]; norm_num
    have hY2 : (dBar N d) ^ (2 : ℝ) = dBar N d * dBar N d := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    calc (dBar N d) ^ (2 : ℝ) * (N : ℝ) ^ (2 * δ₀)
        = dBar N d * (dBar N d * (N : ℝ) ^ (2 * δ₀)) := by rw [hY2]; ring
      _ ≤ dBar N d * (Qlevel N * (N : ℝ) ^ (2 * δ₀)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hY_leQ (Real.rpow_nonneg hNpos.le _)) hY_pos.le
      _ = (Qlevel N / (d : ℝ)) * (N : ℝ) ^ ((1 / 2 : ℝ) + δ₀) := by rw [hQ_mul]; rfl
      _ = (N : ℝ) / (d : ℝ) := by rw [div_mul_eq_mul_div, ← hN_eq]
  have hden_pos : (0 : ℝ) < (d : ℝ) * ((p₁ * p₂ : ℕ) : ℝ) * (p₃ : ℝ) := by
    rw [Nat.cast_mul]; positivity
  have hY_exp : (dBar N d) ^ ((7 / 4 : ℝ) * b₂) ≤ (dBar N d) ^ (2 - b₁ - b₂ - b₃) :=
    Real.rpow_le_rpow_of_exponent_le hY_ge1 hmin
  have hp2_rpow : (p₂ : ℝ) ^ (7 / 4 : ℝ) ≤ (dBar N d) ^ ((7 / 4 : ℝ) * b₂) := by
    calc (p₂ : ℝ) ^ (7 / 4 : ℝ) ≤ ((dBar N d) ^ b₂) ^ (7 / 4 : ℝ) :=
          Real.rpow_le_rpow hp2_pos.le h2.le (by norm_num)
      _ = (dBar N d) ^ ((7 / 4 : ℝ) * b₂) := by rw [← Real.rpow_mul hY_pos.le, mul_comm]
  refine hp2_rpow.trans (hY_exp.trans ?_)
  rw [le_div_iff₀ hden_pos]
  have hmul_eq : (dBar N d) ^ (2 - b₁ - b₂ - b₃) * ((d : ℝ) * ((p₁ * p₂ : ℕ) : ℝ) * (p₃ : ℝ)) =
      (d : ℝ) * ((dBar N d) ^ (2 - b₁ - b₂ - b₃) * (((p₁ * p₂ : ℕ) : ℝ) * (p₃ : ℝ))) := by ring
  rw [hmul_eq]
  have hstep : (dBar N d) ^ (2 - b₁ - b₂ - b₃) * (((p₁ * p₂ : ℕ) : ℝ) * (p₃ : ℝ)) ≤ (N : ℝ) / (d : ℝ) := by
    calc (dBar N d) ^ (2 - b₁ - b₂ - b₃) * (((p₁ * p₂ : ℕ) : ℝ) * (p₃ : ℝ))
        ≤ (dBar N d) ^ (2 - b₁ - b₂ - b₃) * ((dBar N d) ^ (b₁ + b₂ + b₃) * (Δgrid N) ^ k) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg hY_pos.le _)
      _ = ((dBar N d) ^ (2 - b₁ - b₂ - b₃) * (dBar N d) ^ (b₁ + b₂ + b₃)) * (Δgrid N) ^ k := by ring
      _ = (dBar N d) ^ (2 : ℝ) * (Δgrid N) ^ k := by
          rw [← Real.rpow_add hY_pos]; congr 2; ring
      _ ≤ (dBar N d) ^ (2 : ℝ) * (N : ℝ) ^ (2 * δ₀) :=
          mul_le_mul_of_nonneg_left hΔk_le_Nδ (Real.rpow_nonneg hY_pos.le _)
      _ ≤ (N : ℝ) / (d : ℝ) := hNd_ge
  calc (d : ℝ) * ((dBar N d) ^ (2 - b₁ - b₂ - b₃) * (((p₁ * p₂ : ℕ) : ℝ) * (p₃ : ℝ)))
      ≤ (d : ℝ) * ((N : ℝ) / (d : ℝ)) := mul_le_mul_of_nonneg_left hstep hd_pos.le
    _ = (N : ℝ) := mul_div_cancel₀ _ hd_pos.ne'

private lemma r3_p1_mert_le {N d : ℕ} {Y a₁ b₁ a₂ b₂ ε₁ : ℝ}
    (same12 : Bool) (hY_gt1 : 1 < Y) (ha1 : (1 / 5 : ℝ) ≤ a₁) (h1 : a₁ < b₁)
    (h12 : if same12 then a₁ = a₂ ∧ b₁ = b₂ else b₁ ≤ a₂)
    (hYa1_ge2 : 2 ≤ Y ^ a₁)
    (hmert_err : 2 * (ChenMertens.mertensC + 1) / (a₁ * Real.log Y) ≤ ε₁)
    {p₂ : ℕ} (hp₂ : p₂ ∈ siftBand N d (Y ^ a₂) (Y ^ b₂)) :
    (∑ p₁ ∈ (siftBand N d (Y ^ a₁) (Y ^ b₁)).filter (· < p₂), (1 : ℝ) / (p₁ : ℝ)) ≤
      (if same12 then Real.log ((Real.log (p₂ : ℝ) / Real.log Y) / a₁) else Real.log (b₁ / a₁)) + ε₁ := by
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos hY_gt1
  have hp2P := (mem_siftBand.mp hp₂).1
  have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp2P.pos
  set u₂ := Real.log (p₂ : ℝ) / Real.log Y
  have hu2_mem := log_div_log_mem_Ico_of_mem_primeBinY hY_gt1 (siftBand_subset_primeBinY hp₂)
  split_ifs with hs12
  · rw [hs12] at h12; simp only [↓reduceIte] at h12
    have hsub : (siftBand N d (Y ^ a₁) (Y ^ b₁)).filter (· < p₂) ⊆ primeBinY Y a₁ u₂ := by
      intro p₁ hp₁
      rcases Finset.mem_filter.mp hp₁ with ⟨hp1B, hlt⟩
      rcases mem_siftBand.mp hp1B with ⟨hp1P, _, _, hlo, _⟩
      have hYu2 : Y ^ u₂ = (p₂ : ℝ) := by
        rw [Real.rpow_def_of_pos hY_pos]
        have : Real.log Y * u₂ = Real.log (p₂ : ℝ) := by dsimp only [u₂]; field_simp [hlogY_pos.ne']
        rw [this, Real.exp_log hp2_pos]
      exact mem_primeBinY_iff.mpr ⟨hp1P, hlo, hYu2.symm ▸ (by exact_mod_cast hlt)⟩
    have h1' : ∑ p₁ ∈ (siftBand N d (Y ^ a₁) (Y ^ b₁)).filter (· < p₂), (1 : ℝ) / (p₁ : ℝ) ≤
        ∑ p₁ ∈ primeBinY Y a₁ u₂, (1 : ℝ) / (p₁ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hmb := (abs_le.mp (primeBinY_recip_sub_log_bound hY_gt1 (by linarith)
      (h12.1 ▸ hu2_mem.1) hYa1_ge2)).2
    linarith only [h1', hmb, hmert_err]
  · have hsub : (siftBand N d (Y ^ a₁) (Y ^ b₁)).filter (· < p₂) ⊆ primeBinY Y a₁ b₁ :=
      (Finset.filter_subset _ _).trans siftBand_subset_primeBinY
    have h1' : ∑ p₁ ∈ (siftBand N d (Y ^ a₁) (Y ^ b₁)).filter (· < p₂), (1 : ℝ) / (p₁ : ℝ) ≤
        ∑ p₁ ∈ primeBinY Y a₁ b₁, (1 : ℝ) / (p₁ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hmb := (abs_le.mp (primeBinY_recip_sub_log_bound hY_gt1 (by linarith) h1.le hYa1_ge2)).2
    linarith only [h1', hmb, hmert_err]

private lemma r3_1d_sum_le {N d : ℕ} {Y a₁ b₁ a₂ b₂ a₃ b₃ ε' ε₁ : ℝ}
    (same12 same23 : Bool) (hY_gt1 : 1 < Y)
    (ha1 : (1 / 5 : ℝ) ≤ a₁) (h1 : a₁ < b₁) (hb1 : b₁ ≤ 10 / 21)
    (ha2 : (1 / 5 : ℝ) ≤ a₂) (h2 : a₂ < b₂) (hb2 : b₂ ≤ 10 / 21)
    (ha3 : (1 / 5 : ℝ) ≤ a₃) (h3 : a₃ < b₃) (hb3 : b₃ ≤ 10 / 21)
    (h12 : if same12 then a₁ = a₂ ∧ b₁ = b₂ else b₁ ≤ a₂)
    (h23 : if same23 then a₂ = a₃ ∧ b₂ = b₃ else b₂ ≤ a₃)
    (hε₁ : 0 < ε₁) (hε₁_le1 : ε₁ ≤ 1) (hε₁_le : ε₁ ≤ ε' / 200)
    (hYa2_ge2 : 2 ≤ Y ^ a₂)
    (hmert1 : 2 * (ChenMertens.mertensC + 1) / (a₂ * Real.log Y) ≤ 1)
    (h1d_main : (∑ p₂ ∈ siftBand N d (Y ^ a₂) (Y ^ b₂),
      ((if same12 then Real.log ((Real.log (p₂ : ℝ) / Real.log Y) / a₁) else Real.log (b₁ / a₁)) *
       (if same23 then Real.log (b₃ / (Real.log (p₂ : ℝ) / Real.log Y)) else Real.log (b₃ / a₃)) /
       (Real.log (p₂ : ℝ) / Real.log Y)) / (p₂ : ℝ)) ≤
      (∫ u in a₂..b₂,
        (if same12 then Real.log (u / a₁) else Real.log (b₁ / a₁)) *
        (if same23 then Real.log (b₃ / u) else Real.log (b₃ / a₃)) / u ^ 2) + ε' / 2) :
    let F₁ : ℝ → ℝ := fun u => if same12 then Real.log (u / a₁) else Real.log (b₁ / a₁)
    let F₃ : ℝ → ℝ := fun u => if same23 then Real.log (b₃ / u) else Real.log (b₃ / a₃)
    (∑ p₂ ∈ siftBand N d (Y ^ a₂) (Y ^ b₂),
      (F₁ (Real.log (p₂ : ℝ) / Real.log Y) + ε₁) *
        ((F₃ (Real.log (p₂ : ℝ) / Real.log Y) + ε₁) /
          ((Real.log (p₂ : ℝ) / Real.log Y) * (p₂ : ℝ)))) ≤
    (∫ u in a₂..b₂, F₁ u * F₃ u / u ^ 2) + ε' := by
  intro F₁ F₃
  have hpt : ∀ p₂ ∈ siftBand N d (Y ^ a₂) (Y ^ b₂),
      let u₂ := Real.log (p₂ : ℝ) / Real.log Y
      (F₁ u₂ + ε₁) * ((F₃ u₂ + ε₁) / (u₂ * (p₂ : ℝ))) ≤
      (F₁ u₂ * F₃ u₂ / u₂) / (p₂ : ℝ) + 25 * ε₁ * ((1 : ℝ) / (p₂ : ℝ)) := by
    intro p₂ hp₂ u₂
    have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast (mem_siftBand.mp hp₂).1.pos
    have hu2_mem := log_div_log_mem_Ico_of_mem_primeBinY hY_gt1 (siftBand_subset_primeBinY hp₂)
    have hu2_pos : 0 < u₂ := by linarith only [hu2_mem.1, ha2]
    have hF1_le2 : 0 ≤ F₁ u₂ ∧ F₁ u₂ ≤ 2 := by
      dsimp only [F₁]
      split_ifs with hs12
      · rw [hs12] at h12; simp only [↓reduceIte] at h12
        have hua : 1 ≤ u₂ / a₁ := (one_le_div (by linarith)).mpr (by linarith [h12.1, hu2_mem.1])
        have hle : u₂ / a₁ ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith [hu2_mem.2, hb2, ha1]
        exact ⟨Real.log_nonneg hua, (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩
      · have hba : 1 ≤ b₁ / a₁ := (one_le_div (by linarith)).mpr h1.le
        have hle : b₁ / a₁ ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith [hb1, ha1]
        exact ⟨Real.log_nonneg hba, (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩
    have hF3_le2 : 0 ≤ F₃ u₂ ∧ F₃ u₂ ≤ 2 := by
      dsimp only [F₃]
      split_ifs with hs23
      · rw [hs23] at h23; simp only [↓reduceIte] at h23
        have hbu : 1 ≤ b₃ / u₂ := (one_le_div hu2_pos).mpr (by linarith [h23.2, hu2_mem.2])
        have hle : b₃ / u₂ ≤ 3 := by rw [div_le_iff₀ hu2_pos]; linarith [hb3, ha2, hu2_mem.1]
        exact ⟨Real.log_nonneg hbu, (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩
      · have hba : 1 ≤ b₃ / a₃ := (one_le_div (by linarith)).mpr h3.le
        have hle : b₃ / a₃ ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith [hb3, ha3]
        exact ⟨Real.log_nonneg hba, (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩
    have hcross : ε₁ * (F₁ u₂ + F₃ u₂ + ε₁) / u₂ ≤ 25 * ε₁ := by
      rw [div_le_iff₀ hu2_pos]
      nlinarith only [hF1_le2.2, hF3_le2.2, hε₁_le1, hu2_mem.1, ha2, hε₁]
    have heq : (F₁ u₂ + ε₁) * ((F₃ u₂ + ε₁) / (u₂ * (p₂ : ℝ))) =
        (F₁ u₂ * F₃ u₂ / u₂) / (p₂ : ℝ) + (ε₁ * (F₁ u₂ + F₃ u₂ + ε₁) / u₂) * ((1 : ℝ) / (p₂ : ℝ)) := by
      ring
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_right hcross (one_div_nonneg.mpr hp2_pos.le)
    linarith only [hmul]
  have hp2_recip : ∑ p₂ ∈ siftBand N d (Y ^ a₂) (Y ^ b₂), (1 : ℝ) / (p₂ : ℝ) ≤ 4 := by
    have hsub : ∑ p₂ ∈ siftBand N d (Y ^ a₂) (Y ^ b₂), (1 : ℝ) / (p₂ : ℝ) ≤
        ∑ p₂ ∈ primeBinY Y a₂ b₂, (1 : ℝ) / (p₂ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg siftBand_subset_primeBinY fun _ _ _ => by positivity
    have hmb := (abs_le.mp (primeBinY_recip_sub_log_bound hY_gt1 (by linarith) h2.le hYa2_ge2)).2
    have hlog2 : Real.log (b₂ / a₂) ≤ 2 := by
      have hle : b₂ / a₂ ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith [hb2, ha2]
      exact (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans (by linarith)
    linarith only [hsub, hmb, hmert1, hlog2]
  calc ∑ p₂ ∈ siftBand N d (Y ^ a₂) (Y ^ b₂),
          (F₁ (Real.log (p₂ : ℝ) / Real.log Y) + ε₁) *
            ((F₃ (Real.log (p₂ : ℝ) / Real.log Y) + ε₁) /
              ((Real.log (p₂ : ℝ) / Real.log Y) * (p₂ : ℝ)))
      ≤ ∑ p₂ ∈ siftBand N d (Y ^ a₂) (Y ^ b₂),
          ((F₁ (Real.log (p₂ : ℝ) / Real.log Y) * F₃ (Real.log (p₂ : ℝ) / Real.log Y) /
            (Real.log (p₂ : ℝ) / Real.log Y)) / (p₂ : ℝ) +
            25 * ε₁ * ((1 : ℝ) / (p₂ : ℝ))) := Finset.sum_le_sum hpt
    _ = (∑ p₂ ∈ siftBand N d (Y ^ a₂) (Y ^ b₂),
          (F₁ (Real.log (p₂ : ℝ) / Real.log Y) * F₃ (Real.log (p₂ : ℝ) / Real.log Y) /
            (Real.log (p₂ : ℝ) / Real.log Y)) / (p₂ : ℝ)) +
        25 * ε₁ * (∑ p₂ ∈ siftBand N d (Y ^ a₂) (Y ^ b₂), (1 : ℝ) / (p₂ : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ((∫ u in a₂..b₂, F₁ u * F₃ u / u ^ 2) + ε' / 2) + 25 * ε₁ * 4 := by
        have h2' := mul_le_mul_of_nonneg_left hp2_recip (by positivity : 0 ≤ 25 * ε₁)
        dsimp only [F₁, F₃]
        linarith only [h1d_main, h2']
    _ ≤ (∫ u in a₂..b₂, F₁ u * F₃ u / u ^ 2) + ε' := by linarith only [hε₁_le]

/-- Unified master upper bound for ANY `r = 3` switched term (`Ω₃` and `Γ₉..Γ₁₅`).
Covers all four ordering shapes (`same12`, `same23` ∈ `Bool`). -/
theorem switched_r3_master_upper (k : ℕ) {a₁ b₁ a₂ b₂ a₃ b₃ ε : ℝ}
    (ha1 : (1 / 5 : ℝ) ≤ a₁) (h1 : a₁ < b₁) (hb1 : b₁ ≤ 10 / 21)
    (ha2 : (1 / 5 : ℝ) ≤ a₂) (h2 : a₂ < b₂) (hb2 : b₂ ≤ 10 / 21)
    (ha3 : (1 / 5 : ℝ) ≤ a₃) (h3 : a₃ < b₃) (hb3 : b₃ ≤ 10 / 21)
    (same12 same23 : Bool)
    (h12 : if same12 then a₁ = a₂ ∧ b₁ = b₂ else b₁ ≤ a₂)
    (h23 : if same23 then a₂ = a₃ ∧ b₂ = b₃ else b₂ ≤ a₃)
    (hmin : (7 / 4 : ℝ) * b₂ ≤ 2 - b₁ - b₂ - b₃)
    (hε : 0 < ε) :
    let F₁ : ℝ → ℝ := fun u => if same12 then Real.log (u / a₁) else Real.log (b₁ / a₁)
    let F₃ : ℝ → ℝ := fun u => if same23 then Real.log (b₃ / u) else Real.log (b₃ / a₃)
    let I_val : ℝ := ∫ u in a₂..b₂, F₁ u * F₃ u / u ^ 2
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
          ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂)).filter (p₁ < ·),
            ∑ p₃ ∈ (siftBand N d ((dBar N d) ^ a₃) ((dBar N d) ^ b₃)).filter (p₂ < ·),
              siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)) ≤
      (2 * ((575 / 1000 : ℝ) * I_val) + ε) * Theta N spec.Vs := by
  intro F₁ F₃ I_val
  have hI_nn : 0 ≤ I_val := by
    refine intervalIntegral.integral_nonneg h2.le fun u hu => ?_
    have hu_pos : 0 < u := by linarith [ha2, hu.1]
    have hF1_nn : 0 ≤ F₁ u := by
      dsimp only [F₁]
      split_ifs with hs12
      · rw [hs12] at h12
        exact Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith [h12.1, hu.1]))
      · exact Real.log_nonneg ((one_le_div (by linarith)).mpr h1.le)
    have hF3_nn : 0 ≤ F₃ u := by
      dsimp only [F₃]
      split_ifs with hs23
      · rw [hs23] at h23
        exact Real.log_nonneg ((one_le_div hu_pos).mpr (by linarith [h23.2, hu.2]))
      · exact Real.log_nonneg ((one_le_div (by linarith)).mpr h3.le)
    exact div_nonneg (mul_nonneg hF1_nn hF3_nn) (sq_nonneg u)
  set η : ℝ := δ₀ ^ (1 + k) / 10
  have hη : 0 < η := div_pos (pow_pos δ₀_pos _) (by norm_num)
  set α : ℝ := δ₀ ^ (1 + k)
  have hα : 0 < α := pow_pos δ₀_pos _
  set ε' : ℝ := ε / 4
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  set ε₁ : ℝ := min 1 (ε' / 200)
  have hε₁ : 0 < ε₁ := lt_min zero_lt_one (by positivity)
  set M_const : ℝ := (575 / 1000 : ℝ) * (I_val + ε')
  have hM_nn : 0 ≤ M_const := mul_nonneg (by norm_num) (by linarith)
  obtain ⟨N_br, hNbr4, hBridge⟩ := switched_prefix_sum_upper k (b_hi := b₃) (M_const := M_const)
    (ε := ε / 4) (ha3.trans h3.le) hb3 hM_nn (by positivity)
  obtain ⟨N_arg, hNarg4, hArg⟩ := r3_arg_ge_rpow_74 k (by linarith) (by linarith)
    (by linarith) (by linarith) hmin
  obtain ⟨N_rc, hNrc4, hRough⟩ := roughCount_le_sharp hη
  obtain ⟨N_p3, hNp34, hP3⟩ := primeBinY_recip_upper_of_le_Pmax k (a_min := 1 / 5)
    (b_hi := b₃) (ε := ε₁) (by norm_num) (ha3.trans h3.le) (by linarith) hε₁
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ => F₁ p.2 * F₃ p.2 / p.2)
      (({(0 : ℝ)} : Set ℝ) ×ˢ Set.Icc a₂ b₂) := by
    have hF1c : ContinuousOn (fun p : ℝ × ℝ => F₁ p.2) (({(0 : ℝ)} : Set ℝ) ×ˢ Set.Icc a₂ b₂) := by
      dsimp only [F₁]
      split_ifs with hs12
      · rw [hs12] at h12
        exact Real.continuousOn_log.comp (continuousOn_snd.div_const a₁) fun p hp =>
          div_ne_zero (by linarith [hp.2.1, ha2]) (by linarith)
      · exact continuousOn_const
    have hF3c : ContinuousOn (fun p : ℝ × ℝ => F₃ p.2) (({(0 : ℝ)} : Set ℝ) ×ˢ Set.Icc a₂ b₂) := by
      dsimp only [F₃]
      split_ifs with hs23
      · rw [hs23] at h23
        have hdiv : ContinuousOn (fun p : ℝ × ℝ => b₃ / p.2) (({(0 : ℝ)} : Set ℝ) ×ˢ Set.Icc a₂ b₂) :=
          continuousOn_const.div continuousOn_snd fun p hp => by linarith [hp.2.1, ha2]
        exact Real.continuousOn_log.comp hdiv fun p hp =>
          div_ne_zero (by linarith) (by linarith [hp.2.1, ha2])
      · exact continuousOn_const
    exact (hF1c.mul hF3c).div continuousOn_snd fun p hp => by linarith [hp.2.1, ha2]
  obtain ⟨N_1d, hN1d4, h1d⟩ := prime_weighted_sum_asymp_inv_p (α := α) (a := a₂) (b := b₂)
    (K := {(0 : ℝ)}) (G := fun _ u => F₁ u * F₃ u / u)
    hα (by linarith) h2 (by linarith) isCompact_singleton hG_cont (half_pos hε')
  set L_mert : ℝ := max 2 (2 * (ChenMertens.mertensC + 1) / ((1 / 5 : ℝ) * α * ε₁))
  set N_mert : ℕ := max 4 (max (Nat.ceil (Real.exp L_mert)) (Nat.ceil ((2 : ℝ) ^ (η⁻¹))))
  set N₁ : ℕ := max (max (max N_br N_arg) (max N_rc N_p3)) (max N_1d N_mert)
  have hN₁4 : 4 ≤ N₁ := hNbr4.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
  have hN_br : N_br ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN_arg : N_arg ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN_rc : N_rc ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN_p3 : N_p3 ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN_1d : N_1d ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_mert : N_mert ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 4 ≤ N := hN₁4.trans hN
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_ge : L_mert ≤ Real.log (N : ℝ) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hN_mert))))
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith [le_max_left 2 (2 * (ChenMertens.mertensC + 1) / ((1 / 5 : ℝ) * α * ε₁))]
  have hNη_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ η := by
    have h1' : (2 : ℝ) ^ (η⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hN_mert))
    calc (2 : ℝ) = ((2 : ℝ) ^ (η⁻¹)) ^ η := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hη.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ η := Real.rpow_le_rpow (by positivity) h1' hη.le
  have hN2η_ge : (N : ℝ) ^ η + 1 ≤ (N : ℝ) ^ (2 * η) := by
    have hsq : (N : ℝ) ^ (2 * η) = (N : ℝ) ^ η * (N : ℝ) ^ η := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    nlinarith only [hNη_ge2, hsq]
  have hY_rpow_ge : ∀ d, sigmaWeight N spec.Vs d ≠ 0 → ∀ c : ℝ, (1 / 5 : ℝ) ≤ c →
      (N : ℝ) ^ (2 * η) ≤ (dBar N d) ^ c := fun d hd c hc => by
    have hW := dBar_ge_W hN2 spec hd
    have hW1 : 1 ≤ Wlevel k N := Wlevel_ge_one k hN1
    calc (N : ℝ) ^ (2 * η) = (N : ℝ) ^ (α * (1 / 5 : ℝ)) := by dsimp [η, α]; congr 1; ring
      _ = (Wlevel k N) ^ (1 / 5 : ℝ) := by unfold Wlevel; rw [Real.rpow_mul hNpos.le]
      _ ≤ (Wlevel k N) ^ c := Real.rpow_le_rpow_of_exponent_le hW1 hc
      _ ≤ (dBar N d) ^ c := Real.rpow_le_rpow (by linarith) hW (by linarith)
  set P_max := Pmax N spec.Vs b₃
  let P2 (d : ℕ) : Finset (ℕ × ℕ) :=
    ((siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁)) ×ˢ
      (siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂))).filter (fun x => x.1 < x.2)
  let B (d : ℕ) : Finset ℕ := (P2 d).image (fun x => x.1 * x.2)
  let loCut (d b : ℕ) : ℕ := if same23 then maxPrimeFac b else Nat.ceil ((dBar N d) ^ a₃) - 1
  let innerBand (d b : ℕ) : Finset ℕ :=
    (siftBand N d ((dBar N d) ^ a₃) ((dBar N d) ^ b₃)).filter (maxPrimeFac b < ·)
  have hP2_inj : ∀ d, Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (P2 d : Set (ℕ × ℕ)) := by
    intro d x hx y hy heq
    rcases Finset.mem_filter.mp hx with ⟨hxP, hx12⟩
    rcases Finset.mem_product.mp hxP with ⟨hx1, hx2⟩
    rcases Finset.mem_filter.mp hy with ⟨hyP, hy12⟩
    rcases Finset.mem_product.mp hyP with ⟨hy1, hy2⟩
    have h := prime_prod2_inj (mem_siftBand.mp hx1).1 (mem_siftBand.mp hx2).1 hx12
      (mem_siftBand.mp hy1).1 (mem_siftBand.mp hy2).1 hy12 heq
    exact Prod.ext h.1 h.2
  have hB_sum_eq : ∀ d (f : ℕ → ℝ),
      ∑ b ∈ B d, f b =
        ∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
          ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂)).filter (p₁ < ·),
            f (p₁ * p₂) := by
    intro d f
    dsimp only [B, P2]
    rw [Finset.sum_image (hP2_inj d), Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_filter]
  -- Rewrite target sum to match switched_prefix_sum_upper
  have hLHS_eq :
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
          ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂)).filter (p₁ < ·),
            ∑ p₃ ∈ (siftBand N d ((dBar N d) ^ a₃) ((dBar N d) ^ b₃)).filter (p₂ < ·),
              siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ))) =
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ b ∈ B d, ∑ p ∈ innerBand d b, siftCount N (d * b * p) (maxPrimeFac b : ℝ) := by
    refine Finset.sum_congr rfl fun d _ => congrArg (sigmaWeight N spec.Vs d * ·) ?_
    rw [hB_sum_eq]
    refine Finset.sum_congr rfl fun p₁ hp₁ => Finset.sum_congr rfl fun p₂ hp₂ => ?_
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂B, h12lt⟩
    have hmp := prime_prod2_maxPrimeFac (mem_siftBand.mp hp₁).1 (mem_siftBand.mp hp₂B).1 h12lt
    dsimp only [innerBand]
    rw [hmp]
    refine Finset.sum_congr rfl fun p₃ _ => ?_
    congr 1; ring
  rw [hLHS_eq]
  have hProps : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
      ∀ b ∈ B d,
        1 ≤ b ∧
        b.primeFactors.Nonempty ∧
        b.primeFactors.card ≤ 5 ∧
        (∀ ℓ ∈ b.primeFactors, (N : ℝ) ^ η ≤ (ℓ : ℝ)) ∧
        maxPrimeFac b ≤ loCut d b ∧
        (N : ℝ) ^ η ≤ (loCut d b : ℝ) ∧
        (loCut d b : ℝ) ≤ P_max ∧
        (∀ p ∈ innerBand d b, p.Prime ∧ loCut d b < p ∧ (p : ℝ) < P_max) := by
    intro d _ hsig b hb
    rcases Finset.mem_image.mp hb with ⟨⟨p₁, p₂⟩, hxP, rfl⟩
    rcases Finset.mem_filter.mp hxP with ⟨hxProd, h12lt⟩
    rcases Finset.mem_product.mp hxProd with ⟨hp₁, hp₂⟩
    have hp1P := (mem_siftBand.mp hp₁).1
    have hp2P := (mem_siftBand.mp hp₂).1
    have hpf := prime_prod2_primeFactors hp1P hp2P h12lt
    have hmp := prime_prod2_maxPrimeFac hp1P hp2P h12lt
    have hp1_ge : (N : ℝ) ^ (2 * η) ≤ (p₁ : ℝ) := (hY_rpow_ge d hsig a₁ ha1).trans (mem_siftBand.mp hp₁).2.2.2.1
    have hp2_ge : (N : ℝ) ^ (2 * η) ≤ (p₂ : ℝ) := (hY_rpow_ge d hsig a₂ ha2).trans (mem_siftBand.mp hp₂).2.2.2.1
    have hp2_lt : (p₂ : ℝ) < (dBar N d) ^ b₂ := (mem_siftBand.mp hp₂).2.2.2.2
    have hY_ge1 : 1 ≤ dBar N d := (Wlevel_ge_one k hN1).trans (dBar_ge_W hN2 spec hsig)
    have hP_lo := (Pmax_bounds_of_support hN2 spec hsig (by linarith : 0 ≤ b₃) (by linarith)).1
    have hcard_le : (p₁ * p₂).primeFactors.card ≤ 5 := by
      rw [hpf]; exact Finset.card_le_two.trans (by decide)
    have hpf_ge : ∀ ℓ ∈ (p₁ * p₂).primeFactors, (N : ℝ) ^ η ≤ (ℓ : ℝ) := by
      intro ℓ hℓ; rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl <;> linarith [hN2η_ge]
    refine ⟨Nat.mul_pos hp1P.pos hp2P.pos, ⟨p₁, by rw [hpf]; simp⟩, hcard_le, hpf_ge, ?_, ?_, ?_, ?_⟩
    · dsimp only [loCut]; rw [hmp]
      split_ifs with hs23
      · exact le_rfl
      · have hs23' : same23 = false := Bool.eq_false_iff.mpr hs23
        rw [hs23'] at h23; simp only [Bool.false_eq_true, ↓reduceIte] at h23
        have hp2_lt_a3 : (p₂ : ℝ) < (dBar N d) ^ a₃ :=
          lt_of_lt_of_le hp2_lt (Real.rpow_le_rpow_of_exponent_le hY_ge1 h23)
        have hlt_ceil : p₂ < Nat.ceil ((dBar N d) ^ a₃) := Nat.lt_ceil.mpr hp2_lt_a3
        omega
    · dsimp only [loCut]; rw [hmp]
      split_ifs with hs23
      · linarith [hN2η_ge]
      · have ha3_ge : (N : ℝ) ^ (2 * η) ≤ (dBar N d) ^ a₃ := hY_rpow_ge d hsig a₃ ha3
        have hceil1 : 1 ≤ Nat.ceil ((dBar N d) ^ a₃) :=
          Nat.one_le_iff_ne_zero.mpr (by intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
        rw [Nat.cast_sub hceil1, Nat.cast_one]
        have := Nat.le_ceil ((dBar N d) ^ a₃)
        linarith [hN2η_ge]
    · dsimp only [loCut]; rw [hmp]
      split_ifs with hs23
      · rw [hs23] at h23; simp only [↓reduceIte] at h23
        exact (hp2_lt.le.trans_eq (by rw [h23.2])).trans hP_lo
      · have ha3_pos : 0 < (dBar N d) ^ a₃ := lt_of_lt_of_le (by linarith) (hY_rpow_ge d hsig a₃ ha3)
        have hceil1 : 1 ≤ Nat.ceil ((dBar N d) ^ a₃) :=
          Nat.one_le_iff_ne_zero.mpr (by intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
        have hlt : ((Nat.ceil ((dBar N d) ^ a₃) - 1 : ℕ) : ℝ) < (dBar N d) ^ a₃ := by
          rw [Nat.cast_sub hceil1, Nat.cast_one]
          linarith [Nat.ceil_lt_add_one ha3_pos.le]
        exact (hlt.le.trans (Real.rpow_le_rpow_of_exponent_le hY_ge1 h3.le)).trans hP_lo
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpB, hp_gt⟩
      rcases mem_siftBand.mp hpB with ⟨hpP, _, _, hplo, hphi⟩
      refine ⟨hpP, ?_, lt_of_lt_of_le hphi hP_lo⟩
      dsimp only [loCut]
      split_ifs with hs23
      · exact hp_gt
      · have ha3_pos : 0 < (dBar N d) ^ a₃ := lt_of_lt_of_le (by linarith) (hY_rpow_ge d hsig a₃ ha3)
        have hceil1 : 1 ≤ Nat.ceil ((dBar N d) ^ a₃) :=
          Nat.one_le_iff_ne_zero.mpr (by intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
        have hle_p : Nat.ceil ((dBar N d) ^ a₃) ≤ p := Nat.ceil_le.mpr hplo
        omega
  have hBrecip : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
      ∑ b ∈ B d, (1 : ℝ) / (b : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 5 := by
    intro d _ hsig
    rw [hB_sum_eq]
    have hY_leN : dBar N d ≤ (N : ℝ) := by
      have hd1N : 1 ≤ d := (sigmaWeight_support hN2 spec.Vs
        (fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)) hsig).1
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1N
      exact (div_le_self (Qlevel_pos hN1).le hd1).trans (Qlevel_le_self hN1)
    have hsub_Icc : ∀ {a b : ℝ}, b ≤ 1 → siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b) ⊆ Finset.Icc 1 N := by
      intro a b hb p hp
      rcases mem_siftBand.mp hp with ⟨hpP, _, _, _, hphi⟩
      have hY1 : 1 ≤ dBar N d := (Wlevel_ge_one k hN1).trans (dBar_ge_W hN2 spec hsig)
      have hpow1 : (dBar N d) ^ b ≤ dBar N d := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY1 hb
      have hleN : (p : ℝ) ≤ (N : ℝ) := hphi.le.trans (hpow1.trans hY_leN)
      exact Finset.mem_Icc.mpr ⟨hpP.one_le, by exact_mod_cast hleN⟩
    have hharm1 : ∑ p ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁), (1 : ℝ) / (p : ℝ) ≤ 1 + Real.log (N : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (hsub_Icc (by linarith)) fun _ _ _ => by positivity).trans
        (ExceptionalModuli.sum_inv_nat_le_one_add_log N hN1)
    have hharm2 : ∑ p ∈ siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂), (1 : ℝ) / (p : ℝ) ≤ 1 + Real.log (N : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (hsub_Icc (by linarith)) fun _ _ _ => by positivity).trans
        (ExceptionalModuli.sum_inv_nat_le_one_add_log N hN1)
    have h1log : 1 ≤ 1 + Real.log (N : ℝ) := by linarith
    calc ∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
            ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂)).filter (p₁ < ·),
              (1 : ℝ) / ((p₁ * p₂ : ℕ) : ℝ)
        ≤ ∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
            ((1 : ℝ) / (p₁ : ℝ)) *
              ∑ p₂ ∈ siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂), (1 : ℝ) / (p₂ : ℝ) := by
          refine Finset.sum_le_sum fun p₁ _ => ?_
          rw [Finset.mul_sum]
          have heq : ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂)).filter (p₁ < ·),
                (1 : ℝ) / ((p₁ * p₂ : ℕ) : ℝ) =
              ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂)).filter (p₁ < ·),
                (1 : ℝ) / (p₁ : ℝ) * ((1 : ℝ) / (p₂ : ℝ)) :=
            Finset.sum_congr rfl fun p₂ _ => by rw [Nat.cast_mul]; ring
          rw [heq]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁), (1 : ℝ) / (p₁ : ℝ)) *
            (∑ p₂ ∈ siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂), (1 : ℝ) / (p₂ : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul hharm1 hharm2 (Finset.sum_nonneg fun _ _ => by positivity) (by linarith)
      _ = (1 + Real.log (N : ℝ)) ^ 2 := (sq _).symm
      _ ≤ (1 + Real.log (N : ℝ)) ^ 5 := pow_le_pow_right₀ h1log (by decide)
  -- Per-d roughCount mass bound
  have hMass : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
      ∑ b ∈ B d,
        ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
          p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
          roughCount ((N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))) (maxPrimeFac b : ℝ) ≤
        M_const * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := by
    intro d hdI hsig
    rw [hB_sum_eq]
    have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
    obtain ⟨hd1, _, _, _, _, _⟩ := sigmaWeight_support hN2 spec.Vs hVpos hsig
    have hdN : d ≤ N := (Finset.mem_Icc.mp hdI).2
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hY_geW : (N : ℝ) ^ α ≤ dBar N d := dBar_ge_W hN2 spec hsig
    have hY_gt1 : 1 < dBar N d := lt_of_lt_of_le (Real.one_lt_rpow hNgt1 hα) hY_geW
    have hY_pos : 0 < dBar N d := by linarith
    have hY_leN : dBar N d ≤ (N : ℝ) :=
      (div_le_self (Qlevel_pos hN1).le (by exact_mod_cast hd1)).trans (Qlevel_le_self hN1)
    have hlogY_ge : α * Real.log (N : ℝ) ≤ Real.log (dBar N d) := by
      calc α * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ α) := (Real.log_rpow hNpos α).symm
        _ ≤ Real.log (dBar N d) := Real.log_le_log (Real.rpow_pos_of_pos hNpos α) hY_geW
    have hlogY_pos : 0 < Real.log (dBar N d) := lt_of_lt_of_le (mul_pos hα hlogN_pos) hlogY_ge
    set b_eff := Real.log P_max / Real.log (dBar N d)
    -- Step 1: Bound inner p₃ sum for each (p₁, p₂) using roughCount_le_sharp + primeBinY_recip_upper_of_le_Pmax
    have hinner_p3 : ∀ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
        ∀ p₂ ∈ (siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂)).filter (p₁ < ·),
          let u₂ := Real.log (p₂ : ℝ) / Real.log (dBar N d)
          (∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
              p.Prime ∧ (loCut d (p₁ * p₂) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            roughCount ((N : ℝ) / ((d : ℝ) * ((p₁ * p₂ : ℕ) : ℝ) * (p : ℝ))) (maxPrimeFac (p₁ * p₂) : ℝ)) ≤
          (575 / 1000 : ℝ) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) *
            (((1 : ℝ) / (p₁ : ℝ)) * ((F₃ u₂ + ε₁) / (u₂ * (p₂ : ℝ)))) := by
      intro p₁ hp₁ p₂ hp₂ u₂
      rcases Finset.mem_filter.mp hp₂ with ⟨hp₂B, h12lt⟩
      have hp1P := (mem_siftBand.mp hp₁).1
      have hp2P := (mem_siftBand.mp hp₂B).1
      have hmp := prime_prod2_maxPrimeFac hp1P hp2P h12lt
      have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1P.pos
      have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp2P.pos
      have hu2_mem := log_div_log_mem_Ico_of_mem_primeBinY hY_gt1 (siftBand_subset_primeBinY hp₂B)
      have hu2_pos : 0 < u₂ := by linarith [hu2_mem.1, ha2]
      have hlog_p2_eq : Real.log (p₂ : ℝ) = u₂ * Real.log (dBar N d) := by
        dsimp only [u₂]; field_simp [hlogY_pos.ne']
      have hp2_ge_η : (N : ℝ) ^ η ≤ (p₂ : ℝ) := by
        have := (hY_rpow_ge d hsig a₂ ha2).trans (mem_siftBand.mp hp₂B).2.2.2.1
        linarith [hN2η_ge]
      rw [hmp]
      have hrc_sum : (∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d (p₁ * p₂) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
          roughCount ((N : ℝ) / ((d : ℝ) * ((p₁ * p₂ : ℕ) : ℝ) * (p : ℝ))) (p₂ : ℝ)) ≤
        (575 / 1000 : ℝ) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) *
          (((1 : ℝ) / (p₁ : ℝ)) * (1 / (u₂ * (p₂ : ℝ)))) *
          (∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d (p₁ * p₂) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max), (1 : ℝ) / (p : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        rcases Finset.mem_filter.mp hp with ⟨_, hpP, _, hp_ltP⟩
        have harg := hArg N hN_arg spec d hsig p₁ p₂ p hp1P.one_le hp2P.one_le hpP.one_le
          (mem_siftBand.mp hp₁).2.2.2.2 (mem_siftBand.mp hp₂B).2.2.2.2 hp_ltP
        have hx_leN : (N : ℝ) / ((d : ℝ) * ((p₁ * p₂ : ℕ) : ℝ) * (p : ℝ)) ≤ (N : ℝ) := by
          refine div_le_self hNpos.le ?_
          have h1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          have h2' : (1 : ℝ) ≤ ((p₁ * p₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hp1P.pos hp2P.pos
          have h3' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.one_le
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1' h2') h3'
        have hrc := hRough N hN_rc _ (p₂ : ℝ) hp2_ge_η harg hx_leN
        refine hrc.trans_eq ?_
        rw [hlog_p2_eq, Nat.cast_mul]
        have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
        field_simp [hdR.ne', hp1_pos.ne', hp2_pos.ne', hpR.ne', hlogY_pos.ne', hu2_pos.ne']
      have hp3_recip : (∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d (p₁ * p₂) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max), (1 : ℝ) / (p : ℝ)) ≤
          F₃ u₂ + ε₁ := by
        have hY_beff : (dBar N d) ^ b_eff = P_max := by
          have hP_pos : 0 < P_max :=
            lt_of_lt_of_le (Real.rpow_pos_of_pos hY_pos b₃)
              (Pmax_bounds_of_support hN2 spec hsig (by linarith) (by linarith)).1
          rw [Real.rpow_def_of_pos hY_pos]
          have : Real.log (dBar N d) * b_eff = Real.log P_max := by
            dsimp only [b_eff]; field_simp [hlogY_pos.ne']
          rw [this, Real.exp_log hP_pos]
        dsimp only [loCut, F₃]
        simp_rw [hmp]
        split_ifs with hs23
        · rw [hs23] at h23; simp only [↓reduceIte] at h23
          have hsub : (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p₂ : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max) ⊆
              primeBinY (dBar N d) u₂ b_eff := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨_, hpP, hgt, hlt⟩
            refine mem_primeBinY_iff.mpr ⟨hpP, ?_, hY_beff.symm ▸ hlt⟩
            have hYu2 : (dBar N d) ^ u₂ = (p₂ : ℝ) := by
              rw [Real.rpow_def_of_pos hY_pos, mul_comm, ← hlog_p2_eq, Real.exp_log hp2_pos]
            rw [hYu2]; exact hgt.le
          have hsum1 : ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p₂ : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
              (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ primeBinY (dBar N d) u₂ b_eff, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          exact hsum1.trans (hP3 N hN_p3 spec d hsig u₂ (ha2.trans hu2_mem.1) (h23.2 ▸ hu2_mem.2.le)).2
        · have hsub : (Finset.Icc 1 N).filter (fun p : ℕ =>
              p.Prime ∧ ((Nat.ceil ((dBar N d) ^ a₃) - 1 : ℕ) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max) ⊆
              primeBinY (dBar N d) a₃ b_eff := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨_, hpP, hgt, hlt⟩
            refine mem_primeBinY_iff.mpr ⟨hpP, ?_, hY_beff.symm ▸ hlt⟩
            have hgtN : Nat.ceil ((dBar N d) ^ a₃) - 1 < p := by exact_mod_cast hgt
            exact Nat.ceil_le.mp (by omega)
          have hsum1 : ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
              p.Prime ∧ ((Nat.ceil ((dBar N d) ^ a₃) - 1 : ℕ) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
              (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ primeBinY (dBar N d) a₃ b_eff, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          exact hsum1.trans (hP3 N hN_p3 spec d hsig a₃ ha3 h3.le).2
      refine hrc_sum.trans ?_
      have hfac_nn : 0 ≤ (575 / 1000 : ℝ) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) *
          (((1 : ℝ) / (p₁ : ℝ)) * (1 / (u₂ * (p₂ : ℝ)))) := by positivity
      exact (mul_le_mul_of_nonneg_left hp3_recip hfac_nn).trans_eq (by ring)
    -- Step 2: Swap p₁ and p₂, bound inner p₁ sum via primeBinY_recip_sub_log_bound
    have hswap12 :
        (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
          ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂)).filter (p₁ < ·),
            ((1 : ℝ) / (p₁ : ℝ)) *
              ((F₃ (Real.log (p₂ : ℝ) / Real.log (dBar N d)) + ε₁) /
                ((Real.log (p₂ : ℝ) / Real.log (dBar N d)) * (p₂ : ℝ)))) =
        ∑ p₂ ∈ siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂),
          (∑ p₁ ∈ (siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁)).filter (· < p₂), (1 : ℝ) / (p₁ : ℝ)) *
            ((F₃ (Real.log (p₂ : ℝ) / Real.log (dBar N d)) + ε₁) /
              ((Real.log (p₂ : ℝ) / Real.log (dBar N d)) * (p₂ : ℝ))) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ => by split_ifs <;> ring
    have hmert_err_gen : ∀ {c : ℝ}, (1 / 5 : ℝ) ≤ c →
        2 * (ChenMertens.mertensC + 1) / (c * Real.log (dBar N d)) ≤ ε₁ := by
      intro c hc
      have hL : 2 * (ChenMertens.mertensC + 1) / ((1 / 5 : ℝ) * α * ε₁) ≤ Real.log (N : ℝ) :=
        (le_max_right _ _).trans hlogN_ge
      have hmul := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (1 / 5 : ℝ) * α * ε₁)
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      have hden_ge : (1 / 5 : ℝ) * α * Real.log (N : ℝ) ≤ c * Real.log (dBar N d) := by
        calc (1 / 5 : ℝ) * α * Real.log (N : ℝ) = (1 / 5 : ℝ) * (α * Real.log (N : ℝ)) := by ring
          _ ≤ c * Real.log (dBar N d) := mul_le_mul hc hlogY_ge (by positivity) (by linarith)
      rw [div_le_iff₀ (mul_pos (by linarith) hlogY_pos)]
      nlinarith only [hmul, hden_ge, hε₁, ChenMertens.mertensC_pos]
    have hp1_mert : ∀ p₂ ∈ siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂),
        (∑ p₁ ∈ (siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁)).filter (· < p₂), (1 : ℝ) / (p₁ : ℝ)) ≤
          F₁ (Real.log (p₂ : ℝ) / Real.log (dBar N d)) + ε₁ := fun p₂ hp₂ =>
      r3_p1_mert_le same12 hY_gt1 ha1 h1 h12
        (by have := hY_rpow_ge d hsig a₁ ha1; linarith only [this, hN2η_ge, hNη_ge2])
        (hmert_err_gen ha1) hp₂
    -- Step 3: Evaluate 1D sum over p₂ via r3_1d_sum_le
    have h1d_main : (∑ p₂ ∈ siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂),
        (F₁ (Real.log (p₂ : ℝ) / Real.log (dBar N d)) * F₃ (Real.log (p₂ : ℝ) / Real.log (dBar N d)) /
          (Real.log (p₂ : ℝ) / Real.log (dBar N d))) / (p₂ : ℝ)) ≤ I_val + ε' / 2 := by
      have h1' := (abs_le.mp (h1d N d (dBar N d) 0 (Set.mem_singleton 0) hN_1d hd1 hdN hY_geW hY_leN)).2
      have hint_eq : ∫ t in a₂..b₂, (F₁ t * F₃ t / t) / t = I_val :=
        intervalIntegral.integral_congr fun t _ => by ring
      rw [hint_eq] at h1'
      unfold siftBand
      linarith only [h1']
    have h1d_sum := r3_1d_sum_le same12 same23 hY_gt1 ha1 h1 hb1 ha2 h2 hb2 ha3 h3 hb3 h12 h23
      hε₁ (min_le_left _ _) (min_le_right _ _)
      (by have := hY_rpow_ge d hsig a₂ ha2; linarith only [this, hN2η_ge, hNη_ge2])
      ((hmert_err_gen ha2).trans (min_le_left _ _)) h1d_main
    -- Combine Steps 1-3
    calc ∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
            ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂)).filter (p₁ < ·),
              ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
                p.Prime ∧ (loCut d (p₁ * p₂) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
                roughCount ((N : ℝ) / ((d : ℝ) * ((p₁ * p₂ : ℕ) : ℝ) * (p : ℝ))) (maxPrimeFac (p₁ * p₂) : ℝ)
        ≤ ∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
            ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂)).filter (p₁ < ·),
              (575 / 1000 : ℝ) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) *
                (((1 : ℝ) / (p₁ : ℝ)) *
                  ((F₃ (Real.log (p₂ : ℝ) / Real.log (dBar N d)) + ε₁) /
                    ((Real.log (p₂ : ℝ) / Real.log (dBar N d)) * (p₂ : ℝ)))) :=
          Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ => hinner_p3 p₁ hp₁ p₂ hp₂
      _ = (575 / 1000 : ℝ) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) *
            (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
              ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂)).filter (p₁ < ·),
                ((1 : ℝ) / (p₁ : ℝ)) *
                  ((F₃ (Real.log (p₂ : ℝ) / Real.log (dBar N d)) + ε₁) /
                    ((Real.log (p₂ : ℝ) / Real.log (dBar N d)) * (p₂ : ℝ)))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ (575 / 1000 : ℝ) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) * (I_val + ε') := by
          rw [hswap12]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (Finset.sum_le_sum fun p₂ hp₂ => ?_).trans h1d_sum
          have hu2_mem := log_div_log_mem_Ico_of_mem_primeBinY hY_gt1 (siftBand_subset_primeBinY hp₂)
          have hF3_nn : 0 ≤ F₃ (Real.log (p₂ : ℝ) / Real.log (dBar N d)) := by
            dsimp only [F₃]
            split_ifs with hs23
            · rw [hs23] at h23; simp only [↓reduceIte] at h23
              exact Real.log_nonneg ((one_le_div (by linarith [hu2_mem.1, ha2])).mpr (by linarith [h23.2, hu2_mem.2]))
            · exact Real.log_nonneg ((one_le_div (by linarith)).mpr h3.le)
          have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast (mem_siftBand.mp hp₂).1.pos
          have hu2_pos : 0 < Real.log (p₂ : ℝ) / Real.log (dBar N d) := by linarith [hu2_mem.1, ha2]
          exact mul_le_mul_of_nonneg_right (hp1_mert p₂ hp₂) (by positivity)
      _ = M_const * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := by dsimp [M_const]; ring
  have hfinal := hBridge N hN_br hEven spec B loCut innerBand hProps hBrecip hMass
  have hTh_nn : 0 ≤ Theta N spec.Vs := by
    have h4 : 0 ≤ ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ b ∈ B d, ∑ p ∈ innerBand d b, siftCount N (d * b * p) (maxPrimeFac b : ℝ) :=
      Finset.sum_nonneg fun d _ => mul_nonneg (sigmaWeight_nonneg N spec.Vs d)
        (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun p _ => siftCount_nonneg _ _ _)
    have hpos_coef : 0 < 2 * M_const + ε / 4 := by linarith
    nlinarith only [h4, hpos_coef, hfinal]
  refine hfinal.trans ?_
  have hcoef_le : 2 * M_const + ε / 4 ≤ 2 * ((575 / 1000 : ℝ) * I_val) + ε := by
    dsimp [M_const, ε']; linarith
  exact mul_le_mul_of_nonneg_right hcoef_le hTh_nn

/-! ### Instantiations for All 4 Shapes (and Degenerate Empty-Band Cases) -/

private lemma siftBand_empty_of_eq (N d : ℕ) (z : ℝ) : siftBand N d z z = ∅ := by
  ext p; simp only [mem_siftBand, Finset.notMem_empty, iff_false]
  rintro ⟨_, _, _, h1, h2⟩; linarith

private lemma filter_gt_eq_self_of_le {N d : ℕ} {Y a₁ b₁ a₂ b₂ : ℝ} (hY : 1 ≤ Y)
    (hle : b₁ ≤ a₂) {p₁ : ℕ} (hp₁ : p₁ ∈ siftBand N d (Y ^ a₁) (Y ^ b₁)) :
    (siftBand N d (Y ^ a₂) (Y ^ b₂)).filter (p₁ < ·) = siftBand N d (Y ^ a₂) (Y ^ b₂) := by
  refine Finset.filter_true_of_mem fun p₂ hp₂ => ?_
  have h1 : (p₁ : ℝ) < Y ^ b₁ := (mem_siftBand.mp hp₁).2.2.2.2
  have h2 : Y ^ b₁ ≤ Y ^ a₂ := Real.rpow_le_rpow_of_exponent_le hY hle
  have h3 : Y ^ a₂ ≤ (p₂ : ℝ) := (mem_siftBand.mp hp₂).2.2.2.1
  exact_mod_cast lt_of_lt_of_le h1 (h2.trans h3)

/-- Shape 1: `p₁ < p₂ < p₃` all in `[Y^a, Y^b)` (covers `Omega3` and `Gamma9`). -/
theorem switched_r3_tri_upper (k : ℕ) {a b ε : ℝ}
    (ha : (1 / 5 : ℝ) ≤ a) (hab : a < b) (hb : b ≤ 10 / 21)
    (hmin : (7 / 4 : ℝ) * b ≤ 2 - 3 * b) (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b),
          ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b)).filter (p₁ < ·),
            ∑ p₃ ∈ (siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b)).filter (p₂ < ·),
              siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)) ≤
      (2 * ((575 / 1000 : ℝ) * sw_int_tuv a b) + ε) * Theta N spec.Vs := by
  obtain ⟨N₁, hN₁4, hM⟩ := switched_r3_master_upper k ha hab hb ha hab hb ha hab hb
    true true ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by linarith) hε
  refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
  have h := hM N hN hEven spec
  have hint : ∫ u in a..b, Real.log (u / a) * Real.log (b / u) / u ^ 2 = sw_int_tuv a b :=
    integral_log_both_div_sq (by linarith) hab.le
  simpa only [↓reduceIte, hint] using h

/-- Shape 2: `p₁ < p₂` in `[Y^a, Y^b)`, `p₃` in `[Y^c, Y^e)` (covers `Gamma10`, `Gamma12`). -/
theorem switched_r3_tu_v_upper (k : ℕ) {a b c e ε : ℝ}
    (ha : (1 / 5 : ℝ) ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (he : e ≤ 10 / 21)
    (hmin : (7 / 4 : ℝ) * b ≤ 2 - 2 * b - e) (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b),
          ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b)).filter (p₁ < ·),
            ∑ p₃ ∈ siftBand N d ((dBar N d) ^ c) ((dBar N d) ^ e),
              siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)) ≤
      (2 * ((575 / 1000 : ℝ) * (sw_int_tu a b * Real.log (e / c))) + ε) * Theta N spec.Vs := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · obtain ⟨N₀, hN₀4, hTh⟩ := Theta_pos_of_lower k
    refine ⟨N₀, hN₀4, fun N hN _ spec => ?_⟩
    have hzero : (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ a),
          ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ a)).filter (p₁ < ·),
            ∑ p₃ ∈ siftBand N d ((dBar N d) ^ c) ((dBar N d) ^ e),
              siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ))) = 0 :=
      Finset.sum_eq_zero fun d _ => by rw [siftBand_empty_of_eq, Finset.sum_empty, mul_zero]
    rw [hzero, sw_int_tu_self (by linarith)]
    have hThp := hTh N hN spec
    have hcoef : (0 : ℝ) ≤ 2 * ((575 / 1000 : ℝ) * (0 * Real.log (e / c))) + ε := by linarith
    exact mul_nonneg hcoef hThp.le
  · rcases eq_or_lt_of_le hce with rfl | hce_lt
    · obtain ⟨N₀, hN₀4, hTh⟩ := Theta_pos_of_lower k
      refine ⟨N₀, hN₀4, fun N hN _ spec => ?_⟩
      have hzero : (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b),
            ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b)).filter (p₁ < ·),
              ∑ p₃ ∈ siftBand N d ((dBar N d) ^ c) ((dBar N d) ^ c),
                siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ))) = 0 :=
        Finset.sum_eq_zero fun d _ => by simp [siftBand_empty_of_eq]
      rw [hzero, div_self (by linarith), Real.log_one]
      have hThp := hTh N hN spec
      have hcoef : (0 : ℝ) ≤ 2 * ((575 / 1000 : ℝ) * (sw_int_tu a b * 0)) + ε := by linarith
      exact mul_nonneg hcoef hThp.le
    · obtain ⟨N₁, hN₁4, hM⟩ := switched_r3_master_upper k ha hab_lt (by linarith)
        ha hab_lt (by linarith) (by linarith) hce_lt he true false ⟨rfl, rfl⟩ hbc (by linarith) hε
      refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
      have hN2 : 2 ≤ N := by omega
      have hN1 : 1 ≤ N := by omega
      have h := hM N hN hEven spec
      have hint : ∫ u in a..b, Real.log (u / a) * Real.log (e / c) / u ^ 2 =
          sw_int_tu a b * Real.log (e / c) := by
        have hcongr : ∫ u in a..b, Real.log (u / a) * Real.log (e / c) / u ^ 2 =
            ∫ u in a..b, Real.log (e / c) * (Real.log (u / a) / u ^ 2) :=
          intervalIntegral.integral_congr fun u _ => by ring
        rw [hcongr, intervalIntegral.integral_const_mul, integral_log_div_a_div_sq (by linarith) hab_lt.le,
          mul_comm]
      simp only [↓reduceIte, Bool.false_eq_true, hint] at h
      refine le_trans ?_ h
      refine le_of_eq (Finset.sum_congr rfl fun d _ => ?_)
      by_cases hsig : sigmaWeight N spec.Vs d = 0
      · simp [hsig]
      · have hY1 : 1 ≤ dBar N d := (Wlevel_ge_one k hN1).trans (dBar_ge_W hN2 spec hsig)
        congr 1
        refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ hp₂ => ?_
        rw [filter_gt_eq_self_of_le hY1 hbc (Finset.mem_filter.mp hp₂).1]

/-- Shape 3: `p₁` in `[Y^c, Y^e)`, `p₂ < p₃` in `[Y^a, Y^b)` (covers `Gamma11`, `Gamma14`). -/
theorem switched_r3_t_uv_upper (k : ℕ) {c e a b ε : ℝ}
    (hc : (1 / 5 : ℝ) ≤ c) (hce : c ≤ e) (hea : e ≤ a) (hab : a < b) (hb : b ≤ 10 / 21)
    (hmin : (7 / 4 : ℝ) * b ≤ 2 - e - 2 * b) (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        (∑ p₁ ∈ siftBand N d ((dBar N d) ^ c) ((dBar N d) ^ e),
          ∑ p₂ ∈ siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b),
            ∑ p₃ ∈ (siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b)).filter (p₂ < ·),
              siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)) ≤
      (2 * ((575 / 1000 : ℝ) * (Real.log (e / c) * sw_int_uv a b)) + ε) * Theta N spec.Vs := by
  rcases eq_or_lt_of_le hce with rfl | hce_lt
  · obtain ⟨N₀, hN₀4, hTh⟩ := Theta_pos_of_lower k
    refine ⟨N₀, hN₀4, fun N hN _ spec => ?_⟩
    have hzero : (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        (∑ p₁ ∈ siftBand N d ((dBar N d) ^ c) ((dBar N d) ^ c),
          ∑ p₂ ∈ siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b),
            ∑ p₃ ∈ (siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b)).filter (p₂ < ·),
              siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ))) = 0 :=
      Finset.sum_eq_zero fun d _ => by rw [siftBand_empty_of_eq, Finset.sum_empty, mul_zero]
    rw [hzero, div_self (by linarith), Real.log_one]
    have hThp := hTh N hN spec
    have hcoef : (0 : ℝ) ≤ 2 * ((575 / 1000 : ℝ) * (0 * sw_int_uv a b)) + ε := by linarith
    exact mul_nonneg hcoef hThp.le
  · obtain ⟨N₁, hN₁4, hM⟩ := switched_r3_master_upper k hc hce_lt (by linarith)
      (by linarith) hab hb (by linarith) hab hb false true hea ⟨rfl, rfl⟩ (by linarith) hε
    refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
    have hN2 : 2 ≤ N := by omega
    have hN1 : 1 ≤ N := by omega
    have h := hM N hN hEven spec
    have hint : ∫ u in a..b, Real.log (e / c) * Real.log (b / u) / u ^ 2 =
        Real.log (e / c) * sw_int_uv a b := by
      have hcongr : ∫ u in a..b, Real.log (e / c) * Real.log (b / u) / u ^ 2 =
          ∫ u in a..b, Real.log (e / c) * (Real.log (b / u) / u ^ 2) :=
        intervalIntegral.integral_congr fun u _ => by ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_log_b_div_div_sq (by linarith) hab.le]
    simp only [↓reduceIte, Bool.false_eq_true, hint] at h
    refine le_trans ?_ h
    refine le_of_eq (Finset.sum_congr rfl fun d _ => ?_)
    by_cases hsig : sigmaWeight N spec.Vs d = 0
    · simp [hsig]
    · have hY1 : 1 ≤ dBar N d := (Wlevel_ge_one k hN1).trans (dBar_ge_W hN2 spec hsig)
      congr 1
      refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
      rw [filter_gt_eq_self_of_le hY1 hea hp₁]

/-- Shape 4: `p₁` in `[Y^{a₁}, Y^{b₁})`, `p₂` in `[Y^{a₂}, Y^{b₂})`, `p₃` in `[Y^{a₃}, Y^{b₃})`
(covers `Gamma13`, `Gamma15`). -/
theorem switched_r3_box_upper (k : ℕ) {a₁ b₁ a₂ b₂ a₃ b₃ ε : ℝ}
    (ha1 : (1 / 5 : ℝ) ≤ a₁) (h1 : a₁ ≤ b₁) (h12 : b₁ ≤ a₂)
    (h2 : a₂ < b₂) (h23 : b₂ ≤ a₃) (h3 : a₃ ≤ b₃) (hb3 : b₃ ≤ 10 / 21)
    (hmin : (7 / 4 : ℝ) * b₂ ≤ 2 - b₁ - b₂ - b₃) (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
          ∑ p₂ ∈ siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂),
            ∑ p₃ ∈ siftBand N d ((dBar N d) ^ a₃) ((dBar N d) ^ b₃),
              siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ)) ≤
      (2 * ((575 / 1000 : ℝ) * (Real.log (b₁ / a₁) * (1 / a₂ - 1 / b₂) * Real.log (b₃ / a₃))) + ε) *
        Theta N spec.Vs := by
  rcases eq_or_lt_of_le h1 with rfl | h1_lt
  · obtain ⟨N₀, hN₀4, hTh⟩ := Theta_pos_of_lower k
    refine ⟨N₀, hN₀4, fun N hN _ spec => ?_⟩
    have hzero : (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ a₁),
          ∑ p₂ ∈ siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂),
            ∑ p₃ ∈ siftBand N d ((dBar N d) ^ a₃) ((dBar N d) ^ b₃),
              siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ))) = 0 :=
      Finset.sum_eq_zero fun d _ => by rw [siftBand_empty_of_eq, Finset.sum_empty, mul_zero]
    rw [hzero, div_self (by linarith), Real.log_one]
    have hThp := hTh N hN spec
    have hcoef : (0 : ℝ) ≤ 2 * ((575 / 1000 : ℝ) * (0 * (1 / a₂ - 1 / b₂) * Real.log (b₃ / a₃))) + ε := by linarith
    exact mul_nonneg hcoef hThp.le
  · rcases eq_or_lt_of_le h3 with rfl | h3_lt
    · obtain ⟨N₀, hN₀4, hTh⟩ := Theta_pos_of_lower k
      refine ⟨N₀, hN₀4, fun N hN _ spec => ?_⟩
      have hzero : (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
            ∑ p₂ ∈ siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂),
              ∑ p₃ ∈ siftBand N d ((dBar N d) ^ a₃) ((dBar N d) ^ a₃),
                siftCount N (d * p₁ * p₂ * p₃) (p₂ : ℝ))) = 0 :=
        Finset.sum_eq_zero fun d _ => by simp [siftBand_empty_of_eq]
      rw [hzero, div_self (by linarith), Real.log_one]
      have hThp := hTh N hN spec
      have hcoef : (0 : ℝ) ≤ 2 * ((575 / 1000 : ℝ) * (Real.log (b₁ / a₁) * (1 / a₂ - 1 / b₂) * 0)) + ε := by linarith
      exact mul_nonneg hcoef hThp.le
    · obtain ⟨N₁, hN₁4, hM⟩ := switched_r3_master_upper k ha1 h1_lt (by linarith)
        (by linarith) h2 (by linarith) (by linarith) h3_lt hb3 false false h12 h23 hmin hε
      refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
      have hN2 : 2 ≤ N := by omega
      have hN1 : 1 ≤ N := by omega
      have h := hM N hN hEven spec
      have hint : ∫ u in a₂..b₂, Real.log (b₁ / a₁) * Real.log (b₃ / a₃) / u ^ 2 =
          Real.log (b₁ / a₁) * (1 / a₂ - 1 / b₂) * Real.log (b₃ / a₃) := by
        have hcongr : ∫ u in a₂..b₂, Real.log (b₁ / a₁) * Real.log (b₃ / a₃) / u ^ 2 =
            ∫ u in a₂..b₂, (Real.log (b₁ / a₁) * Real.log (b₃ / a₃)) * ((1 : ℝ) / u ^ 2) :=
          intervalIntegral.integral_congr fun u _ => by ring
        rw [hcongr, intervalIntegral.integral_const_mul, integral_one_div_sq (by linarith) h2.le]
        ring
      simp only [Bool.false_eq_true, ↓reduceIte, hint] at h
      refine le_trans ?_ h
      refine le_of_eq (Finset.sum_congr rfl fun d _ => ?_)
      by_cases hsig : sigmaWeight N spec.Vs d = 0
      · simp [hsig]
      · have hY1 : 1 ≤ dBar N d := (Wlevel_ge_one k hN1).trans (dBar_ge_W hN2 spec hsig)
        congr 1
        refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
        rw [filter_gt_eq_self_of_le hY1 h12 hp₁]
        refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
        rw [filter_gt_eq_self_of_le hY1 h23 hp₂]

end Chen1978
