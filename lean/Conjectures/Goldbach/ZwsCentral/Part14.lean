import Conjectures.Goldbach.ZwsCentral.Part12

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

-- FixedLow.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset SpectralChen.Matrix Real Filter
open scoped Classical

theorem mesh_control {δ η : ℝ} (hδ : 0 < δ) (hd : δ < 1) (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∃ K : ℕ, 4 ≤ K ∧
      ((edges N K).card:ℝ) ≤ 10*(N:ℝ)^(1-δ/6) ∧
      ∀ S ⊆ Icc 1 N, ((cells S K).card:ℝ) ≤ 4*(N:ℝ)^(δ/6+η) := by
  have hl := (tendsto_rpow_atTop (show 0 < δ/6 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop 4),
    log_loss_eventually 1 logScale_pos he, eventually_ge_atTop 1] with N hN hL h₁
  change 4 ≤ (N:ℝ)^(δ/6) at hN
  have hp : 0 < (N:ℝ) := by exact_mod_cast h₁
  let K := ⌈(N:ℝ)^(δ/6)⌉₊
  have hk : (N:ℝ)^(δ/6) ≤ K := Nat.le_ceil _
  have hk' : (K:ℝ) ≤ 2*(N:ℝ)^(δ/6) :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ)^(δ/6))).le.trans (by linarith)
  have hk₄ : 4 ≤ K := by exact_mod_cast hN.trans hk
  refine ⟨K,hk₄,?_,?_⟩
  · have ht : ((3*N/K : ℕ):ℝ) ≤ 3*(N:ℝ)^(1-δ/6) := by
      apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)^(δ/6) by positivity)
      calc
        _ ≤ ((3*N/K : ℕ):ℝ)*K := mul_le_mul_of_nonneg_left hk (by positivity)
        _ ≤ 3*(N:ℝ) := by exact_mod_cast Nat.div_mul_le_self (3*N) K
        _ = _ := by rw [mul_assoc, ← rpow_add hp, sub_add_cancel, rpow_one]
    have hq := one_le_rpow (show 1 ≤ (N:ℝ) by exact_mod_cast h₁)
      (show 0 ≤ 1-δ/6 by linarith)
    refine (Nat.cast_le.mpr (edges_card N K)).trans ?_
    push_cast
    linarith
  · intro S hS
    have ht := Real.natLog_le_logb N 2
    rw [logb, div_eq_mul_inv, Nat.cast_ofNat] at ht
    have h₂ : 0 < log 2 := log_pos (by norm_num)
    have h₃ := log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast h₁)
    have h₄ : 0 < (log 2)⁻¹ := by positivity
    rw [pow_one,logScale] at hL
    have hb : ((Nat.log 2 N:ℕ):ℝ)+1 ≤ (N:ℝ)^η := by nlinarith
    refine (Nat.cast_le.mpr (cells_card (by omega : 0 < K) hS)).trans ?_
    push_cast
    rw [rpow_add hp]
    exact (mul_le_mul hb (mul_le_mul_of_nonneg_left hk' (by norm_num : (0:ℝ) ≤ 2))
      (by positivity) (by positivity)).trans_eq (by ring)

theorem lowD_scales {N δ η : ℝ} (hp : 0 < N) :
    2*(N*(10*N^(1-δ/6)*(N^η*N^η)^2)) +
    2*((4*N^(δ/6+η))^2*(N^η*(64*N^(2-δ/2+η)))) =
    2068*N^(2-δ/6+4*η) := by
  have h₁ : N*N^(1-δ/6)*(N^η*N^η)^2 = N^(2-δ/6+4*η) := by
    rw [← rpow_add hp, ← rpow_natCast _ 2, ← rpow_mul hp.le]
    nth_rw 1 [← rpow_one N]
    rw [← rpow_add hp, ← rpow_add hp]
    congr 1
    push_cast
    ring
  have h₂ : (N^(δ/6+η))^2*N^η*N^(2-δ/2+η) = N^(2-δ/6+4*η) := by
    rw [← rpow_natCast _ 2, ← rpow_mul hp.le, ← rpow_add hp, ← rpow_add hp]
    congr 1
    push_cast
    ring
  linear_combination 20*h₁ + 2048*h₂

theorem two_squares (a b : ℂ) : ‖a‖^2 ≤ 2*‖a-b‖^2 + 2*‖b‖^2 := by
  have h : ‖a‖ ≤ ‖a-b‖ + ‖b‖ := by
    simpa using norm_add_le (a-b) b
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (by nlinarith [sq_nonneg (‖a-b‖-‖b‖)])

theorem lowD (b : Band) (hb : b.size ≤ 1/2) {δ ε : ℝ}
    (hδ : 0 < δ) (hd : δ < 1) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      (∑ χ ∈ middleChars N δ, ‖unitTransform (center N) (b.weight N) χ‖^2) ≤
        (N:ℝ)^(2-δ/6+ε) := by
  let η := ε/8
  have he : 0 < η := by unfold η; positivity
  have hl := (tendsto_rpow_atTop (show 0 < ε/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop 2068), eventually_ge_atTop 1,
    mesh_control hδ hd he, cf_subpower b he, tau_subpower he, moved_middle_bound b hb he]
    with N hL hN hm ha ht hu
  intro _
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  obtain ⟨K,hk,h₁,h₂⟩ := hm
  have hv := moved_error b (by positivity) ha ht hk δ
  let A := unitTransform (center N) (b.weight N) (N:=N)
  let B := unitTransform (rows N) (movedRow N K (b.mods N) (b.cf N)) (N:=N)
  calc
    _ ≤ ∑ χ ∈ middleChars N δ, (2*‖A χ-B χ‖^2 + 2*‖B χ‖^2) :=
      sum_le_sum fun χ _ => two_squares (A χ) (B χ)
    _ ≤ 2*((N:ℝ)*((edges N K).card*((N:ℝ)^η*(N:ℝ)^η)^2)) +
        2*(((cells (b.mods N) K).card:ℝ)^2 * (tau N * (64*(N:ℝ)^(2-δ/2+η)))) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num))
        (mul_le_mul_of_nonneg_left (hu K hk δ) (by norm_num))
    _ ≤ 2068*(N:ℝ)^(2-δ/6+4*η) := by
      rw [← lowD_scales hp]
      have hc := h₂ (b.mods N) (filter_subset _ _)
      have hh := ht N hN le_rfl
      have hn := tau_nonneg N
      gcongr
    _ ≤ _ := by
      change 2068 ≤ (N:ℝ)^(ε/2) at hL
      refine (mul_le_mul_of_nonneg_right hL (by positivity :
        0 ≤ (N:ℝ)^(2-δ/6+4*η))).trans_eq ?_
      rw [← rpow_add hp]
      unfold η
      congr 1
      ring

end SpectralChen.LargeSieve
end
end
