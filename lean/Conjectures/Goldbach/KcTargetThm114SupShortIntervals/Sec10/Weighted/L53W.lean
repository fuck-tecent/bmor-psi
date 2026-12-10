import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Interface
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Facts
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Reduction
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.ExpandW
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.Lemma93W

/-! Lemma 5.3 with the transition factor of Step 4 of Proposition 10.17 (owner KTw):
`Q_{Y,T} - Q^maj_{Y,T} = Σ_D (V²/D) ⟨f_D, T^♮_D f_D⟩ + O(XY L^(-E))`, over the cofactors of
both signs and without condition (c), uniformly in the weight `W : TW` and in the scale `Y`.
The proof is Pieces 1 and 2 of `KcThm26.MinRed.prop34_of_split`
(KcTargetThm26BilinearV2/Minor/Reduction.lean, origin/main), with `excision_and_abs_bound_w`
(ExpandW.lean) and `lemma93w_dyadic_sum_bound` (Lemma93W.lean) in place of the originals; the
size facts and the error budgets are copied from there. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcSec10.W

open KcThm26 KcThm26.MinRed

lemma QYw_filter {N k Y a b : ℕ} {lam : ℕ → ℝ} {η : ℝ → ℝ} {I₂ : Finset ℕ} {z : ℝ}
    {α β : ℕ → ℂ} (W : TW)
    (hα : ∀ m, ¬ (a < m ∧ m ≤ b ∧ (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N) → α m = 0) :
    QYw N k lam η (Finset.Ioc a b) I₂ α β Y W =
      QYw N k lam η ((Finset.Ioc a b).filter
        (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N)) I₂ α β Y W := by
  classical
  unfold QYw
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
  rw [sum_Ioc_eq_filter hα _ fun m hm => by simp [hm]]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact sum_Ioc_eq_filter hα _ fun r hr => by simp [hr]

lemma QmajYw_filter {N k Y a b : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ} {I₂ : Finset ℕ}
    {z : ℝ} {α β : ℕ → ℂ} (W : TW)
    (hα : ∀ m, ¬ (a < m ∧ m ≤ b ∧ (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N) → α m = 0) :
    QmajYw N k lam η ψ A₀ (Finset.Ioc a b) I₂ α β Y W =
      QmajYw N k lam η ψ A₀ ((Finset.Ioc a b).filter
        (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N)) I₂ α β Y W := by
  classical
  unfold QmajYw
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
  rw [sum_Ioc_eq_filter hα _ fun m hm => by simp [hm]]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact sum_Ioc_eq_filter hα _ fun r hr => by simp [hr]

/-- **Lemma 5.3 with weights, both signs, no condition (c).**  The sizes are `M₁ = M`,
`M₂ = N₀` (`M N₀ ≤ N`), the intervals `I₁ = (M₁', M₂'] ⊆ (M, 2M]`, `I₂ = (N₁, N₂] ⊆ (N₀, 2N₀]`;
`f_D` is formed with `star ∘ α` (the convention of `prop34_of_split`).  The mark condition is
the one of Proposition 10.17 (`B♮₀ ≥ 12 (2kι + E + 4C + 3A₀ + 3)`). -/
def Lemma53WStmt : Prop :=
  ∀ (θ₂ ζ ι : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < 1 →
  ∀ (C E A₀ : ℝ), 0 < C → 0 < E → 0 < A₀ → ∀ k : ℕ, 1 ≤ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ B₀ : ℝ, 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3) ≤ B₀ →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀' : ℕ, ∀ N : ℕ, N₀' ≤ N →
  ∀ lam : ℕ → ℝ, Family N k lam B₀ θ₂ →
  ∀ M N₀ M₁ M₂ N₁ N₂ : ℕ, (N : ℝ) ^ δ ≤ (M : ℝ) → (N : ℝ) ^ δ ≤ (N₀ : ℝ) → M * N₀ ≤ N →
    M ≤ M₁ → M₂ ≤ 2 * M → N₀ ≤ N₁ → N₂ ≤ 2 * N₀ →
  ∀ α β : ℕ → ℂ, Coeffs N C ζ M₁ M₂ N₁ N₂ α β →
  ∀ W : TW, ∀ Y : ℕ, 1 ≤ Y → (AY N k lam Y).Nonempty →
    let L := Real.log (N : ℝ)
    let J := ⌊L ^ ι⌋₊
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N)
    ‖QYw N k lam η (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂) α β Y W -
        QmajYw N k lam η ψ A₀ (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂) α β Y W -
        ∑ r ∈ DyadicR lam J Y, ((Vmass N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTw N k lam η ψ A₀ J M N₀ Y (2 ^ r) I_M (Finset.Ioc N₁ N₂)
            (fun m => star (α m)) β W‖ ≤
      C' * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) * L ^ (-E)

set_option maxHeartbeats 2000000 in
open Classical in
theorem lemma53w : Lemma53WStmt := by
  intro θ₂ ζ ι hθ0 hθ12 hθζ hζ1 hι0 hθι1 C E A₀ hC hE hA₀ k hk1 η ψ hη hψ B₀ hB δ hδ hδ2
  have hηb := hη
  have hψc := hψ
  obtain ⟨_, _, hη01⟩ := hηb
  obtain ⟨_, hψ1, hψ0, hψ_even, hψ01⟩ := hψc
  obtain ⟨C_β, hCβdef⟩ : ∃ x : ℝ, x = 2 * C := ⟨_, rfl⟩
  have hCβ : 0 < C_β := by rw [hCβdef]; linarith
  set A_Q : ℝ := E with hA_Q
  set P0 : ℝ := 2 * C_β + 3 * A₀ + A_Q with hP0def
  have hP0 : 0 ≤ P0 := by rw [hP0def]; linarith
  have hkι : ι ≤ (k : ℝ) * ι := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith
  have hBaux : 2 * P0 + ι + 10 ≤ B₀ := by rw [hP0def, hA_Q, hCβdef]; nlinarith
  have hB2 : 2 ≤ B₀ := by nlinarith
  have hB0 : 0 < B₀ := by linarith
  obtain ⟨L₀, hL₀1, hL₀⟩ := L_large (θ₂ := θ₂) (ζ := ζ) (ι := ι) (δ := δ) (ηc := 1) (k := k)
    hθ0 (by linarith only [hθ12]) hθζ hθι1 hδ one_pos hk1
  refine ⟨128, by norm_num, ⌈Real.exp L₀⌉₊ + 4, ?_⟩
  intro H hH lam hFam M N₀ M₁ M₂ N₁ N₂ hM_lo hN₀_lo hMN_le hM1 hM2 hN01 hN2 α β hCo W Y hY1 hAY_ne
  have hH_aux : ⌈Real.exp L₀⌉₊ + 4 ≤ H := hH
  have hH4 : 4 ≤ H := by omega
  have hH3 : 3 ≤ H := by omega
  intro L J I_M
  have hLdef : L = Real.log (H : ℝ) := rfl
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH4
  have hLpos : (0 : ℝ) < L := by linarith
  have hLL₀ : L₀ ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    have h1 : Real.exp L₀ ≤ (⌈Real.exp L₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp L₀⌉₊ : ℕ) : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast (by omega : ⌈Real.exp L₀⌉₊ ≤ H)
    linarith
  obtain ⟨hL20, hLθ2, hζbig, hδbig, hdybig, h6k_le_L, _, hkL⟩ := hL₀ L hLL₀
  obtain ⟨hT40, hlamk, hHsub⟩ := family_large hFam hB2 hθ12 hL20
  have hlam : 0 < lam 1 := by linarith
  have hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1) := fun i =>
    lam_one_le hFam hB0 hH3 ((i : ℕ) + 1) (by omega) (by omega)
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet H k lam i) (markSet H k lam j) :=
    fun i j hij => markSet_disjoint hFam hB0 hH3 hij
  obtain ⟨hVj_bds, hV_lo, hV_hi⟩ := Vi_bounds hFam hB0 hH4 hT40 hlamk hHsub
  obtain ⟨hα, hβ, hαsupp, _⟩ := hCo
  have hLC : L ^ C = L ^ (C_β / 2) := by rw [hCβdef]; congr 1; ring
  have hα' : ∀ m, ‖α m‖ ≤ L ^ (C_β / 2) := fun m => (hα m).trans_eq hLC
  have hβ' : ∀ n, ‖β n‖ ≤ L ^ (C_β / 2) := fun n => (hβ n).trans_eq hLC
  have hRHS_nn : 0 ≤ 128 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) * L ^ (-E) := by positivity
  set z := Real.exp (L ^ ζ) with hzdef
  set I_N := Finset.Ioc N₁ N₂ with hI_N
  -- degenerate intervals
  by_cases hMlt : M₁ < M₂
  swap
  · have hI : Finset.Ioc M₁ M₂ = ∅ := Finset.Ioc_eq_empty (by omega)
    have hIM : I_M = ∅ := by simp only [I_M, hI, Finset.filter_empty]
    have h1 : QYw H k lam η (Finset.Ioc M₁ M₂) I_N α β Y W = 0 := by
      unfold QYw; rw [hI]; simp
    have h2 : QmajYw H k lam η ψ A₀ (Finset.Ioc M₁ M₂) I_N α β Y W = 0 := by
      unfold QmajYw; rw [hI]; simp
    have h3 : ∀ D, pairTw H k lam η ψ A₀ J M N₀ Y D I_M I_N (fun m => star (α m)) β W = 0 := by
      intro D; unfold pairTw fD; rw [hIM]; simp
    rw [h1, h2]; simp only [h3, mul_zero, Finset.sum_const_zero, sub_zero, norm_zero]
    exact hRHS_nn
  by_cases hNlt : N₁ < N₂
  swap
  · have hI : I_N = ∅ := Finset.Ioc_eq_empty (by omega)
    have h1 : QYw H k lam η (Finset.Ioc M₁ M₂) I_N α β Y W = 0 := by
      unfold QYw; rw [hI]; simp
    have h2 : QmajYw H k lam η ψ A₀ (Finset.Ioc M₁ M₂) I_N α β Y W = 0 := by
      unfold QmajYw; rw [hI]; simp
    have h3 : ∀ D, pairTw H k lam η ψ A₀ J M N₀ Y D I_M I_N (fun m => star (α m)) β W = 0 := by
      intro D; unfold pairTw fD; rw [hI]; simp
    rw [h1, h2]; simp only [h3, mul_zero, Finset.sum_const_zero, sub_zero, norm_zero]
    exact hRHS_nn
  have hM12 : M₁ ≤ M₂ := hMlt.le
  have hN12 : N₁ ≤ N₂ := hNlt.le
  rw [QYw_filter (z := z) W hαsupp, QmajYw_filter (z := z) W hαsupp, Real.rpow_neg hLpos.le,
    ← div_eq_mul_inv]
  set A_Y := AY H k lam Y with hA_Y
  -- size facts
  have hMN : M₂ * N₂ ≤ 4 * H := by
    calc M₂ * N₂ ≤ (2 * M) * (2 * N₀) := Nat.mul_le_mul hM2 hN2
      _ = 4 * (M * N₀) := by ring
      _ ≤ 4 * H := by omega
  have hHδ1 : (1 : ℝ) ≤ (H : ℝ) ^ δ :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) hδ.le
  have hM_ge1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := hHδ1.trans hM_lo
    exact_mod_cast this
  have hN₀_ge1 : 1 ≤ N₀ := by
    have : (1 : ℝ) ≤ (N₀ : ℝ) := hHδ1.trans hN₀_lo
    exact_mod_cast this
  -- the scale Y
  have hY_4 : Real.exp (lam 1) < 4 * (Y : ℝ) := AY_lower hFam hB0 hH3 hk1 hdisj hAY_ne
  have hY_lo : Real.exp (lam 1) / 4 ≤ (Y : ℝ) := by linarith only [hY_4]
  have hY_hi : (Y : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) := by
    obtain ⟨a₀, ha₀⟩ := hAY_ne
    obtain ⟨⟨hYa, _⟩, _, _, _, hab⟩ := AY_mem_facts hFam hB0 hH3 hdisj ha₀
    have : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast hYa
    linarith only [this, hab]
  have hkL2 : 2 ≤ (k : ℝ) * L ^ θ₂ := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith only [this, hLθ2]
  have hY2 : 2 ≤ Y := by
    have h41 : (41 : ℝ) ≤ Real.exp (lam 1) := by
      have := Real.add_one_le_exp (lam 1); linarith only [this, hT40]
    have : (2 : ℝ) ≤ (Y : ℝ) := by linarith only [h41, hY_4]
    exact_mod_cast this
  have hz : ∀ i : Fin k, ∀ p ∈ markSet H k lam i, (p : ℝ) < Real.exp (L ^ ζ) := by
    intro i p hp
    have h1 := (mark_bounds hFam hB0 hH3 hp).2
    refine h1.trans_lt (Real.exp_lt_exp.mpr ?_)
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith only [hζbig, this, hLθ2]
  have h5Yz : 5 * (Y : ℝ) < z := by
    have he2 : (5 : ℝ) < Real.exp 2 := by
      have := Real.exp_one_gt_d9
      have h22 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [this, h22]
    calc 5 * (Y : ℝ) ≤ 5 * Real.exp (2 * (k : ℝ) * L ^ θ₂) := by linarith
      _ < Real.exp 2 * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
          mul_lt_mul_of_pos_right he2 (Real.exp_pos _)
      _ = Real.exp (2 + 2 * (k : ℝ) * L ^ θ₂) := by rw [← Real.exp_add]
      _ ≤ z := Real.exp_le_exp.mpr (by linarith only [hζbig, hkL2])
  have h4Y_sq : (4 * Y) * (4 * Y) ≤ M := by
    have he3 : (16 : ℝ) ≤ Real.exp 3 := by
      have := Real.exp_one_gt_d9
      have h33 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      nlinarith only [this, h33, Real.exp_pos 1]
    have hδL : 6 * (k : ℝ) * L ^ θ₂ ≤ δ * L := by
      have := hδbig
      rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at this
      linarith only [this]
    have hHδ : (H : ℝ) ^ δ = Real.exp (δ * L) := by
      rw [Real.rpow_def_of_pos (by positivity), hLdef, mul_comm]
    have h1 : (((4 * Y) * (4 * Y) : ℕ) : ℝ) ≤ (M : ℝ) := by
      push_cast
      calc 4 * (Y : ℝ) * (4 * (Y : ℝ)) = 16 * ((Y : ℝ) * (Y : ℝ)) := by ring
        _ ≤ Real.exp 3 * (Real.exp (2 * (k : ℝ) * L ^ θ₂) * Real.exp (2 * (k : ℝ) * L ^ θ₂)) :=
            mul_le_mul he3 (mul_le_mul hY_hi hY_hi (Nat.cast_nonneg _) (Real.exp_pos _).le)
              (by positivity) (Real.exp_pos _).le
        _ = Real.exp (3 + 4 * (k : ℝ) * L ^ θ₂) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (δ * L) := Real.exp_le_exp.mpr (by linarith only [hδL, hkL2])
        _ = (H : ℝ) ^ δ := hHδ.symm
        _ ≤ (M : ℝ) := hM_lo
    exact_mod_cast h1
  have h4Y_le_H : 4 * Y ≤ H := by
    have h1 : 4 * Y ≤ (4 * Y) * (4 * Y) := Nat.le_mul_self (4 * Y)
    have h2 : M ≤ M * N₀ := Nat.le_mul_of_pos_right M (by omega)
    omega
  have hY8 : 8 ≤ Y := by
    have h41 : (41 : ℝ) ≤ Real.exp (lam 1) := by
      have := Real.add_one_le_exp (lam 1); linarith only [this, hT40]
    have : (8 : ℝ) ≤ (Y : ℝ) := by linarith only [h41, hY_4]
    exact_mod_cast this
  have hN2_le_H : N₂ ≤ H := by
    have hM2' : 2 ≤ M := le_trans (by nlinarith) h4Y_sq
    calc N₂ ≤ 2 * N₀ := hN2
      _ ≤ M * N₀ := Nat.mul_le_mul_right N₀ hM2'
      _ ≤ H := hMN_le
  -- Setup V, J, R, DyadicR
  let V := Vmass H k lam
  have hJ_ge1 : 1 ≤ J := Nat.le_floor (by
    push_cast; exact Real.one_le_rpow hL.le hι0.le)
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  have hVsq_le_L : V ^ 2 ≤ L := by
    calc V ^ 2 ≤ ((6 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ hV_pos.le hV_hi 2
      _ = (6 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
      _ ≤ L := h6k_le_L
  -- Bounds on log(4*Y), DyadicR.card, and 2 * R
  have hlog4Y : Real.log ((4 * Y : ℕ) : ℝ) ≤ 3 * (k : ℝ) * L ^ θ₂ := by
    have h4Y_le : ((4 * Y : ℕ) : ℝ) ≤ Real.exp (2 + 2 * (k : ℝ) * L ^ θ₂) := by
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.exp_one_gt_d9
        have h22 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [this, h22]
      push_cast
      calc 4 * (Y : ℝ) ≤ Real.exp 2 * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
            mul_le_mul he2 hY_hi (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (2 + 2 * (k : ℝ) * L ^ θ₂) := by rw [← Real.exp_add]
    have := (Real.log_le_log (by positivity) h4Y_le).trans_eq (Real.log_exp _)
    linarith only [this, hkL2]
  have hJ_le_r : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hLθι1 : 1 ≤ L ^ (θ₂ + ι) := Real.one_le_rpow hL.le (by linarith)
  -- error budgets
  have hlog2H : Real.log (2 * (H : ℝ)) + 1 ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have h1 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    have h2 : Real.exp 20 ≥ 2 := by have := Real.add_one_le_exp (20 : ℝ); linarith only [this]
    linarith only [h1, h2, hL20]
  have hlog2H_nn : 0 ≤ Real.log (2 * (H : ℝ)) + 1 := by
    have : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
      linarith only [this])
    linarith only [this]
  have hlog4 : (Real.log (2 * (H : ℝ)) + 1) ^ 4 ≤ 16 * L ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (Real.log (2 * (H : ℝ)) + 1) ^ 4 ≤ (2 * L) ^ 4 := pow_le_pow_left₀ hlog2H_nn hlog2H 4
      _ = 16 * L ^ 4 := by ring
  have hlamB : B₀ * Real.log L ≤ lam 1 := hFam.1
  have hErr1_le1 : 10000 * (k : ℝ) * L ^ (2 * C_β + 3 * A₀ + A_Q) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 *
      Real.exp (-(lam 1) / 2) ≤ 1 := by
    have he : Real.exp (-(lam 1) / 2) ≤ L ^ (-(B₀ / 2)) := by
      rw [neg_div]
      exact exp_neg_le_rpow hLpos (by linarith only [hlamB])
    have hsav := pow_saving (L := L) (B := B₀ / 2) (c := P0 + 4) (K := 160000 * (k : ℝ))
      hL.le (by positivity) (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith only [this, hkL]) (by linarith only [hBaux, hP0, hι0])
    have hP : L ^ (2 * C_β + 3 * A₀ + A_Q) * L ^ (4 : ℝ) = L ^ (P0 + 4) := by
      rw [← Real.rpow_add hLpos]
    calc 10000 * (k : ℝ) * L ^ (2 * C_β + 3 * A₀ + A_Q) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 *
          Real.exp (-(lam 1) / 2)
        ≤ 10000 * (k : ℝ) * L ^ (2 * C_β + 3 * A₀ + A_Q) * (16 * L ^ (4 : ℝ)) * L ^ (-(B₀ / 2)) := by
          gcongr
      _ = 160000 * (k : ℝ) * (L ^ (2 * C_β + 3 * A₀ + A_Q) * L ^ (4 : ℝ)) * L ^ (-(B₀ / 2)) := by ring
      _ ≤ 1 := by rw [hP]; exact hsav
  have hErr2_le1 : 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * 1536 *
      L ^ (2 * C_β + 3 * A₀ + A_Q) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-(lam 1)) ≤ 1 := by
    have he : Real.exp (-(lam 1)) ≤ L ^ (-B₀) := exp_neg_le_rpow hLpos hlamB
    have hι1 : ι < 1 := by linarith only [hθι1, hθ0]
    have hJ2 : (J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6) ≤ 15 * L ^ (ι + 1) := by
      have h1 : (J : ℝ) ^ 2 ≤ L ^ (ι + 1) := by
        calc (J : ℝ) ^ 2 ≤ (L ^ ι) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJ_le_r 2
          _ = L ^ (ι + ι) := by rw [Real.rpow_add hLpos]; ring
          _ ≤ L ^ (ι + 1) := Real.rpow_le_rpow_of_exponent_le hL.le (by linarith only [hι1])
      have h2 : (J : ℝ) * (8 * L + 6) ≤ L ^ ι * (14 * L) :=
        mul_le_mul hJ_le_r (by linarith only [hL]) (by positivity) (by positivity)
      have h3 : L ^ ι * (14 * L) = 14 * L ^ (ι + 1) := by
        rw [Real.rpow_add hLpos, Real.rpow_one]; ring
      linarith only [h1, h2, h3]
    have hsav := pow_saving (L := L) (B := B₀) (c := P0 + 5 + ι) (K := 11059200 * (k : ℝ))
      hL.le (by positivity) hkL (by linarith only [hBaux, hP0])
    have hP : L ^ (ι + 1) * L ^ (2 * C_β + 3 * A₀ + A_Q) * L ^ (4 : ℝ) = L ^ (P0 + 5 + ι) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; rw [hP0def]; ring
    calc 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * 1536 *
          L ^ (2 * C_β + 3 * A₀ + A_Q) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-(lam 1))
        ≤ 30 * (k : ℝ) * (15 * L ^ (ι + 1)) * 1536 *
          L ^ (2 * C_β + 3 * A₀ + A_Q) * (16 * L ^ (4 : ℝ)) * L ^ (-B₀) := by gcongr
      _ = 11059200 * (k : ℝ) * (L ^ (ι + 1) * L ^ (2 * C_β + 3 * A₀ + A_Q) * L ^ (4 : ℝ)) *
          L ^ (-B₀) := by ring
      _ ≤ 1 := by rw [hP]; exact hsav
  -- Piece 1: Excision & absolute bound
  have hAY_sub : A_Y ⊆ Finset.Icc Y (4 * Y) := by
    rw [hA_Y]; unfold AY; exact Finset.filter_subset _ _
  have hAY_props : ∀ a ∈ A_Y,
      (Y ≤ a ∧ a ≤ 4 * Y) ∧ Nat.Coprime a H ∧ a.primeFactors.card = k ∧
      (∀ p : ℕ, p.Prime → p ∣ a → Real.exp (lam 1) < (p : ℝ) ∧ (p : ℝ) < z) := by
    intro a ha
    obtain ⟨h1, h2, h3, h4, _⟩ := AY_mem_facts hFam hB0 hH3 hdisj ha
    refine ⟨h1, h2, h3, fun p hp hpa => ?_⟩
    obtain ⟨i, hi⟩ := h4 p hp hpa
    exact ⟨(mark_bounds hFam hB0 hH3 hi).1, hz i p hi⟩
  obtain ⟨hPiece1_raw, hAbs_raw⟩ := excision_and_abs_bound_w (H := H) (M := M) (N₀ := N₀)
    (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y) (C_β := C_β) (A₀ := A₀) (T := lam 1)
    (z := z) (η := η) (ψ := ψ) (A_Y := A_Y) (α := α) (β := β)
    hH4 hA₀ hk1 hCβ hlam.le hη01 hψ1 hψ0 hψ01 hAY_sub hAY_props hM_ge1 hN₀_ge1 hM1 hM12 hM2
    hN01 hN12 hN2 hMN hY8 hY_lo h5Yz h4Y_sq hα' hβ' W
  have hMN_Y_nn : 0 ≤ ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) := by positivity
  have hLAQ_pos : 0 < L ^ A_Q := Real.rpow_pos_of_pos hLpos A_Q
  have hpow : L ^ (2 * C_β + 3 * A₀) = L ^ (2 * C_β + 3 * A₀ + A_Q) / L ^ A_Q := by
    rw [eq_div_iff hLAQ_pos.ne', ← Real.rpow_add hLpos]
  have hM64 : ((64 * M : ℕ) : ℝ) = 64 * (M : ℝ) := by push_cast; ring
  rw [hM64] at hPiece1_raw hAbs_raw
  have hb1 : 10000 * (k : ℝ) * (64 * (M : ℝ)) * (N₀ : ℝ) * (Y : ℝ) * L ^ (2 * C_β + 3 * A₀) *
      (Real.log (2 * (H : ℝ)) + 1) ^ 4 * Real.exp (-(lam 1) / 2) ≤
      64 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
    rw [hpow]
    have hrw : 10000 * (k : ℝ) * (64 * (M : ℝ)) * (N₀ : ℝ) * (Y : ℝ) *
          (L ^ (2 * C_β + 3 * A₀ + A_Q) / L ^ A_Q) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 *
          Real.exp (-(lam 1) / 2) =
        (10000 * (k : ℝ) * L ^ (2 * C_β + 3 * A₀ + A_Q) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 *
          Real.exp (-(lam 1) / 2)) * (64 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) := by ring
    rw [hrw]
    have h64 : 0 ≤ 64 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by positivity
    simpa [one_mul] using mul_le_mul_of_nonneg_right hErr1_le1 h64
  have hPiece1 := hPiece1_raw.trans hb1
  -- Piece 2: Lemma 9.3 dyadic sum bound
  have hPiece2_raw := lemma93w_dyadic_sum_bound (η := η) (ψ := ψ) (A₀ := A₀) (ζ := ζ)
    hH4 hk1 hJ_ge1 hdisj hlam hle hM1 hM2 hN01 hN2 hN2_le_H hY1 h4Y_le_H hz
    (fun i => (hVj_bds i).1) α β W hAY_ne
  have hPiece2 := hPiece2_raw.trans (mul_le_mul_of_nonneg_left hAbs_raw (by positivity))
  have hb2 : (30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1))) *
        (1536 * (64 * (M : ℝ)) * (N₀ : ℝ) * (Y : ℝ) * L ^ (2 * C_β + 3 * A₀) *
          (Real.log (2 * (H : ℝ)) + 1) ^ 4) ≤
      64 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
    rw [hpow]
    have hrw : (30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1))) *
          (1536 * (64 * (M : ℝ)) * (N₀ : ℝ) * (Y : ℝ) * (L ^ (2 * C_β + 3 * A₀ + A_Q) / L ^ A_Q) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 4) =
        (30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * 1536 *
          L ^ (2 * C_β + 3 * A₀ + A_Q) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 *
          Real.exp (-(lam 1))) * (64 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) := by ring
    rw [hrw]
    have h64 : 0 ≤ 64 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by positivity
    simpa [one_mul] using mul_le_mul_of_nonneg_right hErr2_le1 h64
  have hPiece2' := hPiece2.trans hb2
  have key := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hPiece1 hPiece2')
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · congr 1
  · rw [hA_Q]; ring

end KcSec10.W
