import Conjectures.Goldbach.KcTargetCor110ShortList.SubsetMajor
import Conjectures.Goldbach.KcTargetCor110ShortList.SubsetMoment
import Conjectures.Goldbach.KcTargetCor110ShortList.SubsetBad
import Conjectures.Goldbach.KcTargetCor110ShortList.SubsetPerron
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.SingleScale
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorReduction

namespace GoldbachCor110

open Classical Finset Complex Filter KcThm26 KcThm26.MinRed GoldbachPowers113.Endpoint

noncomputable section

def RoughMinorAtUnif (θ₂ ζ C E A₀ B₀ : ℝ) (k : ℕ) (ψ : ℝ → ℝ) : Prop :=
  ∀ (δ ηc : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < ηc → ηc ≤ 1 / 2 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
  Real.exp ((Real.log (N : ℝ)) ^ ζ) ≤ (N : ℝ) ^ δ →
  ∀ (η : ℝ → ℝ), (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
  ∀ lam : ℕ → ℝ, Family N k lam B₀ θ₂ →
  ∀ M₁ M₂ a b c₂ d₂ : ℕ, Ranges N δ ηc M₁ M₂ a b c₂ d₂ →
  ∀ α β : ℕ → ℂ, Coeffs N C ζ a b c₂ d₂ α β →
  (∀ n ∈ Finset.Ioc c₂ d₂, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n →
    Real.exp ((Real.log (N : ℝ)) ^ ζ) < p) →
  ∀ Y : ℕ, 1 ≤ Y → (AY N k lam Y).Nonempty →
    ‖((QY N k lam η (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajY N k lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E)

set_option maxHeartbeats 3200000 in
theorem sharp_minor_of_moment_unif {θ₂ ζ ι ϱ C E E₀ A₀ B₀ : ℝ} {k : ℕ} {ψ : ℝ → ℝ}
    (hθ0 : 0 < θ₂) (hθ12 : θ₂ < 1 / 2) (hθζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (hι0 : 0 < ι) (hθιϱ : θ₂ + ι < ϱ) (hϱ : ϱ < 1 - θ₂)
    (hC : 0 < C) (hE : 0 < E) (hE₀ : 0 < E₀) (hF : E₀ = E + 4 * C - 2 * ζ)
    (hA₀ : 0 < A₀) (hk1 : 1 ≤ k) (hB2 : 2 ≤ B₀)
    (hBb : 50 * (2 * (k : ℝ) * ι + (E + 2) + 4 * C + 3 * A₀ + 3) ≤ B₀)
    (hBaux' : 2 * (4 * C + 3 * A₀ + E) + ι + 10 ≤ B₀)
    (hψ : IsCutoff ψ)
    (hContr : SharpMomentAtUnif θ₂ ζ ι ϱ E₀ A₀ B₀ k ψ) :
    RoughMinorAtUnif θ₂ ζ C E A₀ B₀ k ψ := by
  have hψc := hψ
  obtain ⟨_, hψ1, hψ0, hψ_even, hψ01⟩ := hψc
  obtain ⟨C_β, hCβdef⟩ : ∃ x : ℝ, x = 2 * C := ⟨_, rfl⟩
  have hCβ : 0 < C_β := by rw [hCβdef]; linarith
  set A_Q : ℝ := E with hA_Q
  set E_bad : ℝ := A_Q + 2 with hE_baddef
  have hE_bad : 0 < E_bad := by rw [hE_baddef]; linarith
  set P0 : ℝ := 2 * C_β + 3 * A₀ + A_Q with hP0def
  have hP0 : 0 ≤ P0 := by rw [hP0def]; linarith
  have hBaux : 2 * P0 + ι + 10 ≤ B₀ := by dsimp [P0, A_Q]; rw [hCβdef]; linarith only [hBaux']
  have hB0 : 0 < B₀ := by linarith
  intro δ ηc hδ hδ2 hηc _hηc2
  obtain ⟨C₄, hC₄, H₀_4, _, hContr_app⟩ := hContr δ hδ hδ2
  obtain ⟨C₂, hC₂, H₀_2, _, hTrans_app⟩ := sharpTransfer_unif θ₂ ζ ι ϱ hθ0 hθ12 hθζ hζ1 hι0
    hθιϱ hϱ A₀ hA₀ k hk1 E₀ hE₀ ψ hψ B₀ hB2 δ hδ hδ2
  obtain ⟨C₁, hC₁, H₀_1, _, hBad_app⟩ := sharpBad_unif θ₂ ζ ι ϱ hθ0 hθ12 hθζ hζ1 hι0
    hθιϱ hϱ A₀ hA₀ k hk1 C E_bad hC hE_bad ψ hψ B₀ hB2 hBb δ hδ hδ2
  obtain ⟨K, hK, henergy⟩ := marked_endpoints
  have hKp : 0 < K := zero_lt_one.trans_le hK
  let W := ((6 : ℝ) ^ k) ^ 2 * (1040 * Real.exp (9 * (k : ℝ)) * K * (C₂ + 15 * C₄ + 1) *
    Real.exp (2 * ζ * (θ₂ + ι)⁻¹))
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨L₀, _hL₀1, hL₀⟩ := L_large (θ₂ := θ₂) (ζ := ζ) (ι := ι) (δ := δ) (ηc := ηc) (k := k)
    hθ0 (by linarith only [hθ12]) hθζ (by linarith only [hθιϱ, hϱ, hθ0]) hδ hηc hk1
  set C_tot : ℝ := 2 + C₁ + W * (6 * Real.exp ((θ₂ + ι)⁻¹)) with hC_totdef
  have hC_tot : 0 < C_tot := by rw [hC_totdef]; positivity
  refine ⟨C_tot, hC_tot, max (max H₀_4 H₀_2) (max H₀_1 (⌈Real.exp L₀⌉₊ + 4)), ?_⟩
  intro H _ hH hroughMax η hη01 lam hFam M N₀ M₁ M₂ N₁ N₂ hRanges α β hCo hbrough Y hY1 hAY_ne
  have hH_4 : H₀_4 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hH_2 : H₀_2 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hH_1 : H₀_1 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH
  have hH_aux : ⌈Real.exp L₀⌉₊ + 4 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH
  have hH4 : 4 ≤ H := by omega
  have hH3 : 3 ≤ H := by omega
  set L := Real.log (H : ℝ) with hLdef
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH4
  have hLpos : (0 : ℝ) < L := by linarith
  have hLL₀ : L₀ ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    have h1 : Real.exp L₀ ≤ (⌈Real.exp L₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp L₀⌉₊ : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp L₀⌉₊ ≤ H)
    linarith
  obtain ⟨hL20, hLθ2, hζbig, hδbig, hdybig, h6k_le_L, hηL, hkL⟩ := hL₀ L hLL₀
  obtain ⟨hT40, hlamk, hHsub⟩ := family_large hFam hB2 hθ12 hL20
  have hlam : 0 < lam 1 := by linarith
  have hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1) := fun i =>
    lam_one_le hFam hB0 hH3 ((i : ℕ) + 1) (by omega) (by omega)
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet H k lam i) (markSet H k lam j) :=
    fun i j hij => markSet_disjoint hFam hB0 hH3 hij
  obtain ⟨hVj_bds, hV_lo, hV_hi⟩ := Vi_bounds hFam hB0 hH4 hT40 hlamk hHsub
  obtain ⟨hM_lo, hN₀_lo, hηN, _hMN_le, hM1, hM2, hN01, hN2, hcond⟩ := hRanges
  obtain ⟨hα, hβ, hαsupp, _⟩ := hCo
  have hLC : L ^ C = L ^ (C_β / 2) := by rw [hCβdef]; congr 1; ring
  have hα' : ∀ m, ‖α m‖ ≤ L ^ (C_β / 2) := fun m => (hα m).trans_eq hLC
  have hβ' : ∀ n, ‖β n‖ ≤ L ^ (C_β / 2) := fun n => (hβ n).trans_eq hLC
  have hRHS_nn : 0 ≤ C_tot * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) * L ^ (-E) := by positivity
  by_cases hM12 : M₁ ≤ M₂
  swap
  · have hI : Finset.Ioc M₁ M₂ = ∅ := Finset.Ioc_eq_empty (by omega)
    have h1 : QY H k lam η (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂) α β Y = 0 := by
      unfold QY SY; rw [hI]; simp
    have h2 : QmajY H k lam η ψ A₀ (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂) α β Y = 0 := by
      unfold QmajY; rw [hI]; simp
    rw [h1, h2]; simpa using hRHS_nn
  by_cases hN12 : N₁ ≤ N₂
  swap
  · have hI : Finset.Ioc N₁ N₂ = ∅ := Finset.Ioc_eq_empty (by omega)
    have h1 : QY H k lam η (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂) α β Y = 0 := by
      unfold QY SY; rw [hI]; simp
    have h2 : QmajY H k lam η ψ A₀ (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂) α β Y = 0 := by
      unfold QmajY; rw [hI]; simp
    rw [h1, h2]; simpa using hRHS_nn
  by_cases hMlt : M₁ < M₂
  swap
  · have hI : Finset.Ioc M₁ M₂ = ∅ := Finset.Ioc_eq_empty (by omega)
    have h1 : QY H k lam η (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂) α β Y = 0 := by
      unfold QY SY; rw [hI]; simp
    have h2 : QmajY H k lam η ψ A₀ (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂) α β Y = 0 := by
      unfold QmajY; rw [hI]; simp
    rw [h1, h2]; simpa using hRHS_nn
  by_cases hNlt : N₁ < N₂
  swap
  · have hI : Finset.Ioc N₁ N₂ = ∅ := Finset.Ioc_eq_empty (by omega)
    have h1 : QY H k lam η (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂) α β Y = 0 := by
      unfold QY SY; rw [hI]; simp
    have h2 : QmajY H k lam η ψ A₀ (Finset.Ioc M₁ M₂) (Finset.Ioc N₁ N₂) α β Y = 0 := by
      unfold QmajY; rw [hI]; simp
    rw [h1, h2]; simpa using hRHS_nn
  set z := Real.exp (L ^ ζ) with hzdef
  rw [QY_filter (z := z) hαsupp, QmajY_filter (z := z) hαsupp, Real.rpow_neg hLpos.le,
    ← div_eq_mul_inv]
  set I_M := (Finset.Ioc M₁ M₂).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    with hI_M
  set I_N := Finset.Ioc N₁ N₂ with hI_N
  set A_Y := AY H k lam Y with hA_Y
  have hMN : M₂ * N₂ < H := by
    have h1 := hcond M₂ (Finset.mem_Ioc.mpr ⟨hMlt, le_rfl⟩) N₂ (Finset.mem_Ioc.mpr ⟨hNlt, le_rfl⟩)
    have h2 : ((M₂ * N₂ : ℕ) : ℝ) < (H : ℝ) := by
      push_cast
      have : (1 - ηc) * (H : ℝ) < (H : ℝ) := by
        have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
        have := mul_pos hηc hHpos
        linarith only [this]
      linarith only [h1, this]
    exact_mod_cast h2
  have hHδ1 : (1 : ℝ) ≤ (H : ℝ) ^ δ :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) hδ.le
  have hM_ge1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := hHδ1.trans hM_lo
    exact_mod_cast this
  have hN₀_ge1 : 1 ≤ N₀ := by
    have : (1 : ℝ) ≤ (N₀ : ℝ) := hHδ1.trans hN₀_lo
    exact_mod_cast this
  have hMN_lt : M * N₀ < H := lt_of_le_of_lt (Nat.mul_le_mul (hM1.trans hM12) (hN01.trans hN12)) hMN
  have hN2_le_H : N₂ ≤ H := by
    have hM2_ge1 : 1 ≤ M₂ := by omega
    calc N₂ = 1 * N₂ := (one_mul N₂).symm
      _ ≤ M₂ * N₂ := Nat.mul_le_mul_right N₂ hM2_ge1
      _ ≤ H := hMN.le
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
  have hHYMN : (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by
    have hL2 : L ^ 2 ≤ Real.exp (lam 1) := by
      have h1 : B₀ * Real.log L ≤ lam 1 := hFam.1
      have h2 : 2 * Real.log L ≤ B₀ * Real.log L :=
        mul_le_mul_of_nonneg_right hB2 (Real.log_nonneg hL.le)
      calc L ^ 2 = Real.exp (2 * Real.log L) := by
            rw [← Real.exp_log hLpos, ← Real.exp_nat_mul, Real.log_exp]; push_cast; ring_nf
        _ ≤ Real.exp (lam 1) := Real.exp_le_exp.mpr (by linarith only [h1, h2])
    have hYL : L ^ 2 / 4 ≤ (Y : ℝ) := by linarith only [hL2, hY_lo]
    have hηL2 : 1 ≤ ηc * (L ^ 2 / 4) := by nlinarith only [hηL, hL, hηc]
    have hHpos : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg _
    calc (H : ℝ) ≤ (ηc * (L ^ 2 / 4)) * (H : ℝ) := by nlinarith only [hηL2, hHpos]
      _ = (L ^ 2 / 4) * (ηc * (H : ℝ)) := by ring
      _ ≤ (Y : ℝ) * ((M : ℝ) * (N₀ : ℝ)) :=
          mul_le_mul hYL hηN (by positivity) (Nat.cast_nonneg _)
      _ = (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by ring
  let V := Vmass H k lam
  let J := ⌊L ^ ι⌋₊
  let m_exp := ⌊(ϱ * Real.log L / Real.log 2)⌋₊
  let R := 2 ^ m_exp
  have hJ_ge1 : 1 ≤ J := Nat.le_floor (by
    push_cast; exact Real.one_le_rpow hL.le hι0.le)
  have hR_ge1 : 1 ≤ R := Nat.one_le_pow m_exp 2 (by norm_num)
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  have hVsq_le_L : V ^ 2 ≤ L := by
    calc V ^ 2 ≤ ((6 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ hV_pos.le hV_hi 2
      _ = (6 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
      _ ≤ L := h6k_le_L
  let P := markSet H k lam
  let V_i := fun i : Fin k => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
  let isProdCard := fun (m c : ℕ) =>
    ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧
      c = ∏ i, ∏ p ∈ S i, p
  let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ majorArcs L A₀ Y
  let H_min := fun (t : ℤ) (a b : ℕ) =>
    if (H : ℤ) ∣ t then
      ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
        MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
          (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
            (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
    else 0
  let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
  let inFiber := fun (g : ℕ) (v : ℕ × ℕ) =>
    (H : ℤ) ∣ (v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ) ∧
      Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
  let r_fib := fun (g : ℕ) (v : ℕ × ℕ) =>
    (((((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
  let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
  let isProdOn := fun (U : Finset (Fin k)) (n : ℕ) =>
    ∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ P i) ∧ n = ∏ i ∈ U, f i
  let goodState_of := fun (D : ℕ) (c : ℕ) (r : ℝ) =>
    (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
      ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
        (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
    (∀ I : Finset (Fin k), ∀ hI : I.Nonempty,
      let i_star := I.max' hI
      let lam_star := lam ((i_star : ℕ) + 1)
      let Z_set := (Finset.Icc 1 H).filter (isProdOn (I.erase i_star))
      let T_set := (Finset.Icc 1 H).filter (isProdOn (Finset.univ \ I))
      let V_out := ∏ i ∈ Finset.univ \ I, V_i i
      let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
        (fun b => c / b)
      let badT := fun (Tf : ℕ) =>
        ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
          d₁ * Z₁ ≠ d₂ * Z₂ ∧
          distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
            100 * Real.exp (-lam_star)
      ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
  let pairT_of := fun (D : ℕ) =>
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let S_fiber := fun (g : ℕ) =>
      (B_D.filter (inFiber g)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
      if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then star (α (u.1.1 / u.2)) * β u.1.2 else 0
    ∑ g ∈ Finset.range H, (κ_J : ℂ) *
      ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_T u u' * f_D u'
  let pairA_of := fun (D : ℕ) =>
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let S_fiber := fun (g : ℕ) =>
      (B_D.filter (inFiber g)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let K_A := fun (g : ℕ) (u u' : (ℕ × ℕ) × ℕ) =>
      if goodState_of D u.2 (r_fib g u.1) ∧ goodState_of D u'.2 (r_fib g u'.1) then K_T u u' else 0
    let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
      if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then star (α (u.1.1 / u.2)) * β u.1.2 else 0
    ∑ g ∈ Finset.range H, (κ_J : ℂ) *
      ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_A g u u' * f_D u'
  let isPrim := fun (a b m r n s : ℕ) =>
    Nat.Coprime a b ∧ Nat.Coprime b s ∧ Nat.Coprime a n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
  let S_Y_min_prim : ℂ :=
    ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      if isPrim a b m r n s then
        ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
          α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
      else 0
  let DyadicR := (Finset.range (Nat.log 2 ((4 * Y) ^ (2 * J)) + 1)).filter
    (fun r => Real.exp ((J : ℝ) * lam 1) / 2 ≤ ((2 ^ r : ℕ) : ℝ))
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
  have hDyadic_card : (DyadicR.card : ℝ) ≤ L := by
    have hcard1 : DyadicR.card ≤ Nat.log 2 ((4 * Y) ^ (2 * J)) + 1 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hlog_bd : (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) ≤ 12 * (k : ℝ) * L ^ (θ₂ + ι) := by
      have hpow_le : ((2 : ℝ) ^ Nat.log 2 ((4 * Y) ^ (2 * J))) ≤ (((4 * Y) ^ (2 * J) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4 * Y ≠ 0))
      have hlog_ineq : (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) * Real.log 2 ≤
          (2 * (J : ℝ)) * Real.log ((4 * Y : ℕ) : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hpow_le
        rw [Real.log_pow, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h1
        exact h1
      have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hprod : (2 * (J : ℝ)) * Real.log ((4 * Y : ℕ) : ℝ) ≤ 6 * (k : ℝ) * L ^ (θ₂ + ι) := by
        have h1 : (2 * (J : ℝ)) * Real.log ((4 * Y : ℕ) : ℝ) ≤
            (2 * L ^ ι) * (3 * (k : ℝ) * L ^ θ₂) :=
          mul_le_mul (by linarith only [hJ_le_r]) hlog4Y
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * Y))) (by positivity)
        have h2 : (2 * L ^ ι) * (3 * (k : ℝ) * L ^ θ₂) = 6 * (k : ℝ) * L ^ (θ₂ + ι) := by
          rw [Real.rpow_add hLpos]; ring
        linarith only [h1, h2]
      have h3 : (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) * (1 / 2) ≤ 6 * (k : ℝ) * L ^ (θ₂ + ι) := by
        have := mul_le_mul_of_nonneg_left hlog2_gt.le (Nat.cast_nonneg (Nat.log 2 ((4 * Y) ^ (2 * J))))
        linarith only [this, hlog_ineq, hprod]
      linarith only [h3]
    have hcard_r : (DyadicR.card : ℝ) ≤ (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) + 1 := by
      exact_mod_cast hcard1
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have : (1 : ℝ) ≤ 6 * (k : ℝ) * L ^ (θ₂ + ι) := by nlinarith only [hk1r, hLθι1]
    linarith only [hcard_r, hlog_bd, hdybig, this]
  have h2R_gt : L ^ (θ₂ + ι) < 2 * (R : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : ϱ * Real.log L / Real.log 2 < (m_exp : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : ϱ * Real.log L < ((m_exp : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2_pos).mp hlt
    have hexp1 : L ^ ϱ = Real.exp (ϱ * Real.log L) := by
      rw [Real.rpow_def_of_pos hLpos, mul_comm]
    have hexp2 : 2 * (R : ℝ) = Real.exp (((m_exp : ℝ) + 1) * Real.log 2) := by
      show 2 * ((2 ^ m_exp : ℕ) : ℝ) = _
      rw [show 2 * ((2 ^ m_exp : ℕ) : ℝ) = (2 : ℝ) ^ (m_exp + 1) by push_cast; rw [pow_succ'],
        ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Nat.cast_add,
        Nat.cast_one, mul_comm]
    have hle : L ^ (θ₂ + ι) ≤ L ^ ϱ := Real.rpow_le_rpow_of_exponent_le hL.le hθιϱ.le
    have : L ^ ϱ < 2 * (R : ℝ) := by rw [hexp1, hexp2]; exact Real.exp_lt_exp.mpr hmul
    linarith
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
      hL.le (by positivity) (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith only [this, hkL])
      (by linarith only [hBaux, hP0, hι0])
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
    have hι1 : ι < 1 := by linarith only [hθιϱ, hϱ, hθ0, hθ12]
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
  obtain ⟨hPiece1_raw, hAbs_raw⟩ := excision_and_abs_bound (H := H) (M := M) (N₀ := N₀)
    (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y) (C_β := C_β) (A₀ := A₀) (T := lam 1)
    (z := z) (η := η) (ψ := ψ) (A_Y := A_Y) (α := α) (β := β)
    hH4 hA₀ hk1 hCβ hlam.le hη01 hψ1 hψ0 hψ01 hAY_sub hAY_props hM_ge1 hN₀_ge1 hM1 hM12 hM2
    hN01 hN12 hN2 hMN hY2 hY_lo h5Yz h4Y_sq hα' hβ'
  have hMN_Y_nn : 0 ≤ ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) := by positivity
  have hLAQ_pos : 0 < L ^ A_Q := Real.rpow_pos_of_pos hLpos A_Q
  have hpow : L ^ (2 * C_β + 3 * A₀) = L ^ (2 * C_β + 3 * A₀ + A_Q) / L ^ A_Q := by
    rw [eq_div_iff hLAQ_pos.ne', ← Real.rpow_add hLpos]
  have hPiece1 : ‖((QY H k lam η I_M I_N α β Y : ℝ) : ℂ) - QmajY H k lam η ψ A₀ I_M I_N α β Y -
      S_Y_min_prim‖ ≤ 1 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
    refine hPiece1_raw.trans ?_
    rw [hpow]
    have hrw : 10000 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) *
          (L ^ (2 * C_β + 3 * A₀ + A_Q) / L ^ A_Q) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 *
          Real.exp (-(lam 1) / 2) =
        (10000 * (k : ℝ) * L ^ (2 * C_β + 3 * A₀ + A_Q) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 *
          Real.exp (-(lam 1) / 2)) * (((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) := by ring
    rw [hrw, one_mul]
    simpa [one_mul] using mul_le_mul_of_nonneg_right hErr1_le1 (div_nonneg hMN_Y_nn hLAQ_pos.le)
  have hPiece2_raw := lemma93_dyadic_sum_bound (η := η) (ψ := ψ) (A₀ := A₀) (ζ := ζ)
    hH4 hk1 hJ_ge1 hdisj hlam hle hM1 hM2 hN01 hN2 hN2_le_H hY1 h4Y_le_H hz
    (fun i => (hVj_bds i).1) α β hAY_ne
  have hPiece2 :
      ‖S_Y_min_prim - ∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairT_of (2 ^ r)‖ ≤
        1 * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
    have hstep := hPiece2_raw.trans (mul_le_mul_of_nonneg_left hAbs_raw (by positivity))
    refine hstep.trans ?_
    rw [hpow]
    have hrw : (30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1))) *
          (1536 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * (L ^ (2 * C_β + 3 * A₀ + A_Q) / L ^ A_Q) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 4) =
        (30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * 1536 *
          L ^ (2 * C_β + 3 * A₀ + A_Q) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 *
          Real.exp (-(lam 1))) * (((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) := by ring
    rw [hrw, one_mul]
    simpa [one_mul] using mul_le_mul_of_nonneg_right hErr2_le1 (div_nonneg hMN_Y_nn hLAQ_pos.le)
  have hDy_props : ∀ r ∈ DyadicR,
      1 ≤ 2 ^ r ∧ Real.exp ((J : ℝ) * lam 1) / 2 ≤ ((2 ^ r : ℕ) : ℝ) ∧
        2 ^ r ≤ (4 * Y) ^ (2 * J) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_rng, hr_lo⟩
    have hr_le : r ≤ Nat.log 2 ((4 * Y) ^ (2 * J)) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_rng)
    refine ⟨Nat.one_le_pow r 2 (by norm_num), hr_lo, ?_⟩
    exact (Nat.pow_le_pow_right (by norm_num) hr_le).trans
      (Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4 * Y ≠ 0)))
  have hPiece3 :
      ‖∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairT_of (2 ^ r) - pairA_of (2 ^ r))‖ ≤
        C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
    have hper : ∀ r ∈ DyadicR,
        ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * (pairT_of (2 ^ r) - pairA_of (2 ^ r))‖ ≤
          V ^ 2 * C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ E_bad := by
      intro r hr
      obtain ⟨hD1, hD_lo, hD_hi⟩ := hDy_props r hr
      have hbad_D : ‖pairT_of (2 ^ r) - pairA_of (2 ^ r)‖ ≤
          C₁ * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E_bad :=
        hBad_app H hH_1 η hη01 lam hFam M N₀ M₁ M₂ N₁ N₂ Y (2 ^ r)
          hM_lo hN₀_lo hM1 hM12 hM2 hN01 hN12 hN2 hMN hY1 hHYMN hAY_ne
          hD1 hD_lo hD_hi (fun m => star (α m)) β (fun m => by rw [norm_star]; exact hα m) hβ
      have hD_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      have hscal_nn : 0 ≤ V ^ 2 / ((2 ^ r : ℕ) : ℝ) := div_nonneg (sq_nonneg V) hD_pos.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscal_nn]
      calc (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) * ‖pairT_of (2 ^ r) - pairA_of (2 ^ r)‖
          ≤ (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
              (C₁ * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E_bad) :=
            mul_le_mul_of_nonneg_left hbad_D hscal_nn
        _ = V ^ 2 * C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ E_bad := by
            field_simp [hD_pos.ne']
    have hLE_eq : L ^ E_bad = L ^ A_Q * (L * L) := by
      rw [hE_baddef, Real.rpow_add hLpos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, sq]
    calc ‖∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * (pairT_of (2 ^ r) - pairA_of (2 ^ r))‖
        ≤ ∑ r ∈ DyadicR, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * (pairT_of (2 ^ r) - pairA_of (2 ^ r))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _r ∈ DyadicR, V ^ 2 * C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ E_bad :=
          Finset.sum_le_sum hper
      _ = ((DyadicR.card : ℝ) * V ^ 2) * (C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ E_bad) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (L * L) * (C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ E_bad) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hDyadic_card hVsq_le_L (sq_nonneg V) hLpos.le)
            (div_nonneg (mul_nonneg (mul_nonneg hC₁.le (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N₀)))
              (Nat.cast_nonneg Y)) (Real.rpow_nonneg hLpos.le _))
      _ = C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
          rw [hLE_eq]; field_simp [hLpos.ne', hLAQ_pos.ne']
  have hγ : 0 < θ₂ + ι := by linarith only [hθ0, hι0]
  have hR2 : 0 < 2 * (R : ℝ) := by positivity
  have hlogθ : Real.log L * (1 / (2 * (R : ℝ))) ≤ (θ₂ + ι)⁻¹ := by
    rw [mul_one_div, div_le_iff₀ hR2]
    calc Real.log L ≤ L ^ (θ₂ + ι) / (θ₂ + ι) := Real.log_le_rpow_div hLpos.le hγ
      _ ≤ _ := by rw [div_eq_inv_mul]; gcongr
  have hζ : 0 < ζ := hθ0.trans hθζ
  have hz2 : 2 ≤ z := by
    have h1 : 1 ≤ L ^ ζ := Real.one_le_rpow hL.le hζ.le
    exact (by linarith [Real.exp_one_gt_d9] : 2 ≤ Real.exp 1).trans (Real.exp_le_exp.mpr h1)
  have hzM : z ≤ 2 * (M : ℝ) := (hroughMax.trans hM_lo).trans (by linarith only [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
  have hzN : z ≤ 2 * (N₀ : ℝ) := (hroughMax.trans hN₀_lo).trans (by linarith only [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)])
  let sm := shellMass H k (J + 1) lam Y
  have hsm : ∀ r, 0 ≤ sm r := by
    intro r; dsimp [sm, shellMass]
    exact mul_nonneg (div_nonneg (by positivity) (pow_nonneg hV_pos.le _)) (sum_nonneg fun _ _ => by positivity)
  have hPiece4 :
      ‖∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairA_of (2 ^ r)‖ ≤
        (W * (6 * Real.exp ((θ₂ + ι)⁻¹))) * ((M : ℝ) * N₀) * Y / L ^ A_Q := by
    have hper : ∀ r ∈ DyadicR,
        ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairA_of (2 ^ r)‖ ≤
        (W * ((M : ℝ) * N₀) * Y / L ^ A_Q) * (sm r) ^ (1 - 1 / (2 * (R : ℝ))) := by
      intro r hr
      obtain ⟨hD1, hD_lo, hD_hi⟩ := hDy_props r hr
      set D : ℕ := 2 ^ r
      have hpairA := pairA_D_le_of_energy (J := J) (η := η) (H_min := H_min) (m_exp := m_exp)
        (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (ζ := ζ) (D := D)
        hH4 hk1 hdisj hlam hle hM_ge1 hN₀_ge1 hMN_lt hY1 hD1 hz hV_pos
        hα' hβ'
        (fun t a b => H_min_conj_symm (H := H) (Y := Y) (m_arc := m_arc) hψ_even t a b)
        (goodState_of D) r_fib
      have htrans := hTrans_app H hH_2 η hη01 lam hFam M N₀ Y D
        hM_lo hN₀_lo hMN_lt hY1 hHYMN hAY_ne hD1 hD_lo hD_hi
      have hcontr_all : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2,
          ∀ r_tilde ∈ Set.Icc (0 : ℝ) 1, _ := fun s hs t₀ ht₀ r_tilde hr_t =>
        hContr_app H hH_4 η hη01 lam hFam M N₀ Y D
          hM_lo hN₀_lo hMN_lt hY1 hHYMN hAY_ne hD1 hD_lo hD_hi s hs t₀ ht₀ r_tilde hr_t
      have havg_bd := norm_avgM_le (B := C₄ * L ^ (-(2 * (R : ℝ)) * E₀))
        (mul_nonneg hC₄.le (Real.rpow_nonneg hLpos.le _)) _ hcontr_all
      have hdy := (dyadic_root_bounds hL hγ hD1 hY1 hJ_ge1 hR_ge1 hD_hi hJ_le_r hlog4Y h2R_gt).1
      have he := henergy (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (α := α) (β := β)
        (m := J + 1) (j := r) (Y := Y) hH4 hk1 hM_ge1 hM2 hN2 hdisj hlam hle hV_pos
        hz2 hzM hzN hbrough hα' hβ'
      let energy : ℝ := ∑ g ∈ range H, κ_J * ∑ u ∈ fiber H D Y M N₀ g (marked H k (J + 1) lam),
        ‖endpointWeight I_M I_N (fun a => star (α a)) β u‖ ^ 2
      have hen : 0 ≤ energy := sum_nonneg fun _ _ => mul_nonneg (div_nonneg (by positivity) (pow_nonneg hV_pos.le _))
        (sum_nonneg fun _ _ => sq_nonneg _)
      exact sharp_single_scale (e := energy) (pairA := pairA_of D) (D := D) (Y := Y) (M := M) (B := N₀)
        (k := k) (R := R) hL hK hC₂ hC₄ hCβdef hF hζ.le hD1 hY1 hM_ge1 hN₀_ge1 hR_ge1 (hsm r)
        hen hdy hlogθ hV_pos.le hV_hi hpairA he htrans havg_bd
    have hsm_tot := shellMass_sum_root DyadicR hLpos hDyadic_card hlogθ hY1 hV_pos hR_ge1 hdisj (m := J + 1)
    calc _ ≤ ∑ r ∈ DyadicR, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairA_of (2 ^ r)‖ := norm_sum_le ..
         _ ≤ ∑ r ∈ DyadicR, (W * ((M : ℝ) * N₀) * Y / L ^ A_Q) * (sm r) ^ (1 - 1 / (2 * (R : ℝ))) :=
             sum_le_sum hper
         _ = (W * ((M : ℝ) * N₀) * Y / L ^ A_Q) * ∑ r ∈ DyadicR, (sm r) ^ (1 - 1 / (2 * (R : ℝ))) :=
             (mul_sum ..).symm
         _ ≤ (W * ((M : ℝ) * N₀) * Y / L ^ A_Q) * (6 * Real.exp ((θ₂ + ι)⁻¹)) :=
            mul_le_mul_of_nonneg_left hsm_tot (by positivity)
         _ = _ := by ring
  have hdecomp :
      ((QY H k lam η I_M I_N α β Y : ℝ) : ℂ) - QmajY H k lam η ψ A₀ I_M I_N α β Y =
        (((QY H k lam η I_M I_N α β Y : ℝ) : ℂ) - QmajY H k lam η ψ A₀ I_M I_N α β Y -
          S_Y_min_prim) +
        (S_Y_min_prim - ∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairT_of (2 ^ r)) +
        (∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * (pairT_of (2 ^ r) - pairA_of (2 ^ r))) +
        (∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairA_of (2 ^ r)) := by
    have hsplit_sum :
        (∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * (pairT_of (2 ^ r) - pairA_of (2 ^ r))) +
        (∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairA_of (2 ^ r)) =
        ∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairT_of (2 ^ r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    linear_combination -hsplit_sum
  rw [hdecomp]
  exact ((norm_add_le _ _).trans
    (my_le_add ((norm_add_le _ _).trans
      (my_le_add ((norm_add_le _ _).trans (my_le_add hPiece1 hPiece2)) hPiece3)) hPiece4)).trans_eq
    (by rw [hC_totdef]; ring)

private theorem eventually_rough_cutoff_unif {ζ δ : ℝ} (hζ : ζ < 1) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Real.exp ((Real.log (N : ℝ)) ^ ζ) ≤ (N : ℝ) ^ δ := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp := (tendsto_rpow_atTop (sub_pos.mpr hζ)).comp hl
  filter_upwards [hp.eventually_ge_atTop δ⁻¹, hl.eventually_gt_atTop 0, eventually_ge_atTop 2] with N h hx hN
  let L := Real.log (N : ℝ)
  change 0 < L at hx
  change δ⁻¹ ≤ L ^ (1 - ζ) at h
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have he : L ^ (1 - ζ) * L ^ ζ = L := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hc := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le ζ)
  rw [he, ← div_eq_inv_mul] at hc
  rw [Real.rpow_def_of_pos hNpos]
  exact Real.exp_le_exp.mpr ((div_le_iff₀ hδ).mp hc)

theorem seven_blocks_unif {δ ηc : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hηc : 0 < ηc) (hηc2 : ηc ≤ 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (η : ℝ → ℝ), (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
    ∀ lam : ℕ → ℝ, Family N 7 lam (91105 / 4) (1 / 1000) →
    ∀ M B a b u v : ℕ, Ranges N δ ηc M B a b u v →
    ∀ α β : ℕ → ℂ, Coeffs N (1 / 100) (99 / 100) a b u v α β →
    (∀ n ∈ Ioc u v, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n →
      Real.exp ((Real.log (N : ℝ)) ^ (99 / 100 : ℝ)) < p) →
    CondMFull N (869 / 200) sevenTwist M α →
    HypP N (869 / 200) sevenTwist (lam 1) →
    ∀ Y : ℕ, 1 ≤ Y → (AY N 7 lam Y).Nonempty →
      QY N 7 lam η (Ioc a b) (Ioc u v) α β Y ≤
        K * ((M : ℝ) * B) * Y * (Real.log (N : ℝ)) ^ (-(26 / 5 : ℝ)) := by
  have hmi := sharp_minor_of_moment_unif (θ₂ := 1 / 1000) (ζ := 99 / 100) (ι := 49 / 50)
      (ϱ := 99 / 100) (C := 1 / 100) (E := 26 / 5) (E₀ := 163 / 50) (A₀ := 869 / 200)
      (k := 7) (B₀ := 91105 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      isCutoff_cutoff0 sevenMoment_unif
  obtain ⟨Kmi, hKmi, Nmi, hmin⟩ := hmi δ ηc hδ hδ2 hηc hηc2
  obtain ⟨Kma, hKma, Nma, hmaj⟩ := explicitMajor_unif (1 / 1000) (99 / 100) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (1 / 100) (26 / 5) (869 / 200) (by norm_num) (by norm_num)
      (by norm_num) cutoff0 isCutoff_cutoff0 7 (by norm_num) (91105 / 4)
      (by norm_num) (by norm_num [majorTwist]) δ ηc hδ hδ2 hηc hηc2
  refine ⟨Kmi + Kma, add_pos hKmi hKma, ?_⟩
  filter_upwards [eventually_ge_atTop Nmi, eventually_ge_atTop Nma, eventually_ge_atTop 1,
    eventually_rough_cutoff_unif (ζ := 99 / 100) (by norm_num) hδ] with N hNmi hNma hN hz
  have : NeZero N := ⟨by omega⟩
  intro η hη01 lam hFam M B a b u v hRanges α β hCo hrough hCM hP Y hY hAY
  have hm := hmin N hNmi hz η hη01 lam hFam M B a b u v hRanges α β hCo hrough Y hY hAY
  have ha := hmaj N hNma η hη01 lam hFam M B a b u v hRanges α β hCo hCM hP Y hY hAY
  let Q := QY N 7 lam η (Ioc a b) (Ioc u v) α β Y
  let T := QmajY N 7 lam η cutoff0 (869 / 200) (Ioc a b) (Ioc u v) α β Y
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have h := (norm_add_le ((Q : ℂ) - T) T).trans (add_le_add hm ha)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hQ] at h
  exact h.trans_eq (by ring)

end
end GoldbachCor110
