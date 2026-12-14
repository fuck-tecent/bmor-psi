import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation

-- Adapted from Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation,
-- ChowlaMinor, public revision 7753c16cdc34464a4a1f5045e19d1ca793d57175.
-- The analytic size X is kept separate from the nonzero shift h.

open Finset Complex ChowlaMinor
open scoped BigOperators Classical

namespace CU.MinorGrid

noncomputable section

/-! ### Part 3: `ε`-parametric minor-arc closure engine (Sec 6 adapted for arbitrary `ε ∈ (0, 1)`) -/

lemma exp_rpow_beats_poly_min {C α c β : ℝ} (_hC : 0 ≤ C) (hc : 0 < c) (hβ : 0 < β) :
    ∃ L0 : ℝ, 2 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L → C * L ^ α ≤ Real.exp (c * L ^ β) := by
  let N : ℕ := ⌈max α 0 / β⌉₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hexp : max α 0 + β ≤ β * (N : ℝ) := by
    have h1 : max α 0 / β ≤ (⌈max α 0 / β⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : max α 0 ≤ β * (⌈max α 0 / β⌉₊ : ℝ) := (div_le_iff₀' hβ).mp h1
    dsimp only [N]; push_cast; nlinarith
  have htail : ∀ L : ℝ, 1 ≤ L → (c * L ^ β) ^ N / (N.factorial : ℝ) ≤ Real.exp (c * L ^ β) := fun L hL => by
    have hu : 0 ≤ c * L ^ β := mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)
    exact (Finset.single_le_sum (f := fun m => (c * L ^ β) ^ m / (m.factorial : ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self N))).trans
      (Real.sum_le_exp_of_nonneg hu (N + 1))
  let K : ℝ := max 1 (C * (N.factorial : ℝ) / c ^ N)
  have hK1 : 1 ≤ K := le_max_left _ _
  let L0 : ℝ := max 2 (K ^ (1 / β))
  refine ⟨L0, le_max_left _ _, fun L hL => ?_⟩
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hK_le : K ≤ L ^ β := by
    have h1 : K ^ (1 / β) ≤ L := (le_max_right _ _).trans hL
    calc K = (K ^ (1 / β)) ^ β := by rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hβ.ne', Real.rpow_one]
      _ ≤ L ^ β := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 hβ.le
  have hCfac : C * (N.factorial : ℝ) ≤ c ^ N * L ^ β := by
    have h1 : C * (N.factorial : ℝ) / c ^ N ≤ K := le_max_right _ _
    have h2 := (div_le_iff₀ (pow_pos hc N)).mp (h1.trans hK_le)
    linarith
  have hpow : L ^ (max α 0) * L ^ β ≤ (L ^ β) ^ N := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_natCast (L ^ β), ← Real.rpow_mul hLpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hL1 hexp
  have hαle : L ^ α ≤ L ^ (max α 0) := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hstep : C * L ^ α ≤ (c * L ^ β) ^ N / (N.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, mul_pow]
    calc C * L ^ α * (N.factorial : ℝ) = (C * (N.factorial : ℝ)) * L ^ α := by ring
      _ ≤ (c ^ N * L ^ β) * L ^ (max α 0) := mul_le_mul hCfac hαle (Real.rpow_nonneg hLpos.le _) (by positivity)
      _ = c ^ N * (L ^ (max α 0) * L ^ β) := by ring
      _ ≤ c ^ N * (L ^ β) ^ N := mul_le_mul_of_nonneg_left hpow (pow_nonneg hc.le N)
  exact hstep.trans (htail L hL1)

lemma poly_beats_poly_min {C α1 α2 : ℝ} (_hC : 0 ≤ C) (hα : α1 < α2) :
    ∃ L0 : ℝ, 2 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L → C * L ^ α1 ≤ L ^ α2 := by
  have hd : 0 < α2 - α1 := by linarith
  let L0 : ℝ := max 2 ((max C 1) ^ (1 / (α2 - α1)))
  refine ⟨L0, le_max_left _ _, fun L hL => ?_⟩
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hL)
  have hmax : max C 1 ≤ L ^ (α2 - α1) := by
    have h1 : (max C 1) ^ (1 / (α2 - α1)) ≤ L := (le_max_right _ _).trans hL
    calc max C 1 = ((max C 1) ^ (1 / (α2 - α1))) ^ (α2 - α1) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd.ne', Real.rpow_one]
      _ ≤ L ^ (α2 - α1) := Real.rpow_le_rpow (by positivity) h1 hd.le
  calc C * L ^ α1 ≤ L ^ (α2 - α1) * L ^ α1 :=
        mul_le_mul_of_nonneg_right ((le_max_left C 1).trans hmax) (Real.rpow_nonneg hLpos.le _)
    _ = L ^ α2 := by rw [← Real.rpow_add hLpos]; congr 1; ring

private lemma two_hundred_k_R_le_pow {R : ℕ} (hR : 16 ≤ R) : 200000 * (R : ℝ) ≤ (2 : ℝ) ^ (2 * R) := by
  have hnat : 200000 * R ≤ 2 ^ (2 * R) := by
    induction R, hR using Nat.le_induction with
    | base => norm_num
    | succ n _ ih =>
      have hpow : 2 ^ (2 * (n + 1)) = 4 * 2 ^ (2 * n) := by rw [mul_add, pow_add]; norm_num; ring
      omega
  exact_mod_cast hnat

/-- Wrapper around `GoldbachQuasiRh.qii` (same as `qh0` in `MoebiusGoldbachComplement`, completely
independent of `ε`). -/
lemma qh0_local (l : GoldbachMod8bComp.Mod8bDynCfg) (G : GoldbachMod8bComp.Mod8bGrid)
    (lam : Fin l.k → ℝ) (M0 κ0 : ℕ) {E0 C_exp c_crude Δ lam1 C0 sup_f : ℝ}
    (hE0 : 0 ≤ E0) (hCexp : 0 ≤ C_exp) (hc : 0 ≤ c_crude) (hΔ : 0 ≤ Δ) (hlam1 : 0 < lam1)
    (hsup_nn : 0 ≤ sup_f) (hDY1 : 1 ≤ l.D * l.Y) (hR16 : 16 ≤ l.R)
    (hLA1 : 1 ≤ l.L ^ l.A0) (hY1 : 1 ≤ l.Y)
    (hVlo : ∀ i : Fin l.k, (1 / 8 : ℝ) ≤ l.P.V i)
    (hVhi : ∀ i : Fin l.k, l.P.V i ≤ 3)
    (hΔ_ge : ∀ (i : Fin l.k) (p : GoldbachQuasiRh.q01 l.P i), GoldbachQuasiRh.q00 l.P i p.1 ≤ Δ)
    (hcV_le : ∀ v ∈ l.physGoodV, ‖l.cV v‖ ≤ sup_f)
    (hsup_le : sup_f ≤ l.L ^ (2 * C_exp))
    (hDY_rpow : (l.D * l.Y) ^ (1 / (2 * (l.R : ℝ))) ≤ 2)
    (h_small_q : 1 * ((GoldbachMod8bComp.q0y l : ℝ) ^ 2) * Δ ≤ Real.exp (-(lam1 / 2)))
    (h_half : Real.exp (-(lam1 / 2)) ≤ 1 / 2)
    (h_κ0_hi : (C0 * (2 * (l.R : ℝ) * Real.log l.L)) / lam1 ≤ (κ0 : ℝ))
    (hC0 : 2 * (2 * c_crude + E0 + 5) ≤ C0)
    (h_κ0_lo : 1 ≤ κ0 → ((κ0 : ℝ) * (2 * Real.log (max (GoldbachMod8bComp.q0y l : ℝ) 1) +
        2 * (c_crude + (E0 + 5)) * Real.log l.L)) + Real.log (κ0 : ℝ) ≤ 2 * (l.R : ℝ) * Real.log l.L)
    (h15 : (15 : ℝ) ≤ l.L ^ c_crude)
    (hcrude : ((4 : ℝ) ^ l.k) * ((24 : ℝ) ^ l.k) * (8 * max (M0 : ℝ) 1) ^ l.k * (17 + 1496 * (l.L ^ l.A0) ^ 3) ≤ l.L ^ c_crude)
    (hUnlink : ∀ Q : G.Cell, GoldbachQuasiRh.q0x (GoldbachQuasiRh.jz l.P (GoldbachMod8bComp.ju l))
        (GoldbachMod8bComp.q7w l G Q lam (M0 := M0)) (l.L ^ (-(E0 + 5)) / 3))
    (hLinkRaw : ∀ Q : G.Cell, GoldbachQuasiRh.q0x (GoldbachQuasiRh.jz l.P (GoldbachMod8bComp.ju l))
        (GoldbachMod8bComp.q7e l G Q lam (M0 := M0)) (l.L ^ (-(E0 + 5)) / 3))
    (hLinkMaj : ∀ Q : G.Cell, GoldbachQuasiRh.q0x (GoldbachQuasiRh.jz l.P (GoldbachMod8bComp.ju l))
        (GoldbachMod8bComp.q7d l G Q lam (M0 := M0)) (l.L ^ (-(E0 + 5)) / 3))
    (hBridge : |GoldbachMod8bComp.qbg l lam / (l.D * l.Y * (l.M : ℝ) * (l.N : ℝ)) -
        (∑ σ : Equiv.Perm (Fin (GoldbachMod8bComp.q0y l)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * GoldbachMod8bComp.q6h l G lam M0 σ).re| ≤
        1 * l.L ^ (-(2 * (l.R : ℝ)) * (E0 + 4))) :
    ‖GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD
        (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) (GoldbachMod8bComp.q5q l lam) l.fD) / (l.D : ℂ)‖ ≤
      1152 * (l.Y * (l.M : ℝ) * (l.N : ℝ)) * l.L ^ (4 * C_exp - (E0 + 4)) := by
  have hLpos : 0 < l.L := by linarith [l.hL]
  have hRpos : (0 : ℝ) < (l.R : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2Rpos : (0 : ℝ) < 2 * (l.R : ℝ) := by positivity
  have hCinterp : (200000 * (l.R : ℝ)) ^ (1 / (2 * (l.R : ℝ))) ≤ 2 := by
    have h1 : 200000 * (l.R : ℝ) ≤ (2 : ℝ) ^ (2 * l.R) := two_hundred_k_R_le_pow hR16
    calc (200000 * (l.R : ℝ)) ^ (1 / (2 * (l.R : ℝ)))
        ≤ ((2 : ℝ) ^ (2 * l.R)) ^ (1 / (2 * (l.R : ℝ))) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = ((2 : ℝ) ^ (2 * (l.R : ℝ))) ^ (1 / (2 * (l.R : ℝ))) := by rw [← Real.rpow_natCast]; push_cast; rfl
      _ = 2 := by rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel h2Rpos.ne', Real.rpow_one]
  have hOpComb : ∀ Q : G.Cell, GoldbachQuasiRh.q0x (GoldbachQuasiRh.jz l.P (GoldbachMod8bComp.ju l))
      (GoldbachMod8bComp.qbw l G Q lam (M0 := M0)) (l.L ^ (-(E0 + 5))) := fun Q => by
    have hμ := GoldbachQuasiRh.q29 (J := l.J_aux) (M0 := M0) l.P (GoldbachMod8bComp.ju l)
    have hadd := GoldbachQuasiRh.qb2 hμ (hUnlink Q) (hLinkRaw Q)
    have hsub := GoldbachQuasiRh.qlb hμ hadd (hLinkMaj Q)
    have hsum3 : l.L ^ (-(E0 + 5)) / 3 + l.L ^ (-(E0 + 5)) / 3 + l.L ^ (-(E0 + 5)) / 3 = l.L ^ (-(E0 + 5)) := by ring
    have heq : GoldbachMod8bComp.qbw l G Q lam (M0 := M0) =
        fun s t => GoldbachMod8bComp.q7w l G Q lam s t + GoldbachMod8bComp.q7e l G Q lam s t - GoldbachMod8bComp.q7d l G Q lam s t :=
      funext fun s => funext fun t => GoldbachMod8bComp.qmd l G Q lam s t
    rw [heq]; rwa [hsum3] at hsub
  have hcrude_sub : ((4 : ℝ) ^ l.k) * (8 * max (M0 : ℝ) 1) ^ l.k * (17 + 1496 * (l.L ^ l.A0) ^ 3) ≤ l.L ^ c_crude := by
    have h24 : (1 : ℝ) ≤ (24 : ℝ) ^ l.k := one_le_pow₀ (by norm_num)
    have hnn : 0 ≤ ((4 : ℝ) ^ l.k) * (8 * max (M0 : ℝ) 1) ^ l.k * (17 + 1496 * (l.L ^ l.A0) ^ 3) := by positivity
    calc _ = 1 * (((4 : ℝ) ^ l.k) * (8 * max (M0 : ℝ) 1) ^ l.k * (17 + 1496 * (l.L ^ l.A0) ^ 3)) := (one_mul _).symm
      _ ≤ (24 : ℝ) ^ l.k * (((4 : ℝ) ^ l.k) * (8 * max (M0 : ℝ) 1) ^ l.k * (17 + 1496 * (l.L ^ l.A0) ^ 3)) :=
          mul_le_mul_of_nonneg_right h24 hnn
      _ = ((4 : ℝ) ^ l.k) * ((24 : ℝ) ^ l.k) * (8 * max (M0 : ℝ) 1) ^ l.k * (17 + 1496 * (l.L ^ l.A0) ^ 3) := by ring
      _ ≤ l.L ^ c_crude := hcrude
  let B : GoldbachQuasiRh.MinorOpBundle :=
    { State := GoldbachMod8bComp.q73 l G M0
      μ := GoldbachMod8bComp.q48 l G M0
      μ_nonneg := GoldbachMod8bComp.qj7 l G M0
      nB := GoldbachMod8bComp.q0y l
      R_pow := l.R_pow
      κ0 := κ0
      L := l.L
      D := l.D
      Y := l.Y
      M := (l.M : ℝ)
      N := (l.N : ℝ)
      E0 := E0
      C_exp := C_exp
      c_crude := c_crude
      C_atom := 1
      Δ := Δ
      lam1 := lam1
      C0 := C0
      C_low := 15
      hL := l.hL
      hD := l.D_pos
      hY := l.Y_pos
      hM := Nat.cast_pos.mpr l.hM
      hN := Nat.cast_pos.mpr l.hN
      hE0 := hE0
      hc := hc
      hCatom := zero_le_one
      hΔ := hΔ
      hlam1 := hlam1
      hClow := by norm_num
      h_small_q := h_small_q
      h_half := h_half
      h_κ0_hi := h_κ0_hi
      hC0 := hC0
      h_κ0_lo := h_κ0_lo
      E_unlink := fun _ => GoldbachMod8bComp.q5o l G M0 (fun Q => GoldbachMod8bComp.q7w l G Q lam)
      E_link_raw := fun _ => GoldbachMod8bComp.q5o l G M0 (fun Q => GoldbachMod8bComp.q7e l G Q lam)
      E_link_maj := fun _ => GoldbachMod8bComp.q5o l G M0 (fun Q => GoldbachMod8bComp.q7d l G Q lam)
      unlinked_minor_op_norm := fun _ => GoldbachMod8bComp.q61 l G M0 _ (by positivity) hUnlink
      linked_raw_op_norm := fun _ => GoldbachMod8bComp.q61 l G M0 _ (by positivity) hLinkRaw
      linked_maj_op_norm := fun _ => GoldbachMod8bComp.q61 l G M0 _ (by positivity) hLinkMaj
      T_R := GoldbachMod8bComp.qbg l lam
      hTR_nonneg := GoldbachMod8bComp.qmf l lam
      Iterm := GoldbachMod8bComp.q6h l G lam M0
      C_avg := 1
      hCavg := zero_le_one
      root_average_bridge := hBridge
      h_high := fun σ => GoldbachMod8bComp.qoi l G lam M0 hLA1 hY1 hΔ hΔ_ge hVlo h15 hcrude_sub σ
      h_low := fun σ _ => GoldbachMod8bComp.qox l G lam M0 hE0 hc hLA1 hY1 hVlo hVhi hOpComb hcrude σ
      pair_val := GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD
          (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) (GoldbachMod8bComp.q5q l lam) l.fD)
      f_norm := GoldbachQuasiRh.q26 (fun _ : l.PhysState => l.κ_J) l.fD
      sup_f := sup_f
      C_interp := 2
      C_DY := 2
      C_f := 4
      hf_norm_nn := GoldbachQuasiRh.q2q _ _
      hsup_f_nn := hsup_nn
      hCinterp := by norm_num
      hCDY := by norm_num
      hCf := by norm_num
      h_f_norm_le := (l.fD_norm_le hsup_nn hcV_le).trans (mul_le_mul_of_nonneg_left hsup_le (by positivity))
      h_sup_f_le := hsup_le
      h_DY_rpow := hDY_rpow
      h_block_interp := (GoldbachMod8bComp.qgz l lam hsup_nn hDY1 hcV_le).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCinterp (Real.rpow_nonneg (GoldbachQuasiRh.q2q _ _) _))
            (Real.rpow_nonneg (by have := l.D_pos; have := l.Y_pos; have := GoldbachMod8bComp.qmf l lam; positivity) _)) }
  have hqii := GoldbachQuasiRh.qii B (by norm_num) hCexp
  have h18 : ((2 + 15 + 1 : ℝ) ^ (1 / (2 * (l.R : ℝ)))) ≤ 18 := by
    have hle1 : 1 / (2 * (l.R : ℝ)) ≤ 1 := by
      rw [div_le_one h2Rpos]
      have : (16 : ℝ) ≤ (l.R : ℝ) := by exact_mod_cast hR16
      linarith
    calc ((2 + 15 + 1 : ℝ) ^ (1 / (2 * (l.R : ℝ))))
        ≤ (18 : ℝ) ^ (1 : ℝ) := by rw [show (2 + 15 + 1 : ℝ) = 18 by norm_num]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle1
      _ = 18 := Real.rpow_one 18
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg l.D_pos.le, div_le_iff₀ l.D_pos]
  calc ‖B.pair_val‖ ≤ (2 : ℝ) * 4 ^ 2 * 2 * ((2 + 15 + 1 : ℝ) ^ (1 / (2 * (l.R : ℝ)))) *
          (l.D * l.Y * (l.M : ℝ) * (l.N : ℝ)) * l.L ^ (4 * C_exp - (E0 + 4)) := hqii
    _ ≤ (2 : ℝ) * 4 ^ 2 * 2 * 18 * (l.D * l.Y * (l.M : ℝ) * (l.N : ℝ)) * l.L ^ (4 * C_exp - (E0 + 4)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h18 (by norm_num))
            (by have := l.D_pos; have := l.Y_pos; positivity))
          (Real.rpow_nonneg hLpos.le _)
    _ = 1152 * (l.Y * (l.M : ℝ) * (l.N : ℝ)) * l.L ^ (4 * C_exp - (E0 + 4)) * l.D := by ring

lemma qnx_local (l : GoldbachMod8bComp.Mod8bDynCfg) (G : GoldbachMod8bComp.Mod8bGrid)
    (lam : Fin l.k → ℝ) (M0 : ℕ) {E0 p_min lamMin : ℝ}
    (hLA1 : 1 ≤ l.L ^ l.A0) (hY_big : 4 * (l.L ^ l.A0) ^ 5 ≤ l.Y)
    (hp_pos : 0 < p_min) (hp_ge : ∀ (i : Fin l.k) (p : GoldbachQuasiRh.q01 l.P i), p_min ≤ (p.1 : ℝ))
    (hVlo : ∀ i : Fin l.k, (1 / 8 : ℝ) ≤ l.P.V i) (hVhi : ∀ i : Fin l.k, l.P.V i ≤ 3)
    (hlam_p : ∀ (i : Fin l.k) (p : GoldbachQuasiRh.q01 l.P i), Real.exp (lam i) ≤ (p.1 : ℝ))
    (hlam_min : ∀ i : Fin l.k, lamMin ≤ lam i)
    (hU1 : (3 * (10 : ℝ) ^ (18 : ℕ)) * (8 : ℝ) ^ l.k * l.b.C_hat * (1 + Real.log (l.Y + 1)) / l.L ^ l.A0 ≤ l.L ^ (-(E0 + 5)) / 6)
    (hU2 : (l.k : ℝ) * (8 / p_min) * (17 + 1496 * (l.L ^ l.A0) ^ 3) ≤ l.L ^ (-(E0 + 5)) / 6)
    (hR1 : (24 : ℝ) ^ l.k * (17 * (8 : ℝ) ^ l.k * (M0 : ℝ) / ((l.J_aux + 1 : ℝ) ^ l.k) +
        17 * (8 * max (M0 : ℝ) 1) ^ l.k * Real.exp (-lamMin / 4)) ≤
        min 1 ((l.L ^ (-(E0 + 5)) / (3 * (2 : ℝ) ^ (2 * l.k))) ^ 2 / ((24 : ℝ) ^ l.k * 17)))
    (hM1 : (24 : ℝ) ^ l.k * 69696 * (l.L ^ l.A0) ^ 3 * (8 * max (M0 : ℝ) 1) ^ l.k * (p_min⁻¹ + l.Y ^ (-(1 / 10 : ℝ))) ≤
        min 1 ((l.L ^ (-(E0 + 5)) / (3 * (2 : ℝ) ^ (2 * l.k))) ^ 2 / ((24 : ℝ) ^ l.k * 1496 * (l.L ^ l.A0) ^ 3))) :
    (∀ Q : G.Cell, GoldbachQuasiRh.q0x (GoldbachQuasiRh.jz l.P (GoldbachMod8bComp.ju l)) (GoldbachMod8bComp.q7w l G Q lam (M0 := M0)) (l.L ^ (-(E0 + 5)) / 3)) ∧
    (∀ Q : G.Cell, GoldbachQuasiRh.q0x (GoldbachQuasiRh.jz l.P (GoldbachMod8bComp.ju l)) (GoldbachMod8bComp.q7e l G Q lam (M0 := M0)) (l.L ^ (-(E0 + 5)) / 3)) ∧
    (∀ Q : G.Cell, GoldbachQuasiRh.q0x (GoldbachQuasiRh.jz l.P (GoldbachMod8bComp.ju l)) (GoldbachMod8bComp.q7d l G Q lam (M0 := M0)) (l.L ^ (-(E0 + 5)) / 3)) := by
  have hμ := GoldbachQuasiRh.q29 (J := l.J_aux) (M0 := M0) l.P (GoldbachMod8bComp.ju l)
  have hY1 : 1 ≤ l.Y := by have : (1 : ℝ) ≤ (l.L ^ l.A0) ^ 5 := one_le_pow₀ hLA1; linarith
  have hLpos : 0 < l.L := by linarith [l.hL]
  have h24 : (1 : ℝ) ≤ (24 : ℝ) ^ l.k := one_le_pow₀ (by norm_num)
  have hsq : ∀ {C eps T : ℝ}, 1 ≤ C → 0 ≤ eps → 0 ≤ T → eps ≤ 1 →
      eps ≤ (T / (3 * (2 : ℝ) ^ (2 * l.k))) ^ 2 / C → (2 : ℝ) ^ (2 * l.k) * Real.sqrt (max C eps * eps) ≤ T / 3 :=
    fun {C eps T} hC he hT he1 hbd => by
      rw [max_eq_left (he1.trans hC)]
      have h1 : C * eps ≤ (T / (3 * (2 : ℝ) ^ (2 * l.k))) ^ 2 := by rwa [le_div_iff₀' (by linarith : (0 : ℝ) < C)] at hbd
      have h2 : Real.sqrt (C * eps) ≤ T / (3 * (2 : ℝ) ^ (2 * l.k)) :=
        (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
      calc (2 : ℝ) ^ (2 * l.k) * Real.sqrt (C * eps)
          ≤ (2 : ℝ) ^ (2 * l.k) * (T / (3 * (2 : ℝ) ^ (2 * l.k))) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = T / 3 := by field_simp [(by positivity : (2 : ℝ) ^ (2 * l.k) ≠ 0)]
  refine ⟨fun Q => GoldbachQuasiRh.q5u hμ (GoldbachMod8bComp.qls l G Q lam hLA1 hY_big hp_pos hp_ge hVlo) (by linarith),
    fun Q => GoldbachQuasiRh.q5u hμ (GoldbachMod8bComp.qk0 l G Q lam hVlo hVhi hlam_p hlam_min) ?_,
    fun Q => GoldbachQuasiRh.q5u hμ (GoldbachMod8bComp.qjy l G Q lam hLA1 hY1 hp_pos hp_ge hVlo hVhi) ?_⟩
  · exact hsq (by nlinarith) (by positivity) (Real.rpow_nonneg hLpos.le _) (hR1.trans (min_le_left _ _)) (hR1.trans (min_le_right _ _))
  · exact hsq (by have : (1 : ℝ) ≤ (l.L ^ l.A0) ^ 3 := one_le_pow₀ hLA1; nlinarith)
      (by have := l.Y_pos; positivity) (Real.rpow_nonneg hLpos.le _) (hM1.trans (min_le_left _ _)) (hM1.trans (min_le_right _ _))

lemma qng_local {L E0 c_crude lam1 : ℝ} {nB R : ℕ}
    (hL : 2 ≤ L) (hE0 : 0 ≤ E0) (hc : 0 ≤ c_crude) (hlam1 : 0 < lam1) (hR : 1 ≤ R)
    (hnB_le : (nB : ℝ) ≤ L)
    (hv : (2 * (2 * c_crude + E0 + 5) * (2 * (R : ℝ) * Real.log L) / lam1 + 1) *
        ((2 + 2 * (c_crude + (E0 + 5))) * Real.log L + 1) ≤ 2 * (R : ℝ) * Real.log L) :
    let C0 : ℝ := 2 * (2 * c_crude + E0 + 5)
    let κ0 : ℕ := ⌈C0 * (2 * (R : ℝ) * Real.log L) / lam1⌉₊
    (C0 * (2 * (R : ℝ) * Real.log L)) / lam1 ≤ (κ0 : ℝ) ∧
    (1 ≤ κ0 → ((κ0 : ℝ) * (2 * Real.log (max (nB : ℝ) 1) + 2 * (c_crude + (E0 + 5)) * Real.log L)) +
      Real.log (κ0 : ℝ) ≤ 2 * (R : ℝ) * Real.log L) := by
  intro C0 κ0
  refine ⟨Nat.le_ceil _, fun hκ1 => ?_⟩
  have hLpos : 0 < L := by linarith
  have hlog_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hκpos : (0 : ℝ) < (κ0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκle : (κ0 : ℝ) ≤ C0 * (2 * (R : ℝ) * Real.log L) / lam1 + 1 := (Nat.ceil_lt_add_one (by dsimp [C0]; positivity)).le
  have hlog_nB : Real.log (max (nB : ℝ) 1) ≤ Real.log L :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (max_le hnB_le (by linarith))
  have hlog_κ : Real.log (κ0 : ℝ) ≤ (κ0 : ℝ) := by linarith [Real.log_le_sub_one_of_pos hκpos]
  calc (κ0 : ℝ) * (2 * Real.log (max (nB : ℝ) 1) + 2 * (c_crude + (E0 + 5)) * Real.log L) + Real.log (κ0 : ℝ)
      ≤ (κ0 : ℝ) * (2 * Real.log L + 2 * (c_crude + (E0 + 5)) * Real.log L) + (κ0 : ℝ) :=
        by exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hκpos.le) hlog_κ
    _ = (κ0 : ℝ) * ((2 + 2 * (c_crude + (E0 + 5))) * Real.log L + 1) := by ring
    _ ≤ (C0 * (2 * (R : ℝ) * Real.log L) / lam1 + 1) * ((2 + 2 * (c_crude + (E0 + 5))) * Real.log L + 1) :=
        mul_le_mul_of_nonneg_right hκle (by positivity)
    _ ≤ 2 * (R : ℝ) * Real.log L := hv

def gridOf (x_ag δ0 : ℝ) : GoldbachMod8bComp.Mod8bGrid :=
  let c := δ0 / 100
  let h1 := x_ag ^ (-(c / 5))
  let h3 := x_ag ^ (-(c / 10))
  { N1 := ⌈15 / h1⌉₊ + 1
    N2 := ⌈1 / h1⌉₊ + 1
    N3 := ⌈1 / h3⌉₊ + 1
    hN1 := Nat.succ_pos _
    hN2 := Nat.succ_pos _
    hN3 := Nat.succ_pos _ }

lemma gridOf_props {x_ag δ0 : ℝ} (hx : 16 ≤ x_ag) (hδ : 0 < δ0) :
    let G := gridOf x_ag δ0; let c := δ0 / 100; let h1 := x_ag ^ (-(c / 5)); let h3 := x_ag ^ (-(c / 10))
    15 / (G.N1 : ℝ) ≤ h1 ∧ 1 / (G.N2 : ℝ) ≤ h1 ∧ 1 / (G.N3 : ℝ) ≤ h3 ∧
    x_ag ^ (c / 10) ≤ (G.N3 : ℝ) ∧
    1 / (G.N1 : ℝ) + 1 / (G.N2 : ℝ) + 1 / (G.N3 : ℝ) ≤ 3 * h3 ∧
    ((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) * (h1 ^ 2 * h3) ≤ 153 ∧
    ((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) ≤ 153 * x_ag ^ (c / 2) := by
  intro G c h1 h3
  have hxpos : 0 < x_ag := by linarith
  have hx1 : 1 ≤ x_ag := by linarith
  have hcpos : 0 < c := by dsimp [c]; linarith
  have hh1 : 0 < h1 := Real.rpow_pos_of_pos hxpos _
  have hh3 : 0 < h3 := Real.rpow_pos_of_pos hxpos _
  have hh1_le1 : h1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hh3_le1 : h3 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hh13 : h1 ≤ h3 := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hN1_ge : 15 / h1 ≤ (G.N1 : ℝ) := (Nat.le_ceil _).trans (by dsimp [G, gridOf]; push_cast; linarith)
  have hN2_ge : 1 / h1 ≤ (G.N2 : ℝ) := (Nat.le_ceil _).trans (by dsimp [G, gridOf]; push_cast; linarith)
  have hN3_ge : 1 / h3 ≤ (G.N3 : ℝ) := (Nat.le_ceil _).trans (by dsimp [G, gridOf]; push_cast; linarith)
  have hN1_le : (G.N1 : ℝ) ≤ 17 / h1 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 15 / h1)
    have h2 : (2 : ℝ) ≤ 2 / h1 := (le_div_iff₀ hh1).mpr (by linarith)
    have h17 : 15 / h1 + 2 / h1 = 17 / h1 := by ring
    dsimp only [G, gridOf]; push_cast; linarith
  have hN2_le : (G.N2 : ℝ) ≤ 3 / h1 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / h1)
    have h2 : (2 : ℝ) ≤ 2 / h1 := (le_div_iff₀ hh1).mpr (by linarith)
    have h3' : 1 / h1 + 2 / h1 = 3 / h1 := by ring
    dsimp only [G, gridOf]; push_cast; linarith
  have hN3_le : (G.N3 : ℝ) ≤ 3 / h3 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / h3)
    have h2 : (2 : ℝ) ≤ 2 / h3 := (le_div_iff₀ hh3).mpr (by linarith)
    have h3' : 1 / h3 + 2 / h3 = 3 / h3 := by ring
    dsimp only [G, gridOf]; push_cast; linarith
  have hG1 : (0 : ℝ) < (G.N1 : ℝ) := Nat.cast_pos.mpr G.hN1
  have hG2 : (0 : ℝ) < (G.N2 : ℝ) := Nat.cast_pos.mpr G.hN2
  have hG3 : (0 : ℝ) < (G.N3 : ℝ) := Nat.cast_pos.mpr G.hN3
  have h15N1 : 15 / (G.N1 : ℝ) ≤ h1 := (div_le_iff₀ hG1).mpr (by have := (div_le_iff₀ hh1).mp hN1_ge; linarith)
  have h1N2 : 1 / (G.N2 : ℝ) ≤ h1 := (div_le_iff₀ hG2).mpr (by have := (div_le_iff₀ hh1).mp hN2_ge; linarith)
  have h1N3 : 1 / (G.N3 : ℝ) ≤ h3 := (div_le_iff₀ hG3).mpr (by have := (div_le_iff₀ hh3).mp hN3_ge; linarith)
  have h1N1 : 1 / (G.N1 : ℝ) ≤ h1 := (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 15) hG1.le).trans h15N1
  have h1h3 : 1 / h3 = x_ag ^ (c / 10) := by dsimp [h3]; rw [Real.rpow_neg hxpos.le, one_div, inv_inv]
  have hprod : ((G.N1 * G.N2 * G.N3 : ℕ) : ℝ) ≤ 153 / (h1 ^ 2 * h3) := by
    push_cast
    calc (G.N1 : ℝ) * (G.N2 : ℝ) * (G.N3 : ℝ)
        ≤ (17 / h1) * (3 / h1) * (3 / h3) := mul_le_mul (mul_le_mul hN1_le hN2_le hG2.le (by positivity)) hN3_le hG3.le (by positivity)
      _ = 153 / (h1 ^ 2 * h3) := by field_simp [hh1.ne', hh3.ne']; ring
  have hinv_p : 1 / (h1 ^ 2 * h3) = x_ag ^ (c / 2) := by
    dsimp [h1, h3]
    rw [← Real.rpow_natCast (x_ag ^ (-(c / 5))) 2, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos, one_div, ← Real.rpow_neg hxpos.le]
    congr 1; push_cast; ring
  refine ⟨h15N1, h1N2, h1N3, h1h3 ▸ hN3_ge, by linarith, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hprod (by positivity)).trans_eq (by field_simp [hh1.ne', hh3.ne'])
  · rwa [show 153 / (h1 ^ 2 * h3) = 153 * (1 / (h1 ^ 2 * h3)) by ring, hinv_p] at hprod

set_option maxHeartbeats 600000 in
/-- Combined reconstruction error bound for `qf2_chowla` (all 4 terms bounded by `(1/4) * MN * Y * L^(-A_pos)`). -/
lemma qkx_chowla {L Y MN pMin Cα Cβ A0 A_pos : ℝ} {k J_aux : ℕ}
    (hL : 2 ≤ L) (hY : 1 ≤ Y) (hMN : 1 ≤ MN) (hpMin1 : 1 ≤ pMin)
    (_hCα : 0 ≤ Cα) (_hCβ : 0 ≤ Cβ) (hLA0 : 1 ≤ L ^ A0) (_hApos : 0 ≤ A_pos)
    (hY_le_MN : Y ≤ MN ^ (1 / 4 : ℝ))
    (hlog_le : 1 + Real.log (4 * MN) ≤ 4 * L)
    (hJ_le : (J_aux : ℝ) ≤ L)
    (hsqrt_beat : (1 + (k : ℝ)) ^ 2 * (1 + Cα ^ 2 * Cβ ^ 2) * ((10 : ℝ) ^ (10 : ℕ)) * L ^ (3 * A0 + 6 + A_pos) ≤ Real.sqrt pMin) :
    let Bdiv : ℝ := 4 * ((4 * MN / Y) * (1 + Real.log (4 * MN)) ^ 3 + (4 * MN) ^ (3 / 4 : ℝ) * (1 + Real.log (4 * MN)) ^ 2)
    let Bpair : ℝ := Cα ^ 2 * Cβ ^ 2 * (Bdiv + (8 * (L ^ A0) ^ 2 * L ^ A0 / Y) * (88 * MN * (1 + Real.log (4 * MN)) ^ 3))
    16 * Y ^ 2 * ((((k * J_aux ^ 2 : ℕ) : ℝ) + ((k * J_aux : ℕ) : ℝ) * (2 * (k : ℝ) + 16 * L)) * (1 / (pMin * (1 / 8 : ℝ)))) * Bpair +
    16 * Y ^ 2 * ((k : ℝ) / (pMin * (1 / 8 : ℝ))) * (Cα ^ 2 * Cβ ^ 2 * Bdiv) +
    11264 * ((k : ℝ) / (pMin * (1 / 8 : ℝ))) * MN * Y * Cα ^ 2 * Cβ ^ 2 * ((L ^ A0) ^ 2 * L ^ A0) * (1 + Real.log (4 * MN)) ^ 3 +
    45056 * (k : ℝ) * Cα ^ 2 * Cβ ^ 2 * MN * Y * ((L ^ A0) ^ 2 * L ^ A0) * (1 + Real.log (4 * MN)) ^ 3 / Real.sqrt pMin ≤
      (1 / 4 : ℝ) * MN * Y * L ^ (-A_pos) := by
  intro Bdiv Bpair
  have hLpos : 0 < L := by linarith
  have hYpos : 0 < Y := by linarith
  have hMNpos : 0 < MN := by linarith
  have hpPos : 0 < pMin := by linarith
  have hsqPos : 0 < Real.sqrt pMin := Real.sqrt_pos.mpr hpPos
  have hsq_le_p : Real.sqrt pMin ≤ pMin := by
    have h1 : Real.sqrt pMin ≤ Real.sqrt (pMin ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq hpPos.le] at h1
  have hinv_le : 1 / pMin ≤ 1 / Real.sqrt pMin := one_div_le_one_div_of_le hsqPos hsq_le_p
  have hlog_nn : 0 ≤ 1 + Real.log (4 * MN) := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 4 * MN)]
  have hlog3 : (1 + Real.log (4 * MN)) ^ 3 ≤ 64 * L ^ 3 := (pow_le_pow_left₀ hlog_nn hlog_le 3).trans_eq (by ring)
  have hlog2 : (1 + Real.log (4 * MN)) ^ 2 ≤ 16 * L ^ 3 := by
    have h1 := (pow_le_pow_left₀ hlog_nn hlog_le 2).trans_eq (by ring : (4 * L) ^ 2 = 16 * L ^ 2)
    have h2 : L ^ 2 ≤ L ^ 3 := by nlinarith [sq_nonneg L]
    nlinarith
  have hYMN34 : Y * (4 * MN) ^ (3 / 4 : ℝ) ≤ 4 * MN := by
    have h4 : (4 : ℝ) ^ (3 / 4 : ℝ) ≤ 4 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 4)
    have hadd : MN ^ (1 / 4 : ℝ) * MN ^ (3 / 4 : ℝ) = MN := by rw [← Real.rpow_add hMNpos]; norm_num
    rw [Real.mul_rpow (by norm_num) hMNpos.le]
    calc Y * ((4 : ℝ) ^ (3 / 4 : ℝ) * MN ^ (3 / 4 : ℝ))
        ≤ MN ^ (1 / 4 : ℝ) * (4 * MN ^ (3 / 4 : ℝ)) :=
          mul_le_mul hY_le_MN (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hMNpos.le _)) (by positivity) (by positivity)
      _ = 4 * (MN ^ (1 / 4 : ℝ) * MN ^ (3 / 4 : ℝ)) := by ring
      _ = 4 * MN := by rw [hadd]
  have hL3A : (L ^ A0) ^ 2 * L ^ A0 = L ^ (3 * A0) := by
    rw [show (L ^ A0) ^ 2 * L ^ A0 = (L ^ A0) ^ (3 : ℕ) by ring, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; ring
  have hL3A1 : (1 : ℝ) ≤ L ^ (3 * A0) := by rw [← hL3A]; nlinarith
  have hYBdiv : Y * Bdiv ≤ 1280 * MN * L ^ 3 := by
    dsimp [Bdiv]
    have h1 : Y * ((4 * MN / Y) * (1 + Real.log (4 * MN)) ^ 3) ≤ 256 * MN * L ^ 3 := by
      rw [show Y * ((4 * MN / Y) * (1 + Real.log (4 * MN)) ^ 3) = 4 * MN * (1 + Real.log (4 * MN)) ^ 3 by field_simp [hYpos.ne']]
      nlinarith [mul_le_mul_of_nonneg_left hlog3 (by positivity : (0 : ℝ) ≤ 4 * MN)]
    have h2 : Y * ((4 * MN) ^ (3 / 4 : ℝ) * (1 + Real.log (4 * MN)) ^ 2) ≤ 64 * MN * L ^ 3 :=
      calc Y * ((4 * MN) ^ (3 / 4 : ℝ) * (1 + Real.log (4 * MN)) ^ 2)
          = (Y * (4 * MN) ^ (3 / 4 : ℝ)) * (1 + Real.log (4 * MN)) ^ 2 := by ring
        _ ≤ (4 * MN) * (16 * L ^ 3) := mul_le_mul hYMN34 hlog2 (by positivity) (by positivity)
        _ = 64 * MN * L ^ 3 := by ring
    linarith
  have hYBpair : Y * (Bdiv + (8 * (L ^ A0) ^ 2 * L ^ A0 / Y) * (88 * MN * (1 + Real.log (4 * MN)) ^ 3)) ≤
      46336 * MN * L ^ (3 * A0) * L ^ 3 := by
    rw [mul_add]
    have h1 : Y * Bdiv ≤ 1280 * MN * L ^ (3 * A0) * L ^ 3 := by
      have := mul_le_mul_of_nonneg_left hL3A1 (by positivity : (0 : ℝ) ≤ 1280 * MN * L ^ 3); linarith
    have h2 : Y * ((8 * (L ^ A0) ^ 2 * L ^ A0 / Y) * (88 * MN * (1 + Real.log (4 * MN)) ^ 3)) ≤ 45056 * MN * L ^ (3 * A0) * L ^ 3 := by
      have heq : Y * ((8 * (L ^ A0) ^ 2 * L ^ A0 / Y) * (88 * MN * (1 + Real.log (4 * MN)) ^ 3)) =
          704 * MN * L ^ (3 * A0) * (1 + Real.log (4 * MN)) ^ 3 := by
        rw [mul_assoc 8 ((L ^ A0) ^ 2) (L ^ A0), hL3A]; field_simp [hYpos.ne']; ring
      rw [heq]
      calc 704 * MN * L ^ (3 * A0) * (1 + Real.log (4 * MN)) ^ 3
          ≤ 704 * MN * L ^ (3 * A0) * (64 * L ^ 3) := mul_le_mul_of_nonneg_left hlog3 (by positivity)
        _ = 45056 * MN * L ^ (3 * A0) * L ^ 3 := by ring
    linarith
  have hpoly_k : (((k * J_aux ^ 2 : ℕ) : ℝ) + ((k * J_aux : ℕ) : ℝ) * (2 * (k : ℝ) + 16 * L)) ≤ 20 * (1 + (k : ℝ)) ^ 2 * L ^ 2 := by
    push_cast
    have hJ2 : (J_aux : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJ_le 2
    have hJ_L2 : (J_aux : ℝ) ≤ L ^ 2 := hJ_le.trans (by nlinarith only [hL])
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (k : ℝ) * (J_aux : ℝ) ^ 2 ≤ (k : ℝ) * L ^ 2 := mul_le_mul_of_nonneg_left hJ2 hk_nn
    have h2 : (k : ℝ) * (J_aux : ℝ) * (2 * (k : ℝ)) ≤ 2 * (k : ℝ) ^ 2 * L ^ 2 := by
      have := mul_le_mul_of_nonneg_left hJ_L2 (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) ^ 2); linarith
    have h3 : (k : ℝ) * (J_aux : ℝ) * (16 * L) ≤ 16 * (k : ℝ) * L ^ 2 := by
      have := mul_le_mul_of_nonneg_left hJ_le (by positivity : (0 : ℝ) ≤ 16 * (k : ℝ) * L); nlinarith
    have h4 : (k : ℝ) + 2 * (k : ℝ) ^ 2 + 16 * (k : ℝ) ≤ 20 * (1 + (k : ℝ)) ^ 2 := by nlinarith only [hk_nn]
    calc _ ≤ ((k : ℝ) + 2 * (k : ℝ) ^ 2 + 16 * (k : ℝ)) * L ^ 2 := by linarith only [h1, h2, h3]
      _ ≤ 20 * (1 + (k : ℝ)) ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg L)
  have hL3A5 : L ^ (3 * A0) * L ^ 3 * L ^ 2 ≤ L ^ (3 * A0 + 6) := by
    have h1 : L ^ (3 * A0) * L ^ 3 * L ^ 2 = L ^ (3 * A0 + 5) := by
      rw [← Real.rpow_natCast L 3, ← Real.rpow_natCast L 2, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; push_cast; ring
    rw [h1]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hL3A3 : L ^ (3 * A0) * L ^ 3 ≤ L ^ (3 * A0 + 6) := by
    have h1 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ L ^ (3 * A0) * L ^ 3); linarith only [this, hL3A5]
  have hL3_le : L ^ 3 ≤ L ^ (3 * A0 + 6) := by
    have := mul_le_mul_of_nonneg_right hL3A1 (by positivity : (0 : ℝ) ≤ L ^ 3); linarith only [this, hL3A3]
  have hC_le : Cα ^ 2 * Cβ ^ 2 ≤ 1 + Cα ^ 2 * Cβ ^ 2 := by linarith
  have hk_le : (k : ℝ) ≤ (1 + (k : ℝ)) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) k]
  -- Bound each of the 4 terms by const * (1+k)^2 * (1+Cα^2 Cβ^2) * L^{3A0+6} / √pMin * (MN * Y)
  have ht1 : 16 * Y ^ 2 * ((((k * J_aux ^ 2 : ℕ) : ℝ) + ((k * J_aux : ℕ) : ℝ) * (2 * (k : ℝ) + 16 * L)) * (1 / (pMin * (1 / 8 : ℝ)))) * Bpair ≤
      (128 * 20 * 46336) * (1 + (k : ℝ)) ^ 2 * (1 + Cα ^ 2 * Cβ ^ 2) * L ^ (3 * A0 + 6) / Real.sqrt pMin * (MN * Y) := by
    have hrew : 16 * Y ^ 2 * ((((k * J_aux ^ 2 : ℕ) : ℝ) + ((k * J_aux : ℕ) : ℝ) * (2 * (k : ℝ) + 16 * L)) * (1 / (pMin * (1 / 8 : ℝ)))) * Bpair =
        (128 * (1 / pMin)) * Y * ((((k * J_aux ^ 2 : ℕ) : ℝ) + ((k * J_aux : ℕ) : ℝ) * (2 * (k : ℝ) + 16 * L))) * (Cα ^ 2 * Cβ ^ 2) *
          (Y * (Bdiv + (8 * (L ^ A0) ^ 2 * L ^ A0 / Y) * (88 * MN * (1 + Real.log (4 * MN)) ^ 3))) := by
      dsimp [Bpair]; field_simp [hpPos.ne']; ring
    rw [hrew]
    calc _ ≤ (128 * (1 / Real.sqrt pMin)) * Y * (20 * (1 + (k : ℝ)) ^ 2 * L ^ 2) * (1 + Cα ^ 2 * Cβ ^ 2) * (46336 * MN * L ^ (3 * A0) * L ^ 3) := by
          gcongr
      _ = (128 * 20 * 46336) * (1 + (k : ℝ)) ^ 2 * (1 + Cα ^ 2 * Cβ ^ 2) * (L ^ (3 * A0) * L ^ 3 * L ^ 2) / Real.sqrt pMin * (MN * Y) := by ring
      _ ≤ _ := by gcongr
  have ht2 : 16 * Y ^ 2 * ((k : ℝ) / (pMin * (1 / 8 : ℝ))) * (Cα ^ 2 * Cβ ^ 2 * Bdiv) ≤
      (128 * 1280) * (1 + (k : ℝ)) ^ 2 * (1 + Cα ^ 2 * Cβ ^ 2) * L ^ (3 * A0 + 6) / Real.sqrt pMin * (MN * Y) := by
    have hrew : 16 * Y ^ 2 * ((k : ℝ) / (pMin * (1 / 8 : ℝ))) * (Cα ^ 2 * Cβ ^ 2 * Bdiv) =
        (128 * (1 / pMin)) * Y * (k : ℝ) * (Cα ^ 2 * Cβ ^ 2) * (Y * Bdiv) := by field_simp [hpPos.ne']; ring
    rw [hrew]
    calc _ ≤ (128 * (1 / Real.sqrt pMin)) * Y * (1 + (k : ℝ)) ^ 2 * (1 + Cα ^ 2 * Cβ ^ 2) * (1280 * MN * L ^ 3) := by
          gcongr
      _ = (128 * 1280) * (1 + (k : ℝ)) ^ 2 * (1 + Cα ^ 2 * Cβ ^ 2) * L ^ 3 / Real.sqrt pMin * (MN * Y) := by ring
      _ ≤ _ := by gcongr
  have ht3 : 11264 * ((k : ℝ) / (pMin * (1 / 8 : ℝ))) * MN * Y * Cα ^ 2 * Cβ ^ 2 * ((L ^ A0) ^ 2 * L ^ A0) * (1 + Real.log (4 * MN)) ^ 3 ≤
      (90112 * 64) * (1 + (k : ℝ)) ^ 2 * (1 + Cα ^ 2 * Cβ ^ 2) * L ^ (3 * A0 + 6) / Real.sqrt pMin * (MN * Y) := by
    have hrew : 11264 * ((k : ℝ) / (pMin * (1 / 8 : ℝ))) * MN * Y * Cα ^ 2 * Cβ ^ 2 * ((L ^ A0) ^ 2 * L ^ A0) * (1 + Real.log (4 * MN)) ^ 3 =
        (90112 * (1 / pMin)) * (k : ℝ) * (Cα ^ 2 * Cβ ^ 2) * L ^ (3 * A0) * (1 + Real.log (4 * MN)) ^ 3 * (MN * Y) := by
      rw [hL3A, div_mul_eq_div_div, div_div_eq_mul_div, div_one]; ring
    rw [hrew]
    calc _ ≤ (90112 * (1 / Real.sqrt pMin)) * (1 + (k : ℝ)) ^ 2 * (1 + Cα ^ 2 * Cβ ^ 2) * L ^ (3 * A0) * (64 * L ^ 3) * (MN * Y) := by
          gcongr
      _ = (90112 * 64) * (1 + (k : ℝ)) ^ 2 * (1 + Cα ^ 2 * Cβ ^ 2) * (L ^ (3 * A0) * L ^ 3) / Real.sqrt pMin * (MN * Y) := by ring
      _ ≤ _ := by gcongr
  have ht4 : 45056 * (k : ℝ) * Cα ^ 2 * Cβ ^ 2 * MN * Y * ((L ^ A0) ^ 2 * L ^ A0) * (1 + Real.log (4 * MN)) ^ 3 / Real.sqrt pMin ≤
      (45056 * 64) * (1 + (k : ℝ)) ^ 2 * (1 + Cα ^ 2 * Cβ ^ 2) * L ^ (3 * A0 + 6) / Real.sqrt pMin * (MN * Y) := by
    have hrew : 45056 * (k : ℝ) * Cα ^ 2 * Cβ ^ 2 * MN * Y * ((L ^ A0) ^ 2 * L ^ A0) * (1 + Real.log (4 * MN)) ^ 3 / Real.sqrt pMin =
        (45056 / Real.sqrt pMin) * (k : ℝ) * (Cα ^ 2 * Cβ ^ 2) * L ^ (3 * A0) * (1 + Real.log (4 * MN)) ^ 3 * (MN * Y) := by
      rw [hL3A]; ring
    rw [hrew]
    calc _ ≤ (45056 / Real.sqrt pMin) * (1 + (k : ℝ)) ^ 2 * (1 + Cα ^ 2 * Cβ ^ 2) * L ^ (3 * A0) * (64 * L ^ 3) * (MN * Y) := by
          gcongr
      _ = (45056 * 64) * (1 + (k : ℝ)) ^ 2 * (1 + Cα ^ 2 * Cβ ^ 2) * (L ^ (3 * A0) * L ^ 3) / Real.sqrt pMin * (MN * Y) := by ring
      _ ≤ _ := by gcongr
  have hcomb : (128 * 20 * 46336 + 128 * 1280 + 90112 * 64 + 45056 * 64 : ℝ) *
      (1 + (k : ℝ)) ^ 2 * (1 + Cα ^ 2 * Cβ ^ 2) * L ^ (3 * A0 + 6) / Real.sqrt pMin ≤ (1 / 4 : ℝ) * L ^ (-A_pos) := by
    rw [div_le_iff₀ hsqPos]
    have hexp : L ^ (-A_pos) * L ^ (3 * A0 + 6 + A_pos) = L ^ (3 * A0 + 6) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have hnum : (128 * 20 * 46336 + 128 * 1280 + 90112 * 64 + 45056 * 64 : ℝ) ≤ (1 / 4 : ℝ) * ((10 : ℝ) ^ (10 : ℕ)) := by norm_num
    calc _ ≤ ((1 / 4 : ℝ) * ((10 : ℝ) ^ (10 : ℕ))) * (1 + (k : ℝ)) ^ 2 * (1 + Cα ^ 2 * Cβ ^ 2) * L ^ (3 * A0 + 6) := by gcongr
      _ = (1 / 4 : ℝ) * L ^ (-A_pos) * ((1 + (k : ℝ)) ^ 2 * (1 + Cα ^ 2 * Cβ ^ 2) * ((10 : ℝ) ^ (10 : ℕ)) * L ^ (3 * A0 + 6 + A_pos)) := by
          rw [← hexp]; ring
      _ ≤ (1 / 4 : ℝ) * L ^ (-A_pos) * Real.sqrt pMin := mul_le_mul_of_nonneg_left hsqrt_beat (by positivity)
  calc _ ≤ (128 * 20 * 46336 + 128 * 1280 + 90112 * 64 + 45056 * 64 : ℝ) *
          (1 + (k : ℝ)) ^ 2 * (1 + Cα ^ 2 * Cβ ^ 2) * L ^ (3 * A0 + 6) / Real.sqrt pMin * (MN * Y) := by
        have hsum := add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
        exact hsum.trans_eq (by ring)
    _ ≤ ((1 / 4 : ℝ) * L ^ (-A_pos)) * (MN * Y) := mul_le_mul_of_nonneg_right hcomb (by positivity)
    _ = (1 / 4 : ℝ) * MN * Y * L ^ (-A_pos) := by ring

/-- `ε`-parametric envelope bounds (`E := exp(L^{1 - ε/8})`). -/
structure MinorSec6EBds (cfg : GoldbachMod8bComp.Mod8bDynCfg) (G : GoldbachMod8bComp.Mod8bGrid)
    (ε x_ag δ0 E0 : ℝ) (pMax : ℕ) : Prop where
  h10DY_N3 : 10 * cfg.D * cfg.Y / (G.N3 : ℝ) ≤ 1 / 16
  hWbd_N3 : (GoldbachMod8bComp.q1c cfg : ℝ) / (G.N3 : ℝ) ≤ 1 / 64
  hx_inv10 : x_ag ^ (-(δ0 / 100 / 10)) ≤ (Real.exp (cfg.L ^ (1 - ε / 8)) ^ 20)⁻¹
  hx_inv_half : x_ag ^ (δ0 / 100 / 2) * x_ag ^ (-(δ0 / 100)) ≤ (Real.exp (cfg.L ^ (1 - ε / 8)) ^ 20)⁻¹
  h1_N3_le : 1 / (G.N3 : ℝ) ≤ (Real.exp (cfg.L ^ (1 - ε / 8)) ^ 20)⁻¹
  hWbd_E : (GoldbachMod8bComp.q1c cfg : ℝ) ≤ Real.exp (cfg.L ^ (1 - ε / 8))
  hR_E : (cfg.R : ℝ) ≤ Real.exp (cfg.L ^ (1 - ε / 8))
  hVinv_E : 1 / cfg.V_tot ≤ Real.exp (cfg.L ^ (1 - ε / 8))
  hκ_E : cfg.κ_J ≤ Real.exp (cfg.L ^ (1 - ε / 8))
  hSmax_br_E : (pMax : ℝ) ^ ((2 * cfg.R + 1) * cfg.k * (cfg.J_aux + 1)) ≤ Real.exp (cfg.L ^ (1 - ε / 8))
  hPcard_J2 : ((∏ i : Fin cfg.k, (cfg.P.pool i).card : ℕ) : ℝ) ^ (cfg.J_aux + 2) ≤ Real.exp (cfg.L ^ (1 - ε / 8))
  hW1_E : ((2 * (16 + ⌊10 * cfg.D * cfg.Y⌋₊ + 1) + 1 : ℕ) : ℝ) ≤ 55 * Real.exp (cfg.L ^ (1 - ε / 8))
  hSrem_E : 2 * cfg.D * (4 * cfg.Y) ^ 2 ≤ 32 * Real.exp (cfg.L ^ (1 - ε / 8)) ^ 2
  hBndMax_E : ((4 * ((cfg.J_aux + 1) ^ cfg.k * ⌊cfg.Y ^ (1 / 5 : ℝ)⌋₊ *
      (⌈((⌊cfg.Y ^ (1 / 5 : ℝ)⌋₊ * (⌊8 * cfg.D * cfg.Y⌋₊ + 1) : ℕ) : ℝ)⌉₊ + 2) +
      2 ^ cfg.k * ((cfg.J_aux + 1) ^ cfg.k * (∏ i : Fin cfg.k, (cfg.P.pool i).card)) ^ 2 *
      (∏ i : Fin cfg.k, (cfg.P.pool i).card) * (⌈(((⌊8 * cfg.D * cfg.Y⌋₊ + 1) * pMax ^ cfg.k : ℕ) : ℝ)⌉₊ + 2)) : ℕ) : ℝ) ≤
      100 * Real.exp (cfg.L ^ (1 - ε / 8)) ^ 8
  hBndG_E : ((4 * ((cfg.J_aux + 1) ^ cfg.k * ⌊cfg.Y ^ (1 / 5 : ℝ)⌋₊ *
      (⌈((⌊cfg.Y ^ (1 / 5 : ℝ)⌋₊ * pMax ^ (cfg.k * cfg.J_aux) : ℕ) : ℝ) * 4096⌉₊ + 2) +
      2 ^ cfg.k * ((cfg.J_aux + 1) ^ cfg.k * (∏ i : Fin cfg.k, (cfg.P.pool i).card)) ^ 2 *
      (∏ i : Fin cfg.k, (cfg.P.pool i).card) * (⌈((pMax ^ (cfg.k * cfg.J_aux) * pMax ^ cfg.k : ℕ) : ℝ) * 4096⌉₊ + 2)) : ℕ) : ℝ) ≤
      400000 * Real.exp (cfg.L ^ (1 - ε / 8)) ^ 8
  hWtot_E : ((((2 * GoldbachMod8bComp.q1c cfg + 1 : ℕ) : ℝ) ^ 2 *
      ((∏ i : Fin cfg.k, (cfg.P.pool i).card : ℕ) : ℝ) ^ (cfg.J_aux + 1)) ^ (2 * cfg.R + 1)) *
      (cfg.κ_J * (1 / cfg.V_tot) ^ (2 * cfg.R)) * ((1 + 8 * (cfg.L ^ cfg.A0) ^ 3) ^ (2 * cfg.R)) ≤
      Real.exp (cfg.L ^ (1 - ε / 8)) ^ 4
  hL2RE_le : cfg.L ^ ((2 * (cfg.R : ℝ)) * (E0 + 4)) ≤ Real.exp (cfg.L ^ (1 - ε / 8))

set_option maxHeartbeats 600000 in
private lemma qm0_eps (l : GoldbachMod8bComp.Mod8bDynCfg) {ε E0 : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hL2 : 2 ≤ l.L) (hE0 : 0 ≤ E0) (hLA1 : 1 ≤ l.L ^ l.A0)
    (hVinv : 1 / l.V_tot ≤ (8 : ℝ) ^ l.k)
    (hκ_E : l.κ_J ≤ Real.exp (l.L ^ (1 - ε / 8)))
    (hL_exp : l.L ≤ Real.exp (l.L ^ (ε / 32)))
    (hJ1 : (l.J_aux + 1 : ℝ) ≤ 2 * l.L ^ (ε / 32))
    (hR_le : (l.R : ℝ) ≤ l.L ^ (1 / 2 - ε / 16))
    (hq1c_le : ((GoldbachMod8bComp.q1c l : ℕ) : ℝ) ≤ Real.exp (9 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)))
    (hPcard_le : ((∏ i : Fin l.k, (l.P.pool i).card : ℕ) : ℝ) ≤ Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8)))
    (hsub_env : (100 * (l.k : ℝ) + 40 * (E0 + 4) + 20 * (max l.A0 0 + 2) + 400) * l.L ^ (1 - 5 * ε / 32) ≤ l.L ^ (1 - ε / 8)) :
    ((((2 * GoldbachMod8bComp.q1c l + 1 : ℕ) : ℝ) ^ 2 *
      ((∏ i : Fin l.k, (l.P.pool i).card : ℕ) : ℝ) ^ (l.J_aux + 1)) ^ (2 * l.R + 1)) *
      (l.κ_J * (1 / l.V_tot) ^ (2 * l.R)) * ((1 + 8 * (l.L ^ l.A0) ^ 3) ^ (2 * l.R)) ≤
      Real.exp (l.L ^ (1 - ε / 8)) ^ 4 ∧
    l.L ^ ((2 * (l.R : ℝ)) * (E0 + 4)) ≤ Real.exp (l.L ^ (1 - ε / 8)) := by
  have hLpos : 0 < l.L := by linarith only [hL2]
  have hL1 : 1 ≤ l.L := by linarith only [hL2]
  set E : ℝ := Real.exp (l.L ^ (1 - ε / 8))
  have hEpos : 0 < E := Real.exp_pos _
  set Pcard : ℕ := ∏ i : Fin l.k, (l.P.pool i).card
  have hsub1 : (1 : ℝ) ≤ l.L ^ (1 - 5 * ε / 32) := Real.one_le_rpow hL1 (by linarith)
  have hρ_sub : l.L ^ (1 / 2 - ε / 16) ≤ l.L ^ (1 - 5 * ε / 32) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hργ_sub : l.L ^ (1 / 2 - ε / 32) ≤ l.L ^ (1 - 5 * ε / 32) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hk_nn : (0 : ℝ) ≤ (l.k : ℝ) := Nat.cast_nonneg _
  have hA0_nn : 0 ≤ max l.A0 0 := le_max_right _ _
  have h100k : 100 * (l.k : ℝ) * l.L ^ (1 - 5 * ε / 32) ≤ l.L ^ (1 - ε / 8) := by nlinarith only [hsub_env, hsub1, hk_nn, hE0, hA0_nn]
  have hWtot_E : ((((2 * GoldbachMod8bComp.q1c l + 1 : ℕ) : ℝ) ^ 2 * (Pcard : ℝ) ^ (l.J_aux + 1)) ^ (2 * l.R + 1)) *
      (l.κ_J * (1 / l.V_tot) ^ (2 * l.R)) * ((1 + 8 * (l.L ^ l.A0) ^ 3) ^ (2 * l.R)) ≤ E ^ 4 := by
    have h2R1 : (2 * (l.R : ℝ) + 1) ≤ 3 * l.L ^ (1 / 2 - ε / 16) := by
      have h1 : (1 : ℝ) ≤ l.L ^ (1 / 2 - ε / 16) := Real.one_le_rpow hL1 (by linarith)
      linarith only [hR_le, h1]
    have hprod_sub : l.L ^ (1 / 2 - ε / 16) * l.L ^ (1 / 2 - 3 * ε / 32) = l.L ^ (1 - 5 * ε / 32) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have hpart1 : ((((2 * GoldbachMod8bComp.q1c l + 1 : ℕ) : ℝ) ^ 2 * (Pcard : ℝ) ^ (l.J_aux + 1)) ^ (2 * l.R + 1)) ≤ E := by
      have hq2 : ((2 * GoldbachMod8bComp.q1c l + 1 : ℕ) : ℝ) ≤ Real.exp (11 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) := by
        push_cast
        have hk1 : (1 : ℝ) ≤ (l.k : ℝ) := by exact_mod_cast l.hk
        have h3 : (3 : ℝ) ≤ Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) := by
          have hb1 : (1 : ℝ) ≤ l.L ^ (1 / 2 - 3 * ε / 32) := Real.one_le_rpow hL1 (by linarith)
          have h2 : (2 : ℝ) ≤ 2 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32) := by nlinarith only [hk1, hb1]
          linarith only [h2, Real.add_one_le_exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32))]
        have hq1 : (1 : ℝ) ≤ (GoldbachMod8bComp.q1c l : ℝ) := by
          unfold GoldbachMod8bComp.q1c; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) ⌊82000 * (l.R : ℝ) * l.D * l.Y⌋₊]
        calc 2 * (GoldbachMod8bComp.q1c l : ℝ) + 1 ≤ 3 * (GoldbachMod8bComp.q1c l : ℝ) := by linarith only [hq1]
          _ ≤ Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) * Real.exp (9 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) :=
              mul_le_mul h3 hq1c_le (Nat.cast_nonneg _) (by positivity)
          _ = Real.exp (11 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) := by rw [← Real.exp_add]; congr 1; ring
      have hP_pow : (Pcard : ℝ) ^ (l.J_aux + 1) ≤ Real.exp (4 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) := by
        calc (Pcard : ℝ) ^ (l.J_aux + 1) ≤ (Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8))) ^ (l.J_aux + 1) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hPcard_le _
          _ = Real.exp (((l.J_aux + 1 : ℕ) : ℝ) * (2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8))) := (Real.exp_nat_mul _ _).symm
          _ ≤ _ := by
              apply Real.exp_le_exp.mpr; push_cast
              have hadd : l.L ^ (ε / 32) * l.L ^ (1 / 2 - ε / 8) = l.L ^ (1 / 2 - 3 * ε / 32) := by
                rw [← Real.rpow_add hLpos]; congr 1; ring
              have hp : ((l.J_aux : ℝ) + 1) * l.L ^ (1 / 2 - ε / 8) ≤ 2 * l.L ^ (1 / 2 - 3 * ε / 32) :=
                calc _ ≤ (2 * l.L ^ (ε / 32)) * l.L ^ (1 / 2 - ε / 8) := mul_le_mul_of_nonneg_right hJ1 (by positivity)
                  _ = 2 * l.L ^ (1 / 2 - 3 * ε / 32) := by rw [mul_assoc, hadd]
              have hm := mul_le_mul_of_nonneg_left hp hk_nn; linarith only [hm]
      have hbase : ((2 * GoldbachMod8bComp.q1c l + 1 : ℕ) : ℝ) ^ 2 * (Pcard : ℝ) ^ (l.J_aux + 1) ≤
          Real.exp (26 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) :=
        calc _ ≤ (Real.exp (11 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32))) ^ 2 * Real.exp (4 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) :=
              mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hq2 2) hP_pow (pow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)
          _ = Real.exp (26 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      calc _ ≤ (Real.exp (26 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32))) ^ (2 * l.R + 1) :=
            pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) hbase _
        _ = Real.exp (((2 * l.R + 1 : ℕ) : ℝ) * (26 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32))) := (Real.exp_nat_mul _ _).symm
        _ ≤ E := by
            apply Real.exp_le_exp.mpr; push_cast
            have h2 : (2 * (l.R : ℝ) + 1) * l.L ^ (1 / 2 - 3 * ε / 32) ≤ 3 * l.L ^ (1 - 5 * ε / 32) :=
              calc _ ≤ (3 * l.L ^ (1 / 2 - ε / 16)) * l.L ^ (1 / 2 - 3 * ε / 32) := mul_le_mul_of_nonneg_right h2R1 (by positivity)
                _ = 3 * l.L ^ (1 - 5 * ε / 32) := by rw [mul_assoc, hprod_sub]
            have hm := mul_le_mul_of_nonneg_left h2 hk_nn; nlinarith only [hm, h100k, hsub1, hk_nn]
    have hpart2 : (1 / l.V_tot) ^ (2 * l.R) ≤ E := by
      have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith only [Real.add_one_le_exp (8 : ℝ)]
      calc (1 / l.V_tot) ^ (2 * l.R) ≤ ((8 : ℝ) ^ l.k) ^ (2 * l.R) := pow_le_pow_left₀ (by have := l.V_tot_pos; positivity) hVinv _
        _ = (8 : ℝ) ^ (l.k * (2 * l.R)) := (pow_mul _ _ _).symm
        _ ≤ (Real.exp 8) ^ (l.k * (2 * l.R)) := pow_le_pow_left₀ (by norm_num) h8 _
        _ = Real.exp (((l.k * (2 * l.R) : ℕ) : ℝ) * 8) := (Real.exp_nat_mul _ _).symm
        _ ≤ E := by apply Real.exp_le_exp.mpr; push_cast; have hRsub := hR_le.trans hρ_sub; nlinarith only [hRsub, h100k, hsub1, hk_nn]
    have hpart3 : (1 + 8 * (l.L ^ l.A0) ^ 3) ^ (2 * l.R) ≤ E := by
      have hbase : 1 + 8 * (l.L ^ l.A0) ^ 3 ≤ l.L ^ (3 * max l.A0 0 + 4) := by
        have hl : l.L ^ l.A0 ≤ l.L ^ (max l.A0 0) := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
        have h9 : (9 : ℝ) ≤ l.L ^ (4 : ℝ) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have : (2 : ℝ) ^ 4 ≤ l.L ^ 4 := pow_le_pow_left₀ (by norm_num) hL2 4; norm_num at this; linarith
        have h3 : (l.L ^ l.A0) ^ 3 ≤ l.L ^ (3 * max l.A0 0) :=
          calc (l.L ^ l.A0) ^ 3 ≤ (l.L ^ (max l.A0 0)) ^ 3 := pow_le_pow_left₀ (by positivity) hl 3
            _ = l.L ^ (3 * max l.A0 0) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
        have h1 : (1 : ℝ) ≤ (l.L ^ l.A0) ^ 3 := one_le_pow₀ hLA1
        calc 1 + 8 * (l.L ^ l.A0) ^ 3 ≤ 9 * (l.L ^ l.A0) ^ 3 := by linarith only [h1]
          _ ≤ l.L ^ (4 : ℝ) * l.L ^ (3 * max l.A0 0) := mul_le_mul h9 h3 (by positivity) (by positivity)
          _ = l.L ^ (3 * max l.A0 0 + 4) := by rw [← Real.rpow_add hLpos]; congr 1; ring
      have hadd : l.L ^ (1 / 2 - ε / 16) * l.L ^ (ε / 32) = l.L ^ (1 / 2 - ε / 32) := by rw [← Real.rpow_add hLpos]; congr 1; ring
      have h20 : 20 * (max l.A0 0 + 2) * l.L ^ (1 - 5 * ε / 32) ≤ l.L ^ (1 - ε / 8) := by nlinarith only [hsub_env, hsub1, hk_nn, hE0, hA0_nn]
      calc (1 + 8 * (l.L ^ l.A0) ^ 3) ^ (2 * l.R)
          ≤ (l.L ^ (3 * max l.A0 0 + 4)) ^ (2 * l.R) := pow_le_pow_left₀ (by positivity) hbase _
        _ ≤ ((Real.exp (l.L ^ (ε / 32))) ^ (3 * max l.A0 0 + 4)) ^ (2 * l.R) :=
            pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow hLpos.le hL_exp (by positivity)) _
        _ = Real.exp (((2 * l.R : ℕ) : ℝ) * ((3 * max l.A0 0 + 4) * l.L ^ (ε / 32))) := by
            rw [← Real.exp_mul, ← Real.exp_nat_mul]; congr 1; ring
        _ ≤ E := by
            apply Real.exp_le_exp.mpr; push_cast
            have h2 : (2 * (l.R : ℝ)) * l.L ^ (ε / 32) ≤ 2 * l.L ^ (1 - 5 * ε / 32) :=
              calc _ ≤ (2 * l.L ^ (1 / 2 - ε / 16)) * l.L ^ (ε / 32) := mul_le_mul_of_nonneg_right (by linarith only [hR_le]) (by positivity)
                _ = 2 * l.L ^ (1 / 2 - ε / 32) := by rw [mul_assoc, hadd]
                _ ≤ 2 * l.L ^ (1 - 5 * ε / 32) := by linarith only [hργ_sub]
            have hm := mul_le_mul_of_nonneg_left h2 (by linarith only [hA0_nn] : 0 ≤ 3 * max l.A0 0 + 4)
            have hi : (2 * (l.R : ℝ)) * ((3 * max l.A0 0 + 4) * l.L ^ (ε / 32)) =
                (3 * max l.A0 0 + 4) * ((2 * (l.R : ℝ)) * l.L ^ (ε / 32)) := by ring
            rw [hi]; nlinarith only [hm, h20, hsub1, hA0_nn]
    calc _ ≤ E * (E * E) * E :=
          mul_le_mul (mul_le_mul hpart1 (mul_le_mul hκ_E hpart2 (by have := l.V_tot_pos; positivity) hEpos.le)
            (by have := l.κ_J_pos; have := l.V_tot_pos; positivity) hEpos.le) hpart3 (by positivity) (by positivity)
      _ = E ^ 4 := by ring
  have hL2RE : l.L ^ ((2 * (l.R : ℝ)) * (E0 + 4)) ≤ E := by
    have hadd : l.L ^ (1 / 2 - ε / 16) * l.L ^ (ε / 32) = l.L ^ (1 / 2 - ε / 32) := by rw [← Real.rpow_add hLpos]; congr 1; ring
    have h40 : 40 * (E0 + 4) * l.L ^ (1 - 5 * ε / 32) ≤ l.L ^ (1 - ε / 8) := by nlinarith only [hsub_env, hsub1, hk_nn, hE0, hA0_nn]
    calc l.L ^ ((2 * (l.R : ℝ)) * (E0 + 4))
        ≤ (Real.exp (l.L ^ (ε / 32))) ^ ((2 * (l.R : ℝ)) * (E0 + 4)) := Real.rpow_le_rpow hLpos.le hL_exp (by positivity)
      _ = Real.exp ((2 * (l.R : ℝ)) * (E0 + 4) * l.L ^ (ε / 32)) := by rw [← Real.exp_mul]; congr 1; ring
      _ ≤ E := by
          apply Real.exp_le_exp.mpr
          have h2 : (2 * (l.R : ℝ)) * l.L ^ (ε / 32) ≤ 2 * l.L ^ (1 - 5 * ε / 32) :=
            calc _ ≤ (2 * l.L ^ (1 / 2 - ε / 16)) * l.L ^ (ε / 32) := mul_le_mul_of_nonneg_right (by linarith only [hR_le]) (by positivity)
              _ = 2 * l.L ^ (1 / 2 - ε / 32) := by rw [mul_assoc, hadd]
              _ ≤ 2 * l.L ^ (1 - 5 * ε / 32) := by linarith only [hργ_sub]
          have hm := mul_le_mul_of_nonneg_left h2 (by linarith only [hE0] : 0 ≤ E0 + 4)
          have hi : (2 * (l.R : ℝ)) * (E0 + 4) * l.L ^ (ε / 32) = (E0 + 4) * ((2 * (l.R : ℝ)) * l.L ^ (ε / 32)) := by ring
          rw [hi]; nlinarith only [hm, h40, hsub1, hE0]
  exact ⟨hWtot_E, hL2RE⟩

set_option maxHeartbeats 600000 in
lemma qmk_eps (l : GoldbachMod8bComp.Mod8bDynCfg) (G : GoldbachMod8bComp.Mod8bGrid) (ε x_ag δ0 : ℝ)
    {pMax : ℕ} {C_rem C_br E0 A_pos : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hL2 : 2 ≤ l.L) (hE0 : 0 ≤ E0) (_hApos : 0 ≤ A_pos)
    (hCrem : 0 < C_rem) (hCbr : 0 < C_br) (hδ : 0 < δ0) (hLA1 : 1 ≤ l.L ^ l.A0)
    (hY1 : 1 ≤ l.Y) (hD1 : 1 ≤ l.D) (hVlo : ∀ i : Fin l.k, (1 / 8 : ℝ) ≤ l.P.V i)
    (hG : G = gridOf x_ag δ0) (hx16 : 16 ≤ x_ag)
    (hL_exp : l.L ≤ Real.exp (l.L ^ (ε / 32)))
    (hJ1 : (l.J_aux + 1 : ℝ) ≤ 2 * l.L ^ (ε / 32))
    (hR_le : (l.R : ℝ) ≤ l.L ^ (1 / 2 - ε / 16))
    (hDY_le : l.D * l.Y ≤ Real.exp (7 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)))
    (hq1c_le : ((GoldbachMod8bComp.q1c l : ℕ) : ℝ) ≤ Real.exp (9 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)))
    (hpMax_le : (pMax : ℝ) ≤ Real.exp (2 * l.L ^ (1 / 2 - ε / 8)))
    (hPcard_le : ((∏ i : Fin l.k, (l.P.pool i).card : ℕ) : ℝ) ≤ Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8)))
    (hsub_env : (100 * (l.k : ℝ) + 40 * (E0 + 4) + 20 * (max l.A0 0 + 2) + 400) * l.L ^ (1 - 5 * ε / 32) ≤ l.L ^ (1 - ε / 8))
    (hconst_env : ((10 : ℝ) ^ (13 : ℕ)) * (1 + C_rem + C_br) * (1 + l.L ^ A_pos) * l.L ≤ Real.exp (l.L ^ (1 - ε / 8)))
    (hxag_beat : Real.exp (20 * l.L ^ (1 - ε / 8)) ≤ x_ag ^ (δ0 / 1000)) :
    MinorSec6EBds l G ε x_ag δ0 E0 pMax := by
  have hLpos : 0 < l.L := by linarith only [hL2]
  have hL1 : 1 ≤ l.L := by linarith only [hL2]
  have hxpos : 0 < x_ag := by linarith only [hx16]
  have hx1 : 1 ≤ x_ag := by linarith only [hx16]
  have hgp := gridOf_props hx16 hδ; rw [← hG] at hgp
  rcases hgp with ⟨_, _, hN3_le, _, _, _, _⟩
  set E : ℝ := Real.exp (l.L ^ (1 - ε / 8))
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hEpos : 0 < E := Real.exp_pos _
  have hsub1 : (1 : ℝ) ≤ l.L ^ (1 - 5 * ε / 32) := Real.one_le_rpow hL1 (by linarith)
  have hβγ_sub : l.L ^ (1 / 2 - 3 * ε / 32) ≤ l.L ^ (1 - 5 * ε / 32) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hβ_sub : l.L ^ (1 / 2 - ε / 8) ≤ l.L ^ (1 - 5 * ε / 32) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hγ_sub : l.L ^ (ε / 32) ≤ l.L ^ (1 - 5 * ε / 32) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have h2γ_sub : l.L ^ (ε / 16) ≤ l.L ^ (1 - 5 * ε / 32) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hρ_sub : l.L ^ (1 / 2 - ε / 16) ≤ l.L ^ (1 - 5 * ε / 32) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hsub_env_le : l.L ^ (1 - 5 * ε / 32) ≤ l.L ^ (1 - ε / 8) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hk_nn : (0 : ℝ) ≤ (l.k : ℝ) := Nat.cast_nonneg _
  have hA0_nn : 0 ≤ max l.A0 0 := le_max_right _ _
  have h100k : 100 * (l.k : ℝ) * l.L ^ (1 - 5 * ε / 32) ≤ l.L ^ (1 - ε / 8) := by nlinarith only [hsub_env, hsub1, hk_nn, hE0, hA0_nn]
  have hx_inv10 : x_ag ^ (-(δ0 / 100 / 10)) ≤ (E ^ 20)⁻¹ := by
    have heq : δ0 / 100 / 10 = δ0 / 1000 := by ring
    rw [heq, Real.rpow_neg hxpos.le, inv_le_inv₀ (Real.rpow_pos_of_pos hxpos _) (pow_pos hEpos 20)]
    calc E ^ 20 = Real.exp ((20 : ℕ) * l.L ^ (1 - ε / 8)) := (Real.exp_nat_mul _ 20).symm
      _ = Real.exp (20 * l.L ^ (1 - ε / 8)) := by norm_num
      _ ≤ x_ag ^ (δ0 / 1000) := hxag_beat
  have hx_inv_half : x_ag ^ (δ0 / 100 / 2) * x_ag ^ (-(δ0 / 100)) ≤ (E ^ 20)⁻¹ := by
    rw [← Real.rpow_add hxpos]; exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ])).trans hx_inv10
  have h1_N3_le : 1 / (G.N3 : ℝ) ≤ (E ^ 20)⁻¹ := hN3_le.trans hx_inv10
  have hDY_E : l.D * l.Y ≤ E := hDY_le.trans (Real.exp_le_exp.mpr (by nlinarith only [hβγ_sub, h100k, hsub1, hk_nn]))
  have hY_E : l.Y ≤ E := (by nlinarith only [hD1, hY1] : l.Y ≤ l.D * l.Y).trans hDY_E
  have hWbd_E : (GoldbachMod8bComp.q1c l : ℝ) ≤ E := hq1c_le.trans (Real.exp_le_exp.mpr (by nlinarith only [hβγ_sub, h100k, hsub1, hk_nn]))
  have hR_E : (l.R : ℝ) ≤ E := hR_le.trans (hρ_sub.trans (by linarith only [Real.add_one_le_exp (l.L ^ (1 - ε / 8)), hsub_env_le]))
  have hE200 : (200 : ℝ) ≤ E := by
    have h1 : (1 : ℝ) ≤ (1 + C_rem + C_br) * (1 + l.L ^ A_pos) := by nlinarith only [hCrem, hCbr, Real.rpow_nonneg hLpos.le A_pos]
    have h2 : (200 : ℝ) ≤ ((10 : ℝ) ^ (13 : ℕ)) := by norm_num
    exact (by nlinarith only [h1, h2, hL2] : (200 : ℝ) ≤ _).trans hconst_env
  have h10DY_N3 : 10 * l.D * l.Y / (G.N3 : ℝ) ≤ 1 / 16 := by
    rw [div_eq_mul_inv, ← one_div]
    have hE19 : (160 : ℝ) ≤ E ^ 19 := (by linarith only [hE200] : (160 : ℝ) ≤ E).trans (le_self_pow₀ hE1 (by norm_num))
    calc 10 * l.D * l.Y * (1 / (G.N3 : ℝ)) ≤ 10 * E * (E ^ 20)⁻¹ := mul_le_mul (by linarith only [hDY_E]) h1_N3_le (by positivity) (by positivity)
      _ = 10 / E ^ 19 := by field_simp [hEpos.ne']
      _ ≤ 10 / 160 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hE19
      _ = 1 / 16 := by norm_num
  have hWbd_N3 : (GoldbachMod8bComp.q1c l : ℝ) / (G.N3 : ℝ) ≤ 1 / 64 := by
    rw [div_eq_mul_inv, ← one_div]
    have hE19 : (64 : ℝ) ≤ E ^ 19 := (by linarith only [hE200] : (64 : ℝ) ≤ E).trans (le_self_pow₀ hE1 (by norm_num))
    calc (GoldbachMod8bComp.q1c l : ℝ) * (1 / (G.N3 : ℝ)) ≤ E * (E ^ 20)⁻¹ := mul_le_mul hWbd_E h1_N3_le (by positivity) hEpos.le
      _ = 1 / E ^ 19 := by field_simp [hEpos.ne']
      _ ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) hE19
  have hVinv8 : 1 / l.V_tot ≤ (8 : ℝ) ^ l.k := by
    rw [div_le_iff₀ l.V_tot_pos]
    unfold GoldbachMod8bComp.Mod8bDynCfg.V_tot
    have hprod : (1 / 8 : ℝ) ^ l.k ≤ ∏ i : Fin l.k, l.P.V i := by
      calc (1 / 8 : ℝ) ^ l.k = ∏ _i : Fin l.k, (1 / 8 : ℝ) := by simp
        _ ≤ ∏ i : Fin l.k, l.P.V i := by gcongr with i _; exact hVlo i
    calc (1 : ℝ) = (8 : ℝ) ^ l.k * (1 / 8 : ℝ) ^ l.k := by rw [← mul_pow]; norm_num
      _ ≤ (8 : ℝ) ^ l.k * ∏ i : Fin l.k, l.P.V i := mul_le_mul_of_nonneg_left hprod (by positivity)
  have hVinv_E : 1 / l.V_tot ≤ E := by
    have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith only [Real.add_one_le_exp (8 : ℝ)]
    calc 1 / l.V_tot ≤ (8 : ℝ) ^ l.k := hVinv8
      _ ≤ (Real.exp 8) ^ l.k := pow_le_pow_left₀ (by norm_num) h8 _
      _ = Real.exp ((l.k : ℝ) * 8) := (Real.exp_nat_mul 8 l.k).symm
      _ ≤ E := Real.exp_le_exp.mpr (by nlinarith only [h100k, hsub1, hk_nn])
  have hκ_E : l.κ_J ≤ E := by
    unfold GoldbachMod8bComp.Mod8bDynCfg.κ_J
    have hfac : ((l.J_aux + 1).factorial : ℝ) ≤ (l.J_aux + 1 : ℝ) ^ (l.J_aux + 1) := by exact_mod_cast Nat.factorial_le_pow (l.J_aux + 1)
    have hVp : l.V_tot ^ (-((l.J_aux + 1 : ℕ) : ℝ)) ≤ ((8 : ℝ) ^ l.k) ^ (l.J_aux + 1) := by
      rw [Real.rpow_neg l.V_tot_pos.le, Real.rpow_natCast, ← inv_pow, ← one_div]
      exact pow_le_pow_left₀ (by have := l.V_tot_pos; positivity) hVinv8 _
    have hu2 : (l.J_aux + 1 : ℝ) * 8 ≤ Real.exp (16 * l.L ^ (ε / 32)) := by
      linarith only [hJ1, Real.add_one_le_exp (16 * l.L ^ (ε / 32))]
    calc (((l.J_aux + 1).factorial : ℝ) ^ l.k) * l.V_tot ^ (-((l.J_aux + 1 : ℕ) : ℝ))
        ≤ (((l.J_aux + 1 : ℝ) ^ (l.J_aux + 1)) ^ l.k) * ((8 : ℝ) ^ l.k) ^ (l.J_aux + 1) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hfac l.k) hVp (by have := l.V_tot_pos; positivity) (by positivity)
      _ = ((l.J_aux + 1 : ℝ) * 8) ^ (l.k * (l.J_aux + 1)) := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm l.k (l.J_aux + 1)]
      _ ≤ (Real.exp (16 * l.L ^ (ε / 32))) ^ (l.k * (l.J_aux + 1)) := pow_le_pow_left₀ (by positivity) hu2 _
      _ = Real.exp (((l.k * (l.J_aux + 1) : ℕ) : ℝ) * (16 * l.L ^ (ε / 32))) := (Real.exp_nat_mul _ _).symm
      _ ≤ E := by
          apply Real.exp_le_exp.mpr; push_cast
          have h1 : ((l.J_aux : ℝ) + 1) * l.L ^ (ε / 32) ≤ 2 * l.L ^ (ε / 16) :=
            calc _ ≤ (2 * l.L ^ (ε / 32)) * l.L ^ (ε / 32) := mul_le_mul_of_nonneg_right hJ1 (by positivity)
              _ = 2 * l.L ^ (ε / 16) := by rw [mul_assoc, ← Real.rpow_add hLpos]; congr 2; ring
          have hm := mul_le_mul_of_nonneg_left (h1.trans (by linarith only [h2γ_sub] : _ ≤ 2 * l.L ^ (1 - 5 * ε / 32))) hk_nn
          nlinarith only [hm, h100k, hsub1, hk_nn]
  have hSmax_br_E : (pMax : ℝ) ^ ((2 * l.R + 1) * l.k * (l.J_aux + 1)) ≤ E := by
    calc (pMax : ℝ) ^ ((2 * l.R + 1) * l.k * (l.J_aux + 1))
        ≤ (Real.exp (2 * l.L ^ (1 / 2 - ε / 8))) ^ ((2 * l.R + 1) * l.k * (l.J_aux + 1)) := pow_le_pow_left₀ (Nat.cast_nonneg _) hpMax_le _
      _ = Real.exp ((((2 * l.R + 1) * l.k * (l.J_aux + 1) : ℕ) : ℝ) * (2 * l.L ^ (1 / 2 - ε / 8))) := (Real.exp_nat_mul _ _).symm
      _ ≤ E := by
          apply Real.exp_le_exp.mpr; push_cast
          have h2R1 : (2 * (l.R : ℝ) + 1) ≤ 3 * l.L ^ (1 / 2 - ε / 16) := by
            have h1 : (1 : ℝ) ≤ l.L ^ (1 / 2 - ε / 16) := Real.one_le_rpow hL1 (by linarith); linarith only [hR_le, h1]
          have hadd : l.L ^ (1 / 2 - ε / 16) * l.L ^ (ε / 32) * l.L ^ (1 / 2 - ε / 8) = l.L ^ (1 - 5 * ε / 32) := by
            rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
          have hf : (2 * (l.R : ℝ) + 1) * ((l.J_aux : ℝ) + 1) * (2 * l.L ^ (1 / 2 - ε / 8)) ≤ 12 * l.L ^ (1 - 5 * ε / 32) :=
            calc _ ≤ (3 * l.L ^ (1 / 2 - ε / 16)) * (2 * l.L ^ (ε / 32)) * (2 * l.L ^ (1 / 2 - ε / 8)) :=
                  mul_le_mul (mul_le_mul h2R1 hJ1 (by positivity) (by positivity)) le_rfl (by positivity) (by positivity)
              _ = 12 * l.L ^ (1 - 5 * ε / 32) := by rw [← hadd]; ring
          have hm := mul_le_mul_of_nonneg_left hf hk_nn
          have hrew : (2 * (l.R : ℝ) + 1) * (l.k : ℝ) * ((l.J_aux : ℝ) + 1) * (2 * l.L ^ (1 / 2 - ε / 8)) =
              (l.k : ℝ) * ((2 * (l.R : ℝ) + 1) * ((l.J_aux : ℝ) + 1) * (2 * l.L ^ (1 / 2 - ε / 8))) := by ring
          rw [hrew]; nlinarith only [hm, h100k, hsub1, hk_nn]
  set Pcard : ℕ := ∏ i : Fin l.k, (l.P.pool i).card
  have hPcard_J2 : (Pcard : ℝ) ^ (l.J_aux + 2) ≤ E := by
    calc (Pcard : ℝ) ^ (l.J_aux + 2) ≤ (Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8))) ^ (l.J_aux + 2) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hPcard_le _
      _ = Real.exp (((l.J_aux + 2 : ℕ) : ℝ) * (2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8))) := (Real.exp_nat_mul _ _).symm
      _ ≤ E := by
          apply Real.exp_le_exp.mpr; push_cast
          have hJ2 : (l.J_aux : ℝ) + 2 ≤ 3 * l.L ^ (ε / 32) := by
            have : (1 : ℝ) ≤ l.L ^ (ε / 32) := Real.one_le_rpow hL1 (by linarith); linarith only [hJ1, this]
          have hadd : l.L ^ (ε / 32) * l.L ^ (1 / 2 - ε / 8) = l.L ^ (1 / 2 - 3 * ε / 32) := by rw [← Real.rpow_add hLpos]; congr 1; ring
          have hf : ((l.J_aux : ℝ) + 2) * l.L ^ (1 / 2 - ε / 8) ≤ 3 * l.L ^ (1 / 2 - 3 * ε / 32) :=
            calc _ ≤ (3 * l.L ^ (ε / 32)) * l.L ^ (1 / 2 - ε / 8) := mul_le_mul_of_nonneg_right hJ2 (by positivity)
              _ = 3 * l.L ^ (1 / 2 - 3 * ε / 32) := by rw [mul_assoc, hadd]
          have hm := mul_le_mul_of_nonneg_left (hf.trans (by linarith only [hβγ_sub] : _ ≤ 3 * l.L ^ (1 - 5 * ε / 32))) hk_nn
          have hrew : ((l.J_aux : ℝ) + 2) * (2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8)) =
              2 * ((l.k : ℝ) * (((l.J_aux : ℝ) + 2) * l.L ^ (1 / 2 - ε / 8))) := by ring
          rw [hrew]; nlinarith only [hm, h100k, hsub1, hk_nn]
  have hPcard_E : (Pcard : ℝ) ≤ E := hPcard_le.trans (Real.exp_le_exp.mpr (by nlinarith only [hβ_sub, h100k, hsub1, hk_nn]))
  have hpMaxk_E : (pMax : ℝ) ^ l.k ≤ E := by
    calc (pMax : ℝ) ^ l.k ≤ (Real.exp (2 * l.L ^ (1 / 2 - ε / 8))) ^ l.k := pow_le_pow_left₀ (Nat.cast_nonneg _) hpMax_le _
      _ = Real.exp ((l.k : ℝ) * (2 * l.L ^ (1 / 2 - ε / 8))) := (Real.exp_nat_mul _ _).symm
      _ ≤ E := Real.exp_le_exp.mpr (by nlinarith only [hβ_sub, h100k, hsub1, hk_nn])
  set dMax : ℕ := pMax ^ (l.k * l.J_aux)
  have hdMax_E : (dMax : ℝ) ≤ E := by
    dsimp [dMax]; push_cast
    calc (pMax : ℝ) ^ (l.k * l.J_aux) ≤ (Real.exp (2 * l.L ^ (1 / 2 - ε / 8))) ^ (l.k * l.J_aux) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hpMax_le _
      _ = Real.exp (((l.k * l.J_aux : ℕ) : ℝ) * (2 * l.L ^ (1 / 2 - ε / 8))) := (Real.exp_nat_mul _ _).symm
      _ ≤ E := by
          apply Real.exp_le_exp.mpr; push_cast
          have hadd : l.L ^ (ε / 32) * l.L ^ (1 / 2 - ε / 8) = l.L ^ (1 / 2 - 3 * ε / 32) := by rw [← Real.rpow_add hLpos]; congr 1; ring
          have hf : (l.J_aux : ℝ) * l.L ^ (1 / 2 - ε / 8) ≤ 2 * l.L ^ (1 / 2 - 3 * ε / 32) :=
            calc _ ≤ (2 * l.L ^ (ε / 32)) * l.L ^ (1 / 2 - ε / 8) := mul_le_mul_of_nonneg_right (by linarith only [hJ1]) (by positivity)
              _ = 2 * l.L ^ (1 / 2 - 3 * ε / 32) := by rw [mul_assoc, hadd]
          have hm := mul_le_mul_of_nonneg_left (hf.trans (by linarith only [hβγ_sub] : _ ≤ 2 * l.L ^ (1 - 5 * ε / 32))) hk_nn
          have hrew : (l.k : ℝ) * (l.J_aux : ℝ) * (2 * l.L ^ (1 / 2 - ε / 8)) =
              2 * ((l.k : ℝ) * ((l.J_aux : ℝ) * l.L ^ (1 / 2 - ε / 8))) := by ring
          rw [hrew]; nlinarith only [hm, h100k, hsub1, hk_nn]
  have h2J_E : ((2 * (l.J_aux + 1) : ℝ) ^ l.k) ≤ E := by
    have h1 : 2 * (l.J_aux + 1 : ℝ) ≤ Real.exp (4 * l.L ^ (ε / 32)) := by
      linarith only [hJ1, Real.add_one_le_exp (4 * l.L ^ (ε / 32))]
    calc (2 * (l.J_aux + 1 : ℝ)) ^ l.k ≤ (Real.exp (4 * l.L ^ (ε / 32))) ^ l.k := pow_le_pow_left₀ (by positivity) h1 _
      _ = Real.exp ((l.k : ℝ) * (4 * l.L ^ (ε / 32))) := (Real.exp_nat_mul _ _).symm
      _ ≤ E := Real.exp_le_exp.mpr (by nlinarith only [hγ_sub, h100k, hsub1, hk_nn])
  have hJ1k_E : (((l.J_aux + 1 : ℝ)) ^ l.k) ≤ E :=
    (pow_le_pow_left₀ (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) l.J_aux] : (l.J_aux + 1 : ℝ) ≤ 2 * (l.J_aux + 1 : ℝ)) l.k).trans h2J_E
  have h2k_E : ((2 : ℝ) ^ l.k) ≤ E :=
    (pow_le_pow_left₀ (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) l.J_aux] : (2 : ℝ) ≤ 2 * (l.J_aux + 1 : ℝ)) l.k).trans h2J_E
  set Lmax : ℕ := ⌊l.Y ^ (1 / 5 : ℝ)⌋₊
  set Dmax : ℕ := ⌊8 * l.D * l.Y⌋₊ + 1
  have hLmax_E : (Lmax : ℝ) ≤ E :=
    (Nat.floor_le (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 5 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one]; exact hY_E))
  have hDmax_E : (Dmax : ℝ) ≤ 9 * E := by
    dsimp [Dmax]; push_cast; linarith only [Nat.floor_le (by positivity : (0 : ℝ) ≤ 8 * l.D * l.Y), hDY_E, hE1]
  have hW1_E : ((2 * (16 + ⌊10 * l.D * l.Y⌋₊ + 1) + 1 : ℕ) : ℝ) ≤ 55 * E := by
    push_cast; linarith only [Nat.floor_le (by positivity : (0 : ℝ) ≤ 10 * l.D * l.Y), hDY_E, hE1]
  have hSrem_E : 2 * l.D * (4 * l.Y) ^ 2 ≤ 32 * E ^ 2 :=
    calc 2 * l.D * (4 * l.Y) ^ 2 = 32 * (l.D * l.Y) * l.Y := by ring
      _ ≤ 32 * E * E := mul_le_mul (by linarith only [hDY_E]) hY_E (by positivity) (by positivity)
      _ = 32 * E ^ 2 := by ring
  have hE2 : 1 ≤ E ^ 2 := one_le_pow₀ hE1
  have hE48 : E ^ 4 ≤ E ^ 8 := pow_le_pow_right₀ hE1 (by norm_num)
  have hBndMax_E : ((4 * ((l.J_aux + 1) ^ l.k * Lmax * (⌈((Lmax * Dmax : ℕ) : ℝ)⌉₊ + 2) +
      2 ^ l.k * ((l.J_aux + 1) ^ l.k * Pcard) ^ 2 * Pcard * (⌈((Dmax * pMax ^ l.k : ℕ) : ℝ)⌉₊ + 2)) : ℕ) : ℝ) ≤ 100 * E ^ 8 := by
    push_cast
    have ha : (⌈((Lmax : ℝ) * (Dmax : ℝ))⌉₊ : ℝ) + 2 ≤ 12 * E ^ 2 := by
      have hu := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (Lmax : ℝ) * (Dmax : ℝ))
      have hv : (Lmax : ℝ) * (Dmax : ℝ) ≤ E * (9 * E) := mul_le_mul hLmax_E hDmax_E (Nat.cast_nonneg _) hEpos.le
      nlinarith only [hu, hv, hE2]
    have hb : (⌈((Dmax : ℝ) * (pMax : ℝ) ^ l.k)⌉₊ : ℝ) + 2 ≤ 12 * E ^ 2 := by
      have hu := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (Dmax : ℝ) * (pMax : ℝ) ^ l.k)
      have hv : (Dmax : ℝ) * (pMax : ℝ) ^ l.k ≤ (9 * E) * E := mul_le_mul hDmax_E hpMaxk_E (by positivity) (by positivity)
      nlinarith only [hu, hv, hE2]
    have ht1 : ((l.J_aux : ℝ) + 1) ^ l.k * (Lmax : ℝ) * ((⌈((Lmax : ℝ) * (Dmax : ℝ))⌉₊ : ℝ) + 2) ≤ 12 * E ^ 4 :=
      calc _ ≤ (E * E) * (12 * E ^ 2) := mul_le_mul (mul_le_mul hJ1k_E hLmax_E (Nat.cast_nonneg _) hEpos.le) ha (by positivity) (by positivity)
        _ = 12 * E ^ 4 := by ring
    have ht2 : (2 : ℝ) ^ l.k * (((l.J_aux : ℝ) + 1) ^ l.k * (Pcard : ℝ)) ^ 2 * (Pcard : ℝ) * ((⌈((Dmax : ℝ) * (pMax : ℝ) ^ l.k)⌉₊ : ℝ) + 2) ≤ 12 * E ^ 8 := by
      have hsq : (((l.J_aux : ℝ) + 1) ^ l.k * (Pcard : ℝ)) ^ 2 ≤ E ^ 4 :=
        (pow_le_pow_left₀ (by positivity) (mul_le_mul hJ1k_E hPcard_E (Nat.cast_nonneg _) hEpos.le) 2).trans_eq (by ring)
      calc _ ≤ E * E ^ 4 * E * (12 * E ^ 2) :=
            mul_le_mul (mul_le_mul (mul_le_mul h2k_E hsq (by positivity) hEpos.le) hPcard_E (Nat.cast_nonneg _) (by positivity)) hb (by positivity) (by positivity)
        _ = 12 * E ^ 8 := by ring
    have hnn8 : 0 ≤ E ^ 8 := by positivity
    linarith only [ht1, ht2, hE48, hnn8]
  have hBndG_E : ((4 * ((l.J_aux + 1) ^ l.k * Lmax * (⌈((Lmax * dMax : ℕ) : ℝ) * 4096⌉₊ + 2) +
      2 ^ l.k * ((l.J_aux + 1) ^ l.k * Pcard) ^ 2 * Pcard * (⌈((dMax * pMax ^ l.k : ℕ) : ℝ) * 4096⌉₊ + 2)) : ℕ) : ℝ) ≤ 400000 * E ^ 8 := by
    push_cast
    have ha : (⌈((Lmax : ℝ) * (dMax : ℝ)) * 4096⌉₊ : ℝ) + 2 ≤ 4100 * E ^ 2 := by
      have hu := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (Lmax : ℝ) * (dMax : ℝ) * 4096)
      have hv : (Lmax : ℝ) * (dMax : ℝ) ≤ E * E := mul_le_mul hLmax_E hdMax_E (Nat.cast_nonneg _) hEpos.le
      nlinarith only [hu, hv, hE2]
    have hb : (⌈((dMax : ℝ) * (pMax : ℝ) ^ l.k) * 4096⌉₊ : ℝ) + 2 ≤ 4100 * E ^ 2 := by
      have hu := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (dMax : ℝ) * (pMax : ℝ) ^ l.k * 4096)
      have hv : (dMax : ℝ) * (pMax : ℝ) ^ l.k ≤ E * E := mul_le_mul hdMax_E hpMaxk_E (by positivity) (by positivity)
      nlinarith only [hu, hv, hE2]
    have ht1 : ((l.J_aux : ℝ) + 1) ^ l.k * (Lmax : ℝ) * ((⌈((Lmax : ℝ) * (dMax : ℝ)) * 4096⌉₊ : ℝ) + 2) ≤ 4100 * E ^ 4 :=
      calc _ ≤ (E * E) * (4100 * E ^ 2) := mul_le_mul (mul_le_mul hJ1k_E hLmax_E (Nat.cast_nonneg _) hEpos.le) ha (by positivity) (by positivity)
        _ = 4100 * E ^ 4 := by ring
    have ht2 : (2 : ℝ) ^ l.k * (((l.J_aux : ℝ) + 1) ^ l.k * (Pcard : ℝ)) ^ 2 * (Pcard : ℝ) * ((⌈((dMax : ℝ) * (pMax : ℝ) ^ l.k) * 4096⌉₊ : ℝ) + 2) ≤ 4100 * E ^ 8 := by
      have hsq : (((l.J_aux : ℝ) + 1) ^ l.k * (Pcard : ℝ)) ^ 2 ≤ E ^ 4 :=
        (pow_le_pow_left₀ (by positivity) (mul_le_mul hJ1k_E hPcard_E (Nat.cast_nonneg _) hEpos.le) 2).trans_eq (by ring)
      calc _ ≤ E * E ^ 4 * E * (4100 * E ^ 2) :=
            mul_le_mul (mul_le_mul (mul_le_mul h2k_E hsq (sq_nonneg _) hEpos.le) hPcard_E (Nat.cast_nonneg _)
              (mul_nonneg hEpos.le (pow_nonneg hEpos.le 4))) hb (by linarith only [Nat.cast_nonneg (α := ℝ) ⌈((dMax : ℝ) * (pMax : ℝ) ^ l.k) * 4096⌉₊])
              (mul_nonneg (mul_nonneg hEpos.le (pow_nonneg hEpos.le 4)) hEpos.le)
        _ = 4100 * E ^ 8 := by ring
    have hnn8 : 0 ≤ E ^ 8 := pow_nonneg hEpos.le 8
    linarith only [ht1, ht2, hE48, hnn8]
  have hab := qm0_eps l hε0 hε1 hL2 hE0 hLA1 hVinv8 hκ_E hL_exp hJ1 hR_le hq1c_le hPcard_le hsub_env
  exact ⟨h10DY_N3, hWbd_N3, hx_inv10, hx_inv_half, h1_N3_le, hWbd_E, hR_E, hVinv_E, hκ_E,
    hSmax_br_E, hPcard_J2, hW1_E, hSrem_E, hBndMax_E, hBndG_E, hab.1, hab.2⟩

end
end CU.MinorGrid
