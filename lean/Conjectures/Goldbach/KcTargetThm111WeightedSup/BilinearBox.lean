import Mathlib
import Conjectures.Goldbach.KcTargetThm18ExceptionalSet.BilinearWeighted

/-!
# Box-Sharpened Weighted Bilinear Estimates (`BilinearBox`)

Refines `KcThm18.prop103_i_real_weighted`, `KcThm18.prop103_i_complex`, and
`KcThm18.prop103_ii_per_a_interval` to preserve the sharp geometric factor
`√(M₁ * M₂ * M_R)` whenever `M_R ≤ N`, `L^(-γ₀) * N ≤ M_R`, and `N - M_R ≤ u₁ a` for all `a ∈ Fam`.
This handles both endpoint regimes of Karalis-Cleveland Theorem 1.11 (`y_a ≤ M` via `M₁ * M₂ ≤ M`,
`M_R = N`, and `N - x_a ≤ M` via `M₁ * M₂ ≤ N`, `M_R = M`) uniformly from the already-verified
`KcThm18.prop33_sharp_unif` and `KcThm18.prop34_sharp_unif`.
-/

noncomputable section

namespace KcThm111

open Finset Complex MeasureTheory Filter KcThm16 KcThm16.BilinearSharpAux KcThm18
open scoped BigOperators Classical

/-! ### Section 1: Cut Cauchy-Schwarz and `div_MR_Y_ge_sqrt_N` -/

/-- Cauchy-Schwarz over `q ∈ [1, M_R / Y]` using `KcThm16.varsigma N c`, yielding `M_R / Y` in
place of `N / Y` whenever `√N ≤ M_R / Y`. -/
lemma cauchy_scale_varsigma_cut (N k M_R : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ)
    (I₁ I₂ : Finset ℕ) (α β c : ℕ → ℂ)
    (hc : ∀ q, ‖c q‖ ≤ 1) (hMR : M_R ≤ N) (Y : ℕ) (hY : 1 ≤ Y)
    (hQlb : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((M_R / Y : ℕ) : ℝ)) :
    ‖∑ q ∈ Finset.Icc 1 (M_R / Y), c q * KcThm16.SYZ N k lam η I₁ I₂ α β Y (q : ℤ)‖ ^ 2 ≤
      ((M_R : ℝ) / (Y : ℝ)) * (KcThm16.varsigma N c) ^ 2 *
        KcThm16.QpmY N k lam η I₁ I₂ α β Y := by
  set Q : ℕ := M_R / Y with hQdef
  set S := fun q : ℤ => KcThm16.SYZ N k lam η I₁ I₂ α β Y q with hSdef
  have hQN : Q ≤ N := (Nat.div_le_self M_R Y).trans hMR
  have hQNY : Q ≤ N / Y := Nat.div_le_div_right hMR
  have hnorm : ‖∑ q ∈ Finset.Icc 1 Q, c q * S (q : ℤ)‖ ≤
      ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ * ‖S (q : ℤ)‖ :=
    le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun q _ => (norm_mul _ _).le)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 Q)
    (fun q => ‖c q‖) (fun q => ‖S (q : ℤ)‖)
  have hmem : Real.sqrt ((1 / (Q : ℝ)) * ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2) ∈
      {x : ℝ | ∃ Q' : ℕ, (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (Q' : ℝ) ∧ Q' ≤ N ∧
        x = Real.sqrt ((1 / (Q' : ℝ)) * ∑ q ∈ Finset.Icc 1 Q', ‖c q‖ ^ 2)} :=
    ⟨Q, hQlb, hQN, rfl⟩
  have hvs_ge : Real.sqrt ((1 / (Q : ℝ)) * ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2) ≤
      KcThm16.varsigma N c :=
    le_csSup (varsigma_bddAbove N c hc) hmem
  have hcsum_le : ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2 ≤
      ((M_R : ℝ) / (Y : ℝ)) * (KcThm16.varsigma N c) ^ 2 := by
    have hnn : 0 ≤ (1 / (Q : ℝ)) * ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2 := by positivity
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hvs_ge 2
    rw [Real.sq_sqrt hnn] at hsq
    rcases Nat.eq_zero_or_pos Q with hQ0 | hQpos
    · rw [hQ0, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      positivity
    · have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
      have h1 : ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2 ≤ (Q : ℝ) * (KcThm16.varsigma N c) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq hQr.le
        rwa [← mul_assoc, mul_one_div_cancel hQr.ne', one_mul] at this
      have hQdiv : (Q : ℝ) ≤ (M_R : ℝ) / (Y : ℝ) := Nat.cast_div_le
      exact h1.trans (mul_le_mul_of_nonneg_right hQdiv (sq_nonneg _))
  have hSsum_le : ∑ q ∈ Finset.Icc 1 Q, ‖S (q : ℤ)‖ ^ 2 ≤
      KcThm16.QpmY N k lam η I₁ I₂ α β Y := by
    unfold KcThm16.QpmY
    have hinj : Set.InjOn (fun q : ℕ => (q : ℤ)) ((Finset.Icc 1 Q : Finset ℕ) : Set ℕ) :=
      fun _ _ _ _ h => Int.ofNat.inj h
    have heq : ∑ q ∈ Finset.Icc 1 Q, ‖S (q : ℤ)‖ ^ 2 =
        ∑ q ∈ (Finset.Icc 1 Q).image (fun q : ℕ => (q : ℤ)), ‖S q‖ ^ 2 :=
      (Finset.sum_image (f := fun q : ℤ => ‖S q‖ ^ 2) hinj).symm
    rw [heq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    have hqI := Finset.mem_Icc.mp hq
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSnn : 0 ≤ ∑ q ∈ Finset.Icc 1 Q, ‖S (q : ℤ)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ‖∑ q ∈ Finset.Icc 1 Q, c q * S (q : ℤ)‖ ^ 2
      ≤ (∑ q ∈ Finset.Icc 1 Q, ‖c q‖ * ‖S (q : ℤ)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2) * ∑ q ∈ Finset.Icc 1 Q, ‖S (q : ℤ)‖ ^ 2 := hcs
    _ ≤ (((M_R : ℝ) / (Y : ℝ)) * (KcThm16.varsigma N c) ^ 2) *
          KcThm16.QpmY N k lam η I₁ I₂ α β Y :=
        mul_le_mul hcsum_le hSsum_le hSnn (by positivity)

/-- Whenever `AY N k lam Y` is nonempty and `M_R ≥ N * L^(-γ₀)`, `M_R / Y ≥ N^(1/2)` for `N`
large enough that `2 * L^γ₀ ≤ N^(1/4)`. -/
lemma div_MR_Y_ge_sqrt_N {N k M_R Y : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ γ₀ : ℝ}
    (hF : KcThm16.Family N k lam B₀ θ₂) (hB : 0 < B₀) (hθ₂ : θ₂ < 1 / 2)
    (hN : 16 ≤ N) (hL : (8 * (k : ℝ)) ^ 2 + 4 ≤ Real.log (N : ℝ))
    (hLγ : 2 * (Real.log (N : ℝ)) ^ γ₀ ≤ (N : ℝ) ^ ((1 : ℝ) / 4))
    (hMR_lo : (Real.log (N : ℝ)) ^ (-γ₀) * (N : ℝ) ≤ (M_R : ℝ))
    (hY : 1 ≤ Y) (hne : (KcThm16.AY N k lam Y).Nonempty) :
    (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((M_R / Y : ℕ) : ℝ) := by
  set L := Real.log (N : ℝ) with hLdef
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL4 : 4 ≤ L := by linarith [sq_nonneg (8 * (k : ℝ))]
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨a, ha⟩ := hne
  have haY : Y ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  have ha_hi := (inA_bounds hF hB (by omega) (Finset.mem_filter.mp ha).2).2
  have hΛ_le : ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ (k : ℝ) * L ^ θ₂ := by
    calc ∑ i : Fin k, lam ((i : ℕ) + 1)
        ≤ ∑ _i : Fin k, lam k := Finset.sum_le_sum fun i _ =>
          MinRed.lam_mono hF hB (by omega) ((i : ℕ) + 1) k (by omega) i.isLt le_rfl
      _ = (k : ℝ) * lam k := by simp
      _ ≤ (k : ℝ) * L ^ θ₂ := mul_le_mul_of_nonneg_left hF.2.1 (Nat.cast_nonneg k)
  have h2Λ : 2 * ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ L / 4 := by
    have hrp : L ^ θ₂ ≤ Real.sqrt L := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hL1 hθ₂.le
    have h8k : 8 * (k : ℝ) ≤ Real.sqrt L := by
      rw [Real.le_sqrt (by positivity) hL0.le]; linarith
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
    have h1 : 2 * ((k : ℝ) * L ^ θ₂) ≤ 2 * ((k : ℝ) * Real.sqrt L) := by gcongr
    have h2 : 8 * (k : ℝ) * Real.sqrt L ≤ Real.sqrt L * Real.sqrt L :=
      mul_le_mul_of_nonneg_right h8k (Real.sqrt_nonneg _)
    linarith
  have hY_le : (Y : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    calc (Y : ℝ) ≤ (a : ℝ) := by exact_mod_cast haY
      _ ≤ Real.exp (2 * ∑ i : Fin k, lam ((i : ℕ) + 1)) := ha_hi
      _ ≤ Real.exp (L / 4) := Real.exp_le_exp.mpr h2Λ
      _ = (N : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [Real.rpow_def_of_pos hNpos, ← hLdef]; ring_nf
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hLγ_pos : 0 < L ^ γ₀ := Real.rpow_pos_of_pos hL0 γ₀
  have hN12_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  have hdiv_ge : (N : ℝ) ^ ((1 : ℝ) / 2) + 1 ≤ (M_R : ℝ) / (Y : ℝ) := by
    rw [le_div_iff₀ hYpos]
    have h1 : ((N : ℝ) ^ ((1 : ℝ) / 2) + 1) * (Y : ℝ) ≤
        2 * (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      calc _ ≤ (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul (by linarith) hY_le hYpos.le (by positivity)
        _ = _ := by ring
    have h2 : 2 * (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ L ^ (-γ₀) * (N : ℝ) := by
      rw [Real.rpow_neg hL0.le, inv_mul_eq_div, le_div_iff₀ hLγ_pos]
      have hNpow : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) =
          (N : ℝ) := by
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
      calc 2 * (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) * L ^ γ₀
          = (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) * (2 * L ^ γ₀) := by ring
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
            gcongr
        _ = (N : ℝ) := hNpow
    linarith
  have hdiv_lt : (M_R : ℝ) / (Y : ℝ) < ((M_R / Y : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hYpos]
    have h1 : M_R < (M_R / Y + 1) * Y := by
      have hdm := Nat.div_add_mod M_R Y
      have hmod := Nat.mod_lt M_R (show 0 < Y by omega)
      nlinarith
    have h2 : (M_R : ℝ) < (((M_R / Y + 1) * Y : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2; linarith
  linarith

/-! ### Section 2: `cutWeight`, `GextHCut`, and sharp `√(M₁ M₂ M_R)` Proposition 10.3(i) -/

/-- Dyadic partition-of-unity weight truncated at `2^j * q ≤ M_R`. -/
def cutWeight (M_R J a q : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J,
    if 2 ^ j * q ≤ M_R ∧ 2 ^ j ≤ a ∧ a ≤ 4 * 2 ^ j then
      KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ))
    else 0

lemma cutWeight_bounds {M_R J a q : ℕ} (ha2 : 2 ≤ a) (haJ : a ≤ 2 ^ J) :
    0 ≤ cutWeight M_R J a q ∧ cutWeight M_R J a q ≤ 1 := by
  unfold cutWeight
  refine ⟨Finset.sum_nonneg fun j _ => ?_, ?_⟩
  · split_ifs
    · exact (isBump_bump0.2.2 _).1
    · exact le_rfl
  · calc ∑ j ∈ Finset.range J, _
        ≤ ∑ j ∈ Finset.range J, KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · exact le_rfl
          · exact (isBump_bump0.2.2 _).1
      _ = 1 := sum_bump0_eq_one (J := J) ha2 haJ

lemma cutWeight_eq_one_of_mul_le {M_R J a q : ℕ} (ha2 : 2 ≤ a) (haJ : a ≤ 2 ^ J)
    (haq : a * q ≤ M_R) :
    cutWeight M_R J a q = 1 := by
  unfold cutWeight
  have hpt : ∀ j ∈ Finset.range J,
      (if 2 ^ j * q ≤ M_R ∧ 2 ^ j ≤ a ∧ a ≤ 4 * 2 ^ j then
        KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ))
      else 0) = KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) := by
    intro j _
    by_cases hr : 2 ^ j ≤ a ∧ a ≤ 4 * 2 ^ j
    · have hle : 2 ^ j * q ≤ M_R := (Nat.mul_le_mul_right q hr.1).trans haq
      rw [ite_eq_left ⟨hle, hr.1, hr.2⟩]
    · rw [ite_eq_right (fun h => hr h.2)]
      symm
      apply isBump_bump0.2.1
      have hY : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      rcases not_and_or.mp hr with h | h
      · left; rw [div_le_one hY]; exact_mod_cast (Nat.lt_of_not_le h).le
      · right; rw [le_div_iff₀ hY]; exact_mod_cast (Nat.lt_of_not_le h).le
  rw [Finset.sum_congr rfl hpt]
  exact sum_bump0_eq_one (J := J) ha2 haJ

/-- Dyadic-truncated weighted cofactor sum restricting `q ≤ M_R / 2^j` at each scale `j`. -/
def GextHCut (N k M_R : ℕ) (lam : ℕ → ℝ) (h c : ℕ → ℂ) (J : ℕ) (u : ℤ) : ℂ :=
  (1 / (KcThm16.Vmass N k lam : ℂ)) *
    ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
      ∑ a ∈ KcThm16.AY N k lam (2 ^ j),
        if u = (a : ℤ) * (q : ℤ) then
          c q * h a * ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)
        else 0

private lemma gextHCut_eq_cutWeight (N k M_R : ℕ) (lam : ℕ → ℝ) (h c : ℕ → ℂ) (J : ℕ)
    (_hMR : M_R ≤ N) (m n : ℕ) :
    GextHCut N k M_R lam h c J ((N : ℤ) - (m : ℤ) * (n : ℤ)) =
      if m * n < N then
        (1 / (KcThm16.Vmass N k lam : ℂ)) *
          ∑ a ∈ ((Finset.Icc 1 N).filter (KcThm16.InA N k lam)).filter (fun a => a ∣ (N - m * n)),
            h a * c ((N - m * n) / a) *
              ((cutWeight M_R J a ((N - m * n) / a) : ℝ) : ℂ)
      else 0 := by
  unfold GextHCut
  set AN := (Finset.Icc 1 N).filter (KcThm16.InA N k lam) with hAN
  set u : ℤ := (N : ℤ) - (m : ℤ) * (n : ℤ) with hu_def
  by_cases hlt : m * n < N
  · rw [ite_eq_left hlt]
    congr 1
    have hu_pos : (0 : ℤ) < u := by omega
    have hu_toNat : u.toNat = N - m * n := by omega
    have huN : u ≤ (N : ℤ) := by
      have : (0 : ℤ) ≤ (m : ℤ) * (n : ℤ) := by positivity
      linarith
    have h1 : ∀ j ∈ Finset.range J,
        (∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j), ∑ a ∈ KcThm16.AY N k lam (2 ^ j),
          if u = (a : ℤ) * (q : ℤ) then
            c q * h a * ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)
          else 0) =
        ∑ a ∈ AN.filter (fun a => a ∣ (N - m * n)),
          h a * c ((N - m * n) / a) *
            ((if 2 ^ j * ((N - m * n) / a) ≤ M_R ∧ 2 ^ j ≤ a ∧ a ≤ 4 * 2 ^ j then
              KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ))
            else 0 : ℝ) : ℂ) := by
      intro j _
      rw [Finset.sum_comm]
      have h2j_pos : 0 < 2 ^ j := pow_pos (by norm_num) j
      have hq_eval : ∀ a ∈ KcThm16.AY N k lam (2 ^ j),
          (∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
            if u = (a : ℤ) * (q : ℤ) then
              c q * h a * ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)
            else 0) =
          if a ∣ (N - m * n) ∧ 2 ^ j * ((N - m * n) / a) ≤ M_R then
            h a * c ((N - m * n) / a) * ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)
          else 0 := by
        intro a ha
        have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
        have ha1 : 1 ≤ a := le_trans (Nat.one_le_two_pow) haI.1
        by_cases hcond : a ∣ (N - m * n) ∧ 2 ^ j * ((N - m * n) / a) ≤ M_R
        · rw [ite_eq_left hcond]
          set q₀ := (N - m * n) / a
          have hq₀_mul : a * q₀ = N - m * n := Nat.mul_div_cancel' hcond.1
          have hq₀1 : 1 ≤ q₀ := by
            rcases Nat.eq_zero_or_pos q₀ with h0 | hp
            · rw [h0, mul_zero] at hq₀_mul; omega
            · exact hp
          have hq₀_le : q₀ ≤ M_R / 2 ^ j :=
            (Nat.le_div_iff_mul_le h2j_pos).mpr (by rw [mul_comm]; exact hcond.2)
          have hmem : q₀ ∈ Finset.Icc 1 (M_R / 2 ^ j) := Finset.mem_Icc.mpr ⟨hq₀1, hq₀_le⟩
          rw [Finset.sum_eq_single q₀]
          · have heq : u = (a : ℤ) * (q₀ : ℤ) := by omega
            rw [ite_eq_left heq]; ring
          · intro q _ hne
            rw [ite_eq_right]
            intro heq
            apply hne
            have : a * q = N - m * n := by omega
            rw [← hq₀_mul] at this
            exact Nat.eq_of_mul_eq_mul_left (by omega) this
          · intro hnot; exact absurd hmem hnot
        · rw [ite_eq_right hcond]
          refine Finset.sum_eq_zero fun q hq => ?_
          rw [ite_eq_right]
          intro heq
          apply hcond
          have hqI := Finset.mem_Icc.mp hq
          have haq : a * q = N - m * n := by omega
          have hdvd : a ∣ (N - m * n) := ⟨q, haq.symm⟩
          have hqeq : (N - m * n) / a = q := by rw [← haq, Nat.mul_div_cancel_left q (by omega)]
          rw [hqeq]
          exact ⟨hdvd, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le h2j_pos).mp hqI.2⟩
      rw [Finset.sum_congr rfl hq_eval]
      set g := fun a : ℕ =>
        if a ∣ (N - m * n) ∧ 2 ^ j * ((N - m * n) / a) ≤ M_R then
          h a * c ((N - m * n) / a) * ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)
        else 0
      set T := AN.filter (fun a => a ∣ (N - m * n))
      have hl : ∑ a ∈ KcThm16.AY N k lam (2 ^ j), g a =
          ∑ a ∈ KcThm16.AY N k lam (2 ^ j) ∩ T, g a := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun a ha hnot => ?_
        have hInA := (Finset.mem_filter.mp ha).2
        have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
        have ha1 : 1 ≤ a := le_trans Nat.one_le_two_pow haI.1
        dsimp only [g]
        rw [ite_eq_right]
        rintro ⟨hdvd, _⟩
        have haN : a ≤ N := (Nat.le_of_dvd (by omega) hdvd).trans (Nat.sub_le N (m * n))
        exact hnot (Finset.mem_inter.mpr ⟨ha, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, hInA⟩, hdvd⟩⟩)
      have hr : ∑ a ∈ T, h a * c ((N - m * n) / a) *
            ((if 2 ^ j * ((N - m * n) / a) ≤ M_R ∧ 2 ^ j ≤ a ∧ a ≤ 4 * 2 ^ j then
              KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ))
            else 0 : ℝ) : ℂ) =
          ∑ a ∈ KcThm16.AY N k lam (2 ^ j) ∩ T, g a := by
        have hsub : ∑ a ∈ T, h a * c ((N - m * n) / a) *
              ((if 2 ^ j * ((N - m * n) / a) ≤ M_R ∧ 2 ^ j ≤ a ∧ a ≤ 4 * 2 ^ j then
                KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ))
              else 0 : ℝ) : ℂ) =
            ∑ a ∈ KcThm16.AY N k lam (2 ^ j) ∩ T, h a * c ((N - m * n) / a) *
              ((if 2 ^ j * ((N - m * n) / a) ≤ M_R ∧ 2 ^ j ≤ a ∧ a ≤ 4 * 2 ^ j then
                KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ))
              else 0 : ℝ) : ℂ) := by
          symm
          refine Finset.sum_subset Finset.inter_subset_right fun a ha hnot => ?_
          have hInA := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          have hnot_r : ¬ (2 ^ j ≤ a ∧ a ≤ 4 * 2 ^ j) := fun hr =>
            hnot (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hr, hInA⟩, ha⟩)
          rw [ite_eq_right (fun hc => hnot_r hc.2), Complex.ofReal_zero, mul_zero]
        rw [hsub]
        refine Finset.sum_congr rfl fun a ha => ?_
        have haAY := (Finset.mem_inter.mp ha).1
        have haT := (Finset.mem_inter.mp ha).2
        have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp haAY).1
        have hdvd := (Finset.mem_filter.mp haT).2
        dsimp only [g]
        by_cases hqle : 2 ^ j * ((N - m * n) / a) ≤ M_R
        · rw [ite_eq_left ⟨hqle, haI.1, haI.2⟩, ite_eq_left ⟨hdvd, hqle⟩]
        · rw [ite_eq_right (fun hc => hqle hc.1), ite_eq_right (fun hc => hqle hc.2),
            Complex.ofReal_zero, mul_zero]
      rw [hl, ← hr]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, ← Complex.ofReal_sum]
    rfl
  · rw [ite_eq_right hlt, mul_eq_zero]; right
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun q hq =>
      Finset.sum_eq_zero fun a ha => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have ha1 : 1 ≤ a := le_trans Nat.one_le_two_pow (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have hpos : (0 : ℤ) < (a : ℤ) * (q : ℤ) := by positivity
    rw [ite_eq_right (by omega)]

private lemma gextHCut_decomp (N k M_R : ℕ) (lam : ℕ → ℝ) (w : ℕ → ℝ) (J : ℕ)
    (I₁ I₂ : Finset ℕ) (α β c : ℕ → ℂ) :
    ∑ m ∈ I₁, ∑ n ∈ I₂,
        α m * β n * GextHCut N k M_R lam (fun a => (w a : ℂ)) c J ((N : ℤ) - (m : ℤ) * (n : ℤ)) =
      (1 / (KcThm16.Vmass N k lam : ℂ)) *
        ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
          c q * KcThm16.SYZ N k lam (etaW w (2 ^ j)) I₁ I₂ α β (2 ^ j) (q : ℤ) := by
  unfold GextHCut
  have h1 : ∑ m ∈ I₁, ∑ n ∈ I₂,
      α m * β n * ((1 / (KcThm16.Vmass N k lam : ℂ)) *
        ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
          ∑ a ∈ KcThm16.AY N k lam (2 ^ j),
            if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * (q : ℤ) then
              c q * ((w a : ℝ) : ℂ) * ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)
            else 0) =
      (1 / (KcThm16.Vmass N k lam : ℂ)) * ∑ m ∈ I₁, ∑ n ∈ I₂,
        α m * β n * ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
          ∑ a ∈ KcThm16.AY N k lam (2 ^ j),
            if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * (q : ℤ) then
              c q * ((w a : ℝ) : ℂ) * ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)
            else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
  rw [h1]
  congr 1
  set F := fun (m n j q a : ℕ) =>
    if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * (q : ℤ) then
      c q * ((etaW w (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) * (α m * β n)
    else 0
  have hL : (∑ m ∈ I₁, ∑ n ∈ I₂, α m * β n * ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
        ∑ a ∈ KcThm16.AY N k lam (2 ^ j),
          if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * (q : ℤ) then
            c q * ((w a : ℝ) : ℂ) * ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)
          else 0) =
      ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
        ∑ a ∈ KcThm16.AY N k lam (2 ^ j), F m n j q a := by
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun a _ => ?_
    dsimp only [F]
    rw [etaW_eval w Nat.one_le_two_pow a, Complex.ofReal_mul]
    split_ifs <;> ring
  have hR : (∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
        c q * KcThm16.SYZ N k lam (etaW w (2 ^ j)) I₁ I₂ α β (2 ^ j) (q : ℤ)) =
      ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
        ∑ a ∈ KcThm16.AY N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F m n j q a := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [KcThm16.SYZ, Finset.mul_sum, Finset.sum_filter, F]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  rw [hL, hR]
  -- Swap (m, n) past (j, q, a)
  calc ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
          ∑ a ∈ KcThm16.AY N k lam (2 ^ j), F m n j q a
      = ∑ m ∈ I₁, ∑ j ∈ Finset.range J, ∑ n ∈ I₂, ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
          ∑ a ∈ KcThm16.AY N k lam (2 ^ j), F m n j q a :=
        Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ j ∈ Finset.range J, ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
          ∑ a ∈ KcThm16.AY N k lam (2 ^ j), F m n j q a := Finset.sum_comm
    _ = ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
          ∑ a ∈ KcThm16.AY N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F m n j q a := by
        refine Finset.sum_congr rfl fun j _ => ?_
        calc ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
                ∑ a ∈ KcThm16.AY N k lam (2 ^ j), F m n j q a
            = ∑ m ∈ I₁, ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j), ∑ n ∈ I₂,
                ∑ a ∈ KcThm16.AY N k lam (2 ^ j), F m n j q a :=
              Finset.sum_congr rfl fun m _ => Finset.sum_comm
          _ = ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂,
                ∑ a ∈ KcThm16.AY N k lam (2 ^ j), F m n j q a := Finset.sum_comm
          _ = ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j), ∑ a ∈ KcThm16.AY N k lam (2 ^ j),
                ∑ m ∈ I₁, ∑ n ∈ I₂, F m n j q a := by
              refine Finset.sum_congr rfl fun q _ => ?_
              calc _ = ∑ m ∈ I₁, ∑ a ∈ KcThm16.AY N k lam (2 ^ j), ∑ n ∈ I₂, F m n j q a :=
                    Finset.sum_congr rfl fun m _ => Finset.sum_comm
                _ = _ := Finset.sum_comm

set_option maxHeartbeats 1200000 in
/-- Box-sharpened real-weighted Proposition 10.3(i) keeping `√(M₁ * M₂ * M_R)`. -/
theorem prop103_i_real_weighted_cut
    (θ₂ ζ ι ϱ δ C E γ₀ : ℝ) (k : ℕ)
    (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hθ₂ζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (hι : 0 < ι) (hϱ1 : θ₂ + ι < ϱ) (hϱ2 : ϱ < 1 - θ₂)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 0 < C) (hE : 0 < E) (hFpos : 0 < E + 4 * C - 2 * ζ) (hγ₀ : 1 ≤ γ₀)
    (hk : 1 ≤ k) (hk1 : 2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ))
    (hk2 : (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ)) :
    ∃ A₀ A₁ B₀ K : ℝ, 0 < A₀ ∧ 0 < A₁ ∧ 2 ≤ B₀ ∧ γ₀ + 1 ≤ 3 * A₀ ∧ 0 < K ∧
      ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ lam : ℕ → ℝ, KcThm16.Family N k lam B₀ θ₂ →
          ∀ M₁ M₂ a b c₂ d₂ : ℕ, KcThm16.Ranges103 N δ γ₀ M₁ M₂ a b c₂ d₂ →
            ∀ M_R : ℕ, (Real.log (N : ℝ)) ^ (-γ₀) * (N : ℝ) ≤ (M_R : ℝ) → M_R ≤ N →
            ∀ α β : ℕ → ℂ, KcThm16.CoeffsRough N C ζ a b c₂ d₂ α β →
              GoldbachCor110.CondMFull N A₀ A₁ M₁ α → KcThm16.HypP N A₀ A₁ (lam 1) →
              ∀ w : ℕ → ℝ, (∀ a', 0 ≤ w a' ∧ w a' ≤ 1) →
              ∀ c : ℕ → ℂ, (∀ q, ‖c q‖ ≤ 1) →
                ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
                    α m * β n * GextHCut N k M_R lam (fun a' => (w a' : ℂ)) c
                      (Nat.log 2 N + 1) ((N : ℤ) - (m : ℤ) * (n : ℤ))‖ ≤
                  K * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) *
                    Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
                    (Real.log (N : ℝ)) ^ (-E / 2) * KcThm16.varsigma N c := by
  obtain ⟨A₀, hA₀, hγA₀, B₁, h34b⟩ := prop34_sharp_unif θ₂ ζ ι ϱ hθ₂ hθ₂' hθ₂ζ hζ1 hι hϱ1 hϱ2
    C E γ₀ hC hE hFpos hγ₀ k hk hk1 hk2 KcThm16.cutoff0 isCutoff_cutoff0
  obtain ⟨A₁, hA₁, h33a⟩ := prop33_sharp_unif θ₂ ζ hθ₂ hθ₂' hθ₂ζ hζ1
    C E A₀ γ₀ hC hE hA₀ hγ₀ KcThm16.cutoff0 isCutoff_cutoff0
  set B₀ : ℝ := max (max 2 (A₁ + 2)) B₁ with hB₀def
  have hB₀2 : 2 ≤ B₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB₀A : A₁ + 2 ≤ B₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hB₀B : B₁ ≤ B₀ := le_max_right _ _
  obtain ⟨C3, hC3, N3, h33c⟩ := h33a k hk B₀ hB₀2 hB₀A δ hδ hδ'
  obtain ⟨C4, hC4, N4, h34c⟩ := h34b B₀ hB₀2 hB₀B δ hδ hδ'
  set Lthresh : ℝ := max (Real.exp 20) ((8 * (k : ℝ)) ^ 2 + 4) with hLthdef
  set N_big : ℕ := max 16 ⌈Real.exp Lthresh⌉₊ with hNbigdef
  have hLγ_ev : ∀ᶠ N : ℕ in atTop,
      2 * (Real.log (N : ℝ)) ^ γ₀ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop γ₀ (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [eventually_ge_atTop 4, tendsto_natCast_atTop_atTop.eventually h1] with N hN h1'
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hLpos _), abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at h1'
    linarith
  obtain ⟨N_MR, hN_MR⟩ := eventually_atTop.mp hLγ_ev
  refine ⟨A₀, A₁, B₀, (30 : ℝ) ^ k * Real.sqrt (C3 + C4) + 1,
    hA₀, hA₁, hB₀2, hγA₀, by positivity, max (max N3 N4) (max N_big N_MR),
    le_trans (le_max_left 16 _) (le_trans (le_max_left _ _) (le_max_right _ _)), ?_⟩
  intro N hN lam hfam M₁ M₂ a b c₂ d₂ hran M_R hMR_lo hMR_hi α β hco hM hP w hw c hc
  have hN3 : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN4 : N4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNbig : N_big ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNMR : N_MR ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hNbig
  have hNexp : ⌈Real.exp Lthresh⌉₊ ≤ N := le_trans (le_max_right _ _) hNbig
  have : NeZero N := ⟨by omega⟩
  set L := Real.log (N : ℝ) with hLdef
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLge : Lthresh ≤ L := by
    have h1 : Real.exp Lthresh ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hNexp)
    rw [hLdef, ← Real.log_exp Lthresh]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hLexp20 : Real.exp 20 ≤ L := le_trans (le_max_left _ _) hLge
  have hLk : (8 * (k : ℝ)) ^ 2 + 4 ≤ L := le_trans (le_max_right _ _) hLge
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos 20) hLexp20
  have hfl := MinRed.family_large hfam hB₀2 hθ₂' hLexp20
  have hVi := MinRed.Vi_bounds hfam (by linarith) (by omega) hfl.1 hfl.2.1 hfl.2.2
  have hVlow : ((1 : ℝ) / 30) ^ k ≤ KcThm16.Vmass N k lam := hVi.2.1
  have hVpos : 0 < KcThm16.Vmass N k lam := lt_of_lt_of_le (by positivity) hVlow
  have hinvV : ‖(1 / (KcThm16.Vmass N k lam : ℂ))‖ ≤ (30 : ℝ) ^ k := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hVpos.le, div_le_iff₀ hVpos]
    have h1 : (30 : ℝ) ^ k * ((1 : ℝ) / 30) ^ k = 1 := by rw [← mul_pow]; norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 30) k]
  set J : ℕ := Nat.log 2 N + 1 with hJdef
  rw [gextHCut_decomp N k M_R lam w J (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β c]
  set S_scales := (Finset.range J).filter (fun j => (KcThm16.AY N k lam (2 ^ j)).Nonempty) with hSdef
  have hsum_act : ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
        c q * KcThm16.SYZ N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ) =
      ∑ j ∈ S_scales, ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
        c q * KcThm16.SYZ N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
    have hne : ¬ (KcThm16.AY N k lam (2 ^ j)).Nonempty := fun h =>
      hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [SYZ_empty _ _ _ _ _ _ _ _ _ _ hne, mul_zero]
  rw [hsum_act]
  set M_sc : ℝ := Real.sqrt (C3 + C4) * Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
    L ^ (-E / 2) * KcThm16.varsigma N c with hMscdef
  have hvs0 : 0 ≤ KcThm16.varsigma N c := varsigma_nonneg (by omega) c hc
  have hMsc0 : 0 ≤ M_sc := by rw [hMscdef]; positivity
  have hper : ∀ j ∈ S_scales, ‖∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
      c q * KcThm16.SYZ N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ ≤
      M_sc := by
    intro j hj
    have hne : (KcThm16.AY N k lam (2 ^ j)).Nonempty := (Finset.mem_filter.mp hj).2
    have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hη01 : ∀ u, 0 ≤ etaW w (2 ^ j) u ∧ etaW w (2 ^ j) u ≤ 1 := etaW_bounds hw (2 ^ j)
    have hQ3 := h33c N hN3 (etaW w (2 ^ j)) hη01 lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP (2 ^ j) hY1 hne
    have hQ4 := h34c N hN4 (etaW w (2 ^ j)) hη01 lam hfam M₁ M₂ a b c₂ d₂ hran α β hco (2 ^ j) hY1 hne
    set Q := KcThm16.QpmY N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j)
    set Qm := KcThm16.QmajY N k lam (etaW w (2 ^ j)) KcThm16.cutoff0 A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j)
    have hQle : Q ≤ (C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) := by
      have h1 : Q ≤ ‖((Q : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self Q
      have h2 : ‖((Q : ℝ) : ℂ)‖ ≤ ‖((Q : ℝ) : ℂ) - Qm‖ + ‖Qm‖ := by
        simpa using norm_add_le (((Q : ℝ) : ℂ) - Qm) Qm
      have heq : (C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) =
          C4 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) +
          C3 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) := by ring
      linarith
    have hQlb := div_MR_Y_ge_sqrt_N hfam (by linarith) hθ₂' hN16 hLk (hN_MR N hNMR) hMR_lo hY1 hne
    have hCS := cauchy_scale_varsigma_cut N k M_R lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂)
      α β c hc hMR_hi (2 ^ j) hY1 hQlb
    have hLE : L ^ (-E) = (L ^ (-E / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; push_cast; ring
    have hsq : ‖∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
        c q * KcThm16.SYZ N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ ^ 2 ≤
        M_sc ^ 2 := by
      refine hCS.trans ?_
      have hYpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have hCC : 0 ≤ C3 + C4 := by linarith
      have hMnn : 0 ≤ (M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ) := by positivity
      calc ((M_R : ℝ) / ((2 ^ j : ℕ) : ℝ)) * (KcThm16.varsigma N c) ^ 2 * Q
          ≤ ((M_R : ℝ) / ((2 ^ j : ℕ) : ℝ)) * (KcThm16.varsigma N c) ^ 2 *
              ((C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E)) :=
            mul_le_mul_of_nonneg_left hQle (by positivity)
        _ = (C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) * L ^ (-E) *
              (KcThm16.varsigma N c) ^ 2 := by field_simp
        _ = M_sc ^ 2 := by
            rw [hMscdef, hLE, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCC, Real.sq_sqrt hMnn]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hMsc0 two_ne_zero).mp hsq
  have hS_le : (S_scales.card : ℝ) ≤ (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3 :=
    active_scales_card_le hfam (by linarith) (by omega) J
  have hsum_bd : ‖∑ j ∈ S_scales, ∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
      c q * KcThm16.SYZ N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ ≤
      ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * M_sc := by
    calc _ ≤ ∑ j ∈ S_scales, ‖∑ q ∈ Finset.Icc 1 (M_R / 2 ^ j),
            c q * KcThm16.SYZ N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ S_scales, M_sc := Finset.sum_le_sum hper
      _ = (S_scales.card : ℝ) * M_sc := by simp
      _ ≤ ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * M_sc :=
          mul_le_mul_of_nonneg_right hS_le hMsc0
  rw [norm_mul]
  calc ‖(1 / (KcThm16.Vmass N k lam : ℂ))‖ * ‖∑ j ∈ S_scales, _‖
      ≤ (30 : ℝ) ^ k * (((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * M_sc) :=
        mul_le_mul hinvV hsum_bd (norm_nonneg _) (by positivity)
    _ = ((30 : ℝ) ^ k * Real.sqrt (C3 + C4)) *
          ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) *
          Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
          L ^ (-E / 2) * KcThm16.varsigma N c := by rw [hMscdef]; ring
    _ ≤ ((30 : ℝ) ^ k * Real.sqrt (C3 + C4) + 1) *
          ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) *
          Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
          L ^ (-E / 2) * KcThm16.varsigma N c := by
        have hΛnn : 0 ≤ (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3 := by
          have : 0 ≤ ∑ i : Fin k, lam ((i : ℕ) + 1) := Finset.sum_nonneg fun i _ =>
            le_trans (MinRed.lam_one_pos hfam (by linarith) (by omega)).le
              (MinRed.lam_one_le hfam (by linarith) (by omega) ((i : ℕ) + 1) (by omega) i.isLt)
          have : 0 < Real.log 2 := Real.log_pos (by norm_num)
          positivity
        have hfac : 0 ≤ ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) *
            Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
            L ^ (-E / 2) * KcThm16.varsigma N c := by positivity
        nlinarith

set_option maxHeartbeats 800000 in
/-- Complex-weighted version of `prop103_i_real_weighted_cut` (4-part Re±/Im± split). -/
theorem prop103_i_complex_cut
    (θ₂ ζ ι ϱ δ C E γ₀ : ℝ) (k : ℕ)
    (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hθ₂ζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (hι : 0 < ι) (hϱ1 : θ₂ + ι < ϱ) (hϱ2 : ϱ < 1 - θ₂)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 0 < C) (hE : 0 < E) (hFpos : 0 < E + 4 * C - 2 * ζ) (hγ₀ : 1 ≤ γ₀)
    (hk : 1 ≤ k) (hk1 : 2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ))
    (hk2 : (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ)) :
    ∃ A₀ A₁ B₀ K : ℝ, 0 < A₀ ∧ 0 < A₁ ∧ 2 ≤ B₀ ∧ γ₀ + 1 ≤ 3 * A₀ ∧ 0 < K ∧
      ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ lam : ℕ → ℝ, KcThm16.Family N k lam B₀ θ₂ →
          ∀ M₁ M₂ a b c₂ d₂ : ℕ, KcThm16.Ranges103 N δ γ₀ M₁ M₂ a b c₂ d₂ →
            ∀ M_R : ℕ, (Real.log (N : ℝ)) ^ (-γ₀) * (N : ℝ) ≤ (M_R : ℝ) → M_R ≤ N →
            ∀ α β : ℕ → ℂ, KcThm16.CoeffsRough N C ζ a b c₂ d₂ α β →
              GoldbachCor110.CondMFull N A₀ A₁ M₁ α → KcThm16.HypP N A₀ A₁ (lam 1) →
              ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
              ∀ c : ℕ → ℂ, (∀ q, ‖c q‖ ≤ 1) →
                ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
                    α m * β n * GextHCut N k M_R lam h c (Nat.log 2 N + 1)
                      ((N : ℤ) - (m : ℤ) * (n : ℤ))‖ ≤
                  K * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) *
                    Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
                    (Real.log (N : ℝ)) ^ (-E / 2) * KcThm16.varsigma N c := by
  obtain ⟨A₀, A₁, B₀, K₁, hA₀, hA₁, hB₀2, hγA₀, hK₁, N₀, hN₀16, hreal⟩ :=
    prop103_i_real_weighted_cut θ₂ ζ ι ϱ δ C E γ₀ k hθ₂ hθ₂' hθ₂ζ hζ1 hι hϱ1 hϱ2
      hδ hδ' hC hE hFpos hγ₀ hk hk1 hk2
  refine ⟨A₀, A₁, B₀, 4 * K₁, hA₀, hA₁, hB₀2, hγA₀, by positivity, N₀, hN₀16, ?_⟩
  intro N hN lam hfam M₁ M₂ a b c₂ d₂ hran M_R hMR_lo hMR_hi α β hco hM hP h hh c hc
  let w₁ : ℕ → ℝ := fun a' => max 0 (h a').re
  let w₂ : ℕ → ℝ := fun a' => max 0 (-(h a').re)
  let w₃ : ℕ → ℝ := fun a' => max 0 (h a').im
  let w₄ : ℕ → ℝ := fun a' => max 0 (-(h a').im)
  have hw1 : ∀ a', 0 ≤ w₁ a' ∧ w₁ a' ≤ 1 := fun a' =>
    ⟨le_max_left _ _, max_le zero_le_one ((Complex.re_le_norm (h a')).trans (hh a'))⟩
  have hw2 : ∀ a', 0 ≤ w₂ a' ∧ w₂ a' ≤ 1 := fun a' =>
    ⟨le_max_left _ _, max_le zero_le_one ((neg_le_abs _).trans
      ((Complex.abs_re_le_norm (h a')).trans (hh a')))⟩
  have hw3 : ∀ a', 0 ≤ w₃ a' ∧ w₃ a' ≤ 1 := fun a' =>
    ⟨le_max_left _ _, max_le zero_le_one ((Complex.im_le_norm (h a')).trans (hh a'))⟩
  have hw4 : ∀ a', 0 ≤ w₄ a' ∧ w₄ a' ≤ 1 := fun a' =>
    ⟨le_max_left _ _, max_le zero_le_one ((neg_le_abs _).trans
      ((Complex.abs_im_le_norm (h a')).trans (hh a')))⟩
  have hpt : ∀ a', h a' =
      ((w₁ a' : ℝ) : ℂ) - ((w₂ a' : ℝ) : ℂ) +
        Complex.I * ((w₃ a' : ℝ) : ℂ) - Complex.I * ((w₄ a' : ℝ) : ℂ) := by
    intro a'
    have hre : w₁ a' - w₂ a' = (h a').re := by
      dsimp only [w₁, w₂]; rcases le_total 0 (h a').re with h0 | h0
      · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    have him : w₃ a' - w₄ a' = (h a').im := by
      dsimp only [w₃, w₄]; rcases le_total 0 (h a').im with h0 | h0
      · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    apply Complex.ext <;> simp [hre, him]
  have hGsplit : ∀ u : ℤ, GextHCut N k M_R lam h c (Nat.log 2 N + 1) u =
      GextHCut N k M_R lam (fun a' => (w₁ a' : ℂ)) c (Nat.log 2 N + 1) u -
      GextHCut N k M_R lam (fun a' => (w₂ a' : ℂ)) c (Nat.log 2 N + 1) u +
      Complex.I * GextHCut N k M_R lam (fun a' => (w₃ a' : ℂ)) c (Nat.log 2 N + 1) u -
      Complex.I * GextHCut N k M_R lam (fun a' => (w₄ a' : ℂ)) c (Nat.log 2 N + 1) u := by
    intro u
    unfold GextHCut
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun a' _ => ?_
    split_ifs
    · rw [hpt a']; ring
    · ring
  set S := fun w : ℕ → ℝ => ∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
    α m * β n * GextHCut N k M_R lam (fun a' => (w a' : ℂ)) c (Nat.log 2 N + 1)
      ((N : ℤ) - (m : ℤ) * (n : ℤ))
  have hS_eq : ∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * β n * GextHCut N k M_R lam h c (Nat.log 2 N + 1) ((N : ℤ) - (m : ℤ) * (n : ℤ)) =
      S w₁ - S w₂ + Complex.I * S w₃ - Complex.I * S w₄ := by
    dsimp only [S]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [hGsplit]; ring
  rw [hS_eq]
  have b1 := hreal N hN lam hfam M₁ M₂ a b c₂ d₂ hran M_R hMR_lo hMR_hi α β hco hM hP w₁ hw1 c hc
  have b2 := hreal N hN lam hfam M₁ M₂ a b c₂ d₂ hran M_R hMR_lo hMR_hi α β hco hM hP w₂ hw2 c hc
  have b3 := hreal N hN lam hfam M₁ M₂ a b c₂ d₂ hran M_R hMR_lo hMR_hi α β hco hM hP w₃ hw3 c hc
  have b4 := hreal N hN lam hfam M₁ M₂ a b c₂ d₂ hran M_R hMR_lo hMR_hi α β hco hM hP w₄ hw4 c hc
  calc ‖S w₁ - S w₂ + Complex.I * S w₃ - Complex.I * S w₄‖
      ≤ ‖S w₁ - S w₂ + Complex.I * S w₃‖ + ‖Complex.I * S w₄‖ := norm_sub_le _ _
    _ ≤ (‖S w₁ - S w₂‖ + ‖Complex.I * S w₃‖) + ‖Complex.I * S w₄‖ := by
        linarith [norm_add_le (S w₁ - S w₂) (Complex.I * S w₃)]
    _ ≤ ((‖S w₁‖ + ‖S w₂‖) + ‖S w₃‖) + ‖S w₄‖ := by
        rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_I, one_mul]
        linarith [norm_sub_le (S w₁) (S w₂)]
    _ ≤ _ := by linarith

/-! ### Section 3: Near-endpoint Perron truncation error with `[0, 1]` cut weight -/

private lemma near_coprime_pairs_le' {N M₁ M₂ a : ℕ} {u ε : ℝ}
    (ha : 1 ≤ a) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hMN : M₁ * M₂ ≤ N)
    (hu : 0 < u) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    let P := ((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
      (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
        a ∣ (N - p.1 * p.2) ∧ |Real.log (((p.1 * p.2 : ℕ) : ℝ) / u)| < ε)
    (P.card : ℝ) ≤ 3 * u * ε / (a : ℝ) + Real.sqrt (N : ℝ) := by
  dsimp only
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hexp_lo : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  have hexp_hi : Real.exp ε ≤ 1 + 2 * ε := by
    rw [show Real.exp ε = (Real.exp (-ε))⁻¹ by rw [Real.exp_neg, inv_inv]]
    have h1me : 0 < 1 - ε := by linarith
    exact (inv_anti₀ h1me hexp_lo).trans ((inv_le_iff_one_le_mul₀' h1me).mpr (by nlinarith))
  have hlog_bounds : ∀ v : ℕ, 1 ≤ v → |Real.log ((v : ℝ) / u)| < ε →
      u * (1 - ε) ≤ (v : ℝ) ∧ (v : ℝ) ≤ u * (1 + 2 * ε) := by
    intro v hv hlog
    have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
    have habs := abs_lt.mp hlog
    have h1 : Real.exp (-ε) < (v : ℝ) / u := by
      rw [← Real.exp_log (div_pos hvpos hu)]; exact Real.exp_lt_exp.mpr habs.1
    have h2 : (v : ℝ) / u < Real.exp ε := by
      rw [← Real.exp_log (div_pos hvpos hu)]; exact Real.exp_lt_exp.mpr habs.2
    exact ⟨by have := (lt_div_iff₀ hu).mp h1; nlinarith,
           by have := (div_lt_iff₀ hu).mp h2; nlinarith⟩
  have hslice : ∀ (X Y : ℕ), 1 ≤ X → ∀ x : ℕ, X < x → Nat.Coprime x a →
      (((Finset.Ioc Y (2 * Y)).filter (fun y => x * y < N ∧ a ∣ (N - x * y) ∧
        |Real.log (((x * y : ℕ) : ℝ) / u)| < ε)).card : ℝ) ≤
        3 * u * ε / ((X : ℝ) * (a : ℝ)) + 1 := by
    intro X Y hX x hx hcop
    set S := (Finset.Ioc Y (2 * Y)).filter (fun y => x * y < N ∧ a ∣ (N - x * y) ∧
      |Real.log (((x * y : ℕ) : ℝ) / u)| < ε)
    by_cases hne : S.Nonempty
    · let y₀ := S.min' hne
      have hy₀_mem := S.min'_mem hne
      have hy₀_p := (Finset.mem_filter.mp hy₀_mem).2
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
      have hX_le_x : (X : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx.le
      set K : ℕ := ⌊3 * u * ε / ((X : ℝ) * (a : ℝ))⌋₊
      have hcard_le : S.card ≤ (Finset.range (K + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun y => (y - y₀) / a) ?_ ?_
        · intro y hy
          have hy_p := (Finset.mem_filter.mp hy).2
          have hy_ge : y₀ ≤ y := S.min'_le y hy
          have hxy₀1 : 1 ≤ x * y₀ := Nat.mul_pos (by omega)
            (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hy₀_mem).1).1; omega)
          have hxy1 : 1 ≤ x * y := Nat.mul_pos (by omega)
            (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1).1; omega)
          have hb0 := hlog_bounds (x * y₀) hxy₀1 hy₀_p.2.2
          have hb1 := hlog_bounds (x * y) hxy1 hy_p.2.2
          have hdiffR : (x : ℝ) * ((y - y₀ : ℕ) : ℝ) ≤ 3 * u * ε := by
            rw [Nat.cast_sub hy_ge]
            have h1 : ((x * y : ℕ) : ℝ) = (x : ℝ) * (y : ℝ) := Nat.cast_mul x y
            have h2 : ((x * y₀ : ℕ) : ℝ) = (x : ℝ) * (y₀ : ℝ) := Nat.cast_mul x y₀
            nlinarith
          have hqR : (((y - y₀) / a : ℕ) : ℝ) ≤ 3 * u * ε / ((X : ℝ) * (a : ℝ)) := by
            have h1 : (((y - y₀) / a : ℕ) : ℝ) ≤ ((y - y₀ : ℕ) : ℝ) / (a : ℝ) := Nat.cast_div_le
            have h2 : ((y - y₀ : ℕ) : ℝ) ≤ 3 * u * ε / (X : ℝ) := by
              rw [le_div_iff₀ hXpos]; nlinarith [Nat.cast_nonneg (α := ℝ) (y - y₀)]
            calc (((y - y₀) / a : ℕ) : ℝ) ≤ ((y - y₀ : ℕ) : ℝ) / (a : ℝ) := h1
              _ ≤ (3 * u * ε / (X : ℝ)) / (a : ℝ) := div_le_div_of_nonneg_right h2 ha0.le
              _ = 3 * u * ε / ((X : ℝ) * (a : ℝ)) := div_div _ _ _
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hqR))
        · intro y₁ hy₁ y₂ hy₂ heq
          have hy₁_p := (Finset.mem_filter.mp hy₁).2
          have hy₂_p := (Finset.mem_filter.mp hy₂).2
          have hy₁_ge : y₀ ≤ y₁ := S.min'_le y₁ hy₁
          have hy₂_ge : y₀ ≤ y₂ := S.min'_le y₂ hy₂
          have hdvd_fn : ∀ y, y₀ ≤ y → x * y < N → a ∣ (N - x * y) → a ∣ (y - y₀) := by
            intro y hle hlt hdvd
            have hadd : N - x * y₀ = (N - x * y) + x * (y - y₀) := by
              rw [Nat.mul_sub_left_distrib]
              have : x * y₀ ≤ x * y := Nat.mul_le_mul_left x hle
              omega
            have hdmul : a ∣ x * (y - y₀) := by
              rw [show x * (y - y₀) = (N - x * y₀) - (N - x * y) by omega]
              exact Nat.dvd_sub hy₀_p.2.1 hdvd
            exact hcop.symm.dvd_of_dvd_mul_left hdmul
          have hd1 := hdvd_fn y₁ hy₁_ge hy₁_p.1 hy₁_p.2.1
          have hd2 := hdvd_fn y₂ hy₂_ge hy₂_p.1 hy₂_p.2.1
          have hsub_eq : y₁ - y₀ = y₂ - y₀ := by
            dsimp only at heq
            rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
          omega
      rw [Finset.card_range] at hcard_le
      have hcardR : (S.card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hcard_le
      have hK_le : (K : ℝ) ≤ 3 * u * ε / ((X : ℝ) * (a : ℝ)) := Nat.floor_le (by positivity)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  rcases le_or_gt M₁ M₂ with h12 | h21
  · have hM₁_sqrt : (M₁ : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have hsq : M₁ * M₁ ≤ N := (Nat.mul_le_mul_left M₁ h12).trans hMN
      have : ((M₁ * M₁ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsq
      push_cast at this; linarith
    have hcard_eq : ((((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
        (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
          a ∣ (N - p.1 * p.2) ∧ |Real.log (((p.1 * p.2 : ℕ) : ℝ) / u)| < ε)).card : ℝ) ≤
        ∑ m ∈ (Finset.Ioc M₁ (2 * M₁)).filter (fun m => Nat.Coprime m a),
          (((Finset.Ioc M₂ (2 * M₂)).filter (fun n => m * n < N ∧ a ∣ (N - m * n) ∧
            |Real.log (((m * n : ℕ) : ℝ) / u)| < ε)).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (show _ ≤ _ by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_le_sum fun m _ => ?_
        by_cases hc : Nat.Coprime m a
        · rw [ite_eq_left hc]
          refine Finset.sum_le_sum fun n _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
          · exact Nat.zero_le _
          · exact le_rfl
        · rw [ite_eq_right hc]
          exact le_of_eq (Finset.sum_eq_zero fun n _ => ite_eq_right (fun h => hc h.1)))
    have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁
    have hfilt_card : (((Finset.Ioc M₁ (2 * M₁)).filter (fun m => Nat.Coprime m a)).card : ℝ) ≤ (M₁ : ℝ) := by
      have h1 := Finset.card_filter_le (Finset.Ioc M₁ (2 * M₁)) (fun m => Nat.Coprime m a)
      rw [Nat.card_Ioc, show 2 * M₁ - M₁ = M₁ by omega] at h1
      exact_mod_cast h1
    calc _ ≤ ∑ m ∈ (Finset.Ioc M₁ (2 * M₁)).filter (fun m => Nat.Coprime m a),
            (3 * u * ε / ((M₁ : ℝ) * (a : ℝ)) + 1) :=
          hcard_eq.trans (Finset.sum_le_sum fun m hm =>
            hslice M₁ M₂ hM₁ m (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
              (Finset.mem_filter.mp hm).2)
      _ = _ * (3 * u * ε / ((M₁ : ℝ) * (a : ℝ)) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M₁ : ℝ) * (3 * u * ε / ((M₁ : ℝ) * (a : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_right hfilt_card (by positivity)
      _ = 3 * u * ε / (a : ℝ) + (M₁ : ℝ) := by field_simp [hM₁_pos.ne', ha0.ne']
      _ ≤ 3 * u * ε / (a : ℝ) + Real.sqrt (N : ℝ) := by linarith
  · have hM₂_sqrt : (M₂ : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have hsq : M₂ * M₂ ≤ N := (Nat.mul_le_mul_right M₂ h21.le).trans hMN
      have : ((M₂ * M₂ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsq
      push_cast at this; linarith
    have hcard_eq : ((((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
        (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
          a ∣ (N - p.1 * p.2) ∧ |Real.log (((p.1 * p.2 : ℕ) : ℝ) / u)| < ε)).card : ℝ) ≤
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n a),
          (((Finset.Ioc M₁ (2 * M₁)).filter (fun m => n * m < N ∧ a ∣ (N - n * m) ∧
            |Real.log (((n * m : ℕ) : ℝ) / u)| < ε)).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (show _ ≤ _ by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases hc : Nat.Coprime n a
        · rw [ite_eq_left hc]
          refine Finset.sum_le_sum fun m _ => ?_
          rw [Nat.mul_comm m n]
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
          · exact Nat.zero_le _
          · exact le_rfl
        · rw [ite_eq_right hc]
          exact le_of_eq (Finset.sum_eq_zero fun m _ => ite_eq_right (fun h => hc h.2.1)))
    have hM₂_pos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast hM₂
    have hfilt_card : (((Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n a)).card : ℝ) ≤ (M₂ : ℝ) := by
      have h1 := Finset.card_filter_le (Finset.Ioc M₂ (2 * M₂)) (fun n => Nat.Coprime n a)
      rw [Nat.card_Ioc, show 2 * M₂ - M₂ = M₂ by omega] at h1
      exact_mod_cast h1
    calc _ ≤ ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n a),
            (3 * u * ε / ((M₂ : ℝ) * (a : ℝ)) + 1) :=
          hcard_eq.trans (Finset.sum_le_sum fun n hn =>
            hslice M₂ M₁ hM₂ n (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
              (Finset.mem_filter.mp hn).2)
      _ = _ * (3 * u * ε / ((M₂ : ℝ) * (a : ℝ)) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M₂ : ℝ) * (3 * u * ε / ((M₂ : ℝ) * (a : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_right hfilt_card (by positivity)
      _ = 3 * u * ε / (a : ℝ) + (M₂ : ℝ) := by field_simp [hM₂_pos.ne', ha0.ne']
      _ ≤ 3 * u * ε / (a : ℝ) + Real.sqrt (N : ℝ) := by linarith

set_option maxHeartbeats 1200000 in
/-- Perron truncation error with arbitrary `[0, 1]`-bounded weight `W a q`. -/
private theorem perron_error_per_a_W_le {N k M₁ M₂ : ℕ} {lam : ℕ → ℝ} {C T K_int : ℝ}
    {α₀ β c : ℕ → ℂ} {s : ℕ → ℝ} {W : ℕ → ℕ → ℝ} {u₁ u₂ : ℕ → ℕ}
    (hN : 16 ≤ N) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hMN : M₁ * M₂ ≤ N)
    (hT4 : 4 ≤ T)
    (hVpos : 0 < KcThm16.Vmass N k lam)
    (hinvV : (KcThm16.Vmass N k lam)⁻¹ ≤ (30 : ℝ) ^ k)
    (hsum_inv : ∑ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam), (1 : ℝ) / (a : ℝ) =
      KcThm16.Vmass N k lam)
    (hα : ∀ m, ‖α₀ m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ (Real.log (N : ℝ)) ^ C)
    (hc : ∀ q, ‖c q‖ ≤ 1) (hs : ∀ a, |s a| ≤ 1)
    (hW : ∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam), ∀ q, |W a q| ≤ 1)
    (hu : ∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam), 1 ≤ u₁ a ∧ u₁ a ≤ u₂ a ∧ u₂ a < N)
    (hcop_α : ∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam), ∀ m, α₀ m ≠ 0 → Nat.Coprime m a)
    (hcop_β : ∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam), ∀ n, β n ≠ 0 → Nat.Coprime n a)
    (hKint : ∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam),
      ∫ t in (-T)..T, ‖KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t‖ ≤ K_int)
    (hKint0 : 0 ≤ K_int) :
    let Fam := (Finset.Icc 1 N).filter (KcThm16.InA N k lam)
    let Iy : ℕ → ℕ → ℂ := fun a v => ∫ t in (-T)..T,
      KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
        ((v : ℝ) : ℂ) ^ (I * (t : ℂ))
    ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        if m * n < N then
          α₀ m * β n * (1 / (KcThm16.Vmass N k lam : ℂ)) *
            ∑ a ∈ Fam.filter (fun a => a ∣ (N - m * n)),
              ((s a : ℝ) : ℂ) * c ((N - m * n) / a) * ((W a ((N - m * n) / a) : ℝ) : ℂ) *
                (Iy a (m * n) - (if u₁ a ≤ m * n ∧ m * n ≤ u₂ a then (1 : ℂ) else 0))
        else 0‖ ≤
      (Real.log (N : ℝ)) ^ C *
        (6 * (K_int + 1) * (N : ℝ) * T ^ (-(1 : ℝ) / 2) +
          2 * (K_int + 1) * (30 : ℝ) ^ k * (Fam.card : ℝ) * Real.sqrt (N : ℝ) +
          8 * (30 : ℝ) ^ k * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 * T ^ (-(1 : ℝ) / 2)) := by
  dsimp only
  set Fam := (Finset.Icc 1 N).filter (KcThm16.InA N k lam) with hFam_def
  set Iy : ℕ → ℕ → ℂ := fun a v => ∫ t in (-T)..T,
    KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
      ((v : ℝ) : ℂ) ^ (I * (t : ℂ)) with hIy_def
  set L : ℝ := Real.log (N : ℝ) with hL_def
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL1 : 1 ≤ L := by
    have h16 : Real.exp 1 ≤ (N : ℝ) := by
      have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hNpos).mpr h16
  have hL0 : 0 < L := by linarith
  have hLC0 : 0 ≤ L ^ C := Real.rpow_nonneg hL0.le C
  have hT0 : 0 < T := by linarith
  set ε : ℝ := T ^ (-(1 : ℝ) / 2) with hε_def
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hT0 _
  have hε_le : ε ≤ 1 / 2 := by
    have h1 : (4 : ℝ) ^ (-(1 : ℝ) / 2) = 1 / 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hε_def, ← h1]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hT4 (by norm_num)
  set Δ : ℕ → ℕ → ℝ := fun a v =>
    ‖Iy a v - (if u₁ a ≤ v ∧ v ≤ u₂ a then (1 : ℂ) else 0)‖ with hΔ_def
  let nearP : ℕ → ℕ → Prop := fun a v =>
    |Real.log ((v : ℝ) / ((u₁ a : ℝ) - 1 / 2))| < ε ∨
    |Real.log ((v : ℝ) / ((u₂ a : ℝ) + 1 / 2))| < ε
  have hΔ_any : ∀ a ∈ Fam, ∀ v : ℕ, 1 ≤ v → Δ a v ≤ K_int + 1 := by
    intro a ha v hv
    have hIy : ‖Iy a v‖ ≤ K_int := by
      have h1 : ‖Iy a v‖ ≤ ∫ t in (-T)..T,
          ‖KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
            ((v : ℝ) : ℂ) ^ (I * (t : ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
      have h2 : (fun t : ℝ => ‖KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
            ((v : ℝ) : ℂ) ^ (I * (t : ℂ))‖) =
          fun t : ℝ => ‖KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t‖ := by
        ext t; rw [norm_mul, Complex.ofReal_natCast, norm_cpow_It (by omega) t, mul_one]
      rw [h2] at h1
      exact h1.trans (hKint a ha)
    have hind : ‖(if u₁ a ≤ v ∧ v ≤ u₂ a then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    exact (norm_sub_le _ _).trans (by linarith)
  have hΔ_far : ∀ a ∈ Fam, ∀ v : ℕ, 1 ≤ v → ¬ nearP a v → Δ a v ≤ ε := by
    intro a ha v hv hnot
    obtain ⟨hu1, hu12, _⟩ := hu a ha
    have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
    have hαp : 0 < (u₁ a : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ u₁ a := by exact_mod_cast hu1
      linarith
    have hαβ : (u₁ a : ℝ) - 1 / 2 ≤ (u₂ a : ℝ) + 1 / 2 := by
      have : (u₁ a : ℝ) ≤ u₂ a := by exact_mod_cast hu12
      linarith
    have hnot1 : ε ≤ |Real.log ((v : ℝ) / ((u₁ a : ℝ) - 1 / 2))| :=
      not_lt.mp fun h => hnot (Or.inl h)
    have hnot2 : ε ≤ |Real.log ((v : ℝ) / ((u₂ a : ℝ) + 1 / 2))| :=
      not_lt.mp fun h => hnot (Or.inr h)
    have hP := KcThm16Perron.perron_truncated_indicator hαp hαβ hvpos
      natCast_half_ne natCast_add_half_ne hT0
    have hiff : ((u₁ a : ℝ) - 1 / 2 < (v : ℝ) ∧ (v : ℝ) < (u₂ a : ℝ) + 1 / 2) ↔
        (u₁ a ≤ v ∧ v ≤ u₂ a) := by
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · by_contra hc
          have : (v : ℝ) + 1 ≤ u₁ a := by exact_mod_cast (show v + 1 ≤ u₁ a by omega)
          linarith
        · by_contra hc
          have : (u₂ a : ℝ) + 1 ≤ v := by exact_mod_cast (show u₂ a + 1 ≤ v by omega)
          linarith
      · rintro ⟨h1, h2⟩
        have e1 : (u₁ a : ℝ) ≤ v := by exact_mod_cast h1
        have e2 : (v : ℝ) ≤ u₂ a := by exact_mod_cast h2
        constructor <;> linarith
    have hind : (if (u₁ a : ℝ) - 1 / 2 < (v : ℝ) ∧ (v : ℝ) < (u₂ a : ℝ) + 1 / 2 then (1 : ℂ) else 0) =
        (if u₁ a ≤ v ∧ v ≤ u₂ a then (1 : ℂ) else 0) := by simp only [hiff]
    rw [hind] at hP
    have hTε : T * ε = ε⁻¹ := by
      calc T * ε = T ^ (1 : ℝ) * T ^ (-(1 : ℝ) / 2) := by rw [hε_def, Real.rpow_one]
        _ = T ^ ((1 : ℝ) + -(1 : ℝ) / 2) := (Real.rpow_add hT0 _ _).symm
        _ = T ^ (-(-(1 : ℝ) / 2)) := by norm_num
        _ = ε⁻¹ := by rw [hε_def, Real.rpow_neg hT0.le]
    have hb1 : 1 / (Real.pi * T * |Real.log ((v : ℝ) / ((u₁ a : ℝ) - 1 / 2))|) ≤ ε / Real.pi := by
      calc _ ≤ 1 / (Real.pi * T * ε) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hnot1 (by positivity))
        _ = 1 / (Real.pi * ε⁻¹) := by rw [mul_assoc, hTε]
        _ = ε / Real.pi := by field_simp
    have hb2 : 1 / (Real.pi * T * |Real.log ((v : ℝ) / ((u₂ a : ℝ) + 1 / 2))|) ≤ ε / Real.pi := by
      calc _ ≤ 1 / (Real.pi * T * ε) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hnot2 (by positivity))
        _ = 1 / (Real.pi * ε⁻¹) := by rw [mul_assoc, hTε]
        _ = ε / Real.pi := by field_simp
    have h2pi : 2 * (ε / Real.pi) ≤ ε := by
      rw [show 2 * (ε / Real.pi) = ε * (2 / Real.pi) by ring]
      have : 2 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
      nlinarith
    exact hP.trans (by linarith)
  set Pbox := ((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
    (fun p => p.1 * p.2 < N ∧ α₀ p.1 ≠ 0 ∧ β p.2 ≠ 0)
  have hnorm_split :
      ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        if m * n < N then
          α₀ m * β n * (1 / (KcThm16.Vmass N k lam : ℂ)) *
            ∑ a ∈ Fam.filter (fun a => a ∣ (N - m * n)),
              ((s a : ℝ) : ℂ) * c ((N - m * n) / a) * ((W a ((N - m * n) / a) : ℝ) : ℂ) *
                (Iy a (m * n) - (if u₁ a ≤ m * n ∧ m * n ≤ u₂ a then (1 : ℂ) else 0))
        else 0‖ ≤
      L ^ C * (KcThm16.Vmass N k lam)⁻¹ *
        ((∑ p ∈ Pbox, ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2)),
            Δ a (p.1 * p.2)) +
         (∑ p ∈ Pbox, ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ ¬ nearP a (p.1 * p.2)),
            Δ a (p.1 * p.2))) := by
    have hVnorm : ‖(1 / (KcThm16.Vmass N k lam : ℂ))‖ = (KcThm16.Vmass N k lam)⁻¹ := by
      rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hVpos.le]
    have hprod_eq : ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        (if m * n < N then
          α₀ m * β n * (1 / (KcThm16.Vmass N k lam : ℂ)) *
            ∑ a ∈ Fam.filter (fun a => a ∣ (N - m * n)),
              ((s a : ℝ) : ℂ) * c ((N - m * n) / a) * ((W a ((N - m * n) / a) : ℝ) : ℂ) *
                (Iy a (m * n) - (if u₁ a ≤ m * n ∧ m * n ≤ u₂ a then (1 : ℂ) else 0))
        else 0) =
      ∑ p ∈ Pbox,
        α₀ p.1 * β p.2 * (1 / (KcThm16.Vmass N k lam : ℂ)) *
          ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2)),
            ((s a : ℝ) : ℂ) * c ((N - p.1 * p.2) / a) * ((W a ((N - p.1 * p.2) / a) : ℝ) : ℂ) *
              (Iy a (p.1 * p.2) - (if u₁ a ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u₂ a then (1 : ℂ) else 0)) := by
      rw [← Finset.sum_product']
      rw [show (∑ p ∈ Pbox, _) =
        ∑ p ∈ (Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂)),
          if p.1 * p.2 < N ∧ α₀ p.1 ≠ 0 ∧ β p.2 ≠ 0 then
            α₀ p.1 * β p.2 * (1 / (KcThm16.Vmass N k lam : ℂ)) *
              ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2)),
                ((s a : ℝ) : ℂ) * c ((N - p.1 * p.2) / a) * ((W a ((N - p.1 * p.2) / a) : ℝ) : ℂ) *
                  (Iy a (p.1 * p.2) - (if u₁ a ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u₂ a then (1 : ℂ) else 0))
          else 0 from Finset.sum_filter _ _]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hlt : p.1 * p.2 < N
      · by_cases hα0 : α₀ p.1 = 0
        · simp [hlt, hα0]
        · by_cases hβ0 : β p.2 = 0
          · simp [hlt, hβ0]
          · simp [hlt, hα0, hβ0]
      · simp [hlt]
    rw [hprod_eq]
    calc ‖∑ p ∈ Pbox, _‖
        ≤ ∑ p ∈ Pbox, ‖α₀ p.1 * β p.2 * (1 / (KcThm16.Vmass N k lam : ℂ)) *
            ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2)),
              ((s a : ℝ) : ℂ) * c ((N - p.1 * p.2) / a) * ((W a ((N - p.1 * p.2) / a) : ℝ) : ℂ) *
                (Iy a (p.1 * p.2) - (if u₁ a ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u₂ a then (1 : ℂ) else 0))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ Pbox, L ^ C * (KcThm16.Vmass N k lam)⁻¹ *
            ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2)), Δ a (p.1 * p.2) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [norm_mul, norm_mul, norm_mul, hVnorm]
          have hcoef : ‖α₀ p.1‖ * ‖β p.2‖ ≤ L ^ C := by
            have := hα p.1; have := hβ p.2; nlinarith [norm_nonneg (β p.2)]
          have hinner : ‖∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2)),
              ((s a : ℝ) : ℂ) * c ((N - p.1 * p.2) / a) * ((W a ((N - p.1 * p.2) / a) : ℝ) : ℂ) *
                (Iy a (p.1 * p.2) - (if u₁ a ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u₂ a then (1 : ℂ) else 0))‖ ≤
              ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2)), Δ a (p.1 * p.2) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
            have haFam : a ∈ Fam := (Finset.mem_filter.mp ha).1
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
            have hsc : |s a| * ‖c ((N - p.1 * p.2) / a)‖ * |W a ((N - p.1 * p.2) / a)| ≤ 1 := by
              have h1 : |s a| * ‖c ((N - p.1 * p.2) / a)‖ ≤ 1 :=
                (mul_le_mul (hs a) (hc _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
              exact (mul_le_mul h1 (hW a haFam _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
            exact mul_le_of_le_one_left (norm_nonneg _) hsc
          have h1 : ‖α₀ p.1‖ * ‖β p.2‖ * (KcThm16.Vmass N k lam)⁻¹ ≤
              L ^ C * (KcThm16.Vmass N k lam)⁻¹ :=
            mul_le_mul_of_nonneg_right hcoef (inv_nonneg.mpr hVpos.le)
          exact mul_le_mul h1 hinner (norm_nonneg _) (by positivity)
      _ = L ^ C * (KcThm16.Vmass N k lam)⁻¹ *
            ∑ p ∈ Pbox, ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2)), Δ a (p.1 * p.2) := by
          rw [← Finset.mul_sum]
      _ = _ := by
          congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hsp := (Finset.sum_filter_add_sum_filter_not
            (Fam.filter (fun a => a ∣ (N - p.1 * p.2))) (fun a => nearP a (p.1 * p.2))
            (fun a => Δ a (p.1 * p.2))).symm
          have h1 : (Fam.filter (fun a => a ∣ (N - p.1 * p.2))).filter (fun a => nearP a (p.1 * p.2)) =
              Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2)) := by
            ext a; simp only [Finset.mem_filter]; tauto
          have h2 : (Fam.filter (fun a => a ∣ (N - p.1 * p.2))).filter (fun a => ¬ nearP a (p.1 * p.2)) =
              Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ ¬ nearP a (p.1 * p.2)) := by
            ext a; simp only [Finset.mem_filter]; tauto
          rw [h1, h2] at hsp; exact hsp
  have hNear_le : (KcThm16.Vmass N k lam)⁻¹ *
      (∑ p ∈ Pbox, ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2)),
        Δ a (p.1 * p.2)) ≤
      6 * (K_int + 1) * (N : ℝ) * ε +
        2 * (K_int + 1) * (30 : ℝ) ^ k * (Fam.card : ℝ) * Real.sqrt (N : ℝ) := by
    have hstep1 : ∑ p ∈ Pbox, ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2)),
          Δ a (p.1 * p.2) ≤
        (K_int + 1) * ∑ a ∈ Fam,
          ((((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
            (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
              a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2))).card : ℝ) := by
      have h1 : ∑ p ∈ Pbox, ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2)),
            Δ a (p.1 * p.2) ≤
          ∑ p ∈ Pbox, ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2)),
            (K_int + 1) := by
        refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun a ha => ?_
        have hpr := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        have hp1 : 1 ≤ p.1 * p.2 :=
          Nat.mul_pos (by have := (Finset.mem_Ioc.mp hpr.1).1; omega)
            (by have := (Finset.mem_Ioc.mp hpr.2).1; omega)
        exact hΔ_any a (Finset.mem_filter.mp ha).1 (p.1 * p.2) hp1
      refine h1.trans ?_
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [← Finset.sum_filter]
      have hsub : Pbox.filter (fun p => a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2)) ⊆
          ((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
            (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
              a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2)) := by
        intro p hp
        obtain ⟨hpP, hdvd, hnr⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpr, hlt, hα0, hβ0⟩ := Finset.mem_filter.mp hpP
        exact Finset.mem_filter.mpr ⟨hpr, hcop_α a ha p.1 hα0, hcop_β a ha p.2 hβ0, hlt, hdvd, hnr⟩
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub) (by linarith)
    have hper_a : ∀ a ∈ Fam,
        ((((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
          (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
            a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2))).card : ℝ) ≤
          6 * (N : ℝ) * ε * ((1 : ℝ) / (a : ℝ)) + 2 * Real.sqrt (N : ℝ) := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      obtain ⟨hu1, hu12, hu2⟩ := hu a ha
      have hαp : 0 < (u₁ a : ℝ) - 1 / 2 := by
        have : (1 : ℝ) ≤ u₁ a := by exact_mod_cast hu1
        linarith
      have hβp : 0 < (u₂ a : ℝ) + 1 / 2 := by positivity
      have hαN : (u₁ a : ℝ) - 1 / 2 ≤ (N : ℝ) := by
        have : (u₁ a : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show u₁ a ≤ N by omega)
        linarith
      have hβN : (u₂ a : ℝ) + 1 / 2 ≤ (N : ℝ) := by
        have : ((u₂ a + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show u₂ a + 1 ≤ N by omega)
        push_cast at this; linarith
      set S₁ := ((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
        (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
          a ∣ (N - p.1 * p.2) ∧ |Real.log (((p.1 * p.2 : ℕ) : ℝ) / ((u₁ a : ℝ) - 1 / 2))| < ε)
      set S₂ := ((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
        (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
          a ∣ (N - p.1 * p.2) ∧ |Real.log (((p.1 * p.2 : ℕ) : ℝ) / ((u₂ a : ℝ) + 1 / 2))| < ε)
      have hunion : ((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
          (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
            a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2)) ⊆ S₁ ∪ S₂ := by
        intro p hp
        obtain ⟨hpr, h1, h2, h3, h4, h5 | h5⟩ := Finset.mem_filter.mp hp
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpr, h1, h2, h3, h4, h5⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpr, h1, h2, h3, h4, h5⟩)
      have hc1 := near_coprime_pairs_le' (N := N) (M₁ := M₁) (M₂ := M₂) (a := a)
        ha1 hM₁ hM₂ hMN hαp hε0 hε_le
      have hc2 := near_coprime_pairs_le' (N := N) (M₁ := M₁) (M₂ := M₂) (a := a)
        ha1 hM₁ hM₂ hMN hβp hε0 hε_le
      have hcard_u : ((((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
          (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
            a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2))).card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hunion).trans (Finset.card_union_le S₁ S₂)
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      have h31 : 3 * ((u₁ a : ℝ) - 1 / 2) * ε / (a : ℝ) ≤ 3 * (N : ℝ) * ε * ((1 : ℝ) / (a : ℝ)) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by nlinarith) ha_pos.le
      have h32 : 3 * ((u₂ a : ℝ) + 1 / 2) * ε / (a : ℝ) ≤ 3 * (N : ℝ) * ε * ((1 : ℝ) / (a : ℝ)) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by nlinarith) ha_pos.le
      linarith
    have hsum_a : ∑ a ∈ Fam,
          ((((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
            (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
              a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2))).card : ℝ) ≤
        6 * (N : ℝ) * ε * KcThm16.Vmass N k lam + 2 * (Fam.card : ℝ) * Real.sqrt (N : ℝ) := by
      calc _ ≤ ∑ a ∈ Fam, (6 * (N : ℝ) * ε * ((1 : ℝ) / (a : ℝ)) + 2 * Real.sqrt (N : ℝ)) :=
            Finset.sum_le_sum hper_a
        _ = 6 * (N : ℝ) * ε * (∑ a ∈ Fam, (1 : ℝ) / (a : ℝ)) +
              (Fam.card : ℝ) * (2 * Real.sqrt (N : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ = _ := by rw [hsum_inv]; ring
    calc (KcThm16.Vmass N k lam)⁻¹ * _
        ≤ (KcThm16.Vmass N k lam)⁻¹ *
            ((K_int + 1) * (6 * (N : ℝ) * ε * KcThm16.Vmass N k lam +
              2 * (Fam.card : ℝ) * Real.sqrt (N : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (hstep1.trans (mul_le_mul_of_nonneg_left hsum_a (by linarith)))
            (inv_nonneg.mpr hVpos.le)
      _ = 6 * (K_int + 1) * (N : ℝ) * ε +
            (KcThm16.Vmass N k lam)⁻¹ * (2 * (K_int + 1) * (Fam.card : ℝ) * Real.sqrt (N : ℝ)) := by
          field_simp [hVpos.ne']
      _ ≤ 6 * (K_int + 1) * (N : ℝ) * ε +
            (30 : ℝ) ^ k * (2 * (K_int + 1) * (Fam.card : ℝ) * Real.sqrt (N : ℝ)) := by gcongr
      _ = _ := by ring
  have hFar_le : (KcThm16.Vmass N k lam)⁻¹ *
      (∑ p ∈ Pbox, ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ ¬ nearP a (p.1 * p.2)),
        Δ a (p.1 * p.2)) ≤
      8 * (30 : ℝ) ^ k * (N : ℝ) * L ^ 3 * ε := by
    have hmaps : ∀ p ∈ Pbox, p.1 * p.2 ∈ Finset.Icc 1 (N - 1) := by
      intro p hp
      obtain ⟨hpr, hlt, _, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hm, hn⟩ := Finset.mem_product.mp hpr
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (by have := (Finset.mem_Ioc.mp hm).1; omega)
        (by have := (Finset.mem_Ioc.mp hn).1; omega), by omega⟩
    have hfib : ∑ p ∈ Pbox, ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ ¬ nearP a (p.1 * p.2)),
          Δ a (p.1 * p.2) ≤
        (∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ)) * ε := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_mul]
      refine Finset.sum_le_sum fun v hv => ?_
      have hvI := Finset.mem_Icc.mp hv
      have hcard_fib : ((Pbox.filter (fun p => p.1 * p.2 = v)).card : ℝ) ≤ (v.divisors.card : ℝ) := by
        have hinj : (Pbox.filter (fun p => p.1 * p.2 = v)).card ≤ v.divisors.card := by
          refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
          · intro p hp
            exact Nat.mem_divisors.mpr ⟨⟨p.2, (Finset.mem_filter.mp hp).2.symm⟩, by omega⟩
          · intro p₁ hp₁ p₂ hp₂ hf
            have hm1 := (Finset.mem_filter.mp hp₁).2
            have hm2 := (Finset.mem_filter.mp hp₂).2
            have hp1pos : 0 < p₁.1 := by
              rcases Nat.eq_zero_or_pos p₁.1 with h0 | h0
              · rw [h0, zero_mul] at hm1; omega
              · exact h0
            exact Prod.ext hf (Nat.eq_of_mul_eq_mul_left hp1pos (by rw [hm1, ← hm2, hf]))
        exact_mod_cast hinj
      have hpt : ∀ p ∈ Pbox.filter (fun p => p.1 * p.2 = v),
          ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ ¬ nearP a (p.1 * p.2)), Δ a (p.1 * p.2) ≤
            ((N - v).divisors.card : ℝ) * ε := by
        intro p hp
        have hmul : p.1 * p.2 = v := (Finset.mem_filter.mp hp).2
        rw [hmul]
        have hsub : Fam.filter (fun a => a ∣ (N - v) ∧ ¬ nearP a v) ⊆ (N - v).divisors := fun a ha =>
          Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ha).2.1, by omega⟩
        calc ∑ a ∈ Fam.filter (fun a => a ∣ (N - v) ∧ ¬ nearP a v), Δ a v
            ≤ ∑ _a ∈ Fam.filter (fun a => a ∣ (N - v) ∧ ¬ nearP a v), ε :=
              Finset.sum_le_sum fun a ha =>
                hΔ_far a (Finset.mem_filter.mp ha).1 v hvI.1 (Finset.mem_filter.mp ha).2.2
          _ = ((Fam.filter (fun a => a ∣ (N - v) ∧ ¬ nearP a v)).card : ℝ) * ε := by simp
          _ ≤ ((N - v).divisors.card : ℝ) * ε :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hε0.le
      calc ∑ p ∈ Pbox.filter (fun p => p.1 * p.2 = v), _
          ≤ ∑ _p ∈ Pbox.filter (fun p => p.1 * p.2 = v), ((N - v).divisors.card : ℝ) * ε :=
            Finset.sum_le_sum hpt
        _ = ((Pbox.filter (fun p => p.1 * p.2 = v)).card : ℝ) * (((N - v).divisors.card : ℝ) * ε) := by simp
        _ ≤ (v.divisors.card : ℝ) * (((N - v).divisors.card : ℝ) * ε) :=
            mul_le_mul_of_nonneg_right hcard_fib (by positivity)
        _ = _ := by ring
    have hbij_symm : ∑ v ∈ Finset.Icc 1 (N - 1), ((N - v).divisors.card : ℝ) ^ 2 =
        ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 2 := by
      refine Finset.sum_bij (fun v _ => N - v) ?_ ?_ ?_ ?_
      · intro v hv; have := Finset.mem_Icc.mp hv; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        have := Finset.mem_Icc.mp hv₁; have := Finset.mem_Icc.mp hv₂; omega
      · intro v hv; have := Finset.mem_Icc.mp hv
        exact ⟨N - v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have hamgm : ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ) ≤
        ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 2 := by
      have h2 := Finset.sum_le_sum (s := Finset.Icc 1 (N - 1)) fun v _ =>
        show (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ) ≤
          ((v.divisors.card : ℝ) ^ 2 + ((N - v).divisors.card : ℝ) ^ 2) / 2 by
          nlinarith [sq_nonneg ((v.divisors.card : ℝ) - ((N - v).divisors.card : ℝ))]
      rw [← Finset.sum_div, Finset.sum_add_distrib, hbij_symm] at h2
      linarith
    have htau2_bd : ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 2 ≤ 8 * (N : ℝ) * L ^ 3 := by
      calc ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 2
          ≤ ∑ v ∈ Finset.Icc 1 N, (v.divisors.card : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le N 1))
              fun _ _ _ => sq_nonneg _
        _ ≤ (N : ℝ) * (1 + L) ^ 3 := sum_divisors_sq_le N (by omega)
        _ ≤ (N : ℝ) * (2 * L) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith : 1 + L ≤ 2 * L) 3)
              hNpos.le
        _ = 8 * (N : ℝ) * L ^ 3 := by ring
    calc (KcThm16.Vmass N k lam)⁻¹ * _
        ≤ (30 : ℝ) ^ k * ((8 * (N : ℝ) * L ^ 3) * ε) :=
          mul_le_mul hinvV (hfib.trans (mul_le_mul_of_nonneg_right (hamgm.trans htau2_bd) hε0.le))
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = 8 * (30 : ℝ) ^ k * (N : ℝ) * L ^ 3 * ε := by ring
  refine hnorm_split.trans ?_
  rw [mul_assoc, mul_add]
  calc L ^ C * ((KcThm16.Vmass N k lam)⁻¹ * _ + (KcThm16.Vmass N k lam)⁻¹ * _)
      ≤ L ^ C * ((6 * (K_int + 1) * (N : ℝ) * ε +
            2 * (K_int + 1) * (30 : ℝ) ^ k * (Fam.card : ℝ) * Real.sqrt (N : ℝ)) +
            8 * (30 : ℝ) ^ k * (N : ℝ) * L ^ 3 * ε) :=
        mul_le_mul_of_nonneg_left (add_le_add hNear_le hFar_le) hLC0
    _ = _ := by rw [hε_def]

/-! ### Section 4: Box-sharpened Proposition 10.3(ii) with per-`a` intervals -/

set_option maxHeartbeats 1600000 in
/-- **Box-sharpened Proposition 10.3(ii)**: assuming `N - M_R ≤ u₁ a` for all `a ∈ Fam`
and `L^(-γ₀) * N ≤ M_R ≤ N`, saves `√(M₁ * M₂ * M_R)` in place of `N`. -/
theorem prop103_ii_per_a_interval_cut (hGRH : KcThm16.GRHHyp)
    (θ₂ ζ ϱ ι δ C E γ₀ : ℝ)
    (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hθ₂ζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (hι : 0 < ι) (hϱ1 : θ₂ + ι < ϱ) (hϱ2 : ϱ < 1 - θ₂)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 0 < C) (hE : 0 < E) (hFpos : 0 < E + 4 * C - 2 * ζ) (hγ₀ : 1 ≤ γ₀)
    (k : ℕ) (hk : 1 ≤ k)
    (hk1 : 2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ))
    (hk2 : (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ)) :
    ∃ B₀' K : ℝ, 2 ≤ B₀' ∧ 0 < K ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → Even N →
        let L := Real.log (N : ℝ)
        let z := Real.exp (L ^ ζ)
        ∀ (lam : ℕ → ℝ), KcThm16.Family N k lam B₀' θ₂ →
        ∀ (M₁ M₂ : ℕ), KcThm16.Ranges103 N δ γ₀ M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) →
        ∀ (M_R : ℕ), L ^ (-γ₀) * (N : ℝ) ≤ (M_R : ℝ) → M_R ≤ N →
        ∀ (β : ℕ → ℂ),
          (∀ n, β n ≠ 0 → M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ)) →
          (∀ n, ‖β n‖ ≤ L ^ C) →
        ∀ (s : ℕ → ℝ), (∀ a, |s a| ≤ 1) →
        ∀ (u₁ u₂ : ℕ → ℕ), (∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam),
            1 ≤ u₁ a ∧ u₁ a ≤ u₂ a ∧ u₂ a < N ∧ N - M_R ≤ u₁ a) →
        ∀ (c : ℕ → ℂ), (∀ q, ‖c q‖ ≤ 1) →
          let α₀ : ℕ → ℂ := fun m =>
            if M₁ < m ∧ m ≤ 2 * M₁ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ) then
              ((ArithmeticFunction.moebius m : ℤ) : ℂ)
            else 0
          let Λsum := ∑ i : Fin k, lam ((i : ℕ) + 1)
          ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
              α₀ m * β n * GextInt N k lam s u₁ u₂ c (m * n)‖ ≤
            K * (Λsum / Real.log 2 + 3) *
              Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) * L ^ (-E / 2) *
              (KcThm16.varsigma N c + L ^ (-1 : ℝ)) * Real.log L := by
  obtain ⟨A₀, A₁, B₀, K₁, hA₀, hA₁, hB₀2, _, hK₁, N₁, hN₁16, h103i⟩ :=
    prop103_i_complex_cut θ₂ ζ ι ϱ δ C E γ₀ k hθ₂ hθ₂' hθ₂ζ hζ1 hι hϱ1 hϱ2
      hδ hδ' hC hE hFpos hγ₀ hk hk1 hk2
  set B₀' : ℝ := max B₀ (6 * (A₁ + 4)) with hB₀'def
  have hB₀'2 : 2 ≤ B₀' := le_trans hB₀2 (le_max_left _ _)
  obtain ⟨N_P, hP_thm⟩ := hypP_of_grh hGRH A₀ A₁ θ₂ hA₀ hA₁ hθ₂'
  set Z : ℝ := E + 2 * C + 2 * γ₀ + 24 with hZdef
  have hZpos : 0 < Z := by rw [hZdef]; linarith
  have hM_ev := GoldbachCor110.small_twists_full hδ hδ' hA₀ hA₁ hZpos (hθ₂.trans hθ₂ζ) hζ1
  obtain ⟨N_M, hM_thm⟩ := eventually_atTop.mp hM_ev
  have hL_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_small : ∀ᶠ N : ℕ in atTop,
      Real.exp 20 ≤ Real.log (N : ℝ) ∧
      (2 : ℝ) ≤ (N : ℝ) ^ δ ∧
      2 * (Real.log (N : ℝ)) ^ θ₂ < (Real.log (N : ℝ)) ^ ζ ∧
      2 * ((2 * Z + 5) * Real.log (Real.log (N : ℝ))) * (30 : ℝ) ^ k *
        Real.exp (3 * (Real.log (N : ℝ)) ^ θ₂) * (Real.log (N : ℝ)) ^ C * Real.sqrt (N : ℝ) ≤
        (N : ℝ) * (Real.log (N : ℝ)) ^ (-γ₀ - 1 - E / 2 - 1) := by
    have hθζ_ev : ∀ᶠ N : ℕ in atTop, 2 * (Real.log (N : ℝ)) ^ θ₂ < (Real.log (N : ℝ)) ^ ζ := by
      have ht := ((tendsto_rpow_atTop (sub_pos.mpr hθ₂ζ)).comp hL_tend).eventually_gt_atTop (2 : ℝ)
      filter_upwards [hL_tend.eventually_gt_atTop 1, ht] with N hL1 hgt
      have hL0 : 0 < Real.log (N : ℝ) := by linarith
      have hmul := mul_lt_mul_of_pos_right hgt (Real.rpow_pos_of_pos hL0 θ₂)
      dsimp only [Function.comp] at hmul
      rwa [← Real.rpow_add hL0, sub_add_cancel] at hmul
    have hsqrt_ev : ∀ᶠ N : ℕ in atTop,
        2 * ((2 * Z + 5) * Real.log (Real.log (N : ℝ))) * (30 : ℝ) ^ k *
          Real.exp (3 * (Real.log (N : ℝ)) ^ θ₂) * (Real.log (N : ℝ)) ^ C * Real.sqrt (N : ℝ) ≤
          (N : ℝ) * (Real.log (N : ℝ)) ^ (-γ₀ - 1 - E / 2 - 1) := by
      have h1 := ((tendsto_rpow_atTop (sub_pos.mpr (by linarith : θ₂ < 1))).comp hL_tend).eventually_ge_atTop (12 : ℝ)
      set K_sq : ℝ := 2 * (2 * Z + 5) * (30 : ℝ) ^ k
      have hKsq : 0 < K_sq := by positivity
      have h2 := (isLittleO_log_rpow_rpow_atTop (C + γ₀ + E / 2 + 3) (by norm_num : (0 : ℝ) < 1 / 4)).bound
        (show (0 : ℝ) < 1 / K_sq by positivity)
      filter_upwards [eventually_ge_atTop 4, hL_tend.eventually_ge_atTop 2, h1,
        tendsto_natCast_atTop_atTop.eventually h2] with N hN hL2 h1' h2'
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      have h1'' : 3 * Real.log (N : ℝ) ^ θ₂ ≤ (1 / 4 : ℝ) * Real.log (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hLpos.le θ₂)
        dsimp only [Function.comp] at hmul
        rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hmul
        linarith
      have hexp : Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [Real.rpow_def_of_pos hNpos]; exact Real.exp_le_exp.mpr (by linarith)
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hLpos _), abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at h2'
      have hLA : K_sq * Real.log (N : ℝ) ^ (C + γ₀ + E / 2 + 3) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
        have := mul_le_mul_of_nonneg_left h2' hKsq.le
        calc _ ≤ K_sq * (1 / K_sq * (N : ℝ) ^ ((1 : ℝ) / 4)) := this
          _ = (N : ℝ) ^ ((1 : ℝ) / 4) := by field_simp [hKsq.ne']
      have hlogL_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hLpos]
      have hNsplit : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (N : ℝ) = (N : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
      have hEpos : 0 < Real.log (N : ℝ) ^ (γ₀ + E / 2 + 2) := Real.rpow_pos_of_pos hLpos _
      rw [show -γ₀ - 1 - E / 2 - 1 = -(γ₀ + E / 2 + 2) by ring, Real.rpow_neg hLpos.le,
        ← div_eq_mul_inv, le_div_iff₀ hEpos]
      have hLpow : Real.log (N : ℝ) * Real.log (N : ℝ) ^ C * Real.log (N : ℝ) ^ (γ₀ + E / 2 + 2) =
          Real.log (N : ℝ) ^ (C + γ₀ + E / 2 + 3) := by
        conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (Real.log (N : ℝ))]
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      calc 2 * ((2 * Z + 5) * Real.log (Real.log (N : ℝ))) * (30 : ℝ) ^ k *
              Real.exp (3 * Real.log (N : ℝ) ^ θ₂) * Real.log (N : ℝ) ^ C * Real.sqrt (N : ℝ) *
              Real.log (N : ℝ) ^ (γ₀ + E / 2 + 2)
          = Real.exp (3 * Real.log (N : ℝ) ^ θ₂) *
              (K_sq * (Real.log (Real.log (N : ℝ)) * Real.log (N : ℝ) ^ C *
                Real.log (N : ℝ) ^ (γ₀ + E / 2 + 2))) * Real.sqrt (N : ℝ) := by dsimp only [K_sq]; ring
        _ ≤ Real.exp (3 * Real.log (N : ℝ) ^ θ₂) *
              (K_sq * (Real.log (N : ℝ) * Real.log (N : ℝ) ^ C *
                Real.log (N : ℝ) ^ (γ₀ + E / 2 + 2))) * Real.sqrt (N : ℝ) := by gcongr
        _ = Real.exp (3 * Real.log (N : ℝ) ^ θ₂) *
              (K_sq * Real.log (N : ℝ) ^ (C + γ₀ + E / 2 + 3)) * Real.sqrt (N : ℝ) := by rw [hLpow]
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (N : ℝ) := by gcongr
        _ = (N : ℝ) := hNsplit
    filter_upwards [hL_tend.eventually_ge_atTop (Real.exp 20),
      KcThm16Lem25.ev_rpow_ge δ 2 hδ, hθζ_ev, hsqrt_ev] with N h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N_ev, hNev⟩ := eventually_atTop.mp hev_small
  set K : ℝ := max ((2 * Z + 4) * K₁) (6 * (2 * Z + 5) + 8 * (30 : ℝ) ^ k + 1) + 1 with hKdef
  refine ⟨B₀', K, hB₀'2, by positivity, max (max N₁ N_P) (max N_M N_ev),
    le_trans hN₁16 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro N hN _hEven L z lam hfam' M₁ M₂ hran M_R hMR_lo hMR_hi β hβs hβ s hs u₁ u₂ hu c hc α₀ Λsum
  have hN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNP : N_P ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNM : N_M ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNe : N_ev ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN16 : 16 ≤ N := le_trans hN₁16 hN₁
  obtain ⟨hLexp20, h2Nδ, h2Lθ_lt, hsqrt_small⟩ := hNev N hNe
  have hL_ge_1296 : (1296 : ℝ) ≤ L := le_trans MinRed.exp_twenty_ge hLexp20
  have hL4 : 4 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hlogL1 : 1 ≤ Real.log L := by
    have h1 : Real.exp 1 ≤ L := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hL0).mpr h1
  have hlogL0 : 0 < Real.log L := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hvs0 : 0 ≤ KcThm16.varsigma N c := varsigma_nonneg (by omega) c hc
  have hΛge1 : 1 ≤ Λsum / Real.log 2 + 3 := by
    have h1 : 0 ≤ Λsum := Finset.sum_nonneg fun i _ =>
      le_trans (MinRed.lam_one_pos hfam' (by linarith) (by omega)).le
        (MinRed.lam_one_le hfam' (by linarith) (by omega) ((i : ℕ) + 1) (by omega) i.isLt)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 ≤ Λsum / Real.log 2 := div_nonneg h1 h2.le
    linarith
  have hfam : KcThm16.Family N k lam B₀ θ₂ := family_mono (le_max_left _ _) (by omega) hfam'
  have hlam1_P : 6 * (A₁ + 4) * Real.log L ≤ lam 1 :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogL0.le) hfam'.1
  have hlam1_hi : lam 1 ≤ L ^ θ₂ :=
    le_trans (MinRed.lam_one_le hfam' (by linarith) (by omega) k hk le_rfl) hfam'.2.1
  have hPhyp : KcThm16.HypP N A₀ A₁ (lam 1) := hP_thm N hNP (by omega) (lam 1) hlam1_P hlam1_hi
  obtain ⟨ha_props, hcard_Fam, hsum_inv, hV_lo, _⟩ :=
    KcThm16.TypeI.family_basic_bounds hk hB₀'2 hθ₂ hθ₂' (by omega) hLexp20 hfam'
  have hVpos : 0 < KcThm16.Vmass N k lam := lt_of_lt_of_le (by positivity) hV_lo
  have hinvV : (KcThm16.Vmass N k lam)⁻¹ ≤ (30 : ℝ) ^ k := by
    have h1 : (1 / 30 : ℝ) ^ k = ((30 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
    rw [h1] at hV_lo
    exact inv_le_of_inv_le₀ (by positivity) hV_lo
  have hM₁2 : 2 ≤ M₁ := by exact_mod_cast le_trans h2Nδ hran.1
  have hM₂2 : 2 ≤ M₂ := by exact_mod_cast le_trans h2Nδ hran.2.1
  have hMN : M₁ * M₂ ≤ N := by exact_mod_cast hran.2.2.2.1
  have hM₁N : M₁ ≤ N := le_trans (Nat.le_mul_of_pos_right M₁ (by omega)) hMN
  -- Lower bound on √(M₁ M₂ M_R) ≥ N * L^(-γ₀ - 1)
  have hsqrt_M_lo : (N : ℝ) * L ^ (-γ₀ - 1) ≤ Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h1 : (N : ℝ) * L ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) := hran.2.2.1
    have h2 : (N : ℝ) * L ^ (-γ₀ - 1) ≤ (M_R : ℝ) := by
      have hpow : L ^ (-γ₀ - 1) ≤ L ^ (-γ₀) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      calc (N : ℝ) * L ^ (-γ₀ - 1) ≤ (N : ℝ) * L ^ (-γ₀) :=
            mul_le_mul_of_nonneg_left hpow hNpos.le
        _ = L ^ (-γ₀) * (N : ℝ) := mul_comm _ _
        _ ≤ (M_R : ℝ) := hMR_lo
    calc ((N : ℝ) * L ^ (-γ₀ - 1)) ^ 2
        = ((N : ℝ) * L ^ (-γ₀ - 1)) * ((N : ℝ) * L ^ (-γ₀ - 1)) := sq _
      _ ≤ ((M₁ : ℝ) * (M₂ : ℝ)) * (M_R : ℝ) := mul_le_mul h1 h2 (by positivity) (by positivity)
  set Fam := (Finset.Icc 1 N).filter (KcThm16.InA N k lam) with hFam_def
  set J : ℕ := Nat.log 2 N + 1 with hJdef
  have hA_J : ∀ a ∈ Fam, 2 ≤ a ∧ a ≤ 2 ^ J := by
    intro a ha
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have hInA := (Finset.mem_filter.mp ha).2
    refine ⟨?_, haI.2.trans (hJdef ▸ (Nat.lt_pow_succ_log_self (by norm_num) N).le)⟩
    by_contra hlt
    have ha1 : a = 1 := by omega
    have := hInA.2.1
    rw [ha1, Nat.primeFactors_one, Finset.card_empty] at this; omega
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (KcThm16.markSet N k lam i) (KcThm16.markSet N k lam j) :=
    fun i j hij => MinRed.markSet_disjoint hfam' (by linarith) (by omega) hij
  have ha_pf_lt_z : ∀ a ∈ Fam, ∀ p ∈ a.primeFactors, (p : ℝ) < z := by
    intro a ha p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨f, hf, heq⟩ := (MinRed.inA_iff_prod hdisj a).mp (Finset.mem_filter.mp ha).2
    rw [heq] at hdvd
    have hpdvd_ex : ∃ i ∈ (Finset.univ : Finset (Fin k)), p ∣ f i := by
      have hgen : ∀ (s : Finset (Fin k)), p ∣ ∏ i ∈ s, f i → ∃ i ∈ s, p ∣ f i := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          intro h1; simp only [Finset.prod_empty] at h1
          exact absurd (Nat.dvd_one.mp h1) hpr.ne_one
        | cons x s hx ih =>
          intro h2; rw [Finset.prod_cons] at h2
          rcases hpr.dvd_mul.mp h2 with hpx | hps
          · exact ⟨x, Finset.mem_cons_self x s, hpx⟩
          · obtain ⟨i, hi, hpi⟩ := ih hps
            exact ⟨i, Finset.mem_cons.mpr (Or.inr hi), hpi⟩
      exact hgen Finset.univ hdvd
    obtain ⟨i, _, hpf⟩ := hpdvd_ex
    have hfi := MinRed.mem_markSet.mp (hf i)
    have hpeq : p = f i := (Nat.prime_dvd_prime_iff_eq hpr hfi.2.1).mp hpf
    rw [hpeq]
    have hlam_i : lam ((i : ℕ) + 1) ≤ L ^ θ₂ :=
      (MinRed.lam_mono hfam' (by linarith) (by omega) ((i : ℕ) + 1) k (by omega) i.isLt le_rfl).trans
        hfam'.2.1
    calc (f i : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) := hfi.2.2.2.2
      _ ≤ Real.exp (2 * L ^ θ₂) := Real.exp_le_exp.mpr (by linarith)
      _ < Real.exp (L ^ ζ) := Real.exp_lt_exp.mpr h2Lθ_lt
  have hcop_of_rough : ∀ a ∈ Fam, ∀ x : ℕ, 1 ≤ x → (∀ p ∈ x.primeFactors, z < (p : ℝ)) → Nat.Coprime x a := by
    intro a ha x hx1 hx
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hpr, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpx : p ∣ x := dvd_trans hpdvd (Nat.gcd_dvd_left x a)
    have hpa : p ∣ a := dvd_trans hpdvd (Nat.gcd_dvd_right x a)
    have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1; omega
    have h1 := hx p (Nat.mem_primeFactors.mpr ⟨hpr, hpx, by omega⟩)
    have h2 := ha_pf_lt_z a ha p (Nat.mem_primeFactors.mpr ⟨hpr, hpa, ha0⟩)
    linarith
  have hcop_α : ∀ a ∈ Fam, ∀ m, α₀ m ≠ 0 → Nat.Coprime m a := by
    intro a ha m hm
    have hcond : M₁ < m ∧ m ≤ 2 * M₁ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ) := by
      by_contra hnot; exact hm (ite_eq_right hnot)
    exact hcop_of_rough a ha m (by omega) hcond.2.2.2
  have hcop_β : ∀ a ∈ Fam, ∀ n, β n ≠ 0 → Nat.Coprime n a := by
    intro a ha n hn
    have hcond := hβs n hn
    exact hcop_of_rough a ha n (by omega) hcond.2.2.2
  set T : ℝ := L ^ Z with hTdef
  have hT4 : 4 ≤ T := by
    have h1 : L ^ (1 : ℝ) ≤ T := Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hZdef]; linarith)
    rw [Real.rpow_one] at h1; linarith
  have hT0 : 0 < T := by linarith
  have hEnv_int : ∫ t in (-T)..T, perronEnv L t ≤ (2 * Z + 4) * Real.log L := by
    have h1 := integral_perronEnv_le hL4 hT4
    have hlogT : Real.log T = Z * Real.log L := Real.log_rpow hL0 Z
    linarith
  have hKint_per : ∀ a ∈ Fam,
      ∫ t in (-T)..T, ‖KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t‖ ≤
        (2 * Z + 4) * Real.log L := by
    intro a ha
    obtain ⟨hu1, hu12, hu2, _⟩ := hu a ha
    have hαp : 0 < (u₁ a : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ u₁ a := by exact_mod_cast hu1
      linarith
    have hαβ : (u₁ a : ℝ) - 1 / 2 ≤ (u₂ a : ℝ) + 1 / 2 := by
      have : (u₁ a : ℝ) ≤ u₂ a := by exact_mod_cast hu12
      linarith
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T ≤ T)
      ((KcThm16Perron.continuous_perronKernel hαp hαβ).norm.intervalIntegrable (μ := volume) (-T) T)
      ((continuous_perronEnv hL0).intervalIntegrable (μ := volume) (-T) T)
      (fun t _ => norm_perronKernel_le_perronEnv (by omega) hu1 hu12 hu2 t)
    exact hmono.trans hEnv_int
  set Iy : ℕ → ℕ → ℂ := fun a v => ∫ t in (-T)..T,
    KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
      ((v : ℝ) : ℂ) ^ (I * (t : ℂ)) with hIy_def
  set W : ℕ → ℕ → ℝ := fun a q => cutWeight M_R J a q with hWdef
  have hW_abs : ∀ a ∈ Fam, ∀ q, |W a q| ≤ 1 := fun a ha q => by
    have hb := cutWeight_bounds (M_R := M_R) (q := q) (hA_J a ha).1 (hA_J a ha).2
    rw [hWdef, abs_of_nonneg hb.1]; exact hb.2
  set MainSum : ℂ := ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
    if m * n < N then
      α₀ m * β n * (1 / (KcThm16.Vmass N k lam : ℂ)) *
        ∑ a ∈ Fam.filter (fun a => a ∣ (N - m * n)),
          ((s a : ℝ) : ℂ) * c ((N - m * n) / a) * ((W a ((N - m * n) / a) : ℝ) : ℂ) * Iy a (m * n)
    else 0
  set ErrSum : ℂ := ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
    if m * n < N then
      α₀ m * β n * (1 / (KcThm16.Vmass N k lam : ℂ)) *
        ∑ a ∈ Fam.filter (fun a => a ∣ (N - m * n)),
          ((s a : ℝ) : ℂ) * c ((N - m * n) / a) * ((W a ((N - m * n) / a) : ℝ) : ℂ) *
            (Iy a (m * n) - (if u₁ a ≤ m * n ∧ m * n ≤ u₂ a then (1 : ℂ) else 0))
    else 0
  have hdecomp : ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        α₀ m * β n * GextInt N k lam s u₁ u₂ c (m * n) = MainSum - ErrSum := by
    dsimp only [MainSum, ErrSum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold GextInt
    by_cases hlt : m * n < N
    · rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_left hlt, ← mul_sub, ← Finset.sum_sub_distrib]
      have hfilt : (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ (N - m * n)) =
          Fam.filter (fun a => a ∣ (N - m * n)) := by
        ext a; simp only [Fam, Finset.mem_filter]; tauto
      rw [hfilt, ← mul_assoc]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      have haFam : a ∈ Fam := (Finset.mem_filter.mp ha).1
      have hdvd : a ∣ (N - m * n) := (Finset.mem_filter.mp ha).2
      by_cases hrange : u₁ a ≤ m * n ∧ m * n ≤ u₂ a
      · have hu_mr := (hu a haFam).2.2.2
        have haq_le : a * ((N - m * n) / a) ≤ M_R := by
          rw [Nat.mul_div_cancel' hdvd]; omega
        have hW1 : W a ((N - m * n) / a) = 1 :=
          cutWeight_eq_one_of_mul_le (hA_J a haFam).1 (hA_J a haFam).2 haq_le
        rw [ite_eq_left hrange, ite_eq_left hrange, hW1, Complex.ofReal_one]; ring
      · rw [ite_eq_right hrange, ite_eq_right hrange]; ring
    · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right hlt, mul_zero, sub_self]
  let h_t : ℝ → ℕ → ℂ := fun t a =>
    if a ∈ Fam then
      ((s a : ℝ) : ℂ) * KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t /
        ((perronEnv L t : ℝ) : ℂ)
    else 0
  have h_t_norm : ∀ t a, ‖h_t t a‖ ≤ 1 := by
    intro t a; dsimp only [h_t]
    split_ifs with ha
    · obtain ⟨hu1, hu12, hu2, _⟩ := hu a ha
      have hEp : 0 < perronEnv L t := perronEnv_pos hL0 t
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hEp.le, div_le_one hEp]
      calc |s a| * ‖KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t‖
          ≤ 1 * perronEnv L t :=
            mul_le_mul (hs a) (norm_perronKernel_le_perronEnv (by omega) hu1 hu12 hu2 t)
              (norm_nonneg _) zero_le_one
        _ = perronEnv L t := one_mul _
    · rw [norm_zero]; exact zero_le_one
  have hMain_swap : MainSum = ∫ t in (-T)..T, ((perronEnv L t : ℝ) : ℂ) *
      ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        (α₀ m * (m : ℂ) ^ (I * (t : ℂ))) * (β n * (n : ℂ) ^ (I * (t : ℂ))) *
          GextHCut N k M_R lam (h_t t) c J ((N : ℤ) - (m : ℤ) * (n : ℤ)) := by
    have hpt_t : ∀ t : ℝ, ((perronEnv L t : ℝ) : ℂ) *
        (∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
          (α₀ m * (m : ℂ) ^ (I * (t : ℂ))) * (β n * (n : ℂ) ^ (I * (t : ℂ))) *
            GextHCut N k M_R lam (h_t t) c J ((N : ℤ) - (m : ℤ) * (n : ℤ))) =
        ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
          if m * n < N then
            ∑ a ∈ Fam.filter (fun a => a ∣ (N - m * n)),
              (α₀ m * β n * (1 / (KcThm16.Vmass N k lam : ℂ)) *
                ((s a : ℝ) : ℂ) * c ((N - m * n) / a) * ((W a ((N - m * n) / a) : ℝ) : ℂ)) *
                (KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
                  (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ)))
          else 0 := by
      intro t
      have hEpC : ((perronEnv L t : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (perronEnv_pos hL0 t).ne'
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
      rw [gextHCut_eq_cutWeight N k M_R lam (h_t t) c J hMR_hi m n]
      by_cases hlt : m * n < N
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have haFam : a ∈ Fam := (Finset.mem_filter.mp ha).1
        dsimp only [h_t, W]
        rw [ite_eq_left haFam, Complex.ofReal_natCast, Nat.cast_mul,
          Complex.natCast_mul_natCast_cpow]
        field_simp [hEpC]
      · rw [ite_eq_right hlt, ite_eq_right hlt, mul_zero, mul_zero]
    simp_rw [hpt_t]
    have hint_a : ∀ a ∈ Fam, ∀ y : ℕ, 1 ≤ y → IntervalIntegrable
        (fun t : ℝ => KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
          ((y : ℝ) : ℂ) ^ (I * (t : ℂ))) volume (-T) T := by
      intro a ha y hy
      obtain ⟨hu1, hu12, _, _⟩ := hu a ha
      have hαp : 0 < (u₁ a : ℝ) - 1 / 2 := by
        have : (1 : ℝ) ≤ u₁ a := by exact_mod_cast hu1
        linarith
      have hαβ : (u₁ a : ℝ) - 1 / 2 ≤ (u₂ a : ℝ) + 1 / 2 := by
        have : (u₁ a : ℝ) ≤ u₂ a := by exact_mod_cast hu12
        linarith
      apply Continuous.intervalIntegrable
      simp only [Complex.ofReal_natCast]
      exact (KcThm16Perron.continuous_perronKernel hαp hαβ).mul (cont_cpow_nat y hy)
    have hint_mn : ∀ m ∈ Finset.Ioc M₁ (2 * M₁), ∀ n ∈ Finset.Ioc M₂ (2 * M₂),
        IntervalIntegrable (fun t : ℝ =>
          if m * n < N then
            ∑ a ∈ Fam.filter (fun a => a ∣ (N - m * n)),
              (α₀ m * β n * (1 / (KcThm16.Vmass N k lam : ℂ)) *
                ((s a : ℝ) : ℂ) * c ((N - m * n) / a) * ((W a ((N - m * n) / a) : ℝ) : ℂ)) *
                (KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
                  (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ)))
          else 0) volume (-T) T := by
      intro m hm n hn
      by_cases hlt : m * n < N
      · simp only [ite_eq_left hlt]
        have hmn1 : 1 ≤ m * n :=
          Nat.mul_pos (by have := (Finset.mem_Ioc.mp hm).1; omega)
            (by have := (Finset.mem_Ioc.mp hn).1; omega)
        have := IntervalIntegrable.sum (μ := volume) (a := -T) (b := T)
          (Fam.filter (fun a => a ∣ (N - m * n)))
          (f := fun a t => (α₀ m * β n * (1 / (KcThm16.Vmass N k lam : ℂ)) *
              ((s a : ℝ) : ℂ) * c ((N - m * n) / a) * ((W a ((N - m * n) / a) : ℝ) : ℂ)) *
            (KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
              (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ))))
          (fun a ha => (hint_a a (Finset.mem_filter.mp ha).1 (m * n) hmn1).const_mul _)
        convert this using 1; ext t; simp [Finset.sum_apply]
      · simp only [ite_eq_right hlt]; exact intervalIntegrable_const
    rw [intervalIntegral.integral_finsetSum]
    · dsimp only [MainSum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [intervalIntegral.integral_finsetSum (fun n hn => hint_mn m hm n hn)]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hlt : m * n < N
      · simp only [ite_eq_left hlt]
        have hmn1 : 1 ≤ m * n :=
          Nat.mul_pos (by have := (Finset.mem_Ioc.mp hm).1; omega)
            (by have := (Finset.mem_Ioc.mp hn).1; omega)
        rw [intervalIntegral.integral_finsetSum (fun a ha =>
          (hint_a a (Finset.mem_filter.mp ha).1 (m * n) hmn1).const_mul _)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [intervalIntegral.integral_const_mul]; dsimp only [Iy]; ring
      · simp only [ite_eq_right hlt, intervalIntegral.integral_zero]
    · intro m hm
      have := IntervalIntegrable.sum (μ := volume) (a := -T) (b := T)
        (Finset.Ioc M₂ (2 * M₂))
        (f := fun n t => if m * n < N then
            ∑ a ∈ Fam.filter (fun a => a ∣ (N - m * n)),
              (α₀ m * β n * (1 / (KcThm16.Vmass N k lam : ℂ)) *
                ((s a : ℝ) : ℂ) * c ((N - m * n) / a) * ((W a ((N - m * n) / a) : ℝ) : ℂ)) *
                (KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
                  (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ)))
          else 0)
        (fun n hn => hint_mn m hm n hn)
      convert this using 1; ext t; simp [Finset.sum_apply]
  set B_main : ℝ := K₁ * (Λsum / Real.log 2 + 3) *
    Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
    L ^ (-E / 2) * KcThm16.varsigma N c with hBmaindef
  have hBmain0 : 0 ≤ B_main := by rw [hBmaindef]; positivity
  have htwist_bd : ∀ t : ℝ, |t| ≤ T →
      ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
          (α₀ m * (m : ℂ) ^ (I * (t : ℂ))) * (β n * (n : ℂ) ^ (I * (t : ℂ))) *
            GextHCut N k M_R lam (h_t t) c J ((N : ℤ) - (m : ℤ) * (n : ℤ))‖ ≤ B_main := by
    intro t ht
    set α_t : ℕ → ℂ := fun m => α₀ m * (m : ℂ) ^ (I * (t : ℂ)) with hαtdef
    set β_t : ℕ → ℂ := fun n => β n * (n : ℂ) ^ (I * (t : ℂ)) with hβtdef
    have hLC1 : 1 ≤ L ^ C := Real.one_le_rpow hL1 hC.le
    have hco : KcThm16.CoeffsRough N C ζ M₁ (2 * M₁) M₂ (2 * M₂) α_t β_t := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m; dsimp only [α_t, α₀]
        split_ifs with hcond
        · rw [norm_mul, norm_cpow_It (by omega) t, mul_one, Complex.norm_intCast]
          exact le_trans (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one) hLC1
        · rw [zero_mul, norm_zero]; exact le_trans zero_le_one hLC1
      · intro n; dsimp only [β_t]
        by_cases hn0 : n = 0
        · subst hn0
          have hβ0 : β 0 = 0 := by by_contra hne; have := (hβs 0 hne).1; omega
          rw [hβ0, zero_mul, norm_zero]; exact le_trans zero_le_one hLC1
        · rw [norm_mul, norm_cpow_It (Nat.pos_of_ne_zero hn0) t, mul_one]; exact hβ n
      · intro m hnot; dsimp only [α_t, α₀]
        have hnot' : ¬ (M₁ < m ∧ m ≤ 2 * M₁ ∧ Nat.Coprime m N ∧
            ∀ p ∈ m.primeFactors, z < (p : ℝ)) := by
          rintro ⟨h1, h2, hcop, hrough⟩
          exact hnot ⟨h1, h2, (rough_iff (by omega)).mpr hrough, hcop⟩
        rw [ite_eq_right hnot', zero_mul]
      · intro n hnot; dsimp only [β_t]
        have hβ0 : β n = 0 := by
          by_contra hne
          obtain ⟨h1, h2, hcop, hrough⟩ := hβs n hne
          exact hnot ⟨h1, h2, (rough_iff (by omega)).mpr hrough, hcop⟩
        rw [hβ0, zero_mul]
    have hαt_eq : α_t = GoldbachPowers113.roughMobiusCoeff N M₁ M₁ (2 * M₁) z 0 t := by
      ext m; dsimp only [α_t, α₀]; unfold GoldbachPowers113.roughMobiusCoeff
      split_ifs with hcond
      · simp only [Complex.ofReal_zero, Complex.cpow_zero, one_mul, neg_zero, zero_add]
        congr 1; congr 1; ring
      · rw [zero_mul]
    have hMcond : GoldbachCor110.CondMFull N A₀ A₁ M₁ α_t := by
      rw [hαt_eq]
      exact hM_thm N hNM M₁ M₁ (2 * M₁) hran.1 (by exact_mod_cast hM₁N) le_rfl le_rfl
        t 0 ht le_rfl zero_le_one
    exact h103i N hN₁ lam hfam M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) hran M_R hMR_lo hMR_hi
      α_t β_t hco hMcond hPhyp (h_t t) (h_t_norm t) c hc
  have hmain_bd : ‖MainSum‖ ≤ (2 * Z + 4) * Real.log L * B_main := by
    rw [hMain_swap]
    calc ‖∫ t in (-T)..T, ((perronEnv L t : ℝ) : ℂ) * _‖
        ≤ ∫ t in (-T)..T, perronEnv L t * B_main := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
            (((continuous_perronEnv hL0).mul continuous_const).intervalIntegrable _ _)
          refine Filter.Eventually.of_forall fun t ht => ?_
          have hta : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (perronEnv_pos hL0 t).le]
          exact mul_le_mul_of_nonneg_left (htwist_bd t hta) (perronEnv_pos hL0 t).le
      _ = (∫ t in (-T)..T, perronEnv L t) * B_main := intervalIntegral.integral_mul_const _ _
      _ ≤ ((2 * Z + 4) * Real.log L) * B_main := mul_le_mul_of_nonneg_right hEnv_int hBmain0
  have hα0_le : ∀ m, ‖α₀ m‖ ≤ 1 := by
    intro m; dsimp only [α₀]; split_ifs
    · rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    · simp
  have herr_raw := perron_error_per_a_W_le (M₁ := M₁) (M₂ := M₂) (W := W) hN16 (by omega)
    (by omega) hMN hT4 hVpos hinvV hsum_inv hα0_le hβ hc hs hW_abs
    (fun a ha => ⟨(hu a ha).1, (hu a ha).2.1, (hu a ha).2.2.1⟩)
    hcop_α hcop_β hKint_per (by positivity)
  have herr_bd : ‖ErrSum‖ ≤
      (6 * (2 * Z + 5) + 8 * (30 : ℝ) ^ k + 1) * (Λsum / Real.log 2 + 3) *
        Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
        L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by
    refine herr_raw.trans ?_
    have hK1 : (2 * Z + 4) * Real.log L + 1 ≤ (2 * Z + 5) * Real.log L := by linarith
    have hpow1 : L ^ C * T ^ (-(1 : ℝ) / 2) ≤ L ^ (-γ₀ - 1) * (L ^ (-E / 2) * L ^ (-1 : ℝ)) := by
      rw [hTdef, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hZdef]; linarith)
    have hpow2 : L ^ C * (L ^ 3 * T ^ (-(1 : ℝ) / 2)) ≤ L ^ (-γ₀ - 1) * (L ^ (-E / 2) * L ^ (-1 : ℝ)) := by
      rw [hTdef, ← Real.rpow_mul hL0.le, ← Real.rpow_natCast L 3,
        ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hZdef]; push_cast; linarith)
    have hterm1 : L ^ C * (6 * ((2 * Z + 4) * Real.log L + 1) * (N : ℝ) * T ^ (-(1 : ℝ) / 2)) ≤
        6 * (2 * Z + 5) * Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
          L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by
      calc _ = 6 * ((2 * Z + 4) * Real.log L + 1) * (N : ℝ) * (L ^ C * T ^ (-(1 : ℝ) / 2)) := by ring
        _ ≤ 6 * ((2 * Z + 5) * Real.log L) * (N : ℝ) * (L ^ (-γ₀ - 1) * (L ^ (-E / 2) * L ^ (-1 : ℝ))) := by gcongr
        _ = 6 * (2 * Z + 5) * ((N : ℝ) * L ^ (-γ₀ - 1)) * (L ^ (-E / 2) * L ^ (-1 : ℝ)) * Real.log L := by ring
        _ ≤ 6 * (2 * Z + 5) * Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
              (L ^ (-E / 2) * L ^ (-1 : ℝ)) * Real.log L := by gcongr
        _ = _ := by ring
    have hterm2 : L ^ C * (2 * ((2 * Z + 4) * Real.log L + 1) * (30 : ℝ) ^ k *
          (Fam.card : ℝ) * Real.sqrt (N : ℝ)) ≤
        1 * Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
          L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by
      have hE1 : L ^ (-γ₀ - 1 - E / 2 - 1) = L ^ (-γ₀ - 1) * (L ^ (-E / 2) * L ^ (-1 : ℝ)) := by
        rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1; ring
      calc _ ≤ 2 * ((2 * Z + 5) * Real.log L) * (30 : ℝ) ^ k *
              Real.exp (3 * L ^ θ₂) * L ^ C * Real.sqrt (N : ℝ) := by
            have : L ^ C * (2 * ((2 * Z + 4) * Real.log L + 1) * (30 : ℝ) ^ k *
                (Fam.card : ℝ) * Real.sqrt (N : ℝ)) =
                2 * ((2 * Z + 4) * Real.log L + 1) * (30 : ℝ) ^ k *
                (Fam.card : ℝ) * L ^ C * Real.sqrt (N : ℝ) := by ring
            rw [this]; gcongr
        _ ≤ (N : ℝ) * L ^ (-γ₀ - 1 - E / 2 - 1) := hsqrt_small
        _ = ((N : ℝ) * L ^ (-γ₀ - 1)) * (L ^ (-E / 2) * L ^ (-1 : ℝ)) := by rw [hE1]; ring
        _ ≤ Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) * (L ^ (-E / 2) * L ^ (-1 : ℝ)) := by gcongr
        _ ≤ Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) * (L ^ (-E / 2) * L ^ (-1 : ℝ)) * Real.log L :=
            le_mul_of_one_le_right (by positivity) hlogL1
        _ = _ := by ring
    have hterm3 : L ^ C * (8 * (30 : ℝ) ^ k * (N : ℝ) * L ^ 3 * T ^ (-(1 : ℝ) / 2)) ≤
        8 * (30 : ℝ) ^ k * Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
          L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by
      calc _ = 8 * (30 : ℝ) ^ k * (N : ℝ) * (L ^ C * (L ^ 3 * T ^ (-(1 : ℝ) / 2))) := by ring
        _ ≤ 8 * (30 : ℝ) ^ k * (N : ℝ) * (L ^ (-γ₀ - 1) * (L ^ (-E / 2) * L ^ (-1 : ℝ))) := by gcongr
        _ = 8 * (30 : ℝ) ^ k * ((N : ℝ) * L ^ (-γ₀ - 1)) * (L ^ (-E / 2) * L ^ (-1 : ℝ)) := by ring
        _ ≤ 8 * (30 : ℝ) ^ k * Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
              (L ^ (-E / 2) * L ^ (-1 : ℝ)) := by gcongr
        _ ≤ 8 * (30 : ℝ) ^ k * Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
              (L ^ (-E / 2) * L ^ (-1 : ℝ)) * Real.log L :=
            le_mul_of_one_le_right (by positivity) hlogL1
        _ = _ := by ring
    have hsum3 : L ^ C * (6 * ((2 * Z + 4) * Real.log L + 1) * (N : ℝ) * T ^ (-(1 : ℝ) / 2) +
          2 * ((2 * Z + 4) * Real.log L + 1) * (30 : ℝ) ^ k * (Fam.card : ℝ) * Real.sqrt (N : ℝ) +
          8 * (30 : ℝ) ^ k * (N : ℝ) * L ^ 3 * T ^ (-(1 : ℝ) / 2)) ≤
        (6 * (2 * Z + 5) + 8 * (30 : ℝ) ^ k + 1) * 1 *
          Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
          L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by
      rw [mul_add, mul_add]; linarith
    refine hsum3.trans ?_
    gcongr
  rw [hdecomp]
  have hK1_le : (2 * Z + 4) * K₁ ≤ K := le_trans (le_max_left _ _) (by rw [hKdef]; linarith)
  have hK2_le : 6 * (2 * Z + 5) + 8 * (30 : ℝ) ^ k + 1 ≤ K :=
    le_trans (le_max_right _ _) (by rw [hKdef]; linarith)
  calc ‖MainSum - ErrSum‖
      ≤ ‖MainSum‖ + ‖ErrSum‖ := norm_sub_le _ _
    _ ≤ (2 * Z + 4) * Real.log L * B_main +
          (6 * (2 * Z + 5) + 8 * (30 : ℝ) ^ k + 1) * (Λsum / Real.log 2 + 3) *
            Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
            L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := add_le_add hmain_bd herr_bd
    _ = ((2 * Z + 4) * K₁) * (Λsum / Real.log 2 + 3) *
          Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
          L ^ (-E / 2) * KcThm16.varsigma N c * Real.log L +
        (6 * (2 * Z + 5) + 8 * (30 : ℝ) ^ k + 1) * (Λsum / Real.log 2 + 3) *
          Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
          L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by rw [hBmaindef]; ring
    _ ≤ K * (Λsum / Real.log 2 + 3) * Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
          L ^ (-E / 2) * KcThm16.varsigma N c * Real.log L +
        K * (Λsum / Real.log 2 + 3) * Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
          L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by gcongr
    _ = K * (Λsum / Real.log 2 + 3) * Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ) * (M_R : ℝ)) *
          L ^ (-E / 2) * (KcThm16.varsigma N c + L ^ (-1 : ℝ)) * Real.log L := by ring

end KcThm111
