import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110W
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A1
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A2U
import Conjectures.Goldbach.KcOmegaSatheShift.TailTyp
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A2LAux

/-!
# Step 4 of Proposition 11.10 (`BlkA2L`): lower bound for `Mfun`
-/

namespace KcSatheShift

noncomputable section

open Finset Filter
open scoped BigOperators Classical

namespace KOA2LFull

open KOA2U Tail KOA2L

lemma exp_third_bound {z : ℝ} (hz : 0 ≤ z) :
    (z + 2) * (Real.exp (-z) + Real.exp (-(z + 2))) ≤ 4 * Real.exp (-z / 3) := by
  have h1 : Real.exp (-(z + 2)) ≤ Real.exp (-z) := Real.exp_le_exp.mpr (by linarith)
  have h2 : z + 2 ≤ 2 * Real.exp (2 * z / 3) := by
    have := Real.add_one_le_exp (2 * z / 3)
    linarith
  have h3 : (z + 2) * Real.exp (-z) ≤ 2 * Real.exp (-z / 3) := by
    have hmul : Real.exp (2 * z / 3) * Real.exp (-z) = Real.exp (-z / 3) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (z + 2) * Real.exp (-z) ≤ (2 * Real.exp (2 * z / 3)) * Real.exp (-z) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 2 * (Real.exp (2 * z / 3) * Real.exp (-z)) := by ring
      _ = 2 * Real.exp (-z / 3) := by rw [hmul]
  have hz2 : 0 ≤ z + 2 := by linarith
  have h4 : (z + 2) * (Real.exp (-z) + Real.exp (-(z + 2))) ≤ 2 * ((z + 2) * Real.exp (-z)) := by
    nlinarith
  linarith

lemma ev_log_pow_le_rpow (κ lam ε : ℝ) (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      6 * Real.log (x : ℝ) ^ (κ + 2) ≤ (ε / 2) * (x : ℝ) ^ lam := by
  have hlo := isLittleO_log_rpow_rpow_atTop (κ + 2) hlam
  have hb := hlo.bound (show (0 : ℝ) < ε / 12 by positivity)
  have hev : ∀ᶠ t : ℝ in atTop, 6 * Real.log t ^ (κ + 2) ≤ (ε / 2) * t ^ lam := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hb] with t ht1 hbt
    have ht0 : 0 < t := by linarith
    have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hr1 : 0 ≤ Real.log t ^ (κ + 2) := Real.rpow_nonneg hlog0 _
    have hr2 : 0 ≤ t ^ lam := Real.rpow_nonneg ht0.le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr1, abs_of_nonneg hr2] at hbt
    linarith
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev)
  exact ⟨x0, fun x hx => hx0 x hx⟩

lemma ev_log_log_le_sqrt_log (C : ℝ) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      C * Real.log (Real.log (x : ℝ)) + 2 ≤ Real.log (x : ℝ) ^ ((1 : ℝ) / 2) := by
  have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)
  have hb := hlo.bound (show (0 : ℝ) < 1 / (2 * (|C| + 1)) by positivity)
  have h4 := (tendsto_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)).eventually
    (eventually_ge_atTop (4 : ℝ))
  have hev : ∀ᶠ L : ℝ in atTop, C * Real.log L + 2 ≤ L ^ ((1 : ℝ) / 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hb, h4] with L hL1 hbL h4L
    have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
    have hsq0 : 0 ≤ L ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hsq0] at hbL
    have hC1 : C * Real.log L ≤ (|C| + 1) * Real.log L :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hlog0
    have hC2 : (|C| + 1) * Real.log L ≤ (|C| + 1) * (1 / (2 * (|C| + 1)) * L ^ ((1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hbL (by positivity)
    have hC3 : (|C| + 1) * (1 / (2 * (|C| + 1)) * L ^ ((1 : ℝ) / 2)) = L ^ ((1 : ℝ) / 2) / 2 := by
      field_simp
    linarith
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp (hlog.eventually hev)
  exact ⟨x0, fun x hx => hx0 x hx⟩

lemma ev_rpow_ge (c lam : ℝ) (hlam : 0 < lam) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → c ≤ (x : ℝ) ^ lam := by
  have ht := (tendsto_rpow_atTop hlam).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop c))
  exact ⟨x0, fun x hx => hx0 x hx⟩

lemma ev_sqrt_log_ge (c : ℝ) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → c ≤ Real.log (x : ℝ) ^ ((1 : ℝ) / 2) := by
  have ht := ((tendsto_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)).comp
    Real.tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop c))
  exact ⟨x0, fun x hx => hx0 x hx⟩

end KOA2LFull

open KOA2U Tail KOA2L KOA2LFull

/-! ## Main theorem: `BlkA2L` -/

set_option maxHeartbeats 1200000 in
theorem blkA2L_proof : BlkA2L := by
  intro b hb flat R hR hRC k hk
  obtain ⟨Ky, hKy, γR, hγR, xy, hY⟩ := ysum_bounds b hb R hR
  set γ0 : ℝ := 1 / (40 * (k : ℝ)) with hγ0def
  have hγ0_pos : 0 < γ0 := by positivity
  set γ : ℝ := min γR γ0 with hγdef
  have hγ_pos : 0 < γ := lt_min hγR hγ0_pos
  have hγ_le_R : γ ≤ γR := min_le_left _ _
  have hγ_le_0 : γ ≤ γ0 := min_le_right _ _
  set Cπ : ℝ := 2 * Real.log 4 + 10 with hCπdef
  have hCπ1 : 1 ≤ Cπ := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  set K : ℝ := max 1 (16 * Cπ * Ky * (k : ℝ)) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨γ, hγ_pos, K, hK1, ?_⟩
  intro η hη _ lam hlam hlam8 ε hε
  obtain ⟨x_fl, hx_fl⟩ := flawed_bound b R hR η (ε / 2) (by positivity)
  obtain ⟨x_V, hx_V⟩ := Vblk_tp_lower b hb k hk
  obtain ⟨x_rho, hx_rho⟩ := rho_le_log
  obtain ⟨x_sb, hx_sb⟩ := sb_small b (1 / 2) (by norm_num)
  obtain ⟨x_lam, hx_lam⟩ := ev_rpow_ge 4 lam hlam
  obtain ⟨x_eta, hx_eta⟩ := ev_log_ge (max (max 2 ((1 / lam + 1) ^ 2)) (Real.log (4 / η) / lam))
  obtain ⟨x_u1, hx_u1⟩ := ev_sqrt_log_ge (1 / (3 * lam))
  obtain ⟨x_u2, hx_u2⟩ := ev_log_log_le_sqrt_log (γ * R)
  set κ : ℝ := R * Real.log (2 * R + 1) with hκdef
  obtain ⟨x_err, hx_err⟩ := ev_log_pow_le_rpow κ lam ε hlam hε
  set xA : ℕ := max (max xy x_fl) (max x_V x_rho) with hxAdef
  set xB : ℕ := max (max x_sb x_lam) (max x_eta x_u1) with hxBdef
  set xC : ℕ := max (max x_u2 x_err) (max (Nat.ceil (2 * (Int.natAbs b : ℝ) / η) + 1) (max (Int.natAbs b) 2)) with hxCdef
  set x0 : ℕ := max xA (max xB xC) with hx0def
  refine ⟨x0, ?_⟩
  intro x hx j hj1 hjR
  have hxA : xA ≤ x := le_trans (le_max_left _ _) hx
  have hxB : xB ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxC : xC ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxy' : xy ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxA
  have hxfl' : x_fl ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxA
  have hxV' : x_V ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxA
  have hxrho' : x_rho ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxA
  have hxsb' : x_sb ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxB
  have hxlam' : x_lam ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxB
  have hxeta' : x_eta ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxB
  have hxu1' : x_u1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxB
  have hxu2' : x_u2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxC
  have hxerr' : x_err ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxC
  have hxbη_nat : Nat.ceil (2 * (Int.natAbs b : ℝ) / η) + 1 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxC
  have hbx : Int.natAbs b ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxC
  have hx2 : 2 ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxC
  have hx1 : 1 ≤ x := by omega
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hbη : 2 * (Int.natAbs b : ℝ) ≤ η * (x : ℝ) := by
    have h1 : 2 * (Int.natAbs b : ℝ) / η ≤ (x : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil (2 * (Int.natAbs b : ℝ) / η) ≤ x by omega))
    rw [div_le_iff₀ hη] at h1; linarith
  set r' : ℕ := j - 1 - varpi b with hr'def
  have hj2 : 2 ≤ j := by omega
  have hr'R : (r' : ℝ) ≤ R * Real.log (Real.log (x : ℝ)) := by
    rw [hr'def, rp_cast j (varpi b) hj1]; exact hjR
  set L : ℝ := Real.log (x : ℝ) with hLdef
  have hLbig := hx_eta x hxeta'
  have hL2 : 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLbig
  have hLlam : (1 / lam + 1) ^ 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLbig
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLeta : Real.log (4 / η) ≤ lam * L := by
    have h1 : Real.log (4 / η) / lam ≤ L := le_trans (le_max_right _ _) hLbig
    rw [div_le_iff₀ hlam] at h1; linarith
  obtain ⟨hlam4, h4kB, hVtp⟩ := hx_V x hxV'
  obtain ⟨hY1, hY2⟩ := hY x hxy' flat hRC j hj1 hjR
  obtain ⟨hL2one, hsb⟩ := hx_sb x hxsb'
  have hm : Real.log L / 2 ≤ mb b x := by unfold mb; linarith
  have hHL_id : ((x : ℝ) / L) * (Sb b * (mb b x ^ r' / (Nat.factorial r' : ℝ))) = HL b x r' := by
    unfold HL Hstar
    rw [← hLdef]
    have hLne : L ≠ 0 := hL0.ne'
    field_simp
  have hHL0 : 0 ≤ HL b x r' := by
    rw [← hHL_id]
    have hS0 := Sb_nonneg b
    have hm0 : 0 ≤ mb b x := by
      have : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
      linarith
    positivity
  have hXtop_le : ((2 * x : ℕ) : ℝ) / Real.log ((2 * x : ℕ) : ℝ) ≤ 2 * ((x : ℝ) / L) := by
    push_cast
    have hL2x : L ≤ Real.log (2 * (x : ℝ)) := Real.log_le_log hxpos (by linarith)
    rw [show 2 * ((x : ℝ) / L) = (2 * (x : ℝ)) / L by ring]
    exact div_le_div_of_nonneg_left (by positivity) hL0 hL2x
  set S := Sset η b x j with hSdef
  set lam0 := lam0Of x with hlam0def
  set B := BOf x with hBdef
  have hM : MarksBelow lam lam0 x B := marks_below lam x hL1 hxpos (small_pow5 lam L hlam hL1 hLlam)
  have hxlam_le_x : (x : ℝ) ^ lam ≤ (x : ℝ) := by
    calc (x : ℝ) ^ lam ≤ (x : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx1) (by linarith)
      _ = (x : ℝ) := Real.rpow_one _
  have hVelem : ∀ i, i < k → ∀ p ∈ Vblk lam0 b B k i,
      p.Prime ∧ Odd p ∧ (p : ℝ) ≤ (x : ℝ) ∧ ¬ ((p : ℤ) ∣ b) := by
    intro i hi p hp
    obtain ⟨h, h1, h2, hph⟩ := mem_Vblk lam0 b B k i p hp
    obtain ⟨_, hp2, hpp, hpb⟩ := mark_gt lam0 (by linarith) b h p hph
    have hh1 : 1 ≤ h := le_trans (by unfold blkA; omega) h1
    have hhB : h ≤ B := le_trans h2 (blk_le B k i hk hi)
    have hple : (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ h : ℝ) * lam0) := (Finset.mem_filter.mp hph).2.2.2.1
    exact ⟨hpp, hpp.odd_of_ne_two (by omega), le_trans (le_trans hple (hM h hh1 hhB).le) hxlam_le_x, hpb⟩
  -- 1. Pointwise decomposition of `Sset η b x j`
  have hpt : ∀ n ∈ S, rSel flat b n ≤
      (if GoodA lam lam0 b B k x n then rSel flat b n else 0) +
      (if ¬ ((x : ℝ) ^ lam < (Pplus n : ℝ)) then rSel flat b n else 0) +
      (∑ i ∈ Finset.range k, if ∀ p ∈ Vblk lam0 b B k i, ¬ p ∣ n / Pplus n then rSel flat b n else 0) +
      (if ∃ h : ℕ, 1 ≤ h ∧ h ≤ B ∧ ∃ p ∈ markP lam0 b h, p ^ 2 ∣ n / Pplus n
        then rSel flat b n else 0) := by
    intro n _
    have hr0 := rSel_nonneg flat b n
    have ht1 : 0 ≤ if GoodA lam lam0 b B k x n then rSel flat b n else 0 := by split_ifs <;> linarith
    have ht2 : 0 ≤ if ¬ ((x : ℝ) ^ lam < (Pplus n : ℝ)) then rSel flat b n else 0 := by
      split_ifs <;> linarith
    have ht3 : 0 ≤ ∑ i ∈ Finset.range k,
        if ∀ p ∈ Vblk lam0 b B k i, ¬ p ∣ n / Pplus n then rSel flat b n else 0 := by
      apply Finset.sum_nonneg; intro i _; split_ifs <;> linarith
    have ht4 : 0 ≤ if ∃ h : ℕ, 1 ≤ h ∧ h ≤ B ∧ ∃ p ∈ markP lam0 b h, p ^ 2 ∣ n / Pplus n
        then rSel flat b n else 0 := by split_ifs <;> linarith
    by_cases hG : GoodA lam lam0 b B k x n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hG)]; linarith
    · unfold GoodA at hG
      by_cases hq : (x : ℝ) ^ lam < (Pplus n : ℝ)
      · by_cases hVall : ∀ i, i < k → ∃ p ∈ Vblk lam0 b B k i, p ∣ n / Pplus n
        · have hfl : ∃ h : ℕ, 1 ≤ h ∧ h ≤ B ∧ ∃ p ∈ markP lam0 b h, p ^ 2 ∣ n / Pplus n := by
            by_contra hc; exact hG ⟨hq, hVall, hc⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hfl)]; linarith
        · push Not at hVall
          obtain ⟨i0, hi0k, hno⟩ := hVall
          have hmem : i0 ∈ Finset.range k := Finset.mem_range.mpr hi0k
          have hle3 : rSel flat b n ≤ ∑ i ∈ Finset.range k,
              if ∀ p ∈ Vblk lam0 b B k i, ¬ p ∣ n / Pplus n then rSel flat b n else 0 := by
            have h1 := Finset.single_le_sum
              (f := fun i => if ∀ p ∈ Vblk lam0 b B k i, ¬ p ∣ n / Pplus n then rSel flat b n else 0)
              (fun i _ => by split_ifs <;> linarith) hmem
            rw [ite_eq_left_of_eq_true _ _ (eq_true hno)] at h1
            exact h1
          linarith
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hq)]; linarith
  have hsum_split : Sj flat η b x j ≤
      (∑ n ∈ S, if GoodA lam lam0 b B k x n then rSel flat b n else 0) +
      (∑ n ∈ S, if ¬ ((x : ℝ) ^ lam < (Pplus n : ℝ)) then rSel flat b n else 0) +
      (∑ i ∈ Finset.range k,
        ∑ n ∈ S, if ∀ p ∈ Vblk lam0 b B k i, ¬ p ∣ n / Pplus n then rSel flat b n else 0) +
      (∑ n ∈ S, if ∃ h : ℕ, 1 ≤ h ∧ h ≤ B ∧ ∃ p ∈ markP lam0 b h, p ^ 2 ∣ n / Pplus n
        then rSel flat b n else 0) := by
    rw [Sj_eq]
    calc ∑ n ∈ S, rSel flat b n
        ≤ ∑ n ∈ S, ((if GoodA lam lam0 b B k x n then rSel flat b n else 0) +
          (if ¬ ((x : ℝ) ^ lam < (Pplus n : ℝ)) then rSel flat b n else 0) +
          (∑ i ∈ Finset.range k,
            if ∀ p ∈ Vblk lam0 b B k i, ¬ p ∣ n / Pplus n then rSel flat b n else 0) +
          (if ∃ h : ℕ, 1 ≤ h ∧ h ≤ B ∧ ∃ p ∈ markP lam0 b h, p ^ 2 ∣ n / Pplus n
            then rSel flat b n else 0)) := Finset.sum_le_sum hpt
      _ = _ := by
          simp only [Finset.sum_add_distrib]
          rw [Finset.sum_comm]
  have hST : ∀ n ∈ S, 1 ≤ n ∧ n ≤ 2 * x ∧ ArithmeticFunction.cardFactors n = j := by
    intro n hn
    rw [hSdef, Sset, Finset.mem_filter, Finset.mem_range] at hn
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn; omega
    exact ⟨Nat.one_le_iff_ne_zero.mpr hn0, by omega, hn.2.2.2⟩
  -- 2. Term 1 (good part)
  have hT1 : (∑ n ∈ S, if GoodA lam lam0 b B k x n then rSel flat b n else 0) ≤
      Mfun flat lam η b x k j + (ε / 2) * HL b x r' := by
    have hg := good_part flat lam η b hb x k j hj2 hk h4kB (by linarith) (hx_lam x hxlam')
    have hsbe := sum_Sbe_le η b x j hj2 hbx (hx_rho x hxrho')
    have hHLlow := HL_lower b R hR x r' hL0 hL2one hj1 hr'R hm
    have hxpow_pos : 0 < (x : ℝ) ^ lam := Real.rpow_pos_of_pos hxpos lam
    have hS0 := Sb_nonneg b
    have herr_step : 2 * ((x : ℝ) ^ lam)⁻¹ * ((2 * (x : ℝ) + 1) * (Sb b * L)) ≤
        (ε / 2) * (Sb b * (x : ℝ) * L ^ (-κ) / L) := by
      have hx1le : 2 * (x : ℝ) + 1 ≤ 3 * (x : ℝ) := by
        have : (1 : ℝ) ≤ x := by exact_mod_cast hx1
        linarith
      have hpow_eq : L ^ (κ + 2) * L ^ (-κ) / L = L := by
        rw [← Real.rpow_add hL0, show κ + 2 + -κ = ((2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, sq, mul_div_cancel_right₀ _ hL0.ne']
      have hdec := hx_err x hxerr'
      have h1 : 6 * L ≤ (ε / 2) * (x : ℝ) ^ lam * (L ^ (-κ) / L) := by
        have hpos : 0 < L ^ (-κ) / L := div_pos (Real.rpow_pos_of_pos hL0 _) hL0
        have hm1 := mul_le_mul_of_nonneg_right hdec hpos.le
        have hlhs : 6 * L ^ (κ + 2) * (L ^ (-κ) / L) = 6 * L := by
          rw [mul_assoc, mul_div_assoc', hpow_eq]
        rw [hlhs] at hm1
        linarith
      have h2 : 6 * ((x : ℝ) ^ lam)⁻¹ * L ≤ (ε / 2) * (L ^ (-κ) / L) := by
        rw [show 6 * ((x : ℝ) ^ lam)⁻¹ * L = (6 * L) / (x : ℝ) ^ lam by ring,
          div_le_iff₀ hxpow_pos]
        linarith
      calc 2 * ((x : ℝ) ^ lam)⁻¹ * ((2 * (x : ℝ) + 1) * (Sb b * L))
          ≤ 2 * ((x : ℝ) ^ lam)⁻¹ * ((3 * (x : ℝ)) * (Sb b * L)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hx1le (by positivity)
        _ = (6 * ((x : ℝ) ^ lam)⁻¹ * L) * (Sb b * (x : ℝ)) := by ring
        _ ≤ ((ε / 2) * (L ^ (-κ) / L)) * (Sb b * (x : ℝ)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (ε / 2) * (Sb b * (x : ℝ) * L ^ (-κ) / L) := by ring
    have hmul_sbe : 2 * ((x : ℝ) ^ lam)⁻¹ * ∑ n ∈ S, Sbe b (n / Pplus n) ≤
        2 * ((x : ℝ) ^ lam)⁻¹ * ((2 * (x : ℝ) + 1) * (Sb b * L)) :=
      mul_le_mul_of_nonneg_left hsbe (by positivity)
    have hmul_HL : (ε / 2) * (Sb b * (x : ℝ) * L ^ (-κ) / L) ≤ (ε / 2) * HL b x r' :=
      mul_le_mul_of_nonneg_left hHLlow (by positivity)
    linarith
  -- 3. Term 2 (small `Pplus n ≤ x^lam`)
  have hT2 : (∑ n ∈ S, if ¬ ((x : ℝ) ^ lam < (Pplus n : ℝ)) then rSel flat b n else 0) ≤
      K * lam⁻¹ * Real.exp (-1 / (3 * lam)) * HL b x r' := by
    set u1 : ℝ := 1 / (3 * lam) with hu1def
    have hu1_2 : 2 ≤ u1 := by
      rw [hu1def, le_div_iff₀ (by positivity)]; linarith
    have hu1_sq : u1 ≤ L ^ ((1 : ℝ) / 2) := hx_u1 x hxu1'
    have hsig := sigma_generic flat b (2 * x) j hj2 (by omega) Cπ hCπ1 chebyshev_pi_le S hST
      (fun n => ¬ ((x : ℝ) ^ lam < (Pplus n : ℝ))) (fun _ => True) u1 (by linarith)
      (fun n hn hq => ⟨trivial, vfun_ge_small lam η hlam hη b x j n hj2 hx2 hbx hbη hn hLeta hq⟩)
    have hy := hY1 u1 hu1_2 hu1_sq
    have hYnn : 0 ≤ Ysum flat b (2 * x) (j - 1) (fun _ => True) u1 := by
      unfold Ysum
      apply Finset.sum_nonneg
      intro d _
      split_ifs with h
      · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast h.1
        exact div_nonneg (mul_nonneg (rSel_nonneg _ _ _) (by linarith [h.2.2.2.2])) (by linarith)
      · exact le_rfl
    have hsig2 : 2 * Cπ * (((2 * x : ℕ) : ℝ) / Real.log ((2 * x : ℕ) : ℝ)) *
        Ysum flat b (2 * x) (j - 1) (fun _ => True) u1 ≤
        4 * Cπ * ((x : ℝ) / L) * Ysum flat b (2 * x) (j - 1) (fun _ => True) u1 := by
      have := mul_le_mul_of_nonneg_left hXtop_le (show 0 ≤ 2 * Cπ by positivity)
      have h' := mul_le_mul_of_nonneg_right this hYnn
      linarith
    have hmul : 4 * Cπ * ((x : ℝ) / L) * Ysum flat b (2 * x) (j - 1) (fun _ => True) u1 ≤
        (4 * Cπ * Ky / 3) * lam⁻¹ * Real.exp (-1 / (3 * lam)) * HL b x r' := by
      have h1 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 4 * Cπ * ((x : ℝ) / L) by positivity)
      have h2 : 4 * Cπ * ((x : ℝ) / L) *
          (Ky * u1 * Real.exp (-u1) * (Sb b * (mb b x ^ r' / (Nat.factorial r' : ℝ)))) =
          (4 * Cπ * Ky / 3) * lam⁻¹ * Real.exp (-1 / (3 * lam)) *
            (((x : ℝ) / L) * (Sb b * (mb b x ^ r' / (Nat.factorial r' : ℝ)))) := by
        rw [hu1def, neg_div]; ring
      rw [h2, hHL_id] at h1
      exact h1
    have hK_ge : 4 * Cπ * Ky / 3 ≤ K := by
      have h1 : 4 * Cπ * Ky / 3 ≤ 16 * Cπ * Ky * (k : ℝ) := by
        have : 0 ≤ Cπ * Ky := by positivity
        nlinarith
      exact le_trans h1 (le_max_right _ _)
    have h3 : (4 * Cπ * Ky / 3) * lam⁻¹ * Real.exp (-1 / (3 * lam)) * HL b x r' ≤
        K * lam⁻¹ * Real.exp (-1 / (3 * lam)) * HL b x r' := by
      apply mul_le_mul_of_nonneg_right _ hHL0
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right hK_ge (by positivity)
    have hsig' : (∑ n ∈ S, if ¬ ((x : ℝ) ^ lam < (Pplus n : ℝ)) then rSel flat b n else 0) ≤
        2 * Cπ * (((2 * x : ℕ) : ℝ) / Real.log ((2 * x : ℕ) : ℝ)) *
          Ysum flat b (2 * x) (j - 1) (fun _ => True) u1 := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) hsig
      split_ifs <;> rfl
    exact le_trans hsig' (le_trans hsig2 (le_trans hmul h3))
  -- 4. Term 3 (missing some `Vblk`)
  have hT3 : (∑ i ∈ Finset.range k,
        ∑ n ∈ S, if ∀ p ∈ Vblk lam0 b B k i, ¬ p ∣ n / Pplus n then rSel flat b n else 0) ≤
      K * Real.exp (-γ * (r' : ℝ) / 3) * HL b x r' := by
    set u2 : ℝ := γ * (r' : ℝ) + 2 with hu2def
    have hu2_2 : 2 ≤ u2 := by
      have : 0 ≤ γ * (r' : ℝ) := by positivity
      linarith
    have hu2_sq : u2 ≤ L ^ ((1 : ℝ) / 2) := by
      have h1 : γ * (r' : ℝ) ≤ γ * R * Real.log L := by
        have := mul_le_mul_of_nonneg_left hr'R hγ_pos.le
        linarith
      linarith [hx_u2 x hxu2']
    have hper_i : ∀ i ∈ Finset.range k,
        (∑ n ∈ S, if ∀ p ∈ Vblk lam0 b B k i, ¬ p ∣ n / Pplus n then rSel flat b n else 0) ≤
          16 * Cπ * Ky * Real.exp (-γ * (r' : ℝ) / 3) * HL b x r' := by
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      have hsig := sigma_generic flat b (2 * x) j hj2 (by omega) Cπ hCπ1 chebyshev_pi_le S hST
        (fun n => ∀ p ∈ Vblk lam0 b B k i, ¬ p ∣ n / Pplus n)
        (fun d => ∀ p ∈ Vblk lam0 b B k i, ¬ p ∣ d) 1 (by norm_num)
        (fun n hn hcl => ⟨hcl, vfun_ge_one η b x j n hj2 hbx hn⟩)
      have hYnn : 0 ≤ Ysum flat b (2 * x) (j - 1) (fun d => ∀ p ∈ Vblk lam0 b B k i, ¬ p ∣ d) 1 := by
        unfold Ysum
        apply Finset.sum_nonneg
        intro d _
        split_ifs with h
        · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast h.1
          exact div_nonneg (mul_nonneg (rSel_nonneg _ _ _) (by linarith [h.2.2.2.2])) (by linarith)
        · exact le_rfl
      have hsig2 : 2 * Cπ * (((2 * x : ℕ) : ℝ) / Real.log ((2 * x : ℕ) : ℝ)) *
          Ysum flat b (2 * x) (j - 1) (fun d => ∀ p ∈ Vblk lam0 b B k i, ¬ p ∣ d) 1 ≤
          4 * Cπ * ((x : ℝ) / L) *
          Ysum flat b (2 * x) (j - 1) (fun d => ∀ p ∈ Vblk lam0 b B k i, ¬ p ∣ d) 1 := by
        have := mul_le_mul_of_nonneg_left hXtop_le (show 0 ≤ 2 * Cπ by positivity)
        have h' := mul_le_mul_of_nonneg_right this hYnn
        linarith
      have hsum_i : γ * (mb b x + 2) ≤ ∑ p ∈ Vblk lam0 b B k i, tpb b p := by
        have hm2 : 0 ≤ mb b x + 2 := by
          have : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
          linarith
        exact le_trans (mul_le_mul_of_nonneg_right hγ_le_0 hm2) (hVtp i hik)
      have hy := hY2 γ hγ_pos hγ_le_R (Vblk lam0 b B k i) (hVelem i hik) hsum_i u2 hu2_2 hu2_sq
      have hexp := exp_third_bound (show 0 ≤ γ * (r' : ℝ) by positivity)
      have h1 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 4 * Cπ * ((x : ℝ) / L) by positivity)
      have h2 : 4 * Cπ * ((x : ℝ) / L) *
          (Ky * u2 * (Real.exp (-γ * (r' : ℝ)) + Real.exp (-u2)) *
            (Sb b * (mb b x ^ r' / (Nat.factorial r' : ℝ)))) =
          4 * Cπ * Ky * (u2 * (Real.exp (-(γ * (r' : ℝ))) + Real.exp (-(γ * (r' : ℝ) + 2)))) *
            (((x : ℝ) / L) * (Sb b * (mb b x ^ r' / (Nat.factorial r' : ℝ)))) := by
        rw [hu2def, show -γ * (r' : ℝ) = -(γ * (r' : ℝ)) by ring]; ring
      rw [h2, hHL_id] at h1
      have h3 : 4 * Cπ * Ky *
            (u2 * (Real.exp (-(γ * (r' : ℝ))) + Real.exp (-(γ * (r' : ℝ) + 2)))) * HL b x r' ≤
          16 * Cπ * Ky * Real.exp (-γ * (r' : ℝ) / 3) * HL b x r' := by
        rw [show -γ * (r' : ℝ) / 3 = -(γ * (r' : ℝ)) / 3 by ring]
        have ha : 4 * Cπ * Ky *
              (u2 * (Real.exp (-(γ * (r' : ℝ))) + Real.exp (-(γ * (r' : ℝ) + 2)))) ≤
            4 * Cπ * Ky * (4 * Real.exp (-(γ * (r' : ℝ)) / 3)) :=
          mul_le_mul_of_nonneg_left (by rw [hu2def]; exact hexp) (by positivity)
        have hb' : 4 * Cπ * Ky * (4 * Real.exp (-(γ * (r' : ℝ)) / 3)) =
            16 * Cπ * Ky * Real.exp (-(γ * (r' : ℝ)) / 3) := by ring
        rw [hb'] at ha
        exact mul_le_mul_of_nonneg_right ha hHL0
      have hsig' : (∑ n ∈ S, if ∀ p ∈ Vblk lam0 b B k i, ¬ p ∣ n / Pplus n then rSel flat b n else 0) ≤
          2 * Cπ * (((2 * x : ℕ) : ℝ) / Real.log ((2 * x : ℕ) : ℝ)) *
            Ysum flat b (2 * x) (j - 1) (fun d => ∀ p ∈ Vblk lam0 b B k i, ¬ p ∣ d) 1 := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) hsig
        split_ifs <;> rfl
      exact le_trans hsig' (le_trans hsig2 (le_trans h1 h3))
    have hsum_i_le : (∑ i ∈ Finset.range k,
          ∑ n ∈ S, if ∀ p ∈ Vblk lam0 b B k i, ¬ p ∣ n / Pplus n then rSel flat b n else 0) ≤
        ∑ _i ∈ Finset.range k, (16 * Cπ * Ky * Real.exp (-γ * (r' : ℝ) / 3) * HL b x r') :=
      Finset.sum_le_sum hper_i
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_i_le
    have hmul_k : (k : ℝ) * (16 * Cπ * Ky * Real.exp (-γ * (r' : ℝ) / 3) * HL b x r') =
        (16 * Cπ * Ky * (k : ℝ)) * Real.exp (-γ * (r' : ℝ) / 3) * HL b x r' := by ring
    rw [hmul_k] at hsum_i_le
    refine le_trans hsum_i_le ?_
    apply mul_le_mul_of_nonneg_right _ hHL0
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  -- 5. Term 4 (flawed `e_n`)
  have hT4 : (∑ n ∈ S, if ∃ h : ℕ, 1 ≤ h ∧ h ≤ B ∧ ∃ p ∈ markP lam0 b h, p ^ 2 ∣ n / Pplus n
        then rSel flat b n else 0) ≤ (ε / 2) * HL b x r' :=
    hx_fl x hxfl' flat j hj1 hjR
  have h1234 := add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4
  have hcomb : Mfun flat lam η b x k j + (ε / 2) * HL b x r' +
      K * lam⁻¹ * Real.exp (-1 / (3 * lam)) * HL b x r' +
      K * Real.exp (-γ * (r' : ℝ) / 3) * HL b x r' + (ε / 2) * HL b x r' =
      Mfun flat lam η b x k j +
        (K * Real.exp (-γ * (r' : ℝ) / 3) + K * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε) *
          HL b x r' := by ring
  exact le_trans (le_trans hsum_split h1234) (le_of_eq hcomb)

end

end KcSatheShift
