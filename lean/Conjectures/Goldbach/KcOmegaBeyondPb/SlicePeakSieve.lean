import Mathlib
import Conjectures.Goldbach.KcOmegaBeyondPbClt.SliceMainPeakSieve
import Conjectures.Goldbach.KcOmegaBeyondPb.SlicePeakLower

/-!
# Generalized main-peak slice sieve upper-difference and `slicePset_asymp_log`

Generalizes `KcBeyondPbClt.MainPeak.slice_U4`, `slice_U3`, `slice_U2`, `slice_U_bound`,
and `slicePset_asymp` from `h ≤ Hc * √(log log x)` to `h ≤ Hc * log log x`.
-/

namespace KcBeyondPb.SlicePeak

noncomputable section

open Finset Filter KcSatheShift KcSatheShift.KOA2L KcSatheShift.KOA2LFull KcSatheShift.KOA2U KcSatheShift.KOA5
  KcSatheShift.Tail KcSatheShift.TailSieve KcBeyondPbClt.MainPeak
open scoped BigOperators Classical

/-! ### 1. Shared injection helper from slice primes to `NpairsSlice` -/

private lemma card_filter_le_NpairsSlice {b : ℤ} (hb : b ≠ 0) {h i x : ℕ} (hi : 1 ≤ i)
    {X1 : ℝ} {Ssub : Finset ℕ} {P1 P2 : ℕ → Prop}
    (hsub : Ssub ⊆ slicePset b h i x)
    (hgt : ∀ p ∈ Ssub, Int.natAbs b < p)
    (hX : ∀ p ∈ Ssub, (sliceM b h p : ℝ) ≤ X1)
    (hP1 : ∀ p ∈ Ssub, P1 (sliceCofE b h p))
    (hP2 : ∀ p ∈ Ssub, P2 (sliceCofE b h p)) :
    (Ssub.card : ℝ) ≤ (NpairsSlice X1 h i b P1 P2 : ℝ) := by
  apply Nat.cast_le.mpr
  unfold NpairsSlice
  refine Finset.card_le_card_of_injOn (fun p => (sliceCofE b h p, Pplus (sliceM b h p))) ?_ ?_
  · intro p hp
    have hp_m := Finset.mem_coe.mp hp
    have hp_sl := hsub hp_m
    obtain ⟨_, hpp, hmulPh, _, _, he1, hqp, heq, hndvd_e, hle, hΩe⟩ := slice_pair_spec hb hi hp_sl
    obtain ⟨_, hsnZ, _, _⟩ := shiftNat_eq_of_gt (hgt p hp_m)
    have hmX1 := hX p hp_m
    have heqR : (sliceCofE b h p : ℝ) * (Pplus (sliceM b h p) : ℝ) = (sliceM b h p : ℝ) := by
      exact_mod_cast heq
    have he_le : sliceCofE b h p ≤ Nat.floor X1 := Nat.le_floor (by
      have hq1 : (1 : ℝ) ≤ (Pplus (sliceM b h p) : ℝ) := by exact_mod_cast hqp.one_lt.le
      nlinarith only [heqR, hmX1, hq1, Nat.cast_nonneg (α := ℝ) (sliceCofE b h p)])
    have hq_le : Pplus (sliceM b h p) ≤ Nat.floor X1 := Nat.le_floor (by
      have he1R : (1 : ℝ) ≤ (sliceCofE b h p : ℝ) := by exact_mod_cast he1
      nlinarith only [heqR, hmX1, he1R, Nat.cast_nonneg (α := ℝ) (Pplus (sliceM b h p))])
    have hz : b + ((Pb b ^ h * sliceCofE b h p : ℕ) : ℤ) * (Pplus (sliceM b h p) : ℤ) = (p : ℤ) := by
      have h1 : (Pb b ^ h * sliceCofE b h p) * Pplus (sliceM b h p) = shiftNat b p := by
        rw [mul_assoc, heq, hmulPh]
      have h2 : (((Pb b ^ h * sliceCofE b h p) * Pplus (sliceM b h p) : ℕ) : ℤ) =
          ((shiftNat b p : ℕ) : ℤ) := by exact_mod_cast h1
      rw [Nat.cast_mul] at h2
      linarith only [h2, hsnZ]
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    dsimp only; unfold PairPSlice
    refine ⟨⟨Nat.lt_succ_of_le he_le, Nat.lt_succ_of_le hq_le⟩, he1, hqp, Finset.sup_le hle,
      by linarith only [heqR, hmX1], hΩe, hndvd_e, hP1 p hp_m, hP2 p hp_m, ?_⟩
    rw [hz, Int.toNat_natCast]; exact hpp
  · intro p hp q hq hpq
    have hp_m := Finset.mem_coe.mp hp
    have hq_m := Finset.mem_coe.mp hq
    obtain ⟨_, _, hmulp, _, _, _, _, heqp, _, _, _⟩ := slice_pair_spec hb hi (hsub hp_m)
    obtain ⟨_, _, hmulq, _, _, _, _, heqq, _, _, _⟩ := slice_pair_spec hb hi (hsub hq_m)
    simp only [Prod.mk.injEq] at hpq
    exact shiftNat_injOn b (hgt p hp_m) (hgt q hq_m)
      (by rw [← hmulp, ← hmulq, ← heqp, ← heqq, hpq.1, hpq.2])

/-! ### 2. Case (4): `p < η x` -/

lemma slice_U4_log (b : ℤ) (hb : b ≠ 0) (hbe : Even b) :
    ∃ K : ℝ, 1 ≤ K ∧
    ∀ Hc : ℝ, 0 ≤ Hc →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
    ∀ ε : ℝ, 0 < ε →
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, InSliceBoxLog b Hc x h i →
      (((slicePset b h i x).filter (fun p : ℕ => (p : ℝ) < η * (x : ℝ))).card : ℝ) ≤
        (K * η + ε) * (Hstar (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  set P : ℕ := Pb b
  set b' : ℤ := b * (P : ℤ)
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hbe' : Even b' := mul_Pb_even hbe
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  set R : ℝ := R_of b
  have hR : 0 < R := R_of_pos b
  set R' : ℝ := R'_of b
  have hRR' : R < R' := R_of_lt_R'_of b
  have hR'0 : 0 < R' := R'_of_pos b
  obtain ⟨K4, hK4, x0_s, hsu⟩ := sieve_unif_slice b hb hbe
  obtain ⟨K3, hK3, x0_m, hms⟩ := Conjectures.Goldbach.KcOmegaMertensSmooth R' hR'0
  refine ⟨160 * (K3 + K4), by linarith only [hK3, hK4], ?_⟩
  intro Hc hHc η hη hη4 ε hε
  set κ : ℝ := R * Real.log (2 * R + 1)
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith only [hR]))
  set β : ℝ := Hc * Real.log (P : ℝ)
  have hβ0 : 0 ≤ β := mul_nonneg hHc (Real.log_nonneg (by exact_mod_cast hP1))
  obtain ⟨x1, hx1⟩ := Hstar_lower b' R hR
  have hτ : 0 < 1 - R / R' := by rw [sub_pos, div_lt_one hR'0]; exact hRR'
  obtain ⟨x2, hx2⟩ := sb_small b' (1 - R / R') hτ
  obtain ⟨x3, hx3⟩ := oterm_slice R (κ + 2) (ε * C2 / 2) hR (by positivity)
    (by have := C2_pos; positivity)
  obtain ⟨x5, hx5⟩ := ev_log_rpow_le_c_rpow β (2 * η) (1 / 2) (by positivity) (by norm_num)
  obtain ⟨x6, hx6⟩ := ev_log_ge 4
  obtain ⟨x7, hx7⟩ := eventually_atTop.mp ((tendsto_id_div_log_rpow (κ + β + 2)).eventually_ge_atTop
    (((Int.natAbs b : ℝ) + 1) / (ε * C2 / 2)))
  set Xmin : ℝ := max (max x0_s x0_m) (max ((Int.natAbs b : ℝ) / η) (max (Int.natAbs b' : ℝ) 4))
  refine ⟨max (max (max x1 x2) (max x3 x5)) (max (max x6 x7) (⌈Xmin⌉₊ + 1)), ?_⟩
  intro x hx h i hbox
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx6' : x6 ≤ x := by omega
  have hx7' : x7 ≤ x := by omega
  have hxXmin : Xmin ≤ (x : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Xmin⌉₊ ≤ x by omega))
  obtain ⟨hL2, hH⟩ := hx1 x hx1'
  obtain ⟨_, hsb⟩ := hx2 x hx2'
  have hL4 : 4 ≤ Real.log (x : ℝ) := hx6 x hx6'
  set L := Real.log (x : ℝ)
  set L2 := Real.log L
  have hx_s : x0_s ≤ (x : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxXmin
  have hx_m : x0_m ≤ (x : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxXmin
  have hx_bη : (Int.natAbs b : ℝ) / η ≤ (x : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxXmin
  have hb'x : (Int.natAbs b' : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hx4r : (4 : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith only [hx4r]
  have hLpos : 0 < L := by linarith only [hL4]
  have hPhpos : 0 < (P : ℝ) ^ h := pow_pos hPpos h
  have hPh1 : (1 : ℝ) ≤ (P : ℝ) ^ h := one_le_pow₀ (by exact_mod_cast hP1)
  have hPhLβ : (P : ℝ) ^ h ≤ L ^ β := Ph_le_L_rpow hP1 hLpos hbox.2.2.1
  have hLβ_le_η : L ^ β ≤ (2 * η) * (x : ℝ) ^ (1 / 2 : ℝ) := hx5 x hx5'
  have hb_le_ηx : (Int.natAbs b : ℝ) ≤ η * (x : ℝ) := by linarith only [(div_le_iff₀ hη).mp hx_bη]
  have hHlow := hH i hbox.2.1 hbox.2.2.2.2
  have hm : (R / R') * L2 ≤ mb b' x := by
    rw [mb]; have : (1 - R / R') * L2 = L2 - (R / R') * L2 := by ring
    dsimp only [L, L2] at *; linarith only [hsb, this]
  have hi_m : (i : ℝ) ≤ R' * mb b' x := by
    have e1 : R * L2 = R' * ((R / R') * L2) := by field_simp
    exact hbox.2.2.2.2.trans (by rw [e1]; exact mul_le_mul_of_nonneg_left hm hR'0.le)
  set X1 : ℝ := 2 * η * (x : ℝ) / (P : ℝ) ^ h
  have hX1_lo : (x : ℝ) ^ (1 / 2 : ℝ) ≤ X1 := by
    dsimp only [X1]; rw [le_div_iff₀ hPhpos]
    have hsplit : (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    calc (x : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) ^ h
        ≤ (x : ℝ) ^ (1 / 2 : ℝ) * L ^ β := mul_le_mul_of_nonneg_left hPhLβ (Real.rpow_nonneg hxpos.le _)
      _ ≤ (x : ℝ) ^ (1 / 2 : ℝ) * ((2 * η) * (x : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hLβ_le_η (Real.rpow_nonneg hxpos.le _)
      _ = 2 * η * ((x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 2 * η * (x : ℝ) := by rw [hsplit]
  have hX1_hi : X1 ≤ 3 * (x : ℝ) := by
    dsimp only [X1]
    have h1 : 2 * η * (x : ℝ) / (P : ℝ) ^ h ≤ 2 * η * (x : ℝ) := div_le_self (by positivity) hPh1
    nlinarith only [h1, hη4, hxpos]
  have hu0_hi : (2 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc (2 : ℝ) = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hL4
  have hsu1 := (hsu (x : ℝ) hx_s h i hbox.1 (by simpa only [mb] using hi_m) X1 2
    hX1_lo hX1_hi le_rfl hu0_hi (fun _ => True)).1
  have hdivR' : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b' :=
    RCond_dvd_mid (RCond_mul_Pb hb hbe)
  have hD1 : (∑ d ∈ (Finset.range (Nat.floor ((3 * (x : ℝ)) ^ (i : ℝ)) + 1)).filter
        (fun e : ℕ => ∀ p ∈ e.primeFactors, ((p : ℕ) : ℝ) ≤ (x : ℝ)),
      if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = i then wb false b' d / (d : ℝ) else 0) ≤
      K3 * (mb b' x ^ i / (Nat.factorial i : ℝ)) := by
    have h1 := (hms (x : ℝ) hx_m b' hb' hb'x i
      (by simpa only [mb, KcSatheShift.sb] using hi_m)).2.2.2 hdivR'
    simpa only [hbe', ↓reduceIte, add_zero, wb, mb, KcSatheShift.sb, Bool.false_eq_true] using h1.1
  have hMx : MxSlice b' (x : ℝ) i (fun _ => True) ≤ K3 * (mb b' x ^ i / (Nat.factorial i : ℝ)) := by
    have h1 := (Mx_le_D (x : ℝ) (by linarith only [hx4r]) i (wb false b') (wb_nonneg false b')).trans hD1
    refine le_trans (le_of_eq ?_) h1
    unfold MxSlice; refine Finset.sum_congr rfl fun d _ => ?_; split_ifs <;> rfl
  set S0 := (slicePset b h i x).filter (fun p : ℕ => (p : ℝ) < η * (x : ℝ))
  set S_sm := S0.filter (fun p : ℕ => p ≤ Int.natAbs b)
  set S_gt := S0.filter (fun p : ℕ => Int.natAbs b < p)
  have hcard_split : (S0.card : ℝ) ≤ (S_gt.card : ℝ) + ((Int.natAbs b : ℝ) + 1) := by
    have hcov : S0 ⊆ S_gt ∪ S_sm := fun p hp => by
      by_cases h1 : Int.natAbs b < p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega⟩)
    have hsm_card : S_sm.card ≤ Int.natAbs b + 1 :=
      (Finset.card_le_card (fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2))).trans
        (by rw [Finset.card_range])
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    exact_mod_cast (show S0.card ≤ S_gt.card + (Int.natAbs b + 1) by omega)
  have hSgt_le : (S_gt.card : ℝ) ≤ (NpairsSlice X1 h i b (fun _ => True) (fun _ => True) : ℝ) := by
    refine card_filter_le_NpairsSlice hb hbox.2.1
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      (fun p hp => (Finset.mem_filter.mp hp).2) ?_ (fun _ _ => trivial) (fun _ _ => trivial)
    intro p hp
    have hp1 := Finset.mem_filter.mp hp
    have hp0 := Finset.mem_filter.mp hp1.1
    obtain ⟨_, _, hmulPh, _, _, _, _, _, _, _, _⟩ := slice_pair_spec hb hbox.2.1 hp0.1
    obtain ⟨_, _, _, hsnle⟩ := shiftNat_eq_of_gt hp1.2
    dsimp only [X1]; rw [le_div_iff₀ hPhpos]
    have h1 : (P : ℝ) ^ h * (sliceM b h p : ℝ) = (shiftNat b p : ℝ) := by exact_mod_cast hmulPh
    have h2 : (shiftNat b p : ℝ) ≤ (p : ℝ) + (Int.natAbs b : ℝ) := by exact_mod_cast hsnle
    linarith only [h1, h2, hp0.2, hb_le_ηx]
  have hiR2 : ((i + 1 : ℕ) : ℝ) ≤ R * L2 + 2 := by push_cast; linarith only [hbox.2.2.2.2]
  have hX1_le_2xh : X1 ≤ 2 * (x : ℝ) / (P : ℝ) ^ h := by
    dsimp only [X1]; exact div_le_div_of_nonneg_right (by nlinarith only [hη4, hxpos]) hPhpos.le
  have hO := hx3 x hx3' (i + 1) (Nat.succ_pos i) hiR2 ((P : ℝ) ^ h) X1 hPhpos hX1_lo hX1_le_2xh
  have hκe : -(κ + 2) = -(R * Real.log (2 * R + 1)) - 2 := by dsimp only [κ]; ring
  have hO2 : 2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ)) ≤
      (ε / 4) * (Hstar b' x i / (P : ℝ) ^ h) := by
    calc 2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ))
        ≤ (ε * C2 / 2) * ((x : ℝ) / (P : ℝ) ^ h) * L ^ (-(κ + 2)) := hO
      _ = (ε / 4) * ((2 * C2 * (x : ℝ) * L ^ (-(R * Real.log (2 * R + 1)) - 2)) / (P : ℝ) ^ h) := by
          rw [hκe]; ring
      _ ≤ (ε / 4) * (Hstar b' x i / (P : ℝ) ^ h) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hHlow hPhpos.le) (by positivity)
  have hconst_le : ((Int.natAbs b : ℝ) + 1) ≤ (ε / 4) * (Hstar b' x i / (P : ℝ) ^ h) := by
    have h7 := hx7 x hx7'
    rw [div_le_iff₀ (show 0 < ε * C2 / 2 by have := C2_pos; positivity)] at h7
    have hL_pow_div : (x : ℝ) / L ^ (κ + β + 2) = (x : ℝ) * (L ^ (-(κ + 2)) / L ^ β) := by
      have hsplit : κ + β + 2 = (κ + 2) + β := by ring
      rw [hsplit, Real.rpow_add hLpos, Real.rpow_neg hLpos.le]
      field_simp [(Real.rpow_pos_of_pos hLpos _).ne']
    have hL_le_Ph : L ^ (-(κ + 2)) / L ^ β ≤ L ^ (-(κ + 2)) / (P : ℝ) ^ h :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hLpos.le _) hPhpos hPhLβ
    have hstep1 : (Int.natAbs b : ℝ) + 1 ≤ (ε * C2 / 2) * (x : ℝ) * (L ^ (-(κ + 2)) / (P : ℝ) ^ h) := by
      have hmul := mul_le_mul_of_nonneg_left hL_le_Ph (show 0 ≤ (ε * C2 / 2) * (x : ℝ) by
        have := C2_pos; positivity)
      rw [hL_pow_div] at h7; linarith only [h7, hmul]
    have hstep2 : (ε * C2 / 2) * (x : ℝ) * (L ^ (-(κ + 2)) / (P : ℝ) ^ h) =
        (ε / 4) * ((2 * C2 * (x : ℝ) * L ^ (-(R * Real.log (2 * R + 1)) - 2)) / (P : ℝ) ^ h) := by
      rw [hκe]; ring
    exact (hstep1.trans_eq hstep2).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hHlow hPhpos.le) (by positivity))
  set TT : ℝ := (L2 - KcSatheShift.sb b') ^ i / (Nat.factorial i : ℝ)
  have hm0 : 0 ≤ L2 - KcSatheShift.sb b' :=
    (show 0 ≤ (R / R') * L2 by positivity).trans (by simpa only [mb] using hm)
  have hTT0 : 0 ≤ TT := div_nonneg (pow_nonneg hm0 i) (by positivity)
  have hH_id : Sb b' * ((x : ℝ) / (P : ℝ) ^ h) / L ^ 2 * TT = Hstar b' x i / (P : ℝ) ^ h := by
    dsimp only [TT, L, L2]; rw [← Hstar_eq_sieve b' x i]; ring
  set OT : ℝ := max ((Int.natAbs b : ℝ) + 1) (2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ)))
  have hOT2 : 2 * OT ≤ ε * (Hstar b' x i / (P : ℝ) ^ h) := by
    have h1 : OT ≤ (ε / 4) * (Hstar b' x i / (P : ℝ) ^ h) := max_le hconst_le hO2
    have hH0 : 0 ≤ Hstar b' x i / (P : ℝ) ^ h :=
      div_nonneg (le_trans (by have := C2_pos; positivity) hHlow) hPhpos.le
    have hεH : 0 ≤ ε * (Hstar b' x i / (P : ℝ) ^ h) := mul_nonneg hε.le hH0
    linarith only [h1, hεH]
  have h1' : (S0.card : ℝ) ≤ (S_gt.card : ℝ) + OT := by
    have := le_max_left ((Int.natAbs b : ℝ) + 1) (2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ)))
    linarith only [hcard_split, this]
  have h2' : (S_gt.card : ℝ) ≤ 20 * Sb b' * (2 * η * ((x : ℝ) / (P : ℝ) ^ h)) / L ^ 2 *
      (2 ^ 2 * MxSlice b' (x : ℝ) i (fun _ => True) + K4 * 2 ^ 2 * Real.exp (-2) * TT) + OT := by
    have hOT_r := le_max_right ((Int.natAbs b : ℝ) + 1) (2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ)))
    have hXeq : X1 = 2 * η * ((x : ℝ) / (P : ℝ) ^ h) := by dsimp only [X1]; ring
    have hsu1' : (NpairsSlice X1 h i b (fun _ => True) (fun _ => True) : ℝ) ≤
        20 * Sb b' * (2 * η * ((x : ℝ) / (P : ℝ) ^ h)) / L ^ 2 *
          (2 ^ 2 * MxSlice b' (x : ℝ) i (fun _ => True) + K4 * 2 ^ 2 * Real.exp (-2) * TT) +
          2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ)) := by
      simpa only [hXeq] using hsu1
    linarith only [hSgt_le, hsu1', hOT_r]
  exact u4_arith h1' h2' (by simpa only [mb] using hMx) hH_id hOT2
    (Sb_nonneg b') (by positivity) hTT0 hη.le (by linarith only [hK3]) (by linarith only [hK4])

/-! ### 3. Case (3): `p ≥ η x` and `P+(sliceM b h p) ≤ x^lam` -/

lemma slice_U3_log (b : ℤ) (hb : b ≠ 0) (hbe : Even b) :
    ∃ K : ℝ, 1 ≤ K ∧
    ∀ Hc : ℝ, 0 ≤ Hc →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε →
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, InSliceBoxLog b Hc x h i →
      (((slicePset b h i x).filter (fun p : ℕ =>
          η * (x : ℝ) ≤ (p : ℝ) ∧ (Pplus (sliceM b h p) : ℝ) ≤ (x : ℝ) ^ lam)).card : ℝ) ≤
        (K * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) + ε) *
          (Hstar (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  set P : ℕ := Pb b
  set b' : ℤ := b * (P : ℤ)
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  set R : ℝ := R_of b
  have hR : 0 < R := R_of_pos b
  set R' : ℝ := R'_of b
  have hRR' : R < R' := R_of_lt_R'_of b
  have hR'0 : 0 < R' := R'_of_pos b
  obtain ⟨K4, hK4, x0_s, hsu⟩ := sieve_unif_slice b hb hbe
  refine ⟨3 * K4, by linarith only [hK4], ?_⟩
  intro Hc hHc η hη hη4 lam hl0 hl8 ε hε
  set κ : ℝ := R * Real.log (2 * R + 1)
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith only [hR]))
  set β : ℝ := Hc * Real.log (P : ℝ)
  obtain ⟨x1, hx1⟩ := Hstar_lower b' R hR
  have hτ : 0 < 1 - R / R' := by rw [sub_pos, div_lt_one hR'0]; exact hRR'
  obtain ⟨x2, hx2⟩ := sb_small b' (1 - R / R') hτ
  obtain ⟨x3, hx3⟩ := oterm_slice R (κ + 2) (ε * C2) hR (by positivity) (by have := C2_pos; positivity)
  have hpow_o := (isLittleO_log_rpow_rpow_atTop (κ + 2) hl0).bound
    (show (0 : ℝ) < ε * C2 / 2 by have := C2_pos; positivity)
  obtain ⟨x4, hx4⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (hpow_o.and (eventually_ge_atTop (1 : ℝ))))
  obtain ⟨x5, hx5⟩ := ev_log_ge ((1 / (4 * lam)) ^ 2)
  obtain ⟨x7, hx7⟩ := ev_log_rpow_le_c_rpow β 1 (1 / 2) one_pos (by norm_num)
  set Xmin : ℝ := max x0_s (max (((Int.natAbs b : ℝ) + 2) / η) (max (Int.natAbs b' : ℝ) 4))
  refine ⟨max (max (max x1 x2) (max x3 x4)) (max (max x5 x7) (⌈Xmin⌉₊ + 1)), ?_⟩
  intro x hx h i hbox
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx7' : x7 ≤ x := by omega
  have hxXmin : Xmin ≤ (x : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Xmin⌉₊ ≤ x by omega))
  obtain ⟨hL2, hH⟩ := hx1 x hx1'
  obtain ⟨_, hsb⟩ := hx2 x hx2'
  have hLlam : (1 / (4 * lam)) ^ 2 ≤ Real.log (x : ℝ) := hx5 x hx5'
  set L := Real.log (x : ℝ)
  set L2 := Real.log L
  have hx_s : x0_s ≤ (x : ℝ) := le_trans (le_max_left _ _) hxXmin
  have hx_bη : ((Int.natAbs b : ℝ) + 2) / η ≤ (x : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxXmin
  have hx4r : (4 : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith only [hx4r]
  have hLpos : 0 < L := Real.log_pos (by linarith only [hx4r])
  have hηx : (Int.natAbs b : ℝ) + 2 ≤ η * (x : ℝ) := by linarith only [(div_le_iff₀ hη).mp hx_bη]
  have hbx : (Int.natAbs b : ℝ) ≤ (x : ℝ) := by nlinarith only [hηx, hη4, hxpos]
  have hPhpos : 0 < (P : ℝ) ^ h := pow_pos hPpos h
  have hPh1 : (1 : ℝ) ≤ (P : ℝ) ^ h := one_le_pow₀ (by exact_mod_cast hP1)
  have hPh_x12 : (P : ℝ) ^ h ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := Ph_le_L_rpow hP1 hLpos hbox.2.2.1
    have h2 := hx7 x hx7'; linarith only [h1, h2]
  have hHlow := hH i hbox.2.1 hbox.2.2.2.2
  have hm : (R / R') * L2 ≤ mb b' x := by
    rw [mb]; have : (1 - R / R') * L2 = L2 - (R / R') * L2 := by ring
    dsimp only [L, L2] at *; linarith only [hsb, this]
  have hi_m : (i : ℝ) ≤ R' * mb b' x := by
    have e1 : R * L2 = R' * ((R / R') * L2) := by field_simp
    exact hbox.2.2.2.2.trans (by rw [e1]; exact mul_le_mul_of_nonneg_left hm hR'0.le)
  set X1 : ℝ := 2 * (x : ℝ) / (P : ℝ) ^ h
  set u0 : ℝ := 1 / (4 * lam)
  have hX1_lo : (x : ℝ) ^ (1 / 2 : ℝ) ≤ X1 := by
    dsimp only [X1]; rw [le_div_iff₀ hPhpos]
    have hsplit : (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have h1 := mul_le_mul_of_nonneg_left hPh_x12 (Real.rpow_nonneg hxpos.le (1 / 2 : ℝ))
    linarith only [h1, hsplit, hxpos]
  have hX1_hi : X1 ≤ 3 * (x : ℝ) := by
    dsimp only [X1]; have := div_le_self (show 0 ≤ 2 * (x : ℝ) by positivity) hPh1; linarith only [this, hxpos]
  have hX1pos : 0 < X1 := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hX1_lo
  have hu0_lo : 2 ≤ u0 := by dsimp only [u0]; rw [le_div_iff₀ (by positivity)]; linarith only [hl8]
  have hu0_hi : u0 ≤ L ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc u0 = Real.sqrt (u0 ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hLlam
  have hsu2 := (hsu (x : ℝ) hx_s h i hbox.1 (by simpa only [mb] using hi_m) X1 u0
    hX1_lo hX1_hi hu0_lo hu0_hi (fun _ => True)).2
  set S0 := (slicePset b h i x).filter (fun p : ℕ =>
    η * (x : ℝ) ≤ (p : ℝ) ∧ (Pplus (sliceM b h p) : ℝ) ≤ (x : ℝ) ^ lam)
  set SA := S0.filter (fun p : ℕ => (sliceM b h p : ℝ) ≤ X1 ^ (1 - 2 * lam))
  set SB := S0.filter (fun p : ℕ => X1 ^ (1 - 2 * lam) < (sliceM b h p : ℝ))
  have hcard : (S0.card : ℝ) ≤ (SA.card : ℝ) + (SB.card : ℝ) := by
    have hcov : S0 ⊆ SA ∪ SB := fun p hp => by
      by_cases h1 : (sliceM b h p : ℝ) ≤ X1 ^ (1 - 2 * lam)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, not_le.mp h1⟩)
    exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have hS0_gt : ∀ p ∈ S0, Int.natAbs b < p := fun p hp => by
    exact_mod_cast (show (Int.natAbs b : ℝ) < (p : ℝ) by linarith only [(Finset.mem_filter.mp hp).2.1, hηx])
  have hSA_card : (SA.card : ℝ) ≤ X1 ^ (1 - 2 * lam) := by
    have h1 : SA.card ≤ Nat.floor (X1 ^ (1 - 2 * lam)) := by
      have hcard' := Finset.card_le_card_of_injOn (s := SA)
        (t := Finset.Icc 1 (Nat.floor (X1 ^ (1 - 2 * lam)))) (sliceM b h)
        (fun p hp => by
          have hp' := Finset.mem_filter.mp hp
          have hndvd := (slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hp'.1).1).2.2.2.1
          have hm0 : sliceM b h p ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
          exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hm0, Nat.le_floor hp'.2⟩)
        (fun p hp q hq hpq => by
          have hp1 := (Finset.mem_filter.mp hp).1; have hq1 := (Finset.mem_filter.mp hq).1
          have hmulp := (slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hp1).1).2.2.1
          have hmulq := (slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hq1).1).2.2.1
          exact shiftNat_injOn b (hS0_gt p hp1) (hS0_gt q hq1) (by rw [← hmulp, ← hmulq, hpq]))
      simpa using hcard'
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (Real.rpow_nonneg hX1pos.le _))
  have hSB_le : (SB.card : ℝ) ≤
      (NpairsSlice X1 h i b (fun _ => True) (fun d => X1 ^ (1 - 1 / u0) < (d : ℝ)) : ℝ) := by
    refine card_filter_le_NpairsSlice hb hbox.2.1
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      (fun p hp => hS0_gt p (Finset.mem_filter.mp hp).1) ?_ (fun _ _ => trivial) ?_
    · intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp0 := Finset.mem_filter.mp hp1.1
      obtain ⟨hpx, _, hmulPh, _, _, _, _, _, _, _, _⟩ := slice_pair_spec hb hbox.2.1 hp0.1
      obtain ⟨_, _, _, hsnle⟩ := shiftNat_eq_of_gt (hS0_gt p hp1.1)
      dsimp only [X1]; rw [le_div_iff₀ hPhpos]
      have h1 : (P : ℝ) ^ h * (sliceM b h p : ℝ) = (shiftNat b p : ℝ) := by exact_mod_cast hmulPh
      have h2 : (shiftNat b p : ℝ) ≤ (p : ℝ) + (Int.natAbs b : ℝ) := by exact_mod_cast hsnle
      have hpxR : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast hpx
      linarith only [h1, h2, hpxR, hbx]
    · intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp0 := Finset.mem_filter.mp hp1.1
      obtain ⟨_, _, _, _, _, _, hqp, heq, _, _, _⟩ := slice_pair_spec hb hbox.2.1 hp0.1
      have heqR : (sliceCofE b h p : ℝ) * (Pplus (sliceM b h p) : ℝ) = (sliceM b h p : ℝ) := by exact_mod_cast heq
      have hx_le_X1sq : (x : ℝ) ^ lam ≤ X1 ^ (2 * lam) := by
        have h1 : (x : ℝ) ^ lam = ((x : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * lam) := by
          rw [← Real.rpow_mul hxpos.le]; congr 1; ring
        rw [h1]; exact Real.rpow_le_rpow (Real.rpow_nonneg hxpos.le _) hX1_lo (by positivity)
      have hqX1 : (Pplus (sliceM b h p) : ℝ) ≤ X1 ^ (2 * lam) := hp0.2.2.trans hx_le_X1sq
      have hu0eq : 1 - 1 / u0 = 1 - 4 * lam := by dsimp only [u0]; field_simp
      have hprod : X1 ^ (1 - 4 * lam) * X1 ^ (2 * lam) = X1 ^ (1 - 2 * lam) := by
        rw [← Real.rpow_add hX1pos]; congr 1; ring
      have hmul1 : X1 ^ (1 - 1 / u0) * (Pplus (sliceM b h p) : ℝ) ≤ X1 ^ (1 - 2 * lam) := by
        rw [hu0eq]; exact (mul_le_mul_of_nonneg_left hqX1 (Real.rpow_nonneg hX1pos.le _)).trans_eq hprod
      have hqpos : (0 : ℝ) < (Pplus (sliceM b h p) : ℝ) := by exact_mod_cast hqp.pos
      exact lt_of_mul_lt_mul_right (by linarith only [hmul1, hp1.2, heqR]) hqpos.le
  have hmain_eq : 20 * K4 * Sb b' * X1 / L ^ 2 * u0 ^ 2 * Real.exp (-u0) *
      ((L2 - KcSatheShift.sb b') ^ i / (Nat.factorial i : ℝ)) =
      (5 / 2) * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) * (Hstar b' x i / (P : ℝ) ^ h) := by
    have hH := Hstar_eq_sieve b' x i
    have hu : u0 ^ 2 = lam⁻¹ ^ 2 / 16 := by dsimp only [u0]; field_simp; ring
    have he : Real.exp (-u0) = Real.exp (-1 / (4 * lam)) := by dsimp only [u0]; rw [neg_div]
    rw [← hH, hu, he]; dsimp only [X1, L, L2]; ring
  have hH0 : 0 ≤ Hstar b' x i / (P : ℝ) ^ h :=
    div_nonneg (le_trans (by have := C2_pos; positivity) hHlow) hPhpos.le
  have hmain_le : (5 / 2) * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) * (Hstar b' x i / (P : ℝ) ^ h) ≤
      (3 * K4) * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) * (Hstar b' x i / (P : ℝ) ^ h) := by
    have : 0 ≤ K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) * (Hstar b' x i / (P : ℝ) ^ h) := by positivity
    linarith only [this]
  have hκe : -(κ + 2) = -(R * Real.log (2 * R + 1)) - 2 := by dsimp only [κ]; ring
  have hSA_err : X1 ^ (1 - 2 * lam) ≤ (ε / 2) * (Hstar b' x i / (P : ℝ) ^ h) := by
    obtain ⟨ho, _⟩ := hx4 x hx4'
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] at ho
    have hX1pow : X1 ^ (1 - 2 * lam) ≤ (2 * (x : ℝ) / (P : ℝ) ^ h) * ((x : ℝ) ^ lam)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hX1pos, Real.rpow_one, Real.rpow_neg hX1pos.le]
      have h1 : (x : ℝ) ^ lam ≤ X1 ^ (2 * lam) := by
        have : (x : ℝ) ^ lam = ((x : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * lam) := by
          rw [← Real.rpow_mul hxpos.le]; congr 1; ring
        rw [this]; exact Real.rpow_le_rpow (Real.rpow_nonneg hxpos.le _) hX1_lo (by positivity)
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hxpos _) h1) hX1pos.le
    have hLinv : ((x : ℝ) ^ lam)⁻¹ ≤ (ε * C2 / 2) * L ^ (-(κ + 2)) := by
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hxpos _)]
      have hLpow_pos : 0 < L ^ (κ + 2) := Real.rpow_pos_of_pos hLpos _
      rw [div_mul_eq_mul_div, one_le_div hLpow_pos]; linarith only [ho]
    calc X1 ^ (1 - 2 * lam) ≤ (2 * (x : ℝ) / (P : ℝ) ^ h) * ((x : ℝ) ^ lam)⁻¹ := hX1pow
      _ ≤ (2 * (x : ℝ) / (P : ℝ) ^ h) * ((ε * C2 / 2) * L ^ (-(κ + 2))) :=
          mul_le_mul_of_nonneg_left hLinv (by positivity)
      _ = (ε / 2) * ((2 * C2 * (x : ℝ) * L ^ (-(R * Real.log (2 * R + 1)) - 2)) / (P : ℝ) ^ h) := by
          rw [hκe]; ring
      _ ≤ (ε / 2) * (Hstar b' x i / (P : ℝ) ^ h) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hHlow hPhpos.le) (by positivity)
  have hiR2 : ((i + 1 : ℕ) : ℝ) ≤ R * L2 + 2 := by push_cast; linarith only [hbox.2.2.2.2]
  have hO := hx3 x hx3' (i + 1) (Nat.succ_pos i) hiR2 ((P : ℝ) ^ h) X1 hPhpos hX1_lo le_rfl
  have hO2 : 2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ)) ≤
      (ε / 2) * (Hstar b' x i / (P : ℝ) ^ h) := by
    calc 2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ))
        ≤ (ε * C2) * ((x : ℝ) / (P : ℝ) ^ h) * L ^ (-(κ + 2)) := hO
      _ = (ε / 2) * ((2 * C2 * (x : ℝ) * L ^ (-(R * Real.log (2 * R + 1)) - 2)) / (P : ℝ) ^ h) := by
          rw [hκe]; ring
      _ ≤ (ε / 2) * (Hstar b' x i / (P : ℝ) ^ h) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hHlow hPhpos.le) (by positivity)
  have hgoal : (3 * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) + ε) * (Hstar b' x i / (P : ℝ) ^ h) =
      3 * K4 * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) * (Hstar b' x i / (P : ℝ) ^ h) +
        ε * (Hstar b' x i / (P : ℝ) ^ h) := by ring
  rw [hmain_eq] at hsu2
  linarith only [hcard, hSA_card, hSB_le, hsu2, hmain_le, hSA_err, hO2, hgoal]

/-! ### 4. Case (2): `p ≥ η x` and `¬ GoodUSlice` -/

private lemma u2_A1_empty {b : ℤ} (hb : b ≠ 0) {η : ℝ} {x k h i : ℕ} (hi : 1 ≤ i)
    (hηx : (Int.natAbs b : ℝ) + 2 ≤ η * (x : ℝ)) :
    let S0 := (slicePset b h i x).filter (fun p : ℕ =>
      η * (x : ℝ) ≤ (p : ℝ) ∧ ¬ GoodUSlice (lam0Of x) b (BOf x) k h p)
    ((S0.filter (fun p : ℕ => ¬ Nat.Coprime (sliceCofE b h p) (Int.natAbs (b * (Pb b : ℤ))))).card : ℝ) = 0 := by
  intro S0
  have hemp : S0.filter (fun p : ℕ => ¬ Nat.Coprime (sliceCofE b h p) (Int.natAbs (b * (Pb b : ℤ)))) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpgt : Int.natAbs b < p := by
      exact_mod_cast (show (Int.natAbs b : ℝ) < (p : ℝ) by linarith only [(Finset.mem_filter.mp hp'.1).2.1, hηx])
    obtain ⟨_, hpp, hmulPh, _, _, _, _, heq, hndvd_e, _, _⟩ :=
      slice_pair_spec hb hi (Finset.mem_filter.mp hp'.1).1
    apply hp'.2
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.coprime_mul_iff_right]
    refine ⟨?_, ((Pb_spec hb).1.coprime_iff_not_dvd.mpr hndvd_e).symm⟩
    by_contra hnc
    obtain ⟨l, hl, hle, hlb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hln : l ∣ shiftNat b p :=
      dvd_trans hle (dvd_trans ⟨Pplus (sliceM b h p), heq.symm⟩ ⟨Pb b ^ h, by rw [mul_comm]; exact hmulPh.symm⟩)
    have hlnZ : (l : ℤ) ∣ ((shiftNat b p : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hln
    rw [(shiftNat_eq_of_gt hpgt).2.1] at hlnZ
    have hlp : l ∣ p := Int.natCast_dvd_natCast.mp (by simpa using dvd_add hlnZ (Int.natCast_dvd.mpr hlb))
    have hpeq : l = p := (Nat.prime_dvd_prime_iff_eq hl hpp).mp hlp
    have hle_b : l ≤ Int.natAbs b := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hlb
    omega
  rw [hemp, Finset.card_empty, Nat.cast_zero]

private lemma u2_A3_bound {b : ℤ} (hb : b ≠ 0) {η ε : ℝ} (hε : 0 < ε)
    {x k h i : ℕ} (hi : 1 ≤ i) (hxpos : 0 < (x : ℝ)) (hLpos : 0 < Real.log (x : ℝ))
    (hPhpos : 0 < (Pb b : ℝ) ^ h) (hlam4 : 4 ≤ lam0Of x)
    (hηx : (Int.natAbs b : ℝ) + 2 ≤ η * (x : ℝ)) (hbx : (Int.natAbs b : ℝ) ≤ (x : ℝ))
    (hexp_ge : 8 / (ε * C2) * Real.log (x : ℝ) ^ (R_of b * Real.log (2 * R_of b + 1) + 2) ≤ Real.exp (lam0Of x))
    (hHlow : 2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(R_of b * Real.log (2 * R_of b + 1)) - 2) ≤
      Hstar (b * (Pb b : ℤ)) x i) :
    let S0 := (slicePset b h i x).filter (fun p : ℕ =>
      η * (x : ℝ) ≤ (p : ℝ) ∧ ¬ GoodUSlice (lam0Of x) b (BOf x) k h p)
    let A3 := S0.filter (fun p : ℕ => ∃ l : ℕ, l.Prime ∧ Real.exp (lam0Of x) < (l : ℝ) ∧ l ^ 2 ∣ sliceM b h p)
    (A3.card : ℝ) ≤ (ε / 4) * (Hstar (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  intro S0 A3
  set P : ℕ := Pb b
  set b' : ℤ := b * (P : ℤ)
  set L : ℝ := Real.log (x : ℝ)
  set κ : ℝ := R_of b * Real.log (2 * R_of b + 1)
  set X1 : ℝ := 2 * (x : ℝ) / (P : ℝ) ^ h
  have hS0_gt : ∀ p ∈ S0, Int.natAbs b < p := fun p hp => by
    exact_mod_cast (show (Int.natAbs b : ℝ) < (p : ℝ) by linarith only [(Finset.mem_filter.mp hp).2.1, hηx])
  have hexp2 : 2 ≤ Real.exp (lam0Of x) := by have := Real.add_one_le_exp (lam0Of x); linarith only [this, hlam4]
  have hY1 : 1 ≤ Nat.floor (Real.exp (lam0Of x)) := Nat.le_floor (by push_cast; linarith only [hexp2])
  have hfl_ge : Real.exp (lam0Of x) / 2 ≤ (Nat.floor (Real.exp (lam0Of x)) : ℝ) := by
    have := Nat.sub_one_lt_floor (Real.exp (lam0Of x)); linarith only [this, hexp2]
  have hc3 : (A3.card : ℝ) ≤ (Nat.floor X1 : ℝ) / (Nat.floor (Real.exp (lam0Of x)) : ℝ) := by
    refine le_trans ?_ (bad_count (Nat.floor X1) _ hY1)
    apply Nat.cast_le.mpr
    refine Finset.card_le_card_of_injOn (sliceM b h) ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpgt := hS0_gt p hp'.1
      obtain ⟨hpx, _, hmulPh, hndvd, _, _, _, _, _, _, _⟩ :=
        slice_pair_spec hb hi (Finset.mem_filter.mp hp'.1).1
      obtain ⟨_, _, _, hsnle⟩ := shiftNat_eq_of_gt hpgt
      have hm0 : sliceM b h p ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
      have hmX1 : (sliceM b h p : ℝ) ≤ X1 := by
        dsimp only [X1]; rw [le_div_iff₀ hPhpos]
        have h1 : (P : ℝ) ^ h * (sliceM b h p : ℝ) = (shiftNat b p : ℝ) := by exact_mod_cast hmulPh
        have h2 : (shiftNat b p : ℝ) ≤ (p : ℝ) + (Int.natAbs b : ℝ) := by exact_mod_cast hsnle
        have hpxR : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast hpx
        linarith only [h1, h2, hpxR, hbx]
      obtain ⟨l, hl, hlY, hld⟩ := hp'.2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor hmX1), hm0, l, hl,
        (Nat.floor_lt (Real.exp_pos _).le).mpr hlY, hld⟩
    · intro p hp q hq hpq
      have hp1 := (Finset.mem_filter.mp hp).1; have hq1 := (Finset.mem_filter.mp hq).1
      have hmulp := (slice_pair_spec hb hi (Finset.mem_filter.mp hp1).1).2.2.1
      have hmulq := (slice_pair_spec hb hi (Finset.mem_filter.mp hq1).1).2.2.1
      exact shiftNat_injOn b (hS0_gt p hp1) (hS0_gt q hq1) (by rw [← hmulp, ← hmulq, hpq])
  have h1 : (A3.card : ℝ) ≤ 4 * ((x : ℝ) / (P : ℝ) ^ h) / Real.exp (lam0Of x) := by
    have hflX : (Nat.floor X1 : ℝ) ≤ 2 * ((x : ℝ) / (P : ℝ) ^ h) :=
      (Nat.floor_le (by positivity)).trans (by dsimp only [X1]; ring_nf; exact le_rfl)
    calc (A3.card : ℝ) ≤ (Nat.floor X1 : ℝ) / (Nat.floor (Real.exp (lam0Of x)) : ℝ) := hc3
      _ ≤ (2 * ((x : ℝ) / (P : ℝ) ^ h)) / (Real.exp (lam0Of x) / 2) :=
          div_le_div₀ (by positivity) hflX (by positivity) hfl_ge
      _ = 4 * ((x : ℝ) / (P : ℝ) ^ h) / Real.exp (lam0Of x) := by ring
  have h2 : 4 * ((x : ℝ) / (P : ℝ) ^ h) / Real.exp (lam0Of x) ≤
      (ε / 4) * ((2 * C2 * (x : ℝ) * L ^ (-(κ + 2))) / (P : ℝ) ^ h) := by
    have hdiv : 4 * ((x : ℝ) / (P : ℝ) ^ h) / Real.exp (lam0Of x) ≤
        4 * ((x : ℝ) / (P : ℝ) ^ h) / (8 / (ε * C2) * L ^ (κ + 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by have := C2_pos; positivity) hexp_ge
    have heq : 4 * ((x : ℝ) / (P : ℝ) ^ h) / (8 / (ε * C2) * L ^ (κ + 2)) =
        (ε / 4) * ((2 * C2 * (x : ℝ) * L ^ (-(κ + 2))) / (P : ℝ) ^ h) := by
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
      have hCne : C2 ≠ 0 := C2_pos.ne'
      field_simp; ring
    linarith only [hdiv, heq]
  have hκe : -(κ + 2) = -(R_of b * Real.log (2 * R_of b + 1)) - 2 := by dsimp only [κ]; ring
  rw [hκe] at h2
  exact (h1.trans h2).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hHlow hPhpos.le) (by positivity))

lemma slice_U2_log (b : ℤ) (hb : b ≠ 0) (hbe : Even b) (k : ℕ) (hk : 1 ≤ k) :
    ∀ Hc : ℝ, 0 ≤ Hc →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε →
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, InSliceBoxLog b Hc x h i →
      (((slicePset b h i x).filter (fun p : ℕ =>
          η * (x : ℝ) ≤ (p : ℝ) ∧ ¬ GoodUSlice (lam0Of x) b (BOf x) k h p)).card : ℝ) ≤
        ε * (Hstar (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  set P : ℕ := Pb b
  set b' : ℤ := b * (P : ℤ)
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hbe' : Even b' := mul_Pb_even hbe
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hP3 : 3 ≤ P := Pb_ge_three hb hbe
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  set R : ℝ := R_of b
  have hR : 0 < R := R_of_pos b
  set R' : ℝ := R'_of b
  have hRR' : R < R' := R_of_lt_R'_of b
  have hR'0 : 0 < R' := R'_of_pos b
  obtain ⟨K4, hK4, x0_s, hsu⟩ := sieve_unif_slice b hb hbe
  obtain ⟨K3, hK3, x0_m, hms⟩ := Conjectures.Goldbach.KcOmegaMertensSmooth R' hR'0
  set Rp' : ℝ := (R' + (pR R' : ℝ)) / 2
  have hR'p : R' < Rp' := by have := lt_pR R'; dsimp only [Rp']; linarith only [this]
  have h1m : 0 < 1 - R' / Rp' := by rw [sub_pos, div_lt_one (by linarith only [hR'0, hR'p])]; exact hR'p
  set γ : ℝ := min (1 / (40 * (k : ℝ))) (min (1 / 2) (1 - R' / Rp'))
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hγ0 : 0 < γ := lt_min (by positivity) (lt_min (by norm_num) h1m)
  have hγ1 : γ ≤ 1 / (40 * (k : ℝ)) := min_le_left _ _
  have hγh : γ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hγ2 : γ ≤ 1 - R' / Rp' := le_trans (min_le_right _ _) (min_le_right _ _)
  set K2 : ℝ := 2880 * (k : ℝ) * (K3 + K4)
  have hK2pos : 0 < K2 := by positivity
  intro Hc hHc η hη hη4 lam hl0 hl8 ε hε
  set κ : ℝ := R * Real.log (2 * R + 1)
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith only [hR]))
  set β : ℝ := Hc * Real.log (P : ℝ)
  obtain ⟨x1, hx1⟩ := Hstar_lower b' R hR
  have hτ : 0 < 1 - R / R' := by rw [sub_pos, div_lt_one hR'0]; exact hRR'
  obtain ⟨x2, hx2⟩ := sb_small b' (1 - R / R') hτ
  obtain ⟨x3, hx3⟩ := Vblk_tp_lower b' hb' k hk
  obtain ⟨x4, hx4⟩ := oterm_slice R (κ + 2) (ε * C2 / (2 * (k : ℝ))) hR (by positivity)
    (by have := C2_pos; positivity)
  obtain ⟨x5, hx5⟩ := ev_exp_lam0_ge (κ + 2) (8 / (ε * C2)) (by positivity) (by have := C2_pos; positivity)
  obtain ⟨x6, hx6⟩ := ev_log_ge ((1 / lam + 1) ^ 2)
  obtain ⟨x7, hx7⟩ := KOA2LFull.ev_log_log_le_sqrt_log R
  obtain ⟨x9, hx9⟩ := ev_log_rpow_le_c_rpow β 1 (1 / 2) one_pos (by norm_num)
  obtain ⟨x10, hx10⟩ := ev_log2_ge (max 1 ((3 / γ) * Real.log (4 * K2 / ε + 1)))
  set Xmin : ℝ := max (max x0_s x0_m) (max (((Int.natAbs b : ℝ) + 2) / η) (max (Int.natAbs b' : ℝ) 4))
  refine ⟨max (max (max (max x1 x2) (max x3 x4)) (max (max x5 x6) x7))
    (max (max x9 x10) (⌈Xmin⌉₊ + 1)), ?_⟩
  intro x hx h i hbox
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx6' : x6 ≤ x := by omega
  have hx7' : x7 ≤ x := by omega
  have hx9' : x9 ≤ x := by omega
  have hx10' : x10 ≤ x := by omega
  have hxXmin : Xmin ≤ (x : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Xmin⌉₊ ≤ x by omega))
  obtain ⟨hL2, hH⟩ := hx1 x hx1'
  obtain ⟨_, hsb⟩ := hx2 x hx2'
  obtain ⟨hlam4, h4kB, hVtp⟩ := hx3 x hx3'
  obtain ⟨hL1, _, hexp_ge⟩ := hx5 x hx5'
  have hLlam : (1 / lam + 1) ^ 2 ≤ Real.log (x : ℝ) := hx6 x hx6'
  have hu0_bnd : R * Real.log (Real.log (x : ℝ)) + 2 ≤ Real.log (x : ℝ) ^ (1 / 2 : ℝ) := hx7 x hx7'
  have hL2_g := hx10 x hx10'
  set L := Real.log (x : ℝ)
  set L2 := Real.log L
  have hLpos : 0 < L := by linarith only [hL1]
  have hx_s : x0_s ≤ (x : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxXmin
  have hx_m : x0_m ≤ (x : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxXmin
  have hx_bη : ((Int.natAbs b : ℝ) + 2) / η ≤ (x : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxXmin
  have hb'x : (Int.natAbs b' : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hx4r : (4 : ℝ) ≤ (x : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxXmin
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith only [hx4r]
  have hηx : (Int.natAbs b : ℝ) + 2 ≤ η * (x : ℝ) := by linarith only [(div_le_iff₀ hη).mp hx_bη]
  have hbx : (Int.natAbs b : ℝ) ≤ (x : ℝ) := by nlinarith only [hηx, hη4, hxpos]
  have hPhpos : 0 < (P : ℝ) ^ h := pow_pos hPpos h
  have hPh1 : (1 : ℝ) ≤ (P : ℝ) ^ h := one_le_pow₀ (by exact_mod_cast hP1)
  have hPh_x12 : (P : ℝ) ^ h ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := Ph_le_L_rpow hP1 hLpos hbox.2.2.1
    have h2 := hx9 x hx9'; linarith only [h1, h2]
  have hHlow := hH i hbox.2.1 hbox.2.2.2.2
  have hH0 : 0 ≤ Hstar b' x i / (P : ℝ) ^ h :=
    div_nonneg (le_trans (by have := C2_pos; positivity) hHlow) hPhpos.le
  have hm : (R / R') * L2 ≤ mb b' x := by
    rw [mb]; have : (1 - R / R') * L2 = L2 - (R / R') * L2 := by ring
    dsimp only [L, L2] at *; linarith only [hsb, this]
  have hi_m : (i : ℝ) ≤ R' * mb b' x := by
    have e1 : R * L2 = R' * ((R / R') * L2) := by field_simp
    exact hbox.2.2.2.2.trans (by rw [e1]; exact mul_le_mul_of_nonneg_left hm hR'0.le)
  set lam0 := lam0Of x
  set B := BOf x
  have hM : MarksBelow lam lam0 x B := marks_below lam x hL1 hxpos (small_pow5 lam L hl0 hL1 hLlam)
  have hxlam : (x : ℝ) ^ lam ≤ (x : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx4r]) (by linarith only [hl8])).trans_eq (Real.rpow_one _)
  set u0 : ℝ := 2 + γ * (i : ℝ) / 2
  have hu0_lo : 2 ≤ u0 := by
    dsimp only [u0]
    have : 0 ≤ γ * (i : ℝ) := by positivity
    linarith
  have hu0_hi : u0 ≤ L ^ (1 / 2 : ℝ) := by
    have h1 : γ * (i : ℝ) ≤ (1 / 2) * (R * L2) :=
      mul_le_mul hγh hbox.2.2.2.2 (Nat.cast_nonneg _) (by norm_num)
    have hRL2 : 0 ≤ R * L2 := mul_nonneg hR.le (by linarith only [hL2])
    dsimp only [u0]; linarith only [h1, hu0_bnd, hRL2]
  set X1 : ℝ := 2 * (x : ℝ) / (P : ℝ) ^ h
  have hX1_lo : (x : ℝ) ^ (1 / 2 : ℝ) ≤ X1 := by
    dsimp only [X1]; rw [le_div_iff₀ hPhpos]
    have hsplit : (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have h1 := mul_le_mul_of_nonneg_left hPh_x12 (Real.rpow_nonneg hxpos.le (1 / 2 : ℝ))
    linarith only [h1, hsplit, hxpos]
  have hX1_hi : X1 ≤ 3 * (x : ℝ) := by
    dsimp only [X1]; have := div_le_self (show 0 ≤ 2 * (x : ℝ) by positivity) hPh1; linarith only [this, hxpos]
  have hdivR' : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b' :=
    RCond_dvd_mid (RCond_mul_Pb hb hbe)
  have hMr : ∀ V : Finset ℕ, (∀ p ∈ V, Nat.Prime p ∧ Odd p ∧ (p : ℝ) ≤ x ∧ ¬ ((p : ℤ) ∣ b')) →
      γ * (mb b' x + 2) ≤ ∑ p ∈ V, tpb b' p →
      (∑ d ∈ (Finset.range (Nat.floor ((3 * (x : ℝ)) ^ (i : ℝ)) + 1)).filter
          (fun e : ℕ => (∀ p ∈ e.primeFactors, ((p : ℕ) : ℝ) ≤ (x : ℝ)) ∧ ∀ p ∈ V, ¬ (p ∣ e)),
        if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = i then wb false b' d / (d : ℝ) else 0) ≤
        K3 * Real.exp (-γ * (i : ℝ)) * (mb b' x ^ i / (Nat.factorial i : ℝ)) := by
    intro V hV hsum
    have h1 := (hms (x : ℝ) hx_m b' hb' hb'x i (by simpa only [mb, KcSatheShift.sb] using hi_m)).2.2.2 hdivR'
    simpa only [hbe', ↓reduceIte, add_zero, wb, mb, KcSatheShift.sb, tpb, Bool.false_eq_true] using
      h1.2.2 γ hγ0 hγ2 V hV (by simpa only [mb, KcSatheShift.sb, tpb] using hsum)
  have hsu1 := fun S : ℕ → Prop =>
    (hsu (x : ℝ) hx_s h i hbox.1 (by simpa only [mb] using hi_m) X1 u0 hX1_lo hX1_hi hu0_lo hu0_hi S).1
  set S0 := (slicePset b h i x).filter (fun p : ℕ =>
    η * (x : ℝ) ≤ (p : ℝ) ∧ ¬ GoodUSlice lam0 b B k h p)
  have hS0_gt : ∀ p ∈ S0, Int.natAbs b < p := fun p hp => by
    exact_mod_cast (show (Int.natAbs b : ℝ) < (p : ℝ) by linarith only [(Finset.mem_filter.mp hp).2.1, hηx])
  set A1 := S0.filter (fun p : ℕ => ¬ Nat.Coprime (sliceCofE b h p) (Int.natAbs b'))
  set A3 := S0.filter (fun p : ℕ => ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ sliceM b h p)
  let Mi : ℕ → Finset ℕ := fun t =>
    S0.filter (fun p : ℕ => ∀ u, blkA B k t ≤ u → u ≤ blkB B k t → omegaI lam0 b' u (sliceCofE b h p) = 0)
  have hcard_split : (S0.card : ℝ) ≤ (A1.card : ℝ) + (A3.card : ℝ) +
      ∑ t ∈ Finset.range k, ((Mi t).card : ℝ) := by
    have hcov : S0 ⊆ A1 ∪ (A3 ∪ (Finset.range k).biUnion Mi) := by
      intro p hp
      have hng : ¬ GoodUSlice lam0 b B k h p := (Finset.mem_filter.mp hp).2.2
      by_cases h1 : Nat.Coprime (sliceCofE b h p) (Int.natAbs b')
      · by_cases h3 : ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ sliceM b h p
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h3⟩))
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          have h4 : ¬ (∀ t, t < k → ∃ u, blkA B k t ≤ u ∧ u ≤ blkB B k t ∧
              1 ≤ omegaI lam0 b' u (sliceCofE b h p)) := fun h' => hng ⟨h1, h3, h'⟩
          push Not at h4; obtain ⟨t, htk, ht⟩ := h4
          exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr htk, Finset.mem_filter.mpr
            ⟨hp, fun u ha hc => by have := ht u ha hc; omega⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le A3 ((Finset.range k).biUnion Mi)
    have h3 : ((Finset.range k).biUnion Mi).card ≤ ∑ t ∈ Finset.range k, (Mi t).card := Finset.card_biUnion_le
    exact_mod_cast (show S0.card ≤ A1.card + A3.card + ∑ t ∈ Finset.range k, (Mi t).card by omega)
  have hA1 : (A1.card : ℝ) = 0 := u2_A1_empty hb hbox.2.1 hηx
  have hA3_err : (A3.card : ℝ) ≤ (ε / 4) * (Hstar b' x i / (P : ℝ) ^ h) :=
    u2_A3_bound hb hε hbox.2.1 hxpos hLpos hPhpos hlam4 hηx hbx hexp_ge hHlow
  set TT : ℝ := (L2 - KcSatheShift.sb b') ^ i / (Nat.factorial i : ℝ)
  have hm0 : 0 ≤ L2 - KcSatheShift.sb b' :=
    (show 0 ≤ (R / R') * L2 by positivity).trans (by simpa only [mb] using hm)
  have hTT0 : 0 ≤ TT := div_nonneg (pow_nonneg hm0 i) (by positivity)
  have hH_id : Sb b' * ((x : ℝ) / (P : ℝ) ^ h) / L ^ 2 * TT = Hstar b' x i / (P : ℝ) ^ h := by
    dsimp only [TT, L, L2]; rw [← Hstar_eq_sieve b' x i]; ring
  have hMi : ∀ t ∈ Finset.range k, ((Mi t).card : ℝ) ≤
      2880 * (K3 + K4) * Real.exp (-γ * (i : ℝ) / 3) * (Hstar b' x i / (P : ℝ) ^ h) +
        2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ)) := by
    intro t ht
    have htk : t < k := Finset.mem_range.mp ht
    set V := Vblk lam0 b' B k t
    have hV1 : ∀ p ∈ V, Nat.Prime p ∧ Odd p ∧ (p : ℝ) ≤ x ∧ ¬ ((p : ℤ) ∣ b') := by
      intro p hp
      obtain ⟨u, h1, h2, hpu⟩ := mem_Vblk lam0 b' B k t p hp
      obtain ⟨_, hp2, hpp, hpb⟩ := mark_gt lam0 (by linarith only [hlam4]) b' u p hpu
      have hu1 : 1 ≤ u := le_trans (by unfold blkA; omega) h1
      have huB : u ≤ B := le_trans h2 (blk_le B k t hk htk)
      have hple : (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ u : ℝ) * lam0) := (Finset.mem_filter.mp hpu).2.2.2.1
      exact ⟨hpp, hpp.odd_of_ne_two (by omega), le_trans (le_trans hple (hM u hu1 huB).le) hxlam, hpb⟩
    have hV2 : γ * (mb b' x + 2) ≤ ∑ p ∈ V, tpb b' p := by
      have hm2 : 0 ≤ mb b' x + 2 := by linarith only [hm0, show mb b' x = L2 - KcSatheShift.sb b' from rfl]
      exact le_trans (mul_le_mul_of_nonneg_right hγ1 hm2) (hVtp t htk)
    set Si : ℕ → Prop := fun e => ∀ p ∈ V, ¬ (p ∣ e)
    have hMrV := hMr V hV1 hV2
    have hsuV := hsu1 Si
    have hXeq : X1 = 2 * ((x : ℝ) / (P : ℝ) ^ h) := by dsimp only [X1]; ring
    have hsuV' : (NpairsSlice X1 h i b Si (fun _ => True) : ℝ) ≤
        20 * Sb b' * (2 * ((x : ℝ) / (P : ℝ) ^ h)) / L ^ 2 *
          (u0 ^ 2 * MxSlice b' (x : ℝ) i Si + K4 * u0 ^ 2 * Real.exp (-u0) * TT) +
          2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ)) := by
      simpa only [hXeq] using hsuV
    refine u2_arith ?_ hsuV' ?_ hH_id rfl (by positivity)
      (Sb_nonneg b') (by positivity) hTT0 (by linarith only [hK3]) (by linarith only [hK4])
    · refine card_filter_le_NpairsSlice hb hbox.2.1
        (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        (fun p hp => hS0_gt p (Finset.mem_filter.mp hp).1) ?_ ?_ (fun _ _ => trivial)
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        obtain ⟨hpx, _, hmulPh, _, _, _, _, _, _, _, _⟩ := slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hp'.1).1
        obtain ⟨_, _, _, hsnle⟩ := shiftNat_eq_of_gt (hS0_gt p hp'.1)
        dsimp only [X1]; rw [le_div_iff₀ hPhpos]
        have h1 : (P : ℝ) ^ h * (sliceM b h p : ℝ) = (shiftNat b p : ℝ) := by exact_mod_cast hmulPh
        have h2 : (shiftNat b p : ℝ) ≤ (p : ℝ) + (Int.natAbs b : ℝ) := by exact_mod_cast hsnle
        have hpxR : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast hpx
        linarith only [h1, h2, hpxR, hbx]
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have he1 := (slice_pair_spec hb hbox.2.1 (Finset.mem_filter.mp hp'.1).1).2.2.2.2.2.1
        exact not_dvd_of_miss lam0 b' B k t (sliceCofE b h p) he1 hp'.2
    · refine le_trans (le_of_eq ?_)
        ((Mx_le_Mr (x : ℝ) (by linarith only [hx4r]) i (wb false b')
          (wb_nonneg false b') Si V (fun _ _ hd => hd)).trans (by simpa only [mb] using hMrV))
      unfold MxSlice; refine Finset.sum_congr rfl fun d _ => ?_; split_ifs <;> rfl
  have hsumMi : ∑ t ∈ Finset.range k, ((Mi t).card : ℝ) ≤
      K2 * Real.exp (-γ * (i : ℝ) / 3) * (Hstar b' x i / (P : ℝ) ^ h) +
        (k : ℝ) * (2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ))) := by
    calc ∑ t ∈ Finset.range k, ((Mi t).card : ℝ)
        ≤ ∑ _t ∈ Finset.range k, (2880 * (K3 + K4) * Real.exp (-γ * (i : ℝ) / 3) *
            (Hstar b' x i / (P : ℝ) ^ h) +
            2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ))) := Finset.sum_le_sum hMi
      _ = (k : ℝ) * (2880 * (K3 + K4) * Real.exp (-γ * (i : ℝ) / 3) *
            (Hstar b' x i / (P : ℝ) ^ h) +
            2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = _ := by dsimp only [K2]; ring
  have hiR2 : ((i + 1 : ℕ) : ℝ) ≤ R * L2 + 2 := by push_cast; linarith only [hbox.2.2.2.2]
  have hO := hx4 x hx4' (i + 1) (Nat.succ_pos i) hiR2 ((P : ℝ) ^ h) X1 hPhpos hX1_lo le_rfl
  have hκe : -(κ + 2) = -(R * Real.log (2 * R + 1)) - 2 := by dsimp only [κ]; ring
  have hOk : (k : ℝ) * (2 * ((i + 1 : ℕ) : ℝ) * X1 ^ (1 - 1 / ((i + 1 : ℕ) : ℝ))) ≤
      (ε / 4) * (Hstar b' x i / (P : ℝ) ^ h) := by
    have h1 := mul_le_mul_of_nonneg_left hO hkpos.le
    have heq : (k : ℝ) * ((ε * C2 / (2 * (k : ℝ))) * ((x : ℝ) / (P : ℝ) ^ h) * L ^ (-(κ + 2))) =
        (ε / 4) * ((2 * C2 * (x : ℝ) * L ^ (-(R * Real.log (2 * R + 1)) - 2)) / (P : ℝ) ^ h) := by
      rw [hκe]; field_simp; ring
    rw [heq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hHlow hPhpos.le) (by positivity))
  have hK2exp : K2 * Real.exp (-γ * (i : ℝ) / 3) ≤ ε / 4 := by
    have hL2g : (3 / γ) * Real.log (4 * K2 / ε + 1) ≤ L2 := le_trans (le_max_right _ _) hL2_g
    have hi_ge_L2 : L2 ≤ (i : ℝ) := by
      have hP3R : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP3
      have hL20 : 0 ≤ L2 := by linarith only [le_trans (le_max_left _ _) hL2_g]
      nlinarith only [hbox.2.2.2.1, hP3R, hL20]
    have hlog_le : Real.log (4 * K2 / ε + 1) ≤ γ * (i : ℝ) / 3 := by
      have h2 := mul_le_mul_of_nonneg_left (hL2g.trans hi_ge_L2) (show 0 ≤ γ / 3 by positivity)
      have e : γ / 3 * (3 / γ * Real.log (4 * K2 / ε + 1)) = Real.log (4 * K2 / ε + 1) := by field_simp
      rw [e] at h2; linarith only [h2]
    have hexp_le : Real.exp (-γ * (i : ℝ) / 3) ≤ (4 * K2 / ε + 1)⁻¹ := by
      rw [show -γ * (i : ℝ) / 3 = -(γ * (i : ℝ) / 3) by ring, Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      calc 4 * K2 / ε + 1 = Real.exp (Real.log (4 * K2 / ε + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (γ * (i : ℝ) / 3) := Real.exp_le_exp.mpr hlog_le
    have hinv_le : (4 * K2 / ε + 1)⁻¹ ≤ ε / (4 * K2) := by
      rw [show ε / (4 * K2) = (4 * K2 / ε)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) (by linarith only)
    calc K2 * Real.exp (-γ * (i : ℝ) / 3)
        ≤ K2 * (ε / (4 * K2)) := mul_le_mul_of_nonneg_left (hexp_le.trans hinv_le) hK2pos.le
      _ = ε / 4 := by field_simp
  have hMi_exp : K2 * Real.exp (-γ * (i : ℝ) / 3) * (Hstar b' x i / (P : ℝ) ^ h) ≤
      (ε / 4) * (Hstar b' x i / (P : ℝ) ^ h) := mul_le_mul_of_nonneg_right hK2exp hH0
  have hεH : 0 ≤ ε * (Hstar b' x i / (P : ℝ) ^ h) := mul_nonneg hε.le hH0
  linarith only [hcard_split, hA1, hA3_err, hsumMi, hOk, hMi_exp, hεH]

/-! ### 5. Prime-side upper-difference bound and `slicePset_asymp_log` -/

theorem slice_U_bound_log (b : ℤ) (hb : b ≠ 0) (hbe : Even b) (k : ℕ) (hk : 1 ≤ k) :
    ∃ K : ℝ, 1 ≤ K ∧
    ∀ Hc : ℝ, 0 ≤ Hc →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε →
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, InSliceBoxLog b Hc x h i →
      ((slicePset b h i x).card : ℝ) ≤
        (∑ p ∈ primesI η x, WSlice lam (lam0Of x) b (BOf x) k h i x (shiftNat b p)) +
        (K * η + K * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) + ε) *
          (Hstar (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  set P : ℕ := Pb b
  set b' : ℤ := b * (P : ℤ)
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  obtain ⟨K4, hK4, H4⟩ := slice_U4_log b hb hbe
  obtain ⟨K3, hK3, H3⟩ := slice_U3_log b hb hbe
  refine ⟨K3 + K4, by linarith only [hK3, hK4], ?_⟩
  intro Hc hHc η hη hη4 lam hl0 hl8 ε hε
  obtain ⟨x2, G2⟩ := slice_U2_log b hb hbe k hk Hc hHc η hη hη4 lam hl0 hl8 (ε / 3) (by positivity)
  obtain ⟨x3, G3⟩ := H3 Hc hHc η hη hη4 lam hl0 hl8 (ε / 3) (by positivity)
  obtain ⟨x4, G4⟩ := H4 Hc hHc η hη hη4 (ε / 3) (by positivity)
  obtain ⟨x5, hx5⟩ := Vblk_tp_lower b' hb' k hk
  obtain ⟨x6, hx6⟩ := ev_log_ge (max ((1 / lam + 1) ^ 2) 1)
  obtain ⟨x7, hx7⟩ := Hstar_lower b' (R_of b) (R_of_pos b)
  obtain ⟨x8, hx8⟩ := ev_exp_lam0_ge 0 ((P : ℝ) + 1) le_rfl (by positivity)
  obtain ⟨x9, hx9⟩ := KOA2LFull.ev_rpow_ge ((P : ℝ) + 1) lam hl0
  refine ⟨max (max (max x2 x3) (max x4 x5)) (max (max x6 x7) (max x8 (max x9 4))), ?_⟩
  intro x hx h i hbox
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx6' : x6 ≤ x := by omega
  have hx7' : x7 ≤ x := by omega
  have hx8' : x8 ≤ x := by omega
  have hx9' : x9 ≤ x := by omega
  obtain ⟨hlam4, h4kB, _⟩ := hx5 x hx5'
  have hLb := hx6 x hx6'
  have c2 := G2 x hx2' h i hbox
  have c3 := G3 x hx3' h i hbox
  have c4 := G4 x hx4' h i hbox
  set H := Hstar b' x i / (P : ℝ) ^ h
  set lam0 := lam0Of x
  set B := BOf x
  set L := Real.log (x : ℝ)
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hLb
  have hLlam : (1 / lam + 1) ^ 2 ≤ L := le_trans (le_max_left _ _) hLb
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hPhpos : 0 < (P : ℝ) ^ h := pow_pos hPpos h
  have hM : MarksBelow lam lam0 x B := marks_below lam x hL1 hxpos (small_pow5 lam L hl0 hL1 hLlam)
  have hkB : k ≤ B := by omega
  have hmark : Real.exp (((2 : ℕ) ^ B : ℝ) * lam0) < (x : ℝ) ^ lam := hM B (by omega) le_rfl
  obtain ⟨_, _, hexpP⟩ := hx8 x hx8'
  have hP_lam0 : (P : ℝ) ≤ Real.exp lam0 := by rw [Real.rpow_zero, mul_one] at hexpP; linarith only [hexpP]
  have hP_xlam : (P : ℝ) < (x : ℝ) ^ lam := lt_of_lt_of_le (by linarith only) (hx9 x hx9')
  have hx1_lam : 1 ≤ (x : ℝ) ^ lam := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) hl0.le
  have hH0 : 0 ≤ H := by
    obtain ⟨_, hHl⟩ := hx7 x hx7'
    have h1 := hHl i hbox.2.1 hbox.2.2.2.2
    have hlow : 0 ≤ 2 * C2 * (x : ℝ) * L ^ (-(R_of b * Real.log (2 * R_of b + 1)) - 2) := by
      have := C2_pos; have := Real.rpow_nonneg (by linarith only [hL1]) (-(R_of b * Real.log (2 * R_of b + 1)) - 2)
      positivity
    exact div_nonneg (hlow.trans h1) hPhpos.le
  set Ps := slicePset b h i x
  set G1 := Ps.filter (fun p : ℕ => p ∈ primesI η x ∧ (x : ℝ) ^ lam < (Pplus (sliceM b h p) : ℝ) ∧
    GoodUSlice lam0 b B k h p)
  set b2 := Ps.filter (fun p : ℕ => η * (x : ℝ) ≤ (p : ℝ) ∧ ¬ GoodUSlice lam0 b B k h p)
  set b3 := Ps.filter (fun p : ℕ => η * (x : ℝ) ≤ (p : ℝ) ∧ (Pplus (sliceM b h p) : ℝ) ≤ (x : ℝ) ^ lam)
  set b4 := Ps.filter (fun p : ℕ => (p : ℝ) < η * (x : ℝ))
  have hcard : (Ps.card : ℝ) ≤ G1.card + b2.card + b3.card + b4.card := by
    have hcover : Ps ⊆ G1 ∪ (b2 ∪ (b3 ∪ b4)) := by
      intro p hp
      by_cases h4 : (p : ℝ) < η * (x : ℝ)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h4⟩)))
      · push Not at h4
        by_cases hg : GoodUSlice lam0 b B k h p
        · by_cases hq : (x : ℝ) ^ lam < (Pplus (sliceM b h p) : ℝ)
          · obtain ⟨hpx, hpp, _⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨hp, Finset.mem_filter.mpr ⟨hpx, hpp, h4⟩, hq, hg⟩)
          · push Not at hq
            exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h4, hq⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h4, hg⟩))
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le b2 (b3 ∪ b4)
    have h3 := Finset.card_union_le b3 b4
    exact_mod_cast (show Ps.card ≤ G1.card + b2.card + b3.card + b4.card by omega)
  have hW1 : ∀ p ∈ G1, WSlice lam lam0 b B k h i x (shiftNat b p) = 1 := by
    intro p hp
    obtain ⟨hpP, _, hqlam, hcop, hfl, hhit⟩ := Finset.mem_filter.mp hp
    have hex : ExactPow P h (shiftNat b p) := (Finset.mem_filter.mp hpP).2.2.1
    obtain ⟨_, _, _, _, _, he1, hqp, heq, _, hle, hΩ⟩ := slice_pair_spec hb hbox.2.1 hpP
    rw [WSlice_eq_Wfun hb (by linarith only [hlam4]) hP_lam0 hP_xlam hx1_lam,
      ite_eq_left_of_eq_true _ _ (eq_true hex)]
    change Wfun false lam lam0 b' B k i x (sliceM b h p) = 1
    rw [← heq]
    have hgap : ∀ t, t + 1 < k → blkB B k t + 3 ≤ blkA B k (t + 1) := by
      intro t _; have hw : 3 ≤ B / k := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
      unfold blkA blkB
      have : (t + 1) * (B / k) = t * (B / k) + B / k := by ring
      omega
    have hhit' : ∀ t, t < k → ∃ u ∈ Hn lam0 b' B (sliceCofE b h p), blkA B k t ≤ u ∧ u ≤ blkB B k t := by
      intro t ht; obtain ⟨u, h1, h2, h3⟩ := hhit t ht
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, le_trans h2 (blk_le B k t hk ht)⟩, h3⟩, h1, h2⟩
      unfold blkA at h1; omega
    have htyp := typical_of_blocks lam0 b' B (sliceCofE b h p) k (blkA B k) (blkB B k) hgap hhit'
    apply Wfun_eq_one false lam lam0 b' B k i x (sliceCofE b h p) (Pplus (sliceM b h p)) hb'
      (by linarith only [hlam4]) hk hkB hmark hqp hqlam (by omega) hle hΩ hcop
    · intro hf; cases hf
    · intro l ⟨u, _, _, hl⟩ hl2
      apply hfl
      have hlp : l.Prime := (Finset.mem_filter.mp hl).2.1
      have hlo : Real.exp (((2 : ℕ) ^ (u - 1) : ℝ) * lam0) < (l : ℝ) := (Finset.mem_filter.mp hl).2.2.1
      have hge := exp_le_mark lam0 (by linarith only [hlam4]) (u - 1)
      refine ⟨l, hlp, lt_of_le_of_lt hge hlo, ?_⟩
      rw [← heq]; exact Dvd.dvd.mul_right hl2 _
    · intro t ht; exact (htyp t (Finset.mem_range.mp ht)).1
  have hG1W : (G1.card : ℝ) ≤ ∑ p ∈ primesI η x, WSlice lam lam0 b B k h i x (shiftNat b p) := by
    have hsubI : G1 ⊆ primesI η x := fun p hp => (Finset.mem_filter.mp hp).2.1
    calc (G1.card : ℝ) = ∑ p ∈ G1, WSlice lam lam0 b B k h i x (shiftNat b p) := by
          rw [Finset.sum_congr rfl hW1]; simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubI (fun _ _ _ => WSlice_nonneg _ _ _ _ _ _ _ _ _)
  set d := lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam))
  have hd0 : 0 ≤ d := by positivity
  have e3 : K3 * d * H ≤ (K3 + K4) * d * H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hK4]) hd0) hH0
  have e4 : K4 * η * H ≤ (K3 + K4) * η * H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hK3]) hη.le) hH0
  have c3' : (b3.card : ℝ) ≤ K3 * d * H + (ε / 3) * H := by
    have : (K3 * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) + ε / 3) * H = K3 * d * H + (ε / 3) * H := by dsimp only [d]; ring
    linarith only [c3, this]
  have c4' : (b4.card : ℝ) ≤ K4 * η * H + (ε / 3) * H := by
    have : (K4 * η + ε / 3) * H = K4 * η * H + (ε / 3) * H := by ring
    linarith only [c4, this]
  have hgoal : ((K3 + K4) * η + (K3 + K4) * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) + ε) * H =
      (K3 + K4) * η * H + (K3 + K4) * d * H + ε * H := by dsimp only [d]; ring
  linarith only [hcard, hG1W, c2, c3', c4', e3, e4, hgoal]

theorem slicePset_asymp_log (b : ℤ) (hb : b ≠ 0) (hbe : Even b)
    (Hc : ℝ) (hHc : 0 ≤ Hc) (δ : ℝ) (hδ : 0 < δ) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, InSliceBoxLog b Hc x h i →
      |((slicePset b h i x).card : ℝ) -
        Afun false (b * (Pb b : ℤ)) ((i : ℝ) / mb (b * (Pb b : ℤ)) x) *
          (Hstar (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h)| ≤
        δ * (Afun false (b * (Pb b : ℤ)) ((i : ℝ) / mb (b * (Pb b : ℤ)) x) *
          (Hstar (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h)) := by
  set P : ℕ := Pb b
  set b' : ℤ := b * (P : ℤ)
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  set R : ℝ := R_of b
  have hR : 0 < R := R_of_pos b
  have hRC : RCond false b' R := RCond_mul_Pb hb hbe
  obtain ⟨k, hk, KW, hKW, hW⟩ := slice_W_asymp_log b hb hbe Hc hHc
  obtain ⟨KU, hKU, hU⟩ := slice_U_bound_log b hb hbe k hk
  obtain ⟨K1, hK1, hE'⟩ := KcSatheShift.blkEuler_proof R hR
  set Ktot : ℝ := KW + KU + K1
  have hKtot_pos : 0 < Ktot := by linarith only [hKW, hKU, hK1]
  set δ' : ℝ := δ / K1
  have hδ'pos : 0 < δ' := by positivity
  set η : ℝ := min (1 / 4) (δ' / (5 * Ktot))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hη_bd : Ktot * η ≤ δ' / 5 := by
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (1 / 4) (δ' / (5 * Ktot))) hKtot_pos.le
    have e : Ktot * (δ' / (5 * Ktot)) = δ' / 5 := by field_simp
    linarith only [h2, e]
  obtain ⟨lam, hl0, hl8, hlam_bd⟩ := exists_small_lam hKtot_pos (show 0 < δ' / 5 by positivity)
  set ε : ℝ := δ' / 5
  have hε : 0 < ε := by positivity
  obtain ⟨x1, hx1⟩ := hW η hη hη4 lam hl0 hl8 ε hε
  obtain ⟨x2, hx2⟩ := hU Hc hHc η hη hη4 lam hl0 hl8 ε hε
  obtain ⟨x3, hx3⟩ := sb_small b' ((Qr R - R) / Qr R) (by
    have := R_lt_Qr R; exact div_pos (by linarith only [this]) (by linarith only [hR, this]))
  obtain ⟨x4, hx4⟩ := ev_log_ge (max ((1 / lam + 1) ^ 2) 1)
  obtain ⟨x5, hx5⟩ := ev_exp_lam0_ge 0 ((P : ℝ) + 1) le_rfl (by positivity)
  obtain ⟨x6, hx6⟩ := KOA2LFull.ev_rpow_ge ((P : ℝ) + 1) lam hl0
  obtain ⟨x7, hx7⟩ := Hstar_lower b' R hR
  refine ⟨max (max (max x1 x2) (max x3 x4)) (max (max x5 x6) (max x7 4)), ?_⟩
  intro x hx h i hbox
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx6' : x6 ≤ x := by omega
  have hx7' : x7 ≤ x := by omega
  have hWe := hx1 x hx1' h i hbox
  have hUe := hx2 x hx2' h i hbox
  obtain ⟨hL2, hsb⟩ := hx3 x hx3'
  have hLb := hx4 x hx4'
  have hL1 : 1 ≤ Real.log (x : ℝ) := le_trans (le_max_right _ _) hLb
  have hLlam : (1 / lam + 1) ^ 2 ≤ Real.log (x : ℝ) := le_trans (le_max_left _ _) hLb
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hPhpos : 0 < (P : ℝ) ^ h := pow_pos hPpos h
  obtain ⟨_, hlam04, hexpP⟩ := hx5 x hx5'
  have hP_lam0 : (P : ℝ) ≤ Real.exp (lam0Of x) := by rw [Real.rpow_zero, mul_one] at hexpP; linarith only [hexpP]
  have hP_xlam : (P : ℝ) < (x : ℝ) ^ lam := lt_of_lt_of_le (by linarith only) (hx6 x hx6')
  have hx1_lam : 1 ≤ (x : ℝ) ^ lam := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) hl0.le
  have hM : MarksBelow lam (lam0Of x) x (BOf x) :=
    marks_below lam x hL1 hxpos (small_pow5 lam (Real.log (x : ℝ)) hl0 hL1 hLlam)
  have hloW : (∑ p ∈ primesI η x, WSlice lam (lam0Of x) b (BOf x) k h i x (shiftNat b p)) ≤
      ((slicePset b h i x).card : ℝ) :=
    sum_WSlice_le_slicePset hb (by linarith only [hlam04]) hk hP_lam0 hP_xlam hx1_lam hM
  obtain ⟨hm, hαR⟩ := alpha_le_Rq b' R hR false hL2 hsb hbox.2.2.2.2
  have hα0 : 0 ≤ (i : ℝ) / mb b' x := div_nonneg (Nat.cast_nonneg _) hm.le
  obtain ⟨-, hAlo, hAhi⟩ := (hE' false b' hb' hRC).1 ((i : ℝ) / mb b' x) hα0 hαR
  set A := Afun false b' ((i : ℝ) / mb b' x)
  set H := Hstar b' x i / (P : ℝ) ^ h
  have hH0 : 0 ≤ H := by
    obtain ⟨_, hHl⟩ := hx7 x hx7'
    have h1 := hHl i hbox.2.1 hbox.2.2.2.2
    have hlow : 0 ≤ 2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2) := by
      have := C2_pos; have := Real.rpow_nonneg (by linarith only [hL1]) (-(R * Real.log (2 * R + 1)) - 2)
      positivity
    exact div_nonneg (hlow.trans h1) hPhpos.le
  have hδ'_le : δ' ≤ δ * A := by
    have h1 := mul_le_mul_of_nonneg_left hAlo hδ.le
    have e : δ * (1 / K1) = δ' := by dsimp only [δ']; ring
    linarith only [h1, e]
  have hlam1_le : KW * lam⁻¹ * Real.exp (-1 / (3 * lam)) ≤
      Ktot * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) := by
    have h1 : lam⁻¹ ≤ lam⁻¹ ^ 2 := by
      have hge1 : 1 ≤ lam⁻¹ := one_le_inv₀ hl0 |>.mpr (by linarith only [hl8])
      nlinarith only [hge1]
    have h2 : Real.exp (-1 / (3 * lam)) ≤ Real.exp (-1 / (4 * lam)) := by
      apply Real.exp_le_exp.mpr
      have hdiv : 1 / (4 * lam) ≤ 1 / (3 * lam) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hl0])
      rw [neg_div, neg_div]; linarith only [hdiv]
    exact mul_le_mul (mul_le_mul (by dsimp only [Ktot]; linarith only [hKU, hK1]) h1 (by positivity) hKtot_pos.le)
      h2 (Real.exp_pos _).le (by positivity)
  have hlam2_le : KU * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) ≤
      Ktot * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [Ktot]; linarith only [hKW, hK1]) (sq_nonneg _))
      (Real.exp_pos _).le
  have hηA_le : η * A ≤ Ktot * η := by
    have h1 : A ≤ Ktot := by dsimp only [Ktot]; linarith only [hAhi, hKW, hKU]
    linarith only [mul_le_mul_of_nonneg_left h1 hη.le]
  have hηU_le : KU * η ≤ Ktot * η :=
    mul_le_mul_of_nonneg_right (by dsimp only [Ktot]; linarith only [hKW, hK1]) hη.le
  have hW_lo := (abs_le.mp hWe).1
  have hW_hi := (abs_le.mp hWe).2
  set Wsum := ∑ p ∈ primesI η x, WSlice lam (lam0Of x) b (BOf x) k h i x (shiftNat b p)
  have hdiff_lo : -(δ' * H) ≤ ((slicePset b h i x).card : ℝ) - A * H := by
    have h1 : (1 - η) * A * H - (KW * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε) * H ≤ Wsum := by linarith only [hW_lo]
    have h2 : (η * A + KW * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε) * H ≤ δ' * H :=
      mul_le_mul_of_nonneg_right
        (by dsimp only [ε] at hη_bd hlam_bd ⊢; linarith only [hηA_le, hη_bd, hlam1_le, hlam_bd, hδ'pos]) hH0
    have e : (1 - η) * A * H - (KW * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε) * H =
        A * H - (η * A + KW * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε) * H := by ring
    linarith only [hloW, h1, h2, e]
  have hdiff_hi : ((slicePset b h i x).card : ℝ) - A * H ≤ δ' * H := by
    have h1 : Wsum ≤ (1 - η) * A * H + (KW * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε) * H := by linarith only [hW_hi]
    have h2 : (1 - η) * A * H ≤ A * H := by
      have : 0 ≤ η * A * H := mul_nonneg (mul_nonneg hη.le (le_trans (by positivity) hAlo)) hH0
      linarith only [this]
    have h3 : (KW * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε +
        (KU * η + KU * lam⁻¹ ^ 2 * Real.exp (-1 / (4 * lam)) + ε)) * H ≤ δ' * H :=
      mul_le_mul_of_nonneg_right
        (by dsimp only [ε] at hη_bd hlam_bd ⊢; linarith only [hlam1_le, hlam2_le, hlam_bd, hηU_le, hη_bd]) hH0
    linarith only [hUe, h1, h2, h3]
  exact (abs_le.mpr ⟨hdiff_lo, hdiff_hi⟩).trans (by
    have := mul_le_mul_of_nonneg_right hδ'_le hH0; linarith only [this])

end

end KcBeyondPb.SlicePeak
