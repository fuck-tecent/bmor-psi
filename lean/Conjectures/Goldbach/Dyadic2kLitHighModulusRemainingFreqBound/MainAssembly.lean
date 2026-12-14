import Conjectures.Goldbach.Dyadic2kLitHighModulusRemainingFreqBound.BoxDecomp

open Finset Filter ArithmeticFunction
open scoped Classical

namespace Goldbach.Dyadic2k.HighModulus.RemFreq
noncomputable section

/-! ### Degenerate box cases: large Moebius slot, large sum, small sum -/

theorem box_zero_of_large_mu {k j : ℕ} (d : RemSlots j → Fin (k + 1))
    {i : RemSlots j} (hns : ¬ RemainingFreqReduction.Task3.R2Boxes.smoothSlot i)
    (hgt : k < 4 * (d i).val) :
    RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4) j k d = 0 := by
  set H := 2 ^ k
  set y := RemainingFreqReduction.Task3HB.cutoff H 4
  have hslice0 : RemainingFreqReduction.Task3.Boxes.slice
      (RemainingFreqReduction.Task3.Boxes.word y j i) (d i).val = 0 := by
    ext m
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    rcases i with _ | a | _
    · exact absurd trivial hns
    · have hword : RemainingFreqReduction.Task3.Boxes.word y j (Sum.inr (Sum.inl a)) =
          RemainingFreqReduction.Task3HB.shortMobius y := rfl
      simp only [RemainingFreqReduction.Task3.Boxes.slice, hword,
        RemainingFreqReduction.Task3HB.shortMobius, ArithmeticFunction.coe_mk,
        zero_apply]
      split_ifs with hlog hmy
      · exfalso
        have hm_ge : 2 ^ (d (Sum.inr (Sum.inl a))).val ≤ m := by
          rw [← hlog]; exact Nat.pow_log_le_self 2 hm0
        have hm4 : H < m ^ 4 := by
          calc
            H = 2 ^ k := rfl
            _ < 2 ^ (4 * (d (Sum.inr (Sum.inl a))).val) := Nat.pow_lt_pow_right (by decide) hgt
            _ = (2 ^ (d (Sum.inr (Sum.inl a))).val) ^ 4 := by rw [← pow_mul, mul_comm]
            _ ≤ m ^ 4 := Nat.pow_le_pow_left hm_ge 4
        have hy4 : (y : ℝ) ^ 4 ≤ (H : ℝ) := by
          have hcb := (RemainingFreqReduction.Task3HB.cutoff_bounds H 4 (by decide)).1
          calc
            (y : ℝ) ^ 4 ≤ ((H : ℝ) ^ ((4 : ℝ)⁻¹)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcb 4
            _ = (H : ℝ) := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide)
        have hlt : (y : ℝ) ^ 4 < (m : ℝ) ^ 4 := hy4.trans_lt (by exact_mod_cast hm4)
        have hle : (m : ℝ) ^ 4 ≤ (y : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hmy) 4
        linarith
      · rfl
      · rfl
    · exact absurd trivial hns
  unfold RemainingFreqReduction.Task3.Boxes.box
  exact Finset.prod_eq_zero (mem_univ i) hslice0

theorem prod_slice_ge_two_pow {k j : ℕ} (d : RemSlots j → Fin (k + 1))
    (s : Finset (RemSlots j)) :
    ∀ m, (∏ i ∈ s, RemainingFreqReduction.Task3.Boxes.slice
      (RemainingFreqReduction.Task3.Boxes.word (RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4) j i)
      (d i).val) m ≠ 0 → 2 ^ (∑ i ∈ s, (d i).val) ≤ m := by
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    rw [Finset.prod_empty, ArithmeticFunction.one_apply] at hm
    rw [Finset.sum_empty, pow_zero]
    split_ifs at hm with hm1
    · omega
    · exact absurd rfl hm
  | @insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha] at hm
    obtain ⟨u, v, rfl, hu, hv⟩ := r3_mul_ne hm
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have hlog : Nat.log 2 u = (d a).val := by
      unfold RemainingFreqReduction.Task3.Boxes.slice at hu
      simp only [ArithmeticFunction.coe_mk] at hu
      split_ifs at hu with h
      · exact h
      · exact absurd rfl hu
    have hu_ge : 2 ^ (d a).val ≤ u := by rw [← hlog]; exact Nat.pow_log_le_self 2 hu0
    have hv_ge : 2 ^ (∑ i ∈ s, (d i).val) ≤ v := ih v hv
    rw [Finset.sum_insert ha, pow_add]
    exact Nat.mul_le_mul hu_ge hv_ge

theorem box_zero_of_large_sum {k j : ℕ} (d : RemSlots j → Fin (k + 1))
    (hge : k ≤ ∑ i : RemSlots j, (d i).val) {n : ℕ} (hn : n < 2 ^ k) :
    RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4) j k d n = 0 := by
  by_contra hne
  have h1 := prod_slice_ge_two_pow d univ n hne
  have h2 : 2 ^ k ≤ 2 ^ (∑ i : RemSlots j, (d i).val) := Nat.pow_le_pow_right (by decide) hge
  omega

theorem prod_slice_le_two_pow {k j : ℕ} (d : RemSlots j → Fin (k + 1))
    (s : Finset (RemSlots j)) :
    ∀ m, (∏ i ∈ s, RemainingFreqReduction.Task3.Boxes.slice
      (RemainingFreqReduction.Task3.Boxes.word (RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4) j i)
      (d i).val) m ≠ 0 → m ≤ 2 ^ ((∑ i ∈ s, (d i).val) + s.card) := by
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    rw [Finset.prod_empty, ArithmeticFunction.one_apply] at hm
    rw [Finset.sum_empty, Finset.card_empty, add_zero, pow_zero]
    split_ifs at hm with hm1
    · omega
    · exact absurd rfl hm
  | @insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha] at hm
    obtain ⟨u, v, rfl, hu, hv⟩ := r3_mul_ne hm
    have hlog : Nat.log 2 u = (d a).val := by
      unfold RemainingFreqReduction.Task3.Boxes.slice at hu
      simp only [ArithmeticFunction.coe_mk] at hu
      split_ifs at hu with h
      · exact h
      · exact absurd rfl hu
    have hu_le : u ≤ 2 ^ ((d a).val + 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
      rw [hlog] at this
      exact this.le
    have hv_le : v ≤ 2 ^ ((∑ i ∈ s, (d i).val) + s.card) := ih v hv
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    calc
      u * v ≤ 2 ^ ((d a).val + 1) * 2 ^ ((∑ i ∈ s, (d i).val) + s.card) := Nat.mul_le_mul hu_le hv_le
      _ = 2 ^ ((d a).val + 1 + ((∑ i ∈ s, (d i).val) + s.card)) := (pow_add _ _ _).symm
      _ = 2 ^ ((d a).val + (∑ i ∈ s, (d i).val) + (s.card + 1)) := by congr 1; omega

theorem box_support_le_two_pow {k j : ℕ} (hj : j ≤ 3) (d : RemSlots j → Fin (k + 1))
    {n : ℕ} (hne : RemainingFreqReduction.Task3.Boxes.box
      (RemainingFreqReduction.Task3HB.cutoff (2 ^ k) 4) j k d n ≠ 0) :
    n ≤ 2 ^ ((∑ i : RemSlots j, (d i).val) + 8) := by
  have h1 := prod_slice_le_two_pow d univ n hne
  have hcard : (univ : Finset (RemSlots j)).card ≤ 8 := by
    simp [RemSlots, RemainingFreqReduction.Task3.Boxes.slots]; omega
  exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem small_sum_weightedError_bound (J A : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      let H : ℕ := 2 ^ k
      let P_small : ℕ := remCellW J A
      let S := oddInterval ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ (hbD k)
      ∀ (j : ℕ) (_hj : j ≤ 3) (d : RemSlots j → Fin (k + 1)) (c : ℕ → ℝ),
        ((2 : ℝ) ^ ((∑ i : RemSlots j, (d i).val) + 8) ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ P_small) →
        (∀ r ∈ S, |c r| ≤ (((2 * J + 1 : ℕ) : ℝ) + 1) * (r.divisors.card : ℝ) ^ (2 * J + 1)) →
        |weightedError S c (fun r => hbCentered H r
          (RemainingFreqReduction.Task3.Boxes.sift (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
            (RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff H 4) j k d)))| ≤
          (H : ℝ) / (Real.log (H : ℝ)) ^ A := by
  let J' : ℕ := 2 * J + 1
  let P_small : ℕ := remCellW J A
  let Cconst : ℝ := 4 * ((J' : ℝ) + 1) * (2 : ℝ) ^ r3Loss J' 4 + 1
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hR : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  have hlog : Tendsto (fun k : ℕ => Real.log ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hR
  filter_upwards [eventually_ge_atTop 4, hlog.eventually_ge_atTop (max 2 Cconst)] with k hk4 hLmax
  dsimp only
  set H : ℕ := 2 ^ k
  set S := oddInterval ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ (hbD k)
  intro j hj d c hsmall hc
  have hL : 2 ≤ Real.log H := (le_max_left _ _).trans hLmax
  have hLC : Cconst ≤ Real.log H := (le_max_right _ _).trans hLmax
  have hL1 : 1 ≤ Real.log H := by linarith
  have hL0 : 0 < Real.log H := by linarith
  have hHpos : 0 < H := pow_pos (by decide) k
  have hHR : (0 : ℝ) < H := by exact_mod_cast hHpos
  let F := RemainingFreqReduction.Task3.Boxes.sift (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
    (RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff H 4) j k d)
  let Bnd : ℕ := 2 ^ ((∑ i : RemSlots j, (d i).val) + 8)
  let V : Finset ℕ := ((Ico 1 H).filter Odd).filter (fun n => n ≤ Bnd)
  have hcenter_eq : ∀ r, hbCentered H r F = ∑ n ∈ V, F n * hbKernel H r n := by
    intro r
    unfold hbCentered
    symm
    refine Finset.sum_subset (filter_subset _ _) fun n hn hnotV => ?_
    have hgt : ¬ n ≤ Bnd := fun hle => hnotV (mem_filter.mpr ⟨hn, hle⟩)
    have hF0 : F n = 0 := by
      by_contra hne
      have hbox_ne : RemainingFreqReduction.Task3.Boxes.box
          (RemainingFreqReduction.Task3HB.cutoff H 4) j k d n ≠ 0 := by
        intro h0
        apply hne
        simp [F, RemainingFreqReduction.Task3.Boxes.sift, h0]
      exact hgt (box_support_le_two_pow hj d hbox_ne)
    rw [hF0, zero_mul]
  have hVcard : (V.card : ℝ) ≤ (H : ℝ) / (Real.log H) ^ P_small := by
    have hsub : V ⊆ Ico 1 (Bnd + 1) := by
      intro n hn
      obtain ⟨hI, hle⟩ := mem_filter.mp hn
      exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp hI).1).1, Nat.lt_succ_of_le hle⟩
    have hc1 : V.card ≤ Bnd := by
      have := card_le_card hsub
      rw [Nat.card_Ico, Nat.add_sub_cancel] at this
      exact this
    calc
      (V.card : ℝ) ≤ (Bnd : ℝ) := by exact_mod_cast hc1
      _ = (2 : ℝ) ^ ((∑ i : RemSlots j, (d i).val) + 8) := by dsimp only [Bnd]; push_cast; rfl
      _ ≤ (H : ℝ) / (Real.log H) ^ P_small := hsmall
  have hSsub : S ⊆ Ioc 0 H := by
    intro r hr
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp hr).1
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hlo, hhi.trans (r3_hbD_le k)⟩
  have hVsubI : V ⊆ Ico 1 H := (filter_subset _ _).trans (filter_subset _ _)
  have hFbd : ∀ n ∈ V, |F n| ≤ Real.log H * (n.divisors.card : ℝ) ^ 4 := by
    intro n hn
    have hnH : n ≤ H := (mem_Ico.mp (hVsubI hn)).2.le
    have heq := sift_box_eq_sum_cells k j 0 d hnH
    change F n = _ at heq
    rw [heq]
    exact abs_sum_subcells_le hj hL1 d (gridCells H 0 j) Subset.rfl hnH
  have hsp := r3_sparse_finite (J := J') (b := 4) hHpos hSsub hVsubI hc hL0.le hFbd
  have hweq : weightedError S c (fun r => hbCentered H r F) =
      weightedError S c (fun r => ∑ n ∈ V, F n * hbKernel H r n) := by
    unfold weightedError
    exact Finset.sum_congr rfl fun r _ => by dsimp only; rw [hcenter_eq r]
  rw [hweq]
  refine hsp.trans ?_
  have hsqrt : Real.sqrt ((V.card : ℝ) * H) ≤ (H : ℝ) / (Real.log H) ^ (r3Loss J' 4 + A + 2) := by
    have hprod : (V.card : ℝ) * H ≤ ((H : ℝ) / (Real.log H) ^ (r3Loss J' 4 + A + 2)) ^ 2 := by
      rw [div_pow, ← pow_mul, mul_comm (r3Loss J' 4 + A + 2) 2]
      change (V.card : ℝ) * H ≤ (H : ℝ) ^ 2 / (Real.log H) ^ P_small
      calc
        (V.card : ℝ) * H ≤ ((H : ℝ) / (Real.log H) ^ P_small) * H := mul_le_mul_of_nonneg_right hVcard hHR.le
        _ = (H : ℝ) ^ 2 / (Real.log H) ^ P_small := by ring
    calc
      Real.sqrt ((V.card : ℝ) * H)
        ≤ Real.sqrt (((H : ℝ) / (Real.log H) ^ (r3Loss J' 4 + A + 2)) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = (H : ℝ) / (Real.log H) ^ (r3Loss J' 4 + A + 2) := Real.sqrt_sq (by positivity)
  have h1log : (1 + Real.log H) ^ r3Loss J' 4 ≤ (2 * Real.log H) ^ r3Loss J' 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    4 * ((J' : ℝ) + 1) * Real.log H * Real.sqrt ((V.card : ℝ) * H) * (1 + Real.log H) ^ r3Loss J' 4
      ≤ 4 * ((J' : ℝ) + 1) * Real.log H * ((H : ℝ) / (Real.log H) ^ (r3Loss J' 4 + A + 2)) *
          (2 * Real.log H) ^ r3Loss J' 4 := by gcongr
    _ = ((4 * ((J' : ℝ) + 1) * (2 : ℝ) ^ r3Loss J' 4) / Real.log H) *
          ((H : ℝ) / (Real.log H) ^ A) := by
        rw [mul_pow, pow_add, pow_add, show (Real.log H) ^ 2 = Real.log H * Real.log H by ring]
        field_simp [hL0.ne']
    _ ≤ 1 * ((H : ℝ) / (Real.log H) ^ A) := by
        gcongr
        rw [div_le_one hL0]
        dsimp only [Cconst] at hLC
        linarith
    _ = (H : ℝ) / (Real.log H) ^ A := one_mul _

/-! ### Single good-cell bilinear bound across the full high-modulus band -/

def remCellA (J A : ℕ) : ℕ := A + 16 * (remCellW J A + 2) + 2

set_option maxHeartbeats 800000 in
theorem goodCell_side_weightedError_bound (hgrh : DirichletGRH) (J A : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      let H : ℕ := 2 ^ k
      let W : ℕ := remCellW J A
      let P_small : ℕ := remCellW J A
      let A_cell : ℕ := remCellA J A
      let S := oddInterval ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ (hbD k)
      ∀ (j : ℕ) (_hj : j ≤ 3) (d : RemSlots j → Fin (k + 1)) (t₀ : Finset (RemSlots j))
        (_hLsum_lo : (1 - 1 / 10000000 : ℝ) * (k : ℝ) ≤ ((∑ i : RemSlots j, (d i).val : ℕ) : ℝ))
        (_hPlow : (H : ℝ) / (Real.log (H : ℝ)) ^ P_small < (2 : ℝ) ^ (∑ i : RemSlots j, (d i).val + 8))
        (_ht0_lo : (∑ i : RemSlots j, (d i).val) ≤ 3 * (∑ i ∈ t₀, (d i).val))
        (_ht0_hi : 2 * (∑ i ∈ t₀, (d i).val) ≤ (∑ i : RemSlots j, (d i).val))
        (p : RemSlots j → ℕ × ℕ) (_hgood : isGoodCell k j W d p) (σ : Bool)
        (α β : ℕ → ℝ),
        let ν : ℝ := ((∑ i ∈ t₀, (d i).val : ℕ) : ℝ) / (k : ℝ)
        let x : ℝ := ν - 25 / 1000000
        FactorPair J k x α β →
        let t := goodCellSide H W j p t₀
        |weightedError S (divisorConvolution α β)
          (fun r => hbCentered H r (remLongSide k j W p t σ * r3ShortSide H W p t (slotG σ)))| ≤
          (H : ℝ) / (Real.log (H : ℝ)) ^ A_cell := by
  let W : ℕ := remCellW J A
  let P_small : ℕ := remCellW J A
  let P_phys : ℕ := P_small + 10
  let A_cell : ℕ := remCellA J A
  let a_w : ℕ := A_cell + 6
  let a' : ℕ := r4CostPow J + 2 * a_w + 2
  let B_bdh : ℕ := 2 * J + 2
  let A_bdh : ℕ := r4ZeroBudget J (a' + 2)
  let T_bdh : ℕ := r4BdhCut B_bdh A_bdh
  obtain ⟨u_sub, K_sub, hsub⟩ := subroot_bilinear_bound (2 * J + 1) P_phys (A_cell + 1)
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hR : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  have hlog : Tendsto (fun k : ℕ => Real.log ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hR
  filter_upwards [eventually_ge_atTop 100000000,
    ht.eventually r4_two_mem,
    hlog.eventually_ge_atTop (max 120 (max (3 * (8 : ℝ)) (2 * ((8 : ℝ) ^ 2 + 4 * (1 + (2 * Real.pi) ^ 2))))),
    hR.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 1000000 by norm_num)).eventually_ge_atTop 8),
    hR.eventually (abl_eventually_logPower_mul_le_rpow T_bdh (C := 1) (η := (1 / 1000000 : ℝ))
      (by norm_num) (by norm_num)),
    hsub,
    ht.eventually (short_side_sw_any hgrh u_sub 4 K_sub),
    ht.eventually (short_side_sw_any hgrh T_bdh 2 T_bdh),
    r4_w_rel J P_phys a_w,
    r4_collect J (A_cell + 2),
    ht.eventually (r3_beta_tail J 7 7 (A_cell + 2))]
    with k hk h2mem hLmax hK8 hTbdh_le hsub_k hsw_sub hsw_bdh hw_rel hcol htail
  dsimp only
  set H : ℕ := 2 ^ k
  set S := oddInterval ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ (hbD k)
  set S_lo := oddInterval ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ (hbT k)
  set S_hi := oddInterval (hbT k) (hbD k)
  intro j hj d t₀ hLsum_lo hPlow ht0_lo ht0_hi p hgood σ α β hfp
  set ν : ℝ := ((∑ i ∈ t₀, (d i).val : ℕ) : ℝ) / (k : ℝ)
  set x : ℝ := ν - 25 / 1000000
  set t := goodCellSide H W j p t₀
  set N := goodCellN H W j p t₀
  set M := goodCellM H W j p t₀
  set Bside := remLongSide k j W p t σ
  set Aside := r3ShortSide H W p t (slotG σ)
  have hHgt1 : 1 < H := by
    have : 2 ^ 1 < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega); omega
  have hH1 : (1 : ℝ) < H := by exact_mod_cast hHgt1
  have hL120 : 120 ≤ Real.log H := (le_max_left _ _).trans hLmax
  have hL_3K : 3 * (8 : ℝ) ≤ Real.log H := (le_max_left _ _).trans ((le_max_right _ _).trans hLmax)
  have hL_pi : 2 * ((8 : ℝ) ^ 2 + 4 * (1 + (2 * Real.pi) ^ 2)) ≤ Real.log H :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hLmax)
  have hL2 : 2 ≤ Real.log H := by linarith
  have hL1 : 1 ≤ Real.log H := by linarith
  have hL0 : 0 < Real.log H := by linarith
  have hWge1 : 1 ≤ W := by dsimp only [W, remCellW]; omega
  have hρ80 : r3Rho H W ≤ 1 / 80 := by
    have hinv : r3Rho H W = ((Real.log H) ^ W)⁻¹ := rfl
    rw [hinv, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    calc
      (80 : ℝ) ≤ Real.log H := by linarith
      _ ≤ (Real.log H) ^ W := le_self_pow₀ hL1 (by omega)
  have hρ16 : (1 + r3Rho H W) ^ 16 ≤ (3 / 2 : ℝ) := by
    have h1 := one_add_pow16_le (r3_rho_nonneg H W) (hρ80.trans (by norm_num))
    linarith
  have hρ8 : (1 + r3Rho H W) ^ 8 ≤ (3 / 2 : ℝ) :=
    (pow_le_pow_right₀ (le_add_of_nonneg_right (r3_rho_nonneg H W)) (by decide : 8 ≤ 16)).trans hρ16
  obtain ⟨hNraw_lo, hNraw_hi, hTi_hi, hlog_near, hσ⟩ :=
    goodCell_sides_props (P_small := P_small) hk hj hρ16 hL2 h2mem d t₀ hLsum_lo hPlow ht0_lo ht0_hi hgood
  obtain ⟨hphys, henv4, hrect, hprod7⟩ := hσ σ
  -- Split S = S_lo ∪ S_hi
  have hT_ge_lo : ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ ≤ hbT k :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH1.le (by norm_num))
  have hTD : hbT k ≤ hbD k := (hb_modulus_ranges k).2.1
  have hS_union : S = S_lo ∪ S_hi := by
    ext r
    simp only [S, S_lo, S_hi, oddInterval, mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, ho⟩
      by_cases hle : r ≤ hbT k
      · exact Or.inl ⟨⟨h1, hle⟩, ho⟩
      · exact Or.inr ⟨⟨not_le.mp hle, h2⟩, ho⟩
    · rintro (⟨⟨h1, h2⟩, ho⟩ | ⟨⟨h1, h2⟩, ho⟩)
      · exact ⟨⟨h1, h2.trans hTD⟩, ho⟩
      · exact ⟨⟨hT_ge_lo.trans_lt h1, h2⟩, ho⟩
  have hS_disj : Disjoint S_lo S_hi := by
    refine Finset.disjoint_left.mpr fun r h1 h2 => ?_
    have ha := (mem_Ioc.mp (mem_filter.mp h1).1).2
    have hb := (mem_Ioc.mp (mem_filter.mp h2).1).1
    omega
  have hsplit_we : weightedError S (divisorConvolution α β) (fun r => hbCentered H r (Bside * Aside)) =
      weightedError S_lo (divisorConvolution α β) (fun r => hbCentered H r (Bside * Aside)) +
      weightedError S_hi (divisorConvolution α β) (fun r => hbCentered H r (Bside * Aside)) := by
    unfold weightedError
    rw [hS_union, Finset.sum_union hS_disj]
  -- Bound S_lo via subroot_bilinear_bound
  have hlo_bound : |weightedError S_lo (divisorConvolution α β) (fun r => hbCentered H r (Bside * Aside))| ≤
      ((H : ℝ) / (Real.log H) ^ A_cell) / 2 := by
    have hsw1 : R4ShortAt H N u_sub 4 K_sub (fun n => (Aside n : ℂ)) :=
      hsw_sub j W hj p t (slotG σ) (fun i _ => slotG_kind σ i) hρ8 hNraw_lo hNraw_hi hTi_hi
    have hc_bd : ∀ r ∈ S_lo, |divisorConvolution α β r| ≤
        (((2 * J + 1 : ℕ) + 1 : ℕ) : ℝ) * (r.divisors.card : ℝ) ^ (2 * J + 1) := by
      intro r hr
      have hr0 : r ≠ 0 := by
        have := (mem_filter.mp hr).2
        rintro rfl; simp at this
      have hconv := RemainingFreqReduction.Task3.HardAssembly.convolution_divisor_bound
        (J := J) (k := k) (x := x) (y := 14 / 25 - x)
        ⟨fun n => (hfp.1 n).1, fun n hn => (hfp.2 n).1 hn⟩
        ⟨fun n => (hfp.1 n).2, fun n hn => (hfp.2 n).2 hn⟩ hr0
      simpa only [split_conv_eq_divisorConvolution, RemainingFreqReduction.Task3Boundary.tau, Nat.cast_add,
        Nat.cast_one] using hconv
    have hwe_eq : weightedError S_lo (divisorConvolution α β) (fun r => hbCentered H r (Bside * Aside)) =
        weightedError S_lo (divisorConvolution α β) (r4Rect H M N Bside Aside) := by
      unfold weightedError
      exact Finset.sum_congr rfl fun r _ => by dsimp only; rw [hrect r]
    rw [hwe_eq]
    refine (hsub_k M N Bside Aside hphys hsw1 (divisorConvolution α β) hc_bd).trans ?_
    rw [pow_succ, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hL2
  -- Bound S_hi via r3_beta_split + r3_beta_tail + hb_remove_lower + r4_collect + r4_w_rel
  have hhi_bound : |weightedError S_hi (divisorConvolution α β) (fun r => hbCentered H r (Bside * Aside))| ≤
      ((H : ℝ) / (Real.log H) ^ A_cell) / 2 := by
    have hShi_sub : S_hi ⊆ Ioc 0 H := by
      intro r hr
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp hr).1
      exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hlo, hhi.trans (r3_hbD_le k)⟩
    rw [r3_beta_split hShi_sub α β (fun r => hbCentered H r (Bside * Aside))]
    refine (abs_add_le _ _).trans ?_
    have htail_bd : |weightedError (S_hi.filter fun r => r ∈ ablHighSmoothModuli (r3Primes H) H (r3Y H))
        (r3LargeConv H α β) (fun r => hbCentered H r (Bside * Aside))| ≤
        ((H : ℝ) / (Real.log H) ^ A_cell) / 4 := by
      have ht1 := htail (fun n => (Bside * Aside) n) α β S_hi (fun n _ => hprod7 n) hfp.1
      refine ht1.trans ?_
      rw [pow_add, show (Real.log H) ^ 2 = Real.log H * Real.log H by ring, div_mul_eq_div_div]
      have h4 : (4 : ℝ) ≤ Real.log H * Real.log H := by nlinarith only [hL2]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h4
    have hmain_bd : |weightedError S_hi (divisorConvolution α (r3SmallBeta H β))
        (fun r => hbCentered H r (Bside * Aside))| ≤
        ((H : ℝ) / (Real.log H) ^ A_cell) / 4 := by
      have hsw2 : R4ShortAt H N T_bdh 2 T_bdh (fun n => (Aside n : ℂ)) :=
        hsw_bdh j W hj p t (slotG σ) (fun i _ => slotG_kind σ i) hρ8 hNraw_lo hNraw_hi hTi_hi
      have h4N : 4 ≤ N := hphys.short
      have hNM : N ≤ M := hphys.order
      have hMNH : M * N ≤ H := hphys.upper
      have hNpos : 0 < N := by omega
      have hNH : N ≤ H := (Nat.le_mul_of_pos_left N (by omega : 0 < M)).trans hMNH
      have h2NH : 2 * N ≤ H := (Nat.mul_le_mul_right N (show 2 ≤ M by omega)).trans hMNH
      have hbdh : R4BDHAt H N 8 B_bdh A_bdh (1 / 1000000) (fun n => (Aside n : ℂ)) :=
        hsw2.bdh hNpos hNH (by decide) (short_energy_527 hNpos h2NH hL2 henv4)
          hL2 hL_3K hL_pi hK8 (by simpa only [one_mul] using hTbdh_le)
      have htest : R4Test J k x (Bside * Aside) (((H : ℝ) / (Real.log H) ^ (A_cell + 2)) / 2) := by
        refine hcol x (Bside * Aside) fun Q D R hs γ ell hγ hℓ => ?_
        have hs_rel : R4ScaleRel H N Q D R := r4_scale_rel_of_box hH1.le rfl hlog_near hs
        have hform_eq : r4Form H Q D R γ ell (fun h => hbCentered H h (Bside * Aside)) =
            r4Form H Q D R γ ell (r4Rect H M N Bside Aside) := by
          unfold r4Form
          exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun dd _ =>
            Finset.sum_congr rfl fun r _ => by dsimp only; rw [hrect]
        rw [hform_eq]
        exact hw_rel M N Bside Aside hphys hbdh Q D R hs_rel γ ell hγ hℓ
      have hT1 : 1 ≤ hbT k := (hb_modulus_ranges k).1
      have hrem := hb_remove_lower hT1 hTD (r4Pairs k) (filter_subset _ _) (r4_all_required k)
        (r3S H) (r3T H) (fun b hb => (r3_factors H hb).2.2.2.1.symm)
        (fun r => hbCentered H r (Bside * Aside)) α (r3SmallBeta H β)
        (by positivity : 0 ≤ ((H : ℝ) / (Real.log H) ^ (A_cell + 2)) / 2)
        (htest α β hfp)
      have hcut := abl_quarter_modulusCutoff_log hH1 hL1 hTD (Nat.cast_le.mpr (r3_hbD_le k))
      refine hrem.trans ?_
      calc
        (4 + 2 * Real.log (productCutoffModulus (hbT k) 2 (hbD k))) *
            (((H : ℝ) / (Real.log H) ^ (A_cell + 2)) / 2)
          ≤ (60 * Real.log H) * (((H : ℝ) / (Real.log H) ^ (A_cell + 2)) / 2) :=
            mul_le_mul_of_nonneg_right hcut (by positivity)
        _ = (120 / Real.log H) * (((H : ℝ) / (Real.log H) ^ A_cell) / 4) := by
            rw [pow_add, show (Real.log H) ^ 2 = Real.log H * Real.log H by ring]
            field_simp [hL0.ne']
            ring
        _ ≤ 1 * (((H : ℝ) / (Real.log H) ^ A_cell) / 4) := by
            gcongr; exact (div_le_one hL0).mpr hL120
        _ = ((H : ℝ) / (Real.log H) ^ A_cell) / 4 := one_mul _
    linarith [hmain_bd, htail_bd]
  rw [hsplit_we]
  exact (abs_add_le _ _).trans (by linarith [hlo_bound, hhi_bound])

/-! ### Master theorem: `RemainingFrequencyBound` -/

theorem remaining_frequency_bound : RemainingFreqReduction.Task3.HardAssembly.RemainingFrequencyBound := by
  intro hgrh J A
  let W : ℕ := remCellW J A
  let P_small : ℕ := remCellW J A
  let A_cell : ℕ := remCellA J A
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hR : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  have hlog : Tendsto (fun k : ℕ => Real.log ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hR
  have hev : ∀ᶠ k : ℕ in atTop,
      100000000 ≤ k ∧
      4 ≤ Real.log ((2 ^ k : ℕ) : ℝ) ∧
      (256 : ℝ) * (Real.log ((2 ^ k : ℕ) : ℝ)) ^ P_small ≤ ((2 ^ k : ℕ) : ℝ) ^ (1 / 10000000 : ℝ) ∧
      (let H : ℕ := 2 ^ k
       let S := oddInterval ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ (hbD k)
       ∀ (j : ℕ) (_hj : j ≤ 3) (d : RemSlots j → Fin (k + 1)) (c : ℕ → ℝ),
         ((2 : ℝ) ^ ((∑ i : RemSlots j, (d i).val) + 8) ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ P_small) →
         (∀ r ∈ S, |c r| ≤ (((2 * J + 1 : ℕ) : ℝ) + 1) * (r.divisors.card : ℝ) ^ (2 * J + 1)) →
         |weightedError S c (fun r => hbCentered H r
           (RemainingFreqReduction.Task3.Boxes.sift (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
             (RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff H 4) j k d)))| ≤
           (H : ℝ) / (Real.log (H : ℝ)) ^ A) ∧
      (let H : ℕ := 2 ^ k
       let S := oddInterval ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ (hbD k)
       ∀ (j : ℕ) (_hj : j ≤ 3) (d : RemSlots j → Fin (k + 1)) (c : ℕ → ℝ),
         (∀ r ∈ S, |c r| ≤ (((2 * J + 1 : ℕ) : ℝ) + 1) * (r.divisors.card : ℝ) ^ (2 * J + 1)) →
         |weightedError S c (fun r => hbCentered H r
           (∑ p ∈ (gridCells H W j).filter (fun p => ¬ isGoodCell k j W d p), boxCell k j W d p))| ≤
           ((H : ℝ) / (Real.log (H : ℝ)) ^ A) / 2) ∧
      (let H : ℕ := 2 ^ k
       let S := oddInterval ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ (hbD k)
       ∀ (j : ℕ) (_hj : j ≤ 3) (d : RemSlots j → Fin (k + 1)) (t₀ : Finset (RemSlots j))
         (_hLsum_lo : (1 - 1 / 10000000 : ℝ) * (k : ℝ) ≤ ((∑ i : RemSlots j, (d i).val : ℕ) : ℝ))
         (_hPlow : (H : ℝ) / (Real.log (H : ℝ)) ^ P_small < (2 : ℝ) ^ (∑ i : RemSlots j, (d i).val + 8))
         (_ht0_lo : (∑ i : RemSlots j, (d i).val) ≤ 3 * (∑ i ∈ t₀, (d i).val))
         (_ht0_hi : 2 * (∑ i ∈ t₀, (d i).val) ≤ (∑ i : RemSlots j, (d i).val))
         (p : RemSlots j → ℕ × ℕ) (_hgood : isGoodCell k j W d p) (σ : Bool)
         (α β : ℕ → ℝ),
         let ν : ℝ := ((∑ i ∈ t₀, (d i).val : ℕ) : ℝ) / (k : ℝ)
         let x : ℝ := ν - 25 / 1000000
         FactorPair J k x α β →
         let t := goodCellSide H W j p t₀
         |weightedError S (divisorConvolution α β)
           (fun r => hbCentered H r (remLongSide k j W p t σ * r3ShortSide H W p t (slotG σ)))| ≤
           (H : ℝ) / (Real.log (H : ℝ)) ^ A_cell) := by
    filter_upwards [eventually_ge_atTop 100000000,
      hlog.eventually_ge_atTop 4,
      hR.eventually (abl_eventually_logPower_mul_le_rpow P_small (C := 256) (η := (1 / 10000000 : ℝ))
        (by norm_num) (by norm_num)),
      small_sum_weightedError_bound J A,
      badCells_weightedError_bound J A,
      goodCell_side_weightedError_bound hgrh J A]
      with k h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  refine ⟨(3 : ℝ) ^ A, by positivity, K, fun k hk j hj d hns => ?_⟩
  obtain ⟨hkbig, hL4, hPgap, hsmall_bd, hbad_bd, hgood_bd⟩ := hK k hk
  set H : ℕ := 2 ^ k
  set S := oddInterval ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ (hbD k)
  have hHpos : (0 : ℝ) < H := by positivity
  have hH1 : (1 : ℝ) < H := by
    have : 2 ^ 1 < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
    exact_mod_cast (show 1 < H by omega)
  have hL0 : 0 < Real.log H := by linarith
  have hbudget : (H : ℝ) / (Real.log H) ^ A ≤ (3 : ℝ) ^ A * (H : ℝ) / (1 + (k : ℝ)) ^ A := by
    have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hHk : Real.log H = (k : ℝ) * Real.log 2 := by
      simp only [H, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have h1k : 1 + (k : ℝ) ≤ 3 * Real.log H := by
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      rw [hHk]; nlinarith
    have hpow : (1 + (k : ℝ)) ^ A ≤ (3 : ℝ) ^ A * (Real.log H) ^ A := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1k A
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      (H : ℝ) * (1 + (k : ℝ)) ^ A ≤ (H : ℝ) * ((3 : ℝ) ^ A * (Real.log H) ^ A) :=
        mul_le_mul_of_nonneg_left hpow hHpos.le
      _ = (3 : ℝ) ^ A * (H : ℝ) * (Real.log H) ^ A := by ring
  -- Helper to rewrite frequencySum at s = ∅ to weightedError
  have hrew : ∀ (x : ℝ) (α β : ℕ → ℝ),
      RemainingFreqReduction.Task3.Split.factor J k x α →
      RemainingFreqReduction.Task3.Split.factor J k (14 / 25 - x) β →
      ‖RemainingFreqReduction.Task3.FrequencyAssembly.frequencySum k
          (RemainingFreqReduction.Dyadic2k.level k x)
          (RemainingFreqReduction.Dyadic2k.level k (14 / 25 - x)) α β
          (RemainingFreqReduction.Task3.FrequencyAssembly.group (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k) k j d ∅)
          (RemainingFreqReduction.Task3.FrequencyAssembly.group (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k) k j d ∅ᶜ)‖ =
        |weightedError S (divisorConvolution α β) (fun r => hbCentered H r
          (RemainingFreqReduction.Task3.Boxes.sift (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
            (RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff H 4) j k d)))| := by
    intro x α β ha hb
    rw [RemainingFreqReduction.Task3.FrequencyAssembly.frequencySum_eq _ _ _ _ _ _ _ _ _ ha.2 hb.2,
      Complex.norm_real, Real.norm_eq_abs, split_pair_eq_weightedError, split_conv_eq_divisorConvolution]
    congr 1
    unfold weightedError
    exact Finset.sum_congr rfl fun r _ => by rw [boxError_eq_hbCentered]
  -- Case 0a: some non-smooth slot has 4 * (d i).val > k
  by_cases hmu_big : ∃ i : RemSlots j, ¬ RemainingFreqReduction.Task3.R2Boxes.smoothSlot i ∧ k < 4 * (d i).val
  · obtain ⟨i0, hns0, hgt0⟩ := hmu_big
    refine ⟨∅, 1 / 2, by norm_num, by norm_num, fun α β ha hb => ?_⟩
    rw [hrew _ α β ha hb]
    have hbox0 := box_zero_of_large_mu d hns0 hgt0
    have hzero : weightedError S (divisorConvolution α β) (fun r => hbCentered H r
        (RemainingFreqReduction.Task3.Boxes.sift (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
          (RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff H 4) j k d))) = 0 := by
      unfold weightedError hbCentered
      refine Finset.sum_eq_zero fun r _ => ?_
      have h0 : ∑ n ∈ (Ico 1 H).filter Odd,
          (RemainingFreqReduction.Task3.Boxes.sift (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
            (RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff H 4) j k d)) n *
            hbKernel H r n = 0 := by
        refine Finset.sum_eq_zero fun n _ => ?_
        have hb0 : RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff H 4) j k d = 0 := hbox0
        simp [hb0, RemainingFreqReduction.Task3.Boxes.sift]
      dsimp only; rw [h0, mul_zero]
    rw [hzero, abs_zero]
    positivity
  push Not at hmu_big
  -- Case 0b: ∑ (d i).val >= k
  by_cases hsum_big : k ≤ ∑ i : RemSlots j, (d i).val
  · refine ⟨∅, 1 / 2, by norm_num, by norm_num, fun α β ha hb => ?_⟩
    rw [hrew _ α β ha hb]
    have hzero : weightedError S (divisorConvolution α β) (fun r => hbCentered H r
        (RemainingFreqReduction.Task3.Boxes.sift (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
          (RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff H 4) j k d))) = 0 := by
      unfold weightedError hbCentered
      refine Finset.sum_eq_zero fun r _ => ?_
      have h0 : ∑ n ∈ (Ico 1 H).filter Odd,
          (RemainingFreqReduction.Task3.Boxes.sift (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
            (RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff H 4) j k d)) n *
            hbKernel H r n = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hnH : n < 2 ^ k := (mem_Ico.mp (mem_filter.mp hn).1).2
        have hb0 : RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff H 4) j k d n = 0 :=
          box_zero_of_large_sum d hsum_big hnH
        simp [RemainingFreqReduction.Task3.Boxes.sift, hb0]
      dsimp only; rw [h0, mul_zero]
    rw [hzero, abs_zero]
    positivity
  push Not at hsum_big
  -- Case 0c: 2^(∑ d + 8) <= H / (Real.log H)^P_small
  by_cases hsmall : (2 : ℝ) ^ ((∑ i : RemSlots j, (d i).val) + 8) ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ P_small
  · refine ⟨∅, 1 / 2, by norm_num, by norm_num, fun α β ha hb => ?_⟩
    rw [hrew _ α β ha hb]
    have hc_bd : ∀ r ∈ S, |divisorConvolution α β r| ≤
        (((2 * J + 1 : ℕ) : ℝ) + 1) * (r.divisors.card : ℝ) ^ (2 * J + 1) := by
      intro r hr
      have hr0 : r ≠ 0 := by
        have := (mem_filter.mp hr).2; rintro rfl; simp at this
      have hconv := RemainingFreqReduction.Task3.HardAssembly.convolution_divisor_bound ha hb hr0
      simpa only [split_conv_eq_divisorConvolution, RemainingFreqReduction.Task3Boundary.tau] using hconv
    exact (hsmall_bd j hj d (divisorConvolution α β) hsmall hc_bd).trans hbudget
  push Not at hsmall
  -- Main case: greedy middle subset + cell decomposition
  have hLsum_lo : (1 - 1 / 10000000 : ℝ) * (k : ℝ) ≤ ((∑ i : RemSlots j, (d i).val : ℕ) : ℝ) := by
    have hpow_lt : (H : ℝ) ^ (1 - 1 / 10000000 : ℝ) < (2 : ℝ) ^ (∑ i : RemSlots j, (d i).val) := by
      have h1 : (H : ℝ) ^ (1 - 1 / 10000000 : ℝ) = (H : ℝ) / (H : ℝ) ^ (1 / 10000000 : ℝ) := by
        rw [Real.rpow_sub hHpos, Real.rpow_one]
      rw [h1]
      have h2 : (H : ℝ) / (H : ℝ) ^ (1 / 10000000 : ℝ) ≤ (H : ℝ) / (256 * (Real.log H) ^ P_small) :=
        div_le_div_of_nonneg_left hHpos.le (by positivity) hPgap
      have h3 : (H : ℝ) / (256 * (Real.log H) ^ P_small) < (2 : ℝ) ^ (∑ i : RemSlots j, (d i).val) := by
        have hpow8 : (2 : ℝ) ^ ((∑ i : RemSlots j, (d i).val) + 8) =
            256 * (2 : ℝ) ^ (∑ i : RemSlots j, (d i).val) := by rw [pow_add]; ring
        rw [hpow8] at hsmall
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hsmall
        linarith
      exact h2.trans_lt h3
    have hbase : (H : ℝ) ^ (1 - 1 / 10000000 : ℝ) = (2 : ℝ) ^ ((1 - 1 / 10000000 : ℝ) * (k : ℝ)) := by
      rw [two_pow_eq_rpow_div (by omega : 0 < k)]
      congr 1
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      field_simp [hk0]
    rw [hbase, ← Real.rpow_natCast] at hpow_lt
    exact ((Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow_lt).le
  have hL2 : k < 2 * ∑ i : RemSlots j, (d i).val := by
    have hk' : (100000000 : ℝ) ≤ k := by exact_mod_cast hkbig
    have : (k : ℝ) < 2 * ((∑ i : RemSlots j, (d i).val : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨t₀, ht0_lo, ht0_hi⟩ := greedy_middle_subset (fun i => (d i).val) hL2 hsum_big.le hmu_big hns
  let D_t : ℕ := ∑ i ∈ t₀, (d i).val
  let ν : ℝ := (D_t : ℝ) / (k : ℝ)
  let x : ℝ := ν - 25 / 1000000
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hν_lo : (1 / 3 - 1 / 30000000 : ℝ) ≤ ν := by
    rw [le_div_iff₀ hkR]
    have h1 : ((∑ i : RemSlots j, (d i).val : ℕ) : ℝ) ≤ 3 * (D_t : ℝ) := by exact_mod_cast ht0_lo
    linarith
  have hν_hi : ν ≤ 1 / 2 := by
    rw [div_le_iff₀ hkR]
    have h1 : 2 * (D_t : ℝ) ≤ ((∑ i : RemSlots j, (d i).val : ℕ) : ℝ) := by exact_mod_cast ht0_hi
    have h2 : ((∑ i : RemSlots j, (d i).val : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsum_big.le
    linarith
  refine ⟨∅, x, by dsimp only [x]; linarith, by dsimp only [x]; linarith, fun α β ha hb => ?_⟩
  rw [hrew x α β ha hb]
  have hfp : FactorPair J k x α β := factorPair_of_split_factor ha hb
  have hc_bd : ∀ r ∈ S, |divisorConvolution α β r| ≤
      (((2 * J + 1 : ℕ) : ℝ) + 1) * (r.divisors.card : ℝ) ^ (2 * J + 1) := by
    intro r hr
    have hr0 : r ≠ 0 := by
      have := (mem_filter.mp hr).2; rintro rfl; simp at this
    have hconv := RemainingFreqReduction.Task3.HardAssembly.convolution_divisor_bound ha hb hr0
    simpa only [split_conv_eq_divisorConvolution, RemainingFreqReduction.Task3Boundary.tau] using hconv
  -- Partition gridCells into Good and Bad
  let Good := (gridCells H W j).filter (fun p => isGoodCell k j W d p)
  let Bad := (gridCells H W j).filter (fun p => ¬ isGoodCell k j W d p)
  have hcenter_decomp : ∀ r,
      hbCentered H r (RemainingFreqReduction.Task3.Boxes.sift (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
        (RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff H 4) j k d)) =
      (∑ p ∈ Good,
        (hbCentered H r (remLongSide k j W p (goodCellSide H W j p t₀) false *
            r3ShortSide H W p (goodCellSide H W j p t₀) (slotG false)) +
         hbCentered H r (remLongSide k j W p (goodCellSide H W j p t₀) true *
            r3ShortSide H W p (goodCellSide H W j p t₀) (slotG true)))) +
      hbCentered H r (∑ p ∈ Bad, boxCell k j W d p) := by
    intro r
    unfold hbCentered
    have hgood_sum :
        (∑ p ∈ Good,
          (∑ n ∈ (Ico 1 H).filter Odd,
              (remLongSide k j W p (goodCellSide H W j p t₀) false *
                r3ShortSide H W p (goodCellSide H W j p t₀) (slotG false)) n * hbKernel H r n +
           ∑ n ∈ (Ico 1 H).filter Odd,
              (remLongSide k j W p (goodCellSide H W j p t₀) true *
                r3ShortSide H W p (goodCellSide H W j p t₀) (slotG true)) n * hbKernel H r n)) =
        ∑ n ∈ (Ico 1 H).filter Odd, (∑ p ∈ Good, boxCell k j W d p n) * hbKernel H r n := by
      trans (∑ p ∈ Good, ∑ n ∈ (Ico 1 H).filter Odd, boxCell k j W d p n * hbKernel H r n)
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnH : n ≤ H := (mem_Ico.mp (mem_filter.mp hn).1).2.le
        rw [boxCell_eq_two_sides (by omega) d (mem_filter.mp hp).2 (goodCellSide H W j p t₀) hnH, add_mul]
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ => (Finset.sum_mul _ _ _).symm
    rw [hgood_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnH : n ≤ H := (mem_Ico.mp (mem_filter.mp hn).1).2.le
    rw [RemainingFreqReduction.Task3.Boxes.eval_sum, ← add_mul, sift_box_eq_sum_cells k j W d hnH]
    congr 1
    exact (Finset.sum_filter_add_sum_filter_not (gridCells H W j) (fun p => isGoodCell k j W d p)
      (fun p => boxCell k j W d p n)).symm
  have hwe_decomp :
      weightedError S (divisorConvolution α β) (fun r => hbCentered H r
        (RemainingFreqReduction.Task3.Boxes.sift (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
          (RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff H 4) j k d))) =
      (∑ p ∈ Good,
        (weightedError S (divisorConvolution α β) (fun r => hbCentered H r
            (remLongSide k j W p (goodCellSide H W j p t₀) false *
              r3ShortSide H W p (goodCellSide H W j p t₀) (slotG false))) +
         weightedError S (divisorConvolution α β) (fun r => hbCentered H r
            (remLongSide k j W p (goodCellSide H W j p t₀) true *
              r3ShortSide H W p (goodCellSide H W j p t₀) (slotG true))))) +
      weightedError S (divisorConvolution α β) (fun r => hbCentered H r (∑ p ∈ Bad, boxCell k j W d p)) := by
    unfold weightedError
    have h1 : ∀ r ∈ S,
        divisorConvolution α β r * hbCentered H r
          (RemainingFreqReduction.Task3.Boxes.sift (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
            (RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff H 4) j k d)) =
        (∑ p ∈ Good,
          (divisorConvolution α β r * hbCentered H r
              (remLongSide k j W p (goodCellSide H W j p t₀) false *
                r3ShortSide H W p (goodCellSide H W j p t₀) (slotG false)) +
           divisorConvolution α β r * hbCentered H r
              (remLongSide k j W p (goodCellSide H W j p t₀) true *
                r3ShortSide H W p (goodCellSide H W j p t₀) (slotG true)))) +
        divisorConvolution α β r * hbCentered H r (∑ p ∈ Bad, boxCell k j W d p) := by
      intro r _
      rw [hcenter_decomp r, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun p _ => mul_add _ _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun p _ => Finset.sum_add_distrib
  have hgood_total :
      |∑ p ∈ Good,
        (weightedError S (divisorConvolution α β) (fun r => hbCentered H r
            (remLongSide k j W p (goodCellSide H W j p t₀) false *
              r3ShortSide H W p (goodCellSide H W j p t₀) (slotG false))) +
         weightedError S (divisorConvolution α β) (fun r => hbCentered H r
            (remLongSide k j W p (goodCellSide H W j p t₀) true *
              r3ShortSide H W p (goodCellSide H W j p t₀) (slotG true))))| ≤
      ((H : ℝ) / (Real.log H) ^ A) / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ p ∈ Good,
        |weightedError S (divisorConvolution α β) (fun r => hbCentered H r
            (remLongSide k j W p (goodCellSide H W j p t₀) false *
              r3ShortSide H W p (goodCellSide H W j p t₀) (slotG false))) +
         weightedError S (divisorConvolution α β) (fun r => hbCentered H r
            (remLongSide k j W p (goodCellSide H W j p t₀) true *
              r3ShortSide H W p (goodCellSide H W j p t₀) (slotG true)))| ≤
        2 * ((H : ℝ) / (Real.log H) ^ A_cell) := by
      intro p hp
      have hgp := (mem_filter.mp hp).2
      have h0 := hgood_bd j hj d t₀ hLsum_lo hsmall ht0_lo ht0_hi p hgp false α β hfp
      have h1 := hgood_bd j hj d t₀ hLsum_lo hsmall ht0_lo ht0_hi p hgp true α β hfp
      exact (abs_add_le _ _).trans (by linarith)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_good : (Good.card : ℝ) ≤ (Real.log H) ^ (16 * (W + 2)) := by
      have hle : (Good.card : ℝ) ≤ ((gridCells H W j).card : ℝ) := by
        exact_mod_cast card_le_card (filter_subset _ _)
      exact hle.trans (gridCells_card_le hj (by linarith))
    calc
      (Good.card : ℝ) * (2 * ((H : ℝ) / (Real.log H) ^ A_cell))
        ≤ (Real.log H) ^ (16 * (W + 2)) * (2 * ((H : ℝ) / (Real.log H) ^ A_cell)) := by gcongr
      _ = (4 / (Real.log H) ^ 2) * (((H : ℝ) / (Real.log H) ^ A) / 2) := by
          dsimp only [A_cell, remCellA]
          rw [pow_add, pow_add]
          field_simp [hL0.ne']
          ring
      _ ≤ 1 * (((H : ℝ) / (Real.log H) ^ A) / 2) := by
          gcongr
          rw [div_le_one (by positivity)]
          nlinarith only [hL4]
      _ = ((H : ℝ) / (Real.log H) ^ A) / 2 := one_mul _
  have hbad_total := hbad_bd j hj d (divisorConvolution α β) hc_bd
  rw [hwe_decomp]
  have hcomb : |weightedError S (divisorConvolution α β) (fun r => hbCentered H r
      (RemainingFreqReduction.Task3.Boxes.sift (RemainingFreqReduction.Task3.Boxes.smallPrimeProduct k)
        (RemainingFreqReduction.Task3.Boxes.box (RemainingFreqReduction.Task3HB.cutoff H 4) j k d)))| ≤
      (H : ℝ) / (Real.log H) ^ A := by
    rw [hwe_decomp]
    exact (abs_add_le _ _).trans (by linarith [hgood_total, hbad_total])
  rw [← hwe_decomp]
  exact hcomb.trans hbudget

end
end Goldbach.Dyadic2k.HighModulus.RemFreq
