import Conjectures.TwinPrimes.ChenMidRangeGrh.Core2B

namespace SwitchedPrincipalAssemblyProto
open Real Finset
open ChenSections.UpperSupportProof ChenSections.UpperMassProof ChenSections.UpperMass
open ChenMidRange ChenMidRange.OrdinaryRows
open scoped BigOperators Classical
theorem zeroMedPair_principal_collapse {x y : ℕ} {b yl Delta W_cap U : ℝ}
    (hx : 1 < x) (hb : Real.log (x : ℝ) ≤ b) (hy2 : 2 ≤ y)
    (hyl_lo : Real.log (y : ℝ) ≤ yl) (hyl_hi : yl ≤ Real.log ((y + 1 : ℕ) : ℝ))
    (hD : 0 < Delta) (hW : 0 < W_cap) (hU : 0 < U)
    (hyl2 : Real.log 2 + Delta < yl) (h3y : 3 * yl < b) :
    let M0 := (b - yl) / 2
    let large0 := b - 2 * yl
    let W0 := min W_cap ((M0 - yl) / 2)
    let phi := trapW (yl - Delta) yl M0 (M0 + W0)
    let psi := trapW M0 (M0 + W0) large0 (large0 + U)
    let Qs0 := (Finset.Icc (3 : ℕ) ⌊Real.exp (M0 + W0)⌋₊).filter fun p : ℕ =>
      p.Prime ∧ yl - Delta < Real.log (p : ℝ) ∧ Real.log (p : ℝ) < M0 + W0
    let P2 := (Finset.Icc (2 : ℕ) ⌊Real.exp (M0 + W0)⌋₊).filter Nat.Prime
    let P3 := (Finset.Icc (2 : ℕ) ⌊Real.exp (large0 + U)⌋₊).filter Nat.Prime
    let P_eff := P3.filter fun p : ℕ => yl - Delta < Real.log (p : ℝ)
    let Strip := (Finset.Icc (2 : ℕ) ⌊Real.exp yl⌋₊).filter fun p : ℕ =>
      p.Prime ∧ yl - Delta < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ yl
    (1 / 6 : ℝ) * (∑ p1 ∈ Qs0, ∑ p2 ∈ P2, ∑ p3 ∈ P2,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) +
    (1 / 2 : ℝ) * (∑ p1 ∈ Qs0, ∑ p2 ∈ P2, ∑ p3 ∈ P3,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) ≤
      (∑ p1 ∈ (Finset.Ioc y x).filter Nat.Prime,
        ∑ p2 ∈ (Finset.Ioc p1 x).filter Nat.Prime,
          ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime, ChenMidRange.profile x b (p1 * p2 * p3)) +
      (3 / 2 : ℝ) * (∑ p1 ∈ Strip, ∑ p2 ∈ P_eff,
        ∑ p3 ∈ (Finset.Icc 2 (x / (p1 * p2))).filter Nat.Prime, ChenMidRange.profile x b (p1 * p2 * p3)) +
      (2 : ℝ) * (∑ r ∈ (Finset.Ioc y x).filter Nat.Prime,
        ∑ s ∈ (Finset.Icc 2 (x / r ^ 2)).filter Nat.Prime, ChenMidRange.profile x b (r * r * s)) := by
  intro M0 large0 W0 phi psi Qs0 P2 P3 P_eff Strip
  have hM0 : yl < M0 := by dsimp [M0]; linarith
  have hW0_pos : 0 < W0 := lt_min hW (by linarith)
  have hW0_le : W0 ≤ (M0 - yl) / 2 := min_le_right _ _
  have hMW0_le : M0 + W0 ≤ large0 := by dsimp [M0, large0] at hW0_le hM0 ⊢; linarith
  have hphi_nn : ∀ v, 0 ≤ phi v := trapW_nonneg' (by linarith) hM0.le (by linarith)
  have hphi_le1 : ∀ v, phi v ≤ 1 := trapW_le_one' (by linarith) hM0.le (by linarith)
  have hpsi_nn : ∀ v, 0 ≤ psi v := trapW_nonneg' (by linarith) hMW0_le (by linarith)
  have hpsi_le1 : ∀ v, psi v ≤ 1 := trapW_le_one' (by linarith) hMW0_le (by linarith)
  have hP2_sub : P2 ⊆ P3 := fun p hp => by
    simp only [P2, P3, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith)))⟩, hp.2⟩
  have hQs0_sub : Qs0 ⊆ P_eff := fun p hp => by
    simp only [Qs0, P_eff, P3, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨⟨by omega, hp.1.2.trans (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith)))⟩, hp.2.1⟩, hp.2.2.1⟩
  have hphi_zero_not_Qs0 : ∀ p ∈ P_eff, p ∉ Qs0 → phi (Real.log (p : ℝ)) = 0 := fun p hp hnot => by
    have hm := Finset.mem_filter.mp hp
    have hpr := (Finset.mem_filter.mp hm.1).2
    have hgt_lo : yl - Delta < Real.log (p : ℝ) := hm.2
    have hp3 : 3 ≤ p := by
      have hp2 := hpr.two_le
      by_contra hlt
      have hp_eq : p = 2 := by omega
      subst hp_eq
      rw [Nat.cast_ofNat] at hgt_lo
      linarith
    have hge : M0 + W0 ≤ Real.log (p : ℝ) := by
      by_contra hlt
      have hlt' : Real.log (p : ℝ) < M0 + W0 := not_le.mp hlt
      have hfl : p ≤ ⌊Real.exp (M0 + W0)⌋₊ :=
        Nat.le_floor ((Real.log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mp hlt'.le)
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hfl⟩, hpr, hgt_lo, hlt'⟩)
    unfold phi trapW
    by_cases heq : Real.log (p : ℝ) = M0 + W0
    · rw [heq, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left le_rfl]
      simp
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_right (by have : M0 + W0 < Real.log (p : ℝ) := lt_of_le_of_ne hge (Ne.symm heq); linarith)]
  have hphi_zero_not_P2 : ∀ p ∈ P3, p ∉ P2 → phi (Real.log (p : ℝ)) = 0 := fun p hp hnot => by
    have hmem := Finset.mem_filter.mp hp
    have hgt : ⌊Real.exp (M0 + W0)⌋₊ < p := by
      by_contra hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmem.1).1, by omega⟩, hmem.2⟩)
    have hlog_gt : M0 + W0 < Real.log (p : ℝ) :=
      (Real.lt_log_iff_exp_lt (by exact_mod_cast hmem.2.pos)).mpr ((Nat.floor_lt (Real.exp_pos _).le).mp hgt)
    unfold phi trapW
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have hphi_zero_not_eff : ∀ p ∈ P3, p ∉ P_eff → phi (Real.log (p : ℝ)) = 0 := fun p hp hnot => by
    have hle : Real.log (p : ℝ) ≤ yl - Delta := by
      by_contra hgt; exact hnot (Finset.mem_filter.mpr ⟨hp, not_le.mp hgt⟩)
    exact trapW_eq_zero_of_le' hle
  have hpsi_zero_not_eff : ∀ p ∈ P3, p ∉ P_eff → psi (Real.log (p : ℝ)) = 0 := fun p hp hnot => by
    have hle : Real.log (p : ℝ) ≤ yl - Delta := by
      by_contra hgt; exact hnot (Finset.mem_filter.mpr ⟨hp, not_le.mp hgt⟩)
    exact trapW_eq_zero_of_le' (by linarith)
  have hpeff_sub : P_eff ⊆ P3 := Finset.filter_subset _ _
  have hsum_eff : ∀ (g : ℕ → ℝ) (h0 : ∀ p ∈ P3, p ∉ P_eff → g p = 0) (F : ℕ → ℝ),
      (∑ p ∈ P3, g p * F p) = ∑ p ∈ P_eff, g p * F p := fun g h0 F =>
    (Finset.sum_subset hpeff_sub fun p hp hnot => by rw [h0 p hp hnot, zero_mul]).symm
  have hext1 :
      (∑ p1 ∈ Qs0, ∑ p2 ∈ P2, ∑ p3 ∈ P2,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) =
      ∑ p1 ∈ P_eff, ∑ p2 ∈ P_eff, ∑ p3 ∈ P_eff,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3) := by
    rw [Finset.sum_subset hQs0_sub fun p1 hp1 hnot => by
      refine Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun p3 _ => by
        rw [hphi_zero_not_Qs0 p1 hp1 hnot, zero_mul, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Finset.sum_subset hP2_sub fun p2 hp2 hnot => by
      refine Finset.sum_eq_zero fun p3 _ => by rw [hphi_zero_not_P2 p2 hp2 hnot, mul_zero, zero_mul, zero_mul]]
    rw [← Finset.sum_subset hpeff_sub fun p2 hp2 hnot => by
      refine Finset.sum_eq_zero fun p3 _ => by rw [hphi_zero_not_eff p2 hp2 hnot, mul_zero, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    rw [Finset.sum_subset hP2_sub fun p3 hp3 hnot => by rw [hphi_zero_not_P2 p3 hp3 hnot, mul_zero, zero_mul]]
    exact (Finset.sum_subset hpeff_sub fun p3 hp3 hnot => by rw [hphi_zero_not_eff p3 hp3 hnot, mul_zero, zero_mul]).symm
  have hext2 :
      (∑ p1 ∈ Qs0, ∑ p2 ∈ P2, ∑ p3 ∈ P3,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) =
      ∑ p1 ∈ P_eff, ∑ p2 ∈ P_eff, ∑ p3 ∈ P_eff,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3) := by
    rw [Finset.sum_subset hQs0_sub fun p1 hp1 hnot => by
      refine Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun p3 _ => by
        rw [hphi_zero_not_Qs0 p1 hp1 hnot, zero_mul, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Finset.sum_subset hP2_sub fun p2 hp2 hnot => by
      refine Finset.sum_eq_zero fun p3 _ => by rw [hphi_zero_not_P2 p2 hp2 hnot, mul_zero, zero_mul, zero_mul]]
    rw [← Finset.sum_subset hpeff_sub fun p2 hp2 hnot => by
      refine Finset.sum_eq_zero fun p3 _ => by rw [hphi_zero_not_eff p2 hp2 hnot, mul_zero, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    exact (Finset.sum_subset hpeff_sub fun p3 hp3 hnot => by rw [hpsi_zero_not_eff p3 hp3 hnot, mul_zero, zero_mul]).symm
  rw [hext1, hext2]
  let P_lo := P_eff.filter (fun p => p ≤ y)
  let P_hi := P_eff.filter (fun p => y < p)
  have hpart : ∀ f : ℕ → ℝ, (∑ p ∈ P_eff, f p) = (∑ p ∈ P_lo, f p) + (∑ p ∈ P_hi, f p) := fun f => by
    have h := (Finset.sum_filter_add_sum_filter_not P_eff (fun p => p ≤ y) f).symm
    rw [h]; congr 1; congr 1; ext p; simp only [P_hi, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hPlo_sub_Strip : P_lo ⊆ Strip := fun p hp => by
    have hm := Finset.mem_filter.mp hp
    have hm2 := Finset.mem_filter.mp hm.1
    have hpr := (Finset.mem_filter.mp hm2.1).2
    have hlog_le : Real.log (p : ℝ) ≤ yl :=
      (Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hm.2)).trans hyl_lo
    have hfl : p ≤ ⌊Real.exp yl⌋₊ := Nat.le_floor ((Real.log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mp hlog_le)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hfl⟩, hpr, hm2.2, hlog_le⟩
  have hlo_psi0 : ∀ p ∈ P_lo, psi (Real.log (p : ℝ)) = 0 := fun p hp => by
    have hm := Finset.mem_filter.mp hp
    have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hm.1).1).2
    have hlog_le : Real.log (p : ℝ) ≤ yl :=
      (Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hm.2)).trans hyl_lo
    exact trapW_eq_zero_of_le' (by linarith)
  have hpr_eff : ∀ p ∈ P_eff, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hprof_nn : ∀ p1 ∈ P_eff, ∀ p2 ∈ P_eff, ∀ p3 ∈ P_eff, 0 ≤ ChenMidRange.profile x b (p1 * p2 * p3) :=
    fun p1 hp1 p2 hp2 p3 hp3 =>
      ChenMidRange.SwitchedRows.profile_nonneg hx (Nat.mul_pos (Nat.mul_pos (hpr_eff p1 hp1).pos (hpr_eff p2 hp2).pos) (hpr_eff p3 hp3).pos) hb
  have hstrip_bd : ∀ p1 ∈ P_lo, ∀ p2 ∈ P_eff,
      (∑ p3 ∈ P_eff, ChenMidRange.profile x b (p1 * p2 * p3)) ≤
        ∑ p3 ∈ (Finset.Icc 2 (x / (p1 * p2))).filter Nat.Prime, ChenMidRange.profile x b (p1 * p2 * p3) := fun p1 hp1 p2 hp2 => by
    have hfilt : (∑ p3 ∈ P_eff, ChenMidRange.profile x b (p1 * p2 * p3)) =
        ∑ p3 ∈ P_eff.filter (fun p3 => p1 * p2 * p3 ≤ x), ChenMidRange.profile x b (p1 * p2 * p3) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p3 _ => ?_
      split_ifs with hle
      · rfl
      · exact profile_zero_of_gt (not_le.mp hle)
    rw [hfilt]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p3 hp3 _ =>
      ChenMidRange.SwitchedRows.profile_nonneg hx
        (Nat.mul_pos (Nat.mul_pos (hpr_eff p1 (Finset.mem_filter.mp hp1).1).pos (hpr_eff p2 hp2).pos)
          (Finset.mem_filter.mp hp3).2.pos) hb
    intro p3 hp3
    have hm := Finset.mem_filter.mp hp3
    have hpr3 := hpr_eff p3 hm.1
    have hdiv : p3 ≤ x / (p1 * p2) :=
      (Nat.le_div_iff_mul_le (Nat.mul_pos (hpr_eff p1 (Finset.mem_filter.mp hp1).1).pos (hpr_eff p2 hp2).pos)).mpr (by linarith [hm.2])
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr3.two_le, hdiv⟩, hpr3⟩
  let S_strip : ℝ := ∑ p1 ∈ Strip, ∑ p2 ∈ P_eff,
    ∑ p3 ∈ (Finset.Icc 2 (x / (p1 * p2))).filter Nat.Prime, ChenMidRange.profile x b (p1 * p2 * p3)
  have hPlo_le_S :
      (∑ p1 ∈ P_lo, ∑ p2 ∈ P_eff, ∑ p3 ∈ P_eff, ChenMidRange.profile x b (p1 * p2 * p3)) ≤ S_strip := by
    refine (Finset.sum_le_sum fun p1 hp1 => Finset.sum_le_sum fun p2 hp2 => hstrip_bd p1 hp1 p2 hp2).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hPlo_sub_Strip fun p1 hp1 _ =>
      Finset.sum_nonneg fun p2 hp2 => Finset.sum_nonneg fun p3 hp3 =>
        ChenMidRange.SwitchedRows.profile_nonneg hx
          (Nat.mul_pos (Nat.mul_pos (Finset.mem_filter.mp hp1).2.1.pos (hpr_eff p2 hp2).pos)
            (Finset.mem_filter.mp hp3).2.pos) hb
  have h1_split :
      (∑ p1 ∈ P_eff, ∑ p2 ∈ P_eff, ∑ p3 ∈ P_eff,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) ≤
      3 * S_strip +
      (∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ∑ p3 ∈ P_hi,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) := by
    have hcoeff1 : ∀ p1 ∈ P_eff, ∀ p2 ∈ P_eff, ∀ p3 ∈ P_eff,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3) ≤
        ChenMidRange.profile x b (p1 * p2 * p3) := fun p1 hp1 p2 hp2 p3 hp3 => by
      have hc : phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) ≤ 1 := by
        have h12 : phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) ≤ 1 :=
          (mul_le_mul (hphi_le1 _) (hphi_le1 _) (hphi_nn _) (by norm_num)).trans_eq (one_mul 1)
        exact (mul_le_mul h12 (hphi_le1 _) (hphi_nn _) (by norm_num)).trans_eq (one_mul 1)
      exact (mul_le_mul_of_nonneg_right hc (hprof_nn p1 hp1 p2 hp2 p3 hp3)).trans_eq (one_mul _)
    have hsub_hi : P_hi ⊆ P_eff := Finset.filter_subset _ _
    have hT1 : (∑ p1 ∈ P_lo, ∑ p2 ∈ P_eff, ∑ p3 ∈ P_eff,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) ≤ S_strip :=
      (Finset.sum_le_sum fun p1 hp1 => Finset.sum_le_sum fun p2 hp2 => Finset.sum_le_sum fun p3 hp3 =>
        hcoeff1 p1 (Finset.mem_filter.mp hp1).1 p2 hp2 p3 hp3).trans hPlo_le_S
    have hT2 : (∑ p1 ∈ P_hi, ∑ p2 ∈ P_lo, ∑ p3 ∈ P_eff,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) ≤ S_strip := by
      refine (Finset.sum_le_sum fun p1 hp1 => Finset.sum_le_sum fun p2 hp2 => Finset.sum_le_sum fun p3 hp3 =>
        hcoeff1 p1 (hsub_hi hp1) p2 (Finset.mem_filter.mp hp2).1 p3 hp3).trans ?_
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun p2 hp2 => Finset.sum_le_sum_of_subset_of_nonneg hsub_hi fun p1 hp1 _ =>
        Finset.sum_nonneg fun p3 hp3 => hprof_nn p1 hp1 p2 (Finset.mem_filter.mp hp2).1 p3 hp3).trans ?_
      have hrew : (∑ p2 ∈ P_lo, ∑ p1 ∈ P_eff, ∑ p3 ∈ P_eff, ChenMidRange.profile x b (p1 * p2 * p3)) =
          ∑ p2 ∈ P_lo, ∑ p1 ∈ P_eff, ∑ p3 ∈ P_eff, ChenMidRange.profile x b (p2 * p1 * p3) :=
        Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p3 _ => by
          rw [show p1 * p2 * p3 = p2 * p1 * p3 by ring]
      rw [hrew]; exact hPlo_le_S
    have hT3 : (∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ∑ p3 ∈ P_lo,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) ≤ S_strip := by
      refine (Finset.sum_le_sum fun p1 hp1 => Finset.sum_le_sum fun p2 hp2 => Finset.sum_le_sum fun p3 hp3 =>
        hcoeff1 p1 (hsub_hi hp1) p2 (hsub_hi hp2) p3 (Finset.mem_filter.mp hp3).1).trans ?_
      have hsw : (∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ∑ p3 ∈ P_lo, ChenMidRange.profile x b (p1 * p2 * p3)) =
          ∑ p3 ∈ P_lo, ∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ChenMidRange.profile x b (p3 * p1 * p2) := by
        have h1 : (∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ∑ p3 ∈ P_lo, ChenMidRange.profile x b (p1 * p2 * p3)) =
            ∑ p1 ∈ P_hi, ∑ p3 ∈ P_lo, ∑ p2 ∈ P_hi, ChenMidRange.profile x b (p1 * p2 * p3) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by
          rw [show p1 * p2 * p3 = p3 * p1 * p2 by ring]
      rw [hsw]
      refine (Finset.sum_le_sum fun p3 hp3 =>
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_hi fun p1 hp1 _ =>
          Finset.sum_nonneg fun p2 hp2 => hprof_nn p3 (Finset.mem_filter.mp hp3).1 p1 hp1 p2 (hsub_hi hp2)).trans
        (Finset.sum_le_sum fun p1 hp1 => Finset.sum_le_sum_of_subset_of_nonneg hsub_hi fun p2 hp2 _ =>
          hprof_nn p3 (Finset.mem_filter.mp hp3).1 p1 hp1 p2 hp2)).trans hPlo_le_S
    rw [hpart]
    have hmid : (∑ p1 ∈ P_hi, ∑ p2 ∈ P_eff, ∑ p3 ∈ P_eff,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) =
        (∑ p1 ∈ P_hi, ∑ p2 ∈ P_lo, ∑ p3 ∈ P_eff,
          phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) +
        (∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ∑ p3 ∈ P_lo,
          phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) +
        (∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ∑ p3 ∈ P_hi,
          phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) := by
      have s1 : ∀ p1 ∈ P_hi, (∑ p2 ∈ P_eff, ∑ p3 ∈ P_eff,
          phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) =
          (∑ p2 ∈ P_lo, ∑ p3 ∈ P_eff,
            phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) +
          ((∑ p2 ∈ P_hi, ∑ p3 ∈ P_lo,
            phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) +
           (∑ p2 ∈ P_hi, ∑ p3 ∈ P_hi,
            phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3))) := fun p1 _ => by
        rw [hpart]; congr 1; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p2 _ => hpart _
      rw [Finset.sum_congr rfl s1, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
    rw [hmid]; linarith
  have h2_split :
      (∑ p1 ∈ P_eff, ∑ p2 ∈ P_eff, ∑ p3 ∈ P_eff,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) ≤
      2 * S_strip +
      (∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ∑ p3 ∈ P_hi,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) := by
    have hcoeff2 : ∀ p1 ∈ P_eff, ∀ p2 ∈ P_eff, ∀ p3 ∈ P_eff,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3) ≤
        ChenMidRange.profile x b (p1 * p2 * p3) := fun p1 hp1 p2 hp2 p3 hp3 => by
      have hc : phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) ≤ 1 := by
        have h12 : phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) ≤ 1 :=
          (mul_le_mul (hphi_le1 _) (hphi_le1 _) (hphi_nn _) (by norm_num)).trans_eq (one_mul 1)
        exact (mul_le_mul h12 (hpsi_le1 _) (hpsi_nn _) (by norm_num)).trans_eq (one_mul 1)
      exact (mul_le_mul_of_nonneg_right hc (hprof_nn p1 hp1 p2 hp2 p3 hp3)).trans_eq (one_mul _)
    have hsub_hi : P_hi ⊆ P_eff := Finset.filter_subset _ _
    have hT1 : (∑ p1 ∈ P_lo, ∑ p2 ∈ P_eff, ∑ p3 ∈ P_eff,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) ≤ S_strip :=
      (Finset.sum_le_sum fun p1 hp1 => Finset.sum_le_sum fun p2 hp2 => Finset.sum_le_sum fun p3 hp3 =>
        hcoeff2 p1 (Finset.mem_filter.mp hp1).1 p2 hp2 p3 hp3).trans hPlo_le_S
    have hT2 : (∑ p1 ∈ P_hi, ∑ p2 ∈ P_lo, ∑ p3 ∈ P_eff,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) ≤ S_strip := by
      refine (Finset.sum_le_sum fun p1 hp1 => Finset.sum_le_sum fun p2 hp2 => Finset.sum_le_sum fun p3 hp3 =>
        hcoeff2 p1 (hsub_hi hp1) p2 (Finset.mem_filter.mp hp2).1 p3 hp3).trans ?_
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun p2 hp2 => Finset.sum_le_sum_of_subset_of_nonneg hsub_hi fun p1 hp1 _ =>
        Finset.sum_nonneg fun p3 hp3 => hprof_nn p1 hp1 p2 (Finset.mem_filter.mp hp2).1 p3 hp3).trans ?_
      have hrew : (∑ p2 ∈ P_lo, ∑ p1 ∈ P_eff, ∑ p3 ∈ P_eff, ChenMidRange.profile x b (p1 * p2 * p3)) =
          ∑ p2 ∈ P_lo, ∑ p1 ∈ P_eff, ∑ p3 ∈ P_eff, ChenMidRange.profile x b (p2 * p1 * p3) :=
        Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p3 _ => by
          rw [show p1 * p2 * p3 = p2 * p1 * p3 by ring]
      rw [hrew]; exact hPlo_le_S
    rw [hpart]
    have hmid : (∑ p1 ∈ P_hi, ∑ p2 ∈ P_eff, ∑ p3 ∈ P_eff,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) =
        (∑ p1 ∈ P_hi, ∑ p2 ∈ P_lo, ∑ p3 ∈ P_eff,
          phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) +
        (∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ∑ p3 ∈ P_hi,
          phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) := by
      have s1 : ∀ p1 ∈ P_hi, (∑ p2 ∈ P_eff, ∑ p3 ∈ P_eff,
          phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) =
          (∑ p2 ∈ P_lo, ∑ p3 ∈ P_eff,
            phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) +
          (∑ p2 ∈ P_hi, ∑ p3 ∈ P_hi,
            phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) := fun p1 _ => by
        rw [hpart]; congr 1
        refine Finset.sum_congr rfl fun p2 _ => ?_
        rw [hpart]
        have hz : (∑ p3 ∈ P_lo, phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) = 0 :=
          Finset.sum_eq_zero fun p3 hp3 => by rw [hlo_psi0 p3 hp3, mul_zero, zero_mul]
        rw [hz, zero_add]
      rw [Finset.sum_congr rfl s1, Finset.sum_add_distrib]
    rw [hmid]; linarith
  have hcore_hi :
      (1 / 6 : ℝ) * (∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ∑ p3 ∈ P_hi,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) +
      (1 / 2 : ℝ) * (∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ∑ p3 ∈ P_hi,
        phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) ≤
      (∑ p1 ∈ (Finset.Ioc y x).filter Nat.Prime,
        ∑ p2 ∈ (Finset.Ioc p1 x).filter Nat.Prime,
          ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime, ChenMidRange.profile x b (p1 * p2 * p3)) +
      (2 : ℝ) * (∑ r ∈ (Finset.Ioc y x).filter Nat.Prime,
        ∑ s ∈ (Finset.Icc 2 (x / r ^ 2)).filter Nat.Prime, ChenMidRange.profile x b (r * r * s)) := by
    let F_comb : ℕ → ℕ → ℕ → ℝ := fun p1 p2 p3 =>
      ((1 / 6 : ℝ) * (phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ))) +
       (1 / 2 : ℝ) * (phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)))) *
        ChenMidRange.profile x b (p1 * p2 * p3)
    have hcomb_eq :
        (1 / 6 : ℝ) * (∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ∑ p3 ∈ P_hi,
          phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) +
        (1 / 2 : ℝ) * (∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ∑ p3 ∈ P_hi,
          phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (p1 * p2 * p3)) =
        (∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ∑ p3 ∈ P_hi, if p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 then F_comb p1 p2 p3 else 0) +
        (∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ∑ p3 ∈ P_hi, if ¬ (p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3) then F_comb p1 p2 p3 else 0) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun p3 _ => ?_
      by_cases h : p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3
      · rw [ite_eq_left h, ite_eq_right (not_not.mpr h), add_zero]; dsimp [F_comb]; ring
      · rw [ite_eq_right h, ite_eq_left h, zero_add]; dsimp [F_comb]; ring
    rw [hcomb_eq, triple_sum_distinct_to_ordered]
    refine add_le_add ?_ ?_
    ·
      have hord_le : ∀ p1 ∈ P_hi, ∀ p2 ∈ P_hi, ∀ p3 ∈ P_hi,
          (if p1 < p2 ∧ p2 < p3 then
            F_comb p1 p2 p3 + F_comb p1 p3 p2 + F_comb p2 p1 p3 + F_comb p2 p3 p1 + F_comb p3 p1 p2 + F_comb p3 p2 p1
           else 0) ≤
          if p1 < p2 ∧ p2 < p3 ∧ p1 * p2 * p3 ≤ x then ChenMidRange.profile x b (p1 * p2 * p3) else 0 :=
        fun p1 hp1 p2 hp2 p3 hp3 => by
          by_cases h123 : p1 < p2 ∧ p2 < p3
          · rw [ite_eq_left h123]
            have hpr1 := hpr_eff p1 (Finset.mem_filter.mp hp1).1
            have hpr2 := hpr_eff p2 (Finset.mem_filter.mp hp2).1
            have hpr3 := hpr_eff p3 (Finset.mem_filter.mp hp3).1
            by_cases hle : p1 * p2 * p3 ≤ x
            · rw [ite_eq_left ⟨h123.1, h123.2, hle⟩]
              have hy_lt1 : y < p1 := (Finset.mem_filter.mp hp1).2
              have hp1R : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hpr1.pos
              have hp2R : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hpr2.pos
              have hp3R : (0 : ℝ) < (p3 : ℝ) := by exact_mod_cast hpr3.pos
              have hlp1 : yl ≤ Real.log (p1 : ℝ) :=
                hyl_hi.trans (Real.log_le_log (by positivity) (by exact_mod_cast hy_lt1 : ((y + 1 : ℕ) : ℝ) ≤ (p1 : ℝ)))
              have hlp12 : Real.log (p1 : ℝ) < Real.log (p2 : ℝ) := Real.log_lt_log hp1R (by exact_mod_cast h123.1)
              have hlp23 : Real.log (p2 : ℝ) < Real.log (p3 : ℝ) := Real.log_lt_log hp2R (by exact_mod_cast h123.2)
              have hlog_sum : Real.log (p1 : ℝ) + Real.log (p2 : ℝ) + Real.log (p3 : ℝ) ≤ b := by
                have heq : Real.log (p1 : ℝ) + Real.log (p2 : ℝ) + Real.log (p3 : ℝ) = Real.log ((p1 * p2 * p3 : ℕ) : ℝ) := by
                  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (mul_pos hp1R hp2R).ne' hp3R.ne', Real.log_mul hp1R.ne' hp2R.ne']
                have hpos123 : (0 : ℝ) < ((p1 * p2 * p3 : ℕ) : ℝ) := by
                  exact_mod_cast Nat.mul_pos (Nat.mul_pos hpr1.pos hpr2.pos) hpr3.pos
                rw [heq]; exact (Real.log_le_log hpos123 (by exact_mod_cast hle)).trans hb
              have hcomp := triple_comp_eq_one_gen (large0 := large0) (U := U) hD hW0_pos hM0.le hlp12 hlp23 hlp1
                (by dsimp only [M0]; linarith) (by dsimp only [large0]; linarith)
              dsimp only [F_comb]
              rw [show p1 * p3 * p2 = p1 * p2 * p3 by ring, show p2 * p1 * p3 = p1 * p2 * p3 by ring,
                show p2 * p3 * p1 = p1 * p2 * p3 by ring, show p3 * p1 * p2 = p1 * p2 * p3 by ring,
                show p3 * p2 * p1 = p1 * p2 * p3 by ring]
              have hfac :
                  (((1 / 6 : ℝ) * (phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ))) +
                    (1 / 2 : ℝ) * (phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)))) * ChenMidRange.profile x b (p1 * p2 * p3) +
                   ((1 / 6 : ℝ) * (phi (Real.log (p1 : ℝ)) * phi (Real.log (p3 : ℝ)) * phi (Real.log (p2 : ℝ))) +
                    (1 / 2 : ℝ) * (phi (Real.log (p1 : ℝ)) * phi (Real.log (p3 : ℝ)) * psi (Real.log (p2 : ℝ)))) * ChenMidRange.profile x b (p1 * p2 * p3) +
                   ((1 / 6 : ℝ) * (phi (Real.log (p2 : ℝ)) * phi (Real.log (p1 : ℝ)) * phi (Real.log (p3 : ℝ))) +
                    (1 / 2 : ℝ) * (phi (Real.log (p2 : ℝ)) * phi (Real.log (p1 : ℝ)) * psi (Real.log (p3 : ℝ)))) * ChenMidRange.profile x b (p1 * p2 * p3) +
                   ((1 / 6 : ℝ) * (phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * phi (Real.log (p1 : ℝ))) +
                    (1 / 2 : ℝ) * (phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * psi (Real.log (p1 : ℝ)))) * ChenMidRange.profile x b (p1 * p2 * p3) +
                   ((1 / 6 : ℝ) * (phi (Real.log (p3 : ℝ)) * phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ))) +
                    (1 / 2 : ℝ) * (phi (Real.log (p3 : ℝ)) * phi (Real.log (p1 : ℝ)) * psi (Real.log (p2 : ℝ)))) * ChenMidRange.profile x b (p1 * p2 * p3) +
                   ((1 / 6 : ℝ) * (phi (Real.log (p3 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p1 : ℝ))) +
                    (1 / 2 : ℝ) * (phi (Real.log (p3 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p1 : ℝ)))) * ChenMidRange.profile x b (p1 * p2 * p3)) =
                  (((1 / 6 : ℝ) * (phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ))) +
                    (1 / 2 : ℝ) * (phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)))) +
                   ((1 / 6 : ℝ) * (phi (Real.log (p1 : ℝ)) * phi (Real.log (p3 : ℝ)) * phi (Real.log (p2 : ℝ))) +
                    (1 / 2 : ℝ) * (phi (Real.log (p1 : ℝ)) * phi (Real.log (p3 : ℝ)) * psi (Real.log (p2 : ℝ)))) +
                   ((1 / 6 : ℝ) * (phi (Real.log (p2 : ℝ)) * phi (Real.log (p1 : ℝ)) * phi (Real.log (p3 : ℝ))) +
                    (1 / 2 : ℝ) * (phi (Real.log (p2 : ℝ)) * phi (Real.log (p1 : ℝ)) * psi (Real.log (p3 : ℝ)))) +
                   ((1 / 6 : ℝ) * (phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * phi (Real.log (p1 : ℝ))) +
                    (1 / 2 : ℝ) * (phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * psi (Real.log (p1 : ℝ)))) +
                   ((1 / 6 : ℝ) * (phi (Real.log (p3 : ℝ)) * phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ))) +
                    (1 / 2 : ℝ) * (phi (Real.log (p3 : ℝ)) * phi (Real.log (p1 : ℝ)) * psi (Real.log (p2 : ℝ)))) +
                   ((1 / 6 : ℝ) * (phi (Real.log (p3 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p1 : ℝ))) +
                    (1 / 2 : ℝ) * (phi (Real.log (p3 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p1 : ℝ))))) *
                    ChenMidRange.profile x b (p1 * p2 * p3) := by ring
              rw [hfac, hcomp, one_mul]
            · rw [ite_eq_right (fun h => hle h.2.2)]
              dsimp only [F_comb]
              rw [show p1 * p3 * p2 = p1 * p2 * p3 by ring, show p2 * p1 * p3 = p1 * p2 * p3 by ring,
                show p2 * p3 * p1 = p1 * p2 * p3 by ring, show p3 * p1 * p2 = p1 * p2 * p3 by ring,
                show p3 * p2 * p1 = p1 * p2 * p3 by ring, profile_zero_of_gt (not_le.mp hle)]
              norm_num
          · rw [ite_eq_right h123, ite_eq_right (fun h => h123 ⟨h.1, h.2.1⟩)]
      refine (Finset.sum_le_sum fun p1 hp1 => Finset.sum_le_sum fun p2 hp2 => Finset.sum_le_sum fun p3 hp3 => hord_le p1 hp1 p2 hp2 p3 hp3).trans ?_
      have hsub1 : P_hi.filter (fun p => p ≤ x) ⊆ (Finset.Ioc y x).filter Nat.Prime := fun p hp => by
        have hm := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hm.1).2, hm.2⟩, hpr_eff p (Finset.mem_filter.mp hm.1).1⟩
      have hkill1 : (∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ∑ p3 ∈ P_hi,
            if p1 < p2 ∧ p2 < p3 ∧ p1 * p2 * p3 ≤ x then ChenMidRange.profile x b (p1 * p2 * p3) else 0) =
          ∑ p1 ∈ P_hi.filter (fun p => p ≤ x), ∑ p2 ∈ P_hi, ∑ p3 ∈ P_hi,
            if p1 < p2 ∧ p2 < p3 ∧ p1 * p2 * p3 ≤ x then ChenMidRange.profile x b (p1 * p2 * p3) else 0 := by
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        split_ifs with hle
        · rfl
        · refine Finset.sum_eq_zero fun p2 hp2 => Finset.sum_eq_zero fun p3 hp3 => ?_
          rw [ite_eq_right]; rintro ⟨_, _, hprod⟩
          have h1 : p1 ≤ p1 * p2 := Nat.le_mul_of_pos_right p1 (hpr_eff p2 (Finset.mem_filter.mp hp2).1).pos
          have h2 : p1 * p2 ≤ p1 * p2 * p3 := Nat.le_mul_of_pos_right (p1 * p2) (hpr_eff p3 (Finset.mem_filter.mp hp3).1).pos
          omega
      rw [hkill1]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun p1 hp1 _ =>
        Finset.sum_nonneg fun p2 hp2 => Finset.sum_nonneg fun p3 hp3 => by
          split_ifs
          · exact ChenMidRange.SwitchedRows.profile_nonneg hx
              (Nat.mul_pos (Nat.mul_pos (Finset.mem_filter.mp hp1).2.pos (hpr_eff p2 (Finset.mem_filter.mp hp2).1).pos)
                (hpr_eff p3 (Finset.mem_filter.mp hp3).1).pos) hb
          · exact le_rfl).trans ?_
      refine Finset.sum_le_sum fun p1 hp1 => ?_
      have hpr1 := (Finset.mem_filter.mp hp1).2
      have hkill2 : (∑ p2 ∈ P_hi, ∑ p3 ∈ P_hi,
            if p1 < p2 ∧ p2 < p3 ∧ p1 * p2 * p3 ≤ x then ChenMidRange.profile x b (p1 * p2 * p3) else 0) =
          ∑ p2 ∈ P_hi.filter (fun p2 => p1 < p2 ∧ p2 ≤ x), ∑ p3 ∈ P_hi,
            if p1 < p2 ∧ p2 < p3 ∧ p1 * p2 * p3 ≤ x then ChenMidRange.profile x b (p1 * p2 * p3) else 0 := by
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p2 _ => ?_
        split_ifs with hc
        · rfl
        · refine Finset.sum_eq_zero fun p3 hp3 => ?_
          rw [ite_eq_right]; rintro ⟨h12, _, hprod⟩
          have h1 : p2 ≤ p1 * p2 := Nat.le_mul_of_pos_left p2 hpr1.pos
          have h2 : p1 * p2 ≤ p1 * p2 * p3 := Nat.le_mul_of_pos_right (p1 * p2) (hpr_eff p3 (Finset.mem_filter.mp hp3).1).pos
          exact hc ⟨h12, by omega⟩
      rw [hkill2]
      have hsub2 : P_hi.filter (fun p2 => p1 < p2 ∧ p2 ≤ x) ⊆ (Finset.Ioc p1 x).filter Nat.Prime := fun p2 hp2 => by
        have hm := Finset.mem_filter.mp hp2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hm.2, hpr_eff p2 (Finset.mem_filter.mp hm.1).1⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun p2 hp2 _ =>
        Finset.sum_nonneg fun p3 hp3 => by
          split_ifs
          · exact ChenMidRange.SwitchedRows.profile_nonneg hx
              (Nat.mul_pos (Nat.mul_pos hpr1.pos (Finset.mem_filter.mp hp2).2.pos)
                (hpr_eff p3 (Finset.mem_filter.mp hp3).1).pos) hb
          · exact le_rfl).trans ?_
      refine Finset.sum_le_sum fun p2 hp2 => ?_
      have hpr2 := (Finset.mem_filter.mp hp2).2
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p3 hp3 _ =>
        ChenMidRange.SwitchedRows.profile_nonneg hx
          (Nat.mul_pos (Nat.mul_pos hpr1.pos hpr2.pos) (Finset.mem_filter.mp hp3).2.pos) hb
      intro p3 hp3
      have hm := Finset.mem_filter.mp hp3
      have hpr3 := hpr_eff p3 (Finset.mem_filter.mp hm.1).1
      have hdiv : p3 ≤ x / (p1 * p2) :=
        (Nat.le_div_iff_mul_le (Nat.mul_pos hpr1.pos hpr2.pos)).mpr (by linarith [hm.2.2.2])
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm.2.2.1, hdiv⟩, hpr3⟩
    ·
      have hdiag_pt : ∀ p1 ∈ P_hi, ∀ p2 ∈ P_hi, ∀ p3 ∈ P_hi,
          (if ¬ (p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3) then F_comb p1 p2 p3 else 0) ≤
          (2 / 3 : ℝ) * ((if p1 = p2 then ChenMidRange.profile x b (p1 * p2 * p3) else 0) +
                         (if p1 = p3 then ChenMidRange.profile x b (p1 * p2 * p3) else 0) +
                         (if p2 = p3 then ChenMidRange.profile x b (p1 * p2 * p3) else 0)) :=
        fun p1 hp1 p2 hp2 p3 hp3 => by
          have hpn := hprof_nn p1 (Finset.mem_filter.mp hp1).1 p2 (Finset.mem_filter.mp hp2).1 p3 (Finset.mem_filter.mp hp3).1
          have hF_le : F_comb p1 p2 p3 ≤ (2 / 3 : ℝ) * ChenMidRange.profile x b (p1 * p2 * p3) := by
            dsimp only [F_comb]
            have h12 : phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) ≤ 1 :=
              (mul_le_mul (hphi_le1 _) (hphi_le1 _) (hphi_nn _) (by norm_num)).trans_eq (one_mul 1)
            have hc1 : phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) ≤ 1 :=
              (mul_le_mul h12 (hphi_le1 _) (hphi_nn _) (by norm_num)).trans_eq (one_mul 1)
            have hc2 : phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) ≤ 1 :=
              (mul_le_mul h12 (hpsi_le1 _) (hpsi_nn _) (by norm_num)).trans_eq (one_mul 1)
            exact mul_le_mul_of_nonneg_right (by linarith) hpn
          by_cases hnot : ¬ (p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3)
          · rw [ite_eq_left hnot]
            by_cases h12 : p1 = p2
            · rw [ite_eq_left h12]; split_ifs <;> linarith
            · rw [ite_eq_right h12]
              by_cases h13 : p1 = p3
              · rw [ite_eq_left h13]; split_ifs <;> linarith
              · rw [ite_eq_right h13]
                have h23 : p2 = p3 := by by_contra hne; exact hnot ⟨h12, h13, hne⟩
                rw [ite_eq_left h23]; linarith
          · rw [ite_eq_right hnot]; split_ifs <;> linarith
      refine (Finset.sum_le_sum fun p1 hp1 => Finset.sum_le_sum fun p2 hp2 => Finset.sum_le_sum fun p3 hp3 =>
        hdiag_pt p1 hp1 p2 hp2 p3 hp3).trans ?_
      have hsingle : (∑ r ∈ P_hi, ∑ s ∈ P_hi, ChenMidRange.profile x b (r * r * s)) ≤
          ∑ r ∈ (Finset.Ioc y x).filter Nat.Prime,
            ∑ s ∈ (Finset.Icc 2 (x / r ^ 2)).filter Nat.Prime, ChenMidRange.profile x b (r * r * s) := by
        have hkill : (∑ r ∈ P_hi, ∑ s ∈ P_hi, ChenMidRange.profile x b (r * r * s)) =
            ∑ r ∈ P_hi.filter (fun r => r ≤ x), ∑ s ∈ P_hi.filter (fun s => r * r * s ≤ x),
              ChenMidRange.profile x b (r * r * s) := by
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hpr_r := hpr_eff r (Finset.mem_filter.mp hr).1
          split_ifs with hle
          · conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun s _ => ?_
            split_ifs with hs
            · rfl
            · exact profile_zero_of_gt (not_le.mp hs)
          · refine Finset.sum_eq_zero fun s hs => ?_
            have hpr_s := hpr_eff s (Finset.mem_filter.mp hs).1
            have h1 : r ≤ r * r := Nat.le_mul_of_pos_right r hpr_r.pos
            have h2 : r * r ≤ r * r * s := Nat.le_mul_of_pos_right (r * r) hpr_s.pos
            exact profile_zero_of_gt (by omega)
        rw [hkill]
        have hsub_r : P_hi.filter (fun r => r ≤ x) ⊆ (Finset.Ioc y x).filter Nat.Prime := fun r hr => by
          have hm := Finset.mem_filter.mp hr
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hm.1).2, hm.2⟩, hpr_eff r (Finset.mem_filter.mp hm.1).1⟩
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun r hr _ =>
          Finset.sum_nonneg fun s hs => ChenMidRange.SwitchedRows.profile_nonneg hx
            (Nat.mul_pos (Nat.mul_pos (Finset.mem_filter.mp hr).2.pos (Finset.mem_filter.mp hr).2.pos)
              (hpr_eff s (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).pos) hb).trans ?_
        refine Finset.sum_le_sum fun r hr => ?_
        have hpr_r := (Finset.mem_filter.mp hr).2
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s hs _ =>
          ChenMidRange.SwitchedRows.profile_nonneg hx
            (Nat.mul_pos (Nat.mul_pos hpr_r.pos hpr_r.pos) (Finset.mem_filter.mp hs).2.pos) hb
        intro s hs
        have hm := Finset.mem_filter.mp hs
        have hpr_s := hpr_eff s (Finset.mem_filter.mp hm.1).1
        have hdiv : s ≤ x / r ^ 2 :=
          (Nat.le_div_iff_mul_le (pow_pos hpr_r.pos 2)).mpr (by rw [sq]; linarith [hm.2])
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr_s.two_le, hdiv⟩, hpr_s⟩
      have hE1 : (∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ∑ p3 ∈ P_hi, if p1 = p2 then ChenMidRange.profile x b (p1 * p2 * p3) else 0) =
          ∑ r ∈ P_hi, ∑ s ∈ P_hi, ChenMidRange.profile x b (r * r * s) :=
        Finset.sum_congr rfl fun r hr => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [Finset.sum_ite_eq, hr, ↓reduceIte]
      have hE2 : (∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ∑ p3 ∈ P_hi, if p1 = p3 then ChenMidRange.profile x b (p1 * p2 * p3) else 0) =
          ∑ r ∈ P_hi, ∑ s ∈ P_hi, ChenMidRange.profile x b (r * r * s) :=
        Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s _ => by
          simp only [Finset.sum_ite_eq, hr, ↓reduceIte]; rw [show r * s * r = r * r * s by ring]
      have hE3 : (∑ p1 ∈ P_hi, ∑ p2 ∈ P_hi, ∑ p3 ∈ P_hi, if p2 = p3 then ChenMidRange.profile x b (p1 * p2 * p3) else 0) =
          ∑ r ∈ P_hi, ∑ s ∈ P_hi, ChenMidRange.profile x b (r * r * s) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s _ => by
          simp only [Finset.sum_ite_eq, hr, ↓reduceIte]; rw [show s * r * r = r * r * s by ring]
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [hE1, hE2, hE3]
      linarith
  linarith
end SwitchedPrincipalAssemblyProto
namespace SwitchedHead19TableProto
open Real Finset
open ChenSections.UpperSupportProof ChenSections.UpperMassProof ChenSections.UpperMass
open ChenMidRange ChenMidRange.OrdinaryRows
open scoped BigOperators Classical
def smallPs19 : List ℕ := [19, 17, 13, 11, 7, 5, 3]
def M19 : ℕ := 4849845
def maskProd19 (m : ℕ) : ℕ :=
  (List.range 7).foldl (fun acc i => if m.testBit i then acc * smallPrimeAt i else acc) 1
noncomputable def wSmall0 (r2 : ℕ) : ℝ :=
  (r2.totient : ℝ) * ChenSections.SharedWindows.density r2
noncomputable def wSmall1 (r2 : ℕ) : ℝ :=
  (r2.totient : ℝ) * Real.sqrt (ChenSections.SharedWindows.density r2 * ChenSections.SharedWindows.correction r2)
private theorem wSmall0_mul_prime {r p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hcop : r.Coprime p) (hr : r ≠ 0) :
    wSmall0 (r * p) = wSmall0 r * ((p - 2 : ℕ) : ℝ) := by
  unfold wSmall0 ChenSections.SharedWindows.density
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.primeFactors_mul hr hp.ne_zero,
    Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop), hp.primeFactors, Finset.prod_singleton,
    Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_one, Nat.cast_ofNat]
  have hne : (p : ℝ) - 1 ≠ 0 := ne_of_gt (by
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith)
  field_simp [hne]
private theorem wSmall1_mul_prime {r p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hr_odd : Odd r) (hcop : r.Coprime p) (hr : r ≠ 0) :
    wSmall1 (r * p) = wSmall1 r * Real.sqrt (((p : ℝ) - 2) * (2 - 3 / (p : ℝ))) := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hdens_r : 0 ≤ ChenSections.SharedWindows.density r := by
    unfold ChenSections.SharedWindows.density
    refine Finset.prod_nonneg fun q hq => ?_
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    have hq_odd := hr_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
    have hq3 : (3 : ℝ) ≤ q := by obtain ⟨k, hk⟩ := hq_odd; have := hq_pr.two_le; exact_mod_cast (by omega : 3 ≤ q)
    exact div_nonneg (by linarith) (by linarith)
  have hcorr_r : 0 ≤ ChenSections.SharedWindows.correction r := by
    unfold ChenSections.SharedWindows.correction
    refine div_nonneg (Finset.prod_nonneg fun q hq => ?_) (Nat.cast_nonneg _)
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    have hq_odd := hr_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
    have hq3 : (3 : ℝ) ≤ q := by obtain ⟨k, hk⟩ := hq_odd; have := hq_pr.two_le; exact_mod_cast (by omega : 3 ≤ q)
    have : 3 / (q : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hq3
    linarith
  have hdens_p : ChenSections.SharedWindows.density p = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
    unfold ChenSections.SharedWindows.density; rw [hp.primeFactors, Finset.prod_singleton]
  have hcorr_p : ChenSections.SharedWindows.correction p = (2 - 3 / (p : ℝ)) / ((p : ℝ) - 1) := by
    unfold ChenSections.SharedWindows.correction
    rw [hp.primeFactors, Finset.prod_singleton, Nat.totient_prime hp, Nat.cast_sub (by omega), Nat.cast_one]
  have hdens_mul : ChenSections.SharedWindows.density (r * p) =
      ChenSections.SharedWindows.density r * ChenSections.SharedWindows.density p := by
    unfold ChenSections.SharedWindows.density
    rw [Nat.primeFactors_mul hr hp.ne_zero, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]
  have hcorr_mul : ChenSections.SharedWindows.correction (r * p) =
      ChenSections.SharedWindows.correction r * ChenSections.SharedWindows.correction p := by
    unfold ChenSections.SharedWindows.correction
    rw [Nat.primeFactors_mul hr hp.ne_zero, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop),
      Nat.totient_mul hcop, Nat.cast_mul, mul_div_mul_comm]
  unfold wSmall1
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one,
    hdens_mul, hcorr_mul,
    show ChenSections.SharedWindows.density r * ChenSections.SharedWindows.density p *
        (ChenSections.SharedWindows.correction r * ChenSections.SharedWindows.correction p) =
      (ChenSections.SharedWindows.density r * ChenSections.SharedWindows.correction r) *
      (ChenSections.SharedWindows.density p * ChenSections.SharedWindows.correction p) by ring,
    Real.sqrt_mul (mul_nonneg hdens_r hcorr_r), hdens_p, hcorr_p]
  have hsq_p : ((p : ℝ) - 1) * Real.sqrt (((p : ℝ) - 2) / ((p : ℝ) - 1) * ((2 - 3 / (p : ℝ)) / ((p : ℝ) - 1))) =
      Real.sqrt (((p : ℝ) - 2) * (2 - 3 / (p : ℝ))) := by
    have hrew : ((p : ℝ) - 2) / ((p : ℝ) - 1) * ((2 - 3 / (p : ℝ)) / ((p : ℝ) - 1)) =
        (((p : ℝ) - 2) * (2 - 3 / (p : ℝ))) / ((p : ℝ) - 1) ^ 2 := by
      rw [div_mul_div_comm, sq]
    rw [hrew, Real.sqrt_div (mul_nonneg (by linarith) (by have : 3 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hpR; linarith)),
      Real.sqrt_sq hp1_pos.le]
    field_simp [hp1_pos.ne']
  calc (r.totient : ℝ) * ((p : ℝ) - 1) *
        (Real.sqrt (ChenSections.SharedWindows.density r * ChenSections.SharedWindows.correction r) *
         Real.sqrt (((p : ℝ) - 2) / ((p : ℝ) - 1) * ((2 - 3 / (p : ℝ)) / ((p : ℝ) - 1))))
      = (r.totient : ℝ) * Real.sqrt (ChenSections.SharedWindows.density r * ChenSections.SharedWindows.correction r) *
        (((p : ℝ) - 1) * Real.sqrt (((p : ℝ) - 2) / ((p : ℝ) - 1) * ((2 - 3 / (p : ℝ)) / ((p : ℝ) - 1)))) := by ring
    _ = _ := by rw [hsq_p]
private theorem w1PrimeNum_sound : ∀ i < 7,
    Real.sqrt (((smallPrimeAt i : ℝ) - 2) * (2 - 3 / (smallPrimeAt i : ℝ))) ≤ (w1PrimeNum i : ℝ) / 10000 := by
  intro i hi
  interval_cases i <;>
  · dsimp only [smallPrimeAt, w1PrimeNum]
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
theorem maskW_sound (m : ℕ) :
    wSmall0 (maskProd19 m) = (maskW0Nat m : ℝ) ∧
    wSmall1 (maskProd19 m) ≤ (maskW1Num m : ℝ) / 10000 := by
  let stepP : ℕ → ℕ → ℕ := fun acc i => if m.testBit i then acc * smallPrimeAt i else acc
  let step0 : ℕ → ℕ → ℕ := fun acc i => if m.testBit i then acc * (smallPrimeAt i - 2) else acc
  let step1 : ℕ → ℕ → ℕ := fun acc i => if m.testBit i then (acc * w1PrimeNum i + 9999) / 10000 else acc
  have hinv : ∀ k ≤ 7,
      let P := (List.range k).foldl stepP 1
      let W0 := (List.range k).foldl step0 1
      let W1 := (List.range k).foldl step1 10000
      Odd P ∧ 0 < P ∧ (∀ j, k ≤ j → j < 7 → P.Coprime (smallPrimeAt j)) ∧
      wSmall0 P = (W0 : ℝ) ∧ wSmall1 P ≤ (W1 : ℝ) / 10000 := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨odd_one, Nat.one_pos, fun j _ _ => Nat.coprime_one_left _, ?_, ?_⟩
      · simp [wSmall0, ChenSections.SharedWindows.density]
      · simp [wSmall1, ChenSections.SharedWindows.density, ChenSections.SharedWindows.correction]
    | succ k ih =>
      obtain ⟨hodd, hpos, hcop, hw0, hw1⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [stepP, step0, step1]
      set P := (List.range k).foldl stepP 1
      set W0 := (List.range k).foldl step0 1
      set W1 := (List.range k).foldl step1 10000
      have hk7 : k < 7 := by omega
      have hp_arith : (smallPrimeAt k).Prime ∧ 3 ≤ smallPrimeAt k ∧ Odd (smallPrimeAt k) := by
        interval_cases k <;> decide
      have hcop_k : P.Coprime (smallPrimeAt k) := hcop k le_rfl hk7
      have hcop_gt : ∀ j, k + 1 ≤ j → j < 7 → (smallPrimeAt k).Coprime (smallPrimeAt j) := fun j hj1 hj7 => by
        interval_cases k <;> interval_cases j <;> first | omega | decide
      by_cases hb : m.testBit k = true
      · simp only [hb, ↓reduceIte]
        refine ⟨hodd.mul hp_arith.2.2, Nat.mul_pos hpos hp_arith.1.pos,
          fun j hj1 hj7 => (hcop j (by omega) hj7).mul_left (hcop_gt j hj1 hj7), ?_, ?_⟩
        · rw [wSmall0_mul_prime hp_arith.1 hp_arith.2.1 hcop_k hpos.ne', hw0, Nat.cast_mul]
        · rw [wSmall1_mul_prime hp_arith.1 hp_arith.2.1 hodd hcop_k hpos.ne']
          have h1 := mul_le_mul hw1 (w1PrimeNum_sound k hk7) (Real.sqrt_nonneg _) (by positivity)
          refine h1.trans ?_
          have hceil : ((W1 * w1PrimeNum k : ℕ) : ℝ) / 10000 ≤ (((W1 * w1PrimeNum k + 9999) / 10000 : ℕ) : ℝ) := by
            rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 10000)]
            have hnat : W1 * w1PrimeNum k ≤ ((W1 * w1PrimeNum k + 9999) / 10000) * 10000 := by
              have hdm := Nat.div_add_mod (W1 * w1PrimeNum k + 9999) 10000
              have hlt := Nat.mod_lt (W1 * w1PrimeNum k + 9999) (by decide : 0 < 10000)
              rw [Nat.mul_comm] at hdm; omega
            exact_mod_cast hnat
          have hrew : (W1 : ℝ) / 10000 * ((w1PrimeNum k : ℝ) / 10000) =
              (((W1 * w1PrimeNum k : ℕ) : ℝ) / 10000) / 10000 := by push_cast; ring
          rw [hrew]
          exact div_le_div_of_nonneg_right hceil (by norm_num)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hodd, hpos, fun j hj1 hj7 => hcop j (by omega) hj7, hw0, hw1⟩
  have h7 := hinv 7 le_rfl
  exact ⟨h7.2.2.2.1, h7.2.2.2.2⟩
theorem maskProd19_bijection :
    M19.divisors = (Finset.range 128).image maskProd19 ∧
    Set.InjOn maskProd19 (Finset.range 128 : Set ℕ) := by
  have hinj : Set.InjOn maskProd19 (Finset.range 128 : Set ℕ) := by
    have hdec : (List.range 128).all (fun a => (List.range 128).all (fun b =>
        decide (maskProd19 a = maskProd19 b → a = b))) = true := by decide +kernel
    intro a ha b hb hab
    have h1 := List.all_eq_true.mp hdec a (List.mem_range.mpr (Finset.mem_range.mp ha))
    have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr (Finset.mem_range.mp hb))
    exact (of_decide_eq_true h2) hab
  refine ⟨?_, hinj⟩
  have hsub : (Finset.range 128).image maskProd19 ⊆ M19.divisors := by
    have hdec : (List.range 128).all (fun m => decide (maskProd19 m ∣ M19)) = true := by decide +kernel
    intro r hr
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
    have hdvd := of_decide_eq_true (List.all_eq_true.mp hdec m (List.mem_range.mpr (Finset.mem_range.mp hm)))
    exact Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
  have hcard_img : ((Finset.range 128).image maskProd19).card = 128 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hcard_M19 : M19.divisors.card = 128 := by
    have hM : M19 = 3 * (5 * (7 * (11 * (13 * (17 * 19))))) := by decide
    have hc : ∀ (p n : ℕ), p.Prime → p.Coprime n → (p * n).divisors.card = 2 * n.divisors.card := fun p n hp hcop => by
      rw [hcop.card_divisors_mul, hp.divisors, Finset.card_pair hp.ne_one.symm]
    rw [hM, hc 3 _ (by decide) (by decide), hc 5 _ (by decide) (by decide),
      hc 7 _ (by decide) (by decide), hc 11 _ (by decide) (by decide),
      hc 13 _ (by decide) (by decide), hc 17 _ (by decide) (by decide)]
    have h19 : (19 : ℕ).divisors.card = 2 := by
      rw [(by decide : Nat.Prime 19).divisors, Finset.card_pair (by decide)]
    rw [h19]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
theorem sum_M19_divisors_eq_range128 {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    (∑ r ∈ M19.divisors, f r) = ∑ m ∈ Finset.range 128, f (maskProd19 m) := by
  rw [maskProd19_bijection.1, Finset.sum_image maskProd19_bijection.2]
theorem maskDegSum_eq_degSum (deg : ℕ → ℕ) (m : ℕ) (hm : m < 128) :
    maskDegSum deg m = ∑ p ∈ (maskProd19 m).primeFactors, deg p := by
  have hpf : (maskProd19 m).primeFactors =
      (((List.range 7).filter (fun i => m.testBit i)).map smallPrimeAt).toFinset := by
    have hall : (List.range 128).all (fun k =>
        (List.range 7).all (fun i =>
          (decide (smallPrimeAt i ∣ maskProd19 k) == k.testBit i))) = true := by decide +kernel
    have hk : ∀ i < 7, smallPrimeAt i ∣ maskProd19 m ↔ m.testBit i = true := fun i hi => by
      have h1 := List.all_eq_true.mp hall m (List.mem_range.mpr hm)
      have h2 := beq_iff_eq.mp (List.all_eq_true.mp h1 i (List.mem_range.mpr hi))
      rw [← h2, decide_eq_true_eq]
    have hdivM : maskProd19 m ∣ M19 := by
      have hsub := maskProd19_bijection.1
      have hmem : maskProd19 m ∈ M19.divisors := by
        rw [hsub]; exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩
      exact (Nat.mem_divisors.mp hmem).1
    have hpos : maskProd19 m ≠ 0 := (Nat.pos_of_dvd_of_pos hdivM (by decide)).ne'
    ext p
    simp only [Nat.mem_primeFactors, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hpr, hdvd, _⟩
      have hpM : p ∣ M19 := dvd_trans hdvd hdivM
      have hp_list : p ∈ smallPs19 := by
        have hM : M19 = 19 * (17 * (13 * (11 * (7 * (5 * 3))))) := by decide
        rw [hM] at hpM
        rcases hpr.dvd_mul.mp hpM with h1 | h1
        · have : p = 19 := (Nat.dvd_prime (by decide)).mp h1 |>.resolve_left hpr.ne_one; simp [smallPs19, this]
        · rcases hpr.dvd_mul.mp h1 with h2 | h2
          · have : p = 17 := (Nat.dvd_prime (by decide)).mp h2 |>.resolve_left hpr.ne_one; simp [smallPs19, this]
          · rcases hpr.dvd_mul.mp h2 with h3 | h3
            · have : p = 13 := (Nat.dvd_prime (by decide)).mp h3 |>.resolve_left hpr.ne_one; simp [smallPs19, this]
            · rcases hpr.dvd_mul.mp h3 with h4 | h4
              · have : p = 11 := (Nat.dvd_prime (by decide)).mp h4 |>.resolve_left hpr.ne_one; simp [smallPs19, this]
              · rcases hpr.dvd_mul.mp h4 with h5 | h5
                · have : p = 7 := (Nat.dvd_prime (by decide)).mp h5 |>.resolve_left hpr.ne_one; simp [smallPs19, this]
                · rcases hpr.dvd_mul.mp h5 with h6 | h6
                  · have : p = 5 := (Nat.dvd_prime (by decide)).mp h6 |>.resolve_left hpr.ne_one; simp [smallPs19, this]
                  · have : p = 3 := (Nat.dvd_prime (by decide)).mp h6 |>.resolve_left hpr.ne_one; simp [smallPs19, this]
      have hex : ∃ i < 7, smallPrimeAt i = p := by
        have hmem : p = 19 ∨ p = 17 ∨ p = 13 ∨ p = 11 ∨ p = 7 ∨ p = 5 ∨ p = 3 := by simpa [smallPs19] using hp_list
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨6, by decide, rfl⟩
        · exact ⟨5, by decide, rfl⟩
        · exact ⟨4, by decide, rfl⟩
        · exact ⟨3, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨0, by decide, rfl⟩
      obtain ⟨i, hi, rfl⟩ := hex
      exact ⟨i, ⟨hi, (hk i hi).mp hdvd⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hbit⟩, rfl⟩
      have hpr : (smallPrimeAt i).Prime := by interval_cases i <;> decide
      exact ⟨hpr, (hk i hi).mpr hbit, hpos⟩
  rw [hpf]
  have hnd : (((List.range 7).filter (fun i => m.testBit i)).map smallPrimeAt).Nodup := by
    refine List.Nodup.map_on ?_ ((List.nodup_range).filter _)
    intro a ha b hb hab
    have ha7 : a < 7 := List.mem_range.mp (List.mem_filter.mp ha).1
    have hb7 : b < 7 := List.mem_range.mp (List.mem_filter.mp hb).1
    interval_cases a <;> interval_cases b <;> first | rfl | exact absurd hab (by decide)
  rw [List.sum_toFinset deg hnd, List.map_map]
  unfold maskDegSum
  have hfold : ∀ L : List ℕ,
      L.foldl (fun acc i => if m.testBit i then acc + deg (smallPrimeAt i) else acc) 0 =
      ((L.filter (fun i => m.testBit i)).map (deg ∘ smallPrimeAt)).sum := by
    intro L
    have hgen : ∀ (init : ℕ),
        L.foldl (fun acc i => if m.testBit i then acc + deg (smallPrimeAt i) else acc) init =
        init + ((L.filter (fun i => m.testBit i)).map (deg ∘ smallPrimeAt)).sum := by
      induction L with
      | nil => intro init; simp
      | cons a t ih =>
        intro init
        simp only [List.foldl_cons, List.filter_cons]
        by_cases hb : m.testBit a = true
        · simp only [hb, ↓reduceIte, List.map_cons, List.sum_cons, Function.comp_def, ih]; omega
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, ih]
    simpa using hgen 0
  exact hfold (List.range 7)
def binGateRem (deg : ℕ → ℕ) (rem : ℕ) (sel : List ℕ) (p : ℕ) : Bool :=
  decide ((sel.map deg).sum + 3 * deg p < rem)
def smallWords19 (deg : ℕ → ℕ) (u : Bool) (rem : ℕ) : List (List ℕ) :=
  retainedWords (binGateRem deg rem) u smallPs19 []
def foldedInt19 (deg : ℕ → ℕ) (u : Bool) (rem r2 : ℕ) : ℤ :=
  ((smallWords19 deg u rem).map fun w2 =>
    if r2 ∣ w2.prod then (-1 : ℤ) ^ w2.length * ((1658880 / w2.prod.totient : ℕ) : ℤ) else 0).sum
private def psFrom19 : ℕ → List ℕ
  | 0 => []
  | j + 1 => smallPrimeAt j :: psFrom19 j
private def subMaskWord19 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | j + 1, c => if c.testBit j then smallPrimeAt j :: subMaskWord19 j c else subMaskWord19 j c
private def subMaskThr19 (deg : ℕ → ℕ) : ℕ → Bool → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, need, _ => need
  | j + 1, curU, used, need, c =>
    if c.testBit j then
      let dj := deg (smallPrimeAt j)
      let need' := if curU then max need (used + 3 * dj + 1) else need
      subMaskThr19 deg j (!curU) (used + dj) need' c
    else subMaskThr19 deg j curU used need c
theorem foldedInt19_eq_mask_sum (deg : ℕ → ℕ) (u : Bool) (rem r : ℕ) (hr : r < 128) :
    foldedInt19 deg u rem (maskProd19 r) =
      ∑ c ∈ (Finset.range 128).filter (fun c => (c &&& r) = r ∧ maskThr19 deg u c ≤ rem),
        maskCoeffInt c := by
  have hps7 : psFrom19 7 = smallPs19 := rfl
  have hgen : ∀ (i : ℕ) (hi : i ≤ 7) (curU : Bool) (sel : List ℕ) (f : List ℕ → ℤ),
      ((retainedWords (binGateRem deg rem) curU (psFrom19 i) sel).map f).sum =
      ∑ c ∈ (Finset.range (2 ^ i)).filter (fun c => subMaskThr19 deg i curU (sel.map deg).sum 0 c ≤ rem),
        f (subMaskWord19 i c) := by
    intro i hi
    induction i with
    | zero =>
      intro curU sel f
      simp [psFrom19, retainedWords, subMaskThr19, subMaskWord19]
    | succ j ih =>
      intro curU sel f
      simp only [psFrom19, retainedWords, List.map_append, List.sum_append]
      have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
      rw [hpow, Finset.range_add, Finset.filter_union, Finset.sum_union]
      · congr 1
        ·
          rw [ih (by omega) curU sel f]
          refine Finset.sum_congr ?_ fun c hc => ?_
          · ext c; simp only [Finset.mem_filter, Finset.mem_range]
            refine and_congr_right fun hlt => ?_
            have hbit : c.testBit j = false := Nat.testBit_eq_false_of_lt hlt
            simp [subMaskThr19, hbit]
          · have hlt := (Finset.mem_filter.mp hc).1 |> Finset.mem_range.mp
            have hbit : c.testBit j = false := Nat.testBit_eq_false_of_lt hlt
            simp [subMaskWord19, hbit]
        ·
          have hmap_img : ((Finset.range (2 ^ j)).map (addLeftEmbedding (2 ^ j))).filter
                (fun c => subMaskThr19 deg (j + 1) curU (sel.map deg).sum 0 c ≤ rem) =
              ((Finset.range (2 ^ j)).filter (fun c =>
                subMaskThr19 deg (j + 1) curU (sel.map deg).sum 0 (2 ^ j + c) ≤ rem)).map
                (addLeftEmbedding (2 ^ j)) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_map, addLeftEmbedding_apply]
            constructor
            · rintro ⟨⟨c, hc, rfl⟩, hP⟩; exact ⟨c, ⟨hc, hP⟩, rfl⟩
            · rintro ⟨c, ⟨hc, hP⟩, rfl⟩; exact ⟨⟨c, hc, rfl⟩, hP⟩
          rw [hmap_img, Finset.sum_map]
          simp only [addLeftEmbedding_apply]
          have hbit_hi : ∀ c < 2 ^ j, (2 ^ j + c).testBit j = true ∧
              ∀ t < j, (2 ^ j + c).testBit t = c.testBit t := fun c hc => by
            constructor
            · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_left c (by positivity : 0 < 2 ^ j),
                Nat.div_eq_of_lt hc]
              decide
            · intro t ht
              have hpow_split : 2 ^ j = 2 ^ t * 2 ^ (j - t) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
              have heven : 2 ∣ 2 ^ (j - t) := dvd_pow_self 2 (by omega)
              obtain ⟨m, hm⟩ := heven
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
                hpow_split, Nat.mul_add_div (by positivity : 0 < 2 ^ t), hm, Nat.mul_add_mod]
          have hword_hi : ∀ c < 2 ^ j, subMaskWord19 (j + 1) (2 ^ j + c) = smallPrimeAt j :: subMaskWord19 j c := by
            intro c hc
            simp only [subMaskWord19, (hbit_hi c hc).1, ↓reduceIte]
            congr 1
            have hcon : ∀ k ≤ j, subMaskWord19 k (2 ^ j + c) = subMaskWord19 k c := by
              intro k hk
              induction k with
              | zero => rfl
              | succ t iht =>
                simp only [subMaskWord19, (hbit_hi c hc).2 t (by omega), iht (by omega)]
            exact hcon j le_rfl
          have hthr_hi : ∀ c < 2 ^ j, ∀ (u' : Bool) (us nd : ℕ),
              subMaskThr19 deg j u' us nd (2 ^ j + c) = subMaskThr19 deg j u' us nd c := by
            intro c hc
            have hcon : ∀ k ≤ j, ∀ (u' : Bool) (us nd : ℕ),
                subMaskThr19 deg k u' us nd (2 ^ j + c) = subMaskThr19 deg k u' us nd c := by
              intro k hk
              induction k with
              | zero => intro _ _ _; rfl
              | succ t iht =>
                intro u' us nd
                simp only [subMaskThr19, (hbit_hi c hc).2 t (by omega)]
                split_ifs <;> exact iht (by omega) _ _ _
            exact hcon j le_rfl
          have hthr_mono : ∀ (k : ℕ) (u' : Bool) (us nd c : ℕ),
              subMaskThr19 deg k u' us nd c = max nd (subMaskThr19 deg k u' us 0 c) := by
            intro k
            induction k with
            | zero => intro _ _ nd _; simp [subMaskThr19]
            | succ t iht =>
              intro u' us nd c
              simp only [subMaskThr19]
              split_ifs with hb hu
              · rw [iht, iht (!u') (us + deg (smallPrimeAt t)) (max 0 _)]
                simp only [Nat.zero_max, max_assoc]
              · exact iht _ _ _ _
              · exact iht _ _ _ _
          by_cases htake : (!curU || binGateRem deg rem sel (smallPrimeAt j)) = true
          · rw [ite_eq_left htake, List.map_map, ih (by omega) (!curU) (smallPrimeAt j :: sel) (f ∘ List.cons (smallPrimeAt j))]
            have hneed_ok : (if curU then max 0 ((sel.map deg).sum + 3 * deg (smallPrimeAt j) + 1) else 0) ≤ rem := by
              cases curU
              · simp
              · simp only [Bool.not_true, Bool.false_or, binGateRem, decide_eq_true_eq] at htake
                simp only [↓reduceIte, Nat.zero_max]; omega
            refine Finset.sum_congr ?_ fun c hc => ?_
            · ext c; simp only [Finset.mem_filter, Finset.mem_range]
              refine and_congr_right fun hlt => ?_
              simp only [subMaskThr19, (hbit_hi c hlt).1, ↓reduceIte, hthr_hi c hlt,
                List.map_cons, List.sum_cons, Nat.add_comm (deg (smallPrimeAt j))]
              conv_rhs => rw [hthr_mono]
              exact ⟨fun h => max_le hneed_ok h, fun h => (Nat.le_max_right _ _).trans h⟩
            · simp only [Function.comp_def, hword_hi c (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)]
          · rw [ite_eq_right htake, List.map_nil, List.sum_nil]
            have hcurT : curU = true := by
              cases curU
              · simp at htake
              · rfl
            subst hcurT
            simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true, binGateRem, decide_eq_false_iff_not] at htake
            symm
            refine Finset.sum_eq_zero fun c hc => ?_
            exfalso
            obtain ⟨hlt, hle⟩ := Finset.mem_filter.mp hc
            have hlt' := Finset.mem_range.mp hlt
            simp only [subMaskThr19, (hbit_hi c hlt').1, ↓reduceIte, hthr_hi c hlt'] at hle
            rw [hthr_mono] at hle
            have h1 := (Nat.le_max_left _ _).trans hle
            simp only [Nat.zero_max] at h1
            omega
      · refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply] at hx1 hx2
        obtain ⟨⟨c, _, rfl⟩, _⟩ := hx2; omega
  unfold foldedInt19 smallWords19
  rw [← hps7, hgen 7 le_rfl u [] _]
  simp only [List.map_nil, List.sum_nil]
  have hthr7 : ∀ c, subMaskThr19 deg 7 u 0 0 c = maskThr19 deg u c := fun c => by
    unfold maskThr19
    have hgo : ∀ k u' us nd, subMaskThr19 deg k u' us nd c = maskThr19.go deg c k u' us nd := by
      intro k
      induction k with
      | zero => intro _ _ _; rfl
      | succ j ihj =>
        intro u' us nd
        simp only [subMaskThr19, maskThr19.go]
        split_ifs <;> exact ihj _ _ _
    exact hgo 7 u 0 0
  have hphi_sub : ∀ c : ℕ, (subMaskWord19 7 c).prod.totient =
      (List.range 7).foldl (fun acc i => if c.testBit i then acc * (smallPrimeAt i - 1) else acc) 1 := by
    intro c
    have hinv : ∀ k ≤ 7,
        (subMaskWord19 k c).prod.totient =
          (List.range k).foldl (fun acc i => if c.testBit i then acc * (smallPrimeAt i - 1) else acc) 1 ∧
        ∀ j, k ≤ j → j < 7 → (smallPrimeAt j).Coprime (subMaskWord19 k c).prod := by
      intro k hk
      induction k with
      | zero =>
        exact ⟨by simp [subMaskWord19], fun _ _ _ => Nat.coprime_one_right _⟩
      | succ j ih =>
        obtain ⟨hphi, hcop⟩ := ih (by omega)
        have hj7 : j < 7 := by omega
        have hpr_j : (smallPrimeAt j).Prime := by interval_cases j <;> decide
        have hcop_gt : ∀ t, j + 1 ≤ t → t < 7 → (smallPrimeAt t).Coprime (smallPrimeAt j) := fun t ht1 ht7 => by
          interval_cases j <;> interval_cases t <;> first | omega | decide
        simp only [subMaskWord19, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases hb : c.testBit j = true
        · simp only [hb, ↓reduceIte, List.prod_cons]
          have hcop_j : (smallPrimeAt j).Coprime (subMaskWord19 j c).prod := hcop j le_rfl hj7
          refine ⟨?_, fun t ht1 ht7 => (hcop_gt t ht1 ht7).mul_right (hcop t (by omega) ht7)⟩
          rw [Nat.totient_mul hcop_j, Nat.totient_prime hpr_j, hphi, Nat.mul_comm]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hphi, fun t ht1 ht7 => hcop t (by omega) ht7⟩
    exact (hinv 7 le_rfl).1
  have hsub_prod_eq : ∀ c < 128, (subMaskWord19 7 c).prod = maskProd19 c := by
    have hall : (List.range 128).all (fun c' => decide ((subMaskWord19 7 c').prod = maskProd19 c')) = true := by
      decide +kernel
    intro c hc
    exact of_decide_eq_true (List.all_eq_true.mp hall c (List.mem_range.mpr hc))
  have hsub_coeff_eq : ∀ c < 128,
      (-1 : ℤ) ^ (subMaskWord19 7 c).length *
        ((1658880 / ((List.range 7).foldl (fun acc i => if c.testBit i then acc * (smallPrimeAt i - 1) else acc) 1) : ℕ) : ℤ) =
      maskCoeffInt c := by
    have hall : (List.range 128).all (fun c' =>
        decide ((-1 : ℤ) ^ (subMaskWord19 7 c').length *
          ((1658880 / ((List.range 7).foldl (fun acc i => if c'.testBit i then acc * (smallPrimeAt i - 1) else acc) 1) : ℕ) : ℤ) =
        maskCoeffInt c')) = true := by decide +kernel
    intro c hc
    exact of_decide_eq_true (List.all_eq_true.mp hall c (List.mem_range.mpr hc))
  have hdvd_iff : ∀ c < 128, maskProd19 r ∣ maskProd19 c ↔ (c &&& r) = r := by
    have hbit_dvd : (List.range 128).all (fun k =>
        (List.range 7).all (fun i =>
          (decide (smallPrimeAt i ∣ maskProd19 k) == k.testBit i))) = true := by decide +kernel
    have hM19_sq : Squarefree M19 := by
      have hM : M19 = 3 * (5 * (7 * (11 * (13 * (17 * 19))))) := by decide
      rw [hM]
      refine (Nat.squarefree_mul (by decide)).mpr ⟨(by decide : Nat.Prime 3).squarefree, ?_⟩
      refine (Nat.squarefree_mul (by decide)).mpr ⟨(by decide : Nat.Prime 5).squarefree, ?_⟩
      refine (Nat.squarefree_mul (by decide)).mpr ⟨(by decide : Nat.Prime 7).squarefree, ?_⟩
      refine (Nat.squarefree_mul (by decide)).mpr ⟨(by decide : Nat.Prime 11).squarefree, ?_⟩
      refine (Nat.squarefree_mul (by decide)).mpr ⟨(by decide : Nat.Prime 13).squarefree, ?_⟩
      exact (Nat.squarefree_mul (by decide)).mpr ⟨(by decide : Nat.Prime 17).squarefree, (by decide : Nat.Prime 19).squarefree⟩
    have hdvdM : ∀ k < 128, maskProd19 k ∣ M19 := fun k hk => by
      have hmem : maskProd19 k ∈ M19.divisors := by
        rw [maskProd19_bijection.1]; exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
      exact (Nat.mem_divisors.mp hmem).1
    intro c hc
    have hbr : ∀ i < 7, smallPrimeAt i ∣ maskProd19 r ↔ r.testBit i = true := fun i hi => by
      have h1 := List.all_eq_true.mp hbit_dvd r (List.mem_range.mpr hr)
      have h2 := beq_iff_eq.mp (List.all_eq_true.mp h1 i (List.mem_range.mpr hi))
      rw [← h2, decide_eq_true_eq]
    have hbc : ∀ i < 7, smallPrimeAt i ∣ maskProd19 c ↔ c.testBit i = true := fun i hi => by
      have h1 := List.all_eq_true.mp hbit_dvd c (List.mem_range.mpr hc)
      have h2 := beq_iff_eq.mp (List.all_eq_true.mp h1 i (List.mem_range.mpr hi))
      rw [← h2, decide_eq_true_eq]
    have hsq_r : Squarefree (maskProd19 r) := hM19_sq.squarefree_of_dvd (hdvdM r hr)
    have hpos_c : maskProd19 c ≠ 0 := (Nat.pos_of_dvd_of_pos (hdvdM c hc) (by decide)).ne'
    have hbit_and : (c &&& r) = r ↔ ∀ i < 7, r.testBit i = true → c.testBit i = true := by
      constructor
      · intro hand i _ hri
        have h := congrArg (fun x => x.testBit i) hand
        rw [Nat.testBit_and, hri, Bool.and_true] at h
        exact h
      · intro himp
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and]
        by_cases hi : i < 7
        · cases hri : r.testBit i
          · simp
          · simp [himp i hi hri]
        · have h7 : (128 : ℕ) = 2 ^ 7 := by decide
          have hr7 : r < 2 ^ i := lt_of_lt_of_le (h7 ▸ hr) (Nat.pow_le_pow_right (by decide) (by omega))
          simp [Nat.testBit_eq_false_of_lt hr7]
    rw [hbit_and]
    constructor
    · intro hd i hi hri
      exact (hbc i hi).mp (dvd_trans ((hbr i hi).mpr hri) hd)
    · intro himp
      have hpf_sub : (maskProd19 r).primeFactors ⊆ (maskProd19 c).primeFactors := by
        intro p hp
        obtain ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
        have hpM : p ∣ M19 := dvd_trans hpd (hdvdM r hr)
        have hex : ∃ i < 7, smallPrimeAt i = p := by
          have hM : M19 = 19 * (17 * (13 * (11 * (7 * (5 * 3))))) := by decide
          rw [hM] at hpM
          rcases hpr.dvd_mul.mp hpM with h1 | h1
          · exact ⟨6, by decide, ((Nat.dvd_prime (by decide)).mp h1 |>.resolve_left hpr.ne_one).symm⟩
          · rcases hpr.dvd_mul.mp h1 with h2 | h2
            · exact ⟨5, by decide, ((Nat.dvd_prime (by decide)).mp h2 |>.resolve_left hpr.ne_one).symm⟩
            · rcases hpr.dvd_mul.mp h2 with h3 | h3
              · exact ⟨4, by decide, ((Nat.dvd_prime (by decide)).mp h3 |>.resolve_left hpr.ne_one).symm⟩
              · rcases hpr.dvd_mul.mp h3 with h4 | h4
                · exact ⟨3, by decide, ((Nat.dvd_prime (by decide)).mp h4 |>.resolve_left hpr.ne_one).symm⟩
                · rcases hpr.dvd_mul.mp h4 with h5 | h5
                  · exact ⟨2, by decide, ((Nat.dvd_prime (by decide)).mp h5 |>.resolve_left hpr.ne_one).symm⟩
                  · rcases hpr.dvd_mul.mp h5 with h6 | h6
                    · exact ⟨1, by decide, ((Nat.dvd_prime (by decide)).mp h6 |>.resolve_left hpr.ne_one).symm⟩
                    · exact ⟨0, by decide, ((Nat.dvd_prime (by decide)).mp h6 |>.resolve_left hpr.ne_one).symm⟩
        obtain ⟨i, hi, rfl⟩ := hex
        exact Nat.mem_primeFactors.mpr ⟨hpr, (hbc i hi).mpr (himp i hi ((hbr i hi).mp hpd)), hpos_c⟩
      have hprod_r := Nat.prod_primeFactors_of_squarefree hsq_r
      have hprod_c := Nat.prod_primeFactors_of_squarefree (hM19_sq.squarefree_of_dvd (hdvdM c hc))
      rw [← hprod_r, ← hprod_c]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hpf_sub
  have hrew_sub : ∀ c < 128,
      (if maskProd19 r ∣ (subMaskWord19 7 c).prod then
        (-1 : ℤ) ^ (subMaskWord19 7 c).length * ((1658880 / (subMaskWord19 7 c).prod.totient : ℕ) : ℤ)
       else 0) =
      if (c &&& r) = r then maskCoeffInt c else 0 := fun c hc => by
    rw [hphi_sub c, hsub_prod_eq c hc, hsub_coeff_eq c hc]
    by_cases hcr : (c &&& r) = r
    · rw [ite_eq_left ((hdvd_iff c hc).mpr hcr), ite_eq_left hcr]
    · rw [ite_eq_right (mt (hdvd_iff c hc).mp hcr), ite_eq_right hcr]
  have hsum_congr :
      ∑ c ∈ (Finset.range (2 ^ 7)).filter (fun c => subMaskThr19 deg 7 u 0 0 c ≤ rem),
        (if maskProd19 r ∣ (subMaskWord19 7 c).prod then
          (-1 : ℤ) ^ (subMaskWord19 7 c).length * ((1658880 / (subMaskWord19 7 c).prod.totient : ℕ) : ℤ)
         else 0) =
      ∑ c ∈ (Finset.range 128).filter (fun c => maskThr19 deg u c ≤ rem),
        if (c &&& r) = r then maskCoeffInt c else 0 := by
    refine Finset.sum_congr ?_ fun c hc => ?_
    · ext c; simp only [Finset.mem_filter, Finset.mem_range, hthr7]; norm_num
    · exact hrew_sub c (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)
  rw [hsum_congr, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext c
  simp only [Finset.mem_filter, Finset.mem_range]
  tauto
noncomputable def foldedCoeff19 (deg : ℕ → ℕ) (u : Bool) (rem r2 : ℕ) : ℝ :=
  ((smallWords19 deg u rem).map fun w2 =>
    if r2 ∣ w2.prod then (-1 : ℝ) ^ w2.length / (w2.prod.totient : ℝ) else 0).sum
def degSum (deg : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, deg p
noncomputable def headMass19 (deg : ℕ → ℕ) (W : ℕ → ℝ) (u : Bool) (rem : ℕ) : ℝ :=
  ∑ r2 ∈ M19.divisors, |foldedCoeff19 deg u rem r2| * W r2
noncomputable def headDeg19 (deg : ℕ → ℕ) (W : ℕ → ℝ) (u : Bool) (rem : ℕ) : ℝ :=
  ∑ r2 ∈ M19.divisors, |foldedCoeff19 deg u rem r2| * W r2 * (degSum deg r2 : ℝ)
private theorem prime_dvd_list_prod_local (p : ℕ) (hp : p.Prime) :
    ∀ t : List ℕ, (∀ q ∈ t, q.Prime) → p ∣ t.prod → p ∈ t := by
  intro t
  induction t with
  | nil => intro _ hd; simp at hd; exact absurd hd hp.ne_one
  | cons a l ihl =>
    intro ht hd
    rcases hp.dvd_mul.mp hd with ha | hl
    · have ha_pr := ht a List.mem_cons_self
      have hpa : p = a := (Nat.dvd_prime ha_pr).mp ha |>.resolve_left hp.ne_one
      simp [hpa]
    · exact List.mem_cons_of_mem _ (ihl (fun q hq => ht q (List.mem_cons_of_mem _ hq)) hl)
private theorem list_prod_totient_local : ∀ L : List ℕ, L.Nodup → (∀ p ∈ L, p.Prime) →
    L.prod.totient = (L.map fun p => p - 1).prod := fun L hnd hpr => by
  induction L with
  | nil => simp
  | cons p t ih =>
    obtain ⟨hpt, ht_nd⟩ := List.nodup_cons.mp hnd
    have hp := hpr p List.mem_cons_self
    have ht_pr : ∀ q ∈ t, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    have hcop : p.Coprime t.prod := hp.coprime_iff_not_dvd.mpr fun hd =>
      hpt (prime_dvd_list_prod_local p hp t ht_pr hd)
    rw [List.prod_cons, Nat.totient_mul hcop, Nat.totient_prime hp, List.map_cons, List.prod_cons, ih ht_nd ht_pr]
private theorem foldedCoeff19_eq_int_div_local (deg : ℕ → ℕ) (u : Bool) (rem r2 : ℕ) :
    foldedCoeff19 deg u rem r2 = (foldedInt19 deg u rem r2 : ℝ) / (1658880 : ℝ) := by
  have hM19_phi : M19.totient = 1658880 := by
    have hsp : smallPs19.prod = M19 := by decide +kernel
    rw [← hsp, list_prod_totient_local smallPs19 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  have hsub_dvd : ∀ {L1 L2 : List ℕ}, L1.Sublist L2 → L1.prod ∣ L2.prod := by
    intro L1 L2 h
    induction h with
    | slnil => exact dvd_refl 1
    | cons a _ ih => exact dvd_mul_of_dvd_right ih a
    | cons_cons a _ ih => exact mul_dvd_mul_left a ih
  have hsum_div : ∀ (L : List ℝ) (c : ℝ), L.sum / c = (L.map (· / c)).sum := fun L c => by
    induction L with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, add_div, ih]
  unfold foldedCoeff19 foldedInt19
  rw [Int.cast_list_sum, hsum_div, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun w2 hw2 => ?_)
  dsimp only [Function.comp_def]
  split_ifs with hd
  · have hsub : w2.Sublist smallPs19 := retained_sublist (binGateRem deg rem) u smallPs19 [] w2 hw2
    have hdvd : w2.prod ∣ M19 := by
      have hsp : smallPs19.prod = M19 := by decide +kernel
      rw [← hsp]; exact hsub_dvd hsub
    have hphi_dvd : w2.prod.totient ∣ 1658880 := by
      rw [← hM19_phi]; exact Nat.totient_dvd_of_dvd hdvd
    have hphi_pos : 0 < w2.prod.totient := Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hdvd (by decide))
    have hphi_R : (w2.prod.totient : ℝ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
    have hdiv_cast : ((1658880 / w2.prod.totient : ℕ) : ℝ) = (1658880 : ℝ) / (w2.prod.totient : ℝ) := by
      rw [Nat.cast_div hphi_dvd hphi_R]; norm_num
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, hdiv_cast]
    field_simp [hphi_R]
  · simp
theorem maskThr19_le_maxThr19 (deg : ℕ → ℕ) (u : Bool) {c : ℕ} (hc : c < 128) :
    maskThr19 deg u c ≤ maxThr19 deg u := by
  unfold maxThr19
  have hgen : ∀ (L : List ℕ) (init : ℕ),
      init ≤ L.foldl (fun acc x => max acc (maskThr19 deg u x)) init ∧
      ∀ x ∈ L, maskThr19 deg u x ≤ L.foldl (fun acc y => max acc (maskThr19 deg u y)) init := by
    intro L
    induction L with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max init (maskThr19 deg u a))
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact (le_max_right _ _).trans h1
      · exact h2 x hxt
  exact (hgen (List.range 128) 0).2 c (List.mem_range.mpr hc)
private theorem snHL_eq (n : ℕ) (k : ℕ → List Head19Entry) : snHL n k = k n := by
  cases n <;> rfl
private theorem snHE_eq (n : ℕ) (k : ℕ → Head19Entry) : snHE n k = k n := by
  cases n <;> rfl
private theorem strictWM_eq : ∀ (L : List (ℕ × ℕ × ℤ)) (k : List (ℕ × ℕ × ℤ) → List Head19Entry),
    strictWM L k = k L
  | [], _ => rfl
  | (c, thr, coef) :: rest, k => by
    simp only [strictWM, snHL_eq]; exact strictWM_eq rest _
private theorem strictCW_eq : ∀ (L : List (ℕ × ℕ × ℕ)) (k : List (ℕ × ℕ × ℕ) → List Head19Entry),
    strictCW L k = k L
  | [], _ => rfl
  | (w0, w1, ds) :: rest, k => by
    simp only [strictCW, snHL_eq]; exact strictCW_eq rest _
private theorem foldl_entering_eq_sum (deg : ℕ → ℕ) (u : Bool) (k r : ℕ) :
    ((wordMeta19 deg u).filter (fun (_, thr, _) => decide (thr = k))).foldl
        (fun acc (c, _, coef) => if (c &&& r) = r then acc + coef else acc) 0 =
      ∑ c ∈ (Finset.range 128).filter (fun c => (c &&& r) = r ∧ maskThr19 deg u c = k),
        maskCoeffInt c := by
  have hgen : ∀ (L : List ℕ) (init : ℤ),
      ((L.map fun c => (c, maskThr19 deg u c, maskCoeffInt c)).filter
          (fun (_, thr, _) => decide (thr = k))).foldl
        (fun acc (c, _, coef) => if (c &&& r) = r then acc + coef else acc) init =
      init + ((L.filter (fun c => (c &&& r) = r ∧ maskThr19 deg u c = k)).map maskCoeffInt).sum := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.map_cons, List.filter_cons, decide_eq_true_eq]
      by_cases hk : maskThr19 deg u a = k
      · simp only [hk, ↓reduceIte, List.foldl_cons, and_true]
        by_cases hr : (a &&& r) = r
        · simp only [hr, ↓reduceIte, List.map_cons, List.sum_cons, ih]; omega
        · simp only [hr, ↓reduceIte, ih]
      · simp only [hk, ↓reduceIte, and_false, ih]
  have h1 := hgen (List.range 128) 0
  simp only [zero_add] at h1
  unfold wordMeta19
  rw [h1]
  have hnd : ((List.range 128).filter (fun c => (c &&& r) = r ∧ maskThr19 deg u c = k)).Nodup :=
    List.nodup_range.filter _
  rw [← List.sum_toFinset maskCoeffInt hnd]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext c
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter, Finset.mem_range,
    decide_eq_true_eq]
private theorem summarizeHead19_spec (deg : ℕ → ℕ) (arr : List ℤ) (hlen : arr.length = 128) :
    let e := summarizeHead19 (condWeights19 deg) arr
    e.m0 = ∑ r ∈ Finset.range 128, (arr.getD r 0).natAbs * maskW0Nat r ∧
    e.d0 = ∑ r ∈ Finset.range 128, (arr.getD r 0).natAbs * maskW0Nat r * maskDegSum deg r ∧
    e.m1 = ∑ r ∈ Finset.range 128, (arr.getD r 0).natAbs * maskW1Num r ∧
    e.d1 = ∑ r ∈ Finset.range 128, (arr.getD r 0).natAbs * maskW1Num r * maskDegSum deg r ∧
    e.p0 = (arr.getD 0 0).natAbs := by
  have hgo : ∀ (L : List ℕ) (aL : List ℤ) (m0 d0 m1 d1 : ℕ), L.length = aL.length →
      let res := summarizeHead19.go arr (L.map fun r => (maskW0Nat r, maskW1Num r, maskDegSum deg r)) aL m0 d0 m1 d1
      res.m0 = m0 + ((List.zip L aL).map fun x => x.2.natAbs * maskW0Nat x.1).sum ∧
      res.d0 = d0 + ((List.zip L aL).map fun x => x.2.natAbs * maskW0Nat x.1 * maskDegSum deg x.1).sum ∧
      res.m1 = m1 + ((List.zip L aL).map fun x => x.2.natAbs * maskW1Num x.1).sum ∧
      res.d1 = d1 + ((List.zip L aL).map fun x => x.2.natAbs * maskW1Num x.1 * maskDegSum deg x.1).sum ∧
      res.p0 = (arr.getD 0 0).natAbs := by
    intro L
    induction L with
    | nil =>
      intro aL m0 d0 m1 d1 hlen'
      cases aL with
      | nil => simp [summarizeHead19.go]
      | cons _ _ => simp at hlen'
    | cons r t ih =>
      intro aL m0 d0 m1 d1 hlen'
      cases aL with
      | nil => simp at hlen'
      | cons v atail =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen'
        simp only [List.map_cons, summarizeHead19.go, List.zip_cons_cons, List.sum_cons]
        cases hv : v.natAbs with
        | zero =>
          dsimp only
          obtain ⟨hm0, hd0, hm1, hd1, hp0⟩ := ih atail m0 d0 m1 d1 hlen'
          exact ⟨by rw [hm0]; omega, by rw [hd0]; omega, by rw [hm1]; omega, by rw [hd1]; omega, hp0⟩
        | succ avm =>
          dsimp only; simp only [snHE_eq]
          have hadd : ∀ x y : ℕ, Nat.add x y = x + y := fun _ _ => rfl
          have hmul : ∀ x y : ℕ, Nat.mul x y = x * y := fun _ _ => rfl
          obtain ⟨hm0, hd0, hm1, hd1, hp0⟩ := ih atail
            (Nat.add m0 (Nat.mul (Nat.add avm 1) (maskW0Nat r)))
            (Nat.add d0 (Nat.mul (Nat.mul (Nat.add avm 1) (maskW0Nat r)) (maskDegSum deg r)))
            (Nat.add m1 (Nat.mul (Nat.add avm 1) (maskW1Num r)))
            (Nat.add d1 (Nat.mul (Nat.mul (Nat.add avm 1) (maskW1Num r)) (maskDegSum deg r))) hlen'
          exact ⟨by rw [hm0]; simp only [hadd, hmul]; omega,
                 by rw [hd0]; simp only [hadd, hmul]; omega,
                 by rw [hm1]; simp only [hadd, hmul]; omega,
                 by rw [hd1]; simp only [hadd, hmul]; omega, hp0⟩
  have h1 := hgo (List.range 128) arr 0 0 0 0 (by simp [hlen])
  dsimp only [summarizeHead19, condWeights19]
  simp only [zero_add] at h1
  have hzip_sum : ∀ (f : ℕ → ℤ → ℕ),
      ((List.zip (List.range 128) arr).map fun x => f x.1 x.2).sum =
      ∑ r ∈ Finset.range 128, f r (arr.getD r 0) := fun f => by
    have hnd : (List.range 128).Nodup := List.nodup_range
    have hmap : (List.zip (List.range 128) arr).map (fun x => f x.1 x.2) =
        (List.range 128).map (fun r => f r (arr.getD r 0)) := by
      refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
      · simp [hlen]
      · simp only [List.length_map, List.length_zip, List.length_range, hlen, min_self] at hi1
        simp only [List.getElem_map, List.getElem_zip, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : i < arr.length), Option.getD_some]
    rw [hmap, ← List.sum_toFinset (fun r => f r (arr.getD r 0)) hnd]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext r; simp
  exact ⟨by rw [h1.1]; exact hzip_sum (fun r v => v.natAbs * maskW0Nat r),
         by rw [h1.2.1]; exact hzip_sum (fun r v => v.natAbs * maskW0Nat r * maskDegSum deg r),
         by rw [h1.2.2.1]; exact hzip_sum (fun r v => v.natAbs * maskW1Num r),
         by rw [h1.2.2.2.1]; exact hzip_sum (fun r v => v.natAbs * maskW1Num r * maskDegSum deg r),
         h1.2.2.2.2⟩
private theorem buildHead19Rec_inv (deg : ℕ → ℕ) (u : Bool) :
    ∀ k : ℕ,
      let res := buildHead19Rec (wordMeta19 deg u) (condWeights19 deg) k
      res.1.length = 128 ∧
      (∀ r < 128, res.1.getD r 0 = foldedInt19 deg u k (maskProd19 r)) ∧
      res.2.1 = summarizeHead19 (condWeights19 deg) res.1 ∧
      res.2.2.length = k + 1 ∧
      (∀ j ≤ k,
        let e := res.2.2.getD (k - j) { m0 := 0, d0 := 0, m1 := 0, d1 := 0, p0 := 0 }
        e.m0 = ∑ r ∈ Finset.range 128, (foldedInt19 deg u j (maskProd19 r)).natAbs * maskW0Nat r ∧
        e.d0 = ∑ r ∈ Finset.range 128, (foldedInt19 deg u j (maskProd19 r)).natAbs * maskW0Nat r * maskDegSum deg r ∧
        e.m1 = ∑ r ∈ Finset.range 128, (foldedInt19 deg u j (maskProd19 r)).natAbs * maskW1Num r ∧
        e.d1 = ∑ r ∈ Finset.range 128, (foldedInt19 deg u j (maskProd19 r)).natAbs * maskW1Num r * maskDegSum deg r ∧
        e.p0 = (foldedInt19 deg u j 1).natAbs) := by
  have hmask0 : maskProd19 0 = 1 := by decide
  have hupd_spec : ∀ (k : ℕ) (arr : List ℤ), arr.length = 128 →
      let ent := (wordMeta19 deg u).filter (fun (_, thr, _) => decide (thr = k))
      let arr' := updateArr19 ent arr
      arr'.length = 128 ∧
      ∀ r < 128, arr'.getD r 0 = arr.getD r 0 +
        ∑ c ∈ (Finset.range 128).filter (fun c => (c &&& r) = r ∧ maskThr19 deg u c = k), maskCoeffInt c := by
    intro k arr hlen ent arr'
    unfold arr' updateArr19
    by_cases hemp : ent.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      refine ⟨hlen, fun r hr => ?_⟩
      have hnil : ent = [] := List.isEmpty_iff.mp hemp
      have hzero : (∑ c ∈ (Finset.range 128).filter (fun c => (c &&& r) = r ∧ maskThr19 deg u c = k), maskCoeffInt c) = 0 := by
        rw [← foldl_entering_eq_sum deg u k r]
        change ent.foldl _ 0 = 0
        rw [hnil]; rfl
      rw [hzero, add_zero]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp [hlen], fun r hr => ?_⟩
      have hlt_zip : r < (List.zip arr (List.range 128)).length := by simp [hlen, hr]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hlen, hr] : r < ((List.zip arr (List.range 128)).map _).length),
        List.getElem_map, List.getElem_zip, List.getElem_range, Option.getD_some,
        List.getElem?_eq_getElem (by omega : r < arr.length)]
      congr 1
      exact foldl_entering_eq_sum deg u k r
  intro k
  induction k with
  | zero =>
    dsimp only [buildHead19Rec]
    obtain ⟨hlen0, hget0⟩ := hupd_spec 0 (List.replicate 128 0) (by simp)
    have hfold0 : ∀ r < 128,
        (updateArr19 ((wordMeta19 deg u).filter (fun (_, thr, _) => decide (thr = 0))) (List.replicate 128 0)).getD r 0 =
        foldedInt19 deg u 0 (maskProd19 r) := fun r hr => by
      rw [hget0 r hr, foldedInt19_eq_mask_sum deg u 0 r hr]
      have hz : (List.replicate 128 (0 : ℤ)).getD r 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hr]; rfl
      rw [hz, zero_add]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext c; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hspec0 := summarizeHead19_spec deg _ hlen0
    refine ⟨hlen0, hfold0, rfl, by simp, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [Nat.sub_self, List.getD_cons_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hspec0.1]; refine Finset.sum_congr rfl fun r hr => by rw [hfold0 r (Finset.mem_range.mp hr)]
    · rw [hspec0.2.1]; refine Finset.sum_congr rfl fun r hr => by rw [hfold0 r (Finset.mem_range.mp hr)]
    · rw [hspec0.2.2.1]; refine Finset.sum_congr rfl fun r hr => by rw [hfold0 r (Finset.mem_range.mp hr)]
    · rw [hspec0.2.2.2.1]; refine Finset.sum_congr rfl fun r hr => by rw [hfold0 r (Finset.mem_range.mp hr)]
    · rw [hspec0.2.2.2.2, hfold0 0 (by decide), hmask0]
  | succ k ih =>
    obtain ⟨hlen, hget, he_eq, hrev_len, hrev_spec⟩ := ih
    set res := buildHead19Rec (wordMeta19 deg u) (condWeights19 deg) k
    set ent := (wordMeta19 deg u).filter (fun (_, thr, _) => decide (thr = k + 1))
    have hsplit_sum : ∀ r < 128,
        foldedInt19 deg u (k + 1) (maskProd19 r) =
        foldedInt19 deg u k (maskProd19 r) +
        ∑ c ∈ (Finset.range 128).filter (fun c => (c &&& r) = r ∧ maskThr19 deg u c = k + 1), maskCoeffInt c := fun r hr => by
      rw [foldedInt19_eq_mask_sum deg u (k + 1) r hr, foldedInt19_eq_mask_sum deg u k r hr, ← Finset.sum_union]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]; omega
      · rw [Finset.disjoint_filter]; intro c _ h1 h2; omega
    have hget_next : ∀ r < 128,
        (updateArr19 ent res.1).getD r 0 = foldedInt19 deg u (k + 1) (maskProd19 r) := fun r hr => by
      obtain ⟨_, hu⟩ := hupd_spec (k + 1) res.1 hlen
      rw [hu r hr, hget r hr, ← hsplit_sum r hr]
    have hemp_rew :
        (if ((wordMeta19 deg u).filter (fun (_, thr, _) => decide (thr = k + 1))).isEmpty = true then
          (res.1, res.2.1, res.2.1 :: res.2.2)
        else
          (updateArr19 ent res.1, summarizeHead19 (condWeights19 deg) (updateArr19 ent res.1),
           summarizeHead19 (condWeights19 deg) (updateArr19 ent res.1) :: res.2.2)) =
        if ent.isEmpty = true then
          (res.1, res.2.1, res.2.1 :: res.2.2)
        else
          (updateArr19 ent res.1, summarizeHead19 (condWeights19 deg) (updateArr19 ent res.1),
           summarizeHead19 (condWeights19 deg) (updateArr19 ent res.1) :: res.2.2) := rfl
    by_cases hemp : ent.isEmpty = true
    · have hbranch :
          buildHead19Rec (wordMeta19 deg u) (condWeights19 deg) (k + 1) =
          (res.1, res.2.1, res.2.1 :: res.2.2) := by
        unfold buildHead19Rec
        dsimp only
        rw [hemp_rew, ite_eq_left hemp]
      rw [hbranch]
      dsimp only
      have hupd_eq : updateArr19 ent res.1 = res.1 := by unfold updateArr19; simp [hemp]
      have hget_same : ∀ r < 128, res.1.getD r 0 = foldedInt19 deg u (k + 1) (maskProd19 r) := fun r hr => by
        rw [← hupd_eq]; exact hget_next r hr
      have hspec_next := summarizeHead19_spec deg res.1 hlen
      refine ⟨hlen, hget_same, he_eq, by simp [hrev_len], fun j hj => ?_⟩
      by_cases hjk : j = k + 1
      · subst hjk
        simp only [Nat.sub_self, List.getD_cons_zero, he_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hspec_next.1]; refine Finset.sum_congr rfl fun r hr => by rw [hget_same r (Finset.mem_range.mp hr)]
        · rw [hspec_next.2.1]; refine Finset.sum_congr rfl fun r hr => by rw [hget_same r (Finset.mem_range.mp hr)]
        · rw [hspec_next.2.2.1]; refine Finset.sum_congr rfl fun r hr => by rw [hget_same r (Finset.mem_range.mp hr)]
        · rw [hspec_next.2.2.2.1]; refine Finset.sum_congr rfl fun r hr => by rw [hget_same r (Finset.mem_range.mp hr)]
        · rw [hspec_next.2.2.2.2, hget_same 0 (by decide), hmask0]
      · have hle : j ≤ k := by omega
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        rw [hsub, List.getD_cons_succ]
        exact hrev_spec j hle
    · have hbranch :
          buildHead19Rec (wordMeta19 deg u) (condWeights19 deg) (k + 1) =
          (updateArr19 ent res.1, summarizeHead19 (condWeights19 deg) (updateArr19 ent res.1),
           summarizeHead19 (condWeights19 deg) (updateArr19 ent res.1) :: res.2.2) := by
        unfold buildHead19Rec
        dsimp only
        rw [hemp_rew, ite_eq_right hemp]
      rw [hbranch]
      dsimp only
      obtain ⟨hlen', _⟩ := hupd_spec (k + 1) res.1 hlen
      have hspec_next := summarizeHead19_spec deg (updateArr19 ent res.1) hlen'
      refine ⟨hlen', hget_next, rfl, by simp [hrev_len], fun j hj => ?_⟩
      by_cases hjk : j = k + 1
      · subst hjk
        simp only [Nat.sub_self, List.getD_cons_zero]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hspec_next.1]; refine Finset.sum_congr rfl fun r hr => by rw [hget_next r (Finset.mem_range.mp hr)]
        · rw [hspec_next.2.1]; refine Finset.sum_congr rfl fun r hr => by rw [hget_next r (Finset.mem_range.mp hr)]
        · rw [hspec_next.2.2.1]; refine Finset.sum_congr rfl fun r hr => by rw [hget_next r (Finset.mem_range.mp hr)]
        · rw [hspec_next.2.2.2.1]; refine Finset.sum_congr rfl fun r hr => by rw [hget_next r (Finset.mem_range.mp hr)]
        · rw [hspec_next.2.2.2.2, hget_next 0 (by decide), hmask0]
      · have hle : j ≤ k := by omega
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        rw [hsub, List.getD_cons_succ]
        exact hrev_spec j hle
theorem headTable19_sound (deg : ℕ → ℕ) (u : Bool) (rem : ℕ) :
    let maxT := maxThr19 deg u
    let e := lookupHeadTable19 (buildHeadTable19 deg u) maxT rem
    headMass19 deg wSmall0 u rem = (e.m0 : ℝ) / (1658880 : ℝ) ∧
    headDeg19  deg wSmall0 u rem = (e.d0 : ℝ) / (1658880 : ℝ) ∧
    headMass19 deg wSmall1 u rem ≤ (e.m1 : ℝ) / (16588800000 : ℝ) ∧
    headDeg19  deg wSmall1 u rem ≤ (e.d1 : ℝ) / (16588800000 : ℝ) ∧
    |foldedCoeff19 deg u rem 1| = (e.p0 : ℝ) / (1658880 : ℝ) := by
  intro maxT e
  set j := min rem maxT
  have hj_le : j ≤ maxT := Nat.min_le_right rem maxT
  have hfold_clamp : ∀ r < 128, foldedInt19 deg u rem (maskProd19 r) = foldedInt19 deg u j (maskProd19 r) := fun r hr => by
    rw [foldedInt19_eq_mask_sum deg u rem r hr, foldedInt19_eq_mask_sum deg u j r hr]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext c
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hc => and_congr_right fun _ => ?_
    have hthr_le : maskThr19 deg u c ≤ maxT := maskThr19_le_maxThr19 deg u hc
    dsimp only [j]
    by_cases hrm : rem ≤ maxT
    · simp [Nat.min_eq_left hrm]
    · simp only [Nat.min_eq_right (by omega : maxT ≤ rem), hthr_le, iff_true]
      omega
  have hinv := buildHead19Rec_inv deg u maxT
  let rev := (buildHead19Rec (wordMeta19 deg u) (condWeights19 deg) maxT).2.2
  have hrev_len : rev.length = maxT + 1 := hinv.2.2.2.1
  have he_get : e = rev.getD (maxT - j) { m0 := 0, d0 := 0, m1 := 0, d1 := 0, p0 := 0 } := by
    have hidx : ∀ (L : List Head19Entry) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
        a = b → L[a] = L[b] := fun _ _ _ _ _ h => by subst h; rfl
    dsimp only [e, lookupHeadTable19, buildHeadTable19, rev, j]; simp only [strictWM_eq, strictCW_eq]
    have hlt1 : min rem maxT < ((buildHead19Rec (wordMeta19 deg u) (condWeights19 deg) maxT).2.2).reverse.length := by
      rw [List.length_reverse]; exact lt_of_le_of_lt hj_le (by change maxT < rev.length; omega)
    have hlt2 : maxT - min rem maxT < (buildHead19Rec (wordMeta19 deg u) (condWeights19 deg) maxT).2.2.length := by
      change maxT - min rem maxT < rev.length; omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2,
      Option.getD_some, Option.getD_some, List.getElem_reverse]
    exact hidx _ _ _ _ hlt2 (by change rev.length - 1 - min rem maxT = maxT - min rem maxT; omega)
  have hspec := hinv.2.2.2.2 j hj_le
  rw [← he_get] at hspec
  have hcast_abs : ∀ z : ℤ, |(z : ℝ) / (1658880 : ℝ)| = ((z.natAbs : ℕ) : ℝ) / (1658880 : ℝ) := fun z => by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1658880), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hm0 : headMass19 deg wSmall0 u rem = (e.m0 : ℝ) / (1658880 : ℝ) := by
    unfold headMass19
    rw [sum_M19_divisors_eq_range128, hspec.1, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr128 := Finset.mem_range.mp hr
    rw [foldedCoeff19_eq_int_div_local, hfold_clamp r hr128, hcast_abs, (maskW_sound r).1, Nat.cast_mul, mul_div_right_comm]
  have hd0 : headDeg19 deg wSmall0 u rem = (e.d0 : ℝ) / (1658880 : ℝ) := by
    unfold headDeg19
    rw [sum_M19_divisors_eq_range128, hspec.2.1, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr128 := Finset.mem_range.mp hr
    rw [foldedCoeff19_eq_int_div_local, hfold_clamp r hr128, hcast_abs, (maskW_sound r).1,
      show degSum deg (maskProd19 r) = maskDegSum deg r from (maskDegSum_eq_degSum deg r hr128).symm]
    push_cast; ring
  have hm1 : headMass19 deg wSmall1 u rem ≤ (e.m1 : ℝ) / (16588800000 : ℝ) := by
    unfold headMass19
    rw [sum_M19_divisors_eq_range128, hspec.2.2.1, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr128 := Finset.mem_range.mp hr
    rw [foldedCoeff19_eq_int_div_local, hfold_clamp r hr128, hcast_abs]
    have hnn : (0 : ℝ) ≤ (((foldedInt19 deg u j (maskProd19 r)).natAbs : ℕ) : ℝ) / (1658880 : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left (maskW_sound r).2 hnn
    refine h1.trans_eq ?_
    push_cast; ring
  have hd1 : headDeg19 deg wSmall1 u rem ≤ (e.d1 : ℝ) / (16588800000 : ℝ) := by
    unfold headDeg19
    rw [sum_M19_divisors_eq_range128, hspec.2.2.2.1, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr128 := Finset.mem_range.mp hr
    rw [foldedCoeff19_eq_int_div_local, hfold_clamp r hr128, hcast_abs,
      show degSum deg (maskProd19 r) = maskDegSum deg r from (maskDegSum_eq_degSum deg r hr128).symm]
    have hnn : (0 : ℝ) ≤ (((foldedInt19 deg u j (maskProd19 r)).natAbs : ℕ) : ℝ) / (1658880 : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (maskW_sound r).2 hnn)
      (Nat.cast_nonneg (maskDegSum deg r))
    refine h1.trans_eq ?_
    push_cast; ring
  have hp0 : |foldedCoeff19 deg u rem 1| = (e.p0 : ℝ) / (1658880 : ℝ) := by
    have h0 : maskProd19 0 = 1 := by decide
    rw [foldedCoeff19_eq_int_div_local, ← h0, hfold_clamp 0 (by decide), h0, hcast_abs, hspec.2.2.2.2]
  exact ⟨hm0, hd0, hm1, hd1, hp0⟩
end SwitchedHead19TableProto
namespace SwitchedLinearCheckProto
open Real Complex Finset
open scoped BigOperators Classical
theorem poly4_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro t ht
      have ht0 : (1 : ℝ) + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      refine ContinuousAt.continuousWithinAt ?_
      exact ((Real.continuousAt_log ht0).comp (continuousAt_const.add continuousAt_id)).sub
        ((((continuousAt_id.sub ((continuousAt_id.pow 2).div_const 2)).add
          ((continuousAt_id.pow 3).div_const 3)).sub ((continuousAt_id.pow 4).div_const 4)))
    · intro t ht
      have ht0 : (1 : ℝ) + t ≠ 0 := by linarith [Set.mem_Ici.mp (interior_subset ht)]
      have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
        have h := (Real.hasDerivAt_log ht0).comp t ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv (by simp [one_div])
      have hd2 : HasDerivAt (fun u => u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4) (1 - t + t ^ 2 - t ^ 3) t := by
        have h := (((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 3)).sub ((hasDerivAt_pow 4 t).div_const 4)
        refine h.congr_deriv ?_; push_cast; ring
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_nn : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      have ht0 : 0 < 1 + t := by linarith
      have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
        have h := (Real.hasDerivAt_log ht0.ne').comp t ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv (by simp [one_div])
      have hd2 : HasDerivAt (fun u => u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4) (1 - t + t ^ 2 - t ^ 3) t := by
        have h := (((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 3)).sub ((hasDerivAt_pow 4 t).div_const 4)
        refine h.congr_deriv ?_; push_cast; ring
      have hsub : HasDerivAt g (1 / (1 + t) - (1 - t + t ^ 2 - t ^ 3)) t := hd1.sub hd2
      rw [hsub.deriv]
      have hrew : 1 / (1 + t) - (1 - t + t ^ 2 - t ^ 3) = t ^ 4 / (1 + t) := by
        field_simp [ht0.ne']; ring
      rw [hrew]; positivity
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp [g] at h0; norm_num at h0; linarith
theorem log_one_add_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 := by
  let g : ℝ → ℝ := fun t => (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5) - Real.log (1 + t)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro t ht
      have ht0 : (1 : ℝ) + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      refine ContinuousAt.continuousWithinAt ?_
      exact (((((continuousAt_id.sub ((continuousAt_id.pow 2).div_const 2)).add
          ((continuousAt_id.pow 3).div_const 3)).sub ((continuousAt_id.pow 4).div_const 4)).add
          ((continuousAt_id.pow 5).div_const 5))).sub
        ((Real.continuousAt_log ht0).comp (continuousAt_const.add continuousAt_id))
    · intro t ht
      have ht0 : (1 : ℝ) + t ≠ 0 := by linarith [Set.mem_Ici.mp (interior_subset ht)]
      have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
        have h := (Real.hasDerivAt_log ht0).comp t ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv (by simp [one_div])
      have hd2 : HasDerivAt (fun u => u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5)
          (1 - t + t ^ 2 - t ^ 3 + t ^ 4) t := by
        have h := ((((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 3)).sub ((hasDerivAt_pow 4 t).div_const 4)).add
          ((hasDerivAt_pow 5 t).div_const 5)
        refine h.congr_deriv ?_; push_cast; ring
      exact (hd2.sub hd1).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_nn : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      have ht0 : 0 < 1 + t := by linarith
      have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
        have h := (Real.hasDerivAt_log ht0.ne').comp t ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv (by simp [one_div])
      have hd2 : HasDerivAt (fun u => u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5)
          (1 - t + t ^ 2 - t ^ 3 + t ^ 4) t := by
        have h := ((((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 3)).sub ((hasDerivAt_pow 4 t).div_const 4)).add
          ((hasDerivAt_pow 5 t).div_const 5)
        refine h.congr_deriv ?_; push_cast; ring
      have hsub : HasDerivAt g ((1 - t + t ^ 2 - t ^ 3 + t ^ 4) - 1 / (1 + t)) t := hd2.sub hd1
      rw [hsub.deriv]
      have hrew : (1 - t + t ^ 2 - t ^ 3 + t ^ 4) - 1 / (1 + t) = t ^ 5 / (1 + t) := by
        field_simp [ht0.ne']; ring
      rw [hrew]; positivity
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp [g] at h0; norm_num at h0; linarith
private theorem log_nine_eighths_bounds :
    (117783 / 1000000 : ℝ) ≤ Real.log (9 / 8 : ℝ) ∧ Real.log (9 / 8 : ℝ) ≤ (117784 / 1000000 : ℝ) := by
  have h1a := poly4_le_log_one_add (x := (1 / 32 : ℝ)) (by norm_num)
  have h1b := poly4_le_log_one_add (x := (1 / 33 : ℝ)) (by norm_num)
  have h1c := poly4_le_log_one_add (x := (1 / 34 : ℝ)) (by norm_num)
  have h1d := poly4_le_log_one_add (x := (1 / 35 : ℝ)) (by norm_num)
  have h2a := log_one_add_le_poly5 (x := (1 / 16 : ℝ)) (by norm_num)
  have h2b := log_one_add_le_poly5 (x := (1 / 17 : ℝ)) (by norm_num)
  have hprod1 : (9 / 8 : ℝ) = ((33 / 32 : ℝ) * (34 / 33 : ℝ)) * ((35 / 34 : ℝ) * (36 / 35 : ℝ)) := by norm_num
  have hprod2 : (9 / 8 : ℝ) = (17 / 16 : ℝ) * (18 / 17 : ℝ) := by norm_num
  norm_num at h1a h1b h1c h1d h2a h2b
  constructor
  · rw [hprod1, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith
  · rw [hprod2, Real.log_mul (by norm_num) (by norm_num)]
    linarith
private theorem log_two_bounds :
    (693147 / 1000000 : ℝ) ≤ Real.log (2 : ℝ) ∧ Real.log (2 : ℝ) ≤ (693148 / 1000000 : ℝ) :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩
def logRed2 : ℕ → ℚ → ℕ × ℚ
  | 0, u => (0, u)
  | fuel + 1, u =>
    if 2 ≤ u then
      let (e, r) := logRed2 fuel (u / 2)
      (e + 1, r)
    else (0, u)
def logRed98 : ℕ → ℚ → ℕ × ℚ
  | 0, u => (0, u)
  | fuel + 1, u =>
    if (9 / 8 : ℚ) ≤ u then
      let (e, r) := logRed98 fuel (u * 8 / 9)
      (e + 1, r)
    else (0, u)
def logBoundsQ (u : ℚ) : ℚ × ℚ :=
  let (e2, r1) := logRed2 64 u
  let (e9, r) := logRed98 8 r1
  let x := r - 1
  let p4 := x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4
  let p5 := p4 + x ^ 5 / 5
  let lb := (e2 : ℚ) * (693147 / 1000000) + (e9 : ℚ) * (117783 / 1000000) + p4
  let ub := (e2 : ℚ) * (693148 / 1000000) + (e9 : ℚ) * (117784 / 1000000) + p5
  (lb, ub)
def logLBQ (u : ℚ) : ℚ := (logBoundsQ u).1
def logUBQ (u : ℚ) : ℚ := (logBoundsQ u).2
theorem logBoundsQ_sound {u : ℚ} (hu : (1 : ℚ) ≤ u) :
    (logLBQ u : ℝ) ≤ Real.log (u : ℝ) ∧ Real.log (u : ℝ) ≤ (logUBQ u : ℝ) := by
  have hred2 : ∀ (fuel : ℕ) (v : ℚ), (1 : ℚ) ≤ v →
      let res := logRed2 fuel v
      (1 : ℚ) ≤ res.2 ∧ (v : ℝ) = (2 : ℝ) ^ res.1 * (res.2 : ℝ) := by
    intro fuel
    induction fuel with
    | zero => intro v hv; exact ⟨hv, by simp [logRed2]⟩
    | succ f ih =>
      intro v hv
      unfold logRed2
      by_cases h2 : (2 : ℚ) ≤ v
      · simp only [h2, ↓reduceIte]
        have hv2 : (1 : ℚ) ≤ v / 2 := by linarith
        obtain ⟨hr1, heq⟩ := ih (v / 2) hv2
        refine ⟨hr1, ?_⟩
        have hcast : ((v / 2 : ℚ) : ℝ) = (v : ℝ) / 2 := by push_cast; rfl
        rw [hcast] at heq
        rw [pow_succ']
        linarith
      · simp only [h2, ↓reduceIte]; exact ⟨hv, by simp⟩
  have hred98 : ∀ (fuel : ℕ) (v : ℚ), (1 : ℚ) ≤ v →
      let res := logRed98 fuel v
      (1 : ℚ) ≤ res.2 ∧ (v : ℝ) = (9 / 8 : ℝ) ^ res.1 * (res.2 : ℝ) := by
    intro fuel
    induction fuel with
    | zero => intro v hv; exact ⟨hv, by simp [logRed98]⟩
    | succ f ih =>
      intro v hv
      unfold logRed98
      by_cases h9 : (9 / 8 : ℚ) ≤ v
      · simp only [h9, ↓reduceIte]
        have hv9 : (1 : ℚ) ≤ v * 8 / 9 := by linarith
        obtain ⟨hr1, heq⟩ := ih (v * 8 / 9) hv9
        refine ⟨hr1, ?_⟩
        have hcast : ((v * 8 / 9 : ℚ) : ℝ) = (v : ℝ) * 8 / 9 := by push_cast; ring
        rw [hcast] at heq
        rw [pow_succ']
        linarith
      · simp only [h9, ↓reduceIte]; exact ⟨hv, by simp⟩
  obtain ⟨hr1_ge, heq1⟩ := hred2 64 u hu
  set e2 := (logRed2 64 u).1
  set r1 := (logRed2 64 u).2
  obtain ⟨hr_ge, heq2⟩ := hred98 8 r1 hr1_ge
  set e9 := (logRed98 8 r1).1
  set r := (logRed98 8 r1).2
  have hprod : (u : ℝ) = (2 : ℝ) ^ e2 * ((9 / 8 : ℝ) ^ e9 * (r : ℝ)) := by rw [heq1, heq2]
  have hr_geR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hlog_eq : Real.log (u : ℝ) = (e2 : ℝ) * Real.log 2 + (e9 : ℝ) * Real.log (9 / 8 : ℝ) + Real.log (r : ℝ) := by
    rw [hprod, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hr_pos.ne',
      Real.log_pow, Real.log_pow]; ring
  set x : ℝ := (r : ℝ) - 1
  have hx_nn : 0 ≤ x := by dsimp [x]; linarith
  have hrx : (r : ℝ) = 1 + x := by dsimp [x]; ring
  have hp4 := poly4_le_log_one_add hx_nn
  have hp5 := log_one_add_le_poly5 hx_nn
  rw [← hrx] at hp4 hp5
  have h2b := log_two_bounds
  have h9b := log_nine_eighths_bounds
  have hlb_eq : (logLBQ u : ℝ) = (e2 : ℝ) * (693147 / 1000000) + (e9 : ℝ) * (117783 / 1000000) +
      (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4) := by
    dsimp only [logLBQ, logBoundsQ, e2, r1, e9, r, x]; push_cast; ring
  have hub_eq : (logUBQ u : ℝ) = (e2 : ℝ) * (693148 / 1000000) + (e9 : ℝ) * (117784 / 1000000) +
      (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5) := by
    dsimp only [logUBQ, logBoundsQ, e2, r1, e9, r, x]; push_cast; ring
  rw [hlog_eq, hlb_eq, hub_eq]
  have he2_nn : (0 : ℝ) ≤ (e2 : ℝ) := Nat.cast_nonneg e2
  have he9_nn : (0 : ℝ) ≤ (e9 : ℝ) := Nat.cast_nonneg e9
  constructor <;> nlinarith
structure AbelNode where
  T : ℚ
  useInt : Bool
  ext : ℚ
  cN : ℚ
  bN : ℚ
  deriving DecidableEq, Repr
def abelGrid41Clean : List AbelNode := [
  ⟨0, false, 0, 3/4, 93/200⟩,
  ⟨1/4, false, 0, 7709/10000, 239/500⟩,
  ⟨1/2, false, 0, 4167/5000, 5167/10000⟩,
  ⟨3/4, false, 0, 15/16, 5813/10000⟩,
  ⟨1, false, 0, 5417/5000, 6717/10000⟩,
  ⟨5/4, false, 0, 12709/10000, 197/250⟩,
  ⟨3/2, false, 0, 3/2, 93/100⟩,
  ⟨2, true, 3/2, 2341/1250, 293/125⟩,
  ⟨5/2, true, 3/2, 10467/5000, 276/100⟩,
  ⟨3, true, 3/2, 23177/10000, 320/100⟩,
  ⟨4, true, 5/2, 13549/5000, 431/100⟩,
  ⟨5, true, 5/2, 7743/2500, 521/100⟩,
  ⟨6, true, 5/2, 34863/10000, 615/100⟩,
  ⟨8, true, 5/2, 1707/400, 816/100⟩,
  ⟨10, true, 5/2, 50507/10000, 1031/100⟩,
  ⟨12, true, 5/2, 58351/10000, 1258/100⟩,
  ⟨16, true, 4, 73397/10000, 1773/100⟩,
  ⟨20, true, 4, 10979/1250, 2258/100⟩,
  ⟨25, true, 4, 52943/5000, 2896/100⟩,
  ⟨32, true, 4, 13117/1000, 3840/100⟩,
  ⟨40, true, 4, 80037/5000, 4978/100⟩,
  ⟨50, true, 6, 97309/5000, 6486/100⟩,
  ⟨64, true, 6, 243023/10000, 8608/100⟩,
  ⟨80, true, 6, 298347/10000, 11152/100⟩,
  ⟨100, true, 6, 183753/5000, 14474/100⟩,
  ⟨128, true, 9, 230697/5000, 1932/10⟩,
  ⟨160, true, 9, 284477/5000, 2499/10⟩,
  ⟨200, true, 9, 703407/10000, 3236/10⟩,
  ⟨256, true, 9, 891643/10000, 4310/10⟩,
  ⟨320, true, 9, 1106771/10000, 5586/10⟩,
  ⟨400, true, 9, 1375683/10000, 7240/10⟩,
  ⟨512, true, 9, 1752161/10000, 9642/10⟩,
  ⟨640, true, 9, 2182423/10000, 12485/10⟩,
  ⟨800, true, 9, 2720251/10000, 16160/10⟩,
  ⟨1024, true, 9, 347321/1000, 21480/10⟩,
  ⟨1280, true, 9, 541717/1250, 2776⟩,
  ⟨1600, true, 9, 5409393/10000, 3585⟩,
  ⟨2048, true, 9, 3457657/5000, 4752⟩,
  ⟨2560, true, 9, 4318183/5000, 6126⟩,
  ⟨3200, true, 9, 5393841/5000, 7892⟩,
  ⟨4096, true, 9, 3449881/2500, 10435⟩
]
def abelNodeAt (k : ℕ) : AbelNode :=
  abelGrid41Clean.getD k ⟨4096, true, 9, 3449881/2500, 10435⟩
def abelNodeOk (nd : AbelNode) : Bool :=
  if nd.useInt then
    let kap := (314159 / 100000 : ℚ) - (3 / 2) / nd.ext - (3 / 2) / (2 * nd.T + nd.ext)
    let c := (nd.T + nd.ext) / kap
    let L := logUBQ (1 + (nd.T + nd.ext) / 4)
    decide (0 ≤ nd.T ∧ 0 < nd.ext ∧ 0 < kap ∧ c ≤ nd.cN ∧ c * (L + 62 / 100) ≤ nd.bN)
  else
    let c := ((9 / 4 : ℚ) + nd.T ^ 2) / 3
    decide (0 ≤ nd.T ∧ c ≤ nd.cN ∧ c * (62 / 100) ≤ nd.bN)
def abelGrid41Ok : Bool :=
  decide (abelGrid41Clean.length = 41 ∧ (abelNodeAt 0).T = 0 ∧ (abelNodeAt 40).T = 4096) &&
  abelGrid41Clean.all abelNodeOk &&
  (List.range 40).all (fun k =>
    let a := abelNodeAt k
    let b := abelNodeAt (k + 1)
    decide (a.T ≤ b.T ∧ a.cN ≤ b.cN ∧ a.bN ≤ b.bN))
theorem abelGrid41Checked : abelGrid41Ok = true := by decide +kernel
theorem abel_sum_rearrange (K : ℕ) (E N : ℕ → ℝ) :
    (∑ k ∈ Finset.range K, (E k - E (k + 1)) * N (k + 1)) + E K * N K =
      if K = 0 then E 0 * N 0
      else E 0 * N 1 + ∑ k ∈ Finset.range (K - 1), E (k + 1) * (N (k + 2) - N (k + 1)) := by
  cases K with
  | zero => simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    induction m with
    | zero => simp; ring
    | succ m ih =>
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]
      have h1 : m + 1 + 1 = m + 2 := by omega
      rw [h1]
      linarith
theorem abelGrid41_zero_count {f : ℕ} (S : Finset ℂ) (m : ℂ → ℝ)
    (hPt : ∀ (t T : ℝ), 0 ≤ T →
      ∑ ρ ∈ S.filter (fun ρ => |ρ.im - t| ≤ T), m ρ ≤
        (((3 / 2 : ℝ) ^ 2 + T ^ 2) / 3) * (Real.log (f : ℝ) + Real.log (4 + |t|) + 62 / 100))
    (hInt : ∀ (t T ext : ℝ), 0 ≤ T → 0 < ext →
      0 < Real.pi - (3 / 2 : ℝ) / ext - (3 / 2 : ℝ) / (2 * T + ext) →
      ∑ ρ ∈ S.filter (fun ρ => |ρ.im - t| ≤ T), m ρ ≤
        ((T + ext) / (Real.pi - (3 / 2 : ℝ) / ext - (3 / 2 : ℝ) / (2 * T + ext))) *
          (Real.log (f : ℝ) + Real.log (4 + |t|) + Real.log (1 + (T + ext) / 4) + 62 / 100))
    (t : ℝ) (k : ℕ) (hk : k ≤ 40) :
    ∑ ρ ∈ S.filter (fun ρ => |ρ.im - t| ≤ ((abelNodeAt k).T : ℝ)), m ρ ≤
      ((abelNodeAt k).cN : ℝ) * (Real.log (f : ℝ) + Real.log (4 + |t|)) + ((abelNodeAt k).bN : ℝ) := by
  have hok := abelGrid41Checked
  unfold abelGrid41Ok at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hlen, _, _⟩, hall⟩, _⟩ := hok
  have hk_lt : k < abelGrid41Clean.length := by omega
  have hmem : abelNodeAt k ∈ abelGrid41Clean := by
    unfold abelNodeAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
    exact List.getElem_mem hk_lt
  have hnd := List.all_eq_true.mp hall (abelNodeAt k) hmem
  set nd := abelNodeAt k
  have hL_nn : 0 ≤ Real.log (f : ℝ) + Real.log (4 + |t|) := add_nonneg (Real.log_natCast_nonneg f) (Real.log_nonneg (by linarith [abs_nonneg t]))
  unfold abelNodeOk at hnd
  by_cases huse : nd.useInt = true
  · simp only [huse, ↓reduceIte, decide_eq_true_eq] at hnd
    obtain ⟨hT0, hext0, hkap_pos, hc_le, hb_le⟩ := hnd
    have hT0R : (0 : ℝ) ≤ (nd.T : ℝ) := by exact_mod_cast hT0
    have hextR : (0 : ℝ) < (nd.ext : ℝ) := by exact_mod_cast hext0
    have hpi_gt : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
    have hkap_le : ((314159 / 100000 : ℝ) - (3 / 2 : ℝ) / (nd.ext : ℝ) - (3 / 2 : ℝ) / (2 * (nd.T : ℝ) + (nd.ext : ℝ))) ≤
        Real.pi - (3 / 2 : ℝ) / (nd.ext : ℝ) - (3 / 2 : ℝ) / (2 * (nd.T : ℝ) + (nd.ext : ℝ)) := by linarith
    have hkap_posR : (0 : ℝ) < (314159 / 100000 : ℝ) - (3 / 2 : ℝ) / (nd.ext : ℝ) -
        (3 / 2 : ℝ) / (2 * (nd.T : ℝ) + (nd.ext : ℝ)) := by
      have := (Rat.cast_lt (K := ℝ)).mpr hkap_pos
      push_cast at this; exact this
    have h1 := hInt t (nd.T : ℝ) (nd.ext : ℝ) hT0R hextR (hkap_posR.trans_le hkap_le)
    have hc_div : ((nd.T : ℝ) + (nd.ext : ℝ)) / (Real.pi - (3 / 2 : ℝ) / (nd.ext : ℝ) - (3 / 2 : ℝ) / (2 * (nd.T : ℝ) + (nd.ext : ℝ))) ≤
        ((nd.T : ℝ) + (nd.ext : ℝ)) / ((314159 / 100000 : ℝ) - (3 / 2 : ℝ) / (nd.ext : ℝ) - (3 / 2 : ℝ) / (2 * (nd.T : ℝ) + (nd.ext : ℝ))) :=
      div_le_div_of_nonneg_left (by linarith) hkap_posR hkap_le
    have harg_ge : (1 : ℚ) ≤ 1 + (nd.T + nd.ext) / 4 := by linarith
    have hlog_ub := (logBoundsQ_sound harg_ge).2
    push_cast at hlog_ub
    have hc_qR : ((nd.T : ℝ) + (nd.ext : ℝ)) / ((314159 / 100000 : ℝ) - (3 / 2 : ℝ) / (nd.ext : ℝ) -
        (3 / 2 : ℝ) / (2 * (nd.T : ℝ) + (nd.ext : ℝ))) ≤ (nd.cN : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr hc_le; push_cast at this; exact this
    have hb_qR : (((nd.T : ℝ) + (nd.ext : ℝ)) / ((314159 / 100000 : ℝ) - (3 / 2 : ℝ) / (nd.ext : ℝ) -
        (3 / 2 : ℝ) / (2 * (nd.T : ℝ) + (nd.ext : ℝ)))) * ((logUBQ (1 + (nd.T + nd.ext) / 4) : ℝ) + 62 / 100) ≤ (nd.bN : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr hb_le; push_cast at this; exact this
    have hc_nn : 0 ≤ ((nd.T : ℝ) + (nd.ext : ℝ)) / (Real.pi - (3 / 2 : ℝ) / (nd.ext : ℝ) - (3 / 2 : ℝ) / (2 * (nd.T : ℝ) + (nd.ext : ℝ))) :=
      div_nonneg (by linarith) (hkap_posR.trans_le hkap_le).le
    have hlog_nn : 0 ≤ Real.log (1 + ((nd.T : ℝ) + (nd.ext : ℝ)) / 4) + 62 / 100 := add_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
    refine h1.trans ?_
    have hsplit : ((nd.T : ℝ) + (nd.ext : ℝ)) / (Real.pi - (3 / 2 : ℝ) / (nd.ext : ℝ) - (3 / 2 : ℝ) / (2 * (nd.T : ℝ) + (nd.ext : ℝ))) *
          (Real.log (f : ℝ) + Real.log (4 + |t|) + Real.log (1 + ((nd.T : ℝ) + (nd.ext : ℝ)) / 4) + 62 / 100) =
        (((nd.T : ℝ) + (nd.ext : ℝ)) / (Real.pi - (3 / 2 : ℝ) / (nd.ext : ℝ) - (3 / 2 : ℝ) / (2 * (nd.T : ℝ) + (nd.ext : ℝ)))) *
          (Real.log (f : ℝ) + Real.log (4 + |t|)) +
        (((nd.T : ℝ) + (nd.ext : ℝ)) / (Real.pi - (3 / 2 : ℝ) / (nd.ext : ℝ) - (3 / 2 : ℝ) / (2 * (nd.T : ℝ) + (nd.ext : ℝ)))) *
          (Real.log (1 + ((nd.T : ℝ) + (nd.ext : ℝ)) / 4) + 62 / 100) := by ring
    rw [hsplit]
    exact add_le_add (mul_le_mul_of_nonneg_right (hc_div.trans hc_qR) hL_nn)
      ((mul_le_mul hc_div (by linarith) hlog_nn (by positivity)).trans hb_qR)
  · simp only [huse, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hnd
    obtain ⟨hT0, hc_le, hb_le⟩ := hnd
    have h1 := hPt t (nd.T : ℝ) (by exact_mod_cast hT0)
    have hc_qR : (((3 / 2 : ℝ) ^ 2 + (nd.T : ℝ) ^ 2) / 3) ≤ (nd.cN : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr hc_le; push_cast at this; linarith
    have hb_qR : (((3 / 2 : ℝ) ^ 2 + (nd.T : ℝ) ^ 2) / 3) * (62 / 100 : ℝ) ≤ (nd.bN : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr hb_le; push_cast at this; linarith
    refine h1.trans ?_
    have hsplit : ((3 / 2 : ℝ) ^ 2 + (nd.T : ℝ) ^ 2) / 3 * (Real.log (f : ℝ) + Real.log (4 + |t|) + 62 / 100) =
        (((3 / 2 : ℝ) ^ 2 + (nd.T : ℝ) ^ 2) / 3) * (Real.log (f : ℝ) + Real.log (4 + |t|)) +
        (((3 / 2 : ℝ) ^ 2 + (nd.T : ℝ) ^ 2) / 3) * (62 / 100) := by ring
    rw [hsplit]
    exact add_le_add (mul_le_mul_of_nonneg_right hc_qR hL_nn) hb_qR
end SwitchedLinearCheckProto
namespace SwitchedMasterGlueProto
open Real Complex Finset MeasureTheory Set Filter Topology
open BuchstabSwitchingK2.SmoothExplicitFormula BuchstabSwitchingK2.FiniteSlabs
open SwitchedContourProto
open scoped BigOperators Classical
theorem grh_to_primLine (hGRH : ChenMidRange.GRH) :
    BuchstabSwitchingK2.CitedPremises.PrimitiveDirichletLZerosOnLine :=
  fun _ _ _ hp _ h0 h1 hz => GoldbachR581.Triangular.re_eq_half_of_grh hGRH hp h0 h1 hz
theorem grh_to_riemannZeta_ne_zero (hGRH : ChenMidRange.GRH) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hne1
  have h1 := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hne1)
  rwa [DirichletCharacter.LFunction_modOne_eq] at h1
end SwitchedMasterGlueProto
