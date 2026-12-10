import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.DigitSetIntrinsicSquareRoot
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Archive.SqCount
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Archive.VmPart2
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Archive.NpsA

/- From KcDeviationWindowPowerManyPairs.NpsB by caciniep, revision 9b400f1bb. -/

namespace KcNPS

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase primeSum kernel unitMean coefficient)

theorem supD_phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

theorem supD_unitMean_norm (q a : ℕ) (hq : 1 ≤ q) : ‖unitMean q a‖ ≤ 1 := by
  unfold unitMean
  have hcard : ((Finset.range q).filter (fun r => Nat.Coprime r q)).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext r
    simp [Nat.coprime_comm]
  have htot : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  rw [norm_div, Complex.norm_natCast, div_le_one htot]
  calc _ ≤ ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ‖phase ((r : ℝ) * ((a : ℝ) / q))‖ := norm_sum_le _ _
    _ = (q.totient : ℝ) := by simp [supD_phase_norm, hcard]

theorem supD_unique (Q : ℕ) (τ β : ℝ) (hsep : 2 * τ * (Q : ℝ) ^ 2 < 1) (q a q' a' : ℕ)
    (hq : q ∈ Finset.Icc 1 Q) (ha : a ∈ (Finset.range q).filter (fun a => a.Coprime q))
    (hq' : q' ∈ Finset.Icc 1 Q) (ha' : a' ∈ (Finset.range q').filter (fun a => a.Coprime q'))
    (h1 : dZ (β - (a : ℝ) / q) ≤ τ) (h2 : dZ (β - (a' : ℝ) / q') ≤ τ) : q = q' ∧ a = a' := by
  obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
  obtain ⟨hq1', hqQ'⟩ := Finset.mem_Icc.mp hq'
  have hal := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  have hac := (Finset.mem_filter.mp ha).2
  have hal' := Finset.mem_range.mp (Finset.mem_filter.mp ha').1
  have hac' := (Finset.mem_filter.mp ha').2
  unfold dZ at h1 h2
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqp' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  have hqQr : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hqQr' : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
  set m : ℤ := round (β - (a' : ℝ) / q') - round (β - (a : ℝ) / q) with hm
  set z : ℤ := (a : ℤ) * q' - (a' : ℤ) * q - m * q * q' with hz
  have hτ0 : 0 ≤ τ := le_trans (abs_nonneg _) h1
  have hzlt : |(z : ℝ)| < 1 := by
    have e : (z : ℝ) = (q : ℝ) * q' * (((β - (a' : ℝ) / q') - round (β - (a' : ℝ) / q')) -
        ((β - (a : ℝ) / q) - round (β - (a : ℝ) / q))) := by
      rw [hz, hm]
      push_cast
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    have hd : |((β - (a' : ℝ) / q') - round (β - (a' : ℝ) / q')) -
        ((β - (a : ℝ) / q) - round (β - (a : ℝ) / q))| ≤ 2 * τ := by
      calc _ ≤ _ := abs_sub _ _
        _ ≤ τ + τ := add_le_add h2 h1
        _ = 2 * τ := by ring
    have hqq : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul hqQr hqQr' hqp'.le (by linarith)
    calc _ ≤ (q : ℝ) * q' * (2 * τ) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ (Q : ℝ) ^ 2 * (2 * τ) := mul_le_mul_of_nonneg_right hqq (by positivity)
      _ < 1 := by linarith
  have hz0 : z = 0 := by
    have : |z| < 1 := by exact_mod_cast hzlt
    exact Int.abs_lt_one_iff.mp this
  have hd1 : (q : ℤ) ∣ ((q' * a : ℕ) : ℤ) := ⟨(a' : ℤ) + m * q', by push_cast; linarith⟩
  have hd2 : (q' : ℤ) ∣ ((q * a' : ℕ) : ℤ) := ⟨(a : ℤ) - m * q, by push_cast; linarith⟩
  have hd1' : q ∣ q' * a := Int.natCast_dvd_natCast.mp hd1
  have hd2' : q' ∣ q * a' := Int.natCast_dvd_natCast.mp hd2
  have hqq' : q = q' := Nat.dvd_antisymm (Nat.Coprime.dvd_of_dvd_mul_right hac.symm hd1')
    (Nat.Coprime.dvd_of_dvd_mul_right hac'.symm hd2')
  refine ⟨hqq', ?_⟩
  subst hqq'
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have e2 : ((a : ℤ) - a' - m * q) * q = 0 := by rw [← hz0, hz]; ring
  have e3 : (a : ℤ) - a' = m * q := by
    have := (mul_eq_zero.mp e2).resolve_right hq0
    linarith
  have hal2 : (a : ℤ) < q := by exact_mod_cast hal
  have hal2' : (a' : ℤ) < q := by exact_mod_cast hal'
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have ha0' : (0 : ℤ) ≤ a' := by positivity
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with h | h | h
    · have : m * q ≤ -q := by nlinarith
      linarith
    · exact h
    · have : (q : ℤ) ≤ m * q := by nlinarith
      linarith
  rw [hm0] at e3
  have : (a : ℤ) = a' := by linarith
  exact_mod_cast this

theorem supD_arc (Q : ℕ) (τ β B : ℝ) (f : ℝ → ℂ) (hsep : 2 * τ * (Q : ℝ) ^ 2 < 1)
    (hB : ∀ x, ‖f x‖ ≤ B) : ‖arcSum Q τ β f‖ ≤ B ∧ (arcSum Q τ β f ≠ 0 → onArcs Q τ β) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  by_cases hon : onArcs Q τ β
  · refine ⟨?_, fun _ => hon⟩
    obtain ⟨q, hq, a, ha, hd⟩ := hon
    have hsum : arcSum Q τ β f = unitMean q a * f (β - (a : ℝ) / q) := by
      unfold arcSum
      rw [Finset.sum_eq_single_of_mem q hq]
      · rw [Finset.sum_eq_single_of_mem a ha]
        · rw [ite_eq_left hd]
        · intro b hb hba
          rw [ite_eq_right]
          intro hd'
          exact hba (supD_unique Q τ β hsep q a q b hq ha hq hb hd hd').2.symm
      · intro q' hq' hqq
        apply Finset.sum_eq_zero
        intro b hb
        rw [ite_eq_right]
        intro hd'
        exact hqq (supD_unique Q τ β hsep q a q' b hq ha hq' hb hd hd').1.symm
    rw [hsum, norm_mul]
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    calc _ ≤ 1 * B := mul_le_mul (supD_unitMean_norm q a hq1) (hB _) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  · have hz : arcSum Q τ β f = 0 := by
      unfold arcSum
      apply Finset.sum_eq_zero
      intro q hq
      apply Finset.sum_eq_zero
      intro a ha
      rw [ite_eq_right]
      intro hd
      exact hon ⟨q, hq, a, ha, hd⟩
    exact ⟨by rw [hz, norm_zero]; exact hB0, fun h => absurd hz h⟩

theorem l1_dZ_measurable : Measurable dZ := by
  unfold dZ
  have hr : Measurable (fun x : ℝ => ((round x : ℤ) : ℝ)) := by
    have : (fun x : ℝ => ((round x : ℤ) : ℝ)) = fun x => ((Int.floor (x + 1/2) : ℤ) : ℝ) := by
      funext x; rw [round_eq]
    rw [this]
    exact measurable_from_top.comp ((Int.measurable_floor).comp (measurable_id.add_const _))
  exact (measurable_id.sub hr).abs

theorem l1_conj_phase (x : ℝ) : (starRingEnd ℂ) (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem l1_arcSum_meas (Q : ℕ) (τ : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (g : ℝ → ℝ)
    (hg : Measurable g) : Measurable (fun α => arcSum Q τ (g α) f) := by
  unfold arcSum
  refine Finset.measurable_sum _ fun q _ => Finset.measurable_sum _ fun a _ => ?_
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le (l1_dZ_measurable.comp (hg.sub measurable_const)) measurable_const
  · exact measurable_const.mul (hf.measurable.comp (hg.sub measurable_const))

theorem energy_phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem energy_norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem energy_conj_phase (x : ℝ) : (starRingEnd ℂ) (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem energy_phase_int (N : ℤ) (y : ℝ) : phase (y + (N : ℝ)) = phase y := by
  rw [energy_phase_add]
  have h : phase (N : ℝ) = 1 := by
    unfold phase
    rw [show (((2 * Real.pi * (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      (N : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I N
  rw [h, mul_one]

theorem energy_norm_K (M d : ℕ) (B : Finset ℕ) (hB : ∀ r ∈ B, 2 * r ^ d ≤ M) (α : ℝ) :
    ‖Kfun M d B α‖ = ‖∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * (2 * α))‖ := by
  have hK : Kfun M d B α = phase (-((M : ℝ) * α)) *
      (starRingEnd ℂ) (∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * (2 * α))) := by
    unfold Kfun
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [energy_conj_phase, ← energy_phase_add, Nat.cast_sub (hB r hr)]
    congr 1
    push_cast
    ring
  rw [hK, norm_mul, energy_norm_phase, one_mul, Complex.norm_conj]

theorem energy_periodic (f : ℝ → ℝ) (hf : Continuous f) (hp : Function.Periodic f 1) :
    (∫ α in (0:ℝ)..1, f (2 * α)) = ∫ α in (0:ℝ)..1, f α := by
  rw [intervalIntegral.integral_comp_mul_left f (by norm_num : (2:ℝ) ≠ 0),
    show (2:ℝ) * 0 = 0 by norm_num, show (2:ℝ) * 1 = 2 by norm_num]
  have h1 : (∫ x in (0:ℝ)..2, f x) = (∫ x in (0:ℝ)..1, f x) + ∫ x in (1:ℝ)..2, f x :=
    (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  have h2 : (∫ x in (1:ℝ)..2, f x) = ∫ x in (0:ℝ)..1, f x := by
    have := hp.intervalIntegral_add_eq 1 0
    rw [show (1:ℝ) + 1 = 2 by norm_num, zero_add] at this
    exact this
  rw [h1, h2, smul_eq_mul]
  ring

theorem energy_g_cont (d p : ℕ) (B : Finset ℕ) :
    Continuous (fun β : ℝ => ‖∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * β)‖ ^ p) := by
  unfold phase
  fun_prop

theorem energy_g_per (d p : ℕ) (B : Finset ℕ) :
    Function.Periodic (fun β : ℝ => ‖∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * β)‖ ^ p) 1 := by
  intro β
  simp only
  congr 2
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [show -((r ^ d : ℕ) : ℝ) * (β + 1) =
      -((r ^ d : ℕ) : ℝ) * β + (((-((r ^ d : ℕ) : ℤ)) : ℤ) : ℝ) by push_cast; ring]
  exact energy_phase_int _ _

theorem energy_reduce (M d p : ℕ) (B : Finset ℕ) (hB : ∀ r ∈ B, 2 * r ^ d ≤ M) :
    (∫ α in (0:ℝ)..1, ‖Kfun M d B α‖ ^ p) =
      ∫ β in (0:ℝ)..1, ‖∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * β)‖ ^ p := by
  simp_rw [energy_norm_K M d B hB]
  exact energy_periodic _ (energy_g_cont d p B) (energy_g_per d p B)

theorem energy_moment (d : ℕ) (hd : 0 < d) (B : Finset ℕ) (p : ℕ) :
    PrimePowerShift.moment B d p =
      ∫ β in (0:ℝ)..1, ‖∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * β)‖ ^ p := by
  unfold PrimePowerShift.moment PrimePowerShift.shifts
  refine intervalIntegral.integral_congr (fun β _ => ?_)
  rw [Finset.sum_image (fun x _ y _ h =>
    Nat.pow_left_injective hd.ne' (Int.ofNat_inj.mp (neg_inj.mp h)))]
  congr 2
  refine Finset.sum_congr rfl (fun r _ => ?_)
  unfold phase
  congr 1
  push_cast
  ring

theorem energy_triv (d p m : ℕ) (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 m) :
    (∫ β in (0:ℝ)..1, ‖∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * β)‖ ^ p) ≤ (m : ℝ) ^ p := by
  have hc : (B.card : ℝ) ≤ m := by
    have h := Finset.card_le_card hB
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hs : ∀ β : ℝ, ‖∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * β)‖ ≤ (m : ℝ) := by
    intro β
    refine (norm_sum_le _ _).trans ?_
    have he : ∑ r ∈ B, ‖phase (-((r ^ d : ℕ) : ℝ) * β)‖ = (B.card : ℝ) := by
      rw [Finset.sum_congr rfl (fun r _ => energy_norm_phase _), Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [he]
    exact hc
  have hpt : ∀ β ∈ Set.uIoc (0:ℝ) 1,
      ‖‖∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * β)‖ ^ p‖ ≤ (m : ℝ) ^ p := by
    intro β _
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hs β) p
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have h3 : (m : ℝ) ^ p * |(1:ℝ) - 0| = (m : ℝ) ^ p := by
    rw [sub_zero, abs_one, mul_one]
  rw [h3] at h2
  exact (Real.le_norm_self _).trans h2

theorem energy_half (d : ℕ) (hd : 3 ≤ d) : d ≤ 2 * PrimePowerShift.half d := by
  unfold PrimePowerShift.half
  split_ifs
  · omega
  · omega
  · have : 2 * d ≤ d * (d + 1) := by nlinarith
    omega

theorem energy_two_int (M : ℕ) (B : Finset ℕ) (hB : ∀ r ∈ B, 2 * r ^ 2 ≤ M) :
    (∫ α in (0:ℝ)..1, ‖Kfun M 2 B α‖ ^ (2 * 2)) ≤
      (KcSq.addEnergy (B.image (fun x : ℕ => 2 * x ^ 2)) : ℝ) := by
  set T := B.image (fun x : ℕ => 2 * x ^ 2) with hT
  have hinj : ∀ x ∈ B, ∀ y ∈ B, 2 * x ^ 2 = 2 * y ^ 2 → x = y := fun x _ y _ h =>
    Nat.pow_left_injective (by norm_num : (2:ℕ) ≠ 0) (Nat.eq_of_mul_eq_mul_left (by norm_num) h)
  have hpt : ∀ α : ℝ, ‖Kfun M 2 B α‖ ^ (2 * 2) =
      (fun t : AddCircle (1:ℝ) => ‖KcSq.kPoly T (fun _ => (1:ℂ)) t‖ ^ 4) (α : AddCircle (1:ℝ)) := by
    intro α
    show _ = ‖KcSq.kPoly T (fun _ => (1:ℂ)) (α : AddCircle (1:ℝ))‖ ^ 4
    rw [energy_norm_K M 2 B hB α]
    unfold KcSq.kPoly
    rw [hT, Finset.sum_image hinj]
    show _ ^ 4 = _
    congr 2
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [one_mul, fourier_coe_apply]
    unfold phase
    congr 1
    push_cast
    ring
  have hI : (∫ α in (0:ℝ)..1, ‖Kfun M 2 B α‖ ^ (2 * 2)) =
      ∫ t, ‖KcSq.kPoly T (fun _ => (1:ℂ)) t‖ ^ 4 ∂AddCircle.haarAddCircle := by
    rw [intervalIntegral.integral_congr (g := fun α : ℝ =>
      (fun t : AddCircle (1:ℝ) => ‖KcSq.kPoly T (fun _ => (1:ℂ)) t‖ ^ 4) (α : AddCircle (1:ℝ)))
      (fun α _ => hpt α)]
    have := AddCircle.intervalIntegral_preimage (1:ℝ) 0
      (fun t : AddCircle (1:ℝ) => ‖KcSq.kPoly T (fun _ => (1:ℂ)) t‖ ^ 4)
    rw [zero_add] at this
    rw [this, AddCircle.volume_eq_smul_haarAddCircle, MeasureTheory.integral_smul_measure]
    simp
  rw [hI]
  exact KcSq.kPoly_fourth_moment T _ (fun _ _ => by simp)

/-- Moment bound for the dual polynomial (Hua / Vinogradov for d at least 3, squares for d = 2). -/
theorem energyK : ∀ d : ℕ, 2 ≤ d → ∃ j : ℕ, 1 ≤ j ∧ ∀ u : ℝ, 0 < u → ∃ C : ℝ, 0 < C ∧
    ∀ (M m : ℕ) (B : Finset ℕ), B ⊆ Finset.Icc 1 m → (∀ r ∈ B, 2 * r ^ d ≤ M) →
      (∫ α in (0:ℝ)..1, ‖Kfun M d B α‖ ^ (2 * j)) ≤
        C * ((m : ℝ) + 1) ^ ((2 * j : ℝ) - d + u) := by
  intro d hd
  rcases Nat.lt_or_ge d 3 with hd3 | hd3
  · obtain rfl : d = 2 := by omega
    refine ⟨2, by norm_num, fun u hu => ?_⟩
    obtain ⟨C0, hC0, HE⟩ := KcSq.square_energy_bound hu
    refine ⟨C0, hC0, ?_⟩
    intro M m B hBm hB
    have hB' : B ⊆ Finset.Icc 1 (m + 1) := hBm.trans (Finset.Icc_subset_Icc le_rfl (by omega))
    have hE := HE (m + 1) B (by omega) hB'
    have hc : (B.card : ℝ) ≤ (m : ℝ) + 1 := by
      have := Finset.card_le_card hBm
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this
      have : (B.card : ℝ) ≤ m := by exact_mod_cast this
      linarith
    have hc2 : (B.card : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hc 2
    have h0 : 0 ≤ C0 * ((m : ℝ) + 1) ^ u := by positivity
    push_cast at hE
    calc (∫ α in (0:ℝ)..1, ‖Kfun M 2 B α‖ ^ (2 * 2))
        ≤ C0 * ((m : ℝ) + 1) ^ u * (B.card : ℝ) ^ 2 := (energy_two_int M B hB).trans hE
      _ ≤ C0 * ((m : ℝ) + 1) ^ u * ((m : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hc2 h0
      _ = C0 * (((m : ℝ) + 1) ^ u * ((m : ℝ) + 1) ^ ((2:ℕ) : ℝ)) := by
          rw [Real.rpow_natCast]
          ring
      _ = _ := by
          rw [← Real.rpow_add (by positivity)]
          congr 2
          push_cast
          ring
  · have hdj := energy_half d hd3
    refine ⟨PrimePowerShift.half d, by omega, fun u hu => ?_⟩
    obtain ⟨C, hC, hev⟩ := PrimePowerVM.all_moment_bounds PrimePowerVM.critical_all d hd3 u hu
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hev
    refine ⟨C + (N0 : ℝ) ^ (2 * PrimePowerShift.half d), by positivity, ?_⟩
    intro M m B hBm hB
    rw [energy_reduce M d (2 * PrimePowerShift.half d) B hB]
    have he : 0 ≤ (2 * (PrimePowerShift.half d : ℝ)) - d + u := by
      have : (d : ℝ) ≤ 2 * (PrimePowerShift.half d : ℝ) := by exact_mod_cast hdj
      linarith
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
      have := (Nat.cast_nonneg m : (0:ℝ) ≤ m)
      linarith
    have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ ((2 * (PrimePowerShift.half d : ℝ)) - d + u) :=
      Real.one_le_rpow hm1 he
    have hNp : 0 ≤ (N0 : ℝ) ^ (2 * PrimePowerShift.half d) := by positivity
    by_cases hm : N0 ≤ m
    · have hmo := hN0 m hm B hBm
      rw [energy_moment d (by omega) B] at hmo
      have hmono : (m : ℝ) ^ (((2 * PrimePowerShift.half d : ℕ) : ℝ) - d + u) ≤
          ((m : ℝ) + 1) ^ ((2 * (PrimePowerShift.half d : ℝ)) - d + u) := by
        rw [show (((2 * PrimePowerShift.half d : ℕ) : ℝ) - d + u) =
          (2 * (PrimePowerShift.half d : ℝ)) - d + u by push_cast; ring]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) he
      calc _ ≤ C * (m : ℝ) ^ (((2 * PrimePowerShift.half d : ℕ) : ℝ) - d + u) := hmo
        _ ≤ C * ((m : ℝ) + 1) ^ ((2 * (PrimePowerShift.half d : ℝ)) - d + u) :=
          mul_le_mul_of_nonneg_left hmono hC.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · have ht := energy_triv d (2 * PrimePowerShift.half d) m B hBm
      have hN : (m : ℝ) ^ (2 * PrimePowerShift.half d) ≤ (N0 : ℝ) ^ (2 * PrimePowerShift.half d) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : m ≤ N0)) _
      calc _ ≤ (N0 : ℝ) ^ (2 * PrimePowerShift.half d) := ht.trans hN
        _ ≤ (C + (N0 : ℝ) ^ (2 * PrimePowerShift.half d)) * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

end KcNPS
