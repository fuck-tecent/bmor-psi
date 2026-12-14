import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Wide.Base
namespace KcShift95.Wide
open ChowlaRUON ChowlaRMC Classical KcThm26.CM KcThm26.CM.K95W KcSec10 KcSec10.MW
noncomputable section
local instance (P : ModelParamsW) (q : P.primes) : Fact q.val.Prime := P.primeFact q
set_option maxHeartbeats 4000000 in
theorem major_boundW {θ₂ ι ϱ t A₀ B₀ : ℝ} (hϱ0 : 0 < ϱ) (hϱ1 : ϱ < 1) (ht : 0 < t)
    (hA₀ : t + 1 ≤ A₀) (k : ℕ) (hBf : BfunA10 k t A₀ ≤ B₀) (η ψ : ℝ → ℝ)
    (hη : KcThm26.IsBump η) (hψ : KcThm26.IsCutoff ψ) :
    ∃ N₀ : ℕ, ∀ (lam : ℕ → ℝ) (N M₁ M₂ Y D : ℕ) (s t₀ r : ℝ)
      (test : ℤ × ℤ → ℕ → Prop) (ew : EdgeW) (pos : ℤ × ℤ → Prop),
      N₀ ≤ N →
      let P := modelParamsW lam N k ι ϱ A₀ η ψ M₁ M₂ Y D s t₀ r test ew pos
      EdgeHypW P θ₂ ι ϱ B₀ →
        weightedBound P.weight (P.offMatrix (majorKernel P.ψ P.level P.Y) (k * (2 * P.R)))
          (Real.log (N : ℝ) ^ (-t) / 3) := by
  obtain ⟨_hηs, _hη0, hηb⟩ := hη
  obtain ⟨_hψs, _hψ1, _hψ0, hψe, hψb⟩ := hψ
  unfold BfunA10 c0of at hBf
  have hA0 : 0 < A₀ := by linarith
  set K1 : ℝ := 16 * 10 ^ 14 * (180 : ℝ) ^ k with hK1
  have hLt : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ x : ℝ in Filter.atTop, 2 * (k : ℝ) + 1 ≤ x ^ (1 - ϱ) ∧ 108 * K1 ^ 2 ≤ x :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - ϱ)).eventually_ge_atTop _).and
      (Filter.eventually_ge_atTop _)
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.mp (hLt.eventually hev)
  refine ⟨Ne, ?_⟩
  intro lam N M₁ M₂ Y D s t₀ r test ew pos hN P h
  obtain ⟨hLϱ, hLK⟩ := hNe N hN
  set L := Real.log (N : ℝ) with hLdef
  have hL20 : Real.exp 20 ≤ L := h.hL
  have hLbig : (1296 : ℝ) ≤ L := le_trans KcThm26.MinRed.exp_twenty_ge hL20
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hY1 : 1 ≤ Y := h.sc.yOne
  have hYlow : L ^ (B₀ - 2) ≤ (Y : ℝ) := h.hYlow
  have hYpow : ∀ e : ℝ, 0 < e → (Y : ℝ) ^ (-e) ≤ L ^ (-(B₀ - 2) * e) := by
    intro e he
    have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hYlow
      (by linarith : -e ≤ 0)
    rw [← Real.rpow_mul hLpos.le] at h
    calc (Y : ℝ) ^ (-e) ≤ L ^ ((B₀ - 2) * -e) := h
      _ = L ^ (-(B₀ - 2) * e) := by ring_nf
  have hfsB : B₀ * Real.log L ≤ P.firstScale := h.hfs
  have hN4 : 4 ≤ N := h.hH
  have hLt0 : 0 ≤ L ^ (-t) := Real.rpow_nonneg hLpos.le _
  let m := k * (2 * P.R)
  have hRle : (P.R : ℝ) ≤ L ^ ϱ := h.hR
  have hLϱ1 : 1 ≤ L ^ ϱ := Real.one_le_rpow hL1 hϱ0.le
  have hϱsplit : L ^ (1 - ϱ) * L ^ ϱ = L := by
    rw [← Real.rpow_add hLpos]; simp
  have hm : (m : ℝ) ≤ 2 * k * L ^ ϱ := by
    show ((k * (2 * P.R) : ℕ) : ℝ) ≤ _
    push_cast
    nlinarith
  have hm1 : (m : ℝ) + 1 ≤ L := by
    have : (2 * (k : ℝ) + 1) * L ^ ϱ ≤ L ^ (1 - ϱ) * L ^ ϱ := by gcongr
    nlinarith
  have hpowm : ((m : ℝ) + 1) ^ k ≤ L ^ (k : ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hm1 k
  have hsqt : (L ^ (-t)) ^ 2 = L ^ (-2 * t) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; ring_nf
  have hlev : P.level ^ 3 = L ^ (3 * A₀) := by
    change (L ^ A₀) ^ 3 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    push_cast
    rw [mul_comm]
  set Q := 16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k with hQdef
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ P.level := le_trans zero_le_one (Real.one_le_rpow hL1 hA0.le)
    positivity
  have hQ : Q ≤ K1 * L ^ (3 * A₀ + k) := by
    rw [hQdef, hK1, Real.rpow_add hLpos]
    change 16 * 10 ^ 14 * (180 : ℝ) ^ k * P.level ^ 3 * ((m : ℝ) + 1) ^ k ≤ _
    rw [hlev]
    have : 0 ≤ L ^ (3 * A₀) := by positivity
    calc 16 * 10 ^ 14 * (180 : ℝ) ^ k * L ^ (3 * A₀) * ((m : ℝ) + 1) ^ k
        ≤ 16 * 10 ^ 14 * (180 : ℝ) ^ k * L ^ (3 * A₀) * L ^ (k : ℝ) := by gcongr
      _ = _ := by ring
  have hmsv : P.majorSaving ≤ 3 * L ^ (-(B₀ - 2) * (1 / 5)) := by
    unfold K95W.MomentParams.majorSaving
    have he := a10w_rpow_of_le_log hLpos hfsB 1 one_pos
    rw [div_one, div_one] at he
    have h1 : L ^ (-B₀) ≤ L ^ (-(B₀ - 2) * (1 / 5)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : (Y : ℝ) ^ (-(1 : ℝ) / 5) ≤ L ^ (-(B₀ - 2) * (1 / 5)) := by
      rw [show -(1 : ℝ) / 5 = -(1 / 5) by ring]
      exact hYpow (1 / 5) (by norm_num)
    have h2' : (P.Y : ℝ) ^ (-(1 : ℝ) / 5) ≤ L ^ (-(B₀ - 2) * (1 / 5)) := h2
    linarith
  have hms0 : 0 ≤ P.majorSaving := by unfold K95W.MomentParams.majorSaving; positivity
  have hP : 1 ≤ P.level := Real.one_le_rpow hL1 hA0.le
  have hmj := P.off_schur (major_symmetry hψe P.level Y) m hN4 (R := Q * P.majorSaving) (C := Q)
    (mul_nonneg hQ0 hms0) hQ0
    (fun x => P.major_rows m x hN4 h.sc hηb hψb h.hYH hP h.hv Finset.Nonempty _ hms0
      (Or.inr ⟨fun _ h => h, le_rfl⟩) _hψ0) (fun x => by
      have hall := P.major_rows m x hN4 h.sc hηb hψb h.hYH hP h.hv
        (fun _ => True) 1 zero_le_one (Or.inl le_rfl) _hψ0
      rw [mul_one] at hall
      refine le_trans ?_ hall
      apply Finset.sum_le_sum
      intro y _
      split
      · exact le_rfl
      · rename_i hf
        exact (hf trivial).elim)
  refine P.weighted_bound_mono _ hmj (a10w_two_sqrt_le (mul_nonneg hQ0 hms0) hLt0 ?_)
  rw [hsqt]
  have hE : 2 * (3 * A₀ + k) + -(B₀ - 2) * (1 / 5) ≤ -2 * t - 1 := by nlinarith
  have hpow : L ^ (3 * A₀ + k) * L ^ (-(B₀ - 2) * (1 / 5)) * L ^ (3 * A₀ + k) ≤
      L ^ (-2 * t - 1) := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hsplit : L ^ (-2 * t - 1) * L = L ^ (-2 * t) := by
    rw [← Real.rpow_add_one hLpos.ne']; ring_nf
  have hq1 : 0 ≤ L ^ (3 * A₀ + k) := by positivity
  have hq2 : 0 ≤ L ^ (-(B₀ - 2) * (1 / 5)) := by positivity
  have hq3 : 0 ≤ L ^ (-2 * t - 1) := by positivity
  calc Q * P.majorSaving * Q
      ≤ (K1 * L ^ (3 * A₀ + k)) * (3 * L ^ (-(B₀ - 2) * (1 / 5))) *
          (K1 * L ^ (3 * A₀ + k)) := by gcongr
    _ = 3 * K1 ^ 2 * (L ^ (3 * A₀ + k) * L ^ (-(B₀ - 2) * (1 / 5)) * L ^ (3 * A₀ + k)) := by
        ring
    _ ≤ 3 * K1 ^ 2 * L ^ (-2 * t - 1) := by gcongr
    _ ≤ L ^ (-2 * t) / 36 := by
        rw [← hsplit]
        nlinarith [mul_le_mul_of_nonneg_left hLK hq3]


end
end KcShift95.Wide
