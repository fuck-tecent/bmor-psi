import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Wide.P3
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.PartsW
namespace KcShift95.Wide
open ChowlaRUON ChowlaRMC Classical KcThm26.CM KcThm26.CM.K95W KcSec10.MW
open KcThm26.CM.GM (GoodScale Vj_eq VV_map VV_eq prodOn_iff prodCard_iff AY_eq max'_map_val sdiff_map erase_map forall_fin_subsets)
noncomputable section
abbrev ModelParamsW := KcThm26.CM.K95W.MomentParams
def modelParamsW (lam : ℕ → ℝ) (N k : ℕ) (ι ϱ A₀ : ℝ) (η ψ : ℝ → ℝ) (M₁ M₂ Y D : ℕ)
    (s t₀ r : ℝ) (test : ℤ × ℤ → ℕ → Prop) (ew : EdgeW) (pos : ℤ × ℤ → Prop) : ModelParamsW :=
  ⟨lam, ⌊Real.log (N : ℝ) ^ ι⌋₊, 2 ^ ⌊(ϱ * Real.log (Real.log (N : ℝ)) / Real.log 2)⌋₊, A₀, k,
    η, ψ, N, Finset.range k, M₁, M₂, Y, D, s, t₀, r, (2^18 * (2 ^ ⌊(ϱ * Real.log (Real.log (N : ℝ)) / Real.log 2)⌋₊) * D * Y : ℕ), test, ew, pos⟩

local instance (P : ModelParamsW) (q : P.primes) : Fact q.val.Prime := P.primeFact q

/-- The edge operator is the sum of its three parts. -/
theorem edge_norm_of_partsW (P : ModelParamsW) (m : ℕ) {B₁ B₂ B₃ : ℝ}
    (hd : weightedBound P.weight (P.diagMatrix m) B₁)
    (hr : weightedBound P.weight (P.offMatrix (rawKernel P.ψ P.Y) m) B₂)
    (hm : weightedBound P.weight (P.offMatrix (majorKernel P.ψ P.level P.Y) m) B₃) :
    weightedBound P.weight (P.matrix m) (B₁ + B₂ + B₃) :=
  P.full_from_three m hd hr hm

/-- The moment is bounded by the `n`-th power of a bound for the edge operator. -/
theorem moment_of_edgeW (P : ModelParamsW) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k)
    (hv : 0 < VV P.lam P.H P.Jp) {B : ℝ} (hB : 0 ≤ B) (n : ℕ)
    (h : weightedBound P.weight (P.matrix (P.k * n)) B) :
    ‖P.moment n‖ ≤ B ^ n := by
  rw [P.moment_pairing hH hJ]
  have hB' := (pairing_iterate_bound (P.weight_nonneg) hB h P.boundary n).trans
    (mul_le_mul_of_nonneg_left (P.boundary_energy hH hJ hv) (pow_nonneg hB n))
  rwa [mul_one] at hB'

structure EdgeHypW (P : ModelParamsW) (θ₂ ι ϱ B₀ : ℝ) : Prop where
  hH : 4 ≤ P.H
  hk : 1 ≤ P.k
  sc : KcThm26.CM.ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r
  hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j
  hV : 0 < VV P.lam P.H P.Jp
  hL : Real.exp 20 ≤ Real.log (P.H : ℝ)
  h40 : 40 ≤ P.firstScale
  hfs : B₀ * Real.log (Real.log (P.H : ℝ)) ≤ P.firstScale
  hYlow : Real.log (P.H : ℝ) ^ (B₀ - 2) ≤ (P.Y : ℝ)
  hlogY : Real.log (P.Y : ℝ) ≤ 4 * Real.log (P.H : ℝ) ^ θ₂
  hYH : 4 * P.Y ≤ P.H
  hR : (P.R : ℝ) ≤ Real.log (P.H : ℝ) ^ ϱ
  hslot : Real.log (P.H : ℝ) ^ (ι * P.k) ≤ (P.slotNumber : ℝ)

set_option maxHeartbeats 4000000 in
/-- The bridge: an admissible family gives `EdgeHypW`, for every `test`, `ew`, and `pos`. -/
theorem edge_setupW {θ₂ ι ϱ B₀ : ℝ} (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hι : 0 < ι)
    (hϱ0 : 0 < ϱ) (hB₀ : 2 ≤ B₀) (k : ℕ) (hk : 1 ≤ k) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B₀ θ₂ →
      ∀ (A₀ : ℝ) (η ψ : ℝ → ℝ) (M₁ M₂ Y D : ℕ), 1 ≤ Y → (KcThm26.AY N k lam Y).Nonempty →
      1 ≤ D → ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ∀ (test : ℤ × ℤ → ℕ → Prop) (ew : EdgeW) (pos : ℤ × ℤ → Prop),
        EdgeHypW (modelParamsW lam N k ι ϱ A₀ η ψ M₁ M₂ Y D s t₀ r test ew pos) θ₂ ι ϱ B₀ := by
  have hLt : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 20 ≤ x ∧ 8 ≤ x ^ (1 - θ₂) :=
    (Filter.eventually_ge_atTop _).and
      ((tendsto_rpow_atTop (by linarith : 0 < 1 - θ₂)).eventually_ge_atTop _)
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.mp (hLt.eventually hev)
  refine ⟨max Ne 4, ?_⟩
  intro N hN lam hF A₀ η ψ M₁ M₂ Y D hY1 hAYne hD1 s hs t₀ ht₀ r hr test ew pos
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  have hN3 : 3 ≤ N := by omega
  obtain ⟨hL20, hLθ⟩ := hNe N (le_trans (le_max_left _ _) hN)
  set L := Real.log (N : ℝ) with hLdef
  have hB0 : 0 < B₀ := by linarith
  obtain ⟨h40, hlamk, hHsub⟩ := KcThm26.MinRed.family_large hF hB₀ hθ₂' hL20
  have hLbig : (1296 : ℝ) ≤ L := le_trans KcThm26.MinRed.exp_twenty_ge hL20
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlam1 := KcThm26.MinRed.lam_one_pos hF hB0 hN3
  have hle1 := KcThm26.MinRed.lam_one_le hF hB0 hN3
  have h7 := KcThm26.MinRed.lam_seven_le hF hB0 hN3
  have hmono := KcThm26.MinRed.lam_mono hF hB0 hN3
  have hNexp : Real.exp L = (N : ℝ) := Real.exp_log (by positivity)
  have hg : GoodScale N k lam := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hcond : ∀ i < j, 2 * lam (i + 1) ≤ lam (j + 1) := by
        intro i hi
        have h7' := h7 (i + 1) (j + 1) (by omega) (by omega) (by omega)
        have hpos := lt_of_lt_of_le hlam1 (hle1 (i + 1) (by omega) (by omega))
        linarith
      unfold sc
      exact if_pos hcond
    · rw [← hNexp]
      apply Real.exp_le_exp.mpr
      have := hmono (j + 1) k (by omega) (by omega) le_rfl
      linarith
  have hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcThm26.markSet N k lam i) (KcThm26.markSet N k lam j) :=
    fun i j hij => KcThm26.MinRed.markSet_disjoint hF hB0 hN3 hij
  have hv : ∀ j ∈ Finset.range k, (1 : ℝ) / 30 ≤ Vj lam N j := by
    intro j hj
    have hjk := Finset.mem_range.mp hj
    have h := ((KcThm26.MinRed.Vi_bounds hF hB0 hN4 h40 hlamk hHsub).1 ⟨j, hjk⟩).1
    have h2 := Vj_eq hg ⟨j, hjk⟩
    simp only at h2
    rw [h2]
    exact h
  have hVpos : 0 < VV lam N (Finset.range k) :=
    Finset.prod_pos (fun j hj => lt_of_lt_of_le (by norm_num) (hv j hj))
  let P := modelParamsW lam N k ι ϱ A₀ η ψ M₁ M₂ Y D s t₀ r test ew pos
  have hfs : lam 1 ≤ P.firstScale := by
    have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    unfold K95W.MomentParams.firstScale
    rw [dif_pos (show P.Jp.Nonempty from hne)]
    apply Finset.le_inf'
    intro j hj
    have hjk := Finset.mem_range.mp hj
    show lam 1 ≤ sc lam j
    rw [hg.1 j hjk]
    exact hle1 (j + 1) (by omega) (by omega)
  obtain ⟨a, ha⟩ := hAYne
  have haY := Finset.mem_filter.mp ha
  have haIcc := Finset.mem_Icc.mp haY.1
  obtain ⟨f, hf, hfa⟩ := (KcThm26.MinRed.inA_iff_prod hdisj a).mp haY.2
  have hfm : ∀ i : Fin k, (1 ≤ f i ∧ f i ≤ N) ∧ Nat.Prime (f i) ∧ ¬ (f i ∣ N) ∧
      Real.exp (lam ((i : ℕ) + 1)) < (f i : ℝ) ∧ (f i : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) :=
    fun i => KcThm26.MinRed.mem_markSet.mp (hf i)
  have hapos : 0 < a := by
    rw [hfa]
    exact Finset.prod_pos (fun i _ => (hfm i).2.1.pos)
  have hYlow : L ^ (B₀ - 2) ≤ (Y : ℝ) := by
    let i0 : Fin k := ⟨0, by omega⟩
    have hdvd : f i0 ∣ a := by rw [hfa]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ _)
    have hle : (f i0 : ℝ) ≤ a := by exact_mod_cast Nat.le_of_dvd hapos hdvd
    have hlt : Real.exp (lam 1) < (f i0 : ℝ) := by simpa using (hfm i0).2.2.2.1
    have hexp : L ^ B₀ ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hLpos]
      apply Real.exp_le_exp.mpr
      have := hF.1
      change B₀ * Real.log L ≤ lam 1 at this
      linarith
    have ha4 : (a : ℝ) ≤ 4 * Y := by exact_mod_cast haIcc.2
    have hsq : L ^ B₀ = L ^ (B₀ - 2) * L ^ (2 : ℝ) := by
      rw [← Real.rpow_add hLpos]; ring_nf
    have hL2 : (4 : ℝ) ≤ L ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    have hpos : 0 ≤ L ^ (B₀ - 2) := Real.rpow_nonneg hLpos.le _
    have h4 := mul_le_mul_of_nonneg_left hL2 hpos
    linarith
  have hYup : (Y : ℝ) ≤ Real.exp (4 * L ^ θ₂) := by
    have hYa : (Y : ℝ) ≤ a := by exact_mod_cast haIcc.1
    have hprod : (a : ℝ) ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) := by
      rw [hfa]
      push_cast
      exact Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => (hfm i).2.2.2.2)
    rw [← Real.exp_sum, Fin.sum_univ_eq_sum_range (fun i => 2 * lam (i + 1)), ← Finset.mul_sum]
      at hprod
    have hsum := a10w_lam_sum_le hlam1.le hF.2.2 k hk le_rfl
    have hlk : lam k ≤ L ^ θ₂ := hF.2.1
    calc (Y : ℝ) ≤ a := hYa
      _ ≤ _ := hprod
      _ ≤ Real.exp (4 * L ^ θ₂) := Real.exp_le_exp.mpr (by linarith)
  have hθsplit : L ^ (1 - θ₂) * L ^ θ₂ = L := by
    rw [← Real.rpow_add hLpos]; simp
  have hLθ1 : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1 hθ₂.le
  have hθ8 : 8 * L ^ θ₂ ≤ L := by
    calc 8 * L ^ θ₂ ≤ L ^ (1 - θ₂) * L ^ θ₂ := by gcongr
      _ = L := hθsplit
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hlogY : Real.log (Y : ℝ) ≤ 4 * L ^ θ₂ := by
    have := Real.log_le_log hYpos hYup
    rwa [Real.log_exp] at this
  have hYH : 4 * Y ≤ N := by
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h := Real.exp_one_gt_d9
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have : (4 : ℝ) * Y ≤ N := by
      calc (4 : ℝ) * Y ≤ Real.exp 2 * Real.exp (4 * L ^ θ₂) := by gcongr
        _ = Real.exp (2 + 4 * L ^ θ₂) := (Real.exp_add _ _).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
        _ = N := hNexp
    exact_mod_cast this
  have hslot : L ^ (ι * k) ≤ (P.slotNumber : ℝ) := by
    have hJ1 : L ^ ι ≤ (P.Jn : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    unfold K95W.MomentParams.slotNumber
    push_cast
    rw [Real.rpow_mul hLpos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hLpos.le _) hJ1 k
  exact
    { hH := hN4
      hk := hk
      sc := ⟨Finset.card_range k, hY1, hD1, hs, ht₀, hr⟩
      hv := hv
      hV := hVpos
      hL := hL20
      h40 := h40.trans hfs
      hfs := hF.1.trans hfs
      hYlow := hYlow
      hlogY := hlogY
      hYH := hYH
      hR := a10w_R_le hL1 hϱ0.le
      hslot := hslot }


end
end KcShift95.Wide
