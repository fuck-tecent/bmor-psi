import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.ReduceW

/-! Section 10, block (a1): the three parts of the weighted edge operator.

* `EdgeHypW P θ₂ ι ϱ B₀`: the facts about the weighted model at `N` used by the bounds.
* `edge_setupW`: an admissible family gives `EdgeHypW` for every `test`, `ew`, and `pos`.
* `diag_boundW_mult`: the unlinked part for `ew = multW U` (multiplier compression) has norm at
  most `L^(-t)/3` for every `U`, `test`, and `pos`.
* `major_boundW`: the major linked part has norm at most `L^(-t)/3` for every `ew`, `test`,
  and `pos` (reusable in Proposition A.11 with `t` replaced by `t + d₁`).
* `RawWStmt`, `edgeU_of_rawW`: from a raw linked bound (uniform in `ew`, `pos`) to `EdgeUStmt`. -/

namespace KcSec10.MW

open ChowlaRUON ChowlaRMC Classical KcThm26.CM KcThm26.CM.GW
open KcThm26.CM.GM (GoodScale Vj_eq VV_map VV_eq prodOn_iff prodCard_iff AY_eq
  max'_map_val sdiff_map erase_map forall_fin_subsets)

noncomputable section

local instance (P : ModelParamsW) (q : P.primes) : Fact q.val.Prime := P.primeFact q

theorem a10w_R_le {ϱ L : ℝ} (hL : 1 ≤ L) (hϱ : 0 ≤ ϱ) :
    (((2 ^ ⌊ϱ * Real.log L / Real.log 2⌋₊ : ℕ) : ℝ)) ≤ L ^ ϱ := by
  have hp : 0 < L := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 ≤ ϱ * Real.log L / Real.log 2 :=
    div_nonneg (mul_nonneg hϱ (Real.log_nonneg hL)) hl2.le
  push_cast
  calc (2 : ℝ) ^ ⌊ϱ * Real.log L / Real.log 2⌋₊
      = (2 : ℝ) ^ ((⌊ϱ * Real.log L / Real.log 2⌋₊ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ (ϱ * Real.log L / Real.log 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le ht)
    _ = L ^ ϱ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hp]
      congr 1
      field_simp

theorem a10w_lam_sum_le {lam : ℕ → ℝ} {k : ℕ} (h0 : 0 ≤ lam 1)
    (h7 : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    ∀ n, 1 ≤ n → n ≤ k → ∑ i ∈ Finset.range n, lam (i + 1) ≤ 2 * lam n := by
  intro n hn hnk
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      linarith
    · have ih' := ih hpos (by omega)
      have h7' := h7 n hpos (by omega)
      have hnn : 0 ≤ lam n := by
        have hmono : ∀ j, 1 ≤ j → j ≤ n → 0 ≤ lam j := by
          intro j hj hjn
          induction j with
          | zero => omega
          | succ j ihj =>
            rcases Nat.eq_zero_or_pos j with rfl | hjp
            · simpa using h0
            · have := h7 j hjp (by omega)
              linarith [ihj hjp (by omega)]
        exact hmono n hpos le_rfl
      rw [Finset.sum_range_succ]
      linarith

theorem a10w_rpow_of_le_log {L B x : ℝ} (hL : 0 < L) (hx : B * Real.log L ≤ x) (c : ℝ)
    (hc : 0 < c) : Real.exp (-x / c) ≤ L ^ (-B / c) := by
  rw [Real.rpow_def_of_pos hL]
  apply Real.exp_le_exp.mpr
  have : -x / c ≤ -(B * Real.log L) / c := div_le_div_of_nonneg_right (by linarith) hc.le
  calc -x / c ≤ -(B * Real.log L) / c := this
    _ = Real.log L * (-B / c) := by ring

theorem a10w_two_sqrt_le {R C X : ℝ} (hR : 0 ≤ R) (hX : 0 ≤ X) (h : R * C ≤ X ^ 2 / 36) :
    2 * (Real.sqrt R * Real.sqrt C) ≤ X / 3 := by
  rw [← Real.sqrt_mul hR]
  have h1 : Real.sqrt (R * C) ≤ Real.sqrt ((X / 6) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  rw [Real.sqrt_sq (by positivity)] at h1
  linarith

/-- Diagonal compression by a predicate does not increase `OpBound`. -/
theorem opBound_compress {α : Type*} (S : Finset α) (K : α → α → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hK : OpBound S K B) (P : α → Prop) :
    OpBound S (fun u v => (if P u ∧ P v then (1 : ℂ) else 0) * K u v) B := by
  intro g₁ g₂
  let g₁' : α → ℂ := fun u => if P u then g₁ u else 0
  let g₂' : α → ℂ := fun v => if P v then g₂ v else 0
  have heq :
      (∑ u ∈ S, ∑ v ∈ S, star (g₁ u) * g₂ v *
        ((if P u ∧ P v then (1 : ℂ) else 0) * K u v)) =
      ∑ u ∈ S, ∑ v ∈ S, star (g₁' u) * g₂' v * K u v := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [g₁', g₂']
    by_cases hu : P u <;> by_cases hv : P v <;> simp [hu, hv]
  rw [heq]
  have h1 : ∑ u ∈ S, ‖g₁' u‖ ^ 2 ≤ ∑ u ∈ S, ‖g₁ u‖ ^ 2 := by
    refine Finset.sum_le_sum fun u _ => ?_
    simp only [g₁']
    split_ifs
    · exact le_rfl
    · simp
  have h2 : ∑ v ∈ S, ‖g₂' v‖ ^ 2 ≤ ∑ v ∈ S, ‖g₂ v‖ ^ 2 := by
    refine Finset.sum_le_sum fun v _ => ?_
    simp only [g₂']
    split_ifs
    · exact le_rfl
    · simp
  refine (hK g₁' g₂').trans ?_
  have hs1 := Real.sqrt_le_sqrt h1
  have hs2 := Real.sqrt_le_sqrt h2
  gcongr

/-- The facts about the weighted model at `N` used by the bounds for the parts. -/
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
    unfold GW.MomentParams.firstScale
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
    unfold GW.MomentParams.slotNumber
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

set_option maxHeartbeats 4000000 in
/-- The unlinked part for `ew = multW U` (Lemma A.5 + compression): norm at most `L^(-t)/3`,
for every `U`, `test`, and `pos`. -/
theorem diag_boundW_mult {θ₂ ι ϱ t A₀ B₀ : ℝ} (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (ht : 0 < t)
    (hA₀ : t + 1 ≤ A₀) (k : ℕ) (hBf : BfunA10 k t A₀ ≤ B₀) (η ψ : ℝ → ℝ)
    (hη : KcThm26.IsBump η) (hψ : KcThm26.IsCutoff ψ) :
    ∃ N₀ : ℕ, ∀ (lam : ℕ → ℝ) (N M₁ M₂ Y D : ℕ) (s t₀ r : ℝ)
      (test : ℤ × ℤ → ℕ → Prop) (U : Finset ℕ) (pos : ℤ × ℤ → Prop),
      N₀ ≤ N →
      let P := modelParamsW lam N k ι ϱ A₀ η ψ M₁ M₂ Y D s t₀ r test (multW U) pos
      EdgeHypW P θ₂ ι ϱ B₀ → ∀ m : ℕ,
        weightedBound P.weight (P.diagMatrix m) (Real.log (N : ℝ) ^ (-t) / 3) := by
  obtain ⟨_hηs, _hη0, hηb⟩ := hη
  obtain ⟨hψs, _hψ1, hψ0, _hψe, _hψb⟩ := hψ
  unfold BfunA10 c0of at hBf
  have hA0 : 0 < A₀ := by linarith
  obtain ⟨Cu, hCu, hun⟩ := unlinked_mainP hA0 k η hηb ψ hψs hψ0
  have hLt : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.mp (hLt.eventually
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - θ₂)).eventually_ge_atTop (30 * Cu)))
  refine ⟨Ne, ?_⟩
  intro lam N M₁ M₂ Y D s t₀ r test U pos hN P h m
  have hLC := hNe N hN
  set L := Real.log (N : ℝ) with hLdef
  have hL20 : Real.exp 20 ≤ L := h.hL
  have hLbig : (1296 : ℝ) ≤ L := le_trans KcThm26.MinRed.exp_twenty_ge hL20
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hY1 : 1 ≤ Y := h.sc.yOne
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hYlow : L ^ (B₀ - 2) ≤ (Y : ℝ) := h.hYlow
  have hlogY : Real.log (Y : ℝ) ≤ 4 * L ^ θ₂ := h.hlogY
  have hLθ1 : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1 hθ₂.le
  have hYpow : ∀ e : ℝ, 0 < e → (Y : ℝ) ^ (-e) ≤ L ^ (-(B₀ - 2) * e) := by
    intro e he
    have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hYlow
      (by linarith : -e ≤ 0)
    rw [← Real.rpow_mul hLpos.le] at h
    calc (Y : ℝ) ^ (-e) ≤ L ^ ((B₀ - 2) * -e) := h
      _ = L ^ (-(B₀ - 2) * e) := by ring_nf
  have hdiagN : Cu * (L ^ (-A₀) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1) ≤
      L ^ (-t) / 3 := by
    have h1 : L ^ (-A₀) ≤ L ^ (-t - 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : (Y : ℝ) ^ (-(1 : ℝ) / 10) ≤ L ^ (-t - 1) := by
      have := hYpow (1 / 10) (by norm_num)
      rw [show -(1 : ℝ) / 10 = -(1 / 10) by ring]
      exact this.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
    have h3 : Real.log (Y : ℝ) + 1 ≤ 5 * L ^ θ₂ := by linarith
    have hlog0 : 0 ≤ Real.log (Y : ℝ) + 1 := by
      have := Real.log_nonneg (by exact_mod_cast hY1 : (1 : ℝ) ≤ Y); linarith
    have e1 : L ^ (-t - 1) * L ^ θ₂ * L ^ (1 - θ₂) = L ^ (-t) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; ring_nf
    have hab : 0 ≤ L ^ (-t - 1) * L ^ θ₂ := by positivity
    have hy0 : 0 ≤ (Y : ℝ) ^ (-(1 : ℝ) / 10) := Real.rpow_nonneg hYpos.le _
    have hA0' : 0 ≤ L ^ (-A₀) := Real.rpow_nonneg hLpos.le _
    calc Cu * (L ^ (-A₀) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1)
        ≤ Cu * (L ^ (-t - 1) + L ^ (-t - 1)) * (5 * L ^ θ₂) := by gcongr
      _ = 10 * Cu * (L ^ (-t - 1) * L ^ θ₂) := by ring
      _ ≤ L ^ (-t) / 3 := by
        rw [← e1]
        nlinarith [mul_le_mul_of_nonneg_right hLC hab]
  have hP1 : 1 ≤ L ^ A₀ := Real.one_le_rpow hL1 hA0.le
  have hPY : 2 * L ^ A₀ ≤ (Y : ℝ) := by
    have h1 : L ^ (A₀ + 1) ≤ L ^ (B₀ - 2) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : L ^ (A₀ + 1) = L ^ A₀ * L := by rw [Real.rpow_add hLpos, Real.rpow_one]
    have h3 : 0 ≤ L ^ A₀ := by positivity
    nlinarith
  have hD1 : 1 ≤ D := h.sc.dOne
  have hs : s ∈ Set.Icc (1 : ℝ) 16 := h.sc.sRange
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := h.sc.rRange
  have hN4 : 4 ≤ N := h.hH
  have hcard : (P.Jp).card = k := h.sc.card
  have hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj lam N j := h.hv
  refine P.global_unlinked_bound m hN4 hD1 hcard h.hV (by positivity) ?_
  intro d _ hDd _ v hvg
  have hdpos : 0 < d := lt_of_lt_of_le (by omega) hDd
  have hOB0 : OpBound (WgoodP pos Y D d s r v ×ˢ KcThm26.CM.Ad lam N P.Jp Y d)
      (KcThm26.CM.unlinkKernel lam A₀ N P.Jp Y d η ψ) (L ^ (-t) / 3) := by
    have hraw : OpBound (WgoodP pos Y D d s r v ×ˢ KcThm26.CM.Ad lam N P.Jp Y d)
        (KcThm26.CM.unlinkKernel lam A₀ N P.Jp Y d η ψ)
        (Cu * (LL N ^ (-A₀) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1)) := by
      intro x y
      simpa only [KcThm26.CM.unlinkKernel, ChowlaRMC.det, Finset.sum_filter, mul_ite, mul_zero,
        mul_assoc] using
        hun lam N hN4 P.Jp hcard hv pos M₁ M₂ Y D hY1 hP1 hPY hD1 s hs t₀ r hr d hDd v hvg x y
    exact OpBound.mono hraw hdiagN
  have hcomp := opBound_compress (WgoodP pos Y D d s r v ×ˢ KcThm26.CM.Ad lam N P.Jp Y d)
    (KcThm26.CM.unlinkKernel lam A₀ N P.Jp Y d η ψ) (by positivity) hOB0 (fun p => p.2 ∈ U)
  intro g₁ g₂
  have hker : ∀ u v' : Point × ℕ,
      P.wUnlinkKernel d u v' =
        (if u.2 ∈ U ∧ v'.2 ∈ U then (1 : ℂ) else 0) *
          KcThm26.CM.unlinkKernel lam A₀ N P.Jp Y d η ψ u v' := by
    intro u v'
    unfold GW.MomentParams.wUnlinkKernel KcThm26.CM.unlinkKernel
    by_cases hcop : Nat.Coprime u.2 v'.2
    · have hgcd : Nat.gcd (u.2 * d) (v'.2 * d) = d := by
        rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
      have hu : (u.2 * d) / Nat.gcd (u.2 * d) (v'.2 * d) = u.2 := by
        rw [hgcd, Nat.mul_div_cancel _ hdpos]
      have hv' : (v'.2 * d) / Nat.gcd (u.2 * d) (v'.2 * d) = v'.2 := by
        rw [hgcd, Nat.mul_div_cancel _ hdpos]
      change ((multInd U (u.1, u.2 * d) (v'.1, v'.2 * d) : ℝ) : ℂ) * _ = _
      unfold multInd
      simp only [hu, hv']
      by_cases hU : u.2 ∈ U ∧ v'.2 ∈ U
      · rw [if_pos hU, if_pos hU, Complex.ofReal_one, one_mul, one_mul]
        rfl
      · rw [if_neg hU, if_neg hU, Complex.ofReal_zero, zero_mul, zero_mul]
    · simp [hcop]
  have hsum :
      (∑ u ∈ WgoodP pos Y D d s r v ×ˢ KcThm26.CM.Ad lam N P.Jp Y d,
        ∑ v' ∈ WgoodP pos Y D d s r v ×ˢ KcThm26.CM.Ad lam N P.Jp Y d,
          star (g₁ u) * g₂ v' * P.wUnlinkKernel d u v') =
      ∑ u ∈ WgoodP pos Y D d s r v ×ˢ KcThm26.CM.Ad lam N P.Jp Y d,
        ∑ v' ∈ WgoodP pos Y D d s r v ×ˢ KcThm26.CM.Ad lam N P.Jp Y d,
          star (g₁ u) * g₂ v' *
            ((if u.2 ∈ U ∧ v'.2 ∈ U then (1 : ℂ) else 0) *
              KcThm26.CM.unlinkKernel lam A₀ N P.Jp Y d η ψ u v') := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v' _ => ?_
    rw [hker u v']
  have hfin := hcomp g₁ g₂
  beta_reduce at hfin
  simp only [hker]
  convert hfin <;> rfl

set_option maxHeartbeats 4000000 in
/-- The major linked part (Lemma A.7): norm at most `L^(-t)/3`, for every `test`, `ew`, `pos`. -/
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
  set K1 : ℝ := 16 * 10 ^ 13 * (180 : ℝ) ^ k with hK1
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
  set Q := 16 * 10 ^ 13 * (180 : ℝ) ^ P.k * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k with hQdef
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ P.level := le_trans zero_le_one (Real.one_le_rpow hL1 hA0.le)
    positivity
  have hQ : Q ≤ K1 * L ^ (3 * A₀ + k) := by
    rw [hQdef, hK1, Real.rpow_add hLpos]
    change 16 * 10 ^ 13 * (180 : ℝ) ^ k * P.level ^ 3 * ((m : ℝ) + 1) ^ k ≤ _
    rw [hlev]
    have : 0 ≤ L ^ (3 * A₀) := by positivity
    calc 16 * 10 ^ 13 * (180 : ℝ) ^ k * L ^ (3 * A₀) * ((m : ℝ) + 1) ^ k
        ≤ 16 * 10 ^ 13 * (180 : ℝ) ^ k * L ^ (3 * A₀) * L ^ (k : ℝ) := by gcongr
      _ = _ := by ring
  have hmsv : P.majorSaving ≤ 3 * L ^ (-(B₀ - 2) * (1 / 5)) := by
    unfold GW.MomentParams.majorSaving
    have he := a10w_rpow_of_le_log hLpos hfsB 1 one_pos
    rw [div_one, div_one] at he
    have h1 : L ^ (-B₀) ≤ L ^ (-(B₀ - 2) * (1 / 5)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : (Y : ℝ) ^ (-(1 : ℝ) / 5) ≤ L ^ (-(B₀ - 2) * (1 / 5)) := by
      rw [show -(1 : ℝ) / 5 = -(1 / 5) by ring]
      exact hYpow (1 / 5) (by norm_num)
    have h2' : (P.Y : ℝ) ^ (-(1 : ℝ) / 5) ≤ L ^ (-(B₀ - 2) * (1 / 5)) := h2
    linarith
  have hms0 : 0 ≤ P.majorSaving := by unfold GW.MomentParams.majorSaving; positivity
  have hP : 1 ≤ P.level := Real.one_le_rpow hL1 hA0.le
  have hmj := P.off_schur (major_symmetry hψe P.level Y) m hN4 (R := Q * P.majorSaving) (C := Q)
    (mul_nonneg hQ0 hms0) hQ0
    (fun x => P.major_rows m x hN4 h.sc hηb hψb h.hYH hP h.hv Finset.Nonempty _ hms0
      (Or.inr ⟨fun _ h => h, le_rfl⟩)) (fun x => by
      have hall := P.major_rows m x hN4 h.sc hηb hψb h.hYH hP h.hv
        (fun _ => True) 1 zero_le_one (Or.inl le_rfl)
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

/-- The bound for the raw linked part, uniform in `ew` and `pos`. -/
def RawWStmt (g₁ g₂ : ℝ) (kcond : ℝ → ℝ → ℕ → ℝ → Prop) (Bfun : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ →
    ϱ < 1 - θ₂ →
    ∀ F t A₀ : ℝ, 0 < F → F < t → t + 1 ≤ A₀ → ∀ k : ℕ, 1 ≤ k → kcond ι ϱ k t →
    ∀ η ψ : ℝ → ℝ, KcThm26.IsBump η → KcThm26.IsCutoff ψ →
    ∀ B₀ : ℝ, 2 ≤ B₀ → Bfun k t A₀ ≤ B₀ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B₀ θ₂ →
    ∀ M₁ M₂ Y D : ℕ, ∀ s t₀ r : ℝ, ∀ (ew : EdgeW) (pos : ℤ × ℤ → Prop),
      let P := modelParamsW lam N k ι ϱ A₀ η ψ M₁ M₂ Y D s t₀ r
        (g1TestW lam N k Y D g₁ g₂ r) ew pos
      EdgeHypW P θ₂ ι ϱ B₀ →
      weightedBound P.weight (P.offMatrix (rawKernel P.ψ P.Y) (k * (2 * P.R)))
        (Real.log (N : ℝ) ^ (-t) / 3)

set_option maxHeartbeats 4000000 in
/-- The weighted raw bound gives `EdgeUStmt` (with `diag_boundW_mult`, `major_boundW`,
`edge_setupW`). -/
theorem edgeU_of_rawW {g₁ g₂ : ℝ} {kcond : ℝ → ℝ → ℕ → ℝ → Prop} {Bfun : ℕ → ℝ → ℝ → ℝ}
    (hBf : ∀ k t A₀, BfunA10 k t A₀ ≤ Bfun k t A₀) (hR : RawWStmt g₁ g₂ kcond Bfun) :
    EdgeUStmt g₁ g₂ kcond Bfun := by
  intro θ₂ ζ ι ϱ hθ₂ hθ₂' hθζ hζ hι hιϱ hϱ F t A₀ hF0 hFt hA₀ k hk hkc η ψ hη hψ B₀ hB₀ hBf'
    δ _ _
  have hB : BfunA10 k t A₀ ≤ B₀ := (hBf k t A₀).trans hBf'
  have ht : 0 < t := by linarith
  obtain ⟨N₁, h₁⟩ := hR θ₂ ζ ι ϱ hθ₂ hθ₂' hθζ hζ hι hιϱ hϱ F t A₀ hF0 hFt hA₀ k hk hkc η ψ hη hψ
    B₀ hB₀ hBf'
  obtain ⟨N₂, h₂⟩ := diag_boundW_mult (ι := ι) (ϱ := ϱ) hθ₂ hθ₂' ht hA₀ k hB η ψ hη hψ
  obtain ⟨N₃, h₃⟩ := major_boundW (θ₂ := θ₂) (ι := ι) (by linarith : 0 < ϱ) (by linarith) ht hA₀
    k hB η ψ hη hψ
  obtain ⟨N₄, h₄⟩ := edge_setupW hθ₂ hθ₂' hι (by linarith : 0 < ϱ) hB₀ k hk
  refine ⟨max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro N hN lam hF M₁ M₂ Y D _ _ _ hY1 _ hAYne hD1 _ _ s hs t₀ ht₀ r hr U pos P
  have hN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN₄ : N₄ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hE := h₄ N hN₄ lam hF A₀ η ψ M₁ M₂ Y D hY1 hAYne hD1 s hs t₀ ht₀ r hr
    (g1TestW lam N k Y D g₁ g₂ r) (multW U) pos
  have hd := h₂ lam N M₁ M₂ Y D s t₀ r (g1TestW lam N k Y D g₁ g₂ r) U pos hN₂ hE (k * (2 * P.R))
  have hm := h₃ lam N M₁ M₂ Y D s t₀ r (g1TestW lam N k Y D g₁ g₂ r) (multW U) pos hN₃ hE
  have hr' := h₁ N hN₁ lam hF M₁ M₂ Y D s t₀ r (multW U) pos hE
  have hfull := edge_norm_of_partsW P (k * (2 * P.R)) hd hr' hm
  exact P.weighted_bound_mono _ hfull (by linarith)

end

end KcSec10.MW
