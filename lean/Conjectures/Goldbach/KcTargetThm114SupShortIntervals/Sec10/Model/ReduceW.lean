import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.FrameW
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.Fork.Bridge

/-! Section 10, block (a1): from the weighted edge bound to `ModelUStmt` and `ModelStmt`.

* `modelU_of_edgeU`: `EdgeUStmt` gives `ModelUStmt` (multiplier subset `U`, positions of both signs)
  when `1/5 ≤ g₁` and `g₂ ≤ 7/10`.
* `model_of_edgeU`: setting `U = A_Y` and `pos = posOne` recovers the original `ModelStmt`
  (degeneration check: unit weight and one-sign positions agree with Appendix A.10). -/

namespace KcSec10.MW

open ChowlaRUON ChowlaRMC Classical KcThm26.CM KcThm26.CM.GW
open KcThm26.CM.GM (GoodScale Vj_eq VV_map VV_eq prodOn_iff prodCard_iff AY_eq
  max'_map_val sdiff_map erase_map forall_fin_subsets)

noncomputable section

local instance (P : ModelParamsW) (q : P.primes) : Fact q.val.Prime := P.primeFact q

/-- (G1) at `(g₁, g₂)` implies (G1) at `(1/5, 7/10)` when `1/5 ≤ g₁` and `g₂ ≤ 7/10`. -/
theorem g1_monoW {Y : ℕ} (hY : 1 ≤ Y) {g₁ g₂ : ℝ} (h1 : 1 / 5 ≤ g₁) (h2 : g₂ ≤ 7 / 10)
    (f : ℕ → ℝ) (h : ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ g₁⌋₊, (Y : ℝ) ^ (-g₂) < f l) :
    ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊, (Y : ℝ) ^ (-(7 : ℝ) / 10) < f l := by
  have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  intro l hl
  have hl' := Finset.mem_Icc.mp hl
  have hfl : ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ≤ ⌊(Y : ℝ) ^ g₁⌋₊ :=
    Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hY1 h1)
  have h' := h l (Finset.mem_Icc.mpr ⟨hl'.1, hl'.2.trans hfl⟩)
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)) h'

theorem and_iff_auxW (a b c d e : Prop) (h1 : a → c) (h2 : a ↔ e) (h3 : b ↔ d) :
    (a ∧ b) ↔ ((c ∧ d) ∧ e) := by
  tauto

/-- Bridge for the `good` predicate between `Fin k` (of `Interface`/`FrameW`) and `ModelParamsW`. -/
theorem good_bridgeW {N k Y D : ℕ} {lam : ℕ → ℝ} {g₁ g₂ r : ℝ}
    (hg : GoodScale N k lam)
    (hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcThm26.markSet N k lam i) (KcThm26.markSet N k lam j))
    (hY1 : 1 ≤ Y) (hg₁ : 1 / 5 ≤ g₁) (hg₂ : g₂ ≤ 7 / 10)
    (PP : ModelParamsW)
    (hlam : PP.lam = lam) (hH : PP.H = N) (hJp : PP.Jp = Finset.range k)
    (hY : PP.Y = Y) (hD : PP.D = D) (hr : PP.r = r)
    (u : (ℤ × ℤ) × ℕ) :
    ((∀ b ∈ u.2.divisors.filter (fun b => b ∈ KcThm26.AY N k lam Y ∧ D ≤ u.2 / b ∧ u.2 / b < 2 * D),
        ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ g₁⌋₊,
          (Y : ℝ) ^ (-g₂) < |((l : ℝ) * ((u.2 / b : ℕ) : ℝ) *
            ((-(Int.gcdB u.1.1 u.1.2 : ℝ) + r * (Int.gcdA u.1.1 u.1.2 : ℝ)) /
              ((u.1.1 : ℝ) + r * (u.1.2 : ℝ)))) -
            (round ((l : ℝ) * ((u.2 / b : ℕ) : ℝ) *
              ((-(Int.gcdB u.1.1 u.1.2 : ℝ) + r * (Int.gcdA u.1.1 u.1.2 : ℝ)) /
                ((u.1.1 : ℝ) + r * (u.1.2 : ℝ)))) : ℝ)|) ∧
      (∀ I : Finset (Fin k), ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := lam ((i_star : ℕ) + 1)
        let Z_set := (Finset.Icc 1 N).filter (fun n =>
          ∃ f : Fin k → ℕ, (∀ i ∈ I.erase i_star, f i ∈ KcThm26.markSet N k lam i) ∧
            n = ∏ i ∈ I.erase i_star, f i)
        let T_set := (Finset.Icc 1 N).filter (fun n =>
          ∃ f : Fin k → ℕ, (∀ i ∈ Finset.univ \ I, f i ∈ KcThm26.markSet N k lam i) ∧
            n = ∏ i ∈ Finset.univ \ I, f i)
        let V_out := ∏ i ∈ Finset.univ \ I, ∑ p ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (p : ℝ)
        let D_sub := (u.2.divisors.filter (fun b => b ∈ KcThm26.AY N k lam Y ∧ D ≤ u.2 / b ∧ u.2 / b < 2 * D)).image
          (fun b => u.2 / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            |((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) *
                ((-(Int.gcdB u.1.1 u.1.2 : ℝ) + r * (Int.gcdA u.1.1 u.1.2 : ℝ)) /
                  ((u.1.1 : ℝ) + r * (u.1.2 : ℝ)))) -
              (round ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) *
                ((-(Int.gcdB u.1.1 u.1.2 : ℝ) + r * (Int.gcdA u.1.1 u.1.2 : ℝ)) /
                  ((u.1.1 : ℝ) + r * (u.1.2 : ℝ)))) : ℝ)| <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))) ↔
    (PP.good u.2 (rrel PP.r u.1) ∧ g1TestW lam N k Y D g₁ g₂ r u.1 u.2) := by
  have hAY : KcThm26.AY N k lam Y = PP.active := by
    unfold GW.MomentParams.active
    rw [hlam, hH, hJp, hY]
    exact AY_eq hg hdisj Y
  have hZ : ∀ U : Finset (Fin k),
      (Finset.Icc 1 N).filter (fun n =>
        ∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ KcThm26.markSet N k lam i) ∧ n = ∏ i ∈ U, f i) =
      PP.productsOn (U.map Fin.valEmbedding) := by
    intro U
    ext n
    simp only [Finset.mem_filter, GW.MomentParams.productsOn, hlam, hH]
    exact and_congr_right (fun _ => prodOn_iff hg U n)
  simp only [GW.MomentParams.good, GW.MomentParams.divisors, g1TestW]
  rw [hAY, hY, hD, hr]
  refine and_iff_auxW _ _ _ _ _ ?_ ?_ ?_
  · intro hA b hb
    exact g1_monoW hY1 hg₁ hg₂ _ (hA b hb)
  · simp only [GW.MomentParams.active, hlam, hH, hJp, hY, distInt, rrel]
  · rw [hJp]
    refine Iff.trans ?_ (forall_fin_subsets _)
    refine forall_congr' (fun I => forall_congr' (fun hI => ?_))
    have hmax := max'_map_val I hI hI.map
    have hlamI : lam ((I.max' hI : ℕ) + 1) = PP.logScale ((I.max' hI : Fin k) : ℕ) := by
      unfold GW.MomentParams.logScale
      rw [hlam]
      exact (hg.1 _ (I.max' hI).2).symm
    have hsd : Finset.range k \ I.map Fin.valEmbedding = (Finset.univ \ I).map Fin.valEmbedding :=
      (sdiff_map I).symm
    have hVo : VV PP.lam PP.H ((Finset.univ \ I).map Fin.valEmbedding) =
        ∏ i ∈ Finset.univ \ I, ∑ p ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (p : ℝ) := by
      rw [hlam, hH]
      exact VV_map hg _
    have her : (I.map Fin.valEmbedding).erase ((I.max' hI : Fin k) : ℕ) =
        (I.erase (I.max' hI)).map Fin.valEmbedding := (erase_map I _).symm
    rw [hmax, hsd, hVo, ← hlamI]
    apply iff_of_eq
    congr 2
    rw [hZ, hZ]
    ext T
    simp only [Finset.mem_filter]
    refine and_congr_right (fun _ => ?_)
    rw [GW.MomentParams.exceptional, GW.MomentParams.cofactors, GW.MomentParams.divisors,
      her, ← hlamI, hD]
    exact Iff.rfl

set_option maxHeartbeats 4000000 in
/-- The weighted edge bound gives `ModelUStmt` (multiplier subset `U`, both signs). -/
theorem modelU_of_edgeU {g₁ g₂ : ℝ} {kcond : ℝ → ℝ → ℕ → ℝ → Prop} {Bfun : ℕ → ℝ → ℝ → ℝ}
    (hg₁ : 1 / 5 ≤ g₁) (hg₂ : g₂ ≤ 7 / 10) (hE : EdgeUStmt g₁ g₂ kcond Bfun) :
    ModelUStmt g₁ g₂ kcond Bfun := by
  intro θ₂ ζ ι ϱ hθ₂ hθ₂' hθζ hζ hι hιϱ hϱ F t A₀ hF0 hFt hA₀ k hk hkc η ψ hη hψ B₀ hB₀ hBf
    δ hδ hδ'
  obtain ⟨N₁, hN₁⟩ := hE θ₂ ζ ι ϱ hθ₂ hθ₂' hθζ hζ hι hιϱ hϱ F t A₀ hF0 hFt hA₀ k hk hkc η ψ hη hψ
    B₀ hB₀ hBf δ hδ hδ'
  have hLt : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.mp
    (hLt.eventually (Filter.eventually_ge_atTop (Real.exp 20)))
  refine ⟨1, one_pos, max (max N₁ Ne) 4, le_max_right _ _, ?_⟩
  intro N hN lam hF
  have hN₁' : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  have hN3 : 3 ≤ N := by omega
  have hL20 := hNe N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hB0 : 0 < B₀ := by linarith
  obtain ⟨h40, hlamk, hHsub⟩ := KcThm26.MinRed.family_large hF hB₀ hθ₂' hL20
  intro L J R P V_i V isProdCard M₁ M₂ Y D hM₁ hM₂ hMN hY1 hNY hAYne hD1 hDlo hDhi s hs t₀ ht₀
    r hr U
  intro A_Y m_arc H_min_rel κ_J distInt isProdOn goodState W_bound C_set r_rel W_box relStates
    validLoop M_R
  have hedge := hN₁ N hN₁' lam hF M₁ M₂ Y D hM₁ hM₂ hMN hY1 hNY hAYne hD1 hDlo hDhi s hs t₀ ht₀
    r hr U (posTwo N M₁ M₂ Y D s t₀ r)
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
  let PP : ModelParamsW :=
    modelParamsW lam N k ι ϱ A₀ η ψ M₁ M₂ Y D s t₀ r (g1TestW lam N k Y D g₁ g₂ r)
      (multW U) (posTwo N M₁ M₂ Y D s t₀ r)
  have hbound := moment_of_edgeW PP hN4 (Finset.card_range k) hVpos
    (Real.rpow_nonneg hLpos.le _) (2 * PP.R) hedge
  have hAY : A_Y = PP.active := AY_eq hg hdisj Y
  have hVV : V = VV lam N (Finset.range k) := (VV_eq hg).symm
  have hκ : κ_J = PP.κ := by
    simp only [κ_J, GW.MomentParams.κ]
    rw [hVV]
    rfl
  have hgood : ∀ u : (ℤ × ℤ) × ℕ, goodState u.2 (r_rel u.1) ↔
      (PP.good u.2 (rrel PP.r u.1) ∧ PP.test u.1 u.2) :=
    fun u => good_bridgeW hg hdisj hY1 hg₁ hg₂ PP rfl rfl rfl rfl rfl rfl u
  have hcset : ∀ cc, cc ∈ C_set ↔ cc ∈ PP.cset := by
    intro cc
    simp only [C_set, GW.MomentParams.cset, Finset.mem_filter]
    exact and_congr_right (fun _ => prodCard_iff hg (J + 1) cc)
  have hwbox : W_box = PP.wbox := Finset.filter_congr (fun w _ => Iff.rfl)
  have hstates : relStates = PP.states := by
    ext u
    simp only [relStates, GW.MomentParams.states, Finset.mem_filter, Finset.mem_product]
    rw [hwbox, hcset u.2, hgood u]
  have hmoment : M_R = PP.moment (2 * R) := by
    unfold M_R GW.MomentParams.moment
    apply Finset.sum_congr
    · ext γ
      rw [Finset.mem_filter, Finset.mem_filter, hstates]
      refine and_congr_right (fun _ => ?_)
      simp only [validLoop, GW.MomentParams.allowed, hAY]
      have hzero : (⟨0, Nat.succ_pos _⟩ : Fin (2 * R + 1)) = 0 := Fin.ext (by simp)
      rw [hzero]
      exact Iff.rfl
    intro γ _
    rw [hκ]
    apply congrArg (fun a : ℂ => (PP.κ : ℂ) *
      (∏ p ∈ ChowlaRMC.pathPrimes γ, ((1 : ℝ) : ℂ) / ((p : ℂ) + 1)) * a)
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [GW.MomentParams.edge, multW, multInd, hVV]
    rfl
  rw [one_mul, hmoment]
  refine hbound.trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
  apply Real.rpow_le_rpow_of_exponent_le hL1
  have hR0 : (0 : ℝ) ≤ ((2 * PP.R : ℕ) : ℝ) := by positivity
  have hRR : ((2 * PP.R : ℕ) : ℝ) = 2 * (R : ℝ) := by
    push_cast
    rfl
  rw [hRR] at hR0 ⊢
  nlinarith

set_option maxHeartbeats 4000000 in
/-- Degeneration check: `EdgeUStmt` with `U = A_Y` and `pos = posOne` recovers `ModelStmt`. -/
theorem model_of_edgeU {g₁ g₂ : ℝ} {kcond : ℝ → ℝ → ℕ → ℝ → Prop} {Bfun : ℕ → ℝ → ℝ → ℝ}
    (hg₁ : 1 / 5 ≤ g₁) (hg₂ : g₂ ≤ 7 / 10) (hE : EdgeUStmt g₁ g₂ kcond Bfun) :
    ModelStmt g₁ g₂ kcond Bfun := by
  intro θ₂ ζ ι ϱ hθ₂ hθ₂' hθζ hζ hι hιϱ hϱ F t A₀ hF0 hFt hA₀ k hk hkc η ψ hη hψ B₀ hB₀ hBf
    δ hδ hδ'
  obtain ⟨N₁, hN₁⟩ := hE θ₂ ζ ι ϱ hθ₂ hθ₂' hθζ hζ hι hιϱ hϱ F t A₀ hF0 hFt hA₀ k hk hkc η ψ hη hψ
    B₀ hB₀ hBf δ hδ hδ'
  have hLt : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.mp
    (hLt.eventually (Filter.eventually_ge_atTop (Real.exp 20)))
  refine ⟨1, one_pos, max (max N₁ Ne) 4, le_max_right _ _, ?_⟩
  intro N hN lam hF
  have hN₁' : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  have hN3 : 3 ≤ N := by omega
  have hL20 := hNe N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hB0 : 0 < B₀ := by linarith
  obtain ⟨h40, hlamk, hHsub⟩ := KcThm26.MinRed.family_large hF hB₀ hθ₂' hL20
  intro L J R P V_i V isProdCard M₁ M₂ Y D hM₁ hM₂ hMN hY1 hNY hAYne hD1 hDlo hDhi s hs t₀ ht₀
    r hr
  intro A_Y m_arc H_min_rel κ_J distInt isProdOn goodState W_bound C_set r_rel W_box relStates
    validLoop M_R
  have hedge := hN₁ N hN₁' lam hF M₁ M₂ Y D hM₁ hM₂ hMN hY1 hNY hAYne hD1 hDlo hDhi s hs t₀ ht₀
    r hr A_Y (posOne N M₁ M₂ Y D s t₀ r)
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
  let PP : ModelParamsW :=
    modelParamsW lam N k ι ϱ A₀ η ψ M₁ M₂ Y D s t₀ r (g1TestW lam N k Y D g₁ g₂ r)
      (multW A_Y) (posOne N M₁ M₂ Y D s t₀ r)
  have hbound := moment_of_edgeW PP hN4 (Finset.card_range k) hVpos
    (Real.rpow_nonneg hLpos.le _) (2 * PP.R) hedge
  have hAY : A_Y = PP.active := AY_eq hg hdisj Y
  have hVV : V = VV lam N (Finset.range k) := (VV_eq hg).symm
  have hκ : κ_J = PP.κ := by
    simp only [κ_J, GW.MomentParams.κ]
    rw [hVV]
    rfl
  have hgood : ∀ u : (ℤ × ℤ) × ℕ, goodState u.2 (r_rel u.1) ↔
      (PP.good u.2 (rrel PP.r u.1) ∧ PP.test u.1 u.2) :=
    fun u => good_bridgeW hg hdisj hY1 hg₁ hg₂ PP rfl rfl rfl rfl rfl rfl u
  have hcset : ∀ cc, cc ∈ C_set ↔ cc ∈ PP.cset := by
    intro cc
    simp only [C_set, GW.MomentParams.cset, Finset.mem_filter]
    exact and_congr_right (fun _ => prodCard_iff hg (J + 1) cc)
  have hwbox : W_box = PP.wbox := Finset.filter_congr (fun w _ => Iff.rfl)
  have hstates : relStates = PP.states := by
    ext u
    simp only [relStates, GW.MomentParams.states, Finset.mem_filter, Finset.mem_product]
    rw [hwbox, hcset u.2, hgood u]
  have hmoment : M_R = PP.moment (2 * R) := by
    unfold M_R GW.MomentParams.moment
    apply Finset.sum_congr
    · ext γ
      rw [Finset.mem_filter, Finset.mem_filter, hstates]
      refine and_congr_right (fun _ => ?_)
      simp only [validLoop, GW.MomentParams.allowed, hAY]
      have hzero : (⟨0, Nat.succ_pos _⟩ : Fin (2 * R + 1)) = 0 := Fin.ext (by simp)
      rw [hzero]
      exact Iff.rfl
    intro γ hγ
    have hloop := (Finset.mem_filter.mp hγ).2
    rw [hκ]
    apply congrArg (fun a : ℂ => (PP.κ : ℂ) *
      (∏ p ∈ ChowlaRMC.pathPrimes γ, ((1 : ℝ) : ℂ) / ((p : ℂ) + 1)) * a)
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj := hloop.2.2.1 j
    have hb : (γ j.castSucc).2 / Nat.gcd (γ j.castSucc).2 (γ j.succ).2 ∈ A_Y := by
      rw [hAY]; exact hj.1
    have ha : (γ j.succ).2 / Nat.gcd (γ j.castSucc).2 (γ j.succ).2 ∈ A_Y := by
      rw [hAY]; exact hj.2.1
    have hw : PP.ew.w (γ j.castSucc) (γ j.succ) = 1 := by
      show multInd A_Y (γ j.castSucc) (γ j.succ) = 1
      unfold multInd
      rw [if_pos ⟨hb, ha⟩]
    simp only [GW.MomentParams.edge, hw, mul_one, Complex.ofReal_one, hVV]
    rfl
  rw [one_mul, hmoment]
  refine hbound.trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
  apply Real.rpow_le_rpow_of_exponent_le hL1
  have hR0 : (0 : ℝ) ≤ ((2 * PP.R : ℕ) : ℝ) := by positivity
  have hRR : ((2 * PP.R : ℕ) : ℝ) = 2 * (R : ℝ) := by
    push_cast
    rfl
  rw [hRR] at hR0 ⊢
  nlinarith

end

end KcSec10.MW
