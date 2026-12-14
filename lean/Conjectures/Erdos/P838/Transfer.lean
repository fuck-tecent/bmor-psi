import Conjectures.Erdos.P838.TransferScale
import Conjectures.Erdos.P838.TransferBudget
import Conjectures.Erdos.P838.GeoBoundary

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace Erdos838

theorem transfer_ratio {u v e : ℝ} (hu₀ : 0 ≤ u) (hu : u ≤ 70)
    (he : 0 < e) (he' : e ≤ 1 / 1000) (h : v * (1 - 5 * e) ^ 2 ≤ u + 80 * e) :
    v ≤ u + 1000 * e := by
  have hsq : 1 - 10 * e ≤ (1 - 5 * e) ^ 2 := by nlinarith only [sq_nonneg e]
  have hu' : 0 ≤ u + 1000 * e := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hsq hu'
  have h₂ := mul_le_mul_of_nonneg_right hu (show 0 ≤ 10 * e by positivity)
  have h₃ := mul_le_mul_of_nonneg_right he' (show 0 ≤ 10000 * e by positivity)
  have h₄ : u + 80 * e ≤ (u + 1000 * e) * (1 - 5 * e) ^ 2 := by
    nlinarith only [h₁, h₂, h₃, he]
  have hpos : 0 < 1 - 5 * e := by linarith
  exact (mul_le_mul_iff_of_pos_right (pow_pos hpos 2)).mp (h.trans h₄)

theorem sample_log_bound {P S T : Finset Pt} {B : Finset ℕ} {ζ e β w L M u : ℝ}
    (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 1000) (he : 0 < e) (heζ : e ≤ ζ)
    (hRate : 4 * (8 * e) / ζ ≤ ζ)
    (hL : 0 < L) (hM : 0 < M) (hM₁ : 1 ≤ M) (hMζ : 8 / ζ ≤ M)
    (hMlog : Real.log 2 ≤ (8 * e) * M)
    (hMdecay : Real.log 2 ≤ 4 * (8 * e) ^ 2 * M / ζ)
    (hu₀ : 0 ≤ u) (hu : u ≤ 70)
    (d : BandData P S (β * L) (ζ * L) (w * L))
    (hB : B ⊆ range (bandCount P (β * L))) (hTS : T ⊆ S) (hT : T.Nonempty)
    (hSize : lnN T.card ≤ 2 * M)
    (hAdm : Tree.Admissible (selectedBandRules P (β * L) B (M / L) (e * L)
      (div_pos hM hL) (mul_pos he hL)) T)
    (hBudget : (∑ r ∈ B, bandBudget P (β * L) (w * L) r) ≤
      (M / L) * (∑ r ∈ range (bandCount P (β * L)), bandBudget P (β * L) (w * L) r) + e * M * L)
    (hBudgetTotal : (∑ r ∈ range (bandCount P (β * L)), bandBudget P (β * L) (w * L) r) ≤
      (u + ζ) * L ^ 2) :
    lnN (prodCount T) + 1 ≤ (u + 80 * ζ) * M ^ 2 := by
  obtain ⟨a₀, ha₀⟩ := d.nonempty
  let W (cap : Bool) := (∑ r ∈ B, chainBandBudget cap P a₀ (β * L) (w * L) r) / L
  have hsum : W true + W false ≤ (u + 2 * ζ) * M := by
    change (∑ r ∈ B, chainBandBudget true P a₀ (β * L) (w * L) r) / L +
      (∑ r ∈ B, chainBandBudget false P a₀ (β * L) (w * L) r) / L ≤ _
    rw [← add_div, sum_chainBandBudgets]
    apply (div_le_iff₀ hL).mpr
    have hProd := mul_le_mul_of_nonneg_left hBudgetTotal (div_nonneg hM.le hL.le)
    have hProdEq : M / L * ((u + ζ) * L ^ 2) = (u + ζ) * M * L := by
      field_simp [hL.ne']
    rw [hProdEq] at hProd
    have hErr := mul_le_mul_of_nonneg_right heζ (mul_nonneg hM.le hL.le)
    linarith only [hProd, hBudget, hErr]
  have hWalk (cap : Bool) (U : Finset Pt) (hU : U ∈ chains cap T) :
      walkCost (fun i j => minGap P i j / L) (sortedVertices U) ≤ W cap := by
    rw [walkCost_div]
    exact div_le_div_of_nonneg_right
      (d.walkCost_le_budget ha₀ hTS B hB hAdm.edges hU) hL.le
  have hMin (a : Pt) (ha : a ∈ T) (b : Pt) (hb : b ∈ successors T a) :
      ζ ≤ minGap P a b / L := by
    obtain ⟨hbT, hx⟩ := mem_filter.mp hb
    exact (le_div_iff₀ hL).mpr (d.gap_lower (hTS ha) (hTS hbT) hx)
  have hdegree := selectedBand_normalized_degree hL hM he hAdm
  have hcount := surviving_chains_log_le_of_scale hT (d.regularS.inj.mono hTS)
    hζ (show 0 < 8 * e by positivity) hM.le hMin hdegree hMlog hMdecay (hWalk true) (hWalk false)
  have hcost : (1 + 4 * (8 * e) / ζ) * M * (W true + W false) ≤
      (u + 73 * ζ) * M ^ 2 := by
    let rate := (1 + 4 * (8 * e) / ζ) * M
    have hRate₀ : 0 ≤ rate := by dsimp [rate]; positivity
    have hRate₁ : rate ≤ (1 + ζ) * M :=
      mul_le_mul_of_nonneg_right (by linarith only [hRate]) hM.le
    have hcoef : (1 + ζ) * (u + 2 * ζ) ≤ u + 73 * ζ := by
      have h₁ := mul_le_mul_of_nonneg_right hu hζ.le
      have h₂ := mul_le_mul_of_nonneg_right (show ζ ≤ 1 / 2 by linarith) (show 0 ≤ 2 * ζ by positivity)
      nlinarith only [h₁, h₂]
    calc
      rate * (W true + W false) ≤ rate * ((u + 2 * ζ) * M) :=
        mul_le_mul_of_nonneg_left hsum hRate₀
      _ ≤ ((1 + ζ) * M) * ((u + 2 * ζ) * M) :=
        mul_le_mul_of_nonneg_right hRate₁ (by positivity)
      _ = ((1 + ζ) * (u + 2 * ζ)) * M ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hsmall : 4 * M + 3 ≤ ζ * M ^ 2 := by
    have hx := mul_le_mul_of_nonneg_right ((div_le_iff₀ hζ).mp hMζ) hM.le
    nlinarith only [hx, hM₁]
  change lnN (prodCount T) ≤
    2 * lnN T.card + (1 + 4 * (8 * e) / ζ) * M * (W true + W false) + 2 * Real.log 2 at hcount
  have hlogtwo : Real.log 2 ≤ 1 := lnN_two.2.le
  have huEq : (u + 73 * ζ) * M ^ 2 + ζ * M ^ 2 ≤ (u + 80 * ζ) * M ^ 2 := by
    have hpos := mul_nonneg hζ.le (sq_nonneg M)
    nlinarith only [hpos]
  linarith only [hcount, hSize, hcost, hsmall, hlogtwo, huEq]

theorem restriction_of_sampling (hsample : SelectedBandSampling) : Restriction := by
  intro ε hε
  let ζ := min (1 / 1000 : ℝ) (ε / 1000)
  have hζ : 0 < ζ := lt_min (by norm_num) (by positivity)
  have hζsmall : ζ ≤ 1 / 1000 := min_le_left _ _
  have hζε : 1000 * ζ ≤ ε := by linarith [show ζ ≤ ε / 1000 from min_le_right _ _]
  let w := ζ / 2
  let e := ζ ^ 2 / 128
  have hw : 0 < w := by dsimp [w]; positivity
  have hwζ : w < ζ := by dsimp [w]; linarith
  have he : 0 < e := by dsimp [e]; positivity
  have he₄ : 4 * e ≤ ζ := by
    dsimp [e]
    have hh := mul_le_mul_of_nonneg_right hζsmall hζ.le
    nlinarith only [hh, hζ]
  have heζ : e ≤ ζ := by linarith
  have hRate : 4 * (8 * e) / ζ ≤ ζ := by
    apply (div_le_iff₀ hζ).mpr
    dsimp [e]
    nlinarith only [sq_nonneg ζ]
  have hγ : 0 < 1 - 3 * ζ := by linarith
  have hγ' : 1 - 3 * ζ ≤ 1 := by linarith
  have hden : 0 < 1 - 5 * ζ := by linarith
  obtain ⟨β, hβ, hβbudget, hβsize⟩ := exists_band_step hw hζ
  obtain ⟨L₁, hL₁, hPrep⟩ := band_preparation hζ hw hwζ hβ hβbudget hβsize
  obtain ⟨M₀, hM₀, hSample⟩ := hsample hγ hγ' hw hwζ hβ he (by linarith)
  let K := max (max (max M₀ 1) (8 / ζ)) (max (1 / (8 * e)) (ζ / (4 * (8 * e) ^ 2)))
  filter_upwards [eventually_ge_atTop (2 : ℕ), lnN_atTop.eventually (eventually_ge_atTop K)]
    with m hm hmK
  let M := lnN m / (1 - 5 * ζ)
  have hMlower : lnN m ≤ M :=
    (le_div_iff₀ hden).mpr (mul_le_of_le_one_right (lnN_nonneg m) (by linarith))
  have hMK : K ≤ M := hmK.trans hMlower
  have hM₀' : M₀ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hMK))
  have hM₁ : 1 ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hMK))
  have hM : 0 < M := zero_lt_one.trans_le hM₁
  have hMζ : 8 / ζ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hMK)
  have hLogTwo : Real.log 2 ≤ 1 := lnN_two.2.le
  have hMlog : Real.log 2 ≤ 8 * e * M := by
    have hh : 1 / (8 * e) ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hMK)
    have h₁ := (div_le_iff₀ (show 0 < 8 * e by positivity)).mp hh
    linarith only [hLogTwo, h₁]
  have hMdecay : Real.log 2 ≤ 4 * (8 * e) ^ 2 * M / ζ := by
    have hh : ζ / (4 * (8 * e) ^ 2) ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hMK)
    have h₁ := (div_le_iff₀ (show 0 < 4 * (8 * e) ^ 2 by positivity)).mp hh
    have h₂ : 1 ≤ 4 * (8 * e) ^ 2 * M / ζ := by apply (le_div_iff₀ hζ).mpr; linarith
    exact hLogTwo.trans h₂
  have hLM : (1 - 5 * ζ) * M = lnN m := by
    dsimp [M]
    field_simp [hden.ne']
  obtain ⟨L₀, hL₀, hsamp⟩ := hSample M hM hM₀'
  filter_upwards [lnN_atTop.eventually (eventually_ge_atTop (max L₀ L₁))]
    with n hn
  intro P hc hP hu
  let L := lnN P.card
  have hnL : max L₀ L₁ ≤ L := by simpa [L, hc] using hn
  have hL : 0 < L := hM.trans_le (hL₀.trans ((le_max_left _ _).trans hnL))
  obtain ⟨S, d, hSsize, hBudgetTotal⟩ := hPrep P ((le_max_right _ _).trans hnL) hP hu
  obtain ⟨B, hB, T, hTS, hT, hTsize, hTupper, hAdm, hBudget⟩ :=
    hsamp P S hL ((le_max_left _ _).trans hnL) hu d hSsize
  have hKeep : lnN m ≤ lnN T.card := by
    have hmul := mul_le_mul_of_nonneg_left hSsize (div_nonneg hM.le hL.le)
    have heq : M / L * ((1 - 3 * ζ) * L) = (1 - 3 * ζ) * M := by field_simp [hL.ne']
    rw [heq] at hmul
    have hErr := mul_le_mul_of_nonneg_right he₄ hM.le
    have hp := mul_nonneg hζ.le hM.le
    linarith only [hLM, hmul, hTsize, hErr, hp]
  have hmT : m ≤ T.card := by
    by_contra! h
    have hh := Real.log_lt_log (Nat.cast_pos.mpr (card_pos.mpr hT) : 0 < (T.card : ℝ))
      (Nat.cast_lt.mpr h)
    exact hKeep.not_gt hh
  have hu₀ : 0 ≤ chainScore P := div_nonneg (lnN_nonneg _) (sq_nonneg _)
  have hCount := sample_log_bound hζ hζsmall he heζ hRate hL hM hM₁ hMζ hMlog hMdecay
    hu₀ hu d hB hTS hT hTupper hAdm hBudget hBudgetTotal
  have hF := f_le_of_le hmT ((d.regularS.mono hTS).nonTrilinear)
  have hCountF : lnN (f m) ≤ (chainScore P + 80 * ζ) * M ^ 2 :=
    ((lnN_mono (hF.trans (numConvex_le_prodCount_add_one (d.regularS.inj.mono hTS)))).trans
      (lnN_succ_le (prodCount_pos hT))).trans hCount
  have hnormalized : normalized m * (1 - 5 * ζ) ^ 2 ≤ chainScore P + 80 * ζ := by
    apply (mul_le_mul_iff_of_pos_right (pow_pos hM 2)).mp
    calc
      _ = normalized m * (lnN m) ^ 2 := by rw [mul_assoc, ← mul_pow, hLM]
      _ = lnN (f m) := div_mul_cancel₀ _ (pow_ne_zero _ (lnN_pos hm).ne')
      _ ≤ _ := hCountF
  exact (transfer_ratio hu₀ hu hζ hζsmall hnormalized).trans (by linarith only [hζε])

end Erdos838
