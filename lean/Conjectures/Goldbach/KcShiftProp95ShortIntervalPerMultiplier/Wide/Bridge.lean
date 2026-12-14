import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Wide.Base
namespace KcShift95.Wide
open ChowlaRUON ChowlaRMC Classical KcThm26.CM KcThm26.CM.K95W KcSec10.MW
open KcThm26.CM.GM (GoodScale Vj_eq VV_map VV_eq prodOn_iff prodCard_iff AY_eq max'_map_val sdiff_map erase_map forall_fin_subsets)
noncomputable section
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
    unfold K95W.MomentParams.active
    rw [hlam, hH, hJp, hY]
    exact AY_eq hg hdisj Y
  have hZ : ∀ U : Finset (Fin k),
      (Finset.Icc 1 N).filter (fun n =>
        ∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ KcThm26.markSet N k lam i) ∧ n = ∏ i ∈ U, f i) =
      PP.productsOn (U.map Fin.valEmbedding) := by
    intro U
    ext n
    simp only [Finset.mem_filter, K95W.MomentParams.productsOn, hlam, hH]
    exact and_congr_right (fun _ => prodOn_iff hg U n)
  simp only [K95W.MomentParams.good, K95W.MomentParams.divisors, g1TestW]
  rw [hAY, hY, hD, hr]
  refine and_iff_auxW _ _ _ _ _ ?_ ?_ ?_
  · intro hA b hb
    exact g1_monoW hY1 hg₁ hg₂ _ (hA b hb)
  · simp only [K95W.MomentParams.active, hlam, hH, hJp, hY, distInt, rrel]
  · rw [hJp]
    refine Iff.trans ?_ (forall_fin_subsets _)
    refine forall_congr' (fun I => forall_congr' (fun hI => ?_))
    have hmax := max'_map_val I hI hI.map
    have hlamI : lam ((I.max' hI : ℕ) + 1) = PP.logScale ((I.max' hI : Fin k) : ℕ) := by
      unfold K95W.MomentParams.logScale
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
    rw [K95W.MomentParams.exceptional, K95W.MomentParams.cofactors, K95W.MomentParams.divisors,
      her, ← hlamI, hD]
    exact Iff.rfl


end
end KcShift95.Wide
