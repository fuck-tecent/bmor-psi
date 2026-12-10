import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirichletHorizontalArgumentBound
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirichletSameParityHeightCount
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedConjugateZeroMultiplicity

namespace DirichletSignedHeightImbalanceAux

open Complex Set

private lemma finite_LFunction_zeros_on_Icc {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (a b : ℝ) :
    {t ∈ Set.Icc a b | χ.LFunction (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = 0}.Finite := by
  let f : ℂ → ℂ := χ.LFunction
  let p : ℝ → ℂ := fun t => ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hf : AnalyticOnNhd ℂ f Set.univ := fun w _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt w
  have hf2 : f 2 ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num)
  have horder : ∀ w : ℂ, analyticOrderAt f w ≠ ⊤ := by
    intro w
    apply hf.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) (Set.mem_univ w)
    rw [(hf 2 (Set.mem_univ 2)).analyticOrderAt_eq_zero.mpr hf2]
    simp
  have hp_cont : Continuous p :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hp_inj : Function.Injective p := by
    intro t₁ t₂ h
    have him := congrArg Complex.im h
    simpa [p] using him
  have hK : IsCompact (p '' Set.Icc a b) := isCompact_Icc.image hp_cont
  have hfK : AnalyticOnNhd ℂ f (p '' Set.Icc a b) := hf.mono (Set.subset_univ _)
  have hfin_c : {w ∈ p '' Set.Icc a b | f w = 0}.Finite := by
    apply (hK.finite_sdiff_of_mem_codiscreteWithin
      hfK.codiscreteWithin_setOfPred_analyticOrderAt_eq_zero_or_top).subset
    rintro w ⟨hw, hz⟩
    exact ⟨hw, fun he =>
      he.elim (fun he0 => ((hf w (Set.mem_univ w)).analyticOrderAt_eq_zero.mp he0) hz)
        (horder w)⟩
  refine (hfin_c.preimage hp_inj.injOn).subset ?_
  rintro t ⟨ht, hz⟩
  exact ⟨⟨t, ht, rfl⟩, hz⟩

private lemma completed_zero_iff_LFunction_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) :
    χ.completedLFunction (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = 0 ↔
      χ.LFunction (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = 0 := by
  let s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hs_re : 0 < s.re := by norm_num [s]
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs_re
  have hgam : χ.gammaFactor s ≠ 0 := GoldbachParity.gamma_ne_zero χ hs_re
  rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0), div_eq_zero_iff]
  exact ⟨Or.inl, fun h => h.elim id (fun hg => absurd hg hgam)⟩

end DirichletSignedHeightImbalanceAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirichletSignedHeightImbalance : (by
  classical
  exact
    let z := fun (x t : ℝ) => (x : ℂ)+(t : ℂ)*Complex.I
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2
    let m := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) =>
      if χ.completedLFunction (z (1/2) t) = 0
      then ((analyticOrderAt χ.completedLFunction (z (1/2) t)).toNat : ℝ)
      else 0
    let signedCount := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) =>
      ∑' t : ℝ,
        if 0 < t ∧ t ≤ T then m q χ t
        else if -T ≤ t ∧ t < 0 then -m q χ t else 0
    GRH → ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T : ℝ, 0 ≤ T →
        abs (signedCount q χ T) ≤ 96*Real.log ((q : ℝ)*(T+2))) := by
  classical
  intro z GRH m signedCount hGRH q _ hq χ hprim T hT
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hlogT_nonneg : 0 ≤ Real.log ((q : ℝ) * (T + 2)) :=
    Real.log_nonneg (by nlinarith)
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · have hzero : signedCount q χ 0 = 0 := by
      change (∑' t : ℝ,
        if 0 < t ∧ t ≤ 0 then m q χ t
        else if -0 ≤ t ∧ t < 0 then -m q χ t else 0) = 0
      have hfn : ∀ t : ℝ,
          (if 0 < t ∧ t ≤ (0 : ℝ) then m q χ t
            else if -(0 : ℝ) ≤ t ∧ t < 0 then -m q χ t else 0) = 0 := by
        intro t
        have h1 : ¬ (0 < t ∧ t ≤ (0 : ℝ)) := by intro h; linarith
        have h2 : ¬ (-(0 : ℝ) ≤ t ∧ t < 0) := by intro h; linarith
        rw [ite_eq_right h1, ite_eq_right h2]
      simp_rw [hfn]
      exact tsum_zero
    rw [hzero, abs_zero]
    linarith
  · let ψ : DirichletCharacter ℂ q := star χ
    have hconj :=
      Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedConjugateZeroMultiplicity
        q hq χ hprim
    have hψ_prim : ψ.IsPrimitive := hconj.1
    have hcomp_conj : ∀ γ : ℝ,
        ψ.completedLFunction (z (1 / 2) (-γ)) = star (χ.completedLFunction (z (1 / 2) γ)) := by
      intro γ
      simpa [ψ, z] using hconj.2.2.1 γ
    have hord_conj : ∀ γ : ℝ,
        analyticOrderAt ψ.completedLFunction (z (1 / 2) (-γ)) =
          analyticOrderAt χ.completedLFunction (z (1 / 2) γ) := by
      intro γ
      simpa [ψ, z] using hconj.2.2.2.1 γ
    have hparity : χ (-1 : ZMod q) = ψ (-1 : ZMod q) := by
      dsimp [ψ]
      rcases χ.even_or_odd with he | ho
      · change χ (-1) = 1 at he
        rw [he, map_one]
      · change χ (-1) = -1 at ho
        rw [ho, map_neg, map_one]
    have hm_conj : ∀ t : ℝ, m q ψ t = m q χ (-t) := by
      intro t
      have h1 := hcomp_conj (-t)
      have h2 := hord_conj (-t)
      rw [neg_neg] at h1 h2
      dsimp [m]
      have hiff : ψ.completedLFunction (z (1 / 2) t) = 0 ↔
          χ.completedLFunction (z (1 / 2) (-t)) = 0 := by
        rw [h1, star_eq_zero]
      rw [if_congr hiff (by rw [h2]) rfl]
    have hχ1 : χ ≠ 1 := ParityZeros.nonprincipal hq hprim
    have hψ1 : ψ ≠ 1 := ParityZeros.nonprincipal hq hψ_prim
    have hfin1 : {t ∈ Set.Icc (0 : ℝ) (T + 1) | χ.LFunction (z (1 / 2) t) = 0}.Finite :=
      DirichletSignedHeightImbalanceAux.finite_LFunction_zeros_on_Icc hχ1 0 (T + 1)
    have hfin2 : {t ∈ Set.Icc (0 : ℝ) (T + 1) | ψ.LFunction (z (1 / 2) t) = 0}.Finite :=
      DirichletSignedHeightImbalanceAux.finite_LFunction_zeros_on_Icc hψ1 0 (T + 1)
    let Z : Finset ℝ := (hfin1.union hfin2).toFinset
    have hmemZ : ∀ t ∈ Set.Icc (0 : ℝ) (T + 1),
        (χ.LFunction (z (1 / 2) t) = 0 ∨ ψ.LFunction (z (1 / 2) t) = 0) → t ∈ Z := by
      intro t ht hz
      rw [Set.Finite.mem_toFinset]
      rcases hz with hz | hz
      · exact Or.inl ⟨ht, hz⟩
      · exact Or.inr ⟨ht, hz⟩
    let Spos : Finset ℝ := insert T (Z.filter fun t => 0 < t)
    have hSpos_ne : Spos.Nonempty := Finset.insert_nonempty _ _
    let mpos : ℝ := Spos.min' hSpos_ne
    have hmpos_pos : 0 < mpos := by
      have hm_mem : mpos ∈ Spos := Finset.min'_mem Spos hSpos_ne
      rcases Finset.mem_insert.mp hm_mem with hEq | hFil
      · rw [hEq]; exact hTpos
      · exact (Finset.mem_filter.mp hFil).2
    have hmpos_le_T : mpos ≤ T := Finset.min'_le Spos T (Finset.mem_insert_self _ _)
    let l : ℝ := mpos / 2
    have hl0 : 0 < l := by dsimp [l]; linarith
    have hl_lt_mpos : l < mpos := by dsimp [l]; linarith
    have hlT : l < T := lt_of_lt_of_le hl_lt_mpos hmpos_le_T
    have hno_zero_le_l : ∀ t : ℝ, 0 < t → t ≤ l →
        χ.LFunction (z (1 / 2) t) ≠ 0 ∧ ψ.LFunction (z (1 / 2) t) ≠ 0 := by
      intro t ht0 htl
      have htIcc : t ∈ Set.Icc (0 : ℝ) (T + 1) := ⟨ht0.le, by linarith⟩
      have htnotZ : t ∉ Z := by
        intro htZ
        have hmem : t ∈ Spos := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨htZ, ht0⟩)
        have hle : mpos ≤ t := Finset.min'_le Spos t hmem
        linarith
      exact ⟨fun hz => htnotZ (hmemZ t htIcc (Or.inl hz)),
        fun hz => htnotZ (hmemZ t htIcc (Or.inr hz))⟩
    let hcap : ℝ := (T + 2) ^ 2 / (l + 2) - 2
    have hT_lt_hcap : T < hcap := by
      dsimp [hcap]
      have hl2 : 0 < l + 2 := by linarith
      have hT2 : 0 < T + 2 := by linarith
      have hmul : (T + 2) * (l + 2) < (T + 2) ^ 2 := by nlinarith
      have hdiv : T + 2 < (T + 2) ^ 2 / (l + 2) := (lt_div_iff₀ hl2).mpr hmul
      linarith
    let cap : ℝ := min (T + 1) hcap
    have hT_lt_cap : T < cap := lt_min (by linarith) hT_lt_hcap
    let Sgt : Finset ℝ := insert cap (Z.filter fun t => T < t)
    have hSgt_ne : Sgt.Nonempty := Finset.insert_nonempty _ _
    let mgt : ℝ := Sgt.min' hSgt_ne
    have hT_lt_mgt : T < mgt := by
      have hm_mem : mgt ∈ Sgt := Finset.min'_mem Sgt hSgt_ne
      rcases Finset.mem_insert.mp hm_mem with hEq | hFil
      · rw [hEq]; exact hT_lt_cap
      · exact (Finset.mem_filter.mp hFil).2
    have hmgt_le_cap : mgt ≤ cap := Finset.min'_le Sgt cap (Finset.mem_insert_self _ _)
    let h : ℝ := (T + mgt) / 2
    have hTh : T < h := by dsimp [h]; linarith
    have hh_lt_mgt : h < mgt := by dsimp [h]; linarith
    have hh_le_T1 : h ≤ T + 1 :=
      (hh_lt_mgt.le.trans hmgt_le_cap).trans (min_le_left _ _)
    have hh_le_hcap : h ≤ hcap :=
      (hh_lt_mgt.le.trans hmgt_le_cap).trans (min_le_right _ _)
    have hlh : l < h := lt_trans hlT hTh
    have hh0 : 0 < h := lt_trans hl0 hlh
    have hno_zero_gt_T : ∀ t : ℝ, T < t → t ≤ h →
        χ.LFunction (z (1 / 2) t) ≠ 0 ∧ ψ.LFunction (z (1 / 2) t) ≠ 0 := by
      intro t hTt hth
      have htIcc : t ∈ Set.Icc (0 : ℝ) (T + 1) := ⟨by linarith, by linarith⟩
      have htnotZ : t ∉ Z := by
        intro htZ
        have hmem : t ∈ Sgt := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨htZ, hTt⟩)
        have hle : mgt ≤ t := Finset.min'_le Sgt t hmem
        linarith
      exact ⟨fun hz => htnotZ (hmemZ t htIcc (Or.inl hz)),
        fun hz => htnotZ (hmemZ t htIcc (Or.inr hz))⟩
    have hχl : χ.LFunction (z (1 / 2) l) ≠ 0 := (hno_zero_le_l l hl0 le_rfl).1
    have hψl : ψ.LFunction (z (1 / 2) l) ≠ 0 := (hno_zero_le_l l hl0 le_rfl).2
    have hχh : χ.LFunction (z (1 / 2) h) ≠ 0 := (hno_zero_gt_T h hTh le_rfl).1
    have hψh : ψ.LFunction (z (1 / 2) h) ≠ 0 := (hno_zero_gt_T h hTh le_rfl).2
    have hm_zero_of_L_ne : ∀ (η : DirichletCharacter ℂ q) (t : ℝ),
        η.LFunction (z (1 / 2) t) ≠ 0 → m q η t = 0 := by
      intro η t hne
      have hcne : η.completedLFunction (z (1 / 2) t) ≠ 0 := fun h0 =>
        hne ((DirichletSignedHeightImbalanceAux.completed_zero_iff_LFunction_zero η t).mp h0)
      dsimp [m]
      exact ite_eq_right hcne
    let posTerm : ℝ → ℝ := fun t => if 0 < t ∧ t ≤ T then m q χ t else 0
    let negTerm : ℝ → ℝ := fun t => if -T ≤ t ∧ t < 0 then m q χ t else 0
    let cntχ : ℝ → ℝ := fun t => if t ∈ Set.Ioo l h then m q χ t else 0
    let cntψ : ℝ → ℝ := fun t => if t ∈ Set.Ioo l h then m q ψ t else 0
    have hpos_eq : ∀ t : ℝ, posTerm t = cntχ t := by
      intro t
      dsimp [posTerm, cntχ]
      by_cases h1 : 0 < t ∧ t ≤ T
      · by_cases hlt : l < t
        · have hmem : t ∈ Set.Ioo l h := ⟨hlt, lt_of_le_of_lt h1.2 hTh⟩
          simp [h1, hmem]
        · have hmem : t ∉ Set.Ioo l h := fun hm => hlt hm.1
          have hm0 : m q χ t = 0 := hm_zero_of_L_ne χ t (hno_zero_le_l t h1.1 (le_of_not_gt hlt)).1
          simp [h1, hmem, hm0]
      · by_cases hmem : t ∈ Set.Ioo l h
        · have hTt : T < t := by
            by_contra hle
            exact h1 ⟨lt_trans hl0 hmem.1, le_of_not_gt hle⟩
          have hm0 : m q χ t = 0 := hm_zero_of_L_ne χ t (hno_zero_gt_T t hTt hmem.2.le).1
          simp [h1, hmem, hm0]
        · simp [h1, hmem]
    have hneg_eq : ∀ t : ℝ, negTerm (-t) = cntψ t := by
      intro t
      dsimp [negTerm, cntψ]
      have hiff : (-T ≤ -t ∧ -t < 0) ↔ (0 < t ∧ t ≤ T) := by constructor <;> intro hk <;> constructor <;> linarith
      rw [if_congr hiff rfl rfl, ← hm_conj t]
      by_cases h1 : 0 < t ∧ t ≤ T
      · by_cases hlt : l < t
        · have hmem : t ∈ Set.Ioo l h := ⟨hlt, lt_of_le_of_lt h1.2 hTh⟩
          simp [h1, hmem]
        · have hmem : t ∉ Set.Ioo l h := fun hm => hlt hm.1
          have hm0 : m q ψ t = 0 := hm_zero_of_L_ne ψ t (hno_zero_le_l t h1.1 (le_of_not_gt hlt)).2
          simp [h1, hmem, hm0]
      · by_cases hmem : t ∈ Set.Ioo l h
        · have hTt : T < t := by
            by_contra hle
            exact h1 ⟨lt_trans hl0 hmem.1, le_of_not_gt hle⟩
          have hm0 : m q ψ t = 0 := hm_zero_of_L_ne ψ t (hno_zero_gt_T t hTt hmem.2.le).2
          simp [h1, hmem, hm0]
        · simp [h1, hmem]
    have hcntχ_sum : Summable cntχ := by
      refine summable_of_ne_finset_zero (s := Z) fun t ht => ?_
      dsimp [cntχ]
      split_ifs with hmem
      · have htIcc : t ∈ Set.Icc (0 : ℝ) (T + 1) :=
          ⟨(lt_trans hl0 hmem.1).le, hmem.2.le.trans hh_le_T1⟩
        exact hm_zero_of_L_ne χ t fun hz => ht (hmemZ t htIcc (Or.inl hz))
      · rfl
    have hcntψ_sum : Summable cntψ := by
      refine summable_of_ne_finset_zero (s := Z) fun t ht => ?_
      dsimp [cntψ]
      split_ifs with hmem
      · have htIcc : t ∈ Set.Icc (0 : ℝ) (T + 1) :=
          ⟨(lt_trans hl0 hmem.1).le, hmem.2.le.trans hh_le_T1⟩
        exact hm_zero_of_L_ne ψ t fun hz => ht (hmemZ t htIcc (Or.inr hz))
      · rfl
    have hpos_sum : Summable posTerm := by
      simpa [funext hpos_eq] using hcntχ_sum
    have hneg_sum : Summable negTerm := by
      rw [← (Equiv.neg ℝ).summable_iff]
      simpa [Function.comp_def, funext hneg_eq] using hcntψ_sum
    have hsigned_split : signedCount q χ T = (∑' t : ℝ, cntχ t) - (∑' t : ℝ, cntψ t) := by
      have hpt : ∀ t : ℝ,
          (if 0 < t ∧ t ≤ T then m q χ t else if -T ≤ t ∧ t < 0 then -m q χ t else 0) =
            posTerm t - negTerm t := by
        intro t
        dsimp [posTerm, negTerm]
        by_cases h1 : 0 < t ∧ t ≤ T
        · have h2 : ¬ (-T ≤ t ∧ t < 0) := fun hk => by linarith [h1.1, hk.2]
          simp [h1, h2]
        · by_cases h2 : -T ≤ t ∧ t < 0
          · simp [h1, h2]
          · simp [h1, h2]
      change (∑' t : ℝ,
        if 0 < t ∧ t ≤ T then m q χ t else if -T ≤ t ∧ t < 0 then -m q χ t else 0) = _
      simp_rw [hpt]
      rw [hpos_sum.tsum_sub hneg_sum]
      have htsum_pos : (∑' t : ℝ, posTerm t) = ∑' t : ℝ, cntχ t := tsum_congr hpos_eq
      have htsum_neg : (∑' t : ℝ, negTerm t) = ∑' t : ℝ, cntψ t := by
        rw [← (Equiv.neg ℝ).tsum_eq negTerm]
        exact tsum_congr hneg_eq
      rw [htsum_pos, htsum_neg]
    let S := fun (q : ℕ) [NeZero q] (η : DirichletCharacter ℂ q) (t : ℝ) =>
      (Complex.arg (η.LFunction (z 2 t)) -
        (∫ x in (1 / 2 : ℝ)..2, deriv η.LFunction (z x t) / η.LFunction (z x t)).im) / Real.pi
    have hsame : (∑' t : ℝ, cntχ t) - (∑' t : ℝ, cntψ t) =
        (S q χ h - S q χ l) - (S q ψ h - S q ψ l) :=
      Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirichletSameParityHeightCount
        hGRH q hq χ ψ hprim hψ_prim hparity l h hlh hχl hχh hψl hψh
    have hBχh : |S q χ h| ≤ 24 * Real.log ((q : ℝ) * (h + 2)) := by
      simpa [S, z, abs_of_pos hh0] using
        Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirichletHorizontalArgumentBound
          hGRH q hq χ hprim h hχh
    have hBχl : |S q χ l| ≤ 24 * Real.log ((q : ℝ) * (l + 2)) := by
      simpa [S, z, abs_of_pos hl0] using
        Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirichletHorizontalArgumentBound
          hGRH q hq χ hprim l hχl
    have hBψh : |S q ψ h| ≤ 24 * Real.log ((q : ℝ) * (h + 2)) := by
      simpa [S, z, abs_of_pos hh0] using
        Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirichletHorizontalArgumentBound
          hGRH q hq ψ hψ_prim h hψh
    have hBψl : |S q ψ l| ≤ 24 * Real.log ((q : ℝ) * (l + 2)) := by
      simpa [S, z, abs_of_pos hl0] using
        Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirichletHorizontalArgumentBound
          hGRH q hq ψ hψ_prim l hψl
    have hlog_sum : Real.log ((q : ℝ) * (h + 2)) + Real.log ((q : ℝ) * (l + 2)) ≤
        2 * Real.log ((q : ℝ) * (T + 2)) := by
      have hqh_pos : 0 < (q : ℝ) * (h + 2) := by positivity
      have hql_pos : 0 < (q : ℝ) * (l + 2) := by positivity
      have hqT_pos : 0 < (q : ℝ) * (T + 2) := by positivity
      have hl2 : 0 < l + 2 := by linarith
      have hmul_hl : (h + 2) * (l + 2) ≤ (T + 2) ^ 2 := by
        have h1 : h + 2 ≤ (T + 2) ^ 2 / (l + 2) := by dsimp [hcap] at hh_le_hcap; linarith
        exact (le_div_iff₀ hl2).mp h1
      have hprod : ((q : ℝ) * (h + 2)) * ((q : ℝ) * (l + 2)) ≤
          ((q : ℝ) * (T + 2)) * ((q : ℝ) * (T + 2)) := by
        have hq2 : 0 ≤ (q : ℝ) ^ 2 := by positivity
        nlinarith
      rw [← Real.log_mul hqh_pos.ne' hql_pos.ne', two_mul, ← Real.log_mul hqT_pos.ne' hqT_pos.ne']
      exact Real.log_le_log (mul_pos hqh_pos hql_pos) hprod
    rw [hsigned_split, hsame]
    have htri1 := abs_sub (S q χ h - S q χ l) (S q ψ h - S q ψ l)
    have htri2 := abs_sub (S q χ h) (S q χ l)
    have htri3 := abs_sub (S q ψ h) (S q ψ l)
    linarith
