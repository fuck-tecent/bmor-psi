import Conjectures.ArxivProblems.BayesSecurity.Patterns

/- Adapted for Goldbach from Open Math Agents PR 35697 by @paynebrowning.
   Apache License 2.0, see LICENSE. -/

namespace KintaliCramer

open Arxiv.BayesGames BigOperators BitstringEncoding KintaliPatternDefs

private lemma natAbs_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

private lemma sum_fin_get_eq_list_sum {α : Type*} (l : List α) (f : α → ℕ) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem, List.map_cons,
      List.sum_cons] at ih ⊢
    exact congrArg (f a + ·) ih

/-- Vertex Cramér minimization: on a nonempty bounded integer polytope `A x ≤ b` with entry bound
`B`, there exists a rational vertex `xQ : Fin k → ℚ` minimizing `x coord` with
`(xQ coord).den ≤ k! * B^k`. -/
lemma polytope_min_cramer {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) (b : Fin m → ℤ)
    (coord : Fin k) (B : ℕ) (hA_bd : ∀ i j, (A i j).natAbs ≤ B)
    (R : ℝ)
    (hP_ne : ∃ x : Fin k → ℝ, ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ))
    (hP_bdd : ∀ x : Fin k → ℝ, (∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) → ∀ j, |x j| ≤ R) :
    ∃ xQ : Fin k → ℚ,
      (∀ i, ∑ j, (A i j : ℚ) * xQ j ≤ (b i : ℚ)) ∧
      (∀ x : Fin k → ℝ, (∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) → (xQ coord : ℝ) ≤ x coord) ∧
      (xQ coord).den ≤ Nat.factorial k * B ^ k := by
  classical
  let P : Set (Fin k → ℝ) := {x | ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)}
  have hP_comp : IsCompact P := by
    have hBox : IsCompact (Set.pi Set.univ fun _ : Fin k => Set.Icc (-R) R) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : P ⊆ Set.pi Set.univ fun _ : Fin k => Set.Icc (-R) R := fun x hx j _ =>
      abs_le.mp (hP_bdd x hx j)
    have hclosed : IsClosed P := by
      have heq : P = ⋂ i : Fin m, {x : Fin k → ℝ | ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)} := by
        ext x; simp [P]
      rw [heq]
      exact isClosed_iInter fun i =>
        isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j))
          continuous_const
    exact hBox.of_isClosed_subset hclosed hsub
  obtain ⟨x0, hx0P, hx0min⟩ := hP_comp.exists_isMinOn hP_ne (continuous_apply coord).continuousOn
  let Mval : ℝ := x0 coord
  let F : Set (Fin k → ℝ) := {x ∈ P | x coord = Mval}
  have hF_ne : F.Nonempty := ⟨x0, hx0P, rfl⟩
  let Arow : Fin m → (Fin k → ℝ) := fun i j => (A i j : ℝ)
  let tight (x : Fin k → ℝ) : Finset (Fin m) :=
    Finset.univ.filter fun i => ∑ j, (A i j : ℝ) * x j = (b i : ℝ)
  let rk (x : Fin k → ℝ) : ℕ :=
    Module.finrank ℝ (Submodule.span ℝ (Arow '' (tight x : Set (Fin m))))
  have hrk_le : ∀ x, rk x ≤ k := fun x => by
    have := Submodule.finrank_le (Submodule.span ℝ (Arow '' (tight x : Set (Fin m))))
    simpa [Module.finrank_fin_fun] using this
  let rkSet : Finset ℕ := (Finset.range (k + 1)).filter fun r => ∃ x ∈ F, rk x = r
  have hrkSet_ne : rkSet.Nonempty :=
    ⟨rk x0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrk_le x0)), x0, ⟨hx0P, rfl⟩, rfl⟩⟩
  obtain ⟨xstar, hxstarF, hxstar_rk⟩ := (Finset.mem_filter.mp (Finset.max'_mem rkSet hrkSet_ne)).2
  have hxstar_maxrk : ∀ x ∈ F, rk x ≤ rk xstar := by
    intro x hxF
    rw [hxstar_rk]
    exact Finset.le_max' rkSet (rk x)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrk_le x)), x, hxF, rfl⟩)
  have hrk_full : rk xstar = k := by
    by_contra hne
    have hlt : rk xstar < k := lt_of_le_of_ne (hrk_le xstar) hne
    let S := Submodule.span ℝ (Arow '' (tight xstar : Set (Fin m)))
    let L' : (Fin k → ℝ) →ₗ[ℝ] (S →ₗ[ℝ] ℝ) :=
      { toFun := fun d =>
          { toFun := fun v => ∑ j, v.1 j * d j
            map_add' := fun v1 v2 => by simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c v => by
              simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
        map_add' := fun d1 d2 => by ext v; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c d => by
          ext v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
            LinearMap.smul_apply, RingHom.id_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L') := by
      have h1 := LinearMap.finrank_range_add_finrank_ker L'
      have h2 : Module.finrank ℝ (LinearMap.range L') ≤ Module.finrank ℝ (S →ₗ[ℝ] ℝ) :=
        Submodule.finrank_le _
      have h3 : Module.finrank ℝ (S →ₗ[ℝ] ℝ) = Module.finrank ℝ S := by
        rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
      have h4 : Module.finrank ℝ (Fin k → ℝ) = k := Module.finrank_fin_fun ℝ
      have hltS : Module.finrank ℝ S < k := hlt
      omega
    have hker_ne : LinearMap.ker L' ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨d, hd_ker, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hd_orth : ∀ v ∈ S, ∑ j, v j * d j = 0 := fun v hv => by
      have := LinearMap.congr_fun (LinearMap.mem_ker.mp hd_ker) ⟨v, hv⟩
      simpa [L'] using this
    have hd_tight : ∀ i ∈ tight xstar, ∑ j, (A i j : ℝ) * d j = 0 := fun i hi =>
      hd_orth (Arow i) (Submodule.subset_span ⟨i, hi, rfl⟩)
    have hd_coord : d coord = 0 := by
      by_contra hne0
      let Slack := (Finset.univ \ tight xstar).filter fun i => ∑ j, (A i j : ℝ) * d j ≠ 0
      let t0 : ℝ := if hSl : Slack.Nonempty then
          (Slack.image fun i => ((b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j) / |∑ j, (A i j : ℝ) * d j|).min'
            (hSl.image _)
        else 1
      have ht0_pos : 0 < t0 := by
        by_cases hSl : Slack.Nonempty
        · have hmem : t0 ∈ Slack.image fun i =>
              ((b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j) / |∑ j, (A i j : ℝ) * d j| := by
            simp only [t0, dite_eq_left hSl]; exact Finset.min'_mem _ _
          obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp hmem
          have hnt : i ∉ tight xstar := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
          have hne_ad : ∑ j, (A i j : ℝ) * d j ≠ 0 := (Finset.mem_filter.mp hi).2
          have hlt_i : ∑ j, (A i j : ℝ) * xstar j < (b i : ℝ) :=
            lt_of_le_of_ne (hxstarF.1 i) fun h => hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          rw [← hi_eq]
          exact div_pos (by linarith) (abs_pos.mpr hne_ad)
        · simp only [t0, dite_eq_right hSl]; exact zero_lt_one
      let sgn : ℝ := if 0 < d coord then -1 else 1
      let xnew : Fin k → ℝ := fun j => xstar j + (sgn * t0) * d j
      have hxnewP : xnew ∈ P := by
        intro i
        have hcalc : ∑ j, (A i j : ℝ) * xnew j =
            (∑ j, (A i j : ℝ) * xstar j) + (sgn * t0) * ∑ j, (A i j : ℝ) * d j := by
          simp only [xnew, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hcalc]
        by_cases hit : i ∈ tight xstar
        · rw [hd_tight i hit, mul_zero, add_zero]; exact hxstarF.1 i
        · by_cases had : ∑ j, (A i j : ℝ) * d j = 0
          · rw [had, mul_zero, add_zero]; exact hxstarF.1 i
          · have hiSl : i ∈ Slack :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hit⟩, had⟩
            have hle_t0 : t0 ≤ ((b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j) / |∑ j, (A i j : ℝ) * d j| := by
              have hSl : Slack.Nonempty := ⟨i, hiSl⟩
              simp only [t0, dite_eq_left hSl]
              exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hiSl)
            have h1 : t0 * |∑ j, (A i j : ℝ) * d j| ≤ (b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j :=
              (le_div_iff₀ (abs_pos.mpr had)).mp hle_t0
            have h2 : (sgn * t0) * ∑ j, (A i j : ℝ) * d j ≤ t0 * |∑ j, (A i j : ℝ) * d j| := by
              have hsgn : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> simp
              calc (sgn * t0) * ∑ j, (A i j : ℝ) * d j
                  ≤ |(sgn * t0) * ∑ j, (A i j : ℝ) * d j| := le_abs_self _
                _ = |sgn| * |t0| * |∑ j, (A i j : ℝ) * d j| := by simp [abs_mul]
                _ = t0 * |∑ j, (A i j : ℝ) * d j| := by rw [hsgn, abs_of_pos ht0_pos, one_mul]
            linarith
      have hlt_M : xnew coord < Mval := by
        have hneg_prod : sgn * d coord < 0 := by
          dsimp only [sgn]; split_ifs with h
          · linarith
          · have : d coord < 0 := lt_of_le_of_ne (not_lt.mp h) hne0; linarith
        dsimp only [xnew]; rw [hxstarF.2]
        have : (sgn * t0) * d coord < 0 := by
          have : (sgn * t0) * d coord = t0 * (sgn * d coord) := by ring
          rw [this]; exact mul_neg_of_pos_of_neg ht0_pos hneg_prod
        linarith
      have hge_M : Mval ≤ xnew coord := hx0min hxnewP
      linarith
    let PosRows := (Finset.univ \ tight xstar).filter fun i => 0 < ∑ j, (A i j : ℝ) * d j
    have hPos_ne : PosRows.Nonempty := by
      by_contra hempty
      have hle0 : ∀ i, ∑ j, (A i j : ℝ) * d j ≤ 0 := by
        intro i
        by_cases hit : i ∈ tight xstar
        · rw [hd_tight i hit]
        · by_contra hgt; push Not at hgt
          exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hit⟩, hgt⟩⟩
      obtain ⟨j0, hj0⟩ : ∃ j0, d j0 ≠ 0 := by
        by_contra h; push Not at h; exact hd_ne (funext h)
      let T : ℝ := (R + |xstar j0| + 1) / |d j0|
      have hT_nn : 0 ≤ T := by
        have hR0 : 0 ≤ R := le_trans (abs_nonneg (xstar j0)) (hP_bdd xstar hxstarF.1 j0)
        exact div_nonneg (by linarith [abs_nonneg (xstar j0)]) (abs_nonneg (d j0))
      let xT : Fin k → ℝ := fun j => xstar j + T * d j
      have hxTP : xT ∈ P := by
        intro i
        have hcalc : ∑ j, (A i j : ℝ) * xT j =
            (∑ j, (A i j : ℝ) * xstar j) + T * ∑ j, (A i j : ℝ) * d j := by
          simp only [xT, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hcalc]
        have : T * ∑ j, (A i j : ℝ) * d j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT_nn (hle0 i)
        linarith [hxstarF.1 i]
      have hbddT := hP_bdd xT hxTP j0
      have hcalcT : T * |d j0| = R + |xstar j0| + 1 := div_mul_cancel₀ _ (abs_ne_zero.mpr hj0)
      have htri : T * |d j0| ≤ |xT j0| + |xstar j0| := by
        have : T * d j0 = xT j0 - xstar j0 := by simp [xT]
        calc T * |d j0| = |T * d j0| := by rw [abs_mul, abs_of_nonneg hT_nn]
          _ = |xT j0 - xstar j0| := by rw [this]
          _ ≤ |xT j0| + |xstar j0| := abs_sub _ _
      linarith
    let stepLen : Fin m → ℝ := fun i =>
      ((b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j) / (∑ j, (A i j : ℝ) * d j)
    obtain ⟨ihit, hihit_mem, hihit_min⟩ := PosRows.exists_min_image stepLen hPos_ne
    have hihit_nt : ihit ∉ tight xstar := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hihit_mem).1).2
    have hihit_pos : 0 < ∑ j, (A ihit j : ℝ) * d j := (Finset.mem_filter.mp hihit_mem).2
    let tstar : ℝ := stepLen ihit
    have htstar_pos : 0 < tstar := by
      have hlt_i : ∑ j, (A ihit j : ℝ) * xstar j < (b ihit : ℝ) :=
        lt_of_le_of_ne (hxstarF.1 ihit) fun h => hihit_nt (Finset.mem_filter.mpr ⟨Finset.mem_univ ihit, h⟩)
      exact div_pos (by linarith) hihit_pos
    let x' : Fin k → ℝ := fun j => xstar j + tstar * d j
    have hx'P : x' ∈ P := by
      intro i
      have hcalc : ∑ j, (A i j : ℝ) * x' j =
          (∑ j, (A i j : ℝ) * xstar j) + tstar * ∑ j, (A i j : ℝ) * d j := by
        simp only [x', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hcalc]
      by_cases hit : i ∈ tight xstar
      · rw [hd_tight i hit, mul_zero, add_zero]; exact hxstarF.1 i
      · by_cases hpos : 0 < ∑ j, (A i j : ℝ) * d j
        · have hiPos : i ∈ PosRows :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hit⟩, hpos⟩
          have hle := hihit_min i hiPos
          have := (le_div_iff₀ hpos).mp hle
          linarith
        · have hle0 : ∑ j, (A i j : ℝ) * d j ≤ 0 := not_lt.mp hpos
          have : tstar * ∑ j, (A i j : ℝ) * d j ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt htstar_pos) hle0
          linarith [hxstarF.1 i]
    have hx'F : x' ∈ F := ⟨hx'P, by simp [x', hd_coord, hxstarF.2]⟩
    have htight_sub : tight xstar ⊆ tight x' := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      have hcalc : ∑ j, (A i j : ℝ) * x' j =
          (∑ j, (A i j : ℝ) * xstar j) + tstar * ∑ j, (A i j : ℝ) * d j := by
        simp only [x', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hcalc, hd_tight i hi, mul_zero, add_zero]
      exact (Finset.mem_filter.mp hi).2
    have hihit_tight' : ihit ∈ tight x' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ ihit, ?_⟩
      have hcalc : ∑ j, (A ihit j : ℝ) * x' j =
          (∑ j, (A ihit j : ℝ) * xstar j) + tstar * ∑ j, (A ihit j : ℝ) * d j := by
        simp only [x', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hcalc]
      have hmul : tstar * ∑ j, (A ihit j : ℝ) * d j = (b ihit : ℝ) - ∑ j, (A ihit j : ℝ) * xstar j :=
        div_mul_cancel₀ _ (ne_of_gt hihit_pos)
      linarith
    have hS_lt : S < Submodule.span ℝ (Arow '' (tight x' : Set (Fin m))) := by
      refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr htight_sub))) ?_
      intro heq
      have hmemS : Arow ihit ∈ S := heq ▸ Submodule.subset_span ⟨ihit, hihit_tight', rfl⟩
      linarith [hd_orth (Arow ihit) hmemS]
    have hrk_lt : rk xstar < rk x' := Submodule.finrank_lt_finrank_of_lt hS_lt
    linarith [hxstar_maxrk x' hx'F]
  have hspan_top : Submodule.span ℝ (Arow '' (tight xstar : Set (Fin m))) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hrk_full)
  obtain ⟨s_sub, hs_sub, hs_basis⟩ :=
    exists_linearIndependent ℝ (Arow '' (tight xstar : Set (Fin m)))
  have hs_span : Submodule.span ℝ s_sub = ⊤ := by rw [hs_basis.1, hspan_top]
  have hs_fin : s_sub.Finite := ((tight xstar).finite_toSet.image Arow).subset hs_sub
  let _ : Fintype s_sub := hs_fin.fintype
  let bas : Module.Basis s_sub ℝ (Fin k → ℝ) :=
    Module.Basis.mk hs_basis.2 (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span])
  have hs_card : Fintype.card s_sub = k := by
    have := Module.finrank_eq_card_basis bas
    rw [Module.finrank_fin_fun] at this; exact this.symm
  let eBasis : Fin k ≃ s_sub := (Fintype.equivFinOfCardEq hs_card).symm
  have hchoose : ∀ r : Fin k, ∃ i ∈ tight xstar, Arow i = (eBasis r).1 := fun r => by
    obtain ⟨i, hi, heq⟩ := hs_sub (eBasis r).2; exact ⟨i, hi, heq⟩
  choose σ hσ_tight hσ_eq using hchoose
  let Mℤ : Matrix (Fin k) (Fin k) ℤ := fun r j => A (σ r) j
  let Mℝ : Matrix (Fin k) (Fin k) ℝ := fun r j => (A (σ r) j : ℝ)
  let rhsℤ : Fin k → ℤ := fun r => b (σ r)
  let rhsℝ : Fin k → ℝ := fun r => (b (σ r) : ℝ)
  have hMℝ_eq : Mℝ = Mℤ.map (Int.castRingHom ℝ) := by ext r j; rfl
  have hMℝ_li : LinearIndependent ℝ (fun r : Fin k => Mℝ r) := by
    have hfun : (fun r : Fin k => Mℝ r) = (fun v : s_sub => v.1) ∘ eBasis := by
      ext r j; exact congrFun (hσ_eq r) j
    rw [hfun]; exact hs_basis.2.comp eBasis eBasis.injective
  have hMℝ_det : Mℝ.det ≠ 0 := by
    intro hdet0
    have hnot : ¬ LinearIndependent ℝ Mℝ.row := by
      rw [Matrix.linearIndependent_row_iff_isUnit]
      intro hu
      obtain ⟨Bmat, hBmat⟩ := hu.exists_left_inv
      have h1 := congrArg Matrix.det hBmat
      rw [Matrix.det_mul, Matrix.det_one, hdet0, mul_zero] at h1
      exact one_ne_zero h1.symm
    exact hnot hMℝ_li
  have hMℤ_det : Mℤ.det ≠ 0 := by
    intro h0
    have hmap : ((Mℤ.det : ℤ) : ℝ) = Mℝ.det := by
      rw [hMℝ_eq]; exact (Int.castRingHom ℝ).map_det Mℤ
    rw [h0, Int.cast_zero] at hmap; exact hMℝ_det hmap.symm
  have hmul_xstar : Mℝ.mulVec xstar = rhsℝ := by
    ext r; simp only [Matrix.mulVec, dotProduct, Mℝ, rhsℝ]
    exact (Finset.mem_filter.mp (hσ_tight r)).2
  have hcramer_eq : Mℝ.det • xstar = Mℝ.cramer rhsℝ := by
    have h1 : Mℝ.mulVec (Mℝ.cramer rhsℝ) = Mℝ.det • rhsℝ := Matrix.mulVec_cramer Mℝ rhsℝ
    have h2 : Mℝ.mulVec (Mℝ.det • xstar) = Mℝ.det • rhsℝ := by rw [Matrix.mulVec_smul, hmul_xstar]
    have h3 : Mℝ.mulVec (Mℝ.det • xstar - Mℝ.cramer rhsℝ) = 0 := by
      rw [Matrix.mulVec_sub, h2, h1, sub_self]
    have hinv : Mℝ⁻¹ * Mℝ = 1 := Matrix.nonsing_inv_mul Mℝ (isUnit_iff_ne_zero.mpr hMℝ_det)
    have h4 : Mℝ.det • xstar - Mℝ.cramer rhsℝ = 0 := by
      calc Mℝ.det • xstar - Mℝ.cramer rhsℝ
          = (1 : Matrix (Fin k) (Fin k) ℝ).mulVec (Mℝ.det • xstar - Mℝ.cramer rhsℝ) := by simp
        _ = (Mℝ⁻¹ * Mℝ).mulVec (Mℝ.det • xstar - Mℝ.cramer rhsℝ) := by rw [hinv]
        _ = Mℝ⁻¹.mulVec (Mℝ.mulVec (Mℝ.det • xstar - Mℝ.cramer rhsℝ)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h3, Matrix.mulVec_zero]
    exact sub_eq_zero.mp h4
  let xQ : Fin k → ℚ := fun j => Rat.divInt (Mℤ.cramer rhsℤ j) Mℤ.det
  have hxQ_val : ∀ j : Fin k, (xQ j : ℝ) = xstar j := by
    intro j
    have hcram_cast : ((Mℤ.cramer rhsℤ j : ℤ) : ℝ) = Mℝ.cramer rhsℝ j := by
      simp only [Matrix.cramer_apply]
      have hupd : Mℝ.updateCol j rhsℝ = (Mℤ.updateCol j rhsℤ).map (Int.castRingHom ℝ) := by
        ext r col
        simp only [Matrix.map_apply, Matrix.updateCol_apply, Int.coe_castRingHom]
        by_cases hj : col = j <;> simp [hj, rhsℝ, rhsℤ, Mℝ, Mℤ]
      rw [hupd]; exact (Int.castRingHom ℝ).map_det (Mℤ.updateCol j rhsℤ)
    have hdet_cast : ((Mℤ.det : ℤ) : ℝ) = Mℝ.det := by
      rw [hMℝ_eq]; exact (Int.castRingHom ℝ).map_det Mℤ
    have hcoord : Mℝ.det * xstar j = Mℝ.cramer rhsℝ j := by simpa using congrFun hcramer_eq j
    have hdiv : (xQ j : ℝ) = ((Mℤ.cramer rhsℤ j : ℤ) : ℝ) / ((Mℤ.det : ℤ) : ℝ) := by
      simp only [xQ, Rat.divInt_eq_div]; push_cast; rfl
    rw [hdiv, hcram_cast, hdet_cast, ← hcoord, mul_div_cancel_left₀ _ hMℝ_det]
  have hdet_bound : Mℤ.det.natAbs ≤ Nat.factorial k * B ^ k := by
    rw [Matrix.det_apply]
    calc (∑ π : Equiv.Perm (Fin k), Equiv.Perm.sign π • ∏ r : Fin k, Mℤ (π r) r).natAbs
        ≤ ∑ π : Equiv.Perm (Fin k), (Equiv.Perm.sign π • ∏ r : Fin k, Mℤ (π r) r).natAbs :=
            Int.natAbs_sum_le _ _
      _ ≤ ∑ _π : Equiv.Perm (Fin k), B ^ k := by
            refine Finset.sum_le_sum fun π _ => ?_
            have hsign : (Equiv.Perm.sign π • ∏ r : Fin k, Mℤ (π r) r).natAbs =
                (∏ r : Fin k, Mℤ (π r) r).natAbs := by
              rw [Units.smul_def, zsmul_eq_mul, Int.natAbs_mul]
              rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
            rw [hsign, natAbs_finset_prod]
            calc ∏ r : Fin k, (Mℤ (π r) r).natAbs
                ≤ ∏ _r : Fin k, B := Finset.prod_le_prod
                    (fun r _ => hA_bd (σ (π r)) r)
              _ = B ^ k := by simp
      _ = Nat.factorial k * B ^ k := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  have hq_den : (xQ coord).den ≤ Nat.factorial k * B ^ k := by
    have hdvd : ((xQ coord).den : ℤ) ∣ Mℤ.det := Rat.den_dvd (Mℤ.cramer rhsℤ coord) Mℤ.det
    have hdvd_nat : (xQ coord).den ∣ Mℤ.det.natAbs := Int.ofNat_dvd_left.mp hdvd
    exact le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hMℤ_det) hdvd_nat) hdet_bound
  refine ⟨xQ, fun i => ?_, fun x hx => ?_, hq_den⟩
  · have hreal : ∑ j, (A i j : ℝ) * (xQ j : ℝ) ≤ (b i : ℝ) := by
      simp_rw [hxQ_val]; exact hxstarF.1 i
    exact_mod_cast hreal
  · rw [hxQ_val coord, hxstarF.2]; exact hx0min hx

/- ### `BitstringEncoding` Bounds for `GameInput` -/

private lemma encodePosNum_lt_two_pow : ∀ n : PosNum, (n : ℕ) < 2 ^ (Computability.encodePosNum n).length
  | PosNum.one => by simp [Computability.encodePosNum]
  | PosNum.bit0 m => by
    have ih := encodePosNum_lt_two_pow m
    simp only [Computability.encodePosNum, List.length_cons, pow_succ, PosNum.cast_bit0]; omega
  | PosNum.bit1 m => by
    have ih := encodePosNum_lt_two_pow m
    simp only [Computability.encodePosNum, List.length_cons, pow_succ, PosNum.cast_bit1]; omega

private lemma nat_lt_two_pow_bitEncode (n : ℕ) :
    n < 2 ^ (BitstringEncoding.bitEncode n).length := by
  change n < 2 ^ (Computability.encodeNat n).length
  unfold Computability.encodeNat
  have hcast : ((n : Num) : ℕ) = n := Num.to_of_nat n
  rw [← hcast]
  cases h : (n : Num) with
  | zero => simp [Computability.encodeNum]
  | pos m => simpa [Computability.encodeNum] using encodePosNum_lt_two_pow m

private lemma bitEncode_prod_length {α β : Type*} [BitstringEncoding α] [BitstringEncoding β] (p : α × β) :
    (BitstringEncoding.bitEncode p).length =
    2 * (BitstringEncoding.bitEncode p.1).length + 1 + (BitstringEncoding.bitEncode p.2).length := by
  change (BitstringEncoding.delimit (BitstringEncoding.bitEncode p.1) ++
    BitstringEncoding.bitEncode p.2).length = _
  rw [List.length_append, BitstringEncoding.length_delimit]

private lemma bitEncode_list_length_ge_len {α : Type*} [BitstringEncoding α] (l : List α) :
    l.length ≤ (BitstringEncoding.bitEncode l).length := by
  change l.length ≤ (((l.map BitstringEncoding.bitEncode).map BitstringEncoding.delimit).flatten).length
  simpa using BitstringEncoding.length_le_length_flatten_delimit (l.map BitstringEncoding.bitEncode)

private lemma bitEncode_list_sum_le {α : Type*} [BitstringEncoding α] (l : List α) :
    (l.map fun x => (BitstringEncoding.bitEncode x).length).sum ≤
      (BitstringEncoding.bitEncode l).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    change (BitstringEncoding.bitEncode a).length +
        (t.map fun x => (BitstringEncoding.bitEncode x).length).sum ≤
      (BitstringEncoding.delimit (BitstringEncoding.bitEncode a) ++
        BitstringEncoding.bitEncode t).length
    rw [List.length_append, BitstringEncoding.length_delimit]; omega

private lemma bitEncode_list_get_le {α : Type*} [BitstringEncoding α] (l : List α) (i : Fin l.length) :
    (BitstringEncoding.bitEncode (l.get i)).length ≤ (BitstringEncoding.bitEncode l).length := by
  have hmem : (BitstringEncoding.bitEncode (l.get i)).length ∈
      l.map (fun x => (BitstringEncoding.bitEncode x).length) :=
    List.mem_map_of_mem (List.get_mem l i)
  exact le_trans (List.le_sum_of_mem hmem) (bitEncode_list_sum_le l)

private lemma rat_num_lt_two_pow_bitEncode (q : ℚ) :
    q.num.natAbs < 2 ^ (BitstringEncoding.bitEncode q).length := by
  have h1 := bitEncode_prod_length (q.num, q.den)
  have h2 := bitEncode_prod_length (q.num.toNat, (-q.num).toNat)
  dsimp only at h1 h2
  have h3 := nat_lt_two_pow_bitEncode q.num.toNat
  have h4 := nat_lt_two_pow_bitEncode (-q.num).toNat
  change (BitstringEncoding.bitEncode q).length = _ at h1
  change (BitstringEncoding.bitEncode q.num).length = _ at h2
  have hlen1 : (BitstringEncoding.bitEncode q.num.toNat).length ≤ (BitstringEncoding.bitEncode q).length := by omega
  have hlen2 : (BitstringEncoding.bitEncode (-q.num).toNat).length ≤ (BitstringEncoding.bitEncode q).length := by omega
  rcases le_or_gt 0 q.num with hnn | hneg
  · have heq : q.num.natAbs = q.num.toNat := by omega
    rw [heq]; exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) hlen1)
  · have heq : q.num.natAbs = (-q.num).toNat := by omega
    rw [heq]; exact lt_of_lt_of_le h4 (Nat.pow_le_pow_right (by norm_num) hlen2)

private lemma rat_den_lt_two_pow_bitEncode (q : ℚ) :
    q.den < 2 ^ (BitstringEncoding.bitEncode q).length := by
  have h1 := bitEncode_prod_length (q.num, q.den)
  dsimp only at h1
  change (BitstringEncoding.bitEncode q).length = _ at h1
  exact lt_of_lt_of_le (nat_lt_two_pow_bitEncode q.den)
    (Nat.pow_le_pow_right (by norm_num) (by omega))

private lemma payoffPair_bounds (p : PayoffPair) (L : ℕ) (hL : (BitstringEncoding.bitEncode p).length ≤ L) :
    p.1.den * p.2.den ≤ 2 ^ L ∧
    (p.2.num * p.1.den - p.1.num * p.2.den).natAbs ≤ 2 ^ (2 * L) ∧
    (p.2 - p.1).den ≤ 2 ^ L ∧
    (p.2 - p.1).num.natAbs ≤ 2 ^ (2 * L) := by
  rcases p with ⟨u0, u1⟩
  have hpair_eq := bitEncode_prod_length (u0, u1)
  dsimp only at hpair_eq
  have hd0 := rat_den_lt_two_pow_bitEncode u0
  have hd1 := rat_den_lt_two_pow_bitEncode u1
  have hn0 := rat_num_lt_two_pow_bitEncode u0
  have hn1 := rat_num_lt_two_pow_bitEncode u1
  have hprod_den : u0.den * u1.den ≤ 2 ^ L := by
    calc u0.den * u1.den ≤ 2 ^ (BitstringEncoding.bitEncode u0).length *
          2 ^ (BitstringEncoding.bitEncode u1).length :=
            Nat.mul_le_mul (le_of_lt hd0) (le_of_lt hd1)
      _ = 2 ^ ((BitstringEncoding.bitEncode u0).length + (BitstringEncoding.bitEncode u1).length) :=
            (pow_add 2 _ _).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcross_le : (u1.num * u0.den - u0.num * u1.den).natAbs ≤ 2 ^ (2 * L) := by
    have htri : (u1.num * u0.den - u0.num * u1.den).natAbs ≤
        u1.num.natAbs * u0.den + u0.num.natAbs * u1.den := by
      calc (u1.num * u0.den - u0.num * u1.den).natAbs
          ≤ (u1.num * u0.den).natAbs + (u0.num * u1.den).natAbs := Int.natAbs_sub_le _ _
        _ = u1.num.natAbs * u0.den + u0.num.natAbs * u1.den := by simp [Int.natAbs_mul]
    have hlen_u1 : (BitstringEncoding.bitEncode u1).length ≤ L := by omega
    have hlen_u0 : (BitstringEncoding.bitEncode u0).length ≤ L - 1 := by omega
    have hterm1 : u1.num.natAbs * u0.den < 2 ^ L * 2 ^ (L - 1) :=
      Nat.mul_lt_mul'' (lt_of_lt_of_le hn1 (Nat.pow_le_pow_right (by norm_num) hlen_u1))
        (lt_of_lt_of_le hd0 (Nat.pow_le_pow_right (by norm_num) hlen_u0))
    have hterm2 : u0.num.natAbs * u1.den < 2 ^ (L - 1) * 2 ^ L :=
      Nat.mul_lt_mul'' (lt_of_lt_of_le hn0 (Nat.pow_le_pow_right (by norm_num) hlen_u0))
        (lt_of_lt_of_le hd1 (Nat.pow_le_pow_right (by norm_num) hlen_u1))
    have hLpos : 1 ≤ L := by omega
    have hpow_eq : 2 ^ L * 2 ^ (L - 1) + 2 ^ (L - 1) * 2 ^ L = 2 ^ (2 * L) := by
      have h1 : 2 ^ (L - 1) * 2 ^ L = 2 ^ L * 2 ^ (L - 1) := Nat.mul_comm _ _
      rw [h1, ← two_mul, ← mul_assoc, ← pow_succ', ← pow_add]; congr 1; omega
    omega
  have hdiff_eq : u1 - u0 = Rat.divInt (u1.num * u0.den - u0.num * u1.den) (u1.den * u0.den) := by
    rw [Rat.divInt_eq_div]
    have hd1ne : (u1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u1.den_nz
    have hd0ne : (u0.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u0.den_nz
    conv_lhs => rw [← Rat.num_div_den u1, ← Rat.num_div_den u0]
    push_cast; field_simp [hd1ne, hd0ne]
  have hden_dvd : (u1 - u0).den ∣ u1.den * u0.den := by
    rw [hdiff_eq]
    have h := Rat.den_dvd (u1.num * u0.den - u0.num * u1.den) ((u1.den * u0.den : ℕ) : ℤ)
    exact Int.ofNat_dvd.mp (by simpa using h)
  have hden_pos : 0 < u1.den * u0.den := Nat.mul_pos u1.den_pos u0.den_pos
  have hden_le : (u1 - u0).den ≤ 2 ^ L :=
    le_trans (Nat.le_of_dvd hden_pos hden_dvd) (by simpa [Nat.mul_comm] using hprod_den)
  have hnum_le : (u1 - u0).num.natAbs ≤ 2 ^ (2 * L) := by
    have hrat_eq : ((u1 - u0).num : ℤ) * (u1.den * u0.den : ℤ) =
        (u1.num * u0.den - u0.num * u1.den) * ((u1 - u0).den : ℤ) := by
      have hq : ((u1 - u0).num : ℚ) / ((u1 - u0).den : ℚ) =
          ((u1.num * u0.den - u0.num * u1.den : ℤ) : ℚ) / ((u1.den * u0.den : ℕ) : ℚ) := by
        rw [Rat.num_div_den, hdiff_eq, Rat.divInt_eq_div]; push_cast; rfl
      have hdne1 : ((u1 - u0).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (u1 - u0).den_nz
      have hdne2 : ((u1.den * u0.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos)
      rw [div_eq_div_iff hdne1 hdne2] at hq; exact_mod_cast hq
    have habs_eq : (u1 - u0).num.natAbs * (u1.den * u0.den) =
        (u1.num * u0.den - u0.num * u1.den).natAbs * (u1 - u0).den := by
      have := congrArg Int.natAbs hrat_eq; simpa [Int.natAbs_mul] using this
    have hden_le' : (u1 - u0).den ≤ u1.den * u0.den := Nat.le_of_dvd hden_pos hden_dvd
    have hnum_le_raw : (u1 - u0).num.natAbs ≤ (u1.num * u0.den - u0.num * u1.den).natAbs := by
      have : (u1 - u0).num.natAbs * (u1.den * u0.den) ≤
          (u1.num * u0.den - u0.num * u1.den).natAbs * (u1.den * u0.den) := by
        rw [habs_eq]; exact Nat.mul_le_mul_left _ hden_le'
      exact Nat.le_of_mul_le_mul_right this hden_pos
    exact le_trans hnum_le_raw hcross_le
  exact ⟨hprod_den, hcross_le, hden_le, hnum_le⟩

private lemma gameInput_bounds (g : GameInput) (hg : g.Valid) :
    let L := (BitstringEncoding.bitEncode g).length
    1 ≤ L ∧ g.numTargets ≤ L ∧ g.numTypes ≤ L ∧
    (∏ θ : Fin g.numTypes, (g.prior θ).den) ≤ 2 ^ L ∧
    (∀ t : Fin g.numTargets,
      ((g.defenderPayoff t).2 - (g.defenderPayoff t).1).den ≤ 2 ^ L ∧
      ((g.defenderPayoff t).2 - (g.defenderPayoff t).1).num.natAbs ≤ 2 ^ (2 * L)) ∧
    (∀ (θ : Fin g.numTypes) (t : Fin g.numTargets),
      (g.attackerPayoff θ t).1.den * (g.attackerPayoff θ t).2.den ≤ 2 ^ L ∧
      ((g.attackerPayoff θ t).2.num * (g.attackerPayoff θ t).1.den -
        (g.attackerPayoff θ t).1.num * (g.attackerPayoff θ t).2.den).natAbs ≤ 2 ^ (2 * L)) := by
  intro L
  have hL1 := bitEncode_prod_length g
  have hL2 := bitEncode_prod_length g.2
  have htargets_le : (BitstringEncoding.bitEncode g.2.1).length ≤ L := by omega
  have htypes_le : (BitstringEncoding.bitEncode g.2.2).length ≤ L := by omega
  refine ⟨by omega, le_trans (bitEncode_list_length_ge_len g.2.1) htargets_le,
    le_trans (bitEncode_list_length_ge_len g.2.2) htypes_le, ?_, ?_, ?_⟩
  · have hprod_le : ∏ θ : Fin g.numTypes, (g.prior θ).den ≤
        ∏ θ : Fin g.numTypes, 2 ^ (BitstringEncoding.bitEncode (g.2.2.get θ)).length := by
      refine Finset.prod_le_prod fun θ _ => ?_
      have h1 := le_of_lt (rat_den_lt_two_pow_bitEncode (g.prior θ))
      have h2 : (BitstringEncoding.bitEncode (g.prior θ)).length ≤
          (BitstringEncoding.bitEncode (g.2.2.get θ)).length := by
        have := bitEncode_prod_length (g.2.2.get θ)
        change (BitstringEncoding.bitEncode (g.2.2.get θ).1).length ≤ _; omega
      exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) h2)
    rw [Finset.prod_pow_eq_pow_sum] at hprod_le
    have hsum_le : ∑ θ : Fin g.numTypes, (BitstringEncoding.bitEncode (g.2.2.get θ)).length ≤ L := by
      have hlist : ∑ θ : Fin g.numTypes, (BitstringEncoding.bitEncode (g.2.2.get θ)).length =
          (g.2.2.map fun x => (BitstringEncoding.bitEncode x).length).sum :=
        sum_fin_get_eq_list_sum g.2.2 (fun x => (BitstringEncoding.bitEncode x).length)
      rw [hlist]
      exact le_trans (bitEncode_list_sum_le g.2.2) htypes_le
    exact le_trans hprod_le (Nat.pow_le_pow_right (by norm_num) hsum_le)
  · intro t
    have hpair_le : (BitstringEncoding.bitEncode (g.defenderPayoff t)).length ≤ L :=
      le_trans (bitEncode_list_get_le g.2.1 t) htargets_le
    obtain ⟨_, _, h1, h2⟩ := payoffPair_bounds (g.defenderPayoff t) L hpair_le
    exact ⟨h1, h2⟩
  · intro θ t
    have hrow_len : (g.attackerPayoffs θ).length = g.numTargets := (hg.2.2.2.2 θ).2.1
    have hget_eq : g.attackerPayoff θ t = (g.attackerPayoffs θ).get ⟨t.val, by omega⟩ := by
      simp only [GameInput.attackerPayoff, List.getElem?_eq_getElem (by omega : t.val < (g.attackerPayoffs θ).length),
        Option.getD_some]; rfl
    have h1 : (BitstringEncoding.bitEncode (g.attackerPayoff θ t)).length ≤
        (BitstringEncoding.bitEncode (g.attackerPayoffs θ)).length := by
      rw [hget_eq]; exact bitEncode_list_get_le (g.attackerPayoffs θ) ⟨t.val, by omega⟩
    have h2 : (BitstringEncoding.bitEncode (g.attackerPayoffs θ)).length ≤
        (BitstringEncoding.bitEncode (g.2.2.get θ)).length := by
      have := bitEncode_prod_length (g.2.2.get θ)
      change (BitstringEncoding.bitEncode (g.2.2.get θ).2).length ≤ _; omega
    have h3 : (BitstringEncoding.bitEncode (g.2.2.get θ)).length ≤ L :=
      le_trans (bitEncode_list_get_le g.2.2 θ) htypes_le
    obtain ⟨ha, hb, _, _⟩ := payoffPair_bounds (g.attackerPayoff θ t) L (le_trans h1 (le_trans h2 h3))
    exact ⟨ha, hb⟩

/- ### Exact Recovery from an `etaDef g`-Relaxed Equilibrium (Kintali Lemma 2) -/

set_option maxHeartbeats 800000 in
theorem patLP_complete (g : GameInput) (hg : g.Valid) (x : List ℚ)
    (hrel : ∃ (q : Fin g.numTypes → Fin g.numTargets → ℚ) (lam : ℚ),
      let c (t : Fin g.numTargets) := x[t.val]?.getD 0
      let u (θ : Fin g.numTypes) (t : Fin g.numTargets) :=
        (1 - c t) * (g.attackerPayoff θ t).1 + c t * (g.attackerPayoff θ t).2
      let p (t : Fin g.numTargets) :=
        (∑ θ : Fin g.numTypes, q θ t) * ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)
      x.length = g.numTargets ∧ (∑ t, c t) = (g.1 : ℚ) ∧
      (∀ t, 0 ≤ c t ∧ c t ≤ 1) ∧ 0 ≤ lam ∧
      (∀ θ, (∑ t, q θ t) = g.prior θ ∧ ∀ t, 0 ≤ q θ t) ∧
      (∀ θ t s, 0 < q θ t → u θ s ≤ u θ t + etaDef g) ∧
      (∀ t, 0 < c t → lam ≤ p t + etaDef g) ∧ (∀ t, c t < 1 → p t ≤ lam + etaDef g)) :
    ∃ y : List ℚ, y.length = (patLPDef (g, x)).1 ∧
      ∀ r ∈ (patLPDef (g, x)).2,
        (∑ j : Fin (patLPDef (g, x)).1, r.1[j.val]?.getD 0 * y[j.val]?.getD 0) ≤ r.2 := by
  classical
  set m := g.numTargets
  set n := g.numTypes
  have hm : g.2.1.length = m := rfl
  have hn : g.2.2.length = n := rfl
  set L := (BitstringEncoding.bitEncode g).length
  obtain ⟨hL1, hm_le, hn_le, hDprior_le, hd_bd, ha_bd⟩ := gameInput_bounds g hg
  obtain ⟨q0, lam0, hx_len, hcx_sum, hcx_bnds, hlam0_nn, hq0_spec, hq0_br, hcx_ge, hcx_le⟩ := hrel
  dsimp only at hcx_sum hcx_bnds hq0_spec hq0_br hcx_ge hcx_le
  -- Reference target `jRef θ : Fin m` for each type `θ`
  let jRef (θ : Fin n) : Fin m := ⟨bestTarget g x θ.val, (bestTarget_spec g hg x θ.val).1⟩
  have hjRef_max : ∀ (θ : Fin n) (s : Fin m),
      (1 - x[s.val]?.getD 0) * (g.attackerPayoff θ s).1 + x[s.val]?.getD 0 * (g.attackerPayoff θ s).2 ≤
      (1 - x[(jRef θ).val]?.getD 0) * (g.attackerPayoff θ (jRef θ)).1 +
        x[(jRef θ).val]?.getD 0 * (g.attackerPayoff θ (jRef θ)).2 := by
    intro θ s
    rw [← atkUtil_eq g x θ s, ← atkUtil_eq g x θ (jRef θ)]
    exact (bestTarget_spec g hg x θ.val).2 s.val s.isLt
  -- Defender payoff differences `d_t` and upper bound `≤ 2^(2*L)`
  let dtQ (t : Fin m) : ℚ := (g.defenderPayoff t).2 - (g.defenderPayoff t).1
  have hdt_nn : ∀ t : Fin m, 0 ≤ dtQ t := fun t => sub_nonneg.mpr (hg.2.2.2.1 t)
  have hdt_le : ∀ t : Fin m, dtQ t ≤ ((2 ^ (2 * L) : ℕ) : ℚ) := by
    intro t
    have hnum := (hd_bd t).2
    rw [← Rat.num_div_den (dtQ t)]
    have hden1 : (1 : ℚ) ≤ ((dtQ t).den : ℚ) := by exact_mod_cast (dtQ t).den_pos
    have hden_pos : (0 : ℚ) < ((dtQ t).den : ℚ) := by exact_mod_cast (dtQ t).den_pos
    have hnum_le : ((dtQ t).num : ℚ) ≤ ((2 ^ (2 * L) : ℕ) : ℚ) := by
      have h1 : ((dtQ t).num : ℚ) ≤ ((dtQ t).num.natAbs : ℚ) := by
        simpa using (Int.cast_le (R := ℚ)).mpr (Int.le_natAbs (a := (dtQ t).num))
      exact le_trans h1 (by exact_mod_cast hnum)
    rw [div_le_iff₀ hden_pos]
    have hpow_nn : (0 : ℚ) ≤ ((2 ^ (2 * L) : ℕ) : ℚ) := by positivity
    nlinarith
  -- Construct conditional strategy `σ0` matching `q0` on positive-prior types and `jRef` on zero-prior types
  let σ0 (θ : Fin n) (t : Fin m) : ℚ :=
    if g.prior θ = 0 then (if t = jRef θ then 1 else 0) else q0 θ t / g.prior θ
  have hσ0_nn : ∀ θ t, 0 ≤ σ0 θ t := by
    intro θ t; dsimp only [σ0]; split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact div_nonneg ((hq0_spec θ).2 t) (hg.2.2.2.2 θ).1
  have hσ0_sum : ∀ θ, (∑ t : Fin m, σ0 θ t) = 1 := by
    intro θ; dsimp only [σ0]; split_ifs with h0
    · simp
    · rw [← Finset.sum_div, (hq0_spec θ).1, div_self h0]
  have hσ0_prior : ∀ θ t, g.prior θ * σ0 θ t = q0 θ t := by
    intro θ t; dsimp only [σ0]
    by_cases h0 : g.prior θ = 0
    · have hq0 : q0 θ t = 0 := by
        have hle : q0 θ t ≤ ∑ s : Fin m, q0 θ s :=
          Finset.single_le_sum (fun s _ => (hq0_spec θ).2 s) (Finset.mem_univ t)
        linarith [(hq0_spec θ).1, (hq0_spec θ).2 t]
      simp [h0, hq0]
    · simp only [h0, ↓reduceIte]
      exact mul_div_cancel₀ _ h0
  have hσ0_supp : ∀ θ t, isMarked g x (etaDef g) θ.val t.val = false → σ0 θ t = 0 := by
    intro θ t hnm
    have hnot : ¬ (atkUtil g x θ.val (bestTarget g x θ.val) ≤ atkUtil g x θ.val t.val + etaDef g) := by
      intro hc; simp [isMarked, hc] at hnm
    dsimp only [σ0]; split_ifs with h0 heq
    · exfalso; apply hnot
      have ht_eq : t.val = bestTarget g x θ.val := congrArg Fin.val heq
      rw [ht_eq]; linarith [etaDef_pos g]
    · rfl
    · have hq0_zero : q0 θ t = 0 := by
        by_contra hne
        have hpos : 0 < q0 θ t := lt_of_le_of_ne ((hq0_spec θ).2 t) (Ne.symm hne)
        have hbr := hq0_br θ t (jRef θ) hpos
        rw [← atkUtil_eq g x θ (jRef θ), ← atkUtil_eq g x θ t] at hbr
        exact hnot hbr
      rw [hq0_zero, zero_div]
  -- Clamped threshold `lam1 := min lam0 (2^(2*L) + 1)`
  let lamCap : ℕ := 2 ^ (2 * L) + 1
  let lam1 : ℚ := min lam0 (lamCap : ℚ)
  have hlam1_nn : 0 ≤ lam1 := le_min hlam0_nn (Nat.cast_nonneg _)
  have hlam1_le : lam1 ≤ (lamCap : ℚ) := min_le_right _ _
  have hp_eq : ∀ t : Fin m, (∑ θ : Fin n, g.prior θ * σ0 θ t) * dtQ t =
      (∑ θ : Fin n, q0 θ t) * dtQ t := by
    intro t; congr 1; exact Finset.sum_congr rfl fun θ _ => hσ0_prior θ t
  have hp_le_dt : ∀ t : Fin m, (∑ θ : Fin n, q0 θ t) * dtQ t ≤ dtQ t := by
    intro t
    have hsum_le1 : (∑ θ : Fin n, q0 θ t) ≤ 1 := by
      calc ∑ θ : Fin n, q0 θ t
          ≤ ∑ θ : Fin n, g.prior θ := Finset.sum_le_sum fun θ _ => by
              rw [← (hq0_spec θ).1]
              exact Finset.single_le_sum (fun s _ => (hq0_spec θ).2 s) (Finset.mem_univ t)
        _ = 1 := hg.2.2.1
    nlinarith [hdt_nn t]
  have hlam1_ge : ∀ t : Fin m, x[t.val]?.getD 0 ≠ 0 →
      lam1 ≤ (∑ θ : Fin n, g.prior θ * σ0 θ t) * dtQ t + etaDef g := by
    intro t hne0
    have hpos : 0 < x[t.val]?.getD 0 := lt_of_le_of_ne (hcx_bnds t).1 (Ne.symm hne0)
    have h := hcx_ge t hpos
    rw [hp_eq t]
    exact le_trans (min_le_left _ _) h
  have hlam1_le_p : ∀ t : Fin m, x[t.val]?.getD 0 ≠ 1 →
      (∑ θ : Fin n, g.prior θ * σ0 θ t) * dtQ t ≤ lam1 + etaDef g := by
    intro t hne1
    have hlt : x[t.val]?.getD 0 < 1 := lt_of_le_of_ne (hcx_bnds t).2 hne1
    rw [hp_eq t]
    rcases le_total lam0 (lamCap : ℚ) with hle | hge
    · rw [show lam1 = lam0 from min_eq_left hle]; exact hcx_le t hlt
    · rw [show lam1 = (lamCap : ℚ) from min_eq_right hge]
      have h1 := hp_le_dt t
      have h2 := hdt_le t
      have h3 : ((2 ^ (2 * L) : ℕ) : ℚ) ≤ (lamCap : ℚ) := by exact_mod_cast Nat.le_succ _
      linarith [etaDef_pos g]
  -- Build cleared integer matrix `A` and RHS `b` for the relaxed polytope `P_rel`
  -- Variables: `c : Fin m`, `σ : Fin n × Fin m`, `lam : Unit`, `e : Unit`
  let k : ℕ := m + n * m + 2
  let VarIdx := (Fin m ⊕ (Fin n × Fin m)) ⊕ (Unit ⊕ Unit)
  let eVar : VarIdx ≃ Fin k := by
    have hcard : Fintype.card VarIdx = k := by
      simp [VarIdx, k, Fintype.card_sum, Fintype.card_prod, Nat.add_assoc]
    exact Fintype.equivFinOfCardEq hcard
  let colC (t : Fin m) : Fin k := eVar (Sum.inl (Sum.inl t))
  let colS (θ : Fin n) (t : Fin m) : Fin k := eVar (Sum.inl (Sum.inr (θ, t)))
  let colLam : Fin k := eVar (Sum.inr (Sum.inl ()))
  let colE : Fin k := eVar (Sum.inr (Sum.inr ()))
  -- Row index type for `P_rel`
  let RowIdx :=
    (Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m) ⊕     -- c ≥ 0, c ≤ 1, pin0, pin1
    (Unit ⊕ Unit) ⊕                         -- ∑ c ≤ r, -∑ c ≤ -r
    (Unit ⊕ Unit ⊕ Unit ⊕ Unit) ⊕          -- -lam ≤ 0, lam ≤ lamCap, -e ≤ 0, e ≤ 1
    ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ⊕  -- -σ ≤ 0, unmarked σ ≤ 0
    (Fin n ⊕ Fin n) ⊕                       -- ∑ σ ≤ 1, -∑ σ ≤ -1
    ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ⊕  -- cost ref rows, cost marked rows
    (Fin m ⊕ Fin m)                         -- pressure ≤ lam + e, lam ≤ pressure + e
  let eRow := Fintype.equivFin RowIdx
  -- Scaling factors for cost and pressure rows
  let Dprior : ℕ := ∏ θ : Fin n, (g.prior θ).den
  have hDprior_pos : 0 < Dprior := Finset.prod_pos fun θ _ => (g.prior θ).den_pos
  let Drow (t : Fin m) : ℕ := Dprior * (dtQ t).den
  have hDrow_pos : ∀ t, 0 < Drow t := fun t => Nat.mul_pos hDprior_pos (dtQ t).den_pos
  let coeffP (θ : Fin n) (t : Fin m) : ℤ :=
    ((Dprior / (g.prior θ).den : ℕ) : ℤ) * (g.prior θ).num * (dtQ t).num
  have hcoeffP_cast : ∀ θ t, (coeffP θ t : ℝ) = (Drow t : ℝ) * ((g.prior θ : ℝ) * (dtQ t : ℝ)) := by
    intro θ t
    have hdvd : (g.prior θ).den ∣ Dprior :=
      Finset.dvd_prod_of_mem (fun θ' => (g.prior θ').den) (Finset.mem_univ θ)
    have hmul_div : ((Dprior / (g.prior θ).den : ℕ) : ℝ) * ((g.prior θ).den : ℝ) = (Dprior : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have h1 : ((g.prior θ).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g.prior θ).den_nz
    have h2 : ((dtQ t).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dtQ t).den_nz
    simp only [coeffP, Drow, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Rat.cast_def]
    field_simp [h1, h2]
    calc ((Dprior / (g.prior θ).den : ℕ) : ℝ) * ((g.prior θ).num : ℝ) * ((dtQ t).num : ℝ) *
          ((g.prior θ).den : ℝ)
        = (((Dprior / (g.prior θ).den : ℕ) : ℝ) * ((g.prior θ).den : ℝ)) *
          ((g.prior θ).num : ℝ) * ((dtQ t).num : ℝ) := by ring
      _ = ((g.prior θ).num : ℝ) * ((dtQ t).num : ℝ) * (Dprior : ℝ) := by rw [hmul_div]; ring
  -- Cost row integer coefficients for `u_c(θ, a) - u_c(θ, b) - e ≤ 0`
  let Dpair (θ : Fin n) (a : Fin m) : ℕ :=
    (g.attackerPayoff θ a).1.den * (g.attackerPayoff θ a).2.den
  have hDpair_pos : ∀ θ a, 0 < Dpair θ a := fun θ a =>
    Nat.mul_pos (g.attackerPayoff θ a).1.den_pos (g.attackerPayoff θ a).2.den_pos
  let Dcost (θ : Fin n) (a b : Fin m) : ℕ := Dpair θ a * Dpair θ b
  have hDcost_pos : ∀ θ a b, 0 < Dcost θ a b := fun θ a b =>
    Nat.mul_pos (hDpair_pos θ a) (hDpair_pos θ b)
  let slopeZ (θ : Fin n) (a : Fin m) : ℤ :=
    (g.attackerPayoff θ a).2.num * ((g.attackerPayoff θ a).1.den : ℤ) -
      (g.attackerPayoff θ a).1.num * ((g.attackerPayoff θ a).2.den : ℤ)
  have hslopeZ_cast : ∀ θ a, (slopeZ θ a : ℝ) =
      (Dpair θ a : ℝ) * (((g.attackerPayoff θ a).2 : ℝ) - ((g.attackerPayoff θ a).1 : ℝ)) := by
    intro θ a
    have h1 : ((g.attackerPayoff θ a).1.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g.attackerPayoff θ a).1.den_nz
    have h2 : ((g.attackerPayoff θ a).2.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g.attackerPayoff θ a).2.den_nz
    simp only [slopeZ, Dpair, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Rat.cast_def]
    field_simp [h1, h2]
  let rhsCostZ (θ : Fin n) (a b : Fin m) : ℤ :=
    (g.attackerPayoff θ b).1.num * (((g.attackerPayoff θ b).2.den * Dpair θ a : ℕ) : ℤ) -
      (g.attackerPayoff θ a).1.num * (((g.attackerPayoff θ a).2.den * Dpair θ b : ℕ) : ℤ)
  have hrhsCostZ_cast : ∀ θ a b, (rhsCostZ θ a b : ℝ) =
      (Dcost θ a b : ℝ) * (((g.attackerPayoff θ b).1 : ℝ) - ((g.attackerPayoff θ a).1 : ℝ)) := by
    intro θ a b
    have h1 : ((g.attackerPayoff θ a).1.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g.attackerPayoff θ a).1.den_nz
    have h2 : ((g.attackerPayoff θ b).1.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g.attackerPayoff θ b).1.den_nz
    simp only [rhsCostZ, Dcost, Dpair, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Rat.cast_def]
    field_simp [h1, h2]
  -- Integer matrix `A` and RHS `b` via indexed `A_row`, `b_row`
  let A_row : RowIdx → VarIdx → ℤ := fun rr cc =>
    match rr, cc with
    | Sum.inl (Sum.inl t), Sum.inl (Sum.inl t') => if t' = t then -1 else 0
    | Sum.inl (Sum.inr (Sum.inl t)), Sum.inl (Sum.inl t') => if t' = t then 1 else 0
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl t))), Sum.inl (Sum.inl t') =>
        if x[t.val]?.getD 0 = 0 ∧ t' = t then 1 else 0
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr t))), Sum.inl (Sum.inl t') =>
        if x[t.val]?.getD 0 = 1 ∧ t' = t then -1 else 0
    | Sum.inr (Sum.inl (Sum.inl ())), Sum.inl (Sum.inl _) => 1
    | Sum.inr (Sum.inl (Sum.inr ())), Sum.inl (Sum.inl _) => -1
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))), Sum.inr (Sum.inl ()) => -1
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))), Sum.inr (Sum.inl ()) => 1
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))), Sum.inr (Sum.inr ()) => -1
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))), Sum.inr (Sum.inr ()) => 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (θ, t))))), Sum.inl (Sum.inr (θ', t')) =>
        if θ' = θ ∧ t' = t then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (θ, t))))), Sum.inl (Sum.inr (θ', t')) =>
        if isMarked g x (etaDef g) θ.val t.val = false ∧ θ' = θ ∧ t' = t then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl θ))))), Sum.inl (Sum.inr (θ', _)) =>
        if θ' = θ then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr θ))))), Sum.inl (Sum.inr (θ', _)) =>
        if θ' = θ then -1 else 0
    -- Cost ref row: `u_c(θ, s) - u_c(θ, jRef θ) - e ≤ 0`
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (θ, s))))))), Sum.inl (Sum.inl t') =>
        if s = jRef θ then 0
        else if t' = s then slopeZ θ s * (Dpair θ (jRef θ) : ℤ)
        else if t' = jRef θ then -(slopeZ θ (jRef θ) * (Dpair θ s : ℤ))
        else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (θ, s))))))), Sum.inr (Sum.inr ()) =>
        -(Dcost θ s (jRef θ) : ℤ)
    -- Cost marked row: if marked `(θ, t)`, `u_c(θ, jRef θ) - u_c(θ, t) - e ≤ 0`
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (θ, t))))))), Sum.inl (Sum.inl t') =>
        if isMarked g x (etaDef g) θ.val t.val = false ∨ jRef θ = t then 0
        else if t' = jRef θ then slopeZ θ (jRef θ) * (Dpair θ t : ℤ)
        else if t' = t then -(slopeZ θ t * (Dpair θ (jRef θ) : ℤ))
        else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (θ, t))))))), Sum.inr (Sum.inr ()) =>
        if isMarked g x (etaDef g) θ.val t.val = false then 0 else -(Dcost θ (jRef θ) t : ℤ)
    -- Pressure ≤ lam + e (when `xt ≠ 1`)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))))), Sum.inl (Sum.inr (θ', t')) =>
        if x[t.val]?.getD 0 ≠ 1 ∧ t' = t then coeffP θ' t else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))))), Sum.inr (Sum.inl ()) =>
        if x[t.val]?.getD 0 ≠ 1 then -(Drow t : ℤ) else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))))), Sum.inr (Sum.inr ()) =>
        if x[t.val]?.getD 0 ≠ 1 then -(Drow t : ℤ) else 0
    -- lam ≤ pressure + e (when `xt ≠ 0`)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))))), Sum.inl (Sum.inr (θ', t')) =>
        if x[t.val]?.getD 0 ≠ 0 ∧ t' = t then -coeffP θ' t else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))))), Sum.inr (Sum.inl ()) =>
        if x[t.val]?.getD 0 ≠ 0 then (Drow t : ℤ) else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))))), Sum.inr (Sum.inr ()) =>
        if x[t.val]?.getD 0 ≠ 0 then -(Drow t : ℤ) else 0
    | _, _ => 0
  let b_row : RowIdx → ℤ := fun rr =>
    match rr with
    | Sum.inl (Sum.inr (Sum.inl _)) => 1
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr t))) => if x[t.val]?.getD 0 = 1 then -1 else 0
    | Sum.inr (Sum.inl (Sum.inl ())) => (g.1 : ℤ)
    | Sum.inr (Sum.inl (Sum.inr ())) => -((g.1 : ℤ))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))) => (lamCap : ℤ)
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))) => 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl _))))) => 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr _))))) => -1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (θ, s))))))) =>
        rhsCostZ θ s (jRef θ)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (θ, t))))))) =>
        if isMarked g x (etaDef g) θ.val t.val = false then 0 else rhsCostZ θ (jRef θ) t
    | _ => 0
  let A : Matrix (Fin (Fintype.card RowIdx)) (Fin k) ℤ := fun r col => A_row (eRow.symm r) (eVar.symm col)
  let b : Fin (Fintype.card RowIdx) → ℤ := fun r => b_row (eRow.symm r)
  -- Uniform entry bound `Bint := 2 ^ (4 * L)`
  let Bint : ℕ := 2 ^ (4 * L)
  have h1_le_B : 1 ≤ Bint := Nat.one_le_two_pow
  have hDrow_le_B : ∀ t, Drow t ≤ Bint := fun t => by
    calc Drow t = Dprior * (dtQ t).den := rfl
      _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hDprior_le (hd_bd t).1
      _ = 2 ^ (2 * L) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (4 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcoeffP_le_B : ∀ θ t, (coeffP θ t).natAbs ≤ Bint := fun θ t => by
    have hπ_le1 : g.prior θ ≤ 1 := by
      have := Finset.single_le_sum (fun θ' _ => (hg.2.2.2.2 θ').1) (Finset.mem_univ θ)
      linarith [hg.2.2.1]
    have hnum_le_den : (g.prior θ).num.natAbs ≤ (g.prior θ).den := by
      have hnn : 0 ≤ (g.prior θ).num := Rat.num_nonneg.mpr (hg.2.2.2.2 θ).1
      have hpos : (0 : ℚ) < ((g.prior θ).den : ℚ) := Nat.cast_pos.mpr (g.prior θ).den_pos
      have h1 : ((g.prior θ).num : ℚ) ≤ ((g.prior θ).den : ℚ) :=
        (div_le_one hpos).mp (by rwa [Rat.num_div_den])
      have h2 : (g.prior θ).num ≤ ((g.prior θ).den : ℤ) := by exact_mod_cast h1
      omega
    have hdvd : (g.prior θ).den ∣ Dprior :=
      Finset.dvd_prod_of_mem (fun θ' => (g.prior θ').den) (Finset.mem_univ θ)
    have hprod1 : (Dprior / (g.prior θ).den) * (g.prior θ).num.natAbs ≤ Dprior := by
      calc (Dprior / (g.prior θ).den) * (g.prior θ).num.natAbs
          ≤ (Dprior / (g.prior θ).den) * (g.prior θ).den := Nat.mul_le_mul_left _ hnum_le_den
        _ = Dprior := Nat.div_mul_cancel hdvd
    simp only [coeffP, Int.natAbs_mul, Int.natAbs_natCast]
    calc Dprior / (g.prior θ).den * (g.prior θ).num.natAbs * (dtQ t).num.natAbs
        ≤ Dprior * (dtQ t).num.natAbs := Nat.mul_le_mul_right _ hprod1
      _ ≤ 2 ^ L * 2 ^ (2 * L) := Nat.mul_le_mul hDprior_le (hd_bd t).2
      _ = 2 ^ (3 * L) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (4 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDcost_le_B : ∀ θ a b, Dcost θ a b ≤ Bint := fun θ a b => by
    calc Dcost θ a b = Dpair θ a * Dpair θ b := rfl
      _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul (ha_bd θ a).1 (ha_bd θ b).1
      _ = 2 ^ (2 * L) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (4 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hslopeD_le_B : ∀ θ a b, (slopeZ θ a * (Dpair θ b : ℤ)).natAbs ≤ Bint := fun θ a b => by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    calc (slopeZ θ a).natAbs * Dpair θ b
        ≤ 2 ^ (2 * L) * 2 ^ L := Nat.mul_le_mul (ha_bd θ a).2 (ha_bd θ b).1
      _ = 2 ^ (3 * L) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (4 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA_bd : ∀ r col, (A r col).natAbs ≤ Bint := by
    intro r col
    dsimp only [A, A_row]
    generalize eRow.symm r = rr
    generalize eVar.symm col = cc
    rcases rr with (t | t | t | t) | (⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩) | (⟨θ, t⟩ | ⟨θ, t⟩) | (θ | θ) | (⟨θ, s⟩ | ⟨θ, t⟩) | (t | t) <;>
      rcases cc with (t' | ⟨θ', t'⟩) | (⟨⟩ | ⟨⟩) <;> dsimp only
    all_goals try simp [Int.natAbs_neg, h1_le_B, hDcost_le_B]
    all_goals (split_ifs <;> simp [Int.natAbs_neg, h1_le_B, hDrow_le_B, hcoeffP_le_B, hDcost_le_B, hslopeD_le_B])
  -- Helper: expand `∑ col, (A (eRow rr) col : ℝ) * z col` directly via `A_row`
  have hrow_sum_rr : ∀ (z : Fin k → ℝ) (rr : RowIdx),
      ∑ col, (A (eRow rr) col : ℝ) * z col =
        (∑ t : Fin m, (A_row rr (Sum.inl (Sum.inl t)) : ℝ) * z (colC t)) +
        (∑ θ : Fin n, ∑ t : Fin m, (A_row rr (Sum.inl (Sum.inr (θ, t))) : ℝ) * z (colS θ t)) +
        (A_row rr (Sum.inr (Sum.inl ())) : ℝ) * z colLam +
        (A_row rr (Sum.inr (Sum.inr ())) : ℝ) * z colE := by
    intro z rr
    rw [← eVar.sum_comp]
    simp only [VarIdx, A, Equiv.symm_apply_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_unique, colC, colS, colLam, colE]
    ring
  have hb_rr : ∀ rr : RowIdx, b (eRow rr) = b_row rr := fun rr => by simp [b]
  -- Characterization of feasibility of `z : Fin k → ℝ` in `A z ≤ b`
  have hfeas_iff : ∀ z : Fin k → ℝ,
      (∀ r, ∑ col, (A r col : ℝ) * z col ≤ (b r : ℝ)) ↔
      (∀ t : Fin m, 0 ≤ z (colC t) ∧ z (colC t) ≤ 1) ∧
      (∀ t : Fin m, x[t.val]?.getD 0 = 0 → z (colC t) ≤ 0) ∧
      (∀ t : Fin m, x[t.val]?.getD 0 = 1 → 1 ≤ z (colC t)) ∧
      (∑ t : Fin m, z (colC t)) = (g.1 : ℝ) ∧
      (0 ≤ z colLam ∧ z colLam ≤ (lamCap : ℝ)) ∧
      (0 ≤ z colE ∧ z colE ≤ 1) ∧
      (∀ θ t, 0 ≤ z (colS θ t)) ∧
      (∀ θ t, isMarked g x (etaDef g) θ.val t.val = false → z (colS θ t) ≤ 0) ∧
      (∀ θ, (∑ t : Fin m, z (colS θ t)) = 1) ∧
      (∀ θ s, (1 - z (colC s)) * ((g.attackerPayoff θ s).1 : ℝ) + z (colC s) * ((g.attackerPayoff θ s).2 : ℝ) ≤
        (1 - z (colC (jRef θ))) * ((g.attackerPayoff θ (jRef θ)).1 : ℝ) +
          z (colC (jRef θ)) * ((g.attackerPayoff θ (jRef θ)).2 : ℝ) + z colE) ∧
      (∀ θ t, isMarked g x (etaDef g) θ.val t.val = true →
        (1 - z (colC (jRef θ))) * ((g.attackerPayoff θ (jRef θ)).1 : ℝ) +
          z (colC (jRef θ)) * ((g.attackerPayoff θ (jRef θ)).2 : ℝ) ≤
        (1 - z (colC t)) * ((g.attackerPayoff θ t).1 : ℝ) +
          z (colC t) * ((g.attackerPayoff θ t).2 : ℝ) + z colE) ∧
      (∀ t, x[t.val]?.getD 0 ≠ 1 →
        (∑ θ : Fin n, (g.prior θ : ℝ) * z (colS θ t)) * (dtQ t : ℝ) ≤ z colLam + z colE) ∧
      (∀ t, x[t.val]?.getD 0 ≠ 0 →
        z colLam ≤ (∑ θ : Fin n, (g.prior θ : ℝ) * z (colS θ t)) * (dtQ t : ℝ) + z colE) := by
    intro z
    have hcost_eval : ∀ (θ : Fin n) (a b' : Fin m),
        (∑ t' : Fin m, ((if a = b' then (0 : ℤ) else if t' = a then slopeZ θ a * (Dpair θ b' : ℤ)
            else if t' = b' then -(slopeZ θ b' * (Dpair θ a : ℤ)) else 0 : ℤ) : ℝ) * z (colC t')) +
          (-(Dcost θ a b' : ℤ) : ℝ) * z colE ≤ (rhsCostZ θ a b' : ℝ) ↔
        (1 - z (colC a)) * ((g.attackerPayoff θ a).1 : ℝ) + z (colC a) * ((g.attackerPayoff θ a).2 : ℝ) ≤
          (1 - z (colC b')) * ((g.attackerPayoff θ b').1 : ℝ) + z (colC b') * ((g.attackerPayoff θ b').2 : ℝ) +
            z colE := by
      intro θ a b'
      have hDp : (0 : ℝ) < (Dcost θ a b' : ℝ) := Nat.cast_pos.mpr (hDcost_pos θ a b')
      by_cases hab : a = b'
      · subst hab
        simp only [↓reduceIte, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add,
          Int.cast_natCast, hrhsCostZ_cast, sub_self, mul_zero]
        constructor <;> intro h <;> nlinarith
      · have hsum : (∑ t' : Fin m, ((if a = b' then (0 : ℤ) else if t' = a then slopeZ θ a * (Dpair θ b' : ℤ)
            else if t' = b' then -(slopeZ θ b' * (Dpair θ a : ℤ)) else 0 : ℤ) : ℝ) * z (colC t')) =
            (Dcost θ a b' : ℝ) * ((((g.attackerPayoff θ a).2 : ℝ) - ((g.attackerPayoff θ a).1 : ℝ)) * z (colC a) -
              (((g.attackerPayoff θ b').2 : ℝ) - ((g.attackerPayoff θ b').1 : ℝ)) * z (colC b')) := by
          have h1 : ∀ t' : Fin m, ((if a = b' then (0 : ℤ) else if t' = a then slopeZ θ a * (Dpair θ b' : ℤ)
              else if t' = b' then -(slopeZ θ b' * (Dpair θ a : ℤ)) else 0 : ℤ) : ℝ) * z (colC t') =
              (if t' = a then ((slopeZ θ a * (Dpair θ b' : ℤ) : ℤ) : ℝ) * z (colC a) else 0) +
              (if t' = b' then ((-(slopeZ θ b' * (Dpair θ a : ℤ)) : ℤ) : ℝ) * z (colC b') else 0) := by
            intro t'
            by_cases hta : t' = a <;> by_cases htb : t' = b'
            · exfalso; exact hab (hta.symm.trans htb)
            · subst hta; simp [hab]
            · subst htb; simp [hab, Ne.symm hab]
            · simp [hab, hta, htb]
          simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast, hslopeZ_cast, Dcost, Nat.cast_mul]
          ring
        rw [hsum, hrhsCostZ_cast]
        simp only [Int.cast_natCast]
        constructor <;> intro h <;> nlinarith
    have hpress_sum : ∀ (t : Fin m),
        (∑ θ' : Fin n, ∑ t' : Fin m, ((if t' = t then coeffP θ' t else 0 : ℤ) : ℝ) * z (colS θ' t')) =
          (Drow t : ℝ) * ((∑ θ' : Fin n, (g.prior θ' : ℝ) * z (colS θ' t)) * (dtQ t : ℝ)) := by
      intro t
      have h1 : ∀ θ' : Fin n, (∑ t' : Fin m, ((if t' = t then coeffP θ' t else 0 : ℤ) : ℝ) * z (colS θ' t')) =
          (Drow t : ℝ) * ((g.prior θ' : ℝ) * z (colS θ' t) * (dtQ t : ℝ)) := by
        intro θ'; rw [Finset.sum_eq_single t]
        · simp only [↓reduceIte, hcoeffP_cast]; ring
        · intro t' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [h1, ← Finset.mul_sum, ← Finset.sum_mul]
    have hpress_nsum : ∀ (t : Fin m),
        (∑ θ' : Fin n, ∑ t' : Fin m, ((if t' = t then -coeffP θ' t else 0 : ℤ) : ℝ) * z (colS θ' t')) =
          -(Drow t : ℝ) * ((∑ θ' : Fin n, (g.prior θ' : ℝ) * z (colS θ' t)) * (dtQ t : ℝ)) := by
      intro t
      have h1 : ∀ θ' : Fin n, (∑ t' : Fin m, ((if t' = t then -coeffP θ' t else 0 : ℤ) : ℝ) * z (colS θ' t')) =
          -(Drow t : ℝ) * ((g.prior θ' : ℝ) * z (colS θ' t) * (dtQ t : ℝ)) := by
        intro θ'; rw [Finset.sum_eq_single t]
        · simp only [↓reduceIte, Int.cast_neg, hcoeffP_cast]; ring
        · intro t' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [h1, ← Finset.mul_sum, ← Finset.sum_mul]
    constructor
    · intro hz
      have hget : ∀ rr : RowIdx,
          (∑ t : Fin m, (A_row rr (Sum.inl (Sum.inl t)) : ℝ) * z (colC t)) +
          (∑ θ : Fin n, ∑ t : Fin m, (A_row rr (Sum.inl (Sum.inr (θ, t))) : ℝ) * z (colS θ t)) +
          (A_row rr (Sum.inr (Sum.inl ())) : ℝ) * z colLam +
          (A_row rr (Sum.inr (Sum.inr ())) : ℝ) * z colE ≤ (b_row rr : ℝ) := by
        intro rr
        have h := hz (eRow rr)
        rwa [hrow_sum_rr, hb_rr] at h
      refine ⟨fun t => ⟨?_, ?_⟩, fun t h0 => ?_, fun t h1 => ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
        fun θ t => ?_, fun θ t hnm => ?_, fun θ => ?_, fun θ s => ?_, fun θ t hmk => ?_,
        fun t hne1 => ?_, fun t hne0 => ?_⟩
      · have h := hget (Sum.inl (Sum.inl t))
        simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at h
        rw [Finset.sum_eq_single t] at h
        · simp at h; linarith
        · intro t' _ hne; simp [hne]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · have h := hget (Sum.inl (Sum.inr (Sum.inl t)))
        simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, Int.cast_one] at h
        rw [Finset.sum_eq_single t] at h
        · simp at h; linarith
        · intro t' _ hne; simp [hne]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · have h := hget (Sum.inl (Sum.inr (Sum.inr (Sum.inl t))))
        simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, h0, true_and] at h
        rw [Finset.sum_eq_single t] at h
        · simp at h; linarith
        · intro t' _ hne; simp [hne]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · have h := hget (Sum.inl (Sum.inr (Sum.inr (Sum.inr t))))
        simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero,
          h1, true_and, ↓reduceIte, Int.cast_neg, Int.cast_one] at h
        rw [Finset.sum_eq_single t] at h
        · simp at h; linarith
        · intro t' _ hne; simp [hne]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · have h1 := hget (Sum.inr (Sum.inl (Sum.inl ())))
        have h2 := hget (Sum.inr (Sum.inl (Sum.inr ())))
        simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero,
          Int.cast_one, one_mul, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, Int.cast_natCast] at h1 h2
        linarith
      · have h := hget (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))
        simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
          Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h
        linarith
      · have h := hget (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))
        simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
          Int.cast_one, one_mul, Int.cast_natCast] at h
        linarith
      · have h := hget (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))
        simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
          Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h
        linarith
      · have h := hget (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))))))
        simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
          Int.cast_one, one_mul] at h
        linarith
      · have h := hget (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (θ, t))))))
        simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero] at h
        rw [Finset.sum_eq_single θ] at h
        · rw [Finset.sum_eq_single t] at h
          · simp at h; linarith
          · intro t' _ hne; simp [hne]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        · intro θ' _ hne; apply Finset.sum_eq_zero; intro t' _; simp [hne]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · have h := hget (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (θ, t))))))
        simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
          hnm, true_and] at h
        rw [Finset.sum_eq_single θ] at h
        · rw [Finset.sum_eq_single t] at h
          · simp at h; linarith
          · intro t' _ hne; simp [hne]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        · intro θ' _ hne; apply Finset.sum_eq_zero; intro t' _; simp [hne]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · have h1 := hget (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl θ))))))
        have h2 := hget (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr θ))))))
        simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
          Int.cast_one, Int.cast_neg] at h1 h2
        rw [Finset.sum_eq_single θ] at h1 h2
        · simp only [↓reduceIte, Int.cast_one, one_mul, Int.cast_neg, neg_mul,
            Finset.sum_neg_distrib] at h1 h2
          linarith
        · intro θ' _ hne; apply Finset.sum_eq_zero; intro t' _; simp [hne]
        · intro ha; exact absurd (Finset.mem_univ _) ha
        · intro θ' _ hne; apply Finset.sum_eq_zero; intro t' _; simp [hne]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · have h := hget (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (θ, s))))))))
        simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at h
        exact (hcost_eval θ s (jRef θ)).mp (by simpa [Int.cast_neg, Int.cast_natCast] using h)
      · have h := hget (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (θ, t))))))))
        simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero,
          hmk, Bool.true_eq_false, false_or, ↓reduceIte] at h
        exact (hcost_eval θ (jRef θ) t).mp (by simpa [Int.cast_neg, Int.cast_natCast] using h)
      · have h := hget (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))))))
        simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add] at h
        simp only [ne_eq, hne1, not_false_eq_true, true_and, ↓reduceIte, Int.cast_neg, Int.cast_natCast] at h
        rw [hpress_sum t] at h
        have hDp : (0 : ℝ) < (Drow t : ℝ) := Nat.cast_pos.mpr (hDrow_pos t)
        nlinarith
      · have h := hget (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))))))
        simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add] at h
        simp only [ne_eq, hne0, not_false_eq_true, true_and, ↓reduceIte, Int.cast_neg, Int.cast_natCast] at h
        rw [hpress_nsum t] at h
        have hDp : (0 : ℝ) < (Drow t : ℝ) := Nat.cast_pos.mpr (hDrow_pos t)
        nlinarith
    · rintro ⟨hc_b, hpin0, hpin1, hcsum, ⟨hl0, hlC⟩, ⟨he0, he1⟩, hs_nn, hs_nm, hs_sum,
        hcost_ref, hcost_mk, hpr_le, hpr_ge⟩ r
      obtain ⟨rr, rfl⟩ := eRow.surjective r
      rw [hrow_sum_rr, hb_rr]
      rcases rr with (t | t | t | t) | (⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩) | (⟨θ, t⟩ | ⟨θ, t⟩) | (θ | θ) | (⟨θ, s⟩ | ⟨θ, t⟩) | (t | t)
      · simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single t]
        · simp; linarith [(hc_b t).1]
        · intro t' _ hne; simp [hne]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, Int.cast_one]
        rw [Finset.sum_eq_single t]
        · simp; exact (hc_b t).2
        · intro t' _ hne; simp [hne]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
        by_cases h0 : x[t.val]?.getD 0 = 0
        · simp only [h0, true_and]
          rw [Finset.sum_eq_single t]
          · simp; exact hpin0 t h0
          · intro t' _ hne; simp [hne]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        · simp [h0]
      · simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
        by_cases h1 : x[t.val]?.getD 0 = 1
        · simp only [h1, true_and, ↓reduceIte, Int.cast_neg, Int.cast_one]
          rw [Finset.sum_eq_single t]
          · simp; linarith [hpin1 t h1]
          · intro t' _ hne; simp [hne]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        · simp [h1]
      · simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero,
          Int.cast_one, one_mul, Int.cast_natCast]
        linarith
      · simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero,
          Int.cast_neg, Int.cast_one, neg_mul, one_mul, Finset.sum_neg_distrib, Int.cast_natCast]
        linarith
      · simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
          Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        linarith
      · simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
          Int.cast_one, one_mul, Int.cast_natCast]
        exact hlC
      · simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
          Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        linarith
      · simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
          Int.cast_one, one_mul]
        exact he1
      · simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
        rw [Finset.sum_eq_single θ]
        · rw [Finset.sum_eq_single t]
          · simp; linarith [hs_nn θ t]
          · intro t' _ hne; simp [hne]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        · intro θ' _ hne; apply Finset.sum_eq_zero; intro t' _; simp [hne]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
        cases hmk : isMarked g x (etaDef g) θ.val t.val
        · simp only [true_and]
          rw [Finset.sum_eq_single θ]
          · rw [Finset.sum_eq_single t]
            · simp; exact hs_nm θ t hmk
            · intro t' _ hne; simp [hne]
            · intro ha; exact absurd (Finset.mem_univ _) ha
          · intro θ' _ hne; apply Finset.sum_eq_zero; intro t' _; simp [hne]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        · simp
      · simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
          Int.cast_one]
        rw [Finset.sum_eq_single θ]
        · simp [hs_sum θ]
        · intro θ' _ hne; apply Finset.sum_eq_zero; intro t' _; simp [hne]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
          Int.cast_neg, Int.cast_one]
        rw [Finset.sum_eq_single θ]
        · simp [hs_sum θ]
        · intro θ' _ hne; apply Finset.sum_eq_zero; intro t' _; simp [hne]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
        simpa [Int.cast_neg, Int.cast_natCast] using (hcost_eval θ s (jRef θ)).mpr (hcost_ref θ s)
      · simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
        cases hmk : isMarked g x (etaDef g) θ.val t.val
        · simp
        · simp only [Bool.true_eq_false, false_or, ↓reduceIte]
          simpa [Int.cast_neg, Int.cast_natCast] using (hcost_eval θ (jRef θ) t).mpr (hcost_mk θ t hmk)
      · simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
        by_cases h1 : x[t.val]?.getD 0 = 1
        · simp [h1]
        · simp only [ne_eq, h1, not_false_eq_true, true_and, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
          rw [hpress_sum t]
          have hDp : (0 : ℝ) < (Drow t : ℝ) := Nat.cast_pos.mpr (hDrow_pos t)
          nlinarith [hpr_le t h1]
      · simp only [A_row, b_row, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
        by_cases h0 : x[t.val]?.getD 0 = 0
        · simp [h0]
        · simp only [ne_eq, h0, not_false_eq_true, true_and, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
          rw [hpress_nsum t]
          have hDp : (0 : ℝ) < (Drow t : ℝ) := Nat.cast_pos.mpr (hDrow_pos t)
          nlinarith [hpr_ge t h0]
  -- Initial feasible point `zInit` at `e = etaDef g`
  let zInit : Fin k → ℝ := fun col =>
    match eVar.symm col with
    | Sum.inl (Sum.inl t) => (x[t.val]?.getD 0 : ℝ)
    | Sum.inl (Sum.inr (θ, t)) => (σ0 θ t : ℝ)
    | Sum.inr (Sum.inl ()) => (lam1 : ℝ)
    | Sum.inr (Sum.inr ()) => (etaDef g : ℝ)
  have hzInit_feas : ∀ r, ∑ col, (A r col : ℝ) * zInit col ≤ (b r : ℝ) := by
    rw [hfeas_iff]
    simp only [zInit, colC, colS, colLam, colE, Equiv.symm_apply_apply]
    refine ⟨fun t => ⟨by exact_mod_cast (hcx_bnds t).1, by exact_mod_cast (hcx_bnds t).2⟩,
      fun t h0 => by simp [h0], fun t h1 => by simp [h1], by exact_mod_cast hcx_sum,
      ⟨by exact_mod_cast hlam1_nn, by exact_mod_cast hlam1_le⟩,
      ⟨by exact_mod_cast le_of_lt (etaDef_pos g), by exact_mod_cast etaDef_le_one g⟩,
      fun θ t => by exact_mod_cast hσ0_nn θ t,
      fun θ t hnm => by rw [hσ0_supp θ t hnm]; simp,
      fun θ => by exact_mod_cast hσ0_sum θ,
      fun θ s => by
        have h1 := hjRef_max θ s
        have h2 : (0 : ℚ) ≤ etaDef g := le_of_lt (etaDef_pos g)
        have h3 : (1 - x[s.val]?.getD 0) * (g.attackerPayoff θ s).1 +
            x[s.val]?.getD 0 * (g.attackerPayoff θ s).2 ≤
            (1 - x[(jRef θ).val]?.getD 0) * (g.attackerPayoff θ (jRef θ)).1 +
            x[(jRef θ).val]?.getD 0 * (g.attackerPayoff θ (jRef θ)).2 + etaDef g := by linarith
        exact_mod_cast h3,
      fun θ t hmk => by
        have h1 : atkUtil g x θ.val (bestTarget g x θ.val) ≤ atkUtil g x θ.val t.val + etaDef g := by
          simpa [isMarked] using hmk
        rw [atkUtil_eq g x θ (jRef θ), atkUtil_eq g x θ t] at h1
        exact_mod_cast h1,
      fun t hne1 => by exact_mod_cast hlam1_le_p t hne1,
      fun t hne0 => by exact_mod_cast hlam1_ge t hne0⟩
  -- Uniform bound `R := (lamCap : ℝ) + 1` on `P_rel`
  have hP_bdd : ∀ z : Fin k → ℝ, (∀ r, ∑ col, (A r col : ℝ) * z col ≤ (b r : ℝ)) →
      ∀ col, |z col| ≤ (lamCap : ℝ) + 1 := by
    intro z hz col
    obtain ⟨hc_b, _, _, _, ⟨hl0, hlC⟩, ⟨he0, he1⟩, hs_nn, _, hs_sum, _, _, _, _⟩ := (hfeas_iff z).mp hz
    have hcap_ge0 : (0 : ℝ) ≤ (lamCap : ℝ) := Nat.cast_nonneg _
    cases hcol : eVar.symm col with
    | inl p =>
      cases p with
      | inl t =>
        have hc_eq : col = colC t := by dsimp only [colC]; rw [← hcol, Equiv.apply_symm_apply]
        rw [hc_eq, abs_of_nonneg (hc_b t).1]; linarith [(hc_b t).2]
      | inr q =>
        have hs_eq : col = colS q.1 q.2 := by dsimp only [colS]; rw [← hcol, Equiv.apply_symm_apply]
        rw [hs_eq, abs_of_nonneg (hs_nn q.1 q.2)]
        have hle1 : z (colS q.1 q.2) ≤ 1 := by
          have := Finset.single_le_sum (f := fun t' => z (colS q.1 t')) (fun t' _ => hs_nn q.1 t')
            (Finset.mem_univ q.2)
          linarith [hs_sum q.1]
        linarith
    | inr u =>
      cases u with
      | inl u1 =>
        cases u1
        have hl_eq : col = colLam := by dsimp only [colLam]; rw [← hcol, Equiv.apply_symm_apply]
        rw [hl_eq, abs_of_nonneg hl0]; linarith
      | inr u2 =>
        cases u2
        have he_eq : col = colE := by dsimp only [colE]; rw [← hcol, Equiv.apply_symm_apply]
        rw [he_eq, abs_of_nonneg he0]; linarith
  -- Apply Cramér minimization on `colE`!
  obtain ⟨xQ, hxQ_feas, hxQ_min, hxQ_den⟩ :=
    polytope_min_cramer A b colE Bint hA_bd ((lamCap : ℝ) + 1) ⟨zInit, hzInit_feas⟩ hP_bdd
  -- Show `k! * Bint^k < 2^((L + 1)^6)`, forcing `xQ colE = 0`!
  have hbound_lt : Nat.factorial k * Bint ^ k < 2 ^ ((L + 1) ^ 6) := by
    have hk_le : k ≤ (L + 1) ^ 2 := by
      have hmn : n * m ≤ L * L := Nat.mul_le_mul hn_le hm_le
      dsimp only [k]; nlinarith
    have hfac : Nat.factorial k ≤ 2 ^ (k * k) := by
      calc Nat.factorial k ≤ k ^ k := Nat.factorial_le_pow k
        _ ≤ (2 ^ k) ^ k := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) k
        _ = 2 ^ (k * k) := (pow_mul 2 k k).symm
    have h1 : Nat.factorial k * Bint ^ k ≤ 2 ^ (k * k + 4 * L * k) := by
      calc Nat.factorial k * Bint ^ k
          ≤ 2 ^ (k * k) * (2 ^ (4 * L)) ^ k := Nat.mul_le_mul hfac le_rfl
        _ = 2 ^ (k * k + 4 * L * k) := by rw [← pow_mul, ← pow_add]
    refine lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) ?_)
    have hkk : k * k ≤ (L + 1) ^ 4 := by
      calc k * k ≤ (L + 1) ^ 2 * (L + 1) ^ 2 := Nat.mul_le_mul hk_le hk_le
        _ = (L + 1) ^ 4 := by ring
    have h4Lk : 4 * L * k ≤ 4 * (L + 1) ^ 3 := by
      calc 4 * L * k ≤ 4 * (L + 1) * (L + 1) ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_succ L)) hk_le
        _ = 4 * (L + 1) ^ 3 := by ring
    have ha2 : 2 ≤ L + 1 := by omega
    have ha4 : 4 * (L + 1) ^ 3 ≤ 2 * (L + 1) ^ 4 := by nlinarith [pow_nonneg (Nat.zero_le (L + 1)) 3]
    have ha6 : 4 * (L + 1) ^ 4 ≤ (L + 1) ^ 6 := by
      have hsq : 4 ≤ (L + 1) ^ 2 := by nlinarith
      calc 4 * (L + 1) ^ 4 ≤ (L + 1) ^ 2 * (L + 1) ^ 4 := Nat.mul_le_mul_right _ hsq
        _ = (L + 1) ^ 6 := by ring
    have hpos4 : 0 < (L + 1) ^ 4 := by positivity
    omega
  have hxQ_real : ∀ r, ∑ col, (A r col : ℝ) * (xQ col : ℝ) ≤ (b r : ℝ) := fun r => by
    exact_mod_cast hxQ_feas r
  obtain ⟨hcQ_b, hcQ_pin0, hcQ_pin1, hcQ_sum, ⟨hlQ0, _⟩, ⟨heQ0, _⟩, hsQ_nn, hsQ_nm, hsQ_sum,
    hcostQ_ref, hcostQ_mk, hprQ_le, hprQ_ge⟩ := (hfeas_iff (fun col => (xQ col : ℝ))).mp hxQ_real
  have heQ_zero : xQ colE = 0 := by
    have he_le_eta : xQ colE ≤ etaDef g := by
      have hmin := hxQ_min zInit hzInit_feas
      have hzE : zInit colE = (etaDef g : ℝ) := by simp [zInit, colE]
      rw [hzE] at hmin
      exact_mod_cast hmin
    have he_nn : 0 ≤ xQ colE := by exact_mod_cast heQ0
    by_contra hne
    have he_pos : 0 < xQ colE := lt_of_le_of_ne he_nn (Ne.symm hne)
    have hnum_ge1 : (1 : ℤ) ≤ (xQ colE).num := by
      have hpos_num : 0 < (xQ colE).num := Rat.num_pos.mpr he_pos
      omega
    have hden_lt : ((xQ colE).den : ℚ) < ((2 ^ ((L + 1) ^ 6) : ℕ) : ℚ) := by
      exact_mod_cast lt_of_le_of_lt hxQ_den hbound_lt
    have hden_pos : (0 : ℚ) < ((xQ colE).den : ℚ) := Nat.cast_pos.mpr (xQ colE).den_pos
    have h2_pos : (0 : ℚ) < ((2 ^ ((L + 1) ^ 6) : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
    have hinv_lt : etaDef g < (1 : ℚ) / ((xQ colE).den : ℚ) := by
      unfold etaDef
      rw [div_lt_div_iff₀ h2_pos hden_pos]; simpa using hden_lt
    have hge_inv : (1 : ℚ) / ((xQ colE).den : ℚ) ≤ xQ colE := by
      conv_rhs => rw [← Rat.num_div_den (xQ colE)]
      exact div_le_div_of_nonneg_right (show (1 : ℚ) ≤ ((xQ colE).num : ℚ) by exact_mod_cast hnum_ge1)
        (le_of_lt hden_pos)
    linarith
  -- Extract exact rational LP solution `y` of length `m + n * m + 1`!
  let yC : List ℚ := (List.range m).map fun t => if h : t < m then xQ (colC ⟨t, h⟩) else 0
  let yS : List ℚ := (List.range n).flatMap fun θ =>
    (List.range m).map fun t =>
      if h : θ < n ∧ t < m then xQ (colS ⟨θ, h.1⟩ ⟨t, h.2⟩) else 0
  let y : List ℚ := (yC ++ yS) ++ [xQ colLam]
  have hyC_len : yC.length = m := by simp [yC]
  have hyS_len : yS.length = n * m := flatMap_map_range_length n m _
  have hy_len : y.length = m + n * m + 1 := by simp [y, hyC_len, hyS_len]; omega
  have hy_C : ∀ t : Fin m, y[t.val]?.getD 0 = xQ (colC t) := by
    intro t
    have hlt : t.val < (yC ++ yS).length := by simp [hyC_len, hyS_len]; omega
    simp only [y, List.getElem?_append_left hlt, List.getElem?_append_left (by rw [hyC_len]; exact t.isLt),
      yC, getElem?_map_range m _ t.val t.isLt, Option.getD_some, t.isLt, ↓reduceDIte]
  have hy_S : ∀ (θ : Fin n) (t : Fin m), y[m + θ.val * m + t.val]?.getD 0 = xQ (colS θ t) := by
    intro θ t
    have hidx : θ.val * m + t.val < n * m := by
      have h1 : (θ.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m θ.isLt
      nlinarith [t.isLt]
    have hlt : m + θ.val * m + t.val < (yC ++ yS).length := by simp [hyC_len, hyS_len]; omega
    rw [show y[m + θ.val * m + t.val]? = (yC ++ yS)[m + θ.val * m + t.val]? from
      List.getElem?_append_left hlt]
    rw [List.getElem?_append_right (by rw [hyC_len]; omega), hyC_len,
      show m + θ.val * m + t.val - m = θ.val * m + t.val by omega]
    simp only [yS, getElem?_flatMap_map_range n m _ θ.isLt t.isLt, Option.getD_some,
      θ.isLt, t.isLt, and_self, ↓reduceDIte]
  have hy_L : y[m + n * m]?.getD 0 = xQ colLam := by
    rw [show y = (yC ++ yS) ++ [xQ colLam] from rfl,
      List.getElem?_append_right (by simp [hyC_len, hyS_len])]
    simp [hyC_len, hyS_len]
  -- Cast the rational inequalities from `xQ` with `xQ colE = 0`
  have hcQ_b' : ∀ t : Fin m, 0 ≤ xQ (colC t) ∧ xQ (colC t) ≤ 1 := fun t =>
    ⟨by exact_mod_cast (hcQ_b t).1, by exact_mod_cast (hcQ_b t).2⟩
  have hcQ_pin0' : ∀ t : Fin m, x[t.val]?.getD 0 = 0 → xQ (colC t) ≤ 0 := fun t h => by
    exact_mod_cast hcQ_pin0 t h
  have hcQ_pin1' : ∀ t : Fin m, x[t.val]?.getD 0 = 1 → 1 ≤ xQ (colC t) := fun t h => by
    exact_mod_cast hcQ_pin1 t h
  have hcQ_sum' : (∑ t : Fin m, xQ (colC t)) = (g.1 : ℚ) := by exact_mod_cast hcQ_sum
  have hlQ0' : 0 ≤ xQ colLam := by exact_mod_cast hlQ0
  have hsQ_nn' : ∀ θ t, 0 ≤ xQ (colS θ t) := fun θ t => by exact_mod_cast hsQ_nn θ t
  have hsQ_nm' : ∀ θ t, isMarked g x (etaDef g) θ.val t.val = false → xQ (colS θ t) ≤ 0 :=
    fun θ t h => by exact_mod_cast hsQ_nm θ t h
  have hsQ_sum' : ∀ θ, (∑ t : Fin m, xQ (colS θ t)) = 1 := fun θ => by exact_mod_cast hsQ_sum θ
  have hcostQ_ref' : ∀ θ s,
      (1 - xQ (colC s)) * (g.attackerPayoff θ s).1 + xQ (colC s) * (g.attackerPayoff θ s).2 ≤
      (1 - xQ (colC (jRef θ))) * (g.attackerPayoff θ (jRef θ)).1 +
        xQ (colC (jRef θ)) * (g.attackerPayoff θ (jRef θ)).2 := fun θ s => by
    have h := hcostQ_ref θ s; rw [heQ_zero, Rat.cast_zero, add_zero] at h; exact_mod_cast h
  have hcostQ_mk' : ∀ θ t, isMarked g x (etaDef g) θ.val t.val = true →
      (1 - xQ (colC (jRef θ))) * (g.attackerPayoff θ (jRef θ)).1 +
        xQ (colC (jRef θ)) * (g.attackerPayoff θ (jRef θ)).2 ≤
      (1 - xQ (colC t)) * (g.attackerPayoff θ t).1 + xQ (colC t) * (g.attackerPayoff θ t).2 :=
    fun θ t hmk => by
      have h := hcostQ_mk θ t hmk; rw [heQ_zero, Rat.cast_zero, add_zero] at h; exact_mod_cast h
  have hprQ_le' : ∀ t, x[t.val]?.getD 0 ≠ 1 →
      (∑ θ : Fin n, g.prior θ * xQ (colS θ t)) * dtQ t ≤ xQ colLam := fun t h => by
    have h1 := hprQ_le t h; rw [heQ_zero, Rat.cast_zero, add_zero] at h1; exact_mod_cast h1
  have hprQ_ge' : ∀ t, x[t.val]?.getD 0 ≠ 0 →
      xQ colLam ≤ (∑ θ : Fin n, g.prior θ * xQ (colS θ t)) * dtQ t := fun t h => by
    have h1 := hprQ_ge t h; rw [heQ_zero, Rat.cast_zero, add_zero] at h1; exact_mod_cast h1
  have hzM : ((List.range m).map fun _ => (0 : ℚ)).length = m := by simp
  have hzNM : ((List.range n).flatMap fun _ => (List.range m).map fun _ => (0 : ℚ)).length = n * m :=
    flatMap_map_range_length n m _
  refine ⟨y, hy_len, fun r hr => ?_⟩
  dsimp only [patLPDef] at hr ⊢
  rw [hm, hn] at hr
  change (∑ j : Fin (m + n * m + 1), r.1[j.val]?.getD 0 * y[j.val]?.getD 0) ≤ r.2
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with ((((((⟨t, ht, hr1⟩ | (rfl | rfl)) | rfl) | ⟨θ, hθ, t, ht, hr4⟩) | ⟨θ, hθ, rfl | rfl⟩) | ⟨θ, hθ, hr6⟩) | ⟨t, ht, hr7⟩)
  · rcases hr1 with ((rfl | rfl) | h1) | h2
    · dsimp only [mkRow]
      rw [sum_block_row m n _ _ _ y (by simp [basisVec]) hzNM, sum_basisVec t ht (-1) y,
        sum_zeroNM, zero_mul, add_zero, add_zero, hy_C ⟨t, ht⟩]
      linarith [(hcQ_b' ⟨t, ht⟩).1]
    · dsimp only [mkRow]
      rw [sum_block_row m n _ _ _ y (by simp [basisVec]) hzNM, sum_basisVec t ht 1 y,
        sum_zeroNM, zero_mul, add_zero, add_zero, hy_C ⟨t, ht⟩]
      linarith [(hcQ_b' ⟨t, ht⟩).2]
    · split_ifs at h1 with hx0
      · simp only [List.mem_singleton] at h1; subst h1; dsimp only [mkRow]
        rw [sum_block_row m n _ _ _ y (by simp [basisVec]) hzNM, sum_basisVec t ht 1 y,
          sum_zeroNM, zero_mul, add_zero, add_zero, hy_C ⟨t, ht⟩]
        linarith [hcQ_pin0' ⟨t, ht⟩ (by simpa using hx0)]
      · simp at h1
    · split_ifs at h2 with hx1
      · simp only [List.mem_singleton] at h2; subst h2; dsimp only [mkRow]
        rw [sum_block_row m n _ _ _ y (by simp [basisVec]) hzNM, sum_basisVec t ht (-1) y,
          sum_zeroNM, zero_mul, add_zero, add_zero, hy_C ⟨t, ht⟩]
        linarith [hcQ_pin1' ⟨t, ht⟩ (by simpa using hx1)]
      · simp at h2
  · dsimp only [mkRow]
    rw [sum_block_row m n _ _ _ y (by simp) hzNM, sum_zeroNM, zero_mul, add_zero, add_zero]
    have hs : (∑ t : Fin m, ((List.range m).map fun _ => (1 : ℚ))[t.val]?.getD 0 * y[t.val]?.getD 0) =
        ∑ t : Fin m, xQ (colC t) := Finset.sum_congr rfl fun t _ => by
      rw [getElem?_map_range m _ t.val t.isLt, hy_C t]; simp
    rw [hs, hcQ_sum']
  · dsimp only [mkRow]
    rw [sum_block_row m n _ _ _ y (by simp) hzNM, sum_zeroNM, zero_mul, add_zero, add_zero]
    have hs : (∑ t : Fin m, ((List.range m).map fun _ => (-1 : ℚ))[t.val]?.getD 0 * y[t.val]?.getD 0) =
        -(∑ t : Fin m, xQ (colC t)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [getElem?_map_range m _ t.val t.isLt, hy_C t]; simp
    rw [hs, hcQ_sum']
  · dsimp only [mkRow]
    rw [sum_block_row m n _ _ _ y hzM hzNM, sum_zero_map, sum_zeroNM, hy_L]; linarith
  · rcases hr4 with rfl | h4
    · dsimp only [mkRow]
      rw [sum_block_row m n _ _ _ y hzM (by simp [basisNM]), sum_zero_map,
        sum_basisNM n m hθ ht (-1) y, zero_mul, zero_add, add_zero, hy_S ⟨θ, hθ⟩ ⟨t, ht⟩]
      linarith [hsQ_nn' ⟨θ, hθ⟩ ⟨t, ht⟩]
    · split_ifs at h4 with hnm
      · simp only [List.mem_singleton] at h4; subst h4; dsimp only [mkRow]
        rw [sum_block_row m n _ _ _ y hzM (by simp [basisNM]), sum_zero_map,
          sum_basisNM n m hθ ht 1 y, zero_mul, zero_add, add_zero, hy_S ⟨θ, hθ⟩ ⟨t, ht⟩]
        have hbf : isMarked g x (etaDef g) θ t = false := by simpa using hnm
        linarith [hsQ_nm' ⟨θ, hθ⟩ ⟨t, ht⟩ hbf]
      · simp at h4
  · dsimp only [mkRow]
    rw [sum_block_row m n _ _ _ y hzM (flatMap_map_range_length n m _), sum_zero_map,
      zero_mul, zero_add, add_zero]
    rw [Finset.sum_eq_single ⟨θ, hθ⟩]
    · have hs : (∑ t : Fin m, ((List.range n).flatMap fun θ' => (List.range m).map fun _ =>
          if decide (θ' = θ) then (1 : ℚ) else 0)[θ * m + t.val]?.getD 0 * y[m + θ * m + t.val]?.getD 0) =
          ∑ t : Fin m, xQ (colS ⟨θ, hθ⟩ t) := Finset.sum_congr rfl fun t _ => by
        rw [getElem?_flatMap_map_range n m _ hθ t.isLt, hy_S ⟨θ, hθ⟩ t]; simp
      rw [hs, hsQ_sum' ⟨θ, hθ⟩]
    · intro θ' _ hne; apply Finset.sum_eq_zero; intro t _
      have hne' : θ'.val ≠ θ := fun h => hne (Fin.ext h)
      rw [getElem?_flatMap_map_range n m _ θ'.isLt t.isLt]; simp [hne']
    · intro ha; exact absurd (Finset.mem_univ _) ha
  · dsimp only [mkRow]
    rw [sum_block_row m n _ _ _ y hzM (flatMap_map_range_length n m _), sum_zero_map,
      zero_mul, zero_add, add_zero]
    rw [Finset.sum_eq_single ⟨θ, hθ⟩]
    · have hs : (∑ t : Fin m, ((List.range n).flatMap fun θ' => (List.range m).map fun _ =>
          if decide (θ' = θ) then (-1 : ℚ) else 0)[θ * m + t.val]?.getD 0 * y[m + θ * m + t.val]?.getD 0) =
          -(∑ t : Fin m, xQ (colS ⟨θ, hθ⟩ t)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [getElem?_flatMap_map_range n m _ hθ t.isLt, hy_S ⟨θ, hθ⟩ t]; simp
      rw [hs, hsQ_sum' ⟨θ, hθ⟩]
    · intro θ' _ hne; apply Finset.sum_eq_zero; intro t _
      have hne' : θ'.val ≠ θ := fun h => hne (Fin.ext h)
      rw [getElem?_flatMap_map_range n m _ θ'.isLt t.isLt]; simp [hne']
    · intro ha; exact absurd (Finset.mem_univ _) ha
  · let θf : Fin n := ⟨θ, hθ⟩
    let jf : Fin m := jRef θf
    rcases hr6 with hr6a | hr6b
    · rcases List.mem_map.mp hr6a with ⟨s, hs_mem, rfl⟩
      have hs : s < m := List.mem_range.mp hs_mem
      dsimp only [mkRow]
      rw [sum_block_row m n _ _ _ y (by simp [twoPointVec]) hzNM,
        sum_twoPointVec s jf.val hs jf.isLt _ _ y, sum_zeroNM, zero_mul, add_zero, add_zero]
      have hps : ((g.2.2[θ]?.getD ((0 : ℚ), [])).2)[s]?.getD ((0 : ℚ), (0 : ℚ)) =
          g.attackerPayoff θf ⟨s, hs⟩ := (attackerPayoff_eq g θf ⟨s, hs⟩).symm
      have hpj : ((g.2.2[θ]?.getD ((0 : ℚ), [])).2)[bestTarget g x θ]?.getD ((0 : ℚ), (0 : ℚ)) =
          g.attackerPayoff θf jf := (attackerPayoff_eq g θf jf).symm
      rw [hps, hpj]
      by_cases heq : s = jf.val
      · rw [ite_eq_left heq]
        have : (⟨s, hs⟩ : Fin m) = jf := Fin.ext heq; rw [this, sub_self]
      · rw [ite_eq_right heq, hy_C ⟨s, hs⟩, hy_C jf]
        linarith [hcostQ_ref' θf ⟨s, hs⟩]
    · rcases hr6b with ⟨t, ht, h6b⟩
      split_ifs at h6b with hmk
      · simp only [List.mem_singleton] at h6b; subst h6b; dsimp only [mkRow]
        rw [sum_block_row m n _ _ _ y (by simp [twoPointVec]) hzNM,
          sum_twoPointVec jf.val t jf.isLt ht _ _ y, sum_zeroNM, zero_mul, add_zero, add_zero]
        have hpt : ((g.2.2[θ]?.getD ((0 : ℚ), [])).2)[t]?.getD ((0 : ℚ), (0 : ℚ)) =
            g.attackerPayoff θf ⟨t, ht⟩ := (attackerPayoff_eq g θf ⟨t, ht⟩).symm
        have hpj : ((g.2.2[θ]?.getD ((0 : ℚ), [])).2)[bestTarget g x θ]?.getD ((0 : ℚ), (0 : ℚ)) =
            g.attackerPayoff θf jf := (attackerPayoff_eq g θf jf).symm
        rw [hpt, hpj]
        by_cases heq : jf.val = t
        · rw [ite_eq_left heq]
          have : jf = (⟨t, ht⟩ : Fin m) := Fin.ext heq; rw [this, sub_self]
        · rw [ite_eq_right heq, hy_C jf, hy_C ⟨t, ht⟩]
          linarith [hcostQ_mk' θf ⟨t, ht⟩ hmk]
      · simp at h6b
  · let tf : Fin m := ⟨t, ht⟩
    rcases hr7 with h7a | h7b
    · split_ifs at h7a with hne1
      · simp only [List.mem_singleton] at h7a; subst h7a; dsimp only [mkRow]
        rw [sum_block_row m n _ _ _ y hzM (flatMap_map_range_length n m _), sum_zero_map, zero_add, hy_L]
        have hsum : (∑ θ : Fin n, ∑ j : Fin m,
            ((List.range n).flatMap fun θ' => (List.range m).map fun j' =>
              if decide (j' = t) then (g.2.2[θ']?.getD ((0 : ℚ), [])).1 *
                ((g.2.1[t]?.getD ((0 : ℚ), (0 : ℚ))).2 - (g.2.1[t]?.getD ((0 : ℚ), (0 : ℚ))).1)
              else 0)[θ.val * m + j.val]?.getD 0 * y[m + θ.val * m + j.val]?.getD 0) =
            (∑ θ : Fin n, g.prior θ * xQ (colS θ tf)) * dtQ tf := by
          have h1 : ∀ θ : Fin n, (∑ j : Fin m,
              ((List.range n).flatMap fun θ' => (List.range m).map fun j' =>
                if decide (j' = t) then (g.2.2[θ']?.getD ((0 : ℚ), [])).1 *
                  ((g.2.1[t]?.getD ((0 : ℚ), (0 : ℚ))).2 - (g.2.1[t]?.getD ((0 : ℚ), (0 : ℚ))).1)
                else 0)[θ.val * m + j.val]?.getD 0 * y[m + θ.val * m + j.val]?.getD 0) =
              g.prior θ * xQ (colS θ tf) * dtQ tf := by
            intro θ; rw [Finset.sum_eq_single tf]
            · rw [getElem?_flatMap_map_range n m _ θ.isLt ht, hy_S θ tf]
              simp only [Option.getD_some, decide_true, ↓reduceIte, ← prior_eq g θ, dtQ,
                defenderPayoff_eq]; ring
            · intro j _ hne
              have hne' : j.val ≠ t := fun h => hne (Fin.ext h)
              rw [getElem?_flatMap_map_range n m _ θ.isLt j.isLt]; simp [hne']
            · intro ha; exact absurd (Finset.mem_univ _) ha
          simp only [h1, ← Finset.sum_mul]
        rw [hsum]
        have hne1' : x[t]?.getD 0 ≠ 1 := by simpa using hne1
        linarith [hprQ_le' tf hne1']
      · simp at h7a
    · split_ifs at h7b with hne0
      · simp only [List.mem_singleton] at h7b; subst h7b; dsimp only [mkRow]
        rw [sum_block_row m n _ _ _ y hzM (flatMap_map_range_length n m _), sum_zero_map, zero_add, hy_L]
        have hsum : (∑ θ : Fin n, ∑ j : Fin m,
            ((List.range n).flatMap fun θ' => (List.range m).map fun j' =>
              if decide (j' = t) then -((g.2.2[θ']?.getD ((0 : ℚ), [])).1 *
                ((g.2.1[t]?.getD ((0 : ℚ), (0 : ℚ))).2 - (g.2.1[t]?.getD ((0 : ℚ), (0 : ℚ))).1))
              else 0)[θ.val * m + j.val]?.getD 0 * y[m + θ.val * m + j.val]?.getD 0) =
            -((∑ θ : Fin n, g.prior θ * xQ (colS θ tf)) * dtQ tf) := by
          have h1 : ∀ θ : Fin n, (∑ j : Fin m,
              ((List.range n).flatMap fun θ' => (List.range m).map fun j' =>
                if decide (j' = t) then -((g.2.2[θ']?.getD ((0 : ℚ), [])).1 *
                  ((g.2.1[t]?.getD ((0 : ℚ), (0 : ℚ))).2 - (g.2.1[t]?.getD ((0 : ℚ), (0 : ℚ))).1))
                else 0)[θ.val * m + j.val]?.getD 0 * y[m + θ.val * m + j.val]?.getD 0) =
              -(g.prior θ * xQ (colS θ tf) * dtQ tf) := by
            intro θ; rw [Finset.sum_eq_single tf]
            · rw [getElem?_flatMap_map_range n m _ θ.isLt ht, hy_S θ tf]
              simp only [Option.getD_some, decide_true, ↓reduceIte, ← prior_eq g θ, dtQ,
                defenderPayoff_eq]; ring
            · intro j _ hne
              have hne' : j.val ≠ t := fun h => hne (Fin.ext h)
              rw [getElem?_flatMap_map_range n m _ θ.isLt j.isLt]; simp [hne']
            · intro ha; exact absurd (Finset.mem_univ _) ha
          simp only [h1, Finset.sum_neg_distrib, ← Finset.sum_mul]
        rw [hsum]
        have hne0' : x[t]?.getD 0 ≠ 0 := by simpa using hne0
        linarith [hprQ_ge' tf hne0']
      · simp at h7b

theorem h2_correct : ∀ (g : GameInput), g.Valid →
    0 < etaDef g ∧
    ∀ (x : List ℚ),
      let L := patLPDef (g, x)
      (∀ r ∈ L.2, r.1.length = L.1) ∧ (L.1 = 0 ∨ L.2 ≠ []) ∧
      (∀ y : List ℚ, y.length = L.1 →
        (∀ r ∈ L.2, (∑ j : Fin L.1, r.1[j.val]?.getD 0 * y[j.val]?.getD 0) ≤ r.2) →
        g.IsBayesNash (decodeDef (g, y))) ∧
      ((∃ (q : Fin g.numTypes → Fin g.numTargets → ℚ) (lam : ℚ),
          let c (t : Fin g.numTargets) := x[t.val]?.getD 0
          let u (θ : Fin g.numTypes) (t : Fin g.numTargets) :=
            (1 - c t) * (g.attackerPayoff θ t).1 + c t * (g.attackerPayoff θ t).2
          let p (t : Fin g.numTargets) :=
            (∑ θ : Fin g.numTypes, q θ t) * ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)
          x.length = g.numTargets ∧ (∑ t, c t) = (g.1 : ℚ) ∧
          (∀ t, 0 ≤ c t ∧ c t ≤ 1) ∧ 0 ≤ lam ∧
          (∀ θ, (∑ t, q θ t) = g.prior θ ∧ ∀ t, 0 ≤ q θ t) ∧
          (∀ θ t s, 0 < q θ t → u θ s ≤ u θ t + etaDef g) ∧
          (∀ t, 0 < c t → lam ≤ p t + etaDef g) ∧ (∀ t, c t < 1 → p t ≤ lam + etaDef g)) →
        ∃ y : List ℚ, y.length = L.1 ∧
          ∀ r ∈ L.2, (∑ j : Fin L.1, r.1[j.val]?.getD 0 * y[j.val]?.getD 0) ≤ r.2) := by
  intro g hg
  refine ⟨etaDef_pos g, fun x => ?_⟩
  obtain ⟨hwf1, hwf2⟩ := patLP_wf g x
  exact ⟨hwf1, hwf2, fun y hyl hy => patLP_sound g hg x y hyl hy, patLP_complete g hg x⟩

end KintaliCramer
