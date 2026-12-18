import Conjectures.Goldbach.AlreadFourTerm.Higher.GrowthCalculus
import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinates
import Conjectures.Goldbach.AlreadFourTerm.Higher.FieldDerivations
import Conjectures.Goldbach.AlreadFourTerm.Higher.DegreeTransfer


/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/-! 用基底的高度与扩张次数给出判别式的上界。 -/

/- P.M07829 · CrossRatioHeights.NumberFieldFinrankCondition -/
section
noncomputable section
namespace Arithmetic.w165611
open NumberField Height IsDedekindDomain Real Module MvPolynomial
def v647082: Prop :=
  ∀ d, ∃ C: ℝ, ∀ (F: Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S: Set F) (J: ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ →
      log |(discr F: ℝ)| ≤ C*J
end Arithmetic.w165611
end
end

/- P.M53808 · CrossRatioHeights.ArithmeticCondition -/
section
noncomputable section
namespace Arithmetic.w165611
open NumberField Height IsDedekindDomain Real Module MvPolynomial
def w773670: Prop :=
  ∀ (F: Type) [Field F] [NumberField F] (S: Set F), IntermediateField.adjoin ℚ S = ⊤ →
    ∃ T: Finset F, (T: Set F) ⊆ S ∧ T.card ≤ finrank ℚ F ∧ IntermediateField.adjoin ℚ (T: Set F) = ⊤
def w008676: Prop :=
  ∀ (K: Type) [Field K] [CharZero K] (n N: ℕ) (L: Finset (Fin n → K)), (∀ l ∈ L, l ≠ 0) → L.card ≤ N →
    ∃ c: Fin n → ℕ, (∀ i, c i ≤ N) ∧ ∀ l ∈ L, ∑ i, (c i: K)*l i ≠ 0
def w385454: Prop :=
  ∀ (F: Type) [Field F] [NumberField F] (θ: F), (∀ σ τ: F →ₐ[ℚ] ℂ, σ θ = τ θ → σ = τ) →
    IntermediateField.adjoin ℚ {θ} = ⊤
def w983496: Prop :=
  ∀ (F: Type) [Field F] [NumberField F] (T: Finset F), IntermediateField.adjoin ℚ (T: Set F) = ⊤ →
    ∃ c: F → ℕ, (∀ t, c t ≤ finrank ℚ F^2) ∧ IntermediateField.adjoin ℚ {∑ t ∈ T, (c t: F)*t} = ⊤
def w424858: Prop := w008676 → w385454 → w983496
def w511076: Prop :=
  ∀ (F: Type) [Field F] [NumberField F] (α: F), IsIntegral ℤ α → IntermediateField.adjoin ℚ {α} = ⊤ →
    |(discr F: ℝ)| ≤ |((Algebra.discr ℚ (fun i: Fin (finrank ℚ F) => α^(i: ℕ)): ℚ): ℝ)|
def w551664: Prop :=
  ∀ (F: Type) [Field F] [NumberField F] (α: F),
    log |((Algebra.discr ℚ (fun i: Fin (finrank ℚ F) => α^(i: ℕ)): ℚ): ℝ)| ≤
      2*((finrank ℚ F: ℝ) - 1)*logHeight₁ α+(finrank ℚ F: ℝ)^2*log 2
def w099134: Prop := w773670 → w983496 → w511076 → w551664 → v647082
end Arithmetic.w165611
end
end

/- P.M52724 · CrossRatioHeights.LogHTcard -/
section
noncomputable section
namespace Arithmetic.w165611
open NumberField Height Real Module
namespace w099134
theorem w556068 (F: Type) [Field F] [NumberField F] (m: ℕ) :
    logHeight₁ (m: F) ≤ finrank ℚ F*log m := by
  have h := logHeight₁_sum_le (K := F) (Finset.range m) (fun _ => (1: F))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, logHeight₁_one,
    smul_zero, add_zero, totalWeight_eq_finrank] at h
  exact h
theorem w672007 (F: Type) [Field F] [NumberField F] (T: Finset F) (c: F → ℕ)
    (J: ℝ) (hL0: 1 ≤ J) (hT: ∀ t ∈ T, logHeight₁ t ≤ J) (hc: ∀ t, c t ≤ finrank ℚ F^2)
    (hcard: T.card ≤ finrank ℚ F) :
    logHeight₁ (∑ t ∈ T, (c t: F)*t) ≤
      ((finrank ℚ F: ℝ)^2+(finrank ℚ F: ℝ)^4+finrank ℚ F)*J := by
  have hL4: (0: ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hL5: (0: ℝ) ≤ J := zero_le_one.trans hL0
  have hL3: (T.card: ℝ) ≤ finrank ℚ F := by exact_mod_cast hcard
  have hL2: ∀ t ∈ T, logHeight₁ ((c t: F)*t) ≤ (finrank ℚ F: ℝ)*(finrank ℚ F: ℝ)^2+J := by
    intro t ht
    have hct: (c t: ℝ) ≤ (finrank ℚ F: ℝ)^2 := by exact_mod_cast hc t
    calc logHeight₁ ((c t: F)*t) ≤ logHeight₁ (c t: F)+logHeight₁ t := logHeight₁_mul_le _ _
      _ ≤ finrank ℚ F*log (c t)+J := add_le_add (w556068 F _) (hT t ht)
      _ ≤ finrank ℚ F*(c t: ℝ)+J := by
        gcongr
        exact log_le_self (Nat.cast_nonneg _)
      _ ≤ (finrank ℚ F: ℝ)*(finrank ℚ F: ℝ)^2+J := by gcongr
  have hsum := logHeight₁_sum_le (K := F) T (fun t => (c t: F)*t)
  rw [totalWeight_eq_finrank] at hsum
  have hL1: log (T.card: ℝ) ≤ finrank ℚ F := (log_le_self (Nat.cast_nonneg _)).trans hL3
  have hL8: ∑ t ∈ T, logHeight₁ ((c t: F)*t) ≤
      (finrank ℚ F: ℝ)*((finrank ℚ F: ℝ)*(finrank ℚ F: ℝ)^2+J) := by
    calc ∑ t ∈ T, logHeight₁ ((c t: F)*t)
        ≤ ∑ t ∈ T, ((finrank ℚ F: ℝ)*(finrank ℚ F: ℝ)^2+J) := Finset.sum_le_sum hL2
      _ = T.card*((finrank ℚ F: ℝ)*(finrank ℚ F: ℝ)^2+J) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have hmul: (finrank ℚ F: ℝ)*log (T.card: ℝ) ≤ (finrank ℚ F: ℝ)*finrank ℚ F :=
    mul_le_mul_of_nonneg_left hL1 hL4
  have hL6: 0 ≤ ((finrank ℚ F: ℝ)^2+(finrank ℚ F: ℝ)^4)*(J - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.2 hL0)
  nlinarith
theorem w613633 (F: Type) [Field F] [NumberField F] (θ: F) (n: ℕ) (hn: n ≠ 0)
    (hle: (n: ℝ) ≤ mulHeight₁ θ) :
    logHeight₁ ((n: F)*θ) ≤ ((finrank ℚ F: ℝ)+1)*logHeight₁ θ := by
  have hL1: log (n: ℝ) ≤ logHeight₁ θ :=
    log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) hle
  calc logHeight₁ ((n: F)*θ) ≤ logHeight₁ (n: F)+logHeight₁ θ := logHeight₁_mul_le _ _
    _ ≤ finrank ℚ F*log n+logHeight₁ θ := by gcongr; exact w556068 F n
    _ ≤ finrank ℚ F*logHeight₁ θ+logHeight₁ θ := by gcongr
    _ = ((finrank ℚ F: ℝ)+1)*logHeight₁ θ := by ring
theorem w598696 (F: Type) [Field F] [NumberField F] (θ: F) (n: ℕ) (hn: n ≠ 0)
    (hθ: IntermediateField.adjoin ℚ {θ} = ⊤): IntermediateField.adjoin ℚ {(n: F)*θ} = ⊤ := by
  rw [eq_top_iff, ← hθ, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  have hn' : (n: F) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hmem := IntermediateField.mem_adjoin_simple_self ℚ ((n: F)*θ)
  have hinv: ((n: F))⁻¹ ∈ IntermediateField.adjoin ℚ {(n: F)*θ} :=
    inv_mem (natCast_mem _ n)
  simpa [hn'] using mul_mem hinv hmem
end w099134
open w099134 in
theorem w742074: w099134 := by
  intro hFG w528673 hDL w758293 d
  refine ⟨2*((d: ℝ) - 1)*((d: ℝ)+1)*((d: ℝ)^2+(d: ℝ)^4+d)+(d: ℝ)^2*log 2, ?_⟩
  intro F _ _ hd S J hL0 hS hgen
  obtain ⟨T, hTS, hTcard, w614408⟩ := hFG F S hgen
  obtain ⟨c, hc, w411643⟩ := w528673 F T w614408
  obtain ⟨n, hn, hnle, w603886⟩ := exists_nat_le_mulHeight₁ (∑ t ∈ T, (c t: F)*t)
  have hθ := w672007 F T c J hL0 (fun t ht => hS t (hTS ht)) hc hTcard
  have hα := w613633 F _ n hn hnle
  have h1 := hDL F _ w603886 (w598696 F _ n hn w411643)
  have h2 := w758293 F ((n: F) * ∑ t ∈ T, (c t: F)*t)
  have hdisc: 0 < |(discr F: ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have hL1 := (log_le_log hdisc h1).trans h2
  subst hd
  have hL7: (1: ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL5: (0: ℝ) ≤ J := zero_le_one.trans hL0
  have hpos := zero_le_logHeight₁ (∑ t ∈ T, (c t: F)*t)
  have hA: 2*((finrank ℚ F: ℝ) - 1)*logHeight₁ ((n: F) * ∑ t ∈ T, (c t: F)*t) ≤
      2*((finrank ℚ F: ℝ) - 1)*((finrank ℚ F: ℝ)+1) *
        ((finrank ℚ F: ℝ)^2+(finrank ℚ F: ℝ)^4+finrank ℚ F)*J := by
    have h3: 0 ≤ 2*((finrank ℚ F: ℝ) - 1) := by linarith
    calc _ ≤ 2*((finrank ℚ F: ℝ) - 1)*(((finrank ℚ F: ℝ)+1) *
          logHeight₁ (∑ t ∈ T, (c t: F)*t)) := mul_le_mul_of_nonneg_left hα h3
      _ ≤ 2*((finrank ℚ F: ℝ) - 1)*(((finrank ℚ F: ℝ)+1) *
          (((finrank ℚ F: ℝ)^2+(finrank ℚ F: ℝ)^4+finrank ℚ F)*J)) := by gcongr
      _ = _ := by ring
  have hB: (finrank ℚ F: ℝ)^2*log 2 ≤ (finrank ℚ F: ℝ)^2*log 2*J :=
    le_mul_of_one_le_right (by positivity) hL0
  nlinarith
end Arithmetic.w165611
end
end

/- P.M59027 · CrossRatioHeights.FinrankIntermediateField -/
section
noncomputable section
namespace Arithmetic.w165611
open Module
private theorem w566048 (F: Type) [Field F] [NumberField F] (S: Set F)
    (hS: IntermediateField.adjoin ℚ S = ⊤) :
    ∀ (n: ℕ) (T: Finset F), (T: Set F) ⊆ S →
      finrank (IntermediateField.adjoin ℚ (T: Set F)) F = n →
      ∃ U: Finset F, (U: Set F) ⊆ S ∧ U.card+1 ≤ T.card+n ∧
        IntermediateField.adjoin ℚ (U: Set F) = ⊤ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hTS hn
    by_cases htop: IntermediateField.adjoin ℚ (T: Set F) = ⊤
    · refine ⟨T, hTS, ?_, htop⟩
      have hpos: 0 < finrank (IntermediateField.adjoin ℚ (T: Set F)) F := finrank_pos
      omega
    · have hnot: ¬ S ⊆ IntermediateField.adjoin ℚ (T: Set F) := by
        intro hsub
        apply htop
        rw [eq_top_iff, ← hS]
        exact IntermediateField.adjoin_le_iff.mpr hsub
      obtain ⟨s, hsS, w941848⟩ := Set.not_subset.mp hnot
      classical
      have hlt: IntermediateField.adjoin ℚ (T: Set F) <
          IntermediateField.adjoin ℚ ((insert s T: Finset F): Set F) := by
        refine lt_of_le_of_ne (IntermediateField.adjoin.mono _ _ _ ?_) ?_
        · simp
        · intro heq
          apply w941848
          rw [heq]
          exact IntermediateField.subset_adjoin _ _ (by simp)
      have hL0 := IntermediateField.finrank_lt_of_gt (L := F) hlt
      obtain ⟨U, hUS, hcard, hU⟩ := ih _ (hn ▸ hL0) (insert s T)
        (by simpa [Set.insert_subset_iff] using ⟨hsS, hTS⟩) rfl
      refine ⟨U, hUS, ?_, hU⟩
      have := Finset.card_insert_le s T
      omega
theorem w913901: w773670 := by
  intro F _ _ S hS
  have hbot: finrank (IntermediateField.adjoin ℚ ((∅ : Finset F): Set F)) F = finrank ℚ F := by
    rw [Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot']
  obtain ⟨U, hUS, hcard, hU⟩ := w566048 F S hS _ ∅ (by simp) hbot
  refine ⟨U, hUS, ?_, hU⟩
  rw [Finset.card_empty] at hcard
  omega
end Arithmetic.w165611
end
end

/- P.M92023 · CrossRatioHeights.FinrankCard -/
section
noncomputable section
namespace Arithmetic.w165611
open Module
namespace w424858
theorem w157696 {F: Type} [Field F] [NumberField F] {T: Finset F}
    (hT: IntermediateField.adjoin ℚ (T: Set F) = ⊤) {σ τ: F →ₐ[ℚ] ℂ}
    (h: ∀ t ∈ T, σ t = τ t): σ = τ := by
  exact AlgHom.ext_of_adjoin_eq_top (IntermediateField.adjoin_eq_top_iff.mp hT) fun t ht => h t ht
end w424858
open w424858 in
theorem w788410: w424858 := by
  intro hL0 w830589 F _ _ T hT
  classical
  set d := finrank ℚ F
  set n := T.card
  let e: T ≃ Fin n := T.equivFin
  let v: (F →ₐ[ℚ] ℂ) × (F →ₐ[ℚ] ℂ) → Fin n → ℂ := fun p i => p.1 (e.symm i) - p.2 (e.symm i)
  let L: Finset (Fin n → ℂ) := (Finset.univ.filter fun p: (F →ₐ[ℚ] ℂ) × (F →ₐ[ℚ] ℂ) => p.1 ≠ p.2).image v
  have hL: ∀ l ∈ L, l ≠ 0 := by
    intro l hl w308160
    obtain ⟨⟨σ, τ⟩, hp, rfl⟩ := Finset.mem_image.mp hl
    refine (Finset.mem_filter.mp hp).2 (w157696 hT fun t ht => ?_)
    have := congrFun w308160 (e ⟨t, ht⟩)
    simpa [v, sub_eq_zero] using this
  have hcard: L.card ≤ d^2 := by
    calc L.card ≤ (Finset.univ.filter fun p: (F →ₐ[ℚ] ℂ) × (F →ₐ[ℚ] ℂ) => p.1 ≠ p.2).card :=
          Finset.card_image_le
      _ ≤ Fintype.card ((F →ₐ[ℚ] ℂ) × (F →ₐ[ℚ] ℂ)) := Finset.card_le_univ _
      _ = d^2 := by rw [Fintype.card_prod, AlgHom.card, sq]
  obtain ⟨c, hc, w916902⟩ := hL0 ℂ n (d^2) L hL hcard
  let c' : F → ℕ := fun x => if h: x ∈ T then c (e ⟨x, h⟩) else 0
  refine ⟨c', fun t => ?_, w830589 F _ fun σ τ hστ => ?_⟩
  · by_cases h: t ∈ T
    · simp only [c', h, ↓reduceDIte]; exact hc _
    · simp [c', h]
  · by_contra hL1
    apply w916902 (v (σ, τ)) (Finset.mem_image_of_mem v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL1⟩))
    have hsum: ∀ g: F → ℂ, ∑ t ∈ T, g t = ∑ i: Fin n, g (e.symm i) := by
      intro g
      rw [← Finset.sum_coe_sort T g]
      exact (Equiv.sum_comp e.symm (fun t: T => g t)).symm
    have hc' : ∀ i: Fin n, c' (e.symm i) = c i := by
      intro i
      simp [c', e]
    have key: σ (∑ t ∈ T, (c' t: F)*t) - τ (∑ t ∈ T, (c' t: F)*t) =
        ∑ i: Fin n, (c i: ℂ)*v (σ, τ) i := by
      simp only [map_sum, map_mul, map_natCast, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc']
    rw [← key, hστ, sub_self]
end Arithmetic.w165611
end
end

/- P.M95594 · CrossRatioHeights.HcardAbsurd -/
section
namespace Arithmetic.w165611
namespace w008676
theorem w529061 {K: Type} [Field K] [CharZero K] [DecidableEq K] {m: ℕ} (N: ℕ) {l: Fin (m+1) → K} (hl: l ≠ 0) :
    ((Fintype.piFinset fun _: Fin (m+1) => Finset.range (N+1)).filter
      fun c: Fin (m+1) → ℕ => ∑ i, (c i: K)*l i = 0).card ≤ (N+1)^m := by
  obtain ⟨j, hj⟩ : ∃ j, l j ≠ 0 := Function.ne_iff.1 hl
  have split: ∀ c: Fin (m+1) → ℕ, ∑ i, (c i: K)*l i =
      (c j: K)*l j + ∑ k, (c (j.succAbove k): K)*l (j.succAbove k) :=
    fun c => Fin.sum_univ_succAbove _ j
  calc _ ≤ (Fintype.piFinset fun _: Fin m => Finset.range (N+1)).card := by
        refine Finset.card_le_card_of_injOn (fun (c: Fin (m+1) → ℕ) (k: Fin m) => c (j.succAbove k)) ?_ ?_
        · intro c hc
          simp only [Finset.coe_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq, Finset.mem_coe] at hc ⊢
          exact fun k => hc.1 _
        · intro c hc c' hc' h
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc hc'
          have h' : ∀ k, c (j.succAbove k) = c' (j.succAbove k) := fun k => congrFun h k
          funext i
          rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
          · have e := hc.2.trans hc'.2.symm
            rw [split, split] at e
            simp only [h'] at e
            exact Nat.cast_injective (mul_right_cancel₀ hj (add_right_cancel e))
          · exact h' k
    _ = (N+1)^m := by rw [Fintype.card_piFinset_const, Finset.card_range]
end w008676
theorem w044963: w008676 := by
  intro K _ _ n N L hL hcard
  classical
  cases n with
  | zero => exact ⟨0, fun i => i.elim0, fun l hl => absurd (Subsingleton.elim l 0) (hL l hl)⟩
  | succ m =>
    let G := Fintype.piFinset fun _: Fin (m+1) => Finset.range (N+1)
    let B := L.biUnion fun l => G.filter fun c: Fin (m+1) → ℕ => ∑ i, (c i: K)*l i = 0
    have hB: B.card < G.card := by
      have hpos: 0 < (N+1)^m := by positivity
      calc B.card ≤ ∑ l ∈ L, (G.filter fun c: Fin (m+1) → ℕ => ∑ i, (c i: K)*l i = 0).card := Finset.card_biUnion_le
        _ ≤ ∑ _l ∈ L, (N+1)^m := Finset.sum_le_sum fun l hl => w008676.w529061 N (hL l hl)
        _ = L.card*(N+1)^m := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ N*(N+1)^m := Nat.mul_le_mul_right _ hcard
        _ < (N+1)^(m+1) := by rw [pow_succ]; nlinarith
        _ = G.card := by rw [Fintype.card_piFinset_const, Finset.card_range]
    obtain ⟨c, hL0, w536415⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
    refine ⟨c, fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hL0 i)), fun l hl h => w536415 ?_⟩
    exact Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_filter.2 ⟨hL0, h⟩⟩
end Arithmetic.w165611
end

/- P.M57585 · CrossRatioHeights.PrimitiveElementIffAlgHomEqOfEval -/
section
namespace Arithmetic.w165611
theorem w493103: w385454 := by
  intro F _ _ θ h
  exact (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) θ).mpr
    fun σ τ hστ => h σ τ hστ
end Arithmetic.w165611
end

/- P.M41916 · CrossRatioHeights.BasisFinrank -/
section
noncomputable section
namespace Arithmetic.w165611
open NumberField Module
private lemma w646098 {F: Type} [Field F] [NumberField F] {α: F}
    (hα: IsIntegral ℤ α) (hgen: IntermediateField.adjoin ℚ {α} = ⊤) :
    LinearIndependent ℚ (fun i: Fin (finrank ℚ F) => α^(i: ℕ)) := by
  have hL0: (minpoly ℚ α).natDegree = finrank ℚ F := by
    rw [← IntermediateField.adjoin.finrank hα.tower_top, hgen, IntermediateField.finrank_top']
  have h := (linearIndependent_pow (K := ℚ) α).comp (Fin.cast hL0.symm) (Fin.cast_injective _)
  simpa [Function.comp_def] using h
private lemma w500322 {F: Type} [Field F] [NumberField F] {x: F}
    (hx: IsIntegral ℤ x) (k: Free.ChooseBasisIndex ℤ (𝓞 F)) :
    IsIntegral ℤ ((integralBasis F).repr x k) := by
  obtain ⟨y, rfl⟩ : ∃ y: 𝓞 F, algebraMap (𝓞 F) F y = x :=
    ⟨⟨x, (mem_integralClosure_iff ℤ F).mpr hx⟩, rfl⟩
  rw [integralBasis_repr_apply]
  exact isIntegral_algebraMap
theorem w757019: w511076 := by
  intro F _ _ α hα hgen
  classical
  have hli := w646098 hα hgen
  let B: Basis (Fin (finrank ℚ F)) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank' _ hli (Fintype.card_fin _)
  have hB: ⇑B = fun i: Fin (finrank ℚ F) => α^(i: ℕ) :=
    coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hcard: Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = finrank ℚ F := by
    rw [← finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  set b' := (integralBasis F).reindex (Fintype.equivFinOfCardEq hcard) with hb'
  have hM: ∀ i j, IsIntegral ℤ (b'.toMatrix B i j) := by
    intro i j
    rw [Basis.toMatrix_apply, hb', Basis.repr_reindex_apply, hB]
    exact w500322 (hα.pow _) _
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.det hM)
  have hdisc: Algebra.discr ℚ B = (b'.toMatrix B).det^2*(discr F: ℚ) := by
    have h := Algebra.discr_of_matrix_vecMul (A := ℚ) (⇑b') (b'.toMatrix B)
    rw [b'.toMatrix_map_vecMul] at h
    rw [h, coe_discr, hb', Basis.coe_reindex, Algebra.discr_reindex]
  have hr0: r ≠ 0 := by
    rintro rfl
    have h := Algebra.discr_not_zero_of_basis ℚ B
    rw [hdisc, ← hr] at h
    simp at h
  have key: ((Algebra.discr ℚ (fun i: Fin (finrank ℚ F) => α^(i: ℕ)): ℚ): ℝ) =
      (r: ℝ)^2*(discr F: ℝ) := by
    rw [← hB, hdisc, ← hr]
    simp
  rw [key, abs_mul, abs_pow]
  have h1: (1: ℝ) ≤ |(r: ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hr0
  have h2: (1: ℝ) ≤ |(r: ℝ)| ^ 2 := one_le_pow₀ h1
  nlinarith [abs_nonneg (discr F: ℝ)]
end Arithmetic.w165611
end
end

/- P.M41401 · CrossRatioHeights.FinrankEquivFinOfCardEq -/
section
noncomputable section
namespace Arithmetic.w165611
open NumberField Real Module Finset
namespace w551664
theorem w972554 (n: ℕ) (f: Fin n → ℝ) :
    ∑ i, ∑ j ∈ Ioi i, (f i+f j) = ((n: ℝ) - 1) * ∑ i, f i := by
  have hswap: ∑ i, ∑ j ∈ Ioi i, f j = ∑ j, ∑ i ∈ Iio j, f j :=
    Finset.sum_comm' (fun i j => by simp)
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib, Finset.sum_add_distrib, hswap,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← add_mul, Fin.card_Ioi,
    Fin.card_Iio]
  have hi := i.isLt
  rw [← Nat.cast_add, show n - 1 - (i: ℕ)+i = n - 1 by omega, Nat.cast_sub (by omega: 1 ≤ n),
    Nat.cast_one]
theorem w072701 (a b: ℂ) :
    log⁺ ‖b - a‖ ≤ (log 2 / 2+log⁺ ‖a‖)+(log 2 / 2+log⁺ ‖b‖) := by
  have h := posLog_norm_add_le b (-a)
  rw [norm_neg, ← sub_eq_add_neg] at h
  linarith
theorem w764131 (n: ℕ) (v: Fin n → ℂ) :
    log⁺ (‖∏ i, ∏ j ∈ Ioi i, (v j - v i)‖ ^ 2) ≤
      ((n: ℝ) - 1)*(n*log 2+2 * ∑ i, log⁺ ‖v i‖) := by
  have h1: log⁺ (‖∏ i, ∏ j ∈ Ioi i, (v j - v i)‖ ^ 2) ≤
      2*log⁺ ‖∏ i, ∏ j ∈ Ioi i, (v j - v i)‖ := by
    rw [pow_two]
    linarith [posLog_mul (x := ‖∏ i, ∏ j ∈ Ioi i, (v j - v i)‖)
      (y := ‖∏ i, ∏ j ∈ Ioi i, (v j - v i)‖)]
  have h2: log⁺ ‖∏ i, ∏ j ∈ Ioi i, (v j - v i)‖ ≤ ∑ i, ∑ j ∈ Ioi i, log⁺ ‖v j - v i‖ := by
    rw [norm_prod]
    refine (posLog_prod _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_prod]
    exact posLog_prod _ _
  have h3: ∑ i, ∑ j ∈ Ioi i, log⁺ ‖v j - v i‖ ≤
      ∑ i, ∑ j ∈ Ioi i, ((log 2 / 2+log⁺ ‖v i‖)+(log 2 / 2+log⁺ ‖v j‖)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => w072701 _ _
  rw [w972554 n (fun i => log 2 / 2+log⁺ ‖v i‖), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h4: 2*(((n: ℝ) - 1)*(n*(log 2 / 2) + ∑ i, log⁺ ‖v i‖)) =
      ((n: ℝ) - 1)*(n*log 2+2 * ∑ i, log⁺ ‖v i‖) := by ring
  linarith
theorem w167424 {F: Type*} [Field F] [NumberField F] (x: F) :
    ∑ σ: F →ₐ[ℚ] ℂ, log⁺ ‖σ x‖ ≤ Height.logHeight₁ x := by
  classical
  have h1: ∑ σ: F →ₐ[ℚ] ℂ, log⁺ ‖σ x‖ = ∑ φ: F →+* ℂ, log⁺ ‖φ x‖ :=
    (Equiv.sum_comp (RingHom.equivRatAlgHom F ℂ) (fun σ: F →ₐ[ℚ] ℂ => log⁺ ‖σ x‖)).symm
  have h2: ∑ φ: F →+* ℂ, log⁺ ‖φ x‖ = ∑ w: InfinitePlace F, (w.mult: ℝ)*log⁺ (w x) := by
    rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ: F →+* ℂ => log⁺ ‖φ x‖)]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h: ∀ φ ∈ ({φ | InfinitePlace.mk φ = w}: Finset (F →+* ℂ)), log⁺ ‖φ x‖ = log⁺ (w x) := by
      intro φ hφ
      rw [← (Finset.mem_filter.1 hφ).2, InfinitePlace.apply]
    rw [Finset.sum_congr rfl h, Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  rw [h1, h2, NumberField.logHeight₁_eq]
  exact le_add_of_nonneg_right (finsum_nonneg fun _ => posLog_nonneg)
end w551664
theorem w139496: w551664 := by
  intro F _ _ α
  classical
  set d := finrank ℚ F
  let e: Fin d ≃ (F →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq (AlgHom.card ℚ F ℂ)).symm
  set v: Fin d → ℂ := fun i => e i α
  have hL0: Algebra.embeddingsMatrixReindex ℚ ℂ (fun i: Fin d => α^(i: ℕ)) e =
      (Matrix.vandermonde v).transpose := by
    ext i j
    simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, Matrix.vandermonde, v]
  have key := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ
    (fun i: Fin d => α^(i: ℕ)) e
  rw [hL0, Matrix.det_transpose, Matrix.det_vandermonde] at key
  have habs: |((Algebra.discr ℚ (fun i: Fin d => α^(i: ℕ)): ℚ): ℝ)| =
      ‖∏ i, ∏ j ∈ Ioi i, (v j - v i)‖ ^ 2 := by
    rw [← norm_pow, ← key, ← Complex.norm_ratCast]
    rfl
  have hS: ∑ i, log⁺ ‖v i‖ ≤ Height.logHeight₁ α := by
    have := Equiv.sum_comp e (fun σ: F →ₐ[ℚ] ℂ => log⁺ ‖σ α‖)
    simp only [v]
    rw [this]
    exact w551664.w167424 α
  have hL1: (1: ℝ) ≤ d := by exact_mod_cast Module.finrank_pos
  have hL2: 0 ≤ log 2 := log_nonneg one_le_two
  have hS0: 0 ≤ ∑ i, log⁺ ‖v i‖ := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have hmul: ((d: ℝ) - 1) * ∑ i, log⁺ ‖v i‖ ≤ ((d: ℝ) - 1)*Height.logHeight₁ α :=
    mul_le_mul_of_nonneg_left hS (by linarith)
  have hsq: ((d: ℝ) - 1)*d*log 2 ≤ (d: ℝ)^2*log 2 := by nlinarith
  rw [habs]
  calc log (‖∏ i, ∏ j ∈ Ioi i, (v j - v i)‖ ^ 2)
      ≤ log⁺ (‖∏ i, ∏ j ∈ Ioi i, (v j - v i)‖ ^ 2) := le_max_right _ _
    _ ≤ ((d: ℝ) - 1)*(d*log 2+2 * ∑ i, log⁺ ‖v i‖) :=
        w551664.w764131 d v
    _ ≤ 2*((d: ℝ) - 1)*Height.logHeight₁ α+(d: ℝ)^2*log 2 := by nlinarith
end Arithmetic.w165611
end
end

/- P.M68805 · CrossRatioHeights.PiFinsetIcc -/
section
namespace Arithmetic.V.v992012
open AbcStatement NumberField Height Module Polynomial
noncomputable def w481558 (d: ℕ) (M: ℤ): Finset ℤ[X] :=
  (Fintype.piFinset fun _: Fin (d+1) => Finset.Icc (-M) M).image
    fun c => ∑ i: Fin (d+1), monomial (i: ℕ) (c i)
theorem w199786 (d: ℕ) (M: ℤ): (w481558 d M).card ≤ (2*M.toNat+1)^(d+1) := by
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  exact Nat.pow_le_pow_left (by omega) _
theorem w911934 {d: ℕ} {M: ℤ} {p: ℤ[X]} (hp: p ∈ w481558 d M) :
    p.natDegree ≤ d := by
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hp
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans ?_
  exact Nat.lt_succ_iff.1 i.2
theorem w870244 {d: ℕ} {M: ℤ} {p: ℤ[X]} (hd: p.natDegree ≤ d) (hc: ∀ i, |p.coeff i| ≤ M) :
    p ∈ w481558 d M := by
  refine Finset.mem_image.2 ⟨fun i => p.coeff i, Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
  · exact Finset.mem_Icc.2 (abs_le.1 (hc i))
  · rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (p.coeff i))]
    exact (as_sum_range' p (d+1) (Nat.lt_succ_of_le hd)).symm
theorem w508327 {F: Type*} [Field F] [NumberField F] {z: F} {B: ℝ}
    (hz: logHeight₁ z ≤ B) (φ: F →+* ℂ): ‖φ z‖ ≤ Real.exp B := by
  rw [NumberField.logHeight₁_eq] at hz
  set v := InfinitePlace.mk φ
  have w573381: (v z).posLog ≤ ∑ w: InfinitePlace F, (w.mult: ℝ)*(w z).posLog := by
    calc (v z).posLog ≤ (v.mult: ℝ)*(v z).posLog := by
          have: (1: ℝ) ≤ v.mult := by exact_mod_cast v.one_le_mult
          nlinarith [Real.posLog_nonneg (x := v z)]
      _ ≤ _ := Finset.single_le_sum (f := fun w: InfinitePlace F => (w.mult: ℝ)*(w z).posLog)
          (fun w _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ v)
  have hfin: 0 ≤ ∑ᶠ w: FinitePlace F, (w z).posLog := finsum_nonneg fun w => Real.posLog_nonneg
  have hL1: Real.log ‖φ z‖ ≤ B := by
    rw [← InfinitePlace.apply]
    exact (Real.posLog_apply ▸ le_max_right _ _: Real.log _ ≤ _).trans (by linarith)
  rcases eq_or_lt_of_le (norm_nonneg (φ z)) with h | h
  · rw [← h]; positivity
  · exact (Real.log_le_iff_le_exp h).1 hL1
theorem w252662 {F: Type*} [Field F] [NumberField F] [DecidableEq F] {z: F} {B: ℝ}
    (hz: logHeight₁ z ≤ B) :
    ∃ n ∈ Finset.Icc 1 ⌊Real.exp B⌋₊, ∃ p ∈ w481558 (finrank ℚ F)
        ⌈max (Real.exp B*Real.exp B) 1^finrank ℚ F *
          ((finrank ℚ F).choose (finrank ℚ F / 2): ℝ)⌉,
      z ∈ ((p.map (algebraMap ℤ F)).roots.toFinset.image fun w => w / (n: F)) := by
  obtain ⟨n, w143865, hnle, hint⟩ := NumberField.exists_nat_le_mulHeight₁ z
  have hmul: mulHeight₁ z ≤ Real.exp B := by
    rw [logHeight₁_eq_log_mulHeight₁] at hz
    exact (Real.log_le_iff_le_exp (mulHeight₁_pos z)).1 hz
  have hnB: (n: ℝ) ≤ Real.exp B := hnle.trans hmul
  refine ⟨n, Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 w143865, Nat.le_floor hnB⟩, minpoly ℤ ((n: F)*z),
    ?_, ?_⟩
  · set w := (n: F)*z
    have hnorm: ∀ φ: F →+* ℂ, ‖φ w‖ ≤ Real.exp B*Real.exp B := fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul hnB (w508327 hz φ) (norm_nonneg _) (Real.exp_pos B).le
    have hL0 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine w870244 ?_ fun i => ?_
    · have hL2 := minpoly.natDegree_le (A := ℚ) w
      rwa [hL0, natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℚ))] at hL2
    · have hc := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) hnorm i
      rw [hL0, coeff_map] at hc
      have hc' : ((|(minpoly ℤ w).coeff i| : ℤ): ℝ) ≤
          max (Real.exp B*Real.exp B) 1^finrank ℚ F*((finrank ℚ F).choose (finrank ℚ F / 2): ℝ) := by
        rw [Int.cast_abs]
        simpa [Rat.norm_cast_real, Int.norm_eq_abs] using hc
      exact Int.cast_le.1 (hc'.trans (Int.le_ceil _))
  · refine Finset.mem_image.2 ⟨(n: F)*z, Multiset.mem_toFinset.2 ?_, ?_⟩
    · rw [mem_roots ((minpoly.monic hint).map _).ne_zero, IsRoot, eval_map, ← aeval_def]
      exact minpoly.aeval ℤ _
    · exact mul_div_cancel_left₀ z (Nat.cast_ne_zero.2 w143865)
end Arithmetic.V.v992012
end

/- P.M78596 · PowerSeriesAtPoints.CorollariesIntegralCondition -/
section
noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic.V.w618655
def w171614 (G: ℕ → ℕ): Prop := ∀ (F: Type) [Field F] [NumberField F],
  (∀ (T: Set F) (H: ℝ), IntermediateField.adjoin ℚ T = ⊤ → 0 ≤ H → (∀ x ∈ T, AbcStatement.ht x ≤ H) →
    Real.log |(discr F: ℝ)| ≤ G (finrank ℚ F)*(1+H)) ∧
  ∀ H: ℕ, {x: F | AbcStatement.ht x ≤ H}.encard ≤ G (finrank ℚ F+H)
def w302933: Prop := ∀ G G' : ℕ → ℕ, Lift G G' → w171614 G'
end Corollaries.Curves
end
end

/- P.M46960 · CrossRatioHeights.HGFinrank -/
section
noncomputable section
namespace Corollaries.Curves
open NumberField Module Height Real Arithmetic.V.w618655
namespace w302933
private theorem w759616 {F: Type} [Field F] [NumberField F] (x: F) :
    logHeight₁ x = finrank ℚ F*AbcStatement.ht x := by
  have hpos: (0: ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold AbcStatement.ht
  field_simp
private theorem w188650 {G: ℕ → ℕ} (hG: ValH G) (b: ℕ): b+2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b+2)).trans (hG.2 b)
private theorem w496146 {G: ℕ → ℕ} (hG: ValH G) (b: ℕ) {m n: ℕ} (h: m ≤ n) :
    G^[m] b ≤ G^[n] b := by
  have w424931: ∀ k, G^[k] b ≤ G^[k+1] b := by
    intro k
    induction k with
    | zero => exact (Nat.le_add_right b 2).trans (w188650 hG b)
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' G (k+1)]
      exact hG.1 ih
  exact monotone_nat_of_le_succ w424931 h
private theorem w966349 {G: ℕ → ℕ} (hG: ValH G) {d: ℕ} (hd: 1 ≤ d) :
    7*d^7 ≤ G (G d) := by
  set y := G d with hy
  have hdy: d+2 ≤ y := w188650 hG d
  have hL8: 3^3 ≤ y :=
    (Nat.pow_le_pow_left (by omega) 3).trans
      ((Nat.pow_le_pow_right (by omega) (by omega: 3 ≤ d+2)).trans (hG.2 d))
  have w376869: (y+2)^8 ≤ G y :=
    (Nat.pow_le_pow_right (by omega) (by omega: 8 ≤ y+2)).trans (hG.2 y)
  have h7: 7*d^7 ≤ (y+2)*(y+2)^7 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 7)
  calc 7*d^7 ≤ (y+2)*(y+2)^7 := h7
    _ = (y+2)^8 := by ring
    _ ≤ G y := w376869
private theorem w643438 {G: ℕ → ℕ} (hG: ValH G) {b: ℕ} (hb: 1 ≤ b) :
    3^(10*b^4) ≤ G^[3] b := by
  have hL12: G^[3] b = G (G (G b)) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [hL12]
  set y := G b with hy
  set w := G y with hw
  have hby: b+2 ≤ y := w188650 hG b
  have hL8: 3^3 ≤ y :=
    (Nat.pow_le_pow_left (by omega) 3).trans
      ((Nat.pow_le_pow_right (by omega) (by omega: 3 ≤ b+2)).trans (hG.2 b))
  have hL7: (y+2)^5 ≤ w :=
    (Nat.pow_le_pow_right (by omega) (by omega: 5 ≤ y+2)).trans (hG.2 y)
  have hL4: 10*b^4 ≤ w := by
    have h4: 10*b^4 ≤ (y+2)*(y+2)^4 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 4)
    calc 10*b^4 ≤ (y+2)*(y+2)^4 := h4
      _ = (y+2)^5 := by ring
      _ ≤ w := hL7
  have hL19: 1 ≤ b^4 := Nat.one_le_pow _ _ hb
  have hL10: 3 ≤ w+2 := by omega
  calc 3^(10*b^4) ≤ 3^(w+2) :=
        Nat.pow_le_pow_right (by norm_num) (hL4.trans (Nat.le_add_right w 2))
    _ ≤ (w+2)^(w+2) := Nat.pow_le_pow_left hL10 _
    _ ≤ G w := hG.2 w
private theorem w098678 (F: Type) [Field F] [NumberField F] (S: Set F) (J: ℝ)
    (hL0: 1 ≤ J) (hS: ∀ t ∈ S, logHeight₁ t ≤ J) (hgen: IntermediateField.adjoin ℚ S = ⊤) :
    Real.log |(discr F: ℝ)| ≤
      (2*((finrank ℚ F: ℝ) - 1)*((finrank ℚ F: ℝ)+1) *
        ((finrank ℚ F: ℝ)^2+(finrank ℚ F: ℝ)^4+finrank ℚ F) +
          (finrank ℚ F: ℝ)^2*Real.log 2)*J := by
  obtain ⟨T, hTS, hTcard, w614408⟩ := Arithmetic.w165611.w913901 F S hgen
  obtain ⟨c, hc, w411643⟩ := Arithmetic.w165611.w788410
    Arithmetic.w165611.w044963 Arithmetic.w165611.w493103 F T w614408
  obtain ⟨n, hn, hnle, w603886⟩ := exists_nat_le_mulHeight₁ (∑ t ∈ T, (c t: F)*t)
  have hθ := Arithmetic.w165611.w099134.w672007 F T c J hL0
    (fun t ht => hS t (hTS ht)) hc hTcard
  have hα := Arithmetic.w165611.w099134.w613633 F _ n hn hnle
  have h1 := Arithmetic.w165611.w757019 F _ w603886
    (Arithmetic.w165611.w099134.w598696 F _ n hn w411643)
  have h2 := Arithmetic.w165611.w139496 F ((n: F) * ∑ t ∈ T, (c t: F)*t)
  have hdisc: 0 < |(discr F: ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have hL2 := (Real.log_le_log hdisc h1).trans h2
  have hL1: (1: ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL21: (0: ℝ) ≤ J := zero_le_one.trans hL0
  have hpos := zero_le_logHeight₁ (∑ t ∈ T, (c t: F)*t)
  have hA: 2*((finrank ℚ F: ℝ) - 1)*logHeight₁ ((n: F) * ∑ t ∈ T, (c t: F)*t) ≤
      2*((finrank ℚ F: ℝ) - 1)*((finrank ℚ F: ℝ)+1) *
        ((finrank ℚ F: ℝ)^2+(finrank ℚ F: ℝ)^4+finrank ℚ F)*J := by
    have h3: 0 ≤ 2*((finrank ℚ F: ℝ) - 1) := by linarith
    calc _ ≤ 2*((finrank ℚ F: ℝ) - 1)*(((finrank ℚ F: ℝ)+1) *
          logHeight₁ (∑ t ∈ T, (c t: F)*t)) := mul_le_mul_of_nonneg_left hα h3
      _ ≤ 2*((finrank ℚ F: ℝ) - 1)*(((finrank ℚ F: ℝ)+1) *
          (((finrank ℚ F: ℝ)^2+(finrank ℚ F: ℝ)^4+finrank ℚ F)*J)) := by gcongr
      _ = _ := by ring
  have hB: (finrank ℚ F: ℝ)^2*Real.log 2 ≤ (finrank ℚ F: ℝ)^2*Real.log 2*J :=
    le_mul_of_one_le_right (by positivity) hL0
  nlinarith
private theorem w320910 (d: ℝ) (hd: 1 ≤ d) :
    (2*(d - 1)*(d+1)*(d^2+d^4+d)+d^2*Real.log 2)*d ≤ 7*d^7 := by
  have hL2: Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num: (0: ℝ) < 2)
    linarith
  have hL22: d^2 ≤ d^4 := pow_le_pow_right₀ hd (by norm_num)
  have hL17: d ≤ d^4 := by simpa using pow_le_pow_right₀ hd (by norm_num: 1 ≤ 4)
  have ha: (d - 1)*(d+1) ≤ d^2 := by nlinarith
  have ha0: 0 ≤ (d - 1)*(d+1) := by nlinarith
  have hb: d^2+d^4+d ≤ 3*d^4 := by linarith
  have hL3: 0 ≤ d^2+d^4+d := by positivity
  have hab := mul_le_mul ha hb hL3 (by positivity)
  have hL16: d^3 ≤ d^7 := pow_le_pow_right₀ hd (by norm_num)
  have hL18: 0 ≤ d := by linarith
  have hl: d^2*Real.log 2*d ≤ d^3 := by
    have: d^2*Real.log 2*d = d^3*Real.log 2 := by ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) hL2
  calc (2*(d - 1)*(d+1)*(d^2+d^4+d)+d^2*Real.log 2)*d
      = 2*d*((d - 1)*(d+1)*(d^2+d^4+d))+d^2*Real.log 2*d := by ring
    _ ≤ 2*d*(d^2*(3*d^4))+d^3 := by gcongr
    _ ≤ 2*d*(d^2*(3*d^4))+d^7 := by linarith
    _ = 7*d^7 := by ring
private theorem w189224 {G: ℕ → ℕ} (hG: ValH G) (F: Type) [Field F] [NumberField F]
    (T: Set F) (H: ℝ) (hT: IntermediateField.adjoin ℚ T = ⊤) (hH: 0 ≤ H)
    (hx: ∀ x ∈ T, AbcStatement.ht x ≤ H) :
    Real.log |(discr F: ℝ)| ≤ (G (G (finrank ℚ F)): ℝ)*(1+H) := by
  have hL1: (1: ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL0: 1 ≤ (finrank ℚ F: ℝ)*(1+H) := by nlinarith
  have hS: ∀ t ∈ T, logHeight₁ t ≤ (finrank ℚ F: ℝ)*(1+H) := fun t ht => by
    rw [w759616]
    have := hx t ht
    nlinarith
  have h1 := w098678 F T _ hL0 hS hT
  have h2 := w320910 (finrank ℚ F: ℝ) hL1
  have h3: (7: ℝ)*(finrank ℚ F: ℝ)^7 ≤ (G (G (finrank ℚ F)): ℝ) := by
    exact_mod_cast w966349 hG Module.finrank_pos
  have hL5: 0 ≤ 1+H := by linarith
  calc Real.log |(discr F: ℝ)| ≤ _ := h1
    _ = ((2*((finrank ℚ F: ℝ) - 1)*((finrank ℚ F: ℝ)+1) *
        ((finrank ℚ F: ℝ)^2+(finrank ℚ F: ℝ)^4+finrank ℚ F) +
          (finrank ℚ F: ℝ)^2*Real.log 2)*finrank ℚ F)*(1+H) := by ring
    _ ≤ (G (G (finrank ℚ F)): ℝ)*(1+H) :=
      mul_le_mul_of_nonneg_right (h2.trans h3) hL5
private theorem w721832 (F: Type) [Field F] [NumberField F] (H: ℕ) :
    {x: F | AbcStatement.ht x ≤ H}.encard ≤
      (⌊Real.exp ((finrank ℚ F: ℝ)*H)⌋₊ *
        (2*(⌈max (Real.exp ((finrank ℚ F: ℝ)*H)*Real.exp ((finrank ℚ F: ℝ)*H)) 1 ^
          finrank ℚ F*((finrank ℚ F).choose (finrank ℚ F / 2): ℝ)⌉).toNat+1) ^
            (finrank ℚ F+1)*finrank ℚ F: ℕ) := by
  classical
  set B: ℝ := (finrank ℚ F: ℝ)*H with hB
  set M: ℤ := ⌈max (Real.exp B*Real.exp B) 1^finrank ℚ F *
    ((finrank ℚ F).choose (finrank ℚ F / 2): ℝ)⌉ with hM
  set S: Finset F := (Finset.Icc 1 ⌊Real.exp B⌋₊ ×ˢ
    Arithmetic.V.v992012.w481558 (finrank ℚ F) M).biUnion
      fun q => (q.2.map (algebraMap ℤ F)).roots.toFinset.image fun w => w / (q.1: F)
  have hsub: {x: F | AbcStatement.ht x ≤ H} ⊆ S := fun z hz => by
    have hz' : logHeight₁ z ≤ B := by
      rw [w759616, hB]
      have hL11: AbcStatement.ht z ≤ H := hz
      exact mul_le_mul_of_nonneg_left hL11 (Nat.cast_nonneg _)
    obtain ⟨n, hn, p, hp, w042980⟩ := Arithmetic.V.v992012.w252662 hz'
    exact Finset.mem_biUnion.2 ⟨(n, p), Finset.mem_product.2 ⟨hn, hp⟩, w042980⟩
  have hcard: S.card ≤ ⌊Real.exp B⌋₊ * (2*M.toNat+1)^(finrank ℚ F+1)*finrank ℚ F := by
    refine Finset.card_biUnion_le.trans ?_
    have hq: ∀ q ∈ Finset.Icc 1 ⌊Real.exp B⌋₊ ×ˢ Arithmetic.V.v992012.w481558 (finrank ℚ F) M,
        ((q.2.map (algebraMap ℤ F)).roots.toFinset.image fun w => w / (q.1: F)).card ≤
          finrank ℚ F := fun q hq => by
      refine Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ?_)
      exact (Polynomial.card_roots' _).trans ((Polynomial.natDegree_map_le).trans
        (Arithmetic.V.v992012.w911934 (Finset.mem_product.1 hq).2))
    refine (Finset.sum_le_sum hq).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Arithmetic.V.v992012.w199786 _ _))
  calc {x: F | AbcStatement.ht x ≤ H}.encard ≤ (S: Set F).encard := Set.encard_le_encard hsub
    _ = (S.card: ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
    _ ≤ _ := by exact_mod_cast hcard
private theorem w724811 (n: ℕ): Real.exp n ≤ (3: ℝ)^n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le n
private theorem v708517 (d H: ℕ) (hd: 1 ≤ d) :
    ⌊Real.exp ((d: ℝ)*H)⌋₊ *
        (2*(⌈max (Real.exp ((d: ℝ)*H)*Real.exp ((d: ℝ)*H)) 1^d *
          (d.choose (d / 2): ℝ)⌉).toNat+1)^(d+1)*d ≤ 3^(10*(d+H)^4) := by
  have he: Real.exp ((d: ℝ)*H) ≤ ((3^(d*H): ℕ): ℝ) := by
    have := w724811 (d*H)
    push_cast at this ⊢
    exact this
  have hL15: ⌊Real.exp ((d: ℝ)*H)⌋₊ ≤ 3^(d*H) := by
    have := Nat.floor_le_floor (R := ℝ) he
    rwa [Nat.floor_natCast] at this
  have hL6: 1 ≤ Real.exp ((d: ℝ)*H)*Real.exp ((d: ℝ)*H) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (Real.one_le_exp (by positivity))
  have hL13: max (Real.exp ((d: ℝ)*H)*Real.exp ((d: ℝ)*H)) 1^d *
      (d.choose (d / 2): ℝ) ≤ (((3^(d*H)*3^(d*H))^d*2^d: ℕ): ℝ) := by
    rw [max_eq_left hL6]
    have hc: (d.choose (d / 2): ℝ) ≤ ((2^d: ℕ): ℝ) := by
      exact_mod_cast Nat.choose_le_two_pow d (d / 2)
    have hp: (Real.exp ((d: ℝ)*H)*Real.exp ((d: ℝ)*H))^d ≤
        (((3^(d*H)*3^(d*H))^d: ℕ): ℝ) := by
      push_cast
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul (by exact_mod_cast he) (by exact_mod_cast he) (by positivity) (by positivity)) d
    push_cast at hc hp ⊢
    exact mul_le_mul hp hc (by positivity) (by positivity)
  have hM: (⌈max (Real.exp ((d: ℝ)*H)*Real.exp ((d: ℝ)*H)) 1^d *
      (d.choose (d / 2): ℝ)⌉).toNat ≤ 3^(2*d*H*d+d) := by
    have h1: (⌈max (Real.exp ((d: ℝ)*H)*Real.exp ((d: ℝ)*H)) 1^d *
        (d.choose (d / 2): ℝ)⌉).toNat ≤ (3^(d*H)*3^(d*H))^d*2^d := by
      rw [Int.toNat_le]
      exact Int.ceil_le.2 (by exact_mod_cast hL13)
    have h2: (3^(d*H)*3^(d*H))^d*2^d ≤ 3^(2*d*H*d+d) := by
      rw [← pow_add, ← pow_mul, pow_add]
      refine Nat.mul_le_mul (le_of_eq ?_) (Nat.pow_le_pow_left (by norm_num) d)
      ring_nf
    exact h1.trans h2
  set m := (⌈max (Real.exp ((d: ℝ)*H)*Real.exp ((d: ℝ)*H)) 1^d *
      (d.choose (d / 2): ℝ)⌉).toNat
  have hm: 2*m+1 ≤ 3^(2*d*H*d+d+1) := by
    have: 1 ≤ 3^(2*d*H*d+d) := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega
  have hL23: d ≤ 3^d := (Nat.lt_pow_self (by norm_num)).le
  have hL9: d*H+(2*d*H*d+d+1)*(d+1)+d ≤ 10*(d+H)^4 := by
    have hb: 1 ≤ d+H := by omega
    have hdb: d ≤ d+H := Nat.le_add_right d H
    have hL14: H ≤ d+H := Nat.le_add_left H d
    have w456038: d*H ≤ (d+H)^4 := by
      calc d*H ≤ (d+H)*(d+H) := Nat.mul_le_mul hdb hL14
        _ = (d+H)^2 := by ring
        _ ≤ (d+H)^4 := Nat.pow_le_pow_right hb (by norm_num)
    have w475049: d*H*d*d ≤ (d+H)^4 := by
      calc d*H*d*d ≤ (d+H)*(d+H)*(d+H)*(d+H) := by gcongr
        _ = (d+H)^4 := by ring
    have w303567: d*H*d ≤ (d+H)^4 := by
      calc d*H*d ≤ (d+H)*(d+H)*(d+H) := by gcongr
        _ = (d+H)^3 := by ring
        _ ≤ (d+H)^4 := Nat.pow_le_pow_right hb (by norm_num)
    have w824431: d*d ≤ (d+H)^4 := by
      calc d*d ≤ (d+H)*(d+H) := by gcongr
        _ = (d+H)^2 := by ring
        _ ≤ (d+H)^4 := Nat.pow_le_pow_right hb (by norm_num)
    have w353047: d ≤ (d+H)^4 := hdb.trans (Nat.le_self_pow (by norm_num) _)
    have hL20: 1 ≤ (d+H)^4 := Nat.one_le_pow _ _ hb
    nlinarith
  calc _ ≤ 3^(d*H)*(3^(2*d*H*d+d+1))^(d+1)*3^d := by
        gcongr
    _ = 3^(d*H+(2*d*H*d+d+1)*(d+1)+d) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 3^(10*(d+H)^4) := Nat.pow_le_pow_right (by norm_num) hL9
end w302933
open w302933 in
theorem w493202: w302933 := by
  intro G G' hL F _ _
  obtain ⟨hG, hG'⟩ := hL
  refine ⟨fun T H hT hH hx => ?_, fun H => ?_⟩
  · have h1 := w189224 hG F T H hT hH hx
    have h2: (G (G (finrank ℚ F)): ℝ) ≤ G' (finrank ℚ F) := by
      exact_mod_cast (w496146 hG (finrank ℚ F) (by norm_num: 2 ≤ 99)).trans (hG' _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith))
  · have hb: 1 ≤ finrank ℚ F+H := le_add_right Module.finrank_pos
    refine (w721832 F H).trans ?_
    have h1 := v708517 (finrank ℚ F) H Module.finrank_pos
    have h2 := (w643438 hG hb).trans
      ((w496146 hG (finrank ℚ F+H) (by norm_num: 3 ≤ 99)).trans (hG' _))
    exact_mod_cast h1.trans h2
end Corollaries.Curves
end
end

/- P.M99787 · SuperellipticHeights.HeightOneSpectrum -/
section
namespace Corollaries
open NumberField IsDedekindDomain AbcStatement
variable {F: Type} [Field F] [NumberField F]
private lemma w570976: (0: ℝ) < Module.finrank ℚ F := by
  exact_mod_cast Module.finrank_pos
theorem w552000 (x: F): 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
@[simp] theorem w158926: ht (0: F) = 0 := by
  simp [ht]
@[simp] theorem w658758: ht (1: F) = 0 := by
  simp [ht]
@[simp] theorem w212495 (x: F): ht x⁻¹ = ht x := by
  rw [ht, ht, Height.logHeight₁_inv]
@[simp] theorem w120988 (x: F): ht (-x) = ht x := by
  rw [ht, ht, Height.logHeight₁_neg]
theorem w773028 (x: F) (n: ℕ): ht (x^n) = n*ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]
theorem w748277 (x y: F): ht (x*y) ≤ ht x+ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)
theorem w879351 (x y: F): ht (x / y) ≤ ht x+ht y := by
  rw [div_eq_mul_inv, ← w212495 y]
  exact w748277 x y⁻¹
theorem w080101 (x y: F): ht (x+y) ≤ ht x+ht y+Real.log 2 := by
  have hd := w570976 (F := F)
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  rw [ht, ht, ht, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne']
  linarith
theorem w727055 (x y: F): ht (x - y) ≤ ht x+ht y+Real.log 2 := by
  rw [sub_eq_add_neg, ← w120988 y]
  exact w080101 x (-y)
private lemma w789708 (w: FinitePlace F) (n: ℤ): w (n: F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F _ n
theorem w602686 (n: ℤ): ht (n: F) = Real.log (max |(n: ℝ)| 1) := by
  have hfin (w: FinitePlace F): Real.posLog (w (n: F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    exact w789708 w n
  have hsum: (∑ v: InfinitePlace F, (v.mult: ℝ)) = Module.finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [ht, NumberField.logHeight₁_eq]
  simp only [hfin, finsum_zero, add_zero, InfinitePlace.map_intCast, Int.norm_eq_abs,
    Real.posLog_abs]
  rw [← Finset.sum_mul, hsum, mul_div_cancel_left₀ _ w570976.ne', ← Real.posLog_abs,
    Real.posLog_eq_log_max_one (abs_nonneg _), max_comm]
end Corollaries
end

/- P.M65979 · SuperellipticHeights.LogBound -/
section
namespace Corollaries
open NumberField Polynomial AbcStatement InfinitePlace
open scoped Classical in
private lemma w322697 {K: Type} [Field K] [NumberField K] {M: Type}
    [CommMonoid M] (f: InfinitePlace K → M) :
    ∏ v: InfinitePlace K, f v^v.mult = ∏ φ: K →+* ℂ, f (mk φ) := by
  rw [← Finset.prod_fiberwise Finset.univ (fun φ => mk φ) (fun φ => f (mk φ))]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const,
    card_filter_mk_eq]
variable {F L: Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
open scoped Classical in
private lemma w800062 {M: Type} [CommMonoid M] (g: (F →+* ℂ) → M) :
    ∏ ψ: L →+* ℂ, g (ψ.comp (algebraMap F L)) = (∏ φ: F →+* ℂ, g φ)^Module.finrank F L := by
  rw [← Finset.prod_fiberwise Finset.univ (fun ψ: L →+* ℂ => ψ.comp (algebraMap F L)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun φ _ => ?_
  rw [Finset.prod_congr rfl (fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2]), Finset.prod_const]
  congr 1
  let: Algebra F ℂ := φ.toAlgebra
  rw [← AlgHom.card F L ℂ, ← Finset.card_univ]
  refine (Finset.card_nbij AlgHom.toRingHom (fun σ _ => ?_) AlgHom.coe_ringHom_injective.injOn
    (fun ψ hψ => ?_)).symm
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    ext c
    simp [RingHom.algebraMap_toAlgebra]
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hψ
    exact ⟨⟨ψ, fun c => by simp [RingHom.algebraMap_toAlgebra, ← hψ]⟩, by simp, rfl⟩
private lemma w395394 {M: Type} [CommMonoid M] (f: InfinitePlace F → M) :
    ∏ w: InfinitePlace L, f (w.comap (algebraMap F L))^w.mult =
      (∏ v: InfinitePlace F, f v^v.mult)^Module.finrank F L := by
  rw [w322697 (fun w: InfinitePlace L => f (w.comap (algebraMap F L))),
    w322697 f]
  simp_rw [comap_mk]
  exact w800062 (fun φ => f (mk φ))
private lemma w881135 {K: Type} [Field K] [NumberField K] (z: Fin 2 → 𝓞 K)
    (hz: (fun i => (z i: K)) ≠ 0) :
    Height.mulHeight (fun i => (z i: K))*(Ideal.span (Set.range z)).absNorm =
      ∏ v: InfinitePlace K, (⨆ i, v (z i))^v.mult := by
  have hz' : z ≠ 0 := fun h => hz (by ext i; simp [h])
  rw [NumberField.mulHeight_eq hz, mul_assoc, mul_comm (∏ᶠ v: FinitePlace K, _),
    absNorm_mul_finprod_finitePlace_eq_one hz', mul_one]
private lemma w899966 (x: F) :
    Height.mulHeight₁ (algebraMap F L x) = Height.mulHeight₁ x^Module.finrank F L := by
  obtain ⟨n, hn, a, ha, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  set y: Fin 2 → 𝓞 F := ![a, (n: 𝓞 F)] with hy
  set y' : Fin 2 → 𝓞 L := fun i => algebraMap (𝓞 F) (𝓞 L) (y i) with hy'
  have hcoe: ∀ i, ((y' i: 𝓞 L): L) = algebraMap F L (y i: F) := fun _ => rfl
  have hL0: (n: F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hL1: (n: L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hF: Height.mulHeight₁ x = Height.mulHeight (fun i => (y i: F)) := by
    rw [Height.mulHeight₁_eq_mulHeight, ← Height.mulHeight_smul_eq_mulHeight _ hL0]
    congr 1
    ext i
    fin_cases i <;> simp [hy, ha]
  have hL: Height.mulHeight₁ (algebraMap F L x) = Height.mulHeight (fun i => (y' i: L)) := by
    rw [Height.mulHeight₁_eq_mulHeight, ← Height.mulHeight_smul_eq_mulHeight _ hL1]
    congr 1
    ext i
    fin_cases i <;> simp [hcoe, hy, ← ha]
  have hL3: (fun i => (y i: F)) ≠ 0 := fun h => hL0 (by simpa [hy] using congrFun h 1)
  have hyL: (fun i => (y' i: L)) ≠ 0 := fun h => hL1 (by simpa [hcoe, hy] using congrFun h 1)
  have hL2: Ideal.span (Set.range y') =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 F) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hnorm: (Ideal.span (Set.range y')).absNorm =
      (Ideal.span (Set.range y)).absNorm^Module.finrank F L := by
    rw [hL2, Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]
  have hL4: ∏ w: InfinitePlace L, (⨆ i, w (y' i))^w.mult =
      (∏ v: InfinitePlace F, (⨆ i, v (y i))^v.mult)^Module.finrank F L := by
    rw [← w395394 (fun v: InfinitePlace F => ⨆ i, v (y i))]
    simp_rw [hcoe, comap_apply]
  have hL5 := w881135 y hL3
  have eL := w881135 y' hyL
  have hN: ((Ideal.span (Set.range y)).absNorm: ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_eq_bot]
    intro h
    have h1 := h (y 1) (Set.mem_range_self 1)
    simp only [hy, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    exact hL0 (by exact_mod_cast congrArg (fun c: 𝓞 F => (c: F)) h1)
  rw [hL, hF]
  rw [hL4, ← hL5, hnorm, Nat.cast_pow, mul_pow] at eL
  exact mul_right_cancel₀ (pow_ne_zero _ hN) eL
theorem w428660 {F L: Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x: F): ht (algebraMap F L x) = ht x := by
  have hd: (Module.finrank F L: ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [ht, ht, Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁,
    w899966, Real.log_pow, ← Module.finrank_mul_finrank ℚ F L, Nat.cast_mul]
  field_simp
end Corollaries
end

/- P.M11047 · BoundedHeightCurvePoints.IsIntegralAdjoin -/
section
noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V AbcStatement Height
namespace w010542
lemma w567055 {t c: ℝ} {n: ℕ} (hn: 0 < n) (hc: 1 ≤ c)
    (h: 1 < t → t^n ≤ c*t^(n - 1)): max t 1 ≤ c := by
  refine max_le ?_ hc
  by_contra hlt
  push Not at hlt
  have h1: 1 < t := lt_of_le_of_lt hc hlt
  have hp: 0 < t^(n - 1) := pow_pos (by linarith) _
  have hs: t^n = t*t^(n - 1) := by rw [← pow_succ']; congr 1; omega
  have := h h1
  rw [hs] at this
  have := le_of_mul_le_mul_right this hp
  linarith
variable {F: Type} [Field F]
lemma w388125 (v: AbsoluteValue F ℝ) {n: ℕ} (hn: 0 < n) (a: ℕ → F) (x: F)
    (hx: x^n + ∑ i ∈ Finset.range n, a i*x^i = 0) :
    max (v x) 1 ≤ n * ∏ i ∈ Finset.range n, max (v (a i)) 1 := by
  have hM: 1 ≤ ∏ i ∈ Finset.range n, max (v (a i)) 1 := Finset.one_le_prod₀ fun _ _ ↦ le_max_right _ _
  have hn' : (1: ℝ) ≤ n := by exact_mod_cast hn
  refine w567055 hn (one_le_mul_of_one_le_of_one_le hn' hM) fun h1 ↦ ?_
  have he: x^n = -∑ i ∈ Finset.range n, a i*x^i := eq_neg_of_add_eq_zero_left hx
  calc v x^n = v (x^n) := (map_pow v x n).symm
    _ = v (∑ i ∈ Finset.range n, a i*x^i) := by rw [he, map_neg_eq_map]
    _ ≤ ∑ i ∈ Finset.range n, v (a i*x^i) := v.sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range n, (∏ j ∈ Finset.range n, max (v (a j)) 1)*v x^(n - 1) := by
        gcongr with i hi
        rw [map_mul, map_pow]
        gcongr
        · exact Finset.le_prod_max_one hi fun j ↦ v (a j)
        · exact h1.le
        · have := Finset.mem_range.1 hi; omega
    _ = n*(∏ i ∈ Finset.range n, max (v (a i)) 1)*v x^(n - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
lemma w029022 {v: AbsoluteValue F ℝ} (w573381: IsNonarchimedean v) {n: ℕ} (hn: 0 < n)
    (a: ℕ → F) (x: F) (hx: x^n + ∑ i ∈ Finset.range n, a i*x^i = 0) :
    max (v x) 1 ≤ ∏ i ∈ Finset.range n, max (v (a i)) 1 := by
  have hM: 1 ≤ ∏ i ∈ Finset.range n, max (v (a i)) 1 := Finset.one_le_prod₀ fun _ _ ↦ le_max_right _ _
  have hs: (Finset.range n).Nonempty := Finset.nonempty_range_iff.2 hn.ne'
  refine w567055 hn hM fun h1 ↦ ?_
  have he: x^n = -∑ i ∈ Finset.range n, a i*x^i := eq_neg_of_add_eq_zero_left hx
  calc v x^n = v (x^n) := (map_pow v x n).symm
    _ = v (∑ i ∈ Finset.range n, a i*x^i) := by rw [he, map_neg_eq_map]
    _ ≤ (Finset.range n).sup' hs (fun i ↦ v (a i*x^i)) := w573381.apply_sum_le_sup hs
    _ ≤ (∏ j ∈ Finset.range n, max (v (a j)) 1)*v x^(n - 1) := by
        refine Finset.sup'_le hs _ fun i hi ↦ ?_
        rw [map_mul, map_pow]
        gcongr
        · exact Finset.le_prod_max_one hi fun j ↦ v (a j)
        · exact h1.le
        · have := Finset.mem_range.1 hi; omega
variable [AdmissibleAbsValues F]
open AdmissibleAbsValues Function in
lemma w050081 (x: F): (fun v: nonarchAbsVal ↦ v.val x ⊔ 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [HasFiniteMulSupport]
  refine Set.Finite.subset (hasFiniteMulSupport hx) fun v w573381 ↦ ?_
  simp only [mem_mulSupport] at w573381 ⊢
  intro h
  exact w573381 (by rw [h, max_self])
open AdmissibleAbsValues in
lemma w867356 {n: ℕ} (hn: 0 < n) (a: ℕ → F) (x: F)
    (hx: x^n + ∑ i ∈ Finset.range n, a i*x^i = 0) :
    mulHeight₁ x ≤ (n: ℝ)^totalWeight F * ∏ i ∈ Finset.range n, mulHeight₁ (a i) := by
  simp only [Height.mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ fun i _ ↦ w050081 (a i), ← Multiset.prod_map_prod, ← mul_assoc, ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦ w388125 v hn a x hx
  · exact finprod_le_finprod₀ (w050081 x) (fun _ ↦ by positivity)
      (Function.HasFiniteMulSupport.prod (fun i ↦ w050081 (a i)) _) fun v ↦
      w029022 (isNonarchimedean _ v.prop) hn a x hx
lemma w357921 {n: ℕ} (hn: 0 < n) (a: ℕ → F) (x: F)
    (hx: x^n + ∑ i ∈ Finset.range n, a i*x^i = 0) :
    logHeight₁ x ≤ totalWeight F*Real.log n + ∑ i ∈ Finset.range n, logHeight₁ (a i) := by
  simp only [logHeight₁_eq_log_mulHeight₁]
  have: ∀ i ∈ Finset.range n, mulHeight₁ (a i) ≠ 0 := fun _ _ ↦ by positivity
  have: (n: ℝ)^totalWeight F ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn.ne')
  pull (disch := first | assumption | positivity) Real.log
  exact Real.log_le_log (by positivity) (w867356 hn a x hx)
end w010542
end Corollaries.Curves
end
end

/- P.M15303 · BoundedHeightCurvePoints.EvalEvalLineCount -/
section
noncomputable section
namespace Corollaries.w530595
open NumberField Height Real Module Polynomial IsDedekindDomain IntermediateField Arithmetic.V.w618655
def v686540 (g: ℕ) (h: ℝ) {σ: Type} (P: MvPolynomial σ ℤ): Prop :=
  P.totalDegree ≤ g ∧ (∑ a ∈ P.support, |(P.coeff a: ℝ)|) ≤ exp h
def v915932 {σ Ω: Type} [CommRing Ω] (I: Set (MvPolynomial σ ℤ)) (u: σ → Ω): Prop :=
  ∀ f ∈ I, MvPolynomial.aeval u f = 0
variable (G: ℕ → ℕ)
def w530654: Prop := ∀ (g m: ℕ) (h: ℝ) (I: Set (MvPolynomial (Fin (m+1)) ℤ)), m ≤ g → 0 ≤ h →
  (∀ f ∈ I, v686540 g h f) → (∃ f ∈ I, f ≠ 0) → ∃ (c: Fin m → ℕ) (F: (MvPolynomial (Fin m) ℤ)[X]) (a: ℤ)
    (I' : Set (MvPolynomial (Fin m) ℤ)), (∀ i, c i ≤ g) ∧ a ≠ 0 ∧ F.leadingCoeff = MvPolynomial.C a ∧ F.natDegree ≤ g ∧
      (∀ j, v686540 g (h+G g) (F.coeff j)) ∧ (∀ f ∈ I', v686540 (G g) (G g*(1+h)) f) ∧
      ∀ (Ω: Type) [Field Ω] [CharZero Ω] (u: Fin m → Ω),
        (∀ t, v915932 I (Fin.cons t fun i => u i+c i*t: Fin (m+1) → Ω) →
          v915932 I' u ∧ F.eval₂ (MvPolynomial.aeval u).toRingHom t = 0) ∧
        (IsAlgClosed Ω → v915932 I' u → ∃ t, v915932 I (Fin.cons t fun i => u i+c i*t: Fin (m+1) → Ω))
def w769429 (n: ℕ) (J: ℝ) (F: Type) [Field F] [NumberField F]: Prop :=
  finrank ℚ F ≤ n ∧ log |(discr F: ℝ)| ≤ J
def w830581: Prop := ∀ (g: ℕ) (h: ℝ) (σ: Type) [Fintype σ] (I: Set (MvPolynomial σ ℤ)), Fintype.card σ ≤ g →
  0 ≤ h → (∀ f ∈ I, v686540 g h f) → (∃ u: σ → AlgebraicClosure ℚ, v915932 I u) →
    ∃ (F: Type) (_: Field F) (_: NumberField F) (u: σ → F), w769429 (G g) (G g*(1+h)) F ∧ v915932 I u ∧
      ∀ i, logHeight₁ (u i) ≤ G g*(1+h)
end Corollaries.w530595
end
end

/- P.M33586 · BoundedHeightCurvePoints.AdjoinSimpleGen -/
section
noncomputable section
namespace Corollaries.w530595
open NumberField Height Real Module Polynomial IntermediateField Arithmetic.V.w618655 AbcStatement
namespace w830581
variable {F: Type} [Field F]
lemma w799126 (v: AbsoluteValue F ℝ) (c: ℤ): v (c: F) ≤ |(c: ℝ)| := by
  have hn: ∀ n: ℕ, v (n: F) ≤ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      exact (v.add_le _ _).trans (by rw [map_one]; linarith)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c
  · push_cast; exact (hn _).trans (le_abs_self _)
  · push_cast; rw [map_neg_eq_map, abs_neg]; exact (hn _).trans (le_abs_self _)
lemma w908925 (v: AbsoluteValue F ℝ) {σ: Type} [Fintype σ] {d: ℕ} (P: MvPolynomial σ ℤ)
    (hd: P.totalDegree ≤ d) (x: σ → F) :
    v (MvPolynomial.aeval x P) ≤ (∑ a ∈ P.support, |(P.coeff a: ℝ)|) * ∏ i, max (v (x i)) 1^d := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [v.map_mul, v.map_prod]
  have hle: ∀ i, a i ≤ d := fun i => by
    have h1 := MvPolynomial.le_totalDegree ha
    have h2 := Finsupp.le_degree i a
    rw [Finsupp.degree_eq_sum] at h2
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    omega
  gcongr
  · exact w799126 v _
  · rw [v.map_pow]
    exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
      (pow_le_pow_right₀ (le_max_right _ _) (hle _))
lemma w843095 {v: AbsoluteValue F ℝ} (w573381: IsNonarchimedean v) {σ: Type} [Fintype σ]
    {d: ℕ} (P: MvPolynomial σ ℤ) (hd: P.totalDegree ≤ d) (x: σ → F) :
    v (MvPolynomial.aeval x P) ≤ ∏ i, max (v (x i)) 1^d := by
  have hM: (1: ℝ) ≤ ∏ i, max (v (x i)) 1^d :=
    Finset.prod_induction _ (fun y => 1 ≤ y)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun _ _ => one_le_pow₀ (le_max_right _ _)
  rcases P.support.eq_empty_or_nonempty with h0 | hL3
  · rw [MvPolynomial.support_eq_empty.1 h0, map_zero, map_zero]; linarith
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (w573381.apply_sum_le_sup hL3).trans (Finset.sup'_le _ _ fun a ha => ?_)
  have hle: ∀ i, a i ≤ d := fun i => by
    have h1 := MvPolynomial.le_totalDegree ha
    have h2 := Finsupp.le_degree i a
    rw [Finsupp.degree_eq_sum] at h2
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    omega
  rw [v.map_mul, v.map_prod]
  have hc: v (algebraMap ℤ F (P.coeff a)) ≤ 1 := by
    rw [eq_intCast]
    exact w573381.apply_intCast_le_one (by simp) (map_one v) (fun _ => map_neg_eq_map v _)
  calc v (algebraMap ℤ F (P.coeff a)) * ∏ i, v (x i^a i) ≤ 1 * ∏ i, max (v (x i)) 1^d := by
        gcongr
        rw [v.map_pow]
        exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
          (pow_le_pow_right₀ (le_max_right _ _) (hle _))
    _ = _ := one_mul _
section w854257
variable [AdmissibleAbsValues F]
open AdmissibleAbsValues Function
lemma w263608 (x: F): (fun v: nonarchAbsVal ↦ v.val x ⊔ 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [HasFiniteMulSupport]
  refine Set.Finite.subset (hasFiniteMulSupport hx) fun v w573381 ↦ ?_
  simp only [mem_mulSupport] at w573381 ⊢
  exact fun h ↦ w573381 (by rw [h, max_self])
lemma w705222 {a: ℝ} (ha: 0 ≤ a) (d: ℕ): max (a^d) 1 = max a 1^d := by
  rcases le_total a 1 with h | h
  · rw [max_eq_right h, one_pow, max_eq_right (pow_le_one₀ ha h)]
  · rw [max_eq_left h, max_eq_left (one_le_pow₀ h)]
lemma w790285 {σ: Type} [Fintype σ] {d: ℕ} {h: ℝ} {P: MvPolynomial σ ℤ} (hP: v686540 d h P)
    (hh: 0 ≤ h) (x: σ → F) :
    mulHeight₁ (MvPolynomial.aeval x P) ≤ exp h^totalWeight F * ∏ i, mulHeight₁ (x i^d) := by
  have hM: ∀ v: AbsoluteValue F ℝ, 1 ≤ ∏ i, max (v (x i^d)) 1 := fun v ↦ Finset.prod_induction _ (fun y ↦ 1 ≤ y)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun _ _ ↦ le_max_right _ _
  have hrw: ∀ v: AbsoluteValue F ℝ, ∏ i, max (v (x i)) 1^d = ∏ i, max (v (x i^d)) 1 := fun v ↦
    Finset.prod_congr rfl fun i _ ↦ by rw [v.map_pow, w705222 (v.nonneg _)]
  have arch: ∀ v: AbsoluteValue F ℝ, max (v (MvPolynomial.aeval x P)) 1 ≤ exp h * ∏ i, max (v (x i^d)) 1 := by
    intro v
    refine max_le ?_ ((hM v).trans (le_mul_of_one_le_left (by linarith [hM v]) (one_le_exp_iff.2 hh)))
    rw [← hrw]
    exact (w908925 v P hP.1 x).trans (by gcongr; exact hP.2)
  have w952183: ∀ v: nonarchAbsVal (K := F), max (v.val (MvPolynomial.aeval x P)) 1 ≤
      ∏ i, max (v.val (x i^d)) 1 := by
    intro v
    refine max_le ?_ (hM v.val)
    rw [← hrw]
    exact w843095 (isNonarchimedean _ v.prop) P hP.1 x
  simp only [Height.mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ fun i _ ↦ w263608 (x i^d), ← Multiset.prod_map_prod, ← mul_assoc,
    ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦ arch v
  · exact finprod_le_finprod₀ (w263608 _) (fun _ ↦ by positivity)
      (Function.HasFiniteMulSupport.prod (fun i ↦ w263608 _) _) w952183
lemma w240756 {σ: Type} [Fintype σ] {d: ℕ} {h: ℝ} {P: MvPolynomial σ ℤ}
    (hP: v686540 d h P) (hh: 0 ≤ h) (x: σ → F) :
    logHeight₁ (MvPolynomial.aeval x P) ≤ totalWeight F*h+d * ∑ i, logHeight₁ (x i) := by
  have hpos: ∀ i, 0 < mulHeight₁ (x i^d) := fun i ↦ mulHeight₁_pos _
  rw [logHeight₁_eq_log_mulHeight₁]
  calc log (mulHeight₁ _) ≤ log (exp h^totalWeight F * ∏ i, mulHeight₁ (x i^d)) :=
        log_le_log (mulHeight₁_pos _) (w790285 hP hh x)
    _ = _ := by
        rw [log_mul (by positivity) (Finset.prod_ne_zero_iff.2 fun i _ ↦ (hpos i).ne'), log_pow, log_exp,
          log_prod (fun i _ ↦ (hpos i).ne'), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← logHeight₁_eq_log_mulHeight₁, logHeight₁_pow]
end w854257
lemma w592948 [NumberField F] {σ: Type} [Fintype σ] {d: ℕ} {h: ℝ} {P: MvPolynomial σ ℤ}
    (hP: v686540 d h P) (hh: 0 ≤ h) (x: σ → F) :
    ht (MvPolynomial.aeval x P) ≤ h+d * ∑ i, ht (x i) := by
  have hd: (0: ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := w240756 hP hh x
  rw [totalWeight_eq_finrank] at key
  simp only [ht, ← Finset.sum_div]
  rw [div_le_iff₀ hd, add_mul, mul_div_assoc', div_mul_cancel₀ _ hd.ne']
  linarith
instance w157698 (S: Set (AlgebraicClosure ℚ)) [Finite S]: NumberField (adjoin ℚ S) where
  to_finiteDimensional := finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
def w895888 (x: AlgebraicClosure ℚ): ℝ := ht (AdjoinSimple.gen ℚ x)
lemma w436466 {E: IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField E] (x: E) :
    ht x = w895888 x := by
  have hle: ℚ⟮(x: AlgebraicClosure ℚ)⟯ ≤ E := adjoin_simple_le_iff.2 x.2
  let: Algebra ℚ⟮(x: AlgebraicClosure ℚ)⟯ E := (inclusion hle).toRingHom.toAlgebra
  rw [w895888, ← Corollaries.w428660 (L := E) (AdjoinSimple.gen ℚ (x: AlgebraicClosure ℚ))]
  rfl
lemma w578015: w895888 0 = 0 := by
  rw [w895888, show AdjoinSimple.gen ℚ (0: AlgebraicClosure ℚ) = 0 from Subtype.ext (AdjoinSimple.coe_gen ℚ 0)]
  simp [ht]
lemma w067298 {σ: Type} [Finite σ] (x: σ → AlgebraicClosure ℚ) :
    adjoin ℚ (Set.range fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x))) = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  have hL19: (adjoin ℚ (Set.range fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))).map
      (adjoin ℚ (Set.range x)).val = adjoin ℚ (Set.range x) := by
    rw [adjoin_map, ← Set.range_comp]
    rfl
  have hy: (y: AlgebraicClosure ℚ) ∈ (adjoin ℚ (Set.range fun i ↦
      (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))).map (adjoin ℚ (Set.range x)).val := by
    rw [hL19]; exact y.2
  obtain ⟨z, hz, hzy⟩ := hy
  rwa [show z = y from Subtype.ext hzy] at hz
lemma w942180 {m: ℕ} (u: Fin m → AlgebraicClosure ℚ) (t: AlgebraicClosure ℚ)
    (p: (adjoin ℚ (Set.range u))[X]) (hp: p ≠ 0) (hL7: aeval t p = 0) :
    finrank ℚ (adjoin ℚ (Set.range u ∪ {t})) ≤ finrank ℚ (adjoin ℚ (Set.range u))*p.natDegree := by
  rw [← adjoin_adjoin_left]
  change finrank ℚ (adjoin (adjoin ℚ (Set.range u)) {t}) ≤ _
  have hint: IsIntegral (adjoin ℚ (Set.range u)) t := (Algebra.IsIntegral.isIntegral (R := ℚ) t).tower_top
  have: FiniteDimensional (adjoin ℚ (Set.range u)) (adjoin (adjoin ℚ (Set.range u)) {t}) :=
    adjoin.finiteDimensional hint
  rw [← Module.finrank_mul_finrank ℚ (adjoin ℚ (Set.range u)), adjoin.finrank hint]
  gcongr
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ t hp hL7)
lemma w718945 {σ: Type} (E: IntermediateField ℚ (AlgebraicClosure ℚ)) (ξ: σ → E) :
    (algebraMap E (AlgebraicClosure ℚ)).comp (MvPolynomial.aeval (R := ℤ) ξ).toRingHom =
      (MvPolynomial.aeval (R := ℤ) fun i ↦ (ξ i: AlgebraicClosure ℚ)).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r ↦ by simp) fun i ↦ ?_
  change algebraMap E (AlgebraicClosure ℚ) (MvPolynomial.aeval ξ (MvPolynomial.X i)) =
    MvPolynomial.aeval (fun i ↦ (ξ i: AlgebraicClosure ℚ)) (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rfl
lemma w560716 [NumberField F] {n: ℕ} (hn: 0 < n) {a: F} (ha: a ≠ 0) (b: ℕ → F) (t: F)
    (hrel: a*t^n + ∑ i ∈ Finset.range n, b i*t^i = 0) :
    ht t ≤ Real.log n + ∑ i ∈ Finset.range n, ht (b i / a) := by
  have hx: t^n + ∑ i ∈ Finset.range n, b i / a*t^i = 0 := by
    have: t^n + ∑ i ∈ Finset.range n, b i / a*t^i = a⁻¹*(a*t^n + ∑ i ∈ Finset.range n, b i*t^i) := by
      rw [mul_add, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp
    rw [this, hrel, mul_zero]
  have hd: (0: ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h := Corollaries.Curves.w010542.w357921 hn (fun i ↦ b i / a) t hx
  rw [totalWeight_eq_finrank] at h
  unfold ht
  rw [div_le_iff₀ hd, add_mul, Finset.sum_mul]
  simp_rw [div_mul_cancel₀ _ hd.ne']
  linarith
variable (G: ℕ → ℕ)
lemma v791119 (elim: w530654 G) {m g X: ℕ} {h: ℝ} {I: Set (MvPolynomial (Fin (m+1)) ℤ)} (hm: m+1 ≤ g)
    (hL4: G g ≤ X) (hL1: g ≤ G g) (hh: 0 ≤ h) (hS: ∀ f ∈ I, v686540 g h f) (hL3: ∃ f ∈ I, f ≠ 0)
    (hz: ∃ u: Fin (m+1) → AlgebraicClosure ℚ, v915932 I u)
    (ih: ∀ (h' : ℝ) (I' : Set (MvPolynomial (Fin m) ℤ)), 0 ≤ h' → (∀ f ∈ I', v686540 (G g) h' f) →
      (∃ u: Fin m → AlgebraicClosure ℚ, v915932 I' u) → ∃ u: Fin m → AlgebraicClosure ℚ, v915932 I' u ∧
        finrank ℚ (adjoin ℚ (Set.range u)) ≤ X ∧ ∀ i, w895888 (u i) ≤ X*(1+h')) :
    ∃ v: Fin (m+1) → AlgebraicClosure ℚ, v915932 I v ∧ finrank ℚ (adjoin ℚ (Set.range v)) ≤ X*g ∧
      ∀ i, w895888 (v i) ≤ 13*(X: ℝ)^5*(1+h) := by
  obtain ⟨c, P, a, I', hc, ha, hlead, w795580, hL23, hI', hL8⟩ := elim g m h I (by omega) hh hS hL3
  obtain ⟨u₀, w407711⟩ := hz
  have hw: v915932 I' fun i ↦ u₀ i.succ - c i*u₀ 0 := by
    refine ((hL8 _ _).1 (u₀ 0) ?_).1
    convert w407711 using 1
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  obtain ⟨u, hu, w221256, hL28⟩ := ih _ I' (by positivity) hI' ⟨_, hw⟩
  obtain ⟨t, hvt⟩ := (hL8 _ u).2 inferInstance hu
  have hL13 := ((hL8 _ u).1 t hvt).2
  have hL14: P.coeff P.natDegree = MvPolynomial.C a := hlead
  refine ⟨_, hvt, ?_, ?_⟩
  ·
    set K := adjoin ℚ (Set.range u)
    let hL11: Fin m → K := fun i ↦ ⟨u i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    let p: K[X] := P.map (MvPolynomial.aeval (R := ℤ) hL11).toRingHom
    have hp: p ≠ 0 := by
      intro h0
      have := congrArg (fun q: K[X] ↦ q.coeff P.natDegree) h0
      simp only [p, coeff_map, hL14, coeff_zero] at this
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at this
      exact ha this
    have hL7: aeval t p = 0 := by
      rw [aeval_def, eval₂_map, w718945 K hL11]
      exact hL13
    calc finrank ℚ (adjoin ℚ (Set.range (Fin.cons t fun i ↦ u i+c i*t: Fin (m+1) → AlgebraicClosure ℚ)))
        ≤ finrank ℚ (adjoin ℚ (Set.range u ∪ {t})) := by
          refine finrank_le_of_le_right (adjoin_le_iff.2 ?_)
          rintro _ ⟨j, rfl⟩
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · exact subset_adjoin ℚ _ (Or.inr rfl)
          · simp only [Fin.cons_succ]
            exact add_mem (subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩))
              (mul_mem (IntermediateField.natCast_mem _ _) (subset_adjoin ℚ _ (Or.inr rfl)))
      _ ≤ finrank ℚ K*p.natDegree := w942180 u t p hp hL7
      _ ≤ X*g := Nat.mul_le_mul w221256 ((natDegree_map_le).trans w795580)
  ·
    set E := adjoin ℚ (Set.range u ∪ {t})
    let hL0: Fin m → E := fun i ↦ ⟨u i, subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)⟩
    let hL2: E := ⟨t, subset_adjoin ℚ _ (Or.inr rfl)⟩
    set n := P.natDegree with w910356
    let b: ℕ → E := fun i ↦ MvPolynomial.aeval hL0 (P.coeff i)
    have hL15: b n = (a: E) := by
      show MvPolynomial.aeval hL0 (P.coeff n) = _
      rw [hL14, MvPolynomial.aeval_C, eq_intCast]
    have hL10: P.eval₂ (MvPolynomial.aeval (R := ℤ) hL0).toRingHom hL2 = 0 := by
      apply (algebraMap E (AlgebraicClosure ℚ)).injective
      rw [hom_eval₂, w718945 E hL0, map_zero]
      exact hL13
    have hrel: (a: E)*hL2^n + ∑ i ∈ Finset.range n, b i*hL2^i = 0 := by
      rw [eval₂_eq_sum_range, Finset.sum_range_succ] at hL10
      rw [← hL15, add_comm]
      exact hL10
    have hL16: (a: E) ≠ 0 := Int.cast_ne_zero.2 ha
    have hn: 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0] at hrel
        simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero] at hrel
        exact absurd hrel hL16
      · exact h0
    have hX1: 1 ≤ X := by omega
    have hL6: (1: ℝ) ≤ X := by exact_mod_cast hX1
    have hgr: (g: ℝ) ≤ X := by exact_mod_cast hL1.trans hL4
    have hL37: (G g: ℝ) ≤ X := by exact_mod_cast hL4
    have hL34: (m: ℝ) ≤ X := by exact_mod_cast (by omega: m ≤ X)
    have hnr: (n: ℝ) ≤ X := by exact_mod_cast w795580.trans (hL1.trans hL4)
    have hk: (1: ℝ) ≤ 1+h := by linarith
    have hp2: (X: ℝ)^2 ≤ (X: ℝ)^5 := pow_le_pow_right₀ hL6 (by norm_num)
    have hL31: (X: ℝ)^4 ≤ (X: ℝ)^5 := pow_le_pow_right₀ hL6 (by norm_num)
    have hp1: (X: ℝ) ≤ (X: ℝ)^2 := by nlinarith
    have hL35: (X: ℝ)^5 ≤ (X: ℝ)^5*(1+h) := le_mul_of_one_le_right (by positivity) hk
    have hL12: ∀ j, ht (hL0 j) ≤ 2*(X: ℝ)^2*(1+h) := fun j ↦ by
      rw [w436466]
      refine (hL28 j).trans ?_
      have: (G g: ℝ)*(1+h) ≤ X*(1+h) := by gcongr
      nlinarith
    have hsum: ∑ j, ht (hL0 j) ≤ 2*(X: ℝ)^3*(1+h) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ hL12 j).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have: (0: ℝ) ≤ 2*(X: ℝ)^2*(1+h) := by positivity
      nlinarith
    have hb: ∀ i, ht (b i) ≤ 3*(X: ℝ)^4*(1+h) := fun i ↦ by
      refine (w592948 (hL23 i) (by positivity) hL0).trans ?_
      have h1: (g: ℝ) * ∑ j, ht (hL0 j) ≤ X*(2*(X: ℝ)^3*(1+h)) :=
        mul_le_mul hgr hsum (Finset.sum_nonneg fun j _ ↦ w552000 _) (by positivity)
      have h2: (X: ℝ) ≤ X^4 := by nlinarith
      nlinarith
    have ha' : ht (a: E) ≤ 3*(X: ℝ)^4*(1+h) := by
      rw [← hL15]
      exact hb n
    have hL29: ht hL2 ≤ 7*(X: ℝ)^5*(1+h) := by
      refine (w560716 hn hL16 b hL2 hrel).trans ?_
      have hL32: Real.log n ≤ X := (Real.log_le_sub_one_of_pos (by exact_mod_cast hn)).trans (by linarith)
      have hs: ∑ i ∈ Finset.range n, ht (b i / a) ≤ n*(6*(X: ℝ)^4*(1+h)) := by
        refine (Finset.sum_le_card_nsmul _ _ (6*(X: ℝ)^4*(1+h)) fun i _ ↦
          (Corollaries.w879351 _ _).trans (by linarith [hb i, ha'])).trans ?_
        rw [Finset.card_range, nsmul_eq_mul]
      have: (n: ℝ)*(6*(X: ℝ)^4*(1+h)) ≤ X*(6*(X: ℝ)^4*(1+h)) := by gcongr
      nlinarith
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [Fin.cons_zero]
      rw [show t = ((hL2: E): AlgebraicClosure ℚ) from rfl, ← w436466]
      nlinarith
    · simp only [Fin.cons_succ]
      rw [show u i+c i*t = ((hL0 i+(c i: E)*hL2: E): AlgebraicClosure ℚ) by push_cast; rfl,
        ← w436466]
      have hc' : ht ((c i: ℕ): E) ≤ X := by
        rw [← Int.cast_natCast, Corollaries.w602686]
        have hcg: ((c i: ℤ): ℝ) ≤ X := by
          push_cast
          exact (Nat.cast_le.2 (hc i)).trans hgr
        have hpos: (0: ℝ) < max |((c i: ℤ): ℝ)| 1 := lt_max_of_lt_right one_pos
        refine (Real.log_le_sub_one_of_pos hpos).trans ?_
        rw [abs_of_nonneg (by positivity)]
        have := max_le hcg hL6
        linarith
      have hL33: Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      calc ht (hL0 i+(c i: E)*hL2) ≤ ht (hL0 i)+ht ((c i: E)*hL2)+Real.log 2 := Corollaries.w080101 _ _
        _ ≤ ht (hL0 i)+(ht ((c i: ℕ): E)+ht hL2)+Real.log 2 := by gcongr; exact Corollaries.w748277 _ _
        _ ≤ 13*(X: ℝ)^5*(1+h) := by
          have e1: (X: ℝ)^2*(1+h) ≤ (X: ℝ)^5*(1+h) := by gcongr
          have e2: (X: ℝ) ≤ (X: ℝ)^5 := hp1.trans hp2
          have w694113: (1: ℝ) ≤ (X: ℝ)^5 := hL6.trans e2
          linarith [hL12 i]
lemma v720589 (hG: ValH G) (elim: w530654 G): ∀ (m g: ℕ) (h: ℝ) (I: Set (MvPolynomial (Fin m) ℤ)),
    m ≤ g → 0 ≤ h → (∀ f ∈ I, v686540 g h f) → (∃ u: Fin m → AlgebraicClosure ℚ, v915932 I u) →
      ∃ u: Fin m → AlgebraicClosure ℚ, v915932 I u ∧ finrank ℚ (adjoin ℚ (Set.range u)) ≤ G^[3*m+1] g ∧
        ∀ i, w895888 (u i) ≤ G^[3*m+1] g*(1+h) := by
  intro m
  induction m with
  | zero =>
    intro g h I _ _ _ hz
    obtain ⟨u, hu⟩ := hz
    refine ⟨u, hu, ?_, fun i ↦ i.elim0⟩
    rw [Set.range_eq_empty, adjoin_empty, IntermediateField.finrank_bot]
    have := hG.w877084 (3*0+1) g
    omega
  | succ m ih =>
    intro g h I hm hh hS hz
    have hL17: 1 ≤ G^[3*(m+1)+1] g := by
      have := hG.w877084 (3*(m+1)+1) g
      omega
    by_cases hL3: ∃ f ∈ I, f ≠ 0
    · have hX: G^[3*m+1] (G g) = G^[3*m+2] g := (Function.iterate_succ_apply G (3*m+1) g).symm
      have hL4: G g ≤ G^[3*m+1] (G g) := hG.w016201 _ _
      obtain ⟨v, w573381, w795580, hL5⟩ := v791119 G elim (X := G^[3*m+1] (G g)) hm hL4 (hG.valStrictBd2 g).le hh hS hL3 hz
        fun h' I' hh' hS' hz' ↦ ih (G g) h' I' (by have := (hG.valStrictBd2 g).le; omega) hh' hS' hz'
      rw [hX] at w795580 hL5
      have hL18: G^[3*m+2] g*g ≤ G^[3*m+3] g := hG.mulLeMax le_rfl (hG.w016201 _ _)
      have h2: G^[3*m+2] g+G^[3*m+2] g ≤ G^[3*m+3] g := hG.addmem le_rfl le_rfl
      have hL27: 6 ≤ G^[3*m+3] g := by
        have := hG.up (hG.w397981 g) (by omega: 2 ≤ 3*m+3)
        omega
      have hL20: (G^[3*m+2] g+G^[3*m+2] g)^6 ≤ G^[3*(m+1)+1] g := hG.derivle h2 hL27
      refine ⟨v, w573381, w795580.trans (hL18.trans (hG.w324033 (by omega) le_rfl)), fun i ↦ (hL5 i).trans ?_⟩
      have hr: (13: ℝ)*(G^[3*m+2] g: ℝ)^5 ≤ G^[3*(m+1)+1] g := by
        have h1: (1: ℝ) ≤ G^[3*m+2] g := by
          have := hG.w877084 (3*m+2) g
          exact_mod_cast (by omega: 1 ≤ G^[3*m+2] g)
        have hc: ((G^[3*m+2] g+G^[3*m+2] g)^6: ℕ) ≤ (G^[3*(m+1)+1] g: ℝ) := by
          exact_mod_cast hL20
        push_cast at hc
        have h5: (0: ℝ) ≤ (G^[3*m+2] g: ℝ)^5 := by positivity
        nlinarith
      gcongr
    · push Not at hL3
      have hbot: adjoin ℚ (Set.range (0: Fin (m+1) → AlgebraicClosure ℚ)) = ⊥ := by
        refine adjoin_eq_bot_iff.2 ?_
        rintro _ ⟨i, rfl⟩
        exact zero_mem _
      refine ⟨0, fun f hf ↦ by rw [hL3 f hf, map_zero], ?_, fun i ↦ ?_⟩
      · rw [hbot, IntermediateField.finrank_bot]
        exact hL17
      · rw [Pi.zero_apply, w578015]
        positivity
lemma w904758 {σ τ: Type} (e: σ ≃ τ) {g: ℕ} {h: ℝ} {P: MvPolynomial σ ℤ} (hP: v686540 g h P) :
    v686540 g h (MvPolynomial.rename e P) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_rename_le _ _).trans hP.1, ?_⟩
  rw [MvPolynomial.support_rename_of_injective e.injective,
    Finset.sum_image fun a _ b _ hab ↦ Finsupp.mapDomain_injective e.injective hab]
  simp_rw [MvPolynomial.coeff_rename_mapDomain _ e.injective]
  exact hP.2
end w830581
open w830581 in
theorem w774331 (G G' : ℕ → ℕ) (hG: v383889 1 G G') (facts: Curves.w171614 G) (elim: w530654 G) :
    w830581 G' := by
  intro g h σ _ I hcard hh hS hz
  classical
  obtain ⟨u₀, w407711⟩ := hz
  set m := Fintype.card σ
  let e: σ ≃ Fin m := Fintype.equivFin σ
  obtain ⟨w, hw, w795580, hL5⟩ := v720589 G hG.1 elim m g h (MvPolynomial.rename e '' I) hcard hh
    (by rintro _ ⟨f, hf, rfl⟩; exact w904758 e (hS f hf))
    ⟨u₀ ∘ e.symm, by
      rintro _ ⟨f, hf, rfl⟩
      rw [MvPolynomial.aeval_rename]
      convert w407711 f hf
      funext i
      simp⟩
  set u: σ → AlgebraicClosure ℚ := w ∘ e
  have hr: Set.range u = Set.range w := e.surjective.range_comp w
  set N := G^[3*m+1] g
  set E := adjoin ℚ (Set.range u)
  let hL0: σ → E := fun i ↦ ⟨u i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hd: finrank ℚ E ≤ N := by
    show finrank ℚ (adjoin ℚ (Set.range u)) ≤ N
    rw [hr]
    exact w795580
  have hdr: (0: ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have htu: ∀ i, ht (hL0 i) ≤ N*(1+h) := fun i ↦ by
    rw [w436466]
    exact hL5 (e i)
  have hL1 := hG.1
  have hL9: ∀ k ≤ 3*m+3, G^[k] g ≤ G' g := fun k hk ↦ by
    have hsq: 3*g+3 ≤ (g+2)^(g+2) :=
      (by nlinarith: 3*g+3 ≤ (g+2)^2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hL26: 3*m+3 ≤ G^[99] g :=
      (by omega: 3*m+3 ≤ 3*g+3).trans (hsq.trans ((hL1.2 g).trans (hL1.w324033 (i := 1) (j := 99) (by omega) le_rfl)))
    have := hG.2 g
    rw [Function.iterate_one] at this
    exact (hL1.w324033 hk le_rfl).trans ((hL1.w519721 (hL26.trans' le_rfl)).trans this)
  have hN1: 1+N ≤ G^[3*m+2] g := hL1.addmem (by have := hL1.w877084 (3*m+1) g; omega) le_rfl
  have hL22: G N = G^[3*m+2] g := (Function.iterate_succ_apply' G (3*m+1) g).symm
  have hL24: G N*(1+N) ≤ G' g := (hL1.mulLeMax (hL22.le) hN1).trans (hL9 _ le_rfl)
  have hNN: N*N ≤ G' g := (hL1.mulLeMax le_rfl le_rfl).trans (hL9 _ (by omega))
  have hL25: N ≤ G' g := hL9 _ (by omega)
  refine ⟨E, inferInstance, inferInstance, hL0, ⟨hd.trans hL25, ?_⟩, ?_, fun i ↦ ?_⟩
  · have hdisc := (facts E).1 (Set.range hL0) (N*(1+h)) (w067298 u) (by positivity)
      (by rintro _ ⟨i, rfl⟩; exact htu i)
    refine hdisc.trans ?_
    have hL36: (G (finrank ℚ E): ℝ) ≤ G N := by exact_mod_cast hL1.1 hd
    have hc: ((G N*(1+N): ℕ): ℝ) ≤ G' g := by exact_mod_cast hL24
    push_cast at hc
    have hL30: (0: ℝ) ≤ N := Nat.cast_nonneg _
    calc (G (finrank ℚ E): ℝ)*(1+N*(1+h)) ≤ G N*((1+N)*(1+h)) := by
          gcongr
          nlinarith
      _ = G N*(1+N)*(1+h) := by ring
      _ ≤ G' g*(1+h) := by gcongr
  · intro f hf
    apply (algebraMap E (AlgebraicClosure ℚ)).injective
    have := congrArg (fun φ: MvPolynomial σ ℤ →+* AlgebraicClosure ℚ ↦ φ f) (w718945 E hL0)
    simp only [RingHom.comp_apply] at this
    rw [map_zero]
    refine this.trans ?_
    have h0 := hw _ ⟨f, hf, rfl⟩
    rw [MvPolynomial.aeval_rename] at h0
    exact h0
  · have h1: logHeight₁ (hL0 i) = finrank ℚ E*ht (hL0 i) := by
      rw [ht]
      field_simp
    rw [h1]
    have hc: ((N*N: ℕ): ℝ) ≤ G' g := by exact_mod_cast hNN
    push_cast at hc
    have hL21: (finrank ℚ E: ℝ) ≤ N := by exact_mod_cast hd
    calc (finrank ℚ E: ℝ)*ht (hL0 i) ≤ N*(N*(1+h)) :=
          mul_le_mul hL21 (htu i) (w552000 _) (Nat.cast_nonneg _)
      _ = N*N*(1+h) := by ring
      _ ≤ G' g*(1+h) := by gcongr
end Corollaries.w530595
end
end

/- P.M34476 · MinimalPolynomialModels.SupportFilter -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.w930355.v633830
open MvPolynomial
def w381272 {s: ℕ} (e: Fin s → ℕ) (P: w222586 (s+1)): Polynomial (w222586 s) :=
  finSuccEquiv ℤ s (aeval (Fin.cases (X 0) fun i => X i.succ+C (e i: ℤ)*X 0: Fin (s+1) → w222586 (s+1)) P)
def w474792 {s: ℕ} (e: Fin s → ℕ): w222586 (s+1) →+* Polynomial (w222586 s) :=
  (finSuccEquiv ℤ s).toRingEquiv.toRingHom.comp
    (aeval (Fin.cases (X 0) fun i => X i.succ+C (e i: ℤ)*X 0: Fin (s+1) → w222586 (s+1))).toRingHom
theorem w227581 {s: ℕ} (e: Fin s → ℕ) (P: w222586 (s+1)): w474792 e P = w381272 e P := rfl
theorem w427776 {s: ℕ} (c: ℤ): finSuccEquiv ℤ s (C c) = Polynomial.C (C c) := by
  have h := (finSuccEquiv ℤ s).commutes c
  rw [MvPolynomial.algebraMap_eq] at h
  exact h.trans (congrArg (fun f: ℤ →+* Polynomial (w222586 s) => f c)
    (RingHom.ext_int _ (Polynomial.C.comp (C: ℤ →+* w222586 s))))
theorem w680900 {s: ℕ} (e: Fin s → ℕ) (c: ℤ): w381272 e (C c) = Polynomial.C (C c) := by
  rw [w381272, aeval_C, MvPolynomial.algebraMap_eq, w427776]
theorem w171882 {s: ℕ} (e: Fin s → ℕ): w381272 e (X 0) = Polynomial.X := by
  rw [w381272, aeval_X]
  simp only [Fin.cases_zero, finSuccEquiv_X_zero]
theorem w104983 {s: ℕ} (e: Fin s → ℕ) (i: Fin s) :
    w381272 e (X i.succ) = Polynomial.C (X i)+Polynomial.C (C (e i: ℤ))*Polynomial.X := by
  rw [w381272, aeval_X]
  simp only [Fin.cases_succ]
  rw [map_add, map_mul, finSuccEquiv_X_succ, finSuccEquiv_X_zero, w427776]
theorem w343668 {s: ℕ} (e: Fin s → ℕ) (j: Fin (s+1)): (w381272 e (X j)).natDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [w171882]
    exact Polynomial.natDegree_X_le
  · rw [w104983, add_comm]
    exact Polynomial.natDegree_linear_le
theorem w741534 {s: ℕ} (e: Fin s → ℕ): (w381272 e (X 0)).coeff 1 = 1 := by
  rw [w171882, Polynomial.coeff_X_one]
theorem w152466 {s: ℕ} (e: Fin s → ℕ) (i: Fin s) :
    (w381272 e (X i.succ)).coeff 1 = C (e i: ℤ) := by
  rw [w104983, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
  simp
theorem w347928 {s: ℕ} (e: Fin s → ℕ) (H: w222586 (s+1)) :
    w381272 e H = ∑ a ∈ H.support, Polynomial.C (C (H.coeff a)) * ∏ j, w381272 e (X j)^a j := by
  rw [← w227581]
  conv_lhs => rw [H.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, map_prod]
  simp only [map_pow, w227581, w680900]
theorem w721564 {R ι: Type} [CommRing R] (S: Finset ι) (g: ι → Polynomial R)
    (a: ι → ℕ) (hg: ∀ j, (g j).natDegree ≤ 1) :
    (∏ j ∈ S, g j^a j).natDegree ≤ ∑ j ∈ S, a j ∧
      (∏ j ∈ S, g j^a j).coeff (∑ j ∈ S, a j) = ∏ j ∈ S, (g j).coeff 1^a j := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro j S hj ih
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hp: (g j^a j).natDegree ≤ a j := by
      simpa using Polynomial.natDegree_pow_le_of_le (a j) (hg j)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    congr 1
    simpa using Polynomial.coeff_pow_of_natDegree_le (m := a j) (hg j)
theorem w901395 {s: ℕ} (e: Fin s → ℕ) (a: Fin (s+1) →₀ ℕ) :
    ∏ j, (w381272 e (X j)).coeff 1^a j = C (∏ i, (e i: ℤ)^a i.succ) := by
  rw [Fin.prod_univ_succ, w741534, one_pow, one_mul, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [w152466, map_pow]
theorem w024033 {s: ℕ} (a: Fin (s+1) →₀ ℕ) :
    (a.sum fun _ k => k) = a 0+(Finsupp.tail a).sum fun _ k => k := by
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_succ]
  simp only [Finsupp.tail_apply]
def w740543 {s: ℕ} (H: w222586 (s+1)): w222586 s :=
  ∑ a ∈ H.support.filter (fun a => (a.sum fun _ k => k) = H.totalDegree), monomial (Finsupp.tail a) (H.coeff a)
theorem w752137 {s: ℕ} (e: Fin s → ℕ) (a: Fin (s+1) →₀ ℕ) (c: ℤ) :
    eval (fun i => (e i: ℤ)) (monomial (Finsupp.tail a) c) = c * ∏ i, (e i: ℤ)^a i.succ := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [Finsupp.tail_apply]
theorem w306754 {s: ℕ} (e: Fin s → ℕ) (H: w222586 (s+1)) :
    (w381272 e H).natDegree ≤ H.totalDegree ∧
      (w381272 e H).coeff H.totalDegree = C (eval (fun i => (e i: ℤ)) (w740543 H)) := by
  classical
  have key: ∀ a: Fin (s+1) →₀ ℕ, (∏ j, w381272 e (X j)^a j).natDegree ≤ ∑ j, a j ∧
      (∏ j, w381272 e (X j)^a j).coeff (∑ j, a j) = C (∏ i, (e i: ℤ)^a i.succ) := fun a => by
    obtain ⟨h1, h2⟩ := w721564 Finset.univ (fun j => w381272 e (X j)) a
      (w343668 e)
    exact ⟨h1, h2.trans (w901395 e a)⟩
  have hsum: ∀ a: Fin (s+1) →₀ ℕ, (a.sum fun _ k => k) = ∑ j, a j := fun a =>
    Finsupp.sum_fintype _ _ fun _ => rfl
  have hle: ∀ a ∈ H.support, ∑ j, a j ≤ H.totalDegree := fun a ha => (hsum a).symm.le.trans (le_totalDegree ha)
  rw [w347928]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((key a).1.trans (hle a ha)), ?_⟩
  rw [Polynomial.finsetSum_coeff, w740543]
  simp only [map_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [← h, hsum a, (key a).2, w752137, map_mul]
  · have hlt: (∏ j, w381272 e (X j)^a j).natDegree < H.totalDegree :=
      (key a).1.trans_lt (lt_of_le_of_ne (hle a ha) (by rwa [hsum a] at h))
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
theorem w822182 {s: ℕ} (H: w222586 (s+1)) :
    (w740543 H).totalDegree ≤ H.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (w652168 _ _).trans ?_
  have h := (Finset.mem_filter.1 ha).2
  have h' := w024033 a
  omega
theorem w327744 {s: ℕ} (H: w222586 (s+1)) (hH: H ≠ 0): w740543 H ≠ 0 := by
  classical
  have hL0: H.support.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hH (support_eq_empty.1 h)
  obtain ⟨a₀, ha₀, hsup⟩ := Finset.exists_mem_eq_sup H.support hL0 fun a => a.sum fun _ k => k
  have hD: (a₀.sum fun _ k => k) = H.totalDegree := hsup.symm
  have hcoeff: (w740543 H).coeff (Finsupp.tail a₀) = H.coeff a₀ := by
    rw [w740543, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro b hb hba
      rw [if_neg]
      intro ht
      apply hba
      have hb' := (Finset.mem_filter.1 hb).2
      have h1 := w024033 b
      have h2 := w024033 a₀
      rw [ht] at h1
      have h0: b 0 = a₀ 0 := by omega
      rw [← Finsupp.cons_tail b, ← Finsupp.cons_tail a₀, h0, ht]
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨ha₀, hD⟩) h
  intro h
  apply mem_support_iff.1 ha₀
  rw [← hcoeff, h]
  simp
theorem w616809 {s: ℕ} (H: w222586 (s+1)) (hH: H ≠ 0) :
    ∃ (e: Fin s → ℕ) (h₀: ℤ), (∀ i, e i ≤ H.totalDegree) ∧ h₀ ≠ 0 ∧ (w381272 e H).leadingCoeff = C h₀ := by
  classical
  have hE := w327744 H hH
  have w795580: ∀ i, (w740543 H).degreeOf i ≤ H.totalDegree := fun i =>
    (degreeOf_le_totalDegree _ i).trans (w822182 H)
  have hx: ∃ x: Fin s → ℤ, (∀ i, x i ∈ (Finset.range (H.totalDegree+1)).image fun k: ℕ => (k: ℤ)) ∧
      eval x (w740543 H) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hE (eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => (Finset.range (H.totalDegree+1)).image fun k: ℕ => (k: ℤ))
      (fun i => by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        exact Nat.lt_succ_of_le (w795580 i)) hcon)
  obtain ⟨x, hxS, hL0⟩ := hx
  choose k hk hkx using fun i => Finset.mem_image.1 (hxS i)
  have hxk: x = fun i => ((k i: ℕ): ℤ) := funext fun i => (hkx i).symm
  rw [hxk] at hL0
  refine ⟨k, eval (fun i => (k i: ℤ)) (w740543 H),
    fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hk i)), hL0, ?_⟩
  obtain ⟨h1, h2⟩ := w306754 k H
  have hc: (w381272 k H).coeff H.totalDegree ≠ 0 := by
    rw [h2]
    intro h
    exact hL0 (MvPolynomial.C_injective (Fin s) ℤ (by rw [h, map_zero]))
  have hnd: (w381272 k H).natDegree = H.totalDegree := le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero hc)
  rw [Polynomial.leadingCoeff, hnd, h2]
theorem w850528 {s: ℕ} (e: Fin s → ℕ) (P: w222586 (s+1)) (t: Fin (s+1) → ℚ) :
    (w381272 e P).eval₂ (aeval fun i => t i.succ - e i*t 0).toRingHom (t 0) = aeval t P := by
  have h: (Polynomial.eval₂RingHom (aeval fun i => t i.succ - e i*t 0).toRingHom (t 0)).comp (w474792 e) =
      (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_
    · simp [w227581, w680900]
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp [w227581, w171882]
      · simp [w227581, w104983]
  exact RingHom.congr_fun h P
theorem w018706 {σ τ: Type} (Q: σ → MvPolynomial τ ℤ)
    (hQ: ∀ i, (Q i).totalDegree ≤ 1) (P: MvPolynomial σ ℤ): (aeval Q P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree ha))
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul le_rfl (hQ i)).trans (mul_one _).le)
theorem w820253 {X b s: ℕ} {f: w222586 (s+1)} (hf: MatDer X b f) (k: ℕ) :
    MatDer X b ((finSuccEquiv ℤ s f).coeff k) := by
  classical
  refine ⟨?_, le_trans ?_ hf.2⟩
  · by_cases h: (finSuccEquiv ℤ s f).coeff k = 0
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
    · exact (Nat.le_add_right _ _).trans ((totalDegree_coeff_finSuccEquiv_add_le f k h).trans hf.1)
  · have hinj: Function.Injective (Finsupp.cons k: (Fin s →₀ ℕ) → Fin (s+1) →₀ ℕ) := fun m m' h => by
      simpa using congrArg Finsupp.tail h
    unfold w526300
    calc ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support, (((finSuccEquiv ℤ s f).coeff k).coeff m).natAbs
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩, (f.coeff m).natAbs := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun m _ => by rw [finSuccEquiv_coeff_coeff]; rfl
      _ ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rw [mem_support_iff] at hm' ⊢
          rwa [finSuccEquiv_coeff_coeff] at hm'
theorem w669383 {σ: Type} (i: σ): w526300 (X i: MvPolynomial σ ℤ) = 1 := by
  rw [X, w289370]
  rfl
theorem w475224 {s: ℕ} (e: Fin s → ℕ) (j: Fin (s+1)) :
    (Fin.cases (X 0) (fun i => X i.succ+C (e i: ℤ)*X 0) j: w222586 (s+1)).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cases_zero]
    exact (totalDegree_X _).le
  · simp only [Fin.cases_succ]
    refine (totalDegree_add _ _).trans (max_le (totalDegree_X _).le ?_)
    rw [C_mul_X_eq_monomial]
    exact (w652168 _ _).trans (by simp)
theorem w661330 {X b s: ℕ} (e: Fin s → ℕ) (hX: 2 ≤ X) (he: ∀ i, e i ≤ b) (j: Fin (s+1)) :
    MatDer X (b+1) (Fin.cases (MvPolynomial.X 0) (fun i => MvPolynomial.X i.succ+C (e i: ℤ)*MvPolynomial.X 0) j :
      w222586 (s+1)) := by
  refine ⟨(w475224 e j).trans (by omega), ?_⟩
  have hL1 := w526343 hX (b+1)
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cases_zero]
    rw [w669383]
    omega
  · simp only [Fin.cases_succ]
    refine (w187810 _ _).trans ?_
    rw [w669383, C_mul_X_eq_monomial, w289370, Int.natAbs_natCast]
    have := he i
    omega
theorem w485583 (hSC: w689631) {X b s: ℕ} (e: Fin s → ℕ) (P: w222586 (s+1)) (hX: 2 ≤ X)
    (he: ∀ i, e i ≤ b) (hP: MatDer X b P) :
    w901085 X (b+b*(b+1)) (w381272 e P) ∧ (w381272 e P).natDegree ≤ b := by
  have hsub := (hSC (Fin (s+1)) X b (b+1) P P hX).2.2.2.2.2 (Fin (s+1)) _ hP (w661330 e hX he)
  have w795580: (w381272 e P).natDegree ≤ b := by
    rw [w381272, natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ 0).trans
      ((w018706 _ (w475224 e) P).trans hP.1)
  exact ⟨⟨w795580.trans (Nat.le_add_right _ _), fun k => w820253 hsub k⟩, w795580⟩
end Arithmetic.submoduleMatrix.w930355.v633830
end
end

/- P.M02982 · BoundedHeightCurvePoints.ArithmeticEffectiveForm -/
section
noncomputable section
namespace Corollaries.w530595
open MvPolynomial Arithmetic.submoduleMatrix.w930355 Arithmetic.submoduleMatrix.w930355.v633830
namespace w530654
theorem w757771 {Ω: Type} [CommRing Ω] {m: ℕ} (c: Fin m → ℕ) (P: MvPolynomial (Fin (m+1)) ℤ)
    (u: Fin m → Ω) (t: Ω) :
    (w381272 c P).eval₂ (aeval u).toRingHom t = aeval (Fin.cons t fun i => u i+c i*t: Fin (m+1) → Ω) P := by
  have h: (Polynomial.eval₂RingHom (aeval u).toRingHom t).comp (w474792 c) =
      (aeval (Fin.cons t fun i => u i+c i*t: Fin (m+1) → Ω)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun k => ?_) fun j => ?_
    · simp
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp [w227581, w171882]
      · simp [w227581, w104983, mul_comm]
  exact RingHom.congr_fun h P
theorem w099956 {σ: Type} (g: ℕ) (h: ℝ) (P: MvPolynomial σ ℤ) :
    v686540 g h P ↔ P.totalDegree ≤ g ∧ (w526300 P: ℝ) ≤ Real.exp h := by
  unfold v686540 w526300
  push_cast [Nat.cast_natAbs, Int.cast_abs]
  rfl
theorem w046969 {σ τ: Type} (w: σ → MvPolynomial τ ℤ) {B d: ℕ} (hB: 1 ≤ B)
    (hw: ∀ k, w526300 (w k) ≤ B) (P: MvPolynomial σ ℤ) (hP: P.totalDegree ≤ d) :
    w526300 (aeval w P) ≤ w526300 P*B^d := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w856059 _ _).trans ?_
  rw [w526300, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (w748342 _ _).trans (Nat.mul_le_mul (by rw [C_apply, w289370]) ?_)
  refine (w192587 _ _).trans ?_
  calc ∏ k ∈ a.support, w526300 (w k^a k) ≤ ∏ k ∈ a.support, B^a k :=
        Finset.prod_le_prod fun k _ => (w473754 _ _).trans (Nat.pow_le_pow_left (hw k) _)
    _ = B^(a.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ B^d := Nat.pow_le_pow_right hB ((le_totalDegree ha).trans hP)
theorem w521835 {s: ℕ} (f: MvPolynomial (Fin (s+1)) ℤ) (k: ℕ) :
    ((finSuccEquiv ℤ s f).coeff k).totalDegree ≤ f.totalDegree ∧
      w526300 ((finSuccEquiv ℤ s f).coeff k) ≤ w526300 f := by
  classical
  refine ⟨?_, ?_⟩
  · by_cases h: (finSuccEquiv ℤ s f).coeff k = 0
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
    · exact (Nat.le_add_right _ _).trans (totalDegree_coeff_finSuccEquiv_add_le f k h)
  · have hinj: Function.Injective (Finsupp.cons k: (Fin s →₀ ℕ) → Fin (s+1) →₀ ℕ) := fun m m' h => by
      simpa using congrArg Finsupp.tail h
    unfold w526300
    calc ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support, (((finSuccEquiv ℤ s f).coeff k).coeff m).natAbs
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩, (f.coeff m).natAbs := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun m _ => by rw [finSuccEquiv_coeff_coeff]; rfl
      _ ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rw [mem_support_iff] at hm' ⊢
          rwa [finSuccEquiv_coeff_coeff] at hm'
theorem w345733 {m g: ℕ} (c: Fin m → ℕ) (hc: ∀ i, c i ≤ g) (P: MvPolynomial (Fin (m+1)) ℤ)
    (hP: P.totalDegree ≤ g): (w381272 c P).natDegree ≤ g ∧ ∀ j, ((w381272 c P).coeff j).totalDegree ≤ g ∧
      w526300 ((w381272 c P).coeff j) ≤ w526300 P*(g+1)^g := by
  have w795580 := (w018706 _ (w475224 c) P).trans hP
  have hw: ∀ j, w526300 (Fin.cases (X 0) (fun i => X i.succ+C (c i: ℤ)*X 0) j :
      MvPolynomial (Fin (m+1)) ℤ) ≤ g+1 := by
    refine Fin.cases ?_ (fun i => ?_)
    · simp only [Fin.cases_zero]
      rw [w669383]
      omega
    · simp only [Fin.cases_succ]
      refine (w187810 _ _).trans ?_
      rw [w669383, C_mul_X_eq_monomial, w289370, Int.natAbs_natCast]
      have := hc i
      omega
  refine ⟨?_, fun j => ⟨(w521835 _ j).1.trans w795580, (w521835 _ j).2.trans
    (w046969 _ (by omega) hw P hP)⟩⟩
  rw [w381272, natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree _ 0).trans w795580
theorem w104913 {σ: Type} {n D: ℕ} {A: ℝ} (M: Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (hM: ∀ i j, (M i j).totalDegree ≤ D ∧ (w526300 (M i j): ℝ) ≤ A) :
    M.det.totalDegree ≤ n*D ∧ (w526300 M.det: ℝ) ≤ n.factorial*A^n := by
  have hs: ∀ (v: ℤˣ) (x: MvPolynomial σ ℤ), (v • x).totalDegree = x.totalDegree ∧ w526300 (v • x) = w526300 x := by
    intro v x
    rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp [w423254, totalDegree_neg]
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => ?_), ?_⟩
  · rw [(hs _ _).1]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (p i) i).totalDegree ≤ ∑ _i: Fin n, D := Finset.sum_le_sum fun i _ => (hM _ _).1
      _ = n*D := by simp
  · have h1: (w526300 (∑ p: Equiv.Perm (Fin n), Equiv.Perm.sign p • ∏ i, M (p i) i): ℝ) ≤
        ∑ p: Equiv.Perm (Fin n), ((∏ i, w526300 (M (p i) i): ℕ): ℝ) := by
      exact_mod_cast (w856059 _ _).trans (Finset.sum_le_sum fun p _ => by
        rw [(hs _ _).2]; exact w192587 _ _)
    refine h1.trans ?_
    calc ∑ p: Equiv.Perm (Fin n), ((∏ i, w526300 (M (p i) i): ℕ): ℝ) ≤ ∑ _p: Equiv.Perm (Fin n), A^n :=
          Finset.sum_le_sum fun p _ => by
            push_cast
            calc ∏ i, (w526300 (M (p i) i): ℝ) ≤ ∏ _i: Fin n, A :=
                  Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => (hM _ _).2
              _ = A^n := by simp
      _ = n.factorial*A^n := by simp [Fintype.card_perm]
theorem w608427 {R: Type} [CommRing R] (f q: Polynomial R) (m n: ℕ) (i j: Fin (m+n)) :
    ∃ k, Polynomial.sylvester f q m n i j = f.coeff k ∨ Polynomial.sylvester f q m n i j = q.coeff k ∨
      Polynomial.sylvester f q m n i j = 0 := by
  unfold Polynomial.sylvester
  simp only [Matrix.of_apply]
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · simp only [Fin.addCases_left]
    split_ifs
    · exact ⟨_, Or.inr (Or.inl rfl)⟩
    · exact ⟨0, Or.inr (Or.inr rfl)⟩
  · simp only [Fin.addCases_right]
    split_ifs
    · exact ⟨_, Or.inl rfl⟩
    · exact ⟨0, Or.inr (Or.inr rfl)⟩
theorem v005872 {G G' : ℕ → ℕ} (hL: Arithmetic.V.w618655.Lift G G') (g: ℕ): (g+1)^g ≤ G' g ∧ 2*g*g ≤ G' g ∧
    2*g ≤ G' g ∧ (2*g).factorial*((g+1)*(g*g+1)^g*(g+1)^g)^(2*g) ≤ G' g := by
  have hG := hL.1
  have h0: g ≤ G^[2] g := hG.w016201 2 g
  have h1: 1 ≤ G^[2] g := le_trans (by norm_num) (hG.w397981 g)
  have h2: 2 ≤ G^[2] g := le_trans (by norm_num) (hG.w397981 g)
  have a1: g+1 ≤ G^[3] g := hG.addmem h0 h1
  have a2: 2*g ≤ G^[3] g := hG.mulLeMax h2 h0
  have a3: g*g ≤ G^[3] g := hG.mulLeMax h0 h0
  have w747348: (g+1)^g ≤ G^[4] g := hG.derivle a1 (hG.up h0 (by norm_num))
  have hL12: g*g+1 ≤ G^[4] g := hG.addmem a3 (hG.up h1 (by norm_num))
  have hL11: 2*g*g ≤ G^[4] g := hG.mulLeMax a2 (hG.up h0 (by norm_num))
  have hL15: (2*g).factorial ≤ G^[4] g := hG.v435866 a2
  have c1: (g*g+1)^g ≤ G^[5] g := hG.derivle hL12 (hG.up h0 (by norm_num))
  have d1: (g+1)*(g*g+1)^g ≤ G^[6] g := hG.mulLeMax (hG.up a1 (by norm_num)) c1
  have e1: (g+1)*(g*g+1)^g*(g+1)^g ≤ G^[7] g := hG.mulLeMax d1 (hG.up w747348 (by norm_num))
  have f1: ((g+1)*(g*g+1)^g*(g+1)^g)^(2*g) ≤ G^[8] g := hG.derivle e1 (hG.up a2 (by norm_num))
  have g1 := hG.mulLeMax (hG.up hL15 (by norm_num)) f1
  exact ⟨hL.le w747348 (by norm_num), hL.le hL11 (by norm_num), hL.le a2 (by norm_num), hL.le g1 (by norm_num)⟩
theorem w241336 {m g: ℕ} {h: ℝ} (φ: Fin g → MvPolynomial (Fin (m+1)) ℤ) (hφ: ∀ k, v686540 g h (φ k))
    {l: ℕ} (hl: l ≤ g*g): (∑ k: Fin g, C ((l: ℤ)^(k: ℕ))*φ k).totalDegree ≤ g ∧
      (w526300 (∑ k: Fin g, C ((l: ℤ)^(k: ℕ))*φ k): ℝ) ≤ g*(g*g+1)^g*Real.exp h := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_), ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact ((w099956 _ _ _).1 (hφ k)).1
  · have hk: ∀ k: Fin g, w526300 (C ((l: ℤ)^(k: ℕ))*φ k) ≤ (g*g+1)^g*w526300 (φ k) := fun k => by
      refine (w748342 _ _).trans (Nat.mul_le_mul_right _ ?_)
      rw [C_apply, w289370, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) k.2.le)
    have hsum: (w526300 (∑ k: Fin g, C ((l: ℤ)^(k: ℕ))*φ k): ℝ) ≤
        ∑ k: Fin g, (((g*g+1)^g*w526300 (φ k): ℕ): ℝ) := by
      exact_mod_cast (w856059 _ _).trans (Finset.sum_le_sum fun k _ => hk k)
    refine hsum.trans ?_
    calc ∑ k: Fin g, (((g*g+1)^g*w526300 (φ k): ℕ): ℝ) ≤ ∑ _k: Fin g, ((g*g+1)^g*Real.exp h: ℝ) :=
          Finset.sum_le_sum fun k _ => by
            push_cast
            exact mul_le_mul_of_nonneg_left ((w099956 _ _ _).1 (hφ k)).2 (by positivity)
      _ = g*(g*g+1)^g*Real.exp h := by simp [mul_assoc]
end w530654
open w530654 in
theorem w030589: ∀ (G G' : ℕ → ℕ), Arithmetic.V.w618655.Lift G G' → w530654 G' := by
  intro G G' hG g m h I hm hh hI w713276
  classical
  obtain ⟨f₀, w592942, hf₀⟩ := w713276
  have w795580: ∀ f ∈ I, f.totalDegree ≤ g := fun f hf => ((w099956 _ _ _).1 (hI f hf)).1
  obtain ⟨c, a, hc, ha, hlead⟩ := w616809 f₀ hf₀
  have hcg: ∀ i, c i ≤ g := fun i => (hc i).trans (w795580 f₀ w592942)
  obtain ⟨L1, L2, w556393, w129794⟩ := v005872 hG g
  set K: ℕ := (g+1)*(g*g+1)^g*(g+1)^g with hK
  have hK1: 1 ≤ K := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hL8: 1 ≤ Real.exp h := Real.one_le_exp hh
  set F := w381272 c f₀ with hF
  have hFs := w345733 c hcg f₀ (w795580 f₀ w592942)
  have hFc: ∀ j, (F.coeff j).totalDegree ≤ g ∧ (w526300 (F.coeff j): ℝ) ≤ (g+1)^g*Real.exp h := fun j => by
    refine ⟨(hFs.2 j).1, ?_⟩
    have h1: (w526300 (F.coeff j): ℝ) ≤ (w526300 f₀: ℝ)*(g+1)^g := by exact_mod_cast (hFs.2 j).2
    have h2 := ((w099956 _ _ _).1 (hI f₀ w592942)).2
    nlinarith [pow_pos (show (0: ℝ) < g+1 by positivity) g]
  let H: (Fin g → MvPolynomial (Fin (m+1)) ℤ) → ℕ → Polynomial (MvPolynomial (Fin m) ℤ) :=
    fun φ l => w381272 c (∑ k: Fin g, C ((l: ℤ)^(k: ℕ))*φ k)
  have hHs: ∀ φ: Fin g → MvPolynomial (Fin (m+1)) ℤ, (∀ k, φ k ∈ I) → ∀ l ≤ g*g, (H φ l).natDegree ≤ g ∧
      ∀ j, ((H φ l).coeff j).totalDegree ≤ g ∧ (w526300 ((H φ l).coeff j): ℝ) ≤ K*Real.exp h := by
    intro φ hφ l hl
    obtain ⟨hL7, w376242⟩ := w241336 φ (fun k => hI _ (hφ k)) hl
    have hs := w345733 c hcg _ hL7
    refine ⟨hs.1, fun j => ⟨(hs.2 j).1, ?_⟩⟩
    have h1: (w526300 ((H φ l).coeff j): ℝ) ≤ (w526300 (∑ k: Fin g, C ((l: ℤ)^(k: ℕ))*φ k): ℝ)*(g+1)^g := by
      exact_mod_cast (hs.2 j).2
    have h2: (g: ℝ)*(g*g+1)^g*Real.exp h*(g+1)^g ≤ K*Real.exp h := by
      rw [hK]
      push_cast
      have: (g: ℝ) ≤ g+1 := by linarith
      have hp: (0: ℝ) ≤ (g*g+1)^g*(g+1)^g*Real.exp h := by positivity
      nlinarith
    exact h1.trans ((mul_le_mul_of_nonneg_right w376242 (by positivity)).trans h2)
  let I' : Set (MvPolynomial (Fin m) ℤ) := {R | ∃ φ: Fin g → MvPolynomial (Fin (m+1)) ℤ, (∀ k, φ k ∈ I) ∧
    ∃ l ≤ g*g, R = Polynomial.resultant F (H φ l) F.natDegree g}
  refine ⟨c, F, a, I', hcg, ha, hlead, hFs.1, fun j => ?_, ?_, fun Ω _ _ u => ⟨?_, fun w976298 hu => ?_⟩⟩
  ·
    rw [w099956]
    refine ⟨(hFc j).1, (hFc j).2.trans ?_⟩
    rw [Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have: ((g+1)^g: ℝ) ≤ G' g := by exact_mod_cast L1
    exact this.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  ·
    rintro R ⟨φ, hφ, l, hl, rfl⟩
    rw [w099956]
    have hA: (0: ℝ) ≤ K*Real.exp h := by positivity
    have hL3 := w104913 (Polynomial.sylvester F (H φ l) F.natDegree g) (D := g) (A := K*Real.exp h)
      fun i j => by
        obtain ⟨k, hk | hk | hk⟩ := w608427 F (H φ l) F.natDegree g i j <;> rw [hk]
        · refine ⟨(hFc k).1, (hFc k).2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
          rw [hK]
          push_cast
          have h1: (1: ℝ) ≤ (g+1)*(g*g+1)^g := one_le_mul_of_one_le_of_one_le (by linarith)
            (one_le_pow₀ (by nlinarith))
          nlinarith [pow_pos (show (0: ℝ) < g+1 by positivity) g]
        · exact (hHs φ hφ l hl).2 k
        · exact ⟨by simp, by simpa [w802252] using hA⟩
    have hn: F.natDegree ≤ g := hFs.1
    refine ⟨hL3.1.trans (le_trans (by nlinarith) L2), ?_⟩
    have hL9: (1: ℝ) ≤ K*Real.exp h := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hK1) hL8
    calc (w526300 (Polynomial.resultant F (H φ l) F.natDegree g): ℝ)
        ≤ (F.natDegree+g).factorial*(K*Real.exp h)^(F.natDegree+g) := hL3.2
      _ ≤ (2*g).factorial*(K*Real.exp h)^(2*g) := by
          refine mul_le_mul (by exact_mod_cast Nat.factorial_le (by omega)) (pow_le_pow_right₀ hL9 (by omega))
            (by positivity) (by positivity)
      _ = ((2*g).factorial*K^(2*g): ℕ)*Real.exp (2*g*h) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          push_cast
          ring_nf
      _ ≤ Real.exp (G' g)*Real.exp (G' g*h) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
          · have: (((2*g).factorial*K^(2*g): ℕ): ℝ) ≤ G' g := by exact_mod_cast w129794
            exact this.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
          · have: ((2*g: ℕ): ℝ) ≤ G' g := by exact_mod_cast w556393
            push_cast at this
            nlinarith
      _ = Real.exp (G' g*(1+h)) := by rw [← Real.exp_add]; ring_nf
  ·
    intro t ht
    have hF0: F.eval₂ (aeval u).toRingHom t = 0 := by
      rw [hF, w757771]
      exact ht f₀ w592942
    refine ⟨?_, hF0⟩
    rintro R ⟨φ, hφ, l, hl, rfl⟩
    have hnd: F.natDegree ≠ 0 := by
      intro h0
      have hc0: F.coeff 0 = C a := by rw [← hlead, Polynomial.leadingCoeff, h0]
      have: F.eval₂ (aeval u).toRingHom t = (a: Ω) := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C, hc0]
        simp
      exact ha (by exact_mod_cast this.symm.trans hF0)
    have hL13: (H φ l).eval₂ (aeval u).toRingHom t = 0 := by
      simp only [H]
      rw [w757771, map_sum]
      exact Finset.sum_eq_zero fun k _ => by rw [map_mul, ht (φ k) (hφ k), mul_zero]
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (m := F.natDegree) (n := g)
      (F.map (aeval u).toRingHom) ((H φ l).map (aeval u).toRingHom) Polynomial.natDegree_map_le
      (Polynomial.natDegree_map_le.trans (hHs φ hφ l hl).1) (Or.inl hnd)
    have hL0 := congrArg (Polynomial.eval t) hpq
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval_map, hF0,
      hL13, Polynomial.eval_C, Polynomial.resultant_map_map] at hL0
    simpa using hL0.symm
  ·
    by_contra hno
    have hψ: ∀ t: Ω, ∃ f ∈ I, aeval (Fin.cons t fun i => u i+c i*t: Fin (m+1) → Ω) f ≠ 0 := by
      intro t
      by_contra h'
      exact hno ⟨t, fun f hf => not_not.1 fun w713276 => h' ⟨f, hf, w713276⟩⟩
    choose ψ w972214 w774950 using hψ
    set w318943 := (aeval u: MvPolynomial (Fin m) ℤ →ₐ[ℤ] Ω).toRingHom with w196696
    have hlc: w318943 F.leadingCoeff ≠ 0 := by
      rw [hlead]
      simpa [w318943] using ha
    have hL1: (F.map w318943).natDegree = F.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc
    have hL10: F.map w318943 ≠ 0 := fun h0 => hlc (by
      have := Polynomial.coeff_map (p := F) w318943 F.natDegree
      rw [h0, Polynomial.coeff_zero] at this
      exact this.symm)
    set S := (F.map w318943).roots.toFinset with hS
    have hL5: S.card ≤ g := (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hL1 ▸ hFs.1))
    let φ: Fin g → MvPolynomial (Fin (m+1)) ℤ := fun k =>
      if hk: (k: ℕ) < S.card then ψ (S.equivFin.symm ⟨k, hk⟩) else f₀
    have hL4: ∀ k, φ k ∈ I := fun k => by
      simp only [φ]
      split_ifs
      exacts [w972214 _, w592942]
    have hL6: ∀ t ∈ S, ∃ k: Fin g, aeval (Fin.cons t fun i => u i+c i*t: Fin (m+1) → Ω) (φ k) ≠ 0 := by
      intro t ht
      refine ⟨⟨S.equivFin ⟨t, ht⟩, (S.equivFin ⟨t, ht⟩).2.trans_le hL5⟩, ?_⟩
      simp only [φ, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      exact w774950 t
    let V: Ω → Polynomial Ω := fun t => ∑ k: Fin g,
      Polynomial.C (aeval (Fin.cons t fun i => u i+c i*t: Fin (m+1) → Ω) (φ k))*Polynomial.X^(k: ℕ)
    have hV: ∀ (t: Ω) (l: ℕ), (H φ l).eval₂ w318943 t = (V t).eval (l: Ω) := by
      intro t l
      simp only [H, V, w318943]
      rw [w757771, map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, aeval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
      congr 1
      simp
    have hL2: ∀ t ∈ S, V t ≠ 0 := by
      intro t ht hV0
      obtain ⟨k, hk⟩ := hL6 t ht
      apply hk
      have := congrArg (fun p => p.coeff (k: ℕ)) hV0
      simp only [V, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [Fin.val_ne_of_ne hj.symm])
        (fun h => absurd (Finset.mem_univ k) h)] at this
      simpa using this
    have hL14: ∀ t ∈ S, (V t).natDegree ≤ g := fun t ht =>
      ((Polynomial.natDegree_lt_iff_degree_lt (hL2 t ht)).2 (Polynomial.degree_sum_fin_lt _)).le
    let B: Finset Ω := S.biUnion fun t => (V t).roots.toFinset
    have hB: B.card ≤ g*g := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ t ∈ S, (V t).roots.toFinset.card ≤ ∑ _t ∈ S, g := Finset.sum_le_sum fun t ht =>
            (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hL14 t ht))
        _ = S.card*g := by simp
        _ ≤ g*g := Nat.mul_le_mul_right _ hL5
    let Λ: Finset Ω := (Finset.range (g*g+1)).image fun l: ℕ => (l: Ω)
    have hΛ: Λ.card = g*g+1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    obtain ⟨x, w954643, hxB⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B) (t := Λ) (by omega)
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 w954643
    have hl' : l ≤ g*g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hR := hu _ ⟨φ, hL4, l, hl', rfl⟩
    have hR' : Polynomial.resultant (F.map w318943) ((H φ l).map w318943) (F.map w318943).natDegree g = 0 := by
      rw [hL1, Polynomial.resultant_map_map]
      exact hR
    rw [Polynomial.resultant_eq_prod_eval _ _ _ (Polynomial.natDegree_map_le.trans (hHs φ hL4 l hl').1)
      (IsAlgClosed.splits _)] at hR'
    rcases mul_eq_zero.1 hR' with h1 | h1
    · exact pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.2 hL10) h1
    · obtain ⟨t, ht, w579418⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h1)
      rw [Polynomial.eval_map, hV] at w579418
      have htS: t ∈ S := Multiset.mem_toFinset.2 ht
      exact hxB (Finset.mem_biUnion.2 ⟨t, htS, Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hL2 t htS)).2 w579418)⟩)
end Corollaries.w530595
end
end
