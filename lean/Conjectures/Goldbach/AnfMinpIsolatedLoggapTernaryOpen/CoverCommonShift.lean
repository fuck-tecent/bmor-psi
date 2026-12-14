import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverPaperRanges
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverPrimeDensity
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverThresholds
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.PruningAtScale

namespace Goldbach.IsolatedLoggap

open Finset Filter ErdosStraus.PrimeEstimates.Mertens
open scoped Classical


def restrictResidues {U P : Finset ℕ} (h : P ⊆ U) (a : ResidueChoices U) :
    ResidueChoices P := fun p => a ⟨p, h p.property⟩

private def residueSplit {U P Q : Finset ℕ} (hP : P ⊆ U) (hQ : Q ⊆ U)
    (hU : U ⊆ P ∪ Q) (hd : Disjoint P Q) :
    ResidueChoices U ≃ ResidueChoices P × ResidueChoices Q where
  toFun a := (restrictResidues hP a, restrictResidues hQ a)
  invFun a p := if hp : p.val ∈ P then a.1 ⟨p, hp⟩ else
    a.2 ⟨p, (mem_union.mp (hU p.property)).resolve_left hp⟩
  left_inv a := by
    funext p
    dsimp [restrictResidues]
    split <;> rfl
  right_inv a := by
    apply Prod.ext
    · funext p
      exact dite_eq_left p.property
    · funext p
      exact dite_eq_right (fun hp => disjoint_left.mp hd hp p.property)

private theorem mean_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) : mean (fun a => f (e a)) = mean f := by
  unfold mean
  rw [e.sum_comp, Fintype.card_congr e]

private theorem mean_split {U P Q : Finset ℕ}
    [∀ p : U, NeZero (p:ℕ)] [∀ p : P, NeZero (p:ℕ)] [∀ p : Q, NeZero (p:ℕ)]
    (hP : P ⊆ U) (hQ : Q ⊆ U) (hU : U ⊆ P ∪ Q) (hd : Disjoint P Q)
    (f : ResidueChoices P → ResidueChoices Q → ℝ) :
    mean (fun a => f (restrictResidues hP a) (restrictResidues hQ a)) = mean₂ f := by
  rw [show (fun a => f (restrictResidues hP a) (restrictResidues hQ a)) =
      fun a => Function.uncurry f (residueSplit hP hQ hU hd a) by rfl, mean_comp_equiv]
  unfold mean₂ mean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div, div_div]
  simp only [Function.uncurry, mul_comm]


def coverSideResidues (P : Finset ℕ) (m : ℤ) (i : ℕ) :
    ResidueChoices P ≃ ResidueChoices P :=
  if i = 1 then Equiv.refl _ else reflectResidues P m

theorem survives_coverSideResidues_three (P : Finset ℕ) (m v : ℤ) (a : ResidueChoices P) :
    survives P (coverSideResidues P m 3 a) v ↔ survives P a (m-v) := by
  simp only [survives, coverSideResidues, show ¬ (3:ℕ) = 1 by decide, ite_false,
    reflectResidues, Equiv.coe_fn_mk, Int.cast_sub]
  constructor <;> intro h p hp <;> specialize h p
  all_goals apply h; linear_combination -hp

noncomputable def coverSmallPrimes (δ x : ℝ) : Finset ℕ :=
  primesUpTo ⌊coverScaleZ δ x⌋₊

noncomputable def coverFirstPrimes (δ ξ M x : ℝ) (j : ℕ) : Finset ℕ :=
  coverSmallPrimes δ x ∩ primesUpTo ⌊(ξ^j)^M⌋₊

private theorem coverFirstPrimes_subset (δ ξ M x : ℝ) (j : ℕ) :
    coverFirstPrimes δ ξ M x j ⊆ coverSmallPrimes δ x := inter_subset_left

private theorem coverSecondPrimes_subset (δ ξ M x : ℝ) (j : ℕ) :
    coverSievePrimes (ξ^j) (coverScaleZ δ x) M ⊆ coverSmallPrimes δ x := sdiff_subset

private theorem coverPrimes_subset_union (δ ξ M x : ℝ) (j : ℕ) :
    coverSmallPrimes δ x ⊆ coverFirstPrimes δ ξ M x j ∪ coverSievePrimes (ξ^j) (coverScaleZ δ x) M := by
  intro p hp
  by_cases hm : p ∈ primesUpTo ⌊(ξ^j)^M⌋₊
  · exact mem_union_left _ (mem_inter.mpr ⟨hp, hm⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hp, hm⟩)

private theorem coverPrimes_disjoint (δ ξ M x : ℝ) (j : ℕ) :
    Disjoint (coverFirstPrimes δ ξ M x j) (coverSievePrimes (ξ^j) (coverScaleZ δ x) M) :=
  disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 (mem_inter.mp h₁).2)

private theorem coverSieveDensity_mul (δ ξ M x : ℝ) (j : ℕ) :
    sieveDensity (coverFirstPrimes δ ξ M x j) *
      sieveDensity (coverSievePrimes (ξ^j) (coverScaleZ δ x) M) = sieveDensity (coverSmallPrimes δ x) := by
  rw [sieveDensity, sieveDensity, ← prod_union (coverPrimes_disjoint δ ξ M x j)]
  congr 1
  exact Subset.antisymm (union_subset (coverFirstPrimes_subset δ ξ M x j)
    (coverSecondPrimes_subset δ ξ M x j)) (coverPrimes_subset_union δ ξ M x j)

noncomputable def coverFirstResidues (δ ξ M x : ℝ) (j : ℕ) (m : ℤ) (i : ℕ)
    (a : ResidueChoices (coverSmallPrimes δ x)) : ResidueChoices (coverFirstPrimes δ ξ M x j) :=
  restrictResidues (coverFirstPrimes_subset δ ξ M x j) (coverSideResidues _ m i a)

noncomputable def coverSecondResidues (δ ξ M x : ℝ) (j : ℕ) (m : ℤ) (i : ℕ)
    (a : ResidueChoices (coverSmallPrimes δ x)) :
    ResidueChoices (coverSievePrimes (ξ^j) (coverScaleZ δ x) M) :=
  restrictResidues (coverSecondPrimes_subset δ ξ M x j) (coverSideResidues _ m i a)

noncomputable def coverRange (δ x : ℝ) : Finset ℤ :=
  let y : ℤ := (⌈x * (Real.log x)^δ⌉₊ : ℕ)
  Icc (-y) y

noncomputable def coverStartCount (δ : ℝ) (K : ℕ) (x : ℝ) : ℕ :=
  (K+2)*⌈x*(Real.log x)^δ⌉₊+1

noncomputable def coverStartLower (δ : ℝ) (K : ℕ) (x : ℝ) : ℤ :=
  -((K:ℤ)+1)*(⌈x*(Real.log x)^δ⌉₊ : ℕ)

noncomputable def coverSurvivorsOn (T : Finset ℤ) (δ x : ℝ) (m : ℤ) (i : ℕ)
    (a : ResidueChoices (coverSmallPrimes δ x)) : Finset ℤ :=
  T.filter (survives _ (coverSideResidues _ m i a))

noncomputable def coverSurvivors (δ x : ℝ) (m : ℤ) (i : ℕ)
    (a : ResidueChoices (coverSmallPrimes δ x)) : Finset ℤ :=
  coverSurvivorsOn (coverRange δ x) δ x m i a

theorem coverSurvivorsOn_subset {T : Finset ℤ} {δ x : ℝ} {m : ℤ} {i : ℕ}
    {a : ResidueChoices (coverSmallPrimes δ x)} (hT : T ⊆ coverRange δ x) :
    coverSurvivorsOn T δ x m i a ⊆ coverSurvivors δ x m i a := by
  intro v hv
  obtain ⟨hvT, hs⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hT hvT, hs⟩

theorem coverSurvivors_survives (δ ξ M x : ℝ) (j : ℕ) (m : ℤ) (i : ℕ)
    (a : ResidueChoices (coverSmallPrimes δ x)) {v : ℤ} (hv : v ∈ coverSurvivors δ x m i a) :
    anchorSurvives (coverFirstPrimes δ ξ M x j) (coverSievePrimes (ξ^j) (coverScaleZ δ x) M)
      (coverFirstResidues δ ξ M x j m i a) (coverSecondResidues δ ξ M x j m i a) v :=
  ⟨fun p => (mem_filter.mp hv).2 ⟨p, coverFirstPrimes_subset δ ξ M x j p.property⟩,
    fun p => (mem_filter.mp hv).2 ⟨p, coverSecondPrimes_subset δ ξ M x j p.property⟩⟩

noncomputable def coverRetainedSteps (δ ξ M ε : ℝ) (K : ℕ) (x : ℝ) (j : ℕ) (m : ℤ) (i : ℕ)
    (a : ResidueChoices (coverSmallPrimes δ x)) : Finset ℕ :=
  prunedSteps (coverFirstPrimes δ ξ M x j) (coverSievePrimes (ξ^j) (coverScaleZ δ x) M)
    (coverStartCount δ K x) (coverWindowPrimes ξ (coverScaleY δ x) (ξ^j) i)
    (coverStartLower δ K x) ⌊(K:ℝ)*ξ^j⌋₊ (coverScaleY δ x / (ξ^j)^(1+ε))
    (coverFirstResidues δ ξ M x j m i a) (coverSecondResidues δ ξ M x j m i a)

noncomputable def coverRawExceptions (δ ξ M ε : ℝ) (K : ℕ) (x : ℝ) (j : ℕ) (m : ℤ) (i : ℕ)
    (a : ResidueChoices (coverSmallPrimes δ x)) : Finset ℤ :=
  let P₂ := coverSievePrimes (ξ^j) (coverScaleZ δ x) M
  let Q := coverWindowPrimes ξ (coverScaleY δ x) (ξ^j) i
  let J := ⌊(K:ℝ)*ξ^j⌋₊
  badAnchors (coverFirstPrimes δ ξ M x j) P₂ Q (coverRange δ x) J
    (anchorCenter P₂ Q J / (ξ^j)^(1+ε)) (coverFirstResidues δ ξ M x j m i a)
    (coverSecondResidues δ ξ M x j m i a)

noncomputable def coverPruningExceptions (δ ξ M ε : ℝ) (K : ℕ) (x : ℝ) (j : ℕ) (m : ℤ) (i : ℕ)
    (a : ResidueChoices (coverSmallPrimes δ x)) : Finset ℤ :=
  let P₂ := coverSievePrimes (ξ^j) (coverScaleZ δ x) M
  let Q := coverWindowPrimes ξ (coverScaleY δ x) (ξ^j) i
  let J := ⌊(K:ℝ)*ξ^j⌋₊
  badAnchorsAfterPruning (coverFirstPrimes δ ξ M x j) P₂ (coverRange δ x) (coverStartCount δ K x)
    Q (coverStartLower δ K x) J (coverScaleY δ x / (ξ^j)^(1+ε))
    (anchorCenter P₂ Q J / (ξ^j)^(1+ε)) (coverFirstResidues δ ξ M x j m i a)
    (coverSecondResidues δ ξ M x j m i a)

theorem coverRetainedSteps_subset (δ ξ M ε : ℝ) (K : ℕ) (x : ℝ) (j : ℕ) (m : ℤ) (i : ℕ)
    (a : ResidueChoices (coverSmallPrimes δ x)) :
    coverRetainedSteps δ ξ M ε K x j m i a ⊆ coverWindowPrimes ξ (coverScaleY δ x) (ξ^j) i :=
  sdiff_subset

theorem coverFirstPrimes_prime {δ ξ M x : ℝ} {j p : ℕ}
    (hp : p ∈ coverFirstPrimes δ ξ M x j) : p.Prime :=
  (mem_primesUpTo.mp (mem_inter.mp hp).2).1

theorem coverSecondPrimes_prime {H z M : ℝ} {p : ℕ}
    (hp : p ∈ coverSievePrimes H z M) : p.Prime :=
  (mem_primesUpTo.mp (mem_sdiff.mp hp).1).1

theorem coverRange_card (δ x : ℝ) : (coverRange δ x).card = 2*⌈x*(Real.log x)^δ⌉₊+1 := by
  unfold coverRange
  rw [Int.card_Icc]
  omega

theorem coverStartCount_eq (δ : ℝ) (K : ℕ) (x : ℝ) :
    (coverStartCount δ K x : ℝ) = ((K:ℝ)+2)*coverScaleY δ x+1 := by
  simp [coverStartCount, coverScaleY, Nat.cast_add, Nat.cast_mul]

theorem coverScaleY_le_coverStartCount (δ : ℝ) (K : ℕ) (x : ℝ) :
    coverScaleY δ x ≤ (coverStartCount δ K x:ℝ) := by
  rw [coverStartCount_eq]
  have hy : 0 ≤ coverScaleY δ x := Nat.cast_nonneg _
  nlinarith only [hy, mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hy]

theorem coverRetainedSteps_weight (δ ξ M ε : ℝ) (K : ℕ) (x : ℝ) (j : ℕ) (m : ℤ) (i : ℕ)
    (a : ResidueChoices (coverSmallPrimes δ x)) {q : ℕ}
    (hq : q ∈ coverRetainedSteps δ ξ M ε K x j m i a) :
    |stepWeightSum (coverFirstPrimes δ ξ M x j) (coverSievePrimes (ξ^j) (coverScaleZ δ x) M)
      (coverStartCount δ K x) (coverStartLower δ K x) ⌊(K:ℝ)*ξ^j⌋₊
      (coverFirstResidues δ ξ M x j m i a) (coverSecondResidues δ ξ M x j m i a) q -
      coverStartCount δ K x| ≤ coverScaleY δ x/(ξ^j)^(1+ε) := by
  obtain ⟨hq, hg⟩ := mem_sdiff.mp hq
  exact le_of_not_gt (fun h => hg (mem_badPrimeSteps.mpr ⟨hq, h⟩))

theorem coverVertex_pruned_anchor_input (δ ξ M ε : ℝ) (K : ℕ) (x : ℝ) (j : ℕ) (m : ℤ) (i : ℕ)
    (a : ResidueChoices (coverSmallPrimes δ x)) (v : ℤ) (hξ : 0 < ξ)
    (hv : v ∈ coverSurvivors δ x m i a)
    (hraw : v ∉ coverRawExceptions δ ξ M ε K x j m i a)
    (hlost : v ∉ coverPruningExceptions δ ξ M ε K x j m i a) :
    let e := 1/(ξ^j)^(1+ε)
    let P₁ := coverFirstPrimes δ ξ M x j
    let P₂ := coverSievePrimes (ξ^j) (coverScaleZ δ x) M
    let J := ⌊(K:ℝ)*ξ^j⌋₊
    let a₁ := coverFirstResidues δ ξ M x j m i a
    let a₂ := coverSecondResidues δ ξ M x j m i a
    let Q := coverWindowPrimes ξ (coverScaleY δ x) (ξ^j) i
    let G := coverRetainedSteps δ ξ M ε K x j m i a
    let Y := coverStartCount δ K x
    let w := fun q => ∑ h ∈ Icc 1 J, anchoredWeight P₁ P₂ a₁ a₂ q v J h
    let T := stepWeightSum P₁ P₂ Y (coverStartLower δ K x) J a₁ a₂
    let C := anchorCenter P₂ Q J / Y
    (∀ q ∈ G, 0 ≤ w q ∧ |T q - Y| ≤ e * Y) ∧
      |(∑ q ∈ G, w q / Y) - C| ≤ 2*e*C := by
  have hY : 0 < (coverStartCount δ K x:ℝ) := by
    unfold coverStartCount
    positivity
  have he : 0 ≤ 1/(ξ^j)^(1+ε) := by positivity
  have hv' := coverSurvivors_survives δ ξ M x j m i a hv
  simpa only [coverRetainedSteps, div_eq_mul_inv, one_mul] using
    (pruned_anchor_cover_input (coverFirstPrimes δ ξ M x j) (coverSievePrimes (ξ^j) (coverScaleZ δ x) M)
      (coverRange δ x) (coverStartCount δ K x) (coverWindowPrimes ξ (coverScaleY δ x) (ξ^j) i)
      (coverStartLower δ K x) ⌊(K:ℝ)*ξ^j⌋₊ (coverFirstResidues δ ξ M x j m i a)
      (coverSecondResidues δ ξ M x j m i a) v (fun _ => coverSecondPrimes_prime) hY
      (coverScaleY_le_coverStartCount δ K x) he (mem_filter.mp hv).1 hv'
      (by simpa only [coverRawExceptions, div_eq_mul_inv, one_mul] using hraw)
      (by simpa only [coverPruningExceptions, div_eq_mul_inv, one_mul] using hlost))

theorem coverStarts (δ ξ : ℝ) (K : ℕ) (x : ℝ) (j i : ℕ) (hξ : 0 < ξ) :
    CoversStarts (coverRange δ x) (coverWindowPrimes ξ (coverScaleY δ x) (ξ^j) i)
      ⌊(K:ℝ)*ξ^j⌋₊ (coverStartCount δ K x) (coverStartLower δ K x) := by
  let y := ⌈x*(Real.log x)^δ⌉₊
  have hK : 0 ≤ (K:ℝ) := Nat.cast_nonneg _
  have hH : 0 < ξ^j := pow_pos hξ _
  have hq (q : ℕ) (hq' : q ∈ coverWindowPrimes ξ (coverScaleY δ x) (ξ^j) i) :
      q*⌊(K:ℝ)*ξ^j⌋₊ ≤ K*y := by
    have hqy := (mem_coverWindowPrimes hξ (show 0 ≤ coverScaleY δ x from Nat.cast_nonneg _) hH).mp hq'
    have hJ := Nat.floor_le (mul_nonneg hK hH.le)
    have hprod : (q:ℝ)*(⌊(K:ℝ)*ξ^j⌋₊ : ℕ) ≤ (K:ℝ)*y := by
      calc
        _ ≤ (coverScaleY δ x / ξ^j) * ((K:ℝ)*ξ^j) :=
          mul_le_mul hqy.2.1 hJ (Nat.cast_nonneg _) (by positivity [show 0 ≤ coverScaleY δ x from Nat.cast_nonneg _])
        _ = _ := by change (y:ℝ)/ξ^j*((K:ℝ)*ξ^j) = (K:ℝ)*y; field_simp
    exact_mod_cast hprod
  convert coversStarts_closed _ _ _ y (K*y) (fun n hn => mem_Icc.mp hn) hq using 1
  · rfl
  · dsimp [coverStartCount, y]
    ring
  · dsimp [coverStartLower, y]
    ring

private theorem mean_bad_event_le {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) {t : ℝ} (ht : 0 < t) :
    mean (fun a => if t < f a then (1:ℝ) else 0) ≤ mean f/t := by
  rw [le_div_iff₀ ht, mul_comm, ← mean_mul]
  refine mean_mono (fun a => ?_)
  split_ifs with h
  · simpa using h.le
  · simpa using hf a

private theorem mean_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    mean (fun a => f a+g a) = mean f+mean g := by
  simp only [mean, sum_add_distrib, add_div]

private theorem mean_card_survivors (T : Finset ℤ) (δ x : ℝ) (m : ℤ) (i : ℕ)
    [∀ p : coverSmallPrimes δ x, NeZero (p:ℕ)] :
    mean (fun a => ((coverSurvivorsOn T δ x m i a).card:ℝ)) =
      T.card * sieveDensity (coverSmallPrimes δ x) := by
  unfold coverSurvivorsOn
  rw [mean_comp_equiv (coverSideResidues (coverSmallPrimes δ x) m i)
    (fun a => ((T.filter (survives _ a)).card:ℝ))]
  have hcard (a : ResidueChoices (coverSmallPrimes δ x)) :
      ((T.filter (survives _ a)).card:ℝ) =
        ∑ n ∈ T, if survives _ a n then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [hcard, mean_sum, mean_survival (coverSmallPrimes δ x) (fun _ hp => (mem_primesUpTo.mp hp).1)]
  simp

private theorem exists_avoids_tests {α ι : Type*} [Fintype α] [Nonempty α]
    (S : Finset ι) (main : α → Prop) (bad : ι → α → Prop) (c : ℝ) (bound : ι → ℝ)
    (hmain : mean (fun a => if main a then (1:ℝ) else 0) ≤ c)
    (hbad : ∀ j ∈ S, mean (fun a => if bad j a then (1:ℝ) else 0) ≤ bound j)
    (htotal : c + (∑ j ∈ S, bound j) < 1) :
    ∃ a, ¬ main a ∧ ∀ j ∈ S, ¬ bad j a := by
  by_contra! h
  have hpoint (a : α) :
      1 ≤ (if main a then (1:ℝ) else 0) + ∑ j ∈ S, if bad j a then (1:ℝ) else 0 := by
    have hnn (j : ι) (_ : j ∈ S) : 0 ≤ if bad j a then (1:ℝ) else 0 := by
      split_ifs <;> norm_num
    by_cases hm : main a
    · simp only [hm, ite_true, le_add_iff_nonneg_right]
      exact sum_nonneg hnn
    · obtain ⟨j, hj, hb⟩ := h a hm
      calc
        1 = if bad j a then (1:ℝ) else 0 := by simp [hb]
        _ ≤ ∑ k ∈ S, if bad k a then (1:ℝ) else 0 := single_le_sum hnn hj
        _ ≤ _ := le_add_of_nonneg_left (by simp [hm])
  have hp := mean_mono hpoint
  rw [mean_const, mean_add, mean_sum] at hp
  exact (not_le_of_gt htotal) (hp.trans (add_le_add hmain (sum_le_sum hbad)))


theorem coverScale_budget (S : Finset ℕ) {L ξ u : ℝ} (hL : 0 < L) (hξ : 1 < ξ)
    (hu : 0 < u) (hlo : ∀ j ∈ S, L ≤ ξ^j) :
    (∑ j ∈ S, 1/(ξ^j)^u) ≤ (1/L^u)/(1-1/ξ^u) := by
  have hξ₀ : 0 < ξ := by linarith
  have hden : 0 < 1-1/ξ^u := sub_pos.mpr
    ((div_lt_one (Real.rpow_pos_of_pos hξ₀ _)).2 (Real.one_lt_rpow hξ hu))
  obtain rfl | hS := S.eq_empty_or_nonempty
  · simp only [sum_empty]
    positivity
  let k := S.min' hS
  have hk (j : ℕ) (hj : j ∈ S) : k ≤ j := min'_le _ _ hj
  have hpow (j : ℕ) (hj : j ∈ S) : ξ^k*ξ^(j-k) = ξ^j := by
    rw [← pow_add, Nat.add_sub_of_le (hk j hj)]
  calc
    _ = ∑ j ∈ S.image (fun j => j-k), 1/(ξ^k*ξ^j)^u := by
      rw [sum_image (fun j hj j' hj' h => by
        have := hk j hj
        have := hk j' hj'
        omega)]
      exact sum_congr rfl fun j hj => by rw [hpow j hj]
    _ ≤ (1/(ξ^k)^u)/(1-1/ξ^u) :=
      sum_geometric_scale_budget _ (pow_pos hξ₀ _) hξ hu
    _ ≤ _ := div_le_div_of_nonneg_right
      (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL _)
        (Real.rpow_le_rpow hL.le (hlo k (min'_mem _ _)) hu.le)) hden.le

private theorem eventually_coverScale_budget_lt {δ ξ u B : ℝ} (hδ : 0 < δ) (hξ : 1 < ξ)
    (hu : 0 < u) (hB : 0 < B) :
    ∀ᶠ x : ℝ in atTop, (∑ j ∈ coverScaleIndices δ ξ x, 1/(ξ^j)^u) < B := by
  have hξ₀ : 0 < ξ := by linarith
  have hden : 0 < 1-1/ξ^u := sub_pos.mpr
    ((div_lt_one (Real.rpow_pos_of_pos hξ₀ _)).2 (Real.one_lt_rpow hξ hu))
  have hlog : Tendsto (fun x : ℝ => ((Real.log x)^δ)^u) atTop atTop :=
    (tendsto_rpow_atTop hu).comp ((tendsto_rpow_atTop hδ).comp Real.tendsto_log_atTop)
  filter_upwards [hlog.eventually_gt_atTop (1/(B*(1-1/ξ^u))),
    eventually_coverScaleY_between hδ, eventually_mem_coverScaleIndices hδ hξ,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1:ℝ)] with x hbig hy hi hl hx
  have hlo (j : ℕ) (hj : j ∈ coverScaleIndices δ ξ x) : (Real.log x)^δ ≤ ξ^j := by
    have h := (hi j).mp hj |>.1
    change 2*coverScaleY δ x/x ≤ ξ^j at h
    have hn : 0 ≤ (Real.log x)^δ := Real.rpow_nonneg (by linarith) _
    have hx₀ : 0 < x := by linarith
    calc
      _ ≤ 2*(Real.log x)^δ := by linarith
      _ ≤ 2*coverScaleY δ x/x := (le_div_iff₀ hx₀).2 (by nlinarith only [hy.1])
      _ ≤ _ := h
  apply (coverScale_budget _ (Real.rpow_pos_of_pos (by linarith) _) hξ hu hlo).trans_lt
  apply (div_lt_iff₀ hden).2
  have hh : 0 < B*(1-1/ξ^u) := mul_pos hB hden
  have := (div_lt_iff₀ hh).1 hbig
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by linarith) _) _)).2
  rwa [mul_comm]

private theorem mean_cover_scale_test (δ ξ M x : ℝ) (j : ℕ) (m : ℤ) (i : ℕ)
    [∀ p : coverSmallPrimes δ x, NeZero (p:ℕ)]
    [∀ p : coverFirstPrimes δ ξ M x j, NeZero (p:ℕ)]
    [∀ p : coverSievePrimes (ξ^j) (coverScaleZ δ x) M, NeZero (p:ℕ)]
    (f : ResidueChoices (coverFirstPrimes δ ξ M x j) →
      ResidueChoices (coverSievePrimes (ξ^j) (coverScaleZ δ x) M) → ℝ) :
    mean (fun a => f (coverFirstResidues δ ξ M x j m i a) (coverSecondResidues δ ξ M x j m i a)) =
      mean₂ f := by
  unfold coverFirstResidues coverSecondResidues
  rw [mean_comp_equiv (coverSideResidues (coverSmallPrimes δ x) m i)
    (fun a => f (restrictResidues (coverFirstPrimes_subset δ ξ M x j) a)
      (restrictResidues (coverSecondPrimes_subset δ ξ M x j) a))]
  exact mean_split _ _ (coverPrimes_subset_union δ ξ M x j) (coverPrimes_disjoint δ ξ M x j) f

private theorem mean_or_le {α : Type*} [Fintype α] (p q : α → Prop) :
    mean (fun a => @ite ℝ (p a ∨ q a) (Classical.propDecidable _) 1 0) ≤
      mean (fun a => if p a then (1:ℝ) else 0) + mean (fun a => if q a then (1:ℝ) else 0) := by
  rw [← mean_add]
  apply mean_mono
  intro a
  by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq]

private theorem mean_cover_survivors_failure (T : Finset ℤ) (δ x : ℝ) (m : ℤ)
    [∀ p : coverSmallPrimes δ x, NeZero (p:ℕ)] :
    mean (fun a => if 4*T.card*sieveDensity (coverSmallPrimes δ x) <
      ((coverSurvivorsOn T δ x m 1 a).card:ℝ) + (coverSurvivorsOn T δ x m 3 a).card
      then (1:ℝ) else 0) ≤ 1/2 := by
  let σ := sieveDensity (coverSmallPrimes δ x)
  have hσ : 0 < σ := (sieveDensity_pos_le_one _ (fun _ hp => (mem_primesUpTo.mp hp).1)).1
  obtain rfl | hT := T.eq_empty_or_nonempty
  · simp [coverSurvivorsOn, mean]
  have hcap : 0 < 4*(T.card:ℝ)*σ := by positivity [hT.card_pos]
  refine (mean_bad_event_le _ (fun _ => by positivity) hcap).trans ?_
  rw [mean_add, mean_card_survivors, mean_card_survivors, div_le_iff₀ hcap]
  change T.card*σ+T.card*σ ≤ 1/2*(4*T.card*σ)
  ring_nf
  exact le_rfl

private theorem cover_vertices_of_caps (T : Finset ℤ) (δ ξ M ε : ℝ) (K : ℕ) (x : ℝ) (m : ℤ) (i : ℕ)
    (a : ResidueChoices (coverSmallPrimes δ x))
    (hcap : ∀ j ∈ coverScaleIndices δ ξ x,
      let cap := sieveDensity (coverSmallPrimes δ x)*coverScaleY δ x/(ξ^j)^(1+ε)
      ((coverRawExceptions δ ξ M ε K x j m i a).card:ℝ) ≤ cap ∧
      ((coverPruningExceptions δ ξ M ε K x j m i a).card:ℝ) ≤ cap) :
    ∃ V : Finset ℤ, V ⊆ coverSurvivorsOn T δ x m i a ∧
      (((coverSurvivorsOn T δ x m i a) \ V).card:ℝ) ≤
        2*sieveDensity (coverSmallPrimes δ x)*coverScaleY δ x *
          (∑ j ∈ coverScaleIndices δ ξ x, 1/(ξ^j)^(1+ε)) ∧
      ∀ j ∈ coverScaleIndices δ ξ x, ∀ v ∈ V,
        v ∉ coverRawExceptions δ ξ M ε K x j m i a ∧
          v ∉ coverPruningExceptions δ ξ M ε K x j m i a := by
  let S := coverSurvivorsOn T δ x m i a
  let J := coverScaleIndices δ ξ x
  let E (j : ℕ) := coverRawExceptions δ ξ M ε K x j m i a ∪ coverPruningExceptions δ ξ M ε K x j m i a
  let B := J.biUnion E
  refine ⟨S \ B, sdiff_subset, ?_, ?_⟩
  · have hsub : S \ (S \ B) ⊆ B := by
      intro v hv
      obtain ⟨hvS, hvgood⟩ := mem_sdiff.mp hv
      by_contra hvB
      exact hvgood (mem_sdiff.mpr ⟨hvS, hvB⟩)
    calc
      _ ≤ (B.card:ℝ) := Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ ∑ j ∈ J, ((E j).card:ℝ) := by exact_mod_cast (card_biUnion_le (s := J) (t := E))
      _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro j hj
        obtain ⟨hraw, hprune⟩ := hcap j hj
        have hE : ((E j).card:ℝ) ≤ ((coverRawExceptions δ ξ M ε K x j m i a).card:ℝ) +
            (coverPruningExceptions δ ξ M ε K x j m i a).card := by
          exact_mod_cast (card_union_le _ _)
        refine hE.trans ((add_le_add hraw hprune).trans_eq ?_)
        ring
  · intro j hj v hv
    have hB := (mem_sdiff.mp hv).2
    exact not_or.mp (fun h => hB (mem_biUnion.mpr ⟨j, hj, mem_union.mpr h⟩))

set_option maxHeartbeats 1000000 in


theorem eventually_gabdullin_common_shift_on {δ ξ M ε : ℝ} {K : ℕ} (T : ℝ → Finset ℤ)
    (hδ : 0 < δ) (hδ₂ : δ < 1/2) (hξ : 1 < ξ) (hK : 0 < K)
    (hε : 0 < ε) (hM : 6+5*ε < M) :
    ∀ᶠ x : ℝ in atTop, ∀ m : ℤ, ∃ a : ResidueChoices (coverSmallPrimes δ x),
      ((coverSurvivorsOn (T x) δ x m 1 a).card:ℝ) + (coverSurvivorsOn (T x) δ x m 3 a).card ≤
        4*(T x).card*sieveDensity (coverSmallPrimes δ x) ∧
      ∀ i : ℕ, i=1 ∨ i=3 → ∃ V : Finset ℤ, V ⊆ coverSurvivorsOn (T x) δ x m i a ∧
        (((coverSurvivorsOn (T x) δ x m i a) \ V).card:ℝ) ≤
          2*sieveDensity (coverSmallPrimes δ x)*coverScaleY δ x *
            (∑ j ∈ coverScaleIndices δ ξ x, 1/(ξ^j)^(1+ε)) ∧
        ∀ j ∈ coverScaleIndices δ ξ x, ∀ v ∈ V,
          v ∉ coverRawExceptions δ ξ M ε K x j m i a ∧
            v ∉ coverPruningExceptions δ ξ M ε K x j m i a := by
  let A := (K:ℝ)+3
  have hA : 1 ≤ A := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hK' : 0 < (K:ℝ) := by exact_mod_cast hK
  have hM₀ : 0 < M := by linarith
  have hξ₀ : 0 < ξ := by linarith
  let b := (1-1/ξ)/2
  have hb : 0 < b := by
    dsimp [b]
    linarith [(div_lt_one hξ₀).2 hξ]
  obtain ⟨C, H₁, hC, _, hAnchor⟩ := eventually_gabdullin_anchor_concentration
    hξ (show 2 < M by linarith) hK'
  obtain ⟨D, H₂, hD, _, hPrune⟩ := eventually_gabdullin_pruning_concentration hξ hK' hA hε hM
  let F := A*C+D
  have hF : 0 < F := by dsimp [F]; positivity
  have hpowers := ((tendsto_rpow_atTop hδ).comp Real.tendsto_log_atTop).eventually_ge_atTop (max H₁ H₂)
  filter_upwards [hAnchor, hPrune, eventually_coverPaper_crude_ranges hδ hδ₂ hM₀ hξ,
    eventually_mem_coverScaleIndices hδ hξ, hpowers,
    eventually_cover_prime_class hξ (half_pos hb), eventually_ge_atTop (4:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_coverScale_budget_lt hδ hξ hε (show 0 < 1/(4*F) by positivity)] with
      x hAnchor hPrune hRange hIndex hPower hClass hx hlog hBudget
  let U := coverSmallPrimes δ x
  let σ := sieveDensity U
  let y := coverScaleY δ x
  let z := coverScaleZ δ x
  let S := coverScaleIndices δ ξ x
  let N := coverRange δ x
  let Y := coverStartCount δ K x
  let l := coverStartLower δ K x
  have hy₄ : 4 ≤ y := hx.trans hRange.1
  have hy : 0 < y := by linarith
  have hz : 0 < z := (div_pos (by linarith : 0 < x) (by linarith : 0 < Real.log x)).trans_le hRange.2.2.2.1
  have hN : (N.card:ℝ) ≤ A*y := by
    rw [coverRange_card]
    push_cast
    change 2*y+1 ≤ ((K:ℝ)+3)*y
    nlinarith only [hy₄, mul_nonneg hK'.le hy.le]
  have hYA : (Y:ℝ) ≤ A*y := by
    rw [coverStartCount_eq]
    change ((K:ℝ)+2)*y+1 ≤ ((K:ℝ)+3)*y
    linarith
  have hyY : y ≤ (Y:ℝ) := coverScaleY_le_coverStartCount δ K x
  change max H₁ H₂ ≤ (Real.log x)^δ at hPower
  let _ : ∀ p : U, NeZero (p:ℕ) := fun p => ⟨(mem_primesUpTo.mp p.property).1.ne_zero⟩
  intro m
  let cap (j : ℕ) := σ*y/(ξ^j)^(1+ε)
  let raw (i j : ℕ) (a : ResidueChoices U) := cap j < (coverRawExceptions δ ξ M ε K x j m i a).card
  let lost (i j : ℕ) (a : ResidueChoices U) := cap j < (coverPruningExceptions δ ξ M ε K x j m i a).card
  let sides : Finset ℕ := {1, 3}
  let tests := sides ×ˢ S
  let bad (ij : ℕ × ℕ) (a : ResidueChoices U) := raw ij.1 ij.2 a ∨ lost ij.1 ij.2 a
  let bound (ij : ℕ × ℕ) := F/(ξ^ij.2)^ε
  have hTest (ij : ℕ × ℕ) (hij : ij ∈ tests) :
      mean (fun a => @ite ℝ (bad ij a) (Classical.propDecidable _) 1 0) ≤ bound ij := by
    obtain ⟨i, j⟩ := ij
    obtain ⟨hi, hj⟩ := mem_product.mp hij
    have hi' : i=1 ∨ i=3 := by simpa [sides] using hi
    let H : ℝ := ξ^j
    let P₁ := coverFirstPrimes δ ξ M x j
    let P₂ := coverSievePrimes H z M
    let Q := coverWindowPrimes ξ y H i
    let J : ℕ := ⌊(K:ℝ)*H⌋₊
    obtain ⟨hHL, hH₁, hHlog, _, hHcap⟩ := hRange.2.2.2.2.2 j hj
    change 2*(Real.log x)^δ ≤ H at hHL
    have hH : 0 < H := pow_pos hξ₀ _
    have hH₁' : H₁ ≤ H := by linarith [le_max_left H₁ H₂, Real.rpow_nonneg (show 0 ≤ Real.log x by linarith) δ]
    have hH₂' : H₂ ≤ H := by linarith [le_max_right H₁ H₂, Real.rpow_nonneg (show 0 ≤ Real.log x by linarith) δ]
    have hzCut : z ≤ (y/H)/ξ := by
      have hu : H ≤ y/(ξ*z) := (hIndex j).mp hj |>.2
      have hu' := (le_div_iff₀ (mul_pos hξ₀ hz)).mp hu
      apply (le_div_iff₀ hξ₀).2
      apply (le_div_iff₀ hH).2
      convert hu' using 1
      ring
    have hP₁ (p : ℕ) (hp : p ∈ P₁) : p.Prime ∧ p ≤ ⌊H^M⌋₊ :=
      mem_primesUpTo.mp (mem_inter.mp hp).2
    have hP₂ (p : ℕ) (hp : p ∈ P₂) : p.Prime ∧ ⌊H^M⌋₊ < p ∧ p ≤ ⌊(y/H)/ξ⌋₊ := by
      obtain ⟨hpz, hpH⟩ := mem_sdiff.mp hp
      obtain ⟨hpprime, hpz⟩ := mem_primesUpTo.mp hpz
      exact ⟨hpprime, lt_of_not_ge (fun h => hpH (mem_primesUpTo.mpr ⟨hpprime, h⟩)),
        hpz.trans (Nat.floor_mono hzCut)⟩
    have hJ : 0 < J := by
      have hK₁ : (1:ℝ) ≤ K := by exact_mod_cast hK
      have hm : 1 ≤ (K:ℝ)*H := one_le_mul_of_one_le_of_one_le hK₁ hH₁
      exact (Nat.le_floor_iff (by positivity)).2 (by simpa using hm)
    have hQ : Q.Nonempty := by
      by_contra! hQ
      have h := (abs_le.mp (hClass y H i hRange.1 hRange.2.1 hH₁ hHlog hi')).1
      change -(b/2) ≤ (Q.card:ℝ)*H*Real.log x/y-b at h
      simp [hQ] at h
      linarith
    have hY : ⌊y/H⌋₊ ≤ Y := by
      apply Nat.floor_le_of_le
      exact (div_le_self hy.le hH₁).trans hyY
    let _ : ∀ p : P₁, NeZero (p:ℕ) := fun p => ⟨(hP₁ p p.property).1.ne_zero⟩
    let _ : ∀ p : P₂, NeZero (p:ℕ) := fun p => ⟨(hP₂ p p.property).1.ne_zero⟩
    have hprime₁ : ∀ p ∈ P₁, p.Prime := fun p hp => (hP₁ p hp).1
    have hprime₂ : ∀ p ∈ P₂, p.Prime := fun p hp => (hP₂ p hp).1
    have hσ : sieveDensity P₁*sieveDensity P₂ = σ := coverSieveDensity_mul δ ξ M x j
    let f (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) :=
      ((badAnchors P₁ P₂ Q N J (anchorCenter P₂ Q J/H^(1+ε)) a₁ a₂).card:ℝ)
    let g (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) :=
      ((badAnchorsAfterPruning P₁ P₂ N Y Q l J (y/H^(1+ε))
        (anchorCenter P₂ Q J/H^(1+ε)) a₁ a₂).card:ℝ)
    have hraw := anchor_failure_at_cover_cap P₁ P₂ N hprime₁ hprime₂ hH₁ hy hC.le hN
      (show 5+4*ε ≤ M by linarith) f (fun _ _ => by positivity)
      ((hAnchor y H P₁ P₂ N i hRange.1 hRange.2.2.1 hH₁' hHcap hi' hprime₁ hP₂).2 ε).1
    have hlost := (hPrune y H P₁ P₂ N Y l i hRange.1 hRange.2.2.1 hH₂' hHcap hi' hP₁ hP₂
      hY hYA (coverStarts δ ξ K x j i hξ₀) hJ hQ).2
    rw [hσ] at hraw hlost
    have hraw' : mean (fun a => if raw i j a then (1:ℝ) else 0) ≤ A*C/H^ε :=
      (mean_cover_scale_test δ ξ M x j m i (fun a₁ a₂ => if cap j < f a₁ a₂ then (1:ℝ) else 0)).le.trans hraw
    have hlost' : mean (fun a => if lost i j a then (1:ℝ) else 0) ≤ D/H^ε :=
      (mean_cover_scale_test δ ξ M x j m i (fun a₁ a₂ => if cap j < g a₁ a₂ then (1:ℝ) else 0)).le.trans hlost
    refine (mean_or_le (raw i j) (lost i j)).trans ?_
    simpa only [bound, Prod.snd, F, H, add_div] using add_le_add hraw' hlost'
  have ht : 1/2+(∑ ij ∈ tests, bound ij) < 1 := by
    have heq : (∑ ij ∈ tests, bound ij) = 2*F*(∑ j ∈ S, 1/(ξ^j)^ε) := by
      simp only [tests, sum_product, bound, sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul, ← mul_sum]
      norm_num [sides, mul_assoc]
      ring
    rw [heq]
    have h := (lt_div_iff₀ (show 0 < 4*F by positivity)).1 hBudget
    nlinarith only [h]
  obtain ⟨a, hmain, htests⟩ := exists_avoids_tests tests (fun a : ResidueChoices U =>
    4*(T x).card*σ < ((coverSurvivorsOn (T x) δ x m 1 a).card:ℝ) + (coverSurvivorsOn (T x) δ x m 3 a).card)
    bad (1/2) bound (mean_cover_survivors_failure (T x) δ x m) hTest ht
  refine ⟨a, le_of_not_gt hmain, ?_⟩
  intro i hi
  apply cover_vertices_of_caps (T x)
  intro j hj
  have hi' : i ∈ sides := by simpa [sides] using hi
  have h := not_or.mp (htests (i,j) (mem_product.mpr ⟨hi', hj⟩))
  exact ⟨le_of_not_gt h.1, le_of_not_gt h.2⟩


theorem eventually_gabdullin_common_shift {δ ξ M ε : ℝ} {K : ℕ}
    (hδ : 0 < δ) (hδ₂ : δ < 1/2) (hξ : 1 < ξ) (hK : 0 < K)
    (hε : 0 < ε) (hM : 6+5*ε < M) :
    ∀ᶠ x : ℝ in atTop, ∀ m : ℤ, ∃ a : ResidueChoices (coverSmallPrimes δ x),
      ((coverSurvivors δ x m 1 a).card:ℝ) + (coverSurvivors δ x m 3 a).card ≤
        9*sieveDensity (coverSmallPrimes δ x)*coverScaleY δ x ∧
      ∀ i : ℕ, i=1 ∨ i=3 → ∃ V : Finset ℤ, V ⊆ coverSurvivors δ x m i a ∧
        (((coverSurvivors δ x m i a) \ V).card:ℝ) ≤
          2*sieveDensity (coverSmallPrimes δ x)*coverScaleY δ x *
            (∑ j ∈ coverScaleIndices δ ξ x, 1/(ξ^j)^(1+ε)) ∧
        ∀ j ∈ coverScaleIndices δ ξ x, ∀ v ∈ V,
          v ∉ coverRawExceptions δ ξ M ε K x j m i a ∧
            v ∉ coverPruningExceptions δ ξ M ε K x j m i a := by
  filter_upwards [eventually_gabdullin_common_shift_on (coverRange δ) hδ hδ₂ hξ hK hε hM,
    eventually_coverScaleY_between hδ, eventually_ge_atTop (4:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hshift hy hx hl
  intro m
  obtain ⟨a, hmass, hboth⟩ := hshift m
  refine ⟨a, hmass.trans ?_, hboth⟩
  have hσ : 0 ≤ sieveDensity (coverSmallPrimes δ x) :=
    (sieveDensity_pos_le_one _ (fun _ hp => (mem_primesUpTo.mp hp).1)).1.le
  have hy₄ : 4 ≤ coverScaleY δ x := hx.trans ((le_mul_of_one_le_right (by linarith : 0 ≤ x)
    (Real.one_le_rpow hl hδ.le)).trans hy.1)
  rw [coverRange_card]
  push_cast
  change 4*(2*coverScaleY δ x+1)*sieveDensity (coverSmallPrimes δ x) ≤
    9*sieveDensity (coverSmallPrimes δ x)*coverScaleY δ x
  nlinarith only [mul_nonneg (sub_nonneg.mpr hy₄) hσ]

end Goldbach.IsolatedLoggap
