import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.AnchorConcentration
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.StepConcentration

namespace Goldbach.IsolatedLoggap

open Finset
open scoped BigOperators Classical


def CoversStarts (N : Finset ℤ) (Q : Finset ℕ) (J Y : ℕ) (l : ℤ) : Prop :=
  ∀ n ∈ N, ∀ q ∈ Q, ∀ h ∈ Icc 1 J, l ≤ n-(q:ℤ)*h ∧ n-(q:ℤ)*h < l+Y


theorem coversStarts_closed (N : Finset ℤ) (Q : Finset ℕ) (J y D : ℕ)
    (hN : ∀ n ∈ N, -(y:ℤ) ≤ n ∧ n ≤ y)
    (hQ : ∀ q ∈ Q, q*J ≤ D) :
    CoversStarts N Q J (2*y+D+1) (-(y:ℤ)-D) := by
  intro n hn q hq h hh
  have hhJ := (mem_Icc.mp hh).2
  have hp : (q:ℤ)*h ≤ D := by exact_mod_cast (Nat.mul_le_mul_left q hhJ).trans (hQ q hq)
  have hp₀ : 0 ≤ (q:ℤ)*h := by positivity
  push_cast
  obtain ⟨hl,hu⟩ := hN n hn
  constructor <;> linarith

private theorem sum_anchoredWeight_le_stepWeightSum (P₁ P₂ : Finset ℕ)
    (N : Finset ℤ) (Y J q h : ℕ) (l : ℤ)
    (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂)
    (hP₂ : ∀ p ∈ P₂, p.Prime)
    (hshift : ∀ n ∈ N, l ≤ n-(q:ℤ)*h ∧ n-(q:ℤ)*h < l+Y) :
    (∑ n ∈ N, anchoredWeight P₁ P₂ a₁ a₂ q n J h) ≤
      stepWeightSum P₁ P₂ Y l J a₁ a₂ q := by
  classical
  let start (n : ℤ) := (n-(q:ℤ)*h-l).toNat
  let w (u : ℕ) := weight P₂ a₂ (retained P₁ a₁ q (l+u) J)
  have hw (u : ℕ) : 0 ≤ w u := by
    unfold w weight
    apply div_nonneg _ (by positivity [ (sieveDensity_pos_le_one P₂ hP₂).1 ])
    split_ifs <;> norm_num
  have hs (n : ℤ) (hn : n ∈ N) : (start n:ℤ) = n-(q:ℤ)*h-l :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hshift n hn).1)
  have hi : (N.image start) ⊆ range Y := by
    intro u hu
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hu
    apply mem_range.mpr
    exact_mod_cast (show (start n:ℤ) < Y by rw [hs n hn]; linarith [(hshift n hn).2])
  calc
    _ ≤ ∑ n ∈ N, w (start n) := by
      apply sum_le_sum
      intro n hn
      rw [anchoredWeight]
      split_ifs
      · dsimp only [w]
        rw [hs n hn, show l+(n-(q:ℤ)*h-l) = n-(q:ℤ)*h by ring]
      · exact hw (start n)
    _ = ∑ u ∈ N.image start, w u := by
      symm
      apply sum_image
      intro n hn m hm he
      have he' := congrArg (fun u : ℕ => (u:ℤ)) he
      rw [hs n hn, hs m hm] at he'
      omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hi (fun u _ _ => hw u)

noncomputable def prunedSteps (P₁ P₂ : Finset ℕ) (Y : ℕ) (Q : Finset ℕ)
    (l : ℤ) (J : ℕ) (t : ℝ) (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) : Finset ℕ :=
  Q \ badPrimeSteps P₁ P₂ Y Q l J t a₁ a₂

noncomputable def badAnchorsAfterPruning (P₁ P₂ : Finset ℕ) (N : Finset ℤ) (Y : ℕ)
    (Q : Finset ℕ) (l : ℤ) (J : ℕ) (stepTol anchorTol : ℝ)
    (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) : Finset ℤ :=
  N.filter (fun n => anchorTol <
    anchorMass P₁ P₂ (badPrimeSteps P₁ P₂ Y Q l J stepTol a₁ a₂) J a₁ a₂ n)



theorem mean_badAnchorsAfterPruning_le (P₁ P₂ : Finset ℕ) (N : Finset ℤ) (Y J : ℕ)
    (Q : Finset ℕ) (l : ℤ)
    [∀ p : P₁, NeZero (p:ℕ)] [∀ p : P₂, NeZero (p:ℕ)]
    (hP₂ : ∀ p ∈ P₂, p.Prime) (hcover : CoversStarts N Q J Y l)
    {stepTol anchorTol massBound : ℝ} (ht : 0 < anchorTol)
    (hm : mean₂ (fun a₁ a₂ =>
      ∑ q ∈ badPrimeSteps P₁ P₂ Y Q l J stepTol a₁ a₂,
        stepWeightSum P₁ P₂ Y l J a₁ a₂ q) ≤ massBound) :
    mean₂ (fun a₁ a₂ =>
      ((badAnchorsAfterPruning P₁ P₂ N Y Q l J stepTol anchorTol a₁ a₂).card:ℝ)) ≤
        (J:ℝ)*massBound/anchorTol := by
  apply (le_div_iff₀ ht).mpr
  rw [mul_comm, ← mean₂_mul]
  have pointwise (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) :
      anchorTol * ((badAnchorsAfterPruning P₁ P₂ N Y Q l J stepTol anchorTol a₁ a₂).card:ℝ) ≤
        (J:ℝ)*(∑ q ∈ badPrimeSteps P₁ P₂ Y Q l J stepTol a₁ a₂,
          stepWeightSum P₁ P₂ Y l J a₁ a₂ q) := by
    classical
    let B := badPrimeSteps P₁ P₂ Y Q l J stepTol a₁ a₂
    let v := anchorMass P₁ P₂ B J a₁ a₂
    have hcount : anchorTol * ((badAnchorsAfterPruning P₁ P₂ N Y Q l J stepTol anchorTol a₁ a₂).card:ℝ)
        ≤ ∑ n ∈ N, v n := by
      calc
        _ = ∑ n ∈ N, if anchorTol < v n then anchorTol else 0 := by
          rw [← sum_filter]
          simp [badAnchorsAfterPruning, v, B, mul_comm]
        _ ≤ _ := sum_le_sum (fun n _ => by
          split_ifs with h
          · exact h.le
          · exact anchorMass_nonneg P₁ P₂ B J a₁ a₂ n hP₂)
    refine hcount.trans ?_
    simp only [v, anchorMass_eq_sum_steps]
    rw [sum_comm (t := B), mul_sum]
    apply sum_le_sum
    intro q hq
    rw [sum_comm (t := Icc 1 J)]
    calc
      _ ≤ ∑ h ∈ Icc 1 J, stepWeightSum P₁ P₂ Y l J a₁ a₂ q :=
        sum_le_sum (fun h hh => sum_anchoredWeight_le_stepWeightSum P₁ P₂ N Y J q h l a₁ a₂ hP₂
          (fun n hn => hcover n hn q (mem_badPrimeSteps.mp hq).1 h hh))
      _ = _ := by simp [Nat.card_Icc]
  refine (mean₂_mono pointwise).trans ?_
  rw [mean₂_mul]
  exact mul_le_mul_of_nonneg_left hm (by positivity)



theorem pruned_anchor_close (P₁ P₂ : Finset ℕ) (N : Finset ℤ) (Y : ℕ) (Q : Finset ℕ)
    (l : ℤ) (J : ℕ) (stepTol rawTol lostTol : ℝ)
    (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) (n : ℤ)
    (hP₂ : ∀ p ∈ P₂, p.Prime) (hn : n ∈ N) (hs : anchorSurvives P₁ P₂ a₁ a₂ n)
    (hraw : n ∉ badAnchors P₁ P₂ Q N J rawTol a₁ a₂)
    (hlost : n ∉ badAnchorsAfterPruning P₁ P₂ N Y Q l J stepTol lostTol a₁ a₂) :
    |anchorMass P₁ P₂ (prunedSteps P₁ P₂ Y Q l J stepTol a₁ a₂) J a₁ a₂ n -
      anchorCenter P₂ Q J| ≤ rawTol+lostTol := by
  classical
  let B := badPrimeSteps P₁ P₂ Y Q l J stepTol a₁ a₂
  have hsub : B ⊆ Q := fun _ hq => (mem_badPrimeSteps.mp hq).1
  have hsum : anchorMass P₁ P₂ (Q \ B) J a₁ a₂ n + anchorMass P₁ P₂ B J a₁ a₂ n =
      anchorMass P₁ P₂ Q J a₁ a₂ n := by
    simp only [anchorMass_eq_sum_steps]
    exact sum_sdiff hsub
  have hraw' : |anchorMass P₁ P₂ Q J a₁ a₂ n-anchorCenter P₂ Q J| ≤ rawTol := by
    apply le_of_not_gt
    intro h
    exact hraw (mem_badDeviations.mpr ⟨hn,hs,h⟩)
  have hlost' : anchorMass P₁ P₂ B J a₁ a₂ n ≤ lostTol := by
    apply le_of_not_gt
    intro h
    exact hlost (mem_filter.mpr ⟨hn,h⟩)
  have hnn := anchorMass_nonneg P₁ P₂ B J a₁ a₂ n hP₂
  unfold prunedSteps
  change |anchorMass P₁ P₂ (Q \ B) J a₁ a₂ n-anchorCenter P₂ Q J| ≤ rawTol+lostTol
  rcases abs_le.mp hraw' with ⟨hlo,hhi⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩



theorem pruned_anchor_cover_input (P₁ P₂ : Finset ℕ) (N : Finset ℤ)
    (Y : ℕ) (Q : Finset ℕ) (l : ℤ) (J : ℕ)
    (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) (n : ℤ) {y e : ℝ}
    (hP₂ : ∀ p ∈ P₂, p.Prime) (hY : 0 < (Y:ℝ)) (hyY : y ≤ Y) (he : 0 ≤ e)
    (hn : n ∈ N) (hs : anchorSurvives P₁ P₂ a₁ a₂ n)
    (hraw : n ∉ badAnchors P₁ P₂ Q N J (anchorCenter P₂ Q J * e) a₁ a₂)
    (hlost : n ∉ badAnchorsAfterPruning P₁ P₂ N Y Q l J (y*e)
      (anchorCenter P₂ Q J * e) a₁ a₂) :
    let G := prunedSteps P₁ P₂ Y Q l J (y*e) a₁ a₂
    let w := fun q => ∑ h ∈ Icc 1 J, anchoredWeight P₁ P₂ a₁ a₂ q n J h
    let T := stepWeightSum P₁ P₂ Y l J a₁ a₂
    let C := anchorCenter P₂ Q J / Y
    (∀ q ∈ G, 0 ≤ w q ∧ |T q - Y| ≤ e * Y) ∧
      |(∑ q ∈ G, w q / Y) - C| ≤ 2*e*C := by
  classical
  dsimp only
  constructor
  · intro q hq
    obtain ⟨hqQ,hqGood⟩ := mem_sdiff.mp hq
    refine ⟨sum_nonneg (fun h _ => anchoredWeight_nonneg P₁ P₂ a₁ a₂ q n J h hP₂), ?_⟩
    calc
      _ ≤ y*e := le_of_not_gt (fun h => hqGood (mem_badPrimeSteps.mpr ⟨hqQ,h⟩))
      _ ≤ _ := by rw [mul_comm e]; exact mul_le_mul_of_nonneg_right hyY he
  · rw [← sum_div, ← anchorMass_eq_sum_steps, ← sub_div, abs_div, abs_of_pos hY]
    calc
      _ ≤ (anchorCenter P₂ Q J*e + anchorCenter P₂ Q J*e)/Y :=
        div_le_div_of_nonneg_right
          (pruned_anchor_close P₁ P₂ N Y Q l J (y*e) _ _ a₁ a₂ n hP₂ hn hs hraw hlost) hY.le
      _ = _ := by ring

end Goldbach.IsolatedLoggap
