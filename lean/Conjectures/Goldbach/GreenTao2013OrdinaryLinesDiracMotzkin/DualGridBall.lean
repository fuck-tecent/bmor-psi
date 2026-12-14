import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.DualGridCounting

namespace Conjectures.Goldbach.GreenTao2013

open scoped Classical

private lemma sum_union_le_nat' {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℕ} :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

-- L-goodness: every chamber within graph distance L is a good chamber.
def IsLGood (P : Finset RP2) : ℕ → (↥P → Bool) → Prop
  | 0, σ => IsGoodChamber P σ
  | L + 1, σ => IsGoodChamber P σ ∧ ∀ h : ↥P, IsWall P σ h → IsLGood P L (flipSign σ h)

lemma isLGood_zero_iff (P : Finset RP2) (σ : ↥P → Bool) :
    IsLGood P 0 σ ↔ IsGoodChamber P σ := Iff.rfl

lemma isLGood_isGood {P : Finset RP2} {L : ℕ} {σ : ↥P → Bool} (h : IsLGood P L σ) :
    IsGoodChamber P σ := by
  cases L with
  | zero => exact h
  | succ _ => exact h.1

lemma isLGood_mono {P : Finset RP2} {L1 L2 : ℕ} (hL : L1 ≤ L2) {σ : ↥P → Bool}
    (h : IsLGood P L2 σ) : IsLGood P L1 σ := by
  induction L1 generalizing L2 σ with
  | zero => exact isLGood_isGood h
  | succ k ih =>
    cases L2 with
    | zero => omega
    | succ m => exact ⟨h.1, fun x hx => ih (by omega) (h.2 x hx)⟩

-- Sum of wallCount over chambers that are not L-good.
theorem not_isLGood_wallCount_bound (P : Finset RP2) (hnc : ∀ l : RP2, linePoints P l ≠ P) (L : ℕ) :
    ∑ σ ∈ (realizableSet P).filter (fun σ => ¬ IsLGood P L σ), wallCount P σ ≤
      40 * (3 ^ (L + 1) - 1) * (ordinaryLines P).card := by
  induction L with
  | zero =>
    have hfilt : (realizableSet P).filter (fun σ => ¬ IsLGood P 0 σ) =
        (realizableSet P).filter (fun σ => ¬ IsGoodChamber P σ) := by
      ext σ; rw [Finset.mem_filter, Finset.mem_filter]; exact Iff.rfl
    rw [hfilt]
    have h80 : 40 * (3 ^ (0 + 1) - 1) = 80 := by norm_num
    rw [h80]
    exact bad_chamber_wallCount_bound P hnc
  | succ k ih =>
    let B0 := (realizableSet P).filter (fun σ => ¬ IsGoodChamber P σ)
    let Bk := (realizableSet P).filter (fun σ => ¬ IsLGood P k σ)
    let Bsucc := (realizableSet P).filter (fun σ => ¬ IsLGood P (k + 1) σ)
    let Adj := Bk.biUnion (fun τ => (wallSet P τ).image (fun h => flipSign τ h))
    have hsub : Bsucc ⊆ B0 ∪ (Adj.filter (fun σ => IsGoodChamber P σ)) := by
      intro σ hσ
      simp only [Bsucc, B0, Finset.mem_union, Finset.mem_filter] at hσ ⊢
      by_cases hg : IsGoodChamber P σ
      · right; refine ⟨?_, hg⟩
        have hnot : ¬ (∀ h : ↥P, IsWall P σ h → IsLGood P k (flipSign σ h)) :=
          fun hall => hσ.2 ⟨hg, hall⟩
        push Not at hnot
        obtain ⟨h, hw, hnotk⟩ := hnot
        refine Finset.mem_biUnion.mpr ⟨flipSign σ h, ?_, ?_⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, realizable_flipSign_of_isWall hw⟩, hnotk⟩
        · refine Finset.mem_image.mpr ⟨h, ?_, flipSign_self σ h⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isWall_flipSign_self hg.1.1⟩
      · exact Or.inl ⟨hσ.1, hg⟩
    have hsum1 : ∑ σ ∈ Bsucc, wallCount P σ ≤
        (∑ σ ∈ B0, wallCount P σ) +
        ∑ σ ∈ Adj.filter (fun σ => IsGoodChamber P σ), wallCount P σ :=
      (Finset.sum_le_sum_of_subset hsub).trans sum_union_le_nat'
    have hsum2 : ∑ σ ∈ Adj.filter (fun σ => IsGoodChamber P σ), wallCount P σ ≤
        3 * Adj.card := by
      have heq : ∑ σ ∈ Adj.filter (fun σ => IsGoodChamber P σ), wallCount P σ =
          3 * (Adj.filter (fun σ => IsGoodChamber P σ)).card := by
        have h3 : ∀ σ ∈ Adj.filter (fun σ => IsGoodChamber P σ), wallCount P σ = 3 :=
          fun σ hσ => (Finset.mem_filter.mp hσ).2.1.2
        rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul]; ring
      rw [heq]
      exact Nat.mul_le_mul_left 3 (Finset.card_filter_le _ _)
    have hAdj_card : Adj.card ≤ ∑ τ ∈ Bk, wallCount P τ := by
      calc Adj.card ≤ ∑ τ ∈ Bk, ((wallSet P τ).image (fun h => flipSign τ h)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ τ ∈ Bk, (wallSet P τ).card :=
            Finset.sum_le_sum fun τ _ => Finset.card_image_le
    have hB0 : ∑ σ ∈ B0, wallCount P σ ≤ 80 * (ordinaryLines P).card :=
      bad_chamber_wallCount_bound P hnc
    have hBk : ∑ τ ∈ Bk, wallCount P τ ≤ 40 * (3 ^ (k + 1) - 1) * (ordinaryLines P).card := ih
    have hpow : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hpow2 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by ring
    have hmul : 80 + 3 * (40 * (3 ^ (k + 1) - 1)) = 40 * (3 ^ (k + 2) - 1) := by
      rw [hpow2]; omega
    have hstep1 : ∑ σ ∈ Adj.filter (fun σ => IsGoodChamber P σ), wallCount P σ ≤
        3 * (40 * (3 ^ (k + 1) - 1) * (ordinaryLines P).card) :=
      le_trans hsum2 (Nat.mul_le_mul_left 3 (le_trans hAdj_card hBk))
    calc ∑ σ ∈ Bsucc, wallCount P σ
        ≤ (∑ σ ∈ B0, wallCount P σ) +
            ∑ σ ∈ Adj.filter (fun σ => IsGoodChamber P σ), wallCount P σ := hsum1
      _ ≤ 80 * (ordinaryLines P).card +
            3 * (40 * (3 ^ (k + 1) - 1) * (ordinaryLines P).card) := add_le_add hB0 hstep1
      _ = (80 + 3 * (40 * (3 ^ (k + 1) - 1))) * (ordinaryLines P).card := by ring
      _ = 40 * (3 ^ (k + 2) - 1) * (ordinaryLines P).card := by rw [hmul]

theorem not_isLGood_card_bound (P : Finset RP2) (hnc : ∀ l : RP2, linePoints P l ≠ P) (L : ℕ) :
    ((realizableSet P).filter (fun σ => ¬ IsLGood P L σ)).card ≤
      40 * 3 ^ (L + 1) * (ordinaryLines P).card := by
  have hnc' : ∀ p : RP2, ∃ l ∈ P, ¬ incident p l := by
    intro p; have hneq := hnc p; by_contra hall; push Not at hall; apply hneq; ext x
    simp only [linePoints, Finset.mem_filter, and_iff_left_iff_imp]
    intro hx; exact (incident_comm _ _).mp (hall x hx)
  have h1 : ((realizableSet P).filter (fun σ => ¬ IsLGood P L σ)).card ≤
      ∑ σ ∈ (realizableSet P).filter (fun σ => ¬ IsLGood P L σ), wallCount P σ := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun σ hσ => ?_
    have hR : Realizable P σ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
    have h3 : 3 ≤ wallCount P σ := three_le_wallCount hnc' hR
    omega
  have h2 := not_isLGood_wallCount_bound P hnc L
  have h3 : 40 * (3 ^ (L + 1) - 1) ≤ 40 * 3 ^ (L + 1) := by omega
  have h4 := Nat.mul_le_mul_right (ordinaryLines P).card h3
  exact le_trans h1 (le_trans h2 h4)

end Conjectures.Goldbach.GreenTao2013
