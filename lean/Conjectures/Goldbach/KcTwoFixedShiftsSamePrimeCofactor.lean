import Mathlib
import Conjectures.Goldbach.KcShiftAlmostEveryPrimeCofactor

private theorem combine (singleShift : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℤ, h ≠ 0 → Even h → ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧ ∃ Q₀ : ℝ, 3 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q → ∃ E : Finset ℕ, (∀ q ∈ E, Nat.Prime q ∧ (q : ℝ) ≤ Q) ∧ ((E.card : ℝ) ≤ K * (((Finset.range (Nat.floor Q + 1)).filter Nat.Prime).card : ℝ) * (Real.log (Real.log Q)) ^ (-A)) ∧ ∀ q : ℕ, Nat.Prime q → (q : ℝ) ≤ Q → q ∉ E → ∃ p a : ℕ, Nat.Prime p ∧ (p : ℤ) - h = (a : ℤ) * (q : ℤ) ∧ q < p ∧ (p : ℝ) ≤ (q : ℝ) * (Real.log (q : ℝ)) ^ C ∧ Squarefree a ∧ a.primeFactors.card = 7) : (by
  classical
  exact
    let witness := fun (h : ℤ) (q : ℕ) (C : ℝ) => ∃ p a : ℕ, p.Prime ∧
          (p : ℤ)-h=(a : ℤ)*(q : ℤ) ∧ q<p ∧ (p : ℝ)≤(q : ℝ)*(Real.log (q : ℝ))^C ∧
          Squarefree a ∧ a.primeFactors.card=7
        ∃ C : ℝ, 0≤C ∧ ∀ h₁ h₂ : ℤ, h₁ ≠ 0 → h₂ ≠ 0 → h₁ ≠ h₂ → Even h₁ → Even h₂ →
        ∀ A : ℝ, 0<A → ∃ K : ℝ, 0<K ∧ ∃ Q₀ : ℝ, 3≤Q₀ ∧ ∀ Q : ℝ, Q₀≤Q →
          let P := (Finset.range (⌊Q⌋₊+1)).filter Nat.Prime
          ∃ E : Finset ℕ, E ⊆ P ∧ (E.card : ℝ) ≤ K*(P.card : ℝ)*(Real.log (Real.log Q))^(-A) ∧
            ∀ q ∈ P, q ∉ E → witness h₁ q C ∧ witness h₂ q C) := by
  classical
  intro witness
  obtain ⟨C,hC,H⟩ := singleShift
  refine ⟨C,hC,?_⟩
  intro h₁ h₂ h₁0 h₂0 _ he₁ he₂ A hA
  obtain ⟨K₁,hK₁,Q₁,hQ₁,H₁⟩ := H h₁ h₁0 he₁ A hA
  obtain ⟨K₂,hK₂,Q₂,_,H₂⟩ := H h₂ h₂0 he₂ A hA
  refine ⟨K₁+K₂,by positivity,max Q₁ Q₂,hQ₁.trans (le_max_left _ _),?_⟩
  intro Q hQ P
  obtain ⟨E₁,hs₁,hb₁,hw₁⟩ := H₁ Q ((le_max_left _ _).trans hQ)
  obtain ⟨E₂,hs₂,hb₂,hw₂⟩ := H₂ Q ((le_max_right _ _).trans hQ)
  have memP {q : ℕ} : q ∈ P ↔ q.Prime ∧ (q:ℝ) ≤ Q := by
    change q ∈ (Finset.range (⌊Q⌋₊+1)).filter Nat.Prime ↔ _
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff (by linarith [(le_max_left Q₁ Q₂).trans hQ] : 0 ≤ Q), and_comm]
  refine ⟨E₁ ∪ E₂,?_,?_,?_⟩
  · intro q hq
    exact memP.mpr ((Finset.mem_union.mp hq).elim (hs₁ q) (hs₂ q))
  · have hcard : ((E₁ ∪ E₂).card : ℝ) ≤ E₁.card + E₂.card := by
      exact_mod_cast Finset.card_union_le E₁ E₂
    exact hcard.trans ((add_le_add hb₁ hb₂).trans_eq (by dsimp [P]; ring))
  · intro q hq hneq
    obtain ⟨hp,hb⟩ := memP.mp hq
    exact ⟨hw₁ q hp hb (fun ha => hneq (Finset.mem_union_left _ ha)),
      hw₂ q hp hb (fun ha => hneq (Finset.mem_union_right _ ha))⟩

theorem Conjectures.Goldbach.KcTwoFixedShiftsSamePrimeCofactor : (by
  classical
  exact
    let witness := fun (h : ℤ) (q : ℕ) (C : ℝ) => ∃ p a : ℕ, p.Prime ∧
          (p : ℤ)-h=(a : ℤ)*(q : ℤ) ∧ q<p ∧ (p : ℝ)≤(q : ℝ)*(Real.log (q : ℝ))^C ∧
          Squarefree a ∧ a.primeFactors.card=7
        ∃ C : ℝ, 0≤C ∧ ∀ h₁ h₂ : ℤ, h₁ ≠ 0 → h₂ ≠ 0 → h₁ ≠ h₂ → Even h₁ → Even h₂ →
        ∀ A : ℝ, 0<A → ∃ K : ℝ, 0<K ∧ ∃ Q₀ : ℝ, 3≤Q₀ ∧ ∀ Q : ℝ, Q₀≤Q →
          let P := (Finset.range (⌊Q⌋₊+1)).filter Nat.Prime
          ∃ E : Finset ℕ, E ⊆ P ∧ (E.card : ℝ) ≤ K*(P.card : ℝ)*(Real.log (Real.log Q))^(-A) ∧
            ∀ q ∈ P, q ∉ E → witness h₁ q C ∧ witness h₂ q C) :=
  combine Conjectures.Goldbach.KcShiftAlmostEveryPrimeCofactor
