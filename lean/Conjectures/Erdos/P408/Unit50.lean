import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit14
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit30
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit32
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit43
import Conjectures.Erdos.P408.Unit44
import Conjectures.Erdos.P408.Unit45
import Conjectures.Erdos.P408.Unit46
import Conjectures.Erdos.P408.Unit47
import Conjectures.Erdos.P408.Unit48
import Conjectures.Erdos.P408.Unit49
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Star
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Order.Interval.Set.Nat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

section
namespace Erdos408.Graph
open Erdos821.Blueprint.Graph
open Erdos821.Blueprint.Analytic (cell charValue primitiveCharacters CharacterIndex)
open scoped Classical
variable {G: PrimeGroups} {J m: ℕ}
lemma selectedKernel_eq_sum (ν: Pattern G J 1 m) (block: G.BigGroup → Bool) (s: Bool)
    (Q : ℕ) {h ξ : ℝ} (hξ : 0 < ξ) {D : ℕ} (hD : 0 < D) (X : ℕ) :
    selectedKernel ν block s Q h ξ D X =
      ∑ j ∈ goodCells ν block s h ξ, ∑ χ ∈ primitiveCharacters Q,
        ((selectedCellMass ν block s h j)⁻¹ : ℂ) * (cellTest h j χ D * cellMark h j χ X) := by
  unfold selectedKernel
  dsimp only
  by_cases hc : Erdos821.Blueprint.Analytic.cell h D = Erdos821.Blueprint.Analytic.cell h X ∧ ξ ≤ selectedCellMass ν block s h (Erdos821.Blueprint.Analytic.cell h X)
  · rw [ite_eq_left hc]
    have hmem : Erdos821.Blueprint.Analytic.cell h X ∈ goodCells ν block s h ξ := Finset.mem_filter.mpr
      ⟨mem_image_of_selectedCellMass_pos (hξ.trans_le hc.2), hc.2⟩
    rw [Finset.sum_eq_single_of_mem _ hmem fun j _ hj =>
      Finset.sum_eq_zero fun χ _ => by simp [cellMark, Ne.symm hj], Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    simp [cellTest, cellMark, hD, hc.1]
  · rw [ite_eq_right hc]
    refine (Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun χ _ => ?_).symm
    unfold cellTest cellMark
    by_cases h₁ : Erdos821.Blueprint.Analytic.cell h X = j
    · have h₂ : ¬ Erdos821.Blueprint.Analytic.cell h D = j := fun h₂ =>
        hc ⟨h₂.trans h₁.symm, h₁ ▸ (Finset.mem_filter.mp hj).2⟩
      simp [h₂]
    · simp [h₁]
lemma mem_cell {h: ℝ} (hh₀: 0 < h) (hh₁: h ≤ 1) {n: ℕ} (hn: 0 < n) {j: ℤ}
    (hj : Erdos821.Blueprint.Analytic.cell h n = j) :
    Real.exp (j * h) ≤ n ∧ (n : ℝ) ≤ Real.exp 1 * Real.exp (j * h) := by
  have h₁ := Int.floor_le (Real.log n / h)
  have h₂ := Int.lt_floor_add_one (Real.log n / h)
  rw [show ⌊Real.log n / h⌋ = j from hj] at h₁ h₂
  rw [le_div_iff₀ hh₀] at h₁
  rw [div_lt_iff₀ hh₀] at h₂
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · calc Real.exp (j * h) ≤ Real.exp (Real.log n) := Real.exp_le_exp.mpr h₁
      _ = n := Real.exp_log hn'
  · calc (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log hn').symm
      _ ≤ Real.exp (1 + j * h) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp 1 * Real.exp (j * h) := Real.exp_add _ _
lemma norm_cellTest_le (h: ℝ) {Q: ℕ} (j: ℤ) (χ: CharacterIndex Q) (n: ℕ) :
    ‖cellTest h j χ n‖ ≤ 1 := by
  unfold cellTest charValue
  split_ifs
  · rw [norm_star]
    exact DirichletCharacter.norm_le_one _ _
  · simp
lemma norm_cellMark_le (h: ℝ) {Q: ℕ} (j: ℤ) (χ: CharacterIndex Q) (n: ℕ) :
    ‖cellMark h j χ n‖ ≤ 1 := by
  unfold cellMark charValue
  split_ifs
  · exact DirichletCharacter.norm_le_one _ _
  · simp
lemma card_primitiveCharacters_le (Q: ℕ): (primitiveCharacters Q).card ≤ Q ^ 2 := by
  calc (primitiveCharacters Q).card ≤ Fintype.card (CharacterIndex Q) :=
        (Finset.card_filter_le _ _).trans_eq Finset.card_univ
    _ = ∑ r : Fin Q, Fintype.card (DirichletCharacter ℂ (r.val + 1)) := Fintype.card_sigma
    _ ≤ ∑ _r : Fin Q, Q := Finset.sum_le_sum fun r _ => by
        rw [← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
        exact (Nat.totient_le _).trans r.isLt
    _ = Q ^ 2 := by simp [sq]
lemma inv_le_norm_selectedKernel (ν: Pattern G J 1 m) (block: G.BigGroup → Bool)
    (s : Bool) {Q : ℕ} (hQ : 0 < Q) {h ξ : ℝ} {j : ℤ} (hj : j ∈ goodCells ν block s h ξ)
    {D : ℕ} (hD : Erdos821.Blueprint.Analytic.cell h D = j) :
    (selectedCellMass ν block s h j)⁻¹ ≤ ‖selectedKernel ν block s Q h ξ D D‖ := by
  unfold selectedKernel
  dsimp only
  rw [hD, ite_eq_left ⟨rfl, (Finset.mem_filter.mp hj).2⟩]
  have hsum : ∑ χ ∈ primitiveCharacters Q, star (charValue χ D) * charValue χ D =
      ((∑ χ ∈ primitiveCharacters Q, ‖charValue χ D‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  let χ₁ : CharacterIndex Q := ⟨⟨0, hQ⟩, 1⟩
  have hχ₁ : χ₁ ∈ primitiveCharacters Q :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, DirichletCharacter.isPrimitive_one_level_one⟩
  have hone : ‖charValue χ₁ D‖ = 1 := by
    simp [χ₁, charValue, MulChar.one_apply (isUnit_of_subsingleton _)]
  have hv := selectedCellMass_nonneg ν block s h j
  rw [hsum, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hv,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
  refine le_mul_of_one_le_right (inv_nonneg.mpr hv) ?_
  calc (1 : ℝ) = ‖charValue χ₁ D‖ ^ 2 := by rw [hone, one_pow]
    _ ≤ _ := Finset.single_le_sum (f := fun χ => ‖charValue χ D‖ ^ 2)
        (fun _ _ => by positivity) hχ₁
lemma inv_mul_inv_le_sSup (ν: Pattern G J 1 m) (block: G.BigGroup → Bool) {Q: ℕ}
    (hQ : 0 < Q) {h ξ : ℝ} (hJ : 0 < J)
    (hcoef : ∀ a b u, ν.coefficient a b u =
      -((-1 : ℂ) ^ (∑ g, (ν.changed g).card)) *
        selectedKernel ν block false Q h ξ (selectedProduct ν block false u)
          (selectedEndpoint ν block false b) *
        selectedKernel ν block true Q h ξ (selectedProduct ν block true u)
          (selectedEndpoint ν block true a))
    {j j' : ℤ} (hj : j ∈ goodCells ν block false h ξ) (hj' : j' ∈ goodCells ν block true h ξ) :
    (selectedCellMass ν block false h j)⁻¹ * (selectedCellMass ν block true h j')⁻¹ ≤
      sSup (Set.range fun z : G.BigLabels (J + 1) × G.BigLabels (J + 1) × G.BigAux J =>
        ‖ν.coefficient z.1 z.2.1 z.2.2‖) := by
  obtain ⟨u₁, -, hu₁⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
  obtain ⟨u₂, -, hu₂⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj').1
  let u : G.BigAux J := fun g => if block g = false then u₁ g else u₂ g
  have hp₁ : selectedProduct ν block false u = selectedProduct ν block false u₁ := by
    refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
    by_cases hb : block g = false <;> simp [u, hb]
  have hp₂ : selectedProduct ν block true u = selectedProduct ν block true u₂ := by
    refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
    by_cases hb : block g = false <;> simp [u, hb]
  let e : G.BigLabels (J + 1) := fun g k =>
    if hk : k.val < J then u g ⟨k.val, hk⟩ else u g ⟨0, hJ⟩
  have he : ∀ s, selectedEndpoint ν block s e = selectedProduct ν block s u := by
    intro s
    refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
    simp [e, Pattern.slot]
  have hval : ‖ν.coefficient e e u‖ ≥
      (selectedCellMass ν block false h j)⁻¹ * (selectedCellMass ν block true h j')⁻¹ := by
    rw [hcoef, he, he, hp₁, hp₂, norm_mul, norm_mul, norm_neg, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    exact mul_le_mul (inv_le_norm_selectedKernel ν block false hQ hj hu₁)
      (inv_le_norm_selectedKernel ν block true hQ hj' hu₂)
      (inv_nonneg.mpr (selectedCellMass_nonneg ν block true h j')) (norm_nonneg _)
  exact hval.trans (le_csSup (Set.finite_range _).bddAbove ⟨(e, e, u), rfl⟩)
end Erdos408.Graph
end

section
namespace Erdos408.Graph
open Erdos821.Blueprint.Graph
open Erdos821.Blueprint.Analytic (cell charValue primitiveCharacters CharacterIndex)
open scoped Classical
variable {G: PrimeGroups} {J m: ℕ}
lemma patternPairing_add {ι: Type*} [Fintype ι] [DecidableEq ι] (P: ι → Finset ℕ)
    (q₀ : ℝ) {J : ℕ} (C : ι → Finset (Fin J))
    (K K' : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ) (ζ : ℝ)
    (S : Finset ℕ) (f g : ℕ → ℂ) :
    patternPairing P q₀ C (fun p p' a => K p p' a + K' p p' a) ζ S f g =
      patternPairing P q₀ C K ζ S f g + patternPairing P q₀ C K' ζ S f g := by
  simp only [patternPairing, mul_add, add_mul, Finset.sum_add_distrib]
lemma patternPairing_zero {ι: Type*} [Fintype ι] [DecidableEq ι] (P: ι → Finset ℕ)
    (q₀ : ℝ) {J : ℕ} (C : ι → Finset (Fin J)) (ζ : ℝ) (S : Finset ℕ) (f g : ℕ → ℂ) :
    patternPairing P q₀ C (fun _ _ _ => 0) ζ S f g = 0 := by
  simp [patternPairing]
lemma patternPairing_sum {ι: Type*} [Fintype ι] [DecidableEq ι] (P: ι → Finset ℕ)
    (q₀ : ℝ) {J : ℕ} (C : ι → Finset (Fin J)) {α : Type*} (T : Finset α)
    (K : α → (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ) (ζ : ℝ)
    (S : Finset ℕ) (f g : ℕ → ℂ) :
    patternPairing P q₀ C (fun p p' a => ∑ τ ∈ T, K τ p p' a) ζ S f g =
      ∑ τ ∈ T, patternPairing P q₀ C (K τ) ζ S f g := by
  induction T using Finset.induction_on with
  | empty => simpa using patternPairing_zero P q₀ C ζ S f g
  | insert τ T hτ ih =>
    simp_rw [Finset.sum_insert hτ]
    rw [patternPairing_add, ih]
noncomputable def terms (ν : Pattern G J 1 m) (block : G.BigGroup → Bool) (Q : ℕ)
    (h ξ : ℝ) : Finset (ℤ × CharacterIndex Q × ℤ × CharacterIndex Q) :=
  goodCells ν block false h ξ ×ˢ primitiveCharacters Q ×ˢ goodCells ν block true h ξ ×ˢ
    primitiveCharacters Q
noncomputable def termWeight (ν : Pattern G J 1 m) (block : G.BigGroup → Bool) {Q : ℕ}
    (h : ℝ) (τ : ℤ × CharacterIndex Q × ℤ × CharacterIndex Q) : ℂ :=
  -((-1 : ℂ) ^ (∑ g, (ν.changed g).card)) *
    (((selectedCellMass ν block false h τ.1)⁻¹ : ℝ) *
      ((selectedCellMass ν block true h τ.2.2.1)⁻¹ : ℝ) : ℂ)
noncomputable def termKernel (ν : Pattern G J 1 m) (block : G.BigGroup → Bool) {Q : ℕ}
    (h : ℝ) (τ : ℤ × CharacterIndex Q × ℤ × CharacterIndex Q)
    (p p' : Fin G.count → Fin (J + 1) → ℕ) (a : Fin G.count → Fin J → ℕ) : ℂ :=
  termWeight ν block h τ * cellTest h τ.1 τ.2.1 (slotProduct (blockSlots ν block false) a) *
    cellTest h τ.2.2.1 τ.2.2.2 (slotProduct (blockSlots ν block true) a) *
    cellMark h τ.1 τ.2.1 (slotProduct (blockSlots ν block false) fun g i => p' g i.castSucc) *
    cellMark h τ.2.2.1 τ.2.2.2 (slotProduct (blockSlots ν block true) fun g i => p g i.castSucc)
lemma slotProduct_trim_pos (C A: Fin G.count → Finset (Fin J)) (u: G.Aux J) :
    0 < slotProduct A (trim C u) := by
  refine Finset.prod_pos fun g _ => Finset.prod_pos fun i _ => ?_
  unfold trim
  split_ifs
  · exact (G.prime g _ (u g i).property).pos
  · exact one_pos
private lemma sum_mul_sum_four {α β γ δ: Type*} (s: Finset α) (t: Finset β) (s' : Finset γ)
    (t' : Finset δ) (x : α → β → ℂ) (y : γ → δ → ℂ) :
    (∑ i ∈ s, ∑ k ∈ t, x i k) * (∑ i' ∈ s', ∑ k' ∈ t', y i' k') =
      ∑ τ ∈ s ×ˢ t ×ˢ s' ×ˢ t', x τ.1 τ.2.1 * y τ.2.2.1 τ.2.2.2 := by
  simp_rw [Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
variable {q₀ c₀ C₀ vlo vhi: ℝ} {hq₀: 0 < q₀} {hq₁: q₀ < 1} {hc₀: 0 < c₀} {hvlo: 0 < vlo}
theorem rawPairing_comparison (B: Family (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo) G J m)
    (ζ : ℝ) (v : Fin B.count) (block : G.BigGroup → Bool) (Q : ℕ) {h ξ : ℝ} (hξ : 0 < ξ)
    (hcoef : ∀ a b u, (B.pattern v).coefficient a b u =
      -((-1 : ℂ) ^ (∑ g, ((B.pattern v).changed g).card)) *
        selectedKernel (B.pattern v) block false Q h ξ
          (selectedProduct (B.pattern v) block false u)
          (selectedEndpoint (B.pattern v) block false b) *
        selectedKernel (B.pattern v) block true Q h ξ
          (selectedProduct (B.pattern v) block true u)
          (selectedEndpoint (B.pattern v) block true a))
    (hV : ∀ g, G.V g ≠ 0) (S S' : Finset ℕ) (f g : ℕ → ℂ) (hg : ∀ n ∉ S', g n = 0) :
    rawPairing (B.model 1 ζ) v S S' f g =
      ∑ τ ∈ terms (B.pattern v) block Q h ξ,
        patternPairing G.primes q₀ (B.pattern v).changed (termKernel (B.pattern v) block h τ)
          ζ S f g := by
  rw [← patternPairing_sum]
  refine rawPairing_eq B ζ v _ (fun a b u => ?_) hV S S' f g hg
  rw [hcoef, selectedProduct_eq, selectedProduct_eq, selectedEndpoint_eq, selectedEndpoint_eq,
    selectedKernel_eq_sum _ _ _ _ hξ (slotProduct_trim_pos _ _ u),
    selectedKernel_eq_sum _ _ _ _ hξ (slotProduct_trim_pos _ _ u), mul_assoc,
    sum_mul_sum_four, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [termKernel, termWeight]
  push_cast
  ring
lemma sSup_norm_nonneg (ν: Pattern G J 1 m) :
    0 ≤ sSup (Set.range fun z : G.BigLabels (J + 1) × G.BigLabels (J + 1) × G.BigAux J =>
      ‖ν.coefficient z.1 z.2.1 z.2.2‖) :=
  Real.sSup_nonneg fun _ ⟨_, hz⟩ => hz ▸ norm_nonneg _
lemma sum_norm_termWeight_le (ν: Pattern G J 1 m) (block: G.BigGroup → Bool) {Q: ℕ}
    {h ξ : ℝ} (hξ : 0 < ξ) (hV : ∀ g, G.V g ≠ 0) (hJ : 0 < J)
    (hcoef : ∀ a b u, ν.coefficient a b u =
      -((-1 : ℂ) ^ (∑ g, (ν.changed g).card)) *
        selectedKernel ν block false Q h ξ (selectedProduct ν block false u)
          (selectedEndpoint ν block false b) *
        selectedKernel ν block true Q h ξ (selectedProduct ν block true u)
          (selectedEndpoint ν block true a)) :
    ∑ τ ∈ terms ν block Q h ξ, ‖termWeight ν block h τ‖ ≤
      ξ⁻¹ ^ 2 * (Q : ℝ) ^ 4 *
        sSup (Set.range fun z : G.BigLabels (J + 1) × G.BigLabels (J + 1) × G.BigAux J =>
          ‖ν.coefficient z.1 z.2.1 z.2.2‖) := by
  have hterm : ∀ τ ∈ terms ν block Q h ξ, ‖termWeight ν block h τ‖ ≤
      sSup (Set.range fun z : G.BigLabels (J + 1) × G.BigLabels (J + 1) × G.BigAux J =>
        ‖ν.coefficient z.1 z.2.1 z.2.2‖) := by
    intro τ hτ
    simp only [terms, Finset.mem_product] at hτ
    have hQ : 0 < Q := Fin.pos τ.2.1.1
    rw [termWeight, norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (selectedCellMass_nonneg _ _ _ _ _)),
      Real.norm_of_nonneg (inv_nonneg.mpr (selectedCellMass_nonneg _ _ _ _ _))]
    exact inv_mul_inv_le_sSup ν block hQ hJ hcoef hτ.1 hτ.2.2.1
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sSup_norm_nonneg ν)
  have hg₁ := card_goodCells_le ν block false (h := h) hξ hV
  have hg₂ := card_goodCells_le ν block true (h := h) hξ hV
  have hχ : ((primitiveCharacters Q).card : ℝ) ≤ (Q : ℝ) ^ 2 := by
    exact_mod_cast card_primitiveCharacters_le Q
  simp only [terms, Finset.card_product]
  push_cast
  calc ((goodCells ν block false h ξ).card : ℝ) * ((primitiveCharacters Q).card *
        ((goodCells ν block true h ξ).card * (primitiveCharacters Q).card))
      ≤ ξ⁻¹ * ((Q : ℝ) ^ 2 * (ξ⁻¹ * (Q : ℝ) ^ 2)) := by gcongr
    _ = ξ⁻¹ ^ 2 * (Q : ℝ) ^ 4 := by ring
end Erdos408.Graph
end

section
namespace Erdos408.Graph
open Erdos821.Blueprint.Graph
open scoped Classical
variable {G: PrimeGroups}
noncomputable def extend (S : Finset ℕ) (f : ℕ → ℂ) (n : ℤ) : ℂ :=
  if 0 ≤ n ∧ n.toNat ∈ S then f n.toNat else 0
noncomputable def targets {F : FixedData} {J m : ℕ} (A : Model F G J m) (S' : Finset ℕ) :
    Finset A.State :=
  (S'.map Nat.castEmbedding) ×ˢ Finset.univ
def actEquiv {M: ℕ} (π: G.Permutations M): G.Labels M ≃ G.Labels M where
  toFun := G.act π
  invFun := G.act fun g => (π g)⁻¹
  left_inv a := by funext g i; simp [PrimeGroups.act]
  right_inv a := by funext g i; simp [PrimeGroups.act]
lemma physical_act {M: ℕ} (π: G.Permutations M) (n: ℤ) (a: G.Labels M) :
    G.physical M n (G.act π a) ↔ G.physical M n a :=
  forall_congr' fun g => and_congr (EquivLike.injective_comp (π g) (a g))
    ((π g).surjective.forall (p := fun i => ((a g i).val : ℤ) ∣ n)).symm
lemma stateMass_act {F: FixedData} {J m: ℕ} (A: Model F G J m)
    (π : G.Permutations (J + F.ell)) (n : ℤ) (a : G.Labels (J + F.ell)) :
    A.stateMass (n, G.act π a) = A.stateMass (n, a) := by
  simp only [Model.stateMass, physical_act]
lemma sum_physicalKernel {F: FixedData} {J m: ℕ} (A: Model F G J m) (n n' : ℤ) (s t: ℂ) :
    ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
        (A.stateMass (n, a) : ℂ) * s * A.physicalKernel false (n, a) (n', b) * t =
      ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
        (A.stateMass (n, a) : ℂ) * s * A.physicalRaw false (n, a) (n', b) * t := by
  have hperm : ∀ π τ : G.Permutations (J + F.ell),
      ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
          (A.stateMass (n, a) : ℂ) * s * A.physicalRaw false (n, G.act π a) (n', G.act τ b) * t =
        ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
          (A.stateMass (n, a) : ℂ) * s * A.physicalRaw false (n, a) (n', b) * t := by
    intro π τ
    calc _ = ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
          (A.stateMass (n, G.act π a) : ℂ) * s *
            A.physicalRaw false (n, G.act π a) (n', G.act τ b) * t := by
          simp only [stateMass_act]
      _ = ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
          (A.stateMass (n, a) : ℂ) * s * A.physicalRaw false (n, a) (n', G.act τ b) * t :=
          Equiv.sum_comp (actEquiv π) fun a => ∑ b : G.Labels (J + F.ell),
            (A.stateMass (n, a) : ℂ) * s * A.physicalRaw false (n, a) (n', G.act τ b) * t
      _ = _ := Finset.sum_congr rfl fun a _ => Equiv.sum_comp (actEquiv τ) fun b =>
          (A.stateMass (n, a) : ℂ) * s * A.physicalRaw false (n, a) (n', b) * t
  have hcard : ((Fintype.card (G.Permutations (J + F.ell)) : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  calc _ = ∑ ab : G.Labels (J + F.ell) × G.Labels (J + F.ell),
          ∑ πτ : G.Permutations (J + F.ell) × G.Permutations (J + F.ell),
            ((Fintype.card (G.Permutations (J + F.ell)) : ℂ) ^ 2)⁻¹ *
              ((A.stateMass (n, ab.1) : ℂ) * s *
                A.physicalRaw false (n, G.act πτ.1 ab.1) (n', G.act πτ.2 ab.2) * t) := by
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun ab _ => ?_
        rw [Model.physicalKernel, ← Fintype.sum_prod_type', Finset.mul_sum, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun πτ _ => ?_
        ring
    _ = ∑ πτ : G.Permutations (J + F.ell) × G.Permutations (J + F.ell),
          ((Fintype.card (G.Permutations (J + F.ell)) : ℂ) ^ 2)⁻¹ *
            ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
              (A.stateMass (n, a) : ℂ) * s *
                A.physicalRaw false (n, G.act πτ.1 a) (n', G.act πτ.2 b) * t := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun πτ _ => ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
    _ = _ := by
        simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
          ← mul_assoc]
        rw [Nat.cast_mul, ← pow_two, mul_inv_cancel₀ hcard, one_mul]
theorem pairing_eq_sum {F: FixedData} {J m: ℕ} (A: Model F G J m) (X: ℝ)
    (S S' : Finset ℕ) (f g : ℕ → ℂ) (hS : ∀ n ∈ S, X ≤ n ∧ (n : ℝ) < 2 * X) :
    A.pairing X (targets A S') (extend S f) (fun z => g z.1.toNat) =
      ∑ v, rawPairing A v S S' f g := by
  unfold Model.pairing
  rw [← Finset.sum_subset (M := ℂ) (s₁ := S.map Nat.castEmbedding)]
  rotate_left
  · intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hn
    obtain ⟨h₁, h₂⟩ := hS k hk
    rw [Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  · intro n _ hn
    have : extend S f n = 0 := by
      refine ite_eq_right fun h => hn (Finset.mem_map.mpr ⟨n.toNat, h.2, ?_⟩)
      simp [Int.toNat_of_nonneg h.1]
    simp [this]
  rw [Finset.sum_map]
  calc _ = ∑ n ∈ S, ∑ n' ∈ S', ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
        (A.stateMass ((n : ℤ), a) : ℂ) * star (f n) *
          A.physicalKernel false ((n : ℤ), a) ((n' : ℤ), b) * g n' := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hf : extend S f (Nat.castEmbedding n) = f n := by
          simp [extend, hn]
        rw [hf]
        unfold targets
        simp_rw [Finset.sum_product, Finset.sum_map]
        exact Finset.sum_comm
    _ = ∑ n ∈ S, ∑ n' ∈ S', ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
        (A.stateMass ((n : ℤ), a) : ℂ) * star (f n) *
          A.physicalRaw false ((n : ℤ), a) ((n' : ℤ), b) * g n' :=
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n' _ =>
          sum_physicalKernel A n n' _ _
    _ = ∑ n ∈ S, ∑ a : G.Labels (J + F.ell), ∑ n' ∈ S', ∑ b : G.Labels (J + F.ell), ∑ v,
        (A.stateMass ((n : ℤ), a) : ℂ) * star (f n) *
          patternRaw A v ((n : ℤ), a) ((n' : ℤ), b) * g n' := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_comm]
        simp_rw [physicalRaw_eq_sum, Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
        symm
        unfold rawPairing
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n' _ => ?_
        rw [Finset.sum_comm]
lemma sum_stateMass {F: FixedData} {J m: ℕ} (A: Model F G J m) (n: ℕ) :
    ∑ a : G.Labels (J + F.ell), A.stateMass ((n : ℤ), a) =
      (physicalLists G.primes (J + F.ell) n).card *
        ∏ g, (harmonicMass (G.primes g))⁻¹ ^ (J + F.ell) := by
  simp only [Model.stateMass, physical_iff]
  rw [sum_vals (fun p => if ∀ g, Function.Injective (p g) ∧ ∀ i, p g i ∣ n then
    G.markMass (J + F.ell) else 0), markMass_eq, physicalLists, Finset.card_filter,
    Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp
lemma normOn_extend {F: FixedData} {J m: ℕ} (A: Model F G J m) (X: ℝ)
    (S : Finset ℕ) (f : ℕ → ℂ) (hS : ∀ n ∈ S, X ≤ n ∧ (n : ℝ) < 2 * X) :
    A.normOn ((Finset.Ico ⌈X⌉ ⌈2 * X⌉).product Finset.univ) (fun z => extend S f z.1) =
      Real.sqrt (physicalNormSq G.primes (J + F.ell) S f) := by
  unfold Model.normOn
  congr 1
  rw [Finset.product_eq_sprod, Finset.sum_product,
    ← Finset.sum_subset (M := ℝ) (s₁ := S.map Nat.castEmbedding)]
  rotate_left
  · intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hn
    obtain ⟨h₁, h₂⟩ := hS k hk
    rw [Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  · intro n _ hn
    have : extend S f n = 0 := by
      refine ite_eq_right fun h => hn (Finset.mem_map.mpr ⟨n.toNat, h.2, ?_⟩)
      simp [Int.toNat_of_nonneg h.1]
    simp [this]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hf : extend S f (Nat.castEmbedding n) = f n := by
    simp [extend, hn]
  simp only [hf, ← Finset.sum_mul]
  rw [show (Nat.castEmbedding n : ℤ) = (n : ℤ) from rfl, sum_stateMass]
  ring
lemma normOn_targets {F: FixedData} {J m: ℕ} (A: Model F G J m) (S' : Finset ℕ)
    (g : ℕ → ℂ) :
    A.normOn (targets A S') (fun z => g z.1.toNat) =
      Real.sqrt (physicalNormSq G.primes (J + F.ell) S' g) := by
  unfold Model.normOn targets
  congr 1
  rw [Finset.sum_product, Finset.sum_map]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [show (Nat.castEmbedding n : ℤ) = (n : ℤ) from rfl, Int.toNat_natCast,
    ← Finset.sum_mul]
  rw [sum_stateMass]
  ring
end Erdos408.Graph
end

section
namespace Erdos408.Graph
open Erdos821.Blueprint.Graph
open Erdos821.Blueprint.Analytic (cell charValue primitiveCharacters CharacterIndex)
open scoped Classical
variable {G: PrimeGroups} {J m: ℕ}
  {q₀ c₀ C₀ vlo vhi : ℝ} {hq₀ : 0 < q₀} {hq₁ : q₀ < 1} {hc₀ : 0 < c₀} {hvlo : 0 < vlo}
section
variable (B: Family (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo) G J m) (raw: Fin B.count)
  (block : G.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ)
noncomputable def famIndex :
    Finset (Σ _ : Fin B.count, ℤ × CharacterIndex Q × ℤ × CharacterIndex Q) :=
  (Finset.univ.erase raw).sigma fun v => terms (B.pattern v) block Q h ξ
noncomputable def famPoint (ν : Fin (famIndex B raw block Q h ξ).card) :
    Σ _ : Fin B.count, ℤ × CharacterIndex Q × ℤ × CharacterIndex Q :=
  ((famIndex B raw block Q h ξ).equivFin.symm ν).val
lemma sum_famPoint {R: Type*} [AddCommMonoid R]
    (Φ : (Σ _ : Fin B.count, ℤ × CharacterIndex Q × ℤ × CharacterIndex Q) → R) :
    ∑ ν, Φ (famPoint B raw block Q h ξ ν) =
      ∑ v ∈ Finset.univ.erase raw, ∑ τ ∈ terms (B.pattern v) block Q h ξ, Φ ⟨v, τ⟩ := by
  unfold famPoint
  rw [Equiv.sum_comp (famIndex B raw block Q h ξ).equivFin.symm fun σ => Φ σ.val,
    Finset.sum_coe_sort (famIndex B raw block Q h ξ) Φ, famIndex, Finset.sum_sigma]
end
theorem pairing_eq_family (B: Family (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo) G J m)
    (raw : Fin B.count) (block : G.BigGroup → Bool) (Q : ℕ) {h ξ : ℝ} (hξ : 0 < ξ)
    (hraw : ∀ g, (B.pattern raw).changed g = ∅)
    (hraw' : ∀ a b u, (B.pattern raw).coefficient a b u = 1)
    (hcoef : ∀ v, v ≠ raw → ∀ a b u, (B.pattern v).coefficient a b u =
      -((-1 : ℂ) ^ (∑ g, ((B.pattern v).changed g).card)) *
        selectedKernel (B.pattern v) block false Q h ξ
          (selectedProduct (B.pattern v) block false u)
          (selectedEndpoint (B.pattern v) block false b) *
        selectedKernel (B.pattern v) block true Q h ξ
          (selectedProduct (B.pattern v) block true u)
          (selectedEndpoint (B.pattern v) block true a))
    (hV : ∀ g, G.V g ≠ 0) (ζ X : ℝ) (S S' : Finset ℕ) (f g : ℕ → ℂ)
    (hS : ∀ n ∈ S, X ≤ n ∧ (n : ℝ) < 2 * X) (hg : ∀ n ∉ S', g n = 0) :
    (B.model 1 ζ).pairing X (targets (B.model 1 ζ) S') (extend S f) (fun z => g z.1.toNat) =
      patternPairing G.primes q₀ (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1) ζ S f g +
        ∑ ν, patternPairing G.primes q₀
          (fun g => blockSlots (B.pattern (famPoint B raw block Q h ξ ν).1) block false g ∪
            blockSlots (B.pattern (famPoint B raw block Q h ξ ν).1) block true g)
          (termKernel (B.pattern (famPoint B raw block Q h ξ ν).1) block h
            (famPoint B raw block Q h ξ ν).2) ζ S f g := by
  rw [pairing_eq_sum _ X S S' f g hS]
  change ∑ v : Fin B.count, rawPairing (B.model 1 ζ) v S S' f g = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ raw)]
  congr 1
  · rw [rawPairing_eq B ζ raw (fun _ _ _ => 1) (fun a b u => hraw' _ _ _) hV S S' f g hg]
    congr 1
    exact funext hraw
  · rw [sum_famPoint B raw block Q h ξ fun σ => patternPairing G.primes q₀
      (fun g => blockSlots (B.pattern σ.1) block false g ∪ blockSlots (B.pattern σ.1) block true g)
      (termKernel (B.pattern σ.1) block h σ.2) ζ S f g]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [rawPairing_comparison B ζ v block Q hξ (hcoef v (Finset.ne_of_mem_erase hv)) hV S S' f g
      hg]
    refine Finset.sum_congr rfl fun τ _ => ?_
    congr 1
    exact funext fun g => (blockSlots_disjoint_union _ block g).2.symm
lemma sum_norm_termWeight_family_le
    (B : Family (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo) G J m)
    (raw : Fin B.count) (block : G.BigGroup → Bool) (Q : ℕ) {h ξ : ℝ} (hξ : 0 < ξ)
    (hcoef : ∀ v, v ≠ raw → ∀ a b u, (B.pattern v).coefficient a b u =
      -((-1 : ℂ) ^ (∑ g, ((B.pattern v).changed g).card)) *
        selectedKernel (B.pattern v) block false Q h ξ
          (selectedProduct (B.pattern v) block false u)
          (selectedEndpoint (B.pattern v) block false b) *
        selectedKernel (B.pattern v) block true Q h ξ
          (selectedProduct (B.pattern v) block true u)
          (selectedEndpoint (B.pattern v) block true a))
    (hne : ∀ v, v ≠ raw → ∃ g, ((B.pattern v).changed g).Nonempty) (hV : ∀ g, G.V g ≠ 0) :
    ∑ ν, ‖termWeight (B.pattern (famPoint B raw block Q h ξ ν).1) block h
        (famPoint B raw block Q h ξ ν).2‖ ≤
      ξ⁻¹ ^ 2 * (Q : ℝ) ^ 4 * (B.model 1 0).patternMass := by
  rw [sum_famPoint B raw block Q h ξ fun σ => ‖termWeight (B.pattern σ.1) block h σ.2‖]
  have hle : ∀ v ∈ Finset.univ.erase raw,
      ∑ τ ∈ terms (B.pattern v) block Q h ξ, ‖termWeight (B.pattern v) block h τ‖ ≤
        ξ⁻¹ ^ 2 * (Q : ℝ) ^ 4 *
          sSup (Set.range fun z : G.BigLabels (J + 1) × G.BigLabels (J + 1) × G.BigAux J =>
            ‖(B.pattern v).coefficient z.1 z.2.1 z.2.2‖) := by
    intro v hv
    have hv' := Finset.ne_of_mem_erase hv
    obtain ⟨g, i, -⟩ := hne v hv'
    exact sum_norm_termWeight_le (B.pattern v) block hξ hV (Fin.pos i) (hcoef v hv')
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun v _ _ => sSup_norm_nonneg (B.pattern v)
end Erdos408.Graph
end

section
namespace Erdos408.Graph
variable {ι κ: Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
lemma mem_physicalLists_reindex (e: ι ≃ κ) (P: ι → Finset ℕ) {M n: ℕ}
    (p : κ → Fin M → ℕ) :
    p ∈ physicalLists (fun k => P (e.symm k)) M n ↔
      (fun g => p (e g)) ∈ physicalLists P M n := by
  simp only [physicalLists, Finset.mem_filter, Fintype.mem_piFinset]
  refine and_congr ?_ ?_
  · exact (e.forall_congr_right (q := fun k => ∀ i, p k i ∈ P (e.symm k))).symm.trans
      (by simp only [Equiv.symm_apply_apply])
  · exact (e.forall_congr_right (q := fun k => Function.Injective (p k) ∧ ∀ i, p k i ∣ n)).symm
lemma mem_auxLabels_reindex (e: ι ≃ κ) (P: ι → Finset ℕ) {J: ℕ} (C: ι → Finset (Fin J))
    (a : κ → Fin J → ℕ) :
    a ∈ auxLabels (fun k => P (e.symm k)) (fun k => C (e.symm k)) ↔
      (fun g => a (e g)) ∈ auxLabels P C := by
  simp only [auxLabels, Fintype.mem_piFinset]
  exact (e.forall_congr_right (q := fun k => ∀ i, a k i ∈
    if i ∈ C (e.symm k) then P (e.symm k) else {1})).symm.trans
      (by simp only [Equiv.symm_apply_apply])
omit [DecidableEq ι] [DecidableEq κ] in
lemma edgeProduct_reindex (e: ι ≃ κ) {J: ℕ} (C: ι → Finset (Fin J))
    (p : κ → Fin (J + 1) → ℕ) (a : κ → Fin J → ℕ) :
    edgeProduct (fun k => C (e.symm k)) p a =
      edgeProduct C (fun g => p (e g)) fun g => a (e g) := by
  unfold edgeProduct
  rw [← Equiv.prod_comp e]
  simp only [Equiv.symm_apply_apply]
omit [DecidableEq ι] [DecidableEq κ] in
lemma groupPrimeCount_reindex (e: ι ≃ κ) (P: ι → Finset ℕ) (n: ℕ) :
    groupPrimeCount (fun k => P (e.symm k)) n = groupPrimeCount P n := by
  unfold groupPrimeCount
  exact Equiv.sum_comp e.symm fun g => primeCount (P g) n
lemma physicalNormSq_reindex (e: ι ≃ κ) (P: ι → Finset ℕ) (M: ℕ) (S: Finset ℕ)
    (f : ℕ → ℂ) :
    physicalNormSq (fun k => P (e.symm k)) M S f = physicalNormSq P M S f := by
  unfold physicalNormSq
  refine Finset.sum_congr rfl fun n _ => ?_
  have hcard : (physicalLists (fun k => P (e.symm k)) M n).card = (physicalLists P M n).card :=
    Finset.card_nbij' (fun p g => p (e g)) (fun p k => p (e.symm k))
      (fun p hp => (mem_physicalLists_reindex e P p).mp hp)
      (fun p hp => (mem_physicalLists_reindex e P _).mpr (by simpa using hp))
      (fun p _ => by simp) (fun p _ => by simp)
  rw [hcard, Equiv.prod_comp e.symm (fun g => (harmonicMass (P g))⁻¹ ^ M)]
lemma patternPairing_reindex (e: ι ≃ κ) (P: ι → Finset ℕ) (q₀: ℝ) {J: ℕ}
    (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ) (ζ : ℝ)
    (S : Finset ℕ) (f g : ℕ → ℂ) :
    patternPairing (fun k => P (e.symm k)) q₀ (fun k => C (e.symm k))
        (fun p p' a => K (fun g => p (e g)) (fun g => p' (e g)) fun g => a (e g)) ζ S f g =
      patternPairing P q₀ C K ζ S f g := by
  unfold patternPairing
  refine Finset.sum_congr rfl fun n _ => ?_
  refine Finset.sum_nbij' (fun p g => p (e g)) (fun p k => p (e.symm k))
    (fun p hp => (mem_physicalLists_reindex e P p).mp hp)
    (fun p hp => (mem_physicalLists_reindex e P _).mpr (by simpa using hp))
    (fun p _ => by simp) (fun p _ => by simp) fun p hp => ?_
  refine Finset.sum_nbij' (fun a g => a (e g)) (fun a k => a (e.symm k))
    (fun a ha => (mem_auxLabels_reindex e P C a).mp ha)
    (fun a ha => (mem_auxLabels_reindex e P C _).mpr (by simpa using ha))
    (fun a _ => by simp) (fun a _ => by simp) fun a ha => ?_
  rw [edgeProduct_reindex]
  refine Finset.sum_nbij' (fun p' g => p' (e g)) (fun p' k => p' (e.symm k))
    (fun p' hp' => ?_) (fun p' hp' => ?_) (fun p' _ => by simp) (fun p' _ => by simp)
    fun p' hp' => ?_
  · rw [Finset.mem_filter] at hp' ⊢
    refine ⟨(mem_physicalLists_reindex e P p').mp hp'.1, fun h => ?_⟩
    simpa using hp'.2 (e h)
  · rw [Finset.mem_filter] at hp' ⊢
    refine ⟨(mem_physicalLists_reindex e P _).mpr (by simpa using hp'.1), fun k => ?_⟩
    simpa using hp'.2 (e.symm k)
  · rw [groupPrimeCount_reindex, groupPrimeCount_reindex, Fintype.card_congr e]
    congr 3
    rw [← Equiv.prod_comp e]
    simp only [Equiv.symm_apply_apply]
end Erdos408.Graph
end

section
namespace Erdos408.Graph
def FamilyBound (q₀: ℝ) (m₀ J: ℕ) (C₁ C E C₃ C₄ x: ℝ) {ι: Type*} [Fintype ι]
    [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι) : Prop :=
  ∃ (N : ℕ) (A B : Fin N → ι → Finset (Fin J)) (β : Fin N → ℂ)
    (φ φ' ψ ψ' : Fin N → ℕ → ℂ) (U U' : Fin N → ℝ),
    (∀ ν g, Disjoint (A ν g) (B ν g) ∧ (A ν g ∪ B ν g).card ≤ m₀) ∧
    (∀ ν, ∀ g ∉ big, A ν g = ∅ ∧ B ν g = ∅) ∧
    (∀ ν, (∃ g, (A ν g).Nonempty) ∧ ∃ g, (B ν g).Nonempty) ∧
    (∀ ν n, ‖φ ν n‖ ≤ 1 ∧ ‖φ' ν n‖ ≤ 1 ∧ ‖ψ ν n‖ ≤ 1 ∧ ‖ψ' ν n‖ ≤ 1) ∧
    (∀ ν n, φ ν n ≠ 0 → U ν ≤ n ∧ n ≤ Real.exp 1 * U ν) ∧
    (∀ ν n, φ' ν n ≠ 0 → U' ν ≤ n ∧ n ≤ Real.exp 1 * U' ν) ∧
    ∑ ν, ‖β ν‖ ≤ Real.log x ^ C₁ ∧
    ∀ ζ : ℝ, |ζ| ≤ Real.log x ^ C₄ → ∀ X : ℝ, √x ≤ X → X ≤ x ^ 2 →
      ∀ (S S' : Finset ℕ) (f g : ℕ → ℂ), (∀ n ∈ S, X ≤ n ∧ (n : ℝ) < 2 * X) →
        (∀ n, ‖f n‖ ≤ 1) → (∀ n ∉ S', g n = 0) →
        physicalNormSq P (J + 1) S f ≤ X * Real.log x ^ (2 * C₃) →
        physicalNormSq P (J + 1) S' g ≤ X * Real.log x ^ (2 * C₃) →
        ‖patternPairing P q₀ (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1) ζ S f g +
            ∑ ν, patternPairing P q₀ (fun h => A ν h ∪ B ν h)
              (fun p p' a => β ν * φ ν (slotProduct (A ν) a) * φ' ν (slotProduct (B ν) a) *
                ψ ν (slotProduct (A ν) fun h i => p' h i.castSucc) *
                ψ' ν (slotProduct (B ν) fun h i => p h i.castSucc)) ζ S f g‖ ≤
          C * X * Real.log x ^ (-E + 2 * C₃)
variable {ι κ: Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
omit [DecidableEq ι] [DecidableEq κ] in
lemma slotProduct_reindex (e: ι ≃ κ) {J: ℕ} (A: κ → Finset (Fin J)) (a: ι → Fin J → ℕ) :
    slotProduct (fun g => A (e g)) a = slotProduct A fun k => a (e.symm k) := by
  unfold slotProduct
  rw [← Equiv.prod_comp e]
  simp only [Equiv.symm_apply_apply]
lemma FamilyBound.reindex (e: ι ≃ κ) {q₀: ℝ} {m₀ J: ℕ} {C₁ C E C₃ C₄ x: ℝ}
    {P : ι → Finset ℕ} {big : Finset ι}
    (h : FamilyBound q₀ m₀ J C₁ C E C₃ C₄ x (fun k => P (e.symm k)) (big.map e.toEmbedding)) :
    FamilyBound q₀ m₀ J C₁ C E C₃ C₄ x P big := by
  obtain ⟨N, A, B, β, φ, φ', ψ, ψ', U, U', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  refine ⟨N, fun ν g => A ν (e g), fun ν g => B ν (e g), β, φ, φ', ψ, ψ', U, U',
    fun ν g => h₁ ν (e g), fun ν g hg => h₂ ν (e g) (by simpa using hg), fun ν => ?_,
    h₄, h₅, h₆, h₇, ?_⟩
  · obtain ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩ := h₃ ν
    exact ⟨⟨e.symm g, by simpa using hg⟩, ⟨e.symm g', by simpa using hg'⟩⟩
  intro ζ hζ X hX₁ hX₂ S S' f g hS hf hg hnf hng
  have := h₈ ζ hζ X hX₁ hX₂ S S' f g hS hf hg (by rwa [physicalNormSq_reindex])
    (by rwa [physicalNormSq_reindex])
  have hraw := patternPairing_reindex e P q₀ (fun _ => (∅ : Finset (Fin J)))
    (fun _ _ _ => 1) ζ S f g
  rw [← hraw]
  convert this using 4 with ν
  rw [← patternPairing_reindex e]
  simp only [Equiv.apply_symm_apply, slotProduct_reindex]
end Erdos408.Graph
end

section
namespace Erdos408
open Filter Erdos408.Graph
open Erdos821.Blueprint.Graph (FixedData PrimeGroups Family intervalBigGroups)
open Erdos821.Blueprint.Analytic (cell)
theorem transferencePairing: Erdos821.Blueprint.Graph.TransferencePairing :=
  (Erdos821.S2Core.transference_inputs_of_remaining
    Erdos821.S2Packet.AbsolutePhysicalPacketTask_proof
    Erdos821.S2Ltrans.LocalTransferenceAssemblyTask_proof
    (Erdos821.P3Final.remaining_of_rare Erdos821.S2Core.MemoryRareTask_proof)).pairing
theorem idealConstruction: Erdos821.Blueprint.Graph.IdealConstruction :=
  (Erdos821.S34Core.ideal_inputs_of_cancellation_task
    Erdos821.P4Probe.FiniteProbeCancellationTask_proof).construction
private lemma sqrt_rpow_two_mul {L: ℝ} (hL: 0 ≤ L) (C: ℝ) :
    Real.sqrt (L ^ (2 * C)) = L ^ C := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL]
  ring_nf
theorem graphTransference: GraphTransference := by
  intro q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo E C₃ C₄
  obtain ⟨Eid, hEid, hTP⟩ := transferencePairing (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo)
    (max E 1) (lt_max_of_lt_right one_pos)
  obtain ⟨m, J₀', C₁, qexp, hexp, ξexp, -, hhexp, -, hIC⟩ :=
    idealConstruction (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo) Eid (max C₄ 0) hEid
      (le_max_right _ _)
  obtain ⟨J₀, hJ₀⟩ := hTP m C₁
  obtain ⟨K, hK, hev⟩ := hJ₀ (max J₀ J₀') (le_max_left _ _) (1 / 2) 1 C₃ 0 (by norm_num)
    one_pos
  refine ⟨m, max J₀ J₀', C₁ + 2 * ξexp + 4 * qexp, K, ?_⟩
  filter_upwards [hev, hIC (max J₀ J₀') (le_max_right _ _), eventually_ge_atTop (Real.exp 1)]
    with x hTPx hICx hx
  intro ι _ _ P big hdisj hs₁ hs₂ hb₁ hb₂ hV hsmall hbig hint
  show FamilyBound q₀ m (max J₀ J₀') (C₁ + 2 * ξexp + 4 * qexp) K E C₃ C₄ x P big
  refine FamilyBound.reindex (Fintype.equivFin ι) ?_
  have hx₀ : 0 < x := (Real.exp_pos 1).trans_le hx
  have hL : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx₀).mpr hx
  have hL₀ : 0 < Real.log x := one_pos.trans_le hL
  have hT : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL
  set e := Fintype.equivFin ι
  have hmem : ∀ k, k ∈ big.map e.toEmbedding ↔ e.symm k ∈ big := fun k => by
    rw [Finset.mem_map_equiv]
  have hcard : (big.map e.toEmbedding).card = big.card := Finset.card_map _
  have hcard' : (Finset.univ \ big.map e.toEmbedding).card = (Finset.univ \ big).card := by
    rw [Finset.card_univ_sdiff, Finset.card_univ_sdiff, hcard, Fintype.card_fin]
  have hprime : ∀ k p, p ∈ P (e.symm k) → p.Prime := fun k p hp => by
    by_cases hk : e.symm k ∈ big
    · exact (Erdos408.Graph.mem_primesIcc (hbig _ hk hp)).1
    · exact (Erdos408.Graph.mem_primesIcc (hsmall _ hk hp)).1
  have hdisj' : ∀ k k', k ≠ k' → Disjoint (P (e.symm k)) (P (e.symm k')) :=
    fun k k' hkk' => hdisj _ _ (e.symm.injective.ne hkk')
  set G := primeGroups (fun k => P (e.symm k)) (big.map e.toEmbedding) hprime hdisj'
  have hadm := admissible (hP := hprime) (hd := hdisj') (hq₀ := hq₀) (hq₁ := hq₁) (hc₀ := hc₀)
    (hvlo := hvlo) (C₀ := C₀) (vhi := vhi) hT (by rwa [hcard']) (by rwa [hcard'])
    (by rwa [hcard]) (by rwa [hcard]) (fun k => hV (e.symm k))
    (fun k hk => hsmall _ (by rwa [← hmem])) (fun k hk => hbig _ (by rwa [← hmem]))
  have hint' := intervalBigGroups_primeGroups (hP := hprime) (hd := hdisj')
    fun k hk => hint _ ((hmem k).mp hk)
  have hGV : ∀ g, G.V g ≠ 0 := fun g => by
    rw [V_primeGroups]
    exact (hvlo.trans_le (hV (e.symm g)).1).ne'
  obtain ⟨B, ⟨raw, block, hraw, hraw', hcomp⟩, hmass, hnorm⟩ := hICx G hadm hint'
  set Q := ⌊Real.log x ^ qexp⌋₊
  set w := Real.log x ^ (-hexp)
  set ξ := Real.log x ^ (-ξexp) with hξdef
  have hξ : 0 < ξ := Real.rpow_pos_of_pos hL₀ _
  have hw₀ : 0 < w := Real.rpow_pos_of_pos hL₀ _
  have hw₁ : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (neg_nonpos.mpr hhexp.le)
  have hcoef := fun v hv => (hcomp v hv).2.2
  have hne : ∀ v, v ≠ raw → ∃ g, ((B.pattern v).changed g).Nonempty := fun v hv => by
    obtain ⟨g, -, hg⟩ := (hcomp v hv).2.1 false
    exact ⟨g.val, hg⟩
  have hpt : ∀ ν, (famPoint B raw block Q w ξ ν).1 ≠ raw := fun ν =>
    Finset.ne_of_mem_erase (Finset.mem_sigma.mp ((famIndex B raw block Q w ξ).equivFin.symm
      ν).property).1
  have hside : ∀ (g : G.BigGroup) (ν : Fin (famIndex B raw block Q w ξ).card) (s : Bool),
      block g = s →
        blockSlots (B.pattern (famPoint B raw block Q w ξ ν).1) block s g.val =
          (B.pattern (famPoint B raw block Q w ξ ν).1).changed g.val := fun g ν s hs => by
    simp [blockSlots, side, g.property, hs]
  refine ⟨(famIndex B raw block Q w ξ).card,
    fun ν => blockSlots (B.pattern (famPoint B raw block Q w ξ ν).1) block false,
    fun ν => blockSlots (B.pattern (famPoint B raw block Q w ξ ν).1) block true,
    fun ν => termWeight (B.pattern (famPoint B raw block Q w ξ ν).1) block w
      (famPoint B raw block Q w ξ ν).2,
    fun ν => cellTest w (famPoint B raw block Q w ξ ν).2.1 (famPoint B raw block Q w ξ ν).2.2.1,
    fun ν => cellTest w (famPoint B raw block Q w ξ ν).2.2.2.1
      (famPoint B raw block Q w ξ ν).2.2.2.2,
    fun ν => cellMark w (famPoint B raw block Q w ξ ν).2.1 (famPoint B raw block Q w ξ ν).2.2.1,
    fun ν => cellMark w (famPoint B raw block Q w ξ ν).2.2.2.1
      (famPoint B raw block Q w ξ ν).2.2.2.2,
    fun ν => Real.exp ((famPoint B raw block Q w ξ ν).2.1 * w),
    fun ν => Real.exp ((famPoint B raw block Q w ξ ν).2.2.2.1 * w),
    fun ν g => ?_, fun ν g hg => ?_, fun ν => ?_, fun ν n => ?_, fun ν n hn => ?_,
    fun ν n hn => ?_, ?_, ?_⟩
  ·
    obtain ⟨h₁, h₂⟩ := blockSlots_disjoint_union (B.pattern (famPoint B raw block Q w ξ ν).1)
      block g
    exact ⟨h₁, h₂ ▸ (B.pattern _).bound g⟩
  ·
    have : (B.pattern (famPoint B raw block Q w ξ ν).1).changed g = ∅ :=
      (B.pattern _).small g (by simpa [G, primeGroups] using hg)
    simp [blockSlots, this]
  ·
    obtain ⟨g, hg, hg'⟩ := (hcomp _ (hpt ν)).2.1 false
    obtain ⟨g', hg₂, hg₂'⟩ := (hcomp _ (hpt ν)).2.1 true
    exact ⟨⟨g.val, by beta_reduce; rwa [hside g ν false hg]⟩,
      ⟨g'.val, by beta_reduce; rwa [hside g' ν true hg₂]⟩⟩
  · exact ⟨norm_cellTest_le _ _ _ _, norm_cellTest_le _ _ _ _, norm_cellMark_le _ _ _ _,
      norm_cellMark_le _ _ _ _⟩
  ·
    unfold cellTest at hn
    by_cases hc : 0 < n ∧ Erdos821.Blueprint.Analytic.cell w n = (famPoint B raw block Q w ξ ν).2.1
    · exact Erdos408.Graph.mem_cell hw₀ hw₁ hc.1 hc.2
    · exact absurd (ite_eq_right hc) hn
  · unfold cellTest at hn
    by_cases hc : 0 < n ∧ Erdos821.Blueprint.Analytic.cell w n = (famPoint B raw block Q w ξ ν).2.2.2.1
    · exact Erdos408.Graph.mem_cell hw₀ hw₁ hc.1 hc.2
    · exact absurd (ite_eq_right hc) hn
  ·
    refine (sum_norm_termWeight_family_le B raw block Q hξ hcoef hne hGV).trans ?_
    have hQ : (Q : ℝ) ≤ Real.log x ^ qexp := Nat.floor_le (by positivity)
    have hξ' : ξ⁻¹ = Real.log x ^ ξexp := by
      rw [hξdef, Real.rpow_neg hL₀.le, inv_inv]
    have hmass' : (B.model 1 0).patternMass ≤ Real.log x ^ C₁ := hmass
    have hpm : 0 ≤ (B.model 1 0).patternMass :=
      Finset.sum_nonneg fun v _ => sSup_norm_nonneg (B.pattern v)
    calc ξ⁻¹ ^ 2 * (Q : ℝ) ^ 4 * (B.model 1 0).patternMass
        ≤ (Real.log x ^ ξexp) ^ 2 * (Real.log x ^ qexp) ^ 4 * Real.log x ^ C₁ := by
          rw [hξ']
          exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 4)
            (by positivity)) hmass' hpm (by positivity)
      _ = Real.log x ^ (C₁ + 2 * ξexp + 4 * qexp) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hL₀.le,
            ← Real.rpow_mul hL₀.le, ← Real.rpow_add hL₀, ← Real.rpow_add hL₀]
          ring_nf
  ·
    intro ζ hζ X hX₁ hX₂ S S' f g hS hf hg hnf hng
    have hX : 0 ≤ X := (Real.sqrt_nonneg x).trans hX₁
    have hbound := hTPx G (B.model 1 ζ) X (targets (B.model 1 ζ) S') (extend S f)
      (fun z => g z.1.toNat) hadm hmass (by simp [Family.model])
      (by simp [Family.model, Erdos821.Blueprint.Graph.L, hL])
      (fun θ => hnorm θ ζ (hζ.trans (Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _))))
      (by rwa [← Real.sqrt_eq_rpow]) (by norm_num; exact_mod_cast hX₂) (fun n _ => ?_) ?_ ?_
    · rw [pairing_eq_family B raw block Q hξ hraw hraw' hcoef hGV ζ X S S' f g hS hg] at hbound
      refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.rpow_le_rpow_of_exponent_le hL (by linarith [le_max_left E 1])
    · unfold extend
      split_ifs
      · simpa using hf _
      · simp
    · unfold Erdos821.Blueprint.Graph.L
      rw [normOn_extend _ X S f hS, ← sqrt_rpow_two_mul hL₀.le, ← Real.sqrt_mul hX]
      exact Real.sqrt_le_sqrt hnf
    · unfold Erdos821.Blueprint.Graph.L
      rw [normOn_targets, ← sqrt_rpow_two_mul hL₀.le, ← Real.sqrt_mul hX]
      exact Real.sqrt_le_sqrt hng
end Erdos408
end

section
noncomputable section
open scoped BigOperators Classical ComplexConjugate
open MeasureTheory
namespace Erdos821.P5FourierArcProof
open Erdos821.P5Core
open Blueprint.Analytic
lemma integral_e_int (q: ℤ) :
    (∫ θ in (0 : ℝ)..1, e (θ * (q : ℝ))) = if q = 0 then 1 else 0 := by
  by_cases hq : q = 0
  · subst q
    simp [Blueprint.Analytic.e]
  · have hcoef : ((2 * Real.pi * (q : ℝ)) * Complex.I : ℂ) ≠ 0 := by
      have hreal : 2 * Real.pi * (q : ℝ) ≠ 0 := by
        apply mul_ne_zero
        · apply mul_ne_zero
          · norm_num
          · exact Real.pi_ne_zero
        · exact_mod_cast hq
      exact mul_ne_zero (by exact_mod_cast hreal) Complex.I_ne_zero
    have hperiod : Complex.exp (2 * (Real.pi : ℂ) * (q : ℂ) * Complex.I) = 1 := by
      have hcast : 2 * (Real.pi : ℂ) * (q : ℂ) * Complex.I =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [hcast]
      exact Complex.exp_int_mul_two_pi_mul_I q
    rw [show (fun θ : ℝ => e (θ * (q : ℝ))) =
        (fun θ : ℝ => Complex.exp (((2 * Real.pi * (q : ℝ)) * Complex.I) * θ)) by
          funext θ
          simp only [Blueprint.Analytic.e]
          congr 1
          push_cast
          ring]
    rw [integral_exp_mul_complex hcoef]
    simp [hq, hperiod]
lemma e_add (x y: ℝ): e (x + y) = e x * e y := by
  simp only [Blueprint.Analytic.e]
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring
@[simp] lemma e_zero : e 0 = 1 := by
  simp [Blueprint.Analytic.e]
lemma star_e (x: ℝ): star (e x) = e (-x) := by
  simp only [Blueprint.Analytic.e]
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.star_exp]
  congr 1
  simp [star_mul]
  ring
lemma continuous_integerAdditivePolynomial (s: Finset ℤ) (a: ℤ → ℂ) :
    Continuous (integerAdditivePolynomial s a) := by
  unfold integerAdditivePolynomial Erdos821.Blueprint.Analytic.e
  fun_prop
lemma e_mul3 (x y z: ℝ): e x * e y * e z = e (x + y + z) := by
  rw [← e_add x y, ← e_add (x + y) z]
lemma shift_integrand_expansion (s t: Finset ℤ) (a b: ℤ → ℂ) (d: ℤ) (θ: ℝ) :
    star (integerAdditivePolynomial s a θ) * integerAdditivePolynomial t b θ * e (-θ * d) =
      ∑ n ∈ s, ∑ m ∈ t,
        (star (a n) * b m) * e (θ * ((m - n - d : ℤ) : ℝ)) := by
  simp only [integerAdditivePolynomial, star_sum, star_mul, star_e]
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _hn
  apply Finset.sum_congr rfl
  intro m _hm
  calc
    _ = (star (a n) * b m) * (e (-θ * n) * e (θ * m) * e (-θ * d)) := by ring_nf
    _ = (star (a n) * b m) * e (θ * ((m - n - d : ℤ) : ℝ)) := by
      rw [e_mul3]
      congr 1
      push_cast
      ring_nf
lemma shift_correlation_proof (s t: Finset ℤ) (a b: ℤ → ℂ) (d: ℤ) :
    (∑ n ∈ s, ∑ m ∈ t, if m = n + d then star (a n) * b m else 0) =
      ∫ θ in (0 : ℝ)..1,
        star (integerAdditivePolynomial s a θ) * integerAdditivePolynomial t b θ * e (-θ * d) := by
  symm
  calc
    ∫ θ in (0 : ℝ)..1,
        star (integerAdditivePolynomial s a θ) * integerAdditivePolynomial t b θ * e (-θ * d) =
      ∫ θ in (0 : ℝ)..1,
        ∑ n ∈ s, ∑ m ∈ t,
          (star (a n) * b m) * e (θ * ((m - n - d : ℤ) : ℝ)) := by
        apply intervalIntegral.integral_congr
        intro θ _hθ
        exact shift_integrand_expansion s t a b d θ
    _ = ∑ n ∈ s, ∑ m ∈ t,
          (star (a n) * b m) *
            (∫ θ in (0 : ℝ)..1, e (θ * ((m - n - d : ℤ) : ℝ))) := by
        have hout : ∀ n ∈ s, IntervalIntegrable
            (fun θ => ∑ m ∈ t,
              (star (a n) * b m) * e (θ * ((m - n - d : ℤ) : ℝ))) volume 0 1 := by
          intro n _hn
          apply Continuous.intervalIntegrable
          unfold Erdos821.Blueprint.Analytic.e
          fun_prop
        rw [intervalIntegral.integral_finsetSum hout]
        apply Finset.sum_congr rfl
        intro n _hn
        have hin : ∀ m ∈ t, IntervalIntegrable
            (fun θ => (star (a n) * b m) * e (θ * ((m - n - d : ℤ) : ℝ))) volume 0 1 := by
          intro m _hm
          apply Continuous.intervalIntegrable
          unfold Erdos821.Blueprint.Analytic.e
          fun_prop
        rw [intervalIntegral.integral_finsetSum hin]
        apply Finset.sum_congr rfl
        intro m _hm
        rw [intervalIntegral.integral_const_mul]
    _ = ∑ n ∈ s, ∑ m ∈ t,
          if m = n + d then star (a n) * b m else 0 := by
        apply Finset.sum_congr rfl
        intro n _hn
        apply Finset.sum_congr rfl
        intro m _hm
        rw [integral_e_int]
        by_cases hmn : m = n + d
        · simp [hmn]
        · have hzero : m - n - d ≠ 0 := by omega
          simp [hmn, hzero]
lemma re_star_mul_self (z: ℂ): (star z * z).re = ‖z‖ ^ 2 := by
  rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self]
  rw [Complex.ofReal_re]
  exact Complex.normSq_eq_norm_sq z
lemma sum_re_star_mul_self (s: Finset ℤ) (a: ℤ → ℂ) :
    (∑ n ∈ s, star (a n) * a n).re = ∑ n ∈ s, ‖a n‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert n s hn ih =>
      simp only [Finset.sum_insert hn, Complex.add_re, re_star_mul_self]
      rw [ih]
lemma parseval_proof (s: Finset ℤ) (a: ℤ → ℂ) :
    (∫ θ in (0 : ℝ)..1, ‖integerAdditivePolynomial s a θ‖ ^ 2) =
      ∑ n ∈ s, ‖a n‖ ^ 2 := by
  let P := fun θ => integerAdditivePolynomial s a θ
  have hdiag :
      (∑ n ∈ s, ∑ m ∈ s, if m = n then star (a n) * a m else 0) =
        ∑ n ∈ s, star (a n) * a n := by
    apply Finset.sum_congr rfl
    intro n hn
    simp [hn]
  have hshift := shift_correlation_proof s s a a 0
  simp only [add_zero] at hshift
  rw [hdiag] at hshift
  simp only [Int.cast_zero, mul_zero, e_zero, mul_one] at hshift
  have hP : Continuous (integerAdditivePolynomial s a) :=
    continuous_integerAdditivePolynomial s a
  have hcont : Continuous (fun θ =>
      star (integerAdditivePolynomial s a θ) * integerAdditivePolynomial s a θ) := by
    fun_prop
  have hInt : IntervalIntegrable (fun θ => star (P θ) * P θ) volume 0 1 :=
    hcont.intervalIntegrable (μ := volume) 0 1
  have hRe :
      (∫ θ in (0 : ℝ)..1, (star (P θ) * P θ).re) =
        (∫ θ in (0 : ℝ)..1, star (P θ) * P θ).re := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_re hInt.1
  have hsumRe :
      (∑ n ∈ s, star (a n) * a n).re = ∑ n ∈ s, ‖a n‖ ^ 2 := by
    exact sum_re_star_mul_self s a
  calc
    ∫ θ in (0 : ℝ)..1, ‖P θ‖ ^ 2 =
      ∫ θ in (0 : ℝ)..1, (star (P θ) * P θ).re := by
        apply intervalIntegral.integral_congr
        intro θ _hθ
        exact (re_star_mul_self (integerAdditivePolynomial s a θ)).symm
    _ = (∫ θ in (0 : ℝ)..1, star (P θ) * P θ).re := hRe
    _ = (∑ n ∈ s, star (a n) * a n).re := congrArg Complex.re hshift |>.symm
    _ = ∑ n ∈ s, ‖a n‖ ^ 2 := hsumRe
lemma integral_mul_le_sqrt_mul_sqrt {α: Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hIntA : (∫ x, f x ^ 2 ∂μ) ≤ A)
    (hIntB : (∫ x, g x ^ 2 ∂μ) ≤ B) :
    (∫ x, f x * g x ∂μ) ≤ Real.sqrt A * Real.sqrt B := by
  let I : ℝ := ∫ x, f x * g x ∂μ
  have hI0 : 0 ≤ I := integral_nonneg (fun x => mul_nonneg (hf0 x) (hg0 x))
  have hquad : ∀ t : ℝ, 0 ≤ t → 2 * t * I ≤ A + t ^ 2 * B := by
    intro t _ht
    have hnonneg : 0 ≤ ∫ x, (f x - t * g x) ^ 2 ∂μ :=
      integral_nonneg (fun x => sq_nonneg _)
    have hexp : (fun x => (f x - t * g x) ^ 2) =
        fun x => (f x ^ 2 - 2 * t * (f x * g x)) + t ^ 2 * g x ^ 2 := by
      funext x
      ring
    have hInt1 : Integrable (fun x => 2 * t * (f x * g x)) μ := hfg.const_mul (2 * t)
    have hInt2 : Integrable (fun x => t ^ 2 * g x ^ 2) μ := hg2.const_mul (t ^ 2)
    have hIntSub : Integrable (fun x => f x ^ 2 - 2 * t * (f x * g x)) μ := hf2.sub hInt1
    rw [hexp, integral_add hIntSub hInt2, integral_sub hf2 hInt1,
      integral_const_mul, integral_const_mul] at hnonneg
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hB' : t ^ 2 * (∫ x, g x ^ 2 ∂μ) ≤ t ^ 2 * B :=
      mul_le_mul_of_nonneg_left hIntB ht2
    linarith
  have hsq : I ^ 2 ≤ A * B := by
    by_cases hBpos : B = 0
    · subst hBpos
      have hIzero : I = 0 := by
        by_contra hIne
        have hq := hquad ((A + 1) / I) (div_nonneg (by linarith) hI0)
        have hcancel : 2 * ((A + 1) / I) * I = 2 * A + 2 := by
          field_simp [hIne]
        linarith
      simp [hIzero]
    · have hq := hquad (I / B) (div_nonneg hI0 hB)
      have hmul := mul_le_mul_of_nonneg_left hq hB
      have hleft : B * (2 * (I / B) * I) = 2 * I ^ 2 := by
        field_simp [hBpos]
      have hright : B * (A + (I / B) ^ 2 * B) = A * B + I ^ 2 := by
        field_simp [hBpos]
      linarith
  calc
    I = Real.sqrt (I ^ 2) := (Real.sqrt_sq hI0).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B
lemma arc_indicator_sq (S: Set ℝ) (F: ℝ → ℂ) (θ: ℝ) :
    (S.indicator (fun x => ‖F x‖) θ) ^ 2 = S.indicator (fun x => ‖F x‖ ^ 2) θ := by
  by_cases hθ : θ ∈ S <;> simp [hθ]
lemma arc_indicator_mul (S: Set ℝ) (F G: ℝ → ℂ) (θ: ℝ) :
    S.indicator (fun x => ‖F x‖) θ * ‖G θ‖ =
      S.indicator (fun x => ‖F x‖ * ‖G x‖) θ := by
  by_cases hθ : θ ∈ S <;> simp [hθ]
lemma arc_local_cs (F G: ℝ → ℂ) (c Δ B E: ℝ)
    (hF : Continuous F) (hG : Continuous G)
    (hΔ : 0 ≤ Δ) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hIntB : (∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2) ≤ B)
    (hIntE : (∫ θ in (c - Δ)..(c + Δ), ‖F θ‖ ^ 2) ≤ E) :
    (∫ θ in Set.Ioc (0 : ℝ) 1,
      (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ) ≤
        Real.sqrt E * Real.sqrt B := by
  let S : Set ℝ := Set.Icc (c - Δ) (c + Δ)
  have hS : MeasurableSet S := measurableSet_Icc
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let f : ℝ → ℝ := S.indicator (fun x => ‖F x‖)
  let g : ℝ → ℝ := fun x => ‖G x‖
  have hf0 : ∀ x, 0 ≤ f x := fun x => Set.indicator_nonneg (fun _ _ => norm_nonneg _) x
  have hg0 : ∀ x, 0 ≤ g x := fun x => norm_nonneg _
  have hF2_cont : Continuous (fun x => ‖F x‖ ^ 2) := by fun_prop
  have hG2_cont : Continuous (fun x => ‖G x‖ ^ 2) := by fun_prop
  have hFG_cont : Continuous (fun x => ‖F x‖ * ‖G x‖) := by fun_prop
  have hF2_int_S : IntegrableOn (fun x => ‖F x‖ ^ 2) S volume :=
    hF2_cont.integrableOn_Icc
  have hF2_ind_int : Integrable (S.indicator (fun x => ‖F x‖ ^ 2)) volume :=
    (integrable_indicator_iff hS).2 hF2_int_S
  have hf2_eq : (fun x => f x ^ 2) = S.indicator (fun x => ‖F x‖ ^ 2) := by
    funext x
    exact arc_indicator_sq S F x
  have hf2 : Integrable (fun x => f x ^ 2) μ := by
    rw [hf2_eq]
    exact hF2_ind_int.integrableOn
  have hg2 : Integrable (fun x => g x ^ 2) μ :=
    hG2_cont.integrableOn_Ioc
  have hfg_eq : (fun x => f x * g x) = S.indicator (fun x => ‖F x‖ * ‖G x‖) := by
    funext x
    exact arc_indicator_mul S F G x
  have hfg : Integrable (fun x => f x * g x) μ := by
    rw [hfg_eq]
    exact hFG_cont.integrableOn_Ioc.indicator hS
  have hIntF : (∫ x, f x ^ 2 ∂μ) ≤ E := by
    calc
      (∫ x, f x ^ 2 ∂μ) = ∫ x in Set.Ioc (0 : ℝ) 1, S.indicator (fun y => ‖F y‖ ^ 2) x := by
        rw [hf2_eq]
      _ ≤ ∫ x, S.indicator (fun y => ‖F y‖ ^ 2) x := by
        refine setIntegral_le_integral hF2_ind_int ?_
        filter_upwards with x
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
      _ = ∫ x in S, ‖F x‖ ^ 2 := integral_indicator hS
      _ = ∫ x in Set.Ioc (c - Δ) (c + Δ), ‖F x‖ ^ 2 := by
        dsimp [S]
        exact MeasureTheory.integral_Icc_eq_integral_Ioc
      _ = ∫ x in (c - Δ)..(c + Δ), ‖F x‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith)]
      _ ≤ E := hIntE
  have hIntG : (∫ x, g x ^ 2 ∂μ) ≤ B := by
    have hle : (0 : ℝ) ≤ 1 := by norm_num
    simpa [μ, g, intervalIntegral.integral_of_le hle] using hIntB
  have hcs := integral_mul_le_sqrt_mul_sqrt μ f g E B hE hB hf0 hg0 hf2 hg2 hfg hIntF hIntG
  simpa [μ, hfg_eq] using hcs
lemma major_minor_pointwise_bound (F G M: ℝ → ℂ) (centers: Finset ℝ) (Δ ε θ: ℝ)
    (hε : 0 ≤ ε)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hM1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖M x‖ ≤ 1)
    (hMε : ∀ x ∈ Set.Icc (0 : ℝ) 1, (∀ c ∈ centers, Δ < |x - c|) → ‖M x‖ ≤ ε) :
    ‖star (F θ) * G θ * M θ‖ ≤
      ε * (‖F θ‖ * ‖G θ‖) +
        ∑ c ∈ centers,
          (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ := by
  have hnorm : ‖star (F θ) * G θ * M θ‖ = ‖F θ‖ * ‖G θ‖ * ‖M θ‖ := by
    rw [norm_mul, norm_mul, norm_star]
  rw [hnorm]
  have hFG0 : 0 ≤ ‖F θ‖ * ‖G θ‖ := mul_nonneg (norm_nonneg (F θ)) (norm_nonneg (G θ))
  have hInd0 : ∀ c : ℝ, 0 ≤ (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ := by
    intro c
    exact Set.indicator_nonneg (fun x _ => mul_nonneg (norm_nonneg (F x)) (norm_nonneg (G x))) θ
  have hsum0 : 0 ≤ ∑ c ∈ centers,
      (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ := by
    apply Finset.sum_nonneg
    intro c _hc
    exact hInd0 c
  by_cases hminor : ∀ c ∈ centers, Δ < |θ - c|
  · have hMle : ‖M θ‖ ≤ ε := hMε θ hθ hminor
    have h1 : ‖F θ‖ * ‖G θ‖ * ‖M θ‖ ≤ ε * (‖F θ‖ * ‖G θ‖) := by
      calc
        ‖F θ‖ * ‖G θ‖ * ‖M θ‖ ≤ ‖F θ‖ * ‖G θ‖ * ε :=
          mul_le_mul_of_nonneg_left hMle hFG0
        _ = ε * (‖F θ‖ * ‖G θ‖) := by ring
    linarith
  · simp only [not_forall, not_lt] at hminor
    rcases hminor with ⟨c₀, hc₀, hdist⟩
    have hmem : θ ∈ Set.Icc (c₀ - Δ) (c₀ + Δ) := by
      rw [Set.mem_Icc]
      rcases abs_le.1 hdist with ⟨h1, h2⟩
      constructor <;> linarith
    have hMle : ‖M θ‖ ≤ 1 := hM1 θ hθ
    have h1 : ‖F θ‖ * ‖G θ‖ * ‖M θ‖ ≤ ‖F θ‖ * ‖G θ‖ := by
      calc
        ‖F θ‖ * ‖G θ‖ * ‖M θ‖ ≤ ‖F θ‖ * ‖G θ‖ * 1 :=
          mul_le_mul_of_nonneg_left hMle hFG0
        _ = ‖F θ‖ * ‖G θ‖ := mul_one _
    have hind : (Set.Icc (c₀ - Δ) (c₀ + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ =
        ‖F θ‖ * ‖G θ‖ := Set.indicator_of_mem hmem _
    have hsingle : ‖F θ‖ * ‖G θ‖ ≤ ∑ c ∈ centers,
        (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ := by
      rw [← hind]
      exact Finset.single_le_sum (fun c _ => hInd0 c) hc₀
    have hε0 : 0 ≤ ε * (‖F θ‖ * ‖G θ‖) := mul_nonneg hε hFG0
    linarith
lemma arc_bound_proof
    (F G M : ℝ → ℂ) (centers : Finset ℝ) (Δ A B E ε : ℝ)
    (hF : Continuous F) (hG : Continuous G) (hM : Continuous M)
    (hΔ : 0 ≤ Δ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) (hε : 0 ≤ ε)
    (hIntA : (∫ θ in (0 : ℝ)..1, ‖F θ‖ ^ 2) ≤ A)
    (hIntB : (∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2) ≤ B)
    (hM1 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖M θ‖ ≤ 1)
    (hMε : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (∀ c ∈ centers, Δ < |θ - c|) → ‖M θ‖ ≤ ε)
    (hIntE : ∀ c ∈ centers, (∫ θ in (c - Δ)..(c + Δ), ‖F θ‖ ^ 2) ≤ E) :
    ‖∫ θ in (0 : ℝ)..1, star (F θ) * G θ * M θ‖ ≤
      ε * Real.sqrt A * Real.sqrt B +
        (centers.card : ℝ) * Real.sqrt E * Real.sqrt B := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hle01 : (0 : ℝ) ≤ 1 := by norm_num
  have hFGM_cont : Continuous (fun θ => star (F θ) * G θ * M θ) := by fun_prop
  have hFG_cont : Continuous (fun θ => ‖F θ‖ * ‖G θ‖) := by fun_prop
  have hF2_cont : Continuous (fun θ => ‖F θ‖ ^ 2) := by fun_prop
  have hG2_cont : Continuous (fun θ => ‖G θ‖ ^ 2) := by fun_prop
  have hFGM_int : Integrable (fun θ => ‖star (F θ) * G θ * M θ‖) μ :=
    hFGM_cont.norm.integrableOn_Ioc
  have hFG_int : Integrable (fun θ => ‖F θ‖ * ‖G θ‖) μ :=
    hFG_cont.integrableOn_Ioc
  have hArc_int : ∀ c ∈ centers,
      Integrable ((Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖)) μ := by
    intro c _hc
    exact hFG_cont.integrableOn_Ioc.indicator measurableSet_Icc
  have hSum_int : Integrable (fun θ => ∑ c ∈ centers,
      (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ) μ :=
    integrable_finsetSum centers hArc_int
  have hRhs_int : Integrable (fun θ =>
      ε * (‖F θ‖ * ‖G θ‖) + ∑ c ∈ centers,
        (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ) μ :=
    (hFG_int.const_mul ε).add hSum_int
  have hdom : (fun θ => ‖star (F θ) * G θ * M θ‖) ≤ᵐ[μ]
      fun θ => ε * (‖F θ‖ * ‖G θ‖) + ∑ c ∈ centers,
        (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact major_minor_pointwise_bound F G M centers Δ ε θ hε (Set.Ioc_subset_Icc_self hθ) hM1 hMε
  have hGlobalCS : (∫ θ, ‖F θ‖ * ‖G θ‖ ∂μ) ≤ Real.sqrt A * Real.sqrt B := by
    refine integral_mul_le_sqrt_mul_sqrt μ (fun θ => ‖F θ‖) (fun θ => ‖G θ‖) A B
      hA hB (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      hF2_cont.integrableOn_Ioc hG2_cont.integrableOn_Ioc hFG_int ?_ ?_
    · simpa [μ, intervalIntegral.integral_of_le hle01] using hIntA
    · simpa [μ, intervalIntegral.integral_of_le hle01] using hIntB
  have hSumBound : (∫ θ, (∑ c ∈ centers,
      (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ) ∂μ) ≤
        (centers.card : ℝ) * Real.sqrt E * Real.sqrt B := by
    rw [integral_finsetSum centers hArc_int]
    calc
      (∑ c ∈ centers, ∫ θ, (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ ∂μ) ≤
        ∑ _c ∈ centers, Real.sqrt E * Real.sqrt B := by
          apply Finset.sum_le_sum
          intro c hc
          exact arc_local_cs F G c Δ B E hF hG hΔ hB hE hIntB (hIntE c hc)
      _ = (centers.card : ℝ) * Real.sqrt E * Real.sqrt B := by
          simp [mul_assoc]
  calc
    ‖∫ θ in (0 : ℝ)..1, star (F θ) * G θ * M θ‖ =
        ‖∫ θ, star (F θ) * G θ * M θ ∂μ‖ := by
      rw [intervalIntegral.integral_of_le hle01]
    _ ≤ ∫ θ, ‖star (F θ) * G θ * M θ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ θ, (ε * (‖F θ‖ * ‖G θ‖) + ∑ c ∈ centers,
          (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ) ∂μ :=
      integral_mono_ae hFGM_int hRhs_int hdom
    _ = ε * (∫ θ, ‖F θ‖ * ‖G θ‖ ∂μ) +
        ∫ θ, (∑ c ∈ centers,
          (Set.Icc (c - Δ) (c + Δ)).indicator (fun x => ‖F x‖ * ‖G x‖) θ) ∂μ := by
      rw [integral_add (hFG_int.const_mul ε) hSum_int, integral_const_mul]
    _ ≤ ε * (Real.sqrt A * Real.sqrt B) +
        (centers.card : ℝ) * Real.sqrt E * Real.sqrt B := by
      exact add_le_add (mul_le_mul_of_nonneg_left hGlobalCS hε) hSumBound
    _ = ε * Real.sqrt A * Real.sqrt B +
        (centers.card : ℝ) * Real.sqrt E * Real.sqrt B := by ring
theorem FourierArcTask_proof: Erdos821.P5Core.FourierArcTask :=
  ⟨shift_correlation_proof, parseval_proof, arc_bound_proof⟩
end Erdos821.P5FourierArcProof
namespace Erdos821.P5Core
theorem FourierArcTask_proof: FourierArcTask :=
  Erdos821.P5FourierArcProof.FourierArcTask_proof
end Erdos821.P5Core
end
end

section
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace Erdos821.P5Marked
open Blueprint.Analytic
def wt (h t: ℝ): ℝ := ((1 + |h * t|) ^ 2)⁻¹
theorem wt_nonneg (h t: ℝ): 0 ≤ wt h t := by unfold wt; positivity
theorem continuous_wt (h: ℝ): Continuous (wt h) := by
  exact (show Continuous (fun t : ℝ => (1 + |h * t|) ^ 2) by fun_prop).inv₀
    (fun t => by change (1 + |h * t|) ^ 2 ≠ 0; positivity)
theorem wt_le_inv_one_add_sq (h t: ℝ): wt h t ≤ (1 + (h * t) ^ 2)⁻¹ := by
  unfold wt
  apply inv_anti₀ (by positivity)
  nlinarith [sq_abs (h * t), abs_nonneg (h * t)]
theorem wt_le_of_le_abs (h t d: ℝ) (hd: 0 ≤ d) (hdt: d ≤ |h * t|) :
    wt h t ≤ ((1 + d) ^ 2)⁻¹ := by
  unfold wt
  apply inv_anti₀ (by positivity)
  have : 1 + d ≤ 1 + |h * t| := by linarith
  nlinarith
theorem integrable_inv_one_add_sq_mul {h: ℝ} (hh: h ≠ 0) :
    Integrable (fun t : ℝ => (1 + (h * t) ^ 2)⁻¹) :=
  integrable_inv_one_add_sq.comp_mul_left' hh
theorem integral_inv_one_add_sq_mul {h: ℝ} (hh: 0 < h) :
    ∫ t : ℝ, (1 + (h * t) ^ 2)⁻¹ = Real.pi / h := by
  have := Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) h
  rw [this, integral_univ_inv_one_add_sq, abs_of_pos (inv_pos.mpr hh), smul_eq_mul]
  field_simp
theorem intervalIntegral_inv_one_add_sq_mul {h: ℝ} (hh: 0 < h) (T: ℝ) :
    ∫ t in (-T)..T, (1 + (h * t) ^ 2)⁻¹ = 2 * Real.arctan (h * T) / h := by
  have := intervalIntegral.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹)
    (a := -T) (b := T) hh.ne'
  rw [this, integral_inv_one_add_sq, smul_eq_mul, mul_neg, Real.arctan_neg]
  field_simp
  ring
theorem norm_dp_le_sum (s: Finset ℕ) (g: ℕ → ℂ) (t: ℝ) :
    ‖dp s g t‖ ≤ ∑ n ∈ s, ‖g n‖ := by
  unfold dp
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, P5Core.norm_mellin, mul_one]
theorem sum_norm_sq_le_card (s: Finset ℕ) (g: ℕ → ℂ) :
    (∑ n ∈ s, ‖g n‖) ^ 2 ≤ (s.card : ℝ) * sqNorm s g := by
  unfold sqNorm
  exact sq_sum_le_card_mul_sum_sq
theorem sum_inv_succ_sq_le_two (n: ℕ) :
    ∑ m ∈ Finset.range n, (((m : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
  have key : ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), (((m : ℝ) + 1) ^ 2)⁻¹ ≤
      2 - ((n : ℝ) + 1)⁻¹ := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
      rw [h1]
      have hstep : (((k : ℝ) + 2) ^ 2)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ := by
        have e : ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ = (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ := by
          field_simp; ring
        rw [e]
        exact inv_anti₀ (by positivity) (by nlinarith)
      linarith
  rcases n with _ | n
  · simp
  · have := key n
    have : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    linarith
theorem nat_mul_log_nonneg' (N: ℕ): 0 ≤ (N: ℝ) * Real.log (2 * N) := by
  by_cases hN : N = 0
  · simp [hN]
  · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
set_option maxHeartbeats 800000 in
theorem weighted_mean_value: ∃ K: ℝ, 0 < K ∧ ∀ (N: ℕ) (g: ℕ → ℂ) (h c: ℝ), 0 < h →
    Integrable (fun t => wt h t * ‖dp (Finset.Icc 1 N) g (t + c)‖ ^ 2) ∧
    ∫ t, wt h t * ‖dp (Finset.Icc 1 N) g (t + c)‖ ^ 2 ≤
      K * (1 / h + N * Real.log (2 * N)) * sqNorm (Finset.Icc 1 N) g := by
  obtain ⟨KMS, hKMS, hMS⟩ := Erdos821.Classical.blueprint_meanSquares
  refine ⟨4 * KMS + 2, by positivity, ?_⟩
  intro N g h c hh
  set s := Finset.Icc 1 N with hs
  set D : ℝ → ℂ := fun t => dp s g (t + c) with hD
  set M := ∑ n ∈ s, ‖g n‖ with hMdef
  set q := sqNorm s g with hqdef
  have hq : 0 ≤ q := Finset.sum_nonneg (fun _ _ => by positivity)
  have hNlog := nat_mul_log_nonneg' N
  have hDc : Continuous D := (P5Core.continuous_dp s g).comp (continuous_id.add continuous_const)
  have hDle : ∀ t, ‖D t‖ ≤ M := fun t => norm_dp_le_sum s g _
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hM2 : M ^ 2 ≤ N * q := by
    have := sum_norm_sq_le_card s g
    simpa [s, Nat.card_Icc] using this
  set f : ℝ → ℝ := fun t => wt h t * ‖D t‖ ^ 2 with hfdef
  have hfc : Continuous f := (continuous_wt h).mul (hDc.norm.pow 2)
  have hfnn : ∀ t, 0 ≤ f t := fun t => mul_nonneg (wt_nonneg h t) (by positivity)
  have hv : Integrable (fun t : ℝ => (1 + (h * t) ^ 2)⁻¹) := integrable_inv_one_add_sq_mul hh.ne'
  have hfle : ∀ t, f t ≤ M ^ 2 * (1 + (h * t) ^ 2)⁻¹ := by
    intro t
    have h1 := wt_le_inv_one_add_sq h t
    have h2 : ‖D t‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hDle t) 2
    have h3 : 0 ≤ (1 + (h * t) ^ 2)⁻¹ := by positivity
    calc f t = wt h t * ‖D t‖ ^ 2 := rfl
      _ ≤ (1 + (h * t) ^ 2)⁻¹ * M ^ 2 :=
          mul_le_mul h1 h2 (by positivity) h3
      _ = _ := mul_comm _ _
  have hfi : Integrable f := by
    refine (hv.const_mul (M ^ 2)).mono' hfc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hfnn t)]
    exact hfle t
  refine ⟨hfi, ?_⟩
  set n : ℕ := N + 1 with hn
  have hnpos : (0 : ℝ) < n := by positivity
  set T : ℝ := (n : ℝ) / h with hT
  have hT0 : 0 ≤ T := by positivity
  have hhT : h * T = n := by rw [hT]; field_simp
  rw [← integral_add_compl measurableSet_Icc hfi]
  have htail : ∫ t in (Set.Icc (-T) T)ᶜ, f t ≤ 2 * q / h := by
    have h1 : ∫ t in (Set.Icc (-T) T)ᶜ, f t ≤
        ∫ t in (Set.Icc (-T) T)ᶜ, M ^ 2 * (1 + (h * t) ^ 2)⁻¹ :=
      setIntegral_mono hfi.integrableOn (hv.const_mul _).integrableOn hfle
    have h2 : ∫ t in (Set.Icc (-T) T)ᶜ, (1 + (h * t) ^ 2)⁻¹ =
        Real.pi / h - 2 * Real.arctan (h * T) / h := by
      have hsplit := integral_add_compl (measurableSet_Icc (a := -T) (b := T)) hv
      rw [integral_inv_one_add_sq_mul hh] at hsplit
      have hI : ∫ t in Set.Icc (-T) T, (1 + (h * t) ^ 2)⁻¹ = 2 * Real.arctan (h * T) / h := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral_inv_one_add_sq_mul hh]
      linarith
    have h3 : Real.pi / h - 2 * Real.arctan (h * T) / h ≤ 2 / (n * h) := by
      rw [hhT]
      have harc := Real.arctan_inv_of_pos hnpos
      have hle := Real.arctan_le_self (inv_nonneg.mpr hnpos.le)
      have : Real.pi / h - 2 * Real.arctan n / h = 2 * Real.arctan (n : ℝ)⁻¹ / h := by
        rw [harc]; ring
      rw [this]
      calc 2 * Real.arctan (n : ℝ)⁻¹ / h ≤ 2 * (n : ℝ)⁻¹ / h := by gcongr
        _ = 2 / (n * h) := by field_simp
    rw [integral_const_mul, h2] at h1
    have hNn : (N : ℝ) ≤ n := by rw [hn]; push_cast; linarith
    have hpos3 : 0 ≤ Real.pi / h - 2 * Real.arctan (h * T) / h := by
      have := Real.arctan_lt_pi_div_two (h * T)
      have e : Real.pi / h - 2 * Real.arctan (h * T) / h =
          (Real.pi - 2 * Real.arctan (h * T)) / h := by ring
      rw [e]
      apply div_nonneg _ hh.le
      linarith
    have hfrac : (N : ℝ) / n ≤ 1 := (div_le_one hnpos).mpr hNn
    calc ∫ t in (Set.Icc (-T) T)ᶜ, f t ≤ M ^ 2 * (Real.pi / h - 2 * Real.arctan (h * T) / h) := h1
      _ ≤ (N * q) * (2 / (n * h)) := mul_le_mul hM2 h3 hpos3 (by positivity)
      _ = 2 * q / h * (N / n) := by field_simp
      _ ≤ 2 * q / h * 1 := by
          apply mul_le_mul_of_nonneg_left hfrac
          positivity
      _ = 2 * q / h := mul_one _
  set B := KMS * (1 / h + N * Real.log (2 * N)) * q with hBdef
  have hB0 : 0 ≤ B := by positivity
  let a : ℕ → ℝ := fun k => ((k : ℝ) - n) / h
  let d : ℕ → ℕ := fun k => if n ≤ k then k - n else n - 1 - k
  let sk : ℕ → ℝ := fun k => ((1 + (d k : ℝ)) ^ 2)⁻¹
  have hpiece : ∀ k : ℕ, ∫ t in (a k)..(a (k + 1)), f t ≤ sk k * B := by
    intro k
    have hak : a k ≤ a (k + 1) := by
      simp only [a]; apply div_le_div_of_nonneg_right _ hh.le; push_cast; linarith
    have hw : ∀ t ∈ Set.Icc (a k) (a (k + 1)), f t ≤ sk k * ‖D t‖ ^ 2 := by
      intro t ht
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply wt_le_of_le_abs h t _ (Nat.cast_nonneg _)
      simp only [d]
      split_ifs with hk
      · have : ((k : ℝ) - n) ≤ h * t := by
          have := ht.1; simp only [a] at this
          rw [div_le_iff₀ hh] at this; linarith
        rw [Nat.cast_sub hk]
        exact this.trans (le_abs_self _)
      · have hk' : k + 1 ≤ n := by omega
        have : h * t ≤ ((k : ℝ) + 1 - n) := by
          have := ht.2; simp only [a] at this
          rw [le_div_iff₀ hh] at this; push_cast at this; linarith
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        have hk'' : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk'
        rw [Nat.cast_one]
        calc (n : ℝ) - 1 - k ≤ -(h * t) := by linarith
          _ ≤ |h * t| := neg_le_abs _
    calc ∫ t in (a k)..(a (k + 1)), f t ≤ ∫ t in (a k)..(a (k + 1)), sk k * ‖D t‖ ^ 2 :=
          intervalIntegral.integral_mono_on hak (hfc.intervalIntegrable _ _)
            ((continuous_const.mul (hDc.norm.pow 2)).intervalIntegrable _ _) hw
      _ = sk k * ∫ t in (a k + c)..(a (k + 1) + c), ‖dp s g t‖ ^ 2 := by
          rw [intervalIntegral.integral_const_mul]
          exact congrArg (fun z : ℝ => sk k * z)
            (intervalIntegral.integral_comp_add_right (a := a k) (b := a (k + 1)) (fun t => ‖dp s g t‖ ^ 2) c)
      _ ≤ sk k * (KMS * ((a (k + 1) + c) - (a k + c) + N * Real.log (2 * N)) * q) :=
          mul_le_mul_of_nonneg_left (hMS N g _ _ (by linarith)).1 (by positivity)
      _ = sk k * B := by
          have width : a (k + 1) + c - (a k + c) = 1 / h := by
            dsimp only [a]
            push_cast
            ring
          rw [width, hBdef]
  have hsum : ∑ k ∈ Finset.range (n + n), sk k ≤ 4 := by
    rw [Finset.sum_range_add]
    have e1 : ∑ k ∈ Finset.range n, sk k = ∑ k ∈ Finset.range n, (((k : ℝ) + 1) ^ 2)⁻¹ := by
      rw [← Finset.sum_range_reflect (fun m : ℕ => (((m : ℝ) + 1) ^ 2)⁻¹) n]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [sk, d, ite_eq_right (show ¬ n ≤ k by omega)]
      ring_nf
    have e2 : ∑ k ∈ Finset.range n, sk (n + k) =
        ∑ k ∈ Finset.range n, (((k : ℝ) + 1) ^ 2)⁻¹ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [sk, d, ite_eq_left (show n ≤ n + k by omega), Nat.add_sub_cancel_left]
      ring_nf
    rw [e1, e2]
    linarith [sum_inv_succ_sq_le_two n]
  have hmid : ∫ t in Set.Icc (-T) T, f t ≤ 4 * B := by
    have ha0 : a 0 = -T := by simp only [a, hT]; push_cast; ring
    have ha2 : a (n + n) = T := by simp only [a, hT]; push_cast; ring
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← ha0, ← ha2, ← intervalIntegral.sum_integral_adjacent_intervals
        (fun k _ => hfc.intervalIntegrable _ _)]
    calc ∑ k ∈ Finset.range (n + n), ∫ t in (a k)..(a (k + 1)), f t
        ≤ ∑ k ∈ Finset.range (n + n), sk k * B := Finset.sum_le_sum fun k _ => hpiece k
      _ = (∑ k ∈ Finset.range (n + n), sk k) * B := by rw [Finset.sum_mul]
      _ ≤ 4 * B := mul_le_mul_of_nonneg_right hsum hB0
  have hfin : 2 * q / h ≤ 2 * (1 / h + N * Real.log (2 * N)) * q := by
    have : 2 * q / h = 2 * (1 / h) * q := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_right _ hq
    linarith
  calc (∫ t in Set.Icc (-T) T, f t) + ∫ t in (Set.Icc (-T) T)ᶜ, f t
      ≤ 4 * B + 2 * q / h := add_le_add hmid htail
    _ ≤ 4 * B + 2 * (1 / h + N * Real.log (2 * N)) * q := by linarith
    _ = (4 * KMS + 2) * (1 / h + N * Real.log (2 * N)) * q := by rw [hBdef]; ring
end Erdos821.P5Marked
end
end

section
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace Erdos821.P5Marked
open Blueprint.Analytic
def wj (j: ℕ) (h t: ℝ): ℝ := (1 + |h * t|) ^ (-(j: ℤ))
theorem wj_eq (j: ℕ) (h t: ℝ): wj j h t = ((1 + |h * t|) ^ j)⁻¹ := by
  unfold wj; rw [zpow_neg, zpow_natCast]
theorem wj_nonneg (j: ℕ) (h t: ℝ): 0 ≤ wj j h t := by rw [wj_eq]; positivity
theorem wj_le_one (j: ℕ) (h t: ℝ): wj j h t ≤ 1 := by
  rw [wj_eq]
  apply inv_le_one_of_one_le₀
  exact one_le_pow₀ (by linarith [abs_nonneg (h * t)])
theorem wj_le_shift {j: ℕ} (hj: 4 ≤ j) {h L c t: ℝ} (hh: 0 < h) (hL: 1 ≤ L)
    (hc : |c| ≤ L / h) (ht : L / h < |t|) :
    wj j h t ≤ ((1 + L) ^ (j - 4))⁻¹ * wt h (t + c) := by
  rw [wj_eq]; unfold wt
  have hht : L < |h * t| := by
    rw [abs_mul, abs_of_pos hh]
    rwa [div_lt_iff₀ hh, mul_comm] at ht
  have hhc : |h * c| ≤ L := by
    rw [abs_mul, abs_of_pos hh]
    rwa [le_div_iff₀ hh, mul_comm] at hc
  set u := 1 + |h * t| with hu
  have hu2 : 2 ≤ u := by linarith
  have hshift : 1 + |h * (t + c)| ≤ 2 * u := by
    have : |h * (t + c)| ≤ |h * t| + |h * c| := by rw [mul_add]; exact abs_add_le _ _
    linarith
  have hsplit : u ^ j = u ^ (j - 4) * u ^ 4 := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit, mul_inv]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · apply inv_anti₀ (by positivity)
    calc (1 + |h * (t + c)|) ^ 2 ≤ (2 * u) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hshift 2
      _ = 4 * u ^ 2 := by ring
      _ ≤ u ^ 4 := by
          have h4 : 4 ≤ u ^ 2 := by nlinarith
          nlinarith [sq_nonneg u]
theorem wj_integral_split {j: ℕ} (hj: 4 ≤ j) {h L c: ℝ} (hh: 0 < h) (hL: 1 ≤ L)
    (hc : |c| ≤ L / h) (F : ℝ → ℂ) (hF : Continuous F)
    (hFi : Integrable (fun s => wt h s * ‖F s‖ ^ 2)) :
    ∫ t, wj j h t * ‖F (t + c)‖ ^ 2 ≤
      (∫ s in (-(2 * L / h))..(2 * L / h), ‖F s‖ ^ 2) +
        ((1 + L) ^ (j - 4))⁻¹ * ∫ s, wt h s * ‖F s‖ ^ 2 := by
  have hLh : 0 ≤ L / h := by positivity
  set I := Set.Icc (-(L / h)) (L / h) with hI
  let g1 : ℝ → ℝ := I.indicator (fun t => ‖F (t + c)‖ ^ 2)
  let g2 : ℝ → ℝ := fun t => ((1 + L) ^ (j - 4))⁻¹ * (wt h (t + c) * ‖F (t + c)‖ ^ 2)
  have hFc : Continuous (fun t => ‖F (t + c)‖ ^ 2) := by fun_prop
  have hg1 : Integrable g1 := (hFc.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hg2 : Integrable g2 := (hFi.comp_add_right c).const_mul _
  have hpt : ∀ t, wj j h t * ‖F (t + c)‖ ^ 2 ≤ g1 t + g2 t := by
    intro t
    have hg1n : 0 ≤ g1 t := by
      simp only [g1, Set.indicator]; split_ifs <;> positivity
    have hg2n : 0 ≤ g2 t := by
      simp only [g2]; have := wt_nonneg h (t + c); positivity
    by_cases ht : |t| ≤ L / h
    · have hmem : t ∈ I := abs_le.mp ht
      have : g1 t = ‖F (t + c)‖ ^ 2 := Set.indicator_of_mem hmem _
      have hw := wj_le_one j h t
      have : wj j h t * ‖F (t + c)‖ ^ 2 ≤ ‖F (t + c)‖ ^ 2 := by
        have := sq_nonneg ‖F (t + c)‖
        nlinarith [wj_nonneg j h t]
      linarith
    · rw [not_le] at ht
      have hw := wj_le_shift hj hh hL hc ht
      have : wj j h t * ‖F (t + c)‖ ^ 2 ≤ g2 t := by
        simp only [g2]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hw (by positivity)
      linarith
  have hmono : ∫ t, wj j h t * ‖F (t + c)‖ ^ 2 ≤ ∫ t, (g1 t + g2 t) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun t =>
      mul_nonneg (wj_nonneg j h t) (by positivity)) (hg1.add hg2)
      (Filter.Eventually.of_forall hpt)
  rw [integral_add hg1 hg2] at hmono
  refine hmono.trans (add_le_add ?_ ?_)
  · simp only [g1]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_right (fun s => ‖F s‖ ^ 2) c]
    have hcabs := abs_le.mp hc
    have h2L : 2 * L / h = L / h + L / h := by ring
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    · exact Filter.Eventually.of_forall fun s => by positivity
    · exact (hF.norm.pow 2).intervalIntegrable _ _
  · simp only [g2]
    rw [integral_const_mul]
    apply le_of_eq
    congr 1
    exact integral_add_right_eq_self (fun s => wt h s * ‖F s‖ ^ 2) c
end Erdos821.P5Marked
end
end

section
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.P5Core
open Blueprint.Analytic
def MinorArcTask: Prop :=
  (Erdos821.Blueprint.Analytic.integer_bilinear_statement) →
  ∀ (C δ A : ℝ), 0 < C → 0 < δ → 0 < A →
    ∃ Carc K : ℝ, 0 < Carc ∧ 0 < K ∧
      ∀ᶠ x : ℝ in atTop,
        ∀ (U V θ : ℝ) (k : ℤ) (s t : Finset ℤ) (a b : ℤ → ℂ),
          Real.exp (L x ^ δ) ≤ U → Real.exp (L x ^ δ) ≤ V → U * V ≤ x ^ (2 : ℕ) →
          k ≠ 0 → |(k : ℝ)| ≤ L x ^ C →
          (∀ n ∈ s, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * U) →
          (∀ n ∈ t, V ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * V) →
          (∑ n ∈ s, ‖a n‖ ^ 2) ≤ L x ^ C / U →
          (∑ n ∈ t, ‖b n‖ ^ 2) ≤ L x ^ C / V →
          (∀ (r : ℕ) (u : ℤ), 1 ≤ r → (r : ℝ) ≤ L x ^ Carc →
            L x ^ Carc / (U * V) < |θ - (u : ℝ) / r|) →
          ‖∑ n ∈ s, ∑ v ∈ t, a n * b v * e (-(k : ℝ) * θ * n * v)‖ ≤ K * L x ^ (-A)
end Erdos821.P5Core
end
end

section
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.P5Minor
open Erdos821.Blueprint.Analytic
lemma exp_log_dominates (δ M: ℝ) (hδ: 0 < δ) :
    ∀ᶠ x : ℝ in atTop, L x ^ M ≤ Real.exp (L x ^ δ) := by
  have hL : Tendsto (fun x : ℝ => L x) atTop atTop := by
    simpa [L] using Real.tendsto_log_atTop
  have hY := (tendsto_rpow_atTop hδ).comp hL
  have hratio := (tendsto_exp_div_rpow_atTop (M / δ)).comp hY
  filter_upwards [hratio.eventually_ge_atTop 1, hL.eventually_gt_atTop 0] with x hx hpos
  have hpow : (L x ^ δ) ^ (M / δ) = L x ^ M := by
    calc
      (L x ^ δ) ^ (M / δ) = L x ^ (δ * (M / δ)) := by
        symm
        exact Real.rpow_mul hpos.le δ (M / δ)
      _ = L x ^ M := by congr 1; field_simp
  have hden : 0 < L x ^ M := Real.rpow_pos_of_pos hpos _
  change 1 ≤ Real.exp (L x ^ δ) / (L x ^ δ) ^ (M / δ) at hx
  rw [hpow] at hx
  simpa using (le_div_iff₀ hden).1 hx
lemma dirichlet_approximation (α Qarg: ℝ) (hQ: 1 ≤ Qarg) :
    ∃ u : ℤ, ∃ r : ℕ, ∃ β : ℝ,
      1 ≤ r ∧ (r : ℝ) ≤ Qarg ∧ Nat.Coprime u.natAbs r ∧
        α = (u : ℝ) / r + β ∧ |β| ≤ (r : ℝ) ^ (-2 : ℤ) ∧
        |β| ≤ 1 / Qarg := by
  have hQarg : 0 ≤ Qarg := by linarith
  let Q : ℕ := ⌊Qarg⌋₊
  have hQpos : 0 < Q := by
    have hQone : 1 ≤ Q := by
      dsimp [Q]
      exact (Nat.one_le_floor_iff Qarg).2 hQ
    omega
  obtain ⟨q, happrox, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQpos
  let u : ℤ := q.num
  let r : ℕ := q.den
  let β : ℝ := α - (q : ℝ)
  have hrpos : 0 < r := by exact Rat.pos q
  have hrone : 1 ≤ r := by omega
  have hrarg : (r : ℝ) ≤ Qarg := by
    calc
      (r : ℝ) ≤ Q := by exact_mod_cast hden
      _ ≤ Qarg := by
        dsimp [Q]
        exact Nat.floor_le hQarg
  have hrep : (q : ℝ) = (u : ℝ) / r := by
    dsimp [u, r]
    exact Rat.cast_def q
  have heq : α = (u : ℝ) / r + β := by
    rw [← hrep]
    dsimp [β]
    ring
  have happrox' : |β| ≤ 1 / (((Q : ℝ) + 1) * (r : ℝ)) := by
    dsimp [β]
    simpa [Q, r, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using happrox
  have hdenom : (r : ℝ) * (r : ℝ) ≤ ((Q : ℝ) + 1) * (r : ℝ) := by
    exact mul_le_mul_of_nonneg_right (by
      have : (r : ℝ) ≤ Q := by exact_mod_cast hden
      linarith) (by positivity)
  have hrecip : 1 / (((Q : ℝ) + 1) * (r : ℝ)) ≤
      1 / ((r : ℝ) * (r : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) hdenom
  have hbeta : |β| ≤ (r : ℝ) ^ (-2 : ℤ) := by
    have hz : (r : ℝ) ^ (-2 : ℤ) = 1 / ((r : ℝ) * (r : ℝ)) := by
      rw [zpow_neg, zpow_ofNat, pow_two]
      simp [div_eq_mul_inv]
    rw [hz]
    exact happrox'.trans hrecip
  have happroxQ : |β| ≤ 1 / ((Q : ℝ) + 1) := by
    exact happrox'.trans (one_div_le_one_div_of_le (by positivity) (by
      have hrR : 1 ≤ (r : ℝ) := by exact_mod_cast hrone
      nlinarith))
  have hQlt : Qarg < (Q : ℝ) + 1 := by
    dsimp [Q]
    exact Nat.lt_floor_add_one Qarg
  have hsmall : |β| ≤ 1 / Qarg := by
    exact happroxQ.trans (one_div_lt_one_div_of_lt (by linarith) hQlt).le
  refine ⟨u, r, β, hrone, hrarg, ?_, heq, hbeta, hsmall⟩
  simpa [u, r] using q.reduced
lemma scaled_fraction (k u: ℤ) (r: ℕ) (hk: k ≠ 0) (hr: 0 < r) :
    ((-(u * k.sign) : ℤ) : ℝ) / ((r * k.natAbs : ℕ) : ℝ) =
      -((u : ℝ) / (r : ℝ)) / (k : ℝ) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have hsignZ : k.sign * k = (k.natAbs : ℤ) := Int.sign_mul_self_eq_natAbs k
  have hsign : (k.sign : ℝ) * (k : ℝ) = (k.natAbs : ℝ) := by
    calc
      (k.sign : ℝ) * (k : ℝ) = ((k.sign * k : ℤ) : ℝ) := by norm_cast
      _ = ((k.natAbs : ℤ) : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) hsignZ
      _ = (k.natAbs : ℝ) := by simp
  have hmul := congrArg (fun z : ℝ => -(u : ℝ) * z) hsign
  push_cast
  field_simp [hkR, hrR]
  ring_nf at hmul ⊢
  linarith
lemma large_denominator_of_minor_arc
    (C Cp Carc L H θ : ℝ) (k u : ℤ) (r : ℕ) (β : ℝ)
    (hL : 1 ≤ L) (hLpos : 0 < L) (hC : 0 ≤ C)
    (hCarc : C + Cp ≤ Carc) (hH : 0 < H)
    (hk : k ≠ 0) (hkbound : |(k : ℝ)| ≤ L ^ C)
    (hr : 1 ≤ r)
    (hphase : -(k : ℝ) * θ = (u : ℝ) / (r : ℝ) + β)
    (hbeta : |β| ≤ L ^ Cp / H)
    (harc : ∀ (q : ℕ) (v : ℤ), 1 ≤ q → (q : ℝ) ≤ L ^ Carc →
      L ^ Carc / H < |θ - (v : ℝ) / (q : ℝ)|) :
    L ^ Cp < (r : ℝ) := by
  by_contra hnot
  have hrsmall : (r : ℝ) ≤ L ^ Cp := le_of_not_gt hnot
  let d : ℕ := r * k.natAbs
  let v : ℤ := -(u * k.sign)
  have hkabsNat : 1 ≤ k.natAbs := by
    have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
    omega
  have hdpos : 1 ≤ d := by
    dsimp [d]
    nlinarith [hr, hkabsNat]
  have hkabs : (k.natAbs : ℝ) = |(k : ℝ)| := by
    simp
  have hdbound : (d : ℝ) ≤ L ^ Carc := by
    have hkabsbound : (k.natAbs : ℝ) ≤ L ^ C := by simpa [hkabs] using hkbound
    have hprod : (r : ℝ) * (k.natAbs : ℝ) ≤ L ^ Cp * L ^ C :=
      mul_le_mul hrsmall hkabsbound (by positivity) (by positivity)
    have hpow : L ^ Cp * L ^ C = L ^ (Cp + C) := by
      rw [Real.rpow_add hLpos Cp C]
    have hexp : Cp + C ≤ Carc := by linarith
    have hmono : L ^ (Cp + C) ≤ L ^ Carc :=
      Real.rpow_le_rpow_of_exponent_le hL hexp
    calc
      (d : ℝ) = (r : ℝ) * (k.natAbs : ℝ) := by simp [d, Nat.cast_mul]
      _ ≤ L ^ Cp * L ^ C := hprod
      _ = L ^ (Cp + C) := hpow
      _ ≤ L ^ Carc := hmono
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hcenter : (v : ℝ) / (d : ℝ) =
      -((u : ℝ) / (r : ℝ)) / (k : ℝ) := by
    dsimp [v, d]
    exact scaled_fraction k u r hk (by omega)
  have hlin : (k : ℝ) * θ + (u : ℝ) / (r : ℝ) = -β := by
    linarith [hphase]
  have htheta : θ + ((u : ℝ) / (r : ℝ)) / (k : ℝ) = -β / (k : ℝ) := by
    calc
      θ + ((u : ℝ) / (r : ℝ)) / (k : ℝ) =
          ((k : ℝ) * θ + (u : ℝ) / (r : ℝ)) / (k : ℝ) := by
            field_simp [hkR]
      _ = -β / (k : ℝ) := by rw [hlin]
  have hdist : |θ - (v : ℝ) / (d : ℝ)| = |β| / |(k : ℝ)| := by
    calc
      |θ - (v : ℝ) / (d : ℝ)| = |θ + ((u : ℝ) / (r : ℝ)) / (k : ℝ)| := by
        rw [hcenter]
        congr 1; ring
      _ = |-β / (k : ℝ)| := by rw [← htheta]
      _ = |β| / |(k : ℝ)| := by simp [abs_div]
  have hkabsone : 1 ≤ |(k : ℝ)| := by
    have hnat : 1 ≤ k.natAbs := hkabsNat
    rw [← hkabs]
    exact_mod_cast hnat
  have hbetaDiv : |β| / |(k : ℝ)| ≤ |β| := by
    apply (div_le_iff₀ (abs_pos.mpr hkR)).2
    calc
      |β| = |β| * 1 := by ring
      _ ≤ |β| * |(k : ℝ)| :=
        mul_le_mul_of_nonneg_left hkabsone (abs_nonneg β)
  have hdistSmall : |θ - (v : ℝ) / (d : ℝ)| ≤ L ^ Cp / H :=
    (hdist ▸ hbetaDiv).trans hbeta
  have hpowArc : L ^ Cp ≤ L ^ Carc :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hthreshold : L ^ Cp / H ≤ L ^ Carc / H :=
    div_le_div_of_nonneg_right hpowArc (le_of_lt hH)
  have hArc := harc d v hdpos hdbound
  linarith
lemma bilinear_factor_bound
    (C A L U V r ell : ℝ)
    (hL : 9 ≤ L) (hLpos : 0 < L) (hC : 0 < C) (hA : 0 < A)
    (hU : L ^ (2 * C + 2 * A + 10) ≤ U)
    (hV : L ^ (2 * C + 2 * A + 10) ≤ V)
    (hrlo : L ^ (4 * C + 4 * A + 20) < r)
    (hrhi : r ≤ U * V / L ^ (4 * C + 4 * A + 20))
    (hell : 0 ≤ ell) (hellhi : ell ≤ 3 * L) :
    (L ^ C / U) * (L ^ C / V) *
      (U + (1 + V / r) * (U + r * ell)) ≤ L ^ (-2 * A) := by
  let m : ℝ := 2 * C + 2 * A
  let Cp : ℝ := 4 * C + 4 * A + 20
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hCpEq : Cp = 2 * m + 20 := by dsimp [Cp, m]; ring
  have hUEq : 2 * C + 2 * A + 10 = m + 10 := by dsimp [m]
  have hVpowpos : 0 < L ^ (m + 10) := Real.rpow_pos_of_pos hLpos _
  have hUpowle : L ^ (m + 10) ≤ U := by simpa [← hUEq] using hU
  have hVpowle : L ^ (m + 10) ≤ V := by simpa [← hUEq] using hV
  have hUpos : 0 < U := lt_of_lt_of_le hVpowpos hUpowle
  have hVpos : 0 < V := lt_of_lt_of_le hVpowpos hVpowle
  have hCpPos : 0 < Cp := by dsimp [Cp]; positivity
  have hRpowpos : 0 < L ^ Cp := Real.rpow_pos_of_pos hLpos Cp
  have hRpowone : 1 ≤ L ^ Cp := by
    apply Real.one_le_rpow (by linarith) (by linarith)
  have hrpos : 0 < r := lt_trans hRpowpos hrlo
  have hHpos : 0 < U * V := mul_pos hUpos hVpos
  have hHbound : 0 < U * V / L ^ Cp := div_pos hHpos hRpowpos
  have hm9leCp : m + 9 ≤ Cp := by rw [hCpEq]; linarith [hm]
  have hm10leCp : m + 10 ≤ Cp := by rw [hCpEq]; linarith [hm]
  have hpowm9 : L ^ (m + 9) ≤ L ^ Cp :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hm9leCp
  have hpowm10 : L ^ (m + 10) ≤ L ^ Cp :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hm10leCp
  have hpow9le10 : L ^ (m + 9) ≤ L ^ (m + 10) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hInvUstrong : 1 / U ≤ 1 / L ^ (m + 10) :=
    one_div_le_one_div_of_le hVpowpos hUpowle
  have hInvVstrong : 1 / V ≤ 1 / L ^ (m + 10) :=
    one_div_le_one_div_of_le hVpowpos hVpowle
  have hInvU : 1 / U ≤ 1 / L ^ (m + 9) :=
    hInvUstrong.trans (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLpos _)
      hpow9le10)
  have hInvV : 1 / V ≤ 1 / L ^ (m + 9) :=
    hInvVstrong.trans (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLpos _)
      hpow9le10)
  have hInvR : 1 / r ≤ 1 / L ^ (m + 9) := by
    have hpowr : L ^ Cp ≤ r := hrlo.le
    exact (one_div_le_one_div_of_le hRpowpos hpowr).trans
      (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLpos _) hpowm9)
  have hRdiv : r / (U * V) ≤ 1 / L ^ Cp := by
    apply (div_le_iff₀ hHpos).2
    calc
      r ≤ U * V / L ^ Cp := hrhi
      _ = (1 / L ^ Cp) * (U * V) := by ring
  have hcross : r * ell / (U * V) ≤ ell / L ^ Cp := by
    calc
      r * ell / (U * V) = (r / (U * V)) * ell := by ring
      _ ≤ (1 / L ^ Cp) * ell :=
        mul_le_mul_of_nonneg_right hRdiv hell
      _ = ell / L ^ Cp := by ring
  have hcross' : r * ell / (U * V) ≤ 3 / L ^ (m + 9) := by
    have hInvCp : 1 / L ^ Cp ≤ 1 / L ^ (m + 10) :=
      one_div_le_one_div_of_le hVpowpos hpowm10
    calc
      r * ell / (U * V) ≤ ell / L ^ Cp := hcross
      _ ≤ (3 * L) / L ^ Cp :=
        div_le_div_of_nonneg_right hellhi (le_of_lt hRpowpos)
      _ = (3 * L) * (1 / L ^ Cp) := by ring
      _ ≤ (3 * L) * (1 / L ^ (m + 10)) :=
        mul_le_mul_of_nonneg_left hInvCp (by positivity)
      _ = (3 * L) / L ^ (m + 10) := by ring
      _ = 3 / L ^ (m + 9) := by
        have hpow : L ^ (m + 10) = L ^ (m + 9) * L := by
          calc
            L ^ (m + 10) = L ^ ((m + 9) + 1) := by congr 1; ring
            _ = L ^ (m + 9) * L ^ (1 : ℝ) := Real.rpow_add hLpos _ _
            _ = L ^ (m + 9) * L := by rw [Real.rpow_one]
        rw [hpow]
        field_simp
  have hlogterm : ell / U ≤ 3 / L ^ (m + 9) := by
    calc
      ell / U = ell * (1 / U) := by ring
      _ ≤ (3 * L) * (1 / U) :=
        mul_le_mul_of_nonneg_right hellhi (by positivity)
      _ ≤ (3 * L) * (1 / L ^ (m + 10)) :=
        mul_le_mul_of_nonneg_left hInvUstrong (by positivity)
      _ = 3 / L ^ (m + 9) := by
        have hpow : L ^ (m + 10) = L ^ (m + 9) * L := by
          calc
            L ^ (m + 10) = L ^ ((m + 9) + 1) := by congr 1; ring
            _ = L ^ (m + 9) * L ^ (1 : ℝ) := Real.rpow_add hLpos _ _
            _ = L ^ (m + 9) * L := by rw [Real.rpow_one]
        rw [div_eq_mul_inv]
        rw [hpow]
        field_simp
  let B : ℝ := 2 / V + 1 / r + ell / U + r * ell / (U * V)
  have hB : B ≤ 9 / L ^ (m + 9) := by
    dsimp [B]
    have h1 : 2 / V ≤ 2 / L ^ (m + 9) := by
      calc
        2 / V = 2 * (1 / V) := by ring
        _ ≤ 2 * (1 / L ^ (m + 9)) :=
          mul_le_mul_of_nonneg_left hInvV (by norm_num)
        _ = 2 / L ^ (m + 9) := by ring
    have h2 : 1 / r ≤ 1 / L ^ (m + 9) := hInvR
    calc
      2 / V + 1 / r + ell / U + r * ell / (U * V) ≤
          2 / L ^ (m + 9) + 1 / L ^ (m + 9) +
            3 / L ^ (m + 9) + 3 / L ^ (m + 9) := add_le_add (add_le_add (add_le_add h1 h2) hlogterm) hcross'
      _ = 9 / L ^ (m + 9) := by ring
  have hL9 : 9 ≤ L ^ (9 : ℝ) := by
    have hpow : L = L ^ (1 : ℝ) := by rw [Real.rpow_one]
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L)
      (by norm_num : (1 : ℝ) ≤ 9)
    rw [← hpow] at h
    linarith
  have hBgoal : B ≤ 1 / L ^ m := by
    have hrecip : 9 / L ^ (9 : ℝ) ≤ 1 := by
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hLpos _)).2
      nlinarith [hL9]
    calc
      B ≤ 9 / L ^ (m + 9) := hB
      _ = (1 / L ^ m) * (9 / L ^ (9 : ℝ)) := by
        rw [Real.rpow_add hLpos m 9]
        field_simp
      _ ≤ (1 / L ^ m) * 1 :=
        mul_le_mul_of_nonneg_left hrecip (by positivity)
      _ = 1 / L ^ m := by ring
  have hpowC : L ^ C * L ^ C = L ^ (2 * C) := by
    calc
      L ^ C * L ^ C = L ^ (C + C) := (Real.rpow_add hLpos C C).symm
      _ = L ^ (2 * C) := by congr 1; ring
  have hfactor :
      (L ^ C / U) * (L ^ C / V) *
        (U + (1 + V / r) * (U + r * ell)) =
          L ^ (2 * C) * B := by
    calc
      (L ^ C / U) * (L ^ C / V) *
          (U + (1 + V / r) * (U + r * ell)) =
          (L ^ C * L ^ C) *
            (2 / V + 1 / r + ell / U + r * ell / (U * V)) := by
              field_simp [ne_of_gt hUpos, ne_of_gt hVpos, ne_of_gt hrpos]
              ring
      _ = L ^ (2 * C) * B := by rw [hpowC]
  have hpowm : L ^ m = L ^ (2 * C) * L ^ (2 * A) := by
    rw [show m = 2 * C + 2 * A by rfl, Real.rpow_add hLpos]
  have hlast : L ^ (2 * C) * (1 / L ^ m) = L ^ (-2 * A) := by
    rw [hpowm]
    rw [show -2 * A = -(2 * A) by ring]
    rw [Real.rpow_neg (le_of_lt hLpos) (2 * A)]
    field_simp
  calc
    (L ^ C / U) * (L ^ C / V) *
        (U + (1 + V / r) * (U + r * ell)) = L ^ (2 * C) * B := hfactor
    _ ≤ L ^ (2 * C) * (1 / L ^ m) :=
      mul_le_mul_of_nonneg_left hBgoal (by positivity)
    _ = L ^ (-2 * A) := hlast
end Erdos821.P5Minor
namespace Erdos821.P5Core
open Erdos821.Blueprint.Analytic
theorem minorArcTask_proof: MinorArcTask := by
  intro hbil C δ A hC hδ hA
  obtain ⟨K₀, hK₀, hbil⟩ := hbil 2 (by norm_num)
  let Cp : ℝ := 4 * C + 4 * A + 20
  let Carc : ℝ := C + Cp + 1
  have hCpPos : 0 < Cp := by dsimp [Cp]; positivity
  have hCarcPos : 0 < Carc := by dsimp [Carc]; positivity
  have hCpHalf : Cp / 2 = 2 * C + 2 * A + 10 := by dsimp [Cp]; ring
  have hExpAbsorb := Erdos821.P5Minor.exp_log_dominates δ (Cp / 2) hδ
  have hXevent : ∀ᶠ x : ℝ in atTop, Real.exp 9 ≤ x :=
    Filter.eventually_ge_atTop (Real.exp 9)
  refine ⟨Carc, K₀, hCarcPos, hK₀, ?_⟩
  filter_upwards [hExpAbsorb, hXevent] with x hExp hx
  intro U V θ k s t a b hUexp hVexp hUV hk hkbound hs ht hsa hsb harc
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 9) hx
  have hL : 9 ≤ L x := by
    have hlog := Real.log_le_log (Real.exp_pos 9) hx
    simpa [L, Real.log_exp] using hlog
  have hLpos : 0 < L x := by linarith
  have hLone : 1 ≤ L x := by linarith
  have hCpNonneg : 0 ≤ Cp := le_of_lt hCpPos
  have hLpPos : 0 < L x ^ Cp := Real.rpow_pos_of_pos hLpos Cp
  have hLpOne : 1 ≤ L x ^ Cp := Real.one_le_rpow hLone hCpNonneg
  have hPowHalf : L x ^ (2 * C + 2 * A + 10) ≤
      Real.exp (L x ^ δ) := by
    simpa [hCpHalf] using hExp
  have hUlow : L x ^ (2 * C + 2 * A + 10) ≤ U :=
    hPowHalf.trans hUexp
  have hVlow : L x ^ (2 * C + 2 * A + 10) ≤ V :=
    hPowHalf.trans hVexp
  have hLδone : 1 ≤ L x ^ δ := Real.one_le_rpow hLone hδ.le
  have hexpOne : 1 ≤ Real.exp (L x ^ δ) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hUone : 1 ≤ U := hexpOne.trans hUexp
  have hVone : 1 ≤ V := hexpOne.trans hVexp
  have hUpos : 0 < U := lt_of_lt_of_le (by norm_num) hUone
  have hVpos : 0 < V := lt_of_lt_of_le (by norm_num) hVone
  let H : ℝ := U * V
  have hHpos : 0 < H := by dsimp [H]; exact mul_pos hUpos hVpos
  have hPowSplit : L x ^ Cp =
      L x ^ (Cp / 2) * L x ^ (Cp / 2) := by
    calc
      L x ^ Cp = L x ^ (Cp / 2 + Cp / 2) := by congr 1; ring
      _ = L x ^ (Cp / 2) * L x ^ (Cp / 2) :=
        Real.rpow_add hLpos _ _
  have hProductLow : L x ^ Cp ≤ H := by
    calc
      L x ^ Cp = L x ^ (Cp / 2) * L x ^ (Cp / 2) := hPowSplit
      _ ≤ U * V := by
        apply mul_le_mul
        · simpa [hCpHalf] using hUlow
        · simpa [hCpHalf] using hVlow
        · positivity
        · positivity
      _ = H := by rfl
  have hArgOne : 1 ≤ H / (L x ^ Cp) := by
    apply (le_div_iff₀ hLpPos).2
    simpa using hProductLow
  let α : ℝ := -(k : ℝ) * θ
  obtain ⟨u, r, β, hrone, hrarg, hcoprime, hphase, hbeta, hbetaSmall⟩ :=
    Erdos821.P5Minor.dirichlet_approximation α (H / (L x ^ Cp)) hArgOne
  have hbetaArc : |β| ≤ L x ^ Cp / H := by
    calc
      |β| ≤ 1 / (H / L x ^ Cp) := hbetaSmall
      _ = L x ^ Cp / H := by field_simp [ne_of_gt hHpos, ne_of_gt hLpPos]
  have hCarcBound : C + Cp ≤ Carc := by dsimp [Carc]; linarith
  have hlarge : L x ^ Cp < (r : ℝ) :=
    Erdos821.P5Minor.large_denominator_of_minor_arc
      C Cp Carc (L x) H θ k u r β hLone hLpos hC.le
      hCarcBound hHpos hk hkbound hrone hphase hbetaArc harc
  let ell : ℝ := Real.log (2 * (r : ℝ))
  have hrRealOne : 1 ≤ (r : ℝ) := by exact_mod_cast hrone
  have hellNonneg : 0 ≤ ell := by
    dsimp [ell]
    apply Real.log_nonneg
    nlinarith
  have hrleH : (r : ℝ) ≤ H := by
    have hdiv : H / L x ^ Cp ≤ H := by
      apply (div_le_iff₀ hLpPos).2
      calc
        H = 1 * H := by ring
        _ ≤ L x ^ Cp * H :=
          mul_le_mul_of_nonneg_right hLpOne hHpos.le
        _ = H * L x ^ Cp := by ring
    exact hrarg.trans hdiv
  have hrleXsq : (r : ℝ) ≤ x ^ (2 : ℕ) := by
    calc
      (r : ℝ) ≤ H := hrleH
      _ = U * V := by rfl
      _ ≤ x ^ (2 : ℕ) := hUV
  have hLogArgLe : 2 * (r : ℝ) ≤ 2 * x ^ 2 := by nlinarith
  have hLogMono : Real.log (2 * (r : ℝ)) ≤ Real.log (2 * x ^ 2) :=
    Real.log_le_log (by nlinarith [hrRealOne]) hLogArgLe
  have hLogExpand : Real.log (2 * x ^ 2) = Real.log 2 + 2 * L x := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hxpos.ne'), Real.log_pow]
    simp [L]
  have hLogTwo : Real.log 2 ≤ 1 := by
    calc
      Real.log 2 ≤ (2 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
      _ = 1 := by norm_num
  have hellBound : ell ≤ 3 * L x := by
    dsimp [ell]
    rw [hLogExpand] at hLogMono
    linarith
  have hFactor :=
    Erdos821.P5Minor.bilinear_factor_bound C A (L x) U V (r : ℝ) ell
      hL hLpos hC hA hUlow hVlow (by simpa [Cp] using hlarge)
      (by simpa [H, Cp] using hrarg) hellNonneg hellBound
  have hIntervals : ∀ n ∈ s,
      U ≤ (n : ℝ) ∧ (n : ℝ) ≤ U + (2 : ℝ) * U := by
    intro n hn
    rcases hs n hn with ⟨hnlo, hnhi⟩
    exact ⟨hnlo, by linarith [hUpos]⟩
  have hIntervals' : ∀ n ∈ t,
      V ≤ (n : ℝ) ∧ (n : ℝ) ≤ V + (2 : ℝ) * V := by
    intro n hn
    rcases ht n hn with ⟨hnlo, hnhi⟩
    exact ⟨hnlo, by linarith [hVpos]⟩
  have hBilinear :=
    hbil U V U V α β u r s t a b hUone hVone hrone hcoprime hphase hbeta
      hIntervals hIntervals'
  have hsa0 : 0 ≤ (∑ n ∈ s, ‖a n‖ ^ 2) := by
    apply Finset.sum_nonneg
    intro n hn
    positivity
  have hsb0 : 0 ≤ (∑ n ∈ t, ‖b n‖ ^ 2) := by
    apply Finset.sum_nonneg
    intro n hn
    positivity
  let S : ℝ := U + (1 + V / (r : ℝ)) * (U + (r : ℝ) * ell)
  have hSnonneg : 0 ≤ S := by
    dsimp [S]
    positivity
  let T : ℝ :=
    Real.sqrt (∑ n ∈ s, ‖a n‖ ^ 2) *
      Real.sqrt (∑ n ∈ t, ‖b n‖ ^ 2) * Real.sqrt S
  have hTnonneg : 0 ≤ T := by positivity [T]
  have hTargetNonneg : 0 ≤ (L x) ^ (-A) :=
    Real.rpow_nonneg (le_of_lt hLpos) _
  have hTargetSq : (L x ^ (-A)) ^ 2 = (L x) ^ (-2 * A) := by
    rw [pow_two]
    calc
      L x ^ (-A) * L x ^ (-A) = L x ^ ((-A) + (-A)) :=
        (Real.rpow_add hLpos (-A) (-A)).symm
      _ = L x ^ (-2 * A) := by congr 1; ring
  have hTle : T ≤ (L x) ^ (-A) := by
    apply (sq_le_sq₀ hTnonneg hTargetNonneg).1
    have hTidentity : T ^ 2 =
        (∑ n ∈ s, ‖a n‖ ^ 2) * (∑ n ∈ t, ‖b n‖ ^ 2) * S := by
      dsimp [T]
      rw [show (Real.sqrt (∑ n ∈ s, ‖a n‖ ^ 2) *
          Real.sqrt (∑ n ∈ t, ‖b n‖ ^ 2) * Real.sqrt S) ^ 2 =
          (Real.sqrt (∑ n ∈ s, ‖a n‖ ^ 2)) ^ 2 *
            (Real.sqrt (∑ n ∈ t, ‖b n‖ ^ 2)) ^ 2 * (Real.sqrt S) ^ 2 by ring,
        Real.sq_sqrt hsa0, Real.sq_sqrt hsb0, Real.sq_sqrt hSnonneg]
    calc
      T ^ 2 = (∑ n ∈ s, ‖a n‖ ^ 2) *
          (∑ n ∈ t, ‖b n‖ ^ 2) * S := hTidentity
      _ ≤ (L x ^ C / U) * (L x ^ C / V) * S := by
        apply mul_le_mul_of_nonneg_right
        exact mul_le_mul hsa hsb hsb0 (by positivity)
        exact hSnonneg
      _ ≤ (L x) ^ (-2 * A) := hFactor
      _ = (L x ^ (-A)) ^ 2 := hTargetSq.symm
  calc
    ‖∑ n ∈ s, ∑ v ∈ t, a n * b v * e (α * n * v)‖ ≤ K₀ * T := by
      simpa [T, mul_assoc] using hBilinear
    _ ≤ K₀ * (L x) ^ (-A) :=
      mul_le_mul_of_nonneg_left hTle hK₀.le
end Erdos821.P5Core
example : Erdos821.P5Core.MinorArcTask :=
  @Erdos821.P5Core.minorArcTask_proof
end
end

section
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.P5Core
open Blueprint.Analytic
theorem occupied_finite (s: Finset ℕ) (b: ℕ → ℂ) (threshold Tmax: ℝ) :
    (occupied s b threshold Tmax).Finite := by
  apply (Set.finite_Icc (⌈-Tmax - 1⌉ : ℤ) ⌊Tmax⌋).subset
  intro j hj
  obtain ⟨t, hjt, htj, ht, _⟩ := hj
  have ht' := abs_le.mp ht
  constructor
  · apply Int.ceil_le.mpr
    linarith
  · apply Int.le_floor.mpr
    linarith
theorem occupied_witnesses (s: Finset ℕ) (b: ℕ → ℂ) (threshold Tmax: ℝ) :
    ∃ t : ℤ → ℝ, ∀ j ∈ occupied s b threshold Tmax,
      (j : ℝ) ≤ t j ∧ t j ≤ (j : ℝ) + 1 ∧ |t j| ≤ Tmax ∧
      threshold < ‖primePolynomial s b (t j)‖ := by
  classical
  choose t ht using fun j : occupied s b threshold Tmax => j.property
  refine ⟨fun j => if h : j ∈ occupied s b threshold Tmax then t ⟨j, h⟩ else 0, ?_⟩
  intro j hj
  simpa only [dite_eq_left hj] using ht ⟨j, hj⟩
theorem cell_times_separated (t: ℤ → ℝ) (j k: ℤ)
    (hj : (j : ℝ) ≤ t j ∧ t j ≤ (j : ℝ) + 1)
    (hk : (k : ℝ) ≤ t k ∧ t k ≤ (k : ℝ) + 1)
    (hne : j ≠ k) (hmod : j % 3 = k % 3) :
    1 ≤ |t j - t k| := by
  have hgap : j + 3 ≤ k ∨ k + 3 ≤ j := by omega
  rcases hgap with hgap | hgap
  · have hgap' : (j : ℝ) + 3 ≤ k := by exact_mod_cast hgap
    have h : t j - t k ≤ -1 := by linarith
    exact (le_abs_self (-(t j - t k))).trans' (by linarith) |>.trans_eq (abs_neg _)
  · have hgap' : (k : ℝ) + 3 ≤ j := by exact_mod_cast hgap
    exact (le_abs_self (t j - t k)).trans' (by linarith)
end Erdos821.P5Core
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.P5Core
open Blueprint.Analytic
def tupleProduct {s: Finset ℕ} {j: ℕ} (z: Fin j → ↥s): ℕ :=
  ∏ i, (z i).val
def primePowerCoefficient (s: Finset ℕ) (b: ℕ → ℂ) (j n: ℕ): ℂ :=
  ∑ z : Fin j → ↥s, if tupleProduct z = n then
    ∏ i, b (z i).val / ((z i).val : ℂ) else 0
theorem tupleProduct_pos {s: Finset ℕ} {j: ℕ} (z: Fin j → ↥s)
    (hprime : ∀ p ∈ s, p.Prime) : 0 < tupleProduct z := by
  exact Finset.prod_pos (fun i _ => (hprime _ (z i).property).pos)
theorem tupleProduct_le {s: Finset ℕ} {j: ℕ} (z: Fin j → ↥s) :
    tupleProduct z ≤ (s.sup id) ^ j := by
  calc
    tupleProduct z ≤ ∏ _i : Fin j, s.sup id :=
      Finset.prod_le_prod (fun i _ => Finset.le_sup (f := id) (z i).property)
    _ = _ := by simp
theorem prime_polynomial_power (s: Finset ℕ) (b: ℕ → ℂ) (j: ℕ)
    (hprime : ∀ p ∈ s, p.Prime) (t : ℝ) :
    dp (Finset.Icc 1 ((s.sup id) ^ j)) (primePowerCoefficient s b j) t =
      (primePolynomial s b t) ^ j := by
  classical
  let w := fun z : Fin j → ↥s => ∏ i, b (z i).val / ((z i).val : ℂ)
  have hsupport (z : Fin j → ↥s) : tupleProduct z ∈ Finset.Icc 1 ((s.sup id) ^ j) :=
    Finset.mem_Icc.mpr ⟨tupleProduct_pos z hprime, tupleProduct_le z⟩
  have hfiber (n : ℕ) : primePowerCoefficient s b j n * mellin n t =
      ∑ z ∈ (Finset.univ : Finset (Fin j → ↥s)).filter
        (fun z => tupleProduct z = n), w z * mellin (tupleProduct z) t := by
    rw [primePowerCoefficient, Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : tupleProduct z = n
    · simp only [h, ite_true]
      rfl
    · simp only [h, ite_false, zero_mul]
  have hmellin (z : Fin j → ↥s) :
      mellin (tupleProduct z) t = ∏ i, mellin (z i).val t := by
    rw [tupleProduct, Nat.cast_prod]
    exact mellin_prod _ _ t (fun i _ => by exact_mod_cast (hprime _ (z i).property).pos)
  calc
    _ = ∑ n ∈ Finset.Icc 1 ((s.sup id) ^ j),
        ∑ z ∈ (Finset.univ : Finset (Fin j → ↥s)).filter
          (fun z => tupleProduct z = n), w z * mellin (tupleProduct z) t := by
      unfold dp
      exact Finset.sum_congr rfl (fun n _ => hfiber n)
    _ = ∑ z : Fin j → ↥s, w z * mellin (tupleProduct z) t :=
      Finset.sum_fiberwise_of_maps_to (fun z _ => hsupport z) _
    _ = (∑ p : ↥s, b p.val / (p.val : ℂ) * mellin p.val t) ^ j := by
      simp_rw [hmellin, w, ← Finset.prod_mul_distrib]
      exact (Fintype.sum_pow
        (fun p : ↥s => b p.val / (p.val : ℂ) * mellin p.val t) j).symm
    _ = _ := by
      congr 1
      exact (Finset.sum_subtype s (by simp)
        (fun p => b p / (p : ℂ) * mellin p t)).symm
theorem prime_product_fiber_card (s: Finset ℕ) (j n: ℕ)
    (hprime : ∀ p ∈ s, p.Prime) :
    ((Finset.univ : Finset (Fin j → ↥s)).filter
      (fun z => tupleProduct z = n)).card ≤ Nat.factorial j := by
  classical
  let fiber := (Finset.univ : Finset (Fin j → ↥s)).filter (fun z => tupleProduct z = n)
  by_cases h : fiber.Nonempty
  · obtain ⟨z₀, hz₀⟩ := h
    let listOf := fun z : Fin j → ↥s => List.ofFn (fun i => (z i).val)
    have h₀ : tupleProduct z₀ = n := (Finset.mem_filter.mp hz₀).2
    have hcard : fiber.card ≤ (listOf z₀).permutations.toFinset.card := by
      apply Finset.card_le_card_of_injOn listOf
      · intro z hz
        apply List.mem_toFinset.mpr
        apply List.mem_permutations.mpr
        apply perm_of_prod_eq_prod
        · simpa [listOf, List.prod_ofFn, tupleProduct] using
            ((Finset.mem_filter.mp hz).2.trans h₀.symm)
        · intro p hp
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
          exact (hprime _ (z i).property).prime
        · intro p hp
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
          exact (hprime _ (z₀ i).property).prime
      · intro z _ w _ hzw
        have hv := List.ofFn_injective hzw
        funext i
        exact Subtype.ext (congrFun hv i)
    exact hcard.trans (by simpa only [listOf, List.length_permutations, List.length_ofFn] using
      (listOf z₀).permutations.toFinset_card_le)
  · have : fiber = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [fiber, this]
theorem norm_sum_sq_le_card_mul_sum {ι: Type*} (s: Finset ι) (f: ι → ℂ) :
    ‖∑ n ∈ s, f n‖ ^ 2 ≤ (s.card : ℝ) * ∑ n ∈ s, ‖f n‖ ^ 2 := by
  calc
    ‖∑ n ∈ s, f n‖ ^ 2 ≤ (∑ n ∈ s, ‖f n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := sq_sum_le_card_mul_sum_sq
theorem prime_polynomial_moment (s: Finset ℕ) (b: ℕ → ℂ) (j: ℕ)
    (hprime : ∀ p ∈ s, p.Prime) (r : Finset ℕ) :
    (∑ n ∈ r, ‖primePowerCoefficient s b j n‖ ^ 2) ≤
      Nat.factorial j * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ j := by
  classical
  let w := fun z : Fin j → ↥s => ∏ i, b (z i).val / ((z i).val : ℂ)
  have hlocal (n : ℕ) : ‖primePowerCoefficient s b j n‖ ^ 2 ≤
      (Nat.factorial j : ℝ) *
        ∑ z ∈ (Finset.univ : Finset (Fin j → ↥s)).filter
          (fun z => tupleProduct z = n), ‖w z‖ ^ 2 := by
    rw [primePowerCoefficient, ← Finset.sum_filter]
    calc
      _ ≤ _ := norm_sum_sq_le_card_mul_sum _ w
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast prime_product_fiber_card s j n hprime) (by positivity)
  calc
    _ ≤ (Nat.factorial j : ℝ) *
        ∑ n ∈ r, ∑ z ∈ (Finset.univ : Finset (Fin j → ↥s)).filter
          (fun z => tupleProduct z = n), ‖w z‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun n _ => hlocal n)
    _ ≤ (Nat.factorial j : ℝ) * ∑ z : Fin j → ↥s, ‖w z‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.sum_fiberwise_eq_sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro z _ _
      positivity
    _ = _ := by
      congr 1
      simp only [w, norm_prod, norm_div, Complex.norm_natCast, ← Finset.prod_pow]
      simp only [div_pow]
      rw [← Fintype.sum_pow (fun p : ↥s => ‖b p.val‖ ^ 2 / (p.val : ℝ) ^ 2) j]
      congr 1
      exact (Finset.sum_subtype s (by simp) (fun p => ‖b p‖ ^ 2 / (p : ℝ) ^ 2)).symm
end Erdos821.P5Core
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.P5Core
open Blueprint.Analytic
theorem nat_mul_log_nonneg (N: ℕ): 0 ≤ (N: ℝ) * Real.log (2 * N) := by
  by_cases hN : N = 0
  · simp [hN]
  · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
theorem discrete_prime_polynomial_moment
    (hm : Blueprint.MeanSquares := Erdos821.Classical.blueprint_meanSquares) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset ℕ) (b : ℕ → ℂ) (j : ℕ)
      (lo hi : ℝ) (E : Finset ℝ),
      (∀ p ∈ s, p.Prime) → lo ≤ hi →
      (∀ t ∈ E, lo ≤ t ∧ t ≤ hi) →
      (∀ t ∈ E, ∀ u ∈ E, t ≠ u → 1 ≤ |t - u|) →
      (∑ t ∈ E, ‖primePolynomial s b t‖ ^ (2 * j)) ≤
        K * (hi - lo + 1 + ((s.sup id) ^ j : ℕ) *
          Real.log (2 * ((s.sup id) ^ j : ℕ))) *
          Real.log (2 * ((s.sup id) ^ j : ℕ)) ^ 2 *
          Nat.factorial j * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ j := by
  obtain ⟨K, hK, hmean⟩ := hm
  refine ⟨K, hK, ?_⟩
  intro s b j lo hi E hprime hI hE hsep
  have h := (hmean ((s.sup id) ^ j) (primePowerCoefficient s b j) lo hi hI).2 E hE hsep
  have hmoment := prime_polynomial_moment s b j hprime (Finset.Icc 1 ((s.sup id) ^ j))
  have hfactor : 0 ≤ K * (hi - lo + 1 + ((s.sup id) ^ j : ℕ) *
      Real.log (2 * ((s.sup id) ^ j : ℕ))) *
      Real.log (2 * ((s.sup id) ^ j : ℕ)) ^ 2 := by
    apply mul_nonneg
    · apply mul_nonneg hK.le
      have := nat_mul_log_nonneg ((s.sup id) ^ j)
      linarith
    · positivity
  calc
    _ = ∑ t ∈ E, ‖dp (Finset.Icc 1 ((s.sup id) ^ j))
        (primePowerCoefficient s b j) t‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [prime_polynomial_power s b j hprime, norm_pow, ← pow_mul, Nat.mul_comm j 2]
    _ ≤ _ := h
    _ ≤ _ := by
      have hbnd := mul_le_mul_of_nonneg_left hmoment hfactor
      simpa only [sqNorm, mul_assoc] using hbnd
end Erdos821.P5Core
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.P5Core
theorem harmonic_coefficient_square (s: Finset ℕ) (b: ℕ → ℂ) (P: ℝ)
    (hP : 1 ≤ P) (hs : ∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P)
    (hb : ∀ p ∈ s, ‖b p‖ ≤ 1) :
    (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ≤ 3 / P := by
  have hPpos : 0 < P := by linarith
  have hcard : s.card ≤ ⌊2 * P⌋₊ + 1 := by
    calc
      s.card ≤ (Finset.range (⌊2 * P⌋₊ + 1)).card := by
        apply Finset.card_le_card
        intro p hp
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hs p hp).2))
      _ = _ := Finset.card_range _
  have hcardreal : (s.card : ℝ) ≤ 3 * P := by
    have hfloor := Nat.floor_le (show 0 ≤ 2 * P by positivity)
    have hcard' : (s.card : ℝ) ≤ (⌊2 * P⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  have hlocal (p : ℕ) (hp : p ∈ s) : ‖b p‖ ^ 2 / (p : ℝ) ^ 2 ≤ 1 / P ^ 2 := by
    calc
      _ ≤ 1 / (p : ℝ) ^ 2 := div_le_div_of_nonneg_right
        (by simpa using pow_le_pow_left₀ (norm_nonneg (b p)) (hb p hp) 2) (sq_nonneg _)
      _ ≤ _ := one_div_le_one_div_of_le (sq_pos_of_pos hPpos)
        (pow_le_pow_left₀ hPpos.le (hs p hp).1 2)
  calc
    _ ≤ ∑ _p ∈ s, 1 / P ^ 2 := Finset.sum_le_sum hlocal
    _ = (s.card : ℝ) * (1 / P ^ 2) := by simp
    _ ≤ (3 * P) * (1 / P ^ 2) := mul_le_mul_of_nonneg_right hcardreal (by positivity)
    _ = _ := by field_simp
end Erdos821.P5Core
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.P5Core
open Blueprint.Analytic
theorem three_class_sum_bound (E: Finset ℤ) (t: ℤ → ℝ) (v: ℝ → ℝ) (M: ℝ)
    (hcell : ∀ k ∈ E, (k : ℝ) ≤ t k ∧ t k ≤ (k : ℝ) + 1)
    (hbound : ∀ J : Finset ℤ, J ⊆ E →
      (∀ k ∈ J, ∀ l ∈ J, k ≠ l → 1 ≤ |t k - t l|) →
      ∑ k ∈ J, v (t k) ≤ M) :
    ∑ k ∈ E, v (t k) ≤ 3 * M := by
  classical
  have hparts : ∑ i ∈ Finset.Ico (0 : ℤ) 3,
      ∑ k ∈ E.filter (fun k => k % 3 = i), v (t k) = ∑ k ∈ E, v (t k) := by
    apply Finset.sum_fiberwise_of_maps_to
    intro k _
    exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  rw [← hparts]
  calc
    _ ≤ ∑ _i ∈ Finset.Ico (0 : ℤ) 3, M := by
      apply Finset.sum_le_sum
      intro i _
      apply hbound _ (Finset.filter_subset _ _)
      intro k hk l hl hkl
      obtain ⟨hkE, hkmod⟩ := Finset.mem_filter.mp hk
      obtain ⟨hlE, hlmod⟩ := Finset.mem_filter.mp hl
      exact cell_times_separated t k l (hcell k hkE) (hcell l hlE) hkl
        (hkmod.trans hlmod.symm)
    _ = _ := by norm_num
theorem occupied_moment_bound
    (hm : Blueprint.MeanSquares := Erdos821.Classical.blueprint_meanSquares) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset ℕ) (b : ℕ → ℂ) (m : ℕ) (δ Tmax : ℝ),
      (∀ p ∈ s, p.Prime) → 0 ≤ δ → 0 ≤ Tmax →
      ((occupied s b δ Tmax).ncard : ℝ) * δ ^ (2 * m) ≤
        3 * K * (2 * Tmax + 1 + ((s.sup id) ^ m : ℕ) *
          Real.log (2 * ((s.sup id) ^ m : ℕ))) *
          Real.log (2 * ((s.sup id) ^ m : ℕ)) ^ 2 *
          Nat.factorial m * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ m := by
  classical
  obtain ⟨K, hK, hmean⟩ := discrete_prime_polynomial_moment hm
  refine ⟨K, hK, ?_⟩
  intro s b m δ Tmax hprime hδ hT
  let hfinite := occupied_finite s b δ Tmax
  let E := hfinite.toFinset
  obtain ⟨t, ht⟩ := occupied_witnesses s b δ Tmax
  have htE (k : ℤ) (hk : k ∈ E) := ht k (by simpa [E] using hk)
  let M := K * (2 * Tmax + 1 + ((s.sup id) ^ m : ℕ) *
      Real.log (2 * ((s.sup id) ^ m : ℕ))) *
      Real.log (2 * ((s.sup id) ^ m : ℕ)) ^ 2 *
      Nat.factorial m * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ m
  have hsample : ∑ k ∈ E, ‖primePolynomial s b (t k)‖ ^ (2 * m) ≤ 3 * M := by
    apply three_class_sum_bound E t (fun u => ‖primePolynomial s b u‖ ^ (2 * m)) M
      (fun k hk => ⟨(htE k hk).1, (htE k hk).2.1⟩)
    intro J hJE hsep
    have hinj : Set.InjOn t (J : Set ℤ) := by
      intro k hk l hl hkl
      by_contra hne
      have h := hsep k hk l hl hne
      rw [hkl, sub_self, abs_zero] at h
      norm_num at h
    have htime : ∀ u ∈ J.image t, -Tmax ≤ u ∧ u ≤ Tmax := by
      intro u hu
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
      exact abs_le.mp (htE k (hJE hk)).2.2.1
    have hsep' : ∀ u ∈ J.image t, ∀ v ∈ J.image t, u ≠ v → 1 ≤ |u - v| := by
      intro u hu v hv hne
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
      exact hsep k hk l hl (fun h => hne (congrArg t h))
    have h := hmean s b m (-Tmax) Tmax (J.image t) hprime (by linarith) htime hsep'
    rw [Finset.sum_image hinj] at h
    simpa only [M, sub_neg_eq_add, ← two_mul] using h
  have hcard : (E.card : ℝ) * δ ^ (2 * m) ≤
      ∑ k ∈ E, ‖primePolynomial s b (t k)‖ ^ (2 * m) := by
    calc
      _ = ∑ _k ∈ E, δ ^ (2 * m) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun k hk =>
        pow_le_pow_left₀ hδ (htE k hk).2.2.2.le _)
  have h := hcard.trans hsample
  rw [Set.ncard_eq_toFinset_card _ hfinite]
  simpa only [E, M, mul_assoc] using h
theorem nat_log_two_nonneg (N: ℕ): 0 ≤ Real.log (2 * N) := by
  by_cases hN : N = 0
  · simp [hN]
  · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    exact Real.log_nonneg (by linarith)
theorem occupied_count_bound
    (hm : Blueprint.MeanSquares := Erdos821.Classical.blueprint_meanSquares) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (b : ℕ → ℂ) (m : ℕ)
      (P δ Tmax Y : ℝ),
      1 ≤ P → 0 < δ → 0 ≤ Tmax → Tmax ≤ Y → 1 ≤ Y →
      (((s.sup id) ^ m : ℕ) : ℝ) ≤ Y →
      (∀ p ∈ s, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) →
      (∀ p ∈ s, ‖b p‖ ≤ 1) →
      ((occupied s b δ Tmax).ncard : ℝ) ≤
        C * Y * (1 + Real.log (2 * Y)) ^ 3 *
          Nat.factorial m * (3 / P) ^ m / δ ^ (2 * m) := by
  classical
  obtain ⟨K, hK, hcount⟩ := occupied_moment_bound hm
  refine ⟨9 * K, by positivity, ?_⟩
  intro s b m P δ Tmax Y hP hδ hT hTY hY hNY hs hb
  let N := (s.sup id) ^ m
  let B := 1 + Real.log (2 * Y)
  have hlogY : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hlogN : 0 ≤ Real.log (2 * N) := nat_log_two_nonneg N
  have hlogNY : Real.log (2 * N) ≤ Real.log (2 * Y) := by
    by_cases hN : N = 0
    · simpa [hN] using hlogY
    · apply Real.log_le_log (by positivity)
      exact mul_le_mul_of_nonneg_left hNY (by norm_num)
  have hbase : 2 * Tmax + 1 + N * Real.log (2 * N) ≤ 3 * Y * B := by
    have hprod := mul_le_mul hNY hlogNY hlogN (by linarith : 0 ≤ Y)
    dsimp [B]
    nlinarith
  have hsq : Real.log (2 * N) ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ hlogN (by dsimp [B]; linarith) 2
  have hpoly : (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ m ≤ (3 / P) ^ m :=
    pow_le_pow_left₀ (Finset.sum_nonneg (fun p _ => by positivity))
      (harmonic_coefficient_square s b P hP (fun p hp => (hs p hp).2) hb) m
  have hscale :
      3 * K * (2 * Tmax + 1 + N * Real.log (2 * N)) * Real.log (2 * N) ^ 2 *
        Nat.factorial m * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ m ≤
      (9 * K) * Y * B ^ 3 * Nat.factorial m * (3 / P) ^ m := by
    calc
      _ ≤ 3 * K * (3 * Y * B) * B ^ 2 *
          Nat.factorial m * (3 / P) ^ m := by
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hbase (by positivity)
          · exact hsq
          · positivity
          · positivity
        · exact hpoly
        · positivity
        · positivity
      _ = _ := by ring
  apply (le_div_iff₀ (pow_pos hδ (2 * m))).mpr
  exact (hcount s b m δ Tmax (fun p hp => (hs p hp).1) hδ.le hT).trans hscale
end Erdos821.P5Core
end
end

section
noncomputable section
open scoped BigOperators
open Filter
namespace Erdos821.P5Core
open Blueprint.Analytic
theorem moment_power_choice (L Y P a b: ℝ)
    (hL : 1 ≤ L) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hY : 0 < Y) (hYlo : L / 2 ≤ Real.log Y) (hYhi : Real.log Y ≤ 2 * L)
    (hP : 0 < P) (hPlo : Real.exp (L ^ a) / 2 ≤ P)
    (hPhi : P ≤ Real.exp (L ^ b))
    (hsub : L ^ b + Real.log 2 ≤ L / 2) :
    let m := ⌊Real.log Y / Real.log (2 * P)⌋₊
    1 ≤ m ∧ (2 * P) ^ m ≤ Y ∧
      (m : ℝ) ≤ 2 * L ^ (1 - a) ∧
      Real.log Y - m * Real.log P ≤ Real.log 2 + L ^ b + m * Real.log 2 ∧
      Real.log (m : ℝ) ≤ Real.log 2 + Real.log L := by
  dsimp only
  let m := ⌊Real.log Y / Real.log (2 * P)⌋₊
  have hLpos : 0 < L := by linarith
  have hpowpos : 0 < L ^ a := Real.rpow_pos_of_pos hLpos a
  have hdenlo : L ^ a ≤ Real.log (2 * P) := by
    have h := Real.log_le_log (Real.exp_pos (L ^ a))
      (show Real.exp (L ^ a) ≤ 2 * P by linarith)
    simpa only [Real.log_exp] using h
  have hden : 0 < Real.log (2 * P) := hpowpos.trans_le hdenlo
  have hlogP : Real.log P ≤ L ^ b := by
    simpa only [Real.log_exp] using Real.log_le_log hP hPhi
  have hdenhi : Real.log (2 * P) ≤ Real.log 2 + L ^ b := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hP.ne']
    linarith
  have hlogYpos : 0 < Real.log Y := by linarith
  have hquot : 0 ≤ Real.log Y / Real.log (2 * P) := by positivity
  have hdenY : Real.log (2 * P) ≤ Real.log Y := by linarith
  have hm1 : 1 ≤ m := Nat.le_floor ((le_div_iff₀ hden).mpr
    (by simpa only [Nat.cast_one, one_mul] using hdenY))
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hmle := Nat.floor_le hquot
  have hprod : (m : ℝ) * Real.log (2 * P) ≤ Real.log Y :=
    (le_div_iff₀ hden).mp hmle
  have hpowy : (2 * P) ^ m ≤ Y := by
    apply (Real.log_le_log_iff (pow_pos (by positivity) m) hY).mp
    simpa only [Real.log_pow] using hprod
  have hmLa : (m : ℝ) * L ^ a ≤ 2 * L := by
    have h := mul_le_mul_of_nonneg_left hdenlo hmpos.le
    linarith
  have hdiv : 2 * L / L ^ a = 2 * L ^ (1 - a) := by
    rw [Real.rpow_sub hLpos, Real.rpow_one]
    ring
  have hmlength : (m : ℝ) ≤ 2 * L ^ (1 - a) := by
    rw [← hdiv]
    exact (le_div_iff₀ hpowpos).mpr hmLa
  have hfloorlt : Real.log Y / Real.log (2 * P) < (m : ℝ) + 1 :=
    Nat.lt_floor_add_one (Real.log Y / Real.log (2 * P))
  have hresid : Real.log Y - m * Real.log P ≤ Real.log 2 + L ^ b + m * Real.log 2 := by
    have h : Real.log Y < ((m : ℝ) + 1) * Real.log (2 * P) :=
      (div_lt_iff₀ hden).mp hfloorlt
    conv_rhs at h => arg 2; rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hP.ne']
    nlinarith
  have hmL : (m : ℝ) ≤ 2 * L := by
    have hpow : L ^ (1 - a) ≤ L := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hL (show 1 - a ≤ 1 by linarith)
    linarith
  have hlogm : Real.log (m : ℝ) ≤ Real.log 2 + Real.log L := by
    have h := Real.log_le_log hmpos hmL
    rwa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hLpos.ne'] at h
  exact ⟨hm1, hpowy, hmlength, hresid, hlogm⟩
end Erdos821.P5Core
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
