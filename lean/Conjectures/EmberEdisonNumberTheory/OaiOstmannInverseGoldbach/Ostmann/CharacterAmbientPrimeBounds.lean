import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterFullPrimeCells
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalAmplifiedMoment
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedNonanchorWitness
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialIntervalZero
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedNonanchorProductDecay
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseIntegerExpansion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimitiveCharacterLifts
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparsePrimeIdentity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterLeftGrowth
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MixedPairIntegral
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedAnchorBudget

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterBulkSeparation.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem selectedBulkLabel_disjoint_of_original {I : Type*}
    (role : I → CopyScheduleRole) (n m : ℕ) (bulk : Fin m ↪ I)
    (hbulk : ∀ i, role (bulk i) = .word) (Q : I → Finset ℕ)
    (hsep : ∀ i j, j ∉ Set.range bulk → role j ≠ .outside →
      Disjoint (Q (bulk i)) (Q j)) :
    ∀ a b : CopyScheduleH role n,
      selectedBulkLabel role n m bulk hbulk a ≠ selectedBulkLabel role n m bulk hbulk b →
      Disjoint (Q (copyScheduleOrigin n a.val)) (Q (copyScheduleOrigin n b.val)) := by
  have hside (a b : CopyScheduleH role n)
      (ha : a ∈ Set.range (selectedBulkH role n m bulk hbulk))
      (hb : b ∉ Set.range (selectedBulkH role n m bulk hbulk)) :
      Disjoint (Q (copyScheduleOrigin n a.val)) (Q (copyScheduleOrigin n b.val)) := by
    obtain ⟨x, rfl⟩ := ha
    have ho : copyScheduleOrigin n (selectedBulkH role n m bulk hbulk x).val = bulk x.2 :=
      copyScheduleOrigin_path n (scheduledPathEnumeration n x.1) (bulk x.2)
    rw [ho]
    apply hsep x.2 _ _ (copyScheduleH_origin_not_outside role n b)
    rintro ⟨i, hi⟩
    exact hb (mem_selectedBulkH_of_origin role n m bulk hbulk b i hi.symm)
  intro a b hab
  by_cases ha : a ∈ Set.range (selectedBulkH role n m bulk hbulk)
  · by_cases hb : b ∈ Set.range (selectedBulkH role n m bulk hbulk)
    · simp only [selectedBulkLabel, ha, hb, decide_true, ne_eq, not_true_eq_false] at hab
    · exact hside a b ha hb
  · by_cases hb : b ∈ Set.range (selectedBulkH role n m bulk hbulk)
    · exact (hside b a hb ha).symm
    · simp only [selectedBulkLabel, ha, hb, decide_false, ne_eq, not_true_eq_false] at hab


theorem character_bulk_label_disjoint {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f n : ℕ)
    (Q : Fin (m + 1) → Finset ℕ) (U : Finset ℕ)
    (R : (v : CharacterCell k) → Fin (characterCellSize r f v) → Finset ℕ)
    (hQ : ∀ i : Fin m, Q i.succ = U) (htop : Disjoint U (Q 0))
    (hR : ∀ v i, Disjoint U (R v i)) :
    ∀ a b : CopyScheduleH (fun i : Σ v, Fin (characterSize m r f v) => characterRole k i.1) n,
      selectedBulkLabel _ n m (characterBulk m r f) (characterBulk_role m r f) a ≠
        selectedBulkLabel _ n m (characterBulk m r f) (characterBulk_role m r f) b →
      Disjoint (characterFullPrimeCells m r f Q R (copyScheduleOrigin n a.val))
        (characterFullPrimeCells m r f Q R (copyScheduleOrigin n b.val)) := by
  apply selectedBulkLabel_disjoint_of_original _ n m (characterBulk m r f)
    (characterBulk_role m r f) (characterFullPrimeCells m r f Q R)
  intro i j hj hout
  rw [characterFullPrimeCells_bulk, hQ]
  by_cases hw : characterRole k j.1 = .word
  · rw [character_word_not_bulk m r f j hw hj, characterFullPrimeCells_top]
    exact htop
  · rcases j with ⟨⟨b, v⟩, t⟩
    cases v with
    | none =>
      cases b with
      | false => exact False.elim (hout rfl)
      | true => exact False.elim (hw rfl)
    | some v => exact hR v t

theorem CharacterTargetWord.cell_loglog_lower {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U T : ℝ} {k : ℕ} (w : CharacterTargetWord P F c δ U k T)
    (h p : ℕ) (hp : p ∈ w.cell h) : U < Real.log (Real.log (p : ℝ)) := by
  have hh := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
  have hn : 0 ≤ (w.shell : ℝ) := Nat.cast_nonneg _
  linarith

theorem constructed_character_cells_bulk_disjoint {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ} {u : Fin k × Bool → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j))
    (a : ∀ j, CharacterAnchorCell P F c δ (u j))
    (Q : Finset ℕ) (l h : ℝ)
    (hQ : ∀ p ∈ Q, l < Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ h)
    (hU : h ≤ U) (hu : ∀ j, u j + 1 ≤ l ∨ h ≤ u j) :
    ∀ v i, Disjoint Q (characterPrimeCells w (characterAnchorCells a) v i) := by
  rintro (j | (j | v)) i
  · apply Finset.disjoint_left.mpr
    intro p hp hpc
    have hh := (w (some j)).cell_loglog_lower _ p hpc
    linarith [(hQ p hp).2]
  · apply Finset.disjoint_left.mpr
    intro p hp hpc
    have hh := (Finset.mem_filter.mp (Finset.mem_filter.mp hpc).1).2
    rcases hu j with hlow | hhigh
    · linarith [hh.2, (hQ p hp).1]
    · linarith [hh.1, (hQ p hp).2]
  · apply Finset.disjoint_left.mpr
    intro p hp hpc
    have hh := (w none).cell_loglog_lower _ p hpc
    linarith [(hQ p hp).2]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterLiteralDiagonal.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators


theorem character_literal_diagonal_split {k : ℕ} (m : ℕ) (r : Fin k → ℕ) (f n : ℕ)
    (Q : Fin (m + 1) → Finset ℕ) (U : Finset ℕ)
    (R : (v : CharacterCell k) → Fin (characterCellSize r f v) → Finset ℕ)
    (hQ : ∀ i : Fin m, Q i.succ = U) (htop : Disjoint U (Q 0))
    (hR : ∀ v i, Disjoint U (R v i))
    (χ : (Σ v, Fin (characterSize m r f v)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ v, Fin (characterSize m r f v)) → ℕ → ℂ)
    (pivot : ℕ → (Σ v, Fin (characterSize m r f v)))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (J : ℕ) (hJ : 0 < J) (cellLo cellHi : CharacterCell k → ℕ)
    (V cap : ℕ → ℕ) (leaf : ScheduleAtomState (characterRole k) → ℤ → ℂ)
    (center : ∀ p : ℕ, ZMod p) (p : CharacterRole k)
    (hlarge : ∀ q ∈ P, V n < q) :
    let lo := initialWordAtomLower J cellLo
    let hi := initialWordAtomUpper J cellHi
    let Q₀ := characterFullPrimeCells m r f Q R
    let ρ := fun i : Σ v, Fin (characterSize m r f v) => characterRole k i.1
    let A := selectedAnchorMatchingSet ρ n m (characterBulk m r f) (characterBulk_role m r f)
    let B := cellPreservingMatchings (selectedBulkLabel ρ n m
      (characterBulk m r f) (characterBulk_role m r f)) \ A
    scheduledConstituentDiagonal (characterRole k) (characterSize m r f) χ κ pivot P hP Q₀
      lo hi V cap leaf center p n =
      (∑ M ∈ Finset.Icc (lo p) (hi p),
        (constituentMatchingFamily (characterRole k) (characterSize m r f) χ κ pivot n P hP Q₀
          V cap (atomIntervalRanges (characterRole k) lo hi) leaf
          (scheduledFrequencyHistory V n) A M).re) +
      ∑ M ∈ Finset.Icc (lo p) (hi p),
        (constituentMatchingFamily (characterRole k) (characterSize m r f) χ κ pivot n P hP Q₀
          V cap (atomIntervalRanges (characterRole k) lo hi) leaf
          (scheduledFrequencyHistory V n) B M).re := by
  intro lo hi Q₀ ρ A B
  exact selected_anchor_diagonal_split (characterRole k) (characterSize m r f) χ κ pivot
    P hP Q₀ lo hi V cap leaf center p n m (characterBulk m r f) (characterBulk_role m r f)
    (character_bulk_label_disjoint m r f n Q U R hQ htop hR)
    (fullAtomTransferWeight_zero_of_interval (characterRole k) lo hi V cap leaf
      (true, none) (initialWordAtomLower_word_gt_one J hJ cellLo true)) hlarge

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterAnchorDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem le_characterRangeError (k : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    c ≤ characterRangeError k c := by
  have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hh : 1 ≤ (2 : ℝ) ^ k + k + 2 := by linarith
  exact (one_mul c).symm.trans_le (mul_le_mul_of_nonneg_right hh hc)

theorem eventual_character_anchor_decay (k n Bnb : ℕ) (hn : n < k)
    (ψ : 𝓢(ℝ, ℂ)) (K B B₁ z c a b Cmass α β ε : ℝ)
    (hB : 1 ≤ B) (hz : 1 ≤ z) (hc : 1 ≤ c)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hCmass : 0 < Cmass)
    (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hbudget : 4 * Cmass * Bnb ≤ z)
    (hgap : 2 * B₁ +
      ((β + Real.log ((Real.log 2)⁻¹ + 1)) / a + max (Real.log 3) 0 + ε) +
      Real.log 2 + 6 ≤ B + 20 * Real.log a)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K) :
    ∃ M₀ : ℝ, ∀ᶠ L : ℝ in atTop, ∀ m : ℕ, M₀ ≤ (m : ℝ) → L ≤ m →
      (m : ℝ) ≤ z * L → z * L ≤ 2 * m →
      ∀ (r : Fin k → ℕ) (f : ℕ) (hr : ∀ j, 0 < r j),
      1 + ((∑ j, r j) + 2 * k) ≤ Bnb →
      ∀ (P U : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
        (Q : Fin (m + 1) → Finset ℕ)
        (R : (v : CharacterCell k) → Fin (characterCellSize r f v) → Finset ℕ),
      (∀ i : Fin m, Q i.succ = U) →
      (∀ i, Q i ⊆ P) → (∀ v i, R v i ⊆ P) →
      b ≤ ∑ p ∈ Q 0, (p : ℝ)⁻¹ → a * L ≤ ∑ p ∈ U, (p : ℝ)⁻¹ →
      (∀ v i, Real.exp (-Cmass * L) ≤ ∑ p ∈ R v i, (p : ℝ)⁻¹) →
      (∀ p ∈ P, Real.exp (Real.exp (α * L)) ≤ p) →
      (∀ p ∈ U, (p : ℝ) ≤ Real.exp (Real.exp (β * L))) →
      ∀ (J : ℕ), 0 < J → ∀ (anchor : Fin k → Bool → ℝ) (F logX : ℝ), 0 < logX →
      let Δ := characterBaseGap B z m
      let T := characterPivotTarget k J (fun j => anchor j false + anchor j true)
        (fun j => characterPivotGap B z m j.val)
      ∀ lower upper : CharacterCell k → ℕ,
      (∀ v, Real.exp (characterLogCenter J T anchor F (true, some v) - c) ≤ lower v) →
      (∀ v, (upper v : ℝ) ≤ Real.exp (characterLogCenter J T anchor F (true, some v) + c)) →
      ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p),
      let lo := initialWordAtomLower J lower
      let hi := initialWordAtomUpper J upper
      let χ₀ := signedAtomCharacter (initialWordSize (m + 1) (characterCellSize r f)) χ
      let Q₀ := characterFullPrimeCells m r f Q R
      let V := naturalTransferCutoff Δ m
      let cap := characterPivotCap T (characterRangeError k c)
      let p := characterPivotAtom ⟨n, hn⟩
      (∑ N ∈ Finset.Icc (lo p) (hi p),
        (constituentMatchingFamily (characterRole k) (characterSize m r f) χ₀
          (fun i => primeGaussMultiplier (χ₀ i)) (characterPivot m r f hr) n P hP Q₀
          V cap (atomIntervalRanges (characterRole k) lo hi)
          (scheduleFourierLeaf (characterRole k) ψ (Real.exp logX)
            (Real.exp (Δ - (Fintype.card (CharacterRole k) : ℝ) * c))
            (Real.exp (Δ + (Fintype.card (CharacterRole k) : ℝ) * c)))
          (scheduledFrequencyHistory V n)
          (selectedAnchorMatchingSet
            (fun i : Σ v, Fin (characterSize m r f v) => characterRole k i.1)
            n m (characterBulk m r f) (characterBulk_role m r f)) N).re) ≤
        Real.exp (-(2 * B₁ + 4) * (2 ^ n : ℕ) * (m : ℝ)) := by
  let d := B + 20 * Real.log z
  let C₀ := (Fintype.card (CharacterRole k) : ℝ) * c
  let C₁ := β + Real.log ((Real.log 2)⁻¹ + 1)
  have hz0 : 0 < z := by linarith
  have hd1 : 1 ≤ d := by dsimp [d]; linarith [Real.log_nonneg hz]
  have hd : 0 ≤ d := by linarith
  have hC₁ : 0 ≤ C₁ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hi : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr hlog2.le
    exact add_nonneg hβ (Real.log_nonneg (by linarith))
  have hza : 1 ≤ z / a := (le_div_iff₀ ha).mpr (by linarith)
  have hbudget' : 4 * (Cmass / a) * Bnb ≤ z / a := by
    calc
      _ = (4 * Cmass * Bnb) / a := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hbudget ha.le
  obtain ⟨M₁, hdec⟩ := eventual_selected_natural_anchor_decay n Bnb ψ C₀ K d ε
    (Cmass / a) (B + 20 * Real.log a) B₁ (C₁ / a) 1 (z / a)
    hd hε (div_nonneg hCmass.le ha.le) (by norm_num) (div_nonneg hC₁ ha.le)
    hza hbudget' (by simpa only [div_one] using hgap) hψ
  refine ⟨max M₁ (max 1 (max C₀ (2 * characterRangeError k c))), ?_⟩
  have hscaled := (tendsto_id.const_mul_atTop ha).eventually hdec
  simp only [id_eq] at hscaled
  filter_upwards [hscaled, eventual_full_character_mass_floor a b Cmass ha hb hCmass,
    eventual_character_energy_prime_range k ((2 ^ (n + 1) - 1) * (n + 2))
      d z α β hd hz0.le hα hβ,
    eventual_natural_cutoff_below_primes k d z α 1 hd hz0.le hα (by norm_num),
    eventually_ge_atTop (1 / a)] with L hdec hmass hdyadic hsep hLa
  intro m hM hLM hmL hLm r f hr hcount P U hP Q R hQ hQP hRP htop hbulk hR
    hmin hmax J hJ anchor F logX hlogX Δ T lower upper hlower hupper χ
    lo hi χ₀ Q₀ V cap p
  have hm1 : (1 : ℝ) ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hM₁ : M₁ ≤ (m : ℝ) := (le_max_left _ _).trans hM
  have hC₀m : C₀ ≤ (m : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hCm : 2 * characterRangeError k c ≤ (m : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have haL : 1 ≤ a * L := by simpa only [mul_comm] using (div_le_iff₀ ha).mp hLa
  have hL0 : 0 ≤ L := (div_pos zero_lt_one ha).le.trans hLa
  have haLm : a * L ≤ (m : ℝ) :=
    (mul_le_of_le_one_left hL0 ha1).trans hLM
  have heza : z / a * (a * L) = z * L := by field_simp
  have hmL' : (m : ℝ) ≤ z / a * (a * L) := by rwa [heza]
  have hLm' : z / a * (a * L) / 2 ≤ (m : ℝ) := by
    have he : z / a * (a * L) = z * L := by field_simp
    rw [he]
    linarith
  have hall := hmass k m r f Q R htop (fun i => by simpa only [hQ] using hbulk) hR
  have hpos (i) : 0 < ∑ q ∈ Q₀ i, (q : ℝ)⁻¹ := (Real.exp_pos _).trans_le (hall i)
  have hsub := characterFullPrimeCells_subset m r f P Q R hQP hRP
  have hU : U ⊆ P := by
    have hms : 0 < m := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm1)
    simpa only [hQ] using hQP (⟨0, hms⟩ : Fin m).succ
  obtain ⟨hh, JJ, hmod, hrange, hJJ⟩ := hdyadic (m : ℝ) hm1 hmL U
    (fun q hq => ⟨hmin q (hU hq), hmax q hq⟩)
  have hlarge (q : ℕ) (hq : q ∈ P) : V n < q := by
    exact hsep _ hm1 hmL q (by simpa only [one_mul] using hmin q hq) n hn.le
  have hw := character_word_interval_errors J c hc T anchor F lower upper hlower hupper
  have hpositive : 0 < ∏ h : CopyScheduleH (characterRole k) n,
      (lo (copyScheduleOrigin n h.val) : ℝ) :=
    Finset.prod_pos (fun h _ => (Real.exp_pos _).trans_le (hw.1 _))
  have hA : 0 < lo p := by exact_mod_cast (Real.exp_pos _).trans_le (hw.1 p)
  have hproduct := character_diagonal_product_gap hn J B z m F c (by linarith) anchor
    lo hi hw.1 hw.2
  have hcap : hi p ≤ cap n := by
    dsimp only [cap]
    rw [characterPivotCap_eq hn]
    apply Nat.le_floor
    exact (hw.2 p).trans (Real.exp_le_exp.mpr (by
      change T ⟨n, hn⟩ + c ≤ T ⟨n, hn⟩ + characterRangeError k c
      linarith only [le_characterRangeError k c (by linarith)]))
  have hproduct' : Real.exp (characterPivotGap B z m n - 2 * characterRangeError k c) *
      (hi p : ℝ) ≤ ∏ h : CopyScheduleH (characterRole k) n,
        (lo (copyScheduleOrigin n h.val) : ℝ) := by
    apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcap) (Real.exp_nonneg _)).trans
    simpa only [cap, characterPivotCap_eq hn] using hproduct
  have hgaprate := character_diagonal_gap_reserve n B z m (characterRangeError k c)
    (Nat.cast_nonneg _) hCm
  have hlogs : B + 20 * Real.log a + 20 * Real.log (z / a) - 1 = d - 1 := by
    rw [Real.log_div hz0.ne' ha.ne']
    dsimp [d]
    ring
  have hlogap : 1 ≤ Real.exp (Δ - C₀) := Real.one_le_exp_iff.mpr (by
    have hdM := mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg (α := ℝ) m)
    change 0 ≤ d * m - C₀
    linarith)
  have hXlo : 1 < Real.exp logX * Real.exp (Δ - C₀) := by
    have hX := Real.one_lt_exp_iff.mpr hlogX
    nlinarith only [hX, hlogap]
  have huniq : ∀ j < n, ∀ u v, characterRole k u = .pivot j →
      characterRole k v = .pivot j → u = v := by
    intro j hj u v hu hv
    exact (characterPivotAtom_unique ⟨j, hj.trans hn⟩ u hu).trans
      (characterPivotAtom_unique ⟨j, hj.trans hn⟩ v hv).symm
  have hms : 0 < m := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm1)
  let i : Fin m := ⟨0, hms⟩
  have hcard : Nat.card {i : Σ v, Fin (characterSize m r f v) //
      i ∉ Set.range (characterBulk m r f) ∧ characterRole k i.1 ≠ .outside} ≤ Bnb := by
    rw [Nat.card_eq_fintype_card]
    exact (character_original_nonbulk_card m r f).trans hcount
  have hCscale : C₁ / a * (a * L) = C₁ * L := by field_simp
  apply hdec m hM₁ (characterRole k) (characterSize m r f) χ₀
    (fun i => primeGaussMultiplier (χ₀ i)) (characterPivot m r f hr)
    (fun i p => (primeGaussMultiplier_norm _ _).le) V cap
    (atomIntervalRanges (characterRole k) lo hi) (characterBulk m r f i) rfl huniq
    p rfl (fun j hj => characterPivotAtom_unique ⟨n, hn⟩ j hj)
    (characterBulk m r f) (characterBulk_role m r f)
    (Real.exp logX) (Real.exp (Δ - C₀)) (Real.exp (Δ + C₀)) P Q₀
    (fun p hp => ⟨hP p hp, hlarge p hp⟩) (Real.exp_pos _) hXlo le_rfl hsub hpos
    hh JJ (hmod n hn.le) (by simpa only [Q₀, characterFullPrimeCells_bulk, hQ] using hrange)
    haL haLm (by simpa only [Q₀, characterFullPrimeCells_bulk, hQ] using haL.trans hbulk)
    (by rw [hCscale]; exact hJJ) hmL' hLm'
    (fun x => by
      have ho := copyScheduleOrigin_path n (scheduledPathEnumeration n x.1) (characterBulk m r f x.2)
      change a * L ≤ ∑ q ∈ Q₀ (copyScheduleOrigin n
        (selectedBulkCoordinates _ n m _ _ x).val.val), (q : ℝ)⁻¹
      rw [show copyScheduleOrigin n (selectedBulkCoordinates _ n m _ _ x).val.val =
        characterBulk m r f x.2 from ho]
      simpa only [Q₀, characterFullPrimeCells_bulk, hQ] using hbulk)
    lo hi rfl hpositive (lo p) (hi p) hA
    (characterPivotGap B z m n - 2 * characterRangeError k c)
    hproduct'
    (by simpa only [hlogs] using hgaprate)
    hcard
    (fun h => by
      have he : -(Cmass / a) * (a * L) = -Cmass * L := by field_simp
      rw [he]
      exact hall _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterNonanchorDecay.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform ComplexConjugate

theorem eventual_character_nonanchor_decay (k n N : ℕ) (hn : n + 1 < k)
    (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ x, conj (ψ x) = ψ x)
    (B z c Cmass α βg βw γs βa γw νw νa : ℝ)
    (hB : 1 ≤ B) (hz : 1 ≤ z) (hc : 1 ≤ c) (hCmass : 0 < Cmass)
    (hα : 0 < α) (hβg : 0 < βg) (hαw : α < βw) (hsw : γs < βw)
    (hαa : α < βa) (hwa : γw < βa) (hwg : γw ≤ βg)
    (hβw : βw < νw) (hβa : βa < νa) :
    ∀ᶠ L : ℝ in atTop, ∀ m : ℕ, 1 ≤ (m : ℝ) → L ≤ m →
      (m : ℝ) ≤ z * L → (Fintype.card (CharacterRole k) : ℝ) * c ≤ m →
      ∀ (r : Fin k → ℕ) (f : ℕ) (hr : ∀ j, 0 < r j),
      (∀ j, r j ≤ N) → f ≤ N →
      ∀ (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
        (Q : (Σ v, Fin (characterSize m r f v)) → Finset ℕ),
      (∀ i, Q i ⊆ P) →
      (∀ i, Real.exp (-Cmass * L) ≤ ∑ p ∈ Q i, (p : ℝ)⁻¹) →
      (∀ p ∈ P, Real.exp (Real.exp (α * L)) ≤ p ∧
        (p : ℝ) ≤ Real.exp (Real.exp (βg * L))) →
      (∀ j p, p ∈ Q (characterAnchor m r f j false) →
        (p : ℝ) ≤ Real.exp (Real.exp (γs * L))) →
      (∀ i p, p ∈ Q (characterBulk m r f i) →
        Real.exp (Real.exp (νw * L)) ≤ p ∧ (p : ℝ) ≤ Real.exp (Real.exp (γw * L))) →
      (∀ j p, p ∈ Q (characterAnchor m r f j true) →
        Real.exp (Real.exp (νa * L)) ≤ p) →
      ∀ (χ : ∀ p : ℕ, DirichletCharacter ℂ p), (∀ p ∈ P, χ p ^ 2 ≠ 1) →
      ∀ (J : ℕ), 0 < J → ∀ (anchor : Fin k → Bool → ℝ) (F logX : ℝ), 0 < logX →
      let Δ := characterBaseGap B z m
      let T := characterPivotTarget k J (fun j => anchor j false + anchor j true)
        (fun j => characterPivotGap B z m j.val)
      T ⟨n + 1, hn⟩ + c ≤ Real.exp (βg * L) →
      ∀ lower upper : CharacterCell k → ℕ,
      (∀ v, Real.exp (characterLogCenter J T anchor F (true, some v) - c) ≤ lower v) →
      (∀ v, (upper v : ℝ) ≤ Real.exp (characterLogCenter J T anchor F (true, some v) + c)) →
      let lo := initialWordAtomLower J lower
      let hi := initialWordAtomUpper J upper
      let χ₀ := signedAtomCharacter (initialWordSize (m + 1) (characterCellSize r f)) χ
      let V := naturalTransferCutoff Δ m
      let cap := characterPivotCap T (characterRangeError k c)
      let p := characterPivotAtom ⟨n + 1, hn⟩
      let ρ := fun i : Σ v, Fin (characterSize m r f v) => characterRole k i.1
      let Sbad := cellPreservingMatchings (selectedBulkLabel ρ (n + 1) m
        (characterBulk m r f) (characterBulk_role m r f)) \
        selectedAnchorMatchingSet ρ (n + 1) m (characterBulk m r f) (characterBulk_role m r f)
      (∑ M ∈ Finset.Icc (lo p) (hi p),
        (constituentMatchingFamily (characterRole k) (characterSize m r f) χ₀
          (fun i => primeGaussMultiplier (χ₀ i)) (characterPivot m r f hr) (n + 1) P hP Q
          V cap (atomIntervalRanges (characterRole k) lo hi)
          (scheduleFourierLeaf (characterRole k) ψ (Real.exp logX)
            (Real.exp (Δ - (Fintype.card (CharacterRole k) : ℝ) * c))
            (Real.exp (Δ + (Fintype.card (CharacterRole k) : ℝ) * c)))
          (scheduledFrequencyHistory V (n + 1)) Sbad M).re) ≤
        Real.exp (-(characterPivotGap B z m (n + 1) - 2 * characterRangeError k c)) := by
  let d := B + 20 * Real.log z
  let C₀ := (Fintype.card (CharacterRole k) : ℝ) * c
  let D := (2 : ℝ) ^ k * d + 2 * (4 : ℝ) ^ k
  let C := max D (d + 1)
  let H := Cmass + βg + α + Real.log ((Real.log 2)⁻¹ + 1) + 2
  let S := max 1 (max (SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)))
    (SchwartzMap.seminorm ℝ 0 1 (𝓕 ψ : 𝓢(ℝ, ℂ))))
  have hz0 : 0 < z := by linarith
  have hd1 : 1 ≤ d := by dsimp [d]; linarith [Real.log_nonneg hz]
  have hd : 0 ≤ d := by linarith
  have hC : 0 ≤ C := (by dsimp [D]; positivity : (0 : ℝ) ≤ D).trans (le_max_left _ _)
  have hlc : 0 ≤ Real.log ((Real.log 2)⁻¹ + 1) := by
    have hh : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
    exact Real.log_nonneg (by linarith)
  have hH : 0 ≤ H := by dsimp [H]; linarith
  have hHm : Cmass ≤ H := by dsimp [H]; linarith
  have hHdy : βg + Real.log ((Real.log 2)⁻¹ + 1) ≤ H := by dsimp [H]; linarith
  have hHratio : βg - α ≤ H := by dsimp [H]; linarith
  have hS : 1 ≤ S := le_max_left _ _
  have hs : 0 ≤ (N : ℝ) + 2 := by positivity
  filter_upwards [eventual_selected_nonanchor_product_decay (characterRole k) n 1
      (3 ^ k * Fintype.card (CharacterRole k)) ((N : ℝ) + 2) C S H z
      α βw γs βa γw 1 0 hs hC hS hH hz0.le hα hαw hsw hαa hwa (by norm_num) (by norm_num),
    eventual_character_band_lower βw νw (hα.trans (hαw.trans hβw)) hβw,
    eventual_character_band_lower βa νa (hα.trans (hαa.trans hβa)) hβa,
    eventual_natural_cutoff_below_primes k d z α 1 hd hz0.le hα (by norm_num),
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hβg)).eventually
      (eventually_ge_atTop (2 : ℝ)),
    eventually_ge_atTop (1 : ℝ)] with L hdec hAw hAa hlarge hRthree hL
  intro m hm hLM hmL hCm r f hr hrN hf P hP Q hQP hmass hPrange hsmall hword hbig
    χ hχ J _hJ anchor F logX hlogX Δ T hT lower upper hlower hupper lo hi χ₀ V cap p ρ Sbad
  have hpos (i) : 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹ := (Real.exp_pos _).trans_le (hmass i)
  have hPne : P.Nonempty := by
    have hne : Q (characterTop m r f) ≠ ∅ := by
      intro he
      have hh := hpos (characterTop m r f)
      simp only [he, Finset.sum_empty, lt_self_iff_false] at hh
    obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    exact ⟨q, hQP _ hq⟩
  let small : Fin (n + 1) → (Σ v, Fin (characterSize m r f v)) :=
    fun j => characterAnchor m r f (j.castLE hn.le) false
  let large : Fin (n + 1) → (Σ v, Fin (characterSize m r f v)) :=
    fun j => characterAnchor m r f (j.castLE hn.le) true
  let Aw := ⌈Real.exp (Real.exp (βw * L))⌉₊
  let Aa := ⌈Real.exp (Real.exp (βa * L))⌉₊
  let Bs := ⌊Real.exp (Real.exp (γs * L))⌋₊
  let Bw := ⌊Real.exp (Real.exp (γw * L))⌋₊
  let Ea := ⌊Real.exp (Real.exp (βg * L))⌋₊
  let ℓ := Real.exp (Real.exp (α * L))
  let Rmax := Real.exp (Real.exp (βg * L))
  have hBw : (Bw : ℝ) ≤ Rmax := by
    apply (Nat.floor_le (Real.exp_nonneg _)).trans
    apply Real.exp_le_exp.mpr
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hwg (by linarith)
  have hEa : (Ea : ℝ) ≤ Rmax := Nat.floor_le (Real.exp_nonneg _)
  have hWB := character_initial_window_bounds d C₀ m hd1 hm (by dsimp [C₀]; positivity) hCm
  change 1 ≤ Real.exp (Δ - C₀) ∧ Real.exp (Δ - C₀) ≤ Real.exp (Δ + C₀) ∧
    Real.exp (Δ + C₀) - Real.exp (Δ - C₀) ≤ Real.exp ((d + 1) * m) at hWB
  have hXlo : 1 < Real.exp logX * Real.exp (Δ - C₀) := by
    have he := Real.one_lt_exp_iff.mpr hlogX
    have hlo := hWB.1
    nlinarith only [he, hlo]
  have hw := character_word_interval_errors J c hc T anchor F lower upper hlower hupper
  have hpositive : 0 < ∏ h : CopyScheduleH (characterRole k) (n + 1),
      (lo (copyScheduleOrigin (n + 1) h.val) : ℝ) :=
    Finset.prod_pos (fun h _ => (Real.exp_pos _).trans_le (hw.1 _))
  have hA : 0 < lo p := by exact_mod_cast (Real.exp_pos _).trans_le (hw.1 p)
  have hcap : hi p ≤ cap (n + 1) := by
    dsimp only [cap]
    rw [characterPivotCap_eq hn]
    apply Nat.le_floor
    exact (hw.2 p).trans (Real.exp_le_exp.mpr (by
      change T ⟨n + 1, hn⟩ + c ≤ T ⟨n + 1, hn⟩ + characterRangeError k c
      linarith only [le_characterRangeError k c (by linarith)]))
  have hgap := character_diagonal_product_gap hn J B z m F c (by linarith) anchor
    lo hi hw.1 hw.2
  have hgap' : Real.exp (characterPivotGap B z m (n + 1) - 2 * characterRangeError k c) *
      (hi p : ℝ) ≤ ∏ h : CopyScheduleH (characterRole k) (n + 1),
        (lo (copyScheduleOrigin (n + 1) h.val) : ℝ) := by
    apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcap) (Real.exp_nonneg _)).trans
    simpa only [cap, characterPivotCap_eq hn] using hgap
  have hip : (hi p : ℝ) ≤ Rmax :=
    (hw.2 p).trans (Real.exp_le_exp.mpr hT)
  have huniq : ∀ j ≤ n + 1, ∀ u v, characterRole k u = .pivot j →
      characterRole k v = .pivot j → u = v := by
    intro j hj u v hu hv
    exact (characterPivotAtom_unique ⟨j, hj.trans_lt hn⟩ u hu).trans
      (characterPivotAtom_unique ⟨j, hj.trans_lt hn⟩ v hv).symm
  have hcounts := character_interval_complexity k (n + 1) hn.le lo hi
  have hfreq : (V (n + 1) : ℝ) ≤ Real.exp (C * (1 + (m : ℝ))) := by
    apply (naturalTransferCutoff_linear_bound k (n + 1) d m hn.le hd hm).trans
    apply Real.exp_le_exp.mpr
    have hDC := le_max_left D (d + 1)
    nlinarith only [hDC, hC, Nat.cast_nonneg (α := ℝ) m]
  have hwidth : ∀ i, (WordFourierParameters.uniform (n + 1) (𝓕 ψ : 𝓢(ℝ, ℂ))
      (Real.exp logX) (Real.exp (Δ - C₀)) (Real.exp (Δ + C₀)) hWB.1 hWB.2.1).upper i -
      (WordFourierParameters.uniform (n + 1) (𝓕 ψ : 𝓢(ℝ, ℂ))
      (Real.exp logX) (Real.exp (Δ - C₀)) (Real.exp (Δ + C₀)) hWB.1 hWB.2.1).lower i ≤
        Real.exp (C * (1 + (m : ℝ))) := by
    intro i
    apply hWB.2.2.trans
    apply Real.exp_le_exp.mpr
    have hdC := le_max_right D (d + 1)
    nlinarith only [hdC, hC, Nat.cast_nonneg (α := ℝ) m]
  have result := hdec (characterSize m r f) (m + N + 1) (by omega)
    (characterSize_le k m N r f hrN hf) m (Nat.cast_nonneg _) hmL
    (characterSize_linear_bound m N) χ₀ (fun i => primeGaussMultiplier (χ₀ i))
    (characterPivot m r f hr) (fun i p => (primeGaussMultiplier_norm _ _).le)
    V cap (atomIntervalRanges (characterRole k) lo hi) hcounts.1 hcounts.2 ψ hreal
    (Real.exp logX) (Real.exp (Δ - C₀)) (Real.exp (Δ + C₀)) hWB.1 hWB.2.1
    (Real.exp_pos _) hXlo huniq m (characterBulk m r f) (characterBulk_role m r f)
    (fun e _ i => characterSchedule_matching m r f χ (n + 1) e i)
    small large (fun j => rfl) (fun j => rfl)
    (fun j hj => characterPivot_role m r f hr j (hj.trans hn))
    P hPne hP Q hQP hpos
    (fun j q hq => hχ q (hQP _ hq)) (fun i q hq => hχ q (hQP _ hq))
    ℓ ℓ (Real.exp_pos _) (Real.exp_pos _) Bs Bw Aw Bw Aa Ea hAw.1 hAa.1
    (fun j q hq => ⟨(hPrange q (hQP _ hq)).1, Nat.le_floor (hsmall _ q hq)⟩)
    (fun i q hq => ⟨⟨(hPrange q (hQP _ hq)).1, Nat.le_floor (hword i q hq).2⟩,
      hAw.2.2 q (hword i q hq).1, Nat.le_floor (hword i q hq).2⟩)
    (fun j q hq => ⟨hAa.2.2 q (hbig _ q hq), Nat.le_floor (hPrange q (hQP _ hq)).2⟩)
    (Real.exp (α * L)) Rmax (Real.exp_pos _) (by
      have he : (3 : ℝ) ≤ Real.exp (Real.exp (βg * L)) := by
        have h2 := Real.add_one_le_exp (Real.exp (βg * L))
        have hh : 2 ≤ Real.exp (βg * L) := by simpa only [Function.comp_apply, id_eq] using hRthree
        linarith only [hh, h2]
      exact he)
    (lo p) (hi p) hA hip
    (characterPivotGap B z m (n + 1) - 2 * characterRangeError k c)
    (fun q hq => (Real.le_log_iff_exp_le (by exact_mod_cast (hP q hq).pos)).mpr
      (hPrange q hq).1)
    (fun q hq => (hPrange q hq).2)
    (∏ h : CopyScheduleH (characterRole k) (n + 1),
      (lo (copyScheduleOrigin (n + 1) h.val) : ℝ)) hpositive hgap'
    (constituentHProductLower_of_atom_intervals _ _ _ V cap lo hi _ _ le_rfl)
    V (naturalTransferCutoff_monotone _ _ (mul_nonneg hd (Nat.cast_nonneg _)))
    hfreq ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) hwidth
    (character_prime_band_dyadic_budget Bw βg L m H hβg.le hL hLM hHdy hH hBw)
    (character_prime_band_dyadic_budget Ea βg L m H hβg.le hL hLM hHdy hH hEa)
    (fun i => (harmonic_mass_inv_energy_budget (Q i) Cmass L m hCmass.le hLM (hmass i)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hHm (by linarith))))
    (by simp only [one_mul]; exact le_rfl) (by simp only [one_mul]; exact le_rfl)
    hAw.2.1 hAa.2.1 (Nat.floor_le (Real.exp_nonneg _)) (Nat.floor_le (Real.exp_nonneg _))
    (fun q hq => by simpa only [one_mul] using (hPrange q hq).1)
    (character_prime_band_log_ratio α βg L m H (by linarith) hLM hβg.le hHratio hH)
    (fun q hq => hlarge _ hm hmL q (by simpa only [one_mul] using (hPrange q hq).1) _ hn.le)
  simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using result

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterConstructedCounts.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem characterCellSlots_card {k : ℕ} (r : Fin k → ℕ) (f : ℕ) :
    Fintype.card (Σ v, Fin (characterCellSize r f v)) = (∑ j, r j) + 2 * k + f := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp [Fintype.sum_sum_type, characterCellSize, Nat.mul_comm, Nat.add_assoc]

theorem character_constructed_counts {P : Finset ℕ} {G : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P G c δ U k (T j)) :
    let N := characterTargetLabelBound c δ k
    let r := fun j => (w (some j)).indices.length
    let f := (w none).indices.length
    (∀ j, r j ≤ N) ∧ f ≤ N ∧
      Fintype.card (Σ v, Fin (characterCellSize r f v)) ≤ N + 2 * k ∧
      1 + ((∑ j, r j) + 2 * k) ≤ N + (k + 1) + (k + 1) := by
  intro N r f
  have h := character_target_label_bound w
  rw [Fintype.sum_option] at h
  change f + (∑ j, r j) ≤ N at h
  have hr (j) : r j ≤ ∑ j, r j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  refine ⟨fun j => (hr j).trans (by omega), by omega, ?_, by omega⟩
  rw [characterCellSlots_card]
  omega

theorem character_constructed_mass_budgets {P : Finset ℕ} {G : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P G c δ U k (T j))
    (C z : ℝ) (hC : 0 ≤ C)
    (hbudget : 4 * C * (characterTargetLabelBound c δ k + (k + 1) + (k + 1) : ℕ) ≤ z) :
    let r := fun j => (w (some j)).indices.length
    let f := (w none).indices.length
    4 * Fintype.card (Σ v, Fin (characterCellSize r f v)) * C ≤ z ∧
      C * (∑ j, (r j : ℝ)) ≤ z / 4 := by
  intro r f
  have hcounts := character_constructed_counts w
  dsimp only at hcounts
  have hcard : Fintype.card (Σ v, Fin (characterCellSize r f v)) ≤
      characterTargetLabelBound c δ k + (k + 1) + (k + 1) := hcounts.2.2.1.trans (by omega)
  have hcardR : (Fintype.card (Σ v, Fin (characterCellSize r f v)) : ℝ) ≤
      (characterTargetLabelBound c δ k + (k + 1) + (k + 1) : ℕ) := by exact_mod_cast hcard
  have hsum : (∑ j, r j) ≤ characterTargetLabelBound c δ k + (k + 1) + (k + 1) := by
    have hh := hcounts.2.2.2
    change 1 + ((∑ j, r j) + 2 * k) ≤ _ at hh
    omega
  have hsumR : (∑ j, (r j : ℝ)) ≤
      (characterTargetLabelBound c δ k + (k + 1) + (k + 1) : ℕ) := by exact_mod_cast hsum
  constructor
  · have hh := mul_le_mul_of_nonneg_left hcardR (show 0 ≤ 4 * C by positivity)
    nlinarith only [hh, hbudget]
  · have hh := mul_le_mul_of_nonneg_left hsumR (show 0 ≤ 4 * C by positivity)
    nlinarith only [hh, hbudget]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterConstructedRanges.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem prime_of_loglog_lower (p : ℕ) (hp : p.Prime) (a : ℝ)
    (ha : a ≤ Real.log (Real.log (p : ℝ))) : Real.exp (Real.exp a) ≤ p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h₁ := Real.exp_le_exp.mpr ha
  rw [Real.exp_log (Real.log_pos hp1)] at h₁
  have h₂ := Real.exp_le_exp.mpr h₁
  rwa [Real.exp_log hp0] at h₂

theorem prime_of_loglog_upper (p : ℕ) (hp : p.Prime) (a : ℝ)
    (ha : Real.log (Real.log (p : ℝ)) ≤ a) : (p : ℝ) ≤ Real.exp (Real.exp a) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h₁ := Real.exp_le_exp.mpr ha
  rw [Real.exp_log (Real.log_pos hp1)] at h₁
  have h₂ := Real.exp_le_exp.mpr h₁
  rwa [Real.exp_log hp0] at h₂

theorem CharacterAnchorCell.cell_loglog_bounds {P : Finset ℕ} {G : ℕ → ℂ} {c δ u : ℝ}
    (a : CharacterAnchorCell P G c δ u) {p : ℕ} (hp : p ∈ a.cell) :
    u < Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ u + 1 :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2

theorem constructed_character_anchor_ranges {P : Finset ℕ} {G : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ} {u : Fin k × Bool → ℝ}
    (hP : ∀ p ∈ P, p.Prime)
    (w : ∀ j, CharacterTargetWord P G c δ U k (T j))
    (a : ∀ j, CharacterAnchorCell P G c δ (u j)) (L γs νa : ℝ)
    (hsmall : ∀ j : Fin k, u (j, false) + 1 ≤ γs * L)
    (hbig : ∀ j : Fin k, νa * L ≤ u (j, true)) :
    let R := characterPrimeCells w (characterAnchorCells a)
    (∀ j p, p ∈ R (.inr (.inl (j, false))) ⟨0, by change 0 < 1; omega⟩ →
      (p : ℝ) ≤ Real.exp (Real.exp (γs * L))) ∧
    (∀ j p, p ∈ R (.inr (.inl (j, true))) ⟨0, by change 0 < 1; omega⟩ →
      Real.exp (Real.exp (νa * L)) ≤ p) := by
  intro R
  constructor
  · intro j p hp
    apply prime_of_loglog_upper p (hP p ((a (j, false)).cell_subset hp))
    exact ((a (j, false)).cell_loglog_bounds hp).2.trans (hsmall j)
  · intro j p hp
    apply prime_of_loglog_lower p (hP p ((a (j, true)).cell_subset hp))
    exact (hbig j).trans ((a (j, true)).cell_loglog_bounds hp).1.le

theorem character_top_shell_log_bounds (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (u : ℝ) : ∀ p ∈ loglogShell P u,
      Real.exp u ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 3 * Real.exp u := by
  intro p hp
  have hh := Finset.mem_filter.mp hp
  have hb := prime_shell_log_bounds u p (hP p hh.1) hh.2.1 hh.2.2
  refine ⟨hb.1.le, hb.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_nonneg _)

theorem eventual_character_top_dominates_bulk (z γ ν : ℝ) (hz : 0 ≤ z) (hgap : γ < ν) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : ℕ) (u : ℝ), (m : ℝ) ≤ z * L → ν * L ≤ u →
      (m : ℝ) * Real.exp (γ * L) ≤ Real.exp u := by
  filter_upwards [eventual_bulk_word_small (ν - γ) z (by linarith) hz] with L hL
  intro m u hm hu
  exact hL m (γ * L) u (Real.exp u) hm (by linarith) le_rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterAmbientPrimeBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem eventual_character_prime_total {C : ℝ} (hM : MertensEstimate C)
    (α β : ℝ) (hα : 0 < α) (hαβ : α < β) :
    ∀ᶠ L : ℝ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, α * L < Real.log (Real.log (p : ℝ)) ∧
        Real.log (Real.log (p : ℝ)) ≤ β * L) →
      (∑ p : P, (p : ℝ)⁻¹) ≤ (Real.exp 1 + 1) * (β - α + 1) * L := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_id.const_mul_atTop hα).eventually (eventually_ge_atTop (max C 0))]
    with L hL hbase P hP hrange
  have he : weightedIntervalMass P (fun p => Real.log (Real.log p))
      (fun p => (p : ℝ)⁻¹) (α * L) (β * L) = ∑ p : P, (p : ℝ)⁻¹ := by
    simp only [weightedIntervalMass]
    rw [Finset.filter_eq_self.mpr hrange]
    exact (Finset.sum_coe_sort P (fun p : ℕ => (p : ℝ)⁻¹)).symm
  have hh := prime_loglog_interval_mass_upper hM P hP (α * L) (β * L) hbase
    (mul_le_mul_of_nonneg_right hαβ.le (by linarith))
  rw [he] at hh
  have hp : 0 < Real.exp 1 + 1 := by positivity
  have hscale := mul_le_mul_of_nonneg_left hL hp.le
  nlinarith only [hh, hscale]

theorem character_ambient_prime_ranges (α β L : ℝ) (hα : 0 < α) (hL : 0 ≤ L)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hrange : ∀ p ∈ P, α * L < Real.log (Real.log (p : ℝ)) ∧
      Real.log (Real.log (p : ℝ)) ≤ β * L) :
    ∀ p ∈ P, Real.exp (Real.exp ((α / 2) * L)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.exp ((β + 1) * L)) := by
  intro p hp
  constructor
  · apply prime_of_loglog_lower p (hP p hp)
    exact (show (α / 2) * L ≤ α * L by nlinarith only [mul_nonneg hα.le hL]).trans
      (hrange p hp).1.le
  · apply prime_of_loglog_upper p (hP p hp)
    exact (hrange p hp).2.trans (by nlinarith only [hL])

end Ostmann

end OAI

end
