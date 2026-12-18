import Mathlib
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part114HoffmanBasis
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part088Spanning

-- Uses the Hoffman basis and convergence theorems from the verified B11 files.
-- Goldbach port by Aeterrno-Amora, commit 566d9dd83b31809fc5bf5d53a812020395298f08.
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

namespace BeeZagier
noncomputable section
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman.SeriesProof
open Filter Finset PowerSeries

private def nested (L : List ℕ) :=
  L.foldr (fun s (f : ℕ → ℝ) => fun b => ∑ j ∈ range b,
    (1 / (j+1 : ℝ)^s) * f j) (fun _ => (1:ℝ))

private def value (L : List ℕ) : ℝ := match L with
  | [] => 1
  | s :: t => ∑' j : ℕ, (1 / (j+1 : ℝ)^s) * nested t j

private def allowed (L : List ℕ) : Prop := match L with
  | [] => True
  | s :: t => 1 < s ∧ ∀ i ∈ t, 0 < i

private theorem admissible_reverse (L : List ℕ) :
    Admissible L.reverse ↔ allowed L := by
  cases L with
  | nil => simp [Admissible, allowed]
  | cons s t =>
    rw [List.reverse_cons]
    constructor
    · intro h
      exact ⟨h.2 s (by simp), fun i hi => h.1 i (by simp [hi])⟩
    · rintro ⟨hs, ht⟩
      constructor
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact ht i (List.mem_reverse.mp hi)
        · exact (List.mem_singleton.mp hi).symm ▸ Nat.zero_lt_of_lt hs
      · intro i hi
        have : s = i := by simpa using hi
        exact this ▸ hs

/- Reversal changes the increasing-index convention to the decreasing-index
   convention. The finite boxes in the series proof are exactly the nested sums. -/
private theorem box_eq (L : List ℕ) (b : ℕ) :
    nested L b = partialValue L.reverse.get b := by
  induction L generalizing b with
  | nil => exact (partialValue_empty _ _).symm
  | cons s t ih =>
    rw [List.reverse_cons]
    change (∑ j ∈ range b, (1 / (j+1 : ℝ)^s) * nested t j) = _
    induction b with
    | zero => rw [sum_range_zero, partial_append_zero]
    | succ b hb =>
      rw [sum_range_succ, hb, ih, one_div, inv_mul_eq_div,
        sub_eq_iff_eq_add.mp (partial_append_diff t.reverse s b), add_comm]

private theorem value_eq (hs : MZVSeries) (L : List ℕ) (hL : allowed L) :
    value L = mzv L.reverse := by
  cases L with
  | nil => exact hs.2.1.symm
  | cons s t =>
    let L := s :: t
    have hc := hs.1 L.reverse ((admissible_reverse L).mpr hL)
    have hp : Tendsto (fun b => nested L b) atTop (nhds (mzv L.reverse)) := by
      simp_rw [box_eq]
      exact hc.hasSum.comp (tendsto_box L.reverse.length)
    have hnonneg (j : ℕ) : 0 ≤ (1 / (j+1 : ℝ)^s) * nested t j := by
      rw [box_eq]
      unfold partialValue
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity)
    exact ((hasSum_iff_tendsto_nat_of_nonneg hnonneg _).mpr hp).tsum_eq

/- The real span maps injectively onto the complex-valued span over ℚ.
   In particular this step makes no extension of the scalar field. -/
private theorem rank_eq (hs : MZVSeries) (n : ℕ) :
    Module.finrank ℚ (Submodule.span ℚ (value '' {L | allowed L ∧ L.sum = n})) =
      Module.finrank ℚ (mzvSpace ℚ n) := by
  let i := (IsScalarTower.toAlgHom ℚ ℝ ℂ).toLinearMap
  have hi : Function.Injective i := Complex.ofReal_injective
  have hset : i '' (value '' {L | allowed L ∧ L.sum = n}) =
      {z | ∃ s, Admissible s ∧ s.sum = n ∧ (mzv s : ℂ) = z} := by
    ext z
    constructor
    · rintro ⟨x, ⟨L, ⟨hL, hn⟩, rfl⟩, rfl⟩
      refine ⟨L.reverse, (admissible_reverse L).mpr hL, by simpa using hn, ?_⟩
      rw [value_eq hs L hL]
      rfl
    · rintro ⟨s, ha, hn, rfl⟩
      have hr : allowed s.reverse := (admissible_reverse _).mp (by simpa using ha)
      refine ⟨value s.reverse, ⟨s.reverse, ⟨hr, by simpa using hn⟩, rfl⟩, ?_⟩
      rw [value_eq hs _ hr, List.reverse_reverse]
      rfl
  rw [(Submodule.equivMapOfInjective i hi _).finrank_eq, Submodule.map_span, hset]
  rfl

private def step (a : ℕ × ℕ × ℕ) := (a.2.1, a.2.2, a.1 + a.2.1)

/- Multiply the generating series by 1-X²-X³ and read off the coefficients. -/
private theorem coeff_eq (n : ℕ) :
    coeff n ((1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹) =
      ((step^[n] (1,0,1)).1 : ℚ) := by
  let p : PowerSeries ℚ := 1 - X ^ 2 - X ^ 3
  let a (k : ℕ) := coeff k p⁻¹
  have h (k : ℕ) :
      a k - (if 2 ≤ k then a (k-2) else 0) - (if 3 ≤ k then a (k-3) else 0) =
        if k = 0 then 1 else 0 := by
    have hm : p⁻¹ * (1 - X^2 - X^3) = 1 := PowerSeries.inv_mul_cancel p (by simp [p])
    rw [mul_sub, mul_sub, mul_one] at hm
    have he := congrArg (coeff k) hm
    rw [map_sub, map_sub, coeff_mul_X_pow', coeff_mul_X_pow', coeff_one] at he
    exact he
  have h0 : a 0 = 1 := by simpa using h 0
  have h1 : a 1 = 0 := by simpa using h 1
  have h2 : a 2 = 1 := sub_eq_zero.mp (by simpa [h0] using h 2)
  have recu (k : ℕ) : a (k+3) = a k + a (k+1) := by
    have hh := h (k+3)
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        show k + 3 - 2 = k + 1 by omega, Nat.add_sub_cancel] at hh
    linarith
  have triple (k : ℕ) :
      a k = ((step^[k] (1,0,1)).1 : ℚ) ∧
      a (k+1) = ((step^[k] (1,0,1)).2.1 : ℚ) ∧
      a (k+2) = ((step^[k] (1,0,1)).2.2 : ℚ) := by
    induction k with
    | zero => simpa using And.intro h0 (And.intro h1 h2)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      change a (k+3) = (((step^[k] (1,0,1)).1 + (step^[k] (1,0,1)).2.1 : ℕ) : ℚ)
      rw [recu, ih.1, ih.2.1, Nat.cast_add]
  exact (triple n).1

theorem derive (hs : MZVSeries) (hb : HoffmanBasisOver ℚ) : (by
  classical
  exact
    let inner := fun L : List ℕ =>
      L.foldr (fun s (f : ℕ → ℝ) => fun b => ∑ j ∈ Finset.range b,
        (1 / (j+1 : ℝ)^s) * f j) (fun _ => (1:ℝ))
    let Z := fun L : List ℕ => match L with
      | [] => (1:ℝ)
      | s :: t => ∑' j : ℕ, (1 / (j+1 : ℝ)^s) * inner t j
    let ok := fun L : List ℕ => match L with
      | [] => True
      | s :: t => 1 < s ∧ ∀ i ∈ t, 0 < i
    ∀ n : ℕ, Module.finrank ℚ (Submodule.span ℚ (Z '' {L | ok L ∧ L.sum = n})) =
      ((fun a : ℕ × ℕ × ℕ => (a.2.1,a.2.2,a.1+a.2.1))^[n] (1,0,1)).1) := by
  intro inner Z ok n
  have hz : Z = value := by funext L; cases L <;> rfl
  have ho : ok = allowed := by funext L; cases L <;> rfl
  rw [hz, ho, rank_eq hs]
  exact_mod_cast ((hb.2.2 n).2.trans (coeff_eq n))

end
end BeeZagier

theorem Conjectures.PaperProblems.ZagierWeightDimension : (by
  classical
  exact
    let inner := fun L : List ℕ =>
      L.foldr (fun s (f : ℕ → ℝ) => fun b => ∑ j ∈ Finset.range b,
        (1 / (j+1 : ℝ)^s) * f j) (fun _ => (1:ℝ))
    let Z := fun L : List ℕ => match L with
      | [] => (1:ℝ)
      | s :: t => ∑' j : ℕ, (1 / (j+1 : ℝ)^s) * inner t j
    let ok := fun L : List ℕ => match L with
      | [] => True
      | s :: t => 1 < s ∧ ∀ i ∈ t, 0 < i
    ∀ n : ℕ, Module.finrank ℚ (Submodule.span ℚ (Z '' {L | ok L ∧ L.sum = n})) =
      ((fun a : ℕ × ℕ × ℕ => (a.2.1,a.2.2,a.1+a.2.1))^[n] (1,0,1)).1) := by
  exact BeeZagier.derive OAI.NumberTheory.Transcendence.MixedTate.Hoffman.MZVSeries.assemblyStep
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.HoffmanBasis.assembled.1
