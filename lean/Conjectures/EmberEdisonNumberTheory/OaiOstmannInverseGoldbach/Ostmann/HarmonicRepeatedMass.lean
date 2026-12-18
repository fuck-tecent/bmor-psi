import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RoundedCellTargets
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholePrimeGrid
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Log
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkSymmetrization
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteCellPrior
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Totient
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/LargeCellTargets.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem dense_cell_large_target (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℕ) (a b : ℕ),
      a < b → a ∈ I → b ∈ I → (∀ x ∈ I, a ≤ x ∧ x ≤ b) →
      δ * b + 2 ≤ I.card → ∀ T : ℝ, C * b ≤ T →
      ∃ (n : ℕ) (w : List ℕ), w.length = n ∧ (∀ x ∈ w, x ∈ I) ∧
        |(w.sum : ℝ) - T| < δ⁻¹ ∧ (n : ℝ) * b ≤ 2 * T ∧ T < (n + 1 : ℕ) * b := by
  classical
  obtain ⟨r, hr, happrox⟩ := dense_cell_approximate_sum δ hδ
  let K : ℕ := 2 * r + 1 + ⌈((2 : ℝ) * r + 2 + 2 / δ) / δ⌉₊
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  intro I a b hab ha hb hbounds hdensity T hT
  have hbpos : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hab
  have hbr : (0 : ℝ) < b := by exact_mod_cast hbpos
  let s := b - a
  have hs : 0 < s := Nat.sub_pos_of_lt hab
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hsb : (s : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b a
  have hidentity : (s : ℝ) = (b : ℝ) - a := by
    dsimp [s]
    rw [Nat.cast_sub hab.le]
  let A := cellDifferences I a
  have hend : s ∈ A := Finset.mem_image.mpr ⟨b, hb, rfl⟩
  have hbound : ∀ x ∈ A, x ≤ s := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.sub_le_sub_right (hbounds y hy).2 a
  have hcard : A.card = I.card := cellDifferences_card I a (fun x hx => (hbounds x hx).1)
  have hcap : A.card ≤ s + 1 := by
    calc
      A.card ≤ (Finset.range (s + 1)).card := Finset.card_le_card (fun x hx =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound x hx)))
      _ = _ := Finset.card_range _
  have hspan : δ * b ≤ s := by
    have hh : (I.card : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast hcard ▸ hcap
    linarith
  have hd : δ * s + 1 ≤ A.card := by
    rw [hcard]
    nlinarith
  have hdI : δ * (b - a : ℕ) + 1 ≤ I.card := by rwa [hcard] at hd
  let g : ℕ := A.gcd id
  have hspacing : δ * (g : ℝ) ≤ 1 := dense_difference_gcd_bound A s hs hend hbound δ hd
  have hgupper : (g : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by nlinarith)
  let μ : ℝ := ((a : ℝ) + b) / 2
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hμb : μ ≤ b := by
    dsimp [μ]
    have : (a : ℝ) ≤ b := by exact_mod_cast hab.le
    linarith
  have hbμ : (b : ℝ) ≤ 2 * μ := by
    dsimp [μ]
    have := Nat.cast_nonneg (α := ℝ) a
    linarith
  have hT0 : 0 ≤ T := by nlinarith
  let n := ⌊T / μ⌋₊
  have hnlow : (n : ℝ) * μ ≤ T := (le_div_iff₀ hμ).mp (Nat.floor_le (div_nonneg hT0 hμ.le))
  have hnup : T < ((n : ℝ) + 1) * μ := (div_lt_iff₀ hμ).mp (Nat.lt_floor_add_one (T / μ))
  have hKn : K ≤ n := Nat.le_floor ((le_div_iff₀ hμ).mpr (by nlinarith))
  have hrn : r ≤ n := by
    have : r ≤ K := by dsimp [K]; omega
    omega
  have hknδ : (2 : ℝ) * r + 2 + 2 / δ ≤ (n : ℝ) * δ := by
    have hc := Nat.le_ceil (((2 : ℝ) * r + 2 + 2 / δ) / δ)
    have hcn : ⌈((2 : ℝ) * r + 2 + 2 / δ) / δ⌉₊ ≤ n := by
      dsimp [K] at hKn
      omega
    have hcnr : (⌈((2 : ℝ) * r + 2 + 2 / δ) / δ⌉₊ : ℝ) ≤ n := by exact_mod_cast hcn
    exact (div_le_iff₀ hδ).mp (hc.trans hcnr)
  have hgb : (g : ℝ) ≤ (1 / δ) * b :=
    hgupper.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hbpos))
  have hwide : 2 * r * s + 2 * b + 2 * g ≤ (n : ℝ) * s := by
    calc
      _ ≤ 2 * r * b + 2 * b + 2 * ((1 / δ) * b) := by gcongr
      _ = (2 * r + 2 + 2 / δ) * b := by ring
      _ ≤ ((n : ℝ) * δ) * b := mul_le_mul_of_nonneg_right hknδ hbr.le
      _ = (n : ℝ) * (δ * b) := by ring
      _ ≤ (n : ℝ) * s := mul_le_mul_of_nonneg_left hspan (Nat.cast_nonneg _)
  have hlo : (n * a + r * (b - a) + (cellDifferences I a).gcd id : ℕ) ≤ T := by
    push_cast
    change (n : ℝ) * a + r * s + g ≤ T
    dsimp [μ] at hnlow
    nlinarith
  have hhi : T ≤ (n * a + (n - r) * (b - a) : ℕ) := by
    push_cast
    rw [Nat.cast_sub hrn]
    change T ≤ (n : ℝ) * a + ((n : ℝ) - r) * s
    dsimp [μ] at hnup
    nlinarith
  obtain ⟨w, hwlen, hwmem, hwerr⟩ := happrox I a b hab ha hb hbounds hdI n hrn T hlo hhi
  refine ⟨n, w, hwlen, hwmem, hwerr, ?_, ?_⟩
  · nlinarith
  · push_cast
    exact hnup.trans_le (mul_le_mul_of_nonneg_left hμb (by positivity))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GoodCellSelection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def positiveHeavyCells (I : Finset ℕ) (w score : ℕ → ℝ) (δ θ : ℝ) : Finset ℕ :=
  I.filter (fun h => δ / 2 ≤ score h ∧ θ ≤ w h)


theorem positiveHeavyCells_mass (I : Finset ℕ) (w score : ℕ → ℝ) (δ θ : ℝ)
    (hw : ∀ h ∈ I, 0 ≤ w h) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ)
    (hscore : ∀ h ∈ I, score h ≤ 1)
    (hbias : δ * (∑ h ∈ I, w h) ≤ ∑ h ∈ I, w h * score h)
    (hthin : I.card * θ ≤ (δ / 4) * ∑ h ∈ I, w h) :
    (δ / 4) * (∑ h ∈ I, w h) ≤ ∑ h ∈ positiveHeavyCells I w score δ θ, w h := by
  let S := I.filter (fun h => δ / 2 ≤ score h)
  have hS : (δ / 2) * (∑ h ∈ I, w h) ≤ ∑ h ∈ S, w h :=
    weighted_bias_superlevel I w score δ hw hδ hscore hbias
  have hbad : (∑ h ∈ S.filter (fun h => ¬θ ≤ w h), w h) ≤ I.card * θ := by
    calc
      _ ≤ ∑ _h ∈ S.filter (fun h => ¬θ ≤ w h), θ := by
        apply Finset.sum_le_sum
        intro h hh
        exact (lt_of_not_ge (Finset.mem_filter.mp hh).2).le
      _ = ((S.filter (fun h => ¬θ ≤ w h)).card : ℝ) * θ := by simp
      _ ≤ I.card * θ := by
        gcongr
        exact fun h hh => (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1
  have heq : S.filter (fun h => θ ≤ w h) = positiveHeavyCells I w score δ θ := by
    ext h
    simp only [S, positiveHeavyCells, Finset.mem_filter]
    tauto
  have hh := weighted_good_mass S w (fun h => θ ≤ w h)
    ((δ / 2) * ∑ h ∈ I, w h) (I.card * θ) hS hbad
  rw [heq] at hh
  linarith


theorem positiveHeavyCells_card (I : Finset ℕ) (w score : ℕ → ℝ) (δ θ M : ℝ)
    (hw : ∀ h ∈ I, 0 ≤ w h) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ)
    (hscore : ∀ h ∈ I, score h ≤ 1)
    (hbias : δ * (∑ h ∈ I, w h) ≤ ∑ h ∈ I, w h * score h)
    (hthin : I.card * θ ≤ (δ / 4) * ∑ h ∈ I, w h)
    (hcap : ∀ h ∈ I, w h ≤ M) :
    (δ / 4) * (∑ h ∈ I, w h) ≤
      (positiveHeavyCells I w score δ θ).card * M := by
  apply (positiveHeavyCells_mass I w score δ θ hw hδ hθ hscore hbias hthin).trans
  calc
    _ ≤ ∑ _h ∈ positiveHeavyCells I w score δ θ, M := by
      apply Finset.sum_le_sum
      intro h hh
      exact hcap h (Finset.mem_filter.mp hh).1
    _ = _ := by simp


theorem dense_index_target (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℕ) (B : ℕ),
      (∀ x ∈ I, x ≤ B) → δ * B + 2 ≤ I.card → ∀ T : ℝ,
      C * B ≤ T → ∃ (n : ℕ) (w : List ℕ),
      w.length = n ∧ (∀ x ∈ w, x ∈ I) ∧ |(w.sum : ℝ) - T| < δ⁻¹ ∧
      (n : ℝ) * B ≤ 2 * T / δ ∧ T < (n + 1 : ℕ) * B := by
  obtain ⟨C, hC, htarget⟩ := dense_cell_large_target δ hδ
  refine ⟨C, hC, ?_⟩
  intro I B hbound hdensity T hT
  have hcard : 2 ≤ I.card := by
    have hnon : (0 : ℝ) ≤ δ * B := mul_nonneg hδ.le (Nat.cast_nonneg _)
    have : (2 : ℝ) ≤ I.card := by linarith
    exact_mod_cast this
  have hne : I.Nonempty := Finset.card_pos.mp (by omega)
  let a := I.min' hne
  let b := I.max' hne
  have ha : a ∈ I := Finset.min'_mem _ _
  have hb : b ∈ I := Finset.max'_mem _ _
  have hminmax : ∀ x ∈ I, a ≤ x ∧ x ≤ b := fun x hx =>
    ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
  have hab : a < b := by
    have hab' : a ≤ b := (hminmax a ha).2
    by_contra! h
    have heq : a = b := le_antisymm hab' h
    have hsub : I ⊆ {a} := by
      intro x hx
      have hh := hminmax x hx
      simp only [Finset.mem_singleton]
      omega
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hc
    omega
  have hbB : b ≤ B := hbound b hb
  have hd : δ * b + 2 ≤ I.card := by
    have hh : (b : ℝ) ≤ B := by exact_mod_cast hbB
    nlinarith
  have hc : I.card ≤ b + 1 := by
    have hh := Finset.card_le_card (show I ⊆ Finset.range (b + 1) from
      fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (hminmax x hx).2))
    simpa only [Finset.card_range] using hh
  have hδB : δ * B ≤ b := by
    have hh : (I.card : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast hc
    linarith
  obtain ⟨n, w, hwlen, hwmem, hwerr, hn, hn'⟩ := htarget I a b hab ha hb hminmax hd T
    ((mul_le_mul_of_nonneg_left (by exact_mod_cast hbB) hC.le).trans hT)
  refine ⟨n, w, hwlen, hwmem, hwerr, ?_, ?_⟩
  · apply (le_div_iff₀ hδ).mpr
    have hh := mul_le_mul_of_nonneg_left hδB (Nat.cast_nonneg (α := ℝ) n)
    nlinarith
  · exact hn'.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hbB) (by positivity))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FiniteCellMeans.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def finiteCellMass (P : Finset ℕ) (label : ℕ → ℕ) (μ : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ p ∈ P.filter (fun p => label p = h), μ p

noncomputable def finiteCellMean (P : Finset ℕ) (label : ℕ → ℕ) (μ f : ℕ → ℝ) (h : ℕ) : ℝ :=
  (finiteCellMass P label μ h)⁻¹ * ∑ p ∈ P.filter (fun p => label p = h), μ p * f p

theorem finiteCellMass_nonneg (P : Finset ℕ) (label : ℕ → ℕ) (μ : ℕ → ℝ)
    (hμ : ∀ p ∈ P, 0 ≤ μ p) (h : ℕ) : 0 ≤ finiteCellMass P label μ h := by
  exact Finset.sum_nonneg (fun p hp => hμ p (Finset.mem_filter.mp hp).1)

theorem finiteCellMass_mul_mean (P : Finset ℕ) (label : ℕ → ℕ) (μ f : ℕ → ℝ)
    (hμ : ∀ p ∈ P, 0 ≤ μ p) (h : ℕ) :
    finiteCellMass P label μ h * finiteCellMean P label μ f h =
      ∑ p ∈ P.filter (fun p => label p = h), μ p * f p := by
  by_cases hz : finiteCellMass P label μ h = 0
  · have hpoint : ∀ p ∈ P.filter (fun p => label p = h), μ p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun p hp => hμ p (Finset.mem_filter.mp hp).1)).mp hz
    simp only [finiteCellMean, hz, zero_mul]
    exact (Finset.sum_eq_zero (fun p hp => by rw [hpoint p hp, zero_mul])).symm
  · simp only [finiteCellMean, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

theorem finiteCellMean_le_one (P : Finset ℕ) (label : ℕ → ℕ) (μ f : ℕ → ℝ)
    (hμ : ∀ p ∈ P, 0 ≤ μ p) (hf : ∀ p ∈ P, f p ≤ 1) (h : ℕ) :
    finiteCellMean P label μ f h ≤ 1 := by
  have hnon := finiteCellMass_nonneg P label μ hμ h
  by_cases hz : finiteCellMass P label μ h = 0
  · simp [finiteCellMean, hz]
  · have hpos : 0 < finiteCellMass P label μ h := lt_of_le_of_ne hnon (Ne.symm hz)
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [finiteCellMass_mul_mean P label μ f hμ h, mul_one]
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_of_le_one_right (hμ p (Finset.mem_filter.mp hp).1) (hf p (Finset.mem_filter.mp hp).1)

theorem finiteCellMass_sum (P I : Finset ℕ) (label : ℕ → ℕ) (μ : ℕ → ℝ)
    (hlabel : ∀ p ∈ P, label p ∈ I) :
    (∑ h ∈ I, finiteCellMass P label μ h) = ∑ p ∈ P, μ p := by
  exact Finset.sum_fiberwise_of_maps_to hlabel μ

theorem finiteCellMean_sum (P I : Finset ℕ) (label : ℕ → ℕ) (μ f : ℕ → ℝ)
    (hlabel : ∀ p ∈ P, label p ∈ I) (hμ : ∀ p ∈ P, 0 ≤ μ p) :
    (∑ h ∈ I, finiteCellMass P label μ h * finiteCellMean P label μ f h) =
      ∑ p ∈ P, μ p * f p := by
  simp_rw [finiteCellMass_mul_mean P label μ f hμ]
  exact Finset.sum_fiberwise_of_maps_to hlabel (fun p => μ p * f p)


theorem finite_positive_heavy_cells (P I : Finset ℕ) (label : ℕ → ℕ) (μ f : ℕ → ℝ)
    (hlabel : ∀ p ∈ P, label p ∈ I) (hμ : ∀ p ∈ P, 0 ≤ μ p)
    (hf : ∀ p ∈ P, f p ≤ 1) (δ θ M : ℝ) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ)
    (hbias : δ * (∑ p ∈ P, μ p) ≤ ∑ p ∈ P, μ p * f p)
    (hthin : I.card * θ ≤ (δ / 4) * ∑ p ∈ P, μ p)
    (hcap : ∀ h ∈ I, finiteCellMass P label μ h ≤ M) :
    (δ / 4) * (∑ p ∈ P, μ p) ≤
      (positiveHeavyCells I (finiteCellMass P label μ) (finiteCellMean P label μ f) δ θ).card * M := by
  have hh := positiveHeavyCells_card I (finiteCellMass P label μ) (finiteCellMean P label μ f)
    δ θ M (fun h _ => finiteCellMass_nonneg P label μ hμ h) hδ hθ
    (fun h _ => finiteCellMean_le_one P label μ f hμ hf h)
    (by rw [finiteCellMass_sum P I label μ hlabel, finiteCellMean_sum P I label μ f hlabel hμ]; exact hbias)
    (by rw [finiteCellMass_sum P I label μ hlabel]; exact hthin) hcap
  rwa [finiteCellMass_sum P I label μ hlabel] at hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeLogCellMeans.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

noncomputable def primeLogIndex (p : ℕ) : ℕ := ⌈Real.log (p : ℝ)⌉₊ - 1

theorem primeLogIndex_bounds (p : ℕ) (hp : p.Prime) :
    (primeLogIndex p : ℝ) < Real.log (p : ℝ) ∧
      Real.log (p : ℝ) ≤ (primeLogIndex p : ℝ) + 1 := by
  have hx : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  let n := ⌈Real.log (p : ℝ)⌉₊
  have hn : 0 < n := by
    have h := Nat.le_ceil (Real.log (p : ℝ))
    by_contra! hz
    have he : n = 0 := Nat.eq_zero_of_le_zero hz
    change Real.log (p : ℝ) ≤ (n : ℝ) at h
    rw [he, Nat.cast_zero] at h
    linarith
  have heq : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    exact_mod_cast Nat.sub_add_cancel (show 1 ≤ n by omega)
  have hu := Nat.le_ceil (Real.log (p : ℝ))
  have hl := Nat.ceil_lt_add_one hx.le
  change (n : ℝ) < Real.log (p : ℝ) + 1 at hl
  change Real.log (p : ℝ) ≤ (n : ℝ) at hu
  change ((n - 1 : ℕ) : ℝ) < Real.log (p : ℝ) ∧
    Real.log (p : ℝ) ≤ ((n - 1 : ℕ) : ℝ) + 1
  constructor <;> linarith

theorem primeLogIndex_cell (p : ℕ) (hp : p.Prime) :
    p ∈ primeLogCellSet 1 0 (primeLogIndex p) ((primeLogIndex p : ℝ) + 1) := by
  apply mem_primeLogCellSet_iff.mpr
  exact ⟨hp, by simp [Nat.ModEq, Nat.mod_one], primeLogIndex_bounds p hp⟩


theorem PublishedProgressionInput.primeLogIndex_mass_bound (P0 : PublishedProgressionInput) :
    ∀ᶠ B : ℝ in atTop, ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      ∀ h : ℕ, B ≤ h →
      finiteCellMass P primeLogIndex (fun p => (p : ℝ)⁻¹) h ≤ 2 / B := by
  obtain ⟨S, hS⟩ := eventually_atTop.mp P0.prime_log_cell_upper
  filter_upwards [eventually_ge_atTop (max S 1)] with B hB P hP h hh
  have hpos : 0 < B := lt_of_lt_of_le (by norm_num) ((le_max_right S 1).trans hB)
  have hbound := hS (h : ℝ) ((le_max_left S 1).trans (hB.trans hh))
    (P.filter (fun p => primeLogIndex p = h)) (by
      intro p hp
      obtain ⟨hpP, hpH⟩ := Finset.mem_filter.mp hp
      simpa only [hpH] using primeLogIndex_cell p (hP p hpP))
  apply hbound.trans
  exact div_le_div_of_nonneg_left (by norm_num) hpos hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RichPrimeCellTargets.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical


theorem PublishedProgressionInput.rich_prime_cell_targets
    (P0 : PublishedProgressionInput) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop, ∀ (P : Finset ℕ) (f : ℕ → ℝ),
      (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, B ≤ primeLogIndex p ∧ (primeLogIndex p : ℝ) ≤ 3 * B) →
      (∀ p ∈ P, f p ≤ 1) → c ≤ ∑ p ∈ P, (p : ℝ)⁻¹ →
      δ * (∑ p ∈ P, (p : ℝ)⁻¹) ≤ ∑ p ∈ P, (p : ℝ)⁻¹ * f p →
      ∀ T : ℝ, C * B ≤ T → ∃ (n : ℕ) (w : List ℕ),
        w.length = n ∧
        (∀ h ∈ w,
          δ * c / (32 * B) ≤ finiteCellMass P primeLogIndex (fun p => (p : ℝ)⁻¹) h ∧
          δ / 2 ≤ finiteCellMean P primeLogIndex (fun p => (p : ℝ)⁻¹) f h) ∧
        |(w.sum : ℝ) - T| < 64 / (δ * c) ∧
        (n : ℝ) * B ≤ 128 / (δ * c) * T := by
  let ε := δ * c / 64
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C, hC, htargets⟩ := dense_index_target ε hε
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [P0.primeLogIndex_mass_bound,
    eventually_ge_atTop (max (1 : ℝ) (32 / (δ * c)))] with B hmass hB P f hP hlabel hf htotal hbias T hT
  have hB1 : 1 ≤ B := (le_max_left _ _).trans hB
  have hBpos : 0 < B := by linarith
  have hδc : 0 < δ * c := mul_pos hδ hc
  have hlarge : 32 ≤ δ * c * B := by
    have hh := (le_max_right (1 : ℝ) (32 / (δ * c))).trans hB
    exact (div_le_iff₀ hδc).mp hh |>.trans_eq (by ring)
  let I := P.image primeLogIndex
  let N := ⌊3 * B⌋₊
  let μ : ℕ → ℝ := fun p => (p : ℝ)⁻¹
  let θ := δ * c / (32 * B)
  let w := finiteCellMass P primeLogIndex μ
  let score := finiteCellMean P primeLogIndex μ f
  let G := positiveHeavyCells I w score δ θ
  have hIlabel : ∀ p ∈ P, primeLogIndex p ∈ I := fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hIbound : ∀ h ∈ I, h ≤ N := by
    intro h hh
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
    exact Nat.le_floor (hlabel p hp).2
  have hN : (N : ℝ) ≤ 3 * B := Nat.floor_le (by positivity)
  have hBN : B ≤ (N : ℝ) := by
    have hh := Nat.lt_floor_add_one (3 * B)
    change 3 * B < (N : ℝ) + 1 at hh
    linarith
  have hIcard : (I.card : ℝ) ≤ 4 * B := by
    have hh : I.card ≤ N + 1 := by
      simpa only [Finset.card_range] using Finset.card_le_card
        (show I ⊆ Finset.range (N + 1) from fun h hh => Finset.mem_range.mpr (Nat.lt_succ_of_le (hIbound h hh)))
    have hhr : (I.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hh
    linarith
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hthin : I.card * θ ≤ (δ / 4) * ∑ p ∈ P, μ p := by
    have hh := mul_le_mul_of_nonneg_right hIcard hθ
    have heq : (4 * B) * θ = δ * c / 8 := by dsimp [θ]; field_simp; ring
    rw [heq] at hh
    have htot := mul_le_mul_of_nonneg_left htotal hδ.le
    dsimp [μ]
    linarith
  have hcap : ∀ h ∈ I, w h ≤ 2 / B := by
    intro h hh
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hh
    exact hmass P hP h (heq ▸ (hlabel p hp).1)
  have hgrowth : (δ / 4) * (∑ p ∈ P, μ p) ≤ G.card * (2 / B) :=
    finite_positive_heavy_cells P I primeLogIndex μ f hIlabel
      (fun p _ => by positivity) hf δ θ (2 / B) hδ.le hθ hbias hthin hcap
  have hGcard : δ * c * B / 8 ≤ G.card := by
    have hh := mul_le_mul_of_nonneg_right hgrowth hBpos.le
    have hcW := mul_le_mul_of_nonneg_left htotal (mul_nonneg hδ.le hBpos.le)
    have heq : (G.card * (2 / B)) * B = 2 * G.card := by field_simp
    rw [heq] at hh
    dsimp [μ] at hh
    nlinarith
  have hGdensity : ε * N + 2 ≤ G.card := by
    have hh := mul_le_mul_of_nonneg_left hN hε.le
    dsimp [ε] at hh ⊢
    nlinarith
  have hGbound : ∀ h ∈ G, h ≤ N := fun h hh => hIbound h (Finset.mem_filter.mp hh).1
  have hCT : C * N ≤ T :=
    (mul_le_mul_of_nonneg_left hN hC.le).trans (by nlinarith)
  obtain ⟨n, u, hlen, hmem, herr, hn, _⟩ := htargets G N hGbound hGdensity T hCT
  refine ⟨n, u, hlen, ?_, ?_, ?_⟩
  · intro h hh
    have hh' := (Finset.mem_filter.mp (hmem h hh)).2
    exact ⟨hh'.2, hh'.1⟩
  · have heq : ε⁻¹ = 64 / (δ * c) := by dsimp [ε]; field_simp
    rwa [heq] at herr
  · have hh := (mul_le_mul_of_nonneg_left hBN (Nat.cast_nonneg (α := ℝ) n)).trans hn
    have heq : 2 * T / ε = 128 / (δ * c) * T := by dsimp [ε]; field_simp; ring
    rwa [heq] at hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ComplexCellMeans.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def complexCellMean (P : Finset ℕ) (label : ℕ → ℕ) (μ : ℕ → ℝ)
    (F : ℕ → ℂ) (h : ℕ) : ℂ :=
  (finiteCellMass P label μ h : ℂ)⁻¹ *
    ∑ p ∈ P.filter (fun p => label p = h), (μ p : ℂ) * F p

theorem complexCellMean_re (P : Finset ℕ) (label : ℕ → ℕ) (μ : ℕ → ℝ)
    (F : ℕ → ℂ) (h : ℕ) :
    (complexCellMean P label μ F h).re = finiteCellMean P label μ (fun p => (F p).re) h := by
  simp [complexCellMean, finiteCellMean, ← Complex.ofReal_inv, Complex.mul_re, Complex.re_sum]

theorem complexCellMean_norm_le_one (P : Finset ℕ) (label : ℕ → ℕ) (μ : ℕ → ℝ)
    (F : ℕ → ℂ) (hμ : ∀ p ∈ P, 0 ≤ μ p) (hF : ∀ p ∈ P, ‖F p‖ ≤ 1) (h : ℕ) :
    ‖complexCellMean P label μ F h‖ ≤ 1 := by
  have hm := finiteCellMass_nonneg P label μ hμ h
  by_cases hz : finiteCellMass P label μ h = 0
  · simp [complexCellMean, hz]
  · have hsum : ‖∑ p ∈ P.filter (fun p => label p = h), (μ p : ℂ) * F p‖ ≤
        finiteCellMass P label μ h := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ p hpP)]
      exact mul_le_of_le_one_right (hμ p hpP) (hF p hpP)
    rw [complexCellMean, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm]
    calc
      _ ≤ (finiteCellMass P label μ h)⁻¹ * finiteCellMass P label μ h :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm)
      _ = 1 := inv_mul_cancel₀ hz

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeCellWordPriors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

noncomputable def primeCellWordPrior (P : Finset ℕ) (h : ℕ) (p : P) : ℝ :=
  if primeLogIndex p = h then
    ((p : ℕ) : ℝ)⁻¹ / finiteCellMass P primeLogIndex (fun p => (p : ℝ)⁻¹) h else 0

theorem primeCellWordPrior_nonneg (P : Finset ℕ) (h : ℕ) (p : P) :
    0 ≤ primeCellWordPrior P h p := by
  unfold primeCellWordPrior
  split_ifs
  · exact div_nonneg (by positivity) (finiteCellMass_nonneg P _ _ (by intros; positivity) h)
  · exact le_rfl

theorem primeCellWordPrior_mass (P : Finset ℕ) (h : ℕ)
    (hmass : finiteCellMass P primeLogIndex (fun p => (p : ℝ)⁻¹) h ≠ 0) :
    (∑ p : P, primeCellWordPrior P h p) = 1 := by
  unfold primeCellWordPrior
  rw [Finset.sum_coe_sort P (fun p => if primeLogIndex p = h then
    (p : ℝ)⁻¹ / finiteCellMass P primeLogIndex (fun p => (p : ℝ)⁻¹) h else 0)]
  rw [← Finset.sum_filter, ← Finset.sum_div]
  exact div_self hmass

theorem primeCellWordPrior_mean (P : Finset ℕ) (h : ℕ) (F : ℕ → ℂ) :
    (∑ p : P, (primeCellWordPrior P h p : ℂ) * F p) =
      complexCellMean P primeLogIndex (fun p => (p : ℝ)⁻¹) F h := by
  unfold primeCellWordPrior
  simp only [apply_ite, Complex.ofReal_div, Complex.ofReal_zero, ite_mul, zero_mul]
  rw [Finset.sum_coe_sort P (fun p => if primeLogIndex p = h then
    (((p : ℝ)⁻¹ : ℝ) : ℂ) / (finiteCellMass P primeLogIndex (fun p => (p : ℝ)⁻¹) h : ℂ) * F p else 0)]
  rw [← Finset.sum_filter]
  unfold complexCellMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem primeCellWordPrior_support (P : Finset ℕ) (h : ℕ) (p : P)
    (hp : primeCellWordPrior P h p ≠ 0) : primeLogIndex p = h := by
  by_contra hn
  simp [primeCellWordPrior, hn] at hp


theorem PublishedProgressionInput.rich_prime_word_priors
    (P0 : PublishedProgressionInput) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop, ∀ (P : Finset ℕ) (F : ℕ → ℂ),
      (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, B ≤ primeLogIndex p ∧ (primeLogIndex p : ℝ) ≤ 3 * B) →
      (∀ p ∈ P, ‖F p‖ ≤ 1) → c ≤ ∑ p ∈ P, (p : ℝ)⁻¹ →
      δ * (∑ p ∈ P, (p : ℝ)⁻¹) ≤ ∑ p ∈ P, (p : ℝ)⁻¹ * (F p).re →
      ∀ T : ℝ, C * B ≤ T → ∃ (n : ℕ) (w : List ℕ),
        w.length = n ∧
        (∀ h ∈ w,
          δ * c / (32 * B) ≤ finiteCellMass P primeLogIndex (fun p => (p : ℝ)⁻¹) h ∧
          (∑ p : P, primeCellWordPrior P h p) = 1 ∧
          δ / 2 ≤ (∑ p : P, (primeCellWordPrior P h p : ℂ) * F p).re) ∧
        |(w.sum : ℝ) - T| < 64 / (δ * c) ∧
        (n : ℝ) * B ≤ 128 / (δ * c) * T := by
  obtain ⟨C, hC, htargets⟩ := P0.rich_prime_cell_targets c δ hc hδ
  refine ⟨C, hC, ?_⟩
  filter_upwards [htargets, eventually_gt_atTop (0 : ℝ)] with B htargets hB P F hP hlabel hF hmass hbias T hT
  obtain ⟨n, w, hlen, hcells, herr, hn⟩ := htargets P (fun p => (F p).re) hP hlabel
    (fun p hp => (Complex.re_le_norm _).trans (hF p hp)) hmass hbias T hT
  refine ⟨n, w, hlen, ?_, herr, hn⟩
  intro h hh
  have hcell := hcells h hh
  have hpos : 0 < finiteCellMass P primeLogIndex (fun p => (p : ℝ)⁻¹) h :=
    lt_of_lt_of_le (by positivity) hcell.1
  refine ⟨hcell.1, primeCellWordPrior_mass P h hpos.ne', ?_⟩
  rw [primeCellWordPrior_mean, complexCellMean_re]
  exact hcell.2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HarmonicWordPriors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def primeSubsetPrior (P Q : Finset ℕ) (p : P) : ℝ :=
  if (p : ℕ) ∈ Q then (p : ℝ)⁻¹ / (∑ q ∈ Q, (q : ℝ)⁻¹) else 0

theorem primeSubsetPrior_nonneg (P Q : Finset ℕ) (p : P) :
    0 ≤ primeSubsetPrior P Q p := by
  unfold primeSubsetPrior
  split_ifs
  · exact div_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))
  · exact le_rfl

theorem primeSubsetPrior_support (P Q : Finset ℕ) (p : P)
    (hp : primeSubsetPrior P Q p ≠ 0) : (p : ℕ) ∈ Q := by
  by_contra hn
  simp [primeSubsetPrior, hn] at hp

theorem primeSubsetPrior_mass (P Q : Finset ℕ) (hQP : Q ⊆ P)
    (hm : (∑ q ∈ Q, (q : ℝ)⁻¹) ≠ 0) : (∑ p : P, primeSubsetPrior P Q p) = 1 := by
  unfold primeSubsetPrior
  rw [Finset.sum_coe_sort P (fun p => if p ∈ Q then
    (p : ℝ)⁻¹ / (∑ q ∈ Q, (q : ℝ)⁻¹) else 0), ← Finset.sum_filter]
  have hf : P.filter (fun p => p ∈ Q) = Q := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hQP h, h⟩⟩
  rw [hf, ← Finset.sum_div]
  exact div_self hm

theorem primeSubsetPrior_mean (P Q : Finset ℕ) (hQP : Q ⊆ P) (F : ℕ → ℂ) :
    (∑ p : P, (primeSubsetPrior P Q p : ℂ) * F p) =
      (Complex.ofReal (∑ q ∈ Q, (q : ℝ)⁻¹))⁻¹ * ∑ q ∈ Q, ((q : ℝ)⁻¹ : ℂ) * F q := by
  unfold primeSubsetPrior
  simp only [apply_ite, Complex.ofReal_div, Complex.ofReal_zero, ite_mul, zero_mul]
  rw [Finset.sum_coe_sort P (fun p => if p ∈ Q then
    (((p : ℝ)⁻¹ : ℝ) : ℂ) / (∑ q ∈ Q, (q : ℝ)⁻¹ : ℝ) * F p else 0), ← Finset.sum_filter]
  have hf : P.filter (fun p => p ∈ Q) = Q := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hQP h, h⟩⟩
  rw [hf, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Complex.ofReal_inv]
  ring

theorem primeSubsetPrior_mean_positive (P Q : Finset ℕ) (hQP : Q ⊆ P)
    (hm : 0 < ∑ q ∈ Q, (q : ℝ)⁻¹) (F : ℕ → ℂ) (δ : ℝ)
    (hb : δ * (∑ q ∈ Q, (q : ℝ)⁻¹) ≤ ∑ q ∈ Q, (q : ℝ)⁻¹ * (F q).re) :
    δ ≤ (∑ p : P, (primeSubsetPrior P Q p : ℂ) * F p).re := by
  rw [primeSubsetPrior_mean P Q hQP F]
  have h := (le_div_iff₀ hm).mpr hb
  simpa only [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_sum, zero_mul, mul_zero, sub_zero, Complex.ofReal_mul,
    div_eq_mul_inv, mul_comm] using h

theorem primeSubsetPrior_mean_norm (P Q : Finset ℕ) (hQP : Q ⊆ P)
    (hm : (∑ q ∈ Q, (q : ℝ)⁻¹) ≠ 0) (F : ℕ → ℂ)
    (hF : ∀ p ∈ P, ‖F p‖ ≤ 1) :
    ‖∑ p : P, (primeSubsetPrior P Q p : ℂ) * F p‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p : P, primeSubsetPrior P Q p := by
      apply Finset.sum_le_sum
      intro p _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (primeSubsetPrior_nonneg P Q p)]
      exact mul_le_of_le_one_right (primeSubsetPrior_nonneg P Q p) (hF p p.property)
    _ = 1 := primeSubsetPrior_mass P Q hQP hm

theorem primeSubsetPrior_cell_mean (P S : Finset ℕ) (hSP : S ⊆ P) (h : ℕ) (F : ℕ → ℂ) :
    (∑ p : P, (primeSubsetPrior P (S.filter (fun q => primeLogIndex q = h)) p : ℂ) * F p) =
      ∑ p : S, (primeCellWordPrior S h p : ℂ) * F p := by
  rw [primeSubsetPrior_mean P _ ((Finset.filter_subset _ _).trans hSP), primeCellWordPrior_mean]
  simp only [complexCellMean, finiteCellMass, Complex.ofReal_inv]

theorem primeSubsetPrior_atom (P Q : Finset ℕ) (p : P) :
    primeSubsetPrior P Q p ≤ (∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * (p : ℝ)⁻¹ := by
  unfold primeSubsetPrior
  split_ifs
  · exact le_of_eq (by ring)
  · positivity

theorem primeSubsetPrior_product (P : Finset ℕ) {n : ℕ} (Q : Fin n → Finset ℕ)
    (x : Fin n → P) (hx : productPrior (fun i => primeSubsetPrior P (Q i)) x ≠ 0) :
    productPrior (fun i => primeSubsetPrior P (Q i)) x =
      (∏ i, ∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹ * (∏ i, (x i : ℝ))⁻¹ := by
  have hs (i : Fin n) : (x i : ℕ) ∈ Q i :=
    primeSubsetPrior_support P (Q i) (x i) ((Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ i))
  unfold productPrior
  simp only [primeSubsetPrior, hs, ite_true, Finset.prod_div_distrib, Finset.prod_inv_distrib]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HarmonicResidueDomination.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem harmonic_residue_block_le (S : Finset ℕ) (q N : ℕ)
    (hq : 0 < q) (hN : q ≤ N)
    (hrange : ∀ n ∈ S, N ≤ n ∧ n ≤ 2 * N)
    (hcongr : ∀ a ∈ S, ∀ b ∈ S, a ≡ b [MOD q]) :
    (∑ n ∈ S, (n : ℝ)⁻¹) ≤ 3 / q := by
  have hNpos : 0 < N := lt_of_lt_of_le hq hN
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
  have hcard := nat_progression_population_card_le S q N hq
    (fun a ha b hb => by
      have ha' := hrange a ha
      have hb' := hrange b hb
      rcases le_total a b with hab | hba
      · rw [Nat.dist_eq_sub_of_le hab]; omega
      · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba]; omega) hcongr
  have hi : (N : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hqreal (show (q : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)
  calc
    (∑ n ∈ S, (n : ℝ)⁻¹) ≤ ∑ _n ∈ S, (N : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro n hn
      simpa only [one_div] using one_div_le_one_div_of_le hNreal
        (show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast (hrange n hn).1)
    _ = (S.card : ℝ) * (N : ℝ)⁻¹ := by simp
    _ ≤ ((N : ℝ) / q + 2) * (N : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (q : ℝ)⁻¹ + 2 * (N : ℝ)⁻¹ := by
      field_simp
    _ ≤ 3 / q := by simp only [div_eq_mul_inv]; linarith


theorem harmonic_residue_dyadic_le (S : Finset ℕ) (q h J : ℕ)
    (hq : 0 < q) (hsmall : q ≤ 2 ^ h)
    (hrange : ∀ n ∈ S, 2 ^ h ≤ n ∧ n < 2 ^ (h + J))
    (hcongr : ∀ a ∈ S, ∀ b ∈ S, a ≡ b [MOD q]) :
    (∑ n ∈ S, (n : ℝ)⁻¹) ≤ 3 * J / q := by
  let block (j n : ℕ) : Prop := 2 ^ (h + j) ≤ n ∧ n < 2 ^ (h + j + 1)
  have hcover (n : ℕ) (hn : n ∈ S) : ∃ j ∈ Finset.range J, block j n := by
    have hnpos : n ≠ 0 := by have := (hrange n hn).1; have := Nat.two_pow_pos h; omega
    have hlo : h ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by norm_num) hnpos).mpr (hrange n hn).1
    have hhi : Nat.log 2 n < h + J :=
      (Nat.log_lt_iff_lt_pow (by norm_num) hnpos).mpr (hrange n hn).2
    refine ⟨Nat.log 2 n - h, Finset.mem_range.mpr (by omega), ?_⟩
    have he : h + (Nat.log 2 n - h) = Nat.log 2 n := by omega
    dsimp [block]
    rw [he]
    exact ⟨Nat.pow_log_le_self 2 hnpos, Nat.lt_pow_succ_log_self (by norm_num) n⟩
  calc
    (∑ n ∈ S, (n : ℝ)⁻¹) ≤
        ∑ n ∈ S, ∑ j ∈ Finset.range J, if block j n then (n : ℝ)⁻¹ else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨j, hj, hb⟩ := hcover n hn
      have hs := Finset.single_le_sum
        (f := fun j => if block j n then (n : ℝ)⁻¹ else 0)
        (fun j _ => by split_ifs <;> positivity) hj
      simpa only [ite_eq_left hb] using hs
    _ = ∑ j ∈ Finset.range J, ∑ n ∈ S.filter (block j), (n : ℝ)⁻¹ := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ _j ∈ Finset.range J, 3 / (q : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      apply harmonic_residue_block_le _ q (2 ^ (h + j)) hq
      · exact hsmall.trans (Nat.pow_le_pow_right (by omega) (by omega))
      · intro n hn
        have hb := (Finset.mem_filter.mp hn).2
        exact ⟨hb.1, by have := hb.2; dsimp [block] at *; rw [pow_succ] at this; omega⟩
      · intro a ha b hb
        exact hcongr a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
    _ = 3 * J / q := by simp; ring


theorem primeSubsetPrior_residue_le (P S : Finset ℕ) (q h J : ℕ)
    (hq : 0 < q) (hsmall : q ≤ 2 ^ h)
    (hrange : ∀ n ∈ S, 2 ^ h ≤ n ∧ n < 2 ^ (h + J)) (a : ZMod q) :
    cellPrior (primeSubsetPrior P S) (fun p => ((p : ℕ) : ZMod q)) a ≤
      (∑ n ∈ S, (n : ℝ)⁻¹)⁻¹ * (3 * J / q) := by
  classical
  let T := P.filter (fun p => p ∈ S ∧ (p : ZMod q) = a)
  have hmass : 0 ≤ (∑ n ∈ S, (n : ℝ)⁻¹)⁻¹ := by positivity
  have hT := harmonic_residue_dyadic_le T q h J hq hsmall
    (fun n hn => hrange n (Finset.mem_filter.mp hn).2.1)
    (fun b hb c hc => (ZMod.natCast_eq_natCast_iff b c q).mp
      ((Finset.mem_filter.mp hb).2.2.trans (Finset.mem_filter.mp hc).2.2.symm))
  have heq : cellPrior (primeSubsetPrior P S) (fun p => ((p : ℕ) : ZMod q)) a =
      (∑ n ∈ S, (n : ℝ)⁻¹)⁻¹ * ∑ n ∈ T, (n : ℝ)⁻¹ := by
    let f (p : ℕ) : ℝ := if (p : ZMod q) = a then
      if p ∈ S then (p : ℝ)⁻¹ / (∑ n ∈ S, (n : ℝ)⁻¹) else 0 else 0
    have hf : cellPrior (primeSubsetPrior P S) (fun p => ((p : ℕ) : ZMod q)) a =
        ∑ p : P, f p := by
      unfold cellPrior
      apply Finset.sum_congr rfl
      intro p _
      dsimp [f, primeSubsetPrior]
      split_ifs <;> rfl
    rw [hf, Finset.sum_coe_sort P f]
    dsimp only [f]
    simp only [T, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hpa : (p : ZMod q) = a <;> by_cases hpS : p ∈ S <;>
      simp [hpa, hpS, div_eq_mul_inv, mul_comm]
  rw [heq]
  exact mul_le_mul_of_nonneg_left hT hmass

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DyadicPrimeRange.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem dyadic_prime_range_cover (A B q : ℕ) (hq : 0 < q) (hA : 2 * q ≤ A)
    (S : Finset ℕ) (hS : ∀ p ∈ S, A ≤ p ∧ p ≤ B) :
    q ≤ 2 ^ Nat.log 2 A ∧
      ∀ p ∈ S, 2 ^ Nat.log 2 A ≤ p ∧ p < 2 ^ (Nat.log 2 A + (Nat.log 2 B + 1)) := by
  have hA0 : A ≠ 0 := by omega
  have hbound := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) A
  have hqpow : q ≤ 2 ^ Nat.log 2 A := by
    rw [pow_succ] at hbound
    omega
  refine ⟨hqpow, fun p hp => ⟨(Nat.pow_log_le_self 2 hA0).trans (hS p hp).1, ?_⟩⟩
  have hB := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) B
  apply ((hS p hp).2.trans_lt hB).trans_le
  exact Nat.pow_le_pow_right (by norm_num) (by omega)


theorem dyadic_prime_range_count (B : ℕ) (C L : ℝ) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hB : (B : ℝ) ≤ Real.exp (Real.exp (C * L))) :
    ((Nat.log 2 B + 1 : ℕ) : ℝ) ≤
      Real.exp ((C + Real.log ((Real.log 2)⁻¹ + 1)) * L) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogB : Real.log B ≤ Real.exp (C * L) := by
    by_cases hB0 : B = 0
    · subst B
      simp only [Nat.cast_zero, Real.log_zero]
      exact (Real.exp_pos _).le
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero hB0)).mpr hB
  have hnat : (Nat.log 2 B : ℝ) ≤ Real.log B / Real.log 2 := by
    simpa only [Real.logb, Nat.cast_ofNat] using Real.natLog_le_logb B 2
  have hexp1 : 1 ≤ Real.exp (C * L) := Real.one_le_exp (mul_nonneg hC (by linarith))
  have hconstant : 1 ≤ (Real.log 2)⁻¹ + 1 := by linarith [inv_pos.mpr hlog2]
  have hconstantpos : 0 < (Real.log 2)⁻¹ + 1 := lt_of_lt_of_le (by norm_num) hconstant
  have hlogconst : 0 ≤ Real.log ((Real.log 2)⁻¹ + 1) := Real.log_nonneg hconstant
  calc
    _ ≤ Real.log B / Real.log 2 + 1 := by push_cast; linarith
    _ ≤ Real.exp (C * L) / Real.log 2 + 1 := by gcongr
    _ ≤ ((Real.log 2)⁻¹ + 1) * Real.exp (C * L) := by
      rw [div_eq_mul_inv]
      nlinarith
    _ = Real.exp (Real.log ((Real.log 2)⁻¹ + 1) + C * L) := by
      rw [Real.exp_add, Real.exp_log hconstantpos]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HarmonicBlockRecombination.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem harmonic_raw_of_mean_bound (S : Finset ℕ) (F : ℕ → ℂ) (C : ℝ)
    (hm : 0 < ∑ p ∈ S, (p : ℝ)⁻¹)
    (h : ‖∑ p : S, (primeSubsetPrior S S p : ℂ) * F p‖ ^ 2 ≤
      (∑ p ∈ S, (p : ℝ)⁻¹)⁻¹ * C) :
    ‖∑ p ∈ S, ((p : ℝ)⁻¹ : ℂ) * F p‖ ^ 2 ≤ (∑ p ∈ S, (p : ℝ)⁻¹) * C := by
  rw [primeSubsetPrior_mean S S (Finset.Subset.refl _) F, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg hm.le, mul_pow] at h
  have ht := mul_le_mul_of_nonneg_left h (sq_nonneg (∑ p ∈ S, (p : ℝ)⁻¹))
  have h₁ : (∑ p ∈ S, (p : ℝ)⁻¹) ^ 2 * (∑ p ∈ S, (p : ℝ)⁻¹)⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hm.ne', one_pow]
  have h₂ : (∑ p ∈ S, (p : ℝ)⁻¹) ^ 2 * (∑ p ∈ S, (p : ℝ)⁻¹)⁻¹ =
      ∑ p ∈ S, (p : ℝ)⁻¹ := by
    rw [pow_two, mul_assoc, mul_inv_cancel₀ hm.ne', mul_one]
  simpa only [← mul_assoc, h₁, h₂, one_mul] using ht


theorem harmonic_partition_bound {I : Type*} [Fintype I]
    (P : Finset ℕ) (key : ℕ → I) (F : ℕ → ℂ) (C : ℝ)
    (hm : 0 < ∑ p ∈ P, (p : ℝ)⁻¹)
    (hlocal : ∀ i, ‖∑ p ∈ P.filter (fun p => key p = i), ((p : ℝ)⁻¹ : ℂ) * F p‖ ^ 2 ≤
      (∑ p ∈ P.filter (fun p => key p = i), (p : ℝ)⁻¹) * C) :
    ‖∑ p : P, (primeSubsetPrior P P p : ℂ) * F p‖ ^ 2 ≤
      (Fintype.card I : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ * C := by
  let z (i : I) : ℂ := ∑ p ∈ P.filter (fun p => key p = i), ((p : ℝ)⁻¹ : ℂ) * F p
  have hz : (∑ i, z i) = ∑ p ∈ P, ((p : ℝ)⁻¹ : ℂ) * F p :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hmasses : (∑ i : I, ∑ p ∈ P.filter (fun p => key p = i), (p : ℝ)⁻¹) =
      ∑ p ∈ P, (p : ℝ)⁻¹ :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hsq : ‖∑ i, z i‖ ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖z i‖ ^ 2 := by
    have hn := norm_sum_le (Finset.univ : Finset I) z
    have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
      (fun _ => (1 : ℝ)) (fun i => ‖z i‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at hs
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hs
  have hraw : ‖∑ p ∈ P, ((p : ℝ)⁻¹ : ℂ) * F p‖ ^ 2 ≤
      (Fintype.card I : ℝ) * ((∑ p ∈ P, (p : ℝ)⁻¹) * C) := by
    rw [← hz]
    apply hsq.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ i : I, (∑ p ∈ P.filter (fun p => key p = i), (p : ℝ)⁻¹) * C :=
        Finset.sum_le_sum fun i _ => hlocal i
      _ = _ := by rw [← Finset.sum_mul, hmasses]
  rw [primeSubsetPrior_mean P P (Finset.Subset.refl _) F, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg hm.le, mul_pow]
  have hh := mul_le_mul_of_nonneg_left hraw (sq_nonneg (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹)
  convert hh using 1
  field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HarmonicUnitPriors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


theorem primeSubsetPrior_unit_residue_le (P S : Finset ℕ) (q h J : ℕ) [NeZero q]
    (hunit : ∀ p : P, (p : ℕ).Coprime q)
    (hsmall : q ≤ 2 ^ h)
    (hrange : ∀ n ∈ S, 2 ^ h ≤ n ∧ n < 2 ^ (h + J)) (a : (ZMod q)ˣ) :
    cellPrior (primeSubsetPrior P S) (fun p => ZMod.unitOfCoprime (p : ℕ) (hunit p)) a ≤
      ((∑ n ∈ S, (n : ℝ)⁻¹)⁻¹ * (3 * J)) * (Fintype.card (ZMod q)ˣ : ℝ)⁻¹ := by
  have hcell : cellPrior (primeSubsetPrior P S)
      (fun p => ZMod.unitOfCoprime (p : ℕ) (hunit p)) a =
      cellPrior (primeSubsetPrior P S) (fun p => ((p : ℕ) : ZMod q)) (a : ZMod q) := by
    unfold cellPrior
    apply Finset.sum_congr rfl
    intro p _
    have he : ZMod.unitOfCoprime (p : ℕ) (hunit p) = a ↔ ((p : ℕ) : ZMod q) = a := by
      rw [← Units.val_inj, ZMod.coe_unitOfCoprime]
    simp only [he]
    split_ifs <;> rfl
  rw [hcell]
  apply (primeSubsetPrior_residue_le P S q h J (NeZero.pos q) hsmall hrange a).trans
  have hcard : (Fintype.card (ZMod q)ˣ : ℝ) ≤ q := by
    exact_mod_cast (show Fintype.card (ZMod q)ˣ ≤ q by
      rw [ZMod.card_units_eq_totient]
      exact Nat.totient_le q)
  have hcpos : (0 : ℝ) < Fintype.card (ZMod q)ˣ := by
    exact_mod_cast Fintype.card_pos
  have hinv : (q : ℝ)⁻¹ ≤ (Fintype.card (ZMod q)ˣ : ℝ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hcpos hcard
  calc
    _ = ((∑ n ∈ S, (n : ℝ)⁻¹)⁻¹ * (3 * J)) * (q : ℝ)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hinv (by positivity)


theorem harmonic_unit_expectation_le (P S : Finset ℕ) (q h J : ℕ) [NeZero q]
    (hunit : ∀ p : P, (p : ℕ).Coprime q)
    (hsmall : q ≤ 2 ^ h)
    (hrange : ∀ n ∈ S, 2 ^ h ≤ n ∧ n < 2 ^ (h + J))
    (F : (ZMod q)ˣ → ℝ) (hF : ∀ a, 0 ≤ F a) :
    (∑ p : P, primeSubsetPrior P S p * F (ZMod.unitOfCoprime (p : ℕ) (hunit p))) ≤
      ((∑ n ∈ S, (n : ℝ)⁻¹)⁻¹ * (3 * J)) *
        ((Fintype.card (ZMod q)ˣ : ℝ)⁻¹ * ∑ a, F a) := by
  have he : (∑ p : P, primeSubsetPrior P S p * F (ZMod.unitOfCoprime (p : ℕ) (hunit p))) =
      ∑ a : (ZMod q)ˣ, cellPrior (primeSubsetPrior P S)
        (fun p => ZMod.unitOfCoprime (p : ℕ) (hunit p)) a * F a := by
    unfold cellPrior
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [he]
  calc
    _ ≤ ∑ a : (ZMod q)ˣ, (((∑ n ∈ S, (n : ℝ)⁻¹)⁻¹ * (3 * J)) *
        (Fintype.card (ZMod q)ˣ : ℝ)⁻¹) * F a := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_right
        (primeSubsetPrior_unit_residue_le P S q h J hunit hsmall hrange a) (hF a)
    _ = _ := by rw [← Finset.mul_sum]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimePriorDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators
open Filter

theorem primeSubsetPrior_le_exp (P Q : Finset ℕ) (p : P) (H T : ℝ)
    (hmass : (∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ ≤ Real.exp H)
    (hp : Real.exp T ≤ (p : ℝ)) :
    primeSubsetPrior P Q p ≤ Real.exp (H - T) := by
  have hp0 : 0 < (p : ℝ) := (Real.exp_pos T).trans_le hp
  have hi : (p : ℝ)⁻¹ ≤ Real.exp (-T) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hp
  calc
    _ ≤ (∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * (p : ℝ)⁻¹ := primeSubsetPrior_atom P Q p
    _ ≤ Real.exp H * Real.exp (-T) :=
      mul_le_mul hmass hi (inv_nonneg.mpr hp0.le) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1


theorem eventual_primeSubsetPrior_decay (K z α c : ℝ) (d : ℕ)
    (hK : 0 ≤ K) (hz : 0 ≤ z) (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : ℝ) (P Q : Finset ℕ), 0 ≤ m → m ≤ z * L →
      (∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ ≤ Real.exp (K * (1 + m) ^ d) →
      (∀ p ∈ P, Real.exp (c * Real.exp (α * L)) ≤ (p : ℝ)) →
      ∀ p : P, primeSubsetPrior P Q p ≤ Real.exp (-(c / 2) * Real.exp (α * L)) := by
  filter_upwards [eventual_polynomial_log_budget K z α (c / 2) d hK hz hα (by positivity)]
    with L hL m P Q hm hmL hmass hp p
  apply (primeSubsetPrior_le_exp P Q p _ _ hmass (hp p p.property)).trans
  apply Real.exp_le_exp.mpr
  linarith [hL m hm hmL]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SupportedPrimePrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem primeSubsetPrior_log_lower (P Q : Finset ℕ) (T : ℝ)
    (hQ : ∀ p ∈ Q, T ≤ Real.log (p : ℝ)) (p : P)
    (hp : primeSubsetPrior P Q p ≠ 0) : T ≤ Real.log (p : ℝ) :=
  hQ _ (primeSubsetPrior_support P Q p hp)

theorem primeSubsetPrior_le_exp_of_support (P Q : Finset ℕ) (H T : ℝ)
    (hmass : (∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ ≤ Real.exp H)
    (hQ : ∀ q ∈ Q, Real.exp T ≤ (q : ℝ)) (p : P) :
    primeSubsetPrior P Q p ≤ Real.exp (H - T) := by
  by_cases hp : primeSubsetPrior P Q p = 0
  · rw [hp]
    exact (Real.exp_pos _).le
  · exact primeSubsetPrior_le_exp P Q p H T hmass
      (hQ _ (primeSubsetPrior_support P Q p hp))

theorem primeSubsetPrior_le_one (P Q : Finset ℕ) (hQP : Q ⊆ P)
    (hmass : (∑ q ∈ Q, (q : ℝ)⁻¹) ≠ 0) (p : P) :
    primeSubsetPrior P Q p ≤ 1 := by
  rw [← primeSubsetPrior_mass P Q hQP hmass]
  exact Finset.single_le_sum (fun a _ => primeSubsetPrior_nonneg P Q a) (Finset.mem_univ p)

theorem prime_mul_primeSubsetPrior_le (P Q : Finset ℕ) (p : P) :
    (p : ℝ) * primeSubsetPrior P Q p ≤ (∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ := by
  by_cases hp0 : (p : ℕ) = 0
  · simp only [hp0, Nat.cast_zero, zero_mul]
    exact inv_nonneg.mpr (Finset.sum_nonneg fun q _ => inv_nonneg.mpr (Nat.cast_nonneg q))
  · have hp : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
    unfold primeSubsetPrior
    split_ifs
    · rw [div_eq_mul_inv, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
    · simp only [mul_zero]
      exact inv_nonneg.mpr (Finset.sum_nonneg fun q _ => inv_nonneg.mpr (Nat.cast_nonneg q))


theorem selected_cell_mass_scale (c K L B mass : ℝ) (hc : 0 < c)
    (hK : 0 ≤ K) (hL : 1 ≤ L) (hB : 0 < B) (hBupper : B ≤ Real.exp (K * L))
    (hmass : c / B ≤ mass) :
    1 ≤ K + c⁻¹ + 1 ∧
      Real.exp (-(K + c⁻¹ + 1) * L) ≤ mass ∧
      mass⁻¹ ≤ Real.exp ((K + c⁻¹ + 1) * L) := by
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  have hL0 : 0 ≤ L := by linarith
  have hbig : c⁻¹ ≤ Real.exp ((c⁻¹ + 1) * L) := by
    have hmul := mul_le_mul_of_nonneg_left hL hci.le
    linarith [Real.add_one_le_exp ((c⁻¹ + 1) * L)]
  have hsmall : Real.exp (-((c⁻¹ + 1) * L)) ≤ c := by
    rw [Real.exp_neg]
    simpa only [inv_inv] using inv_anti₀ hci hbig
  have hBsmall : Real.exp (-(K * L)) ≤ B⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hB hBupper
  have hlo : Real.exp (-(K + c⁻¹ + 1) * L) ≤ mass := by
    calc
      _ = Real.exp (-(K * L)) * Real.exp (-((c⁻¹ + 1) * L)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-(K * L)) * c :=
        mul_le_mul_of_nonneg_left hsmall (Real.exp_nonneg _)
      _ ≤ B⁻¹ * c := mul_le_mul_of_nonneg_right hBsmall hc.le
      _ = c / B := by ring
      _ ≤ mass := hmass
  refine ⟨by linarith, hlo, ?_⟩
  have hh := inv_anti₀ (Real.exp_pos (-(K + c⁻¹ + 1) * L)) hlo
  simpa only [Real.exp_neg, inv_inv, neg_mul] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HarmonicFamilyBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem selected_cell_normalizer (c K L mass : ℝ) (hc : 0 < c)
    (hL : max 1 (-Real.log c) ≤ L)
    (hmass : c / Real.exp (K * L) ≤ mass) :
    0 < mass ∧ mass⁻¹ ≤ Real.exp ((K + 1) * L) := by
  have hm : 0 < mass := lt_of_lt_of_le (div_pos hc (Real.exp_pos _)) hmass
  have hsmall : Real.exp (-L) ≤ c := by
    calc
      _ ≤ Real.exp (Real.log c) :=
        Real.exp_le_exp.mpr (by linarith only [(le_max_right 1 (-Real.log c)).trans hL])
      _ = _ := Real.exp_log hc
  have hci : c⁻¹ ≤ Real.exp L := by
    have hh := inv_anti₀ (Real.exp_pos (-L)) hsmall
    simpa only [Real.exp_neg, inv_inv] using hh
  refine ⟨hm, (inv_anti₀ (div_pos hc (Real.exp_pos _)) hmass).trans ?_⟩
  calc
    (c / Real.exp (K * L))⁻¹ = Real.exp (K * L) * c⁻¹ := by rw [inv_div, div_eq_mul_inv]
    _ ≤ Real.exp (K * L) * Real.exp L :=
      mul_le_mul_of_nonneg_left hci (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring


theorem selected_harmonic_family_bounds (c K : ℝ) (hc : 0 < c) (hK : 0 ≤ K) :
    let C := K + 1
    1 ≤ C ∧ ∀ (L : ℝ), max 1 (-Real.log c) ≤ L → ∀ (P : Finset ℕ) (B : Type)
      (Qμ : ℕ → Finset ℕ) (Qν : B → Finset ℕ),
      (∀ j, Qμ j ⊆ P) → (∀ j, Qν j ⊆ P) →
      (∀ j, c / Real.exp (K * L) ≤ ∑ q ∈ Qμ j, (q : ℝ)⁻¹) →
      (∀ j, c / Real.exp (K * L) ≤ ∑ q ∈ Qν j, (q : ℝ)⁻¹) →
      (∀ j q, q ∈ Qμ j → Real.exp (Real.exp ((1 / 100 : ℝ) * L)) ≤ (q : ℝ)) →
      (∀ j q, q ∈ Qν j → Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤ (q : ℝ)) →
      let μ := fun j => primeSubsetPrior P (Qμ j)
      let ν := fun j => primeSubsetPrior P (Qν j)
      (∀ j q, 0 ≤ μ j q) ∧ (∀ j q, 0 ≤ ν j q) ∧
      (∀ j, ∑ q, μ j q = 1) ∧ (∀ j, ∑ q, ν j q = 1) ∧
      (∀ j (q : P), (q : ℝ) * μ j q ≤ Real.exp (C * L)) ∧
      (∀ j q, μ j q ≤ Real.exp (C * L - Real.exp ((39 / 10000 : ℝ) * L))) ∧
      (∀ j q, ν j q ≤ Real.exp (C * L - Real.exp ((39 / 10000 : ℝ) * L))) ∧
      (∀ j q, μ j q ≤ Real.exp (C * L - Real.exp ((1 / 100 : ℝ) * L))) ∧
      (∀ j q, μ j q ≠ 0 → Real.exp (Real.exp ((1 / 100 : ℝ) * L)) ≤ (q : ℝ)) := by
  dsimp only
  have hC : 1 ≤ K + 1 := by linarith only [hK]
  refine ⟨hC, ?_⟩
  intro L hL P B Qμ Qν hμP hνP hμmass hνmass hμrange hνrange
  have hm (j) := selected_cell_normalizer c K L (∑ q ∈ Qμ j, (q : ℝ)⁻¹) hc hL (hμmass j)
  have hn (j) := selected_cell_normalizer c K L (∑ q ∈ Qν j, (q : ℝ)⁻¹) hc hL (hνmass j)
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hlow : Real.exp ((39 / 10000 : ℝ) * L) ≤ Real.exp ((1 / 100 : ℝ) * L) :=
    Real.exp_le_exp.mpr (by linarith only [hL1])
  refine ⟨(fun j q => primeSubsetPrior_nonneg P (Qμ j) q),
    (fun j q => primeSubsetPrior_nonneg P (Qν j) q), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact primeSubsetPrior_mass P (Qμ j) (hμP j) (ne_of_gt (hm j).1)
  · intro j
    exact primeSubsetPrior_mass P (Qν j) (hνP j) (ne_of_gt (hn j).1)
  · intro j q
    exact (prime_mul_primeSubsetPrior_le P (Qμ j) q).trans (hm j).2
  · intro j q
    exact primeSubsetPrior_le_exp_of_support P (Qμ j) _ _ (hm j).2
      (fun q hq => (Real.exp_le_exp.mpr hlow).trans (hμrange j q hq)) q
  · intro j q
    exact primeSubsetPrior_le_exp_of_support P (Qν j) _ _ (hn j).2 (hνrange j) q
  · intro j q
    exact primeSubsetPrior_le_exp_of_support P (Qμ j) _ _ (hm j).2 (hμrange j) q
  · intro j q hq
    exact hμrange j q (primeSubsetPrior_support P (Qμ j) q hq)


theorem selected_harmonic_family_tiers (P : Finset ℕ) (B : Type) (n : ℕ)
    (Qμ : ℕ → Finset ℕ) (Qν : B → Finset ℕ) (tier : P → ℕ) (tierB : B → ℕ)
    (hμ : ∀ j, j < n → ∀ q : P, (q : ℕ) ∈ Qμ j → tier q = j)
    (hν : ∀ j (q : P), (q : ℕ) ∈ Qν j → tier q = tierB j) :
    (∀ j, j < n → ∀ q, primeSubsetPrior P (Qμ j) q ≠ 0 → tier q = j) ∧
    (∀ j q, primeSubsetPrior P (Qν j) q ≠ 0 → tier q = tierB j) := by
  exact ⟨fun j hj q hq => hμ j hj q (primeSubsetPrior_support P (Qμ j) q hq),
    fun j q hq => hν j q (primeSubsetPrior_support P (Qν j) q hq)⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HarmonicRepeatedMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem weighted_all_multiple_mass_le {A : Type*} [Fintype A] (n : ℕ)
    (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∀ a, w a ≤ 1)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (μ : Fin n → A → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) (hbound : ∀ i a, μ i a ≤ c i * w a)
    (E : Finset (Fin n → A)) (hE : E ⊆ allMultipleTuples A n)
    (ρ : ℝ) (hsmall : ∀ x ∈ E, (∏ i, w (x i)) ≤ ρ) :
    (∑ x ∈ E, productPrior μ x) ≤
      ((∏ i, c i) * Real.sqrt ρ) * ((n : ℝ) ^ n * Real.exp (∑ a, w a)) := by
  have hpoint (x : Fin n → A) (hx : x ∈ E) :
      productPrior μ x ≤ ((∏ i, c i) * Real.sqrt ρ) * ∏ i, Real.sqrt (w (x i)) := by
    have hsquare : (∏ i, Real.sqrt (w (x i))) ^ 2 = ∏ i, w (x i) := by
      rw [← Finset.prod_pow]
      simp only [Real.sq_sqrt (hw0 _)]
    have hs : (∏ i, Real.sqrt (w (x i))) ≤ Real.sqrt ρ :=
      Real.le_sqrt_of_sq_le (hsquare.trans_le (hsmall x hx))
    calc
      productPrior μ x ≤ ∏ i, c i * w (x i) :=
        Finset.prod_le_prod₀ (fun i _ => hμ i (x i)) (fun i _ => hbound i (x i))
      _ = (∏ i, c i) * (∏ i, Real.sqrt (w (x i))) ^ 2 := by
        rw [Finset.prod_mul_distrib, hsquare]
      _ ≤ ((∏ i, c i) * Real.sqrt ρ) * ∏ i, Real.sqrt (w (x i)) := by
        rw [pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hs (Finset.prod_nonneg (fun i _ => hc i)))
          (Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _))
  have hsum : (∑ x ∈ E, ∏ i, Real.sqrt (w (x i))) ≤
      (n : ℝ) ^ n * Real.exp (∑ a, w a) := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg hE
      (fun x _ _ => Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _))).trans
      (all_multiple_tuple_weight_exp n w hw0 hw1)
  calc
    _ ≤ ∑ x ∈ E, ((∏ i, c i) * Real.sqrt ρ) * ∏ i, Real.sqrt (w (x i)) :=
      Finset.sum_le_sum hpoint
    _ = ((∏ i, c i) * Real.sqrt ρ) * ∑ x ∈ E, ∏ i, Real.sqrt (w (x i)) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum
      (mul_nonneg (Finset.prod_nonneg (fun i _ => hc i)) (Real.sqrt_nonneg _))

theorem harmonic_all_multiple_mass_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) (Q : Fin n → Finset ℕ) (E : Finset (Fin n → P))
    (hE : E ⊆ allMultipleTuples P n) (R : ℝ) (hR : 0 < R)
    (hprod : ∀ x ∈ E, R ≤ ∏ i, (x i : ℝ)) :
    (∑ x ∈ E, productPrior (fun i => primeSubsetPrior P (Q i)) x) ≤
      ((∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (Real.sqrt R)⁻¹) *
        ((n : ℝ) ^ n * Real.exp (∑ p : P, (p : ℝ)⁻¹)) := by
  have hw1 (p : P) : (p : ℝ)⁻¹ ≤ 1 := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p p.property).one_lt.le
    exact inv_le_one_of_one_le₀ hp1
  have hsmall (x : Fin n → P) (hx : x ∈ E) : (∏ i, (x i : ℝ)⁻¹) ≤ R⁻¹ := by
    rw [Finset.prod_inv_distrib]
    exact inv_anti₀ hR (hprod x hx)
  simpa only [Real.sqrt_inv] using weighted_all_multiple_mass_le n
    (fun p : P => (p : ℝ)⁻¹) (fun p => by positivity) hw1
    (fun i => (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) (fun i => by positivity)
    (fun i => primeSubsetPrior P (Q i))
    (fun i p => primeSubsetPrior_nonneg P (Q i) p)
    (fun i p => primeSubsetPrior_atom P (Q i) p) E hE R⁻¹ hsmall

theorem harmonic_all_multiple_integral_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) (Q : Fin n → Finset ℕ) (E : Finset (Fin n → P))
    (hE : E ⊆ allMultipleTuples P n) (R : ℝ) (hR : 0 < R)
    (hprod : ∀ x ∈ E, R ≤ ∏ i, (x i : ℝ))
    (F : (Fin n → P) → ℂ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ x ∈ E, ‖F x‖ ≤ B) :
    ‖∑ x ∈ E, (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) * F x‖ ≤
      B * (((∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (Real.sqrt R)⁻¹) *
        ((n : ℝ) ^ n * Real.exp (∑ p : P, (p : ℝ)⁻¹))) := by
  let μ := fun i => primeSubsetPrior P (Q i)
  have hn (x : Fin n → P) : 0 ≤ productPrior μ x :=
    productPrior_nonneg μ (fun i p => primeSubsetPrior_nonneg P (Q i) p) x
  calc
    _ ≤ ∑ x ∈ E, ‖(productPrior μ x : ℂ) * F x‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ E, B * productPrior μ x := by
      apply Finset.sum_le_sum
      intro x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn x)]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hF x hx) (hn x)
    _ = B * ∑ x ∈ E, productPrior μ x := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_all_multiple_mass_le P hP n Q E hE R hR hprod) hB

theorem inverse_sqrt_exp_product (X D : ℝ) (hX : 0 < X) :
    X * (Real.sqrt (X * Real.exp D))⁻¹ =
      Real.sqrt X * Real.exp (-(D / 2)) := by
  rw [Real.sqrt_mul hX.le, ← Real.exp_half, mul_inv, Real.exp_neg]
  have hx : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hX).ne'
  have hs : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX.le
  field_simp
  nlinarith [hs]


theorem harmonic_repeated_gap_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) (Q : Fin n → Finset ℕ) (E : Finset (Fin n → P))
    (hE : E ⊆ allMultipleTuples P n) (X D C : ℝ) (hX : 0 < X) (hC : 0 ≤ C)
    (hprod : ∀ x ∈ E, X * Real.exp D ≤ ∏ i, (x i : ℝ))
    (F : (Fin n → P) → ℂ) (hF : ∀ x ∈ E, ‖F x‖ ≤ X * C) :
    ‖∑ x ∈ E, (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) * F x‖ ≤
      Real.sqrt X * (C * (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (n : ℝ) ^ n *
        Real.exp ((∑ p : P, (p : ℝ)⁻¹) - D / 2)) := by
  have hb := harmonic_all_multiple_integral_bound P hP n Q E hE
    (X * Real.exp D) (mul_pos hX (Real.exp_pos _)) hprod F (X * C) (mul_nonneg hX.le hC) hF
  have he : X * C * (((∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) *
      (Real.sqrt (X * Real.exp D))⁻¹) * ((n : ℝ) ^ n * Real.exp (∑ p : P, (p : ℝ)⁻¹))) =
      Real.sqrt X * (C * (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (n : ℝ) ^ n *
        Real.exp ((∑ p : P, (p : ℝ)⁻¹) - D / 2)) := by
    rw [Real.exp_sub]
    have hxs := inverse_sqrt_exp_product X D hX
    rw [Real.exp_neg] at hxs
    calc
      _ = (X * (Real.sqrt (X * Real.exp D))⁻¹) *
          (C * (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (n : ℝ) ^ n *
            Real.exp (∑ p : P, (p : ℝ)⁻¹)) := by ring
      _ = _ := by rw [hxs]; ring
  exact he ▸ hb

end Ostmann

end OAI

end
