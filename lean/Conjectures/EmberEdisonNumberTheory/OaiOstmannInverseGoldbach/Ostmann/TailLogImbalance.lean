import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialPrimeWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailSparsePairSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SummandSizeFiniteInequality

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/LocalizedMultiplicativeSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

 theorem localized_multiplicative_sieve (N Q : ℕ) (hQ : 1 ≤ Q)
    (x h : ℝ) (hh : 0 < h) (W : ℝ → ℂ)
    (hW : ∀ y, 1 ≤ |y| → W y = 0) (a : ℕ → ℂ)
    (F : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hF : ∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ F q, χ.IsPrimitive) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ F q,
      ‖∑ n ∈ Finset.Icc 1 N, a n * W ((x - Real.log n) / h) * χ (n : ZMod q)‖ ^ 2) ≤
        (2 * N * h + (Q : ℝ) ^ 2 + 2) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n * W ((x - Real.log n) / h)‖ ^ 2 := by
  let S : Finset ℕ := (Finset.Icc 1 N).filter fun n : ℕ => W ((x - Real.log n) / h) ≠ 0
  have hS (n : ℕ) (hn : n ∈ S) :
      1 ≤ n ∧ n ≤ N ∧ |Real.log n - x| ≤ h := by
    obtain ⟨hnN, hne⟩ := Finset.mem_filter.mp hn
    have hw : |(x - Real.log n) / h| < 1 := lt_of_not_ge (fun hy => hne (hW _ hy))
    have hh' : |x - Real.log n| < h := by
      rw [abs_div, abs_of_pos hh, div_lt_one hh] at hw
      exact hw
    exact ⟨(Finset.mem_Icc.mp hnN).1, (Finset.mem_Icc.mp hnN).2,
      by rw [abs_sub_comm]; exact hh'.le⟩
  obtain ⟨J, hJ⟩ := log_window_integer_interval S N x h hh.le hS
  have hs := finite_support_multiplicative_sieve S J (⌈2 * N * h⌉₊ + 1) Q
    (by omega) hQ hJ (fun n => a n * W ((x - Real.log n) / h)) F hF
  have hsum {A : Type} [AddCommMonoid A] (g : ℕ → A)
      (hg : ∀ n ∈ Finset.Icc 1 N, W ((x - Real.log n) / h) = 0 → g n = 0) :
      (∑ n ∈ S, g n) = ∑ n ∈ Finset.Icc 1 N, g n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnot
    apply hg n hn
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hn, hne⟩)
  have hpoly (q : ℕ) (χ : DirichletCharacter ℂ q) := hsum (A := ℂ)
    (fun n => a n * W ((x - Real.log n) / h) * χ (n : ZMod q))
    (by intro n _ hn; simp only [hn, mul_zero, zero_mul])
  have henergy := hsum (A := ℝ) (fun n => ‖a n * W ((x - Real.log n) / h)‖ ^ 2)
    (by intro n _ hn; simp [hn])
  simp_rw [hpoly] at hs
  rw [henergy] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (N : ℝ) * h)
  push_cast
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/TailLogImbalance.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem EventuallyPrimeSumset.tail_logarithmic_imbalance_with_disjoint
    (hsize : PublishedSummandSizeBound) {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (C : ℝ) (hM : MertensEstimate C) :
    ∃ N : ℕ, (∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p)) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℝ in atTop,
      ∀ hi : ℕ, (hi : ℝ) = Real.exp L →
      ∀ P : Finset ℕ, P ⊆ Nat.primesLE (tailCollisionCutoff L) →
      (∑ p ∈ P, |Real.log
        (((Finset.range p \ tailSupport A N p).card : ℝ) / (tailSupport A N p).card)| / p) ^ 2 ≤
          4 * tailDefectBudget a C L * primeReciprocalLogConstant C := by
  obtain ⟨N, hN⟩ := h.disjoint_tail_residues
  obtain ⟨a, ha, hlarge⟩ := exists_large_summand_tails hsize hA hB h
  refine ⟨N, hN, a, ha, ?_⟩
  filter_upwards [hlarge, eventual_tailCollisionCutoff N] with L hlarge hcut
  intro hi hhi P hP
  obtain ⟨hsa, hsb, _, _, _⟩ := hlarge hi hhi
  let Q := tailCollisionCutoff L
  let S := tailSupport A N
  let T := fun p => Finset.range p \ tailSupport A N p
  let μ := fun p => residueMass (summandTail A (summandTailCutoff L) hi)
    (fun _ => 1 / ((summandTail A (summandTailCutoff L) hi).card : ℝ)) p
  let ν := fun p => fiberMass (summandTail B (summandTailCutoff L) hi)
    (fun _ => 1 / ((summandTail B (summandTailCutoff L) hi).card : ℝ)) (negativeResidue p)
  have hprime (p) (hp : p ∈ Nat.primesLE Q) := Nat.prime_of_mem_primesLE hp
  have hS (p) (hp : p ∈ Nat.primesLE Q) : (S p).Nonempty :=
    tailSupport_nonempty hA N p (hprime p hp).pos
  have hT (p) (hp : p ∈ Nat.primesLE Q) : (T p).Nonempty :=
    tailSupport_complement_nonempty hB (hprime p hp).pos (hN p (hprime p hp))
  have hcard (p) : (S p).card + (T p).card = p := tailSupport_card_add_complement A N p
  have hb : (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) *
      collisionDefect p (S p) (T p) (μ p) (ν p)) ≤ tailDefectBudget a C L := by
    apply uniform_tail_collision_bound hA hB N (summandTailCutoff L) hi a L C
      ha hcut.1 hcut.2.1 hhi hcut.2.2
      (fun p hp => hN p (hprime p hp))
    · simpa only [positiveSummandTail_card] using hsa
    · simpa only [negativeSummandTail_card] using hsb
    · exact hM.lower
  have hbP : (∑ p ∈ P, Real.log (p : ℝ) *
      collisionDefect p (S p) (T p) (μ p) (ν p)) ≤ tailDefectBudget a C L := by
    apply le_trans _ hb
    apply Finset.sum_le_sum_of_subset_of_nonneg hP
    intro p hp _
    exact mul_nonneg (Real.log_natCast_nonneg p)
      (collisionDefect_nonneg _ _ _ _ (hS p hp) (hT p hp) (hcard p).le)
  exact collision_logarithmic_imbalance hM Q P hP S T μ ν
    (fun p hp => hS p (hP hp)) (fun p hp => hT p (hP hp))
    (fun p _ => hcard p) (tailDefectBudget a C L) hbP

theorem EventuallyPrimeSumset.tail_logarithmic_imbalance
    (hsize : PublishedSummandSizeBound) {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (C : ℝ) (hM : MertensEstimate C) :
    ∃ N : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℝ in atTop,
      ∀ hi : ℕ, (hi : ℝ) = Real.exp L →
      ∀ P : Finset ℕ, P ⊆ Nat.primesLE (tailCollisionCutoff L) →
      (∑ p ∈ P, |Real.log
        (((Finset.range p \ tailSupport A N p).card : ℝ) / (tailSupport A N p).card)| / p) ^ 2 ≤
          4 * tailDefectBudget a C L * primeReciprocalLogConstant C := by
  obtain ⟨N, _, a, ha, hb⟩ := h.tail_logarithmic_imbalance_with_disjoint hsize hA hB C hM
  exact ⟨N, a, ha, hb⟩

end Ostmann

end OAI

end
