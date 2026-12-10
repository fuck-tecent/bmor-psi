import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.TypeIProofA

/-! Block (c) (owner KTc3): the multiplier set of a family (separation, coprimality,
`∑ 1/a`, size) and an eventual inequality. -/

namespace KcSec10.TypeI

open Finset
open scoped BigOperators Classical

section
variable {N k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ}

lemma fam_chain (hF : KcThm26.Family N k lam B θ₂) (h1 : 0 ≤ lam 1) :
    ∀ j, 1 ≤ j → j ≤ k → 0 ≤ lam j ∧ ∀ i, 1 ≤ i → i < j → 7 * lam i ≤ lam j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; exact ⟨h1, fun i hi hij => absurd hij (by omega)⟩
  | succ j hj ih =>
    intro hjk
    obtain ⟨h0, hlt⟩ := ih (by omega)
    have hs : 7 * lam j ≤ lam (j + 1) := hF.2.2 j hj (by omega)
    refine ⟨by linarith, fun i hi hij => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · have := hlt i hi h; linarith
    · subst h; exact hs

lemma fam_sep (hF : KcThm26.Family N k lam B θ₂) (h1 : 0 ≤ lam 1) :
    ∀ i j : Fin k, i < j → 2 * lam ((i : ℕ) + 1) ≤ lam ((j : ℕ) + 1) := by
  intro i j hij
  have hij' : (i : ℕ) < j := hij
  have hj := j.2
  have h7 := (fam_chain hF h1 ((j : ℕ) + 1) (by omega) (by omega)).2 ((i : ℕ) + 1) (by omega)
    (by omega)
  have h0 := (fam_chain hF h1 ((i : ℕ) + 1) (by omega) (by omega)).1
  linarith

lemma fam_le (hF : KcThm26.Family N k lam B θ₂) (h1 : 0 ≤ lam 1) (i : Fin k) :
    0 ≤ lam ((i : ℕ) + 1) ∧ lam ((i : ℕ) + 1) ≤ Real.log (N : ℝ) ^ θ₂ := by
  have hi := i.2
  have h0 := (fam_chain hF h1 ((i : ℕ) + 1) (by omega) (by omega)).1
  refine ⟨h0, ?_⟩
  by_cases h : (i : ℕ) + 1 = k
  · rw [h]; exact hF.2.1
  · have h7 := (fam_chain hF h1 k (by omega) le_rfl).2 ((i : ℕ) + 1) (by omega) (by omega)
    linarith [hF.2.1]

lemma aset_facts (hF : KcThm26.Family N k lam B θ₂) (h1 : 0 ≤ lam 1) {a : ℕ}
    (ha : a ∈ KcThm114.Aset N k lam) :
    1 ≤ a ∧ Nat.Coprime a N ∧
      (a : ℝ) ≤ Real.exp (2 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂) ∧ a.primeFactors.card = k := by
  have hsep := fam_sep hF h1
  have hmem := Finset.mem_filter.mp ha
  refine ⟨(Finset.mem_Icc.mp hmem.1).1, ?_, ?_, hmem.2.2.1⟩
  · obtain ⟨g, hg, hag⟩ := aset_struct hsep ha
    rw [hag]
    apply Nat.Coprime.prod_left
    intro i _
    obtain ⟨_, hp, hnd, _⟩ := Finset.mem_filter.mp (hg i)
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hnd
  · refine le_trans (aset_le hsep ha) ?_
    calc ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1))
        ≤ ∏ _i : Fin k, Real.exp (2 * Real.log (N : ℝ) ^ θ₂) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun i _ => Real.exp_le_exp.mpr (by linarith [(fam_le hF h1 i).2]))
      _ = Real.exp (2 * Real.log (N : ℝ) ^ θ₂) ^ k := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = Real.exp (2 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂) := by
          rw [← Real.exp_nat_mul]; ring_nf

lemma sum_inv_S_le (hF : KcThm26.Family N k lam B θ₂) (h1 : 0 ≤ lam 1)
    (hL1 : 1 ≤ Real.log (N : ℝ)) (hθ : θ₂ ≤ 1) {S : Finset ℕ} (hS : S ⊆ KcThm114.Aset N k lam) :
    ∑ a ∈ S, (1 : ℝ) / (a : ℝ) ≤ (3 * Real.log (N : ℝ)) ^ k := by
  have hsep := fam_sep hF h1
  calc ∑ a ∈ S, (1 : ℝ) / (a : ℝ) ≤ ∑ a ∈ KcThm114.Aset N k lam, (1 : ℝ) / (a : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
    _ ≤ ∏ i, ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ) := sum_inv_aset_le hsep
    _ ≤ ∏ _i : Fin k, 3 * Real.log (N : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        intro i _
        have h2 := sum_inv_markSet_le (N := N) (lam := lam) i (fam_le hF h1 i).1
        have h3 := (fam_le hF h1 i).2
        have h4 : Real.log (N : ℝ) ^ θ₂ ≤ Real.log (N : ℝ) := by
          calc Real.log (N : ℝ) ^ θ₂ ≤ Real.log (N : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hL1 hθ
            _ = Real.log (N : ℝ) := Real.rpow_one _
        linarith
    _ = (3 * Real.log (N : ℝ)) ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma card_S_le (hF : KcThm26.Family N k lam B θ₂) (h1 : 0 ≤ lam 1) {S : Finset ℕ}
    (hS : S ⊆ KcThm114.Aset N k lam) :
    (S.card : ℝ) ≤ Real.exp (2 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂) := by
  set M := Real.exp (2 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂)
  have hsub : S ⊆ Finset.Icc 1 ⌊M⌋₊ := by
    intro a haS
    obtain ⟨ha1, _, haM, _⟩ := aset_facts hF h1 (hS haS)
    exact Finset.mem_Icc.mpr ⟨ha1, Nat.le_floor haM⟩
  have := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at this
  exact le_trans (by exact_mod_cast this) (Nat.floor_le (by positivity))

end

/-- `c L^θ ≤ ε L` for large `L` when `θ < 1`. -/
lemma ev_pow_le (c θ ε : ℝ) (hc : 0 ≤ c) (hθ : θ < 1) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → c * L ^ θ ≤ ε * L := by
  set M := (c / ε) ^ (1 / (1 - θ)) with hM
  refine ⟨max 1 M, le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL0 : 0 < L := by linarith
  have hM0 : 0 ≤ M := by positivity
  have hpow : c / ε ≤ L ^ (1 - θ) := by
    have h1 : M ^ (1 - θ) = c / ε := by
      rw [hM, one_div, Real.rpow_inv_rpow (by positivity) (by linarith)]
    rw [← h1]
    exact Real.rpow_le_rpow hM0 (le_trans (le_max_right _ _) hL) (by linarith)
  have hsplit : L = L ^ θ * L ^ (1 - θ) := by
    rw [← Real.rpow_add hL0]; simp
  have hLθ : 0 ≤ L ^ θ := by positivity
  calc c * L ^ θ = ε * (c / ε) * L ^ θ := by field_simp
    _ ≤ ε * L ^ (1 - θ) * L ^ θ := by gcongr
    _ = ε * (L ^ θ * L ^ (1 - θ)) := by ring
    _ = ε * L := by rw [← hsplit]

end KcSec10.TypeI
