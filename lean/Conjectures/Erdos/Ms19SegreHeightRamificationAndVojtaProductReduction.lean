import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private lemma ms19_not_dvd_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) {p : ℤ}
    (hp : Prime p) (h : ∀ i ∈ s, ¬ (p ∣ f i)) : ¬ (p ∣ s.prod f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hdvd
    rcases hp.dvd_or_dvd hdvd with h1 | h2
    · exact h a (Finset.mem_insert_self a s) h1
    · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) h2

private lemma ms19_natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (s.prod f).natAbs = s.prod (fun i => (f i).natAbs) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

theorem Conjectures.Erdos.Ms19SegreHeightRamificationAndVojtaProductReduction : ((∀ (m : ℕ) (u v : Fin m → ℤ),
  1 ≤ m →
  (∀ i : Fin m, Int.gcd (u i) (v i) = 1) →
  let segre : (Fin m → Bool) → ℤ := fun eps =>
    Finset.univ.prod (fun i : Fin m => if eps i then u i else v i)
  let supPair : Fin m → ℕ := fun i => max (u i).natAbs (v i).natAbs
  (∀ p : ℕ, p.Prime → ∃ eps : Fin m → Bool, ¬ ((p : ℤ) ∣ segre eps)) ∧
  Real.log ((((Finset.univ : Finset (Fin m → Bool)).sup
    (fun eps => (segre eps).natAbs) : ℕ) : ℝ)) =
    (Finset.univ : Finset (Fin m)).sum (fun i => Real.log ((supPair i : ℕ) : ℝ))) ∧
(∀ (dF r : ℕ) (V : Finset ℕ) (q : ℕ → ℕ) (W : ℕ → Finset ℕ)
   (e f delta : ℕ → ℕ → ℕ),
  1 ≤ dF → 1 ≤ r →
  (∀ v ∈ V, 2 ≤ q v) →
  (∀ v ∈ V,
    (∀ w ∈ W v, 1 ≤ e v w ∧ 1 ≤ f v w ∧ e v w - 1 ≤ delta v w) ∧
    (W v).sum (fun w => e v w * f v w) = r) →
  let dE : ℕ := r * dF
  (1 / (dF : ℝ)) * V.sum (fun v => Real.log (q v : ℝ)) -
    (1 / (dE : ℝ)) * V.sum (fun v =>
      (W v).sum (fun w => (f v w : ℝ) * Real.log (q v : ℝ))) ≤
    (1 / (dE : ℝ)) * V.sum (fun v =>
      (W v).sum (fun w => (delta v w : ℝ) * (f v w : ℝ) * Real.log (q v : ℝ)))) ∧
(∀ (K : Type) [Field K] [CharZero K] (β : ℕ → Type)
   (degree : ∀ m, β m → ℕ) (coord : ∀ m, β m → Fin m → K)
   (height : ∀ m, β m → Fin m → ℝ) (disc unionCount : ∀ m, β m → ℝ),
  (∀ m D : ℕ, 1 ≤ m → 1 ≤ D → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, ∃ Z : Set (MvPolynomial (Fin m) ℚ), (∃ G ∈ Z, G ≠ 0) ∧
      ∀ x : β m, degree m x ≤ D → (∃ G ∈ Z, MvPolynomial.aeval (coord m x) G ≠ 0) →
        (Finset.univ.sum (fun i : Fin m => height m x i)) ≤
          disc m x + unionCount m x + ε * (Finset.univ.sum (fun i : Fin m => height m x i)) + C) →
  ∀ m D : ℕ, 1 ≤ m → 1 ≤ D →
    ∃ C : ℝ, 0 < C ∧ ∃ G : MvPolynomial (Fin m) ℚ, G ≠ 0 ∧
      ∀ x : β m, degree m x ≤ D → MvPolynomial.aeval (coord m x) G ≠ 0 →
        (1 / 2 : ℝ) * (Finset.univ.sum (fun i : Fin m => height m x i)) ≤
          disc m x + unionCount m x + C)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m u v _hm hgcd
    dsimp only
    constructor
    · intro p hp
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hnotboth : ∀ i : Fin m, ¬ ((p : ℤ) ∣ u i) ∨ ¬ ((p : ℤ) ∣ v i) := by
        intro i
        by_contra h
        have hpu : (p : ℤ) ∣ u i := by
          by_contra h1
          exact h (Or.inl h1)
        have hpv : (p : ℤ) ∣ v i := by
          by_contra h2
          exact h (Or.inr h2)
        have hpu' : p ∣ (u i).natAbs := Int.natCast_dvd.mp hpu
        have hpv' : p ∣ (v i).natAbs := Int.natCast_dvd.mp hpv
        have hpg : p ∣ Int.gcd (u i) (v i) := Nat.dvd_gcd hpu' hpv'
        rw [hgcd i] at hpg
        exact hp.not_dvd_one hpg
      refine ⟨fun i => decide (¬ ((p : ℤ) ∣ u i)), ?_⟩
      refine ms19_not_dvd_prod Finset.univ _ hpZ ?_
      intro i _
      by_cases hpu : (p : ℤ) ∣ u i
      · simp only [hpu, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        rcases hnotboth i with h1 | h2
        · exact False.elim (h1 hpu)
        · exact h2
      · simp only [hpu, not_false_eq_true, decide_true, ↓reduceIte]
    · have hsup_eq : (Finset.univ : Finset (Fin m → Bool)).sup
          (fun eps => (Finset.univ.prod (fun i : Fin m => if eps i then u i else v i)).natAbs) =
          Finset.univ.prod (fun i : Fin m => max (u i).natAbs (v i).natAbs) := by
        apply le_antisymm
        · refine Finset.sup_le ?_
          intro eps _
          rw [ms19_natAbs_prod]
          refine Finset.prod_le_prod' ?_
          intro i _
          cases eps i
          · exact le_max_right _ _
          · exact le_max_left _ _
        · let eps0 : Fin m → Bool := fun i => decide ((v i).natAbs ≤ (u i).natAbs)
          have hle := Finset.le_sup (f := fun eps : Fin m → Bool =>
            (Finset.univ.prod (fun i : Fin m => if eps i then u i else v i)).natAbs)
            (Finset.mem_univ eps0)
          refine le_trans (le_of_eq ?_) hle
          rw [ms19_natAbs_prod]
          refine Finset.prod_congr rfl ?_
          intro i _
          dsimp only [eps0]
          by_cases h : (v i).natAbs ≤ (u i).natAbs
          · simp [h, max_eq_left h]
          · simp [h, max_eq_right (le_of_not_ge h)]
      rw [hsup_eq, Nat.cast_prod]
      refine Real.log_prod ?_
      intro i _
      have hpos : 0 < max (u i).natAbs (v i).natAbs := by
        by_contra h0
        have hz : max (u i).natAbs (v i).natAbs = 0 := Nat.eq_zero_of_not_pos h0
        have hu0 : (u i).natAbs = 0 := Nat.eq_zero_of_le_zero (le_trans (le_max_left _ _) hz.le)
        have hv0 : (v i).natAbs = 0 := Nat.eq_zero_of_le_zero (le_trans (le_max_right _ _) hz.le)
        have hg := hgcd i
        simp [Int.gcd, hu0, hv0] at hg
      exact Nat.cast_ne_zero.mpr hpos.ne'
  · intro dF r V q W e f delta hdF hr hq hW
    dsimp only
    have hdF_pos : (0 : ℝ) < (dF : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdE_pos : (0 : ℝ) < ((r * dF : ℕ) : ℝ) := by positivity
    have h1 : (1 / (dF : ℝ)) * V.sum (fun v => Real.log (q v : ℝ)) =
        (1 / ((r * dF : ℕ) : ℝ)) *
          V.sum (fun v => (W v).sum (fun w => (e v w : ℝ) * (f v w : ℝ) * Real.log (q v : ℝ))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro v hv
      have hsum_r : ((W v).sum (fun w => (e v w : ℝ) * (f v w : ℝ))) = (r : ℝ) := by
        have hnat := (hW v hv).2
        have hcast : (((W v).sum (fun w => e v w * f v w) : ℕ) : ℝ) = (r : ℝ) := by
          exact_mod_cast hnat
        simpa [Nat.cast_sum, Nat.cast_mul] using hcast
      rw [← Finset.sum_mul, hsum_r, Nat.cast_mul]
      field_simp [hdF_pos.ne', hr_pos.ne']
    rw [h1, ← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum ?_
    intro v hv
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum ?_
    intro w hw
    have hlog_nn : 0 ≤ Real.log (q v : ℝ) := by
      apply Real.log_nonneg
      have hq2 : (2 : ℝ) ≤ (q v : ℝ) := by exact_mod_cast hq v hv
      linarith
    have ⟨he1, _hf1, hdel⟩ := (hW v hv).1 w hw
    have hsub : (e v w : ℝ) - 1 ≤ (delta v w : ℝ) := by
      have hcast : ((e v w - 1 : ℕ) : ℝ) ≤ (delta v w : ℝ) := by exact_mod_cast hdel
      rw [Nat.cast_sub he1, Nat.cast_one] at hcast
      exact hcast
    have hf_nn : (0 : ℝ) ≤ (f v w : ℝ) := Nat.cast_nonneg _
    have hfactor : (e v w : ℝ) * (f v w : ℝ) * Real.log (q v : ℝ) -
        (f v w : ℝ) * Real.log (q v : ℝ) =
        ((e v w : ℝ) - 1) * ((f v w : ℝ) * Real.log (q v : ℝ)) := by ring
    rw [hfactor]
    have hmul_nn : 0 ≤ (f v w : ℝ) * Real.log (q v : ℝ) := mul_nonneg hf_nn hlog_nn
    have hle := mul_le_mul_of_nonneg_right hsub hmul_nn
    linarith
  · intro K _ _ β degree coord height disc unionCount hmain m D hm hD
    obtain ⟨C0, Z, ⟨G, hGZ, hGne⟩, hbound⟩ := hmain m D hm hD (1 / 2) (by norm_num)
    refine ⟨max C0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), G, hGne, ?_⟩
    intro x hdeg hne
    have hb := hbound x hdeg ⟨G, hGZ, hne⟩
    have hC : C0 ≤ max C0 1 := le_max_left _ _
    linarith
