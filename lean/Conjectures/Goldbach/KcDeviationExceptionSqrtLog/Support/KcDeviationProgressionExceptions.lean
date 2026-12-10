import Mathlib
import Conjectures.Goldbach.KcDeviationExceptionSqrtLog.Support.KcDeviationMomentInequality
/-
Source module: Conjectures.Goldbach.KcDeviationProgressionExceptions
Original SHA256: 485156672d89d4d6dc3a0726b29a5d6f5b5b72cafcf45ff725e46af00cd05136
Change: package-local imports only. All original declarations and attribution below are retained.
-/

open scoped BigOperators

/-!
Uniform progression bound for Goldbach exceptions, as a corollary of the first moment inequality.

The verified module `Conjectures.Goldbach.KcDeviationMomentInequality` bounds the additive energy
of every nonempty finite set of even non-Goldbach integers that lies on a progression of length
at least two inside a dyadic window, provided the whole progression lies in the window.  At
exponent one the energy equals the cardinality, which gives the bound for such progressions.

For an arbitrary progression only the indices of the counted terms matter.  The block between the
least and the greatest such index is a sub-progression lying in the window (monotonicity along the
progression), it has at most as many terms as the original one, and it carries the image of the
counted indices, a map that is injective when the common difference is nonzero.  A block of
length one is handled by the trivial bound.
-/

/-- The first energy of a finite set of integers is its cardinality. -/
private theorem moment_one (B : Finset ℤ)
    (inst : (x y : Fin 1 → ℤ) → Decidable (∑ i : Fin 1, x i = ∑ i : Fin 1, y i)) :
    (∑ x ∈ Fintype.piFinset (fun _ : Fin 1 => B), ∑ y ∈ Fintype.piFinset (fun _ : Fin 1 => B),
      @ite ℝ (∑ i : Fin 1, x i = ∑ i : Fin 1, y i) (inst x y) 1 0) = (B.card : ℝ) := by
  have key : ∀ x : Fin 1 → ℤ, x ∈ Fintype.piFinset (fun _ : Fin 1 => B) →
      (∑ y ∈ Fintype.piFinset (fun _ : Fin 1 => B),
        @ite ℝ (∑ i : Fin 1, x i = ∑ i : Fin 1, y i) (inst x y) 1 0) = 1 := by
    intro x hx
    rw [Finset.sum_eq_single_of_mem x hx]
    · simp
    · intro y hy hxy
      split
      · rename_i hc
        rw [Fin.sum_univ_one, Fin.sum_univ_one] at hc
        exact absurd (funext fun i => by rw [Fin.subsingleton_one.elim i 0]; exact hc.symm) hxy
      · rfl
  rw [Finset.sum_congr rfl key]
  simp [Fintype.card_piFinset]

theorem Conjectures.Goldbach.KcDeviationProgressionExceptions : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 3 ≤ N → ∀ (a d : ℤ) (m : ℕ), d ≠ 0 → ((Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ); N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = n)).card ≤ C * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3) := by
  classical
  obtain ⟨C, hC1, hH⟩ := Conjectures.Goldbach.KcDeviationMomentInequality
  refine ⟨C, by linarith, ?_⟩
  intro N hN a d m hd
  have h1N : (1 : ℝ) < 3 * N := by linarith
  have hlog : 0 < Real.log (3 * N) := Real.log_pos h1N
  have hlog1 : (1 : ℝ) ≤ Real.log (3 * N) := by
    have h9 : (1 : ℝ) ≤ Real.log 9 := by
      by_contra h
      have h1 : Real.log 9 < 1 := lt_of_not_ge h
      have h2 : (9 : ℝ) ≤ Real.exp 1 := (Real.log_le_iff_le_exp (by norm_num)).mp h1.le
      linarith [Real.exp_one_lt_three]
    exact h9.trans (Real.log_le_log (by norm_num) (by linarith))
  -- the set of indices whose terms are counted
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ, S = (Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ); N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = n) := ⟨_, rfl⟩
  rw [← hSdef]
  by_cases hne : S.Nonempty
  · have hk₁mem : S.min' hne ∈ S := S.min'_mem hne
    have hk₂mem : S.max' hne ∈ S := S.max'_mem hne
    have hk₁le : ∀ k ∈ S, S.min' hne ≤ k := fun k hk => S.min'_le k hk
    have hlek₂ : ∀ k ∈ S, k ≤ S.max' hne := fun k hk => S.le_max' k hk
    have hmem := fun (k : ℕ) (hk : k ∈ S) => (Finset.mem_filter.mp (hSdef ▸ hk))
    have hwin := fun (k : ℕ) (hk : k ∈ S) => (hmem k hk).2
    have hrange := fun (k : ℕ) (hk : k ∈ S) => (Finset.mem_range.mp (hmem k hk).1)
    set k₁ : ℕ := S.min' hne with hk₁
    set k₂ : ℕ := S.max' hne with hk₂
    have hk₁lek₂ : k₁ ≤ k₂ := hk₁le k₂ hk₂mem
    set m' : ℕ := k₂ - k₁ + 1 with hm'
    set a' : ℤ := a + d * (k₁ : ℤ) with ha'
    -- the block from index k₁ to index k₂ lies inside the window
    have hAP' : ∀ k : ℕ, k ∈ Finset.range m' →
        N ≤ ((a' + d * (k : ℤ) : ℤ) : ℝ) ∧ ((a' + d * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N := by
      intro k hk
      have hkm : k₁ + k ≤ k₂ := by
        have := Finset.mem_range.mp hk
        omega
      have ht : a' + d * (k : ℤ) = a + d * ((k₁ + k : ℕ) : ℤ) := by
        simp only [ha']
        push_cast
        ring
      have e1 := hwin k₁ hk₁mem
      have e2 := hwin k₂ hk₂mem
      have e1a := e1.1
      have e1b := e1.2.1
      have e2a := e2.1
      have e2b := e2.2.1
      have c1 : ((k₁ : ℕ) : ℝ) ≤ ((k₁ + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k₁ k
      have c2 : (((k₁ + k : ℕ) : ℕ) : ℝ) ≤ ((k₂ : ℕ) : ℝ) := by exact_mod_cast hkm
      push_cast at e1a e1b e2a e2b
      rw [ht]
      push_cast
      by_cases hd0 : 0 ≤ d
      · have hd0' : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd0
        have p1 := mul_le_mul_of_nonneg_left c1 hd0'
        have p2 := mul_le_mul_of_nonneg_left c2 hd0'
        push_cast at p1 p2
        constructor <;> linarith
      · have hd1 : (d : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hd0)
        have p1 := mul_le_mul_of_nonpos_right c1 hd1.le
        have p2 := mul_le_mul_of_nonpos_right c2 hd1.le
        push_cast at p1 p2
        constructor <;> linarith
    -- the image set
    set B : Finset ℤ := S.image (fun k : ℕ => a + d * (k : ℤ)) with hB
    have hBne : B.Nonempty := by
      rw [hB]
      exact Finset.image_nonempty.mpr hne
    have hcard : B.card = S.card := by
      rw [hB]
      refine Finset.card_image_iff.mpr ?_
      intro x hx y hy hxy
      have hx' : x ∈ S := Finset.mem_coe.mp hx
      have hy' : y ∈ S := Finset.mem_coe.mp hy
      have h : d * (x : ℤ) = d * (y : ℤ) := by linarith
      have := mul_left_cancel₀ hd h
      exact_mod_cast this
    have hB : ∀ n ∈ B, ∃ k : ℕ, k ∈ Finset.range m' ∧ n = a' + d * (k : ℤ) ∧ Even n ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = n := by
      intro n hn
      rw [hB] at hn
      obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp hn
      refine ⟨k - k₁, ?_, ?_, (hwin k hkS).2.2.1, (hwin k hkS).2.2.2⟩
      · have hk₂ : k ≤ k₂ := hlek₂ k hkS
        have : k - k₁ < m' := by
          simp only [hm']
          omega
        exact Finset.mem_range.mpr this
      · have hk : k₁ ≤ k := hk₁le k hkS
        have hk1 : ((k₁ : ℕ) : ℤ) + ((k - k₁ : ℕ) : ℤ) = (k : ℤ) := by
          exact_mod_cast Nat.add_sub_cancel' hk
        simp only [ha']
        calc a + d * (k : ℤ) = a + d * (((k₁ : ℕ) : ℤ) + ((k - k₁ : ℕ) : ℤ)) := by rw [hk1]
          _ = (a + d * (k₁ : ℤ)) + d * ((k - k₁ : ℕ) : ℤ) := by ring
    have hsub : S ⊆ Finset.Icc k₁ k₂ := fun k hk => Finset.mem_Icc.mpr ⟨hk₁le k hk, hlek₂ k hk⟩
    have hcardS : S.card ≤ m' := by
      have h1 : S.card ≤ (Finset.Icc k₁ k₂).card := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      simp only [hm']
      omega
    have hm'le : m' ≤ m := by
      have h2 := hrange k₂ hk₂mem
      simp only [hm']
      omega
    by_cases hm'2 : 2 ≤ m'
    · -- the moment inequality at exponent one
      have hM := hH N hN a' d m' hd hm'2 hAP' B hBne hB 1 (by norm_num)
      rw [moment_one] at hM
      simp only [Nat.mul_one, pow_one] at hM
      have hb : (1 : ℝ) ≤ (B.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hBne
      have hD : (0 : ℝ) < Real.sqrt ((m' : ℕ) : ℝ) * Real.log (3 * N) * (C * (Real.log (3 * N)) ^ 2) := by
        positivity
      have hM2 : (B.card : ℝ) ^ 2 ≤ (B.card : ℝ) * (Real.sqrt ((m' : ℕ) : ℝ) * Real.log (3 * N) * (C * (Real.log (3 * N)) ^ 2)) :=
        (div_le_iff₀ hD).mp hM
      have hle : (B.card : ℝ) ≤ Real.sqrt ((m' : ℕ) : ℝ) * Real.log (3 * N) * (C * (Real.log (3 * N)) ^ 2) := by
        refine le_of_mul_le_mul_left (a := (B.card : ℝ))
          (c := Real.sqrt ((m' : ℕ) : ℝ) * Real.log (3 * N) * (C * (Real.log (3 * N)) ^ 2)) ?_ ?_
        · rw [pow_two] at hM2
          exact hM2
        · linarith
      have hsq : Real.sqrt ((m' : ℕ) : ℝ) ≤ Real.sqrt ((m : ℕ) : ℝ) := by
        exact Real.sqrt_le_sqrt (by exact_mod_cast hm'le)
      have hsC : C * Real.sqrt ((m' : ℕ) : ℝ) ≤ C * Real.sqrt ((m : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsq (by linarith)
      have hstep : C * Real.sqrt ((m' : ℕ) : ℝ) * (Real.log (3 * N)) ^ 3 ≤
          C * Real.sqrt ((m : ℕ) : ℝ) * (Real.log (3 * N)) ^ 3 := by
        exact mul_le_mul_of_nonneg_right hsC (by positivity)
      rw [← hcard]
      have hr : Real.sqrt ((m' : ℕ) : ℝ) * Real.log (3 * N) * (C * (Real.log (3 * N)) ^ 2) =
          C * Real.sqrt ((m' : ℕ) : ℝ) * (Real.log (3 * N)) ^ 3 := by ring
      rw [hr] at hle
      linarith
    · -- a block of length one needs no moment inequality
      have hm1 : (1 : ℕ) ≤ m := by
        have h2 := hrange k₁ hk₁mem
        simp only [hm'] at hm'2
        omega
      have hs1 : (1 : ℝ) ≤ Real.sqrt ((m : ℕ) : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg m)]
        simpa using hm1
      have hp : (1 : ℝ) ≤ (Real.log (3 * N)) ^ 3 := by
        have h2 : (1 : ℝ) ≤ Real.log (3 * N) * Real.log (3 * N) := by
          simpa using mul_le_mul hlog1 hlog1 (by linarith) (by linarith)
        have h3 : (0 : ℝ) ≤ (Real.log (3 * N) - 1) * (Real.log (3 * N) * Real.log (3 * N)) :=
          mul_nonneg (sub_nonneg.mpr hlog1) (by positivity)
        nlinarith
      have hcs : (1 : ℝ) ≤ C * Real.sqrt ((m : ℕ) : ℝ) * (Real.log (3 * N)) ^ 3 := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ C * Real.sqrt ((m : ℕ) : ℝ) := mul_le_mul hC1 hs1 (by norm_num) (by linarith)
          _ ≤ C * Real.sqrt ((m : ℕ) : ℝ) * (Real.log (3 * N)) ^ 3 :=
            le_mul_of_one_le_right (by positivity) hp
      have hsmall : S.card ≤ 1 := by
        simp only [hm'] at hm'2
        have : S.card ≤ k₂ - k₁ + 1 := hcardS
        omega
      have : (S.card : ℝ) ≤ 1 := by exact_mod_cast hsmall
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
