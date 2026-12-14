import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiTwoPointMain

open Finset Filter

-- Insert the least index last. All old constraints then use two larger indices.
private theorem assignSigns (L : ℕ → ℝ) (hL : ∀ j, L j = 1 ∨ L j = -1)
    (s : Finset ℕ) (b : ℕ → ℝ) (hb : ∀ j ∈ s, b j = 1 ∨ b j = -1) :
    ∃ v : ℕ → ℝ, (∀ j, v j = 1 ∨ v j = -1) ∧
      (∀ j, j ∉ s → v j = L j) ∧ (∀ j ∈ s, v j * v (j+2) = b j) := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨L, hL, fun _ _ => rfl, by simp⟩
  | insert i s hmin ih =>
    obtain ⟨u, hu, hout, hprod⟩ := ih (fun j hj => hb j (mem_insert_of_mem hj))
    refine ⟨fun j => if j = i then b i * u (i+2) else u j, ?_, ?_, ?_⟩
    · intro j
      dsimp only
      by_cases hji : j = i
      · rw [ite_eq_left hji, ← sq_eq_one_iff, mul_pow,
          sq_eq_one_iff.mpr (hb i (mem_insert_self i s)), sq_eq_one_iff.mpr (hu _), one_mul]
      · rw [ite_eq_right hji]
        exact hu j
    · intro j hj
      dsimp only
      rw [mem_insert, not_or] at hj
      rw [ite_eq_right hj.1, hout j hj.2]
    · intro j hj
      dsimp only
      rcases mem_insert.mp hj with rfl | hj
      · rw [ite_eq_left rfl, ite_eq_right (by omega : j+2 ≠ j), mul_assoc, ← sq, sq_eq_one_iff.mpr (hu _), mul_one]
      · have hij := hmin j hj
        rw [ite_eq_right (ne_of_gt hij), ite_eq_right (by omega : j+2 ≠ i), hprod j hj]

-- Only the terms with at least one endpoint in s can change.
private theorem correlationChange (L v : ℕ → ℝ) (s : Finset ℕ) (X h : ℕ)
    (hs : s ⊆ Icc 1 X) (hL : ∀ j, |L j| = 1) (hv : ∀ j, |v j| = 1)
    (hout : ∀ j, j ∉ s → v j = L j) :
    |(∑ j ∈ Icc 1 X, v j * v (j+h)) - ∑ j ∈ Icc 1 X, L j * L (j+h)| ≤
      4 * (s.card : ℝ) := by
  let t := (Icc 1 X).filter fun j => j+h ∈ s
  have ht : t.card ≤ s.card := by
    apply card_le_card_of_injOn (fun j => j+h)
    · exact fun _ hj => (mem_filter.mp hj).2
    · exact fun _ _ _ _ he => Nat.add_right_cancel he
  have hcard : ((s ∪ t).card : ℝ) ≤ (s.card : ℝ) + (s.card : ℝ) := by
    exact_mod_cast (card_union_le s t).trans (Nat.add_le_add_left ht s.card)
  let d := fun j => v j * v (j+h) - L j * L (j+h)
  have hsum : ∑ j ∈ s ∪ t, d j = ∑ j ∈ Icc 1 X, d j := by
    refine sum_subset (union_subset hs (filter_subset _ _)) ?_
    intro j hj hnot
    have hj₁ : j ∉ s := fun hjs => hnot (mem_union_left _ hjs)
    have hj₂ : j+h ∉ s := fun hjs => hnot (mem_union_right _ (mem_filter.mpr ⟨hj, hjs⟩))
    simp only [d, hout j hj₁, hout (j+h) hj₂, sub_self]
  rw [← sum_sub_distrib]
  change |∑ j ∈ Icc 1 X, d j| ≤ _
  rw [← hsum]
  calc
    _ ≤ ∑ j ∈ s ∪ t, |d j| := abs_sum_le_sum_abs _ _
    _ ≤ (s ∪ t).card • (2 : ℝ) := by
      apply sum_le_card_nsmul
      intro j _
      exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul, hv, hv, hL, hL]; norm_num)
    _ ≤ 4 * (s.card : ℝ) := by rw [nsmul_eq_mul]; linarith

-- Use the affine forms j and j+h. Both arguments are positive on the sum,
-- so the value chosen for the Liouville function at zero is immaterial.
private theorem fixedShift (h : ℕ) (hh : 0 < h) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      |∑ j ∈ Icc 1 X, (-1:ℝ)^j.primeFactorsList.length *
        (-1:ℝ)^(j+h).primeFactorsList.length| ≤ ε * X := by
  obtain ⟨c, hc, hs⟩ := Conjectures.EmberEdisonNumberTheory.OaiTwoPointMain.1
  obtain ⟨C, hC, hbound⟩ := hs 1 1 0 h (by decide) (by decide) (by simpa using hh.ne')
  have hlim : Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (eventually_ge_atTop (C / ε)))
  refine ⟨max 3 N, fun X hX => ?_⟩
  obtain ⟨h3, hn⟩ := max_le_iff.mp hX
  have hratio : C / ε ≤ (Real.log (X : ℝ)) ^ c := hN X hn
  have hcast (n : ℕ) (hn' : n ≠ 0) :
      (((-1 : ℝ)^n.primeFactorsList.length : ℝ) : ℂ) =
        (ArithmeticFunction.liouville n : ℂ) := by
    rw [ArithmeticFunction.liouville_apply hn', ArithmeticFunction.cardFactors_apply]
    simp only [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hb := hbound (X : ℝ) (by exact_mod_cast h3)
  simp only [Nat.floor_natCast, one_mul, add_zero] at hb
  refine le_trans ?_ (hb.trans ?_)
  · rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
    apply le_of_eq
    congr 1
    refine sum_congr rfl ?_
    intro j hj
    have hj' := (mem_Icc.mp hj).1
    rw [Complex.ofReal_mul, hcast j (by omega), hcast (j+h) (by omega)]
  · rw [mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg X)
    exact (div_le_iff₀ ((div_pos hC hε).trans_le hratio)).mpr ((div_le_iff₀' hε).mp hratio)

theorem Conjectures.TwinPrimes.RedThinShiftProductsPrescribedSigns : (by
  classical
  exact
    let L := fun j : ℕ => (-1:ℝ)^j.primeFactorsList.length
    let S := fun (v : ℕ → ℝ) (X h : ℕ) => ∑ j ∈ Finset.Icc 1 X, v j * v (j+h)
    ∀ A : ℕ → Finset ℕ, (∀ X, A X ⊆ Finset.Icc 1 X) →
      (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀, ((A X).card:ℝ) ≤ ε*X) →
      ∀ b : ℕ → ℕ → ℝ, (∀ X, ∀ j ∈ A X, b X j = 1 ∨ b X j = -1) →
      ∃ v : ℕ → ℕ → ℝ,
       (∀ X j, v X j = 1 ∨ v X j = -1) ∧
       (∀ X j, j ∉ A X → v X j = L j) ∧
       (∀ X, ∀ j ∈ A X, v X j * v X (j+2) = b X j) ∧
       (∀ X h, |S (v X) X h - S L X h| ≤ 4*((A X).card:ℝ)) ∧
       ∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
         |S (v X) X h| ≤ ε*X) := by
  intro L S A hA hthin b hb
  have hL : ∀ j, L j = 1 ∨ L j = -1 := fun j => neg_one_pow_eq_or ℝ _
  choose v hv hout hprod using fun X => assignSigns L hL (A X) (b X) (hb X)
  have hchange (X h : ℕ) : |S (v X) X h - S L X h| ≤ 4 * ((A X).card : ℝ) :=
    correlationChange L (v X) (A X) X h (hA X)
      (fun j => abs_neg_one_pow _) (fun j => (abs_eq (by norm_num)).mpr (hv X j)) (hout X)
  refine ⟨v, hv, hout, hprod, hchange, ?_⟩
  intro h hh ε hε
  obtain ⟨M, hM⟩ := hthin (ε / 8) (by positivity)
  obtain ⟨N, hN⟩ := fixedShift h hh (ε / 2) (by positivity)
  refine ⟨max M N, fun X hX => ?_⟩
  obtain ⟨hm, hn⟩ := max_le_iff.mp hX
  calc
    |S (v X) X h| ≤ |S (v X) X h - S L X h| + |S L X h| := by
      simpa only [sub_zero] using abs_sub_le (S (v X) X h) (S L X h) 0
    _ ≤ 4 * ((A X).card : ℝ) + ε / 2 * X := add_le_add (hchange X h) (hN X hn)
    _ ≤ ε * X := by linarith [hM X hm]
