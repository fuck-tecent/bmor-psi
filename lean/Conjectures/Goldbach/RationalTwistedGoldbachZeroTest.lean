import Mathlib
import Conjectures.Goldbach.RationalTwistedGoldbachZeroTest.Specialize

theorem Conjectures.Goldbach.RationalTwistedGoldbachZeroTest : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)
    ∀ n d : ℕ, 0 < d → ∀ a : ℤ,
      let P := (Finset.Icc 2 n).filter fun p => Nat.Prime p ∧ Nat.Prime (n-p)
      let z := fun p : ℕ => e ((a:ℝ)*p/d)
      let F := ∑ p ∈ P, z p * (Real.log p:ℂ) * (Real.log (n-p:ℕ):ℂ)
      (F=0 ↔ ∀ p ∈ P, p ≠ n-p ∧ z p + z (n-p) = 0) ∧
      (Odd d → (F ≠ 0 ↔ P.Nonempty))) := by
  classical
  intro e n d hd a P z F
  have hP (i : ℕ) (hi : i ∈ P) : Nat.Prime i ∧ Nat.Prime (n-i) :=
    (Finset.mem_filter.mp hi).2
  have flip (i : ℕ) (hi : i ∈ P) : n-(n-i) = i :=
    Nat.sub_sub_self (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
  have mem (i : ℕ) (hi : i ∈ P) : n-i ∈ P := by
    obtain ⟨hp,hq⟩ := hP i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.two_le, Nat.sub_le _ _⟩,
      hq, by rw [flip i hi]; exact hp⟩
  have powZ (i : ℕ) : z i ^ d = 1 := Sesame7.Twists.phase a i d hd
  have alg (i : ℕ) : z i ∈ algebraicClosure ℚ ℂ := by
    exact IsIntegral.of_pow hd (by rw [powZ]; exact isIntegral_one)
  have iffZ : F = 0 ↔ ∀ i ∈ P, i ≠ n-i ∧ z i + z (n-i) = 0 := by
    constructor
    · intro h i hi
      let U : Finset ℕ := {i, n-i}
      let w := fun j : ℕ => if j ∈ U then (1:ℂ) else 0
      have hs := Sesame7.Twists.specialize n P hP z alg h w
      have sub : U ⊆ P := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr (mem i hi))
      have zero : ∑ j ∈ U, z j * w j * w (n-j) = 0 := by
        refine (Finset.sum_subset sub ?_).trans hs
        intro j _ hj
        simp [w, hj]
      have wi : w i = 1 := by simp [w, U]
      have wj : w (n-i) = 1 := by simp [w, U]
      have ne : i ≠ n-i := by
        intro hfix
        have hU : U = {i} := by unfold U; rw [← hfix, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
        rw [hU, Finset.sum_singleton, wi, wj, mul_one, mul_one] at zero
        exact (Complex.exp_ne_zero _) zero
      unfold U at zero
      rw [Finset.sum_pair ne, flip i hi, wi, wj] at zero
      exact ⟨ne, by simpa using zero⟩
    · intro h
      unfold F
      refine Finset.sum_involution (fun i _ => n-i) ?_ (fun i hi _ => (h i hi).1.symm) mem flip
      intro i hi
      rw [flip i hi, eq_neg_of_add_eq_zero_left (h i hi).2]
      ring
  refine ⟨iffZ, fun odd => ⟨?_, ?_⟩⟩
  · intro h
    by_contra hh
    exact h (iffZ.mpr (fun i hi => (hh ⟨i,hi⟩).elim))
  · rintro ⟨i,hi⟩ h
    have hneg := eq_neg_of_add_eq_zero_left (iffZ.mp h i hi).2
    have ho := powZ i
    rw [hneg, odd.neg_pow, powZ] at ho
    norm_num at ho
