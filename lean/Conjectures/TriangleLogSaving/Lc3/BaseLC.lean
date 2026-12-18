import Mathlib

open scoped BigOperators
namespace LC3

noncomputable section

local instance : Fact (Nat.Prime 73) := ⟨by decide⟩

def H (M : ℕ) : ℕ := 2^M
def N (M : ℕ) : ℕ := 4*H M
def n (M x : ℕ) : ℕ := N M/2+2*x+1
def B (M : ℕ) : ℕ := 2*((⌊(Real.log (N M))^((1:ℝ)/10)⌋₊ - 1)/2)+1
def P (M : ℕ) : Finset ℕ := (Finset.range (H M)).filter fun x => (n M x).Prime
def R (M : ℕ) : Finset ℕ := (Finset.range (H M)).filter fun x => N M < (n M x).minFac^4
def C (M : ℕ) : Finset ℕ :=
  ((Finset.range (H M)).filter fun x => (N M : ℝ)^((23:ℝ)/1000) < ((n M x).minFac : ℝ)) \ (R M \ P M)

theorem char_norm_le_one (χ : DirichletCharacter ℂ 73) (u : ZMod 73) : ‖χ u‖ ≤ 1 := by
  exact χ.norm_le_one u

theorem tagged_residue {X : Type*} [DecidableEq X] (A : Finset X)
    (v : X → ZMod 73) (b : X → Bool) (r : ZMod 73) (hr : IsUnit r)
    (hu : ∀ x ∈ A, IsUnit (v x)) (e : ℝ) (he : 0 ≤ e)
    (hf : ∀ χ : DirichletCharacter ℂ 73, χ ≠ 1 →
      ‖∑ x ∈ A, if b x then χ (v x) else 0‖ ≤ e) :
    |(((A.filter fun x => b x = true ∧ v x = r).card : ℕ) : ℝ) -
      (((A.filter fun x => b x = true).card : ℕ) : ℝ)/72| ≤ e := by
  classical
  let T : DirichletCharacter ℂ 73 → ℂ := fun χ =>
    χ r⁻¹ * ∑ x ∈ A, if b x then χ (v x) else 0
  have hc : Fintype.card (DirichletCharacter ℂ 73) = 72 := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    decide
  have htot : Nat.totient 73 = 72 := by decide
  have hexp : (∑ χ, T χ) = (72 : ℂ) * ((A.filter fun x => b x = true ∧ v x = r).card : ℂ) := by
    simp only [T, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ x ∈ A, if b x = true ∧ v x = r then (72 : ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        cases b x
        · simp
        · simp only [ite_true, true_and]
          rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hr, htot]
          simp [eq_comm]
      _ = _ := by
        rw [← Finset.sum_filter]
        simp [mul_comm]
  have hone : T 1 = ((A.filter fun x => b x = true).card : ℂ) := by
    have hri : IsUnit r⁻¹ := hr.inv
    dsimp [T]
    rw [MulChar.one_apply hri, one_mul]
    rw [← Finset.sum_filter]
    trans ∑ _x ∈ A.filter (fun x => b x = true), (1 : ℂ)
    · apply Finset.sum_congr rfl
      intro x hx
      exact MulChar.one_apply (hu x (Finset.mem_filter.mp hx).1)
    · simp
  let U := (Finset.univ : Finset (DirichletCharacter ℂ 73)).erase 1
  have hcard : U.card = 71 := by
    simp [U, Finset.card_erase_of_mem, hc]
  have hnorm : ‖∑ χ ∈ U, T χ‖ ≤ 71*e := calc
    _ ≤ ∑ χ ∈ U, ‖T χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ ∈ U, e := by
      apply Finset.sum_le_sum
      intro χ hχ
      have hh := hf χ (Finset.mem_erase.mp hχ).1
      rw [show ‖T χ‖ = ‖χ r⁻¹‖ * ‖∑ x ∈ A, if b x then χ (v x) else 0‖ by simp [T]]
      exact (mul_le_mul_of_nonneg_right (char_norm_le_one χ _) (norm_nonneg _)).trans (by simpa using hh)
    _ = _ := by simp [hcard]
  have hsum : (∑ χ ∈ U, T χ) =
      (72 : ℂ) * ((A.filter fun x => b x = true ∧ v x = r).card : ℂ) -
      ((A.filter fun x => b x = true).card : ℂ) := by
    apply eq_sub_of_add_eq
    rw [← hone]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ _)).trans hexp
  rw [hsum] at hnorm
  have hn' : |(72:ℝ) * ((A.filter fun x => b x = true ∧ v x = r).card : ℝ) -
      ((A.filter fun x => b x = true).card : ℝ)| ≤ 71*e := by
    exact_mod_cast hnorm
  have hh' : |(72:ℝ) * (((A.filter fun x => b x = true ∧ v x = r).card : ℝ) -
      ((A.filter fun x => b x = true).card : ℝ)/72)| ≤ 71*e := by
    convert hn' using 2
    ring
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 72)] at hh'
  linarith

/-- Sum counting over the nonzero residue classes. -/
theorem shifted_bounds {X Tag : Type*} [DecidableEq X]
    (A : Finset X) (v : X → ZMod 73) (tag : X → Tag) (e : ℝ) (he : 0 ≤ e)
    (hu : ∀ x ∈ A, IsUnit (v x))
    (hf : ∀ χ : DirichletCharacter ℂ 73, χ ≠ 1 → ∀ a : Tag → Bool,
      ‖∑ x ∈ A, if a (tag x) then χ (v x) else 0‖ ≤ e)
    (τ : Tag → ZMod 73) :
    let J : Finset (ZMod 73) := {1,3,5}
    let hit := fun σ : Tag → ZMod 73 => (A.filter fun x => v x - σ (tag x) ∈ J).card
    (hit τ : ℝ) ≤ 3*(A.card : ℝ)/72 + 72*e ∧
      3*(A.card : ℝ)/72 - 72*e ≤ (hit (fun _ => 0) : ℝ) := by
  classical
  let U : Finset (ZMod 73) := Finset.univ.erase 0
  let J : Finset (ZMod 73) := {1,3,5}
  have hc : U.card = 72 := by simp [U, Finset.card_erase_of_mem]
  have hj : J.card = 3 := by decide
  have hjU : J ⊆ U := by decide
  let g (σ : Tag → ZMod 73) (r : ZMod 73) (t : Tag) : Bool := decide (r - σ t ∈ J)
  let L (σ : Tag → ZMod 73) (r : ZMod 73) :=
    (((A.filter fun x => g σ r (tag x) = true ∧ v x = r).card : ℕ) : ℝ)
  let D (σ : Tag → ZMod 73) (r : ZMod 73) :=
    (((A.filter fun x => g σ r (tag x) = true).card : ℕ) : ℝ)
  have hB (σ : Tag → ZMod 73) (r : ZMod 73) (hr : r ∈ U) :
      |L σ r - D σ r/72| ≤ e := by
    have hr' : IsUnit r := isUnit_iff_ne_zero.mpr (Finset.mem_erase.mp hr).1
    exact tagged_residue A v (fun x => g σ r (tag x)) r hr' hu e he (fun χ hχ => hf χ hχ _)
  have hL (σ : Tag → ZMod 73) :
      ∑ r ∈ U, L σ r = ((A.filter fun x => v x - σ (tag x) ∈ J).card : ℝ) := by
    simp only [L, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, g, decide_eq_true_eq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hh : v x - σ (tag x) ∈ J
    · have hv : v x ∈ U := Finset.mem_erase.mpr ⟨(hu x hx).ne_zero, Finset.mem_univ _⟩
      simp only [hh, ite_true]
      rw [Finset.sum_eq_single (v x)]
      · simp [hh]
      · intro r hr hne
        simp [Ne.symm hne]
      · exact fun h => (h hv).elim
    · simp only [hh, ite_false]
      apply Finset.sum_eq_zero
      intro r hr
      have no : ¬ (r - σ (tag x) ∈ J ∧ v x = r) := by
        rintro ⟨h, heq⟩
        exact hh (heq.symm ▸ h)
      simp [no]
  have hD (σ : Tag → ZMod 73) :
      ∑ r ∈ U, D σ r = ∑ x ∈ A, ((U.filter fun r => r - σ (tag x) ∈ J).card : ℝ) := by
    simp only [D, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, g, decide_eq_true_eq]
    rw [Finset.sum_comm]
  have hDu : ∑ r ∈ U, D τ r ≤ 3*(A.card : ℝ) := by
    rw [hD]
    calc
      _ ≤ ∑ _x ∈ A, (3 : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        have hsub : (U.filter fun r => r - τ (tag x) ∈ J) ⊆ J.image (fun r => r + τ (tag x)) := by
          intro r hr
          exact Finset.mem_image.mpr ⟨r - τ (tag x), (Finset.mem_filter.mp hr).2, sub_add_cancel _ _⟩
        have hh := (Finset.card_le_card hsub).trans (Finset.card_image_le)
        rw [hj] at hh
        exact_mod_cast hh
      _ = _ := by simp [mul_comm]
  have hDl : ∑ r ∈ U, D (fun _ => 0) r = 3*(A.card : ℝ) := by
    rw [hD (fun _ => (0 : ZMod 73))]
    have hfilt : (U.filter fun r => r ∈ J) = J := by
      ext r
      exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hjU h,h⟩⟩
    simp [hfilt, hj, mul_comm]
  change ((A.filter fun x => v x - τ (tag x) ∈ J).card : ℝ) ≤ _ ∧
    _ ≤ ((A.filter fun x => v x - (0 : ZMod 73) ∈ J).card : ℝ)
  constructor
  · rw [← hL]
    calc
      _ ≤ ∑ r ∈ U, (D τ r/72+e) := by
        apply Finset.sum_le_sum
        intro r hr
        have h := (abs_le.mp (hB τ r hr)).2
        linarith
      _ = (∑ r ∈ U, D τ r)/72 + 72*e := by
        simp [Finset.sum_add_distrib, Finset.sum_div, hc, mul_comm]
      _ ≤ _ := by linarith
  · rw [← hL (fun _ => 0)]
    calc
      _ = ∑ r ∈ U, (D (fun _ => 0) r/72-e) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, hDl]
        simp [hc, mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro r hr
        have h := (abs_le.mp (hB (fun _ => 0) r hr)).1
        linarith

end
end LC3

