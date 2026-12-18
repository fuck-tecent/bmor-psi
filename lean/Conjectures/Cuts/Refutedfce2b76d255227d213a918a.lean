import Mathlib

/- Statement: Táfula, Formal Conjectures, RepresentationFunctionLimsup (3bc39c3).
   For this frozen formulation the two weights can separate even and odd bit
   positions. Digits denotes the natural numbers with base-four digits 0 or 1. -/
namespace InterleavedBits

inductive Digits : ℕ → Prop
  | zero : Digits 0
  | step (q r : ℕ) (hq : Digits q) (hr : r < 2) : Digits (4 * q + r)

private theorem peel {x : ℕ} (hx : Digits x) : Digits (x / 4) ∧ x % 4 < 2 := by
  cases hx with
  | zero => exact ⟨.zero, by decide⟩
  | step q r hq hr =>
    have h : (4 * q + r) / 4 = q := by omega
    exact ⟨h.symm ▸ hq, by omega⟩

private theorem splitBits (n : ℕ) :
    ∃ a b : ℕ, Digits a ∧ Digits b ∧ a + 2 * b = n ∧
      ∀ x y : ℕ, Digits x → Digits y → x + 2 * y = n → x = a ∧ y = b := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨0, 0, .zero, .zero, rfl, ?_⟩
      intro x y _ _ hxy
      omega
    obtain ⟨a, b, ha, hb, hab, hu⟩ := ih (n / 4) (by omega)
    refine ⟨4 * a + n % 2, 4 * b + n % 4 / 2, .step _ _ ha (by omega),
      .step _ _ hb (by omega), by omega, ?_⟩
    intro x y hx hy hxy
    obtain ⟨hqx, hrx⟩ := peel hx
    obtain ⟨hqy, hry⟩ := peel hy
    obtain ⟨hxa, hyb⟩ := hu _ _ hqx hqy (by omega)
    omega

private def weights : Fin 2 → ℕ := ![1, 2]

private theorem count (n : ℕ) :
    {x : Fin 2 → ℕ | (∀ i, x i ∈ {a : ℕ | Digits a}) ∧
      ∑ i, weights i * x i = n}.ncard = 1 := by
  obtain ⟨a, b, ha, hb, hab, hu⟩ := splitBits n
  rw [Set.ncard_eq_one]
  refine ⟨![a, b], ?_⟩
  ext x
  constructor
  · rintro ⟨hx, h⟩
    rw [Fin.sum_univ_two] at h
    change 1 * x 0 + 2 * x 1 = n at h
    rw [one_mul] at h
    obtain ⟨h0, h1⟩ := hu _ _ (hx 0) (hx 1) h
    rw [Set.mem_singleton_iff]
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · rw [Set.mem_singleton_iff]
    rintro rfl
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact ha
      · exact hb
    · rw [Fin.sum_univ_two]
      change 1 * a + 2 * b = n
      rwa [one_mul]

end InterleavedBits

open InterleavedBits

theorem Conjectures.Cuts.Refutedfce2b76d255227d213a918a : ¬ (by
  classical
  exact
    ∀ h : ℕ, 2 ≤ h → ∀ b : Fin h → ℕ, (∀ i, 0 < b i) → Finset.univ.gcd b = 1 → ∀ A : Set ℕ, let R := fun n : ℕ => {x : Fin h → ℕ | (∀ i, x i ∈ A) ∧ ∑ i, b i*x i=n}.ncard
    (∀ᶠ n : ℕ in Filter.atTop, 0 < R n) → ∀ c : ℝ, c < 1 → ∃ᶠ n : ℕ in Filter.atTop, c*Real.log n < (R n : ℝ)) := by
  intro H
  have hp : ∀ i, 0 < weights i := by
    intro i
    fin_cases i <;> decide
  have hg : Finset.univ.gcd weights = 1 := by
    apply Nat.eq_one_of_dvd_one
    exact Finset.gcd_dvd (f := weights) (Finset.mem_univ (0 : Fin 2))
  have hf := H 2 le_rfl weights hp hg {a : ℕ | Digits a}
    (Filter.Eventually.of_forall (fun n => by simp only [count n]; decide)) (1 / 2) (by norm_num)
  have ht : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hl⟩ := (hf.and_eventually (ht.eventually (Filter.eventually_ge_atTop 2))).exists
  simp only [count n] at hn
  norm_num at hn
  linarith
