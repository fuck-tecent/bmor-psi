import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.SiftMoment

/-! A finite upper sieve. For every surviving point the sum of the test
functions is exactly the total diagonal weight. Squaring it allows all
points to be included and the mixed moments to be estimated term by term. -/

noncomputable section
namespace PreGcd
open Finset
open scoped Classical

private theorem count_products {R : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime)
    (M : Finset (Finset ℕ))
    (hM : ∀ D ∈ M, D ⊆ P ∧ (∏ p ∈ D, p) ≤ R) :
    M.card ≤ R := by
  have hprime (D : Finset ℕ) (hD : D ∈ M) : ∀ p ∈ D, p.Prime :=
    fun p hd => hp p ((hM D hD).1 hd)
  have hcard : M.card ≤ (Icc 1 R).card := by
    apply card_le_card_of_injOn (fun D => ∏ p ∈ D, p)
    · intro D hD
      exact mem_Icc.mpr ⟨prod_pos (fun p hd => (hprime D hD p hd).pos), (hM D hD).2⟩
    · intro D hD E hE h
      exact (Nat.primeFactors_prod (hprime D hD)).symm.trans
        ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (hprime E hE)))
  simpa using hcard

private theorem square_bound {α β : Type} [DecidableEq β] (A B : Finset α)
    (M : Finset β) (f : β → α → ℝ) (w : β → ℝ) (V e : ℝ)
    (hBA : B ⊆ A) (hf : ∀ x ∈ B, ∀ D ∈ M, f D x = w D)
    (hm : ∀ D ∈ M, ∀ E ∈ M,
      (∑ x ∈ A, f D x * f E x) ≤ (if D = E then V * w D else 0) + e) :
    (B.card : ℝ) * (∑ D ∈ M, w D)^2 ≤ V * (∑ D ∈ M, w D) + (M.card : ℝ)^2 * e := by
  calc
    _ = ∑ x ∈ B, (∑ D ∈ M, f D x)^2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun x hx => congrArg (fun z : ℝ => z^2)
        (sum_congr rfl fun D hD => (hf x hx D hD).symm)
    _ ≤ ∑ x ∈ A, (∑ D ∈ M, f D x)^2 :=
      sum_le_sum_of_subset_of_nonneg hBA fun _ _ _ => sq_nonneg _
    _ = ∑ D ∈ M, ∑ E ∈ M, ∑ x ∈ A, f D x * f E x := by
      simp only [sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ D ∈ M, ∑ E ∈ M, ((if D = E then V * w D else 0) + e) :=
      sum_le_sum fun D hD => sum_le_sum fun E hE => hm D hD E hE
    _ = ∑ D ∈ M, (V * w D + (M.card : ℝ) * e) := by
      apply sum_congr rfl
      intro D hD
      rw [sum_add_distrib, sum_ite_eq, ite_eq_left hD, sum_const, nsmul_eq_mul]
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← mul_assoc, ← sq]

private theorem divide_square {N L V m r : ℝ} (hL : 1 ≤ L) (hV : 0 ≤ V)
    (hr : 0 < r) (hm : 0 ≤ m) (hmr : m ≤ r)
    (h : N * L^2 ≤ V * L + m^2 * (100 * V / r^10)) :
    N ≤ V / L + 100 * V / r^8 := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  apply le_of_mul_le_mul_right _ (pow_pos hLp 2)
  refine h.trans ?_
  rw [add_mul, show V / L * L^2 = V * L by field_simp]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ r^2 * (100 * V / r^10) := by gcongr
    _ = 100 * V / r^8 := by field_simp
    _ ≤ 100 * V / r^8 * L^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)

theorem finite_sift {α : Type} (A : Finset α) (b : ℕ → α → Prop)
    (P : Finset ℕ) (g : ℕ → ℝ) (R : ℕ) (V : ℝ)
    (hp : ∀ p ∈ P, p.Prime ∧ 100 < p ∧ 0 ≤ g p ∧ g p ≤ 4 / (p : ℝ))
    (hR : 2 ≤ R) (hV : 0 ≤ V)
    (hcnt : ∀ D ⊆ P, (∏ p ∈ D, p) ≤ R^2 →
      |((A.filter fun x => ∀ p ∈ D, b p x).card : ℝ) - V * ∏ p ∈ D, g p| ≤
        100 * V / (R : ℝ)^20) :
    let L := ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ R),
      ∏ p ∈ D, g p / (1 - g p)
    ((A.filter fun x => ∀ p ∈ P, ¬ b p x).card : ℝ) ≤ V/L + 100 * V / (R : ℝ)^8 := by
  let M := P.powerset.filter fun D => (∏ p ∈ D, p) ≤ R
  let w (D : Finset ℕ) := ∏ p ∈ D, g p / (1 - g p)
  let f (D : Finset ℕ) (x : α) := ∏ p ∈ D, siftFactor b g p x
  let B := A.filter fun x => ∀ p ∈ P, ¬ b p x
  have hs (D : Finset ℕ) (hD : D ∈ M) : D ⊆ P ∧ (∏ p ∈ D, p) ≤ R :=
    ⟨mem_powerset.mp (mem_filter.mp hD).1, (mem_filter.mp hD).2⟩
  have hm : M.card ≤ R := count_products (fun p h => (hp p h).1) M hs
  have hw (D : Finset ℕ) (hD : D ∈ M) : 0 ≤ w D := by
    apply prod_nonneg
    intro p hd
    obtain ⟨_,hlt,hg,hg'⟩ := hp p ((hs D hD).1 hd)
    have hpp : 100 < (p : ℝ) := by exact_mod_cast hlt
    exact div_nonneg hg (sub_nonneg.mpr (hg'.trans
      ((div_le_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith))))
  have hL : 1 ≤ ∑ D ∈ M, w D := by
    have h0 : ∅ ∈ M := by simp [M, show 1 ≤ R by omega]
    simpa [w] using single_le_sum hw h0
  have hf (x : α) (hx : x ∈ B) (D : Finset ℕ) (hD : D ∈ M) : f D x = w D := by
    apply prod_congr rfl
    intro p hd
    exact ite_eq_right ((mem_filter.mp hx).2 p ((hs D hD).1 hd))
  exact divide_square hL hV (by exact_mod_cast (show 0 < R by omega))
    (Nat.cast_nonneg M.card) (by exact_mod_cast hm)
    (square_bound A B M f w V (100 * V / (R:ℝ)^10) (filter_subset _ _) hf
      (fun D hD E hE => sift_moment A b P g R V hp hR hV hcnt D E
        (hs D hD).1 (hs E hE).1 (hs D hD).2 (hs E hE).2))

end PreGcd
