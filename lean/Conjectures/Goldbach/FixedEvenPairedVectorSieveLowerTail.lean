import Mathlib

theorem Conjectures.Goldbach.FixedEvenPairedVectorSieveLowerTail : (by
  classical
  exact ∀ (n h k : ℕ) (μ : Fin h → ℝ) (ν : Fin k → ℝ)
    (c : Fin n → ℝ) (m : Bool → Fin n → ℝ)
    (X H : Fin h → Fin n → ℝ) (Y G : Fin k → Fin n → ℝ)
    (R : Bool → Fin h → Fin n → ℝ) (S : Bool → Fin k → Fin n → ℝ) (ε M : ℝ),
    (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 → (∀ y, 0 ≤ ν y) → (∑ y, ν y) = 1 →
    0 ≤ ε → 0 ≤ M → (∀ i, 0 ≤ c i) →
    (∀ x i, 0 ≤ X x i ∧ R false x i ≤ X x i ∧ X x i ≤ R true x i) →
    (∀ y i, 0 ≤ Y y i ∧ S false y i ≤ Y y i ∧ Y y i ≤ S true y i) →
    (∀ s : Bool, ∀ v : Fin n → ℝ,
      (∑ x, μ x * (∑ i, v i * (R s x i - m s i * H x i))^2) ≤ ε * (∑ i, (v i)^2) ∧
      (∑ y, ν y * (∑ i, v i * (S s y i - m s i * G y i))^2) ≤ ε * (∑ i, (v i)^2)) →
    (∀ s : Bool,
      (∑ y, ν y * (∑ i, (c i * S s y i)^2)) ≤ M ∧
      (∑ x, μ x * (∑ i, (c i * m s i * H x i)^2)) ≤ M) →
    let Z := fun x y => ∑ i, c i *
      (m true i * (2*m false i - m true i) * H x i * G y i - X x i * Y y i)
    (∑ x, ∑ y, μ x * ν y * (max 0 (Z x y))^2) ≤ 36 * ε * M ∧
    (∀ t : ℝ, 0 < t →
      (∑ x, ∑ y, if t < Z x y then μ x * ν y else 0) ≤ 36 * ε * M / t^2)) := by
  classical
  intro n h k μ ν c m X H Y G R S ε M hμ _ hν _ he _ hc hx hy herr hw
  let A := fun (s t : Bool) (x : Fin h) (y : Fin k) =>
    ∑ i, c i * S t y i * (R s x i - m s i * H x i)
  let B := fun (s t : Bool) (x : Fin h) (y : Fin k) =>
    ∑ i, c i * m s i * H x i * (S t y i - m t i * G y i)
  let F := fun s t x y => A s t x y + B s t x y
  intro Z
  have key (x : Fin h) (y : Fin k) :
      Z x y ≤ F true true x y - F false true x y - F true false x y := by
    unfold Z F A B
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hx0,hx1,hx2⟩ := hx x i
    obtain ⟨hy0,hy1,hy2⟩ := hy y i
    have hci := hc i
    have h1 := mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr hy2)
    have h2 := mul_nonneg (sub_nonneg.mpr hx1) (hy0.trans hy2)
    have h3 := mul_nonneg (sub_nonneg.mpr hy1) (hx0.trans hx2)
    linear_combination c i * h1 + c i * h2 + c i * h3
  have bound (s t : Bool) :
      (∑ x, ∑ y, μ x * ν y * F s t x y ^ 2) ≤ 4 * ε * M := by
    have ha : (∑ x, ∑ y, μ x * ν y * A s t x y ^ 2) ≤ ε * M := by
      rw [Finset.sum_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw t).1 he)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have u := mul_le_mul_of_nonneg_left (herr s (fun i => c i * S t y i)).1 (hν y)
      rw [Finset.mul_sum] at u
      exact (le_of_eq (Finset.sum_congr rfl fun x _ => by dsimp [A]; ring)).trans
        (u.trans (le_of_eq (by ring)))
    have hb : (∑ x, ∑ y, μ x * ν y * B s t x y ^ 2) ≤ ε * M := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw s).2 he)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have u := mul_le_mul_of_nonneg_left (herr t (fun i => c i * m s i * H x i)).2 (hμ x)
      rw [Finset.mul_sum] at u
      exact (le_of_eq (Finset.sum_congr rfl fun y _ => by dsimp [B]; ring)).trans
        (u.trans (le_of_eq (by ring)))
    have d : ∀ a b : ℝ, (a+b)^2 ≤ 2*a^2 + 2*b^2 := by
      intro a b
      nlinarith [sq_nonneg (a-b)]
    refine le_trans ?_ (show 2 * (∑ x, ∑ y, μ x * ν y * A s t x y ^ 2) +
      2 * (∑ x, ∑ y, μ x * ν y * B s t x y ^ 2) ≤ 4 * ε * M by linarith)
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    exact (mul_le_mul_of_nonneg_left (d (A s t x y) (B s t x y))
      (mul_nonneg (hμ x) (hν y))).trans_eq (by ring)
  have sq (z a b d : ℝ) (hz : z ≤ a-b-d) :
      (max 0 z)^2 ≤ 3 * (a^2+b^2+d^2) := by
    rcases le_total z 0 with h0|h0
    · rw [max_eq_left h0, zero_pow (by decide : 2 ≠ 0)]
      positivity
    · rw [max_eq_right h0]
      refine (pow_le_pow_left₀ h0 hz 2).trans ?_
      nlinarith [sq_nonneg (a+b), sq_nonneg (a+d), sq_nonneg (b-d)]
  have main : (∑ x, ∑ y, μ x * ν y * (max 0 (Z x y))^2) ≤ 36 * ε * M := by
    let W := fun s t => ∑ x, ∑ y, μ x * ν y * F s t x y ^ 2
    have bnd : 3 * (W true true + W false true + W true false) ≤ 36 * ε * M := by
      unfold W
      linarith only [bound true true, bound false true, bound true false]
    refine le_trans ?_ bnd
    unfold W
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    exact (mul_le_mul_of_nonneg_left (sq _ _ _ _ (key x y))
      (mul_nonneg (hμ x) (hν y))).trans_eq (by ring)
  refine ⟨main, ?_⟩
  intro t ht
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  refine le_trans ?_ main
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  split_ifs with hz
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht.le (hz.le.trans (le_max_right _ _)) 2) (mul_nonneg (hμ x) (hν y))
  · rw [zero_mul]
    exact mul_nonneg (mul_nonneg (hμ x) (hν y)) (sq_nonneg _)
