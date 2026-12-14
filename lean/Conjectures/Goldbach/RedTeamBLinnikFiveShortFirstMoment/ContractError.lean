import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ContractBase
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ContractAux
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ContractMass

/-! The frequency sum bound, with a separate energy allowance above the threshold. -/

noncomputable section
open Finset
open scoped BigOperators
namespace Five.Contract

variable {X ι A B J : Type} [Fintype X] [Fintype B]
  {Z : X → ℝ} {GB : Tri B → Prop}

private def budget (Z : X → ℝ) (GB : Tri B → Prop)
    (g : X → Tri B → J → ℝ) (j : J) : ℝ :=
  𝔼 x, Z x * row Z GB g j x

private theorem budget_nonneg (hZ : ∀ x, 0 ≤ Z x) (GB : Tri B → Prop)
    (g : X → Tri B → J → ℝ) (j : J) : 0 ≤ budget Z GB g j :=
  expect_nonneg fun _ _ => mul_nonneg (hZ _) (row_nonneg ..)

private theorem budget_sum [Nonempty B] (hZ : ∀ x, 0 ≤ Z x) (hm : (𝔼 x, Z x) = 1)
    {S : Finset J} {g : X → Tri B → J → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ x r, ok Z GB x r → (∑ j ∈ S, g x r j ^ 2) ≤ C) :
    (∑ j ∈ S, budget Z GB g j) ≤ C := by
  unfold budget row
  rw [← expect_sum_comm]
  calc
    _ ≤ 𝔼 x, Z x * C := by
      apply expect_le_expect
      intro x _
      rw [← mul_sum, ← expect_sum_comm]
      apply mul_le_mul_of_nonneg_left _ (hZ _)
      apply expect_le univ_nonempty
      intro r _
      by_cases h : ok Z GB x r
      · simpa only [clip, ite_eq_left h] using hg x r h
      · simpa [clip, h]
    _ = C := by rw [← expect_mul, hm, one_mul]

private theorem coeff_le {k : ℝ} (hk : 0 ≤ k) (h : k ≤ 0.5221) :
    k * Real.sqrt k ≤ 0.37728 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [mul_pow, Real.sq_sqrt hk, ← pow_succ]
  exact (pow_le_pow_left₀ hk h 3).trans (by norm_num)

private theorem sum_level [Nonempty B] (hZ : ∀ x, 0 ≤ Z x) (hm : (𝔼 x, Z x) = 1)
    {S : Finset J} {l : J → ℝ} (hl : ∀ j ∈ S, 0 ≤ l j ∧ l j ≤ 1)
    {g : X → Tri B → J → ℝ} (hg : Energy Z GB S l g) :
    (∑ j ∈ S, l j * Real.sqrt (l j) * budget Z GB g j) ≤ 0.944 := by
  have ht : (∑ j ∈ S, budget Z GB g j) ≤ 2.502 :=
    budget_sum hZ hm (by norm_num) (fun x r h => (hg x r h).1)
  have hh : (∑ j ∈ S.filter (fun j => 0.5221 < l j), budget Z GB g j) ≤ 0.00001 :=
    budget_sum hZ hm (by norm_num) (fun x r h => (hg x r h).2)
  calc
    _ ≤ 0.37728 * (∑ j ∈ S, budget Z GB g j) +
        ∑ j ∈ S.filter (fun j => 0.5221 < l j), budget Z GB g j := by
      rw [mul_sum, sum_filter, ← sum_add_distrib]
      apply sum_le_sum
      intro j hj
      obtain ⟨h0,h1⟩ := hl j hj
      have hn := budget_nonneg hZ GB g j
      split
      · have hs : Real.sqrt (l j) ≤ 1 := by
          simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
        have hle : l j * Real.sqrt (l j) ≤ 1 :=
          (mul_le_mul h1 hs (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 1)
        exact (mul_le_of_le_one_left hn hle).trans (le_add_of_nonneg_left (by positivity))
      · next h =>
          rw [add_zero]
          exact mul_le_mul_of_nonneg_right (coeff_le h0 (le_of_not_gt h)) hn
    _ ≤ 0.944 := by linarith

variable [AddCommGroup X] [Fintype ι] [Fintype A] {GA : Tri A → Prop}

private theorem frequency (n : X) (v : ι → X) (hZ : ∀ x, 0 ≤ Z x)
    (z : ι → A → B → J → ℝ) (g : X → Tri B → J → ℝ)
    (g' : X → Tri A → J → ℝ) (j : J) :
    (𝔼 t, 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 s, 𝔼 r, weight Z v n GA GB t a b c s r *
      (g (t - v a) r j * g' (n - t - v b - v c) s j * piece z a b c s r j)) ≤
      level z j * Real.sqrt (level z j) * ((budget Z GB g j + budget Z GA g' j)/2) := by
  refine le_trans ?_ (base_bound hZ (row_nonneg Z GB g j) (row_nonneg Z GA g' j)
    (col_nonneg z j) v n)
  exact expect_le_expect fun t _ => expect_le_expect fun a _ =>
    expect_le_expect fun b _ => expect_le_expect fun c _ =>
      aux_bound v n hZ GA GB z g g' j t a b c

variable [Nonempty ι] [Nonempty A] [Nonempty B]

theorem error (n : X) (v : ι → X) (hZ : ∀ x, 0 ≤ Z x) (hm : (𝔼 x, Z x) = 1)
    (S : Finset J) (z : ι → A → B → J → ℝ)
    (hz : ∀ a s r j, j ∈ S → z a s r j ≤ 1) (hz0 : ∀ a s r j, j ∈ S → 0 ≤ z a s r j)
    {g : X → Tri B → J → ℝ} {g' : X → Tri A → J → ℝ}
    (hg : Energy Z GB S (level z) g) (hg' : Energy Z GA S (level z) g') :
    (𝔼 t, 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 s, 𝔼 r, weight Z v n GA GB t a b c s r *
      ∑ j ∈ S, g (t - v a) r j * g' (n - t - v b - v c) s j * piece z a b c s r j) ≤ 0.944
    := by
  have hl (j : J) (hj : j ∈ S) : 0 ≤ level z j ∧ level z j ≤ 1 := by
    constructor
    · exact expect_nonneg fun a _ => col_nonneg z j a
    · exact expect_le univ_nonempty fun a _ => expect_le univ_nonempty fun s _ =>
        expect_le univ_nonempty fun r _ => by
          simpa only [one_pow] using pow_le_pow_left₀ (hz0 a s r j hj) (hz a s r j hj) 2
  simp_rw [mul_sum, expect_sum_comm]
  calc
    _ ≤ ∑ j ∈ S, level z j * Real.sqrt (level z j) *
          ((budget Z GB g j + budget Z GA g' j)/2) :=
        sum_le_sum fun j _ => frequency n v hZ z g g' j
    _ ≤ 0.944 := by
      simp_rw [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
      linarith [sum_level hZ hm hl hg, sum_level hZ hm hl hg']

end Five.Contract
