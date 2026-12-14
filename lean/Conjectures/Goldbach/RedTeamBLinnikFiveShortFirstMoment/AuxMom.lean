import Mathlib

/-! First and second moments for the auxiliary residue choices. -/
noncomputable section
open Finset
open scoped BigOperators

namespace Five.Aux

variable {ι I : Type} [Fintype ι] [Fintype I] [Nonempty I]

private lemma mom_ratio {p u : ℝ} (hp : 4 ≤ p) (hu : 0 ≤ u) (hu' : u ≤ 2 / p) :
    1 / p - u - 8 / p^2 ≤ Real.log ((1 - 1 / p)⁻¹ * (1 - u)) := by
  have hp0 : 0 < p := by linarith
  have hr : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_iff₀ hp0).mpr (by linarith))
  have hh : u ≤ 1 / 2 := hu'.trans ((div_le_iff₀ hp0).mpr (by linarith))
  have hs : 0 < 1 - u := by linarith
  have hm : (1 - u)⁻¹ ≤ 1 + u + 2 * u^2 := by
    rw [inv_le_iff_one_le_mul₀ hs]
    nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hh)]
  have hu2 : 2 * u^2 ≤ 8 / p^2 := by
    have ho := pow_le_pow_left₀ hu hu' 2
    rw [div_pow] at ho
    exact (mul_le_mul_of_nonneg_left ho (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  rw [Real.log_mul (inv_pos.mpr hr).ne' hs.ne', Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos hr, Real.one_sub_inv_le_log_of_pos hs]

private lemma mom_lower {p : ι → ℕ} {u : ι → ℝ}
    (hp : ∀ i, 4 ≤ p i) (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 2 / (p i : ℝ)) :
    1 + ∑ i, (1 / (p i : ℝ) - u i - 8 / (p i : ℝ)^2) ≤
      (∏ i, (1 - 1 / (p i : ℝ))⁻¹) * ∏ i, (1 - u i) := by
  have hp' : ∀ i, (4:ℝ) ≤ p i := fun i => by exact_mod_cast hp i
  have hh (i : ι) : 0 < (1 - 1 / (p i : ℝ))⁻¹ * (1 - u i) := by
    have hi : 0 < (p i : ℝ) := by linarith [hp' i]
    exact mul_pos (inv_pos.mpr (sub_pos.mpr ((div_lt_iff₀ hi).mpr (by linarith [hp' i]))))
      (sub_pos.mpr ((hu' i).trans_lt ((div_lt_iff₀ hi).mpr (by linarith [hp' i]))))
  rw [← prod_mul_distrib]
  have hl := Real.log_le_sub_one_of_pos (prod_pos fun i (_ : i ∈ univ) => hh i)
  rw [Real.log_prod (fun i _ => (hh i).ne')] at hl
  have hm := sum_le_sum (fun i (_ : i ∈ univ) => mom_ratio (hp' i) (hu i) (hu' i))
  linarith

/-- The average of products, with one factor for each independent coordinate. -/
theorem pi_expect_prod [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]
    (f : ∀ i, A i → ℝ) :
    (𝔼 x : ∀ i, A i, ∏ i, f i (x i)) = ∏ i, 𝔼 y, f i y := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [Fintype.card_pi, Nat.cast_prod, prod_div_distrib, Fintype.prod_sum]

/-- A logarithmic lower bound averaged over an arbitrary common label. -/
theorem retention_mean (p : ι → ℕ) (s : ι → I → ℝ) (hp : ∀ i, 4 ≤ p i)
    (hs : ∀ i j, 0 ≤ s i j) (hs' : ∀ i j, s i j ≤ 2 / (p i : ℝ)) :
    1 - (∑ i, (max ((𝔼 j, s i j) - 1 / (p i : ℝ)) 0 + 8 / (p i : ℝ)^2)) ≤
      (∏ i, (1 - 1 / (p i : ℝ))⁻¹) * (𝔼 j, ∏ i, (1 - s i j)) := by
  have ha := expect_le_expect fun j (_ : j ∈ univ) =>
    mom_lower hp (fun i => hs i j) (fun i => hs' i j)
  rw [expect_add_distrib, Fintype.expect_const, expect_sum_comm, ← mul_expect] at ha
  simp_rw [expect_sub_distrib, Fintype.expect_const] at ha
  refine le_trans ?_ ha
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  exact add_le_add_right (sum_le_sum fun i _ => by
    linarith [le_max_left ((𝔼 j, s i j) - 1 / (p i : ℝ)) 0]) _

omit [Fintype ι] in
private lemma mom_prod (T : Finset ι) {f g e : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (he : ∀ i, 0 ≤ e i) (hfg : ∀ i, f i ≤ g i + e i) :
    (∏ i ∈ T, f i) ≤ (∏ i ∈ T, g i) + ∑ i ∈ T, e i := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    have hfprod : 0 ≤ ∏ i ∈ T, f i := prod_nonneg fun i _ => (hf i).1
    have hfone : (∏ i ∈ T, f i) ≤ 1 :=
      prod_le_one₀ (fun i _ => (hf i).1) (fun i _ => (hf i).2)
    have hE : 0 ≤ ∑ i ∈ T, e i := sum_nonneg fun i _ => he i
    have h₁ := mul_le_mul_of_nonneg_right (hfg a) hfprod
    have h₂ := mul_le_mul_of_nonneg_left ih (hg a).1
    have h₃ := mul_le_mul_of_nonneg_left hfone (he a)
    have h₄ := mul_le_mul_of_nonneg_right (hg a).2 hE
    linarith

section PiSpace
variable [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

omit [∀ i, Nonempty (A i)] [Nonempty I] in
private lemma first_pi (f : ∀ i, I → A i → ℝ) :
    (𝔼 x : ∀ i, A i, 𝔼 j, ∏ i, f i j (x i)) = 𝔼 j, ∏ i, 𝔼 y, f i j y := by
  rw [expect_comm]
  exact expect_congr rfl fun j _ => pi_expect_prod (fun i => f i j)

omit [Fintype I] [Nonempty I] in
private lemma second_pi (f : ∀ i, I → A i → ℝ) (e : ι → I → I → ℝ)
    (hf : ∀ i j x, 0 ≤ f i j x ∧ f i j x ≤ 1) (he : ∀ i j k, 0 ≤ e i j k)
    (hpair : ∀ i j k, (𝔼 x, f i j x * f i k x) ≤
        (𝔼 x, f i j x) * (𝔼 x, f i k x) + e i j k) (j k : I) :
    (𝔼 x : ∀ i, A i, (∏ i, f i j (x i)) * (∏ i, f i k (x i))) ≤
      (∏ i, 𝔼 y, f i j y) * (∏ i, 𝔼 y, f i k y) + ∑ i, e i j k := by
  simp_rw [← prod_mul_distrib]
  rw [pi_expect_prod (fun i x => f i j x * f i k x)]
  have hmean (i : ι) (l : I) : 0 ≤ (𝔼 x, f i l x) ∧ (𝔼 x, f i l x) ≤ 1 :=
    ⟨expect_nonneg fun x _ => (hf i l x).1,
      expect_le univ_nonempty fun x _ => (hf i l x).2⟩
  apply mom_prod univ _ _ (fun i => he i j k) (fun i => hpair i j k)
  · exact fun i =>
      ⟨expect_nonneg fun x _ => mul_nonneg (hf i j x).1 (hf i k x).1,
       expect_le univ_nonempty fun x _ => (mul_le_of_le_one_left (hf i k x).1 (hf i j x).2).trans (hf i k x).2⟩
  · exact fun i => ⟨mul_nonneg (hmean i j).1 (hmean i k).1,
      (mul_le_of_le_one_left (hmean i k).1 (hmean i j).2).trans (hmean i k).2⟩

omit [Nonempty I] in
/-- Only coordinate coincidences contribute to the upper bound on the variance. -/
theorem retention_variance (f : ∀ i, I → A i → ℝ) (e : ι → I → I → ℝ)
    (hf : ∀ i j x, 0 ≤ f i j x ∧ f i j x ≤ 1) (he : ∀ i j k, 0 ≤ e i j k)
    (hpair : ∀ i j k, (𝔼 x, f i j x * f i k x) ≤
        (𝔼 x, f i j x) * (𝔼 x, f i k x) + e i j k) :
    let r (x : ∀ i, A i) := 𝔼 j, ∏ i, f i j (x i)
    (𝔼 x, (r x - (𝔼 y, r y))^2) ≤ ∑ i, 𝔼 j, 𝔼 k, e i j k := by
  intro r
  have h₂ := expect_le_expect fun j (_ : j ∈ univ) =>
    expect_le_expect fun k (_ : k ∈ univ) => second_pi f e hf he hpair j k
  have hv : (𝔼 x, (r x - (𝔼 y, r y))^2) =
      (𝔼 x, r x * r x) - (𝔼 y, r y) * (𝔼 y, r y) := by
    simp_rw [sub_sq, pow_two, expect_add_distrib, expect_sub_distrib,
      ← expect_mul, ← mul_expect, Fintype.expect_const]
    ring
  rw [hv, sub_le_iff_le_add', show (𝔼 y, r y) = _ from first_pi f, expect_mul_expect]
  simp_rw [expect_add_distrib, expect_sum_comm] at h₂
  refine le_trans ?_ h₂
  dsimp only [r]
  simp_rw [expect_mul_expect]
  rw [expect_comm]
  exact le_of_eq (expect_congr rfl (fun j _ => expect_comm _ _ _))

end PiSpace

private lemma var_bad {X : Type} [Fintype X] [Nonempty X] (r : X → ℝ)
    {C δ : ℝ} (hδ : 0 ≤ δ) (hC : 1 - δ ≤ C * (𝔼 x, r x)) :
    (𝔼 x, if C * r x < 1 / 2 then (1:ℝ) else 0) ≤
      4 * δ + 16 * C^2 * (𝔼 x, (r x - (𝔼 y, r y))^2) := by
  have h (x : X) : (if C * r x < 1 / 2 then (1:ℝ) else 0) ≤
      4 * δ + 16 * C^2 * (r x - (𝔼 y, r y))^2 := by
    have ha : 0 ≤ 16 * C^2 * (r x - (𝔼 y, r y))^2 := by positivity
    split_ifs with hx
    · by_cases hδ' : 1 / 4 ≤ δ
      · linarith
      · have hz : 1 / 4 ≤ C * ((𝔼 y, r y) - r x) := by linarith
        have hs := pow_le_pow_left₀ (by norm_num) hz 2
        linarith
    · linarith
  have hm := expect_le_expect fun x (_ : x ∈ univ) => h x
  rwa [expect_add_distrib, Fintype.expect_const, ← mul_expect] at hm

private lemma coord_pair {A G : Type} [Fintype A] [Nonempty A] [DecidableEq G]
    (z : A → G) (v w : G) (c : ℝ)
    (hs : (𝔼 x, if z x = v then (1:ℝ) else 0) ≤ c) :
    (𝔼 x, (if z x = v then (0:ℝ) else 1) * (if z x = w then (0:ℝ) else 1)) ≤
      (𝔼 x, if z x = v then (0:ℝ) else 1) * (𝔼 x, if z x = w then (0:ℝ) else 1) +
        c * (if v = w then (1:ℝ) else 0) := by
  let a (u : G) (x : A) : ℝ := if z x = u then 1 else 0
  have h₁ (u : G) (x : A) : (if z x = u then (0:ℝ) else 1) = 1 - a u x := by
    unfold a
    split <;> norm_num
  have h₂ (x : A) : (1 - a v x) * (1 - a w x) =
      1 - a v x - a w x + a v x * (if v = w then (1:ℝ) else 0) := by
    unfold a
    split_ifs <;> norm_num
    all_goals grind
  have h₃ (u : G) : 0 ≤ 𝔼 x, a u x := expect_nonneg fun _ _ => by unfold a; split <;> norm_num
  simp_rw [h₁, h₂, expect_add_distrib, expect_sub_distrib, Fintype.expect_const, ← expect_mul]
  change (𝔼 x, a v x) ≤ c at hs
  have h₄ : 0 ≤ if v = w then (1:ℝ) else 0 := by split <;> norm_num
  linarith [mul_le_mul_of_nonneg_right hs h₄, mul_nonneg (h₃ v) (h₃ w)]

/-- Each coordinate can have its own probability space and its own map into an alphabet.
The label is shared across coordinates. No independence of the label images is assumed. -/
theorem avg_bad [DecidableEq ι] {A G : ι → Type} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [∀ i, DecidableEq (G i)]
    (p : ι → ℕ) (z : ∀ i, A i → G i) (v : ∀ i, I → G i) (s : ι → I → ℝ)
    (hp : ∀ i, 4 ≤ p i)
    (hs : ∀ i j, (𝔼 x : A i, if z i x = v i j then (1:ℝ) else 0) = s i j)
    (hs' : ∀ i j, s i j ≤ 2 / (p i:ℝ)) :
    let C := ∏ i, (1 - 1 / (p i:ℝ))⁻¹
    (𝔼 x : ∀ i, A i, if C * (𝔼 j : I, ∏ i, if z i (x i) = v i j then (0:ℝ) else 1) < 1 / 2
      then (1:ℝ) else 0) ≤
      4 * (∑ i, (max ((𝔼 j, s i j) - 1 / (p i:ℝ)) 0 + 8 / (p i:ℝ)^2)) +
      16 * C^2 * (∑ i, (2 / (p i:ℝ)) * (𝔼 j, 𝔼 k, if v i j = v i k then (1:ℝ) else 0)) := by
  intro C
  let f (i : ι) (j : I) (x : A i) : ℝ := if z i x = v i j then 0 else 1
  let r (x : ∀ i, A i) := 𝔼 j, ∏ i, f i j (x i)
  let e (i : ι) (j k : I) := (2 / (p i:ℝ)) * (if v i j = v i k then (1:ℝ) else 0)
  have hs₀ (i : ι) (j : I) : 0 ≤ s i j := by
    rw [← hs]
    exact expect_nonneg fun _ _ => by split <;> norm_num
  have hm (i : ι) (j : I) : (𝔼 x, f i j x) = 1 - s i j := by
    have heq (x : A i) : f i j x = 1 - (if z i x = v i j then (1:ℝ) else 0) := by
      unfold f
      split <;> norm_num
    simp_rw [heq, expect_sub_distrib, Fintype.expect_const, hs]
  have hmean := retention_mean p s hp hs₀ hs'
  simp_rw [← hm, ← first_pi f] at hmean
  refine le_trans (var_bad r (sum_nonneg fun _ _ => add_nonneg (le_max_right _ _) (by positivity))
    hmean) (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have hvar := retention_variance f e (fun _ _ _ => by unfold f; split <;> norm_num)
    (fun _ _ _ => by unfold e; split <;> positivity)
    (fun i j k => coord_pair (z i) (v i j) (v i k) _ ((hs i j).trans_le (hs' i j)))
  refine hvar.trans_eq (sum_congr rfl fun i _ => ?_)
  simp_rw [mul_expect]
  rfl

end Five.Aux
