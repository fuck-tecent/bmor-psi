import Mathlib

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

variable {I J G : Type}

theorem tri (S : Finset I) (f : I → ℂ) :
    ‖𝔼 x ∈ S, f x‖ ≤ 𝔼 x ∈ S, ‖f x‖ := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem av_le {S : Finset I} {f : I → ℂ} {c : ℝ} (hs : S.Nonempty)
    (h : ∀ i ∈ S, ‖f i‖ ≤ c) : ‖𝔼 i ∈ S, f i‖ ≤ c := (tri S f).trans (expect_le hs h)

theorem av_one {S : Finset I} {f : I → ℂ} (h : ∀ i ∈ S, ‖f i‖ ≤ 1) :
    ‖𝔼 i ∈ S, f i‖ ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  exact av_le hs h

theorem star_av (S : Finset I) (f : I → ℂ) :
    star (𝔼 x ∈ S, f x) = 𝔼 x ∈ S, star (f x) := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,star_div₀,star_sum,star_natCast]

theorem sq_av (S : Finset I) (f : I → ℝ) :
    (𝔼 i ∈ S, f i)^2 ≤ 𝔼 i ∈ S, (f i)^2 := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  simpa only [mul_one,one_pow,expect_const h] using
    expect_mul_sq_le_sq_mul_sq S f (fun _ => 1)

theorem cs (S : Finset I) (f : I → ℂ) :
    ‖𝔼 i ∈ S, f i‖^2 ≤ 𝔼 i ∈ S, ‖f i‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (tri S f) 2).trans (sq_av S _)

theorem cs_weight (S : Finset I) (f w : I → ℂ) (hw : ∀ i ∈ S, ‖w i‖ ≤ 1) :
    ‖𝔼 i ∈ S, w i * f i‖^2 ≤ 𝔼 i ∈ S, ‖f i‖^2 := by
  refine (cs S _).trans (expect_le_expect fun i hi => ?_)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw i hi)

theorem cs_nested (S : Finset I) (T : Finset J) (f : I → J → ℂ) :
    ‖𝔼 i ∈ S, 𝔼 j ∈ T, f i j‖^2 ≤ 𝔼 i ∈ S, 𝔼 j ∈ T, ‖f i j‖^2 :=
  (cs S _).trans (expect_le_expect fun i _ => cs T (f i))

theorem square (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.sq_norm,Complex.star_def,Complex.mul_conj]

theorem expand_sq (S : Finset I) (f : I → ℂ) :
    ((‖𝔼 i ∈ S, f i‖^2 : ℝ) : ℂ) = 𝔼 i ∈ S, 𝔼 j ∈ S, f i * star (f j) := by
  rw [square, star_av, expect_mul_expect]

theorem square_mean (S : Finset I) (T : Finset J) (f : I → J → ℂ) :
    (𝔼 i ∈ S, ‖𝔼 j ∈ T, f i j‖^2) ≤
    𝔼 u ∈ T, 𝔼 v ∈ T, ‖𝔼 i ∈ S, f i u * star (f i v)‖ := by
  have h : 0 ≤ 𝔼 i ∈ S, ‖𝔼 j ∈ T, f i j‖^2 :=
    expect_nonneg (fun _ _ => sq_nonneg _)
  rw [← Complex.norm_of_nonneg h,Complex.ofReal_expect]
  simp_rw [expand_sq]
  rw [expect_comm]
  refine (tri _ _).trans (expect_le_expect fun u _ => ?_)
  rw [expect_comm]
  exact tri _ _

theorem avg_prod [Fintype I] [Fintype J] (f : I × J → ℂ) :
    (𝔼 i, f i) = 𝔼 i, 𝔼 j, f (i,j) := by
  rw [← univ_product_univ,expect_product]

theorem translate [AddCommGroup G] [Fintype G] (t : G) (f : G → ℂ) :
    (𝔼 x, f (x+t)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

theorem shift_av [AddCommGroup G] [Fintype G] (t : G) (f : G → ℂ) :
    (𝔼 x, f (x-t)) = 𝔼 x, f x := by
  simp_rw [sub_eq_add_neg]
  exact translate _ _

theorem bound_mul {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx

theorem sign_choice (z : ℂ) : ∃ u : ℂ, ‖u‖ ≤ 1 ∧ u * z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · exact ⟨0, by simp [h]⟩
  exact ⟨‖z‖ / z, by rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)],div_mul_cancel₀ _ h⟩

theorem abs_mean (S : Finset I) (f : I → ℂ) :
    ∃ u : I → ℂ, (∀ i, ‖u i‖ ≤ 1) ∧ (𝔼 i ∈ S, ‖f i‖) = ‖𝔼 i ∈ S, u i * f i‖ := by
  choose u hu he using fun i => sign_choice (f i)
  refine ⟨u,hu,?_⟩
  simp_rw [he]
  rw [← Complex.ofReal_expect,Complex.norm_of_nonneg (expect_nonneg fun _ _ => norm_nonneg _)]

theorem av_shift_nat {A u : ℕ} (hu : u ≤ A) {M : Type}
    [AddCommMonoid M] [Module ℚ≥0 M] (f : ℕ → M)
    (hz : ∀ a, a < A ∨ 2*A ≤ a → f a = 0) :
    (𝔼 a ∈ range (2*A), f (a+u)) = 𝔼 a ∈ range (2*A), f a := by
  have h₁ : ∑ a ∈ range u, f a = 0 := sum_eq_zero fun a ha =>
    hz a (Or.inl ((mem_range.mp ha).trans_le hu))
  have h₂ : ∑ a ∈ range u, f (2*A+a) = 0 :=
    sum_eq_zero fun a _ => hz _ (Or.inr (by omega))
  have he := sum_range_add f (2*A) u
  rw [h₂,add_zero,add_comm (2*A) u,sum_range_add,h₁,zero_add] at he
  simp only [expect, add_comm _ u, he]

theorem offdiag {K : ℕ} {δ : ℝ} (hk : 0 < K) (hd : 0 ≤ δ)
    (hK : 1 / K < δ) (c : ℕ → ℕ → ℝ) (hc : ∀ i, c i i ≤ 1)
    (hm : 2*δ ≤ 𝔼 i ∈ range K, 𝔼 j ∈ range K, c i j) :
    ∃ i ∈ range K, ∃ j ∈ range K, i ≠ j ∧ δ ≤ c i j := by
  have he := nonempty_range_iff.mpr hk.ne'
  by_contra! hn
  have b : (𝔼 i ∈ range K, 𝔼 j ∈ range K, c i j) ≤ δ + 1 / K := by
    refine expect_le he (fun i hi => ?_)
    have h : (𝔼 j ∈ range K, c i j) ≤ 𝔼 j ∈ range K, (δ + (if i = j then 1 else 0)) := by
      refine expect_le_expect (fun j hj => ?_)
      by_cases h : i = j
      · subst j
        simp only [ite_true]
        linarith [hc i]
      · simp only [h,ite_false,add_zero]
        exact (hn i hi j hj h).le
    refine h.trans (le_of_eq ?_)
    rw [expect_add_distrib,expect_const he,expect_eq_sum_div_card]
    simp [hi]
  linarith

theorem av_pair (S : Finset I) (T : Finset J) (g : I → ℂ)
    (f : J → I → ℂ) (b : ∀ x ∈ S, ‖g x‖ ≤ 1) :
    ‖𝔼 j ∈ T, 𝔼 x ∈ S, g x * f j x‖^2 ≤
    𝔼 i ∈ T, 𝔼 j ∈ T, ‖𝔼 x ∈ S, f i x * star (f j x)‖ := by
  rw [expect_comm]
  simp_rw [← mul_expect]
  exact (cs_weight S _ g b).trans (square_mean S T fun x i => f i x)

theorem av_vdc {K : ℕ} {δ : ℝ} {S : Finset I} (hk : 0 < K) (hK : 1 / K < δ^2 / 2)
    (g : I → ℂ) (f : ℕ → I → ℂ)
    (hg : ∀ x ∈ S, ‖g x‖ ≤ 1) (hf : ∀ i x, ‖f i x‖ ≤ 1)
    (hδ : 0 ≤ δ) (hm : δ ≤ ‖𝔼 j ∈ range K, 𝔼 x ∈ S, g x * f j x‖) :
    ∃ i j : ℕ, i < j ∧ j < K ∧ δ^2/2 ≤ ‖𝔼 x ∈ S, f i x * star (f j x)‖ := by
  let c := fun i j => ‖𝔼 x ∈ S, f i x * star (f j x)‖
  have hc (i) : c i i ≤ 1 :=
    av_one fun x _ => bound_mul (hf i x) (by simpa using hf i x)
  have h : 2*(δ^2/2) ≤ 𝔼 i ∈ range K, 𝔼 j ∈ range K, c i j := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact (pow_le_pow_left₀ hδ hm 2).trans (av_pair S _ g f hg)
  obtain ⟨i,hi,j,hj,hn,hl⟩ := offdiag hk (by positivity) hK c hc h
  rcases lt_or_gt_of_ne hn with hij | hij
  · exact ⟨i,j,hij,mem_range.mp hj,hl⟩
  refine ⟨j,i,hij,mem_range.mp hi,?_⟩
  rw [← norm_star,star_av]
  simp only [star_mul,star_star]
  exact hl

end OGPWindow.High
