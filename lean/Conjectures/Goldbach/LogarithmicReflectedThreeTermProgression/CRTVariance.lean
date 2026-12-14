import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTMean

/-! Weighted first and second moments as consequences of uniform correlation. -/

noncomputable section
namespace ShortAP.CRT
open Finset Filter Pattern
open scoped BigOperators

variable {X B : ℕ} {η ε : ℝ} {ν : ℤ → ℝ} {E J : Finset ℤ}
variable {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
variable {p : Pattern ι} {q : Pattern κ} {r : Pattern ρ}

theorem Stage.cross (st : Stage X B η ε ν) (he : Wide X B E)
    (hk : Fintype.card ι + (Fintype.card κ + Fintype.card ρ) ≤ 32)
    (hp : p.Good X η) (hq : q.Good X η) (hr : r.Good X η)
    (hJ : Long X J) (hv : ∀ x ∈ J, p.Valid X x)
    (hw : ∀ n ∈ E, ∀ x ∈ J, q.Valid X (n-x))
    (hu : ∀ n ∈ E, ∀ x ∈ J, r.Valid X (n-x)) :
    |(∑ x ∈ J, p.val ν x * ((𝔼 n ∈ E, q.val ν (n-x)) * (𝔼 n ∈ E, r.val ν (n-x)))) -
      (J.card:ℝ) * (p.main * (q.main * r.main))| ≤ ε * Z X := by
  have h := st.mean he hk hp hq hr (fun _ _ => J) (fun _ _ _ _ => hJ)
    fun n hn m hm x hx => ⟨hv x hx,hw n hn x hx,hu m hm x hx⟩
  simpa only [expect_sub_distrib,expect_const (st.nonempty he),expect_sum_comm,
    ← mul_expect,← expect_mul] using h

theorem Stage.constant (st : Stage X B η ε ν) (he : Wide X B E)
    (hk : Fintype.card ι ≤ 32) (hp : p.Good X η)
    (hJ : Long X J) (hv : ∀ x ∈ J, p.Valid X x) :
    |(∑ x ∈ J, p.val ν x) - (J.card:ℝ) * p.main| ≤ ε * Z X := by
  have h := st.cross he (p:=p) (q:=blank) (r:=blank) (by simpa using hk) hp good_blank
    good_blank hJ hv (fun _ _ _ _ => valid_blank _) fun _ _ _ _ => valid_blank _
  simpa only [val_blank,main_blank,expect_const (st.nonempty he),mul_one] using h

theorem Stage.mass (st : Stage X B η ε ν) (he : Wide X B E)
    (hk : Fintype.card ι ≤ 32) (hp : p.Good X η)
    (hJ : Long X J) (hv : ∀ x ∈ J, p.Valid X x) (hm : p.main ≤ 4)
    (hs : ε ≤ 1) : ∑ x ∈ J, p.val ν x ≤ 100 * Z X := by
  have h := (abs_le.mp (st.constant he hk hp hJ hv)).2
  have hz := st.zpos
  linarith only [h,hJ.2,hz,mul_le_mul_of_nonneg_right hs hz.le,
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg J.card)]

private theorem centered_estimate (S : Finset ℤ) (a b : ℤ → ℝ) (c m d : ℝ)
    (hc : |c| ≤ 2) (h₀ : |(∑ x ∈ S, a x) - m| ≤ d)
    (h₁ : |(∑ x ∈ S, a x * b x) - m * c| ≤ d)
    (h₂ : |(∑ x ∈ S, a x * (b x * b x)) - m * (c*c)| ≤ d) :
    ∑ x ∈ S, a x * (b x - c)^2 ≤ 9 * d := by
  have eq : (∑ x ∈ S, a x * (b x - c)^2) =
      ((∑ x ∈ S, a x * (b x * b x)) - m * (c*c)) -
        2*c*((∑ x ∈ S, a x * b x) - m * c) + c^2*((∑ x ∈ S, a x) - m) := by
    simp_rw [show ∀ x, a x * (b x - c)^2 =
      a x * (b x * b x) - 2*c*(a x * b x) + c^2*a x from fun x => by ring1]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum]
    ring1
  have e₁ : |2*c*((∑ x ∈ S, a x * b x) - m * c)| ≤ 4*d := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul (by linarith) h₁ (abs_nonneg _) (by norm_num)
  have e₀ : |c^2*((∑ x ∈ S, a x) - m)| ≤ 4*d := by
    rw [abs_mul,abs_pow]
    refine mul_le_mul ?_ h₀ (abs_nonneg _) (by norm_num)
    nlinarith [abs_nonneg c]
  rw [eq]
  linarith [(abs_le.mp h₂).2,(abs_le.mp e₁).1,(abs_le.mp e₀).2]

theorem Stage.variance (st : Stage X B η ε ν) (he : Wide X B E)
    (hk : Fintype.card ι + (Fintype.card κ + Fintype.card κ) ≤ 32)
    (hp : p.Good X η) (hq : q.Good X η)
    (hJ : Long X J) (hv : ∀ x ∈ J, p.Valid X x)
    (hw : ∀ n ∈ E, ∀ x ∈ J, q.Valid X (n-x)) (hm : |q.main| ≤ 2) :
    ∑ x ∈ J, p.val ν x * (𝔼 n ∈ E, (q.val ν (n-x) - q.main))^2 ≤ 9 * ε * Z X := by
  have h₀ := st.constant he (by omega) hp hJ hv
  have h₁ := st.cross he (p:=p) (q:=q) (r:=blank)
    (by rw [Fintype.card_empty]; omega) hp hq good_blank hJ hv hw fun _ _ _ _ => valid_blank _
  have h₂ := st.cross he hk hp hq hq hJ hv hw hw
  simp only [val_blank,main_blank,expect_const (st.nonempty he),mul_one] at h₁
  simp only [expect_sub_distrib,expect_const (st.nonempty he)]
  rw [mul_assoc 9]
  apply centered_estimate _ _ _ _ ((J.card:ℝ)*p.main) _ hm
    h₀
  · rw [mul_assoc]
    exact h₁
  · rw [mul_assoc]
    exact h₂

end ShortAP.CRT
