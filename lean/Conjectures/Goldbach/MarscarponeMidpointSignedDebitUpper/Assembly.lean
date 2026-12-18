import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Cubic

namespace SignedDebit
open Finset Filter MidpointRows MidpointWindow MidpointDebit
open scoped Classical
noncomputable section

def BaseBounds (B : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Even N →
    ∀ (q : ℕ) [Fact q.Prime], eligible B N q → ∀ r ∈ outer N q,
      let x := exponent N r
      (modified N r → ((rowBase N q r).card:ℝ) ≤
        ((2+2*tail)/(c-x)+δ)*scale N q r) ∧
      (¬modified N r → ((plainBase N q r).card:ℝ) ≤
        (basic x+δ)*scale N q r)

def CreditBounds (B : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Even N →
    ∀ (q : ℕ) [Fact q.Prime], eligible B N q → ∀ r ∈ outer N q, modified N r →
      (2*head/(c-exponent N r)-δ)*scale N q r ≤ credit N q r

def mass (N q : ℕ) [Fact q.Prime] (f g : ℝ → ℝ) :=
  ∑ r ∈ outer N q, (weight N r:ℝ) *
    (if modified N r then f (exponent N r) else g (exponent N r)) / (r:ℝ)

def OuterLaw (B : ℝ) : Prop :=
  ∀ f g : ℝ → ℝ, ContinuousOn f (Set.Icc x₀ (c/2)) →
    ContinuousOn g (Set.Icc (c/2) yStar) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
        mass N q f g ≤ (∫ x in x₀..(c/2), f x / x) + (∫ x in (c/2)..yStar, g x / x) + δ

theorem sharp_eq (x : ℝ) :
    2*sharp x = 2*((2+2*tail)/(c-x)) - 2*head/(c-x) + Real.log (z/u)^3/(6*area x) := by
  have he : G = head - 2*tail := rfl
  unfold sharp basic bonus
  rw [he]
  ring

theorem row_upper {B : ℝ} (hB : 0 < B) (hb : BaseBounds B) (hc : CreditBounds B)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (q : ℕ) [Fact q.Prime], eligible B N q → ∀ r ∈ outer N q,
        rowCost N q r ≤ 2*((if modified N r then sharp (exponent N r)
          else basic (exponent N r)) + 2*δ)*scale N q r := by
  filter_upwards [hb δ hd,hc δ hd,sharp_cubic hB.le hd,eventually_ge_atTop (2:ℕ)]
    with N h₁ h₂ h₃ hn
  intro even q inst hq r hr
  obtain ⟨hm,hp⟩ := h₁ even q hq r hr
  by_cases h : modified N r
  · rw [modified_cost h,ite_eq_left h,mul_add,sharp_eq]
    linarith only [hm h,h₂ even q hq r hr h,h₃ even q hq r hr h]
  · rw [rowCost,ite_eq_right h,ite_eq_right h]
    linarith only [hp h, mul_nonneg hd.le (scale_nonneg hn hq.1 r)]

theorem weighted_upper {B : ℝ} (hB : 0 < B) (hb : BaseBounds B) (hc : CreditBounds B)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
        (debit N q:ℝ) ≤ 2*(mass N q sharp basic +
          2*δ*mass N q (fun _ => 1) (fun _ => 1))*(bq N q*U N) := by
  filter_upwards [row_upper hB hb hc hd,eventually_ge_atTop (2:ℕ)] with N hu hn
  intro even q inst hq
  rw [outer_eq q hn]
  unfold mass
  rw [Finset.mul_sum,← sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r hr
  have hw : 0 ≤ (weight N r:ℝ) := by unfold weight; split <;> norm_num
  refine (mul_le_mul_of_nonneg_left (hu even q hq r hr) hw).trans_eq ?_
  simp only [ite_self,scale]
  ring

theorem debit_from_bounds {B : ℝ} (hB : 0 < B) (hb : BaseBounds B)
    (hc : CreditBounds B) (ho : OuterLaw B) : DebitUpper B := by
  intro ε he
  let M := (∫ x in x₀..(c/2), (1:ℝ)/x) + (∫ x in (c/2)..yStar, (1:ℝ)/x) + 1
  let δ := ε/(8*(|M|+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : 2*δ*M ≤ ε/4 := by
    have heq : 2*δ*(|M|+1) = ε/4 := by unfold δ; field_simp; ring
    rw [← heq]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) (by positivity)
  have hM := ho (fun _ => 1) (fun _ => 1) continuousOn_const continuousOn_const 1 one_pos
  have hi := ho sharp basic sharp_cont (basic_cont (by norm_num [c,yStar])) (ε/4) (by positivity)
  apply eventually_atTop.1
  filter_upwards [weighted_upper hB hb hc hd,hM,hi,eventually_ge_atTop (2:ℕ)] with N hu hm hi hn
  intro even q inst hq
  have h₁ : mass N q (fun _ => 1) (fun _ => 1) ≤ M := hm q hq
  have h₂ := hi q hq
  rw [sharp_integral] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*δ by positivity)
  let D := direct x₀-direct yStar-correction
  have h₄ : mass N q sharp basic + 2*δ*mass N q (fun _ => 1) (fun _ => 1) ≤ D+ε/2 := by
    unfold D
    linarith only [h₂,h₃,hd']
  have hq' : (7:ℝ) ≤ q := by exact_mod_cast hq.1
  have hq₂ : bq N q ≤ 2 := by
    unfold bq
    apply (div_le_iff₀ (by linarith)).mpr
    have ha : (allowed N q).card ≤ q := (card_le_univ _).trans_eq (ZMod.card q)
    have ha' : ((allowed N q).card:ℝ) ≤ q := by exact_mod_cast ha
    linarith
  have hq₀ : 0 ≤ bq N q := (by norm_num : (0:ℝ) ≤ 2/5).trans (bq_lower N q hq.1)
  refine (hu even q hq).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (U_pos hn).le
  change _ ≤ 2*(bq N q*D+ε)
  linarith only [mul_le_mul_of_nonneg_right h₄ hq₀,mul_le_mul_of_nonneg_right hq₂ he.le]

end
end SignedDebit
