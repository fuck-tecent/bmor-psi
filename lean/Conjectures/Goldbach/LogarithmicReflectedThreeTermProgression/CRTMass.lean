import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTUniform

/-! Each duplicate shift costs only the pointwise bound for one copy.
The other shifts are estimated simultaneously by regularity. -/

namespace ShortAP
open Filter Finset

theorem prod_le_power_mul_distinct {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (A : α → β) (g : β → ℝ) (B : ℝ) (hg : ∀ i, 0 ≤ g (A i) ∧ g (A i) ≤ B) :
    (∏ i, g (A i)) ≤ B^(Fintype.card α - (univ.image A).card) *
      ∏ y : ↥(univ.image A), g y := by
  let S := univ.image A
  choose R hR using (show ∀ y : S, ∃ i, A i = y by
    intro y
    obtain ⟨i, -, hi⟩ := mem_image.mp y.property
    exact ⟨i, hi⟩)
  have hi : Function.Injective R := by
    intro a b hab
    apply Subtype.ext
    exact (hR a).symm.trans ((congrArg A hab).trans (hR b))
  have hs : univ.image R ⊆ univ := subset_univ _
  rw [← prod_sdiff hs]
  refine (mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun i _ => (hg i).1) (fun i _ => (hg i).2))
    (prod_nonneg fun i _ => (hg i).1)).trans_eq ?_
  rw [prod_const, card_sdiff_of_subset hs, card_image_of_injective _ hi,
    card_univ, card_univ, Fintype.card_coe, prod_image hi.injOn]
  simp only [hR, S]

private theorem distinct_mass {X : ℕ} {ν : ℤ → ℝ} {η : ℝ} (hν : Regular X η 1 ν)
    (hL : 2 ≤ L X) (hshort : ∀ v : ℤ, v ≠ 0 → v.natAbs ≤ L X ^ 9 → EulerGood X η v)
    (S : Finset ℤ) (hcard : S.card ≤ 16)
    (hS : ∀ a ∈ S, ((W X : ℤ)*a).natAbs ≤ L X ^ 8)
    {J : Finset ℤ} (hJ : Long X J) :
    (∑ x ∈ J, ∏ a : ↥S, (ν (x + W X*a.val) + 1)) ≤ (10 * 2^16 + 1) * Z X := by
  let r : ↥S → ℤ := fun a => -((W X : ℤ) * a.val)
  have hw : (W X : ℤ) ≠ 0 := by
    have hp : 0 < W X := primorial_pos _
    positivity
  have hgood (i j : ↥S) (hij : i ≠ j) : EulerGood X η (r i - r j) := by
    apply hshort
    · refine sub_ne_zero.mpr fun he => hij (Subtype.ext ?_)
      exact mul_left_cancel₀ hw (neg_injective he)
    · refine (Int.natAbs_sub_le _ _).trans ?_
      simp only [r, Int.natAbs_neg]
      calc
        _ ≤ L X ^ 8 + L X ^ 8 := by exact add_le_add (hS i i.property) (hS j j.property)
        _ ≤ L X ^ 9 := by
          rw [show L X ^ 9 = L X ^ 8 * L X from pow_succ _ _, ← mul_two]
          exact Nat.mul_le_mul_left _ hL
  have hsize : Fintype.card ↥S ≤ 32 := by rw [Fintype.card_coe]; omega
  have h := hν hsize r hgood (fun _ => false) (fun _ => 2) (by intro; norm_num) hJ
  simp only [r, Bool.false_eq_true, ite_false, sub_neg_eq_add, prod_const, card_univ,
    Fintype.card_coe, one_mul, show (2:ℝ)-1 = 1 by norm_num] at h
  have hz : 0 ≤ Z X := by unfold Z; positivity
  have hm := mul_le_mul hJ.2 (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hcard)
    (by positivity) (by positivity)
  linarith only [(abs_le.mp h).2, hm]

theorem crt_mass :
    ∀ᶠ X in atTop, ∀ {ν : ℤ → ℝ}, Sieve X ν →
      ∀ {α : Type} [Fintype α] [DecidableEq α], Fintype.card α ≤ 16 →
      ∀ (A : α → ℤ), (∀ i, ((W X : ℤ)*A i).natAbs ≤ L X ^ 8) →
      ∀ {J : Finset ℤ}, Long X J → (∀ x ∈ J, ∀ i, Within X (x+W X*A i)) →
      (∑ x ∈ J, ∏ i, (ν (x+W X*A i) + 1)) ≤
        2^200 * (L X : ℝ)^(Fintype.card α - (univ.image A).card) * Z X := by
  obtain ⟨η, hη, hreg⟩ := eventually_regular (by norm_num : (0:ℝ) < 1)
  filter_upwards [hreg, eventually_eulerGood_short 9 hη,
    euler_L_top.eventually (eventually_ge_atTop 2)] with X hreg hshort hL
  intro ν hν α _ _ hk A hA J hJ hwithin
  let S := univ.image A
  let m := Fintype.card α - S.card
  have hs : S.card ≤ 16 := card_image_le.trans ((card_univ.trans_le hk))
  have hS : ∀ a ∈ S, ((W X : ℤ)*a).natAbs ≤ L X ^ 8 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    exact hA i
  have hp (x : ℤ) (hx : x ∈ J) :
      (∏ i, (ν (x+W X*A i) + 1)) ≤ (41 * L X : ℝ)^m *
        ∏ a : ↥S, (ν (x + W X*a.val) + 1) := by
    refine prod_le_power_mul_distinct A (fun a => ν (x+W X*a) + 1) _ ?_
    intro i
    obtain ⟨ha, hb⟩ := hwithin x hx i
    obtain ⟨hf, hv, hv'⟩ := hν.2 _ ha hb
    have hl : (2:ℝ) ≤ L X := by exact_mod_cast hL
    constructor <;> linarith
  have hm : m ≤ 16 := (Nat.sub_le _ _).trans hk
  have hmass := distinct_mass (hreg hν) hL hshort S hs hS hJ
  have hz : 0 ≤ Z X := by unfold Z; positivity
  refine (sum_le_sum hp).trans ?_
  rw [← mul_sum]
  calc
    _ ≤ (41 * L X : ℝ)^m * ((10 * 2^16 + 1) * Z X) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (41^m * (10 * 2^16 + 1)) * (L X:ℝ)^m * Z X := by rw [mul_pow]; ring
    _ ≤ 2^200 * (L X:ℝ)^m * Z X := by
      have h₀ : (41:ℝ)^m ≤ 41^16 := pow_le_pow_right₀ (by norm_num) hm
      have h₁ : (41:ℝ)^m * (10 * 2^16 + 1) ≤ 2^200 :=
        (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans (by norm_num)
      gcongr

end ShortAP
