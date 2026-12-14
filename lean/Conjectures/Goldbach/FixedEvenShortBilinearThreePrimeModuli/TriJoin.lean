import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOrig
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOneBase

/- TriJoin -/
section

/-! Sum the errors from restoring the principal character over the two moduli. -/
namespace Tri
open Finset Filter

theorem join_at : ∀ᶠ x : ℕ in atTop, ∀ {D Q U y : ℕ} {b c : ℕ → ℝ},
    Scale x D Q U → JointAt x D Q U y 38 b c (row (2*x)) →
    DiffAt x D Q U y b c → JointAt x D Q U y 30 b c (fun q s => delta x (q*s)) := by
  filter_upwards [l_big 2] with x hl
  intro D Q U y b c hs hr hd T hT w cut hw hc hc'
  have hq : (T.card:ℝ) ≤ Q := by
    have ht := (card_le_card hT).trans (card_filter_le _ _)
    rw [Nat.card_Ico] at ht
    exact_mod_cast (show T.card ≤ Q by omega)
  have hs' : ((sset x D).card:ℝ) ≤ D := by
    have ht : (sset x D).card ≤ (Ico D (2*D)).card := card_filter_le _ _
    rw [Nat.card_Ico] at ht
    exact_mod_cast (show (sset x D).card ≤ D by omega)
  let f (g : ℕ → ℕ → ℕ → ℕ → ℂ) (q s : ℕ) :=
    if s < cut q then w q * region x y U b c (g q s) else 0
  let C := (x:ℝ) / ((Q:ℝ)*D*(L x)^35)
  have hl0 : 0 < L x := by linarith
  have hd0 := hs.d_pos
  have hq0 := hs.q_pos
  have hC : 0 ≤ C := by unfold C; positivity
  let f₁ := f (fun q s => delta x (q*s))
  let f₂ := f (row (2*x))
  have he (q : ℕ) (hqt : q ∈ T) (s : ℕ) (hst : s ∈ sset x D) :
      ‖f₁ q s - f₂ q s‖ ≤ C := by
    by_cases hsc : s < cut q
    · simp only [f₁, f₂, f, ite_eq_left hsc, ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw q hqt)).trans
        (hd q (hT hqt) s hst (hc' q hqt s hst hsc))
    · simpa only [f₁, f₂, f, ite_eq_right hsc, sub_zero, norm_zero] using hC
  have h₁ : ‖(∑ q ∈ T, ∑ s ∈ sset x D, f₁ q s) -
      (∑ q ∈ T, ∑ s ∈ sset x D, f₂ q s)‖ ≤ (x:ℝ) / (L x)^35 := by
    simp only [← sum_sub_distrib]
    calc
      _ ≤ ∑ _q ∈ T, ∑ _s ∈ sset x D, C := by
        apply norm_sum_le_of_le
        intro q hqt
        apply norm_sum_le_of_le; exact he q hqt
      _ = (T.card:ℝ) * (((sset x D).card:ℝ) * C) := by simp [nsmul_eq_mul]
      _ ≤ (Q:ℝ) * ((D:ℝ) * C) := by gcongr
      _ = _ := by unfold C; field_simp
  have h₂ := hr T hT w cut hw hc hc'
  have aux (s t : ℂ) : ‖s‖ ≤ ‖s-t‖ + ‖t‖ := by simpa using (norm_add_le (s-t) t)
  refine (aux _ (∑ q ∈ T, ∑ s ∈ sset x D, f₂ q s)).trans ?_
  refine (add_le_add h₁ h₂).trans ?_
  have hlow : 1 ≤ L x := by linarith
  calc
    _ ≤ (x:ℝ) / (L x)^31 + (x:ℝ) / (L x)^31 := by gcongr <;> norm_num
    _ = (x:ℝ) / (L x)^30 * (2 / L x) := by rw [show 31 = 30+1 by decide, pow_succ]; field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hl0).mpr hl)

end Tri

end
