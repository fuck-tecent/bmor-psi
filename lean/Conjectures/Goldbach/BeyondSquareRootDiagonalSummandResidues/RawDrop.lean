import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.PrimeCover
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.PrimeRaw

/- The four exceptional lines lose one short variable. The pointwise bound on the
   Selberg majorant is only used on these lines, after prime majorization. -/
namespace GBDiag.Refine

noncomputable section
open Finset GreenTao
open scoped BigOperators

theorem nu_bound (W Z : ℕ) (n : ℤ) : |nu W Z n| ≤ (Z:ℝ)^3 := by
  have hc : ((selbergSupp W Z).card:ℝ) ≤ (Z:ℝ) := by
    have hs : (selbergSupp W Z).card ≤ (Icc 1 Z).card := card_le_card (filter_subset _ _)
    rw [Nat.card_Icc] at hs
    exact_mod_cast (show (selbergSupp W Z).card ≤ Z by omega)
  have hg : selbergG W Z ≤ (Z:ℝ) := by
    change (∑ d ∈ selbergSupp W Z, 1 / (d.totient:ℝ)) ≤ (Z:ℝ)
    calc
      _ ≤ ∑ _d ∈ selbergSupp W Z, (1:ℝ) := by
        apply sum_le_sum
        intro d hd
        have hp := Nat.totient_pos.mpr (show 0 < d from (mem_Icc.mp (mem_filter.mp hd).1).1)
        have hp' : 1 ≤ (d.totient:ℝ) := by exact_mod_cast hp
        exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hp' |>.trans (by norm_num)
      _ ≤ _ := by simpa using hc
  have hs : |selbergSum W Z n.natAbs| ≤ (Z:ℝ) := by
    unfold selbergSum
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun d _ => abs_selbergLam_le_one W Z d).trans ?_)
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      le_trans (Nat.cast_le.mpr (card_le_card (filter_subset (fun d => d ∣ n.natAbs)
        (selbergSupp W Z)))) hc
  rw [nu, abs_mul, abs_of_nonneg (selbergG_nonneg W Z), abs_pow, show 3 = 1 + 2 by rfl,
    pow_add, pow_one]
  exact mul_le_mul hg (pow_le_pow_left₀ (abs_nonneg _) hs _) (sq_nonneg _) (Nat.cast_nonneg _)

private theorem rad_nonempty (M : ℕ) : (rad M).Nonempty := by
  rw [← card_pos, rad_size]; omega

private theorem pin {C : ℝ} (hc : 0 ≤ C) (z : ℤ) (M : ℕ) :
    (𝔼 g ∈ rad M, if g = z then C else 0) ≤ C / ((rad M).card:ℝ) := by
  rw [expect_eq_sum_div_card, sum_ite_eq']
  exact div_le_div_of_nonneg_right (by split <;> first | exact le_rfl | exact hc) (Nat.cast_nonneg _)

private theorem expect_add_le {α : Type} {s : Finset α} (hs : s.Nonempty)
    {f g : α → ℝ} {C : ℝ} (h : ∀ i ∈ s, f i ≤ g i + C) :
    (𝔼 i ∈ s, f i) ≤ (𝔼 i ∈ s, g i) + C := by
  simpa only [expect_add_distrib, expect_const hs] using expect_le_expect h

private theorem drop_line {C : ℝ} (hc : 0 ≤ C) (M : ℕ)
    {d : ℕ} (hd : 0 < d) (h : ℤ) (A : ℤ → ℝ) (hA : ∀ g, A g ≤ C) :
    (𝔼 g ∈ rad M, A g) ≤ (𝔼 g ∈ rad M, if nondeg ((d:ℤ)*h) g then A g else 0)
      + ((if h = 0 then C else 0) + 3 * (C / ((rad M).card:ℝ))) := by
  let B : ℤ → ℝ := fun g => if nondeg ((d:ℤ)*h) g then A g else 0
  by_cases hh : h = 0
  · subst h
    simp only [nondeg, mul_zero, zero_mul, ne_eq, not_true_eq_false, ↓reduceIte,
      expect_const_zero, zero_add]
    exact (expect_le (rad_nonempty M) (fun g _ => hA g)).trans
      (le_add_of_nonneg_right (by positivity))
  rw [ite_eq_right hh, zero_add]
  have he (g : ℤ) : A g ≤ B g +
      ((if g = 0 then C else 0) + (if g = -((d:ℤ)*h) then C else 0) +
        (if g = (d:ℤ)*h then C else 0)) := by
    unfold B
    have hz := mul_ne_zero (show (d:ℤ) ≠ 0 by omega) hh
    split
    · exact le_add_of_nonneg_right (by split_ifs <;> positivity)
    · rename_i hn
      have ha : g = 0 ∨ g = -((d:ℤ)*h) ∨ g = (d:ℤ)*h := by
        simp only [nondeg, ne_eq, not_not, mul_eq_zero, hz, false_or, sub_eq_zero] at hn
        rcases hn with (hg | hg) | hg
        · exact Or.inl hg
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr hg.symm)
      refine (hA g).trans ?_
      rcases ha with hg | hg | hg <;> rw [ite_eq_left hg] <;> split_ifs <;> linarith
  refine le_trans (expect_le_expect (s := rad M) (fun g _ => he g)) ?_
  simp only [expect_add_distrib, B]
  linarith only [pin hc 0 M, pin hc (-((d:ℤ)*h)) M, pin hc ((d:ℤ)*h) M]

private theorem drop_cost {C : ℝ} (hc : 0 ≤ C) {M D : ℕ} (hD : 0 < D) (hM : 0 < M) :
    C / ((rad (M/D)).card:ℝ) + 3 * (C / ((rad M).card:ℝ)) ≤
      4 * D * C / (M:ℝ) := by
  have hm : 0 < (M:ℝ) := by positivity
  have h₁ : C / ((rad (M/D)).card:ℝ) ≤ D * C / (M:ℝ) := by
    have hn : M ≤ (rad (M/D)).card * D := by
      rw [rad_size]
      exact ((Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)).le.trans
        (Nat.mul_le_mul_right D (by omega))
    have hn' : (M:ℝ) ≤ ((rad (M/D)).card:ℝ) * D := by exact_mod_cast hn
    have hp : 0 < ((rad (M/D)).card:ℝ) := by exact_mod_cast card_pos.mpr (rad_nonempty _)
    rw [div_le_div_iff₀ hp hm]
    nlinarith only [mul_le_mul_of_nonneg_left hn' hc]
  have h₂ : C / ((rad M).card:ℝ) ≤ D * C / (M:ℝ) := by
    have hn : M ≤ (rad M).card * D := by rw [rad_size]; nlinarith
    have hn' : (M:ℝ) ≤ ((rad M).card:ℝ) * D := by exact_mod_cast hn
    have hp : 0 < ((rad M).card:ℝ) := by exact_mod_cast card_pos.mpr (rad_nonempty _)
    rw [div_le_div_iff₀ hp hm]
    nlinarith only [mul_le_mul_of_nonneg_left hn' hc]
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 3))).trans
    (by apply le_of_eq; ring)

private theorem drop_lines {C : ℝ} (hc : 0 ≤ C) {M D d : ℕ}
    (hD : 0 < D) (hM : 0 < M) (hd : 0 < d) (A : ℤ → ℤ → ℝ) (hA : ∀ h g, A h g ≤ C) :
    (𝔼 h ∈ rad (M / D), 𝔼 g ∈ rad M, A h g) ≤
      (𝔼 h ∈ rad (M / D), 𝔼 g ∈ rad M, if nondeg ((d:ℤ)*h) g then A h g else 0) +
      4 * D * C / (M:ℝ) := by
  refine le_trans (expect_le_expect fun h _ => drop_line hc M hd h (A h) (hA h)) ?_
  rw [expect_add_distrib, expect_add_distrib (f := fun h : ℤ => if h = 0 then C else 0),
    Finset.expect_const (rad_nonempty _)]
  exact add_le_add le_rfl ((add_le_add (pin hc 0 _) le_rfl).trans (drop_cost hc hD hM))

private theorem quad_bound {f : ℤ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B)
    (W Z : ℕ) (x u v r : ℤ) : quad f x u v * nu W Z r ≤ B^4 * (Z:ℝ)^3 := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine mul_le_mul ?_ (nu_bound W Z r) (abs_nonneg _) (by positivity)
  unfold quad
  simp only [abs_mul]
  rw [show B^4 = B*B*B*B by ring]
  gcongr <;> apply hf

private theorem move_t (N M D d W Z T a : ℕ) (f : ℤ → ℝ) :
    (𝔼 t ∈ boxT T, stepMean N M D d f ((W:ℤ)*t+a) * nu W Z ((W:ℤ)*t+a)) =
      (𝔼 h ∈ rad (M / D), 𝔼 g ∈ rad M, 𝔼 x ∈ seg N, 𝔼 t ∈ boxT T,
        quad f x (((W:ℤ)*t+a)*((d:ℤ)*h)) (((W:ℤ)*t+a)*g) * nu W Z ((W:ℤ)*t+a)) := by
  simp only [stepMean, expect_mul]
  rw [expect_comm]
  apply expect_congr rfl
  intro _ _
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

theorem full_raw {N M D W Z T : ℕ} (hN : 0 < N) (hM : 0 < M) (hD : 0 < D) (hW : 0 < W)
    {f : ℤ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) :
    full D M W Z T N f ≤ |raw D M W Z T N f| + 4 * D * (B^4 * (Z:ℝ)^3) / (M:ℝ) := by
  refine le_trans ?_ (add_le_add (le_abs_self _) le_rfl)
  unfold full raw
  apply expect_add_le (band_nonempty hD)
  intro d hd
  have hd' : 0 < d := hD.trans_le (mem_Ico.mp hd).1
  apply expect_add_le (units_nonempty hW)
  intro a _
  rw [move_t]
  apply drop_lines (by positivity) hD hM hd'
  intro h g
  apply expect_le (card_pos.mp ((seg_size N).symm ▸ hN))
  intro x _
  apply expect_le (box_nonempty T)
  intro t _
  exact quad_bound hB hf W Z _ _ _ _

end
end GBDiag.Refine
