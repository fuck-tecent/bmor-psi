import Conjectures.Goldbach.OaildGoldRough.FI.MoveRows

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/MoveReplace.lean, Apache-2.0. -/

/-!
# Replacing the rectangular sum by an average over auxiliary primes

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Part011
at ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
The detected residue and physical support use L. The allowed moduli
and auxiliary prime sizes are controlled by H.
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus

private def moveModuli (H L Q D R : ℕ) :=
  qBand L Q ×ˢ dBand H L D ×ˢ r4Rs H R

private theorem moveModuli_sub (H L Q D R : ℕ) :
    moveModuli H L Q D R ⊆ r4Moduli H Q D R :=
  product_subset_product (filter_subset _ _) (product_subset_product
    (filter_subset _ _) (Subset.refl _))

private theorem support_sum {L M N : ℕ} {B A : ℕ → ℝ}
    (hp : Inside L B A) (γ ell : ℕ → ℕ → ℂ)
    (T : ℕ × ℕ → Finset (ℕ × ℕ × ℕ)) :
    (∑ p ∈ r4MN M N, ∑ t ∈ T p, r4Entry L B A γ ell p t) =
      ∑ p ∈ r4Support L M N, ∑ t ∈ T p, r4Entry L B A γ ell p t := by
  symm
  refine sum_subset (filter_subset _ _) fun p hm hn => sum_eq_zero fun t _ => ?_
  by_cases ha : A p.2 = 0
  · simp [r4Entry,r4Weight,ha]
  have hb : B p.1 = 0 := by
    by_contra hne
    exact hn (mem_filter.mpr ⟨hm,hp _ _ ha hne⟩)
  simp [r4Entry,r4Weight,hb]

private theorem move_form_rows {H L M N : ℕ} {B A : ℕ → ℝ} (hp : Inside L B A)
    (Q D R : ℕ) (γ ell : ℕ → ℕ → ℂ) :
    moveForm H L Q D R γ ell (r4Rect L M N B A) =
      ∑ p ∈ r4Support L M N, ∑ t ∈ moveModuli H L Q D R, r4Entry L B A γ ell p t := by
  rw [← support_sum hp γ ell (fun _ => moveModuli H L Q D R), sum_comm]
  simp only [moveForm,r4Rect,moveModuli,r4MN,sum_product,Complex.ofReal_sum,
    Complex.ofReal_mul,mul_sum,r3_hbKernel_cast,r4Entry,r4Weight,ablTripleModulus,
    mul_assoc]

private theorem move_reorder (H L M N Q D R : ℕ) (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ) :
    moveAverage H L M N Q D R B A γ ell =
      ((r4Aux H N).card:ℂ)⁻¹ * ∑ e ∈ r4Aux H N, ∑ p ∈ r4MN M N,
        ∑ t ∈ (moveModuli H L Q D R).filter
          (fun t => p.2.Coprime e ∧ (ablTripleModulus t).Coprime e),
          r4Entry L B A γ ell p t := by
  symm
  unfold moveAverage moveOuter
  rw [sum_product,sum_sigma]
  congr 1
  refine sum_congr rfl fun e he => ?_
  have he₀ := r4_aux_pos he
  simp only [r4Left,moveRight,moveInner,r4MN,moveModuli,r4MS,sum_filter,sum_product,mul_sum]
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun m _ => ?_
  by_cases hom : Odd m
  case neg => simp [hom]
  simp only [ite_eq_left hom]
  rw [sum_comm (s := Ioc N (2*N))]
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm (s := Ioc N (2*N))]
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm (s := range e)]
  refine sum_congr rfl fun r _ => ?_
  simp only [r4Entry,r4Weight,ablTripleModulus,mul_ite,mul_zero,sum_ite_eq,
    mem_range,Nat.mod_lt n he₀,ite_true,Complex.ofReal_mul]
  split <;> ring

private theorem move_average_eq {H L M N : ℕ} {B A : ℕ → ℝ} (hp : Inside L B A)
    (Q D R : ℕ) (γ ell : ℕ → ℕ → ℂ) :
    moveAverage H L M N Q D R B A γ ell =
      ((r4Aux H N).card:ℂ)⁻¹ * ∑ e ∈ r4Aux H N, ∑ p ∈ r4Support L M N,
        ∑ t ∈ (moveModuli H L Q D R).filter
          (fun t => p.2.Coprime e ∧ (ablTripleModulus t).Coprime e),
          r4Entry L B A γ ell p t := by
  rw [move_reorder]
  congr 1
  exact sum_congr rfl fun e _ => support_sum hp γ ell
    (fun p => (moveModuli H L Q D R).filter
      (fun t => p.2.Coprime e ∧ (ablTripleModulus t).Coprime e))

theorem move_replacement (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
    ∀ P M N Q D R : ℕ, ∀ (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → Inside L B A → R4Scale H (r4X H N) Q D R →
      R4Gamma J Q D H γ → R4Lambda J D R H ell →
      ‖moveAverage H L M N Q D R B A γ ell - moveForm H L Q D R γ ell (r4Rect L M N B A)‖ ≤
        ((H:ℝ)/(Real.log H)^a)/2 := by
  classical
  have h := r4_average (δ := 4/1000000) (B := 1) (C := 1) (ε := 1/2)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (J+J+J) 11 11 a
  filter_upwards [r4_moduli_mem,tendsto_natCast_atTop_atTop.eventually h,eventually_gt_atTop 0]
    with H hm ha hh L _ _ hL P M N Q D R B A γ ell hp hi hs hg he
  rw [move_form_rows hi,move_average_eq hi]
  have hl := Real.log_natCast_nonneg H
  by_cases hu : Real.log N / Real.log H < 4399/10000
  · simp [r4Aux,hu]
    positivity
  · have hT := hm _ Q D R hs
    have hsub := moveModuli_sub H L Q D R
    have hML : r4Support L M N ⊆ r4Support H M N := by
      intro p hp'
      obtain ⟨hmem, hlt⟩ := mem_filter.mp hp'
      exact mem_filter.mpr ⟨hmem, hlt.trans_le hL⟩
    have hrow (p : ℕ × ℕ) (hp' : p ∈ r4Support L M N) :
        p.1 * p.2 ∈ (Ioc 0 H).erase L :=
      mem_erase.mpr ⟨(mem_filter.mp hp').2.ne, (mem_erase.mp (r4_support_mem (hML hp'))).2⟩
    have he' := ha L H (r4E H) hh hL (by rw [one_mul]) (Nat.le_ceil _)
      (r4Support L M N) (fun _ => moveModuli H L Q D R)
      hrow (fun _ _ _ h => hT _ (hsub h)) (r4Weight B A γ ell)
      (fun _ h₁ t h₂ => r4_weight_bound hp hg he (hML h₁) (hsub h₂) (hT t (hsub h₂)))
    rw [r4Aux,ite_eq_right hu]
    rw [show (H:ℝ)/(Real.log H)^a/2 = (1/2:ℝ)*H/(Real.log H)^a by ring]
    exact he'

theorem move_cauchy (H L M N Q D R : ℕ) (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ) :
    ‖moveAverage H L M N Q D R B A γ ell‖^2 ≤
      r4OuterCost H M N Q D B γ * moveVariance H L M N Q D R A ell := by
  rw [moveAverage,norm_mul,norm_inv,Complex.norm_natCast,mul_pow,r4OuterCost,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq _ (fun w => ‖r4Left B γ w‖)
    (fun w => ‖moveRight H L N R A ell w‖)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (move_outer_sub H L M N Q D) (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _)

end FIGold
