import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APBiasMoment

/-! Pay the second moment and then Cauchy–Schwarz in the long variable. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Filter
namespace Bias


open TDAP.Complete.Frame
variable {x M N Q c b n m q w z : ℕ} {a : ℤ} {S r : ℝ} {A : Finset ℕ} {β : ℕ → ℝ}

private theorem scalar {U H T C : ℝ} (hu : 100 ≤ U) (hH : 0 ≤ H) (hc : C ≤ U) :
    U^200 * (H*T^2 / U^9989 + H*C*(T^2 / U^9000)) ≤ H*T^2 / U^8000 := by
  have h1 : 1 ≤ U := by linarith
  have hp := zero_lt_one.trans_le h1
  rw [mul_add]
  have he : 0 ≤ H*T^2 / U^8001 := by positivity
  have hi : U^200 * (H*T^2 / U^9989) ≤ H*T^2 / U^8001 := by
    calc
      _ = H*T^2 / U^9789 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ h1 (by decide))
  have hj : U^200 * (H*C*(T^2 / U^9000)) ≤ H*T^2 / U^8001 := by
    calc
      _ ≤ U^200 * (H*U*(T^2 / U^9000)) := by gcongr
      _ = H*T^2 / U^8799 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ h1 (by decide))
  calc
    _ ≤ U * (H*T^2 / U^8001) :=
      (add_le_add hi hj).trans ((two_mul _).symm.le.trans
        (mul_le_mul_of_nonneg_right (by linarith) he))
    _ = _ := by field_simp

theorem moment_bound : ∀ᶠ x : ℕ in atTop, ∀ {M N Q c b : ℕ} {a : ℤ},
    Pad x M N Q c b a → ∀ {A : Finset ℕ} {β : ℕ → ℝ}, (∀ n ∈ A, Short N c a n) →
    (∀ n ∈ A, |β n| ≤ L x^100) → ∀ {S r : ℝ}, 1 ≤ S → S ≤ P x → r ≤ 2 →
    moment M Q c b (Z x) a S r A β ≤ M * (N:ℝ)^2 / L x^8000 := by
  filter_upwards [cumul_sum,mass_sum,tendsto_L.eventually (eventually_ge_atTop ‖majorHat 0‖)]
    with x hc hm ht
  intro M N Q c b a p A β hA hβ S r hs hS hr
  have hl : 0 < L x := zero_lt_one.trans_le p.lone
  have hbb : ∀ n ∈ A, ∀ m ∈ A, |β n * β m| ≤ L x^200 := by
    intro n hn m hm'
    rw [abs_mul,show 200 = 100+100 by rfl,pow_add]
    exact mul_le_mul (hβ n hn) (hβ m hm') (abs_nonneg _) (by positivity)
  rw [expand_moment]
  refine le_trans ?_ (scalar p.large (Nat.cast_nonneg M) (T:=N) ht)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (hc p hA hs hS hr)
    (mul_le_mul_of_nonneg_left (hm p hA) (by positivity))) (by positivity))
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n hn => sum_le_sum fun m hm' => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (hbb n hn m hm') quad_bound (abs_nonneg _) (by positivity)

theorem line_sum_sq {I : Finset ℕ} (hI : I ⊆ Ioc (M/2) M) :
    (∑ l ∈ I, (line Q c b z a S r A β l)^2) ≤ moment M Q c b z a S r A β := by
  have hsub : I ⊆ Icc 1 ⌊4*(M:ℝ)⌋₊ := by
    rw [show ⌊4*(M:ℝ)⌋₊ = 4*M by norm_cast;rw [Nat.floor_natCast]]
    intro l hl
    have := mem_Ioc.mp (hI hl)
    exact mem_Icc.mpr (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (f:=fun l : ℕ => long ((l:ℝ)/M) * (line Q c b z a S r A β l)^2)
    fun l _ _ => mul_nonneg long.nonneg (sq_nonneg _))
  refine sum_le_sum fun l hl => ?_
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (hI hl)
  have hp : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
  have he : 1/2 ≤ (l:ℝ)/M := by
    rw [le_div_iff₀ hp]
    have hh : (M:ℝ) ≤ 2*l := by exact_mod_cast (by omega : M ≤ 2*l)
    linarith
  rw [long_one he ((div_le_one hp).mpr (by exact_mod_cast h₂)),one_mul]

theorem smooth_sum : ∀ᶠ x : ℕ in atTop, ∀ {M N Q c b : ℕ} {a : ℤ},
    Pad x M N Q c b a → ∀ {A I : Finset ℕ} {β α : ℕ → ℝ}, (∀ n ∈ A, Short N c a n) →
    (∀ n ∈ A, |β n| ≤ L x^100) → I ⊆ Ioc (M/2) M → (∀ l ∈ I, |α l| ≤ L x^100) →
    ∀ {S r : ℝ}, 1 ≤ S → S ≤ P x → r ≤ 2 →
    |∑ l ∈ I, α l * line Q c b (Z x) a S r A β l| ≤ (x:ℝ) / L x^3900 := by
  filter_upwards [moment_bound] with x h
  intro M N Q c b a p A I β α hA hβ hI hα S r hs hS hr
  have hl : 0 < L x := zero_lt_one.trans_le p.lone
  have ha : (∑ l ∈ I, (α l)^2) ≤ (M:ℝ) * (L x^100)^2 := by
    refine (sum_le_card_nsmul _ _ ((L x^100)^2) fun l h' => ?_).trans ?_
    · rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (hα l h') _
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_card hI).trans (by rw [Nat.card_Ioc];omega))) (sq_nonneg _)
  have hb := (line_sum_sq (S:=S) (r:=r) hI).trans (h p hA hβ hs hS hr)
  have hx : (M:ℝ)*N ≤ x := by exact_mod_cast p.box.hi
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine (sum_mul_sq_le_sq_mul_sq I α _).trans ?_
  refine (mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  calc
    _ = (M*N/L x^3900:ℝ)^2 := by field_simp
    _ ≤ _ := by gcongr

end Bias

end TDAP.Complete
end
