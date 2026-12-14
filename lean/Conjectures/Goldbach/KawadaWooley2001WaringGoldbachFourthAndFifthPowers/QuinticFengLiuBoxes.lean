import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticDyadicWindows
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticVaughanRanges

namespace KawadaWooley.QuinticFengLiu
open Finset QuinticBilinear
noncomputable section
open scoped Classical

/-- The sharp product cutoff is unchanged by a double dyadic partition. Only
rectangles with a lattice point in the prescribed hyperbolic strip contribute. -/
theorem double_window {A B T : ℕ} (α : ℝ) (a b : ℕ→ℂ) {E : ℝ} (hE : 0≤E) (hT : 0<T)
    (h : ∀ M U Y V : ℕ, T≤M → M<U → U≤ min B (2*M) → T≤Y → Y<V → V≤ min B (2*Y) →
      (∃ x∈Ioc M U, ∃ y∈Ioc Y V,A<x*y ∧ x*y≤B) →
      ‖rectangle A B M U Y V α a b‖≤E) :
    ‖rectangle A B T B T B α a b‖ ≤ ((Nat.log 2 B+1:ℕ):ℝ)^2*E := by
  let F (m n : ℕ) := if A< m*n ∧ m*n≤B then a m*b n*AnalyticNumberTheory.ExponentialSums.e (α*((m:ℝ)*n)^5) else 0
  let L : ℝ := (Nat.log 2 B+1:ℕ)
  change ‖∑ m∈Ioc T B,∑ n∈Ioc T B,F m n‖≤L^2*E
  rw [sq,mul_assoc]
  apply Vaughan.dyadic_window_bound _ (mul_nonneg (Nat.cast_nonneg _) hE) hT
  intro M U hM hU hUB
  rw [sum_comm]
  apply Vaughan.dyadic_window_bound _ hE hT
  intro Y V hY hV hVB
  rw [sum_comm]
  change ‖rectangle A B M U Y V α a b‖≤E
  by_cases hxy : ∃ x∈Ioc M U, ∃ y∈Ioc Y V,A<x*y ∧ x*y≤B
  · exact h M U Y V hM hU hUB hY hV hVB hxy
  · have hz : rectangle A B M U Y V α a b=0 := by
      apply sum_eq_zero
      intro x hx
      apply sum_eq_zero
      intro y hy
      exact if_neg (fun h' => hxy ⟨x,hx,y,hy,h'⟩)
    simpa only [hz,norm_zero] using hE

/-- A nonempty dyadic block lies in the balanced parameter range after
cutting off both factors below P^(1/16)/2000. -/
theorem box_scales {P : ℝ} {B T M U Y V : ℕ} (hP : 1≤P) (hB : (B:ℝ)≤2*P)
    (hT : P^(1/16:ℝ)/2000≤T) (hM : T≤M) (hU : U≤2*M) (hY : T≤Y) (hV : V≤2*Y)
    (hxy : ∃ x∈Ioc M U, ∃ y∈Ioc Y V,⌊P⌋₊<x*y ∧ x*y≤B) :
    P/4<(M:ℝ)*Y ∧ (M:ℝ)*Y≤2*P ∧
    P^(1/16:ℝ)/10000≤M ∧ P^(1/16:ℝ)/10000≤Y ∧
    (M:ℝ)≤10000*P^(15/16:ℝ) ∧ (Y:ℝ)≤10000*P^(15/16:ℝ) := by
  obtain ⟨x,hx,y,hy,hlo,hhi⟩ := hxy
  have hp := zero_lt_one.trans_le hP
  have hxM := (mem_Ioc.mp hx).1.le
  have hyY := (mem_Ioc.mp hy).1.le
  have hlo' : P<((x*y:ℕ):ℝ) := (Nat.floor_lt hp.le).mp hlo
  have hu := Nat.mul_le_mul ((mem_Ioc.mp hx).2.trans hU) ((mem_Ioc.mp hy).2.trans hV)
  have hl := (Nat.cast_le (α:=ℝ)).mpr ((Nat.mul_le_mul hxM hyY).trans hhi)
  have hu' := (Nat.cast_le (α:=ℝ)).mpr hu
  push_cast at hlo' hl hu'
  have hprod := hl.trans hB
  have p := Real.rpow_pos_of_pos hp (1/16:ℝ)
  have hMT := hT.trans (Nat.cast_le.mpr hM)
  have hYT := hT.trans (Nat.cast_le.mpr hY)
  have bound (m y : ℕ) (hm : (m:ℝ)*y≤2*P) (hy' : P^(1/16:ℝ)/2000≤y) :
      (m:ℝ)≤10000*P^(15/16:ℝ) := by
    apply (le_of_mul_le_mul_right (a:=P^(1/16:ℝ)) _ p)
    rw [mul_assoc,←Real.rpow_add hp,show (15/16:ℝ)+1/16=1 by norm_num,Real.rpow_one]
    nlinarith only [hm,mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg m),hp]
  exact ⟨by nlinarith only [hlo',hu'],hprod,by linarith,by linarith,
    bound M Y hprod hYT,bound Y M (by rwa [mul_comm]) hMT⟩

/-- The coefficients obtained by imposing the two coprimality restrictions. -/
def unitWeight (q : ℕ) (a : ℕ→ℝ) (m : ℕ) : ℂ := if m.Coprime q then (a m:ℂ) else 0

theorem unitWeight_support (q : ℕ) (a : ℕ→ℝ) {m : ℕ} (h : ¬m.Coprime q) : unitWeight q a m=0 := if_neg h

private theorem unitWeight_norm (q : ℕ) (a : ℕ→ℝ) (m : ℕ) : ‖unitWeight q a m‖≤‖(a m:ℂ)‖ := by
  unfold unitWeight
  split_ifs <;> simp [norm_nonneg]

/-- Each actual long Vaughan factor has the local squared norm stipulated by
the balanced estimate. This includes the convolutional coefficient λ₁. -/
theorem box_energy {P : ℝ} {B T M U Y V q : ℕ} (hP : 1≤P) (hB : (B:ℝ)≤2*P)
    (hMU : M<U) (hu : U≤ min B (2*M)) (hv : V≤ min B (2*Y)) {a b : ℕ→ℝ}
    (ha : a=Vaughan.lambdaZero T T ∨ a=Vaughan.lambdaOne T)
    (hb : b=(fun _=>1) ∨ b=ArithmeticFunction.vonMangoldt) :
    (∑ r∈Ioc M U,‖unitWeight q a r‖^2)≤2*(M:ℝ)*(1+Real.log (2*P))^3 ∧
    (∑ n∈Ioc Y V,‖unitWeight q b n‖^2)≤2*(Y:ℝ)*(1+Real.log (2*P))^3 := by
  let ℓ := 1+Real.log (2*P)
  have hℓ : 1≤ℓ := by dsimp [ℓ];linarith only [Real.log_nonneg (show 1≤2*P by linarith)]
  have h := Vaughan.vaughan_coefficients hP hMU (le_trans hu (min_le_right ..))
    ((Nat.cast_le.mpr (hu.trans (min_le_left ..))).trans hB) hB T T (Or.inr (Or.inr ha)) (Or.inr (Or.inr hb))
  constructor
  · apply (sum_le_sum fun r _=>pow_le_pow_left₀ (norm_nonneg _) (unitWeight_norm q a r) 2).trans
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using h.1
  · calc _ ≤ ∑ _ ∈ Ioc Y V,ℓ^2 := by
           apply sum_le_sum
           intro n hn
           exact pow_le_pow_left₀ (norm_nonneg _) ((unitWeight_norm q b n).trans (h.2 n
             (mem_Ioc.mpr ⟨(Nat.zero_le Y).trans_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans (hv.trans (min_le_left ..))⟩))) 2
         _ = ((V-Y:ℕ):ℝ)*ℓ^2 := by simp
         _ ≤ (2*Y:ℕ)*ℓ^3 := by
           apply mul_le_mul (Nat.cast_le.mpr ((Nat.sub_le V Y).trans (hv.trans (min_le_right ..)))) _ (sq_nonneg _) (Nat.cast_nonneg _)
           exact (le_mul_of_one_le_right (sq_nonneg ℓ) hℓ).trans_eq (pow_succ ℓ 2).symm
         _ = _ := by push_cast;rfl

end
end KawadaWooley.QuinticFengLiu
