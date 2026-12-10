import Mathlib

open Finset Filter
open scoped Topology
namespace SingularWallisFloor

noncomputable def kTwin (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1

-- Convergence estimates adapted from the verified KcDeviationSquaresCount module.
/-- The factor 1 - 1/(n-1)^2 lies in (0, 1] for n at least 3. -/
theorem twin_factor_bounds (p : ℕ) (hp : 3 ≤ p) :
    0 < 1 - 1/((p : ℝ)-1)^2 ∧ 1 - 1/((p : ℝ)-1)^2 ≤ 1 := by
  have h3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have h4 : (4:ℝ) ≤ ((p:ℝ)-1)^2 := by nlinarith
  constructor
  · have h5 : 1/((p : ℝ)-1)^2 ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  · have h5 : 0 ≤ 1/((p : ℝ)-1)^2 := by positivity
    linarith

/-- Every twin factor lies in (0, 1]. -/
theorem twin_pos_le (p : ℕ) : 0 < kTwin p ∧ kTwin p ≤ 1 := by
  unfold kTwin
  split_ifs with h
  · exact twin_factor_bounds p h.2
  · exact ⟨one_pos, le_refl _⟩

/-- Every twin factor is at least 1 - 1/(n-1)^2. -/
theorem twin_ge_factor (N : ℕ) : 1 - 1/((N:ℝ)-1)^2 ≤ kTwin N := by
  unfold kTwin
  split_ifs with h
  · exact le_refl _
  · have h5 : 0 ≤ 1/((N:ℝ)-1)^2 := by positivity
    linarith

/-- The defect 1 - kTwin p is at most 4 / p^2. -/
theorem twin_defect_le (p : ℕ) : 1 - kTwin p ≤ 4 * (1 / (p:ℝ)^2) := by
  unfold kTwin
  split_ifs with h
  · have h3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast h.2
    have hp0 : (0:ℝ) < (p:ℝ)^2 := by positivity
    have hq0 : (0:ℝ) < ((p:ℝ)-1)^2 := by nlinarith
    have h5 : 1 / ((p:ℝ)-1)^2 ≤ 4 * (1/(p:ℝ)^2) := by
      rw [div_le_iff₀ hq0, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hp0]
      nlinarith
    linarith
  · have h5 : (0:ℝ) ≤ 4 * (1 / (p:ℝ)^2) := by positivity
    linarith

/-- The twin factors are multipliable. -/
theorem twin_multipliable : Multipliable kTwin := by
  have hs : Summable (fun p : ℕ => ‖(1 - kTwin p)‖) := by
    have hmaj : Summable (fun n : ℕ => 4 * (1 / (n:ℝ)^2)) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 4
    refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_) hmaj
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(twin_pos_le p).2])]
    exact twin_defect_le p
  have h := multipliable_one_sub_of_summable hs
  have he : (fun p : ℕ => 1 - (1 - kTwin p)) = kTwin := by
    funext p; ring
  rw [he] at h
  exact h

private theorem paired (k : ℕ) :
    1 ≤ Real.Wallis.W k * ∏ p ∈ range (2*k+3), kTwin p := by
  induction k with
  | zero => norm_num [Real.Wallis.W,prod_range_succ,kTwin]
  | succ k ih =>
    let t : ℝ := 2*(k:ℝ)+2
    have ht : 2 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hodd : 1-1/t^2 ≤ kTwin (2*k+3) := by
      convert twin_ge_factor (2*k+3) using 1
      push_cast; dsimp [t]; ring_nf
    have heven : kTwin (2*k+4) = 1 := by
      unfold kTwin
      apply ite_eq_right
      intro h
      have hd : 2 ∣ 2*k+4 := ⟨k+2, by omega⟩
      have ht := (Nat.dvd_prime h.1).mp hd
      omega
    let w := t/(t-1)*(t/(t+1))
    have hw : 0 ≤ w := by dsimp [w]; apply mul_nonneg <;> apply div_nonneg <;> linarith
    have hstep : 1 ≤ w*kTwin (2*k+3) := by
      calc 1 = w*(1-1/t^2) := by dsimp [w]; field_simp [show t-1≠0 by linarith,show t+1≠0 by linarith,show t≠0 by linarith]; ring
           _ ≤ _ := mul_le_mul_of_nonneg_left hodd hw
    rw [Real.Wallis.W_succ, show 2*(k+1)+3=(2*k+3+1)+1 by omega,prod_range_succ,prod_range_succ,heven,mul_one]
    have he : (2*(k:ℝ)+2)/(2*k+1)*((2*k+2)/(2*k+3)) = w := by
      dsimp [w,t]; ring_nf
    rw [he]
    calc 1 ≤ (Real.Wallis.W k * ∏ p ∈ range (2*k+3),kTwin p)*(w*kTwin (2*k+3)) :=
               one_le_mul_of_one_le_of_one_le ih hstep
         _ = _ := by ring

theorem lower : 2/Real.pi ≤ ∏' p : ℕ, kTwin p := by
  have hT : Tendsto (fun n : ℕ => 2*n+3) atTop atTop :=
    tendsto_atTop.mpr (fun b => eventually_atTop.2 ⟨b,fun n hn => by omega⟩)
  apply ge_of_tendsto (twin_multipliable.tendsto_prod_tprod_nat.comp hT)
  apply Eventually.of_forall
  intro k
  have h := (paired k).trans (mul_le_mul_of_nonneg_right (Real.Wallis.W_le k)
    (prod_nonneg fun p _ => (twin_pos_le p).1.le))
  apply (div_le_iff₀ Real.pi_pos).2
  dsimp only [Function.comp_apply]
  linarith

end SingularWallisFloor


theorem SingularWallisFloor.normalized : (by
  classical
  exact
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    2/Real.pi ≤ C₀ ∧ ∀ N : ℕ, 2 ≤ N → Even N →
      1/2 ≤ SS N*(Real.pi/8)) := by
  classical
  dsimp only
  have hc := SingularWallisFloor.lower
  refine ⟨hc, ?_⟩
  intro N _ _
  have hprod : 1 ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2) := by
    apply one_le_prod₀
    intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    apply (one_le_div (by linarith)).2
    linarith
  change 1/2 ≤ 2*(∏' p : ℕ, SingularWallisFloor.kTwin p) *
    (∏ p ∈ N.primeFactors.filter (fun p => 2<p), ((p:ℝ)-1)/((p:ℝ)-2)) * (Real.pi/8)
  calc (1/2:ℝ) = 2*(2/Real.pi)*1*(Real.pi/8) := by field_simp; norm_num
       _ ≤ _ := by
         have hc0 : 0 ≤ ∏' p : ℕ, SingularWallisFloor.kTwin p := (by positivity : 0 ≤ 2/Real.pi).trans hc
         gcongr
