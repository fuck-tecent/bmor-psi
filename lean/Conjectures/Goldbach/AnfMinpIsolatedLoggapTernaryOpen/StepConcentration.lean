import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.FirstMomentsAtScale
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.SecondMomentScale
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.ConcentrationCore

namespace Goldbach.IsolatedLoggap

open Filter Finset
open scoped BigOperators Classical


noncomputable def stepWeightSum (P₁ P₂ : Finset ℕ) (Y : ℕ) (l : ℤ) (J : ℕ)
    (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) (q : ℕ) : ℝ :=
  ∑ u ∈ range Y, weight P₂ a₂ (retained P₁ a₁ q (l+u) J)


noncomputable def badPrimeSteps (P₁ P₂ : Finset ℕ) (Y : ℕ) (Q : Finset ℕ)
    (l : ℤ) (J : ℕ) (t : ℝ) (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂) : Finset ℕ :=
  badDeviations Q (fun _ _ _ => True) (stepWeightSum P₁ P₂ Y l J) Y t a₁ a₂

theorem mem_badPrimeSteps {P₁ P₂ : Finset ℕ} {Y : ℕ} {Q : Finset ℕ} {l : ℤ} {J : ℕ}
    {t : ℝ} {a₁ : ResidueChoices P₁} {a₂ : ResidueChoices P₂} {q : ℕ} :
    q ∈ badPrimeSteps P₁ P₂ Y Q l J t a₁ a₂ ↔
      q ∈ Q ∧ t < |stepWeightSum P₁ P₂ Y l J a₁ a₂ q - Y| := by
  simp [badPrimeSteps, badDeviations]

theorem good_stepWeightSum_pos {P₁ P₂ : Finset ℕ} {Y : ℕ} {Q : Finset ℕ} {l : ℤ}
    {J : ℕ} {t : ℝ} {a₁ : ResidueChoices P₁} {a₂ : ResidueChoices P₂} {q : ℕ}
    (hq : q ∈ Q) (hgood : q ∉ badPrimeSteps P₁ P₂ Y Q l J t a₁ a₂) (ht : t < Y) :
    0 < stepWeightSum P₁ P₂ Y l J a₁ a₂ q := by
  have h := (abs_le.mp (le_of_not_gt (fun h => hgood (mem_badPrimeSteps.mpr ⟨hq,h⟩)))).1
  linarith

theorem sameStepMoment_eq_mean_stepWeightSum_sq (P₁ P₂ : Finset ℕ)
    [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)]
    (Y : ℕ) (Q : Finset ℕ) (l : ℤ) (J : ℕ) :
    sameStepMoment P₁ P₂ Y Q l J =
      mean₂ (fun a₁ a₂ => ∑ q ∈ Q, (stepWeightSum P₁ P₂ Y l J a₁ a₂ q)^2) := by
  unfold sameStepMoment mean₂
  congr 1
  funext a₁
  congr 1
  funext a₂
  simp only [stepWeightSum, pow_two, Finset.sum_mul_sum, Finset.sum_product]
  rw [Finset.sum_comm (s := Q)]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_comm]



theorem badPrimeSteps_concentration (P₁ P₂ : Finset ℕ)
    [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)]
    (Y : ℕ) (Q : Finset ℕ) (l : ℤ) (J : ℕ) {e₁ e₂ t : ℝ} (ht : 0 < t)
    (h₁ : (Y : ℝ)*Q.card - e₁*((Y : ℝ)*Q.card) ≤
      mean₂ (fun a₁ a₂ => ∑ q ∈ Q, stepWeightSum P₁ P₂ Y l J a₁ a₂ q))
    (h₂ : sameStepMoment P₁ P₂ Y Q l J ≤ (Y : ℝ)^2*Q.card + e₂*((Y : ℝ)^2*Q.card)) :
    let V := (2*e₁+e₂)*((Y : ℝ)^2*Q.card)
    (mean₂ (fun a₁ a₂ => ∑ q ∈ Q, (stepWeightSum P₁ P₂ Y l J a₁ a₂ q-Y)^2) ≤ V) ∧
    (mean₂ (fun a₁ a₂ => ((badPrimeSteps P₁ P₂ Y Q l J t a₁ a₂).card : ℝ)) ≤ V/t^2) ∧
    (mean₂ (fun a₁ a₂ => ∑ q ∈ badPrimeSteps P₁ P₂ Y Q l J t a₁ a₂,
      stepWeightSum P₁ P₂ Y l J a₁ a₂ q) ≤ ((Y : ℝ)/t^2+1/t)*V) := by
  classical
  let f := stepWeightSum P₁ P₂ Y l J
  let g : ResidueChoices P₁ → ResidueChoices P₂ → ℕ → Prop := fun _ _ _ => True
  have hg : mean₂ (fun a₁ a₂ => ∑ q ∈ Q,
      @ite ℝ (g a₁ a₂ q) (Classical.propDecidable _) 1 0) = Q.card := by
    simp [g, mean₂, mean_const]
  rw [sameStepMoment_eq_mean_stepWeightSum_sq] at h₂
  have hV := mean₂_centered_sq_le Q g f (Nat.cast_nonneg Y)
    (fun _ _ _ _ h => False.elim (h trivial)) hg h₁ h₂
  refine ⟨?_, mean₂_bad_count_le Q g f ht hV,
    mean₂_bad_mass_le Q g f (Nat.cast_nonneg Y) ht hV⟩
  simpa [g] using hV

private theorem step_moment_first_eq (P₁ P₂ : Finset ℕ)
    [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)]
    (Y : ℕ) (Q : Finset ℕ) (l : ℤ) (J : ℕ) :
    mean₂ (fun a₁ a₂ => ∑ n ∈ (range Y).image (fun u : ℕ => l+(u:ℤ)), ∑ q ∈ Q,
      weight P₂ a₂ (retained P₁ a₁ q n J)) =
      mean₂ (fun a₁ a₂ => ∑ q ∈ Q, stepWeightSum P₁ P₂ Y l J a₁ a₂ q) := by
  have hinj : Function.Injective (fun u : ℕ => l+(u:ℤ)) := by
    intro u v h
    exact Int.ofNat.inj (add_left_cancel h)
  unfold mean₂
  congr 1
  funext a₁
  congr 1
  funext a₂
  dsimp only
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.sum_comm]
  rfl

private theorem step_decay_identity {H M ε : ℝ} (hH : 0 < H) :
    (H^2/H^M)*(H^(1+ε))^2 = 1/H^(M-4-2*ε) := by
  calc
    _ = H^((2 : ℝ)-M)*(H^(1+ε)*H^(1+ε)) := by
      simp only [Real.rpow_sub hH, Real.rpow_two, pow_two]
    _ = H^((2 : ℝ)-M)*H^((1+ε)+(1+ε)) := by rw [Real.rpow_add hH (1+ε) (1+ε)]
    _ = H^(-(M-4-2*ε)) := by rw [← Real.rpow_add hH]; congr 1; ring
    _ = _ := by rw [Real.rpow_neg hH.le, one_div]

set_option maxHeartbeats 800000 in


theorem eventually_gabdullin_bad_prime_steps {ξ M K A ε : ℝ}
    (hξ : 1 < ξ) (hM : 2 < M) (hK : 0 < K) (hA : 1 ≤ A) (hε : 0 ≤ ε) :
    ∃ C H₀ : ℝ, 0 < C ∧ 2 ≤ H₀ ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (y H : ℝ) (P₁ P₂ : Finset ℕ) (Y : ℕ) (l : ℤ) (i : ℕ)
        [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)],
        x ≤ y → y ≤ x^2 → H₀ ≤ H → H^2*Real.log (Real.log x)^2 ≤ Real.log x →
        (i = 1 ∨ i = 3) → (∀ p ∈ P₁, p.Prime) →
        (∀ p ∈ P₂, p.Prime ∧ ⌊H^M⌋₊ < p ∧ p ≤ ⌊(y/H)/ξ⌋₊) →
        ⌊y/H⌋₊ ≤ Y → (Y : ℝ) ≤ A*y →
        let Q := primeClass 4 i ⌊(y/H)/ξ⌋₊ ⌊y/H⌋₊
        let J := ⌊K*H⌋₊
        let t := y/H^(1+ε)
        (mean₂ (fun a₁ a₂ => ((badPrimeSteps P₁ P₂ Y Q l J t a₁ a₂).card : ℝ)) ≤
          C*(Q.card : ℝ)/H^(M-4-2*ε)) ∧
        (mean₂ (fun a₁ a₂ => ∑ q ∈ badPrimeSteps P₁ P₂ Y Q l J t a₁ a₂,
          stepWeightSum P₁ P₂ Y l J a₁ a₂ q) ≤ C*y*(Q.card : ℝ)/H^(M-4-2*ε)) := by
  obtain ⟨H₁,hH₁,hfirst⟩ := eventually_gabdullin_first_moments hξ hM (show (0 : ℝ) < 1 by norm_num) hK
  obtain ⟨C₂,H₂,hC₂,hH₂,hsecond⟩ := eventually_gabdullin_second_moments hξ hM hK
  let D := 8*K^2+C₂
  let C := D*A^2*(A+1)
  have hA0 : 0 < A := by linarith
  refine ⟨C,max H₁ H₂, by dsimp [C,D]; positivity, hH₁.trans (le_max_left _ _),?_⟩
  filter_upwards [hfirst,hsecond,eventually_ge_atTop (1 : ℝ)] with x h₁ h₂ hx
  intro y H P₁ P₂ Y l i _ _ hxy hy hH hcap hi hP₁ hP₂ hY hAY
  dsimp only
  let Q := primeClass 4 i ⌊(y/H)/ξ⌋₊ ⌊y/H⌋₊
  let J := ⌊K*H⌋₊
  let t := y/H^(1+ε)
  let N := (range Y).image (fun u : ℕ => l+(u:ℤ))
  let e₁ := 4*K^2*(H^2/H^M)
  let e₂ := C₂*(H^2/H^M)
  let V := (2*e₁+e₂)*((Y : ℝ)^2*Q.card)
  let B := H^(M-4-2*ε)
  let R := D*A^2*(Q.card : ℝ)/B
  have hH' := hH₁.trans ((le_max_left _ _).trans hH)
  have hH0 : 0 < H := by linarith
  have hHone : 1 ≤ H := by linarith
  have hy0 : 0 < y := by linarith
  have hp : 0 < H^(1+ε) := Real.rpow_pos_of_pos hH0 _
  have ht : 0 < t := div_pos hy0 hp
  have htY : t ≤ y := div_le_self hy0.le (Real.one_le_rpow hHone (by linarith))
  have hB : 0 < B := Real.rpow_pos_of_pos hH0 _
  have hR : 0 ≤ R := by dsimp [R,D]; positivity
  have hN : N.card = Y := by
    have hinj : Function.Injective (fun u : ℕ => l+(u:ℤ)) :=
      fun _ _ h => Int.ofNat.inj (add_left_cancel h)
    dsimp [N]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hfirst := (h₁ y H P₁ P₂ N i hxy hy ((le_max_left _ _).trans hH) hcap hi hP₁ hP₂).2.1
  change |mean₂ (fun a₁ a₂ => ∑ n ∈ N, ∑ q ∈ Q, weight P₂ a₂ (retained P₁ a₁ q n J)) -
    (N.card : ℝ)*Q.card| ≤ e₁*N.card*Q.card at hfirst
  have hfeq := step_moment_first_eq P₁ P₂ Y Q l J
  change mean₂ (fun a₁ a₂ => ∑ n ∈ N, ∑ q ∈ Q, weight P₂ a₂ (retained P₁ a₁ q n J)) = _ at hfeq
  rw [hfeq, hN] at hfirst
  have hsecond := (h₂ y H P₁ P₂ ∅ Y l i hxy hy ((le_max_right _ _).trans hH)
    hcap hi hP₁ hP₂ hY).1
  change |sameStepMoment P₁ P₂ Y Q l J - (Y : ℝ)^2*Q.card| ≤ e₂*((Y : ℝ)^2*Q.card) at hsecond
  obtain ⟨_,hcount,hmass⟩ := badPrimeSteps_concentration P₁ P₂ Y Q l J (e₁ := e₁) (e₂ := e₂) ht
    (by linarith only [(abs_le.mp hfirst).1]) (by linarith only [(abs_le.mp hsecond).2])
  have hVR : V/t^2 ≤ R := by
    have hYratio : (Y : ℝ)/y ≤ A := (div_le_iff₀ hy0).mpr hAY
    have hYratio0 : 0 ≤ (Y : ℝ)/y := by positivity
    calc
      _ = D*((Y : ℝ)/y)^2*(Q.card : ℝ)*((H^2/H^M)*(H^(1+ε))^2) := by
        rw [show V = D*(H^2/H^M)*((Y : ℝ)^2*Q.card) by dsimp [V,D,e₁,e₂]; ring]
        dsimp [t]
        have hpM : H^M ≠ 0 := (Real.rpow_pos_of_pos hH0 _).ne'
        field_simp [hy0.ne', hp.ne', hpM]
      _ = D*((Y : ℝ)/y)^2*(Q.card : ℝ)/B := by
        rw [step_decay_identity hH0]
        dsimp [B]
        ring
      _ ≤ R := by
        dsimp [R]
        gcongr
  change mean₂ (fun a₁ a₂ => ((badPrimeSteps P₁ P₂ Y Q l J t a₁ a₂).card : ℝ)) ≤
    C*(Q.card : ℝ)/B ∧ mean₂ (fun a₁ a₂ => ∑ q ∈ badPrimeSteps P₁ P₂ Y Q l J t a₁ a₂,
      stepWeightSum P₁ P₂ Y l J a₁ a₂ q) ≤ C*y*(Q.card : ℝ)/B
  constructor
  · calc
      _ ≤ V/t^2 := hcount
      _ ≤ R := hVR
      _ ≤ (A+1)*R := le_mul_of_one_le_left hR (by linarith)
      _ = _ := by dsimp [C,R]; ring
  · calc
      _ ≤ ((Y : ℝ)/t^2+1/t)*V := hmass
      _ = ((Y : ℝ)+t)*(V/t^2) := by field_simp [ht.ne']
      _ ≤ ((Y : ℝ)+t)*R := mul_le_mul_of_nonneg_left hVR (by positivity)
      _ ≤ ((A+1)*y)*R := mul_le_mul_of_nonneg_right (by linarith) hR
      _ = _ := by dsimp [C,R]; ring

end Goldbach.IsolatedLoggap
