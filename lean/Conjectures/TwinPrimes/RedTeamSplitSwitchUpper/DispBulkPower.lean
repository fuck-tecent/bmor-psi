import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkFinal

open Finset Filter TwinSwitch.ETwo
open scoped Classical

namespace TwinSwitch.Disp

private lemma three_polynomial {x margin u : ℝ} {M N Q R S : ℕ} (hx : 1 ≤ x)
    (sc : ScaleBounds x margin u M N Q R S) :
    (Q:ℝ)^3*((R*S:ℕ):ℝ)^4/(M:ℝ)^2 ≤ x^10 := by
  have hm : 1 ≤ (M:ℝ)^2 := one_le_pow₀ (by exact_mod_cast sc.eTwo.hm)
  have hq : (Q:ℝ) ≤ x := (Nat.cast_le.mpr sc.eTwo.hqn).trans sc.eTwo.hnhi
  have ht : ((R*S:ℕ):ℝ) ≤ x :=
    le_trans (Nat.cast_le.mpr (show R*S ≤ 4*(R*S) by omega)) sc.eTwo.tbound
  calc
    _ ≤ (Q:ℝ)^3*((R*S:ℕ):ℝ)^4 := div_le_self (by positivity) hm
    _ ≤ x^3*x^4 := by gcongr
    _ = x^7 := by ring
    _ ≤ _ := pow_le_pow_right₀ hx (by norm_num)

private lemma three_power {A C K L E R V W D : ℝ} (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hK : 1 ≤ K) (hL : 0 ≤ L) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (he : K^10*E ≤ D) (hr : L*K^10*R ≤ D)
    (hv : K^10*V ≤ D) (hw : K^10/W ≤ D) :
    K^2 * (A*K^2*(E + C*K^2*L*R + 408*K^6*(V+1/W))) ≤ A*(817+C)*D := by
  have he' : K^4*E ≤ D :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num : 4 ≤ (10:ℕ))) hE).trans he
  have hr' : L*K^6*R ≤ D :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hK (by norm_num : 6 ≤ (10:ℕ))) hL) hR).trans hr
  calc
    _ = A*(K^4*E + C*(L*K^6*R) + 408*(K^10*V + K^10/W)) := by ring
    _ ≤ A*(D + C*D + 408*(D+D)) := by gcongr
    _ = _ := by ring

/-- Allow two additional powers of the divisor cap for the outer column in
the first Cauchy estimate. The inner two-factor weight has modulus at most K. -/
theorem smoothThree_power (hspec : SpectralInput) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {margin u q t : ℝ} {M N Q R S : ℕ} {I T : Finset ℕ} {w : ℕ → ℕ → ℂ},
      ScaleBounds x margin (dispY x margin) M N Q R S → PowerBudget x margin u P →
      q+margin ≤ t → x^t/2 ≤ (N:ℝ) → (Q:ℝ) ≤ 2*x^q → 3 ≤ N →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) →
      T ⊆ bulkT R S → (∀ b ∈ bulkT R S, b ∉ T → splitWeight R S w b = 0) →
      (∀ b ∈ T, ∀ p : ℕ, p.Prime → p ∣ b → dispW x u ≤ p) →
      (∀ b ∈ bulkT R S, b.divisors.card ≤ dispK x margin u) →
      (∀ a ∈ Icc 1 (3*M), ∀ i ∈ I, (a*i-2).divisors.card ≤ dispK x margin u) →
      (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ‖w r s‖ ≤ dispK x margin u) →
      (dispK x margin u:ℝ)^2 *
        ‖smoothThree I (splitWeight R S w) M Q R S - zero3full I (splitWeight R S w) M Q R S‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q*C*x^(-dispDelta margin u) := by
  obtain ⟨C,hC,h⟩ := smoothThree_le hspec P
  refine ⟨817+C,by positivity,?_⟩
  filter_upwards [h] with x hh
  intro margin u q t M N Q R S I T w sc pb hqt hn hq hN hi hT hz hrough hd hτ hw
  have hx := pb.x_ge
  have hy := pb.y_ge
  have hk : 1 ≤ (dispK x margin u:ℝ) := by exact_mod_cast pb.k_ge
  have h₃ := hh sc hN pb.w_ge pb.k_ge hi hT hz hrough hd hτ (by positivity) hw
  refine (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)).trans ?_
  rw [show C*(dispK x margin u:ℝ)^2*(Q:ℝ)^3*((R*S:ℕ):ℝ)^4/(M:ℝ)^2 =
    C*(dispK x margin u:ℝ)^2*((Q:ℝ)^3*((R*S:ℕ):ℝ)^4/(M:ℝ)^2) by ring]
  refine three_power (by positivity) hC.le hk (by positivity) (by positivity) (by positivity)
    pb.spectrum ?_ (pb.short hqt hn hq) pb.rough
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (three_polynomial hx sc) (by positivity)) (by positivity)).trans pb.poisson

end TwinSwitch.Disp
