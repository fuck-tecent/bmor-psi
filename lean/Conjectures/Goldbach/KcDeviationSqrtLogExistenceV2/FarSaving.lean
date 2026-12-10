import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.FarTypeI
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Archive.VmPart2

namespace KcSqrtLogFar

open Filter Real
open scoped Topology

theorem divisor_cap (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ N^(d-1) →
      m.divisors.card ≤ ⌊(N : ℝ)^ε⌋₊ := by
  let u := ε/(2*(d+1 : ℕ))
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨C,hC,hdiv⟩ := PrimePowerHua.card_divisors_le_rpow hu
  have hc : ∀ᶠ N : ℕ in atTop, C ≤ (N : ℝ)^(ε/2) :=
    ((tendsto_rpow_atTop (show 0 < ε/2 by linarith)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  filter_upwards [hc,eventually_ge_atTop 1] with N hC' hN m hm hm'
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmN : (m : ℝ) ≤ (N : ℝ)^(d+1) := by
    exact_mod_cast hm'.trans (Nat.pow_le_pow_right hN (by omega : d-1 ≤ d+1))
  have h2 : ((d+1 : ℕ) : ℝ)*u = ε/2 := by dsimp [u]; push_cast; field_simp
  apply Nat.le_floor
  calc
    (m.divisors.card : ℝ) ≤ C * (m : ℝ)^u := hdiv m (by omega)
    _ ≤ (N : ℝ)^(ε/2) * (((N : ℝ)^((d+1 : ℕ) : ℝ))^u) := by
      rw [Real.rpow_natCast]
      exact mul_le_mul hC' (rpow_le_rpow (by positivity) hmN hu.le) (by positivity) (by positivity)
    _ = (N : ℝ)^ε := by
      rw [← rpow_mul (by positivity), h2, ← rpow_add (by linarith : 0 < (N : ℝ))]
      congr 1
      ring

theorem const_log_small (A B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, A+B*log (N : ℝ) ≤ (N : ℝ)^ε := by
  let D := |A|+|B|+1
  have hD : 0 < D := by dsimp [D]; positivity
  have hv := (isLittleO_log_rpow_atTop hε).bound (c := 1/(2*D)) (by positivity)
  have hc := (tendsto_rpow_atTop hε).eventually_ge_atTop (2*D)
  refine tendsto_natCast_atTop_atTop.eventually (p := fun x : ℝ => A+B*log x ≤ x^ε) ?_
  filter_upwards [hv,hc,eventually_ge_atTop (1:ℝ)] with x hx hx' hx1
  have hl := log_nonneg hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg (rpow_nonneg (by linarith) _)] at hx
  have hA : A ≤ D := by dsimp [D]; linarith [le_abs_self A, abs_nonneg B]
  have hB : B ≤ D := by dsimp [D]; linarith [le_abs_self B, abs_nonneg A]
  have hlog : D*log x ≤ x^ε/2 := by
    have H := mul_le_mul_of_nonneg_left hx hD.le
    convert H using 1
    field_simp
  linarith [mul_le_mul_of_nonneg_right hB hl]

private theorem log_caps (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℕ, R ≤ N^d →
      2*(1+log ((d.factorial*(N^(d-1)) : ℕ) : ℝ)) ≤ (N : ℝ)^ε ∧
      56*log (1+2*(R : ℝ)) ≤ (N : ℝ)^ε ∧
      2+28*log (1+2*(R : ℝ)) ≤ (N : ℝ)^ε := by
  filter_upwards [const_log_small (2*(1+log d.factorial)) (2*d) hε,
    const_log_small (56*log 3) (56*d) hε,
    const_log_small (2+28*log 3) (28*d) hε,
    eventually_ge_atTop 1] with N ha hb hc hN R hR
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) := by linarith
  have hlog := log_nonneg hNr
  have h1 : (1 : ℝ) ≤ (N : ℝ)^d := one_le_pow₀ hNr
  have h2 : (R : ℝ) ≤ (N : ℝ)^d := by exact_mod_cast hR
  have h3 := log_le_log (by positivity : 0 < 1+2*(R : ℝ))
    (show 1+2*(R : ℝ) ≤ 3*(N : ℝ)^d by linarith)
  rw [log_mul (by norm_num) (pow_pos hp _).ne', log_pow] at h3
  have hf : d.factorial ≠ 0 := (Nat.factorial_pos d).ne'
  have hd' : ((d-1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
  push_cast
  rw [log_mul (by exact_mod_cast hf) (pow_pos hp _).ne', log_pow]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hd' hlog]
  · constructor <;> linarith

private theorem cap_budget {d N T R S : ℕ} {κ γ : ℝ}
    (hd : 2 ≤ d) (hN : 1 ≤ N) (hκ1 : κ ≤ 1) (hγ : 0 < γ)
    (hexp : (2*(d : ℝ)+3)*γ ≤ κ/2)
    (hT : (T : ℝ) ≤ (N : ℝ)^γ) (hS : (S : ℝ) ≤ (N : ℝ)^γ)
    (hR : (R : ℝ) ≤ (N : ℝ)^((d : ℝ)-κ))
    (hconst : 4*((2 : ℝ)^(2^(d-1) : ℕ)*d.factorial) ≤ (N : ℝ)^γ)
    (hdc : (d : ℝ) ≤ (N : ℝ)^γ)
    (hl₁ : 2*(1+log ((d.factorial*(N^(d-1)) : ℕ) : ℝ)) ≤ (N : ℝ)^γ)
    (hl₂ : 56*log (1+2*(R : ℝ)) ≤ (N : ℝ)^γ)
    (hl₃ : 2+28*log (1+2*(R : ℝ)) ≤ (N : ℝ)^γ) :
    rowBudget d N T R S ((N : ℝ)^κ) ≤ (N : ℝ)^(((2^(d-1) : ℕ) : ℝ)-κ/2) := by
  let x : ℝ := N
  let m : ℕ := 2^(d-1)
  let A := (2 : ℝ)^m*d.factorial
  let E := (1+(d : ℝ))*γ-κ
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hf : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hdR : (0 : ℝ) ≤ d := by positivity
  have he : γ-1 ≤ E := by dsimp [E]; nlinarith
  have he' : γ-κ ≤ E := by dsimp [E]; nlinarith
  have h1 : ((d-1 : ℕ) : ℝ)/x ≤ x^E := by
    have hd1 : ((d-1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
    calc _ ≤ x^γ / x := div_le_div_of_nonneg_right (hd1.trans hdc) hx0.le
         _ = x^(γ-1) := by rw [rpow_sub hx0, rpow_one]
         _ ≤ _ := rpow_le_rpow_of_exponent_le hx he
  have Sbound : (S : ℝ)^d ≤ x^(γ*(d : ℝ)) := by
    rw [rpow_mul hx0.le, rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hS _
  have h2 : 2*(1+log ((d.factorial*(N^(d-1)) : ℕ) : ℝ)) * ((S : ℝ)^d/x^κ) ≤ x^E := by
    calc _ ≤ x^γ*(x^(γ*(d : ℝ))/x^κ) := mul_le_mul hl₁
              (div_le_div_of_nonneg_right Sbound (by positivity)) (by positivity) (by positivity)
         _ = _ := by rw [← rpow_sub hx0, ← rpow_add hx0]; dsimp [E]; ring_nf
  have h3 : 56*log (1+2*(R : ℝ))/x ≤ x^E := by
    calc _ ≤ x^γ/x := div_le_div_of_nonneg_right hl₂ hx0.le
         _ = x^(γ-1) := by rw [rpow_sub hx0, rpow_one]
         _ ≤ _ := rpow_le_rpow_of_exponent_le hx he
  have h4 : (2+28*log (1+2*(R : ℝ)))*(R : ℝ)/(d.factorial*x^d) ≤ x^E := by
    calc _ ≤ x^γ*x^((d : ℝ)-κ)/(x^d) := by
              apply div_le_div₀ (by positivity) (mul_le_mul hl₃ hR (by positivity) (by positivity)) (by positivity)
              simpa only [one_mul] using mul_le_mul_of_nonneg_right hf (pow_nonneg hx0.le d)
         _ = x^(γ-κ) := by
              rw [← rpow_natCast x d, ← rpow_add hx0, ← rpow_sub hx0]
              congr 1
              ring
         _ ≤ _ := rpow_le_rpow_of_exponent_le hx he'
  have TP : (T : ℝ)^(d-2) ≤ x^(γ*(d : ℝ)) := by
    calc _ ≤ (x^γ)^(d-2) := pow_le_pow_left₀ (by positivity) hT _
         _ ≤ (x^γ)^d := pow_le_pow_right₀ (one_le_rpow hx hγ.le) (Nat.sub_le _ _)
         _ = _ := by rw [rpow_mul hx0.le, rpow_natCast]
  have sumBound := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
  change A*(T : ℝ)^(d-2)*x^m*_ ≤ x^((m : ℝ)-κ/2)
  calc
    _ ≤ A*(x^(γ*(d : ℝ)))*x^m*(4*x^E) := by
      apply mul_le_mul _ (by linarith only [sumBound]) (by
        dsimp [x] at *
        have hlog1 : 0 ≤ log ((d.factorial*(N^(d-1)) : ℕ) : ℝ) :=
          log_nonneg (by exact_mod_cast Nat.mul_pos (Nat.factorial_pos d) (pow_pos hN _))
        have hlog2 : 0 ≤ log (1+2*(R : ℝ)) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) R])
        positivity) (by dsimp [A]; positivity)
      gcongr
    _ = (4*A)*(x^(γ*(d : ℝ))*x^m*x^E) := by ring
    _ ≤ x^γ*(x^(γ*(d : ℝ))*x^m*x^E) := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = x^(γ + γ*(d : ℝ)+(m : ℝ)+E) := by
      rw [← rpow_natCast x m, ← rpow_add hx0, ← rpow_add hx0, ← rpow_add hx0]
      congr 1
      ring
    _ ≤ _ := rpow_le_rpow_of_exponent_le hx (by dsimp [E]; nlinarith)

open Finset OAI.Problem337.Vaughan KcSqrtLogWeyl
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem typeI_power_saving (d : ℕ) (hd : 2 ≤ d) (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ (U V : ℕ) (θ : ℝ),
      (U : ℝ) ≤ (N : ℝ)^γ → ((U*V : ℕ) : ℝ) ≤ (N : ℝ)^γ →
      offBoxes θ ((N : ℝ)^κ) (2*(N : ℝ)^(κ-d)) →
      let w := fun n : ℕ => phase (θ*(n : ℝ)^d)
      ‖weightedSum (Ioc 0 N) w (shortPart U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log)‖ ≤
        (N : ℝ)^(1-δ) ∧
      ‖weightedSum (Ioc 0 N) w (typeICoefficient U V * ζ)‖ ≤ (N : ℝ)^(1-δ) := by
  let m : ℕ := 2^(d-1)
  let γ : ℝ := κ / (32*((d : ℝ)+(m : ℝ)+1))
  let δ : ℝ := κ / (4*(m : ℝ))
  have hm : 0 < (m : ℝ) := by dsimp [m]; positivity
  have hdR : 0 ≤ (d : ℝ) := by positivity
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hid : γ*(32*((d : ℝ)+(m : ℝ)+1)) = κ := div_mul_cancel₀ κ (by positivity)
  have he : (2*(d : ℝ)+3)*γ ≤ κ/2 := by nlinarith
  have he' : 2*γ ≤ δ := by
    apply (le_div_iff₀ (by positivity : 0 < 4*(m : ℝ))).2
    nlinarith
  refine ⟨γ,δ,hγ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop 1, divisor_cap d hγ, log_caps d hγ,
    const_log_small (4*((2 : ℝ)^m*d.factorial)) 0 hγ, const_log_small d 0 hγ,
    const_log_small 0 2 hγ] with N hN hdiv hlogs hconst hdc hlog
  intro U V θ hU hUV hoff
  let x : ℝ := N
  let R := ⌊x^((d : ℝ)-κ)⌋₊
  let S := ⌊x^γ⌋₊
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hd1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hRpos : 0 < R := Nat.floor_pos.mpr (one_le_rpow hx (by linarith))
  have hR : (R : ℝ) ≤ x^((d : ℝ)-κ) := Nat.floor_le (by positivity)
  have hRd : R ≤ N^d := by
    have := hR.trans (rpow_le_rpow_of_exponent_le hx (by linarith : (d : ℝ)-κ ≤ d))
    rw [rpow_natCast] at this
    dsimp [x] at this
    exact_mod_cast this
  have hS : (S : ℝ) ≤ x^γ := Nat.floor_le (by positivity)
  have hS1 : 1 ≤ S := Nat.le_floor (one_le_rpow hx hγ.le)
  have hη : 1/((R : ℝ)+1) ≤ 2*x^(κ-d) := by
    have hh : x^(κ-d) = (x^((d : ℝ)-κ))⁻¹ := by
      rw [← rpow_neg hx0.le]; congr 1; ring
    rw [hh]
    exact (one_div_le_one_div_of_le (by positivity) (Nat.lt_floor_add_one _).le).trans
      (by rw [one_div]; linarith [inv_pos.mpr (rpow_pos_of_pos hx0 ((d : ℝ)-κ))])
  obtain ⟨h₁,h₂,h₃⟩ := hlogs R hRd
  have hb := cap_budget hd hN hκ1 hγ he hS hS hR
    (by simpa only [zero_mul,add_zero] using hconst)
    (by simpa only [zero_mul,add_zero] using hdc) h₁ h₂ h₃
  have hu := vaughan_typeI_far hd hN hRpos (Nat.le_floor hU) (Nat.le_floor hUV) hS1 hdiv
    (rpow_pos_of_pos hx0 _) hη hoff
  dsimp only at hu ⊢
  have hbud0 : 0 ≤ rowBudget d N S R S (x^κ) := by
    have hh := typeI_initial hd hN hRpos (show 0 < (1 : ℕ) by decide) hS1 (Nat.zero_le N)
      hS1 hdiv (rpow_pos_of_pos hx0 _) hη hoff
    exact (pow_nonneg (norm_nonneg _) _).trans hh
  have hr : (rowBudget d N S R S (x^κ))^((m : ℝ)⁻¹) ≤ x^(1-2*δ) := by
    have hh := rpow_le_rpow hbud0 hb (inv_nonneg.mpr hm.le)
    rw [← rpow_mul hx0.le] at hh
    apply hh.trans_eq
    congr 1
    dsimp [δ,m] at *
    field_simp
    ring
  have hu' : (min U N : ℝ) ≤ x^γ := (min_le_left _ _).trans hU
  have huv' : (min ((U*V : ℕ) : ℝ) N) ≤ x^γ := (min_le_left _ _).trans hUV
  have hlog' : 2*log x ≤ x^γ := by simpa only [zero_add] using hlog
  have hside (L : ℕ) (hL : (L : ℝ) ≤ x^γ) :
      2*log x * L * (rowBudget d N S R S (x^κ))^((m : ℝ)⁻¹) ≤ x^(1-δ) := by
    calc _ ≤ x^γ * x^γ * x^(1-2*δ) :=
            mul_le_mul (mul_le_mul hlog' hL (by positivity) (by positivity)) hr
              (rpow_nonneg hbud0 _) (by positivity)
         _ = x^(γ+γ+(1-2*δ)) := by rw [← rpow_add hx0, ← rpow_add hx0]
         _ ≤ _ := rpow_le_rpow_of_exponent_le hx (by linarith)
  constructor
  · exact hu.1.trans (hside (min U N) (by simpa only [Nat.cast_min] using hu'))
  · apply hu.2.trans
    apply le_trans _ (hside (min (U*V) N) (by simpa only [Nat.cast_min] using huv'))
    gcongr
    linarith [log_nonneg hx]

end KcSqrtLogFar
