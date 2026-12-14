import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDichotomy
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDilationAverage
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.ShiftApprox

namespace KawadaWooley.QuarticKumchev
open Finset Filter QuarticWeight QuarticShift QuarticMonomial
open AnalyticNumberTheory.ExponentialSums
noncomputable section

def arcFactor (V θ : ℝ) (a q : ℕ) := w4 q/(1+|θ-(a:ℝ)/q| *V^4)

def reducedFactor (V θ : ℝ) (a q n : ℕ) := w4 (q/q.gcd (n^4))/(1+|θ-(a:ℝ)/q| *V^4)

theorem arcFactor_nonneg (V θ : ℝ) (a q : ℕ) : 0≤arcFactor V θ a q :=
  div_nonneg (w4_nonneg _) (by positivity)

theorem reducedFactor_nonneg (V θ : ℝ) (a q n : ℕ) : 0≤reducedFactor V θ a q n :=
  div_nonneg (w4_nonneg _) (by positivity)

/-- A row denominator of height at least U saves U^(-1/4), with no size restriction
on its reduced numerator or denominator. -/
theorem far_factor {X t U : ℝ} {b r : ℕ} (hr : 0<r) (hU : 0<U)
    (h : U≤(r:ℝ)*(1+|t-(b:ℝ)/r| *X^4)) :
    arcFactor X t b r ≤ 4^256*U^(-(1/4):ℝ) := by
  let D := 1+|t-(b:ℝ)/r| *X^4
  have hd : 1≤D := le_add_of_nonneg_right (by positivity)
  have hd0 := zero_lt_one.trans_le hd
  have hr0 : 0<(r:ℝ) := Nat.cast_pos.mpr hr
  change w4 r/D≤_
  calc _ ≤ (4^256*(r:ℝ)^(-(1/4):ℝ))/D := div_le_div_of_nonneg_right (w4_bounds hr).2 hd0.le
       _ ≤ (4^256*(r:ℝ)^(-(1/4):ℝ))*D^(-(1/4):ℝ) := by
         rw [div_eq_mul_inv,←Real.rpow_neg_one]
         exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd (by norm_num)) (by positivity)
       _ = (4:ℝ)^256*((r:ℝ)*D)^(-(1/4):ℝ) := by rw [Real.mul_rpow hr0.le hd0.le,mul_assoc]
       _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hU h (by norm_num)) (by positivity)

/-- Either a shifted row saves U^(-1/4) or its primitive denominator is determined
by the common rational center. This covers both reductions (3.22) and (3.25). -/
theorem dilated_factor {V X θ U : ℝ} {a q b r n : ℕ} (hq : 0<q) (hr : 0<r)
    (hc : a.Coprime q) (hb : b.Coprime r) (hX : 0<X) (hU : 0<U) (hscale : (n:ℝ)*X=V)
    (he : (n:ℝ)^4*|(q:ℝ)*θ-a|≤1/U) (hcut : (q:ℝ)*U≤X^4) :
    arcFactor X ((n:ℝ)^4*θ) b r ≤ 4^256*U^(-(1/4):ℝ)+reducedFactor V θ a q n := by
  by_cases hh : U≤(r:ℝ)*(1+|(n:ℝ)^4*θ-(b:ℝ)/r| *X^4)
  · exact (far_factor hr hU hh).trans (le_add_of_nonneg_right (reducedFactor_nonneg ..))
  · have h := lock_shift (D := n^4) hq hr hc hb (pow_pos hX 4) hU
      (by simpa only [Nat.cast_pow] using he) hcut (by simpa only [Nat.cast_pow] using (lt_of_not_ge hh))
    have hden : 1+(n:ℝ)^4*|θ-(a:ℝ)/q| *X^4 = 1+|θ-(a:ℝ)/q| *V^4 := by rw [←hscale,mul_pow];ring
    have hid : arcFactor X ((n:ℝ)^4*θ) b r = reducedFactor V θ a q n := by
      simpa only [arcFactor,reducedFactor,Nat.cast_pow,Nat.gcd_comm (n^4),hden] using h.2
    exact hid.le.trans (le_add_of_nonneg_left (by positivity))

/-- Average the forced denominators of an entire row. This formulation also accepts
arbitrary bounded coefficients folded into f and arbitrary row-dependent cutoffs. -/
theorem average_rows {ε : ℝ} (hε : 0<ε) :
    ∃ A : ℝ,0<A ∧ ∀ {q a N : ℕ} {V θ B K : ℝ} (f : ℕ → ℂ),
      0<q → 2≤N → 0≤V → 0≤B → 0≤K →
      (∀ n ∈ Icc 1 N, ‖f n‖≤(V/(n:ℝ))*(B+K*reducedFactor V θ a q n)) →
      ‖∑ n ∈ Icc 1 N,f n‖ ≤ V*(1+Real.log N)*(B+A*K*(q:ℝ)^ε*arcFactor V θ a q) := by
  obtain ⟨A,hA,hav⟩ := gcd_weight_average hε
  refine ⟨A,hA,?_⟩
  intro q a N V θ B K f hq hN hV hB hK hf
  let Z := 1+|θ-(a:ℝ)/q| *V^4
  have hz : 0<Z := by dsimp [Z];positivity
  have hl : 0≤Real.log N := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have hh : (∑ n ∈ Icc 1 N,(n:ℝ)⁻¹)≤1+Real.log N := by
    rw [← show (harmonic N:ℝ)=∑ n ∈ Icc 1 N,(n:ℝ)⁻¹ by simp [harmonic_eq_sum_Icc]]
    exact harmonic_le_one_add_log N
  have hsum : (∑ n ∈ Icc 1 N,(V/(n:ℝ))*(B+K*reducedFactor V θ a q n)) =
      V*B*(∑ n ∈ Icc 1 N,(n:ℝ)⁻¹)+(V*K/Z)*(∑ n ∈ Icc 1 N,w4 (q/q.gcd (n^4))/(n:ℝ)) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro n _
    dsimp only [Z,reducedFactor]
    ring
  have h₂ := mul_le_mul_of_nonneg_left (hav q N hq hN) (div_nonneg (mul_nonneg hV hK) hz.le)
  have h₁ := mul_le_mul_of_nonneg_left hh (mul_nonneg hV hB)
  apply ((norm_sum_le ..).trans (sum_le_sum hf)).trans
  rw [hsum]
  apply (add_le_add h₁ h₂).trans
  have hc : 0≤A*K*(q:ℝ)^ε*arcFactor V θ a q := by positivity [arcFactor_nonneg V θ a q]
  have hs := mul_nonneg hV hc
  dsimp only [arcFactor,Z] at hs ⊢
  apply sub_nonneg.mp
  convert hs using 1 <;> ring

/-- Bound the integer Weyl error on every last variable with X≥P^(1/3). -/
private theorem row_power {P X δ : ℝ} (hp : 1≤P) (hδ : 0≤δ)
    (hx : P^(1/3:ℝ)≤X) (hx' : X≤P) :
    X^(7/8+δ)≤X*(P^δ*P^(-(1/24):ℝ)) := by
  have hp0 := zero_lt_one.trans_le hp
  have hx0 := (Real.rpow_pos_of_pos hp0 (1/3:ℝ)).trans_le hx
  have hr := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp0 _) hx (by norm_num : (-(1/8):ℝ)≤0)
  rw [←Real.rpow_mul hp0.le,show (1/3:ℝ)*(-(1/8))= -(1/24) by norm_num] at hr
  calc _ = X*(X^δ*X^(-(1/8):ℝ)) := by rw [show (7/8:ℝ)+δ=1+(δ+(-(1/8))) by ring,Real.rpow_add hx0,Real.rpow_add hx0,Real.rpow_one]
       _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (Real.rpow_le_rpow hx0.le hx' hδ) hr
         (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hp0.le _)) hx0.le

set_option maxRecDepth 6000 in
/-- Each innermost quartic exponential sum has a power saving or the reduced
dilation weight at the same rational center for all n. -/
theorem mixed_integer_row {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {P V X θ : ℝ} {a q n start len : ℕ},
      1≤P → P^(1/3:ℝ)≤X → X≤P → 0≤θ → (n:ℝ)*X=V →
      0<q → a.Coprime q → (n:ℝ)^4*|(q:ℝ)*θ-a|≤1/P^(1/6:ℝ) →
      (q:ℝ)*P^(1/6:ℝ)≤X^4 → X≤(start:ℝ)+1 → ((start+len:ℕ):ℝ)≤2*X →
      ‖∑ t ∈ Ioc start (start+len),e ((n:ℝ)^4*θ*(t:ℝ)^4)‖ ≤
        C*X*(P^ε*P^(-(1/24):ℝ)+reducedFactor V θ a q n) := by
  obtain ⟨C,hC,hweyl⟩ := quartic_dichotomy hε
  let D := C*(1+4^256)
  have hD : 0<D := by dsimp [D];positivity
  have hcD : C≤D := by dsimp [D];nlinarith only [mul_nonneg hC.le (show (0:ℝ)≤4^256 by positivity)]
  refine ⟨D,hD,?_⟩
  intro P V X θ a q n start len hp hx hx' hθ hn hq hc he hcut hlo hhi
  have hp0 := zero_lt_one.trans_le hp
  have hx1 := (Real.one_le_rpow hp (by norm_num : (0:ℝ)≤1/3)).trans hx
  have hx0 := zero_lt_one.trans_le hx1
  have h := hweyl hx1 (show 0≤(n:ℝ)^4*θ by positivity) hlo hhi
  have hW := reducedFactor_nonneg V θ a q n
  have hPε := Real.one_le_rpow hp hε.le
  have hP' := Real.rpow_nonneg hp0.le (-(1/24):ℝ)
  rcases h with h|⟨b,r,hr,hbr,_,h⟩
  · apply h.trans
    have h₁ := mul_le_mul hcD (row_power hp hε.le hx hx') (Real.rpow_nonneg hx0.le _) hD.le
    have h₂ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hW : P^ε*P^(-(1/24):ℝ)≤_) (mul_nonneg hD.le hx0.le)
    exact h₁.trans (by simpa only [mul_assoc] using h₂)
  · have hlock := dilated_factor hq hr hc hbr hx0 (Real.rpow_pos_of_pos hp0 (1/6:ℝ)) hn he hcut
    rw [←Real.rpow_mul hp0.le,show (1/6:ℝ)*(-(1/4))= -(1/24) by norm_num] at hlock
    have hstep := mul_le_mul_of_nonneg_left hlock (mul_nonneg hC.le hx0.le)
    have hW' := mul_nonneg (show (0:ℝ)≤4^256 by positivity) hW
    have hmag := mul_le_mul_of_nonneg_right hPε hP'
    have hfin : C*(4^256*P^(-(1/24):ℝ)+reducedFactor V θ a q n) ≤ D*(P^ε*P^(-(1/24):ℝ)+reducedFactor V θ a q n) := by
      have hcore : 4^256*P^(-(1/24):ℝ)+reducedFactor V θ a q n ≤
          (1+4^256)*(P^ε*P^(-(1/24):ℝ)+reducedFactor V θ a q n) := by
        nlinarith only [hW',hmag,mul_le_mul_of_nonneg_left hmag (show (0:ℝ)≤4^256 by positivity),hP']
      convert mul_le_mul_of_nonneg_left hcore hC.le using 1 <;> dsimp [D] <;> ring
    apply h.trans
    calc _ = C*X*arcFactor X ((n:ℝ)^4*θ) b r := by dsimp [arcFactor];ring
         _ ≤ _ := hstep
         _ ≤ _ := by convert mul_le_mul_of_nonneg_right hfin hx0.le using 1 <;> ring

end
end KawadaWooley.QuarticKumchev
