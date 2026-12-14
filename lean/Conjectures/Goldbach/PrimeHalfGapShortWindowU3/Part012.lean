import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part002
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part009
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part010
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part011
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/- MellinDirichletScale.  -/
section
namespace PrimeHalfGap.PhaseTransfer

noncomputable def dirichletDenominator (X : ℝ) : ℕ := ⌊X ^ (1/15 : ℝ)⌋₊

theorem denominator_bounds {X : ℝ} (hX : 1 ≤ X) :
    1 ≤ dirichletDenominator X ∧
      (dirichletDenominator X : ℝ) ≤ X^(1/15 : ℝ) ∧
        X^(1/15 : ℝ) ≤ 2*(dirichletDenominator X : ℝ) := by
  have h : (1:ℝ) ≤ X^(1/15 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have hn : 1 ≤ dirichletDenominator X := Nat.le_floor (by simpa using h)
  refine ⟨hn,Nat.floor_le (by positivity),?_⟩
  have hb := Nat.lt_floor_add_one (X^(1/15:ℝ))
  change X^(1/15:ℝ) < (dirichletDenominator X : ℝ)+1 at hb
  have h1 : (1:ℝ) ≤ dirichletDenominator X := by exact_mod_cast hn
  linarith

theorem balanced_denominator_transfer {X M H c β : ℝ} {q : ℕ}
    (hX : 1 ≤ X) (hM : X ≤ M) (hH : 0 ≤ H) (hH' : H ≤ X^(11/20:ℝ))
    (hc : 0 ≤ c) (hq : 0 < q) (hq' : q ≤ dirichletDenominator X)
    (hβ : |β| ≤ c / ((q:ℝ) * dirichletDenominator X)) :
    Real.sqrt q * (1 + |β| *H^2/M) ≤ (1+2*c)*X^(1/30:ℝ) := by
  let Q := dirichletDenominator X
  let Y := X^(1/15:ℝ)
  have hx : 0 < X := by linarith
  have hy : 0 < Y := Real.rpow_pos_of_pos hx _
  obtain ⟨hq0,hQY,hYQ⟩ := denominator_bounds hX
  have hqr : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hQr : 0 < (Q:ℝ) := Nat.cast_pos.mpr (by dsimp [Q]; omega)
  have hqY : (q:ℝ) ≤ Y := (Nat.cast_le.mpr hq').trans hQY
  have hβ' : |β| ≤ (2*c)/((q:ℝ)*Y) := by
    apply hβ.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    change c * ((q:ℝ)*Y) ≤ 2*c*((q:ℝ)*dirichletDenominator X)
    calc
      _ ≤ c * ((q:ℝ)*(2*(dirichletDenominator X:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYQ hqr.le) hc
      _ = _ := by ring
  have hgeom : H^2 / X ≤ Y * Real.sqrt Y := by
    rw [← (width_parameters hx).1]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hH hH' 2) hx.le
  have h := rational_scale (q := (q:ℝ)) (Q := Y) (X := X) (H := H) (L := 2*c)
    (β := β) (by exact_mod_cast hq) hqY hx (by positivity) hβ' hgeom
  have hr : Real.sqrt Y = X^(1/30 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
    norm_num
  rw [← hr]
  refine le_trans ?_ h
  gcongr

theorem dirichlet_reduced_phase (α : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ a : ℤ, ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ a.natAbs.Coprime q ∧
      |α - (a:ℝ)/q| ≤ 1/((q:ℝ)*Q) := by
  obtain ⟨r,hr,hq⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQ
  refine ⟨r.num,r.den,r.pos,hq,r.reduced,?_⟩
  rw [← Rat.cast_def]
  apply hr.trans
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith only [show (0:ℝ) ≤ r.den by positivity]

theorem dirichlet_radians (α : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ a : ℤ, ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ a.natAbs.Coprime q ∧
      |α - 2*Real.pi*(a:ℝ)/q| ≤ (2*Real.pi)/((q:ℝ)*Q) := by
  obtain ⟨a,q,hq,hq',hc,h⟩ := dirichlet_reduced_phase (α/(2*Real.pi)) hQ
  refine ⟨a,q,hq,hq',hc,?_⟩
  calc
    _ = |2*Real.pi*(α/(2*Real.pi)-(a:ℝ)/q)| := by
      congr 1
      field_simp
    _ = (2*Real.pi)*|α/(2*Real.pi)-(a:ℝ)/q| := by rw [abs_mul, abs_of_pos (by positivity)]
    _ ≤ _ := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Real.pi)

theorem all_phase_balanced {X M H : ℝ} (α : ℝ) (hX : 1 ≤ X) (hM : X ≤ M)
    (hH : 0 ≤ H) (hH' : H ≤ X^(11/20:ℝ)) :
    ∃ a : ℤ, ∃ q : ℕ, 0 < q ∧ q ≤ dirichletDenominator X ∧ a.natAbs.Coprime q ∧
      |α-2*Real.pi*(a:ℝ)/q| ≤ (2*Real.pi)/((q:ℝ)*dirichletDenominator X) ∧
      Real.sqrt q * (1+|α-2*Real.pi*(a:ℝ)/q| *H^2/M) ≤ (1+4*Real.pi)*X^(1/30:ℝ) := by
  obtain ⟨a,q,hq,hq',hc,h⟩ := dirichlet_radians α ((denominator_bounds hX).1)
  refine ⟨a,q,hq,hq',hc,h,?_⟩
  convert balanced_denominator_transfer hX hM hH hH' (by positivity : 0 ≤ 2*Real.pi) hq hq' h using 1; ring

end PrimeHalfGap.PhaseTransfer
end

/- TruePrimePowerSaving.  -/
section
open PrimeHalfGap.PhaseTransfer
namespace PrimeHalfGap.TruePrimeWindow

theorem errorBound_power_saving {C γ X l H β : ℝ} {q : ℕ} {c : ℂ}
    (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hX : 1 ≤ X) (hl : X ≤ l)
    (hH : 0 ≤ H) (hH' : H ≤ X^(11/20:ℝ)) (hq : 0 < q)
    (hq' : q ≤ dirichletDenominator X) (hn : ‖c‖ ≤ 1)
    (hβ : |β| ≤ γ / ((q:ℝ)*dirichletDenominator X)) :
    errorBound C (Real.sqrt q) X l H β c ≤
      ((C+4*γ)*(1+2*γ)) * X^(8/15:ℝ)*(1+Real.log (2*X))^2 := by
  let Y := X^(1/15:ℝ)
  let Q := dirichletDenominator X
  let L := (1+Real.log (2*X))^2
  let G := 1+|β| *H^2/(l+1)
  have hx : 0 < X := by linarith
  have hlp : 0 < l := hx.trans_le hl
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hsqr : 1 ≤ Real.sqrt (q:ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hqr
  have hy : 0 < Y := Real.rpow_pos_of_pos hx _
  obtain ⟨hQ0,_,hYQ⟩ := denominator_bounds hX
  have hQ : (0:ℝ) < Q := Nat.cast_pos.mpr (by dsimp [Q]; omega)
  have hwidth : |β| ≤ (2*γ)/Y := by
    apply hβ.trans
    rw [div_le_div_iff₀ (by positivity) hy]
    have hprod : Y ≤ 2*((q:ℝ)*Q) :=
      hYQ.trans (by nlinarith [mul_le_mul_of_nonneg_right hqr hQ.le])
    calc
      γ * Y ≤ γ*(2*((q:ℝ)*Q)) := mul_le_mul_of_nonneg_left hprod hγ
      _ = _ := by dsimp [Q]; ring
  have hpow : X^(11/20:ℝ)/Y ≤ Real.sqrt X := by
    dsimp [Y]
    rw [← Real.rpow_sub hx,Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hX
    norm_num
  have hHb : H*|β| ≤ (2*γ)*Real.sqrt X := calc
    _ ≤ X^(11/20:ℝ)*((2*γ)/Y) := mul_le_mul hH' hwidth (abs_nonneg _) (by positivity)
    _ = (2*γ)*(X^(11/20:ℝ)/Y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hshift : (l+1)/l ≤ 2 := (div_le_iff₀ hlp).mpr (by linarith)
  have hL : 1 ≤ L := by
    dsimp [L]
    have hlog := Real.log_nonneg (by linarith : 1 ≤ 2*X)
    nlinarith [sq_nonneg (Real.log (2*X))]
  have hR : ‖c‖*(H*(|β| *(l+1))/l) ≤ (4*γ)*Real.sqrt X := calc
    _ ≤ 1*(H*(|β| *(l+1))/l) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (H*|β|)*((l+1)/l) := by ring
    _ ≤ ((2*γ)*Real.sqrt X)*2 :=
      mul_le_mul hHb hshift (by positivity) (by positivity)
    _ = _ := by ring
  have hR' : ‖c‖*(H*(|β| *(l+1))/l) ≤
      (Real.sqrt (q:ℝ))*((4*γ)*Real.sqrt X*L) := calc
    _ ≤ (4*γ)*Real.sqrt X := hR
    _ ≤ (4*γ)*Real.sqrt X*L := le_mul_of_one_le_right (by positivity) hL
    _ ≤ _ := le_mul_of_one_le_left (by positivity [hL]) hsqr
  have hG : Real.sqrt (q:ℝ)*G ≤ (1+2*γ)*X^(1/30:ℝ) :=
    balanced_denominator_transfer hX (show X ≤ l+1 by linarith) hH hH' hγ hq hq' hβ
  have hG0 : 0 ≤ G := by dsimp [G]; positivity
  have hL0 := (show (0:ℝ) ≤ 1 by norm_num).trans hL
  have hmul : Real.sqrt X * X^(1/30:ℝ) = X^(8/15:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; norm_num
  calc
    _ ≤ (Real.sqrt q*(C*Real.sqrt X*L) + Real.sqrt q*((4*γ)*Real.sqrt X*L))*G :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hR') hG0
    _ = ((C+4*γ)*Real.sqrt X*L)*(Real.sqrt q*G) := by ring
    _ ≤ ((C+4*γ)*Real.sqrt X*L)*((1+2*γ)*X^(1/30:ℝ)) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    _ = ((C+4*γ)*(1+2*γ))*(Real.sqrt X*X^(1/30:ℝ))*L := by ring
    _ = _ := by rw [hmul]

end PrimeHalfGap.TruePrimeWindow
end

/- CompressedPrimeSaving.  -/
section
open Finset GoldbachDensity HalfGapWeightedMellin PrimeHalfGap.PhaseTransfer PrimeHalfGap.Wheel.Rough
open scoped Classical
namespace PrimeHalfGap.TruePrimeWindow

theorem prime_fiber_norm_le_one (t q r a : ℕ) [NeZero q] [NeZero (t*q)] (hr : r<t)
    (hrt : r.Coprime t) : ‖primeFiberCoefficient q a r t‖ ≤ 1 := by
  rw [← g_full_coeff t q r a hr hrt]
  have h := coefficient_norm_le_support_density (K:=(t*q).totient)
    (fun v : (ZMod (t*q))ˣ => compressedFiberPhase t q r a v) univ
    (by simp [ZMod.card_units_eq_totient]) (fun v _ => norm_compressedFiberPhase_le t q r a v)
    (by simp) 1
  have hp : ((t*q).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos (t*q))).ne'
  simpa only [div_self hp] using h

theorem dirichlet_window_detuning {X H γ η : ℝ} {q : ℕ}
    (hX : 1 ≤ X) (hq : 0<q) (hH : H ≤ X^(11/20:ℝ)) (hγ : 0 ≤ γ)
    (hη : |η| ≤ γ/((q:ℝ)*dirichletDenominator X)) :
    H*|η| ≤ (2*γ)*Real.sqrt X := by
  have hx : 0 < X := by linarith
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have ⟨hQ,_,hYQ⟩ := denominator_bounds hX
  have hQ₀ : (0:ℝ)<dirichletDenominator X := Nat.cast_pos.mpr hQ
  have hp : 0 < X^(1/15:ℝ) := by positivity
  have hb : |η| ≤ (2*γ)/X^(1/15:ℝ) := by
    refine hη.trans ?_
    rw [div_le_div_iff₀ (by positivity) hp]
    have hy : X^(1/15:ℝ) ≤ 2*((q:ℝ)*dirichletDenominator X) :=
      hYQ.trans (by nlinarith [mul_le_mul_of_nonneg_right hq₁ hQ₀.le])
    exact (mul_le_mul_of_nonneg_left hy hγ).trans_eq (by ring)
  calc
    _ ≤ X^(11/20:ℝ)*((2*γ)/X^(1/15:ℝ)) :=
      mul_le_mul hH hb (abs_nonneg _) (by positivity)
    _ = (2*γ)*(X^(11/20:ℝ)/X^(1/15:ℝ)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.rpow_sub hx,Real.sqrt_eq_rpow]
      apply Real.rpow_le_rpow_of_exponent_le hX
      norm_num

theorem compressed_prime_power_saving :
    ∃ C : ℝ, 0<C ∧ ∀ (X r t q a l h : ℕ) [NeZero t] [NeZero q] [NeZero (t*q)] (γ η : ℝ),
      2 ≤ X → X ≤ r+t*l → r+t*(l+h) ≤ 4*X → t*q ≤ X →
      (t*h:ℕ) ≤ (X:ℝ)^(11/20:ℝ) → q ≤ dirichletDenominator X → 0 ≤ γ →
      |η| ≤ γ/((q:ℝ)*dirichletDenominator X) → r<t → r.Coprime t →
      let c := primeFiberCoefficient q a r t
      ‖(∑ u ∈ Ioc l (l+h), (PrimeHalfGap.weight (r+t*u):ℂ) * cis ((2*Real.pi*a/q+η)*u)) -
        (t:ℂ)*c*(∑ u ∈ Ioc l (l+h), cis (η*u))‖ ≤
        ((C+4*γ)*(1+2*γ)+2*γ)*(X:ℝ)^(8/15:ℝ)*(1+Real.log (2*(X:ℝ)))^2 := by
  obtain ⟨C,hC,h₀⟩ := compressed_prime_additive
  refine ⟨C,hC,?_⟩
  intro X r t q a l h _ _ _ γ η hX hl hu hq hH hQ hγ hη hr hrt
  have hc := prime_fiber_norm_le_one t q r a hr hrt
  have h₁ := h₀ X r t q a l h η hX (by omega) hu hq (hq.trans hl) hr hrt
  dsimp only at h₁ ⊢
  have hX₁ : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast (NeZero.pos t)
  have hd : |η/(t:ℝ)| ≤ |η| := by
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
    exact div_le_self (abs_nonneg _) ht₁
  have hprime := errorBound_power_saving (C:=C) (q:=q) (H:=((t*h:ℕ):ℝ)) hC.le hγ hX₁
    (Nat.cast_le.mpr hl) (Nat.cast_nonneg _) hH (NeZero.pos q) hQ hc (hd.trans hη)
  have hchange := dirichlet_window_detuning (H:=((t*h:ℕ):ℝ)) hX₁ (NeZero.pos q) hH hγ hη
  have hlog : 1 ≤ (1+Real.log (2*(X:ℝ)))^2 := by
    have h := Real.log_nonneg (by linarith : 1 ≤ 2*(X:ℝ))
    nlinarith [sq_nonneg (Real.log (2*(X:ℝ)))]
  have hs : Real.sqrt X ≤ (X:ℝ)^(8/15:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hX₁
    norm_num
  have hg : ‖primeFiberCoefficient q a r t‖*((t:ℝ)*(h:ℝ)*|η|) ≤
      (2*γ)*(X:ℝ)^(8/15:ℝ)*(1+Real.log (2*(X:ℝ)))^2 := calc
    _ ≤ 1*((t:ℝ)*(h:ℝ)*|η|) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (2*γ)*Real.sqrt X := by simpa using hchange
    _ ≤ (2*γ)*(X:ℝ)^(8/15:ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hlog
  exact h₁.trans ((add_le_add hprime hg).trans_eq (by ring))

end PrimeHalfGap.TruePrimeWindow
end

/- WidePrimeSaving.  -/
section
open HalfGapWeightedMellin PrimeHalfGap.PhaseTransfer PrimeHalfGap.Wheel.Rough Finset
namespace PrimeHalfGap.TruePrimeWindow

theorem errorBound_expand {C A X l H β : ℝ} (c : ℂ)
    (hC : 0≤C) (hA : 0≤A) (hl : 1≤l) (hH : 0≤H) :
    errorBound C A X l H β c ≤ 4000*errorBound C A X (2*l) (H/10) β c := by
  have hlp : 0<l := by linarith
  have hL1 : (l+1)/l ≤ 2 := (div_le_iff₀ hlp).mpr (by linarith)
  have hL2 : 1 ≤ (2*l+1)/(2*l) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hR : H*(|β| *(l+1))/l ≤ 20*((H/10)*(|β| *(2*l+1))/(2*l)) := calc
    _ = (H*|β|)*((l+1)/l) := by ring
    _ ≤ (H*|β|)*2 := mul_le_mul_of_nonneg_left hL1 (by positivity)
    _ ≤ ((H*|β|)*2)*((2*l+1)/(2*l)) := le_mul_of_one_le_right (by positivity) hL2
    _ = _ := by ring
  have hA1 : 0 ≤ A*(C*Real.sqrt X*(1+Real.log (2*X))^2) := by positivity
  have hR1 := mul_le_mul_of_nonneg_left hR (norm_nonneg c)
  have hF : A*(C*Real.sqrt X*(1+Real.log (2*X))^2) + ‖c‖*(H*(|β| *(l+1))/l) ≤
      20*(A*(C*Real.sqrt X*(1+Real.log (2*X))^2) + ‖c‖*((H/10)*(|β| *(2*l+1))/(2*l))) := by
    linarith only [hA1,hR1]
  have hinv : 1/(l+1) ≤ 2/(2*l+1) := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  have hg : |β| *H^2/(l+1) ≤ 200*(|β| *(H/10)^2/(2*l+1)) := calc
    _ = (|β| *H^2)*(1/(l+1)) := by ring
    _ ≤ (|β| *H^2)*(2/(2*l+1)) := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by ring
  have hG : 1+|β| *H^2/(l+1) ≤ 200*(1+|β| *(H/10)^2/(2*l+1)) := by linarith only [hg]
  unfold errorBound
  exact (mul_le_mul hF hG (by positivity) (by positivity)).trans_eq (by ring)

theorem wide_error_saving {C γ X l H β : ℝ} {q : ℕ} {c : ℂ}
    (hC : 0≤C) (hγ : 0≤γ) (hX : 1≤X) (hl : 1≤l) (hXl : X ≤ 2*l)
    (hH : 0≤H) (hH' : H ≤ 10*X^(11/20:ℝ)) (hq : 0<q)
    (hQ : q≤dirichletDenominator X) (hc : ‖c‖≤1)
    (hβ : |β| ≤ γ/((q:ℝ)*dirichletDenominator X)) :
    errorBound C (Real.sqrt q) X l H β c ≤
      (4000*((C+4*γ)*(1+2*γ)))*X^(8/15:ℝ)*(1+Real.log (2*X))^2 := by
  have h := errorBound_power_saving hC hγ hX hXl (div_nonneg hH (by norm_num))
    (show H/10 ≤ X^(11/20:ℝ) by linarith) hq hQ hc hβ
  calc
    _ ≤ 4000*errorBound C (Real.sqrt q) X (2*l) (H/10) β c := errorBound_expand c hC (by positivity) hl hH
    _ ≤ 4000*(((C+4*γ)*(1+2*γ))*X^(8/15:ℝ)*(1+Real.log (2*X))^2) := by gcongr
    _ = _ := by ring

theorem compressed_prime_wide_saving :
    ∃ C : ℝ, 0<C ∧ ∀ (X r t q a l h : ℕ) [NeZero t] [NeZero q] [NeZero (t*q)] (γ η : ℝ),
      2 ≤ X → 1 ≤ r+t*l → X ≤ 2*(r+t*l) → r+t*(l+h) ≤ 4*X → t*q ≤ X → t*q ≤ r+t*l →
      (t*h:ℕ) ≤ 10*(X:ℝ)^(11/20:ℝ) → q ≤ dirichletDenominator X → 0≤γ →
      |η| ≤ γ/((q:ℝ)*dirichletDenominator X) → r<t → r.Coprime t →
      let c := primeFiberCoefficient q a r t
      ‖(∑ u ∈ Ioc l (l+h), (PrimeHalfGap.weight (r+t*u):ℂ) * cis ((2*Real.pi*a/q+η)*u)) -
        (t:ℂ)*c*(∑ u ∈ Ioc l (l+h), cis (η*u))‖ ≤
        (4000*((C+4*γ)*(1+2*γ))+20*γ)*(X:ℝ)^(8/15:ℝ)*(1+Real.log (2*(X:ℝ)))^2 := by
  obtain ⟨C,hC,h₀⟩ := compressed_prime_additive
  refine ⟨C,hC,?_⟩
  intro X r t q a l h _ _ _ γ η hX hl hXl hu hq hql hH hQ hγ hη hr hrt
  have hc := prime_fiber_norm_le_one t q r a hr hrt
  have hpre := h₀ X r t q a l h η hX hl hu hq hql hr hrt
  dsimp only at hpre ⊢
  have hX₁ : (1:ℝ) ≤ X := by exact_mod_cast (show 1≤X by omega)
  have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast NeZero.pos t
  have hd : |η/(t:ℝ)| ≤ |η| := by
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
    exact div_le_self (abs_nonneg _) ht₁
  have hE := wide_error_saving hC.le hγ hX₁ (Nat.cast_le.mpr hl)
    (show (X:ℝ) ≤ 2*((r+t*l:ℕ):ℝ) by exact_mod_cast hXl) (Nat.cast_nonneg _)
    hH (NeZero.pos q) hQ hc (hd.trans hη)
  have he := dirichlet_window_detuning (H:=((t*h:ℕ):ℝ)/10) hX₁ (NeZero.pos q) (by linarith) hγ hη
  have hd' : ((t*h:ℕ):ℝ)*|η| ≤ (20*γ)*Real.sqrt X := by linarith only [he]
  have hlog : 1 ≤ (1+Real.log (2*(X:ℝ)))^2 := by
    have h := Real.log_nonneg (by linarith : 1 ≤ 2*(X:ℝ))
    nlinarith [sq_nonneg (Real.log (2*(X:ℝ)))]
  have hs : Real.sqrt X ≤ (X:ℝ)^(8/15:ℝ) := by
    rw [Real.sqrt_eq_rpow]; apply Real.rpow_le_rpow_of_exponent_le hX₁; norm_num
  have hg : ‖primeFiberCoefficient q a r t‖*((t:ℝ)*(h:ℝ)*|η|) ≤
      (20*γ)*(X:ℝ)^(8/15:ℝ)*(1+Real.log (2*(X:ℝ)))^2 := calc
    _ ≤ 1*((t:ℝ)*(h:ℝ)*|η|) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (20*γ)*Real.sqrt X := by simpa using hd'
    _ ≤ (20*γ)*(X:ℝ)^(8/15:ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hlog
  exact hpre.trans ((add_le_add hE hg).trans_eq (by ring))

end PrimeHalfGap.TruePrimeWindow
end

/- AffineSieveRoot.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.PhaseTransfer

noncomputable def affineRoot (s r t : ℕ) : ℕ :=
  (-(r:ZMod s)*(t:ZMod s)⁻¹).val

private theorem dvd_affine_iff_cast {s r t n : ℕ} (ht : t.Coprime s) :
    s ∣ r+t*n ↔ (n:ZMod s) = -(r:ZMod s)*(t:ZMod s)⁻¹ := by
  have hu := (ZMod.isUnit_iff_coprime t s).mpr ht
  have he : (t:ZMod s) * (-(r:ZMod s)*(t:ZMod s)⁻¹) = -(r:ZMod s) := by
    calc
      _ = -(r : ZMod s) * ((t : ZMod s) * (t : ZMod s)⁻¹) := by ring
      _ = _ := by rw [ZMod.mul_inv_of_unit _ hu,mul_one]
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul]
  constructor
  · intro h
    apply hu.mul_left_cancel
    rw [he]
    linear_combination h
  · intro h
    rw [h,he,add_neg_cancel]

theorem dvd_affine_iff_mod_eq {s r t : ℕ} [NeZero s] (ht : t.Coprime s) (n : ℕ) :
    s ∣ r+t*n ↔ n % s = affineRoot s r t := by
  rw [dvd_affine_iff_cast ht, ← ZMod.val_natCast]
  exact ⟨congrArg ZMod.val,fun h => ZMod.val_injective s h⟩

theorem root_reduces {s q : ℕ} [NeZero s] (r t : ℕ) (ht : t.Coprime s) (hqs : q ∣ s) :
    ((affineRoot s r t : ℕ) : ZMod q) = -(r:ZMod q)*(t:ZMod q)⁻¹ := by
  have dvdS : s ∣ r + t*affineRoot s r t :=
    (dvd_affine_iff_mod_eq ht _).mpr (Nat.mod_eq_of_lt (ZMod.val_lt _))
  exact (dvd_affine_iff_cast (ht.coprime_dvd_right hqs)).mp (hqs.trans dvdS)

theorem no_affine_root {s r t : ℕ} (hrt : r.Coprime t) (ht : ¬t.Coprime s) (n : ℕ) :
    ¬s ∣ r+t*n := by
  intro h
  obtain ⟨p,hp,hpt,hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp ht
  have hpr := (Nat.dvd_add_left (hpt.trans (dvd_mul_right t n))).mp (hps.trans h)
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hrt hpr hpt)

end PrimeHalfGap.PhaseTransfer
end

/- RationalArc.  -/
section
open Finset
namespace PrimeHalfGap.PhaseTransfer

theorem on_prefix_arc {b E : ℝ} (hE : 0 ≤ E) (l H : ℕ) (f : ℕ → ℂ)
    (h : ∀ k ≤ H, ‖∑ n ∈ Ioc l (l+k), f n‖ ≤ E) :
    ‖∑ n ∈ Ioc l (l+H), cis (b*(n:ℝ))*f n‖ ≤ E*(1+|b| *H) := by
  have shift (k : ℕ) (g : ℕ → ℂ) :
      (∑ n ∈ Ioc l (l+k), g n) = ∑ i ∈ range k, g (l+i+1) := by
    induction k with
    | zero => simp [Finset.Ioc_self]
    | succ k ih =>
      rw [Nat.add_succ, sum_Ioc_succ_top (by omega : l ≤ l+k),sum_range_succ,ih]
  let v (i : ℕ) := cis (b*((l+i+1:ℕ):ℝ))
  let g (i : ℕ) := f (l+i+1)
  have hg (k : ℕ) (hk : k ≤ H) : ‖∑ i ∈ range k, g i‖ ≤ E := by
    simpa only [shift, g] using h k hk
  have hd (j : ℕ) : ‖v (j+1)-v j‖ ≤ |b| := by
    refine (cis_lipschitz _ _).trans_eq ?_
    congr 1
    push_cast
    ring
  rw [shift]
  change ‖∑ i ∈ range H, v i*g i‖ ≤ _
  have hs : ∑ i ∈ range H, v i*g i = v (H-1)*(∑ i ∈ range H,g i) -
        ∑ j ∈ range (H-1), (v (j+1)-v j)*∑ i ∈ range (j+1), g i := sum_range_by_parts v g H
  rw [hs]
  have hb : ‖∑ j ∈ range (H-1), (v (j+1)-v j)*∑ i ∈ range (j+1),g i‖ ≤ H*(|b| *E) := by
    calc
      _ ≤ ∑ j ∈ range (H-1), ‖(v (j+1)-v j)*∑ i ∈ range (j+1), g i‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ range (H-1), |b| *E := by
        apply sum_le_sum; intro j hj
        have hs : j+1 ≤ H := by have := mem_range.mp hj; omega
        rw [norm_mul]
        exact mul_le_mul (hd j) (hg (j+1) hs) (norm_nonneg _) (abs_nonneg b)
      _ ≤ _ := by simp; gcongr; exact_mod_cast Nat.sub_le H 1
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ E+H*(|b| *E) := by
      rw [norm_mul,show ‖v (H-1)‖=1 from norm_cis _,one_mul]; exact add_le_add (hg H le_rfl) hb
    _ = _ := by ring

end PrimeHalfGap.PhaseTransfer
end

/- SievePhaseTransfer.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.PhaseTransfer

noncomputable def periodAverage {P : ℕ} [NeZero P] (F : ZMod P → ℂ) : ℂ :=
  (P : ℂ)⁻¹ * ∑ r : ZMod P, F r

private theorem class_card {P : ℕ} [NeZero P] (r : ZMod P) (l h : ℕ) :
    |(((Ioc l (l+h)).filter (fun n : ℕ => (n : ZMod P) = r)).card : ℝ) - (h:ℝ)/P| ≤ 1 := by
  let d := fun n : ℕ => (n : ZMod P) = r
  have hper : Function.Periodic d P := by intro n; simp [d, ZMod.natCast_self]
  have hcard : Nat.count d P = 1 := by
    rw [Nat.count_eq_card_filter_range]
    have he : (range P).filter d = {r.val} := by
      ext n
      constructor
      · intro hn
        obtain ⟨hn,hr⟩ := mem_filter.mp hn
        have hc := congrArg ZMod.val hr
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hn)] using hc
      · intro hn
        obtain rfl := mem_singleton.mp hn
        exact mem_filter.mpr ⟨mem_range.mpr r.val_lt, ZMod.natCast_zmod_val r⟩
    rw [he, card_singleton]
  simpa only [hcard, Nat.cast_one, mul_one] using Wheel.periodic_window d (NeZero.pos P) hper l h

theorem centered_period_prefix {P : ℕ} [NeZero P] (F : ZMod P → ℂ) (l h : ℕ) :
    ‖∑ n ∈ Ioc l (l+h), (F (n : ZMod P) - periodAverage F)‖ ≤ ∑ r : ZMod P, ‖F r‖ := by
  classical
  let c (r : ZMod P) := ((Ioc l (l+h)).filter (fun n : ℕ => (n : ZMod P) = r)).card
  have grp : (∑ n ∈ Ioc l (l+h), F (n : ZMod P)) = ∑ r : ZMod P,(c r:ℂ)*F r := by
    rw [← sum_fiberwise (Ioc l (l+h)) (fun n : ℕ => (n : ZMod P)) (fun n : ℕ => F (n : ZMod P))]
    apply sum_congr rfl
    intro r _
    calc
      _ = ∑ _n ∈ (Ioc l (l+h)).filter (fun n : ℕ => (n : ZMod P) = r), F r :=
        sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]
      _ = _ := by simp [c]
  have he : (∑ n ∈ Ioc l (l+h), (F (n : ZMod P) - periodAverage F)) =
      ∑ r : ZMod P, (((c r:ℝ) - (h:ℝ)/P : ℝ) : ℂ)*F r := by
    rw [sum_sub_distrib, grp]
    simp only [sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul, periodAverage,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, sub_mul, sum_sub_distrib,
      ← mul_sum, div_eq_mul_inv, mul_assoc]
  rw [he]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro r _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (class_card r l h) (norm_nonneg (F r))

theorem detuned_period {P : ℕ} [NeZero P] (F : ZMod P → ℂ) (l h : ℕ) (β : ℝ) :
    ‖∑ n ∈ Ioc l (l+h), cis (β*n)*(F (n : ZMod P) - periodAverage F)‖ ≤
      (∑ r : ZMod P, ‖F r‖)*(1+|β| *h) :=
  on_prefix_arc (by positivity) l h _ (fun j _ => centered_period_prefix F l j)

end PrimeHalfGap.PhaseTransfer
end

/- SieveProgressionPhase.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.PhaseTransfer

private theorem sum_val {N : ℕ} [NeZero N] {A : Type*} [AddCommMonoid A] (g : ℕ → A) :
    (∑ x : ZMod N, g x.val) = ∑ n ∈ range N, g n := by
  apply sum_nbij' ZMod.val (fun n : ℕ => (n : ZMod N))
  · intro x _
    exact mem_range.mpr x.val_lt
  · simp
  · exact fun x _ => ZMod.natCast_zmod_val x
  · exact fun n hn => ZMod.val_natCast_of_lt (mem_range.mp hn)
  · simp

private theorem sum_fiber {s q b : ℕ} (hb : b < s) [NeZero (s*q)]
    {A : Type*} [AddCommMonoid A] (g : ℕ → A) :
    (∑ x : ZMod (s*q), if x.val % s=b then g x.val else 0) =
    ∑ k ∈ range q, g (b+s*k) := by
  have hs : 0 < s := by omega
  rw [sum_val (fun n => if n % s=b then g n else 0), ← Finset.sum_filter]
  apply sum_nbij' (· / s) (fun k => b+s*k)
  · intro n hn
    have hN := mem_range.mp (mem_filter.mp hn).1
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hs).mpr (by simpa [mul_comm] using hN))
  · intro k hk
    have h : k+1 ≤ q := mem_range.mp hk
    have hmult := Nat.mul_le_mul_left s h
    rw [Nat.mul_add, Nat.mul_one] at hmult
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]⟩
  · intro n hn
    rw [← (mem_filter.mp hn).2, Nat.mod_add_div]
  · intro k _
    rw [Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hb, zero_add]
  · intro n hn
    rw [← (mem_filter.mp hn).2, Nat.mod_add_div]

noncomputable def progressionPhase (s q a b : ℕ) [NeZero q] (x : ZMod (s*q)) : ℂ :=
  if x.val % s=b then ZMod.stdAddChar ((a:ZMod q)*(x.val:ZMod q)) else 0

theorem progression_l1 {s q b : ℕ} [NeZero q] [NeZero (s*q)] (a : ℕ) (hb : b < s) :
    (∑ x : ZMod (s*q), ‖progressionPhase s q a b x‖) = q := by
  simp only [progressionPhase, apply_ite norm, norm_zero, ZMod.stdAddChar_apply, Circle.norm_coe]
  simpa only [sum_const, card_range, nsmul_eq_mul, mul_one] using
    (sum_fiber (q := q) hb (fun _ => (1:ℝ)))

theorem progression_average {s q b : ℕ} [NeZero q] [NeZero (s*q)] (a : ℕ)
    (ha : a.Coprime q) (hb : b < s) :
    periodAverage (progressionPhase s q a b) =
      if q ∣ s then ZMod.stdAddChar ((a:ZMod q)*(b:ZMod q))/(s:ℂ) else 0 := by
  unfold periodAverage progressionPhase
  rw [sum_fiber hb (fun n : ℕ => ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q)))]
  have hs : (0:ℂ) ≠ s := by exact_mod_cast (show 0 ≠ s by omega)
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have he (k : ℕ) : ZMod.stdAddChar ((a:ZMod q)*((b+s*k:ℕ):ZMod q)) =
      ZMod.stdAddChar ((a:ZMod q)*(b:ZMod q)) * ZMod.stdAddChar (((a:ZMod q)*(s:ZMod q))*(k:ZMod q)) := by
    push_cast
    rw [mul_add,mul_assoc, AddChar.map_add_eq_mul]
  simp_rw [he]
  rw [← mul_sum]
  have hvalue : (∑ k ∈ range q, ZMod.stdAddChar (((a:ZMod q)*(s:ZMod q))*(k:ZMod q))) =
      ∑ x : ZMod q, ZMod.stdAddChar (((a:ZMod q)*(s:ZMod q))*x) := by
    simpa using (sum_val (N := q) (fun k => ZMod.stdAddChar (((a:ZMod q)*(s:ZMod q))*(k:ZMod q)))).symm
  rw [hvalue]
  by_cases hd : q ∣ s
  · rw [ite_eq_left hd, (ZMod.natCast_eq_zero_iff s q).mpr hd]
    simp [ZMod.card]
    field_simp
  · rw [ite_eq_right hd]
    have hne : (a:ZMod q)*s ≠ 0 := by
      intro h
      have hu := (ZMod.isUnit_iff_coprime a q).mpr ha
      exact hd ((ZMod.natCast_eq_zero_iff s q).mp (hu.mul_left_cancel (h.trans (mul_zero _).symm)))
    rw [show (∑ x : ZMod q, ZMod.stdAddChar (((a:ZMod q)*(s:ZMod q))*x)) = 0 from
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hne)]
    simp

theorem detuned_progression {s q b : ℕ} [NeZero q] [NeZero (s*q)] (a l h : ℕ)
    (ha : a.Coprime q) (hb : b < s) (β : ℝ) :
    ‖∑ n ∈ Ioc l (l+h), cis (β*n) *
      (progressionPhase s q a b (n : ZMod (s*q)) -
        (if q ∣ s then ZMod.stdAddChar ((a:ZMod q)*(b:ZMod q))/(s:ℂ) else 0))‖ ≤
      q*(1+|β| * h) := by
  simpa only [progression_average a ha hb, progression_l1 a hb] using
    detuned_period (progressionPhase s q a b) l h β

end PrimeHalfGap.PhaseTransfer
end

/- AffineSievePhase.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.PhaseTransfer

noncomputable def affineSievePhase (s q a r t : ℕ) [NeZero q] (x : ZMod (s*q)) : ℂ :=
  if s ∣ r+t*x.val then ZMod.stdAddChar ((a:ZMod q)*(x.val : ZMod q)) else 0

theorem affine_phase_as_progression {s q : ℕ} [NeZero s] [NeZero q]
    (a r t : ℕ) (ht : t.Coprime s) :
    affineSievePhase s q a r t = progressionPhase s q a (affineRoot s r t) := by
  funext x
  simp only [affineSievePhase, progressionPhase, dvd_affine_iff_mod_eq ht x.val]

theorem affine_sieve_average {s q : ℕ} [NeZero s] [NeZero q] [NeZero (s*q)]
    (a r t : ℕ) (ha : a.Coprime q) (ht : t.Coprime s) :
    periodAverage (affineSievePhase s q a r t) =
      if q ∣ s then ZMod.stdAddChar ((a:ZMod q)*(-(r:ZMod q)*(t:ZMod q)⁻¹))/(s:ℂ) else 0 := by
  rw [affine_phase_as_progression _ _ _ ht, progression_average (s:=s) (q:=q) (b:=affineRoot s r t) a ha (ZMod.val_lt _)]
  by_cases hqs : q ∣ s
  · rw [ite_eq_left hqs, ite_eq_left hqs, root_reduces r t ht hqs]
  · simp [hqs]

theorem affine_sieve_l1 {s q : ℕ} [NeZero s] [NeZero q] [NeZero (s*q)]
    (a r t : ℕ) (ht : t.Coprime s) :
    (∑ x : ZMod (s*q), ‖affineSievePhase s q a r t x‖) = q := by
  rw [affine_phase_as_progression _ _ _ ht, progression_l1 (s:=s) (q:=q) (b:=affineRoot s r t) a (ZMod.val_lt _)]

theorem affine_sieve_vanishes {s q : ℕ} [NeZero q] (a r t : ℕ)
    (hrt : r.Coprime t) (ht : ¬t.Coprime s) : affineSievePhase s q a r t = 0 := by
  funext x
  simp [affineSievePhase,no_affine_root hrt ht]

theorem detuned_affine {s q : ℕ} [NeZero s] [NeZero q] [NeZero (s*q)]
    (a r t l h : ℕ) (ha : a.Coprime q) (ht : t.Coprime s) (β : ℝ) :
    ‖∑ n ∈ Ioc l (l+h), cis (β*n) *
      (affineSievePhase s q a r t (n : ZMod (s*q)) -
        (if q ∣ s then ZMod.stdAddChar ((a:ZMod q)*(-(r:ZMod q)*(t:ZMod q)⁻¹))/(s:ℂ) else 0))‖ ≤
      q*(1+|β| * h) := by
  simpa only [affine_sieve_average a r t ha ht, affine_sieve_l1 a r t ht] using
    detuned_period (affineSievePhase s q a r t) l h β

theorem affine_sieve_natCast {s q : ℕ} [NeZero q] (a r t n : ℕ) :
    affineSievePhase s q a r t (n : ZMod (s*q)) =
      if s ∣ r+t*n then ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q)) else 0 := by
  have he : n % (s*q) ≡ n [MOD s*q] := by simp [Nat.ModEq]
  have hS := (he.of_dvd (dvd_mul_right s q)).mul_left t |>.add_left r
  have hQ := he.of_dvd (dvd_mul_left q s)
  simp only [affineSievePhase,ZMod.val_natCast,(hS.dvd_iff (dvd_refl s)),
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hQ]

theorem detuned_affine_integer_indices {s q : ℕ} [NeZero s] [NeZero q] [NeZero (s*q)]
    (a r t l h : ℕ) (ha : a.Coprime q) (ht : t.Coprime s) (β : ℝ) :
    ‖∑ n ∈ Ioc l (l+h), cis (β*n) *
      ((if s ∣ r+t*n then ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q)) else 0) -
         (if q ∣ s then ZMod.stdAddChar ((a:ZMod q)*(-(r:ZMod q)*(t:ZMod q)⁻¹))/(s:ℂ) else 0))‖ ≤
      q*(1+|β| * h) := by
  simpa only [affine_sieve_natCast] using detuned_affine (s:=s) a r t l h ha ht β

end PrimeHalfGap.PhaseTransfer
end

/- RoughAllFrequencies.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.Wheel.Rough
open PhaseTransfer

def truncatedSubsets (z t k : ℕ) : Finset (Finset ℕ) :=
  (activePrimes z t).powerset.filter (fun T => T.card < k)

def subsetProduct (T : Finset ℕ) : ℕ := ∏ p ∈ T, p

noncomputable def truncatedResonance (z t k q a r : ℕ) [NeZero q] : ℂ :=
  (normalizer z : ℂ) * ∑ T ∈ truncatedSubsets z t k, (-1:ℂ)^T.card *
    (if q ∣ subsetProduct T then rootPhase q a r t / (subsetProduct T : ℂ) else 0)

private theorem choose_as_sum {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (d j : ℕ) :
    (((primesDividing P d).card.choose j : ℕ) : ℝ) =
      ∑ T ∈ P.powersetCard j, if subsetProduct T ∣ d then (1:ℝ) else 0 := by
  classical
  rw [Finset.sum_boole, ← Finset.card_powersetCard]
  congr 2
  ext T
  rw [mem_powersetCard, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨ht,hc⟩
    have hs : T ⊆ P := fun p hp => (mem_filter.mp (ht hp)).1
    exact ⟨⟨hs,hc⟩,(product_dvd_of_primes T (fun p hp => hP p (hs hp)) d).2
      (fun p hp => (mem_filter.mp (ht hp)).2)⟩
  · rintro ⟨⟨hs,hc⟩,hd⟩
    exact ⟨fun p hp => mem_filter.mpr ⟨hs hp,(dvd_prod_of_mem (fun n : ℕ => n) hp).trans hd⟩,hc⟩

private theorem signed_layers (z t k d : ℕ) :
    Bonferroni.partialSum (primesDividing (activePrimes z t) d).card k =
      ∑ T ∈ truncatedSubsets z t k, (-1:ℝ)^T.card * (if subsetProduct T ∣ d then 1 else 0) := by
  classical
  let P := activePrimes z t
  have hP : ∀ p ∈ P, Nat.Prime p := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2
  change (∑ j ∈ range k, (-1:ℝ)^j * ((primesDividing P d).card.choose j : ℝ)) =
    ∑ T ∈ P.powerset.filter (fun T => T.card < k), _
  simp only [choose_as_sum hP, powersetCard_eq_filter, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  by_cases h : subsetProduct T ∣ d
  · simp [h]
  · simp [h]

private theorem subset_count_bound (z t k : ℕ) (hz : 1 ≤ z) :
    ((truncatedSubsets z t k).card : ℝ) ≤ (z:ℝ)^k * Real.exp 3 := by
  let P := activePrimes z t
  have hP : P ⊆ Icc 1 z := by
    intro p hp
    have hh := mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact mem_Icc.mpr ⟨by omega,hh.2⟩
  let S := truncatedSubsets z t k
  have hs : S ⊆ P.powerset.filter (fun T => T.card ≤ k) := by
    intro T ht
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.le⟩
  calc
    _ = ∑ _T ∈ S, (1:ℝ) := by simp [S]
    _ ≤ ∑ T ∈ S, (3:ℝ)^T.card :=
      sum_le_sum fun T _ => one_le_pow₀ (by norm_num)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
      (Sieve.short_layers z k hz P hP)

theorem rough_all_frequencies {z t q : ℕ} [NeZero q] (hz : 1 ≤ z) (ht : 0<t)
    (a r l h k : ℕ) (ha : a.Coprime q) (hr : r.Coprime t) (β : ℝ) :
    ‖(∑ n ∈ Ioc l (l+h), cis (β*n) * ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q)) *
        (weight z (r+t*n) : ℂ)) -
      truncatedResonance z t k q a r * ∑ n ∈ Ioc l (l+h), cis (β*n)‖ ≤
      normalizer z * ((h:ℝ)*(((z:ℝ)+1)^6/(2:ℝ)^k) +
        (z:ℝ)^k*Real.exp 3 * (1+q*(1+|β| *h))) := by
  classical
  let D := Ioc l (l+h)
  let S := truncatedSubsets z t k
  let w (n:ℕ) := cis (β*n)
  let ch (n:ℕ) := ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q))
  let f (T:Finset ℕ) (n:ℕ) := if subsetProduct T ∣ r+t*n then ch n else 0
  let v (T:Finset ℕ) := if q ∣ subsetProduct T then rootPhase q a r t/(subsetProduct T:ℂ) else 0
  let sg (T:Finset ℕ) := (-1:ℂ)^T.card
  let b (n:ℕ) := (primesDividing (activePrimes z t) (r+t*n)).card
  let A (n:ℕ) := (Bonferroni.partialSum (b n) k : ℂ)
  let c : ℂ := normalizer z
  let G (n:ℕ) := w n * ch n
  let E (T:Finset ℕ) := ∑ n ∈ D, w n * (f T n - v T)
  have hc : ‖c‖ = normalizer z := by simp [c,abs_of_nonneg (normalizer_nonneg z)]
  have hg (n : ℕ) : ‖G n‖ ≤ 1 := by simp [G,w,ch,norm_cis,ZMod.stdAddChar_apply]
  have hA (n:ℕ) : ch n * A n = ∑ T ∈ S, sg T * f T n := by
    simp only [A,b,signed_layers,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_neg,Complex.ofReal_one]
    rw [mul_sum]
    apply sum_congr rfl
    intro T _
    by_cases hd : subsetProduct T ∣ r+t*n <;> simp [hd,sg,f,mul_comm]
  have he (T:Finset ℕ) (hT:T∈S) : ‖E T‖ ≤ q*(1+|β| *h) := by
    have hsub : T ⊆ activePrimes z t := mem_powerset.mp (mem_filter.mp hT).1
    have hprime (p:ℕ) (hp:p∈T) := (mem_filter.mp (mem_filter.mp (hsub hp)).1).2
    let _ : NeZero (subsetProduct T) := ⟨Finset.prod_ne_zero_iff.mpr fun p hp => (hprime p hp).ne_zero⟩
    have hcop : t.Coprime (subsetProduct T) := Nat.coprime_prod_right_iff.mpr (fun p hp =>
      ((hprime p hp).coprime_iff_not_dvd.mpr (mem_filter.mp (hsub hp)).2).symm)
    exact detuned_affine_integer_indices (s:=subsetProduct T) a r t l h ha hcop β
  have hsum : (∑ n ∈ D, G n * (c*A n)) - truncatedResonance z t k q a r * (∑ n ∈ D, w n) =
      c * ∑ T ∈ S, sg T * E T := by
    change _ - (c * ∑ T ∈ S, sg T*v T) * _ = _
    have regroup : (∑ n ∈ D, G n * (c*A n)) = c * ∑ T ∈ S, sg T * ∑ n ∈ D, w n*f T n := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ n ∈ D, ∑ T ∈ S, c * (sg T * (w n * f T n)) := by
          apply sum_congr rfl
          intro n _
          rw [show G n*(c*A n) = (c*w n)*(ch n*A n) by dsimp only [G]; ring,hA,Finset.mul_sum]
          exact sum_congr rfl fun T _ => by ring
        _ = _ := by rw [sum_comm]; simp only [mul_sum]
    rw [regroup, mul_assoc, ← mul_sub, sum_mul, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro T _
    rw [mul_assoc, ← mul_sub]
    congr 1
    simp only [E,mul_sub,sum_sub_distrib,← sum_mul,mul_comm (v T)]
  have hsum_bound : ‖c * ∑ T ∈ S, sg T * E T‖ ≤
      normalizer z * (((z:ℝ)^k*Real.exp 3)*(q*(1+|β| *h))) := by
    rw [norm_mul,hc]
    apply mul_le_mul_of_nonneg_left _ (normalizer_nonneg z)
    calc
      _ ≤ ∑ T ∈ S, ‖sg T * E T‖ := norm_sum_le _ _
      _ ≤ ∑ _T ∈ S, (q:ℝ)*(1+|β| *h) := sum_le_sum fun T hT => by
        simpa [sg,norm_mul,norm_pow] using he T hT
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right (subset_count_bound z t k hz) (by positivity)
  have herr := twisted_affine_truncation hz ht hr l h k G hg
  dsimp only at herr
  have decomp : (∑ n ∈ D, G n*(weight z (r+t*n):ℂ)) -
      truncatedResonance z t k q a r * (∑ n ∈ D, w n) =
      (∑ n ∈ D, G n * (((weight z (r+t*n) - normalizer z * Bonferroni.partialSum (b n) k : ℝ):ℂ))) +
      c * ∑ T ∈ S, sg T * E T := by
    rw [←hsum]
    simp only [Complex.ofReal_sub,Complex.ofReal_mul,mul_sub,sum_sub_distrib]
    dsimp only [c,A]
    ring
  change ‖(∑ n ∈ D, G n*(weight z (r+t*n):ℂ)) - _‖ ≤ _
  rw [decomp]
  exact (norm_add_le _ _).trans ((add_le_add herr hsum_bound).trans (le_of_eq (by ring)))

theorem cis_rational_detuning (q a n : ℕ) [NeZero q] (β : ℝ) :
    cis ((2*Real.pi*a/q+β)*n) = cis (β*n) * ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q)) := by
  rw [add_mul, add_comm, cis_add]
  congr 1
  have h := ZMod.stdAddChar_coe (N := q) (a*n : ℕ)
  push_cast at h
  rw [h]
  unfold cis
  congr 1
  push_cast
  ring

theorem rough_real_frequencies {z t q : ℕ} [NeZero q] (hz : 1 ≤ z) (ht : 0<t)
    (a r l h k : ℕ) (ha : a.Coprime q) (hr : r.Coprime t) (β : ℝ) :
    ‖(∑ n ∈ Ioc l (l+h), cis ((2*Real.pi*a/q+β)*n) * (weight z (r+t*n) : ℂ)) -
      truncatedResonance z t k q a r * ∑ n ∈ Ioc l (l+h), cis (β*n)‖ ≤
      normalizer z * ((h:ℝ)*(((z:ℝ)+1)^6/(2:ℝ)^k) +
        (z:ℝ)^k*Real.exp 3 * (1+q*(1+|β| *h))) := by
  simpa only [cis_rational_detuning] using rough_all_frequencies hz ht a r l h k ha hr β

end PrimeHalfGap.Wheel.Rough
end
