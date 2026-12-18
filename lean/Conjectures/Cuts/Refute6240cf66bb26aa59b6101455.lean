import Mathlib
import Main
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace TriangleD04cZeros
open Real

theorem short_zeros (rh : RiemannHypothesis) {T : ℝ} (ht : Real.exp 20 ≤ T) :
    ∃ t : ℝ, T ≤ t ∧ t ≤ T+100 ∧ riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) = 0 := by
  have hT : 21 ≤ T := by linarith [add_one_le_exp 20]
  have hp : 0 < T := by linarith
  have hlog : 20 ≤ log T := by simpa using log_le_log (exp_pos _) ht
  have hl' : log (T+100) ≤ log T + 5 := by
    have h := log_le_log (by positivity : 0 < T + 100) (show T + 100 ≤ T*6 by linarith)
    rw [log_mul hp.ne' (by norm_num)] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
  have hπ : log (2*π) ≤ 3 := by
    have h := log_le_log (show 0 < 2*π by positivity)
      (show 2*π ≤ (2:ℝ)^3 by linarith [pi_lt_four])
    rw [log_pow] at h
    norm_num at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : 0 < 2*π*exp 1 := by positivity
  have h1 : log T - 4 ≤ log (T/(2*π*exp 1)) := by
    rw [log_div hp.ne' he.ne',log_mul (by positivity) (by positivity),log_exp]
    linarith
  have h2 := log_le_log (div_pos hp he)
    (div_le_div_of_nonneg_right (by linarith : T ≤ T+100) he.le)
  have h3 := mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ (T+100)/(2*π))
  have h4 := mul_le_mul (show (12:ℝ) ≤ 100/(2*π) from
    (le_div_iff₀ (by positivity)).mpr (by linarith [pi_lt_four])) h1 (by linarith)
    (by positivity)
  rw [add_div,add_mul] at h3
  obtain ⟨A,hA,ha⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T (by linarith)
  obtain ⟨B,hB,hb⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (T+100) (by linarith)
  by_contra! h
  have hsub : B ⊆ A := by
    intro ρ hρ
    obtain ⟨hpos,hlt,hi,hi',hz⟩ := (hB ρ).mp hρ
    refine (hA ρ).mpr ⟨hpos,hlt,hi,?_,hz⟩
    have hρ' := rh ρ hz (by
      rintro ⟨n, hn⟩
      rw [hn] at hi
      simp at hi) (by rintro rfl; simp at hi)
    have hc : (1 / 2 : ℂ) + Complex.I * (ρ.im : ℂ) = ρ := by
      simpa only [hρ', Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, mul_comm]
        using Complex.re_add_im ρ
    by_contra! hle
    exact h ρ.im hle.le hi' (hc.symm ▸ hz)
  have hba : ((∑ ρ ∈ B, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤
      ((∑ ρ ∈ A, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
  rw [add_div,add_mul] at hb
  linarith only [h3,h4,(abs_le.mp ha).2,(abs_le.mp hb).1,hba,hl',hlog]

end TriangleD04cZeros

namespace TriangleD04cCut

noncomputable def score (X : ℕ) (u a b : ℝ) : ℝ :=
  let ρ : ℂ := (1/2:ℂ) + Complex.I * (a:ℂ)
  let ρ' : ℂ := (1/2:ℂ) + Complex.I * (b:ℂ)
  ((Real.exp (-(a + b) / (X:ℝ)^4) : ℂ) *
    (Complex.Gamma ρ * Complex.Gamma ρ' / Complex.Gamma (ρ + ρ' + 1)) *
    Complex.exp (Complex.I * ((a + b : ℝ) : ℂ) * (Real.log u : ℂ))).re

theorem score_symm (X : ℕ) (u a b : ℝ) : score X u a b = score X u b a := by
  unfold score
  dsimp
  rw [add_comm a b, mul_comm (Complex.Gamma _), add_comm ((1/2:ℂ) + Complex.I * (a:ℂ))]

end TriangleD04cCut

namespace TriangleD04cCut
open Real
open scoped ComplexConjugate

/- These three norm identities follow Y01.1 at
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8f5953016/lean/Conjectures/TriangleLogSaving/Y011.lean
using Gamma reflection and recurrence. -/

private lemma gammaHalf (x : ℝ) :
    ‖Complex.Gamma (1/2 + Complex.I * (x:ℂ))‖ ^ 2 = π / cosh (π*x) := by
  let z : ℂ := 1/2 + Complex.I * (x:ℂ)
  have hc : conj z = 1-z := by simp [z,map_ofNat]; ring
  have hs : Complex.sin (π * z) = (cosh (π*x) : ℂ) := by
    rw [show (π:ℂ)*z = π/2 + ((π*x:ℝ):ℂ)*Complex.I by unfold z; push_cast; ring,
      Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      Complex.cos_mul_I, Complex.ofReal_cosh]
    ring
  apply Complex.ofReal_injective
  change ((‖Complex.Gamma z‖^2 : ℝ) : ℂ) = _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.Gamma_conj, hc,
    Complex.Gamma_mul_Gamma_one_sub, hs, Complex.ofReal_div]

private lemma gammaOne (x : ℝ) (hx : 0 < x) :
    ‖Complex.Gamma (Complex.I * (x:ℂ) + 1)‖ ^ 2 = x * π / sinh (π*x) := by
  let z : ℂ := Complex.I * (x:ℂ)
  have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hx.ne')
  have hc : conj (z+1) = 1-z := by simp [z]; ring
  have hs : Complex.sin (π * z) = (sinh (π*x) : ℂ)*Complex.I := by
    rw [show (π:ℂ)*z = ((π*x:ℝ):ℂ)*Complex.I by unfold z; push_cast; ring,
      Complex.sin_mul_I, Complex.ofReal_sinh]
  apply Complex.ofReal_injective
  change ((‖Complex.Gamma (z+1)‖^2 : ℝ) : ℂ) = _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.Gamma_conj, hc,
    Complex.Gamma_add_one _ hz, mul_assoc, Complex.Gamma_mul_Gamma_one_sub, hs,
    Complex.ofReal_div, Complex.ofReal_mul]
  have h0 : (sinh (π*x) : ℂ) ≠ 0 := by
    exact_mod_cast (sinh_pos_iff.mpr (by positivity : 0 < π*x)).ne'
  unfold z
  have hi := Complex.I_ne_zero
  field_simp

private lemma gammaTwo (x : ℝ) (hx : 0 < x) :
    ‖Complex.Gamma (Complex.I * (x:ℂ) + 1 + 1)‖ ^ 2 =
    (1+x^2) * (x * π / sinh (π*x)) := by
  have hz : Complex.I * (x:ℂ) + 1 ≠ 0 := by
    intro h
    have ht := congrArg Complex.re h
    simp at ht
  rw [Complex.Gamma_add_one _ hz, norm_mul, mul_pow, gammaOne _ hx,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

private theorem cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : cosh x ≤ exp x := by
  rw [cosh_eq]
  linarith [exp_le_exp.mpr (show -x ≤ x by linarith)]

private theorem exp_div_four_le_sinh {x : ℝ} (hx : 1 ≤ x) : exp x/4 ≤ sinh x := by
  have hn : exp (-x) ≤ 1 := by
    rw [← exp_zero]
    exact exp_le_exp.mpr (by linarith)
  have hp : 2 ≤ exp x := by linarith [add_one_le_exp x]
  rw [sinh_eq]
  linarith

theorem gamma_lower {u v X : ℝ} (hX : 1 ≤ X) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (huv : u+v ≤ X) :
    1 / (100 * X * Real.sqrt X) ≤
      ‖Complex.Gamma ((1/2:ℂ)+Complex.I*(u:ℂ)) *
        Complex.Gamma ((1/2:ℂ)+Complex.I*(v:ℂ)) /
        Complex.Gamma (((1/2:ℂ)+Complex.I*(u:ℂ))+((1/2:ℂ)+Complex.I*(v:ℂ))+1)‖ := by
  let t := u+v
  have ht : 0 < t := by dsimp [t]; linarith
  have hX0 : 0 < X := by linarith
  have hπ : 0 < π := pi_pos
  have hcu : 0 < cosh (π*u) := cosh_pos _
  have hcv : 0 < cosh (π*v) := cosh_pos _
  have hs : 0 < sinh (π*t) := sinh_pos_iff.mpr (by positivity)
  have hop : cosh (π*u)*cosh (π*v) ≤ 4*sinh (π*t) := calc
    _ ≤ exp (π*u)*exp (π*v) :=
      mul_le_mul (cosh_le_exp_of_nonneg (by positivity)) (cosh_le_exp_of_nonneg (by positivity))
        hcv.le (exp_pos _).le
    _ = exp (π*t) := by rw [← exp_add]; congr 1; dsimp [t]; ring
    _ ≤ _ := by
      have hpt : 1 ≤ π*t := by
        have h₁ : 1 ≤ t := by dsimp [t]; linarith
        nlinarith only [mul_le_mul_of_nonneg_left h₁ hπ.le, pi_gt_three]
      linarith [exp_div_four_le_sinh hpt]
  have htX : t ≤ X := huv
  have hX2 : 1 ≤ X^2 := by nlinarith
  have hden : t*(1+t^2) ≤ 2*X^3 := calc
    _ ≤ X*(1+X^2) := by
      gcongr
    _ ≤ X*(2*X^2) := mul_le_mul_of_nonneg_left (by linarith) hX0.le
    _ = _ := by ring
  have hden' : (t*(1+t^2))*(cosh (π*u)*cosh (π*v)) ≤ (8*X^3)*sinh (π*t) := calc
    _ ≤ (2*X^3)*(4*sinh (π*t)) :=
      mul_le_mul hden hop (by positivity) (by positivity)
    _ = _ := by ring
  have hsq : (1 / (100 * X * Real.sqrt X))^2 = 1/(10000*X^3) := by
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hX0.le]
    norm_num
    ring
  have hz : ((1/2:ℂ)+Complex.I*(u:ℂ))+((1/2:ℂ)+Complex.I*(v:ℂ)) = Complex.I*(t:ℂ)+1 := by
    dsimp [t]
    push_cast
    ring
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [hsq,norm_div,div_pow,norm_mul,mul_pow,hz,gammaHalf,gammaHalf,gammaTwo _ ht]
  have hcalc : π / cosh (π*u) * (π / cosh (π*v)) /
      ((1+t^2)*(t*π/sinh (π*t))) = (π*sinh (π*t)) /
        ((t*(1+t^2))*(cosh (π*u)*cosh (π*v))) := by
    field_simp [hcu.ne',hcv.ne',hs.ne',ht.ne',hπ.ne']
  rw [hcalc]
  refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
  simp only [one_mul]
  refine hden'.trans ?_
  have hpX : (8:ℝ) ≤ 10000*π := by linarith [pi_gt_three]
  have hpD := mul_le_mul_of_nonneg_right hpX (show 0 ≤ X^3*sinh (π*t) by positivity)
  nlinarith only [hpD]

end TriangleD04cCut

namespace TriangleD04cCut

private theorem sin_window {a b : ℝ}
    (ha : ∃ j : ℕ, 4000*(j:ℝ)+200 ≤ a ∧ a ≤ 4000*(j:ℝ)+300)
    (hb : ∃ j : ℕ, 4000*(j:ℝ)+200 ≤ b ∧ b ≤ 4000*(j:ℝ)+300) :
    1/16 ≤ Real.sin ((a+b)*(Real.pi/2000)) := by
  obtain ⟨i,hia,hai⟩ := ha
  obtain ⟨j,hjb,hbj⟩ := hb
  let u := (a+b-4000*((i:ℝ)+j))*(Real.pi/2000)
  have hl : Real.pi/5 ≤ u := by
    have h := mul_le_mul_of_nonneg_right
      (show 400 ≤ a+b-4000*((i:ℝ)+j) by linarith) (show 0 ≤ Real.pi/2000 by positivity)
    dsimp [u]
    linarith only [h]
  have hu : u ≤ 3*Real.pi/10 := by
    have h := mul_le_mul_of_nonneg_right
      (show a+b-4000*((i:ℝ)+j) ≤ 600 by linarith) (show 0 ≤ Real.pi/2000 by positivity)
    dsimp [u]
    linarith only [h]
  have h : (2/Real.pi)*u ≤ Real.sin u :=
    Real.mul_le_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h' := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2/Real.pi by positivity)
  have hcalc : 2/Real.pi*(Real.pi/5)=(2:ℝ)/5 := by field_simp [Real.pi_ne_zero]
  rw [hcalc] at h'
  have hphase : (a+b)*(Real.pi/2000) = u + ((i+j:ℕ):ℝ)*(2*Real.pi) := by
    dsimp [u]
    push_cast
    ring
  rw [hphase, Real.sin_add_nat_mul_two_pi]
  linarith only [h,h']

private theorem two_readings (z : ℂ) {x : ℝ} (hx : 1/16 ≤ Real.sin x) :
    ‖z‖ ≤ 17 * (|z.re| + |(z * Complex.exp ((x:ℂ)*Complex.I)).re|) := by
  have hs : 0 < Real.sin x := by linarith
  rw [Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  have hi : |z.im| * Real.sin x ≤ |z.re| + |z.re * Real.cos x - z.im * Real.sin x| := by
    conv => lhs; rhs; rw [← abs_of_pos hs]
    rw [← abs_mul]
    nth_rw 1 [show z.im * Real.sin x = z.re * Real.cos x -
      (z.re * Real.cos x - z.im * Real.sin x) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)
  linarith [Complex.norm_le_abs_re_add_abs_im z, mul_le_mul_of_nonneg_left hx (abs_nonneg z.im),
    abs_nonneg (z.re * Real.cos x - z.im * Real.sin x)]

theorem valid_u {X : ℕ} (hX : 100 ≤ X) :
    (X:ℝ) ≤ (X:ℝ)*Real.exp (Real.pi/2000) ∧
      (X:ℝ)*Real.exp (Real.pi/2000) < (X:ℝ)^2+1 := by
  have hx : (100:ℝ) ≤ X := by exact_mod_cast hX
  have h0 : 0 < (X:ℝ) := by linarith
  have he1 : 1 ≤ Real.exp (Real.pi/2000) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have he3 : Real.exp (Real.pi/2000) < 3 :=
    (Real.exp_lt_exp.mpr (by linarith [Real.pi_lt_four] : Real.pi/2000 < 1)).trans
      (by linarith [Real.exp_one_lt_d9])
  constructor
  · simpa using mul_le_mul_of_nonneg_left he1 h0.le
  · apply (mul_lt_mul_of_pos_left he3 h0).trans
    nlinarith [mul_nonneg h0.le (show 0 ≤ (X:ℝ)-3 by linarith)]

theorem rotation_lower {X : ℕ} {a b t : ℝ} (hX : 100 ≤ X) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h1 : a+b ≤ 40000*t) (h2 : t ≤ (X:ℝ))
    (h3 : ∃ j : ℕ, 4000*(j:ℝ)+200 ≤ a ∧ a ≤ 4000*(j:ℝ)+300)
    (h4 : ∃ j : ℕ, 4000*(j:ℝ)+200 ≤ b ∧ b ≤ 4000*(j:ℝ)+300) :
    1 / (10^14 * t * Real.sqrt t) ≤
      |score X (X:ℝ) a b| + |score X ((X:ℝ)*Real.exp (Real.pi/2000)) a b| := by
  have hx : (100:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : 0 < (X:ℝ) := by linarith
  have ht0 : 0 < t := by linarith
  have hgam := gamma_lower (X:=40000*t) (by linarith) ha hb h1
  have hdamp : (1:ℝ)/3 ≤ Real.exp (-(a+b)/(X:ℝ)^4) := by
    have hX3 : (40000:ℝ) ≤ (X:ℝ)^3 :=
      (by norm_num : (40000:ℝ) ≤ 100^3).trans (pow_le_pow_left₀ (by norm_num) hx 3)
    have h : -1 ≤ -(a+b)/(X:ℝ)^4 := by
      rw [le_div_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_left hX3 hx0.le
      nlinarith only [h,h1,h2]
    apply le_trans _ (Real.exp_le_exp.mpr h)
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  let g : ℂ :=
    Complex.Gamma ((1/2:ℂ)+Complex.I*(a:ℂ)) * Complex.Gamma ((1/2:ℂ)+Complex.I*(b:ℂ)) /
      Complex.Gamma (((1/2:ℂ)+Complex.I*(a:ℂ))+((1/2:ℂ)+Complex.I*(b:ℂ))+1)
  let U := fun u : ℝ =>
    (Real.exp (-(a+b)/(X:ℝ)^4):ℂ) * g * Complex.exp (Complex.I*((a+b:ℝ):ℂ)*(Real.log u:ℂ))
  have hz : U (X:ℝ) * Complex.exp ((((a+b)*(Real.pi/2000):ℝ):ℂ)*Complex.I) =
      U ((X:ℝ)*Real.exp (Real.pi/2000)) := by
    unfold U
    rw [mul_assoc,← Complex.exp_add,Real.log_mul hx0.ne' (Real.exp_pos _).ne',Real.log_exp]
    congr 2
    push_cast
    ring
  have hs := two_readings (U (X:ℝ)) (sin_window h3 h4)
  rw [hz] at hs
  change ‖U (X:ℝ)‖ ≤ 17*(|score X (X:ℝ) a b|+|score X ((X:ℝ)*Real.exp (Real.pi/2000)) a b|) at hs
  have hnorm : ‖U (X:ℝ)‖ = Real.exp (-(a+b)/(X:ℝ)^4) * ‖g‖ := by
    unfold U
    rw [norm_mul,mul_assoc Complex.I,← Complex.ofReal_mul,Complex.norm_exp_I_mul_ofReal,
      mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [hnorm] at hs
  have hmul := mul_le_mul_of_nonneg_right hdamp (norm_nonneg g)
  have hsg : Real.sqrt (40000*t) = 200*Real.sqrt t := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 40000)]
    norm_num
  rw [hsg] at hgam
  have hc : 51*(1/(10^14*t*Real.sqrt t)) ≤ 1/(100*(40000*t)*(200*Real.sqrt t)) := by
    rw [show (51:ℝ)*(1/(10^14*t*Real.sqrt t))=51/(10^14*t*Real.sqrt t) by ring]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [show 0 ≤ t*Real.sqrt t by positivity]
  change 1/(100*(40000*t)*(200*Real.sqrt t)) ≤ ‖g‖ at hgam
  linarith only [hc,hgam,hmul,hs]

end TriangleD04cCut

namespace TriangleD04cCut

theorem scale (rh : RiemannHypothesis) (B : ℝ) (hB : 0 < B) :
    ∃ d k X r : ℕ, 100 ≤ X ∧ k = 2 ^ d ∧ X = k^2 ∧
      Real.log (X:ℝ) ≤ 10 * r ∧ 0 < r ∧ B < (d:ℝ) ∧
      ∃ v : Fin X × Bool → ℝ, (∀ i, 0 < v i ∧ v i ≤ (X:ℝ)^5 ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(v i:ℂ))=0) ∧
        (∀ i, (k:ℝ) ≤ v i ∧ v i ≤ 10000*((k:ℝ)+i.1.val)) ∧
        (∀ i, ∃ a : ℕ, 4000*(a:ℝ)+200 ≤ v i ∧ v i ≤ 4000*(a:ℝ)+300) ∧
        (∀ i j, i ≠ j → 2 < |v i-v j|) ∧
        (∀ s : ℝ, (k:ℝ) - 1 ≤ s → (r:ℝ) ≤ 10*Real.log (|s|+3)) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (max B (max 20000 (Real.exp 20)))
  let k : ℕ := 2 ^ d
  let X : ℕ := k^2
  let r := ⌊Real.log (k:ℝ)⌋₊
  have hdk : (d:ℝ) < (k:ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n:=d))
  have hl := lt_of_le_of_lt (le_max_left _ _) hd
  have h₁ := lt_of_le_of_lt (le_max_right _ _) (hd.trans hdk)
  have hk := lt_of_le_of_lt (le_max_left _ _) h₁
  have he := lt_of_le_of_lt (le_max_right _ _) h₁
  have hkp : 0 < (k:ℝ) := hB.trans (hl.trans hdk)
  have hXk : (X:ℝ) = (k:ℝ)^2 := by simp [X]
  have hX : (k:ℝ) ≤ X := by nlinarith
  have hX₁ : 100 ≤ X := by exact_mod_cast (show (100:ℝ) ≤ X by linarith)
  have hlog : 20 ≤ Real.log (k:ℝ) := (Real.le_log_iff_exp_le hkp).mpr he.le
  have hr : (r:ℝ) ≤ Real.log (k:ℝ) := Nat.floor_le (by linarith)
  have hr' : Real.log (k:ℝ) < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hr0 : 0 < r := by exact_mod_cast (show (0:ℝ) < r by linarith)
  have hXlog : Real.log (X:ℝ) ≤ 10*r := by
    rw [hXk,Real.log_pow,Nat.cast_ofNat]
    linarith
  let idx (i : Fin X × Bool) : ℕ := 2*k + 2 * i.1.val + if i.2 then 1 else 0
  have inj : Function.Injective idx := by
    rintro ⟨a,b⟩ ⟨c,d⟩ hh
    cases b <;> cases d <;> simp [idx] at hh ⊢ <;> omega
  have idx_lo (i : Fin X × Bool) : 2*(k:ℝ) ≤ idx i := by
    exact_mod_cast (show 2*k ≤ idx i by unfold idx; split <;> omega)
  have idx_hi (i : Fin X × Bool) : (idx i:ℝ) ≤ 2*(k:ℝ)+2*i.1.val+1 := by
    exact_mod_cast (show idx i ≤ 2*k+2*i.1.val+1 by unfold idx; split <;> omega)
  have hbase (i : Fin X × Bool) : Real.exp 20 ≤ 4000 * (idx i:ℝ)+200 := by
    linarith [idx_lo i]
  choose v hv using fun i => TriangleD04cZeros.short_zeros rh (hbase i)
  have gap {i j} (hij : idx i < idx j) : 2 < v j - v i := by
    have hcast : (idx i:ℝ)+1 ≤ (idx j:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    linarith only [(hv j).1,(hv i).2.1,hcast]
  refine ⟨d,k,X,r,hX₁,rfl,rfl,hXlog,hr0,hl,v,?_,?_,?_,?_,?_⟩
  · intro i
    have hi : (i.1.val:ℝ) < X := by exact_mod_cast i.1.isLt
    have hxx : (X:ℝ)^2 ≤ (X:ℝ)^5 :=
      pow_le_pow_right₀ (by linarith) (by decide)
    obtain ⟨hlo,hhi,hz⟩ := hv i
    exact ⟨by linarith [hbase i], by nlinarith [idx_hi i],hz⟩
  · intro i
    exact ⟨by linarith [(hv i).1,idx_lo i], by
      linarith [(hv i).2.1,idx_hi i,show 0 ≤ (i.1.val:ℝ) by positivity]⟩
  · intro i
    exact ⟨idx i,(hv i).1,by linarith [(hv i).2.1]⟩
  · intro i j hij
    rcases lt_or_gt_of_ne (inj.ne hij) with h|h
    · rw [abs_sub_comm]
      exact (gap h).trans_le (le_abs_self _)
    · exact (gap h).trans_le (le_abs_self _)
  · intro s hs
    have hlo := Real.log_le_log hkp
      (show (k:ℝ) ≤ |s|+3 by linarith [le_abs_self s])
    linarith

end TriangleD04cCut

namespace TriangleD04cCut

noncomputable def Target : Prop :=
RiemannHypothesis →
  ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℕ) (u : ℝ) (n : ℕ) (γ : Fin n → ℝ),
      3 ≤ X → (X : ℝ) ≤ u → u < (X : ℝ) ^ 2 + 1 →
      (∀ j : Fin n, 0 < γ j ∧ γ j ≤ (X : ℝ) ^ 5 ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0) →
      (∀ s0 : ℝ, ((Finset.univ.filter (fun j : Fin n => s0 ≤ γ j ∧ γ j < s0 + 1)).card : ℝ) ≤ 10 * Real.log (|s0| + 3)) →
      let U : ℝ := (X : ℝ) ^ 4
      let z : ℕ → ℝ := fun k => ArithmeticFunction.vonMangoldt k - 1
      let SU : ℝ :=
        ∑ a ∈ Finset.Icc 1 (2 * X ^ 2), ∑ b ∈ Finset.Icc 1 (2 * X ^ 2),
          z a * z b * ((1 / 2 : ℝ) + (1 / Real.pi) * Real.arctan (U * (u - (a : ℝ) - (b : ℝ))))
      let G : ℂ → ℂ → ℂ := fun ρ ρ' =>
        Complex.Gamma ρ * Complex.Gamma ρ' / Complex.Gamma (ρ + ρ' + 1)
      let mainSum : ℝ :=
        2 * (∑ j : Fin n, ∑ k : Fin n,
          let ρ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ j : ℂ)
          let ρ' : ℂ := (1 / 2 : ℂ) + Complex.I * (γ k : ℂ)
          (Real.exp (-(γ j + γ k) / U) : ℂ) * G ρ ρ' *
            Complex.exp ((ρ + ρ') * (Real.log u : ℂ))).re
      |SU - mainSum| ≤ C * u * (Real.log (X : ℝ)) ^ 2

private theorem exp_decompose (a b u : ℝ) (hu : 0 < u) :
    Complex.exp (((1/2:ℂ)+Complex.I*(a:ℂ)+((1/2:ℂ)+Complex.I*(b:ℂ))) *
        (Real.log u:ℂ)) =
    (u:ℂ) * Complex.exp (Complex.I * ((a+b:ℝ):ℂ) * (Real.log u:ℂ)) := by
  rw [show ((1/2:ℂ)+Complex.I*(a:ℂ)+((1/2:ℂ)+Complex.I*(b:ℂ))) *
         (Real.log u:ℂ) = (Real.log u:ℂ) + Complex.I * ((a+b:ℝ):ℂ) * (Real.log u:ℂ)
         by push_cast; ring, Complex.exp_add,← Complex.ofReal_exp, Real.exp_log hu]

private theorem weighted_re (c w : ℂ) (u : ℝ) :
    (c * (u * w)).re = u * (c*w).re := by
  rw [mul_left_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem trivialize (h : Target) (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X k : ℕ) (u : ℝ) (γ : Fin k → ℝ),
      100 ≤ X → (X:ℝ) ≤ u → u < (X:ℝ)^2+1 →
      (∀ i, 0 < γ i ∧ γ i ≤ (X:ℝ)^5 ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(γ i:ℂ))=0) →
      (∀ s : ℝ, ((Finset.univ.filter (fun j : Fin k => s ≤ γ j ∧ γ j < s+1)).card:ℝ)
        ≤ 10*Real.log (|s|+3)) →
      |∑ i, ∑ j, score X u (γ i) (γ j)| ≤ C*(Real.log (X:ℝ))^2 := by
  obtain ⟨C,hC,hc⟩ := h rh
  refine ⟨C,hC,?_⟩
  intro X k u γ hX hxl hxu hz hd
  have hx : 3 ≤ X := by omega
  have hu : 0 < u := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < X)) hxl
  have h0 := hc X u 0 (fun _ => 0) hx hxl hxu (fun j => Fin.elim0 j)
    (fun s => by
      simp only [Finset.univ_eq_empty, Finset.filter_empty,Finset.card_empty,Nat.cast_zero]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [abs_nonneg s])))
  have h1 := hc X u k γ hx hxl hxu hz hd
  simp only [Finset.univ_eq_empty,Finset.sum_empty,Complex.zero_re,mul_zero,sub_zero] at h0
  simp only [Complex.re_sum,exp_decompose _ _ u hu,weighted_re,← Finset.mul_sum] at h1
  apply le_of_mul_le_mul_left _ hu
  have abs_aux (x z : ℝ) (h0 : |x| ≤ C*u*(Real.log (X:ℝ))^2)
      (h1 : |x - 2*(u*z)| ≤ C*u*(Real.log (X:ℝ))^2) : u*|z| ≤ u*(C*(Real.log (X:ℝ))^2) := by
    have ha := abs_sub (x-2*(u*z)) x
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_mul,abs_of_pos hu,
       abs_of_pos (by norm_num : (0:ℝ) < 2)] at ha
    linarith
  exact abs_aux _ _ h0 h1

end TriangleD04cCut

namespace TriangleD04cCut
open Finset

variable {n : ℕ}

private noncomputable def signedSum (S J : Finset (Fin n)) (a : Fin n → ℝ) : ℝ :=
  ∑ j ∈ S, if j ∈ J then a j else -a j

private theorem moments (S : Finset (Fin n)) (a : Fin n → ℝ) :
    (∑ J ∈ S.powerset, signedSum S J a ^ 2) =
      (S.powerset.card:ℝ) * ∑ j ∈ S, a j ^ 2 ∧
    (∑ J ∈ S.powerset, signedSum S J a ^ 4) ≤
      3 * (S.powerset.card:ℝ) * (∑ j ∈ S, a j ^ 2) ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp [signedSum]
  | @insert i S hi ih =>
    have hcard : ((insert i S).powerset.card:ℝ) = 2 * S.powerset.card := by
      rw [card_powerset,card_powerset,card_insert_of_notMem hi,pow_succ']
      norm_cast
    have hm (J : Finset (Fin n)) (hj : J ∈ S.powerset) :
        signedSum (insert i S) J a = -a i + signedSum S J a := by
      have h : i ∉ J := notMem_mono (mem_powerset.mp hj) hi
      rw [signedSum,sum_insert hi,ite_eq_right h]
      rfl
    have hp (J : Finset (Fin n)) :
        signedSum (insert i S) (insert i J) a = a i + signedSum S J a := by
      rw [signedSum,sum_insert hi,ite_eq_left (mem_insert_self _ _),signedSum]
      congr 1
      apply sum_congr rfl
      intro j hj
      simp [ne_of_mem_of_not_mem hj hi]
    rw [hcard,sum_powerset_insert hi,sum_powerset_insert hi,sum_insert hi]
    constructor
    · rw [← sum_add_distrib]
      calc
        _ = ∑ J ∈ S.powerset, (2 * (a i)^2 + 2 * signedSum S J a ^ 2) := by
          apply sum_congr rfl
          intro J hJ
          rw [hm J hJ,hp]
          ring
        _ = _ := by
          rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,ih.1]
          ring
    · rw [← sum_add_distrib]
      calc
        _ = ∑ J ∈ S.powerset, (2 * (a i)^4 + 12 * (a i)^2 * signedSum S J a ^ 2 +
                2 * signedSum S J a ^ 4) := by
          apply sum_congr rfl
          intro J hJ
          rw [hm J hJ,hp]
          ring
        _ ≤ _ := by
          rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,←mul_sum,ih.1]
          linarith [show 0 ≤ (S.powerset.card:ℝ) * a i ^ 4 by positivity,ih.2]

private theorem moment_abs (S : Finset (Fin n)) (a : Fin n → ℝ) :
    (S.powerset.card:ℝ) * Real.sqrt (∑ j ∈ S, a j ^ 2) ≤
      2 * ∑ J ∈ S.powerset, |signedSum S J a| := by
  let b := Real.sqrt (∑ j ∈ S, a j ^ 2)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b^2 = ∑ j ∈ S, a j ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨h2,h4⟩ := moments S a
  rw [← hb2] at h2 h4
  have basic (x : ℝ) : 12*b^2*x^2 ≤ x^4 + 16*b^3*|x| := by
    have hh := mul_nonneg (mul_nonneg (abs_nonneg x) (sq_nonneg (|x|-2*b)))
      (show 0 ≤ |x| + 4*b by positivity)
    calc
      12*b^2*x^2 = 12*b^2*|x|^2 := by rw [sq_abs]
      _ ≤ |x|^4 + 16*b^3*|x| := by linarith
      _ = _ := by rw [Even.pow_abs (show Even 4 by decide)]
  have hk := sum_le_sum (s := S.powerset) (fun J _ => basic (signedSum S J a))
  rw [←mul_sum,sum_add_distrib,←mul_sum,h2] at hk
  rcases hb.eq_or_lt with hb'|hb'
  · change _ * b ≤ _
    rw [← hb',mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < 9*b^3 by positivity)
  change 9*b^3 * (_ * b) ≤ _
  have hh : 0 ≤ b^3 * ∑ J ∈ S.powerset, |signedSum S J a| :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
  linarith

private theorem abs_sum_parts (f : Fin n → ℝ) (B : ℝ)
    (h : ∀ S : Finset (Fin n), |∑ i ∈ S, f i| ≤ B) : ∑ i, |f i| ≤ 2*B := by
  have hp := (abs_le.mp (h (univ.filter fun i => 0 ≤ f i))).2
  have hn := (abs_le.mp (h (univ.filter fun i => ¬ 0 ≤ f i))).1
  have habs (x : ℝ) : |x| = if 0 ≤ x then x else -x := by
    split
    · exact abs_of_nonneg (by assumption)
    · exact abs_of_neg (by linarith)
  simp_rw [habs]
  rw [Finset.sum_ite,Finset.sum_neg_distrib]
  linarith

theorem matrix_bound (f : Fin n → Fin n → ℝ) (B : ℝ)
    (h : ∀ S T : Finset (Fin n), |∑ i ∈ S, ∑ j ∈ T, f i j| ≤ B) :
    (∑ i, Real.sqrt (∑ j, f i j ^ 2)) ≤ 8 * B := by
  let P := (univ : Finset (Fin n)).powerset
  have hp : 0 < (P.card:ℝ) := by
    unfold P
    rw [card_powerset]
    positivity
  have h1 (J : Finset (Fin n)) :
      ∑ i, |signedSum univ J (f i)| ≤ 2*(2*B) := by
    apply abs_sum_parts
    intro S
    let T := univ.filter (fun j => j ∈ J)
    let U := univ.filter (fun j => j ∉ J)
    have he (i : Fin n) : signedSum univ J (f i) =
        (∑ j ∈ T, f i j) - ∑ j ∈ U, f i j := by
      unfold signedSum T U
      rw [sum_ite,sum_neg_distrib,sub_eq_add_neg]
    simp_rw [he]
    rw [sum_sub_distrib,two_mul]
    exact (abs_sub _ _).trans (add_le_add (h S T) (h S U))
  have h2 : (P.card:ℝ)*(∑ i, Real.sqrt (∑ j, f i j ^ 2)) ≤
      2*(P.card:ℝ)*(2*(2*B)) := by
    rw [mul_sum]
    refine (sum_le_sum (fun i _ => moment_abs univ (f i))).trans ?_
    rw [←mul_sum,sum_comm]
    apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (s := P) (fun J _ => h1 J))
      (by norm_num : (0:ℝ) ≤ 2))
    rw [sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)
  have h3 : (∑ i, Real.sqrt (∑ j, f i j ^ 2)) ≤ 8 * B := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  exact h3

end TriangleD04cCut

namespace TriangleD04cCut
open Finset

theorem amplify {n r N : ℕ} (v : Fin n × Bool → ℝ)
    (hv : ∀ i, 0 < v i ∧ v i ≤ (n:ℝ)^5 ∧
      riemannZeta ((1/2:ℂ)+Complex.I*(v i:ℂ))=0)
    (hl : ∀ i, (N:ℝ) ≤ v i)
    (hs : ∀ i j, i ≠ j → 2 < |v i-v j|)
    (hd : ∀ s : ℝ, (N:ℝ) - 1 ≤ s → (r:ℝ) ≤ 10*Real.log (|s|+3))
    (S : Finset (Fin n × Bool)) :
    ∃ (k : ℕ) (γ : Fin k → ℝ),
      (∀ i, 0 < γ i ∧ γ i ≤ (n:ℝ)^5 ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(γ i:ℂ))=0) ∧
      (∀ s : ℝ, ((univ.filter (fun j : Fin k => s ≤ γ j ∧ γ j < s+1)).card:ℝ) ≤
        10*Real.log (|s|+3)) ∧
      ∀ M : ℝ, (∑ i, ∑ j, score n M (γ i) (γ j)) =
        (r:ℝ)^2 * ∑ i ∈ S, ∑ j ∈ S, score n M (v i) (v j) := by
  let k := Fintype.card (↥S × Fin r)
  let e : Fin k ≃ ↥S × Fin r := (Fintype.equivFin _).symm
  let γ (x : Fin k) := v (e x).1
  refine ⟨k,γ,(fun x => hv (e x).1),?_,?_⟩
  · intro s
    by_cases h0 : (N:ℝ)-1 ≤ s
    · apply le_trans _ (hd s h0)
      apply Nat.cast_le.mpr
      rw [← Fintype.card_fin r,← Finset.card_univ]
      apply card_le_card_of_injOn (fun x => (e x).2) (fun _ _ => mem_univ _)
      intro x hx y hy he
      obtain ⟨hx₁,hx₂⟩ := (mem_filter.mp hx).2
      obtain ⟨hy₁,hy₂⟩ := (mem_filter.mp hy).2
      refine e.injective (Prod.ext (Subtype.ext ?_) he)
      by_contra hn
      have hh : 2 < |γ x - γ y| := hs _ _ hn
      exact hh.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
    · have he : (univ.filter (fun j : Fin k => s ≤ γ j ∧ γ j < s+1)) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        have h1 := (mem_filter.mp hi).2.2
        have h2 : (N:ℝ) ≤ γ i := hl (e i).1
        linarith
      rw [he,card_empty,Nat.cast_zero]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [abs_nonneg s]))
  intro M
  have hsum (f : ℝ → ℝ) : (∑ i, f (γ i)) = (r:ℝ) * ∑ i ∈ S, f (v i) := by
    have he : (∑ x : Fin k, f (γ x)) = ∑ y : ↥S × Fin r, f (v y.1) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [he,Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
    rw [sum_subtype S (p:=fun i => i ∈ S) (fun i => Iff.rfl)]
  simp_rw [hsum (score n M _)]
  rw [← mul_sum,hsum (fun x => ∑ j ∈ S, score n M x (v j))]
  ring

theorem rectangle {n : ℕ} (v : Fin n × Bool → ℝ) (M : ℝ) (B : ℝ)
    (h : ∀ U : Finset (Fin n × Bool), |∑ i ∈ U, ∑ j ∈ U, score n M (v i) (v j)| ≤ B)
    (S T : Finset (Fin n)) :
    |∑ i ∈ S, ∑ j ∈ T, score n M (v (i,false)) (v (j,true))| ≤ 3*B := by
  let f : Fin n ↪ Fin n × Bool := ⟨fun i => (i,false),fun i j h => congrArg Prod.fst h⟩
  let g : Fin n ↪ Fin n × Bool := ⟨fun i => (i,true),fun i j h => congrArg Prod.fst h⟩
  have hd : Disjoint (S.map f) (T.map g) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,hij⟩ := mem_map.mp hy
    exact Bool.noConfusion (show true = false from congrArg Prod.snd hij)
  have h0 := h (S.map f ∪ T.map g)
  have h1 := h (S.map f)
  have h2 := h (T.map g)
  have he : (∑ j ∈ T.map g, ∑ i ∈ S.map f, score n M (v j) (v i)) =
      ∑ i ∈ S.map f, ∑ j ∈ T.map g, score n M (v i) (v j) := by
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => score_symm _ _ _ _))
  simp only [sum_union hd,sum_add_distrib,he] at h0
  change |∑ i ∈ S, ∑ j ∈ T, score n M (v (f i)) (v (g j))| ≤ _
  have hab : |∑ i ∈ S.map f, ∑ j ∈ T.map g, score n M (v i) (v j)| ≤ 3*B := by
    obtain ⟨h01,h02⟩ := abs_le.mp h0
    obtain ⟨h11,h12⟩ := abs_le.mp h1
    obtain ⟨h21,h22⟩ := abs_le.mp h2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  simpa only [sum_map] using hab

end TriangleD04cCut

namespace TriangleD04cCut
open Finset

private theorem harmonic_block (k d : ℕ) (hk : 0 < k) :
    (d:ℝ)/2 ≤ ∑ i ∈ Ico k (k*2^d), 1/(i:ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    let l := k * 2^d
    have hkl : k ≤ l := Nat.le_mul_of_pos_right _ (by positivity)
    have hp : 0 < l := hk.trans_le hkl
    have hi : k * 2^(d+1) = l + l := by unfold l; rw [pow_succ]; ring
    rw [hi,← sum_Ico_consecutive _ hkl (Nat.le_add_right l l),Nat.cast_add,Nat.cast_one]
    have hpart : (1:ℝ)/2 ≤ ∑ i ∈ Ico l (l+l), 1/(i:ℝ) := by
      calc
        _ = ∑ _i ∈ Ico l (l+l), 1/(2*(l:ℝ)) := by
          rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show l+l-l=l by omega]
          field_simp
        _ ≤ _ := by
          apply sum_le_sum
          intro i hi
          obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
          apply one_div_le_one_div_of_le (by exact_mod_cast hp.trans_le h₁)
          exact_mod_cast (show i ≤ 2*l by omega)
    change (d:ℝ)/2 ≤ ∑ i ∈ Ico k l, 1/(i:ℝ) at ih
    linarith

private theorem column_family {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    (∑ j ∈ Iio i, |f j|) ≤ Real.sqrt (i.val:ℝ) * Real.sqrt (∑ j, f j^2) := by
  have h : (∑ j ∈ Iio i, |f j|) ≤
      Real.sqrt (i.val:ℝ) * Real.sqrt (∑ j ∈ Iio i, f j ^ 2) := by
    simpa using Real.sum_mul_le_sqrt_mul_sqrt (Iio i) (fun _ => (1:ℝ)) (fun j => |f j|)
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  exact sum_le_sum_of_subset_of_nonneg (f := fun j => f j ^ 2) (subset_univ (Iio i)) (fun j _ _ => sq_nonneg (f j))

theorem harmonic_lower {k d n : ℕ} (hk : k = 2^d) (hn : n = k^2)
    (f g : Fin n → Fin n → ℝ)
    (h : ∀ (i : Fin n), k ≤ i.val → ∀ j < i,
      1 / (10^14 * (i.val:ℝ) * Real.sqrt i.val) ≤ |f i j| + |g i j|) :
    (d:ℝ)/2 ≤ 10^14*((∑ i, Real.sqrt (∑ j, f i j ^ 2))+
      ∑ i, Real.sqrt (∑ j, g i j ^ 2)) := by
  have hk0 : 0 < k := by rw [hk]; positivity
  let p (i : Fin n) := Real.sqrt (∑ j, f i j ^ 2) + Real.sqrt (∑ j, g i j ^ 2)
  have hi (i : Fin n) (hki : k ≤ i.val) : 1/(i.val:ℝ) ≤ 10^14*p i := by
    have hh := sum_le_sum (s := Iio i) (fun j hj => h i hki j (mem_Iio.mp hj))
    rw [sum_add_distrib,sum_const,Fin.card_Iio,nsmul_eq_mul] at hh
    have h₀ := hh.trans (add_le_add (column_family (f i) i) (column_family (g i) i))
    rw [← mul_add] at h₀
    have hip : 0 < (i.val:ℝ) := by exact_mod_cast hk0.trans_le hki
    have hs := Real.sq_sqrt hip.le
    change _ ≤ Real.sqrt (i.val:ℝ) * p i at h₀
    field_simp at h₀ ⊢
    nlinarith [congrArg (fun x => 10^14 * p i * x) hs]
  have h₀ := harmonic_block k d hk0
  rw [← hk,← sq,← hn] at h₀
  rw [← sum_add_distrib,mul_sum]
  let F : ℕ → ℝ := fun i => if k ≤ i then 1/(i:ℝ) else 0
  have he : ∑ i ∈ Ico k n, 1/(i:ℝ) = ∑ i : Fin n, F i.val := by
    rw [Fin.sum_univ_eq_sum_range]
    simp only [F,←sum_filter]
    congr 1
    ext i
    simp [and_comm]
  rw [he] at h₀
  apply h₀.trans
  apply sum_le_sum
  intro i _
  unfold F
  split
  · exact hi i (by assumption)
  · positivity

end TriangleD04cCut

namespace TriangleD04cCut
open Finset

theorem refute (rh : RiemannHypothesis) : ¬ Target := by
  intro h
  obtain ⟨C,hC,hc⟩ := trivialize h rh
  obtain ⟨d,k,X,r,hX,hk,hXk,hr,hr0,hB,v,hv,hl,ha,hs,hd⟩ :=
    scale rh (10^20*C) (by positivity)
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by rw [hk]; exact Nat.succ_le_of_lt (by positivity))
  have hu := valid_u hX
  let B := C*(Real.log (X:ℝ))^2/(r:ℝ)^2
  let f := fun (u : ℝ) (i j : Fin X) => score X u (v (i,false)) (v (j,true))
  have hsum (u : ℝ) (hm : (X:ℝ) ≤ u) (hm' : u < (X:ℝ)^2+1) :
      (∑ i, Real.sqrt (∑ j, (f u i j)^2)) ≤ 8 * (3*B) := by
    apply matrix_bound
    apply rectangle
    intro U
    obtain ⟨n,γ,hγ,hden,he⟩ := amplify v hv (fun i => (hl i).1) hs hd U
    have h0 := hc X n u γ hX hm hm' hγ hden
    rw [he u,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm] at h0
    exact (le_div_iff₀ (by positivity : 0 < (r:ℝ)^2)).mpr h0
  have h1 := hsum X le_rfl (hu.1.trans_lt hu.2)
  have h2 := hsum _ hu.1 hu.2
  have hh : (d:ℝ)/2 ≤ 10^14*(8 * (3*B)+8 * (3*B)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num))
    apply harmonic_lower hk hXk
    intro i hi j hj
    have hki : (k:ℝ) ≤ i.val := by exact_mod_cast hi
    have hji : (j.val:ℝ) < i.val := by exact_mod_cast (show j.val < i.val from hj)
    have hl₁ := (hl (i,false)).2
    have hl₂ := (hl (j,true)).2
    dsimp only at hl₁ hl₂
    exact rotation_lower hX (hk1.trans (hl _).1) (hk1.trans (hl _).1)
      (by linarith only [hki,hji,hl₁,hl₂])
      (by exact_mod_cast i.isLt.le) (ha (i,false)) (ha (j,true))
  have h3 : B ≤ 100*C := by
    apply (div_le_iff₀ (by positivity : 0 < (r:ℝ)^2)).mpr
    have hlog : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have hs := pow_le_pow_left₀ hlog hr 2
    linarith only [mul_le_mul_of_nonneg_left hs hC.le]
  linarith only [h3,hh,hB,hC]

end TriangleD04cCut

theorem Conjectures.Cuts.Refute6240cf66bb26aa59b6101455 : ¬ (RiemannHypothesis →
  ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℕ) (u : ℝ) (n : ℕ) (γ : Fin n → ℝ),
      3 ≤ X → (X : ℝ) ≤ u → u < (X : ℝ) ^ 2 + 1 →
      (∀ j : Fin n, 0 < γ j ∧ γ j ≤ (X : ℝ) ^ 5 ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0) →
      (∀ s0 : ℝ, ((Finset.univ.filter (fun j : Fin n => s0 ≤ γ j ∧ γ j < s0 + 1)).card : ℝ) ≤ 10 * Real.log (|s0| + 3)) →
      let U : ℝ := (X : ℝ) ^ 4
      let z : ℕ → ℝ := fun k => ArithmeticFunction.vonMangoldt k - 1
      let SU : ℝ :=
        ∑ a ∈ Finset.Icc 1 (2 * X ^ 2), ∑ b ∈ Finset.Icc 1 (2 * X ^ 2),
          z a * z b * ((1 / 2 : ℝ) + (1 / Real.pi) * Real.arctan (U * (u - (a : ℝ) - (b : ℝ))))
      let G : ℂ → ℂ → ℂ := fun ρ ρ' =>
        Complex.Gamma ρ * Complex.Gamma ρ' / Complex.Gamma (ρ + ρ' + 1)
      let mainSum : ℝ :=
        2 * (∑ j : Fin n, ∑ k : Fin n,
          let ρ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ j : ℂ)
          let ρ' : ℂ := (1 / 2 : ℂ) + Complex.I * (γ k : ℂ)
          (Real.exp (-(γ j + γ k) / U) : ℂ) * G ρ ρ' *
            Complex.exp ((ρ + ρ') * (Real.log u : ℂ))).re
      |SU - mainSum| ≤ C * u * (Real.log (X : ℝ)) ^ 2) := by
  exact TriangleD04cCut.refute riemannHypothesis
