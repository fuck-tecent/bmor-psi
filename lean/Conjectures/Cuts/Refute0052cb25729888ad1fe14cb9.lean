import Mathlib
import Main
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace TriangleY042Zeros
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

end TriangleY042Zeros

namespace TriangleY042Cut

noncomputable def A (N : ℕ) (u v : ℝ) : ℝ :=
  let ρ : ℂ := (1/2:ℂ) + Complex.I * (u:ℂ)
  let ρ' : ℂ := (1/2:ℂ) + Complex.I * (v:ℂ)
  ((Real.exp (-(u + v) / (N:ℝ)^4) : ℂ) *
    (Complex.Gamma ρ * Complex.Gamma ρ' / Complex.Gamma (ρ + ρ' + 1)) *
    Complex.exp (Complex.I * ((u + v : ℝ) : ℂ) * (Real.log (N:ℝ) : ℂ))).re

theorem A_symm (N : ℕ) (u v : ℝ) : A N u v = A N v u := by
  unfold A
  dsimp
  rw [add_comm u v, mul_comm (Complex.Gamma _), add_comm ((1/2:ℂ) + Complex.I * (u:ℂ))]

end TriangleY042Cut

namespace TriangleY042Cut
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

end TriangleY042Cut

namespace TriangleY042Cut
open Real

private theorem rot_angle {x t : ℝ} (hx : 16 ≤ x) (ht : x/4 ≤ t) (ht' : t ≤ x/2) :
    1/16 ≤ Real.sin (t * (Real.log (x+1) - Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hl : 1 / (x+1) ≤ Real.log (x+1)-Real.log x := by
    rw [← Real.log_div (by positivity) hx0.ne']
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
    rw [inv_div]
    field_simp
    linarith
  have hu : Real.log (x+1) - Real.log x ≤ 1/x := by
    rw [← Real.log_div (by positivity) hx0.ne']
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by field_simp; linarith)
  let y := t * (Real.log (x+1) - Real.log x)
  have h1 : 1/8 ≤ y := by
    refine le_trans ?_ (mul_le_mul ht hl (by positivity) ht0)
    field_simp
    linarith
  have h2 : y ≤ 1/2 := by
    refine le_trans (mul_le_mul ht' hu (by linarith [show 0 < 1/(x+1) by positivity])
      (by positivity)) ?_
    field_simp
    linarith
  have h3 : (1/2:ℝ) ≤ 2/Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  exact le_trans (by nlinarith only [h1,h3]) (Real.mul_le_sin (by linarith : 0 ≤ y)
    (by linarith [Real.pi_gt_three]))

private theorem twore (z : ℂ) {x : ℝ} (hx : 1/16 ≤ Real.sin x) :
    ‖z‖ ≤ 17 * (|z.re| + |(z * Complex.exp ((x:ℂ) * Complex.I)).re|) := by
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

private theorem damp (z : ℂ) {x t : ℝ} (hx : 16 ≤ x) (ht : t ≤ x/2) :
    |z.re| ≤ 3 * |((Real.exp (-t/x^4) : ℂ)*z).re| := by
  have hp : 1 ≤ x := by linarith
  have hu : -1 ≤ -t/x^4 := by
    rw [le_div_iff₀ (by positivity : 0 < x^4)]
    have hl := pow_le_pow_right₀ hp (by decide : 1 ≤ (4:ℕ))
    rw [pow_one] at hl
    linarith
  have he : 1/3 ≤ Real.exp (-t/x^4) := by
    apply le_trans _ (Real.exp_le_exp.mpr hu)
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,abs_mul,
    abs_of_pos (Real.exp_pos _)]
  linarith [mul_le_mul_of_nonneg_right he (abs_nonneg z.re)]

theorem rotate_core (w : ℂ) {x t : ℝ} (hx : 16 ≤ x) (ht : x/4 ≤ t) (ht' : t ≤ x/2) :
    ‖w‖ ≤ 51 *
      (|((Real.exp (-t/x^4):ℂ) * w * Complex.exp (Complex.I * (t:ℂ) * (Real.log x:ℂ))).re| +
        |((Real.exp (-t/(x+1)^4):ℂ) * w *
          Complex.exp (Complex.I * (t:ℂ) * (Real.log (x+1):ℂ))).re|) := by
  let U := fun a : ℝ => w * Complex.exp (Complex.I * (t:ℂ) * (Real.log a:ℂ))
  have hu : ‖U x‖ = ‖w‖ := by
    unfold U
    rw [norm_mul,mul_assoc,← Complex.ofReal_mul,Complex.norm_exp_I_mul_ofReal,mul_one]
  have h := twore (U x) (rot_angle hx ht ht')
  have h2 : U x * Complex.exp (((t*(Real.log (x+1)-Real.log x):ℝ):ℂ) * Complex.I) = U (x+1) := by
    unfold U
    rw [mul_assoc,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hu,h2] at h
  rw [mul_assoc (Real.exp (-t/x^4):ℂ),mul_assoc (Real.exp (-t/(x+1)^4):ℂ)]
  linarith only [h, damp (U x) hx ht',
    damp (U (x+1)) (show 16 ≤ x+1 by linarith) (show t ≤ (x+1)/2 by linarith)]

end TriangleY042Cut

namespace TriangleY042Cut

theorem rotation_lower {N : ℕ} {u v : ℝ} (hN : 16 ≤ N) (hu : (N:ℝ)/8 ≤ u)
    (hv : (N:ℝ)/8 ≤ v) (hu' : u ≤ (N:ℝ)/4) (hv' : v ≤ (N:ℝ)/4) :
    1 / (100000 * (N:ℝ) * Real.sqrt N) ≤ |A N u v| + |A (N+1) u v| := by
  have hx : 16 ≤ (N:ℝ) := by exact_mod_cast hN
  have h1 : 1 ≤ (N:ℝ) := by linarith
  have hg := gamma_lower h1 (show 1 ≤ u by linarith) (show 1 ≤ v by linarith) (by linarith)
  have ht := hg.trans (rotate_core _ hx (show (N:ℝ)/4 ≤ u+v by linarith) (by linarith))
  have he : 1 / (100000 * (N:ℝ) * Real.sqrt N) =
      (1 / (100 * (N:ℝ) * Real.sqrt N)) / 1000 := by ring
  rw [he]
  have hp : 0 ≤ 1 / (100 * (N:ℝ) * Real.sqrt N) := by positivity
  unfold A
  simp only [Nat.cast_add,Nat.cast_one]
  linarith only [hp,ht]

end TriangleY042Cut

namespace TriangleY042Cut

theorem scale (rh : RiemannHypothesis) (B : ℝ) (hB : 0 < B) :
    ∃ N L n r : ℕ, 16 ≤ N ∧ N = 2 ^ (2 ^ L) ∧ (N:ℝ) ≤ 10000 * n ∧
      Real.log (N:ℝ) ≤ 10 * r ∧ 0 < r ∧ B < ((L:ℝ)+1)^2 ∧
      ∃ v : Fin n × Bool → ℝ, (∀ i, (N:ℝ)/8 ≤ v i ∧ v i ≤ (N:ℝ)/4 ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(v i:ℂ))=0) ∧
        (∀ i j, i ≠ j → 2 < |v i-v j|) ∧
        (∀ s : ℝ, (N:ℝ)/8 - 1 ≤ s → (r:ℝ) ≤ 10*Real.log (|s|+3)) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max B (max 20000 (8*Real.exp 20)))
  let N : ℕ := 2 ^ (2 ^ L)
  let n := ⌊(N:ℝ)/4000⌋₊
  let r := ⌊Real.log (N:ℝ)⌋₊
  have hLN : L < N := (Nat.lt_two_pow_self).trans Nat.lt_two_pow_self
  have hLN' : (L:ℝ) < (N:ℝ) := by exact_mod_cast hLN
  have hl := lt_of_le_of_lt (le_max_left _ _) hL
  have h₁ := lt_of_le_of_lt (le_max_right _ _) (hL.trans hLN')
  have h₂ := lt_of_le_of_lt (le_max_left _ _) h₁
  have h₃ := lt_of_le_of_lt (le_max_right _ _) h₁
  have hN : 16 ≤ N := by exact_mod_cast (show (16:ℝ) ≤ N by linarith)
  have hN0 : 0 < (N:ℝ) := by linarith
  have hlog : 20 ≤ Real.log (N:ℝ) :=
    (Real.le_log_iff_exp_le hN0).mpr (by linarith)
  have hn : (n:ℝ) ≤ (N:ℝ)/4000 := Nat.floor_le (by positivity)
  have hn' : (N:ℝ)/4000 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hr : (r:ℝ) ≤ Real.log (N:ℝ) := Nat.floor_le (by linarith)
  have hr' : Real.log (N:ℝ) < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hr0 : 0 < r := by exact_mod_cast (show (0:ℝ) < r by linarith)
  let idx (i : Fin n × Bool) : ℕ := 2 * i.1.val + if i.2 then 1 else 0
  have inj : Function.Injective idx := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    cases b <;> cases d <;> simp [idx] at he ⊢ <;> omega
  have hbase (i : Fin n × Bool) : Real.exp 20 ≤ (N:ℝ)/8 + 200 * (idx i:ℝ) := by
    linarith [show 0 ≤ (idx i:ℝ) by positivity]
  choose v hv using fun i => TriangleY042Zeros.short_zeros rh (hbase i)
  have gap {i j} (hij : idx i < idx j) : 2 < v j - v i := by
    have hcast : (idx i:ℝ)+1 ≤ (idx j:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    linarith only [(hv j).1,(hv i).2.1,hcast]
  refine ⟨N,L,n,r,hN,rfl,by linarith,by linarith,hr0,?_,v,?_,?_,?_⟩
  · have h0 : 0 < (L:ℝ) := hB.trans hl
    nlinarith only [hl,h0,sq_nonneg (L:ℝ)]
  · intro i
    obtain ⟨hlo,hhi,hz⟩ := hv i
    have hi : idx i + 1 ≤ 2*n := by
      unfold idx
      split <;> omega
    have hi' : (idx i:ℝ)+1 ≤ 2*(n:ℝ) := by exact_mod_cast hi
    have hi0 : 0 ≤ (idx i:ℝ) := by positivity
    exact ⟨by linarith,by linarith,hz⟩
  · intro i j hij
    rcases lt_or_gt_of_ne (inj.ne hij) with h|h
    · rw [abs_sub_comm]
      exact (gap h).trans_le (le_abs_self _)
    · exact (gap h).trans_le (le_abs_self _)
  · intro s hs
    have hlo := Real.log_le_log hN0
      (show (N:ℝ) ≤ (|s|+3) * 8 by linarith [le_abs_self s])
    rw [Real.log_mul (by positivity) (by norm_num)] at hlo
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]

end TriangleY042Cut

namespace TriangleY042Cut

theorem close {N L n r : ℕ} {C : ℝ} (hN : 16 ≤ N)
    (hn : (N:ℝ) ≤ 10000 * n) (hr : Real.log (N:ℝ) ≤ 10 * r) (hr0 : 0 < r)
    (hC : 0 < C) (hB : 10^20*C < ((L:ℝ)+1)^2)
    (hh : (n:ℝ)^2 * (1/(100000*(N:ℝ)*Real.sqrt N)) ≤
      48 * Real.sqrt n * (C*(Real.log ((N:ℝ)+1))^2/((1+(L:ℝ))^2)/(r:ℝ)^2)) :
    False := by
  have hNr : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N:ℝ) := by linarith
  have hnp : 0 < (n:ℝ) := by linarith
  have hsp := Real.sqrt_pos_of_pos hnp
  have hroot : Real.sqrt N ≤ 100 * Real.sqrt n := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hnp.le]; linarith⟩
  have hlo : Real.sqrt n / 10^11 ≤ (n:ℝ)^2 * (1/(100000*(N:ℝ)*Real.sqrt N)) := by
    rw [← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ Real.sqrt n * (100000 * (10000 * (n:ℝ)) * (100 * Real.sqrt n)) := by
        gcongr
      _ = _ := by
        linear_combination (10^11*(n:ℝ)) * (Real.sq_sqrt hnp.le)
  have hlog : Real.log ((N:ℝ)+1) ≤ 20 * r := by
    have h := Real.log_le_log (by positivity : 0 < (N:ℝ)+1)
      (show (N:ℝ)+1 ≤ (N:ℝ)^2 by nlinarith)
    rw [Real.log_pow,Nat.cast_ofNat] at h
    linarith
  have hu : C*(Real.log ((N:ℝ)+1))^2/((1+(L:ℝ))^2)/(r:ℝ)^2 < 400 / 10^20 := by
    have hpos : 0 ≤ Real.log ((N:ℝ)+1) := Real.log_nonneg (by linarith)
    have he := mul_lt_mul_of_pos_right hB (show 0 < (r:ℝ)^2 by positivity)
    have he' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hlog 2) hC.le
    field_simp
    linarith only [he, he']
  have h := (hlo.trans hh).trans_lt
    (mul_lt_mul_of_pos_left hu (show 0 < 48 * Real.sqrt n by positivity))
  linarith only [h,hsp]

end TriangleY042Cut

namespace TriangleY042Cut

open Finset

noncomputable def Target : Prop :=
RiemannHypothesis →
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (L : ℕ) (n : ℕ) (γ : Fin n → ℝ),
      16 ≤ N →
      (2 : ℝ) ^ (2 ^ L) ≤ (N : ℝ) ^ 5 →
      (∀ j : Fin n, 0 < γ j ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0) →
      (∀ s0 : ℝ, ((Finset.univ.filter (fun j : Fin n => s0 ≤ γ j ∧ γ j < s0 + 1)).card : ℝ) ≤ 10 * Real.log (|s0| + 3)) →
      let U : ℝ := (N : ℝ) ^ 4
      let G : ℂ → ℂ → ℂ := fun ρ ρ' =>
        Complex.Gamma ρ * Complex.Gamma ρ' / Complex.Gamma (ρ + ρ' + 1)
      let bandVal : ℕ → ℝ := fun idx =>
        let T : ℝ := (2 : ℝ) ^ idx
        2 * (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
            (fun p : Fin n × Fin n => T ≤ (γ p.1 + γ p.2) / 2 ∧ (γ p.1 + γ p.2) / 2 < 2 * T),
          let ρ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ p.1 : ℂ)
          let ρ' : ℂ := (1 / 2 : ℂ) + Complex.I * (γ p.2 : ℂ)
          (Real.exp (-(γ p.1 + γ p.2) / U) : ℂ) * G ρ ρ' *
            Complex.exp (Complex.I * ((γ p.1 + γ p.2 : ℝ) : ℂ) * (Real.log (N : ℝ) : ℂ))).re
      ∀ j : ℕ, j ≤ L → ∀ m : ℕ, m < 2 ^ (L - j) →
        |∑ r ∈ Finset.range (2 ^ j), bandVal (m * 2 ^ j + r)|
          ≤ C * (Real.log (N : ℝ)) ^ 2 / ((1 + (j : ℝ)) ^ 2)

private theorem band_id (z y : ℝ) (hy : 1 ≤ y) (d : ℕ) :
    (∑ i ∈ range d, if (2:ℝ)^i ≤ y ∧ y < 2 * (2:ℝ)^i then z else 0) =
      if y < 2^d then z else 0 := by
  induction d with
  | zero => simp [not_lt.mpr hy]
  | succ d ih =>
    rw [sum_range_succ, ih, pow_succ]
    have ht : (0:ℝ) < 2^d := by positivity
    split_ifs <;> simp_all only [not_lt, and_imp, add_zero, zero_add] <;> first | linarith | (exfalso; grind)

private theorem collapse {k : ℕ} (M d : ℕ) (γ : Fin k → ℝ)
    (hp : ∀ j, 1 ≤ γ j) (hu : ∀ j, γ j < (2:ℝ)^d) :
    (∑ i ∈ range d, 2 * ∑ p ∈ (univ ×ˢ univ).filter
        (fun p : Fin k × Fin k => (2:ℝ)^i ≤ (γ p.1 + γ p.2)/2 ∧
          (γ p.1 + γ p.2)/2 < 2*(2:ℝ)^i), A M (γ p.1) (γ p.2)) =
      2 * ∑ i, ∑ j, A M (γ i) (γ j) := by
  simp only [← mul_sum, sum_filter]
  congr 1
  rw [sum_comm, sum_product]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  let p := (i,j)
  rw [band_id _ _ (by linarith [hp i,hp j]),ite_eq_left (by linarith [hu i,hu j])]

theorem blocks (h : Target) (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N L M k : ℕ) (γ : Fin k → ℝ), 16 ≤ N → N = 2 ^ (2 ^ L) →
      N ≤ M → M ≤ N+1 → (∀ i, (N:ℝ)/8 ≤ γ i ∧ γ i ≤ (N:ℝ)/4 ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(γ i:ℂ))=0) →
      (∀ s : ℝ, ((Finset.univ.filter (fun j : Fin k => s ≤ γ j ∧ γ j < s+1)).card:ℝ) ≤
        10*Real.log (|s|+3)) →
      |∑ i, ∑ j, A M (γ i) (γ j)| ≤ C*(Real.log ((N:ℝ)+1))^2/((1+(L:ℝ))^2) := by
  obtain ⟨C,hC,hc⟩ := h rh
  refine ⟨C,hC,?_⟩
  intro N L M k γ hN hn hm hm' hg hd
  have hN' : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hM : 16 ≤ M := le_trans hN hm
  have hM' : (16:ℝ) ≤ M := by exact_mod_cast hM
  have hpow : (2:ℝ)^(2^L:ℕ) = N := by rw [hn]; push_cast; rfl
  have hc5 : (2:ℝ)^(2^L:ℕ) ≤ (M:ℝ)^5 := by
    rw [hpow]
    refine le_trans (Nat.cast_le.mpr hm) ?_
    exact le_self_pow₀ (by linarith : 1 ≤ (M:ℝ)) (by decide)
  have hb : ∀ i, 1 ≤ γ i := fun i => by linarith [(hg i).1]
  have hu : ∀ i, γ i < (2:ℝ)^(2^L:ℕ) := fun i => by rw [hpow]; linarith [(hg i).2.1]
  have hval := hc M L k γ hM hc5 (fun i => ⟨by linarith [hb i],(hg i).2.2⟩)
    hd L le_rfl 0 (by simp)
  simp only [zero_mul,zero_add,Complex.re_sum] at hval
  have hsum := collapse M (2^L) γ hb hu
  change |∑ i ∈ range (2^L), 2 * ∑ p ∈ (univ ×ˢ univ).filter
        (fun p : Fin k × Fin k => (2:ℝ)^i ≤ (γ p.1 + γ p.2)/2 ∧
          (γ p.1 + γ p.2)/2 < 2*(2:ℝ)^i), A M (γ p.1) (γ p.2)| ≤ _ at hval
  rw [hsum,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hval
  have hm1 : 1 ≤ (M:ℝ) := by linarith
  have hle : (M:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast hm'
  have he : C*(Real.log (M:ℝ))^2/((1+(L:ℝ))^2) ≤
      C*(Real.log ((N:ℝ)+1))^2/((1+(L:ℝ))^2) := by
    have := Real.log_nonneg hm1
    gcongr
  exact le_trans (by linarith [abs_nonneg (∑ i, ∑ j, A M (γ i) (γ j))]) he

end TriangleY042Cut

namespace TriangleY042Cut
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
    (∑ i, ∑ j, |f i j|) ≤ 8 * Real.sqrt n * B := by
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
  have h4 (i : Fin n) : (∑ j, |f i j|) ≤ Real.sqrt n * Real.sqrt (∑ j, f i j^2) := by
    simpa using Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : Fin n => (1:ℝ)) (fun j => |f i j|)
  refine (sum_le_sum (s := univ) (fun i _ => h4 i)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)).trans_eq (by ring)

end TriangleY042Cut

namespace TriangleY042Cut
open Finset

theorem amplify {n r N : ℕ} (v : Fin n × Bool → ℝ)
    (hv : ∀ i, (N:ℝ)/8 ≤ v i ∧ v i ≤ (N:ℝ)/4 ∧
      riemannZeta ((1/2:ℂ)+Complex.I*(v i:ℂ))=0)
    (hs : ∀ i j, i ≠ j → 2 < |v i-v j|)
    (hd : ∀ s : ℝ, (N:ℝ)/8 - 1 ≤ s → (r:ℝ) ≤ 10*Real.log (|s|+3))
    (S : Finset (Fin n × Bool)) :
    ∃ (k : ℕ) (γ : Fin k → ℝ),
      (∀ i, (N:ℝ)/8 ≤ γ i ∧ γ i ≤ (N:ℝ)/4 ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(γ i:ℂ))=0) ∧
      (∀ s : ℝ, ((univ.filter (fun j : Fin k => s ≤ γ j ∧ γ j < s+1)).card:ℝ) ≤
        10*Real.log (|s|+3)) ∧
      ∀ M : ℕ, (∑ i, ∑ j, A M (γ i) (γ j)) =
        (r:ℝ)^2 * ∑ i ∈ S, ∑ j ∈ S, A M (v i) (v j) := by
  let k := Fintype.card (↥S × Fin r)
  let e : Fin k ≃ ↥S × Fin r := (Fintype.equivFin _).symm
  let γ (x : Fin k) := v (e x).1
  refine ⟨k,γ,(fun x => hv (e x).1),?_,?_⟩
  · intro s
    by_cases h0 : (N:ℝ)/8-1 ≤ s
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
        have h2 : (N:ℝ)/8 ≤ γ i := (hv (e i).1).1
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
  simp_rw [hsum (A M _)]
  rw [← mul_sum,hsum (fun x => ∑ j ∈ S, A M x (v j))]
  ring

theorem rectangle {n : ℕ} (v : Fin n × Bool → ℝ) (M : ℕ) (B : ℝ)
    (h : ∀ U : Finset (Fin n × Bool), |∑ i ∈ U, ∑ j ∈ U, A M (v i) (v j)| ≤ B)
    (S T : Finset (Fin n)) :
    |∑ i ∈ S, ∑ j ∈ T, A M (v (i,false)) (v (j,true))| ≤ 3*B := by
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
  have he : (∑ j ∈ T.map g, ∑ i ∈ S.map f, A M (v j) (v i)) =
      ∑ i ∈ S.map f, ∑ j ∈ T.map g, A M (v i) (v j) := by
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => A_symm _ _ _))
  simp only [sum_union hd,sum_add_distrib,he] at h0
  change |∑ i ∈ S, ∑ j ∈ T, A M (v (f i)) (v (g j))| ≤ _
  have hab : |∑ i ∈ S.map f, ∑ j ∈ T.map g, A M (v i) (v j)| ≤ 3*B := by
    obtain ⟨h01,h02⟩ := abs_le.mp h0
    obtain ⟨h11,h12⟩ := abs_le.mp h1
    obtain ⟨h21,h22⟩ := abs_le.mp h2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  simpa only [sum_map] using hab

end TriangleY042Cut

namespace TriangleY042Cut
open Finset

theorem refute (rh : RiemannHypothesis) : ¬ Target := by
  intro h
  obtain ⟨C,hC,hc⟩ := blocks h rh
  obtain ⟨N,L,n,r,hN,hL,hn,hr,hr0,hB,v,hv,hs,hd⟩ :=
    scale rh (10^20*C) (by positivity)
  let B := C*(Real.log ((N:ℝ)+1))^2/((1+(L:ℝ))^2)/(r:ℝ)^2
  have hsum (M : ℕ) (hm : N ≤ M) (hm' : M ≤ N+1) :
      (∑ i : Fin n, ∑ j : Fin n, |A M (v (i,false)) (v (j,true))|) ≤
        8 * Real.sqrt n * (3*B) := by
    apply matrix_bound
    apply rectangle
    intro U
    obtain ⟨k,γ,hγ,hden,he⟩ := amplify v hv hs hd U
    have hu := hc N L M k γ hN hL hm hm' hγ hden
    rw [he M,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm] at hu
    exact (le_div_iff₀ (by positivity : 0 < (r:ℝ)^2)).mpr hu
  apply close hN hn hr hr0 hC hB
  let c := 1/(100000*(N:ℝ)*Real.sqrt N)
  calc
    _ = ∑ _i : Fin n, ∑ _j : Fin n, c := by simp [c,sq,mul_assoc]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (|A N (v (i,false)) (v (j,true))| +
        |A (N+1) (v (i,false)) (v (j,true))|) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      exact rotation_lower hN (hv _).1 (hv _).1 (hv _).2.1 (hv _).2.1
    _ ≤ _ := by
      simp only [sum_add_distrib]
      apply le_trans (add_le_add (hsum N le_rfl (Nat.le_succ N))
        (hsum (N+1) (Nat.le_succ N) le_rfl))
      change _ ≤ 48 * Real.sqrt n * B
      exact le_of_eq (by ring)

end TriangleY042Cut

theorem Conjectures.Cuts.Refute0052cb25729888ad1fe14cb9 : ¬ (RiemannHypothesis →
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (L : ℕ) (n : ℕ) (γ : Fin n → ℝ),
      16 ≤ N →
      (2 : ℝ) ^ (2 ^ L) ≤ (N : ℝ) ^ 5 →
      (∀ j : Fin n, 0 < γ j ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0) →
      (∀ s0 : ℝ, ((Finset.univ.filter (fun j : Fin n => s0 ≤ γ j ∧ γ j < s0 + 1)).card : ℝ) ≤ 10 * Real.log (|s0| + 3)) →
      let U : ℝ := (N : ℝ) ^ 4
      let G : ℂ → ℂ → ℂ := fun ρ ρ' =>
        Complex.Gamma ρ * Complex.Gamma ρ' / Complex.Gamma (ρ + ρ' + 1)
      let bandVal : ℕ → ℝ := fun idx =>
        let T : ℝ := (2 : ℝ) ^ idx
        2 * (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
            (fun p : Fin n × Fin n => T ≤ (γ p.1 + γ p.2) / 2 ∧ (γ p.1 + γ p.2) / 2 < 2 * T),
          let ρ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ p.1 : ℂ)
          let ρ' : ℂ := (1 / 2 : ℂ) + Complex.I * (γ p.2 : ℂ)
          (Real.exp (-(γ p.1 + γ p.2) / U) : ℂ) * G ρ ρ' *
            Complex.exp (Complex.I * ((γ p.1 + γ p.2 : ℝ) : ℂ) * (Real.log (N : ℝ) : ℂ))).re
      ∀ j : ℕ, j ≤ L → ∀ m : ℕ, m < 2 ^ (L - j) →
        |∑ r ∈ Finset.range (2 ^ j), bandVal (m * 2 ^ j + r)|
          ≤ C * (Real.log (N : ℝ)) ^ 2 / ((1 + (j : ℝ)) ^ 2)) := by
  exact TriangleY042Cut.refute riemannHypothesis
