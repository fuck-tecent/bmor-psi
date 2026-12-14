import Mathlib
import Conjectures.Goldbach.Anon02Twist
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

open Finset Real

private theorem termBounds {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (p : ℕ) :
    let a := (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)
    0 ≤ a ∧ a ≤ 2 * (1 / (p : ℝ)) := by
  have h : ‖f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)‖ ≤ 1 := by
    rw [norm_mul, norm_mul, norm_star, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, zero_mul, mul_zero, sub_zero, Real.exp_zero, mul_one]
    exact mul_le_one₀ (hf p) (norm_nonneg _) (χ.norm_le_one _)
  have a := abs_le.mp ((Complex.abs_re_le_norm _).trans h)
  dsimp only
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  · rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem Conjectures.Goldbach.U2WindowDistance : (by
  classical
  exact
    let B := fun f : ℕ → ℂ => f 1 = 1 ∧ (∀ n, ‖f n‖ ≤ 1) ∧
      ∀ m n : ℕ, Nat.Coprime m n → f (m*n) = f m * f n
    let m := fun (X : ℕ) (f : ℕ → ℂ) => sInf {r : ℝ | ∃ q : ℕ,
      1 ≤ q ∧ (q : ℝ) ≤ Real.log (2*(X : ℝ)^2) ^ (1/125 : ℝ) ∧
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ (X : ℝ)^2 ∧
      r = ∑ p ∈ (Finset.Icc 2 (X/2)).filter Nat.Prime,
        (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)}
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y u d k : ℕ) (f : ℕ → ℂ),
    16 ≤ X → 2 ≤ Y → B f → 1 ≤ u → 0 < d → 0 < k → u+(k-1)*d ≤ 3*X →
    (3*X : ℝ) / (Y : ℝ)^130 ≤ ‖∑ j ∈ Finset.range k, f (u+j*d)‖ →
    m X f ≤ C * Real.log Y) := by
  classical
  obtain ⟨A,C,hA,N,H⟩ := Conjectures.Goldbach.Anon02Twist
  obtain ⟨M,γ,D,hD,_,HM⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  let B := A + N
  have hb : 1 < B := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hb0 : 0 < B := by linarith
  let R := 250 * log (4*B) + |C| + 2*|M| + 2*D
  have hl := log_nonneg (show 1 ≤ 4*B by linarith)
  have hr : 0 ≤ R := by unfold R; positivity
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨32500 + R / log 2, by positivity, ?_⟩
  intro X Y u d k f hx hy hf hu hd hk he hs
  have x : (16:ℝ) ≤ X := by exact_mod_cast hx
  have y : (2:ℝ) ≤ Y := by exact_mod_cast hy
  have xp : (0:ℝ) < X := by linarith
  have yp : (0:ℝ) < Y := by linarith
  have ly := log_le_log (by norm_num : (0:ℝ) < 2) y
  have budget : 32500 * log Y + R ≤ (32500 + R / log 2) * log Y := by
    rw [add_mul]
    exact add_le_add le_rfl (by
      simpa [h2.ne'] using mul_le_mul_of_nonneg_left ly (show 0 ≤ R / log 2 by positivity))
  let Z := B * (Y : ℝ)^130
  have zb : B ≤ Z := le_mul_of_one_le_right hb0.le (one_le_pow₀ (by linarith))
  have zp : 0 < Z := hb0.trans_le zb
  have lz : log (4*Z) = log (4*B) + 130 * log Y := by
    unfold Z
    rw [← mul_assoc, log_mul (by positivity) (by positivity), log_pow]
    norm_num
  have lx : 1 ≤ log (3*(X:ℝ)) := by
    rw [← exp_le_exp, exp_log (by positivity)]
    linarith only [exp_one_lt_d9,x]
  have lm := log_le_log (by positivity : 0 < 3*(X:ℝ))
    (show 3*(X:ℝ) ≤ 2*(X:ℝ)^2 by nlinarith only [x])
  have cap : 1 ≤ log (2*(X:ℝ)^2) ^ (1/125 : ℝ) :=
    one_le_rpow (lx.trans lm) (by norm_num)
  apply le_trans _ budget
  suffices W : ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ log (2*(X:ℝ)^2) ^ (1/125:ℝ) ∧
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ (X:ℝ)^2 ∧
      (∑ p ∈ (Icc 2 (X/2)).filter Nat.Prime,
       (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p:ℝ))
       ≤ 32500 * log Y + R by
    obtain ⟨q,hq,hc,χ,t,ht,hw⟩ := W
    refine le_trans (csInf_le ?_ ⟨q,hq,hc,χ,t,ht,rfl⟩) hw
    refine ⟨0, ?_⟩
    rintro r ⟨q,_,_,χ,t,_,rfl⟩
    exact sum_nonneg fun p _ => (termBounds χ t f hf.2.1 p).1
  by_cases good : (4*Z)^125 ≤ log (3*(X:ℝ))
  · have h4 : 1 ≤ 4*Z := by linarith only [hb,zb]
    have upper : 4*Z ≤ log (3*(X:ℝ)) ^ (1/125:ℝ) := by
      apply (pow_le_pow_iff_left₀ (zero_le_one.trans h4) (zero_le_one.trans (one_le_rpow lx (by norm_num : (0:ℝ) ≤ 1/125))) (by decide : 125 ≠ 0)).mp
      rw [← Real.rpow_mul_natCast (by linarith only [lx] : 0 ≤ log (3*(X:ℝ)))]
      norm_num only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (by norm_num : (125:ℝ) ≠ 0), Real.rpow_one]
      exact good
    have lp := Real.log_le_sub_one_of_pos (by positivity : 0 < 3*(X:ℝ))
    have low : 4*Z ≤ (4*Z)^125 := le_self_pow₀ h4 (by decide)
    have hn : N ≤ 3*X := by
      have sm := low.trans (good.trans lp)
      have : (N:ℝ) ≤ 3*X := by unfold B at zb; linarith only [zb,hA,sm,zp]
      exact_mod_cast this
    have ha : A ≤ Z := by unfold B at zb; linarith only [zb,Nat.cast_nonneg (α := ℝ) N]
    have hs' := (div_le_div_of_nonneg_left (by positivity : 0 ≤ 3*(X:ℝ))
      (by positivity : 0 < (Y:ℝ)^130) (le_mul_of_one_le_left (by positivity) hb.le)).trans hs
    obtain ⟨q,hq,hc,χ,t,ht,hw⟩ := H (3*X) u d k Z f hn ha
      (by push_cast; linarith only [upper]) hu hd hk he hf.2.1 hf.1 hf.2.2 (by push_cast; exact hs')
    refine ⟨q,hq,?_,χ,t,ht.trans ?_,?_⟩
    · exact le_trans (by linarith only [hc,upper,zp] : (q:ℝ) ≤ log (3*(X:ℝ)) ^ (1/125:ℝ))
        (Real.rpow_le_rpow (by linarith only [lx]) lm (by norm_num))
    · have h10 : Z^10 ≤ (4*Z)^125 :=
        (pow_le_pow_left₀ zp.le (by linarith only [zp] : Z ≤ 4*Z) 10).trans
          (pow_le_pow_right₀ h4 (by decide))
      exact h10.trans (good.trans (lp.trans (by nlinarith only [x])))
    · refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (hw.trans ?_)
      · exact filter_subset_filter _ (Icc_subset_Icc le_rfl (by omega))
      · exact fun p _ _ => (termBounds χ t f hf.2.1 p).1
      · have ll := log_le_log zp (by linarith only [zp] : Z ≤ 4*Z)
        unfold R
        linarith only [ll,lz,hl,h2,ly,hD,le_abs_self C, abs_nonneg M]
  · refine ⟨1,le_rfl,by simpa using cap,1,0,by simpa using sq_nonneg (X:ℝ),?_⟩
    have hsmall : 3 ≤ X/2 := by omega
    have xh : (3:ℝ) ≤ ((X/2:ℕ):ℝ) := by exact_mod_cast hsmall
    have lh : 1 ≤ log ((X/2:ℕ):ℝ) := by
      rw [← exp_le_exp, exp_log (by linarith only [xh])]
      linarith only [exp_one_lt_d9,xh]
    have hx3 : ((X/2:ℕ):ℝ) ≤ 3*(X:ℝ) := by exact_mod_cast (show X/2 ≤ 3*X by omega)
    have ls := log_le_log (by linarith only [xh] : 0 < ((X/2:ℕ):ℝ)) hx3
    have ll := log_le_log (by linarith only [lh] : 0 < log ((X/2:ℕ):ℝ))
      (ls.trans (le_of_not_ge good))
    rw [log_pow] at ll
    norm_num at ll
    have hm := (abs_le.mp (HM (X/2) hsmall).2.1).2
    have hdv := div_le_self hD.le lh
    refine le_trans (sum_le_sum fun p _ => (termBounds (1 : DirichletCharacter ℂ 1) 0 f hf.2.1 p).2) ?_
    rw [← mul_sum]
    unfold R
    have eqd : (fun a : ℕ => Classical.propDecidable (Nat.Prime a)) = Nat.decidablePrime := Subsingleton.elim _ _
    rw [eqd] at hm
    have sa := sub_le_iff_le_add.mp (hm.trans hdv)
    refine le_trans (mul_le_mul_of_nonneg_left sa (by norm_num : (0:ℝ) ≤ 2)) ?_
    rw [lz] at ll
    exact le_trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (add_le_add ll (le_abs_self M)) D) (by norm_num : (0:ℝ) ≤ 2))
      (by linarith only [abs_nonneg C])

