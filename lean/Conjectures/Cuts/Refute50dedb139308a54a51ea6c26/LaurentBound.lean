import Conjectures.Cuts.Refute50dedb139308a54a51ea6c26.Determinant

section
/- # Exact recentering of the exponential interpolation determinant
This is the identity on pp.331–332 of Laurent (2008). -/
open Finset
namespace LaurentTwoLog

/- Exact exponential normalization, including the cancellation of the row
factors involving the translated origin `η`. The uncentered abscissae are
`t_j = b₀(r_j+βs_j)`. -/
theorem exponential_recenter (K L : ℕ) (t : Fin K × Fin L → ℕ)
    (r s : Fin K × Fin L → ℝ) (b₀ β η γ θ : ℝ)
    (ht : ∀ j, (t j:ℝ) = b₀*(r j+β*s j)) :
    let m := ((L:ℝ)-1)/2
    let ell (i : Fin K × Fin L) := (i.2.val:ℝ)-m
    let z (j : Fin K × Fin L) := r j+β*s j-η
    let c (i : Fin K × Fin L) := (b₀:ℂ)^i.1.val/(i.1.val.factorial:ℂ)
    (Matrix.of (fun (i j : Fin K × Fin L) => ((t j).choose i.1.val:ℂ) *
      Complex.exp (((i.2.val:ℝ)*(r j*γ+s j*θ):ℝ):ℂ))).det =
    (∏ j, Complex.exp ((m*(r j*γ+s j*θ):ℝ):ℂ)) *
      (Matrix.of (fun (i j : Fin K × Fin L) =>
        Complex.exp ((((θ-β*γ)*ell i*s j:ℝ):ℂ)) *
          (c i*(z j:ℂ)^i.1.val*Complex.exp ((γ*ell i*z j:ℝ):ℂ)))).det := by
  intro m ell z c
  let RF (i : Fin K × Fin L) := Complex.exp ((γ*η*ell i:ℝ):ℂ)
  let CF (j : Fin K × Fin L) := Complex.exp ((m*(r j*γ+s j*θ):ℝ):ℂ)
  let w (l : Fin L) (j : Fin K × Fin L) := Complex.exp (((l.val:ℝ)*(r j*γ+s j*θ):ℝ):ℂ)
  let T := Matrix.of (fun (i j : Fin K × Fin L) => Complex.exp (((θ-β*γ)*ell i*s j:ℝ):ℂ) *
      (c i*(z j:ℂ)^i.1.val*Complex.exp ((γ*ell i*z j:ℝ):ℂ)))
  change (Matrix.of (fun (i j : Fin K × Fin L) => ((t j).choose i.1.val:ℂ)*w i.2 j)).det =
    (∏ j, CF j)*T.det
  rw [det_binomial_recenter K L t ((b₀*η:ℝ):ℂ) w]
  have hc : ∑ i, ell i = 0 := centered_sum_zero (Equiv.prodComm (Fin K) (Fin L))
  have hRF : ∏ i, RF i = 1 := by
    simp only [RF, ← Complex.exp_sum, ← Complex.ofReal_sum, ← mul_sum, hc, mul_zero,
      Complex.ofReal_zero, Complex.exp_zero]
  have hmat :
      (Matrix.of fun (i j : Fin K × Fin L) => ((t j:ℂ)-((b₀*η:ℝ):ℂ))^i.1.val/(i.1.val.factorial:ℂ)*w i.2 j) =
      Matrix.of fun i j => RF i * (CF j*T i j) := by
    ext i j
    have hp : (t j:ℂ)-((b₀*η:ℝ):ℂ) = (b₀:ℂ)*(z j:ℂ) := by
      exact_mod_cast (show (t j:ℝ)-b₀*η=b₀*z j by rw [ht]; dsimp [z]; ring)
    have hexp : w i.2 j = RF i * CF j * Complex.exp (((θ-β*γ)*ell i*s j:ℝ):ℂ) *
      Complex.exp ((γ*ell i*z j:ℝ):ℂ) := by
      dsimp only [w,RF,CF]
      simp only [← Complex.exp_add, ← Complex.ofReal_add]
      congr 2
      dsimp [ell,z]
      ring
    simp only [Matrix.of_apply,hp,hexp,T,c,mul_pow]
    ring
  rw [hmat]
  let U := Matrix.of fun i j => CF j*T i j
  change (Matrix.of fun i j => RF i * U i j).det = _
  rw [Matrix.det_mul_column RF U,hRF,one_mul]
  exact Matrix.det_mul_row CF T

end LaurentTwoLog
end

section
/- # Conversion of the integer interpolation minor to a centered analytic determinant -/
open Finset
namespace LaurentTwoLog

theorem natural_powers_exp (a m : ℕ) (ha : 0 < a) :
    (a:ℂ)^m = Complex.exp (((m:ℝ)*Real.log a:ℝ):ℂ) := by
  rw [← Complex.ofReal_exp,Real.exp_nat_mul,Real.exp_log (by exact_mod_cast ha)]
  push_cast
  rfl

/- Identify the exact integer determinant used for the arithmetic lower bound
with the real-exponential model, then factor out its central column term. -/
theorem integer_minor_normalization (a b b₁ b₂ K L : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h₂ : 0 < b₂) (η : ℝ) (r s : Fin K × Fin L → ℕ) :
    let β := (b₁:ℝ)/b₂
    let γ := Real.log a
    let θ := Real.log b
    let m := ((L:ℝ)-1)/2
    let ell (i : Fin K × Fin L) := (i.2.val:ℝ)-m
    let z (j : Fin K × Fin L) := (r j:ℝ)+β*(s j:ℝ)-η
    let c (i : Fin K × Fin L) := (b₂:ℂ)^i.1.val/(i.1.val.factorial:ℂ)
    (integerMinor a b b₁ b₂ (fun i : Fin K × Fin L => i.2.val) (fun i => i.1.val) r s:ℂ) =
      (∏ j, Complex.exp ((m*((r j:ℝ)*γ+(s j:ℝ)*θ):ℝ):ℂ)) *
        (Matrix.of (fun (i j : Fin K × Fin L) =>
          Complex.exp (((θ-β*γ)*ell i*(s j:ℝ):ℝ):ℂ) *
            (c i*(z j:ℂ)^i.1.val*Complex.exp ((γ*ell i*z j:ℝ):ℂ)))).det := by
  intro β γ θ m ell z c
  let t (j : Fin K × Fin L) := r j*b₂+s j*b₁
  have ht (j : Fin K × Fin L) : (t j:ℝ) = (b₂:ℝ)*((r j:ℝ)+β*(s j:ℝ)) := by
    dsimp [t,β]
    push_cast
    have h : (b₂:ℝ) ≠ 0 := by exact_mod_cast h₂.ne'
    field_simp
  have hf := exponential_recenter K L t (fun j => (r j:ℝ)) (fun j => (s j:ℝ))
    (b₂:ℝ) β η γ θ ht
  refine Eq.trans ?_ hf
  dsimp only [integerMinor]
  rw [Int.cast_det]
  congr 1
  ext i j
  simp only [Matrix.map_apply,Matrix.of_apply,Int.cast_mul,Int.cast_natCast,Int.cast_pow]
  rw [natural_powers_exp a _ ha,natural_powers_exp b _ hb,← Complex.exp_add,← Complex.ofReal_add]
  congr 3
  dsimp [γ,θ,t]
  push_cast
  ring

/- The radius used by Laurent's centered grid coordinates. -/
noncomputable def gridRadius (R S : ℕ) (β : ℝ) : ℝ :=
    (((R:ℝ)-1)+β*((S:ℝ)-1))/2

theorem abs_sub_gridRadius {R S : ℕ} (r : Fin R) (s : Fin S) {β : ℝ} (hβ : 0 ≤ β) :
    |(r.val:ℝ)+β*s.val-gridRadius R S β| ≤ gridRadius R S β := by
  have hr : (r.val:ℝ)+1 ≤ R := by exact_mod_cast r.isLt
  have hs : (s.val:ℝ)+1 ≤ S := by exact_mod_cast s.isLt
  dsimp [gridRadius]
  rw [abs_le]
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) r.val, mul_nonneg hβ (Nat.cast_nonneg (α := ℝ) s.val)]
  · nlinarith [mul_nonneg hβ (sub_nonneg.mpr hs)]

end LaurentTwoLog
end

section
/- # The logarithm of the polynomial part of Laurent's grid bound -/
open Finset
namespace LaurentTwoLog

theorem sum_fin_real (K : ℕ) : (∑ k : Fin K, (k.val:ℝ)) = (K:ℝ)*((K:ℝ)-1)/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (j:ℝ))]
  induction K with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; push_cast; ring

/- Laurent's total polynomial degree and the complete product of reciprocal
factorials, with each degree occurring once for each of the `L` row levels. -/
theorem log_grid_polynomial_product (K L b₂ : ℕ) {ρ Z : ℝ} (hb : 0 < b₂)
    (hρ : 0 < ρ) (hZ : 0 < Z) :
    Real.log (∏ i : Fin K × Fin L, ‖(b₂:ℂ)^i.1.val/(i.1.val.factorial:ℂ)‖*
      (ρ*Z)^i.1.val) =
      ((K:ℝ)-1)*((K:ℝ)*L)/2*Real.log (ρ*((b₂:ℝ)*Z)) -
        (L:ℝ)*∑ j ∈ range K, Real.log (j.factorial:ℝ) := by
  have hbr : (0:ℝ) < b₂ := by exact_mod_cast hb
  have hfac (k : ℕ) : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hterm (i : Fin K × Fin L) : Real.log (‖(b₂:ℂ)^i.1.val/(i.1.val.factorial:ℂ)‖*
      (ρ*Z)^i.1.val) =
      ((i.1.val:ℝ)*Real.log (ρ*((b₂:ℝ)*Z)) - Real.log (i.1.val.factorial:ℝ)) := by
    simp only [norm_div,norm_pow,Complex.norm_natCast]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (hfac _).ne',
      Real.log_pow, Real.log_pow, Real.log_mul hρ.ne' hZ.ne', Real.log_mul hρ.ne' (by positivity),
      Real.log_mul hbr.ne' hZ.ne']
    ring
  rw [Real.log_prod (fun i _ => by
    simp only [norm_div,norm_pow,Complex.norm_natCast]; positivity)]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← sum_mul,sum_fin_real]
  rw [Fin.sum_univ_eq_sum_range (fun t => Real.log (t.factorial:ℝ))]
  ring

end LaurentTwoLog
end

section
/- # The explicit integer-base determinant competition for two logarithms -/

open Finset
namespace LaurentTwoLog

theorem gridCorrection_nonneg (L R S N : ℕ) (hS : 0 < S) (hN : N ≤ R*S) :
    0 ≤ gridCorrection L R S N := by
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  have hN' : (N:ℝ) ≤ R*S := by exact_mod_cast hN
  have he : gridCorrection L R S N = (L:ℝ)*N/(24*S)*(3*(R:ℝ)*S-N) := by
    dsimp [gridCorrection]
    field_simp
    ring
  rw [he]
  apply mul_nonneg (by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (Nat.cast_nonneg (α := ℝ) S)]

/- If a nonzero minor exists and the linear form is small, the numeric
Laurent parameter inequality must point in the indicated direction. Its
strict reverse excludes that small linear form. All quantities are explicit. -/
theorem integer_grid_condition_of_small
    (a b b₁ b₂ K L R S : ℕ) (μ ρ : ℝ)
    (col : Fin K × Fin L ↪ Fin R × Fin S)
    (ha : 0 < a) (hb : 0 < b) (h₂ : 0 < b₂)
    (hK : 0 < K) (hR : 0 < R) (hS : 0 < S)
    (hρ : 1 < ρ) (hμ : 1/3 ≤ μ) (hμ' : μ ≤ 1)
    (hZ : 0 < gridRadius R S ((b₁:ℝ)/b₂))
    (horder : ((b₁:ℝ)/b₂)*Real.log a ≤ Real.log b)
    (hdet : integerMinor a b b₁ b₂ (fun i : Fin K × Fin L => i.2.val) (fun i => i.1.val)
      (fun j => (col j).1.val) (fun j => (col j).2.val) ≠ 0)
    (hsmall : |Real.log b-((b₁:ℝ)/b₂)*Real.log a| * ((L:ℝ)/2)*S ≤ ρ^(-μ*((K*L:ℕ):ℝ))) :
    let N := K*L
    let G₁ := gridCorrection L R S N
    let G₂ := gridCorrection L S R N
    let Z := gridRadius R S ((b₁:ℝ)/b₂)
    gainExponent N μ * Real.log ρ ≤
      Real.log (N.factorial:ℝ) + ((K:ℝ)-1)*(N:ℝ)/2*Real.log (ρ*((b₂:ℝ)*Z)) -
        (L:ℝ)*∑ k ∈ range K, Real.log (k.factorial:ℝ) + N +
        (ρ+1)*(G₁*Real.log a+G₂*Real.log b) := by
  classical
  intro N G₁ G₂ Z
  let r (j : Fin K × Fin L) := (col j).1.val
  let s (j : Fin K × Fin L) := (col j).2.val
  let γ := Real.log a
  let θ := Real.log b
  let β := (b₁:ℝ)/b₂
  let m := ((L:ℝ)-1)/2
  let z (j : Fin K × Fin L) := (r j:ℝ)+β*(s j:ℝ)-Z
  let ell (i : Fin K × Fin L) := (i.2.val:ℝ)-m
  let c (i : Fin K × Fin L) := (b₂:ℂ)^i.1.val/(i.1.val.factorial:ℂ)
  let Δ := integerMinor a b b₁ b₂ (fun i : Fin K × Fin L => i.2.val) (fun i => i.1.val) r s
  let T := (Matrix.of fun (i j : Fin K × Fin L) =>
      Complex.exp ((((θ-β*γ)*ell i*(s j:ℝ):ℝ):ℂ)) *
      (c i*(z j:ℂ)^i.1.val*Complex.exp ((γ*ell i*z j:ℝ):ℂ))).det
  let P := ∏ i : Fin K × Fin L, ‖c i‖*(ρ*Z)^i.1.val
  let Xr := m*(∑ j, (r j:ℝ))
  let Xs := m*(∑ j, (s j:ℝ))
  let M := Xr*γ+Xs*θ
  have hcard : Fintype.card (Fin K × Fin L) = N := by simp [N]
  have hρ₀ : 0 < ρ := lt_trans zero_lt_one hρ
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hg : 0 ≤ γ := Real.log_nonneg (by exact_mod_cast ha)
  have hc : (∑ j : Fin K × Fin L, m*((r j:ℝ)*γ+(s j:ℝ)*θ)) = M := by
    dsimp only [M,Xr,Xs]
    simp_rw [mul_add]
    rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_mul,← sum_mul]
    ring
  have hn := integer_minor_normalization a b b₁ b₂ K L ha hb h₂ Z r s
  change (Δ:ℂ) = (∏ j, Complex.exp ((m*((r j:ℝ)*γ+(s j:ℝ)*θ):ℝ):ℂ))*T at hn
  have heval : ‖(Δ:ℂ)‖ = Real.exp M * ‖T‖ := by
    rw [hn,norm_mul,norm_prod]
    simp only [Complex.norm_exp,Complex.ofReal_re,← Real.exp_sum,hc]
  have hsm : ‖((θ-β*γ:ℝ):ℂ)‖*((L:ℝ)/2)*S ≤ ρ^(-μ*(Fintype.card (Fin K × Fin L))) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,hcard] using hsmall
  have hu := centered_grid_upper (Equiv.prodComm (Fin K) (Fin L)) col hK hR hS
    β Z γ ρ Z μ ((θ-β*γ:ℝ):ℂ) c hβ hρ hZ.le hμ hμ' hsm
    (fun j => abs_sub_gridRadius (col j).1 (col j).2 hβ)
  dsimp only at hu
  have hu' : ‖T‖ ≤ (N.factorial:ℝ)*(P*Real.exp (ρ*(γ*(G₁+β*G₂))))*
      ρ^(-gainExponent N μ)*(Real.exp 1)^N := by
    simpa only [T,z,ell,m,r,s,Equiv.prodComm_apply,Prod.swap,hcard,abs_of_nonneg hg,Complex.ofReal_mul,
      Complex.ofReal_natCast,G₁,G₂,P] using hu
  have hupper := mul_le_mul_of_nonneg_left hu' (Real.exp_pos M).le
  rw [← heval] at hupper
  have hΔ₀ : (0:ℝ) < ‖(Δ:ℂ)‖ := norm_pos_iff.mpr (by exact_mod_cast hdet)
  have hlog := Real.log_le_log hΔ₀ hupper
  have hP : 0 < P := by
    apply prod_pos
    intro i _
    dsimp only [c]
    rw [norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
    have hf : 0 < (i.1.val.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    positivity
  have hfact : 0 < (N.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_rpow hρ₀,Real.log_pow,Real.log_exp,mul_one] at hlog
  have hpoly := log_grid_polynomial_product K L b₂ h₂ hρ₀ hZ
  change Real.log P = _ at hpoly
  rw [hpoly] at hlog
  have hlow := integer_grid_log_minor_lower a b b₁ b₂ K L R S (Equiv.prodComm (Fin K) (Fin L))
    col ha hb hK hR hS hdet
  have hrr : lowerExponent L R S r = Xr-G₁ := by simp [lowerExponent,Xr,m,G₁,gridCorrection,hcard]
  have hss : lowerExponent L S R s = Xs-G₂ := by simp [lowerExponent,Xs,m,G₂,gridCorrection,hcard]
  have habs : ‖(Δ:ℂ)‖ = |(Δ:ℝ)| := by
    change ‖((Δ:ℝ):ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_eq_abs]
  change lowerExponent L R S r*γ + lowerExponent L S R s*θ ≤ Real.log |(Δ:ℝ)| at hlow
  rw [hrr,hss,← habs] at hlow
  have hncap : N ≤ S*R := by
    have h := Fintype.card_le_of_injective _ col.injective
    simpa [hcard,N,Nat.mul_comm] using h
  have hG₂ : 0 ≤ G₂ := gridCorrection_nonneg L S R N hR hncap
  have hph : ρ*γ*(β*G₂) ≤ ρ*θ*G₂ := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right horder hG₂) hρ₀.le
    change ρ*(β*γ*G₂) ≤ ρ*(θ*G₂) at h
    linarith
  dsimp only [M] at hlog
  have hNr : (N:ℝ) = (K:ℝ)*L := by simp [N]
  rw [← hNr] at hlog
  change gainExponent N μ*Real.log ρ ≤ Real.log (N.factorial:ℝ) + ((K:ℝ)-1)*N/2*Real.log (ρ*((b₂:ℝ)*Z)) - (L:ℝ)*∑ k ∈ range K, Real.log (k.factorial:ℝ) + N + (ρ+1)*(G₁*γ+G₂*θ)
  linarith only [hlow,hlog,hph]

end LaurentTwoLog
end

section
/- # The choice of `ρ=5`, `μ=1/2` for the A113258 determinant bound -/
open Finset
namespace LaurentTwoLog

/- The contrapositive of the determinant competition with the parameters
used for the factorial-power application. -/
theorem five_excludes_small
    (b H p K L R : ℕ) (col : Fin K × Fin L ↪ Fin R × Fin (2*L))
    (hb : 0 < b) (hp : 0 < p) (hK : 0 < K) (hL : 0 < L) (hR : 0 < R)
    (horder : ((H:ℝ)/p)*Real.log 2 ≤ Real.log b)
    (hdet : integerMinor 2 b H p (fun i : Fin K × Fin L => i.2.val) (fun i => i.1.val)
      (fun j => (col j).1.val) (fun j => (col j).2.val) ≠ 0)
    (B : ℝ) (hB : 0 < B) (hBdef : B = (p:ℝ)*gridRadius R (2*L) ((H:ℝ)/p))
    (hparam : (K:ℝ)*(7/8*(L:ℝ)-1)*Real.log 5 >
      2*Real.log ((K:ℝ)*L)+2 + ((K:ℝ)-1)*Real.log B -
        2/(K:ℝ)*(∑ k ∈ range K, Real.log (k.factorial:ℝ)) +
      (1/4-(K:ℝ)/(24*R))*L*(R*(6*Real.log 2)+2*L*(6*Real.log b))) :
    (5:ℝ)^(-(1/2:ℝ)*((K*L:ℕ):ℝ)) <
      |Real.log b-((H:ℝ)/p)*Real.log 2| * ((L:ℝ)/2)*(2*L) := by
  by_contra! hs
  let N := K*L
  let F := ∑ j ∈ range K, Real.log (j.factorial:ℝ)
  let g := 1/4-(K:ℝ)/(24*R)
  have hk : (0:ℝ)<K := by exact_mod_cast hK
  have hl : (0:ℝ)<L := by exact_mod_cast hL
  have hr : (0:ℝ)<R := by exact_mod_cast hR
  have hn : (0:ℝ)<N := by dsimp [N]; positivity
  have hN : (N:ℝ) = (K:ℝ)*L := by dsimp [N]; push_cast; rfl
  have hZ : 0 < gridRadius R (2*L) ((H:ℝ)/p) := by
    rw [hBdef] at hB
    exact pos_of_mul_pos_right hB (Nat.cast_nonneg p)
  have hh := integer_grid_condition_of_small 2 b H p K L R (2*L) (1/2) 5 col (by decide) hb hp hK hR
    (by omega) (by norm_num) (by norm_num) (by norm_num) hZ horder hdet (by simpa using hs)
  dsimp only at hh
  rw [← hBdef,Real.log_mul (by norm_num) hB.ne'] at hh
  have he : gainExponent N (1/2) = ((7/8:ℝ)*(N:ℝ)^2-N)/2 := by
    dsimp [gainExponent]
    ring
  have h₁ : gridCorrection L R (2*L) N = (N:ℝ)/2 * (g*L*R) := by
    dsimp [gridCorrection,g]
    push_cast
    rw [hN]
    field_simp
    ring
  have h₂ : gridCorrection L (2*L) R N = (N:ℝ)/2 * (g*L*(2*L)) := by
    dsimp [gridCorrection,g]
    push_cast
    rw [hN]
    field_simp
    ring
  change gainExponent N (1/2)*Real.log 5 ≤ Real.log (N.factorial:ℝ)+
    ((K:ℝ)-1)*N/2*(Real.log 5+Real.log B) - (L:ℝ)*F + N +
      (5+1)*(gridCorrection L R (2*L) N*Real.log 2+
        gridCorrection L (2*L) R N*Real.log b) at hh
  rw [he,h₁,h₂] at hh
  have hfact := Real.log_le_log (show 0 < (N.factorial:ℝ) by exact_mod_cast Nat.factorial_pos N)
    (show (N.factorial:ℝ) ≤ (N:ℝ)^N by exact_mod_cast N.factorial_le_pow)
  rw [Real.log_pow] at hfact
  have hcmp := mul_lt_mul_of_pos_left hparam (show 0<(N:ℝ)/2 by positivity)
  change (N:ℝ)/2*(2*Real.log ((K:ℝ)*L)+2+((K:ℝ)-1)*Real.log B-2/(K:ℝ)*F+
    g*L*(R*(6*Real.log 2)+2*L*(6*Real.log b))) <
    (N:ℝ)/2*((K:ℝ)*(7/8*(L:ℝ)-1)*Real.log 5) at hcmp
  rw [← hN] at hcmp
  have hf : (N:ℝ)/2*(2/(K:ℝ)*F) = (L:ℝ)*F := by rw [hN]; field_simp
  have ht : (N:ℝ)/2*((K:ℝ)*(7/8*(L:ℝ)-1)*Real.log 5) =
      ((7/8:ℝ)*(N:ℝ)^2-N)/2*Real.log 5 - ((K:ℝ)-1)*N/2*Real.log 5 := by
    rw [hN]
    ring
  rw [ht] at hcmp
  linarith only [hh,hfact,hcmp,hf]

end LaurentTwoLog
end

section
/- # Effective lower bound for the A113258 logarithmic discrepancy -/
open Real Finset LaurentTwoLog
namespace OeisA113258.Direct

/- Kernel-checked effective bound for the moving odd base and coprime
exponents. This follows from the explicit interpolation grid. -/
theorem direct_log_bound : LogBound := by
  intro H p b hp hb hcop hδ
  let L := rows p
  let J := halfColumns L (log b)
  let K := 2*J
  let R := L+J-1
  let B := radiusScale p H R L
  let v := log (b:ℝ)
  let D := (p:ℝ)*v-(H:ℝ)*log 2
  have horder : (H:ℝ)*log 2 ≤ p*log b := by linarith
  obtain ⟨hJ,hL,hR,hS,hB,hpar⟩ := parameters_for_sequence p H b hp hb horder
  change 0 < J at hJ
  change 0 < L at hL
  change 1 < R at hR
  change 2*L ≤ p at hS
  change 0 < B at hB
  have hp₀ : 0 < p := by omega
  have hpr : (0:ℝ) < p := by exact_mod_cast hp₀
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  have hv : 1 ≤ v := by
    have h := log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hb : (3:ℝ)≤b)
    dsimp [v]
    linarith [Real.log_three_gt_d9]
  have hδ₀ : 0 < D := hδ
  have horder' : ((H:ℝ)/p)*log 2 ≤ log b := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hpr).mpr (by linarith)
  obtain ⟨col,hdet⟩ := direct_minor (H := H) (p := p) (b := b) hJ hL hp₀
    (by omega) hcop hS
  have hBdef : B = (p:ℝ)*gridRadius R (2*L) ((H:ℝ)/p) := by
    dsimp only [B,radiusScale,gridRadius]
    push_cast
    field_simp
  have hbound := five_excludes_small b H p K L R col (by omega) hp₀ (by dsimp [K]; omega)
    hL (by omega) horder' hdet B hB hBdef hpar
  have hD : log b-((H:ℝ)/p)*log 2 = D/p := by
    dsimp only [D,v]
    field_simp
  have hscaled : |log b-((H:ℝ)/p)*log 2| * ((L:ℝ)/2)*(2*L) ≤ D := by
    rw [hD,abs_of_nonneg (div_nonneg hδ₀.le hpr.le)]
    have hsquare : (L:ℝ)^2 ≤ p := row_square (by exact_mod_cast hp)
    have hle := mul_le_mul_of_nonneg_left hsquare hδ₀.le
    apply (le_of_mul_le_mul_right (a := (p:ℝ)) _ hpr)
    field_simp
    linarith only [hsquare,hle]
  have hlog := log_lt_log (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<5) _) (hbound.trans_le hscaled)
  rw [log_rpow (by norm_num)] at hlog
  have hK : (K:ℝ) ≤ 6*(L:ℝ)*v+2 := (columns_bounds L (by linarith : 0≤v)).2
  have hn : ((K*L:ℕ):ℝ) = (K:ℝ)*L := by push_cast; rfl
  rw [hn] at hlog
  have hKL : (K:ℝ)*L*log 5 ≤ (6*(L:ℝ)^2+2*L)*v*1.62 := by
    calc
      (K:ℝ)*L*log 5 ≤ ((6*(L:ℝ)*v+2)*L)*1.62 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hK hLr.le) log_five_bounds.2.le
          (by linarith [log_five_bounds.1]) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hLr.le (sub_nonneg.mpr hv)]
  change -0.81*(6*(L:ℝ)^2+2*L)*v < log D
  linarith only [hlog,hKL]

end OeisA113258.Direct
end

section
/- Unconditional consequences of the direct determinant inequality for A113258. -/
namespace OeisA113258.Direct

/- The complete prime-exponent cutoff with no analytic premise. -/
theorem exponent_cutoff : AnalyticCutoff := analyticCutoff_of_logBound direct_log_bound

/- Every A113258 term from index 5 through index 100 is not a nontrivial integer power. -/
theorem no_perfect_power_through_100 {n b e : ℕ} (hn : 5 ≤ n) (h100 : n ≤ 100)
    (he : 2 ≤ e) : a n ≠ b^e := by
  intro h
  by_cases h8 : n ≤ 8
  · exact ne_power_five_to_eight hn h8 he h
  let p := e.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : e ≠ 1)
  have hd : p ∣ e := Nat.minFac_dvd e
  obtain ⟨j, hj⟩ := hd
  have hpow : a n = (b^j)^p := by rw [h,hj,← pow_mul,Nat.mul_comm p j]
  have h6 := (exponent_cutoff n p (b^j) (by omega) hp hpow).1
  exact no_perfect_power_through_100_of_small_factor hn h100 he hp ⟨j,hj⟩ h6 h

/- The only remaining input for the global negative answer is the finite certificate. -/
end OeisA113258.Direct
end

section
/- The sharper determinant window for terms of index above 100. -/
namespace OeisA113258.Direct
open Real

/- The fixed-grid endpoint contradiction used on 1300 ≤ p < 3000. -/
def FixedWindowEndpoint : Prop :=
  ∀ {N F p b : ℕ}, 1300 ≤ p → p < 3000 → 3 ≤ b → 1000 ≤ log (b:ℝ) → p.Coprime N →
    (0.96:ℝ)*N ≤ (N:ℝ)-4*F → 4*F ≤ N → (2:ℕ)^N < b^p → b^p < 2^N+2^(4*F) → False

/- For n ≥ 101 the moving-base logarithm exceeds 1000 in the unresolved window. -/
theorem cutoff_1300_of_endpoint (hcoarse : AnalyticCutoff) (hfixed : FixedWindowEndpoint)
    {n p b : ℕ} (hn : 101 ≤ n) (hp : p.Prime) (hab : a n = b^p) : p < 1300 := by
  obtain ⟨_,hlo3⟩ := hcoarse n p b (by omega) hp hab
  have hp3 := hlo3.resolve_right (by omega)
  by_contra! h1300
  have hnp := exponent_factors_ge_index (by omega : 4<n) hp (dvd_refl p) hp.two_le hab
  have hc : p.Coprime (n-1).factorial := hp.coprime_iff_not_dvd.mpr (by rw [hp.dvd_factorial]; omega)
  have hterm : FactorialSeries.term n = a n := by
    simp only [FactorialSeries.term, FactorialSeries.partialSum_eq, a]
  obtain ⟨hlo,hhi⟩ := FactorialSeries.gap_bounds (by omega : 9≤n)
  rw [hterm,hab] at hlo hhi
  have hN : 5000000 ≤ (n-1).factorial :=
    (by decide : 5000000 ≤ Nat.factorial 11).trans (Nat.factorial_le (by omega))
  have hb : 3 ≤ b := by
    by_contra! hsmall
    have hmono := Nat.pow_le_pow_left (show b ≤ 2 by omega) p
    have hexp := Nat.pow_le_pow_right (by decide : 0<2) (show p ≤ (n-1).factorial by omega)
    exact (not_lt_of_ge (hmono.trans hexp)) hlo
  have hfac : (n-1).factorial = (n-1)*(n-2).factorial := by
    rw [show n-1=n-2+1 by omega,Nat.factorial_succ]
  have hh : 100*(n-2).factorial ≤ (n-1).factorial := by
    rw [hfac]; exact Nat.mul_le_mul_right _ (by omega)
  have hF : 4*(n-2).factorial ≤ (n-1).factorial := by omega
  have hhR : 100*((n-2).factorial:ℝ) ≤ (n-1).factorial := by exact_mod_cast hh
  have hdelta := (discrepancy_of_gap hb hF hlo hhi).1
  have hpR : (p:ℝ) < 3000 := by exact_mod_cast hp3
  have hNR : (5000000:ℝ) ≤ (n-1).factorial := by exact_mod_cast hN
  have hlog : 1000 ≤ log (b:ℝ) := by
    by_contra! hl
    have hbl : 0 ≤ log (b:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤b))
    have hsm : (p:ℝ)*log b ≤ 3000*1000 := mul_le_mul hpR.le hl.le hbl (by norm_num)
    have hlg : (0.6:ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
    have hbig : (5000000:ℝ)*0.6 ≤ ((n-1).factorial:ℝ)*log 2 := mul_le_mul hNR hlg (by norm_num) (by positivity)
    linarith only [hsm,hbig,hdelta]
  exact hfixed h1300 hp3 hb hlog hc (by linarith only [hhR]) hF hlo hhi

/- Modular witnesses remaining after the first hundred indices and the fixed-grid bound. -/
def TailCoverage1300 : Prop :=
  ∀ n p : ℕ, 101 ≤ n → p.Prime → n ≤ p → p < 1300 →
    ∃ q : ℕ, q.Prime ∧ p ∣ q-1 ∧ (a n : ZMod q) ≠ 0 ∧ (a n : ZMod q)^((q-1)/p) ≠ 1

end OeisA113258.Direct
end

section
/- # The fixed 16-level grid at large integer base -/
open Real Finset LaurentTwoLog
namespace OeisA113258.Direct

/- Consequence of the fixed-grid parameter inequality. The logarithm of the
moving integer base is large enough to absorb the rounding in `K=2J`. -/
theorem fixed_log_of_parameters (H p b : ℕ) (hp : 1300 ≤ p) (hb : 3 ≤ b)
    (hv : 1000 ≤ log (b:ℝ)) (hcop : p.Coprime H)
    (hδ : 0 < (p:ℝ)*log b - H*log 2)
    (hpgrid :
      let L : ℕ := 16
      let J := halfColumns L (log b)
      let K := 2*J
      let R := L+J-1
      let B := radiusScale p H R L
      0<J ∧ 0<L ∧ 1<R ∧ 2*L ≤ p ∧ 0<B ∧
        (K:ℝ)*(7/8*(L:ℝ)-1)*log 5 >
          2*log ((K:ℝ)*L)+2+((K:ℝ)-1)*log B -
            2/(K:ℝ)*(∑ j ∈ range K, log (j.factorial:ℝ)) +
          (1/4-(K:ℝ)/(24*R))*L*((R:ℝ)*(6*log 2)+2*L*(6*log b))) :
    -1245*log b < log ((p:ℝ)*log b-H*log 2) := by
  let L : ℕ := 16
  let J := halfColumns L (log b)
  let K := 2*J
  let R := L+J-1
  let B := radiusScale p H R L
  let v := log (b:ℝ)
  let D := (p:ℝ)*v-(H:ℝ)*log 2
  obtain ⟨hJ,hL,hR,hS,hB,hpar⟩ := hpgrid
  change 0 < J at hJ
  change 0 < L at hL
  change 1 < R at hR
  change 2*L ≤ p at hS
  change 0 < B at hB
  have hp₀ : 0 < p := by omega
  have hpr : (0:ℝ) < p := by exact_mod_cast hp₀
  have hδ₀ : 0 < D := hδ
  have horder' : ((H:ℝ)/p)*log 2 ≤ log b := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hpr).mpr (by linarith)
  obtain ⟨col,hdet⟩ := direct_minor (H := H) (p := p) (b := b) hJ hL hp₀
    (by omega) hcop hS
  have hBdef : B = (p:ℝ)*gridRadius R (2*L) ((H:ℝ)/p) := by
    dsimp only [B,radiusScale,gridRadius]
    push_cast
    field_simp
  have hbound := five_excludes_small b H p K L R col (by omega) hp₀ (by dsimp [K]; omega)
    hL (by omega) horder' hdet B hB hBdef hpar
  have hD : log b-((H:ℝ)/p)*log 2 = D/p := by
    dsimp only [D,v]
    field_simp
  have hscaled : |log b-((H:ℝ)/p)*log 2| * ((L:ℝ)/2)*(2*L) ≤ D := by
    rw [hD,abs_of_nonneg (div_nonneg hδ₀.le hpr.le)]
    have hsquare : (L:ℝ)^2 ≤ p := by
      norm_num [L]
      exact_mod_cast (by omega : 256 ≤ p)
    have hle := mul_le_mul_of_nonneg_left hsquare hδ₀.le
    apply (le_of_mul_le_mul_right (a := (p:ℝ)) _ hpr)
    field_simp
    linarith only [hsquare,hle]
  have hlog := log_lt_log (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<5) _) (hbound.trans_le hscaled)
  rw [log_rpow (by norm_num)] at hlog
  have hv' : 1000 ≤ v := hv
  have hK : (K:ℝ) ≤ 96*v+2 := by
    have h := (columns_bounds L (by linarith only [hv'] : 0≤v)).2
    change (K:ℝ) ≤ 6*(16:ℝ)*v+2 at h
    linarith only [h]
  have hn : ((K*L:ℕ):ℝ) = (K:ℝ)*16 := by simp [L]
  rw [hn] at hlog
  have hKL : (K:ℝ)*16*log 5 ≤ 2490*v := by
    calc
      (K:ℝ)*16*log 5 ≤ ((96*v+2)*16)*1.62 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hK (by norm_num)) log_five_bounds.2.le
          (by linarith [log_five_bounds.1]) (by positivity)
      _ ≤ _ := by linarith only [hv']
  change -1245*v < log D
  linarith only [hlog,hKL]

end OeisA113258.Direct
end

section
/- A fixed 16-row grid excludes the entire high-exponent window once
the unknown base has logarithm at least 1000. -/
open Real Finset
namespace OeisA113258.Direct

private theorem DirectFixedParameters_fixed_inequality {p H v K R F B : ℝ}
    (hp : 1300 ≤ p) (hhi : p < 3000) (hv : 1000 ≤ v)
    (hK : 96*v ≤ K) (hR : 0<R) (hRK : R ≤ K/2+16)
    (hH : H*log 2 ≤ p*v) (hB : 0<B)
    (hBval : 2*B ≤ R*p + 32*H)
    (hfac : K*(K-1)*log K - 2*K*(K-1) ≤ 2*F) :
    K*(7/8*16-1)*log 5 >
      2*log (K*16)+2+(K-1)*log B-2/K*F+
      (1/4-K/(24*R))*16*(R*(6*log 2)+2*16*(6*v)) := by
  have hK0 : 0<K := by linarith
  have hp0 : 0<p := by linarith
  have hrmax : R ≤ 0.501*K := by linarith
  have hcor : 1/4-K/(24*R) ≤ 0.167 := by
    have hh : 0.083 ≤ K/(24*R) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hlog2 : log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have hsum : R*(6*log 2) + 2*16*(6*v) ≤ 4.105*K := by
    nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hlog2)]
  have harg : 0 ≤ 16*(R*(6*log 2)+2*16*(6*v)) := by
    have : 0 < log 2 := by linarith [Real.log_two_gt_d9]
    positivity
  have hg : (1/4-K/(24*R))*16*(R*(6*log 2)+2*16*(6*v)) ≤ 10.97*K := by
    have h := mul_le_mul_of_nonneg_right hcor harg
    nlinarith only [h,hsum,hK0]
  have hH' : H ≤ 1.5*p*v := by
    by_cases hh : 0 ≤ H
    · nlinarith [mul_nonneg hh (sub_nonneg.mpr (le_of_lt (by linarith [Real.log_two_gt_d9] : 2/3<log 2)))]
    · have hpos : 0 ≤ p*v := mul_nonneg hp0.le (by linarith)
      linarith
  have hB' : B ≤ 0.501*K*p := by
    nlinarith only [mul_le_mul_of_nonneg_right hrmax hp0.le,
      mul_le_mul_of_nonneg_right hK hp0.le,hH',hBval,mul_pos hK0 hp0]
  have hlogB : log B ≤ log K+log p-0.499 := by
    have hh := log_le_log hB hB'
    rw [log_mul (by positivity) hp0.ne', log_mul (by norm_num) hK0.ne'] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<0.501)]
  have hlogp : log p < 8.05 := by
    have hh := log_lt_log hp0 hhi
    have h3 := Real.log_lt_log (by norm_num : 0<(5:ℝ)^3) (by norm_num : (5:ℝ)^3<2^7)
    rw [log_pow,log_pow] at h3
    rw [show (3000:ℝ) = 3*(2*5)^3 by norm_num,log_mul (by norm_num) (by norm_num),
      log_pow,log_mul (by norm_num) (by norm_num)] at hh
    norm_num1 at h3 hh
    linarith [Real.log_three_lt_d9,Real.log_two_lt_d9]
  have hm : log 10000 < 10 := by
    rw [show (10000:ℝ) = (2*5)^4 by norm_num,log_pow, log_mul (by norm_num) (by norm_num)]
    norm_num1
    linarith [Real.log_two_lt_d9,log_five_bounds.2]
  have hr := Real.log_le_sub_one_of_pos (by linarith : 0<K/10000)
  rw [log_div hK0.ne' (by norm_num)] at hr
  have hOF : 2*log (K*16)+2 ≤ 0.02*K := by
    rw [log_mul hK0.ne' (by norm_num)]
    have h16 := log_le_log (by norm_num : (0:ℝ)<16) (by linarith : 16≤K)
    linarith
  have hFI : (K-1)*log K-2*(K-1) ≤ 2/K*F := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hK0).mpr (by linarith only [hfac])
  have ha : log B ≤ log K+7.551 := by linarith
  have hcoeff := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ K-1)
  have h5 := mul_lt_mul_of_pos_right log_five_bounds.1 hK0
  nlinarith only [h5,hOF,hcoeff,hFI,hg,hK0]

theorem parameters_full (p H b : ℕ) (hp : 1300 ≤ p) (hhi : p < 3000)
    (hv : 1000 ≤ log (b:ℝ)) (horder : (H:ℝ)*log 2 ≤ p*log b) :
    let L : ℕ := 16
    let J := halfColumns L (log b)
    let K := 2*J
    let R := L+J-1
    let B := radiusScale p H R L
    0<J ∧ 0<L ∧ 1<R ∧ 2*L ≤ p ∧ 0<B ∧
    (K:ℝ)*(7/8*(L:ℝ)-1)*log 5 >
      2*log ((K:ℝ)*L)+2+((K:ℝ)-1)*log B -
      2/(K:ℝ)*(∑ j ∈ range K, log (j.factorial:ℝ)) +
      (1/4-(K:ℝ)/(24*R))*L*((R:ℝ)*(6*log 2)+2*L*(6*log b)) := by
  intro L J K R B
  have hp' : (1300:ℝ) ≤ p := by exact_mod_cast hp
  have hhi' : (p:ℝ)<3000 := by exact_mod_cast hhi
  have hl : (L:ℝ)=16 := by norm_num [L]
  have hK' : 6*(L:ℝ)*log b ≤ K := (columns_bounds L (by linarith : 0≤log b)).1
  have hK : 96*log (b:ℝ) ≤ K := by linarith only [hK',hl, (congrArg (fun x : ℝ => 6*x*log b) hl)]
  have hc : (K:ℝ) = 2*(J:ℝ) := by dsimp [K]; push_cast; rfl
  have hj : 0<J := by exact_mod_cast (by linarith : (0:ℝ)<J)
  have hr : 1<R := by dsimp [R,L]; omega
  have hr' : (1:ℝ)<R := by exact_mod_cast hr
  have hRcast : (R:ℝ) = (L:ℝ)+J-1 := by
    dsimp [R]; rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hBpos : 0<B := by
    dsimp only [B,radiusScale]
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith)) (mul_nonneg (Nat.cast_nonneg _) (by linarith))) (by norm_num)
  refine ⟨hj,by decide,hr,by dsimp [L]; omega,hBpos,?_⟩
  have hf := Analysis.log_product_factorials_lower K (by dsimp [K]; omega)
  rw [Real.log_prod (fun j _ => by exact_mod_cast (Nat.factorial_pos j).ne')] at hf
  rw [hl]
  apply DirectFixedParameters_fixed_inequality (H := (H:ℝ)) hp' hhi' hv hK (by linarith) (by linarith) horder hBpos _ hf
  dsimp only [B,radiusScale]
  rw [hl]
  nlinarith [Nat.cast_nonneg (α:=ℝ) H]

end OeisA113258.Direct
end

section
open Real
namespace OeisA113258.Direct

/- The effective lower bound at fixed row height 16, for (1300 ≤ p < 3000)
and `log b ≥ 1000`. -/
theorem direct_fixed_log_bound (H p b : ℕ) (hp1300 : 1300 ≤ p) (hp3000 : p < 3000)
    (hb : 3 ≤ b) (hlog : 1000 ≤ Real.log (b:ℝ)) (hcop : p.Coprime H)
    (hpos : 0 < (p:ℝ)*Real.log b-H*Real.log 2) :
    -1245*Real.log b < Real.log ((p:ℝ)*Real.log b-H*Real.log 2) :=
  fixed_log_of_parameters H p b hp1300 hb hlog hcop hpos
    (parameters_full p H b hp1300 hp3000 hlog (by linarith))

/- The fixed-grid logarithm bound contradicts the gap inherited from two
successive factorial indices when at least 96 percent of the exponent remains. -/
theorem fixed_endpoint_contradiction {N F p b : ℕ} (hp1300 : 1300 ≤ p) (hp3000 : p < 3000)
    (hb : 3 ≤ b) (hlog : 1000 ≤ Real.log (b:ℝ)) (hcop : p.Coprime N)
    (hsize : 0.96*N ≤ (N:ℝ)-4*F)
    (hF : 4*F ≤ N) (hlo : (2:ℕ)^N < b^p) (hhi : b^p < 2^N+2^(4*F)) : False := by
  obtain ⟨hpos,hgap,hup⟩ := discrepancy_of_gap hb hF hlo hhi
  have hl := direct_fixed_log_bound N p b hp1300 hp3000 hb hlog hcop hpos
  have h2 : (0:ℝ) < log 2 := Real.log_pos (by norm_num)
  have h2b : log 2 ≤ log (b:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2≤b))
  have hbp : ((p:ℝ)-1)*log b ≤ (N:ℝ)*log 2 := by linarith only [hup,h2b]
  have hnum : 1245 < 0.96*((p:ℝ)-1) := by
    have h : (1300:ℝ) ≤ p := by exact_mod_cast hp1300
    linarith
  have hchain := calc
    1245*log b < (0.96*((p:ℝ)-1))*log b := mul_lt_mul_of_pos_right hnum (by linarith)
    _ = 0.96*(((p:ℝ)-1)*log b) := by ring
    _ ≤ 0.96*((N:ℝ)*log 2) := mul_le_mul_of_nonneg_left hbp (by norm_num)
    _ = (0.96*N)*log 2 := by ring
    _ ≤ ((N:ℝ)-4*F)*log 2 := mul_le_mul_of_nonneg_right hsize h2.le
  linarith only [hl,hgap,hchain]

end OeisA113258.Direct
end

section
namespace OeisA113258.Chain

open PackedCompute

/- A witness excludes the p-th power representation for term n. -/
def Witness (n p : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ p ∣ q-1 ∧ (seq n : ZMod q) ≠ 0 ∧
    (seq n : ZMod q)^((q-1)/p) ≠ 1

/- Correct recurrence state and proofs for all eligible rows through n. -/
end OeisA113258.Chain
end

section
namespace OeisA113258.Chain1300

open PackedCompute

abbrev Witness := Chain.Witness

/- Correct recurrence state and proofs for all eligible rows through n. -/
def Prefix (n m : ℕ) (last : State) : Prop :=
  state m n = last ∧
    ∀ k p : ℕ, 9 ≤ k → k ≤ n → p.Prime → k ≤ p → p < 6000 →
      (p < 1300 ∨ k ≤ 100) → Witness k p

/- The first hundred rows use the separately verified full-range witnesses.
The packed state is recomputed for the smaller modulus of the late checks. -/
theorem start {m : ℕ} {last : State} {rs : List ℕ}
    (hrun : checkpoint m last 0 (reduceState m (1, [])) rs = true)
    (hlen : rs.length = 100) : Prefix 100 m last := by
  have hst : reduceState m (1, []) = state m 0 := rfl
  rw [hst] at hrun
  obtain ⟨_,hend⟩ := checkpoint_sound hrun
  rw [Nat.zero_add, hlen] at hend
  refine ⟨hend, ?_⟩
  intro k p h9 h100 hp hkp h6 _
  exact Interval9To100.certificates_up_to_100 k p h9 h100 hp hkp h6

/- A segment may discard modulus factors once all its future checks are covered by the remainder. -/
theorem extend {n0 old newM : ℕ} {start last : State}
    {rs : List ℕ} {book : BookCheck.Book}
    (hpref : Prefix n0 old start) (hdiv : newM ∣ old)
    (hrun : checkpoint newM last n0 (reduceState newM start) rs = true)
    (hchecks : BookCheck.checked (n0+1) rs book = true)
    (hvalid : BookCheck.validBook newM book = true)
    (hcover : ∀ p : ℕ, p.Prime → max 9 (n0+1) ≤ p →
        p < (if n0 < 100 then 6000 else 1300) → p ∈ book.map Prod.fst) :
    Prefix (n0+rs.length) newM last := by
  obtain ⟨hst,hold⟩ := hpref
  rw [← hst, reduceState_correct hdiv] at hrun
  obtain ⟨hr, hlast⟩ := checkpoint_sound hrun
  refine ⟨hlast, ?_⟩
  intro k p h9 hlen hprime hkp h6 h3
  by_cases hprevious : k ≤ n0
  · exact hold k p h9 hprevious hprime hkp h6 h3
  · have hstart : n0+1 ≤ k := by omega
    have hend : k < (n0+1)+rs.length := by omega
    have hmax : max 9 (n0+1) ≤ p := by omega
    have hbound : p < (if n0 < 100 then 6000 else 1300) := by
      split <;> omega
    have hres : ∀ i : Fin rs.length, seq ((n0+1)+i.val) % newM = rs[i.val] := by
      intro i
      have h := replay_sound hr i
      have hh : rs[i] = rs[i.val] := by cases i; rfl
      rw [Nat.add_right_comm n0 1 i.val]
      exact h.trans hh
    exact BookCheck.witness_of_checked power_eq hchecks hvalid hres
      (hcover p hprime hmax hbound) hstart hend h9 hkp

/- Beyond row 1299 the analytic domain is empty since then n ≤ p < 1300. -/
theorem finish {m : ℕ} {s : State} (h : Prefix 1299 m s) :
    ∀ n p : ℕ, 9 ≤ n → p.Prime → n ≤ p → p < 6000 →
      (p < 1300 ∨ n ≤ 100) → Witness n p := by
  intro n p hn hp hnp h6 h3
  exact h.2 n p hn (by omega) hp hnp h6 h3

end OeisA113258.Chain1300
end

section
/- Unconditional sharper cutoff and the reduction to the remaining modular certificates. -/
namespace OeisA113258.Direct

/- Above index 100, every hypothetical prime exponent is below 1300. -/
theorem exponent_cutoff_1300 {n p b : ℕ} (hn : 101 ≤ n) (hp : p.Prime)
    (hab : a n = b^p) : p < 1300 :=
  cutoff_1300_of_endpoint exponent_cutoff (by intro N F p b; exact @fixed_endpoint_contradiction N F p b) hn hp hab

/- Every term from index 1300 onward is unconditionally free of nontrivial powers. -/
theorem no_perfect_power_of_tail1300 (hc : TailCoverage1300) :
    ¬ (∃ n > 4, ∃ b > 1, ∃ e > 1, a n = b^e) := by
  rintro ⟨n,hn,b,_,e,he,hab⟩
  by_cases hs : n ≤ 100
  · exact no_perfect_power_through_100 hn hs he hab
  let p := e.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : e ≠ 1)
  have hdiv : p ∣ e := Nat.minFac_dvd e
  have hnp := exponent_factors_ge_index hn hp hdiv he hab
  obtain ⟨j,hj⟩ := hdiv
  have hpow : a n = (b^j)^p := by rw [hab,hj,← pow_mul,Nat.mul_comm p j]
  have h101 : 101 ≤ n := by omega
  have h1300 := exponent_cutoff_1300 h101 hp hpow
  obtain ⟨q,hq,hd,hz,hw⟩ := hc n p h101 hp hnp h1300
  exact exclude_power_by_witness hq hd hz hw _ hpow

/- Kernel replay of the final packed numerical initial segment completes the exact upstream claim. -/
theorem no_perfect_power_of_prefix1300 {m : ℕ} {s : PackedCompute.State}
    (h : Chain1300.Prefix 1299 m s) : ¬ (∃ n > 4, ∃ b > 1, ∃ e > 1, a n = b ^ e) := by
  apply no_perfect_power_of_tail1300
  intro n p hn hp hnp hp13
  exact Chain1300.finish h n p (by omega) hp hnp (by omega) (Or.inl hp13)

end OeisA113258.Direct
end
