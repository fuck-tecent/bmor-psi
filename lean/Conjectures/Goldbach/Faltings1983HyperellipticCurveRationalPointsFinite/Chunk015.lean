import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk014

-- FaltActualLogHeight
section
open Matrix
namespace DotFaltAuxiliarySection
open scoped Matrix.Norms.Elementwise
theorem siegel_margin_log (N r δ T H : ℝ) (hN : 0 < N) (hr : 0 ≤ r)
    (hδ : 0 < δ) (hm : r ≤ (1-δ)*N) (hT : 0 < T) (hH : 1 ≤ H)
    (hSiegel : T ≤ H^(r/(N-r))) :
    Real.log T ≤ δ⁻¹ * Real.log H := by
  have hrN : r < N := by nlinarith [mul_pos hδ hN]
  have hpos : 0 < N-r := sub_pos.mpr hrN
  have hfrac : r/(N-r) ≤ δ⁻¹ := by
    rw [← one_div]
    apply (div_le_div_iff₀ hpos hδ).2
    have hm' := mul_le_mul_of_nonneg_right hrN.le hδ.le
    nlinarith
  have hlog := Real.log_le_log hT hSiegel
  rw [Real.log_rpow (zero_lt_one.trans_le hH)] at hlog
  exact hlog.trans (mul_le_mul_of_nonneg_right hfrac (Real.log_nonneg hH))
noncomputable def integerJetMatrixUniformHeight (d m J : ℕ) (c : ℤ) : ℚ :=
  (1+|(c:ℚ)|) * ((majorB c).eval (fixedJetRadius d c))^J *
    ((1+|(c:ℚ)|)*(3/2)) * (fixedJetRadius d c)⁻¹^m
theorem integerJetUniformHeight_ge_one (d m J : ℕ) (c : ℤ) :
    1 ≤ integerJetMatrixUniformHeight d m J c := by
  have hw : (1:ℚ) ≤ 1+|(c:ℚ)| := by linarith [abs_nonneg (c:ℚ)]
  have hB : (1:ℚ) ≤ (majorB c).eval (fixedJetRadius d c) := by
    rw [actualB_eval_at_fixed_radius]
    exact le_add_of_nonneg_right (by positivity)
  have hY : (1:ℚ) ≤ (1+|(c:ℚ)|)*(3/2) := by linarith
  have hR : (1:ℚ) ≤ (fixedJetRadius d c)⁻¹ := by
    unfold fixedJetRadius
    rw [one_div, inv_inv]
    have hd : (1:ℚ) ≤ (d:ℚ)+1 := by linarith [show (0:ℚ) ≤ d by positivity]
    nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hd)]
  unfold integerJetMatrixUniformHeight
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hw (one_le_pow₀ hB)) hY)
    (one_le_pow₀ hR)
theorem actualIntegerJetMatrix_norm_le_height {I : Type*} [Fintype I]
    (d m J : ℕ) (c : ℤ) (i e j f : I → ℕ)
    (hj : ∀ s, j s ≤ J) (he : ∀ s, e s ≤ 1) (hf : ∀ s, f s ≤ 1) :
    ‖actualIntegerJetMatrix d m c i e j f‖ ≤
      (integerJetMatrixUniformHeight d m J c : ℝ) := by
  have hH : (0:ℝ) ≤ (integerJetMatrixUniformHeight d m J c : ℝ) := by
    exact_mod_cast (zero_le_one.trans (integerJetUniformHeight_ge_one d m J c))
  apply (Matrix.norm_le_iff hH).2
  intro row s
  rw [Int.norm_eq_abs]
  have hq : |(actualIntegerJetMatrix d m c i e j f row s : ℚ)| ≤
      integerJetMatrixUniformHeight d m J c :=
    actualIntegerJetMatrix_height d m J c i e j f hj he hf row s
  simpa only [Rat.cast_abs, Rat.cast_intCast] using
    (Rat.cast_le.mpr hq : (↑(|(actualIntegerJetMatrix d m c i e j f row s : ℚ)|) : ℝ) ≤
      (integerJetMatrixUniformHeight d m J c : ℝ))
noncomputable def integerJetLogConstant (d : ℕ) (c : ℤ) : ℝ :=
  4 + 3*(1+|(c:ℝ)|) + (↑((majorB c).eval (fixedJetRadius d c)) : ℝ) +
    (((fixedJetRadius d c)⁻¹ : ℚ) : ℝ)
theorem integerJetUniform_log_le (d m J : ℕ) (c : ℤ) :
    Real.log (integerJetMatrixUniformHeight d m J c : ℝ) ≤
      integerJetLogConstant d c * ((J:ℝ)+m+1) := by
  let W : ℝ := 1+|(c:ℝ)|
  let B : ℝ := (↑((majorB c).eval (fixedJetRadius d c)) : ℝ)
  let R : ℝ := (((fixedJetRadius d c)⁻¹ : ℚ):ℝ)
  have hw : 0 < W := by dsimp [W]; positivity
  have hb : 0 < B := by
    dsimp [B]
    rw [actualB_eval_at_fixed_radius]
    positivity
  have hr : 0 < R := by
    change (0:ℝ) < (↑((fixedJetRadius d c)⁻¹ : ℚ) : ℝ)
    exact_mod_cast inv_pos.mpr (fixedJetRadius_pos d c)
  have hw' : 0 < W*(3/2) := by positivity
  have h : (integerJetMatrixUniformHeight d m J c : ℝ) =
      W * B^J * (W*(3/2)) * R^m := by
    simp [integerJetMatrixUniformHeight, W, B, R]
  rw [h, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hw'.ne', Real.log_mul hw.ne' (by positivity),
    Real.log_pow, Real.log_pow]
  have hJ : 0 ≤ (J:ℝ) := by positivity
  have hm : 0 ≤ (m:ℝ) := by positivity
  have h₁ := Real.log_le_sub_one_of_pos hw
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hb) hJ
  have h₃ := Real.log_le_sub_one_of_pos hw'
  have h₄ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) hm
  change _ ≤ (4+3*W+B+R)*((J:ℝ)+m+1)
  nlinarith [mul_nonneg hw.le hJ, mul_nonneg hw.le hm,
    mul_nonneg hb.le hm, mul_nonneg hr.le hJ]
theorem actual_siegel_vector_log_bound {I : Type*} [Fintype I]
    (d m J A : ℕ) (c : ℤ) (i e j f : I → ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hI : 0 < Fintype.card I)
    (hj : ∀ s, j s ≤ J) (he : ∀ s, e s ≤ 1) (hf : ∀ s, f s ≤ 1)
    (hcols : Fintype.card I ≤ (A+1)*(J+1))
    (t : I → ℤ) (ht : t ≠ 0)
    (hmargin : (equationRank (actualIntegerJetMatrix d m c i e j f) : ℝ) ≤
      (1-δ)*(Fintype.card I:ℝ))
    (hSiegel : ‖t‖ ≤ (Fintype.card I*max 1 ‖actualIntegerJetMatrix d m c i e j f‖) ^
      ((equationRank (actualIntegerJetMatrix d m c i e j f) : ℝ) /
        (Fintype.card I-equationRank (actualIntegerJetMatrix d m c i e j f)))) :
    Real.log ‖t‖ ≤ δ⁻¹ * ((A:ℝ)+J+integerJetLogConstant d c*((J:ℝ)+m+1)) := by
  let N : ℝ := Fintype.card I
  let M := actualIntegerJetMatrix d m c i e j f
  let H : ℝ := (integerJetMatrixUniformHeight d m J c : ℝ)
  have hn : 0 < N := by
    change (0:ℝ) < (Fintype.card I : ℝ)
    exact_mod_cast hI
  have hn1 : 1 ≤ N := by
    change (1:ℝ) ≤ (Fintype.card I : ℝ)
    exact_mod_cast (show 1 ≤ Fintype.card I by omega)
  have hH : 1 ≤ H := by
    change (1:ℝ) ≤ (integerJetMatrixUniformHeight d m J c : ℝ)
    exact_mod_cast integerJetUniformHeight_ge_one d m J c
  have hM : ‖M‖ ≤ H := actualIntegerJetMatrix_norm_le_height d m J c i e j f hj he hf
  have hmax : max 1 ‖M‖ ≤ H := max_le hH hM
  have hbase : 1 ≤ N*max 1 ‖M‖ :=
    one_le_mul_of_one_le_of_one_le hn1 (le_max_left _ _)
  have hlog := siegel_margin_log N (equationRank M) δ ‖t‖ _ hn
    (by positivity) hδ hmargin (norm_pos_iff.mpr ht) hbase hSiegel
  refine hlog.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le))
  have hlogN : Real.log N ≤ (A:ℝ)+J := by
    have hc : N ≤ ((A:ℝ)+1)*((J:ℝ)+1) := by
      change (Fintype.card I:ℝ) ≤ ((A:ℝ)+1)*((J:ℝ)+1)
      exact_mod_cast hcols
    have hh := Real.log_le_log hn hc
    rw [Real.log_mul (by positivity) (by positivity)] at hh
    linarith [Real.log_le_sub_one_of_pos (show 0 < (A:ℝ)+1 by positivity),
      Real.log_le_sub_one_of_pos (show 0 < (J:ℝ)+1 by positivity)]
  rw [Real.log_mul hn.ne' (by positivity)]
  have hlogM := Real.log_le_log (show 0 < max 1 ‖M‖ by positivity) hmax
  exact add_le_add hlogN (hlogM.trans (integerJetUniform_log_le d m J c))
theorem small_actual_integer_vector_log {I : Type*} [Fintype I]
    (g A B m : ℕ) (c : ℤ) (hc : c ≠ 0) (hg : 1 ≤ g)
    (hb : 2*g ≤ A+B+1) (i e j f : I → ℕ)
    (hA : ∀ s, 2*i s+(2*g+1)*e s ≤ A)
    (hB : ∀ s, 2*j s+(2*g+1)*f s ≤ B)
    (hj : ∀ s, j s ≤ B) (he : ∀ s, e s ≤ 1) (hf : ∀ s, f s ≤ 1)
    (hcols : Fintype.card I ≤ (A+1)*(B+1))
    (hI : 0 < Fintype.card I) (δ : ℝ) (hδ : 0 < δ)
    (hmargin : (((∑ k ∈ Finset.range m, (A+B+2*(g-1)*k+1-g)) : ℕ) : ℝ) ≤
      (1-δ)*(Fintype.card I:ℝ)) :
    let M := actualIntegerJetMatrix (2*g+1) m c i e j f
    ∃ t : I → ℤ, t ≠ 0 ∧ M *ᵥ t = 0 ∧
      Real.log ‖t‖ ≤ δ⁻¹*((A:ℝ)+B+
        integerJetLogConstant (2*g+1) c*((B:ℝ)+m+1)) := by
  intro M
  let L := ∑ k ∈ Finset.range m, (A+B+2*(g-1)*k+1-g)
  change (L:ℝ) ≤ (1-δ)*(Fintype.card I:ℝ) at hmargin
  have hbudget : L < Fintype.card I := by
    have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast hI
    have hh : (L:ℝ) < Fintype.card I := by nlinarith [mul_pos hδ hn]
    exact_mod_cast hh
  obtain ⟨hr,t,ht,htM,hS⟩ := small_actual_integer_vector
    g A B m c hc hg hb i e j f hA hB hbudget
  have hmr : (equationRank M : ℝ) ≤ (1-δ)*(Fintype.card I:ℝ) :=
    (show (equationRank M:ℝ) ≤ L by exact_mod_cast hr).trans hmargin
  exact ⟨t,ht,htM,actual_siegel_vector_log_bound (2*g+1) m B A c i e j f
    δ hδ hI hj he hf hcols t ht hmr hS⟩
end DotFaltAuxiliarySection
end

-- FaltSharperNumeratorHeight
section
open Matrix
namespace DotFaltAuxiliarySection
open scoped Matrix.Norms.Elementwise
theorem actual_siegel_vector_log_precise {I : Type*} [Fintype I]
    (d m J A : ℕ) (c : ℤ) (i e j f : I → ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hI : 0 < Fintype.card I)
    (hj : ∀ s, j s ≤ J) (he : ∀ s, e s ≤ 1) (hf : ∀ s, f s ≤ 1)
    (hcols : Fintype.card I ≤ (A+1)*(J+1))
    (t : I → ℤ) (ht : t ≠ 0)
    (hmargin : (equationRank (actualIntegerJetMatrix d m c i e j f) : ℝ) ≤
      (1-δ)*(Fintype.card I:ℝ))
    (hSiegel : ‖t‖ ≤ (Fintype.card I*max 1 ‖actualIntegerJetMatrix d m c i e j f‖) ^
      ((equationRank (actualIntegerJetMatrix d m c i e j f) : ℝ) /
        (Fintype.card I-equationRank (actualIntegerJetMatrix d m c i e j f)))) :
    Real.log ‖t‖ ≤ δ⁻¹ * (Real.log ((A:ℝ)+1) + Real.log ((J:ℝ)+1) +
      integerJetLogConstant d c*((J:ℝ)+m+1)) := by
  let N : ℝ := Fintype.card I
  let M := actualIntegerJetMatrix d m c i e j f
  let H : ℝ := (integerJetMatrixUniformHeight d m J c : ℝ)
  have hn : 0 < N := by
    change (0:ℝ) < (Fintype.card I:ℝ)
    exact_mod_cast hI
  have hn1 : 1 ≤ N := by
    change (1:ℝ) ≤ (Fintype.card I:ℝ)
    exact_mod_cast (show 1 ≤ Fintype.card I by omega)
  have hH : 1 ≤ H := by
    change (1:ℝ) ≤ (integerJetMatrixUniformHeight d m J c : ℝ)
    exact_mod_cast integerJetUniformHeight_ge_one d m J c
  have hM := actualIntegerJetMatrix_norm_le_height d m J c i e j f hj he hf
  have hmax : max 1 ‖M‖ ≤ H := max_le hH hM
  have hbase : 1 ≤ N*max 1 ‖M‖ :=
    one_le_mul_of_one_le_of_one_le hn1 (le_max_left _ _)
  have hlog := siegel_margin_log N (equationRank M) δ ‖t‖ _ hn
    (by positivity) hδ hmargin (norm_pos_iff.mpr ht) hbase hSiegel
  refine hlog.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le))
  have hlogN : Real.log N ≤ Real.log ((A:ℝ)+1)+Real.log ((J:ℝ)+1) := by
    have hc : N ≤ ((A:ℝ)+1)*((J:ℝ)+1) := by
      change (Fintype.card I:ℝ) ≤ ((A:ℝ)+1)*((J:ℝ)+1)
      exact_mod_cast hcols
    have hh := Real.log_le_log hn hc
    rwa [Real.log_mul (by positivity) (by positivity)] at hh
  rw [Real.log_mul hn.ne' (by positivity)]
  exact add_le_add hlogN
    ((Real.log_le_log (show 0 < max 1 ‖M‖ by positivity) hmax).trans
      (integerJetUniform_log_le d m J c))
theorem precise_log_bound_absorbs_degree_ratio (A J m d₁ : ℕ) (K C κ δ : ℝ)
    (hm : 1 ≤ m) (hK : 1 ≤ K) (hC : 0 ≤ C) (hκ : 0 < κ) (hδ : 0 < δ)
    (hA : (A:ℝ)+1 ≤ K*(m:ℝ)^2) (hJ : (J:ℝ)+1 ≤ K*(m:ℝ))
    (hgap : κ*(m:ℝ) ≤ δ*(d₁:ℝ)) :
    δ⁻¹*(Real.log ((A:ℝ)+1)+Real.log ((J:ℝ)+1)+C*((J:ℝ)+m+1)) ≤
      ((2*K+3+C*(K+1))/κ)*(d₁:ℝ) := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hK0 : 0 < K := by linarith
  have hKlog := Real.log_le_sub_one_of_pos hK0
  have hmlog := Real.log_le_sub_one_of_pos hm0
  have hlogA := Real.log_le_log (show 0 < (A:ℝ)+1 by positivity) hA
  rw [Real.log_mul hK0.ne' (by positivity), Real.log_pow] at hlogA
  have hlogJ := Real.log_le_log (show 0 < (J:ℝ)+1 by positivity) hJ
  rw [Real.log_mul hK0.ne' hm0.ne'] at hlogJ
  norm_num at hlogA
  have hKm : K ≤ K*(m:ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hm1 hK0.le
  have hAm : Real.log ((A:ℝ)+1) ≤ (K+2)*(m:ℝ) := by
    nlinarith [hKm]
  have hJm : Real.log ((J:ℝ)+1) ≤ (K+1)*(m:ℝ) := by
    nlinarith [hKm]
  have hhm : C*((J:ℝ)+m+1) ≤ C*((K+1)*(m:ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hC
    linarith
  have hsmall : (m:ℝ)/δ ≤ (d₁:ℝ)/κ := by
    apply (div_le_div_iff₀ hδ hκ).2
    rw [mul_comm (m:ℝ) κ, mul_comm (d₁:ℝ) δ]
    exact hgap
  have hcoef : 0 ≤ 2*K+3+C*(K+1) := by positivity
  calc
    _ ≤ δ⁻¹*((2*K+3+C*(K+1))*(m:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hδ.le)
      linarith
    _ = (2*K+3+C*(K+1))*((m:ℝ)/δ) := by rw [div_eq_mul_inv]; ring
    _ ≤ (2*K+3+C*(K+1))*((d₁:ℝ)/κ) := mul_le_mul_of_nonneg_left hsmall hcoef
    _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
end DotFaltAuxiliarySection
end

-- FaltChosenJetSharpHeight
section
namespace DotFaltAuxiliarySection
set_option maxHeartbeats 900000 in
theorem chosenJet_sharp_height_hypotheses (g u v q t n : ℕ)
    (hg : 1 ≤ g) (hu : 1 ≤ u) (hv : 1 ≤ v) (ht : 1 ≤ t) (htq : t < q)
    (hn : g ≤ n) (hsmall : v*q ≤ t*u) (hlarge : t*v ≤ g*u*q) :
    let d₁ := chosenJetFirst g u q n
    let d₂ := chosenJetSecond g v q n
    let m := chosenJetMultiplicity u v t n
    let A := d₁+m
    let B := d₂+m
    let δ := chosenJetDelta g u v q t
    let κ := (1-((t:ℝ)/q)^2)/4
    let K : ℝ := (g:ℝ)*q+g+3
    (1 ≤ m) ∧ (1 ≤ K) ∧ (0 < κ) ∧ (0 < δ) ∧
      ((A:ℝ)+1 ≤ K*(m:ℝ)^2) ∧ ((B:ℝ)+1 ≤ K*(m:ℝ)) ∧
      κ*(m:ℝ) ≤ δ*(d₁:ℝ) := by
  intro d₁ d₂ m A B δ κ K
  let D : ℝ := (g:ℝ)*(u:ℝ)^2*q*n
  let E : ℝ := (v:ℝ)^2*q*n
  have hn0 : 1 ≤ n := hg.trans hn
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have hq : 1 ≤ q := by omega
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hm : (m:ℝ) = (t:ℝ)*u*v*n := by
    simp [m, chosenJetMultiplicity]
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hDEm : E ≤ m ∧ (m:ℝ) ≤ D := by
    rw [hm]
    dsimp [D,E]
    have hl : (v:ℝ)*q ≤ (t:ℝ)*u := by exact_mod_cast hsmall
    have hh : (t:ℝ)*v ≤ (g:ℝ)*u*q := by exact_mod_cast hlarge
    constructor
    · have h := mul_le_mul_of_nonneg_right hl (show 0 ≤ (v:ℝ)*n by positivity)
      nlinarith
    · have h := mul_le_mul_of_nonneg_right hh (show 0 ≤ (u:ℝ)*n by positivity)
      nlinarith
  have hmn : 1 ≤ m := by
    dsimp [m, chosenJetMultiplicity]
    have : 0 < t*u*v*n := by positivity
    omega
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hmn
  have hm0 : (0:ℝ) < m := by linarith
  have h₁ : (d₁:ℝ) = D+(g:ℝ)-1 := by
    dsimp [d₁,chosenJetFirst,D]
    push_cast [Nat.cast_sub hg]
    ring
  have h₂ : (d₂:ℝ) = E+(g:ℝ)-1 := by
    dsimp [d₂,chosenJetSecond,E]
    push_cast [Nat.cast_sub hg]
    ring
  have htqr : (t:ℝ) < q := by exact_mod_cast htq
  have hratio : (t:ℝ)/q < 1 := (div_lt_iff₀ hq0).2 (by simpa using htqr)
  have hη : 0 < 1-((t:ℝ)/q)^2 := by
    have h := mul_self_lt_mul_self (show 0 ≤ (t:ℝ)/q by positivity) hratio
    nlinarith
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hδ : 0 < δ := chosenJetDelta_pos g u v q t hg hu hv htq
  have hproduct : (g:ℝ)*(m:ℝ)^2 = ((t:ℝ)/q)^2*(D*E) := by
    rw [hm]; dsimp [D,E]
    field_simp [hq0.ne']
  have hroot : (g:ℝ)*(m:ℝ)^2 ≤ D*E := by
    rw [hproduct]
    have := mul_le_mul_of_nonneg_right (show ((t:ℝ)/q)^2 ≤ 1 by linarith)
      (mul_nonneg hD.le hE.le)
    simpa only [one_mul] using this
  have hδeq : δ*((D+m)*(E+m)) = D*E-(g:ℝ)*(m:ℝ)^2 := by
    rw [hm]
    dsimp [δ,chosenJetDelta,D,E]
    have hden : 0 < ((g:ℝ)*(u:ℝ)^2*q+(t:ℝ)*u*v)*
        ((v:ℝ)^2*q+(t:ℝ)*u*v) := by positivity
    field_simp [hden.ne']
  have hgap : κ*(m:ℝ) ≤ δ*(d₁:ℝ) := by
    apply unbalanced_gap_lower D E m d₁ g (1-((t:ℝ)/q)^2) δ hD hm0
      hDEm.2 ⟨hE.le,hDEm.1⟩ (by linarith) hg' hη hδ _ hroot hδeq
    rw [hproduct]
    ring_nf
    exact le_rfl
  have hKu : (1:ℝ) ≤ K := by dsimp [K]; nlinarith [mul_nonneg (show (0:ℝ) ≤ g by positivity) (show (0:ℝ) ≤ q by positivity)]
  have hnSq : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith [mul_nonneg (show (0:ℝ) ≤ n by positivity) (sub_nonneg.mpr hn')]
  have huSq : (u:ℝ)^2 * n ≤ ((u:ℝ)*n)^2 := by
    have h := mul_le_mul_of_nonneg_left hnSq (sq_nonneg (u:ℝ))
    nlinarith
  have htv : (1:ℝ) ≤ (t:ℝ)*v := one_le_mul_of_one_le_of_one_le ht' hv'
  have hun : (u:ℝ)*n ≤ m := by
    calc
      _ = (1:ℝ)*((u:ℝ)*n) := (one_mul _).symm
      _ ≤ ((t:ℝ)*v)*((u:ℝ)*n) :=
        mul_le_mul_of_nonneg_right htv (by positivity)
      _ = _ := by rw [hm]; ring
  have hunSq : ((u:ℝ)*n)^2 ≤ (m:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hun _
  have hDsq : D ≤ (g:ℝ)*q*(m:ℝ)^2 := by
    have h := mul_le_mul_of_nonneg_left (huSq.trans hunSq)
      (show 0 ≤ (g:ℝ)*q by positivity)
    dsimp [D]; nlinarith
  have hmSq : (m:ℝ) ≤ (m:ℝ)^2 := by
    nlinarith [mul_nonneg hm0.le (sub_nonneg.mpr hm1)]
  have hgSq : (g:ℝ) ≤ (g:ℝ)*(m:ℝ)^2 := by
    have h := mul_le_mul_of_nonneg_left (hm1.trans hmSq) (show (0:ℝ) ≤ g by positivity)
    simpa only [mul_one] using h
  refine ⟨hmn,hKu,hκ,hδ,?_,?_,hgap⟩
  · dsimp only [A,K]
    push_cast
    rw [h₁]
    nlinarith [sq_nonneg (m:ℝ)]
  · dsimp only [B,K]
    push_cast
    rw [h₂]
    have hgM : (g:ℝ) ≤ (g:ℝ)*m := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hm1
        (show (0:ℝ) ≤ g by positivity)
    nlinarith [mul_nonneg (show 0 ≤ (g:ℝ)*q by positivity) hm0.le]
theorem chosenJet_sharp_height_absorbed (g u v q t n : ℕ)
    (hg : 1 ≤ g) (hu : 1 ≤ u) (hv : 1 ≤ v) (ht : 1 ≤ t) (htq : t < q)
    (hn : g ≤ n) (hsmall : v*q ≤ t*u) (hlarge : t*v ≤ g*u*q)
    (C : ℝ) (hC : 0 ≤ C) :
    let d₁ := chosenJetFirst g u q n
    let d₂ := chosenJetSecond g v q n
    let m := chosenJetMultiplicity u v t n
    let A := d₁+m
    let B := d₂+m
    let δ := chosenJetDelta g u v q t
    let κ := (1-((t:ℝ)/q)^2)/4
    let K : ℝ := (g:ℝ)*q+g+3
    δ⁻¹*(Real.log ((A:ℝ)+1)+Real.log ((B:ℝ)+1)+C*((B:ℝ)+m+1)) ≤
      ((2*K+3+C*(K+1))/κ)*(d₁:ℝ) := by
  intro d₁ d₂ m A B δ κ K
  obtain ⟨hm,hK,hκ,hδ,hA,hB,hgap⟩ :=
    chosenJet_sharp_height_hypotheses g u v q t n hg hu hv ht htq hn hsmall hlarge
  exact precise_log_bound_absorbs_degree_ratio A B m d₁ K C κ δ hm hK hC hκ hδ hA hB hgap
end DotFaltAuxiliarySection
end

-- FaltChosenWeightedVector
section
open Matrix
open scoped BigOperators
namespace DotFaltAuxiliarySection
open scoped Matrix.Norms.Elementwise
noncomputable def chosenJetVectorLogConstant (g q t : ℕ) (c : ℤ) : ℝ :=
  let K : ℝ := (g : ℝ)*q+g+3
  (2*K+3+integerJetLogConstant (2*g+1) c*(K+1))/((1-((t:ℝ)/q)^2)/4)
private theorem jetLogConstant_nonneg (d : ℕ) (c : ℤ) :
    0 ≤ integerJetLogConstant d c := by
  have hh : (1 : ℝ) ≤ (integerJetMatrixUniformHeight d 0 0 c : ℝ) := by
    exact_mod_cast integerJetUniformHeight_ge_one d 0 0 c
  have h := (Real.log_nonneg hh).trans (integerJetUniform_log_le d 0 0 c)
  simpa only [Nat.cast_zero, zero_add, mul_one] using h
theorem chosenJet_small_weighted_vector_log
    (g u v q t n : ℕ) (c : ℤ) (hc : c ≠ 0)
    (hg : 1 ≤ g) (hu : 1 ≤ u) (hv : 1 ≤ v) (ht : 1 ≤ t) (htq : t < q)
    (hn : g ≤ n) (hsmall : v*q ≤ t*u) (hlarge : t*v ≤ g*u*q) :
    let dL := chosenJetFirst g u q n
    let dS := chosenJetSecond g v q n
    let m := chosenJetMultiplicity u v t n
    let A := dL+m
    let B := dS+m
    ∃ w : NumeratorColumn g A B → ℤ, w ≠ 0 ∧
      weightedNumeratorMatrix g A B m c *ᵥ w = 0 ∧
      Real.log ‖w‖ ≤ chosenJetVectorLogConstant g q t c*(dL:ℝ) := by
  intro dL dS m A B
  let I := NumeratorColumn g A B
  let M := weightedNumeratorMatrix g A B m c
  let δ := chosenJetDelta g u v q t
  let L : ℕ := ∑ k ∈ Finset.range m, (A+B+2*(g-1)*k+1-g)
  have hq : 0 < q := by omega
  have hg0 : 0 < g := by omega
  have hu0 : 0 < u := by omega
  have hv0 : 0 < v := by omega
  have hlarge0 : 0 < g*u^2*q := by positivity
  have hsmall0 : 0 < v^2*q := by positivity
  have hnL := Nat.le_mul_of_pos_left n hlarge0
  have hnS := Nat.le_mul_of_pos_left n hsmall0
  have hA : 2*g ≤ A+1 := by dsimp [A,dL,chosenJetFirst]; omega
  have hB : 2*g ≤ B+1 := by dsimp [B,dS,chosenJetSecond]; omega
  have hcard : Fintype.card I = (A+1-g)*(B+1-g) :=
    numerator_column_count g A B hA hB
  have hI : 0 < Fintype.card I := by
    rw [hcard]
    exact Nat.mul_pos (by omega) (by omega)
  have hcols : Fintype.card I ≤ (A+1)*(B+1) := by
    rw [hcard]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hIreal : (0:ℝ) < Fintype.card I := by exact_mod_cast hI
  have hqmargin : 0 < δ ∧ (L:ℝ) ≤ (1-δ)*(Fintype.card I:ℝ) :=
    chosenJet_quantitative_margin g u v q t n hg hu hv htq hn
  have hgap : (0:ℝ) < ((dL:ℝ)+1-g)*((dS:ℝ)+1-g)-(g:ℝ)*(m:ℝ)^2 := by
    have hh := actual_jet_gap_exact_real g dL dS m hg hA hB
    change (Fintype.card I:ℝ)-(L:ℝ) = _ at hh
    rw [← hh]
    nlinarith [hqmargin.2, mul_pos hqmargin.1 hIreal]
  have hgapInt : (0:ℤ) < ((dL:ℤ)+1-g)*((dS:ℤ)+1-g)-(g:ℤ)*(m:ℤ)^2 := by
    exact_mod_cast hgap
  obtain ⟨w,hw,hwM,hwSiegel⟩ := small_weighted_numerator_vector
    g dL dS m c hc hg hA hB hgapInt
  have hrank : equationRank M ≤ L := by
    have hb : 2*g ≤ A+B+1 := by omega
    have hcdim := actual_int_jet_rank g A B m c hc hg hb
      leftXPow leftYPow rightXPow rightYPow (fun s : I => mono_weight s.1)
      (fun s : I => mono_weight s.2)
    have hnull := actualIntMatrix_rank_add_lowerKernel (2*g+1) m c
      (leftXPow : I → ℕ) leftYPow rightXPow rightYPow
    change equationRank M + _ = _ at hnull
    omega
  have hmr : (equationRank M:ℝ) ≤ (1-δ)*(Fintype.card I:ℝ) :=
    (show (equationRank M:ℝ) ≤ (L:ℝ) by exact_mod_cast hrank).trans hqmargin.2
  have hx : ∀ s : I, rightXPow s ≤ B := by
    intro s
    change monoXPow s.2 ≤ B
    have h := mono_weight s.2
    omega
  have hlog := actual_siegel_vector_log_precise (2*g+1) m B A c
    leftXPow leftYPow rightXPow rightYPow δ hqmargin.1 hI hx
    (fun s : I => monoYPow_le_one s.1) (fun s : I => monoYPow_le_one s.2)
    hcols w hw hmr hwSiegel
  have habsorb := chosenJet_sharp_height_absorbed g u v q t n hg hu hv ht htq hn
    hsmall hlarge (integerJetLogConstant (2*g+1) c) (jetLogConstant_nonneg _ _)
  exact ⟨w,hw,hwM,hlog.trans habsorb⟩
end DotFaltAuxiliarySection
end

-- FaltActualNumeratorNonzero
section
namespace DotFaltAuxiliarySection
open Polynomial
private theorem mono_data_injective {g b : ℕ} {a t : CurveMonomial g b}
    (hx : monoXPow a = monoXPow t) (hy : monoYPow a = monoYPow t) : a = t := by
  cases a with
  | inl a =>
    cases t with
    | inl t => exact congrArg Sum.inl (Fin.ext hx)
    | inr t => simp [monoYPow] at hy
  | inr a =>
    cases t with
    | inl t => simp [monoYPow] at hy
    | inr t => exact congrArg Sum.inr (Fin.ext hx)
noncomputable def columnXPowers {g A B : ℕ} (t : NumeratorColumn g A B) : Fin 2 →₀ ℕ :=
  Finsupp.single (1 : Fin 2) (monoXPow t.1) +
    Finsupp.single (0 : Fin 2) (monoXPow t.2)
private theorem column_eq_of_data {g A B : ℕ} {t u : NumeratorColumn g A B}
    (hx : columnXPowers t = columnXPowers u)
    (hy₁ : monoYPow t.1 = monoYPow u.1) (hy₂ : monoYPow t.2 = monoYPow u.2) :
    t = u := by
  have hx₁ := congrArg (fun e : Fin 2 →₀ ℕ => e 1) hx
  have hx₂ := congrArg (fun e : Fin 2 →₀ ℕ => e 0) hx
  exact Prod.ext
    (mono_data_injective (by simpa [columnXPowers,Finsupp.single_apply] using hx₁) hy₁)
    (mono_data_injective (by simpa [columnXPowers,Finsupp.single_apply] using hx₂) hy₂)
variable {K : Type*} [Field K]
noncomputable def numeratorComponent {g A B : ℕ}
    (α : NumeratorColumn g A B →₀ K) (a b : ℕ) : MvPolynomial (Fin 2) K :=
  ∑ t : NumeratorColumn g A B,
    if monoYPow t.1 = a ∧ monoYPow t.2 = b then
      MvPolynomial.monomial (columnXPowers t) (α t)
    else 0
theorem numeratorComponent_extract {g A B : ℕ} (α : NumeratorColumn g A B →₀ K)
    (t : NumeratorColumn g A B) :
    (numeratorComponent α (monoYPow t.1) (monoYPow t.2)).coeff (columnXPowers t) = α t := by
  classical
  rw [numeratorComponent,MvPolynomial.coeff_sum,Finset.sum_eq_single t]
  · simp [MvPolynomial.coeff_monomial]
  · intro u hu hut
    by_cases hp : monoYPow u.1 = monoYPow t.1 ∧ monoYPow u.2 = monoYPow t.2
    · have hm : columnXPowers u ≠ columnXPowers t := fun hm =>
        hut (column_eq_of_data hm hp.1 hp.2)
      simp [hp,MvPolynomial.coeff_monomial,hm]
    · simp [hp]
  · simp
theorem numeratorComponent_nonzero {g A B : ℕ}
    (α : NumeratorColumn g A B →₀ K) (hα : α ≠ 0) :
    numeratorComponent α 0 0 ≠ 0 ∨ numeratorComponent α 1 0 ≠ 0 ∨
      numeratorComponent α 0 1 ≠ 0 ∨ numeratorComponent α 1 1 ≠ 0 := by
  classical
  have ht : ∃ t, α t ≠ 0 := by
    by_contra! h
    exact hα (Finsupp.ext h)
  obtain ⟨⟨i,j⟩, ht⟩ := ht
  have he := numeratorComponent_extract α (i,j)
  have hn : numeratorComponent α (monoYPow i) (monoYPow j) ≠ 0 := by
    intro h
    rw [h,MvPolynomial.coeff_zero] at he
    exact ht he.symm
  cases i <;> cases j <;> simp only [monoYPow] at hn
  · exact Or.inl hn
  · exact Or.inr (Or.inr (Or.inl hn))
  · exact Or.inr (Or.inl hn)
  · exact Or.inr (Or.inr (Or.inr hn))
noncomputable def innerRational : MvPolynomial (Fin 1) K →+* RatFunc K :=
  (algebraMap K[X] (RatFunc K)).comp
    (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingHom
theorem innerRational_injective : Function.Injective (innerRational (K := K)) := by
  intro p q h
  apply (MvPolynomial.uniqueAlgEquiv K (Fin 1)).injective
  apply RatFunc.algebraMap_injective K
  exact h
noncomputable def productRational : MvPolynomial (Fin 2) K →+* RatFunc (RatFunc K) :=
  (algebraMap (RatFunc K)[X] (RatFunc (RatFunc K))).comp
    ((Polynomial.mapRingHom (innerRational (K := K))).comp
      (MvPolynomial.finSuccEquiv K 1).toRingHom)
theorem productRational_injective : Function.Injective (productRational (K := K)) := by
  intro p q h
  apply (MvPolynomial.finSuccEquiv K 1).injective
  apply Polynomial.map_injective (innerRational (K := K)) innerRational_injective
  apply RatFunc.algebraMap_injective (RatFunc K)
  exact h
noncomputable def productCurveLeft (g : ℕ) (c : K) : RatFunc (RatFunc K) :=
  RatFunc.C (RatFunc.X^(2*g+1)+RatFunc.C c)
noncomputable def productCurveRight (g : ℕ) (c : K) : RatFunc (RatFunc K) :=
  RatFunc.X^(2*g+1)+RatFunc.C (RatFunc.C c)
abbrev ProductCurveFirstExtension (g : ℕ) (c : K) :=
  QuadraticAlgebra (RatFunc (RatFunc K)) (productCurveLeft g c) 0
abbrev ProductCurveGenericRing (g : ℕ) (c : K) :=
  QuadraticAlgebra (ProductCurveFirstExtension g c)
    (algebraMap _ _ (productCurveRight g c)) 0
noncomputable def actualProductNumerator {g A B : ℕ} (c : K)
    (α : NumeratorColumn g A B →₀ K) : ProductCurveGenericRing g c :=
  ⟨⟨productRational (numeratorComponent α 0 0), productRational (numeratorComponent α 1 0)⟩,
    ⟨productRational (numeratorComponent α 0 1), productRational (numeratorComponent α 1 1)⟩⟩
theorem actualProductNumerator_norm_nonzero [CharZero K] {g A B : ℕ} (c : K)
    (α : NumeratorColumn g A B →₀ K) (hα : α ≠ 0) :
    Algebra.norm (RatFunc (RatFunc K)) (actualProductNumerator c α) ≠ 0 := by
  have h (i j : ℕ) (hij : numeratorComponent α i j ≠ 0) :
      productRational (numeratorComponent α i j) ≠ (0 : RatFunc (RatFunc K)) := by
    intro hzero
    exact hij (productRational_injective (hzero.trans (map_zero _).symm))
  have hn := numeratorComponent_nonzero α hα
  have ha : productRational (numeratorComponent α 0 0) ≠ (0 : RatFunc (RatFunc K)) ∨
      productRational (numeratorComponent α 1 0) ≠ 0 ∨
      productRational (numeratorComponent α 0 1) ≠ 0 ∨
      productRational (numeratorComponent α 1 1) ≠ 0 :=
    hn.elim (fun h0 => Or.inl (h 0 0 h0)) fun ht =>
      Or.inr (ht.elim (fun h1 => Or.inl (h 1 0 h1)) fun ht' =>
        Or.inr (ht'.elim (fun h2 => Or.inl (h 0 1 h2)) fun h3 =>
          Or.inr (h 1 1 h3)))
  unfold actualProductNumerator
  rw [DotFaltProductNorm.algebra_norm_formula]
  exact DotFaltProductNorm.hyperelliptic_product_norm_nonzero g c _ _ _ _ ha
end DotFaltAuxiliarySection
end

-- FaltActualQuarticDiagonalFactor
section
namespace DotFaltAuxiliarySection
open Polynomial DotFaltInfinityField DotFaltActualInfinityJet
def quarticPolynomialNorm {R : Type*} [CommRing R] (f h A B C₀ E : R) : R :=
  (A^2+B^2*f-h*(C₀^2+E^2*f))^2-4*f*(A*B-h*C₀*E)^2
theorem quartic_dvd_from_opposite_branches {R : Type*} [CommRing R]
    (t y z A B C₀ E : R) (m : ℕ)
    (h₁ : t^m ∣ A+B*y+C₀*z+E*y*z)
    (h₂ : t^m ∣ A-B*y-C₀*z+E*y*z) :
    t^(2*m) ∣ quarticPolynomialNorm (y^2) (z^2) A B C₀ E := by
  have hp : quarticPolynomialNorm (y^2) (z^2) A B C₀ E =
      ((A+B*y+C₀*z+E*y*z)*(A-B*y-C₀*z+E*y*z)) *
      ((A+B*y-C₀*z-E*y*z)*(A-B*y+C₀*z-E*y*z)) := by
    unfold quarticPolynomialNorm
    ring
  rw [hp,show 2*m = m+m by omega,pow_add]
  exact (mul_dvd_mul h₁ h₂).trans (dvd_mul_right _ _)
theorem reflect_diagonal_factor {S F : Type*} [CommRing S] [Field F]
    (f : S →+* F) (hf : Function.Injective f) (P : S[X])
    (x : S) (a : F) (ha : a ≠ 0) (n : ℕ)
    (h : (X:F[X])^n ∣ (P.map f).comp (C a*X+C (f x))) :
    (X-C x)^n ∣ P := by
  letI := invertibleOfNonzero ha
  have hh := (Polynomial.dvd_comp_C_mul_X_add_C_iff (X^n) (P.map f) a (f x)).mp h
  rw [pow_comp,X_comp,mul_pow] at hh
  have hdiv : (X-C (f x))^n ∣ P.map f :=
    (dvd_mul_left _ _).trans hh
  apply (Polynomial.map_dvd_map f hf ((monic_X_sub_C x).pow n)).mp
  simpa only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hdiv
theorem reflect_diagonal_factor_of_series {S F : Type*} [CommRing S] [Field F]
    (f : S →+* F) (hf : Function.Injective f) (P : S[X])
    (x : S) (a : F) (ha : a ≠ 0) (n : ℕ)
    (h : (PowerSeries.X:PowerSeries F)^n ∣
      (((P.map f).comp (C a*X+C (f x)) : F[X]) : PowerSeries F)) :
    (X-C x)^n ∣ P := by
  apply reflect_diagonal_factor f hf P x a ha n
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  simpa only [Polynomial.coeff_coe] using (PowerSeries.X_pow_dvd_iff.mp h) i hi
theorem scaled_affine_sign {F : Type*} [Field F] [CharZero F]
    (d : ℕ) (x y : F) :
    scaledAffineX x (-y) = scaledAffineX x y ∧
    scaledAffineY d x (-y) = -(scaledAffineY d x y) := by
  have hx : scaledAffineX x (-y) = scaledAffineX x y := by simp [scaledAffineX,neg_sq]
  have ha : scaledAffineArgument d x (-y) = scaledAffineArgument d x y := by
    rw [scaledAffineArgument,scaledAffineArgument,hx]
  exact ⟨hx,by simp [scaledAffineY,ha,map_neg]⟩
theorem actual_other_opposite_branch {I : Type*}
    (g m : ℕ) (c : ℚ) (i j r s : I → ℕ)
    (α : actualLowerKernels (2*g+1) m c i j r s m) :
    let x₁ := (curveU g c)⁻¹
    let y₁ := curveY g c
    PowerSeries.X^m ∣ (∑ b ∈ α.val.support,
      PowerSeries.C (curveScalars g c (C (α.val b))) *
      (PowerSeries.C x₁)^(i b) * (PowerSeries.C (-y₁))^(j b) *
      (scaledAffineX x₁ y₁)^(r b) * (-(scaledAffineY (2*g+1) x₁ y₁))^(s b)) := by
  intro x₁ y₁
  let d := 2*g+1
  let x := rationalJetX d c
  let y := rationalJetY d c
  let a := fun b => (⟨C (α.val b),0⟩ : ReducedAffine g c)
  let f := (affineToInfinityField g c).comp
    ((starRingAut : RingAut (ReducedAffine g c)).toRingHom)
  have hx : f x = x₁ := by
    change affineToInfinityField g c (star x) = _
    have hs : star x = x := by apply QuadraticAlgebra.ext <;> simp [x,rationalJetX]
    rw [hs]
    exact affineToInfinityField_X g c
  have hy : f y = -y₁ := by
    change affineToInfinityField g c (star y) = _
    have hs : star y = -y := by apply QuadraticAlgebra.ext <;> simp [y,rationalJetY]
    rw [hs,map_neg]
    exact congrArg Neg.neg (affineToInfinityField_Y g c)
  have ha (b : I) : f (a b) = curveScalars g c (C (α.val b)) := by
    change affineToInfinityField g c (star (a b)) = _
    have hs : star (a b) = a b := by apply QuadraticAlgebra.ext <;> simp [a]
    rw [hs]
    exact affineToInfinityField_C g c _
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro n hn
  let N := finiteAffineNumerator d m x y α.val.support a i j r s
  have h := (mem_actualLowerKernels_iff d m c i j r s m α.val).mp α.property n hn
  rw [actualJetRow_eq_finite_coeff] at h
  have hz : N.coeff n = 0 := by
    apply QuadraticAlgebra.ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have he := finiteAffineNumerator_coeff_map f d m n x y hn.le α.val.support a i j r s
  change f (N.coeff n) = _ at he
  rw [hz,map_zero] at he
  obtain ⟨hX,hY⟩ := scaled_affine_sign d x₁ y₁
  simpa only [hx,hy,ha,hX,hY] using he.symm
end DotFaltAuxiliarySection
end

-- FaltActualQuarticExactFactor
section
namespace DotFaltAuxiliarySection
open scoped BigOperators
private theorem inverseAEval_on_X {K : Type*} [Field K] :
    (DotFaltInfinityField.inverseAEval (K := K)) (Polynomial.X : Polynomial K) = (RatFunc.X : RatFunc K)⁻¹ := by
  unfold DotFaltInfinityField.inverseAEval
  exact Polynomial.aeval_X _
open Polynomial DotFaltInfinityField DotFaltActualInfinityJet
noncomputable def nestedColumnPolynomial : MvPolynomial (Fin 2) ℚ →+* ℚ[X][X] :=
  (Polynomial.mapRingHom (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingHom).comp
    (MvPolynomial.finSuccEquiv ℚ 1).toRingHom
theorem nestedColumnPolynomial_X₂ :
    nestedColumnPolynomial (MvPolynomial.X (0:Fin 2)) = X := by
  simp [nestedColumnPolynomial,MvPolynomial.finSuccEquiv_X_zero]
theorem nestedColumnPolynomial_X₁ :
    nestedColumnPolynomial (MvPolynomial.X (1:Fin 2)) = C (X : ℚ[X]) := by
  rw [show (1 : Fin 2) = (0 : Fin 1).succ by decide]
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X (Fin.succ (0 : Fin 1)))) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  congr 1
  simp [MvPolynomial.uniqueAlgEquiv_apply]
theorem nestedColumnPolynomial_C (a : ℚ) :
    nestedColumnPolynomial (MvPolynomial.C a) = C (C a : ℚ[X]) := by
  simp [nestedColumnPolynomial,MvPolynomial.finSuccEquiv_apply,
    MvPolynomial.uniqueAlgEquiv_apply]
private theorem nested_monomial_eval {F : Type*} [Field F] (f : ℚ[X] →+* F)
    (V : PowerSeries F) {g A B : ℕ} (t : NumeratorColumn g A B) (a : ℚ) :
    (Polynomial.eval₂RingHom (PowerSeries.C.comp f) V)
      (nestedColumnPolynomial (MvPolynomial.monomial (columnXPowers t) a)) =
      PowerSeries.C (f (C a)) * (PowerSeries.C (f X))^(monoXPow t.1) * V^(monoXPow t.2) := by
  have h0 : MvPolynomial.monomial (Finsupp.single (0:Fin 2) (monoXPow t.2)) a =
      MvPolynomial.X (0:Fin 2) ^ (monoXPow t.2) * MvPolynomial.C a := by
    simpa only [add_zero,MvPolynomial.monomial_zero'] using
      (MvPolynomial.monomial_single_add (n := (0:Fin 2)) (e := monoXPow t.2)
        (s := (0 : Fin 2 →₀ ℕ)) (a := a))
  rw [columnXPowers,MvPolynomial.monomial_single_add,h0]
  simp only [map_mul,map_pow,nestedColumnPolynomial_X₁,nestedColumnPolynomial_X₂,
    nestedColumnPolynomial_C]
  simp only [map_mul,map_pow,Polynomial.coe_eval₂RingHom,eval₂_C,eval₂_X,
    RingHom.comp_apply]
  ring
theorem nested_components_eval {F : Type*} [Field F] (f : ℚ[X] →+* F)
    (V y z : PowerSeries F) {g A B : ℕ} (α : NumeratorColumn g A B →₀ ℚ) :
    let e := (Polynomial.eval₂RingHom (PowerSeries.C.comp f) V).comp nestedColumnPolynomial
    e (numeratorComponent α 0 0)+e (numeratorComponent α 1 0)*y+
    e (numeratorComponent α 0 1)*z+e (numeratorComponent α 1 1)*y*z =
      ∑ t ∈ α.support, PowerSeries.C (f (C (α t))) *
        (PowerSeries.C (f X))^(monoXPow t.1)*y^(monoYPow t.1)*
        V^(monoXPow t.2)*z^(monoYPow t.2) := by
  classical
  intro e
  let terms := fun t : NumeratorColumn g A B =>
    PowerSeries.C (f (C (α t))) * (PowerSeries.C (f X))^(monoXPow t.1) *
      y^(monoYPow t.1)*V^(monoXPow t.2)*z^(monoYPow t.2)
  change _ = (∑ t ∈ α.support, terms t)
  have hsum : (∑ t ∈ α.support, terms t) = ∑ t, terms t := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t ht hnt
    simp [terms,Finsupp.notMem_support_iff.mp hnt]
  rw [hsum]
  simp only [numeratorComponent,map_sum,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rcases t with ⟨a,b⟩
  cases a <;> cases b <;>
    simp only [monoYPow,zero_ne_one,one_ne_zero,and_true,and_false,false_and,if_true,if_false,
      map_zero,zero_mul,add_zero,zero_add,e,RingHom.comp_apply,nested_monomial_eval,
      terms,pow_zero,pow_one,mul_one] <;> ring
noncomputable def actualQuarticPolynomial (g A B : ℕ) (c : ℚ)
    (α : NumeratorColumn g A B →₀ ℚ) : ℚ[X][X] :=
  quarticPolynomialNorm (C ((X:ℚ[X])^(2*g+1)+C c)) (X^(2*g+1)+C (C c))
    (nestedColumnPolynomial (numeratorComponent α 0 0))
    (nestedColumnPolynomial (numeratorComponent α 1 0))
    (nestedColumnPolynomial (numeratorComponent α 0 1))
    (nestedColumnPolynomial (numeratorComponent α 1 1))
theorem actual_quartic_has_doubled_diagonal_factor (g A B m : ℕ) (c : ℚ)
    (α : actualLowerKernels (2*g+1) m c
      (fun t : NumeratorColumn g A B => monoXPow t.1)
      (fun t => monoYPow t.1) (fun t => monoXPow t.2) (fun t => monoYPow t.2) m) :
    (X-C (X : ℚ[X]))^(2*m) ∣ actualQuarticPolynomial g A B c α.val := by
  let x := (curveU g c)⁻¹
  let y := curveY g c
  let a := 4*y^2
  let F := CurveField g c
  let f : ℚ[X] →+* F := (algebraMap (RatFunc ℚ) F).comp inverseAEval
  have hf : Function.Injective f :=
    fun _ _ h => inverseAEval_injective ((algebraMap (RatFunc ℚ) (CurveField g c)).injective h)
  have hx : f (X : ℚ[X]) = x := by
    change algebraMap (RatFunc ℚ) F (inverseAEval X) = _
    rw [inverseAEval_on_X (K := ℚ), map_inv₀]
    rfl
  have hc (b : ℚ) : f (C b) = curveScalars g c (C b) := by
    have hh : f.comp (Polynomial.C : ℚ →+* ℚ[X]) =
        (curveScalars g c).comp Polynomial.C := Subsingleton.elim _ _
    exact DFunLike.congr_fun hh b
  have ha : a ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (curveY_ne_zero g c))
  let V := scaledAffineX x y
  let Y := scaledAffineY (2*g+1) x y
  let ev := Polynomial.eval₂RingHom (PowerSeries.C.comp f) V
  let e := ev.comp nestedColumnPolynomial
  have hY : Y^2 = V^(2*g+1)+PowerSeries.C (f (C c)) := by
    rw [hc]
    exact scaledAffineY_curve _ _ _ _ (by rw [curveScalars_C]; exact curveY_sq g c)
  have hy : (PowerSeries.C y)^2 = PowerSeries.C (f ((X:ℚ[X])^(2*g+1)+C c)) := by
    rw [←map_pow,map_add,map_pow f X,hx,hc,curveScalars_C]
    exact congrArg PowerSeries.C (curveY_sq g c)
  have hpos := nested_components_eval f V (PowerSeries.C y) Y α.val
  have hneg := nested_components_eval f V (-(PowerSeries.C y)) (-Y) α.val
  have h₁ : PowerSeries.X^m ∣
      e (numeratorComponent α.val 0 0)+e (numeratorComponent α.val 1 0)*PowerSeries.C y+
      e (numeratorComponent α.val 0 1)*Y+e (numeratorComponent α.val 1 1)*PowerSeries.C y*Y := by
    rw [hpos]
    simpa only [hx,hc,V,Y,x,y,actualAffineNumeratorAtReciprocalField] using
      actualLowerKernels_exact_vanishing g m c
        (fun t : NumeratorColumn g A B => monoXPow t.1) (fun t => monoYPow t.1)
        (fun t => monoXPow t.2) (fun t => monoYPow t.2) α
  have h₂ : PowerSeries.X^m ∣
      e (numeratorComponent α.val 0 0)-e (numeratorComponent α.val 1 0)*PowerSeries.C y-
      e (numeratorComponent α.val 0 1)*Y+e (numeratorComponent α.val 1 1)*PowerSeries.C y*Y := by
    have h := actual_other_opposite_branch g m c
      (fun t : NumeratorColumn g A B => monoXPow t.1) (fun t => monoYPow t.1)
      (fun t => monoXPow t.2) (fun t => monoYPow t.2) α
    dsimp only at h
    have he :
        e (numeratorComponent α.val 0 0)-e (numeratorComponent α.val 1 0)*PowerSeries.C y-
        e (numeratorComponent α.val 0 1)*Y+e (numeratorComponent α.val 1 1)*PowerSeries.C y*Y =
        e (numeratorComponent α.val 0 0)+e (numeratorComponent α.val 1 0)*(-(PowerSeries.C y))+
        e (numeratorComponent α.val 0 1)*(-Y)+e (numeratorComponent α.val 1 1)*(-(PowerSeries.C y))*(-Y) := by ring
    rw [he,hneg]
    simpa only [hx,hc,V,Y,x,y,map_neg] using h
  have hprod := quartic_dvd_from_opposite_branches PowerSeries.X (PowerSeries.C y) Y
    (e (numeratorComponent α.val 0 0)) (e (numeratorComponent α.val 1 0))
    (e (numeratorComponent α.val 0 1)) (e (numeratorComponent α.val 1 1)) m h₁ h₂
  apply reflect_diagonal_factor_of_series f hf _ (X:ℚ[X]) a ha
  change (PowerSeries.X:PowerSeries F)^(2*m) ∣
    (((actualQuarticPolynomial g A B c α.val).map f).comp (C a*X+C (f X)) : F[X])
  have hEval (P : ℚ[X][X]) :
      ((((P.map f).comp (C a*X+C (f X)) : F[X])) : PowerSeries F) = ev P := by
    rw [← Polynomial.eval₂_C_X_eq_coe,Polynomial.eval₂_comp,
      Polynomial.eval₂_map]
    have harg : (C a * X + C (f X) : F[X]).eval₂ PowerSeries.C PowerSeries.X = V := by
      rw [eval₂_add,eval₂_mul,eval₂_C,eval₂_C,eval₂_X,hx]
      exact add_comm _ _
    rw [harg]
    rfl
  rw [hEval]
  rw [hy,hY] at hprod
  simpa only [actualQuarticPolynomial,quarticPolynomialNorm,e,RingHom.comp_apply,
    map_add,map_sub,map_mul,map_pow,map_ofNat,ev,Polynomial.coe_eval₂RingHom,
    eval₂_C,eval₂_add,eval₂_pow,eval₂_X] using hprod
end DotFaltAuxiliarySection
end

-- FaltActualQuarticIntegralFactor
section
namespace DotFaltAuxiliarySection
open Polynomial
noncomputable def nestedIntegral : MvPolynomial (Fin 2) ℤ ≃+* ℤ[X][X] :=
  (MvPolynomial.finSuccEquiv ℤ 1).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingEquiv)
private theorem nestedIntegral_X₂ :
    nestedIntegral (MvPolynomial.X (0:Fin 2)) = X := by
  simp [nestedIntegral,MvPolynomial.finSuccEquiv_X_zero]
private theorem nestedIntegral_X₁ :
    nestedIntegral (MvPolynomial.X (1:Fin 2)) = C (X : ℤ[X]) := by
  rw [show (1 : Fin 2) = (0 : Fin 1).succ by decide]
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv ℤ 1 (MvPolynomial.X (Fin.succ (0 : Fin 1)))) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  congr 1
  simp [MvPolynomial.uniqueAlgEquiv_apply]
private theorem nestedIntegral_C (a : ℤ) :
    nestedIntegral (MvPolynomial.C a) = C (C a : ℤ[X]) := by
  simp [nestedIntegral,MvPolynomial.finSuccEquiv_apply,MvPolynomial.uniqueAlgEquiv_apply]
noncomputable def integerInnerCast : ℤ[X] →+* ℚ[X] :=
  Polynomial.mapRingHom (Int.castRingHom ℚ)
theorem integerInnerCast_injective : Function.Injective integerInnerCast :=
  Polynomial.map_injective (Int.castRingHom ℚ) (fun _ _ h => Int.cast_injective h)
theorem nestedIntegral_map (P : MvPolynomial (Fin 2) ℤ) :
    (nestedIntegral P).map integerInnerCast =
      nestedColumnPolynomial (MvPolynomial.map (Int.castRingHom ℚ) P) := by
  let f := (Polynomial.mapRingHom integerInnerCast).comp nestedIntegral.toRingHom
  let g := nestedColumnPolynomial.comp (MvPolynomial.map (Int.castRingHom ℚ))
  change f P = g P
  have hfg : f = g := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [f,g,nestedIntegral_C,nestedColumnPolynomial_C,integerInnerCast]
    · intro i
      fin_cases i
      · simp [f,g,nestedIntegral_X₂,nestedColumnPolynomial_X₂]
      · simp [f,g,nestedIntegral_X₁,nestedColumnPolynomial_X₁,integerInnerCast]
  rw [hfg]
theorem reflect_integral_nested_diagonal (n : ℕ) (P : ℤ[X][X])
    (h : (X-C (X : ℚ[X]))^n ∣ P.map integerInnerCast) :
    (X-C (X : ℤ[X]))^n ∣ P := by
  apply (Polynomial.map_dvd_map integerInnerCast integerInnerCast_injective
    ((monic_X_sub_C (X : ℤ[X])).pow n)).mp
  simpa [integerInnerCast] using h
theorem reflect_integral_bivariate_diagonal (n : ℕ) (P : MvPolynomial (Fin 2) ℤ)
    (h : (X-C (X : ℚ[X]))^n ∣
      nestedColumnPolynomial (MvPolynomial.map (Int.castRingHom ℚ) P)) :
    (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2))^n ∣ P := by
  rw [← nestedIntegral_map] at h
  obtain ⟨Q,hQ⟩ := reflect_integral_nested_diagonal n (nestedIntegral P) h
  have hδ : nestedIntegral
      ((MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2))^n) =
      (X-C (X : ℤ[X]))^n := by
    simp only [map_pow,map_sub,nestedIntegral_X₂,nestedIntegral_X₁]
  refine ⟨nestedIntegral.symm Q,nestedIntegral.injective ?_⟩
  simpa only [map_mul,hδ,nestedIntegral.apply_symm_apply] using hQ
end DotFaltAuxiliarySection
end

-- FaltTrimNormHeight
section
namespace DotFaltNormHeight
open MvPolynomial BigOperators
open DotFaltNormDegree
noncomputable def len {ι R : Type*} [CommSemiring R] [Norm R]
    (u : MvPolynomial ι R) : ℝ := ∑ m ∈ u.support, ‖u.coeff m‖
section
variable {ι R : Type*} [SeminormedCommRing R]
theorem len_nonneg (u : MvPolynomial ι R) : 0 ≤ len u :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _
private theorem len_eq_sum_of_subset {u : MvPolynomial ι R} {t : Finset (ι →₀ ℕ)}
    (h : u.support ⊆ t) : len u = ∑ m ∈ t, ‖u.coeff m‖ :=
  Finset.sum_subset h fun m _ hm => by simp [notMem_support_iff.1 hm]
theorem len_add (a b : MvPolynomial ι R) : len (a+b) ≤ len a+len b := by
  classical
  rw [len_eq_sum_of_subset (support_add (p := a) (q := b)),
    len_eq_sum_of_subset (Finset.subset_union_left : a.support ⊆ a.support ∪ b.support),
    len_eq_sum_of_subset (Finset.subset_union_right : b.support ⊆ a.support ∪ b.support),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact norm_add_le _ _
theorem len_sub (a b : MvPolynomial ι R) : len (a-b) ≤ len a+len b := by
  simpa [sub_eq_add_neg, len, support_neg] using len_add a (-b)
private theorem len_sum {α : Type*} (s : Finset α) (f : α → MvPolynomial ι R) :
    len (∑ i ∈ s, f i) ≤ ∑ i ∈ s, len (f i) :=
  Finset.le_sum_of_subadditive len (by simp [len]) len_add s f
private theorem len_monomial (s : ι →₀ ℕ) (c : R) : len (monomial s c) ≤ ‖c‖ := by
  classical
  simp [len_eq_sum_of_subset support_monomial_subset]
theorem len_mul (a b : MvPolynomial ι R) : len (a*b) ≤ len a*len b := by
  classical
  have hab : len a*len b =
      ∑ x ∈ a.support, ∑ y ∈ b.support, ‖a.coeff x‖*‖b.coeff y‖ := by
    rw [len, len, Finset.sum_mul_sum]
  rw [hab]
  conv_lhs => rw [a.as_sum, b.as_sum, Finset.sum_mul_sum]
  refine (len_sum _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (len_sum _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [monomial_mul_monomial]
  exact (len_monomial _ _).trans (norm_mul_le _ _)
theorem len_mul_le {a b : MvPolynomial ι R} {A B : ℝ} (ha : len a ≤ A) (hb : len b ≤ B) :
    len (a*b) ≤ A*B :=
  (len_mul a b).trans (mul_le_mul ha hb (len_nonneg b) ((len_nonneg a).trans ha))
theorem len_sq_le {a : MvPolynomial ι R} {A : ℝ} (ha : len a ≤ A) :
    len (a^2) ≤ A^2 := by simpa only [pow_two] using len_mul_le ha ha
theorem norm_coeff_le_len (p : MvPolynomial ι R) (i : ι →₀ ℕ) :
    ‖p.coeff i‖ ≤ len p := by
  classical
  by_cases hi : i ∈ p.support
  · exact Finset.single_le_sum (fun _ _ => norm_nonneg _) hi
  · simpa [notMem_support_iff.1 hi] using len_nonneg p
theorem quartic_length [NormOneClass R] (f h A B C E : MvPolynomial ι R)
    {M : ℝ} (hA : len A ≤ M) (hB : len B ≤ M) (hC : len C ≤ M) (hE : len E ≤ M) :
    len (quartic f h A B C E) ≤ 2*(1+len f)^2*(1+len h)^2*M^4 := by
  let F := len f
  let H := len h
  have hF : 0 ≤ F := len_nonneg f
  have hH : 0 ≤ H := len_nonneg h
  have h4 : len (4 : MvPolynomial ι R) ≤ 4 := by
    rw [show (4 : MvPolynomial ι R) = MvPolynomial.C (4 : R) from
      (map_natCast (MvPolynomial.C : R →+* MvPolynomial ι R) 4).symm, C_apply]
    exact (len_monomial _ _).trans ((Nat.norm_cast_le 4).trans (by simp))
  have top : len (A^2+B^2*f) ≤ (1+F)*M^2 := by
    have hh := (len_add (A^2) (B^2*f)).trans
      (add_le_add (len_sq_le hA) (len_mul_le (len_sq_le hB) (le_refl F)))
    nlinarith only [hh]
  have bot : len (C^2+E^2*f) ≤ (1+F)*M^2 := by
    have hh := (len_add (C^2) (E^2*f)).trans
      (add_le_add (len_sq_le hC) (len_mul_le (len_sq_le hE) (le_refl F)))
    nlinarith only [hh]
  have part1 : len (A^2+B^2*f-h*(C^2+E^2*f)) ≤ (1+F)*(1+H)*M^2 := by
    have hh := (len_sub (A^2+B^2*f) (h*(C^2+E^2*f))).trans
      (add_le_add top (len_mul_le (le_refl H) bot))
    nlinarith only [hh]
  have part2 : len (A*B-h*C*E) ≤ (1+H)*M^2 := by
    rw [mul_assoc h C E]
    have hh := (len_sub (A*B) (h*(C*E))).trans
      (add_le_add (len_mul_le hA hB) (len_mul_le (le_refl H) (len_mul_le hC hE)))
    nlinarith only [hh]
  have sqF : 4*F ≤ (1+F)^2 := by nlinarith [sq_nonneg (F-1)]
  have term2 : len (4*f*(A*B-h*C*E)^2) ≤ (1+F)^2*((1+H)*M^2)^2 :=
    (len_mul_le (len_mul_le h4 (le_refl F)) (len_sq_le part2)).trans
      (mul_le_mul_of_nonneg_right sqF (sq_nonneg _))
  unfold quartic
  have hh := (len_sub _ _).trans (add_le_add (len_sq_le part1) term2)
  nlinarith only [hh]
end
theorem quartic_log_length {ι R : Type*} [SeminormedCommRing R] [NormOneClass R]
    (f h A B C E : MvPolynomial ι R) {M : ℝ} (hM : 0 < M)
    (hn : 0 < len (quartic f h A B C E))
    (hA : len A ≤ M) (hB : len B ≤ M) (hC : len C ≤ M) (hE : len E ≤ M) :
    Real.log (len (quartic f h A B C E)) ≤
      Real.log 2 + 2*Real.log (1+len f) + 2*Real.log (1+len h) + 4*Real.log M := by
  have hf : 0 < 1+len f := by linarith [len_nonneg f]
  have hh : 0 < 1+len h := by linarith [len_nonneg h]
  have hc := Real.log_le_log hn (quartic_length f h A B C E hA hB hC hE)
  rw [Real.log_mul (show (2*(1+len f)^2*(1+len h)^2:ℝ) ≠ 0 by positivity) (pow_ne_zero 4 hM.ne'),
    Real.log_mul (show (2*(1+len f)^2:ℝ) ≠ 0 by positivity) (pow_ne_zero 2 hh.ne'),
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (pow_ne_zero 2 hf.ne'), Real.log_pow, Real.log_pow,
    Real.log_pow] at hc
  simpa using hc
end DotFaltNormHeight
end

-- FaltTrimRothProjectiveHeight
section
namespace DotFaltRothProjectiveHeight
open NumberField MvPolynomial DotFaltNormHeight DotFaltNormDegree
theorem mulHeight_integral_tuple_le {ι : Type*} (x : ι → ℤ)
    (hx : (fun i => (x i : ℚ)) ≠ 0) {M : ℝ}
    (hM : ∀ i, |(x i : ℝ)| ≤ M) :
    Height.mulHeight (fun i => (x i : ℚ)) ≤ M := by
  have : Nonempty ι := (Function.ne_iff.mp hx).nonempty
  let t : FinitePlace ℚ → ℝ := fun v => ⨆ i, v (x i : ℚ)
  have ht (v : FinitePlace ℚ) : 0 ≤ t v ∧ t v ≤ 1 := by
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    refine ⟨Real.iSup_nonneg (fun i => apply_nonneg v (x i : ℚ)), ciSup_le fun i => ?_⟩
    exact hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v) (n := x i)
  have hp : (∏ᶠ v, t v) ≤ 1 := by
    have hz : 0 ≤ (∏ᶠ v, t v) ∧ (∏ᶠ v, t v) ≤ 1 := by
      apply finprod_induction (fun z : ℝ => 0 ≤ z ∧ z ≤ 1)
      · simp
      · intro a b ha hb
        exact ⟨mul_nonneg ha.1 hb.1, by simpa using mul_le_mul ha.2 hb.2 hb.1 zero_le_one⟩
      · exact ht
    exact hz.2
  rw [NumberField.mulHeight_eq hx]
  simp only [Rat.infinitePlace_apply, Rat.cast_abs, Rat.cast_intCast]
  have ha : 0 ≤ (⨆ i, |(x i : ℝ)|) := Real.iSup_nonneg fun _ => abs_nonneg _
  have hab : (⨆ i, |(x i : ℝ)|) ≤ M := ciSup_le hM
  have he : (∏ v : InfinitePlace ℚ, (⨆ i, |(x i : ℝ)|) ^ v.mult) =
      ⨆ i, |(x i : ℝ)| := by simp
  rw [he]
  exact (mul_le_of_le_one_right ha hp).trans hab
theorem finsuppLogHeight_map_le {ι : Type*} (p : MvPolynomial ι ℤ)
    (hp : MvPolynomial.map (Int.castRingHom ℚ) p ≠ 0) :
    (AddMonoidAlgebra.coeff (MvPolynomial.map (Int.castRingHom ℚ) p)).logHeight ≤
      Real.log (len p) := by
  let c := AddMonoidAlgebra.coeff (MvPolynomial.map (Int.castRingHom ℚ) p)
  have hc : c ≠ 0 := by simpa [c] using hp
  let x : (ι →₀ ℕ) → ℤ := fun i => p.coeff i
  have he (i : ι →₀ ℕ) : c i = (x i : ℚ) := by
    change (MvPolynomial.map (Int.castRingHom ℚ) p).coeff i = (p.coeff i : ℚ)
    rw [MvPolynomial.coeff_map]
    rfl
  have hx : (fun i => (x i : ℚ)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hc
    apply Function.ne_iff.mpr
    exact ⟨i, by simpa [← he i] using hi⟩
  have hM (i : ι →₀ ℕ) : |(x i : ℝ)| ≤ len p := by
    rw [← Int.norm_eq_abs]
    exact norm_coeff_le_len p i
  have hm := mulHeight_integral_tuple_le x hx hM
  change Real.log (Height.mulHeight (fun i => c i)) ≤ _
  simp_rw [he]
  have hc' : (fun i : c.support => c i) ≠ 0 := by
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hc
    have hci : c i ≠ 0 := by simpa using hi
    exact Function.ne_iff.mpr ⟨⟨i,Finsupp.mem_support_iff.mpr hci⟩, hci⟩
  have hce : (fun i => c i) ≠ 0 := by
    intro H
    apply hx
    simpa only [he] using H
  have H (v : AbsoluteValue ℚ ℝ) :
      (⨆ i, v (c i)) = (⨆ i : c.support, v (c i)) := by
    have : Nonempty c.support := (Function.ne_iff.mp hc').nonempty
    have : Nonempty (ι →₀ ℕ) := (Function.ne_iff.mp hce).nonempty
    have hle (i : ι →₀ ℕ) : v (c i) ≤ ⨆ i : c.support, v (c i) := by
      by_cases hi : i ∈ c.support
      · exact le_ciSup (f := fun j : c.support => v (c j)) (Set.finite_range _).bddAbove ⟨i,hi⟩
      · rw [Finsupp.notMem_support_iff.mp hi, map_zero]
        exact Real.iSup_nonneg_of_nonnegHomClass v _
    exact le_antisymm (ciSup_le hle)
      (ciSup_le fun i => le_ciSup (f := fun i => v (c i))
        ⟨_, Set.forall_mem_range.2 hle⟩ i.1)
  have hsame : Height.mulHeight (fun i => c i) = Height.mulHeight (fun i : c.support => c i) := by
    rw [Height.mulHeight_eq hce, Height.mulHeight_eq hc']
    simp only [H]
  have hpos : 0 < Height.mulHeight (fun i => (x i : ℚ)) := by
    simpa only [he] using (hsame.symm ▸ Height.mulHeight_pos (fun i : c.support => c i))
  exact Real.log_le_log hpos hm
theorem cleared_norm_logHeight_le {ι : Type*} (f h A B C E : MvPolynomial ι ℤ)
    {M : ℝ} (hM : 0 < M) (hA : len A ≤ M) (hB : len B ≤ M)
    (hC : len C ≤ M) (hE : len E ≤ M)
    (hnz : MvPolynomial.map (Int.castRingHom ℚ) (quartic f h A B C E) ≠ 0) :
    (AddMonoidAlgebra.coeff (MvPolynomial.map (Int.castRingHom ℚ) (quartic f h A B C E))).logHeight ≤
      Real.log 2 + 2*Real.log (1+len f) + 2*Real.log (1+len h) + 4*Real.log M := by
  have hp : quartic f h A B C E ≠ 0 := by
    intro he
    apply hnz
    rw [he, map_zero]
  obtain ⟨i, hi⟩ := MvPolynomial.ne_zero_iff.mp hp
  have hpos := (norm_pos_iff.mpr hi).trans_le (norm_coeff_le_len _ i)
  exact (finsuppLogHeight_map_le _ hnz).trans
    (quartic_log_length f h A B C E hM hpos hA hB hC hE)
end DotFaltRothProjectiveHeight
end
