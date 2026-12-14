import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PrincipalAngular
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.RayGeneratorTransfer
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ClassPrimeTheorem

/- 据 gfhdhytghd 的 Siegel2.lean（提交 6e2fb3b1，源自 zc635 的 QGold5Siegel2，Apache-2.0）
   改写。直接对理想上的实特征展开，并以任意数域的 Dedekind ζ 函数处理主项。 -/

namespace MaynardHeckeBoundary

open NumberField CMGold Complex MeasureTheory Filter Finset
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {ξ η : Ideal (𝓞 K) →*₀ ℂ}

omit [NumberField K] in
theorem RealTwist.im_zero (hξ : RealTwist ξ) (J : Ideal (𝓞 K)) : (ξ J).im = 0 := by
  rcases hξ.values J with h|h|h <;> simp [h]

omit [NumberField K] in
private theorem real_local_nonneg (hξ : RealTwist ξ) (J : Ideal (𝓞 K)) :
    0 ≤ (1+ξ J).re ∧ (1+ξ J).im = 0 := by
  rcases hξ.values J with h|h|h <;> simp [h]

private def logCoefficients (f : Ideal (𝓞 K) → ℂ) (n : ℕ) : ℂ :=
  if n ≤ 1 then 0 else
    (∑ J ∈ idealLayer K n, (vm J:ℂ)*f J)/(Real.log (n:ℝ):ℂ)

private theorem log_add (f g : Ideal (𝓞 K) → ℂ) :
    logCoefficients (f+g) = logCoefficients f + logCoefficients g := by
  funext n
  simp only [logCoefficients,Pi.add_apply,mul_add,sum_add_distrib,add_div]
  split <;> simp

private theorem log_nonneg {f : Ideal (𝓞 K) → ℂ}
    (hf : ∀ J, J ≠ 0 → 0 ≤ (f J).re ∧ (f J).im = 0) (n : ℕ) :
    0 ≤ (logCoefficients f n).re ∧ (logCoefficients f n).im = 0 := by
  unfold logCoefficients
  split
  · simp
  rename_i hn
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [div_eq_mul_inv,← Complex.ofReal_inv,mul_comm,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    Complex.re_sum,Complex.im_sum]
  constructor
  · apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro J hJ
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (vm_nonneg J) (hf J (mem_idealLayer.mp hJ).1).1
  · rw [sum_eq_zero,mul_zero]
    intro J hJ
    rw [Complex.im_ofReal_mul,(hf J (mem_idealLayer.mp hJ).1).2,mul_zero]

private theorem log_abscissa {b : ℕ → ℂ} (hb : ∀ s : ℂ, 1 < s.re → LSeriesSummable b s) :
    LSeries.abscissaOfAbsConv b < (2:ℝ) := by
  have h := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (x:=1) (f:=b) (fun _ hx => hb _ hx)
  exact h.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))

private theorem exp_real_single (hξ : RealTwist ξ) (s : ℂ) (hs : 1 < s.re) :
    dedekindZeta K s * qLFunction ξ s =
      Complex.exp (LSeries (qLogCoeff (idealOne K) + qLogCoeff ξ) s) := by
  have h₀ := norm_idealOne_le_one (K:=K)
  rw [← LSeries_qRepCount_eq_dedekindZeta K s, ← qDirCoeff_idealOne K,
    qLFunction_eq_LSeries hξ.norm_bound hs,LSeries_qDirCoeff_eq_exp_qLogCoeff h₀ hs,
    LSeries_qDirCoeff_eq_exp_qLogCoeff hξ.norm_bound hs,← Complex.exp_add,
    LSeries_add (LSeriesSummable_qLogCoeff h₀ hs) (LSeriesSummable_qLogCoeff hξ.norm_bound hs)]

theorem real_single_logs (hξ : RealTwist ξ) :
    ∃ b : ℕ → ℂ,
      (∀ s : ℂ, 1 < s.re → dedekindZeta K s * qLFunction ξ s = Complex.exp (LSeries b s)) ∧
      (∀ n, 0 ≤ (b n).re ∧ (b n).im = 0) ∧ LSeries.abscissaOfAbsConv b < (2:ℝ) := by
  refine ⟨qLogCoeff (idealOne K) + qLogCoeff ξ,exp_real_single hξ,?_,?_⟩
  · intro n
    change 0 ≤ ((logCoefficients (idealOne K) + logCoefficients ξ) n).re ∧
      ((logCoefficients (idealOne K) + logCoefficients ξ) n).im = 0
    rw [←log_add]
    apply log_nonneg
    intro J hJ
    rw [Pi.add_apply,idealOne_apply hJ]
    exact real_local_nonneg hξ J
  · exact log_abscissa (fun _ hs =>
      (LSeriesSummable_qLogCoeff norm_idealOne_le_one hs).add
        (LSeriesSummable_qLogCoeff hξ.norm_bound hs))

theorem real_product_logs (hξ : RealTwist ξ) (hη : RealTwist η) :
    ∃ b : ℕ → ℂ,
      (∀ s : ℂ, 1 < s.re →
        dedekindZeta K s * (qLFunction ξ s * qLFunction η s * qLFunction (ξ*η) s) =
          Complex.exp (LSeries b s)) ∧
      (∀ n, 0 ≤ (b n).re ∧ (b n).im = 0) ∧ LSeries.abscissaOfAbsConv b < (2:ℝ) := by
  have hp := hξ.mul hη
  let a := qLogCoeff (idealOne K) + qLogCoeff ξ
  have ha (s : ℂ) (hs : 1<s.re) : LSeriesSummable a s :=
    (LSeriesSummable_qLogCoeff norm_idealOne_le_one hs).add (LSeriesSummable_qLogCoeff hξ.norm_bound hs)
  refine ⟨a + qLogCoeff η + qLogCoeff (ξ*η),?_,?_,?_⟩
  · intro s hs
    have hb := LSeriesSummable_qLogCoeff hη.norm_bound hs
    have hc := LSeriesSummable_qLogCoeff hp.norm_bound hs
    rw [←mul_assoc,←mul_assoc,exp_real_single hξ s hs,
      qLFunction_eq_LSeries hη.norm_bound hs,qLFunction_eq_LSeries hp.norm_bound hs,
      LSeries_qDirCoeff_eq_exp_qLogCoeff hη.norm_bound hs,
      LSeries_qDirCoeff_eq_exp_qLogCoeff hp.norm_bound hs,←Complex.exp_add,←Complex.exp_add,
      LSeries_add ((ha s hs).add hb) hc,LSeries_add (ha s hs) hb]
  · intro n
    let b := logCoefficients (idealOne K) + logCoefficients ξ + logCoefficients η +
      logCoefficients (ξ*η)
    change 0 ≤ (b n).re ∧ (b n).im = 0
    unfold b
    rw [←log_add,←log_add,←log_add]
    apply log_nonneg
    intro J hJ
    simp only [Pi.add_apply,idealOne_apply hJ]
    have he : 1 + ξ J + η J + (ξ*η) J = (1+ξ J)*(1+η J) := by
      change 1 + ξ J + η J + ξ J*η J = _
      ring
    obtain ⟨hx,hx'⟩ := real_local_nonneg hξ J
    obtain ⟨hy,hy'⟩ := real_local_nonneg hη J
    rw [he,Complex.mul_re,Complex.mul_im,hx',hy',zero_mul,mul_zero,zero_mul,sub_zero,add_zero]
    exact ⟨mul_nonneg hx hy,rfl⟩
  · exact log_abscissa (fun s hs => ((ha s hs).add (LSeriesSummable_qLogCoeff hη.norm_bound hs)).add
      (LSeriesSummable_qLogCoeff hp.norm_bound hs))

theorem real_axis_im_zero (hξ : RealTwist ξ) {δ D : ℝ}
    (hδ : 0 < δ) (hu : δ ≤ 1/2) (hD : 1 ≤ D) (hb : DirBound ξ δ D)
    (x : ℝ) (hx : 1-δ < x) : (qLFunction ξ (x:ℂ)).im = 0 := by
  have hi := qTail_integrable hδ hu hD hb zero_lt_one (s:=(x:ℂ)) hx
  have htail : (qTail ξ 1 (x:ℂ)).im = 0 := by
    change RCLike.im (∫ t in Set.Ioi (1:ℝ), qDirSum ξ ⌊t⌋₊ * (t:ℂ)^(-((x:ℂ)+1))) = 0
    rw [←integral_im hi]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : ((t:ℂ)^(-((x:ℂ)+1))).im = 0 := by
      rw [show -((x:ℂ)+1) = ((-(x+1):ℝ):ℂ) by push_cast; ring,
        ←Complex.ofReal_cpow (zero_lt_one.trans ht).le,Complex.ofReal_im]
    have hsum : (qDirSum ξ ⌊t⌋₊).im = 0 := by
      rw [qDirSum,Complex.im_sum]
      exact Finset.sum_eq_zero (fun J _ => hξ.im_zero J)
    change (qDirSum ξ ⌊t⌋₊ * (t:ℂ)^(-((x:ℂ)+1))).im = 0
    rw [Complex.mul_im,hp,hsum,mul_zero,zero_mul,add_zero]
  rw [qLFunction,Complex.im_ofReal_mul,htail,mul_zero]

theorem real_axis_positive (hξ : RealTwist ξ) {x : ℝ} (hx : 1 < x) :
    0 < (qLFunction ξ (x:ℂ)).re := by
  have hs : 1 < (x:ℂ).re := hx
  rw [qLFunction_eq_LSeries hξ.norm_bound hs,LSeries_qDirCoeff_eq_exp_qLogCoeff hξ.norm_bound hs,
    Complex.exp_re]
  have him : (LSeries (qLogCoeff ξ) (x:ℂ)).im = 0 := by
    rw [LSeries,Complex.im_tsum (LSeriesSummable_qLogCoeff hξ.norm_bound hs)]
    refine (tsum_congr (g:=fun _ => (0:ℝ)) (fun n => ?_)).trans tsum_zero
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp [LSeries.term,qLogCoeff]
    have hreal : (qPrimeCoeff ξ n).im = 0 := by
      rw [qPrimeCoeff,Complex.im_sum]
      apply Finset.sum_eq_zero
      intro J _
      rw [Complex.im_ofReal_mul,hξ.im_zero,mul_zero]
    have he : qPrimeCoeff ξ n = ((qPrimeCoeff ξ n).re:ℂ) := Complex.ext rfl (by simp [hreal])
    have hp : (n:ℂ)^(x:ℂ) = (((n:ℝ)^x:ℝ):ℂ) := by
      rw [←Complex.ofReal_natCast,Complex.ofReal_cpow (Nat.cast_nonneg _)]
    rw [LSeries.term_of_ne_zero (by omega : n≠0),qLogCoeff,ite_eq_right hn,he,hp,
      ←Complex.ofReal_div,←Complex.ofReal_div,Complex.ofReal_im]
  rw [him,Real.cos_zero,mul_one]
  exact Real.exp_pos _

end
end MaynardHeckeBoundary

namespace MaynardFiniteRay

open NumberField CMGold MaynardHeckeBoundary MaynardClassChar Finset Filter
open scoped Classical Topology

noncomputable section

variable {K : Type} [Field K] [NumberField K]

section Product

variable {d e : Ideal (𝓞 K)}

def changeLevel (h : e ≤ d) (χ : MulChar (𝓞 K ⧸ d) ℂ) : MulChar (𝓞 K ⧸ e) ℂ :=
  MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map (Ideal.Quotient.factor h).toMonoidHom))

omit [NumberField K] in
theorem changeLevel_apply (h : e ≤ d) (χ : MulChar (𝓞 K ⧸ d) ℂ)
    {x : 𝓞 K} (hx : IsCoprime (spanI x) e) :
    changeLevel h χ (Ideal.Quotient.mk e x) = χ (Ideal.Quotient.mk d x) := by
  have hv (u : (𝓞 K ⧸ e)ˣ) : changeLevel h χ u.val = χ (Ideal.Quotient.factor h u.val) := by
    rw [changeLevel, MulChar.ofUnitHom_coe]
    rfl
  exact hv ((unit_residue _).mpr hx).unit

def productCharacter (χ : MulChar (𝓞 K ⧸ d) ℂ) (ψ : MulChar (𝓞 K ⧸ e) ℂ) :
    MulChar (𝓞 K ⧸ (d*e)) ℂ :=
  changeLevel Ideal.mul_le_left χ * changeLevel Ideal.mul_le_right ψ

omit [NumberField K] in
theorem productCharacter_apply (χ : MulChar (𝓞 K ⧸ d) ℂ) (ψ : MulChar (𝓞 K ⧸ e) ℂ)
    (x : 𝓞 K) : productCharacter χ ψ (Ideal.Quotient.mk (d*e) x) =
      χ (Ideal.Quotient.mk d x) * ψ (Ideal.Quotient.mk e x) := by
  by_cases h : IsCoprime (spanI x) (d*e)
  · rw [productCharacter,MulChar.mul_apply,changeLevel_apply _ _ h,changeLevel_apply _ _ h]
  rw [MulChar.map_nonunit _ (mt (unit_residue _).mp h)]
  rw [IsCoprime.mul_right_iff] at h
  rcases not_and_or.mp h with h|h
  · rw [MulChar.map_nonunit _ (mt (unit_residue _).mp h),zero_mul]
  rw [MulChar.map_nonunit _ (mt (unit_residue _).mp h),mul_zero]

omit [NumberField K] in
theorem Realizes.product {χ : MulChar (𝓞 K ⧸ d) ℂ} {ψ : MulChar (𝓞 K ⧸ e) ℂ}
    {ξ η : Ideal (𝓞 K) →*₀ ℂ} (h : Realizes χ ξ) (h' : Realizes ψ η) :
    Realizes (productCharacter χ ψ) (ξ*η) := by
  intro x hx
  change ξ (spanI x) * η (spanI x) = _
  rw [productCharacter_apply,h x hx,h' x hx]

end Product

structure QuadraticRay (K : Type) [Field K] [NumberField K] where
  d : Ideal (𝓞 K)
  hd : d ≠ 0
  χ : MulChar (𝓞 K ⧸ d) ℂ
  nonprincipal : χ ≠ 1
  ξ : Ideal (𝓞 K) →*₀ ℂ
  eval : Realizes χ ξ
  realTwist : RealTwist ξ

namespace QuadraticRay

def size (r : QuadraticRay K) : ℝ := r.d.absNorm

theorem size_ge_one (r : QuadraticRay K) : 1 ≤ r.size := by
  unfold size
  exact_mod_cast (show 1 ≤ r.d.absNorm from CMGold.absNorm_pos r.hd)

theorem size_pos (r : QuadraticRay K) : 0 < r.size := zero_lt_one.trans_le r.size_ge_one

def independent (r s : QuadraticRay K) : Prop := productCharacter r.χ s.χ ≠ 1

def product (r s : QuadraticRay K) (h : independent r s) : QuadraticRay K where
  d := r.d*s.d
  hd := mul_ne_zero r.hd s.hd
  χ := productCharacter r.χ s.χ
  nonprincipal := h
  ξ := r.ξ*s.ξ
  eval := r.eval.product s.eval
  realTwist := r.realTwist.mul s.realTwist

theorem size_product (r s : QuadraticRay K) (h : independent r s) :
    (product r s h).size = r.size*s.size := by
  simp only [size,product,map_mul,Nat.cast_mul]

theorem dir_uniform (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∃ M : ℕ, 1 ≤ C ∧ ∀ r : QuadraticRay K, DirBound r.ξ (saving K) (C*r.size^M) := by
  obtain ⟨C,M,hC,h⟩ := ray_dir_bound_uniform K
  exact ⟨C,M,hC,fun r => h _ r.hd _ r.nonprincipal _ r.eval⟩

theorem nonzero_one (r : QuadraticRay K) : qLFunction r.ξ 1 ≠ 0 :=
  finite_ray_qL_nonzero r.eval r.hd r.nonprincipal (by simp)

theorem related_twist (r s : QuadraticRay K) (h : ¬ independent r s) :
    ∃ ψ : Character K, ∀ J : Ideal (𝓞 K), J ≠ 0 → IsCoprime J (r.d*s.d) →
      s.ξ J = (idealTwist ψ*r.ξ) J := by
  have he := r.eval.product s.eval
  have hc : productCharacter r.χ s.χ = 1 := not_ne_iff.mp h
  rw [hc] at he
  obtain ⟨ψ,hψ⟩ := principal_descent (mul_ne_zero r.hd s.hd) he
  refine ⟨ψ,fun J hJ hcop => ?_⟩
  have hn : (r.ξ*s.ξ) J ≠ 0 := (he.support hJ).mpr hcop
  have hr : r.ξ J ≠ 0 := left_ne_zero_of_mul hn
  change s.ξ J = idealTwist ψ J * r.ξ J
  rw [hψ J hn]
  change s.ξ J = (r.ξ J*s.ξ J)*r.ξ J
  rw [mul_comm (r.ξ J),mul_assoc,←sq,r.realTwist J hr,mul_one]

private theorem comparison_error (r s : QuadraticRay K) (h : ¬ independent r s) :
    ∃ ψ : Character K, ∀ N : ℕ, 2 ≤ N →
      ‖(∑ J ∈ idealBall K N, (vm J:ℂ)*s.ξ J) -
        ∑ J ∈ idealBall K N, (vm J:ℂ)*(idealTwist ψ * r.ξ) J‖ ≤
        2 * (Real.log (N:ℝ) / Real.log 2 * Real.log (r.size*s.size)) := by
  obtain ⟨ψ,hψ⟩ := related_twist r s h
  have hh := r.eval.twist ψ
  refine ⟨ψ,fun N hN => ?_⟩
  have hsum := vm_omitted_by_modulus (mul_ne_zero r.hd s.hd) hN (S:=idealBall K N) (by rfl)
  rw [map_mul,Nat.cast_mul] at hsum
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_filter,Finset.mul_sum]
  apply sum_le_sum
  intro J hJ
  by_cases hj : IsCoprime J (r.d*s.d)
  · rw [hψ J (mem_idealBall.mp hJ).1 hj, sub_self,norm_zero,ite_eq_right (not_not.mpr hj),mul_zero]
  rw [ite_eq_left hj,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (vm_nonneg _),mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (vm_nonneg _)
  exact (norm_sub_le _ _).trans (by linarith only [s.realTwist.norm_bound J,hh.norm_le r.hd J])

theorem fixed_family_saving (r : QuadraticRay K) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ ψ : Character K,
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*(idealTwist ψ * r.ξ) J‖ ≤ C*x/(Real.log x)^A := by
  let : Finite (Character K) := Finite.of_equiv _ (dual K).toEquiv
  exact finite_uniform_bound fun ψ => finite_ray_log_saving (r.eval.twist ψ) r.hd r.nonprincipal A hA

theorem related_saving (r : QuadraticRay K) (E : ℝ) (hE : 0 < E) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop, ∀ s : QuadraticRay K, ¬ independent r s →
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*s.ξ J‖ ≤ B * s.size^E * x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := fixed_family_saving r A hA
  let V := 2*r.size^E/(Real.log 2*E)
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hV : 0 < V := by unfold V; have := r.size_pos; positivity
  refine ⟨V+C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℝ),
    OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (A+1) zero_lt_one] with x hx h2 hpow
  intro s hs
  obtain ⟨ψ,hψ⟩ := comparison_error r s hs
  have hf : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast h2)
  have hpos : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)
  have hx0 : 0 < x := by linarith
  have hx1 := Real.log_pos (by linarith : 1 < x)
  have hlog := Real.log_le_log hpos (Nat.floor_le hx0.le)
  have hp := Real.one_le_rpow s.size_ge_one hE.le
  have hr := r.size_pos
  have ht := s.size_pos
  have hn := hψ ⌊x⌋₊ hf
  have hlr := Real.log_le_rpow_div (mul_pos hr ht).le hE
  have hh : 2 * (Real.log (⌊x⌋₊:ℝ) / Real.log 2 * Real.log (r.size*s.size)) ≤
      V * s.size^E * x/(Real.log x)^A := by
    calc
      _ ≤ 2 * (Real.log x / Real.log 2 * ((r.size*s.size)^E/E)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (div_le_div_of_nonneg_right hlog hl.le) hlr
          (Real.log_nonneg (one_le_mul_of_one_le_of_one_le r.size_ge_one s.size_ge_one))
          (by positivity)) (by norm_num)
      _ = V * s.size^E * Real.log x := by unfold V; rw [Real.mul_rpow hr.le ht.le]; ring
      _ ≤ _ := by
        rw [le_div_iff₀ (by positivity),mul_assoc (V*s.size^E),mul_comm (Real.log x)]
        rw [Real.rpow_one,Real.rpow_add_one hx1.ne'] at hpow
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hC' : C*x/(Real.log x)^A ≤ C * s.size^E * x/(Real.log x)^A :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hp) hx0.le)
      (by positivity)
  rw [add_mul,add_mul,add_div]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (hn.trans hh) ((hx ψ).trans hC'))

end QuadraticRay
end
end MaynardFiniteRay

/- 据 gfhdhytghd 的 SiegelResidue.lean（提交 6e2fb3b1）及 zc635 的 QGold5Siegel2
   改写（Apache-2.0）。以去极点的 Dedekind ζ 函数及其差商处理一般数域。 -/
open scoped BigOperators Classical
open Complex Real MeasureTheory Filter Topology NumberField CMGold
noncomputable section
namespace MaynardFiniteRay.QuadraticRay

private lemma residue_polynomial_lower {a : ℕ → ℝ} {R A Q z ε τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 16)
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 2 * (A / τ) ≤ Q)
    (hz : 1 < z) (hz1 : z ≤ 1 + 2 * τ) (hzε : (5 / τ) * (z - 1) ≤ ε)
    (hb : ∀ n, |a n| ≤ (A * Q ^ 2) / (1 + 4 * τ) ^ n)
    (ha0 : 1 - R ≤ a 0) (ha : ∀ n, -R ≤ a n)
    (hv : (∑' n : ℕ, a n * z ^ n) ≤ R / (z - 1)) :
    ((z - 1) / (2 * z)) * Q ^ (-ε) ≤ R := by
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith only [hQ])
  have hz0 : 0 < z := by linarith only [hz]
  let N : ℕ := ⌈(5 / τ) * Real.log Q⌉₊
  have hNlo : (5 / τ) * Real.log Q ≤ (N : ℝ) := Nat.le_ceil _
  have hNhi : (N : ℝ) < (5 / τ) * Real.log Q + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN1 : 1 ≤ N := by
    have : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hNlo
    exact Nat.one_le_iff_ne_zero.2 (by exact_mod_cast this.ne')
  have hρ : 0 < z / (1 + 4 * τ) := by positivity
  have hρ1 : z / (1 + 4 * τ) ≤ 1 - τ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hz1, hτ1, hτ]
  have hlogρ : Real.log (z / (1 + 4 * τ)) ≤ -τ := by
    linarith only [Real.log_le_sub_one_of_pos hρ, hρ1]
  have hdecay : (z / (1 + 4 * τ)) ^ N ≤ Q ^ (-5 : ℝ) := by
    calc (z / (1 + 4 * τ)) ^ N
        = Real.exp (Real.log (z / (1 + 4 * τ)) * (N : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ]
      _ ≤ Real.exp ((-τ) * ((5 / τ) * Real.log Q)) := by
          apply Real.exp_le_exp.2
          exact (mul_le_mul_of_nonneg_right hlogρ (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonpos_left hNlo (neg_nonpos.mpr hτ.le))
      _ = Q ^ (-5 : ℝ) := by
          rw [Real.rpow_def_of_pos hQ0]
          congr 1
          field_simp
  have htail : (A * Q ^ 2) * (z / (1 + 4 * τ)) ^ N / (1 - z / (1 + 4 * τ)) ≤ 1 / 2 := by
    have hden : τ ≤ 1 - z / (1 + 4 * τ) := by linarith only [hρ1]
    have hQ5 : Q ^ (-5 : ℝ) = (Q ^ 5)⁻¹ := by
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hQ0.le, Real.rpow_natCast]
    calc (A * Q ^ 2) * (z / (1 + 4 * τ)) ^ N / (1 - z / (1 + 4 * τ))
        ≤ (A * Q ^ 2) * Q ^ (-5 : ℝ) / τ :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hdecay (by positivity)) hτ hden
      _ = (A / τ) / Q ^ 3 := by rw [hQ5]; field_simp [hQ0.ne']
      _ ≤ (Q / 2) / Q ^ 3 := div_le_div_of_nonneg_right (by linarith only [hQA]) (by positivity)
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (pow_pos hQ0 3)]
          have : 1 ≤ Q ^ 2 := by nlinarith only [hQ]
          nlinarith only [hQ0, this]
  have hres := OAI.LargePrimeGaps.residue_lower_bound_of_taylor
    (by positivity : 0 ≤ A * Q ^ 2) (by positivity : (0 : ℝ) < 1 + 4 * τ) hz
    (by linarith only [hz1, hτ]) hb ha0 ha hN1 hv htail
  have hzN : z ^ N ≤ z * Q ^ ε := by
    have hlogz : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz0
    have hlogz_pos : 0 < Real.log z := Real.log_pos hz
    calc z ^ N
        = Real.exp (Real.log z * (N : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hz0]
      _ ≤ Real.exp (Real.log z * ((5 / τ) * Real.log Q + 1)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hNhi.le hlogz_pos.le)
      _ = Real.exp (Real.log z) * Real.exp ((5 / τ) * Real.log z * Real.log Q) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ z * Real.exp (ε * Real.log Q) := by
          rw [Real.exp_log hz0]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hz0.le
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hlogz (by positivity : 0 ≤ 5 / τ)).trans hzε) hlogQ.le
      _ = z * Q ^ ε := by rw [Real.rpow_def_of_pos hQ0, mul_comm (Real.log Q) ε]
  have hR_nn : 0 ≤ R := by
    have : 0 < (z - 1) / 2 := by linarith only [hz]
    have : 0 < R * z ^ N := lt_of_lt_of_le this hres
    exact le_of_lt (pos_of_mul_pos_left this (pow_nonneg hz0.le N))
  have hQeps_pos : 0 < Q ^ ε := Real.rpow_pos_of_pos hQ0 ε
  rw [Real.rpow_neg hQ0.le]
  calc ((z - 1) / (2 * z)) * (Q ^ ε)⁻¹
      = ((z - 1) / 2) / (z * Q ^ ε) := by field_simp [hz0.ne', hQeps_pos.ne']
    _ ≤ (R * z ^ N) / (z * Q ^ ε) := div_le_div_of_nonneg_right hres (by positivity)
    _ ≤ (R * (z * Q ^ ε)) / (z * Q ^ ε) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzN hR_nn) (by positivity)
    _ = R := mul_div_cancel_right₀ R (by positivity)


private lemma regularized_bound {F P : ℂ → ℂ} {B L τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 16)
    (hF : DifferentiableOn ℂ F {s : ℂ | 0 < s.re})
    (hL : 0 ≤ L) (hf : ∀ s ∈ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ), ‖F s‖ ≤ L)
    (hP : DifferentiableOn ℂ P {s : ℂ | 1 - 8 * τ < s.re}) (_hB : 0 ≤ B)
    (hb : ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ), ‖P s‖ ≤ B) :
    let Q : ℂ → ℂ := fun s => F s * P s
    let H : ℂ → ℂ := dslope Q 1
    DiffContOnCl ℂ H (Metric.ball 2 (1 + 4 * τ)) ∧
      ∀ s ∈ Metric.sphere (2 : ℂ) (1 + 4 * τ), ‖H s‖ ≤ ((2 * L) / (4 * τ)) * B := by
  intro Q H
  have hQ_diff : DifferentiableOn ℂ Q {s : ℂ | 1 - 8 * τ < s.re} :=
    (hF.mono fun s hs => lt_of_le_of_lt (by linarith only [hτ1] : 0 ≤ 1 - 8 * τ) hs).mul hP
  have hball_sub_re : ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ), 1 - 8 * τ < s.re := by
    intro s hs
    have hdist : ‖s - 2‖ ≤ 1 + 4 * τ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev] at h
    simp only [Complex.re_ofNat] at h
    linarith only [h, hdist, hτ]
  have hsub : Metric.closedBall (2 : ℂ) (1 + 4 * τ) ⊆ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ) :=
    Metric.closedBall_subset_closedBall (by linarith only [hτ1])
  have hH_diff : DifferentiableOn ℂ H {s : ℂ | 1 - 8 * τ < s.re} := by
    have hs1 : {s : ℂ | 1 - 8 * τ < s.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℂ) ∈ {z : ℂ | 1 - 8 * τ < z.re} by simp; linarith only [hτ])
    exact (Complex.differentiableOn_dslope hs1).2 hQ_diff
  refine ⟨?_, ?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by positivity : (1 + 4 * τ) ≠ 0)]
    exact hH_diff.mono fun s hs => hball_sub_re s hs
  · intro s hs
    have hs_cb : s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ) := Metric.sphere_subset_closedBall hs
    have hs_dist2 : ‖s - 2‖ = 1 + 4 * τ := by simpa [Metric.mem_sphere, dist_eq_norm] using hs
    have hs_dist1 : 4 * τ ≤ ‖s - 1‖ := by
      have htri := norm_add_le (s - 1) (-1 : ℂ)
      rw [show (s - 1) + (-1 : ℂ) = s - 2 by ring, norm_neg, norm_one] at htri
      linarith only [htri, hs_dist2]
    have hs1 : s ≠ 1 := fun h => by
      rw [h, sub_self, norm_zero] at hs_dist1
      linarith only [hτ, hs_dist1]
    have h1 : (1 : ℂ) ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ) := by
      norm_num [Metric.mem_closedBall, dist_eq_norm]
      linarith only [hτ]
    have hQs : ‖Q s‖ ≤ L * B := by
      dsimp [Q]; rw [norm_mul]
      exact mul_le_mul (hf s (hsub hs_cb)) (hb s hs_cb) (norm_nonneg _) hL
    have hQ1 : ‖Q 1‖ ≤ L * B := by
      dsimp [Q]; rw [norm_mul]
      exact mul_le_mul (hf 1 (hsub h1)) (hb 1 h1) (norm_nonneg _) hL
    have hdslope : ‖dslope Q 1 s‖ ≤ (2 * L) / (4 * τ) * B := by
      rw [dslope_of_ne Q hs1, slope_def_field, norm_div]
      calc ‖Q s - Q 1‖ / ‖s - 1‖
          ≤ (‖Q s‖ + ‖Q 1‖) / (4 * τ) :=
            div_le_div₀ (by positivity) (norm_sub_le _ _) (by positivity) hs_dist1
        _ ≤ (L * B + L * B) / (4 * τ) :=
            div_le_div_of_nonneg_right (add_le_add hQs hQ1) (by positivity)
        _ = (2 * L) / (4 * τ) * B := by ring
    exact hdslope

open OAI.LargePrimeGaps in
private theorem exp_pos {b : ℕ → ℂ}
    (hb_nn : ∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0)
    (hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ)) :
    1 ≤ (Complex.exp (LSeries b 2)).re ∧
      ∀ n, 0 ≤ signedTaylorCoeff (fun s => Complex.exp (LSeries b s)) n := by
  open scoped ComplexOrder in
  have hb_co : ∀ n : ℕ, 0 ≤ b n := fun n => Complex.nonneg_iff.2 ⟨(hb_nn n).1, (hb_nn n).2.symm⟩
  have hG_an : AnalyticAt ℂ (LSeries b) 2 := LSeries_analyticOnNhd b 2 (by simpa using hb_absc)
  open scoped ComplexOrder in
  have hG_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (LSeries b) 2 :=
    fun n => LSeries.iteratedDeriv_alternating hb_co hb_absc n
  have hexp_ge := signedTaylorCoeff_exp_ge hG_an hG_nn
  exact ⟨hexp_ge.1.1,fun n =>
    (signedTaylorCoeff_LSeries_nonneg hb_co hb_absc n).trans (hexp_ge.2.2 n)⟩

open OAI.LargePrimeGaps in
private lemma residue_coefficients {R : ℝ} {H F : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 2) (hexp : 1 ≤ (F 2).re)
    (hnn : ∀ n, 0 ≤ signedTaylorCoeff F n)
    (hH_ev : H =ᶠ[𝓝 (2 : ℂ)] fun s => F s - (R : ℂ) / (s - 1)) :
    1 - R ≤ signedTaylorCoeff H 0 ∧ ∀ n : ℕ, -R ≤ signedTaylorCoeff H n := by
  have hP_pole_an : AnalyticAt ℂ (fun s : ℂ => (R : ℂ) / (s - 1)) 2 :=
    (show AnalyticAt ℂ (fun _ : ℂ => (R : ℂ)) 2 from analyticAt_const).div
      ((show AnalyticAt ℂ (fun s : ℂ => s) 2 from analyticAt_id).sub
        (show AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) 2 from analyticAt_const))
      (show (2 : ℂ) - 1 ≠ 0 by norm_num)
  have ha0 : 1 - R ≤ OAI.LargePrimeGaps.signedTaylorCoeff H 0 := by
    unfold OAI.LargePrimeGaps.signedTaylorCoeff
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]
    rw [hH_ev.self_of_nhds]
    simp only [show (2 : ℂ) - 1 = 1 by norm_num, div_one, Complex.sub_re, Complex.ofReal_re]
    exact sub_le_sub hexp le_rfl
  refine ⟨ha0,fun n => ?_⟩
  have heq : signedTaylorCoeff H n =
      signedTaylorCoeff (fun s => F s - (R : ℂ) / (s - 1)) n := by
    unfold signedTaylorCoeff
    rw [hH_ev.iteratedDeriv_eq]
  rw [heq, signedTaylorCoeff_sub hF hP_pole_an, signedTaylorCoeff_pole]
  simpa only [zero_sub] using sub_le_sub (hnn n) (le_refl R)

theorem generic_residue_lower {K : Type} [Field K] [NumberField K]
    {Z P : ℂ → ℂ} {b : ℕ → ℂ} {A Q β η L τ : ℝ}
    (hZ : DifferentiableOn ℂ Z {s : ℂ | 0 < s.re})
    (hZ1 : Z 1 = (dedekindZeta_residue K : ℂ))
    (hzeta : ∀ s : ℂ, 1 < s.re → Z s = (s-1) * dedekindZeta K s)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 16)
    (hL : 0 ≤ L) (hf : ∀ s ∈ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ), ‖Z s‖ ≤ L)
    (hP_diff : DifferentiableOn ℂ P {s : ℂ | 1 - 8 * τ < s.re})
    (hP_bnd : ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ), ‖P s‖ ≤ A * Q ^ 2)
    (hP_im : ∀ x : ℝ, 1 - 8 * τ < x → (P (x : ℂ)).im = 0)
    (hF_exp : ∀ s : ℂ, 1 < s.re → dedekindZeta K s * P s = Complex.exp (LSeries b s))
    (hb_nn : ∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0)
    (hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ))
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 2 * ((((2 * L) / (4 * τ)) * A) / τ) ≤ Q)
    (hβ_lo : 1 - 2 * τ ≤ β) (hβ_lt1 : β < 1) (hβη : (5 / τ) * (1 - β) ≤ η)
    (hZβ : 0 ≤ (Z (β : ℂ)).re) (hPβ : 0 ≤ (P (β : ℂ)).re) :
    ((1 - β) / (2 * (2 - β))) * Q ^ (-η) ≤ dedekindZeta_residue K * (P 1).re := by
  let Qfun : ℂ → ℂ := fun s => Z s * P s
  let H : ℂ → ℂ := dslope Qfun 1
  let R : ℝ := dedekindZeta_residue K * (P 1).re
  have hQ1_eq : Qfun 1 = (R : ℂ) := by
    have hp_im1 : (P 1).im = 0 := by simpa using hP_im 1 (by linarith only [hτ])
    have hp : P 1 = ((P 1).re : ℂ) := Complex.ext rfl (by simp [hp_im1])
    dsimp [Qfun,R]
    rw [Complex.ofReal_mul, hZ1, ← hp]
  have hH_bnd := regularized_bound hτ hτ1 hZ hL hf hP_diff (by positivity : 0 ≤ A * Q ^ 2) hP_bnd
  have ha_bnd : ∀ n : ℕ, |OAI.LargePrimeGaps.signedTaylorCoeff H n| ≤
      ((((2 * L) / (4 * τ)) * A) * Q ^ 2) / (1 + 4 * τ) ^ n := by
    intro n
    have h := OAI.LargePrimeGaps.signedTaylorCoeff_norm_bound
      (by positivity : (0 : ℝ) < 1 + 4 * τ) hH_bnd.1 hH_bnd.2 n
    simpa only [mul_assoc] using h
  have hH_ev : H =ᶠ[𝓝 (2 : ℂ)] fun s => Complex.exp (LSeries b s) - (R : ℂ) / (s - 1) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)] with s hs
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    change dslope Qfun 1 s = _
    rw [dslope_of_ne Qfun hs1,slope_def_field,hQ1_eq,← hF_exp s hs]
    dsimp [Qfun]
    rw [hzeta s hs,sub_div,mul_assoc,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs1)]
  obtain ⟨hexp,hnn⟩ := exp_pos hb_nn hb_absc
  have hG_an : AnalyticAt ℂ (LSeries b) 2 := LSeries_analyticOnNhd b 2 (by simpa using hb_absc)
  obtain ⟨ha0,ha_ge⟩ := residue_coefficients hG_an.cexp hexp hnn hH_ev
  let z : ℝ := 2 - β
  have hz1 : 1 < z := by dsimp [z]; linarith only [hβ_lt1]
  have hz_up : z ≤ 1 + 2 * τ := by dsimp [z]; linarith only [hβ_lo]
  have hz_sub : z - 1 = 1 - β := by dsimp [z]; ring
  have hsum := OAI.LargePrimeGaps.signedTaylorCoeff_hasSum hH_bnd.1.differentiableOn
    (z := z) (by rw [abs_of_pos (by linarith only [hz1])]; linarith only [hz_up, hτ])
  have hval : ∑' n : ℕ, OAI.LargePrimeGaps.signedTaylorCoeff H n * z ^ n ≤ R / (z - 1) := by
    rw [hsum.tsum_eq, show (2 - z : ℝ) = β by dsimp [z]; ring]
    have hβ1' : (β : ℂ) ≠ 1 := by exact_mod_cast hβ_lt1.ne
    change (dslope Qfun 1 (β : ℂ)).re ≤ _
    have hpos : 0 ≤ (Qfun (β : ℂ)).re := by
      dsimp [Qfun]
      rw [Complex.mul_re, hP_im β (by linarith only [hβ_lo,hτ]),mul_zero,sub_zero]
      exact mul_nonneg hZβ hPβ
    rw [dslope_of_ne Qfun hβ1',slope_def_field,hQ1_eq,
      show (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re, hz_sub,
      show β - 1 = -(1 - β) by ring, div_neg, ← neg_div, neg_sub]
    exact div_le_div_of_nonneg_right (sub_le_self _ hpos) (sub_nonneg.mpr hβ_lt1.le)
  have hres := residue_polynomial_lower (ε := η) hτ hτ1
    (by positivity : 0 ≤ ((2 * L) / (4 * τ)) * A) hQ hQA hz1 hz_up
    (by rw [hz_sub]; exact hβη) ha_bnd ha0 ha_ge hval
  simpa only [hz_sub, z, R] using hres

end MaynardFiniteRay.QuadraticRay
end

/- 据 gfhdhytghd 的 Siegel2.lean（提交 6e2fb3b1，Apache-2.0）改写。
   两个有限特征在公共模的乘积是否为主特征，决定是否能使用四因子乘积。 -/
namespace MaynardFiniteRay.QuadraticRay
open NumberField CMGold MaynardHeckeBoundary MaynardClassChar Filter Topology
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K]

structure AnalyticRay (K : Type) [Field K] [NumberField K] (δ C : ℝ) (M : ℕ) where
  size : ℝ
  size_ge_one : 1 ≤ size
  ξ : Ideal (𝓞 K) →*₀ ℂ
  realTwist : RealTwist ξ
  nonzero_one : qLFunction ξ 1 ≠ 0
  dir_bound : DirBound ξ δ (C*size^M)

theorem AnalyticRay.size_pos {δ C : ℝ} {M : ℕ} (r : AnalyticRay K δ C M) : 0 < r.size :=
  zero_lt_one.trans_le r.size_ge_one

theorem AnalyticRay.size_pow {δ C : ℝ} {M : ℕ} (r : AnalyticRay K δ C M) (hC : 1 ≤ C) :
    1 ≤ C*r.size^M := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ r.size_ge_one)

private theorem small_disk (K : Type) [Field K] [NumberField K]
    {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ T τ : ℝ, 0 < T ∧ 0 < τ ∧ τ ≤ 1 / 16 ∧ 8 * τ ≤ δ ∧
      ∀ r : AnalyticRay K δ C M, ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ),
        ‖qLFunction r.ξ s‖ ≤ T * r.size ^ ε := by
  let b := ε / ((M : ℝ) + 1)
  have hb : 0 < b := by unfold b; positivity
  have hb1 : b ≤ 1 := by
    unfold b
    rw [div_le_iff₀ (by positivity)]
    linarith only [hε', Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨S, η, hS, hη, hsp⟩ := qLFunction_norm_small_power K hδ hδ' hb hb1
  let τ := min (δ / 8) (η / 4)
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτδ : 8 * τ ≤ δ := by linarith only [show τ ≤ δ / 8 from min_le_left _ _]
  have hτη : 4 * τ ≤ η := by linarith only [show τ ≤ η / 4 from min_le_right _ _]
  have hτ1 : τ ≤ 1 / 16 := by linarith only [hτδ, hδ']
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨S * (C * 6) ^ b, τ, by positivity, hτ, hτ1, hτδ, ?_⟩
  intro r s hs
  have hdist : ‖s - 2‖ ≤ 1 + 4 * τ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
  have hre : 1 - η ≤ s.re := by
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev, Complex.re_ofNat] at h
    linarith only [h, hdist, hτη]
  have hsn : ‖s‖ + 2 ≤ 6 := by
    have h := norm_add_le (s - 2) 2
    rw [sub_add_cancel, Complex.norm_ofNat] at h
    linarith only [h, hdist, hτ1]
  have hr := r.size_pos
  have hpow : (r.size ^ M) ^ b ≤ r.size ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    apply Real.rpow_le_rpow_of_exponent_le r.size_ge_one
    unfold b
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [hε]
  refine (hsp r.ξ r.realTwist.norm_bound (r.size_pow hC) r.dir_bound s hre).trans ?_
  calc S * (C * r.size ^ M * (‖s‖ + 2)) ^ b
      ≤ S * (C * r.size ^ M * 6) ^ b :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hsn (by positivity)) hb.le) hS.le
    _ = S * (C * 6) ^ b * (r.size ^ M) ^ b := by
      rw [show C * r.size ^ M * 6 = C * 6 * r.size ^ M by ring,
        Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    _ ≤ S * (C * 6) ^ b * r.size ^ ε :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma nonneg_of_no_zero {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 1 ≤ C) (r : AnalyticRay K δ C M) {β : ℝ}
    (hβ : 1 - δ < β) (hβ' : β < 1) (hnz : qLFunction r.ξ 1 ≠ 0)
    (hno : ∀ x : ℝ, β ≤ x → x < 1 → qLFunction r.ξ (x : ℂ) ≠ 0) :
    0 ≤ (qLFunction r.ξ (β : ℂ)).re := by
  by_contra! hneg
  have hcont : ContinuousOn (fun x : ℝ => (qLFunction r.ξ (x : ℂ)).re) (Set.Icc β 2) := by
    intro x hx
    have hd := qLFunction_differentiableAt hδ hδ' (r.size_pow hC) r.dir_bound
      (s := (x : ℂ)) (by simpa using hβ.trans_le hx.1)
    exact (Complex.continuous_re.continuousAt.comp
      (hd.continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hmem : (0 : ℝ) ∈ Set.Icc (qLFunction r.ξ (β : ℂ)).re
      (qLFunction r.ξ ((2 : ℝ) : ℂ)).re := ⟨hneg.le, (real_axis_positive r.realTwist (by norm_num)).le⟩
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (by linarith only [hβ']) hcont hmem
  have hx0' : qLFunction r.ξ (x : ℂ) = 0 :=
    Complex.ext (by simpa using hx0)
      (by simpa using real_axis_im_zero r.realTwist hδ hδ' (r.size_pow hC) r.dir_bound _ (hβ.trans_le hx.1))
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · exact hno x hx.1 hlt hx0'
  · exact hnz (by simpa using hx0')
  · exact (real_axis_positive r.realTwist hgt).ne hx0.symm

def Comparison {δ C : ℝ} {M : ℕ} (r : AnalyticRay K δ C M) (β τ η A W : ℝ) : Prop :=
  ∃ (P : ℂ → ℂ) (b : ℕ → ℂ),
    DifferentiableOn ℂ P {s : ℂ | 1 - 8 * τ < s.re} ∧
    (∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ), ‖P s‖ ≤ A * r.size ^ 2) ∧
    (∀ x : ℝ, 1 - 8 * τ < x → (P (x : ℂ)).im = 0) ∧
    (∀ s : ℂ, 1 < s.re → dedekindZeta K s * P s = Complex.exp (LSeries b s)) ∧
    (∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0) ∧
    LSeries.abscissaOfAbsConv b < (2 : ℝ) ∧ 0 ≤ (P (β : ℂ)).re ∧
    (P 1).re ≤ W * r.size ^ η * ‖qLFunction r.ξ 1‖


private lemma comparison_family (K : Type) [Field K] [NumberField K]
    {δ C β₀ η T τ : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hη : 0 < η) (hη' : η ≤ 1) (hT : 0 < T)
    (hτ : 0 < τ) (hτδ : 8 * τ ≤ δ) (hβ₀ : 1 - δ < β₀) (hβ₀' : β₀ < 1)
    (hbound : ∀ r : AnalyticRay K δ C M, ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ),
      ‖qLFunction r.ξ s‖ ≤ T * r.size ^ η)
    (R : AnalyticRay K δ C M → Prop)
    (hrelated : ∀ r₀, R r₀ → ∃ c : ℝ, 0 < c ∧ ∀ r, R r →
      c * r.size ^ (-(2*η)) ≤ ‖qLFunction r.ξ 1‖ ∨
      ∃ t : AnalyticRay K δ C M, t.size = r₀.size*r.size ∧ t.ξ = r₀.ξ*r.ξ) :
    ∃ β A W c : ℝ, β₀ ≤ β ∧ β < 1 ∧ 0 ≤ A ∧ 0 < W ∧ 0 < c ∧
      ∀ r, R r → Comparison r β τ η A W ∨ c * r.size ^ (-(2*η)) ≤ ‖qLFunction r.ξ 1‖ := by
  have hdiff : ∀ (r : AnalyticRay K δ C M), DifferentiableOn ℂ (qLFunction r.ξ)
      {s : ℂ | 1 - 8 * τ < s.re} := by
    intro r s hs
    exact (qLFunction_differentiableAt hδ hδ' (r.size_pow hC) r.dir_bound
      ((sub_le_sub_left hτδ 1).trans_lt hs)).differentiableWithinAt
  have him : ∀ (r : AnalyticRay K δ C M), ∀ x : ℝ, 1 - 8 * τ < x →
      (qLFunction r.ξ (x : ℂ)).im = 0 :=
    fun r _ hx => real_axis_im_zero r.realTwist hδ hδ' (r.size_pow hC) r.dir_bound _ ((sub_le_sub_left hτδ 1).trans_lt hx)
  have hlin : ∀ (r : AnalyticRay K δ C M), ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ),
      ‖qLFunction r.ξ s‖ ≤ T * r.size := by
    intro r s hs
    refine (hbound r s hs).trans (mul_le_mul_of_nonneg_left ?_ hT.le)
    simpa using Real.rpow_le_rpow_of_exponent_le r.size_ge_one hη'
  by_cases hex : ∃ r₀, R r₀ ∧ ∃ β : ℝ, β₀ ≤ β ∧ β < 1 ∧ qLFunction r₀.ξ (β : ℂ) = 0
  · obtain ⟨r₀,hr₀,β,hβ,hβ',hzero⟩ := hex
    obtain ⟨c,hc,hrel⟩ := hrelated r₀ hr₀
    have hr₀pos := r₀.size_pos
    refine ⟨β, T ^ 3 * r₀.size ^ 2, (‖qLFunction r₀.ξ 1‖ + 1) * (T * r₀.size ^ η),
      c, hβ, hβ', by positivity, by positivity, hc, ?_⟩
    intro r hr
    rcases hrel r hr with h|⟨t,hts,htξ⟩
    · exact Or.inr h
    left
    obtain ⟨b,hexp,hnn,habsc⟩ := real_product_logs r₀.realTwist r.realTwist
    rw [←htξ] at hexp
    have hrpos := r.size_pos
    refine ⟨fun s => qLFunction r₀.ξ s * qLFunction r.ξ s * qLFunction t.ξ s,
      b, ((hdiff r₀).mul (hdiff r)).mul (hdiff t), ?_, ?_, hexp, hnn, habsc, ?_, ?_⟩
    · intro s hs
      rw [norm_mul, norm_mul]
      refine (mul_le_mul (mul_le_mul (hlin r₀ s hs) (hlin r s hs)
        (norm_nonneg _) (by positivity)) (hlin t s hs) (norm_nonneg _) (by positivity)).trans ?_
      rw [hts]
      exact le_of_eq (by ring)
    · intro x hx
      simp [Complex.mul_im, him r₀ x hx, him r x hx, him t x hx]
    · simp [hzero]
    · have h1 : (1 : ℂ) ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ) := by
        rw [Metric.mem_closedBall, dist_eq_norm, show (1 : ℂ) - 2 = -1 by ring, norm_neg, norm_one]
        linarith only [hτ]
      have ht := hbound t 1 h1
      rw [hts, Real.mul_rpow hr₀pos.le hrpos.le] at ht
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg _)) ht (norm_nonneg _) (by positivity)).trans ?_
      exact le_of_eq (by ring)
  · refine ⟨β₀, T, 1, 1, le_rfl, hβ₀', hT.le, zero_lt_one, zero_lt_one, ?_⟩
    intro r hr
    obtain ⟨b,hexp,hnn,habsc⟩ := real_single_logs r.realTwist
    refine Or.inl ⟨qLFunction r.ξ, b, hdiff r, ?_, him r, hexp, hnn, habsc,
      nonneg_of_no_zero hδ hδ' hC r hβ₀ hβ₀' r.nonzero_one
        (fun x hx hx' hx0 => hex ⟨r, hr, x, hx, hx', hx0⟩), ?_⟩
    · intro s hs
      exact (hlin r s hs).trans (mul_le_mul_of_nonneg_left
        (by nlinarith only [r.size_ge_one]) hT.le)
    · rw [one_mul]
      exact (Complex.re_le_norm _).trans
        (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow r.size_ge_one hη.le))

private theorem zeta_data (K : Type) [Field K] [NumberField K] :
    ∃ (Z : ℂ → ℂ) (L β₀ : ℝ), DifferentiableOn ℂ Z {s : ℂ | 0 < s.re} ∧
      Z 1 = (dedekindZeta_residue K : ℂ) ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s-1) * dedekindZeta K s) ∧
      0 ≤ L ∧ (∀ s ∈ Metric.closedBall (2 : ℂ) (7/4 : ℝ), ‖Z s‖ ≤ L) ∧
      β₀ < 1 ∧ ∀ β : ℝ, β₀ ≤ β → β < 1 → 0 ≤ (Z (β : ℂ)).re := by
  obtain ⟨Z,hZ,he⟩ := dedekind_continuation K
  have h1 : ContinuousAt Z (1 : ℂ) :=
    (hZ.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1:ℂ) ∈ {s : ℂ | 0 < s.re} by simp))).continuousAt
  have hlim : Tendsto (fun x : ℝ => Z (x:ℂ)) (𝓝 1) (𝓝 (Z 1)) :=
    h1.tendsto.comp (by simpa using (Complex.continuous_ofReal.continuousAt (x := (1:ℝ))).tendsto)
  have hz : Z 1 = (dedekindZeta_residue K : ℂ) := by
    refine tendsto_nhds_unique_of_eventuallyEq (hlim.mono_left nhdsWithin_le_nhds)
      (tendsto_sub_one_mul_dedekindZeta_nhdsGT K) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact he x hx
  have hm : Tendsto (fun x : ℝ => (Z (x:ℂ)).re) (𝓝 1) (𝓝 (dedekindZeta_residue K)) := by
    rw [hz] at hlim
    simpa only [Function.comp_def,Complex.ofReal_re] using
      (Complex.continuous_re.continuousAt (x := (dedekindZeta_residue K:ℂ))).tendsto.comp hlim
  obtain ⟨ε,hε,heps⟩ := Metric.eventually_nhds_iff.mp
    (hm.eventually (lt_mem_nhds (dedekindZeta_residue_pos K)))
  have hc : ContinuousOn Z (Metric.closedBall (2:ℂ) (7/4:ℝ)) := by
    apply hZ.continuousOn.mono
    intro s hs
    have hdist : ‖s - 2‖ ≤ 7/4 := by simpa [Metric.mem_closedBall,dist_eq_norm] using hs
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev, Complex.re_ofNat] at h
    show 0 < s.re
    linarith only [h,hdist]
  obtain ⟨L,hL⟩ := (isCompact_closedBall (2:ℂ) (7/4:ℝ)).exists_bound_of_continuousOn hc
  refine ⟨Z,L,1-ε/2,hZ,hz,he,(norm_nonneg _).trans (hL 2
    (Metric.mem_closedBall_self (by norm_num))),hL,by linarith only [hε],fun β hβ hβ' => ?_⟩
  have hb : dist β 1 < ε := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hβ')]
    linarith only [hβ,hε]
  exact (heps hb).le

private theorem comparison_lower {δ C : ℝ} {M : ℕ} {β τ η A W L : ℝ} {Z : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z {s : ℂ | 0 < s.re})
    (hz : Z 1 = (dedekindZeta_residue K : ℂ))
    (he : ∀ s : ℂ, 1 < s.re → Z s = (s-1) * dedekindZeta K s)
    (hL : 0 ≤ L) (hf : ∀ s ∈ Metric.closedBall (2 : ℂ) (7/4 : ℝ), ‖Z s‖ ≤ L)
    (hτ : 0 < τ) (hτ' : τ ≤ 1/16) (hβ : 1-2*τ ≤ β) (hβ' : β < 1)
    (hβη : (5/τ)*(1-β) ≤ η) (hZβ : 0 ≤ (Z (β : ℂ)).re) (hA : 0 ≤ A) (hW : 0 < W) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : AnalyticRay K δ C M, Comparison r β τ η A W →
      c * r.size ^ (-(2*η)) ≤ ‖qLFunction r.ξ 1‖ := by
  let R := dedekindZeta_residue K
  have hR : 0 < R := dedekindZeta_residue_pos K
  let q := max 2 (2 * ((((2 * L) / (4 * τ)) * A) / τ))
  have hq : 2 ≤ q := le_max_left _ _
  have hq0 : 0 < q := by linarith only [hq]
  let k := (1 - β) / (2 * (2 - β)) * q ^ (-η)
  have hk : 0 < k := mul_pos (div_pos (by linarith only [hβ']) (by linarith only [hβ']))
    (Real.rpow_pos_of_pos hq0 _)
  refine ⟨k/(R*W), by positivity, fun r hr => ?_⟩
  obtain ⟨P,b,hdiff,hbnd,him,hexp,hnn,habsc,hPβ,hP1⟩ := hr
  have hrpos := r.size_pos
  have hrq : r.size ≤ q*r.size := le_mul_of_one_le_left hrpos.le (by linarith only [hq])
  have hqr : q ≤ q*r.size := le_mul_of_one_le_right hq0.le r.size_ge_one
  have hres : k * r.size ^ (-η) ≤ R * (P 1).re := by
    unfold k
    rw [mul_assoc, ← Real.mul_rpow hq0.le hrpos.le]
    apply generic_residue_lower hZ hz he hτ hτ' hL hf hdiff _ him hexp hnn habsc hA
      (hq.trans hqr) ((le_max_right _ _).trans hqr) hβ hβ' hβη hZβ hPβ
    exact fun s hs => (hbnd s hs).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hrpos.le hrq _) hA)
  apply (mul_le_mul_iff_right₀ (show 0 < R * W * r.size ^ η by positivity)).mp
  calc R * W * r.size ^ η * (k / (R * W) * r.size ^ (-(2*η)))
      = k * (r.size ^ η * r.size ^ (-(2*η))) := by field_simp
    _ = k * r.size ^ (-η) := by
      rw [← Real.rpow_add hrpos, show η + -(2*η) = -η by ring]
    _ ≤ R * (P 1).re := hres
    _ ≤ R * (W * r.size ^ η * ‖qLFunction r.ξ 1‖) :=
      mul_le_mul_of_nonneg_left hP1 hR.le
    _ = R * W * r.size ^ η * ‖qLFunction r.ξ 1‖ := by ring

theorem siegel_family (K : Type) [Field K] [NumberField K] {C : ℝ} {M : ℕ}
    (hC : 1 ≤ C) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (R : AnalyticRay K (saving K) C M → Prop)
    (hrelated : ∀ r₀, R r₀ → ∃ c : ℝ, 0 < c ∧ ∀ r, R r →
      c * r.size ^ (-ε) ≤ ‖qLFunction r.ξ 1‖ ∨
      ∃ t : AnalyticRay K (saving K) C M, t.size = r₀.size*r.size ∧ t.ξ = r₀.ξ*r.ξ) :
    ∃ c : ℝ, 0 < c ∧ ∀ r, R r → c * r.size ^ (-ε) ≤ ‖qLFunction r.ξ 1‖ := by
  obtain ⟨hδ,hδ'⟩ := saving_bounds K
  let η := ε/2
  have hη : 0 < η := half_pos hε
  have hη' : η ≤ 1 := by unfold η; linarith only [hε']
  obtain ⟨T,τ,hT,hτ,hτ',hτδ,hbound⟩ := small_disk K (M:=M) hδ hδ' hC hη hη'
  obtain ⟨Z,L,β₀,hZ,hz,he,hL,hf,hβ₀,hpos⟩ := zeta_data K
  let βc := max (max (1 - 2 * τ) β₀) (1 - η / (5 / τ))
  have hβc : 1 - saving K < βc :=
    lt_of_lt_of_le (by linarith only [hτ, hτδ] : 1 - saving K < 1 - 2 * τ)
      ((le_max_left _ _).trans (le_max_left _ _))
  have hβc' : βc < 1 :=
    max_lt (max_lt (by linarith only [hτ]) hβ₀) (sub_lt_self _ (by positivity))
  rw [show ε = 2*η by dsimp [η]; ring] at hrelated ⊢
  obtain ⟨β,A,W,c,hβ,hβ',hA,hW,hc,hprod⟩ :=
    comparison_family K hδ hδ' hC hη hη' hT hτ hτδ hβc hβc' hbound R hrelated
  have hβlo : max (1 - 2 * τ) β₀ ≤ β := (le_max_left _ _).trans hβ
  have hβη : (5 / τ) * (1 - β) ≤ η := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    linarith only [show 1 - η / (5 / τ) ≤ β from (le_max_right _ _).trans hβ]
  obtain ⟨d,hd,hcomp⟩ := comparison_lower (δ:=saving K) (C:=C) (M:=M) hZ hz he hL hf hτ hτ'
    ((le_max_left _ _).trans hβlo) hβ' hβη (hpos β ((le_max_right _ _).trans hβlo) hβ') hA hW
  refine ⟨min c d,lt_min hc hd,fun r hR => ?_⟩
  have hr := r.size_pos
  rcases hprod r hR with h|h
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (hcomp r h)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h

theorem siegel_of_related (K : Type) [Field K] [NumberField K]
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hrelated : ∀ r₀ : QuadraticRay K, ∃ c : ℝ, 0 < c ∧
      ∀ r : QuadraticRay K, ¬ independent r₀ r → c * r.size ^ (-ε) ≤ ‖qLFunction r.ξ 1‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : QuadraticRay K, c * r.size ^ (-ε) ≤ ‖qLFunction r.ξ 1‖ := by
  obtain ⟨C,M,hC,hray⟩ := dir_uniform K
  let f (r : QuadraticRay K) : AnalyticRay K (saving K) C M :=
    ⟨r.size,r.size_ge_one,r.ξ,r.realTwist,r.nonzero_one,hray r⟩
  have hrel : ∀ r₀, r₀ ∈ Set.range f → ∃ c : ℝ, 0 < c ∧ ∀ r, r ∈ Set.range f →
      c * r.size ^ (-ε) ≤ ‖qLFunction r.ξ 1‖ ∨
      ∃ t : AnalyticRay K (saving K) C M, t.size = r₀.size*r.size ∧ t.ξ = r₀.ξ*r.ξ := by
    rintro _ ⟨r₀,rfl⟩
    obtain ⟨c,hc,h⟩ := hrelated r₀
    refine ⟨c,hc,?_⟩
    rintro _ ⟨r,rfl⟩
    by_cases h' : independent r₀ r
    · exact Or.inr ⟨f (product r₀ r h'),size_product r₀ r h',rfl⟩
    exact Or.inl (h r h')
  obtain ⟨c,hc,h⟩ := siegel_family K hC ε hε hε' (· ∈ Set.range f) hrel
  exact ⟨c,hc,fun r => h (f r) (Set.mem_range_self _)⟩

end
end MaynardFiniteRay.QuadraticRay
