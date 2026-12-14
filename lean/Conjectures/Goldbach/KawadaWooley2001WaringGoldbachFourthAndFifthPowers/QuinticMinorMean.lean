import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMoments
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMajorScale

section
namespace KawadaQuinticMoments
open Finset MeasureTheory Filter AnalyticNumberTheory.AdditiveNumberTheory
open scoped ENNReal
noncomputable section

private theorem ten_holder {μ : Measure ℝ} (f : Fin 10 → ℝ → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) (hi : ∀ i, Integrable (f i) μ) :
    (∫ x, ∏ i, (f i x)^(1/10:ℝ) ∂μ) ≤ ∏ i, (∫ x, f i x ∂μ)^(1/10:ℝ) := by
  let r := (1/10:ℝ)
  have hr : 0 ≤ r := by norm_num [r]
  have hp (i : Fin 10) : 0 ≤ ∫ x, f i x ∂μ := integral_nonneg (hf i)
  have ht := prod_nonneg (s := univ) fun (i : Fin 10) _ => Real.rpow_nonneg (hp i) r
  by_cases hj : Integrable (fun x => ∏ i, (f i x)^r) μ
  · apply (ENNReal.ofReal_le_ofReal_iff ht).mp
    change ENNReal.ofReal (∫ x, ∏ i, (f i x)^r ∂μ) ≤ ENNReal.ofReal (∏ i, (∫ x, f i x ∂μ)^r)
    rw [ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall fun x => prod_nonneg fun i _ => Real.rpow_nonneg (hf i x) _),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hp i) _)]
    have hx x : ENNReal.ofReal (∏ i, (f i x)^r) = ∏ i, (ENNReal.ofReal (f i x))^r := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hf i x) _)]
      exact prod_congr rfl fun i _ => (ENNReal.ofReal_rpow_of_nonneg (hf i x) hr).symm
    simp_rw [hx]
    apply (ENNReal.lintegral_prod_norm_pow_le univ
      (fun i _ => (hi i).aemeasurable.ennreal_ofReal) (p := fun _ => r)
      (by norm_num [r]) (fun _ _ => hr)).trans_eq
    refine prod_congr rfl fun i _ => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (hp i) hr,
      ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hf i))]
  · exact (integral_undef hj).le.trans ht

private theorem prod_pow_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (r : ℝ) : ∏ i ∈ s, (f i)^r = (∏ i ∈ s, f i)^r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,ih,Real.mul_rpow (hf i) (prod_nonneg (fun j _ => hf j))]

private def factors (G : ℕ → Finset ℕ) (H : Finset ℕ) (W : ℝ → ℝ) (x : ℝ) : Fin 10 → ℝ :=
  Fin.cons (W x*‖fifth (G 9) x‖^2) (fun i : Fin 9 =>
    ‖fifth (G (i.val+1)) x*full (if i.val+1 ≤ 5 then H else G 1) G x‖^2)

private theorem factors_pos (G : ℕ → Finset ℕ) (H : Finset ℕ) {W : ℝ → ℝ}
    (hW : ∀ x, 0 ≤ W x) (x : ℝ) (i : Fin 10) : 0 ≤ factors G H W x i :=
  Fin.cases (mul_nonneg (hW _) (sq_nonneg _)) (fun _ => sq_nonneg _) i

private theorem factors_prod (G : ℕ → Finset ℕ) (H : Finset ℕ) {W : ℝ → ℝ}
    (hW : ∀ x, 0 ≤ W x) (x : ℝ) :
    ∏ i, (factors G H W x i)^(1/10:ℝ) =
      (W x)^(1/10:ℝ)*‖fifth H x*fifth (G 1) x*(box (tailRanges G) x)^2‖ := by
  rw [prod_pow_real _ _ (factors_pos G H hW x)]
  let A := fun j => ‖fifth (G j) x‖
  let B := ‖box (tailRanges G) x‖
  have hprod : A 1*B = (∏ i : Fin 9, A (i.val+1))*A 9 := by
    simp only [A,B,box,tailRanges,norm_prod,Fin.prod_univ_succ,Fin.val_zero,Fin.val_succ]
    norm_num
    ring
  have hj : ∏ i : Fin 9, ‖fifth (if i.val+1 ≤ 5 then H else G 1) x‖ =
      ‖fifth H x‖^5*(A 1)^4 := by
    simp only [Fin.prod_univ_succ,Fin.val_zero,Fin.val_succ]
    norm_num [A]
    ring
  have he : ∏ i, factors G H W x i = W x*‖fifth H x*fifth (G 1) x*(box (tailRanges G) x)^2‖^10 := by
    rw [Fin.prod_univ_succ]
    simp only [factors,Fin.cons_zero,Fin.cons_succ,full,box_cons,norm_mul,norm_pow,prod_pow,prod_mul_distrib,
      prod_const,card_univ,Fintype.card_fin,hj]
    change W x*(A 9)^2*((∏ i : Fin 9,A (i.val+1))*(‖fifth H x‖^5*(A 1)^4*B^9))^2 =
      W x*(‖fifth H x‖*A 1*B^2)^10
    linear_combination (norm := ring) W x * ‖fifth H x‖^10 * (A 1)^8 * B^18 *
      ((∏ i : Fin 9,A (i.val+1))*A 9+A 1*B) * (-hprod)
  rw [he,Real.mul_rpow (hW x) (pow_nonneg (norm_nonneg _) _),
    ←Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num

/-- Equation (6.34), for arbitrary prime subranges and either sieve choice of
the long variable. Its nine unweighted means are compared to the integer boxes. -/
theorem holder_nine_means {G F : ℕ → Finset ℕ} {H : Finset ℕ} (hH : H ⊆ F 1)
    (hGF : ∀ j, 1 ≤ j → j ≤ 9 → G j ⊆ F j) (W : ℝ → ℝ) {T : Set ℝ} {a : ℝ}
    (hT : T ⊆ Set.Icc a (a+1)) (hW : ∀ x, 0 ≤ W x)
    (hw : IntegrableOn (fun x => W x*‖fifth (G 9) x‖^2) T) :
    (∫ x in T, (W x)^(1/10:ℝ)*‖fifth H x*fifth (G 1) x*(box (tailRanges G) x)^2‖) ≤
      (∫ x in T,W x*‖fifth (G 9) x‖^2)^(1/10:ℝ) *
      ∏ i : Fin 9,(moment (fun x => fifth (F (i.val+1)) x*full (F 1) F x))^(1/10:ℝ) := by
  let V (i : Fin 9) (x : ℝ) := ‖fifth (G (i.val+1)) x * full (if i.val+1 ≤ 5 then H else G 1) G x‖^2
  let f (i : Fin 10) (x : ℝ) := factors G H W x i
  have hc (A : Finset ℕ) : Continuous (fifth A) := continuous_genExpSum _ _ _
  have hcV (i : Fin 9) : Continuous (V i) := ((hc _).mul (continuous_finsetProd _ fun _ _ => hc _)).norm.pow 2
  have hi (i : Fin 9) : IntegrableOn (V i) (Set.Icc a (a+1)) := (hcV i).integrableOn_Icc
  have hper (i : Fin 9) : Function.Periodic (V i) 1 := by
    intro x
    have hp (A : Finset ℕ) : fifth A (x+1)=fifth A x := periodic_genExpSum _ _ _ x
    simp only [V,full,box,hp]
  have hfi i : Integrable (f i) (volume.restrict T) := Fin.cases hw (fun j => (hi j).mono_set hT) i
  have h := ten_holder f (fun i x => factors_pos G H hW x i) hfi
  change (∫ x in T, ∏ i,(factors G H W x i)^(1/10:ℝ)) ≤ _ at h
  simp_rw [factors_prod G H hW] at h
  apply h.trans
  rw [Fin.prod_univ_succ]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (integral_nonneg fun x => mul_nonneg (hW x) (sq_nonneg _)) _)
  refine prod_le_prod₀ (fun j _ => Real.rpow_nonneg (integral_nonneg (fun x => sq_nonneg _)) _) (fun i _ => ?_)
  apply Real.rpow_le_rpow (integral_nonneg (fun x => sq_nonneg _)) _ (by norm_num)
  apply (setIntegral_mono_set (hi i) (.of_forall (fun _ => sq_nonneg _)) (.of_forall hT)).trans
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : a≤a+1)]
  have hx := (hper i).intervalIntegral_add_eq a 0
  rw [zero_add] at hx
  exact hx.le.trans (J_le_I (by omega) (by omega) hH hGF)

end
end KawadaQuinticMoments
end

section
namespace KawadaWooley.QuinticPruning
open Finset MeasureTheory Filter Set
open KawadaQuinticIntegral KawadaQuinticMoments
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

/-- The total exponent Λ of the ten factors of F₁(0) in (6.4). -/
def massExponent := rangeExponent 9 + ∑ i : Fin 9, rangeExponent (i.val+1)

theorem mass_exponent_exact : massExponent = (83151270787/16691200000:ℝ) := by
  norm_num [massExponent,Fin.sum_univ_succ,rangeExponent]

theorem mass_exponent_slack : 5-183/10000+4/100000 < massExponent := by
  rw [mass_exponent_exact]
  norm_num

def realMass (P : ℝ) := rangeSize P 9 * ∏ i : Fin 9, rangeSize P (i.val+1)

theorem mass_eq_rpow {P : ℝ} (hP : 0 < P) : realMass P = P^massExponent := by
  unfold realMass massExponent rangeSize
  rw [Real.rpow_add hP, Real.rpow_sum_of_pos hP]

private theorem size_pos {P : ℝ} (hP : 0 < P) (j : ℕ) : 0 < rangeSize P j :=
  Real.rpow_pos_of_pos hP _

/-- The ten geometric means simplify to a square of the full ten-variable mass.
The first factor is weighted and the other nine have an extra F₁(0)². -/
private theorem product_tenths {w S : ℝ} {Q : Fin 9 → ℝ} {Q₉ : ℝ}
    (hw : 0≤w) (hS : 0≤S) (hQ : ∀ i, 0≤Q i) (h9 : 0≤Q₉)
    (hs : Q₉*(∏ i,Q i)=S) :
    (w*Q₉^2)^(1/10:ℝ)*(∏ i, (w*S^2*(Q i)^2)^(1/10:ℝ))=w*S^2 := by
  let f := fun i => (w*S^2*(Q i)^2)^(1/10:ℝ)
  have hf (i : Fin 9) : 0 ≤ f i := Real.rpow_nonneg (mul_nonneg (mul_nonneg hw (sq_nonneg S)) (sq_nonneg _)) _
  have hten (a : ℝ) (ha : 0 ≤ a) : (a^(1/10:ℝ))^10 = a := by
    rw [←Real.rpow_natCast (a^(1/10:ℝ)) 10,←Real.rpow_mul ha]
    norm_num
  have hB : 0≤(w*Q₉^2)^(1/10:ℝ)*(∏ i,f i) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (prod_nonneg fun i _ => hf i)
  apply (pow_left_inj₀ hB (mul_nonneg hw (sq_nonneg _)) (by decide : (10:ℕ)≠0)).mp
  rw [mul_pow,hten _ (by positivity),←Finset.prod_pow]
  dsimp only [f]
  simp_rw [hten _ (mul_nonneg (mul_nonneg hw (sq_nonneg S)) (sq_nonneg _))]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Finset.prod_pow,←hs]
  ring

/-- Arithmetic part of (6.34)–(6.35). Both bounds are uniform in the testing set T. -/
theorem holder_range_bound {P C : ℝ} (hP : 0 < P) (hC : 0 ≤ C) (hl : 1 ≤ Real.log P)
    {H : Finset ℕ} {F G : ℕ → Finset ℕ} (hH : H ⊆ F 1)
    (hG : ∀ j, 1≤j → j≤9 → G j ⊆ F j) {T : Set ℝ} {a : ℝ} (hT : T ⊆ Set.Icc a (a+1))
    {W : ℝ → ℝ} (hW : ∀ x, 0≤W x)
    (hw : IntegrableOn (fun x => W x*‖fifth (G 9) x‖^2) T)
    (hk : (∫ x in T,W x*‖fifth (G 9) x‖^2) ≤ C/P^5*(rangeSize P 9)^2)
    (hj : ∀ i : Fin 9, moment (fun x => fifth (F (i.val+1)) x*full (F 1) F x) ≤
      C/P^5*(Real.log P)^2*(realMass P)^2*(rangeSize P (i.val+1))^2) :
    (∫ x in T, (W x)^(1/10:ℝ)*‖fifth H x*fifth (G 1) x*(box (tailRanges G) x)^2‖) ≤
      C/P^5*(Real.log P)^2*(realMass P)^2 := by
  let V := C/P^5*(Real.log P)^2
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hS : 0 ≤ realMass P := by rw [mass_eq_rpow hP]; exact Real.rpow_nonneg hP.le _
  have hroot : C/P^5 ≤ V := le_mul_of_one_le_right (div_nonneg hC (pow_nonneg hP.le 5)) (one_le_pow₀ hl)
  have hk' := hk.trans (mul_le_mul_of_nonneg_right hroot (sq_nonneg _))
  apply (holder_nine_means hH hG W hT hW hw).trans
  have hfirst := Real.rpow_le_rpow (integral_nonneg (fun x => mul_nonneg (hW x) (sq_nonneg _))) hk'
    (by norm_num : (0:ℝ) ≤ 1/10)
  have hm (i : Fin 9) : 0 ≤ moment (fun x => fifth (F (i.val+1)) x*full (F 1) F x) :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => sq_nonneg _)
  have hnext := prod_le_prod₀ (s := Finset.univ) (fun (i : Fin 9) _ => Real.rpow_nonneg (hm i) (1/10))
    (fun i _ => Real.rpow_le_rpow (hm i) (hj i) (by norm_num : (0:ℝ) ≤ 1/10))
  apply (mul_le_mul hfirst hnext
    (prod_nonneg (fun (i : Fin 9) _ => Real.rpow_nonneg (hm i) (1/10)))
    (Real.rpow_nonneg (mul_nonneg hV (sq_nonneg _)) _)).trans_eq
  exact product_tenths hV hS (fun i => (size_pos hP (i.val+1)).le) (size_pos hP 9).le rfl

end
end KawadaWooley.QuinticPruning
end
