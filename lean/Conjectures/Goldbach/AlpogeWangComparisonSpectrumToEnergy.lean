import Mathlib
open Finset MeasureTheory Set AddCircle
open scoped ComplexConjugate
namespace WangIntegerSpectrum
private noncomputable def wave (n : ℤ) (x : ℝ) : ℂ := fourier n (x : AddCircle (1:ℝ))
private lemma waveExplicit (n : ℤ) (x : ℝ) :
    wave n x = Complex.exp (((2*Real.pi*((n:ℝ)*x):ℝ):ℂ)*Complex.I) := by
  rw [wave,fourier_coe_apply]
  congr 1
  push_cast
  ring
private lemma cw (n : ℤ) : Continuous (wave n) := by
  simp_rw [show wave n = fun x => _ from funext (waveExplicit n)]
  fun_prop
private lemma nw (n : ℤ) (x : ℝ) : ‖wave n x‖ = 1 := by
  rw [waveExplicit,Complex.norm_exp]
  simp [Complex.mul_re]
private lemma wadd (n m : ℤ) (x : ℝ) : wave (n+m) x = wave n x * wave m x := fourier_add ..
private lemma wneg (n : ℤ) (x : ℝ) : wave (-n) x = conj (wave n x) := fourier_neg
private lemma waveSum {ι : Type*} (I : Finset ι) (t : ι → ℤ) (x : ℝ) :
    wave (∑ i ∈ I,t i) x = ∏ i ∈ I,wave (t i) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [wave,fourier_zero]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,wadd,ih]
private lemma intWave (n : ℤ) : (∫ x in Set.Icc (0:ℝ) 1,wave n x) = if n=0 then 1 else 0 := by
  have hh := congrFun (fourierCoeff_fourier (T:=(1:ℝ)) n) 0
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at hh
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  simpa [wave,Pi.single_apply,eq_comm,fourier_zero, -fourier_apply] using hh
private noncomputable def poly {ι : Type*} (I : Finset ι) (a : ι → ℂ) (n : ι → ℤ) (x : ℝ) :=
  ∑ i ∈ I,a i*wave (n i) x
private lemma pair {ι κ : Type*} (I : Finset ι) (J : Finset κ) (a : ι → ℂ) (b : κ → ℂ)
    (n : ι → ℤ) (m : κ → ℤ) :
    (∫ x in Set.Icc (0:ℝ) 1,poly I a n x*conj (poly J b m x)) =
      ∑ i ∈ I,∑ j ∈ J,if n i=m j then a i*conj (b j) else 0 := by
  classical
  let term := fun i j x => (a i*conj (b j))*wave (n i-m j) x
  have ct (i j) : Continuous (term i j) := continuous_const.mul (cw _)
  have eq (x) : poly I a n x*conj (poly J b m x) = ∑ i ∈ I,∑ j ∈ J,term i j x := by
    dsimp only [poly]
    rw [map_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [term,map_mul,sub_eq_add_neg,wadd,wneg]
    ring
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => (continuous_finsetSum _ (fun j _ => ct i j)).integrableOn_Icc)]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (ct i j).integrableOn_Icc)]
  apply sum_congr rfl
  intro j _
  dsimp only [term]
  rw [integral_const_mul,intWave]
  by_cases h : n i=m j <;> simp [h,sub_eq_zero]
private lemma energy (A : Finset ℤ) (k : ℕ) :
    let P := Fintype.piFinset (fun _ : Fin k => A)
    let H := fun x : ℝ => ∑ n ∈ A,wave n x
    (((P ×ˢ P).filter (fun p => (∑ i, p.1 i)=(∑ i,p.2 i))).card:ℝ) =
      ∫ x in Set.Icc (0:ℝ) 1, ‖H x‖^(2*k) := by
  classical
  intro P H
  let freq := fun p : Fin k → ℤ => ∑ i,p i
  let w := fun _ : Fin k → ℤ => (1:ℂ)
  have powH (x) : poly P w freq x = (H x)^k := by
    dsimp only [poly,P,w,H,freq]
    rw [sum_pow' A (wave · x) k]
    simp only [one_mul,waveSum]
  have hh := pair P P w w freq freq
  have diagonal : (∑ i ∈ P,∑ j ∈ P,if freq i=freq j then w i*conj (w j) else 0) =
      (((P ×ˢ P).filter (fun p => freq p.1=freq p.2)).card:ℂ) := by
    rw [←Finset.sum_product']
    simp [w,← Finset.sum_filter]
  rw [diagonal] at hh
  have power (x) : poly P w freq x*conj (poly P w freq x) = ((‖H x‖^(2*k):ℝ):ℂ) := by
    rw [powH,Complex.mul_conj,←Complex.sq_norm,norm_pow,←pow_mul,Nat.mul_comm]
  simp_rw [power] at hh
  rw [integral_complex_ofReal] at hh
  exact_mod_cast hh.symm
end WangIntegerSpectrum

open WangIntegerSpectrum
theorem Conjectures.Goldbach.AlpogeWangComparisonSpectrumToEnergy : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let D := Set.Icc (0 : ℝ) 1
    let E (A : Finset ℤ) (k : ℕ) :=
      let P := Fintype.piFinset (fun _ : Fin k => A)
      ((P ×ˢ P).filter (fun p => (∑ j, p.1 j) = (∑ j, p.2 j))).card
    ∀ (U V A : Finset ℤ) (m k : ℕ) (shift : Bool)
      (f g : Fin m → ℤ → ℝ) (X b η T : ℝ),
      A.Nonempty → 0 < k → 0 < X → 0 < b → 0 < η → 0 ≤ T →
      let d := fun (u v : ℤ) => if shift then v-u else u+v
      let H := fun α : ℝ => ∑ n ∈ A, e ((n : ℝ)*α)
      let F := fun (i : Fin m) (α : ℝ) =>
        ∑ u ∈ U, (f i u : ℂ)*e ((u : ℝ)*(if shift then -α else α))
      let G := fun (i : Fin m) (α : ℝ) =>
        ∑ v ∈ V, (g i v : ℂ)*e ((v : ℝ)*α)
      let S := {α ∈ D | η*(A.card : ℝ) ≤ ‖H α‖}
      (E A k : ℝ) = (∫ α in D, ‖H α‖^(2*k)) ∧
      ((∀ n ∈ A, (∑ i, ∑ u ∈ U, ∑ v ∈ V,
        if d u v = n then f i u*g i v else 0) ≤ -b*X) →
       (η * (∑ i, ((∫ α in D, ‖F i α‖^2) + (∫ α in D, ‖G i α‖^2)))) ≤ b*X/2 →
       ((E A k : ℝ) ≤ (A.card : ℝ)^(2*k)*T →
         (∑ i, ∫ α in S, ‖F i α*G i α‖) ≤ b*X/4) →
       (A.card : ℝ)^(2*k)*T < (E A k : ℝ))) := by
  classical
  intro e D E U V A m k shift f g X b η T ha hk hX hb heta hT d H F G S
  let N : ℝ := A.card
  have hN : 0 < N := by dsimp [N]; exact_mod_cast ha.card_pos
  have eqH (x) : H x = ∑ n ∈ A,wave n x := by
    apply sum_congr rfl
    intro n _
    exact (waveExplicit n x).symm
  constructor
  · simpa only [eqH] using energy A k
  intro low small large
  by_contra! he
  have hiS := large he
  have ch : Continuous H := by dsimp only [H,e]; fun_prop
  have cf (i) : Continuous (F i) := by cases shift <;> dsimp only [F,e] <;> simp <;> fun_prop
  have cg (i) : Continuous (G i) := by dsimp only [G,e]; fun_prop
  have hS : MeasurableSet S := measurableSet_Icc.inter (measurableSet_le measurable_const ch.norm.measurable)
  have ssub : S ⊆ D := fun _ h => h.1
  have nh (x) : ‖H x‖ ≤ N := calc
    _ ≤ ∑ n ∈ A, ‖wave n x‖ := by rw [eqH]; exact norm_sum_le ..
    _ = N := by simp [nw,N]
  let funP := fun i x => F i x*G i x
  let corr := fun i x => funP i x*conj (H x)
  let phys := fun i n => ∑ u ∈ U,∑ v ∈ V, if d u v=n then f i u*g i v else 0
  have cP (i) : Continuous (funP i) := (cf i).mul (cg i)
  have cC (i) : Continuous (corr i) := (cP i).mul (Complex.continuous_conj.comp ch)
  have correlation (i) : (∫ x in D,corr i x) = ((∑ n ∈ A,phys i n : ℝ):ℂ) := by
    let P := U ×ˢ V
    let t := fun p : ℤ × ℤ => d p.1 p.2
    let c := fun p : ℤ × ℤ => ((f i p.1*g i p.2:ℝ):ℂ)
    have prod (x) : funP i x = poly P c t x := by
      dsimp only [funP,F,G,poly,P]
      rw [sum_product U V,sum_mul]
      apply sum_congr rfl
      intro u _
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      have w : e ((u:ℝ)*(if shift then -x else x))*e ((v:ℝ)*x) = wave (d u v) x := by
        rw [waveExplicit]
        dsimp only [e]
        rw [←Complex.exp_add]
        cases shift <;> simp [d] <;> congr 1 <;> push_cast <;> ring
      dsimp only [c,t,Complex.ofReal_mul]
      rw [←w]
      push_cast
      ring
    have hp := pair P A c (fun _ => 1) t id
    change (∫ x in D,funP i x*conj (H x)) = _
    simp_rw [prod,eqH]
    have hrow (x:ℝ) : (∑ n ∈ A,wave n x) = poly A (fun _ => 1) id x := by simp [poly]
    simp_rw [hrow]
    rw [hp,sum_comm]
    push_cast
    apply sum_congr rfl
    intro n _
    dsimp only [P]
    rw [sum_product U V]
    dsimp only [phys]
    push_cast
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases h : d u v=n <;> simp [c,t,h]
  have per (i) : -(∑ n ∈ A,phys i n) ≤
      N*(∫ x in S,‖funP i x‖) + (η*N)*((∫ x in D,‖F i x‖^2)+(∫ x in D,‖G i x‖^2)) := by
    let a := fun x => ‖F i x‖^2+‖G i x‖^2
    let z := fun x => S.indicator (fun x => ‖funP i x‖) x
    have im : IntegrableOn z D := ((cP i).norm.integrableOn_Icc).indicator hS
    have ia : IntegrableOn a D := ((cf i).norm.pow 2).integrableOn_Icc.add ((cg i).norm.pow 2).integrableOn_Icc
    have nn (x) : 0 ≤ a x := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have pt (x) (hx : x ∈ D) : ‖corr i x‖ ≤ N*z x + (η*N)*a x := by
      rw [show ‖corr i x‖ = ‖funP i x‖*‖H x‖ by dsimp only [corr]; rw [norm_mul,Complex.norm_conj]]
      by_cases hs : x ∈ S
      · rw [show z x = _ from Set.indicator_of_mem hs _]
        nlinarith only [mul_le_mul_of_nonneg_left (nh x) (norm_nonneg (funP i x)),
          mul_nonneg (mul_nonneg heta.le hN.le) (nn x)]
      · have hsmall : ‖H x‖ ≤ η*N := le_of_lt (lt_of_not_ge (fun h => hs ⟨hx,h⟩))
        rw [show z x=0 from Set.indicator_of_notMem hs _,mul_zero,zero_add,mul_comm (η*N)]
        apply mul_le_mul _ hsmall (norm_nonneg _) (nn x)
        dsimp only [funP,a]
        rw [norm_mul]
        nlinarith only [sq_nonneg (‖F i x‖-‖G i x‖),sq_nonneg ‖F i x‖,sq_nonneg ‖G i x‖]
    calc
      _ ≤ |∑ n ∈ A,phys i n| := neg_le_abs _
      _ = ‖∫ x in D,corr i x‖ := by rw [correlation,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ ∫ x in D,‖corr i x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in D,(N*z x+(η*N)*a x) := setIntegral_mono_on (cC i).norm.integrableOn_Icc
        ((im.const_mul N).add (ia.const_mul (η*N))) measurableSet_Icc pt
      _ = _ := by
        rw [integral_add (im.const_mul N) (ia.const_mul (η*N)),integral_const_mul,integral_const_mul]
        dsimp only [z,a]
        rw [setIntegral_indicator hS,Set.inter_eq_right.mpr ssub]
        have hf2 : IntegrableOn (fun x => ‖F i x‖^2) D := ((cf i).norm.pow 2).integrableOn_Icc
        have hg2 : IntegrableOn (fun x => ‖G i x‖^2) D := ((cg i).norm.pow 2).integrableOn_Icc
        rw [integral_add hf2 hg2]
  have gap : N*(b*X) ≤ ∑ i,-(∑ n ∈ A,phys i n) := by
    have h := sum_le_sum (s:=A) (fun n hn => low n hn)
    change (∑ n ∈ A,∑ i,phys i n) ≤ ∑ _ ∈ A,-b*X at h
    rw [sum_comm] at h
    simp only [sum_const,nsmul_eq_mul] at h
    rw [sum_neg_distrib]
    dsimp only [N]
    linarith
  have upper := gap.trans (sum_le_sum (s:=Finset.univ) (fun i _ => per i))
  rw [sum_add_distrib,←mul_sum,←mul_sum] at upper
  change N*(b*X) ≤ N*(∑ i,∫ x in S,‖F i x*G i x‖) +
    (η*N)*(∑ i,((∫ x in D,‖F i x‖^2)+(∫ x in D,‖G i x‖^2))) at upper
  nlinarith only [upper,mul_le_mul_of_nonneg_left hiS hN.le,
    mul_le_mul_of_nonneg_left small hN.le,mul_pos hN (mul_pos hb hX)]

