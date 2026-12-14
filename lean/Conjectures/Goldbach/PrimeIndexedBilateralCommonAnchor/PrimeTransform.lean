import Mathlib
import Main
import Conjectures.Goldbach.AlpogeWangPrimeBoxGrhSingleMellinMainTerm

open Finset MeasureTheory
namespace BilateralAnchor.Mellin

noncomputable def phase (t y : ℝ) : ℂ :=
  Complex.exp (((t * Real.log y : ℝ) : ℂ) * Complex.I)

noncomputable def weight (β y : ℝ) : ℝ := y ^ (-β)

noncomputable def integralModel (β t l u : ℝ) : ℂ :=
  ∫ y in Set.Ioc l u, (weight β y:ℂ) * (phase t y / (Real.log y:ℂ))

noncomputable def primeSum {q : ℕ} (χ : DirichletCharacter ℂ q) (β t l u : ℝ) : ℂ :=
  ∑ p ∈ (Ioc ⌊l⌋₊ ⌊u⌋₊).filter Nat.Prime,
    (weight β p:ℂ) * (χ (p:ZMod q) * phase t p)

open scoped Classical in
noncomputable def primeError {q : ℕ} (χ : DirichletCharacter ℂ q) (β t l u : ℝ) : ℂ :=
  primeSum χ β t l u - (if χ = 1 then integralModel β t l u else 0)

end BilateralAnchor.Mellin

open Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor.Mellin

theorem prime_dyadic :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X Y l u t : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        2 ≤ X → 2 ≤ Y → Y ≤ 2*X → Y ≤ l → l ≤ u → u ≤ 2*Y →
        (q : ℝ) ≤ X → |t| ≤ 8*X^3 →
        ‖primeError χ 0 t l u‖ ≤ C * Real.sqrt Y * (1+Real.log (2*X))^3 := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.AlpogeWangPrimeBoxGrhSingleMellinMainTerm
    LFunction_eq_zero_re
  refine ⟨C,hC,fun X Y l u t q _ χ hX hY hYX hYl hlu huY hq ht => ?_⟩
  simpa only [primeError,primeSum,integralModel,weight,phase,neg_neg,neg_zero,
    Real.rpow_zero,Complex.ofReal_one,one_mul] using
    h X Y l u (-t) q χ hX hY hYX hYl hlu huY hq (by rwa [abs_neg])

end BilateralAnchor.Mellin

open MeasureTheory Finset Filter Topology
namespace BilateralAnchor.Mellin

theorem prime_abel {l u : ℝ} (hl : 1 < l) (hu : l ≤ u) (c : ℕ → ℂ)
    (hc : ∑ p ∈ Icc 0 ⌊l⌋₊, c p = 0) (f : ℝ → ℂ)
    (hf : ∀ x ∈ Set.Icc l u, ContinuousAt f x) (hm : StronglyMeasurable f)
    (w w' : ℝ → ℂ) (hw : ∀ x ∈ Set.Icc l u, HasDerivAt w (w' x) x)
    (hwi : ContinuousOn w' (Set.Icc l u)) :
    (∑ p ∈ Ioc ⌊l⌋₊ ⌊u⌋₊, w p * c p) - (∫ x in Set.Ioc l u, w x * f x) =
      w u * ((∑ p ∈ Icc 0 ⌊u⌋₊, c p) - ∫ x in Set.Ioc l u, f x) -
        ∫ y in Set.Ioc l u, w' y * ((∑ p ∈ Icc 0 ⌊y⌋₊, c p) - ∫ x in Set.Ioc l y, f x) := by
  have hl' : 0 ≤ l := by linarith
  have hi : IntegrableOn w' (Set.Icc l u) := hwi.integrableOn_Icc
  have hD : Set.EqOn (deriv w) w' (Set.Icc l u) := fun y hy => (hw y hy).deriv
  have hs := sum_mul_eq_sub_sub_integral_mul c hl' hu
    (fun x hx => (hw x hx).differentiableAt) (hi.congr_fun hD.symm measurableSet_Icc)
  have he : (∫ y in Set.Ioc l u, deriv w y * ∑ p ∈ Icc 0 ⌊y⌋₊, c p) =
      ∫ y in Set.Ioc l u, w' y * ∑ p ∈ Icc 0 ⌊y⌋₊, c p :=
    setIntegral_congr_fun measurableSet_Ioc fun y hy => by rw [hD (Set.Ioc_subset_Icc_self hy)]
  rw [hc,he,mul_zero,sub_zero] at hs
  let F (y : ℝ) := ∫ x in l..y, f x
  have hf' : ContinuousOn f (Set.Icc l u) := fun x hx => (hf x hx).continuousWithinAt
  have hF : ∀ y ∈ Set.Icc l u, HasDerivAt F (f y) y := by
    intro y hy
    exact intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_iff_integrableOn_Icc_of_le hy.1 |>.mpr
        ((hf'.integrableOn_Icc (μ := volume)).mono_set (Set.Icc_subset_Icc_right hy.2)))
      hm.stronglyMeasurableAtFilter (hf y hy)
  have hF' : ContinuousOn F (Set.Icc l u) :=
    fun y hy => (hF y hy).continuousAt.continuousWithinAt
  have hj := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := l) (b := u) (u := w) (v := F) (u' := w') (v' := f)
    (by rwa [Set.uIcc_of_le hu]) (by rwa [Set.uIcc_of_le hu])
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr hi)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr hf'.integrableOn_Icc)
  rw [intervalIntegral.integral_of_le hu,intervalIntegral.integral_of_le hu,
    show F l = 0 by simp [F],mul_zero,sub_zero] at hj
  have hj' : (∫ y in Set.Ioc l u, w' y * ((∑ p ∈ Icc 0 ⌊y⌋₊, c p) - ∫ x in Set.Ioc l y, f x)) =
      (∫ y in Set.Ioc l u, w' y * ∑ p ∈ Icc 0 ⌊y⌋₊, c p) - ∫ y in Set.Ioc l u, w' y * F y := by
    rw [← integral_sub (g := fun y => w' y * F y) ((integrableOn_mul_sum_Icc c (m := 0) hl' hi).mono_set Set.Ioc_subset_Icc_self)
      ((hwi.mul hF').integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
    exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by
      dsimp only [F]
      rw [intervalIntegral.integral_of_le hy.1.le, mul_sub]
  rw [hs,hj,hj',show F u = ∫ x in Set.Ioc l u, f x from intervalIntegral.integral_of_le hu]
  ring

end BilateralAnchor.Mellin

open MeasureTheory Finset Filter Topology
open scoped Classical
namespace BilateralAnchor.Mellin

noncomputable def weightDeriv (β y : ℝ) := -β * y ^ (-β - 1)

theorem weight_hasDeriv {β y : ℝ} (hy : 0 < y) :
    HasDerivAt (weight β) (weightDeriv β y) y :=
  Real.hasDerivAt_rpow_const (Or.inl hy.ne')

theorem weightDeriv_continuous {l u : ℝ} (hl : 0 < l) (β : ℝ) :
    ContinuousOn (weightDeriv β) (Set.Icc l u) := by
  intro y hy
  have hy' : 0 < y := hl.trans_le hy.1
  apply ContinuousAt.continuousWithinAt
  unfold weightDeriv
  fun_prop (disch := positivity)

theorem phase_density_continuous {x : ℝ} (hx : 1 < x) (t : ℝ) :
    ContinuousAt (fun y => phase t y / (Real.log y : ℂ)) x := by
  refine ContinuousAt.div (f := phase t) (g := fun y => (Real.log y:ℂ)) ?_ ?_ ?_
  · have hpos : 0 < x := by linarith
    unfold phase
    fun_prop (disch := positivity)
  · exact (Real.continuousAt_log (by linarith : x ≠ 0)).ofReal
  · exact Complex.ofReal_ne_zero.mpr (Real.log_pos hx).ne'

theorem primeError_abel {l u : ℝ} (hl : 1 < l) (hu : l ≤ u) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (β t : ℝ) :
    primeError χ β t l u =
      (weight β u : ℂ) * primeError χ 0 t l u -
        ∫ y in Set.Ioc l u, (weightDeriv β y : ℂ) * primeError χ 0 t l y := by
  let c := fun p : ℕ =>
    if ⌊l⌋₊ < p ∧ p.Prime then χ (p:ZMod q) * phase t p else 0
  let f := fun y : ℝ => if χ = 1 then phase t y / (Real.log y:ℂ) else 0
  have hc (x : ℝ) : (∑ p ∈ Icc 0 ⌊x⌋₊, c p) = primeSum χ 0 t l x := by
    simp only [c,← sum_filter,primeSum,weight,neg_zero,Real.rpow_zero,Complex.ofReal_one,one_mul]
    apply sum_congr _ fun _ _ => rfl
    ext p
    simp only [mem_filter,mem_Icc,mem_Ioc]
    simp only [Nat.zero_le,true_and]
    tauto
  have he (x : ℝ) : (∑ p ∈ Icc 0 ⌊x⌋₊, c p) - (∫ y in Set.Ioc l x, f y) =
      primeError χ 0 t l x := by
    rw [hc]
    by_cases h : χ = 1 <;> simp [primeError,integralModel,f,h,weight]
  have hf (x : ℝ) (hx : x ∈ Set.Icc l u) : ContinuousAt f x := by
    by_cases h : χ = 1
    · simpa only [f,h,ite_true] using phase_density_continuous (hl.trans_le hx.1) t
    · simp only [f,ite_eq_right h]; exact continuousAt_const
  have hfm : StronglyMeasurable f := by
    apply Measurable.stronglyMeasurable
    by_cases h : χ = 1 <;> simp only [f,h,ite_true,ite_false,phase] <;> fun_prop
  have ha := prime_abel hl hu c (by rw [hc,primeSum,Ioc_eq_empty_of_le le_rfl,filter_empty,sum_empty]) f hf hfm
    (fun y => (weight β y:ℂ)) (fun y => (weightDeriv β y:ℂ))
    (fun x hx => (weight_hasDeriv (by linarith [hx.1] : 0 < x)).ofReal_comp)
    (Complex.continuous_ofReal.comp_continuousOn (weightDeriv_continuous (by linarith) β))
  simp_rw [he] at ha
  rw [← ha,primeError]
  congr 1
  · rw [primeSum,sum_filter]
    refine sum_congr rfl fun p hp => ?_
    simp [c,(mem_Ioc.mp hp).1]
  · by_cases h : χ = 1 <;> simp [f,h,integralModel]

end BilateralAnchor.Mellin

open MeasureTheory Finset Filter Topology
namespace BilateralAnchor.Mellin

/-- Local error can be multiplied by a decreasing power with no loss
except for its sup norm on the interval. -/
theorem primeError_abel_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {β t l u C : ℝ} (hl : 1 < l) (hu : l ≤ u) (hβ : 0 ≤ β)
    (h : ∀ y ∈ Set.Icc l u, ‖primeError χ 0 t l y‖ ≤ C) :
    ‖primeError χ β t l u‖ ≤ weight β l * C := by
  have hl' : 0 < l := by linarith
  have hc := (weightDeriv_continuous (u := u) hl' β)
  have hi : IntervalIntegrable (weightDeriv β) volume l u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr hc.integrableOn_Icc
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := weight β) (fun x hx => weight_hasDeriv (hl'.trans_le
      (show x ∈ Set.Icc l u by rwa [Set.uIcc_of_le hu] at hx).1)) hi
  rw [intervalIntegral.integral_of_le hu] at he
  have hwi : IntegrableOn (weightDeriv β) (Set.Ioc l u) :=
    hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hs :
      ‖∫ y in Set.Ioc l u, (weightDeriv β y:ℂ) * primeError χ 0 t l y‖ ≤
        (weight β l - weight β u) * C := by
    calc
      _ ≤ ∫ y in Set.Ioc l u, -weightDeriv β y * C := by
        apply norm_integral_le_of_norm_le (hwi.neg.mul_const _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hy' : 0 < y := hl'.trans hy.1
        have hd : weightDeriv β y ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (Real.rpow_nonneg hy'.le _)
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos hd]
        exact mul_le_mul_of_nonneg_left (h _ (Set.Ioc_subset_Icc_self hy)) (neg_nonneg.mpr hd)
      _ = _ := by rw [integral_mul_const,integral_neg,he,neg_sub]
  have hu' : 0 ≤ weight β u := Real.rpow_nonneg (hl'.le.trans hu) _
  rw [primeError_abel hl hu]
  apply (norm_sub_le ..).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu']
  linarith only [mul_le_mul_of_nonneg_left (h u ⟨hu,le_rfl⟩) hu',hs]

end BilateralAnchor.Mellin

open MeasureTheory Finset Topology
open scoped Classical
namespace BilateralAnchor.Mellin

theorem density_integrable {l u : ℝ} (hl : 1 < l) (_hu : l ≤ u) (β t : ℝ) :
    IntegrableOn (fun y => (weight β y:ℂ) * (phase t y / (Real.log y:ℂ))) (Set.Ioc l u) := by
  have hc : ContinuousOn (fun y => (weight β y:ℂ) * (phase t y / (Real.log y:ℂ)))
      (Set.Icc l u) := by
    intro y hy
    have hy' := hl.trans_le hy.1
    exact ((weight_hasDeriv (β := β) (by linarith : 0 < y)).ofReal_comp.continuousAt.mul
      (phase_density_continuous hy' t)).continuousWithinAt
  exact (hc.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self

theorem primeError_split {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {l v u : ℝ} (hl : 1 < l) (hv : l ≤ v) (hu : v ≤ u) (β t : ℝ) :
    primeError χ β t l u = primeError χ β t l v + primeError χ β t v u := by
  have hs : primeSum χ β t l u = primeSum χ β t l v + primeSum χ β t v u := by
    have ha := Nat.floor_mono hv
    have hb := Nat.floor_mono hu
    have he : Ioc ⌊l⌋₊ ⌊u⌋₊ = Ioc ⌊l⌋₊ ⌊v⌋₊ ∪ Ioc ⌊v⌋₊ ⌊u⌋₊ := by
      ext x
      simp only [mem_union,mem_Ioc]
      omega
    simp only [primeSum,he,filter_union]
    apply sum_union
    exact disjoint_left.mpr fun x hx hy =>
      (mem_Ioc.mp (mem_filter.mp hy).1).1.not_ge (mem_Ioc.mp (mem_filter.mp hx).1).2
  have hi : integralModel β t l u = integralModel β t l v + integralModel β t v u := by
    have hi := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hv).mpr (density_integrable hl hv β t))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr
        (density_integrable (hl.trans_le hv) hu β t))
    rw [intervalIntegral.integral_of_le hv,intervalIntegral.integral_of_le hu,
      intervalIntegral.integral_of_le (hv.trans hu)] at hi
    exact hi.symm
  unfold primeError
  rw [hs,hi]
  split <;> ring

end BilateralAnchor.Mellin

open MeasureTheory Finset Topology
namespace BilateralAnchor.Mellin

theorem prime_dyadic_weighted :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X l u t β : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        2 ≤ X → 2 ≤ l → l ≤ u → u ≤ 2*l → l ≤ 2*X → (q : ℝ) ≤ X →
        |t| ≤ 8*X^3 → 0 ≤ β →
        ‖primeError χ β t l u‖ ≤ C * l ^ (1/2 - β) * (1+Real.log (2*X))^3 := by
  obtain ⟨C,hC,h⟩ := prime_dyadic
  refine ⟨C,hC,fun X l u t β q _ χ hX hl hlu hu hlX hq ht hβ => ?_⟩
  refine (primeError_abel_bound χ (by linarith) hlu hβ (fun y hy =>
    h X l l y t q χ hX hl hlX le_rfl hy.1 (hy.2.trans hu) hq ht)).trans_eq ?_
  rw [weight,sub_eq_add_neg,Real.rpow_add (by linarith : 0 < l),Real.sqrt_eq_rpow]
  ring

theorem weighted_doubling {l t β C : ℝ} {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hl : 1 < l) {R : ℝ} (hC : 0 ≤ C)
    (h : ∀ a b : ℝ, l ≤ a → a ≤ b → b ≤ R → b ≤ 2*a → ‖primeError χ β t a b‖ ≤ C)
    (n : ℕ) (u : ℝ) (hu : l ≤ u) (huR : u ≤ R) (hn : u ≤ 2^n*l) :
    ‖primeError χ β t l u‖ ≤ (n+1:ℝ)*C := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero,one_mul] at hn
    simpa using h l u le_rfl hu huR (by linarith)
  | succ n ih =>
    by_cases hh : u ≤ 2*l
    · refine (h l u le_rfl hu huR hh).trans ?_
      exact le_mul_of_one_le_left hC (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
    have ha : l ≤ u / 2 := by linarith
    have hb : u / 2 ≤ u := by linarith
    have h' : u / 2 ≤ 2^n*l := by rw [pow_succ] at hn; linarith
    rw [primeError_split χ hl ha hb]
    refine (norm_add_le ..).trans ((add_le_add (ih _ ha (hb.trans huR) h')
      (h _ _ ha hb huR (by linarith))).trans_eq ?_)
    push_cast
    ring

theorem prime_wide :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X l u t β : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        2 ≤ X → 2 ≤ l → l ≤ u → u ≤ 2*X → (q : ℝ) ≤ X →
        |t| ≤ 8*X^3 → 1/2 ≤ β →
        ‖primeError χ β t l u‖ ≤ C * l ^ (1/2 - β) * (1+Real.log (2*X))^4 := by
  obtain ⟨C,hC,h⟩ := prime_dyadic_weighted
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(2+1/Real.log 2)*C,by positivity,fun X l u t β q _ χ hX hl hlu hu hq ht hβ => ?_⟩
  let n := ⌈Real.log (2*X) / Real.log 2⌉₊
  have hL : 0 ≤ Real.log (2*X) := Real.log_nonneg (by linarith)
  have hn : u ≤ 2^n*l := by
    have h₁ : 2*X ≤ 2^n := by
      rw [← Real.log_le_log_iff (by linarith : 0 < 2*X) (by positivity : (0:ℝ) < 2^n),
        Real.log_pow]
      exact (div_le_iff₀ h2).mp (Nat.le_ceil _)
    exact (hu.trans h₁).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hn' : (n:ℝ) + 1 ≤ (2+1/Real.log 2) * (1+Real.log (2*X)) := by
    have hn₀ : (n:ℝ) < Real.log (2*X) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [div_eq_mul_inv] at hn₀
    rw [one_div]
    linarith only [hn₀,hL,inv_pos.mpr h2]
  have hl₀ : 0 < l := by linarith
  have hb := weighted_doubling (l := l) (R := 2*X) (β := β) (t := t)
    (C := C*l^(1/2-β)*(1+Real.log (2*X))^3)
    χ (by linarith) (by positivity)
    (fun a b ha hab hb hd => (h X a b t β q χ hX (hl.trans ha) hab hd (hab.trans hb)
      hq ht (by linarith)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith) ha (by linarith)) hC.le) (by positivity)))
    n u hlu hu hn
  have hl' : 0 < l := by linarith
  exact hb.trans ((mul_le_mul_of_nonneg_right hn' (by positivity)).trans_eq (by ring))

end BilateralAnchor.Mellin
