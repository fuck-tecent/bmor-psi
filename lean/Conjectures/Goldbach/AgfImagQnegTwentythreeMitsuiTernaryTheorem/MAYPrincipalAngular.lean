import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYRayPrimeTheorem
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYHeckeStrip
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMModeTransfer

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardFiniteRay

open NumberField CMGold
open scoped Classical nonZeroDivisors

noncomputable section

private abbrev complexDivisible : DivisibleBy (Additive ℂˣ) ℕ := by
  apply divisibleByOfSMulRightSurj
  intro n hn z
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (z.toMul : ℂ) (Nat.pos_of_ne_zero hn)
  have h0 : a ≠ 0 := by
    intro h
    exact z.toMul.ne_zero (by rw [←ha,h,zero_pow hn])
  refine ⟨Additive.ofMul (Units.mk0 a h0), ?_⟩
  apply Additive.toMul.injective
  change (Units.mk0 a h0)^n = z.toMul
  exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0,ha])

theorem extend_group {H G : Type} [CommGroup H] [CommGroup G] (i : H →* G)
    (hi : Function.Injective i) (f : H →* ℂˣ) : ∃ g : G →* ℂˣ, ∀ x : H, g (i x) = f x := by
  let : DivisibleBy (Additive ℂˣ) ℕ := complexDivisible
  let : DivisibleBy (Additive ℂˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let : Module.Injective ℤ (Additive ℂˣ) := (Module.Baer.of_divisible _).injective
  let j := (MonoidHom.toAdditive i).toIntLinearMap
  let L := (MonoidHom.toAdditive f).toIntLinearMap
  have hj : Function.Injective j := fun x y h => Additive.toMul.injective (hi h)
  obtain ⟨g,hg⟩ := Module.Injective.out j hj L
  exact ⟨MonoidHom.toAdditive.symm g.toAddMonoidHom,fun x => hg (Additive.ofMul x)⟩

theorem extend_monoid {M G : Type} [CommMonoid M] [CommGroup G]
    (i : M →* G) (f : M →* ℂˣ) (h : ∀ a b, i a = i b → f a = f b) :
    ∃ g : G →* ℂˣ, ∀ x : M, g (i x) = f x := by
  let H : Subgroup (G × ℂˣ) := {
    carrier := {z | ∃ a b : M, z = (i a / i b, f a / f b)}
    one_mem' := ⟨1,1,by simp; rfl⟩
    mul_mem' := by
      rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
      exact ⟨a*c,b*d,by simp only [map_mul,Prod.mk_mul_mk,div_mul_div_comm]⟩
    inv_mem' := by
      rintro _ ⟨a,b,rfl⟩
      exact ⟨b,a,by simp only [Prod.inv_mk,inv_div]⟩ }
  let π := (MonoidHom.fst G ℂˣ).comp H.subtype
  let φ := (MonoidHom.snd G ℂˣ).comp H.subtype
  have hi : Function.Injective π := by
    apply (injective_iff_map_eq_one π).mpr
    rintro ⟨z,hz⟩
    obtain ⟨a,b,he⟩ := hz
    subst z
    change i a / i b = 1 → _
    intro hab
    apply Subtype.ext
    change (i a / i b, f a / f b) = (1,1)
    rw [hab, h a b (div_eq_one.mp hab), show f b / f b = 1 from div_eq_one.mpr rfl]
  obtain ⟨g,hg⟩ := extend_group π hi φ
  refine ⟨g,fun a => ?_⟩
  have hm : (i a,f a) ∈ H := ⟨a,1,by rw [map_one,map_one,div_one,div_one]⟩
  exact hg ⟨(i a,f a),hm⟩

variable {K : Type} [Field K] [NumberField K]

def extend_by_zero (d : Ideal (𝓞 K)) (g : (Ideal (𝓞 K))⁰ →* ℂˣ) : Ideal (𝓞 K) →*₀ ℂ where
  toFun J := if h : J ≠ 0 ∧ IsCoprime J d then (g ⟨J,mem_nonZeroDivisors_of_ne_zero h.1⟩ : ℂ)
    else 0
  map_zero' := by simp only [ne_eq,not_true_eq_false,false_and,↓reduceDIte]
  map_one' := by
    rw [dite_eq_left ⟨one_ne_zero,isCoprime_one_left⟩]
    change (g 1 : ℂ) = 1
    rw [map_one,Units.val_one]
  map_mul' I J := by
    have hm : I*J ≠ 0 ∧ IsCoprime (I*J) d ↔
        (I ≠ 0 ∧ IsCoprime I d) ∧ (J ≠ 0 ∧ IsCoprime J d) := by
      rw [mul_ne_zero_iff,IsCoprime.mul_left_iff]; tauto
    by_cases hi : I ≠ 0 ∧ IsCoprime I d
    · by_cases hj : J ≠ 0 ∧ IsCoprime J d
      · rw [dite_eq_left (hm.mpr ⟨hi,hj⟩),dite_eq_left hi,dite_eq_left hj]
        let i : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hi.1⟩
        let j : (Ideal (𝓞 K))⁰ := ⟨J,mem_nonZeroDivisors_of_ne_zero hj.1⟩
        change (g (i*j) : ℂ) = (g i:ℂ) * (g j:ℂ)
        rw [map_mul,Units.val_mul]
      rw [dite_eq_right (fun h => hj (hm.mp h).2),dite_eq_right hj,mul_zero]
    rw [dite_eq_right (fun h => hi (hm.mp h).1),dite_eq_right hi,zero_mul]

theorem extend_principal (d : Ideal (𝓞 K)) (w : 𝓞 K → ℂ)
    (hu : ∀ u : (𝓞 K)ˣ, w u = 1)
    (hm : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → w (x*y) = w x*w y)
    (hs : ∀ x : 𝓞 K, x ≠ 0 → (w x ≠ 0 ↔ IsCoprime (spanI x) d)) :
    ∃ ξ : Ideal (𝓞 K) →*₀ ℂ, ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = w x := by
  have h1 : w 1 = 1 := hu 1
  let S : Submonoid (𝓞 K) := {
    carrier := {x | x ≠ 0 ∧ w x ≠ 0}
    one_mem' := ⟨one_ne_zero,h1 ▸ one_ne_zero⟩
    mul_mem' := by
      rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
      exact ⟨mul_ne_zero hx hy, by rw [hm x y hx hy]; exact mul_ne_zero hx' hy'⟩ }
  let i : S →* (Ideal (𝓞 K))⁰ := {
    toFun x := ⟨spanI x.val,mem_nonZeroDivisors_of_ne_zero (mt spanI_eq_zero.mp x.property.1)⟩
    map_one' := Subtype.ext (by change spanI (1:𝓞 K) = 1; rw [spanI,Ideal.span_singleton_one,Ideal.one_eq_top])
    map_mul' x y := Subtype.ext (spanI_mul x.val y.val) }
  let f : S →* ℂˣ := {
    toFun x := Units.mk0 (w x.val) x.property.2
    map_one' := Units.ext h1
    map_mul' x y := Units.ext (hm x.val y.val x.property.1 y.property.1) }
  let ι := (FractionalIdeal.mk0 K).comp i
  have hcompat (x y : S) (hxy : ι x = ι y) : f x = f y := by
    have hspan : spanI x.val = spanI y.val :=
      FractionalIdeal.coeIdeal_inj (K:=K) |>.mp (congrArg Units.val hxy)
    obtain ⟨u,hu'⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
    apply Units.ext
    change w x.val = w y.val
    exact (by rw [← hu',hm _ _ x.property.1 u.ne_zero,hu,mul_one])
  obtain ⟨g,hg⟩ := extend_monoid ι f hcompat
  refine ⟨extend_by_zero d (g.comp (FractionalIdeal.mk0 K)),fun x hx => ?_⟩
  have hn : spanI x ≠ 0 := mt spanI_eq_zero.mp hx
  by_cases hw : w x ≠ 0
  · let X : S := ⟨x,hx,hw⟩
    have hmem := (hs x hx).mp hw
    change (if h : spanI x ≠ 0 ∧ IsCoprime (spanI x) d then
      (g (FractionalIdeal.mk0 K ⟨spanI x,mem_nonZeroDivisors_of_ne_zero h.1⟩):ℂ) else 0) = _
    rw [dite_eq_left ⟨hn,hmem⟩]
    exact congrArg Units.val (hg X)
  · have nh : ¬(spanI x ≠ 0 ∧ IsCoprime (spanI x) d) := fun hh => hw ((hs x hx).mpr hh.2)
    exact (dite_eq_right nh).trans (not_ne_iff.mp hw).symm

theorem exists_realizing {d : Ideal (𝓞 K)} (χ : MulChar (𝓞 K ⧸ d) ℂ)
    (hu : ∀ u : (𝓞 K)ˣ, χ (Ideal.Quotient.mk d u) = 1) :
    ∃ ξ : Ideal (𝓞 K) →*₀ ℂ, Realizes χ ξ := by
  apply extend_principal d (fun x => χ (Ideal.Quotient.mk d x)) hu
  · intro x y _ _
    rw [map_mul,map_mul]
  · intro x _
    rw [MulChar.apply_ne_zero_iff, unit_residue]

end
end MaynardFiniteRay

namespace MaynardHeckeBoundary

open NumberField Complex CMGold MaynardIdealAnalytic MaynardRiesz OAI.LargePrimeGaps Finset Filter
open scoped Topology

structure PairBound {K : Type} [Field K] [NumberField K]
    (ξ η : Ideal (𝓞 K) →*₀ ℂ) (δ D : ℝ) : Prop where
  one_le : 1 ≤ D
  norm : ∀ J, ‖ξ J‖ ≤ 1
  square_norm : ∀ J, ‖η J‖ ≤ 1
  square : ∀ J, ξ J ≠ 0 → η J = ξ J^2
  bound : DirBound ξ δ D
  square_bound : DirBound η δ D

variable (K : Type) [Field K] [NumberField K] {δ : ℝ}

theorem nonquadratic_lower (hδ : 0 < δ) (hu : δ ≤ 1/2) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (D : ℝ) (ξ η : Ideal (𝓞 K) →*₀ ℂ), PairBound ξ η δ D →
      ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        c / (D*(|t|+2))^ε ≤ ‖qLFunction ξ ((σ:ℂ)+I*t)‖ := by
  obtain ⟨A,hA,hzeta⟩ := zeta_right_estimate K
  obtain ⟨B,v,hB,hv,hupper⟩ := deriv_qLFunction_norm_small_power K hδ hu
    (by positivity : 0 < ε/8) (by linarith)
  let M := 1297+A+B*(4:ℝ)^(ε/8)
  have hMB : B*(4:ℝ)^(ε/8) ≤ M := le_add_of_nonneg_left (by positivity)
  have hMA : A ≤ M := by unfold M; linarith [show 0 < B*(4:ℝ)^(ε/8) by positivity]
  have hM : 1296 < M := by unfold M; linarith [show 0 < B*(4:ℝ)^(ε/8) by positivity]
  have hM0 : 0 < M := by linarith
  refine ⟨1/M^8,by positivity,fun D ξ η h σ t hσ hσ' => ?_⟩
  let T := D*(|t|+2)
  let P := T^(ε/8)
  have hD := h.one_le
  have hD0 := zero_lt_one.trans_le hD
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le hD (by linarith [abs_nonneg t])
  have hT0 := zero_lt_one.trans_le hT
  have hP : 1 ≤ P := Real.one_le_rpow hT (by positivity)
  have hP0 := zero_lt_one.trans_le hP
  have hY := hM.trans_le (le_mul_of_one_le_right hM0.le hP)
  have hc (s : ℂ) (hs : ‖s‖+2 ≤ 4*(|t|+2)) : B*(D*(‖s‖+2))^(ε/8) ≤ M*P := by
    have ht : D*(‖s‖+2) ≤ 4*T :=
      (mul_le_mul_of_nonneg_left hs hD0.le).trans_eq (by unfold T; ring)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht (by positivity)) hB.le).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hT0.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hMB hP0.le
  have hd (s : ℂ) (hs : 1 ≤ s.re) : DifferentiableAt ℂ (qLFunction ξ) s :=
    qLFunction_differentiableAt hδ hu hD h.bound (by linarith)
  have hder (s : ℂ) (hs : 1 ≤ s.re) (hl : ‖s‖+2 ≤ 4*(|t|+2)) :
      ‖deriv (qLFunction ξ) s‖ ≤ M*P :=
    (hupper ξ h.norm hD h.bound s (by linarith)).2.trans (hc s hl)
  have sample (τ : ℝ) (hτ : 1+1/(M*P)^9 ≤ τ) (hu' : τ ≤ 2) :
      6/(M*P)^8 ≤ ‖qLFunction ξ (τ+I*t)‖ := by
    have hτ0 : 1 < τ := (lt_add_of_pos_right _ (by positivity)).trans_le hτ
    have hτ1 : 1/(M*P)^9 ≤ τ-1 := by linarith
    have hs : 1 < ((τ:ℂ)+2*I*t).re := by simpa using hτ0
    have hn : ‖(τ:ℂ)+2*I*t‖+2 ≤ 4*(|t|+2) := by
      apply (add_le_add_left (norm_le_abs_re_add_abs_im _) 2).trans
      norm_num [abs_mul,abs_of_nonneg (zero_le_one.trans hτ0.le)]
      linarith [abs_nonneg t]
    have hh := qLSeries_three_four_one h.norm h.square_norm h.square hτ0 t
    rw [LSeries_qRepCount_eq_dedekindZeta,←qLFunction_eq_LSeries h.square_norm hs,
      ←qLFunction_eq_LSeries h.norm (by simpa using hτ0 : 1 < ((τ:ℂ)+I*t).re)] at hh
    apply sample_root (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hY hh
    · exact (hzeta τ hτ0 hu').trans (div_le_div₀ (by positivity)
        (hMA.trans (le_mul_of_one_le_right hM0.le hP)) (by positivity) hτ1)
    exact (hupper η h.square_norm hD h.square_bound _ (by linarith)).1.trans (hc _ hn)
  apply le_trans _ (shifted_lower hY hσ hσ' hd hder sample)
  have hp : P^8 = T^ε := by
    unfold P
    rw [← Real.rpow_mul_natCast hT0.le,show (ε/8)*((8:ℕ):ℝ)=ε by norm_num]
  rw [mul_pow,hp,← div_div]

private theorem power_budget (n : ℕ) {E D T : ℝ} (hE : 0 < E) (hD : 1 ≤ D) (hT : 1 ≤ T) :
    let ε := min E (1/2) / ((2*n+2:ℕ):ℝ)
    0 < ε ∧ ε ≤ 1 ∧ ((D*T)^ε)^(2*n+2) / T^2 ≤ D^E*T^(-(3/2:ℝ)) := by
  intro ε
  have hd : 0 < D := zero_lt_one.trans_le hD
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hε : 0 < ε := by unfold ε; positivity
  have hv : ε ≤ 1 := by
    unfold ε
    rw [div_le_one (by positivity)]
    exact (min_le_right ..).trans (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n])
  refine ⟨hε,hv,?_⟩
  rw [← Real.rpow_mul_natCast (mul_pos hd ht).le, show ε * ((2*n+2:ℕ):ℝ) = min E (1/2) by
    unfold ε; field_simp, Real.mul_rpow hd.le ht.le, mul_div_assoc]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hD (min_le_left ..))
    ((div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hT (min_le_right ..))
      (sq_nonneg _)).trans_eq (by rw [← Real.rpow_natCast T 2,← Real.rpow_sub ht]; norm_num))
    (by positivity) (by positivity)

structure UniformStrip {K : Type} [Field K] [NumberField K]
    (δ : ℝ) (P : ℝ → (Ideal (𝓞 K) →*₀ ℂ) → Prop) : Prop where
  bounds : ∀ D ξ, P D ξ → 1 ≤ D ∧ (∀ J, ‖ξ J‖ ≤ 1) ∧ DirBound ξ δ D
  lower : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ D ξ, P D ξ → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      c / (D*(|t|+2))^ε ≤ ‖qLFunction ξ ((σ:ℂ)+I*t)‖

theorem riesz_of_uniform_strip (hδ : 0 < δ) (hu : δ ≤ 1/2)
    {P : ℝ → (Ideal (𝓞 K) →*₀ ℂ) → Prop} (H : UniformStrip δ P)
    {E : ℝ} (hE : 0 < E) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (D : ℝ) (ξ : Ideal (𝓞 K) →*₀ ℂ), P D ξ →
      ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv n (logRiesz (qLFunction ξ)) ((σ:ℂ)+I*t)‖ ≤
        A * D^E * (|t|+2)^(-(3/2:ℝ)) := by
  let ε := min E (1/2) / ((2*n+2:ℕ):ℝ)
  obtain ⟨hε,hε',_⟩ := power_budget n hE le_rfl le_rfl
  obtain ⟨c,hc,hlo⟩ := H.lower ε hε hε'
  obtain ⟨U,v,hU,hv,hup⟩ := deriv_qLFunction_norm_small_power K hδ hu hε hε'
  let B := U*(3:ℝ)^ε
  have hB : 0 < B := by unfold B; positivity
  let r := min (min (1/4:ℝ) (min δ v/4)) (c/(2*B))
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1/4 := (min_le_left ..).trans (min_le_left ..)
  have hr2 : r ≤ min δ v/4 := (min_le_left ..).trans (min_le_right ..)
  have hBr : B*r ≤ c/2 := by
    have hr' : r ≤ c/(2*B) := min_le_right ..
    exact (mul_le_mul_of_nonneg_left hr' hB.le).trans_eq (by field_simp)
  let A := (n.factorial:ℝ)*(32*B/c)/r^n
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA,fun D ξ h σ t hσ huσ => ?_⟩
  let T := |t|+2
  let P := (D*T)^ε
  have hT : 1 ≤ T := by unfold T; linarith [abs_nonneg t]
  obtain ⟨hD,hξ,hb⟩ := H.bounds D ξ h
  have hD0 := zero_lt_one.trans_le hD
  have hDT := one_le_mul_of_one_le_of_one_le hD hT
  have hP : 1 ≤ P := Real.one_le_rpow hDT hε.le
  have hg (w : ℂ) (hw : w ∈ Metric.closedBall ((σ:ℂ)+I*t) (r/P^2)) :
      AnalyticAt ℂ (qLFunction ξ) w ∧ ‖deriv (qLFunction ξ) w‖ ≤ B * 1 * P := by
    obtain ⟨hre,hw'⟩ := near_strip_geometry hσ huσ hP hr.le hr1 hr2 hw
    refine ⟨qLFunction_analyticAt hδ hu hD hb (by linarith only [hre,hδ,min_le_left δ v]), ?_⟩
    have hbase : D*(‖w‖+2) ≤ 3*(D*T) :=
      (mul_le_mul_of_nonneg_left hw' hD0.le).trans_eq (by unfold T; ring)
    have hvw : 1-v ≤ w.re := by linarith only [hre,hv,min_le_right δ v]
    apply (hup ξ hξ hD hb w hvw).2.trans
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase hε.le) hU.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (zero_le_one.trans hDT),← mul_assoc,mul_one]
  have hlow : c*1/P ≤ ‖qLFunction ξ ((σ:ℂ)+I*t)‖ := by
    rw [mul_one]
    exact hlo _ _ h σ t hσ huσ
  have hbound := logRiesz_power_bound n hP zero_lt_one hc hB hr hr1 hBr
    (by simpa using hσ : 1 ≤ ((σ:ℂ)+I*t).re)
    (fun w hw => (hg w hw).1) (fun w hw => (hg w hw).2) hlow
  rw [show ((σ:ℂ)+I*t).im = t by simp] at hbound
  apply hbound.trans
  rw [mul_div_assoc, mul_assoc A]
  exact mul_le_mul_of_nonneg_left (power_budget n hE hD hT).2.2 hA.le

theorem saving_of_uniform_strip (hδ : 0 < δ) (hu : δ ≤ 1/2)
    {P : ℝ → (Ideal (𝓞 K) →*₀ ℂ) → Prop} (H : UniformStrip δ P)
    (E : ℝ) (hE : 0 < E) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop, ∀ (D : ℝ) (ξ : Ideal (𝓞 K) →*₀ ℂ),
      P D ξ →
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*ξ J‖ ≤ B * D^E * x/(Real.log x)^A := by
  choose C hC hc using riesz_of_uniform_strip K hδ hu H hE
  let d := (Module.finrank ℚ K : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hp := prefixConstant_pos hC (2*A+1)
  refine ⟨8*prefixConstant C (2*A+1)+4*d+9,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1), eventually_log_rpow_le_rpow (2*A+1) zero_lt_one] with x hx hL hpow
  intro D ξ h
  obtain ⟨hD,hξ,hb⟩ := H.bounds D ξ h
  have hline (t : ℝ) : qLFunction ξ (1+I*t) ≠ 0 := by
    obtain ⟨c,hc,hl⟩ := H.lower 1 zero_lt_one le_rfl
    have hD0 := zero_lt_one.trans_le hD
    have hpos := lt_of_lt_of_le (by positivity) (hl D ξ h 1 t le_rfl one_le_two)
    exact norm_pos_iff.mp (by simpa using hpos)
  have hW := Real.one_le_rpow hD hE.le
  obtain ⟨hana,hid⟩ := log_deriv_extension hξ hline hδ hu hD hb
  have hdecay : StripDecay (logRiesz (qLFunction ξ)) C (D^E) :=
    fun n σ t hs hs' => hc n D ξ h σ t hs hs'
  have hpolar : PolarSeries (qPrimeCoeff ξ) 0 (logRiesz (qLFunction ξ)) := by
    intro s hs
    rw [zero_mul,add_zero,logRiesz]
    exact congrArg (fun z => z/(s*(s+1))) (hid s hs).symm
  have hlog (s : ℂ) (hs : 1 ≤ s.re) : AnalyticAt ℂ (logRiesz (qLFunction ξ)) s := by
    have hs0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans_le hs)
    have hs1 : s+1 ≠ 0 := Complex.ne_zero_of_re_pos (by rw [add_re,one_re];linarith)
    exact (hana s hs).div (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
      (mul_ne_zero hs0 hs1)
  have ha (n : ℕ) : ‖qPrimeCoeff ξ n‖ ≤ d * Real.log n :=
    (norm_prime_coeff_le hξ n).trans
      (mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log hd)
  have hsharp := sharp_saving hC hW hlog hdecay
    (fun _ hs => LSeriesSummable_qPrimeCoeff hξ hs) hpolar (by simp)
    hd ha hA hx hL (by simpa only [Real.rpow_one] using hpow)
  rw [sum_idealBall_eq_sum_norm,show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ from Icc_succ_left_eq_Ioc _ _]
  rw [zero_mul,sub_zero,Real.rpow_neg (zero_lt_one.trans_le hL).le,← div_eq_mul_inv] at hsharp
  exact hsharp

theorem nonquadratic_uniform_strip (hδ : 0 < δ) (hu : δ ≤ 1/2) :
    UniformStrip δ (fun D (ξ : Ideal (𝓞 K) →*₀ ℂ) => ∃ η, PairBound ξ η δ D) where
  bounds D ξ h := by
    obtain ⟨η,hh⟩ := h
    exact ⟨hh.one_le,hh.norm,hh.bound⟩
  lower ε hε hε' := by
    obtain ⟨c,hc,hl⟩ := nonquadratic_lower K hδ hu ε hε hε'
    exact ⟨c,hc,fun D ξ ⟨η,h⟩ => hl D ξ η h⟩

theorem nonquadratic_riesz (hδ : 0 < δ) (hu : δ ≤ 1/2) {E : ℝ} (hE : 0 < E) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (D : ℝ) (ξ η : Ideal (𝓞 K) →*₀ ℂ), PairBound ξ η δ D →
      ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv n (logRiesz (qLFunction ξ)) ((σ:ℂ)+I*t)‖ ≤
        A * D^E * (|t|+2)^(-(3/2:ℝ)) := by
  obtain ⟨A,hA,h⟩ := riesz_of_uniform_strip K hδ hu (nonquadratic_uniform_strip K hδ hu) hE n
  exact ⟨A,hA,fun D ξ η hp => h D ξ ⟨η,hp⟩⟩

theorem nonquadratic_log_saving (hδ : 0 < δ) (hu : δ ≤ 1/2)
    (E : ℝ) (hE : 0 < E) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop, ∀ (D : ℝ) (ξ η : Ideal (𝓞 K) →*₀ ℂ),
      PairBound ξ η δ D →
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*ξ J‖ ≤ B * D^E * x/(Real.log x)^A := by
  obtain ⟨B,hB,h⟩ := saving_of_uniform_strip K hδ hu (nonquadratic_uniform_strip K hδ hu) E hE A hA
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with x hx
  exact fun D ξ η hp => hx D ξ ⟨η,hp⟩

theorem nonquadratic_log_uniform (hδ : 0 < δ) (hu : δ ≤ 1/2)
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ (D : ℝ) (ξ η : Ideal (𝓞 K) →*₀ ℂ),
      PairBound ξ η δ D → D ≤ (Real.log x)^B →
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*ξ J‖ ≤ C * x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := nonquadratic_log_saving K hδ hu 1 zero_lt_one (B+A) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hx hx1
  intro D ξ η hb hD
  have h0 := zero_lt_one.trans hx1
  have hl := Real.log_pos hx1
  have hbound := hx D ξ η hb
  rw [Real.rpow_one, Real.rpow_add hl] at hbound
  refine hbound.trans ?_
  calc
    _ ≤ C * (Real.log x)^B * x / ((Real.log x)^B * (Real.log x)^A) := by gcongr
    _ = _ := by field_simp

end MaynardHeckeBoundary

namespace MaynardFiniteRay

open NumberField CMGold MaynardClassOrbit MaynardClassChar MaynardExceptional
open Finset hiding tsum_subtype
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}
variable {χ : MulChar (𝓞 K ⧸ d) ℂ} {ξ : Ideal (𝓞 K) →*₀ ℂ}
variable {ψ : Arch K → ℂ} {L : ℝ}

def AngularRealizes (χ : MulChar (𝓞 K ⧸ d) ℂ) (ψ : Arch K → ℂ) (ξ : Ideal (𝓞 K) →*₀ ℂ) : Prop :=
  ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = χ (Ideal.Quotient.mk d x) * ψ (emb x)

theorem angular_mode_ne_zero (hψ : GoodMode ψ L) {x : 𝓞 K} (hx : x ≠ 0) : ψ (emb x) ≠ 0 :=
  norm_ne_zero_iff.mp ((hψ.norm _ (emb_ne_zero hx)).trans_ne one_ne_zero)

theorem exists_angular_realizing (χ : MulChar (𝓞 K ⧸ d) ℂ) (hψ : GoodMode ψ L)
    (hu : ∀ u : (𝓞 K)ˣ, χ (Ideal.Quotient.mk d u) * ψ (emb (u : 𝓞 K)) = 1) :
    ∃ ξ : Ideal (𝓞 K) →*₀ ℂ, AngularRealizes χ ψ ξ := by
  apply extend_principal d (fun x => χ (Ideal.Quotient.mk d x) * ψ (emb x)) hu
  · intro x y hx hy
    rw [map_mul,map_mul,emb_mul,hψ.mul (emb_ne_zero hx) (emb_ne_zero hy)]
    ring
  · intro x hx
    rw [mul_ne_zero_iff,and_iff_left (angular_mode_ne_zero hψ hx),MulChar.apply_ne_zero_iff,unit_residue]

theorem AngularRealizes.unit (h : AngularRealizes χ ψ ξ) (u : (𝓞 K)ˣ) :
    χ (Ideal.Quotient.mk d u) * ψ (emb (u : 𝓞 K)) = 1 := by
  rw [← h _ u.ne_zero,spanI,Ideal.span_singleton_eq_top.mpr u.isUnit,← Ideal.one_eq_top,map_one]

theorem AngularRealizes.support (h : AngularRealizes χ ψ ξ) (hψ : GoodMode ψ L)
    {J : Ideal (𝓞 K)} (hJ : J ≠ 0) : ξ J ≠ 0 ↔ IsCoprime J d := by
  obtain ⟨z,hz,he⟩ := principal_power hJ
  have hpow : ξ J ^ classNumber K ≠ 0 ↔ IsCoprime (J ^ classNumber K) d := by
    rw [← map_pow,he,h z hz,mul_ne_zero_iff,and_iff_left (angular_mode_ne_zero hψ hz),
      MulChar.apply_ne_zero_iff,unit_residue]
  constructor
  · intro hξ
    exact (hpow.mp (pow_ne_zero _ hξ)).of_isCoprime_of_dvd_left
      (dvd_pow_self _ (classNumber_ne_zero K))
  · intro hc hξ
    exact (hpow.mpr hc.pow_left) (by rw [hξ,zero_pow (classNumber_ne_zero K)])

theorem AngularRealizes.norm_le (h : AngularRealizes χ ψ ξ) (hd : d ≠ 0)
    (hψ : GoodMode ψ L) (J : Ideal (𝓞 K)) : ‖ξ J‖ ≤ 1 := by
  by_cases hJ : J = 0
  · rw [hJ,map_zero,norm_zero]
    exact zero_le_one
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let : Fintype (𝓞 K ⧸ d) := Fintype.ofFinite _
  obtain ⟨z,hz,he⟩ := principal_power hJ
  apply (pow_le_one_iff_of_nonneg (norm_nonneg _) (classNumber_ne_zero K)).mp
  rw [← norm_pow, ← map_pow,he,h _ hz,norm_mul,hψ.norm _ (emb_ne_zero hz),mul_one]
  exact character_norm_le_one _ _

theorem AngularRealizes.norm_of_coprime (h : AngularRealizes χ ψ ξ) (hd : d ≠ 0)
    (hψ : GoodMode ψ L) (J : (Ideal (𝓞 K))⁰) (hc : IsCoprime J.val d) : ‖ξ J.val‖ = 1 := by
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let : Fintype (𝓞 K ⧸ d) := Fintype.ofFinite _
  obtain ⟨z,hz,he⟩ := principal_power (nonZeroDivisors.coe_ne_zero J)
  have hu : IsUnit (Ideal.Quotient.mk d z) := (unit_residue _).mpr (he ▸ hc.pow_left)
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (classNumber_ne_zero K)).mp
  rw [← norm_pow, ← map_pow,he,h _ hz,norm_mul,hψ.norm _ (emb_ne_zero hz),mul_one]
  exact character_norm_unit χ hu.unit

theorem AngularRealizes.twist (h : AngularRealizes χ ψ ξ) (η : Character K) :
    AngularRealizes χ ψ (idealTwist η * ξ) := by
  intro x hx
  have hn := mt spanI_eq_zero.mp hx
  have he : idealClass (spanI x) = 1 := by
    rw [idealClass_eq hn,ClassGroup.mk0_eq_one_iff]
    exact ⟨⟨x,rfl⟩⟩
  change idealTwist η (spanI x) * ξ (spanI x) = _
  rw [idealTwist_apply _ hn,he,map_one,one_mul,h x hx]

theorem AngularRealizes.mul {ρ : MulChar (𝓞 K ⧸ d) ℂ} {φ : Arch K → ℂ} {η : Ideal (𝓞 K) →*₀ ℂ}
    (h : AngularRealizes χ ψ ξ) (h' : AngularRealizes ρ φ η) :
    AngularRealizes (χ * ρ) (ψ * φ) (ξ * η) := by
  intro x hx
  change ξ (spanI x) * η (spanI x) = _
  rw [h x hx,h' x hx,MulChar.mul_apply,Pi.mul_apply]
  ring

theorem angular_weighted_orbit_sum (h : AngularRealizes χ ψ ξ) (hd : d ≠ 0)
    (hψ : GoodMode ψ L) (J : (Ideal (𝓞 K))⁰) (W : ↥J.val → ℂ) (hW : Summable W) (hz : W 0 = 0) :
    (∑' x : ↥J.val, χ (Ideal.Quotient.mk d x.val) * ψ (emb x.val) * W x) =
      ∑' I : Ideal (𝓞 K), ξ I * ξ J.val *
        ∑' x : {x : ↥J.val // quotientIdeal J x = I}, W x.val := by
  let f := fun x : ↥J.val => χ (Ideal.Quotient.mk d x.val) * ψ (emb x.val) * W x
  have hs : Summable f := by
    apply Summable.of_norm_bounded hW.norm
    intro x
    unfold f
    by_cases hx : x.val = 0
    · have hx' : x = 0 := Subtype.ext hx
      rw [hx',hz,mul_zero]
    rw [← h _ hx,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.norm_le hd hψ _)
  rw [← (hs.hasSum.tsum_fiberwise (quotientIdeal J)).tsum_eq]
  apply tsum_congr
  intro I
  rw [← tsum_mul_left]
  apply tsum_congr
  intro x
  change χ (Ideal.Quotient.mk d x.val.val) * ψ (emb x.val.val) * W x.val = _
  by_cases hx : x.val.val = 0
  · have hx' : x.val = 0 := Subtype.ext hx
    rw [hx',hz,mul_zero,mul_zero]
  rw [← h _ hx,← quotientIdeal_mul J x.val,x.property,map_mul]

theorem angular_orbit_smoothed (h : AngularRealizes χ ψ ξ) (hd : d ≠ 0)
    (hψ : GoodMode ψ L) (J : (Ideal (𝓞 K))⁰) {N : ℕ} (hN : 1 ≤ N) :
    (∑' x : 𝓞 K, latticeWeight χ J.val x * smWeight ψ (J.val.absNorm*N) x) =
      ξ J.val * ∑ I ∈ classBall J N, (tri N I.absNorm : ℂ) * ξ I := by
  let f := fun x : 𝓞 K => χ (Ideal.Quotient.mk d x) * ψ (emb x) *
    smWeight (fun _ => 1) (J.val.absNorm*N) x
  let U : Set (𝓞 K) := J.val
  have he (x : 𝓞 K) : latticeWeight χ J.val x * smWeight ψ (J.val.absNorm*N) x = U.indicator f x := by
    by_cases hx : x ∈ J.val
    · simp only [latticeWeight,ite_eq_left hx,Set.indicator_of_mem (show x ∈ U from hx),f,smWeight]
      ring
    · simp [latticeWeight,U,f,hx]
  have hf : Summable (classWeight J N) := summable_of_hasFiniteSupport (classWeight_finite J hN)
  have hz : classWeight J N 0 = 0 := by
    change smWeight (fun _ => 1) (J.val.absNorm * N) (0:𝓞 K) = 0
    rw [smWeight,emb_zero,shape_zero,Complex.ofReal_zero,mul_zero,zero_mul]
  simp_rw [he]
  rw [← tsum_subtype U f]
  change (∑' x : ↥J.val, χ (Ideal.Quotient.mk d x.val) * ψ (emb x.val) * classWeight J N x) = _
  rw [angular_weighted_orbit_sum h hd hψ J _ hf hz,Finset.mul_sum]
  let A (I : Ideal (𝓞 K)) := ξ I * ξ J.val *
    (∑' x : {x : ↥J.val // quotientIdeal J x = I}, classWeight J N x.val)
  calc
    _ = ∑ I ∈ classBall J N, A I := by
      apply tsum_eq_sum
      intro I hi
      have ht (x : {x : ↥J.val // quotientIdeal J x = I}) : classWeight J N x.val = 0 := by
        by_contra hn
        exact hi (x.property ▸ quotientIdeal_mem J hN hn)
      rw [tsum_congr ht,tsum_zero,mul_zero]
    _ = _ := by
      apply sum_congr rfl
      intro I hi
      dsimp only [A]
      rw [class_fiber J hi]
      ring

theorem angular_weight_finite (ψ : Arch K → ℂ) {M : ℕ} (hM : 1 ≤ M) :
    Function.HasFiniteSupport (smWeight ψ M) := by
  have he : smWeight ψ M = smWeight (fun _ => 1) M * (fun x => ψ (emb x)) := by
    funext x
    rw [Pi.mul_apply,smWeight,smWeight,mul_one]
  rw [he]
  exact Function.HasFiniteSupport.mul_left (ambient_weight_finite K hM) _

theorem angular_weight_uniform (K : Type) [Field K] [NumberField K] :
    ∃ B : ℝ, ∃ k : ℕ, 1 ≤ B ∧ ∀ d : Ideal (𝓞 K), d ≠ 0 → ∀ J : (Ideal (𝓞 K))⁰,
      IsCoprime J.val d → ∀ χ : MulChar (𝓞 K ⧸ d) ℂ, χ ≠ 1 →
      ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L → ∀ M : ℕ, 1 ≤ M →
      ‖∑' x : 𝓞 K, latticeWeight χ J.val x * smWeight ψ M x‖ ≤
        B * L * ((J.val.absNorm : ℝ) * (d.absNorm : ℝ))^k * (M:ℝ)^(1 - smoothSaving K) := by
  obtain ⟨C,k,hC,_,hg⟩ := MaynardMixedGrid.grid_bound_explicit K
  refine ⟨C,k,hC,?_⟩
  intro d hd J hc χ hχ ψ L hψ M hM
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let : Fintype (𝓞 K ⧸ d) := Fintype.ofFinite _
  obtain ⟨u,hu,hrep,hht⟩ := bounded_lift_in_ideal hd (nonZeroDivisors.coe_ne_zero J) hc
  let H := (J.val.absNorm : ℝ) * d.absNorm
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors J) (by exact_mod_cast CMGold.absNorm_pos hd)
  have hreg (v : InfinitePlace K) : 1 ≤ ‖emb (1:𝓞 K) v‖ ∧ ‖emb (1:𝓞 K) v‖ ≤ H*1 := by
    simpa only [emb_one,Pi.one_apply,norm_one,le_refl,true_and,mul_one] using hH
  apply norm_tsum_le_of_shift_cancellation (latticeWeight_bound χ hd J.val)
    (angular_weight_finite ψ hM) u (sum_shifts hχ u hu hrep)
  intro a
  have huH : ht (u a) ≤ H*1 := (hht a).trans_eq (mul_one H).symm
  simpa only [nrm,map_one,Int.natAbs_one,one_mul,smoothSaving] using
    hg hψ zero_lt_one hH hreg huH M hM

theorem angular_smoothed_from_classes (h : AngularRealizes χ ψ ξ) (hd : d ≠ 0)
    (hψ : GoodMode ψ L)
    (r : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰) (hr : ∀ C, ClassGroup.mk0 (r C) = C)
    (hc : ∀ C, IsCoprime (r C).val d) {E : ℝ}
    (hw : ∀ C, ∀ N : ℕ, 1 ≤ N →
      ‖∑' x : 𝓞 K, latticeWeight χ (r C).val x *
        smWeight ψ ((r C).val.absNorm * N) x‖ ≤ E * (N:ℝ)^(1 - smoothSaving K)) :
    SmError ξ (smoothSaving K) ((classNumber K:ℝ)*E) 0 := by
  intro N hN
  rw [mul_zero,sub_zero,smoothed_split ξ N r hr]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _C : ClassGroup (𝓞 K), E * (N:ℝ)^(1 - smoothSaving K) := by
      apply sum_le_sum
      intro C _
      have ha := hw C N hN
      rwa [angular_orbit_smoothed h hd hψ _ hN,norm_mul,h.norm_of_coprime hd hψ (r C) (hc C),one_mul] at ha
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc]; rfl

theorem angular_ray_smooth_uniform (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∃ D : ℕ, 1 ≤ C ∧ ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ χ : MulChar (𝓞 K ⧸ d) ℂ, χ ≠ 1 → ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      ∀ ξ, AngularRealizes χ ψ ξ → SmError ξ (smoothSaving K) (C * L * (d.absNorm:ℝ)^D) 0 := by
  obtain ⟨A,hA,hrep⟩ := small_class_representative K
  obtain ⟨B,k,hB,hw⟩ := angular_weight_uniform K
  let D := (deg K+1)*k+deg K
  have hn : (1:ℝ) ≤ classNumber K := by exact_mod_cast classNumber_pos K
  refine ⟨(classNumber K:ℝ)*(B*A^(k+1)),D,one_le_mul_of_one_le_of_one_le hn
    (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hA)),?_⟩
  intro d hd χ hχ ψ L hψ ξ h
  choose r hr hc hs using hrep d hd
  rw [show (classNumber K:ℝ) * (B*A^(k+1)) * L * (d.absNorm:ℝ)^D =
    (classNumber K:ℝ) * (B*L*A^(k+1)*(d.absNorm:ℝ)^D) by ring]
  apply angular_smoothed_from_classes h hd hψ r hr hc
  intro C N hN
  have hx := Ideal.absNorm_pos_of_nonZeroDivisors (r C)
  have hy := CMGold.absNorm_pos hd
  have ht := hw d hd _ (hc C) χ hχ hψ _ (Nat.mul_pos hx hN)
  rw [Nat.cast_mul] at ht
  exact ht.trans (small_class_bound (by exact_mod_cast hx) (by exact_mod_cast hy)
    (mul_nonneg (zero_le_one.trans hB) (zero_le_one.trans hψ.one_le)) (hs C)
    (sub_le_self _ (by unfold smoothSaving; positivity)) N)

theorem angular_ray_dir_bound_uniform (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∃ D : ℕ, 1 ≤ C ∧ ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ χ : MulChar (𝓞 K ⧸ d) ℂ, χ ≠ 1 → ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      ∀ ξ, AngularRealizes χ ψ ξ → DirBound ξ (saving K) (C * L * (d.absNorm:ℝ)^D) := by
  obtain ⟨C,D,hC,hs⟩ := angular_ray_smooth_uniform K
  obtain ⟨B,hB,hsharp⟩ := ray_desmooth K
  refine ⟨B*C,D,one_le_mul_of_one_le_of_one_le hB hC,?_⟩
  intro d hd χ hχ ψ L hψ ξ h
  have hy : (1:ℝ) ≤ d.absNorm := by exact_mod_cast CMGold.absNorm_pos hd
  rw [mul_assoc B,mul_assoc B]
  exact hsharp ξ (h.norm_le hd hψ) _
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hψ.one_le) (one_le_pow₀ hy))
    (hs d hd χ hχ hψ ξ h)

theorem AngularRealizes.square (h : AngularRealizes χ ψ ξ) :
    AngularRealizes (χ^2) (fun z => ψ z ^ 2) (ξ*ξ) := by
  rw [pow_two,show (fun z => ψ z ^ 2) = ψ * ψ by funext z; exact pow_two _]
  exact h.mul h

theorem angular_square_dir_bound_uniform (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∃ D : ℕ, 1 ≤ C ∧ ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ χ : MulChar (𝓞 K ⧸ d) ℂ, χ ^ 2 ≠ 1 → ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      ∀ ξ, AngularRealizes χ ψ ξ →
      DirBound ξ (saving K) (C * L * (d.absNorm:ℝ)^D) ∧
      DirBound (ξ*ξ) (saving K) (C * L * (d.absNorm:ℝ)^D) := by
  obtain ⟨B,D,hB,h⟩ := angular_ray_dir_bound_uniform K
  refine ⟨2*B,D,one_le_mul_of_one_le_of_one_le (by norm_num) hB,?_⟩
  intro d hd χ hχ ψ L hψ ξ hξ
  have hχ' : χ ≠ 1 := by rintro rfl; exact hχ (one_pow _)
  have he : 2*B*L = B*(2*L) := by ring
  rw [he]
  have hψ' := hψ.enlarge (show L ≤ 2*L by linarith [hψ.one_le])
  exact ⟨h d hd χ hχ' hψ' ξ hξ,h d hd _ hχ hψ.square _ hξ.square⟩

open MaynardHeckeBoundary Filter

theorem angular_pair_bound (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∃ D : ℕ, 1 ≤ C ∧ ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ χ : MulChar (𝓞 K ⧸ d) ℂ, χ^2 ≠ 1 → ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      ∀ ξ, AngularRealizes χ ψ ξ →
      PairBound ξ (ξ*ξ) (saving K) (C*L*(d.absNorm:ℝ)^D) := by
  obtain ⟨C,D,hC,h⟩ := angular_square_dir_bound_uniform K
  refine ⟨C,D,hC,?_⟩
  intro d hd χ hχ ψ L hψ ξ hξ
  obtain ⟨h₁,h₂⟩ := h d hd χ hχ hψ ξ hξ
  have hy : (1:ℝ) ≤ d.absNorm := by exact_mod_cast CMGold.absNorm_pos hd
  exact ⟨one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hψ.one_le) (one_le_pow₀ hy),
    hξ.norm_le hd hψ,hξ.square.norm_le hd hψ.square,fun J _ => (pow_two (ξ J)).symm,h₁,h₂⟩

theorem angular_log_saving (K : Type) [Field K] [NumberField K] (ε : ℝ) (hε : 0 < ε)
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ χ : MulChar (𝓞 K ⧸ d) ℂ, χ^2 ≠ 1 → ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      ∀ ξ, AngularRealizes χ ψ ξ →
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*ξ J‖ ≤
        C * (L*(d.absNorm:ℝ))^ε * x / (Real.log x)^A := by
  obtain ⟨B,D,hB,h⟩ := angular_pair_bound K
  obtain ⟨hδ,hu⟩ := saving_bounds K
  let E := ε / ((D+1:ℕ):ℝ)
  have hE : 0 < E := by unfold E; positivity
  have hB0 := zero_lt_one.trans_le hB
  obtain ⟨C,hC,hc⟩ := nonquadratic_log_saving K hδ hu E hE A hA
  refine ⟨C * B^E,by positivity,?_⟩
  filter_upwards [hc,eventually_gt_atTop (1:ℝ)] with x hsum hx
  intro d hd χ hχ ψ L hψ ξ hξ
  have hL := hψ.one_le
  have hL0 := zero_lt_one.trans_le hL
  have hy : (1:ℝ) ≤ d.absNorm := by exact_mod_cast CMGold.absNorm_pos hd
  have hb : B*L*(d.absNorm:ℝ)^D ≤ B*(L*(d.absNorm:ℝ))^(D+1) := by
    rw [mul_assoc,mul_pow]
    have h₁ : L ≤ L^(D+1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ D+1 by omega)
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ (pow_le_pow_right₀ hy (Nat.le_succ _))
      (by positivity) (by positivity)) hB0.le
  have hpow : (B*L*(d.absNorm:ℝ)^D)^E ≤ B^E * (L*(d.absNorm:ℝ))^ε := by
    refine (Real.rpow_le_rpow (by positivity) hb hE.le).trans_eq ?_
    rw [Real.mul_rpow hB0.le (by positivity),← Real.rpow_natCast_mul (by positivity),
      show ((D+1 : ℕ):ℝ)*E = ε by unfold E; field_simp]
  apply (hsum _ _ _ (h d hd χ hχ hψ ξ hξ)).trans
  rw [mul_assoc C (B^E)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow hC.le) (zero_le_one.trans hx.le))
    (Real.rpow_nonneg (Real.log_pos hx).le _)

theorem angular_log_uniform (K : Type) [Field K] [NumberField K]
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ d : Ideal (𝓞 K), d ≠ 0 →
      (d.absNorm:ℝ) ≤ (Real.log x)^B → ∀ χ : MulChar (𝓞 K ⧸ d) ℂ, χ^2 ≠ 1 →
      ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L → L ≤ (Real.log x)^B →
      ∀ ξ, AngularRealizes χ ψ ξ →
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*ξ J‖ ≤ C * x / (Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := angular_log_saving K 1 zero_lt_one (B+B+A) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hx hx1
  intro d hd hnorm χ hχ ψ L hψ hL ξ hξ
  have hx0 := zero_lt_one.trans hx1
  have hl := Real.log_pos hx1
  have hL0 := zero_lt_one.trans_le hψ.one_le
  have hbound := hx d hd χ hχ hψ ξ hξ
  rw [Real.rpow_one, Real.rpow_add hl, Real.rpow_add hl] at hbound
  refine hbound.trans ?_
  calc
    _ ≤ C * ((Real.log x)^B * (Real.log x)^B) * x /
        ((Real.log x)^B * (Real.log x)^B * (Real.log x)^A) := by gcongr
    _ = _ := by field_simp

end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField Finset Filter CMGold MaynardClassOrbit MaynardIdealGrid
open scoped Classical Topology nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}
  {ψ : Arch K → ℂ} {L δ C : ℝ} {k : ℕ}

private def rawSum (ψ : Arch K → ℂ) (N : ℕ) := ∑' x : 𝓞 K, smWeight ψ N x

private def piece (ξ : Ideal (𝓞 K) →*₀ ℂ) (J : (Ideal (𝓞 K))⁰) (N : ℕ) : ℂ :=
  ∑ I ∈ classBall J N, (tri N I.absNorm : ℂ) * ξ I

private theorem raw_finite {N : ℕ} (hN : 1 ≤ N) :
    Function.HasFiniteSupport (smWeight ψ N) := by
  refine (ambient_weight_finite K hN).subset ?_
  intro x hx hz
  simp only [Function.mem_support,smWeight,mul_one] at hx hz
  exact hx (by rw [hz,zero_mul])

private theorem principal_realizes
    (h : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x)) :
    AngularRealizes (1 : MulChar (𝓞 K ⧸ (1:Ideal (𝓞 K))) ℂ) ψ ξ := by
  intro x hx
  rw [MulChar.one_apply ((unit_residue x).mpr isCoprime_one_right),one_mul,h x hx]

private theorem raw_dilate (hg : GridBound K δ C k) (hψ : GoodMode ψ L)
    {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) :
    ‖rawSum ψ (a^deg K * N) - (a:ℂ)^deg K * rawSum ψ N‖ ≤
      (a:ℝ)^deg K * (C*L) * (N:ℝ)^(1-δ) := by
  have ha' : (a:𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hr : 0 < (a:ℝ) := by exact_mod_cast ha
  have hreg (v : InfinitePlace K) :
      (a:ℝ) ≤ ‖emb (a:𝓞 K) v‖ ∧ ‖emb (a:𝓞 K) v‖ ≤ 1*(a:ℝ) := by simp [emb]
  have hbig : 1 ≤ nrm (a:𝓞 K) * N := by rw [nrm_natCast]; exact Nat.mul_pos (Nat.pow_pos ha) hN
  have hc := norm_finsum_sub_nrm_mul_le ha' (qRepNat K ha) (qModMk_qRepNat K ha)
    (smWeight ψ (nrm (a:𝓞 K) * N)) (raw_finite hbig)
    (fun u => hg hψ hr le_rfl hreg (by rw [one_mul];exact ht_qRepNat_le K ha u) N hN)
  have hscale (x : 𝓞 K) :
      smWeight ψ (nrm (a:𝓞 K)*N) ((a:𝓞 K)*x) = smWeight ψ N x := by
    have he : emb ((a:𝓞 K)*x) = (a:ℝ) • emb x := by
      funext v; simp [emb,Complex.real_smul]
    have h₁ := scaled_weight N ha x
    simp only [smWeight,mul_one] at h₁
    rw [smWeight,smWeight,h₁]
    by_cases hx : x = 0
    · simp [hx,shape_zero]
    rw [he,hψ.scale _ (emb_ne_zero hx) _ hr]
  simp_rw [hscale] at hc
  unfold rawSum
  rw [nrm_natCast] at hbig
  rw [nrm_natCast,Nat.cast_pow,Nat.cast_pow,one_pow,mul_one,←mul_assoc] at hc
  rwa [tsum_eq_finsum (raw_finite hbig),tsum_eq_finsum (raw_finite hN)]

private theorem centered_shift (J : (Ideal (𝓞 K))⁰)
    [Fintype (𝓞 K ⧸ J.val)] (u : (𝓞 K ⧸ J.val) → 𝓞 K)
    (hu : ∀ a, Ideal.Quotient.mk J.val (u a) = a) (x : 𝓞 K) :
    ∑ a, ((if x-u a ∈ J.val then (1:ℂ) else 0) - (J.val.absNorm:ℂ)⁻¹) = 0 := by
  have he (a : 𝓞 K ⧸ J.val) : x-u a ∈ J.val ↔ Ideal.Quotient.mk J.val x = a :=
    Ideal.Quotient.eq.symm.trans (by rw [hu])
  have hn : (J.val.absNorm:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J).ne'
  have hcard : Fintype.card (𝓞 K ⧸ J.val) = J.val.absNorm := by
    rw [← Nat.card_eq_fintype_card,Ideal.absNorm_apply]; rfl
  simp only [he,sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ,
    nsmul_eq_mul,hcard,mul_inv_cancel₀ hn,sub_self]

private theorem centered_norm (J : (Ideal (𝓞 K))⁰) (x : 𝓞 K) :
    ‖(if x ∈ J.val then (1:ℂ) else 0) - (J.val.absNorm:ℂ)⁻¹‖ ≤ 1 := by
  have hn : 1 ≤ (J.val.absNorm:ℝ) := by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors J
  have hi := inv_le_one_of_one_le₀ hn
  by_cases hx : x ∈ J.val
  · rw [ite_eq_left hx,← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hi)]
    exact sub_le_self _ (by positivity)
  · rw [ite_eq_right hx,zero_sub,norm_neg,norm_inv,Complex.norm_natCast]
    exact hi

private theorem piece_vs_raw (hg : GridBound K δ C k) (hψ : GoodMode ψ L)
    (h : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x))
    (J : (Ideal (𝓞 K))⁰) {N : ℕ} (hN : 1 ≤ N) :
    ‖ξ J.val * piece ξ J N - (J.val.absNorm:ℂ)⁻¹ * rawSum ψ (J.val.absNorm*N)‖ ≤
      C * L * (J.val.absNorm:ℝ)^k * ((J.val.absNorm*N:ℕ):ℝ)^(1-δ) := by
  have hj := nonZeroDivisors.coe_ne_zero J
  let : Finite (𝓞 K ⧸ J.val) := Ring.HasFiniteQuotients.finiteQuotient hj
  let : Fintype (𝓞 K ⧸ J.val) := Fintype.ofFinite _
  obtain ⟨u,_,hu,hsize⟩ := bounded_lift_in_ideal hj (show (1:Ideal (𝓞 K)) ≠ 0 from one_ne_zero)
    isCoprime_one_left
  let χ := (1 : MulChar (𝓞 K ⧸ (1:Ideal (𝓞 K))) ℂ)
  let W := smWeight ψ (J.val.absNorm*N)
  let w := fun x : 𝓞 K => (if x ∈ J.val then (1:ℂ) else 0) - (J.val.absNorm:ℂ)⁻¹
  have hmass (x : 𝓞 K) : w x = latticeWeight χ J.val x - (J.val.absNorm:ℂ)⁻¹ := by
    simp [w,latticeWeight,χ,MulChar.one_apply ((unit_residue x).mpr isCoprime_one_right)]
  have hM := Nat.mul_pos (Ideal.absNorm_pos_of_nonZeroDivisors J) hN
  have hW : Function.HasFiniteSupport W := raw_finite hM
  have h₁ : Summable (fun x => latticeWeight χ J.val x * W x) :=
    summable_of_hasFiniteSupport (hW.mul_right _)
  have h₂ : Summable (fun x => (J.val.absNorm:ℂ)⁻¹ * W x) :=
    (summable_of_hasFiniteSupport hW).mul_left _
  have he :
      ξ J.val * piece ξ J N - (J.val.absNorm:ℂ)⁻¹ * rawSum ψ (J.val.absNorm*N) =
        ∑' x, w x * W x := by
    unfold piece rawSum
    rw [←angular_orbit_smoothed (principal_realizes h) one_ne_zero hψ J hN,
      ← tsum_mul_left,← h₁.tsum_sub h₂]
    exact tsum_congr fun x => by rw [hmass,sub_mul]
  rw [he]
  apply norm_tsum_le_of_shift_cancellation (centered_norm J) hW u (centered_shift J u hu)
  intro a
  have hH : 1 ≤ (J.val.absNorm:ℝ) := by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors J
  have hreg (v : InfinitePlace K) : 1 ≤ ‖emb (1:𝓞 K) v‖ ∧ ‖emb (1:𝓞 K) v‖ ≤ (J.val.absNorm:ℝ)*1 := by
    simpa using hH
  have ht : ht (u a) ≤ (J.val.absNorm:ℝ)*1 := by simpa using hsize a
  simpa only [W,nrm,map_one,Int.natAbs_one,one_mul] using hg hψ zero_lt_one hH hreg ht _ hM

private def scaleCost (C : ℝ) (k : ℕ) (J : (Ideal (𝓞 K))⁰) : ℝ :=
  C * (J.val.absNorm : ℝ)^(k+1)

private theorem cost_ge {J : (Ideal (𝓞 K))⁰} (hC : 1 ≤ C) : 1 ≤ scaleCost C k J :=
  one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors J))

private theorem compare (hg : GridBound K δ C k) (hC : 1 ≤ C) (hδ : 0 < δ) (hψ : GoodMode ψ L)
    (h : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x))
    (J : (Ideal (𝓞 K))⁰) {N : ℕ} (hN : 1 ≤ N) :
    ‖ξ J.val * piece ξ J N - (J.val.absNorm:ℂ)⁻¹ * rawSum ψ (J.val.absNorm*N)‖ ≤
      scaleCost C k J * L * (N:ℝ)^(1-δ) := by
  have hJ : 1 ≤ (J.val.absNorm:ℝ) := by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors J
  have hc := zero_le_one.trans hC
  have hl := zero_le_one.trans hψ.one_le
  refine (piece_vs_raw hg hψ h J hN).trans ?_
  rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le hJ (sub_le_self 1 hδ.le)) (by positivity))
    (by positivity : 0 ≤ C * L * (J.val.absNorm:ℝ)^k)).trans_eq ?_
  rw [scaleCost,pow_succ]
  ring

private theorem transfer {x y u v z : ℂ} {P Q R : ℝ} {n : ℕ} (hz : ‖z‖ = 1)
    (hx : ‖z*x-u‖ ≤ P) (hm : ‖u-(n:ℂ)*v‖ ≤ Q) (hy : ‖z*y-v‖ ≤ R) :
    ‖x-(n:ℂ)*y‖ ≤ P+Q+(n:ℝ)*R := by
  calc
    _ = ‖z*(x-(n:ℂ)*y)‖ := by rw [norm_mul,hz,one_mul]
    _ = ‖((z*x-u)+(u-(n:ℂ)*v)) - (n:ℂ)*(z*y-v)‖ := by congr 1; ring
    _ ≤ _ := by
      apply (norm_sub_le _ _).trans
      refine add_le_add ((norm_add_le _ _).trans (add_le_add hx hm)) ?_
      rw [norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)

private theorem piece_dilate (hg : GridBound K δ C k) (hC : 1 ≤ C) (hδ : 0 < δ)
    (hψ : GoodMode ψ L) (h : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x))
    (J : (Ideal (𝓞 K))⁰) {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) :
    ‖piece ξ J (a^deg K*N) - (a:ℂ)^deg K * piece ξ J N‖ ≤
      (a:ℝ)^deg K * (3*scaleCost C k J * L) * (N:ℝ)^(1-δ) := by
  let m := a^deg K
  let q := J.val.absNorm
  let D := scaleCost C k J
  let R := D*L*(N:ℝ)^(1-δ)
  have hc := zero_le_one.trans hC
  have hl := zero_le_one.trans hψ.one_le
  have hD : 1 ≤ D := cost_ge hC
  have hDn := zero_le_one.trans hD
  have h1 : 1 ≤ q := Ideal.absNorm_pos_of_nonZeroDivisors J
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast h1
  have hm : 1 ≤ m := Nat.pow_pos ha
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hnorm := (principal_realizes h).norm_of_coprime one_ne_zero hψ J isCoprime_one_right
  have hleft : ‖ξ J.val * piece ξ J (m*N) - (q:ℂ)⁻¹ * rawSum ψ (q*(m*N))‖ ≤ (m:ℝ)*R := by
    apply (compare hg hC hδ hψ h J (Nat.mul_pos hm hN)).trans
    rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    change D*L*((m:ℝ)^(1-δ)*(N:ℝ)^(1-δ)) ≤ _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le hm' (sub_le_self 1 hδ.le)) (by positivity))
      (mul_nonneg hDn hl)).trans_eq ?_
    unfold R
    ring
  have hmid : ‖(q:ℂ)⁻¹ * rawSum ψ (q*(m*N)) - (m:ℂ)*((q:ℂ)⁻¹ * rawSum ψ (q*N))‖ ≤ (m:ℝ)*R := by
    rw [mul_left_comm q m,mul_left_comm (m:ℂ),← mul_sub,norm_mul,norm_inv,Complex.norm_natCast]
    apply (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hq)).trans
    have hb := raw_dilate hg hψ ha (Nat.mul_pos h1 hN)
    rw [← Nat.cast_pow,← Nat.cast_pow, Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hb
    apply hb.trans
    have hqk : (q:ℝ)^(1-δ) ≤ (q:ℝ)^(k+1) :=
      (Real.rpow_le_self_of_one_le hq (sub_le_self 1 hδ.le)).trans
        (by simpa using pow_le_pow_right₀ hq (show 1 ≤ k+1 by omega))
    calc
      _ ≤ (m:ℝ) * (C*L) * ((q:ℝ)^(k+1)*(N:ℝ)^(1-δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqk (by positivity)) (by positivity)
      _ = _ := by unfold R D scaleCost q; ring
  have hright : ‖ξ J.val * piece ξ J N - (q:ℂ)⁻¹ * rawSum ψ (q*N)‖ ≤ R :=
    compare hg hC hδ hψ h J hN
  rw [← Nat.cast_pow,← Nat.cast_pow]
  refine (transfer hnorm hleft hmid hright).trans_eq ?_
  unfold R D m
  ring

private theorem pure_dilation (K : Type) [Field K] [NumberField K]
    (hg : GridBound K δ C k) (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x)) →
        DilationBound ξ δ (D*L) := by
  let A := fun i => 3*scaleCost C k (representative K i)
  refine ⟨max 1 (∑ i, A i),le_max_left ..,?_⟩
  intro ψ L hψ ξ h N a hN ha
  have hL := zero_le_one.trans hψ.one_le
  rw [smoothed_split ξ _ (representative K) mk_representative,
    smoothed_split ξ N (representative K) mk_representative,mul_sum,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, (a:ℝ)^deg K * (A i*L) * (N:ℝ)^(1-δ) :=
      sum_le_sum (fun i _ => piece_dilate hg hC hδ hψ h (representative K i) ha hN)
    _ ≤ _ := by
      rw [←sum_mul,← mul_sum,←sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right ..) hL) (by positivity)) (by positivity)

private theorem piece_twist (hg : GridBound K δ C k) (hC : 1 ≤ C) (hδ : 0 < δ)
    (hψ : GoodMode ψ L) (h : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x))
    {a : 𝓞 K} (ha : a ≠ 0) (J : (Ideal (𝓞 K))⁰) :
    ∃ E : ℝ, ∀ N : ℕ, 1 ≤ N →
      ‖piece ξ J (nrm a*N) - (nrm a:ℂ) * ψ (emb a) * piece ξ J N‖ ≤ E * (N:ℝ)^(1-δ) := by
  let A : (Ideal (𝓞 K))⁰ := ⟨spanI a,mem_nonZeroDivisors_of_ne_zero (mt spanI_eq_zero.mp ha)⟩
  let U := A*J
  let m := nrm a
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (mt nrm_eq_zero.mp ha)
  have hnorm : U.val.absNorm = m * J.val.absNorm := by
    change (spanI a*J.val).absNorm = _
    rw [map_mul,absNorm_spanI]
  have hclass : ClassGroup.mk0 U = ClassGroup.mk0 J := by
    have he : ClassGroup.mk0 A = 1 := (ClassGroup.mk0_eq_one_iff A.property).mpr ⟨⟨a,rfl⟩⟩
    exact (map_mul ClassGroup.mk0 A J).trans (by rw [he,one_mul])
  have hξ : ξ U.val = ψ (emb a)*ξ J.val := by
    change ξ (spanI a * J.val) = _
    rw [map_mul,h _ ha]
  refine ⟨scaleCost C k J*L*(m:ℝ)^(1-δ) + m*(scaleCost C k U*L),fun N hN => ?_⟩
  have ht := (principal_realizes h).norm_of_coprime one_ne_zero hψ J isCoprime_one_right
  have hleft := compare hg hC hδ hψ h J (Nat.mul_pos hm hN)
  have hright := compare hg hC hδ hψ h U hN
  have hs : piece ξ U N = piece ξ J N := by simp only [piece,classBall,hclass]
  rw [hs,hξ,mul_right_comm (ψ (emb a)) (ξ J.val),mul_comm _ (ξ J.val)] at hright
  have hmid : ‖(J.val.absNorm:ℂ)⁻¹ * rawSum ψ (J.val.absNorm*(m*N)) -
      (m:ℂ)*((U.val.absNorm:ℂ)⁻¹ * rawSum ψ (U.val.absNorm*N))‖ ≤ 0 := by
    have hm0 : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    have hscale : (m:ℂ) * ((m:ℂ) * (J.val.absNorm:ℂ))⁻¹ = (J.val.absNorm:ℂ)⁻¹ := by
      rw [mul_inv,←mul_assoc,mul_inv_cancel₀ hm0,one_mul]
    rw [hnorm,Nat.cast_mul,mul_assoc m,mul_left_comm J.val.absNorm m,
      ←mul_assoc (m:ℂ),hscale,sub_self,norm_zero]
  rw [mul_assoc (nrm a:ℂ)]
  refine (transfer ht hleft hmid hright).trans_eq ?_
  rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

private theorem smooth_twist (hg : GridBound K δ C k) (hC : 1 ≤ C) (hδ : 0 < δ)
    (hψ : GoodMode ψ L) (h : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x))
    {a : 𝓞 K} (ha : a ≠ 0) :
    ∃ E : ℝ, ∀ N : ℕ, 1 ≤ N →
      ‖smCount ξ (nrm a*N) - (nrm a:ℂ) * ψ (emb a) * smCount ξ N‖ ≤ E * (N:ℝ)^(1-δ) := by
  choose E hE using fun i => piece_twist hg hC hδ hψ h ha (representative K i)
  refine ⟨∑ i, E i, fun N hN => ?_⟩
  rw [smoothed_split ξ _ (representative K) mk_representative,
    smoothed_split ξ N (representative K) mk_representative,mul_sum,←sum_sub_distrib,sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => hE i N hN)

theorem pure_smoothed (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x)) →
      (∃ a : 𝓞 K, a ≠ 0 ∧ ψ (emb a) ≠ 1) →
      SmError ξ (1/((2*deg K:ℕ):ℝ)) (C*L) 0 := by
  obtain ⟨C,k,hC,_,hg⟩ := MaynardMixedGrid.grid_bound_explicit K
  have hdeg := deg_pos K
  have hδ : 0 < 1/((2*deg K:ℕ):ℝ) := by positivity
  obtain ⟨D,hD,hd⟩ := pure_dilation K hg hC hδ
  refine ⟨D,hD,?_⟩
  rintro ψ L hψ ξ h ⟨a,ha,hn⟩
  have hnorm := (principal_realizes h).norm_le one_ne_zero hψ
  obtain ⟨b,hb,ht⟩ := sm_limit hnorm hδ (one_le_mul_of_one_le_of_one_le hD hψ.one_le) (hd hψ ξ h)
  obtain ⟨E,hE⟩ := smooth_twist hg hC hδ hψ h ha
  have hm : 1 ≤ nrm a := Nat.pos_of_ne_zero (mt nrm_eq_zero.mp ha)
  rwa [sm_limit_zero_of_twist ht hm hn hδ hE] at hb

theorem pure_dir_bound (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x)) →
      (∃ a : 𝓞 K, a ≠ 0 ∧ ψ (emb a) ≠ 1) →
      DirBound ξ (1/(4*(deg K:ℝ))) (C*L) := by
  obtain ⟨C,hC,hc⟩ := pure_smoothed K
  obtain ⟨D,hD,hd⟩ := ray_desmooth K
  refine ⟨D*C,one_le_mul_of_one_le_of_one_le hD hC,?_⟩
  intro ψ L hψ ξ h hn
  rw [deg_eq K,mul_assoc]
  exact hd ξ ((principal_realizes h).norm_le one_ne_zero hψ) _
    (one_le_mul_of_one_le_of_one_le hC hψ.one_le) (hc hψ ξ h hn)

end
end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardClassChar Finset
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}
    {ξ : Ideal (𝓞 K) →*₀ ℂ} {ψ : Arch K → ℂ} {L : ℝ}

private theorem full_value {η : Ideal (𝓞 K) →*₀ ℂ}
    (h : AngularRealizes (1 : MulChar (𝓞 K ⧸ (1:Ideal (𝓞 K))) ℂ) ψ η)
    (x : 𝓞 K) (hx : x ≠ 0) : η (spanI x) = ψ (emb x) := by
  rw [h x hx,MulChar.one_apply ((unit_residue x).mpr isCoprime_one_right),one_mul]

theorem principal_angular_extension (hd : d ≠ 0) (hψ : GoodMode ψ L)
    (h : AngularRealizes (1 : MulChar (𝓞 K ⧸ d) ℂ) ψ ξ) :
    ∃ η : Ideal (𝓞 K) →*₀ ℂ, (∀ J, ‖η J‖ ≤ 1) ∧
      (∀ x : 𝓞 K, x ≠ 0 → η (spanI x) = ψ (emb x)) ∧
      ∀ J, J ≠ 0 → ξ J = if IsCoprime J d then η J else 0 := by
  have hu (u : (𝓞 K)ˣ) : ψ (emb (u:𝓞 K)) = 1 := by
    have he := h.unit u
    rwa [MulChar.one_apply (u.isUnit.map (Ideal.Quotient.mk d)), one_mul] at he
  obtain ⟨ρ,hρ⟩ := exists_angular_realizing (1 : MulChar (𝓞 K ⧸ (1:Ideal (𝓞 K))) ℂ) hψ
    (fun u => by rw [MulChar.one_apply (u.isUnit.map _),hu,one_mul])
  let τ : Ideal (𝓞 K) →*₀ ℂ :=
    { toFun := fun J => ξ J / ρ J
      map_zero' := by rw [map_zero,zero_div]
      map_one' := by rw [map_one,map_one,div_one]
      map_mul' := fun J I => by rw [map_mul,map_mul,mul_div_mul_comm] }
  have hr : Realizes (1 : MulChar (𝓞 K ⧸ d) ℂ) τ := by
    intro x hx
    change ξ (spanI x) / ρ (spanI x) = _
    rw [h _ hx,full_value hρ x hx,mul_div_cancel_right₀ _ (angular_mode_ne_zero hψ hx)]
  obtain ⟨χ,hχ⟩ := principal_descent hd hr
  have hη := hρ.twist χ
  refine ⟨_,hη.norm_le one_ne_zero hψ,full_value hη,fun I hi => ?_⟩
  by_cases hc : IsCoprime I d
  · have hρ0 := (hρ.support hψ hi).mpr isCoprime_one_right
    rw [ite_eq_left hc]
    change ξ I = idealTwist χ I * ρ I
    rw [hχ I ((hr.support hi).mpr hc)]
    exact (div_mul_cancel₀ _ hρ0).symm
  · rw [ite_eq_right hc]
    exact by_contra (fun hn => hc ((h.support hψ hi).mp hn))

private theorem indicator_coprime (hd : d ≠ 0) (I : Ideal (𝓞 K)) :
    (if IsCoprime I d then (1:ℂ) else 0) =
      ∑ D ∈ idealDivisors d, if D ∣ I then (idealMu D:ℂ) else 0 := by
  have hne : I ⊔ d ≠ 0 := by
    intro he
    exact hd (le_bot_iff.mp (le_sup_right.trans_eq he))
  have he : (idealDivisors d).filter (fun D => D ∣ I) = idealDivisors (I ⊔ d) := by
    ext D
    simp only [mem_filter,mem_idealDivisors hd,mem_idealDivisors hne,Ideal.dvd_iff_le,sup_le_iff,and_comm]
  rw [←sum_filter,he,← Int.cast_sum,sum_idealDivisors_idealMu hne,Ideal.one_eq_top,
    Ideal.isCoprime_iff_sup_eq]
  split <;> simp

private theorem multiple_sum (ξ : Ideal (𝓞 K) →*₀ ℂ) {D : Ideal (𝓞 K)} (hD : D ≠ 0) (N : ℕ) :
    (∑ I ∈ idealBall K N with D ∣ I, ξ I) =
      ξ D * ∑ J ∈ idealBall K (N/D.absNorm), ξ J := by
  have hmem (J : Ideal (𝓞 K)) :
      J ∈ idealBall K (N/D.absNorm) ↔ D*J ∈ idealBall K N := by
    rw [mem_idealBall,mem_idealBall,Nat.le_div_iff_mul_le (CMGold.absNorm_pos hD), map_mul,
      mul_comm J.absNorm,mul_ne_zero_iff,and_iff_right hD]
  symm
  rw [mul_sum]
  apply sum_bij (fun J _ => D*J)
  · exact fun J hj => mem_filter.mpr ⟨(hmem J).mp hj,dvd_mul_right ..⟩
  · exact fun _ _ _ _ he => mul_left_cancel₀ hD he
  · intro I hi
    obtain ⟨hb,J,rfl⟩ := mem_filter.mp hi
    exact ⟨J,(hmem J).mpr hb,rfl⟩
  · exact fun _ _ => (map_mul ξ _ _).symm

theorem restricted_sum (hd : d ≠ 0) {η : Ideal (𝓞 K) →*₀ ℂ}
    (h : ∀ J, J ≠ 0 → ξ J = if IsCoprime J d then η J else 0) (N : ℕ) :
    (∑ J ∈ idealBall K N, ξ J) = ∑ D ∈ idealDivisors d,
      (idealMu D:ℂ) * η D * ∑ I ∈ idealBall K (N/D.absNorm), η I := by
  have he (J : Ideal (𝓞 K)) (hJ : J ∈ idealBall K N) :
      ξ J = ∑ D ∈ idealDivisors d, (idealMu D:ℂ) * (if D ∣ J then η J else 0) := by
    rw [h J (mem_idealBall.mp hJ).1]
    have hh := congrArg (fun a : ℂ => a*η J) (indicator_coprime hd J)
    simp only [sum_mul,ite_mul,one_mul,zero_mul] at hh
    simpa only [mul_ite,mul_zero] using hh
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro D hD
  have hD0 := ne_zero_of_dvd_ne_zero hd ((mem_idealDivisors hd).mp hD)
  rw [← mul_sum,←sum_filter,multiple_sum η hD0,mul_assoc]

theorem dir_bound_restrict (hd : d ≠ 0) {η : Ideal (𝓞 K) →*₀ ℂ} {δ B : ℝ}
    (hu : δ ≤ 1) (hb : 0 ≤ B) (hη : ∀ J, ‖η J‖ ≤ 1) (hD : DirBound η δ B)
    (h : ∀ J, J ≠ 0 → ξ J = if IsCoprime J d then η J else 0) :
    DirBound ξ δ (B * (idealDivisors d).card) := by
  intro N hN
  rw [restricted_sum hd h]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _D ∈ idealDivisors d, B*(N:ℝ)^(1-δ) := by
      apply sum_le_sum
      intro D _
      have hm : ‖(idealMu D:ℂ) * η D‖ ≤ 1 := by
        rw [norm_mul,Complex.norm_intCast]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast idealMu_abs_le_one D)).trans (hη D)
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) hm).trans
      rcases Nat.eq_zero_or_pos (N/D.absNorm) with hz | hp
      · have he : idealBall K 0 = ∅ := by
          ext I
          simp only [mem_idealBall,notMem_empty,iff_false]
          exact fun ht => (CMGold.absNorm_pos ht.1).not_ge ht.2
        rw [hz,he,sum_empty,norm_zero]
        positivity
      exact (hD _ hp).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.div_le_self ..))
          (sub_nonneg.mpr hu)) hb)
    _ = _ := by rw [sum_const,nsmul_eq_mul];ring

theorem principal_angular_dir_bound_uniform (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L → (∃ a : 𝓞 K, a ≠ 0 ∧ ψ (emb a) ≠ 1) →
      ∀ ξ, AngularRealizes (1 : MulChar (𝓞 K ⧸ d) ℂ) ψ ξ →
      DirBound ξ (saving K) (C * L * (d.absNorm:ℝ)) := by
  obtain ⟨C,hC,hc⟩ := pure_dir_bound K
  obtain ⟨A,hA⟩ := (tendsto_card_idealBall_div K).bddAbove_range
  let M := max 1 A
  have hM : 1 ≤ M := le_max_left ..
  refine ⟨C*M,one_le_mul_of_one_le_of_one_le hC hM,?_⟩
  intro d hd ψ L hψ hn ξ h
  obtain ⟨η,hη,hfull,hag⟩ := principal_angular_extension hd hψ h
  have hp : 0 < (d.absNorm:ℝ) := Nat.cast_pos.mpr (CMGold.absNorm_pos hd)
  have hcount : ((idealDivisors d).card:ℝ) ≤ M * d.absNorm := by
    apply le_trans (Nat.cast_le.mpr (card_le_card (filter_subset ..)))
    exact (div_le_iff₀ hp).mp ((hA (Set.mem_range_self _)).trans (le_max_right ..))
  have hb : 0 ≤ C * L := mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans hψ.one_le)
  have hs : DirBound η (saving K) (C*L) := by
    simpa only [saving,deg_eq] using hc hψ η hfull hn
  have hrestr := dir_bound_restrict hd ((saving_bounds K).2.trans (by norm_num)) hb hη hs hag
  intro N hN
  apply (hrestr N hN).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left hcount hb).trans_eq (by ring)

theorem angular_dir_bound (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∃ D : ℕ, 1 ≤ C ∧ ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ (χ : MulChar (𝓞 K ⧸ d) ℂ) {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      (χ ≠ 1 ∨ ∃ a : 𝓞 K, a ≠ 0 ∧ ψ (emb a) ≠ 1) →
      ∀ ξ, AngularRealizes χ ψ ξ → DirBound ξ (saving K) (C*L*(d.absNorm:ℝ)^D) := by
  obtain ⟨A,hA,hp⟩ := principal_angular_dir_bound_uniform K
  obtain ⟨B,D,hB,hn⟩ := angular_ray_dir_bound_uniform K
  refine ⟨max A B,D+1,hA.trans (le_max_left ..),?_⟩
  intro d hd χ ψ L hψ hmode ξ hξ N hN
  have hl := zero_le_one.trans hψ.one_le
  have hm : (1:ℝ) ≤ d.absNorm := by exact_mod_cast CMGold.absNorm_pos hd
  have hc := zero_le_one.trans (hA.trans (le_max_left A B))
  by_cases hχ : χ = 1
  · subst χ
    apply (hp d hd hψ (hmode.resolve_left (not_not.mpr rfl)) ξ hξ N hN).trans
    have hpow : (d.absNorm:ℝ) ≤ (d.absNorm:ℝ)^(D+1) := by
      simpa using pow_le_pow_right₀ hm (show 1 ≤ D+1 by omega)
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left ..) hl)
      hpow (Nat.cast_nonneg _) (mul_nonneg hc hl)) (by positivity)
  · apply (hn d hd χ hχ hψ ξ hξ N hN).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) hl)
      (pow_le_pow_right₀ hm (Nat.le_succ D)) (by positivity) (mul_nonneg hc hl)) (by positivity)

open MaynardHeckeBoundary Filter

theorem angular_pair_bound_of_mode (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∃ D : ℕ, 1 ≤ C ∧ ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ (χ : MulChar (𝓞 K ⧸ d) ℂ) {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      (χ^2 ≠ 1 ∨ ∃ a : 𝓞 K, a ≠ 0 ∧ ψ (emb a)^2 ≠ 1) →
      ∀ ξ, AngularRealizes χ ψ ξ →
        PairBound ξ (ξ*ξ) (saving K) (C*L*(d.absNorm:ℝ)^D) := by
  obtain ⟨C,D,hC,hb⟩ := angular_dir_bound K
  have h2 : 1 ≤ 2*C := by linarith
  refine ⟨2*C,D,h2,?_⟩
  intro d hd χ ψ L hψ hmode ξ hξ
  have hm : χ ≠ 1 ∨ ∃ a : 𝓞 K, a ≠ 0 ∧ ψ (emb a) ≠ 1 := by
    rcases hmode with h | ⟨a,ha,h⟩
    · exact Or.inl fun he => h (by rw [he,one_pow])
    · exact Or.inr ⟨a,ha,fun he => h (by rw [he,one_pow])⟩
  have hy : (1:ℝ) ≤ d.absNorm := by exact_mod_cast CMGold.absNorm_pos hd
  have hψ' := hψ.enlarge (show L ≤ 2*L by linarith [hψ.one_le])
  rw [show 2*C*L = C*(2*L) by ring]
  exact ⟨one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hψ'.one_le)
    (one_le_pow₀ hy),hξ.norm_le hd hψ,hξ.square.norm_le hd hψ.square,
    fun J _ => (sq (ξ J)).symm,hb d hd χ hψ' hm _ hξ,hb d hd _ hψ.square hmode _ hξ.square⟩

theorem angular_log_uniform_of_mode (K : Type) [Field K] [NumberField K]
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ d : Ideal (𝓞 K), d ≠ 0 →
      (d.absNorm:ℝ) ≤ (Real.log x)^B →
      ∀ (χ : MulChar (𝓞 K ⧸ d) ℂ) {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      L ≤ (Real.log x)^B → (χ^2 ≠ 1 ∨ ∃ a : 𝓞 K, a ≠ 0 ∧ ψ (emb a)^2 ≠ 1) →
      ∀ ξ, AngularRealizes χ ψ ξ →
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*ξ J‖ ≤ C*x/(Real.log x)^A := by
  obtain ⟨M,D,hM,hb⟩ := angular_pair_bound_of_mode K
  obtain ⟨hδ,hu⟩ := saving_bounds K
  obtain ⟨C,hC,h⟩ := nonquadratic_log_uniform K hδ hu A (1+B+B*D) hA (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,Real.tendsto_log_atTop.eventually_ge_atTop M] with x hx hlog
  intro d hd hdX χ ψ L hψ hL hm ξ hξ
  apply hx _ _ _ (hb d hd χ hψ hm ξ hξ)
  have hl := zero_lt_one.trans_le (hM.trans hlog)
  have h0 := zero_le_one.trans hψ.one_le
  rw [Real.rpow_add hl,Real.rpow_add hl,Real.rpow_one,Real.rpow_mul_natCast hl.le]
  exact mul_le_mul (mul_le_mul hlog hL h0 hl.le) (pow_le_pow_left₀ (Nat.cast_nonneg _) hdX _)
    (by positivity) (by positivity)

end MaynardFiniteRay
