import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEtaParityLipschitz
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPairedParityLoss.Partition

open MeasureTheory Set Filter FixedParityLipschitz
open scoped ComplexConjugate

/-!
# Mean-square cost of a disjoint pairing of primitive characters

Apply a two-parameter square inequality to complementary moments. Reflection
in both the index and the angle restores the same weighted square integral.
We optimize a single quadratic after summing over the whole matching.

The moment and polarization results are from the Goldbach project's
`AlpogeRouteRatiosSqrtConcentratedEtaParityLipschitz.lean` (bccccd2be).
The disjoint matching argument uses stardustlc666's `partition` from
`AlpogeRouteRatiosSqrtConcentratedPairedParityLoss/Partition.lean` (d644eb2ea).
-/

namespace PairedSquare
noncomputable section
open Finset

def coeff (ρ : ℝ) (j : ℕ) : ℝ := (Nat.choose 64 j : ℝ) * ρ ^ (2*(j : ℝ)-64)

def sq (ρ : ℝ) (F : Family) (θ : ℝ) : ℝ :=
  ∑ j ∈ range 65, coeff ρ j * ‖F j θ‖^2

def diff (F G : Family) : Family := fun j θ => F j θ - G j θ

def angular (f : ℝ → ℂ) := ∫ θ in Icc (-1 : ℝ) 1, (1-|θ|)*‖f θ‖^2

def cost (ρ : ℝ) (F : Family) : ℝ :=
  ∑ j ∈ range 65, coeff ρ j * angular (F j)

def val (F : Family) := ∫ θ in Icc (-1 : ℝ) 1, (1-|θ|) * block F θ

lemma young {ρ : ℝ} (hr : 0 < ρ) {j : ℕ} (hj : j ≤ 64) (x y : ℝ) :
    2 * (Nat.choose 64 j : ℝ) * x * y ≤
      coeff ρ j * x^2 + coeff ρ (64-j) * y^2 := by
  let a := ρ ^ ((j : ℝ) - 32)
  let b := ρ ^ (((64-j : ℕ) : ℝ) - 32)
  have hab : a*b = 1 := by
    unfold a b
    rw [← Real.rpow_add hr, Nat.cast_sub hj]
    norm_num
    ring_nf
    exact Real.rpow_zero _
  have ha : ρ^(2*(j : ℝ)-64) = a^2 := by
    rw [show 2*(j : ℝ)-64 = ((j : ℝ)-32) + (j-32 : ℝ) by ring, Real.rpow_add hr]
    change a*a = a^2
    ring
  have hb : ρ^(2*((64-j : ℕ) : ℝ)-64) = b^2 := by
    rw [show 2*((64-j : ℕ) : ℝ)-64 =
      (((64-j : ℕ) : ℝ)-32) + (((64-j : ℕ) : ℝ)-32) by ring, Real.rpow_add hr]
    change b*b = b^2
    ring
  unfold coeff
  rw [Nat.choose_symm hj, ha, hb]
  have aux := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.choose 64 j)) (sq_nonneg (a*x-b*y))
  linarith only [aux, congrArg (fun z : ℝ => 2*(Nat.choose 64 j : ℝ)*x*y*z) hab]

lemma pair_pt {ρ t : ℝ} (hr : 0 < ρ) (ht : 0 ≤ t) (F G : Family) (θ : ℝ) :
    -(t^2 * (sq ρ (diff F G) θ + sq ρ (diff F G) (-θ)) +
      4 * (sq ρ G θ + sq ρ F (-θ))) ≤ t * (block F θ - block G θ) := by
  have rev (H : Family) : sq ρ H (-θ) =
      ∑ j ∈ range 65, coeff ρ (64-j) * ‖H (64-j) (-θ)‖^2 :=
    (sum_range_reflect (fun j => coeff ρ j * ‖H j (-θ)‖^2) 65).symm
  rw [rev (diff F G), rev F]
  unfold sq block
  simp only [← sum_add_distrib, ← sum_sub_distrib, mul_sum, ← sum_neg_distrib]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range_succ_iff.mp hj
  have hp := pol_diff (left θ * F j θ) (right θ * F (64-j) (-θ))
    (left θ * G j θ) (right θ * G (64-j) (-θ))
  rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, norm_mul, norm_mul,
    left_unit, right_unit, one_mul, one_mul, one_mul, one_mul] at hp
  have hx := mul_le_mul_of_nonneg_left (abs_le.mp hp).1
    (mul_nonneg ht (Nat.cast_nonneg (α := ℝ) (Nat.choose 64 j)))
  have h1 := young hr hj' (t * ‖F j θ - G j θ‖) (2 * ‖F (64-j) (-θ)‖)
  have h2 := young hr hj' (2 * ‖G j θ‖) (t * ‖F (64-j) (-θ) - G (64-j) (-θ)‖)
  unfold diff
  linarith only [hx, h1, h2]

lemma solo_pt {ρ σ : ℝ} (hr : 0 < ρ) (hs : |σ| = 1) (F : Family) (θ : ℝ) :
    -(2 * (sq ρ F θ + sq ρ F (-θ))) ≤ σ * block F θ := by
  have rev : sq ρ F (-θ) =
      ∑ j ∈ range 65, coeff ρ (64-j) * ‖F (64-j) (-θ)‖^2 :=
    (sum_range_reflect (fun j => coeff ρ j * ‖F j (-θ)‖^2) 65).symm
  rw [rev]
  unfold sq block
  rw [← sum_add_distrib, mul_sum, ← sum_neg_distrib, mul_sum]
  apply sum_le_sum
  intro j hj
  apply (abs_le.mp _).1
  rw [abs_mul, hs, one_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hp := pol_bound (left θ * F j θ) (right θ * F (64-j) (-θ))
  rw [norm_mul, norm_mul, left_unit, right_unit, one_mul, one_mul] at hp
  apply (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (Nat.choose 64 j))).trans
  linarith only [young hr (mem_range_succ_iff.mp hj) ‖F j θ‖ ‖F (64-j) (-θ)‖]

def Good (F : Family) : Prop :=
  (∀ j, Measurable (F j)) ∧ ∃ A : ℕ → ℝ, ∀ j θ, ‖F j θ‖ ≤ A j

lemma Good.diff {F G : Family} (hf : Good F) (hg : Good G) : Good (diff F G) := by
  obtain ⟨fm, A, hA⟩ := hf
  obtain ⟨gm, B, hB⟩ := hg
  exact ⟨fun j => (fm j).sub (gm j), fun j => A j+B j, fun j θ =>
    (norm_sub_le _ _).trans (add_le_add (hA j θ) (hB j θ))⟩

def tent (f : ℝ → ℝ) (θ : ℝ) := (1-|θ|)*f θ

lemma tint {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-1 : ℝ) 1)) : IntegrableOn (tent f) (Icc (-1 : ℝ) 1) := by
  apply hf.bdd_mul (c := 1) (show AEStronglyMeasurable (fun θ : ℝ => 1-|θ|)
    (volume.restrict (Icc (-1 : ℝ) 1)) by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (abs_le.mpr hθ))]
  exact sub_le_self _ (abs_nonneg _)

lemma Good.bi {F : Family} (hf : Good F) : IntegrableOn (tent (block F)) (Icc (-1 : ℝ) 1) := by
  obtain ⟨fm,A,hA⟩ := hf
  apply tint
  refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    (block_meas fm).aestronglyMeasurable
    (4 * ∑ j ∈ range 65, FixedParityLipschitz.weight A A j) ?_
  exact Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact block_bound hA θ

lemma Good.ai {F : Family} (hf : Good F) (j : ℕ) :
    IntegrableOn (fun θ => (1-|θ|) * ‖F j θ‖^2) (Icc (-1 : ℝ) 1) := by
  obtain ⟨fm,A,hA⟩ := hf
  apply tint (f := fun θ => ‖F j θ‖^2)
  refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    (((fm j).norm.pow_const 2).aestronglyMeasurable) (A j ^ 2) ?_
  exact Eventually.of_forall fun θ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hA j θ) 2

lemma tent_sq (ρ : ℝ) (F : Family) (θ : ℝ) :
    tent (sq ρ F) θ = ∑ j ∈ range 65, coeff ρ j * ((1-|θ|) * ‖F j θ‖^2) := by
  rw [tent, sq, mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma Good.si {F : Family} (hf : Good F) (ρ : ℝ) : IntegrableOn (tent (sq ρ F)) (Icc (-1 : ℝ) 1) := by
  rw [funext (tent_sq ρ F)]
  exact integrable_finsetSum _ fun j _ => (hf.ai j).const_mul (coeff ρ j)

lemma Good.sn {F : Family} (hf : Good F) (ρ : ℝ) :
    IntegrableOn (fun θ => tent (sq ρ F) (-θ)) (Icc (-1 : ℝ) 1) := by
  simpa only [neg_Icc, neg_neg] using (hf.si ρ).comp_neg

lemma Good.eq {F : Family} (hf : Good F) (ρ : ℝ) :
    (∫ θ in (Icc (-1 : ℝ) 1), tent (sq ρ F) θ) = cost ρ F := by
  simp_rw [tent_sq]
  rw [integral_finsetSum _ (fun j _ => (hf.ai j).const_mul (coeff ρ j))]
  simp only [integral_const_mul, cost, angular]

lemma Good.rev {F : Family} (hf : Good F) (ρ : ℝ) :
    (∫ θ in (Icc (-1 : ℝ) 1), tent (sq ρ F) (-θ)) = cost ρ F := by
  rw [← hf.eq ρ, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_comp_neg, neg_neg]

lemma cost_nn {ρ : ℝ} (hr : 0 < ρ) (F : Family) : 0 ≤ cost ρ F := by
  apply sum_nonneg
  intro j _
  apply mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hr.le _))
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  exact mul_nonneg (sub_nonneg.mpr (abs_le.mpr hθ)) (sq_nonneg _)

lemma integrated_pair {ρ t : ℝ} (hr : 0 < ρ) (ht : 0 ≤ t) {F G : Family}
    (hf : Good F) (hg : Good G) :
    -(t^2 * cost ρ (diff F G) + 2*(cost ρ F + cost ρ G)) ≤
      t/2 * val F - t/2 * val G := by
  have hd := hf.diff hg
  have h := integral_mono_ae
    ((((hd.si ρ).add (hd.sn ρ)).const_mul (t^2)).add
      (((hg.si ρ).add (hf.sn ρ)).const_mul (4:ℝ))).neg
    ((hf.bi.sub hg.bi).const_mul t) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      have hh := mul_le_mul_of_nonneg_left (pair_pt hr ht F G θ)
        (sub_nonneg.mpr (abs_le.mpr hθ))
      simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, tent, abs_neg]
      linarith only [hh])
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply] at h
  have hab := integral_add (((hd.si ρ).add (hd.sn ρ)).const_mul (t^2))
    (((hg.si ρ).add (hf.sn ρ)).const_mul (4:ℝ))
  simp only [Pi.add_apply] at hab
  rw [integral_neg, hab,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add (hd.si ρ) (hd.sn ρ), integral_add (hg.si ρ) (hf.sn ρ),
    integral_sub hf.bi hg.bi, hd.eq, hd.rev, hg.eq, hf.rev] at h
  change -(t^2 * _ + 4 * _) ≤ t * (val F - val G) at h
  linarith only [h]

lemma integrated_solo {ρ σ : ℝ} (hr : 0 < ρ) (hs : |σ| = 1) {F : Family} (hf : Good F) :
    -(4 * cost ρ F) ≤ σ * val F := by
  have h := integral_mono_ae (((hf.si ρ).add (hf.sn ρ)).const_mul (2:ℝ)).neg
    (hf.bi.const_mul σ) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      have hh := mul_le_mul_of_nonneg_left (solo_pt hr hs F θ)
        (sub_nonneg.mpr (abs_le.mpr hθ))
      simp only [Pi.neg_apply, Pi.add_apply, tent, abs_neg]
      linarith only [hh])
  simp only [Pi.neg_apply, Pi.add_apply] at h
  rw [integral_neg, integral_const_mul, integral_const_mul, integral_add (hf.si ρ) (hf.sn ρ),
    hf.eq, hf.rev] at h
  change -(2 * _) ≤ σ * val F at h
  linarith only [h]

lemma optimize (D A X : ℝ) (hd : 0 ≤ D)
    (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ t^2 * D + 2*t*X + A) :
    -Real.sqrt (D*A) ≤ X := by
  by_cases hx : 0 ≤ X
  · exact (neg_nonpos.mpr (Real.sqrt_nonneg _)).trans hx
  have hn : 0 < -X := neg_pos.mpr (lt_of_not_ge hx)
  rcases hd.eq_or_lt with he|hp
  · have ha : 0 ≤ A := by simpa using h 0 le_rfl
    have h' := h ((A+1)/(2*(-X))) (by positivity)
    have hx0 : X ≠ 0 := ne_of_lt (lt_of_not_ge hx)
    have hy : 2*((A+1)/(2*(-X)))*X = -(A+1) := by field_simp
    rw [← he, mul_zero, zero_add, hy] at h'
    linarith
  · have h' := h (-X/D) (div_nonneg hn.le hd)
    field_simp at h'
    rw [neg_le]
    apply Real.le_sqrt_of_sq_le
    nlinarith

variable {ι : Type*}

lemma split_val (s : Finset ι) (sign : ι → ℝ) (F : ι → Family)
    (hf : ∀ i ∈ s, Good (F i)) :
    (∫ θ in (Icc (-1 : ℝ) 1), form s sign F θ) = ∑ i ∈ s, sign i * val (F i) := by
  have h (θ : ℝ) : form s sign F θ = ∑ i ∈ s, sign i * tent (block (F i)) θ := by
    rw [form, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp_rw [h]
  rw [integral_finsetSum _ (fun i hi => (hf i hi).bi.const_mul (sign i))]
  simp only [integral_const_mul, tent, val]

lemma combine [DecidableEq ι] {ρ : ℝ} (hr : 0 < ρ)
    (s : Finset ι) (p : Finset (ι × ι)) (sign : ι → ℝ) (F : ι → Family)
    (hu : ∀ v ∈ p, ∀ w ∈ p, v.1=w.1 ∨ v.2=w.2 → v=w)
    (hm : ∀ v ∈ p, v.1∈s ∧ v.2∈s ∧ sign v.1=1 ∧ sign v.2=(-1))
    (hs : ∀ i ∈ s, |sign i| = 1) (hf : ∀ i ∈ s, Good (F i)) :
    let rest := (s \ p.image Prod.fst) \ p.image Prod.snd
    let D := ∑ v ∈ p, cost ρ (diff (F v.1) (F v.2))
    let A := ∑ v ∈ p, ∑ j ∈ range 65, 2*coeff ρ j *
      (angular (F v.1 j) + angular (F v.2 j))
    let U := ∑ i ∈ rest, cost ρ (F i)
    0 ≤ 4*(Real.sqrt (D*A) + U) + ∫ θ in (Icc (-1 : ℝ) 1), form s sign F θ := by
  intro rest D A U
  rw [split_val s sign F hf]
  let V := ∑ i ∈ s, sign i*val (F i)
  have hA : A = ∑ v ∈ p, 2 * (cost ρ (F v.1) + cost ρ (F v.2)) := by
    apply sum_congr rfl
    intro v _
    unfold cost
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have hD : 0 ≤ D := sum_nonneg fun v _ => cost_nn hr _
  have main : -Real.sqrt (D*A) ≤ U + V/4 := by
    apply optimize _ _ _ hD
    intro t ht
    have hp := ConcentratedPairedLoss.partition s p sign (fun i => t/2 * val (F i))
      (fun v => t^2 * cost ρ (diff (F v.1) (F v.2)) + 2*(cost ρ (F v.1) + cost ρ (F v.2)))
      (fun i => 2*t*cost ρ (F i)) hu hm
      (fun v hv => integrated_pair hr ht (hf _ (hm v hv).1) (hf _ (hm v hv).2.1))
      (fun i hi => by
        have hi' := mul_le_mul_of_nonneg_left (integrated_solo hr (hs i hi) (hf i hi))
          (div_nonneg ht (show (0:ℝ) ≤ 2 by norm_num))
        linarith only [hi'])
    have hV : (∑ i ∈ s, sign i * (t/2 * val (F i))) = t/2 * V := by
      unfold V
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [sum_add_distrib, ← hA, ← mul_sum, ← mul_sum, hV] at hp
    change -(t^2 * D + A + 2*t*U) ≤ t/2 * V at hp
    linarith only [hp]
  change 0 ≤ 4*(Real.sqrt (D*A) + U) + V
  linarith only [main]

end
end PairedSquare

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPairedMeanSquareLoss : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
    let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
    let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
      deriv χ.LFunction z / χ.LFunction z
    let K := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) =>
      (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
    let m := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R γ : ℝ) =>
      if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R then M q χ γ else 0
    let Z := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R u : ℝ) =>
      ∑' γ : ℝ, (m q χ R γ : ℂ)*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let B := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η u : ℝ) =>
      let a : ℝ := (P q χ).re
      let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
      let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
      (e : ℂ)*Z q χ R u+(b : ℂ)
    let T := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η y : ℝ) =>
      let a := P q χ
      let s := point η y
      let S := point (5/2) y
      (G ((S+a)/2)-G ((s+a)/2))/2 +
        ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R
          then K q χ η y γ else 0
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((x^64*Real.exp (84*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let J := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        B q χ R η u *
          ((x^(1+η+(j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let realForm := fun (q N : ℕ) [NeZero q] (R η θ : ℝ) =>
      (1-|θ|) * ∑ χ ∈ prim q, (χ (-1 : ZMod q)).re *
        ∑ j ∈ Finset.range 65,
          let x := Complex.exp (-((Real.pi*θ : ℝ) : ℂ)*Complex.I)*J q N χ j R η θ
          let y := Complex.exp (((Real.pi*θ : ℝ) : ℂ)*Complex.I)*J q N χ (64-j) R η (-θ)
          (Nat.choose 64 j : ℝ)*(‖x+y‖^2-‖x-y‖^2)
    let Jn := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      (((N : ℝ)^η : ℝ) : ℂ)*J q N χ j R η θ
    let wj := fun (ρ : ℝ) (j : ℕ) =>
      (Nat.choose 64 j : ℝ)*ρ^(2*(j : ℝ)-64)
    let avg := fun (f : ℝ → ℂ) =>
      ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, (1-|θ|)*‖f θ‖^2
    GRH → ∀ (q N : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (R η ρ : ℝ), 0 ≤ R → 0 < η → η ≤ 1/16 → 0 < ρ →
      ∀ (pairs : Finset (DirichletCharacter ℂ q × DirichletCharacter ℂ q)),
        (∀ v ∈ pairs, ∀ u ∈ pairs, v.1 = u.1 ∨ v.2 = u.2 → v = u) →
        (∀ v ∈ pairs, v.1 ∈ prim q ∧ v.2 ∈ prim q ∧
          v.1 (-1 : ZMod q) = 1 ∧ v.2 (-1 : ZMod q) = -1) →
        let rest := (prim q \ pairs.image Prod.fst) \ pairs.image Prod.snd
        let Jfixed := fun χ j => Jn q N χ j R η
        let lossD := ∑ v ∈ pairs, ∑ j ∈ Finset.range 65, wj ρ j*
          avg (fun θ => Jfixed v.1 j θ-Jfixed v.2 j θ)
        let lossA := ∑ v ∈ pairs, ∑ j ∈ Finset.range 65, 2*wj ρ j*
          (avg (Jfixed v.1 j)+avg (Jfixed v.2 j))
        let lossU := ∑ χ ∈ rest, ∑ j ∈ Finset.range 65, wj ρ j*avg (Jfixed χ j)
        0 ≤ 4*(Real.sqrt (lossD*lossA)+lossU)+
          (N : ℝ)^(2*η)*(∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, realForm q N R η θ)) := by
  classical
  dsimp only
  intro _ q N _ _ hN R η ρ _ he he' hr pairs hu hm
  let s := Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
  let sign := fun χ : DirichletCharacter ℂ q => (χ (-1 : ZMod q)).re
  let a := fun χ : DirichletCharacter ℂ q =>
    (if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1).re
  let m := fun (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
    let z : ℂ := ((1/2+(0:ℝ) : ℝ) : ℂ)+(γ : ℂ)*Complex.I
    if χ.completedLFunction z = 0 ∧ |γ| ≤ R then
      (analyticOrderAt χ.completedLFunction z).toNat else 0
  let J := fun χ => raw (N : ℝ) (a χ) (m χ) η
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have signs : ∀ χ ∈ s, |sign χ| = 1 := by
    intro χ _
    rcases χ.even_or_odd with h | h
    · change χ (-1) = 1 at h
      simp [sign,h]
    · change χ (-1) = -1 at h
      simp [sign,h]
  have matchSign : ∀ v ∈ pairs, v.1 ∈ s ∧ v.2 ∈ s ∧ sign v.1 = 1 ∧ sign v.2 = -1 := by
    intro v hv
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hm v hv
    exact ⟨h₁,h₂,by simp [sign,h₃],by simp [sign,h₄]⟩
  have regular : ∀ χ ∈ s, PairedSquare.Good (scale ((N : ℝ)^η) (J χ)) := by
    intro χ _
    have ha : 0 ≤ a χ := by unfold a; split <;> simp
    refine ⟨fun j => measurable_const.mul (raw_meas _ _ _ _ j), amp (m χ), ?_⟩
    exact fun j θ => (raw_bounds (m χ) hn ha he he' he he' j θ).1
  have h := PairedSquare.combine hr s pairs sign (fun χ => scale ((N : ℝ)^η) (J χ))
    hu matchSign signs regular
  dsimp only at h
  rw [scaled_integral hn s sign J η] at h
  simp only [PairedSquare.cost, PairedSquare.coeff, PairedSquare.diff, PairedSquare.angular,
    form, block, pol, left, right, scale, J, raw, EtaMoment.J, EtaMoment.weight,
    ZeroLaplace.gap, ZeroLaplace.density, AnchoredDecay.X, AnchoredDecay.c,
    waveSum, ZeroLaplace.wave, sign, a, m, s, mul_assoc] at h ⊢
  exact h
