import Mathlib

section

/-! Slices of the standard simplex. Splitting off the first coordinate
gives a polynomial cross-section in the remaining length. -/
noncomputable section
namespace WangS7.Poly
open MeasureTheory Set Finset

private def octant (n : ℕ) (t : ℝ) :=
  {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t}

private theorem slice_integral (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ s : ℝ in Set.Icc 0 t, ENNReal.ofReal ((t-s)^n/(n.factorial:ℝ))) =
      ENNReal.ofReal (t^(n+1)/((n+1).factorial:ℝ)) := by
  have hc : Continuous (fun s : ℝ => (t-s)^n/(n.factorial:ℝ)) := by fun_prop
  have hi : IntegrableOn (fun s : ℝ => (t-s)^n/(n.factorial:ℝ)) (Set.Icc 0 t) :=
    hc.continuousOn.integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Set.Icc 0 t)] (fun s : ℝ => (t-s)^n/(n.factorial:ℝ)) :=
    ae_restrict_of_forall_mem measurableSet_Icc fun s hs =>
      div_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) _) (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht,intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^n),sub_self,sub_zero,
    integral_pow,Nat.factorial_succ]
  rw [zero_pow (Nat.succ_ne_zero n),sub_zero,div_div]
  push_cast
  rfl

private theorem volume_octant (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    volume (octant n t) ≤ ENNReal.ofReal (t^n/(n.factorial:ℝ)) := by
  induction n generalizing t with
  | zero =>
    refine (measure_mono (subset_univ _)).trans ?_
    change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ ≤ _
    simp
  | succ n ih =>
    let W : Set (ℝ × (Fin n → ℝ)) :=
      (Prod.fst ⁻¹' Set.Icc 0 t ∩ Prod.snd ⁻¹' Set.Ici 0) ∩
      {z | ∑ i, z.2 i ≤ t-z.1}
    have hW : MeasurableSet W := by
      refine MeasurableSet.inter ((measurableSet_Icc.preimage measurable_fst).inter
        (measurableSet_Ici.preimage measurable_snd)) ?_
      exact measurableSet_le (by fun_prop) (by fun_prop)
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have he : MeasurePreserving E := volume_preserving_piFinSuccAbove _ _
    have hs : octant (n+1) t ⊆ E ⁻¹' W := by
      rintro x ⟨h₁,h₂⟩
      rw [Fin.sum_univ_succ] at h₂
      have hn := sum_nonneg (s := Finset.univ) fun i _ => h₁ (Fin.succ i)
      have h : (x 0,fun i : Fin n => x i.succ) ∈ W :=
        ⟨⟨⟨h₁ 0,by linarith only [h₂,hn]⟩,fun i => h₁ i.succ⟩,by
          change ∑ i : Fin n, x i.succ ≤ t-x 0
          linarith only [h₂]⟩
      change (x 0,fun i : Fin n => x ((0:Fin (n+1)).succAbove i)) ∈ W
      simpa only [Fin.zero_succAbove] using h
    refine (measure_mono hs).trans ?_
    rw [he.measure_preimage hW.nullMeasurableSet,Measure.volume_eq_prod,
      Measure.prod_apply hW,← slice_integral n ht,← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun s => ?_
    by_cases h : s ∈ Set.Icc (0:ℝ) t
    · rw [Set.indicator_of_mem h]
      exact (measure_mono (show Prod.mk s ⁻¹' W ⊆ octant n (t-s) from fun y hy =>
        ⟨hy.1.2,hy.2⟩)).trans (ih _ (sub_nonneg.mpr h.2))
    · have h₀ : Prod.mk s ⁻¹' W = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hy => h hy.1.1
      rw [Set.indicator_of_notMem h,h₀,measure_empty]

theorem standard_volume (n : ℕ) :
    MeasureTheory.volume {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} ≤
      ENNReal.ofReal (1/(n.factorial:ℝ)) := by
  simpa only [octant,one_pow] using volume_octant n 1 zero_le_one

end WangS7.Poly
end

end

section

/-! Change of variables on the standard simplex, including singular
affine maps. The identity for restricted measures follows directly
from the determinant formula on sets. -/
noncomputable section
namespace WangS7.Poly
open Finset MeasureTheory
open scoped ENNReal BigOperators
variable {n k : ℕ}


abbrev Vec (n : ℕ) := Fin n → ℝ

def standard (n : ℕ) : Set (Vec n) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

theorem standard_meas (n : ℕ) : MeasurableSet (standard n) := by
  have ht : MeasurableSet {x : Vec n | ∀ i, 0 ≤ x i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply _)
  exact ht.inter (measurableSet_le (show Measurable (fun x : Vec n => ∑ i, x i) by fun_prop) (show Measurable (fun _ : Vec n => (1:ℝ)) from measurable_const))

def push (q : Vec n) (A : Matrix (Fin n) (Fin n) ℝ) (t : Vec n) : Vec n :=
  A.mulVec t + q

theorem continuous_push (q : Vec n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (push q A) :=
  (A.toLin'.continuous_of_finiteDimensional).add continuous_const

theorem volume_push (q : Vec n) (A : Matrix (Fin n) (Fin n) ℝ) (S : Set (Vec n)) :
    volume (push q A '' S) = ENNReal.ofReal |A.det| * volume S := by
  rw [← measure_preimage_add_right volume q (push q A '' S)]
  have h : (fun t => t+q) ⁻¹' (push q A '' S) = A.toLin' '' S := by
    ext x
    simp [push,Set.mem_image,Matrix.toLin'_apply]
  rw [h, Measure.addHaar_image_linearMap,LinearMap.det_toLin']

theorem volume_push_restrict (q : Vec n) (A : Matrix (Fin n) (Fin n) ℝ) (S : Set (Vec n)) :
    volume.restrict (push q A '' S) =
      ENNReal.ofReal |A.det| • (volume.restrict S).map (push q A) := by
  ext U hU
  rw [Measure.restrict_apply hU,Measure.smul_apply,Measure.map_apply
    (continuous_push q A).measurable hU,
    Measure.restrict_apply ((continuous_push q A).measurable hU),smul_eq_mul]
  rw [← volume_push q A ((push q A) ⁻¹' U ∩ S)]
  congr 1
  ext y
  simp only [Set.mem_inter_iff,Set.mem_image,Set.mem_preimage]
  constructor
  · rintro ⟨hy,x,hx,rfl⟩
    exact ⟨x,⟨hy,hx⟩,rfl⟩
  · rintro ⟨x,⟨hy,hx⟩,rfl⟩
    exact ⟨hy,x,hx,rfl⟩

theorem integral_push (q : Vec n) (A : Matrix (Fin n) (Fin n) ℝ) (S : Set (Vec n))
    {f : Vec n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in push q A '' S, f x) =
      ENNReal.ofReal |A.det| * ∫⁻ t in S, f (push q A t) := by
  rw [volume_push_restrict,lintegral_smul_measure,lintegral_map hf
    (continuous_push q A).measurable,smul_eq_mul]

end WangS7.Poly
end

end

section

/-! Swap one coordinate of the standard simplex with its remaining
barycentric coordinate. The map is a volume preserving involution. -/
noncomputable section
namespace WangS7.Poly
open Finset MeasureTheory
open scoped ENNReal BigOperators
variable {n k : ℕ}


def mirror (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => if j = i then -1 else if j = k then 1 else 0

def swapAt (i : Fin n) (x : Vec n) : Vec n :=
  Function.update x i (1 - ∑ j, x j)

theorem mirror_mul (i : Fin n) (x : Vec n) :
    (mirror i).mulVec x = Function.update x i (-(∑ j, x j)) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [mirror,Matrix.mulVec,dotProduct]
  · simp [mirror,Matrix.mulVec,dotProduct,hj,Function.update_of_ne]

theorem sum_replaced (i : Fin n) (x : Vec n) (z : ℝ) :
    ∑ j, Function.update x i z j = z + (∑ j, x j) - x i := by
  rw [sum_update_of_mem (mem_univ i)]
  have h := sum_update_of_mem (mem_univ i) x (x i)
  rw [Function.update_eq_self] at h
  linarith only [h]

theorem mirror_twice (i : Fin n) : mirror i * mirror i = 1 := by
  have ha (x : Vec n) : (mirror i * mirror i).mulVec x = x := by
    rw [← Matrix.mulVec_mulVec,mirror_mul,mirror_mul,sum_replaced,Function.update_idem]
    simp
  ext j k
  have h := congrFun (ha (Pi.single k 1)) j
  simpa [Matrix.mulVec_single_one,Matrix.one_apply,Pi.single_apply] using h

theorem abs_det_mirror (i : Fin n) : |(mirror i).det| = 1 := by
  have h := congrArg Matrix.det (mirror_twice i)
  rw [Matrix.det_mul,Matrix.det_one] at h
  exact abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mpr (by
    rcases mul_eq_zero.mp (show ((mirror i).det-1)*((mirror i).det+1) = 0 by
      linarith only [h]) with h'|h'
    · left; linarith only [h']
    · right; linarith only [h'])

theorem swap_push (i : Fin n) : push (Pi.single i 1) (mirror i) = swapAt i := by
  funext x j
  by_cases h : j = i
  · subst j
    simp [push,mirror_mul,swapAt,sub_eq_add_neg,add_comm]
  · simp [push,mirror_mul,swapAt,Function.update_of_ne,h,Pi.single_apply]

theorem swap_image (i : Fin n) : swapAt i '' standard n = standard n := by
  have hs {x : Vec n} (hx : x ∈ standard n) : swapAt i x ∈ standard n := by
    refine ⟨fun j => ?_,?_⟩
    · by_cases h : j = i
      · subst j
        simpa [swapAt] using sub_nonneg.mpr hx.2
      · simpa [swapAt,h] using hx.1 j
    · unfold swapAt
      rw [sum_replaced]
      linarith only [hx.1 i]
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ => hs) (fun x hx => ?_)
  refine ⟨swapAt i x,hs hx,?_⟩
  unfold swapAt
  rw [sum_replaced,Function.update_idem]
  ring_nf
  simp

theorem equal_coord (i : Fin n) :
    (∫⁻ x in standard n, ENNReal.ofReal (x i)) =
      ∫⁻ x in standard n, ENNReal.ofReal (1-∑ j, x j) := by
  have h := integral_push (Pi.single i 1) (mirror i) (standard n)
    (f := fun x => ENNReal.ofReal (x i)) (by fun_prop)
  rw [swap_push,swap_image,abs_det_mirror] at h
  simpa [swapAt] using h

end WangS7.Poly
end

end

section

/-! Every barycentric coordinate has the same first moment.
This gives a quadrature upper bound for a convex weight. -/
noncomputable section
namespace WangS7.Poly
open Finset MeasureTheory
open scoped ENNReal BigOperators
variable {n k : ℕ}


def remMass (n : ℕ) := ∫⁻ x in standard n, ENNReal.ofReal (1 - ∑ j, x j)

theorem total_mass (n : ℕ) : ((n:ℝ≥0∞)+1)*remMass n = volume (standard n) := by
  have h : (∫⁻ x in standard n, (∑ i, ENNReal.ofReal (x i)) +
        ENNReal.ofReal (1 - ∑ j, x j)) = ∫⁻ _x in standard n, (1:ℝ≥0∞) := by
    refine setLIntegral_congr_fun (standard_meas n) fun x hx => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hx.1 i),← ENNReal.ofReal_add
      (sum_nonneg fun i _ => hx.1 i) (sub_nonneg.mpr hx.2)]
    simp
  rw [lintegral_add_right _ (by fun_prop),lintegral_finsetSum univ
    (f:=fun i (x : Vec n) => ENNReal.ofReal (x i)) (by intros; fun_prop)] at h
  simp_rw [equal_coord] at h
  rw [add_mul,one_mul]
  simpa [remMass,nsmul_eq_mul] using h

theorem rem_bound (n : ℕ) :
    remMass n ≤ ENNReal.ofReal (1/(n.succ.factorial:ℝ)) := by
  have h : ((n:ℝ≥0∞)+1)*remMass n ≤ ENNReal.ofReal (1/(n.factorial:ℝ)) := by
    rw [total_mass]
    exact standard_volume n
  have he : ENNReal.ofReal (1/(n.factorial:ℝ)) =
      ((n:ℝ≥0∞)+1) * ENNReal.ofReal (1/(n.succ.factorial:ℝ)) := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_one,← ENNReal.ofReal_add
      (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [he] at h
  have hz : (n:ℝ≥0∞)+1 ≠ 0 := by positivity
  have ht : (n:ℝ≥0∞)+1 ≠ ⊤ := by finiteness
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ ((n:ℝ≥0∞)+1)⁻¹ from bot_le)
  rwa [←mul_assoc,←mul_assoc,ENNReal.inv_mul_cancel hz ht,one_mul,one_mul] at h'

theorem coord_bound (i : Fin n) :
    (∫⁻ x in standard n, ENNReal.ofReal (x i)) ≤ ENNReal.ofReal (1/(n.succ.factorial:ℝ)) := by
  rw [equal_coord]
  exact rem_bound n

end WangS7.Poly
end

end

section

/-! Applying the weighted geometric mean inequality first to each
coordinate and then to the reciprocal products gives convexity of
the harmonic density on the positive orthant. -/
noncomputable section
namespace WangS7.Poly
open Finset MeasureTheory
open scoped ENNReal BigOperators
variable {n k : ℕ}


def density (x : Vec n) : ℝ := (∏ i, x i)⁻¹
def Positive (x : Vec n) : Prop := ∀ i, 0 < x i

theorem density_pos {x : Vec n} (hx : Positive x) : 0 < density x :=
  inv_pos.mpr (prod_pos fun i _ => hx i)

theorem density_meas (n : ℕ) : Measurable (fun x : Vec n => ENNReal.ofReal (density x)) := by
  unfold density
  fun_prop

private theorem power_product {x : Vec n} (hx : Positive x) (w : ℝ) (s : Finset (Fin n)) :
    (∏ i ∈ s, x i)^w = ∏ i ∈ s, (x i)^w := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,Real.mul_rpow (hx i).le
      (prod_nonneg (fun j _ => (hx j).le)),ih]

theorem eval_sum (u : Fin k → Vec n) (i : Fin n) :
    (∑ j, u j) i = ∑ j, u j i := Finset.sum_apply i univ u

theorem density_bound (w : Vec k) (z : Fin k → Vec n)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hz : ∀ i, Positive (z i)) :
    density (∑ i, w i • z i) ≤ ∑ i, w i * density (z i) := by
  have h (j : Fin n) : ∏ i, (z i j)^w i ≤ (∑ i, w i • z i) j := by
    rw [eval_sum]
    exact Real.geom_mean_le_arith_mean_weighted univ w (fun i => z i j)
      (fun i _ => hw i) hs (fun i _ => (hz i j).le)
  have h₁ : 0 < ∏ j, ∏ i, (z i j)^w i :=
    prod_pos fun j _ => prod_pos fun i _ => Real.rpow_pos_of_pos (hz i j) _
  have h₂ : ∏ j, ∏ i, (z i j)^w i ≤ ∏ j, (∑ i, w i • z i) j :=
    prod_le_prod₀ (fun j _ => prod_nonneg fun i _ => Real.rpow_nonneg (hz i j).le _)
      (fun j _ => h j)
  refine le_trans (inv_anti₀ h₁ h₂) ?_
  rw [prod_comm,←prod_inv_distrib]
  have he (i : Fin k) : (∏ j, (z i j)^w i)⁻¹ = (density (z i))^w i := by
    rw [←power_product (hz i),density,Real.inv_rpow (prod_nonneg fun j _ => (hz i j).le)]
  simp_rw [he]
  exact Real.geom_mean_le_arith_mean_weighted univ w (fun i => density (z i))
    (fun i _ => hw i) hs (fun i _ => (density_pos (hz i)).le)

def edges (q : Vec n) (v : Fin k → Vec n) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j => v j i - q i

theorem push_eq (q : Vec n) (v : Fin n → Vec n) (t : Vec n) :
    push q (edges q v) t = (1 - ∑ i, t i) • q + ∑ i, t i • v i := by
  ext i
  simp only [push,edges,Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,eval_sum,sub_mul,sum_sub_distrib,←mul_sum]
  simp_rw [mul_comm (t _) (v _ i)]
  ring

theorem density_push {q : Vec n} {v : Fin n → Vec n} {t : Vec n}
    (hq : Positive q) (hv : ∀ i, Positive (v i)) (ht : t ∈ standard n) :
    density (push q (edges q v) t) ≤
      (1 - ∑ i, t i) * density q + ∑ i, t i * density (v i) := by
  let w : Vec (n+1) := Fin.cons (1 - ∑ i, t i) t
  let z : Fin (n+1) → Vec n := Fin.cons q v
  have hw (i) : 0 ≤ w i := by
    cases i using Fin.cases with
    | zero => exact sub_nonneg.mpr ht.2
    | succ i => exact ht.1 i
  have hs : ∑ i, w i = 1 := by simp [w,Fin.sum_univ_succ]
  have hz (i) : Positive (z i) := by
    cases i using Fin.cases with
    | zero => exact hq
    | succ i => exact hv i
  rw [push_eq]
  simpa only [Fin.sum_univ_succ,w,z,Fin.cons_zero,Fin.cons_succ] using density_bound w z hw hs hz

end WangS7.Poly
end

end

section

/-! The measure with reciprocal product density of an affine simplex
is at most the volume times the mean density at its vertices. -/
noncomputable section
namespace WangS7.Poly
open Finset MeasureTheory
open scoped ENNReal BigOperators
variable {n k : ℕ}


def content (S : Set (Vec n)) := ∫⁻ x in S, ENNReal.ofReal (density x)

theorem content_mono {S T : Set (Vec n)} (h : S ⊆ T) : content S ≤ content T :=
  lintegral_mono_set h

theorem content_union (S T : Set (Vec n)) : content (S ∪ T) ≤ content S + content T := by
  unfold content
  rw [← lintegral_add_measure]
  exact lintegral_mono' (Measure.restrict_union_le _ _) le_rfl

theorem vertex_average {w : Vec n} {c : ℝ} (hc : 0 ≤ c) (hw : ∀ i, 0 ≤ w i) :
    (∫⁻ t in standard n, ENNReal.ofReal c * ENNReal.ofReal (1-∑ i, t i) +
      ∑ i, ENNReal.ofReal (w i) * ENNReal.ofReal (t i)) ≤
    ENNReal.ofReal ((c + ∑ i, w i) / (n.succ.factorial:ℝ)) := by
  rw [lintegral_add_left (by fun_prop),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum univ (f := fun i (t : Vec n) => ENNReal.ofReal (w i) *
      ENNReal.ofReal (t i)) (by intros; fun_prop)]
  have hi (i : Fin n) :
      (∫⁻ t in standard n, ENNReal.ofReal (w i) * ENNReal.ofReal (t i)) ≤
      ENNReal.ofReal (w i) * ENNReal.ofReal (1/(n.succ.factorial:ℝ)) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_of_nonneg_left (coord_bound i) bot_le
  refine (add_le_add (mul_le_mul_of_nonneg_left (rem_bound n)
    (show 0 ≤ ENNReal.ofReal c from bot_le)) (sum_le_sum (fun i _ => hi i))).trans ?_
  · rw [← sum_mul,← add_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),
      ← ENNReal.ofReal_add hc (sum_nonneg (fun i _ => hw i)),
      ← ENNReal.ofReal_mul (add_nonneg hc (sum_nonneg (fun i _ => hw i))),mul_one_div]

theorem simplex_bound {q : Vec n} {v : Fin n → Vec n}
    (hq : Positive q) (hv : ∀ i, Positive (v i)) :
    content (push q (edges q v) '' standard n) ≤
      ENNReal.ofReal (|(edges q v).det| * ((density q + ∑ i, density (v i)) /
        (n.succ.factorial:ℝ))) := by
  rw [content,integral_push _ _ _ (density_meas n),ENNReal.ofReal_mul (abs_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (vertex_average (density_pos hq).le (fun i => (density_pos (hv i)).le))
  refine setLIntegral_mono' (standard_meas n) fun t ht => ?_
  refine (ENNReal.ofReal_le_ofReal (density_push hq hv ht)).trans_eq ?_
  rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ht.2) (density_pos hq).le)
      (sum_nonneg fun i _ => mul_nonneg (ht.1 i) (density_pos (hv i)).le),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (ht.1 i) (density_pos (hv i)).le),
    mul_comm _ (density q), ENNReal.ofReal_mul (density_pos hq).le]
  congr 1
  exact sum_congr rfl (fun i _ => by
    rw [mul_comm _ (density (v i)), ENNReal.ofReal_mul (density_pos (hv i)).le])

end WangS7.Poly
end

end

section

/-! Join a list of fixed vertices to a variable endpoint. A supporting
plane cuts the remaining face in one lower dimension. In the determinant
of its evaluations the new column has just one nonzero entry. -/
noncomputable section
namespace WangS7.Poly
open Finset MeasureTheory
open scoped ENNReal BigOperators
variable {n k : ℕ}


structure Plane (n : ℕ) where
  a : Vec n
  b : ℝ

def Plane.atPoint (p : Plane n) (x : Vec n) := p.b + ∑ i, p.a i * x i

def frame (A : Fin k → Plane n) (v : Fin k → Vec n) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => (A i).atPoint (v j)

def normals (A : Fin k → Plane n) : Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun i j => (A i).a j

theorem frame_cons (A : Fin k → Plane n) (v : Fin k → Vec n) (p : Plane n)
    {o : Vec n} (ho : ∀ i, (A i).atPoint o = 0) :
    (frame (Fin.cons p A) (Fin.cons o v)).det = p.atPoint o * (frame A v).det := by
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  simp [frame,ho,Matrix.submatrix]

theorem frame_eq (A : Fin n → Plane n) (v : Fin n → Vec n) {q : Vec n}
    (hq : ∀ i, (A i).atPoint q = 0) :
    frame A v = normals A * edges q v := by
  ext i j
  have h := hq i
  simp only [frame,Matrix.of_apply,normals,edges,Matrix.mul_apply,Plane.atPoint,mul_sub,
    sum_sub_distrib] at h ⊢
  linarith only [h]

def join (S : Set (Vec n)) (v : Fin k → Vec n) : Set (Vec n) :=
  {x | ∃ y ∈ S, ∃ t ∈ standard k, x = (1-∑ i, t i) • y + ∑ i, t i • v i}

theorem join_zero (S : Set (Vec n)) (v : Fin 0 → Vec n) : join S v = S := by
  ext x
  simp [join,standard]

theorem join_empty (v : Fin k → Vec n) : join ∅ v = ∅ := by
  ext x
  simp [join]

theorem join_singleton (q : Vec n) (v : Fin n → Vec n) :
    join {q} v = push q (edges q v) '' standard n := by
  ext x
  constructor
  · rintro ⟨y,hy,t,ht,rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨t,ht,push_eq _ _ _⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨q,rfl,t,ht,push_eq _ _ _⟩

theorem join_mono {S T : Set (Vec n)} (h : S ⊆ T) (v : Fin k → Vec n) :
    join S v ⊆ join T v := by
  rintro x ⟨y,hy,ht⟩
  exact ⟨y,h hy,ht⟩

def cone (o : Vec n) (S : Set (Vec n)) : Set (Vec n) :=
  {x | ∃ y ∈ S, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ x = r • o + (1-r) • y}

theorem join_cone (o : Vec n) (S : Set (Vec n)) (v : Fin k → Vec n) :
    join (cone o S) v ⊆ join S (Fin.cons o v) := by
  rintro x ⟨_,⟨y,hy,r,hr,hr',rfl⟩,t,ht,rfl⟩
  let b := 1 - ∑ i, t i
  have hb : 0 ≤ b := sub_nonneg.mpr ht.2
  refine ⟨y,hy,Fin.cons (b*r) t,⟨?_,?_⟩,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact mul_nonneg hb hr
    | succ j => exact ht.1 j
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    have hbr := mul_le_of_le_one_right hb hr'
    unfold b at *
    linarith
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,b,smul_add,smul_smul]
  module

end WangS7.Poly
end

end

section

/-! Weighted quadrature for convex costs on the admissible vertices. -/
noncomputable section
namespace WangS7.Poly
open Finset MeasureTheory
open scoped ENNReal BigOperators
variable {n k : ℕ}

structure Fee (n : ℕ) where
  cost : Vec n → ℝ
  Good : Vec n → Prop
  nonneg : ∀ {x}, Good x → 0 ≤ cost x
  meas : Measurable (fun x => ENNReal.ofReal (cost x))
  average : ∀ {k : ℕ} (w : Vec k) (z : Fin k → Vec n),
    (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (∀ i, Good (z i)) →
    cost (∑ i, w i • z i) ≤ ∑ i, w i * cost (z i)

namespace Fee
variable {F : Fee n}

theorem cost_push {q : Vec n} {v : Fin n → Vec n} {t : Vec n}
    (hq : F.Good q) (hv : ∀ i, F.Good (v i)) (ht : t ∈ standard n) :
    F.cost (push q (edges q v) t) ≤
      (1 - ∑ i, t i) * F.cost q + ∑ i, t i * F.cost (v i) := by
  let w : Vec (n+1) := Fin.cons (1 - ∑ i, t i) t
  let z : Fin (n+1) → Vec n := Fin.cons q v
  have hw (i) : 0 ≤ w i := by
    cases i using Fin.cases with
    | zero => exact sub_nonneg.mpr ht.2
    | succ i => exact ht.1 i
  have hs : ∑ i, w i = 1 := by simp [w,Fin.sum_univ_succ]
  have hz (i) : F.Good (z i) := by
    cases i using Fin.cases with
    | zero => exact hq
    | succ i => exact hv i
  rw [push_eq]
  simpa only [Fin.sum_univ_succ,w,z,Fin.cons_zero,Fin.cons_succ] using F.average w z hw hs hz

def content (F : Fee n) (S : Set (Vec n)) := ∫⁻ x in S, ENNReal.ofReal (F.cost x)

theorem content_mono {S T : Set (Vec n)} (h : S ⊆ T) : F.content S ≤ F.content T :=
  lintegral_mono_set h

theorem content_union (S T : Set (Vec n)) : F.content (S ∪ T) ≤ F.content S + F.content T := by
  unfold content
  rw [← lintegral_add_measure]
  exact lintegral_mono' (Measure.restrict_union_le _ _) le_rfl

theorem simplex_bound {q : Vec n} {v : Fin n → Vec n}
    (hq : F.Good q) (hv : ∀ i, F.Good (v i)) :
    F.content (push q (edges q v) '' standard n) ≤
      ENNReal.ofReal (|(edges q v).det| * ((F.cost q + ∑ i, F.cost (v i)) /
        (n.succ.factorial:ℝ))) := by
  rw [content,integral_push _ _ _ F.meas,ENNReal.ofReal_mul (abs_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (vertex_average (F.nonneg hq) (fun i => (F.nonneg (hv i))))
  refine setLIntegral_mono' (standard_meas n) fun t ht => ?_
  refine (ENNReal.ofReal_le_ofReal (cost_push hq hv ht)).trans_eq ?_
  rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ht.2) (F.nonneg hq))
      (sum_nonneg fun i _ => mul_nonneg (ht.1 i) (F.nonneg (hv i))),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (ht.1 i) (F.nonneg (hv i))),
    mul_comm _ (F.cost q), ENNReal.ofReal_mul (F.nonneg hq)]
  congr 1
  exact sum_congr rfl (fun i _ => by
    rw [mul_comm _ (F.cost (v i)), ENNReal.ofReal_mul (F.nonneg (hv i))])

structure Estimate (F : Fee n) (S : Set (Vec n)) (A : Fin k → Plane n) (D M : ℝ) : Prop where
  vol : 0 ≤ D
  weight : 0 ≤ M
  bound : ∀ v : Fin k → Vec n, (∀ i, F.Good (v i)) →
    F.content (join S v) ≤ ENNReal.ofReal (|(frame A v).det| *
      ((M + D * ∑ i, F.cost (v i))/(n.succ.factorial:ℝ)))

variable {S T : Set (Vec n)} {A : Fin k → Plane n} {D M E L : ℝ}

theorem Estimate.mono (h : Estimate F S A D M) (hs : T ⊆ S) (hd : D ≤ E) (hm : M ≤ L) :
    Estimate F T A E L := by
  refine ⟨h.vol.trans hd,h.weight.trans hm,fun v hv => ?_⟩
  refine ((content_mono (join_mono hs v)).trans (h.bound v hv)).trans ?_
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add hm (mul_le_mul_of_nonneg_right hd
      (sum_nonneg fun i _ => (F.nonneg (hv i))))) (by positivity)) (abs_nonneg _))

theorem estimate_empty (F : Fee n) (A : Fin k → Plane n) : Estimate F ∅ A 0 0 := by
  refine ⟨le_rfl,le_rfl,fun v _ => ?_⟩
  simp [join_empty,content]

theorem Estimate.union (h : Estimate F S A D M) (h' : Estimate F T A E L) :
    Estimate F (S ∪ T) A (D+E) (M+L) := by
  refine ⟨add_nonneg h.vol h'.vol,add_nonneg h.weight h'.weight,fun v hv => ?_⟩
  have hu : join (S ∪ T) v ⊆ join S v ∪ join T v := by
    rintro x ⟨y,hy,t,ht,h⟩
    exact hy.elim (fun hs => Or.inl ⟨y,hs,t,ht,h⟩) (fun hs => Or.inr ⟨y,hs,t,ht,h⟩)
  refine ((content_mono hu).trans (content_union _ _)).trans
    ((add_le_add (h.bound v hv) (h'.bound v hv)).trans ?_)
  have hm : 0 ≤ ∑ i, F.cost (v i) := sum_nonneg fun i _ => (F.nonneg (hv i))
  have hd := h.vol
  have ha := h.weight
  have he := h'.vol
  have hb := h'.weight
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by ring)

theorem Estimate.raise {p : Plane n} {o : Vec n}
    (h : Estimate F S (Fin.cons p A) D M) (ho : F.Good o)
    (ha : ∀ i, (A i).atPoint o = 0) (hp : 0 ≤ p.atPoint o) :
    Estimate F (cone o S) A (p.atPoint o * D) (p.atPoint o * (M + D * F.cost o)) := by
  refine ⟨mul_nonneg hp h.vol,mul_nonneg hp (add_nonneg h.weight
    (mul_nonneg h.vol (F.nonneg ho))),fun v hv => ?_⟩
  have hv' : ∀ i, F.Good ((Fin.cons o v : Fin (k+1) → Vec n) i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact ho
    | succ i => exact hv i
  refine ((content_mono (join_cone o S v)).trans (h.bound _ hv')).trans_eq ?_
  rw [frame_cons _ _ _ ha, abs_mul,abs_of_nonneg hp,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  congr 1
  ring

theorem Estimate.root {A : Fin 0 → Plane n} (h : Estimate F S A D M) :
    F.content S ≤ ENNReal.ofReal (M/(n.succ.factorial:ℝ)) := by
  have hb := h.bound (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  simpa [join_zero] using hb

end Fee
end WangS7.Poly
end

end

section

noncomputable section
namespace WangS7.Poly
open Finset MeasureTheory
open scoped ENNReal BigOperators
variable {n k : ℕ}

theorem fixed {A : Fin n → Plane n} {q x : Vec n}
    (ha : ∀ i, (A i).atPoint q = 0) (hx : ∀ i, (A i).atPoint x = 0)
    (hd : (normals A).det ≠ 0) : x = q := by
  apply Matrix.mulVec_injective_of_det_ne_zero hd
  ext i
  have h := ha i
  have h' := hx i
  simp only [Plane.atPoint,normals,Matrix.mulVec,dotProduct,Matrix.of_apply] at h h' ⊢
  linarith only [h,h']

def face (U : List (Plane n)) (A : Fin k → Plane n) : Set (Vec n) :=
  {x | (∀ p ∈ U, 0 ≤ p.atPoint x) ∧ ∀ i, (A i).atPoint x = 0}

def Controls (U : List (Plane n)) : Prop :=
  ∀ x y : Vec n, (∀ p ∈ U, p.atPoint x ≤ p.atPoint y) → y = x

variable {U : List (Plane n)} {A : Fin k → Plane n} {o x : Vec n}

theorem face_cons {p : Plane n} (hx : x ∈ face U A) (hp : p.atPoint x = 0) :
    x ∈ face U (Fin.cons p A) := by
  refine ⟨hx.1,fun i => ?_⟩
  cases i using Fin.cases with
  | zero => exact hp
  | succ i => exact hx.2 i

def beyond (x o : Vec n) (r : ℝ) := (1-r)⁻¹ • (x - r • o)

theorem beyond_at (p : Plane n) (x o : Vec n) {r : ℝ} (hr : r < 1) :
    p.atPoint (beyond x o r) = (p.atPoint x - r*p.atPoint o) / (1-r) := by
  simp only [Plane.atPoint,beyond,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    mul_left_comm (p.a _) (1-r)⁻¹,mul_sub,mul_left_comm (p.a _) r,←mul_sum,sum_sub_distrib]
  have h : 0 < 1-r := sub_pos.mpr hr
  field_simp
  ring

theorem project (hc : Controls U) (ho : ∀ i, (A i).atPoint o = 0)
    (hx : x ∈ face U A) (hne : x ≠ o) :
    ∃ p ∈ U, 0 < p.atPoint o ∧ x ∈ cone o (face U (Fin.cons p A)) := by
  classical
  have h : ¬ ∀ p ∈ U, p.atPoint o ≤ p.atPoint x := fun h => hne (hc o x h)
  push Not at h
  obtain ⟨q,hq,hl⟩ := h
  let V := U.toFinset.filter (fun p => 0 < p.atPoint o)
  have hq' := (hx.1 q hq).trans_lt hl
  have hmem : q ∈ V := mem_filter.mpr ⟨List.mem_toFinset.mpr hq,hq'⟩
  obtain ⟨p,hp,hmin⟩ := exists_min_image V (fun p => p.atPoint x/p.atPoint o) ⟨q,hmem⟩
  obtain ⟨hpm,hpo⟩ := mem_filter.mp hp
  have hpU := List.mem_toFinset.mp hpm
  let r := p.atPoint x/p.atPoint o
  have hr : 0 ≤ r := div_nonneg (hx.1 _ hpU) hpo.le
  have hr' : r < 1 := (hmin q hmem).trans_lt ((div_lt_one hq').mpr hl)
  have he : r*p.atPoint o = p.atPoint x := div_mul_cancel₀ _ hpo.ne'
  refine ⟨p,hpU,hpo,beyond x o r,face_cons ⟨?_,?_⟩ ?_,r,hr,hr'.le,?_⟩
  · intro a ha
    rw [beyond_at _ _ _ hr']
    apply div_nonneg _ (sub_pos.mpr hr').le
    by_cases h : 0 < a.atPoint o
    · exact sub_nonneg.mpr ((le_div_iff₀ h).mp
        (hmin a (mem_filter.mpr ⟨List.mem_toFinset.mpr ha,h⟩)))
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_gt h)).trans (hx.1 a ha))
  · intro i
    rw [beyond_at _ _ _ hr',hx.2 i,ho i]
    simp
  · rw [beyond_at _ _ _ hr',he]
    simp
  · rw [beyond,smul_smul,mul_inv_cancel₀ (sub_pos.mpr hr').ne',one_smul,add_sub_cancel]


namespace Fee
variable {F : Fee n}

theorem leaf_point {A : Fin n → Plane n} {q : Vec n}
    (ha : ∀ i, (A i).atPoint q = 0) (hq : F.Good q)
    (hd : (normals A).det ≠ 0) :
    Estimate F {q} A |(normals A).det|⁻¹ (|(normals A).det|⁻¹ * F.cost q) := by
  have hz := F.nonneg hq
  refine ⟨by positivity,by positivity,fun v hv => ?_⟩
  rw [join_singleton,frame_eq _ _ ha,Matrix.det_mul,abs_mul]
  refine (simplex_bound hq hv).trans_eq ?_
  congr 1
  have hn := abs_ne_zero.mpr hd
  field_simp

private theorem join_point_zero_aux {q : Vec n} (hq : F.Good q) (d : ℕ)
    (v : Fin k → Vec n) (hv : ∀ i, F.Good (v i)) (hk : k + 1 + d = n) :
    F.content (join {q} v) ≤ 0 := by
  have hsub : ({q} : Set (Vec n)) ⊆ cone q {q} := by
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨q,rfl,1,zero_le_one,le_rfl,by simp⟩
  induction d generalizing k
  all_goals
    have hv' : ∀ i, F.Good ((Fin.cons q v : Fin (k+1) → Vec n) i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact hq
      | succ i => exact hv i
    refine ((content_mono (join_mono hsub v)).trans (content_mono (join_cone q {q} v))).trans ?_
  case zero =>
    have eq : k+1 = n := hk
    subst n
    rw [join_singleton]
    refine (simplex_bound hq hv').trans ?_
    have hz : (edges q (Fin.cons q v : Fin (k+1) → Vec (k+1))).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero 0 (by intro i; simp [edges])
    simp [hz]
  case succ d ih =>
    exact ih (k:=k+1) (Fin.cons q v) hv' (by omega)

theorem estimate_point {q : Vec n} (hq : F.Good q) (A : Fin k → Plane n) (hk : k < n) :
    Estimate F {q} A 0 0 := by
  refine ⟨le_rfl,le_rfl,fun v hv => ?_⟩
  exact (join_point_zero_aux hq (n-(k+1)) v hv (by omega)).trans bot_le

end Fee
end WangS7.Poly
end

end

section

/-! Products of reciprocals of positive affine functions can serve as
vertex costs, as can finite nonnegative combinations of these products. -/
noncomputable section
namespace WangS7.Poly
open Finset MeasureTheory
open scoped ENNReal BigOperators
variable {n k r : ℕ}

def Plane.evaluate (a : Fin r → Plane n) (x : Vec n) : Vec r := fun i => (a i).atPoint x

theorem Plane.eval_average (a : Fin r → Plane n) (w : Vec k) (z : Fin k → Vec n)
    (hs : ∑ i, w i = 1) :
    Plane.evaluate a (∑ i, w i • z i) =
      ∑ i, w i • Plane.evaluate a (z i) := by
  ext j
  simp only [Plane.evaluate,atPoint,eval_sum,Pi.smul_apply,smul_eq_mul,
    mul_add,sum_add_distrib,← sum_mul,hs,one_mul]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring

namespace Fee

def affine (a : Fin r → Plane n) : Fee n where
  cost x := density (Plane.evaluate a x)
  Good x := Positive (Plane.evaluate a x)
  nonneg h := (density_pos h).le
  meas := by
    apply (density_meas r).comp
    apply measurable_pi_lambda
    intro j
    unfold Plane.evaluate Plane.atPoint
    fun_prop
  average w z hw hs hz := by
    rw [Plane.eval_average a w z hs]
    exact density_bound w _ hw hs hz

def plain (n : ℕ) : Fee n where
  cost := density
  Good := Positive
  nonneg h := (density_pos h).le
  meas := density_meas n
  average w z := density_bound w z

def combine (A B : Fee n) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hm : Measurable A.cost) (hm' : Measurable B.cost) : Fee n where
  cost x := s*A.cost x + t*B.cost x
  Good x := A.Good x ∧ B.Good x
  nonneg h := add_nonneg (mul_nonneg hs (A.nonneg h.1)) (mul_nonneg ht (B.nonneg h.2))
  meas := by fun_prop
  average w z hw hsum hz := by
    refine (add_le_add (mul_le_mul_of_nonneg_left (A.average w z hw hsum
      (fun i => (hz i).1)) hs) (mul_le_mul_of_nonneg_left (B.average w z hw hsum
      (fun i => (hz i).2)) ht)).trans_eq ?_
    simp only [mul_sum,mul_add,sum_add_distrib]
    exact congrArg₂ (·+·) (sum_congr rfl fun i _ => by ring) (sum_congr rfl fun i _ => by ring)

private def aug (d : ℝ) (x : Vec n) : Vec (n+1) :=
  Fin.cons (d-∑ i,x i) x

private theorem slack_avg (w : Vec k) (z : Fin k → Vec n)
    (hs : ∑ i,w i = 1) (d : ℝ) :
    d - ∑ j, (∑ i, w i • z i) j = ∑ i, w i * (d - ∑ j, z i j) := by
  simp only [eval_sum,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib,←sum_mul,hs,one_mul]
  rw [sum_comm]
  simp only [mul_sum]

private theorem aug_avg (w : Vec k) (z : Fin k → Vec n) (hs : ∑ i,w i = 1) (d : ℝ) :
    aug d (∑ i, w i • z i) = ∑ i, w i • aug d (z i) := by
  ext j
  cases j using Fin.cases with
  | zero =>
    simpa only [eval_sum,aug,Fin.cons_zero,Pi.smul_apply,smul_eq_mul] using slack_avg w z hs d
  | succ j => simp only [eval_sum,aug,Fin.cons_succ,Pi.smul_apply,smul_eq_mul]

private theorem aug_pos {x : Vec n} (hx : Positive x) {d : ℝ} (hd : (∑ i,x i) < d) :
    Positive (aug d x) := by
  intro i
  cases i using Fin.cases with
  | zero => exact sub_pos.mpr hd
  | succ i => exact hx i

private def double (d e : ℝ) (x : Vec n) : Vec (n+2) :=
  Fin.cons (d-∑ i,x i) (aug e x)

private theorem double_avg (w : Vec k) (z : Fin k → Vec n) (hs : ∑ i,w i = 1) (d e : ℝ) :
    double d e (∑ i, w i • z i) = ∑ i, w i • double d e (z i) := by
  ext j
  cases j using Fin.cases with
  | zero =>
    simpa only [eval_sum,double,Fin.cons_zero,Pi.smul_apply,smul_eq_mul] using slack_avg w z hs d
  | succ j =>
    simpa only [eval_sum,double,Fin.cons_succ,Pi.smul_apply,smul_eq_mul] using
      congrFun (aug_avg w z hs e) j

def first (n : ℕ) (d : ℝ) : Fee n where
  cost x := density x / (d-∑ i,x i)
  Good x := Positive x ∧ (∑ i,x i) < d
  nonneg h := div_nonneg (density_pos h.1).le (sub_pos.mpr h.2).le
  meas := by unfold density; fun_prop
  average w z hw hs hz := by
    have h := density_bound w (fun i => aug d (z i)) hw hs
      (fun i => aug_pos (hz i).1 (hz i).2)
    rw [← aug_avg w z hs d] at h
    simpa only [density,aug,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      mul_inv_rev,div_eq_mul_inv] using h

def second (n : ℕ) (d e : ℝ) : Fee n where
  cost x := density x / (e-∑ i,x i) / (d-∑ i,x i)
  Good x := Positive x ∧ (∑ i,x i) < d ∧ (∑ i,x i) < e
  nonneg h := div_nonneg (div_nonneg (density_pos h.1).le (sub_pos.mpr h.2.2).le)
    (sub_pos.mpr h.2.1).le
  meas := by unfold density; fun_prop
  average w z hw hs hz := by
    have hg (i : Fin _) : Positive (double d e (z i)) := by
      intro j
      cases j using Fin.cases with
      | zero => exact sub_pos.mpr (hz i).2.1
      | succ j => exact aug_pos (hz i).1 (hz i).2.2 j
    have h := density_bound w (fun i => double d e (z i)) hw hs hg
    rw [← double_avg w z hs d e] at h
    simpa only [density,double,aug,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      mul_inv_rev,div_eq_mul_inv] using h

def net (n : ℕ) (d e s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : Fee n :=
  combine (first n d) (second n d e) s t hs ht
    (by simp only [first,density];fun_prop) (by simp only [second,density];fun_prop)

end Fee
end WangS7.Poly
end

end

section

/-! A finite set of supporting planes suffices for the radial
decomposition if it contains a tight constraint on every exit face. -/
noncomputable section
namespace WangS7.Poly
open Finset MeasureTheory
open scoped ENNReal
variable {n k : ℕ} {U : List (Plane n)} {A : Fin k → Plane n} {o : Vec n}

/-- A redundant tight plane can be replaced by any explicitly listed
tight plane. Positive multiples from a nonnegative expansion suffice. -/
def Exits {ι : Type*} (U : List (Plane n)) (A : Fin k → Plane n) (o : Vec n)
    (J : Finset ι) (p : ι → Plane n) : Prop :=
  ∀ a ∈ U, 0 < a.atPoint o → ∀ y ∈ face U A, a.atPoint y = 0 →
    ∃ j ∈ J, (p j).atPoint y = 0

namespace Fee
variable {F : Fee n}

theorem estimate_leaf {A : Fin n → Plane n}
    (ha : ∀ i, (A i).atPoint o = 0) (ho : F.Good o)
    (hd : (normals A).det ≠ 0) :
    Estimate F (face U A) A |(normals A).det|⁻¹ (|(normals A).det|⁻¹ * F.cost o) := by
  refine (leaf_point ha ho hd).mono ?_ le_rfl le_rfl
  exact fun _ hx => Set.mem_singleton_iff.mpr (fixed ha hx.2 hd)

theorem Estimate.family {ι : Type*} (J : Finset ι) (T : ι → Set (Vec n)) (D M : ι → ℝ)
    (h : ∀ i ∈ J, Estimate F (T i) A (D i) (M i)) :
    Estimate F (⋃ i ∈ J, T i) A (∑ i ∈ J, D i) (∑ i ∈ J, M i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using estimate_empty F A
  | @insert i J hi ih =>
    rw [sum_insert hi,sum_insert hi,Finset.set_biUnion_insert]
    exact (h i (mem_insert_self _ _)).union (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem estimate_fan {ι : Type*} (J : Finset ι) (p : ι → Plane n) (D M : ι → ℝ)
    (hk : k < n) (hu : Controls U) (ho : F.Good o)
    (ha : ∀ i, (A i).atPoint o = 0)
    (he : Exits U A o J p)
    (hp : ∀ j ∈ J, 0 ≤ (p j).atPoint o)
    (hs : ∀ j ∈ J, Estimate F (face U (Fin.cons (p j) A)) (Fin.cons (p j) A) (D j) (M j)) :
    Estimate F (face U A) A (∑ j ∈ J, (p j).atPoint o * D j)
      (∑ j ∈ J, (p j).atPoint o * (M j + D j * F.cost o)) := by
  let T := fun j => cone o (face U (Fin.cons (p j) A))
  have hT := Estimate.family (A:=A) J T (fun j => (p j).atPoint o * D j)
    (fun j => (p j).atPoint o * (M j + D j * F.cost o))
    (fun j hj => (hs j hj).raise ho ha (hp j hj))
  refine ((estimate_point ho A hk).union hT).mono ?_ (zero_add _).le (zero_add _).le
  intro x hx
  rcases eq_or_ne x o with e|e
  · exact Or.inl (Set.mem_singleton_iff.mpr e)
  obtain ⟨a,haU,hap,y,hy,r,hr,h',hx'⟩ := project hu ha hx e
  have hy' : y ∈ face U A := ⟨hy.1,fun i => hy.2 i.succ⟩
  obtain ⟨j,hj,hjy⟩ := he a haU hap y hy' (hy.2 0)
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨j,hj,y,face_cons hy' hjy,r,hr,h',hx'⟩)

end Fee
end WangS7.Poly
end

end

section

/-! Ordered placements of weighted points near their dyadic endpoints.
The slack in a log interval bound can be shared by all its primes. -/
noncomputable section
namespace WangS7.Poly.Transfer
open Finset MeasureTheory
open scoped ENNReal

structure Uniform (Q : Finset ℕ) (z w : ℕ → ℝ) (δ : ℝ) : Prop where
  pos : 0 ≤ δ
  nn : ∀ p ∈ Q, 0 ≤ w p
  cap : ∀ S ⊆ Q, ∀ l u : ℝ, l ≤ u → (∀ p ∈ S, l ≤ z p ∧ z p ≤ u) →
    (∑ p ∈ S, w p) ≤ u-l+δ

variable {Q S P : Finset ℕ} {z w f : ℕ → ℝ} {δ a b : ℝ} {F G : ℝ → ℝ}

theorem linearize (hw : ∀ p ∈ Q, 0 ≤ w p) (hδ : 0 ≤ δ)
    (hz : ∀ p ∈ Q, 0 < z p ∧ z p ≤ 1)
    (hn : ∀ P ⊆ Q, ∀ l u : ℝ, 0 < l → l ≤ u →
      (∀ p ∈ P, l ≤ z p ∧ z p ≤ u) → (∑ p ∈ P, w p) ≤ Real.log (u/l)+δ) :
    Uniform Q z (fun p => z p*w p) δ := by
  refine ⟨hδ,fun p hp => mul_nonneg (hz _ hp).1.le (hw _ hp),?_⟩
  intro S hS l u hlu hs
  rcases S.eq_empty_or_nonempty with rfl|hne
  · rw [sum_empty]; exact add_nonneg (sub_nonneg.mpr hlu) hδ
  obtain ⟨p,hp,hmin⟩ := S.exists_min_image z hne
  obtain ⟨q,hq,hmax⟩ := S.exists_max_image z hne
  let v := z q
  have hv : 0 < v := (hz _ (hS hq)).1
  have hstep (a b : ℝ) (ha : 0 < a) (hb : a ≤ b) (_hb' : b ≤ v) (W : ℝ)
      (hW : W ≤ Real.log (v/b)+δ) :
      v-b+v*δ - b*(Real.log (v/b)+δ-W) ≤ v-a+v*δ - a*(Real.log (v/a)+δ-W) := by
    have hlog : Real.log (v/a) = Real.log (v/b) + Real.log (b/a) := by
      have hb := ha.trans_le hb
      rw [← Real.log_mul (by positivity) (by positivity),div_mul_div_cancel₀ hb.ne']
    have hx := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (ha.trans_le hb) ha)) ha.le
    rw [hlog]
    nlinarith only [hx,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hW),
      show a*(b/a) = b by field_simp]
  have hest : ∀ T ⊆ S, ∀ a : ℝ, 0 < a → a ≤ v → (∀ i ∈ T, a ≤ z i) →
      (∑ i ∈ T, z i*w i) ≤ v-a+v*δ - a*(Real.log (v/a)+δ-∑ i ∈ T, w i) := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro ht a ha hav hat
      rcases T.eq_empty_or_nonempty with rfl|hne
      · simp only [sum_empty]
        have h := hstep a v ha hav le_rfl 0 (by simpa [hv.ne'] using hδ)
        simpa [hv.ne'] using h
      obtain ⟨t,ht',hlo⟩ := T.exists_min_image z hne
      have htz := hz t (hS (ht ht'))
      have htv := hmax t (ht ht')
      have hh := hn T (ht.trans hS) _ _ htz.1 htv (fun i hi => ⟨hlo i hi,hmax i (ht hi)⟩)
      refine le_trans ?_ (hstep _ _ ha (hat t ht') htv _ hh)
      have hu := ih _ (erase_ssubset ht') ((erase_subset _ _).trans ht) _
        htz.1 htv (fun i hi => hlo i (mem_erase.mp hi).2)
      rw [← add_sum_erase T _ ht',← add_sum_erase T w ht']
      linarith only [hu]
  have hlo := (hz _ (hS hp)).1
  have hi := hn S hS _ _ hlo (hmax p hp) (fun i hi => ⟨hmin i hi,hmax i hi⟩)
  refine (hest S Subset.rfl _ hlo (hmax p hp) hmin).trans
    ((sub_le_self _ (mul_nonneg hlo.le (sub_nonneg.mpr hi))).trans ?_)
  exact add_le_add (sub_le_sub (hs q hq).2 (hs p hp).1)
    ((mul_le_mul_of_nonneg_right (hz _ (hS hq)).2 hδ).trans_eq (one_mul _))

structure Placed (z w : ℕ → ℝ) (δ : ℝ) (A : Finset ℕ) (u : ℕ → ℝ) : Prop where
  nn : ∀ p ∈ A, 0 ≤ w p
  left : ∀ p ∈ A, z p - δ ≤ u p - w p
  right : ∀ p ∈ A, u p ≤ z p
  ordered : ∀ p ∈ A, ∀ q ∈ A, p < q → u p ≤ u q - w q

variable {p q : ℕ} {A : Finset ℕ} {u : ℕ → ℝ}

theorem place (hz : Monotone z) (h : Uniform A z w δ) :
    ∃ u : ℕ → ℝ, Placed z w δ A u := by
  let J (p r : ℕ) := A.filter (fun i => p < i ∧ i ≤ r)
  let F (p r : ℕ) := z r - ∑ i ∈ J p r, w i
  have hu (p : ℕ) : ∃ u : ℝ, p ∈ A →
      (∃ r ∈ A, p ≤ r ∧ u = F p r) ∧ (∀ r ∈ A, p ≤ r → u ≤ F p r) := by
    by_cases hp : p ∈ A
    swap
    · exact ⟨0,fun ht => (hp ht).elim⟩
    obtain ⟨r,hr,hm⟩ := (A.filter (p ≤ ·)).exists_min_image (F p)
      ⟨p,mem_filter.mpr ⟨hp,le_rfl⟩⟩
    exact ⟨F p r,fun _ => ⟨⟨r,(mem_filter.mp hr).1,(mem_filter.mp hr).2,rfl⟩,
      fun i hi hpi => hm i (mem_filter.mpr ⟨hi,hpi⟩)⟩⟩
  choose u hu using hu
  refine ⟨u,h.nn,?_,?_,?_⟩
  · intro p hp
    obtain ⟨r,hr,hpr,he⟩ := (hu p hp).1
    have hs : insert p (J p r) ⊆ A := insert_subset hp (filter_subset _ _)
    have ht := h.cap _ hs (z p) (z r) (hz hpr) (by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact ⟨le_rfl,hz hpr⟩
      exact ⟨hz (mem_filter.mp hi).2.1.le,hz (mem_filter.mp hi).2.2⟩)
    rw [sum_insert (by simp [J])] at ht
    rw [he]
    unfold F
    linarith only [ht]
  · intro p hp
    have hs := (hu p hp).2 p hp le_rfl
    have he : J p p = ∅ := eq_empty_of_forall_notMem fun _ hi =>
      (mem_filter.mp hi).2.1.not_ge (mem_filter.mp hi).2.2
    simpa only [F,he,sum_empty,sub_zero] using hs
  · intro p hp q hq hpq
    obtain ⟨r,hr,hqr,he⟩ := (hu q hq).1
    have hl := (hu p hp).2 r hr (hpq.le.trans hqr)
    have hs : insert q (J q r) ⊆ J p r := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact mem_filter.mpr ⟨hq,hpq,hqr⟩
      obtain ⟨hi,hi',hi''⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,hpq.trans hi',hi''⟩
    have ht := sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => h.nn i (mem_filter.mp hi).1)
    rw [sum_insert (by simp [J])] at ht
    rw [he]
    unfold F
    unfold F at hl
    linarith only [hl,ht]

def primeBox (w : ℕ → ℝ) (u : ℕ → ℝ) (p : ℕ) := Set.Ioc (u p-w p) (u p)

theorem Placed.strict (h : Placed z w δ A u) (hp : p ∈ A) (hq : q ∈ A)
    {x y : ℝ} (hx : x ∈ primeBox w u p) (hy : y ∈ primeBox w u q)
    (hpq : p < q) : x < y := hx.2.trans_lt ((h.ordered p hp q hq hpq).trans_lt hy.1)

theorem Placed.unique (h : Placed z w δ A u) (hp : p ∈ A) (hq : q ∈ A)
    {x : ℝ} (hx : x ∈ primeBox w u p) (hy : x ∈ primeBox w u q) : p = q := by
  rcases lt_trichotomy p q with hl|he|hl
  · exact (lt_irrefl x (h.strict hp hq hx hy hl)).elim
  · exact he
  · exact (lt_irrefl x (h.strict hq hp hy hx hl)).elim

structure Regular (A : Finset ℕ) (z w : ℕ → ℝ) (δ : ℝ) : Prop where
  mono : Monotone z
  slack : 0 ≤ δ
  bound : ∀ p ∈ A, δ < z p ∧ z p ≤ 1
  nn : ∀ p ∈ A, 0 ≤ w p
  harmonic : ∀ P ⊆ A, ∀ l u : ℝ, 0 < l → l ≤ u →
    (∀ p ∈ P, l ≤ z p ∧ z p ≤ u) → (∑ p ∈ P, w p) ≤ Real.log (u/l)+δ

theorem Regular.placement (h : Regular A z w δ) :
    ∃ u, Placed z (fun p => z p*w p) δ A u :=
  place h.mono (linearize h.nn h.slack
    (fun p hp => ⟨h.slack.trans_lt (h.bound p hp).1,(h.bound p hp).2⟩) h.harmonic)

end WangS7.Poly.Transfer
end

end

section

/-! A finite incidence certificate for successive coning of a bounded polytope. -/
noncomputable section
namespace WangS7.Poly.Cert
open Finset
open scoped ENNReal

variable {n k : ℕ}

def hit (a j : ℕ) : Prop := a.testBit j = true
def cover (a b : ℕ) : Bool := (a &&& b) == a
def next (a j : ℕ) : ℕ := a ||| (1 <<< j)

theorem cover_hit {a b j : ℕ} (h : cover a b) (ha : hit a j) : hit b j := by
  have h' : a &&& b = a := eq_of_beq h
  unfold hit at *
  have ht := congrArg (fun i : ℕ => i.testBit j) h'
  simpa only [Nat.testBit_and,ha,Bool.true_and] using ht

theorem next_hit {a j i : ℕ} : hit (next a j) i ↔ i=j ∨ hit a i := by
  unfold hit next
  rw [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq,or_comm,eq_comm (a:=j)]

def Marks (a : ℕ) (u : Fin k → ℕ) : Prop := ∀ i, hit a i ↔ ∃ t, u t = i

theorem Marks.cons {a : ℕ} {u : Fin k → ℕ} (h : Marks a u) (j : ℕ) :
    Marks (next a j) (Fin.cons j u : Fin (k+1) → ℕ) := by
  intro i
  rw [next_hit,h,Fin.exists_fin_succ]
  simp [eq_comm]

theorem sum_get {α : Type*} (L : List α) (f : α → ℕ) :
    (∑ i : Fin L.length, f (L.get i)) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    change (∑ i : Fin (xs.length+1), f ((x::xs).get i)) = _
    rw [Fin.sum_univ_succ,List.map_cons,List.sum_cons]
    exact congrArg (fun z => f x + z) ih

structure FanModel (n : ℕ) where
  F : Fee n
  U : List (Plane n)
  p : ℕ → Plane n
  T : ℕ
  hT : 0 < T
  control : Controls U

structure Tag where
  key : ℕ
  d : ℕ
  m : ℕ
  deriving Inhabited

structure Side where
  i : ℕ
  h : ℕ
  deriving Inhabited, DecidableEq

structure Spot where
  tight : ℕ
  cost : ℕ
  sides : List Side
  deriving Inhabited

namespace FanModel

def scale (s : FanModel n) (k : ℕ) := (s.T:ℝ)^(n+1-k)

theorem scale_pos (s : FanModel n) (k : ℕ) : 0 < s.scale k := by
  have := s.hT
  unfold scale
  positivity

theorem scale_step (s : FanModel n) {k : ℕ} (hk : k < n) :
    s.scale k = (s.T:ℝ)*s.scale (k+1) := by
  unfold scale
  rw [show n+1-k=n+1-(k+1)+1 by omega,pow_succ',show n+1-(k+1)=n-k by omega]

def planes (s : FanModel n) (u : Fin k → ℕ) : Fin k → Plane n := fun i => s.p (u i)

def Sound (s : FanModel n) (k : ℕ) (r : Tag) : Prop :=
  ∀ u : Fin k → ℕ, Marks r.key u →
    s.F.Estimate (face s.U (s.planes u)) (s.planes u) (r.d/s.scale k) (r.m/s.scale k)

structure Apt (s : FanModel n) (v : Spot) (o : Vec n) : Prop where
  good : s.F.Good o
  upper : s.F.cost o ≤ v.cost
  zero : ∀ j, hit v.tight j → (s.p j).atPoint o = 0
  all : ∀ a ∈ s.U, 0 < a.atPoint o → ∃ t ∈ v.sides, s.p t.i = a
  eval : ∀ t ∈ v.sides, (s.p t.i).atPoint o = (t.h:ℝ)/s.T

def Correct (s : FanModel n) (v : Spot) : Prop := ∃ o, s.Apt v o

def Conflict (s : FanModel n) (a : ℕ) : Prop :=
  ∀ x, (∀ p ∈ s.U, 0 ≤ p.atPoint x) → (∀ j, hit a j → (s.p j).atPoint x = 0) → False

theorem Conflict.empty {s : FanModel n} {a b : ℕ} (h : s.Conflict a) (hb : cover a b) (k : ℕ) :
    s.Sound k ⟨b,0,0⟩ := by
  intro u hu
  have he : face s.U (s.planes u) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    refine h x hx.1 ?_
    intro j hj
    obtain ⟨i,rfl⟩ := (hu j).mp (cover_hit hb hj)
    exact hx.2 i
  rw [he]
  simp only [Nat.cast_zero,zero_div]
  exact Fee.estimate_empty _ _

theorem planes_cons (s : FanModel n) (u : Fin k → ℕ) (j : ℕ) :
    s.planes (Fin.cons j u : Fin (k+1) → ℕ) = Fin.cons (s.p j) (s.planes u) := by
  funext i
  cases i using Fin.cases <;> simp [planes]

theorem Sound.root {s : FanModel n} {r : Tag} (h : s.Sound 0 r) (hz : r.key = 0) :
    s.F.content {x | ∀ p ∈ s.U, 0 ≤ p.atPoint x} ≤
      ENNReal.ofReal ((r.m/s.scale 0)/(n.succ.factorial:ℝ)) := by
  have hu : Marks r.key (fun i : Fin 0 => Fin.elim0 i) := by simp [Marks,hz,hit]
  simpa only [face,IsEmpty.forall_iff,and_true] using (h _ hu).root

end FanModel

end WangS7.Poly.Cert
end

end

section

/-! Sum disjoint product cells inside an arbitrary set. -/
noncomputable section
namespace WangS7.Poly.Transfer
open Finset MeasureTheory
open scoped ENNReal
variable {n : ℕ} {ι : Type*} {A : Finset ℕ} {z w u : ℕ → ℝ} {δ c : ℝ}

theorem sum_cells (F : Fee n) (P : Set (Vec n)) (J : Finset ι)
    (cells : ι → Set (Vec n)) (mass lower : ι → ℝ)
    (hn : ∀ i ∈ J, 0 ≤ mass i)
    (hd : Set.PairwiseDisjoint (↑J) cells)
    (hm : ∀ i ∈ J, MeasurableSet (cells i))
    (hp : ∀ i ∈ J, ∀ y ∈ cells i, y ∈ P ∧ lower i ≤ F.cost y)
    (hb : ∀ i ∈ J, ENNReal.ofReal (mass i) ≤
      ENNReal.ofReal c * (ENNReal.ofReal (lower i) * volume (cells i))) :
    ENNReal.ofReal (∑ i ∈ J, mass i) ≤ ENNReal.ofReal c * F.content P := by
  have hu : (⋃ i ∈ J, cells i) ⊆ P := by
    intro y hy
    obtain ⟨i,hi,hy⟩ := Set.mem_iUnion₂.mp hy
    exact (hp i hi y hy).1
  have h := lintegral_mono_set (μ := volume) (f := fun x => ENNReal.ofReal (F.cost x)) hu
  rw [lintegral_biUnion_finset hd hm] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ENNReal.ofReal c))
  rw [ENNReal.ofReal_sum_of_nonneg hn,mul_sum]
  refine sum_le_sum fun i hi => (hb i hi).trans ?_
  have hv := setLIntegral_mono' (μ := volume) (hm i hi)
    (f := fun _ => ENNReal.ofReal (lower i)) (g := fun y => ENNReal.ofReal (F.cost y))
    (fun y hy => ENNReal.ofReal_le_ofReal (hp i hi y hy).2)
  rw [setLIntegral_const] at hv
  exact mul_le_mul_of_nonneg_left hv bot_le

def atom (z w u : ℕ → ℝ) (p : ℕ) := primeBox (fun q => z q * w q) u p

theorem ordered {x : Fin n → ℕ} {y : Vec n}
    (h : Placed z (fun p => z p*w p) δ A u)
    (hx : ∀ i, x i ∈ A) (ha : StrictAnti x)
    (hy : ∀ i, y i ∈ atom z w u (x i)) : Antitone y := by
  apply StrictAnti.antitone
  intro i j hij
  exact h.strict (hx j) (hx i) (hy j) (hy i) (ha hij)

theorem near {x : Fin n → ℕ} {y : Vec n}
    (h : Placed z (fun p => z p*w p) δ A u)
    (hx : ∀ i, x i ∈ A) (hy : ∀ i, y i ∈ atom z w u (x i)) (i : Fin n) :
    z (x i)-δ ≤ y i ∧ y i ≤ z (x i) :=
  ⟨(h.left _ (hx i)).trans (hy i).1.le,(hy i).2.trans (h.right _ (hx i))⟩

theorem plain (F : Fee n) (P : Set (Vec n)) (J : Finset ι)
    (x : ι → Fin n → ℕ) (rate : ι → ℝ)
    (hr : Regular A z w δ)
    (hinj : Set.InjOn x (↑J)) (ha : ∀ i ∈ J, StrictAnti (x i))
    (hx : ∀ i ∈ J, ∀ j, x i j ∈ A)
    (hn : ∀ i ∈ J, 0 ≤ rate i)
    (hp : ∀ i ∈ J, ∀ y : Vec n,
      (∀ j, z (x i j)-δ ≤ y j ∧ y j ≤ z (x i j)) → Antitone y →
      y ∈ P ∧ rate i / (∏ j, z (x i j)) ≤ F.cost y) :
    ENNReal.ofReal (∑ i ∈ J, rate i * ∏ j, w (x i j)) ≤ F.content P := by
  obtain ⟨u,h⟩ := hr.placement
  let cells (i : ι) : Set (Vec n) := Set.univ.pi (fun j => atom z w u (x i j))
  rw [← one_mul (F.content P),← ENNReal.ofReal_one]
  refine sum_cells F P J cells (fun i => rate i * ∏ j, w (x i j))
    (fun i => rate i / ∏ j, z (x i j))
    (fun i hi => mul_nonneg (hn i hi) (prod_nonneg fun j _ => hr.nn _ (hx i hi j))) ?_ ?_ ?_ ?_
  · intro i hi t ht hne
    exact Set.disjoint_left.mpr fun _ hy hy' => hne (hinj hi ht (funext fun j =>
      h.unique (hx i hi j) (hx t ht j) (hy j (Set.mem_univ _)) (hy' j (Set.mem_univ _))))
  · exact fun _ _ => MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ioc
  · intro i hJ y hy
    have hy' (j) : y j ∈ atom z w u (x i j) := hy j (Set.mem_univ _)
    exact hp i hJ y (near h (hx i hJ) hy') (ordered h (hx i hJ) (ha i hJ) hy')
  intro i hJ
  have hz : 0 < ∏ j, z (x i j) :=
    prod_pos fun j _ => hr.slack.trans_lt (hr.bound _ (hx i hJ j)).1
  have hv : volume (cells i) = ENNReal.ofReal (∏ j, z (x i j)*w (x i j)) := by
    unfold cells
    rw [volume_pi_pi,ENNReal.ofReal_prod_of_nonneg (fun j _ => h.nn _ (hx i hJ j))]
    simp only [atom,primeBox,Real.volume_Ioc,sub_sub_cancel]
  rw [ENNReal.ofReal_one,one_mul,hv,← ENNReal.ofReal_mul (div_nonneg (hn i hJ) hz.le),
    prod_mul_distrib,← mul_assoc,div_mul_cancel₀ _ hz.ne']

end WangS7.Poly.Transfer
end

end

section

/-! Homogeneous integer data and the common coordinate denominator. -/
noncomputable section
namespace WangS7.Poly.Cert
open Finset
open scoped ENNReal

variable {n k : ℕ}

def sumZ : ℕ → (ℕ → ℤ) → ℤ
  | 0,_ => 0
  | k+1,f => sumZ k f + f k

def mulZ : ℕ → (ℕ → ℤ) → ℤ
  | 0,_ => 1
  | k+1,f => mulZ k f * f k

def sumN : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | k+1,f => sumN k f + f k

def mulN : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 1
  | k+1,f => mulN k f * f k

def every : ℕ → (ℕ → Bool) → Bool
  | 0,_ => true
  | k+1,f => every k f && f k

theorem every_iff {f : ℕ → Bool} : every n f ↔ ∀ i : Fin n, f i := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every,Bool.and_eq_true,ih,Fin.forall_fin_succ']
    simp only [Fin.val_castSucc,Fin.val_last]

theorem sumZ_cast (f : ℕ → ℤ) : (sumZ n f : ℝ) = ∑ i : Fin n, (f i:ℝ) := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => simp [sumZ,ih,Fin.sum_univ_castSucc]

theorem mulZ_cast (f : ℕ → ℤ) : (mulZ n f : ℝ) = ∏ i : Fin n, (f i:ℝ) := by
  induction n with
  | zero => simp [mulZ]
  | succ n ih => simp [mulZ,ih,Fin.prod_univ_castSucc]

theorem sumN_cast (f : ℕ → ℕ) : (sumN n f : ℝ) = ∑ i : Fin n, (f i:ℝ) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp [sumN,ih,Fin.sum_univ_castSucc]

theorem mulN_cast (f : ℕ → ℕ) : (mulN n f : ℝ) = ∏ i : Fin n, (f i:ℝ) := by
  induction n with
  | zero => simp [mulN]
  | succ n ih => simp [mulN,ih,Fin.prod_univ_castSucc]

def mask : List ℕ → ℕ
  | [] => 0
  | i::is => next (mask is) i

theorem mask_hit (L : List ℕ) (i : ℕ) : hit (mask L) i ↔ i ∈ L := by
  induction L with
  | nil => simp [mask,hit]
  | cons j js ih => rw [mask,next_hit,ih,List.mem_cons]

def zget (L : List ℤ) (i : ℕ) := L[i]?.getD 0
def nget (L : List ℕ) (i : ℕ) := L[i]?.getD 0

structure Line where
  a : List ℤ
  b : ℤ
  deriving Inhabited

structure Grid where
  rows : List Line
  T : ℕ

namespace Grid
variable (G : Grid)

def row (i : ℕ) := G.rows[i]?.getD default
def slope (i : ℕ) := zget (G.row i).a
def atI (n : ℕ) (x : List ℕ) (i : ℕ) :=
  (G.row i).b + sumZ n (fun j => G.slope i j * (nget x j:ℤ))
def plane (n i : ℕ) : Plane n :=
  ⟨fun j => (G.slope i j:ℝ), ((G.row i).b:ℝ)/G.T⟩
def box (n : ℕ) := (List.range G.rows.length).map (G.plane n)
def vec (n : ℕ) (x : List ℕ) : Vec n := fun i => (nget x i:ℝ)/G.T

def setup (F : Fee n) (hT : 0 < G.T) (h : Controls (G.box n)) : FanModel n :=
  ⟨F,G.box n,G.plane n,G.T,hT,h⟩

theorem eval (x : List ℕ) (i : ℕ) :
    (G.plane n i).atPoint (G.vec n x) = (G.atI n x i:ℝ)/G.T := by
  simp only [Plane.atPoint,plane,vec,atI,Int.cast_add,sumZ_cast,Int.cast_mul,
    Int.cast_natCast,add_div,sum_div,mul_div_assoc]

theorem mem_box {i : ℕ} (hi : i < G.rows.length) : G.plane n i ∈ G.box n :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

end Grid

end WangS7.Poly.Cert
end

end

section

/-! The terminal estimate is independent of the order of the active constraints. -/
noncomputable section
namespace WangS7.Poly.Cert
open Finset
open scoped ENNReal

variable {n k : ℕ}

namespace FanModel
variable {s : FanModel n} {v : Spot} {r : Tag}

theorem permute_det {u w : Fin n → ℕ} (h : ∀ i, ∃ j, w j = u i)
    (hd : (normals (s.planes u)).det ≠ 0) :
    |(normals (s.planes w)).det| = |(normals (s.planes u)).det| := by
  choose f hf using h
  have hi : Function.Injective f := by
    intro i j he
    by_contra hij
    apply hd
    apply Matrix.det_zero_of_row_eq hij
    have hh := (hf i).symm.trans ((congrArg w he).trans (hf j))
    funext l
    simp only [normals,Matrix.of_apply,planes,hh]
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  have hm : normals (s.planes u) =
      (normals (s.planes w)).submatrix e (Equiv.refl _) := by
    ext i j
    change ((s.p (u i)).a j) = ((s.p (w (f i))).a j)
    rw [hf]
  rw [hm,Matrix.abs_det_submatrix_equiv_equiv]

theorem terminal (hv : s.Correct v) (hc : cover r.key v.tight)
    (u : Fin n → ℕ) (hu : ∀ i, hit r.key (u i))
    (hd : (s.T:ℝ) ≤ (r.d:ℝ) * |(normals (s.planes u)).det|)
    (hm : r.d*v.cost ≤ r.m) : s.Sound n r := by
  obtain ⟨o,ho⟩ := hv
  intro w hw
  have ht : 0 < (s.T:ℝ) := by exact_mod_cast s.hT
  have hz : (normals (s.planes u)).det ≠ 0 := by
    intro h
    rw [h,abs_zero,mul_zero] at hd
    exact ht.not_ge hd
  have he := permute_det (s:=s) (u:=u) (w:=w) (fun i => (hw _).mp (hu i)) hz
  have ha (i : Fin n) : (s.planes w i).atPoint o = 0 :=
    ho.zero _ (cover_hit hc ((hw _).mpr ⟨i,rfl⟩))
  have hn : 0 < |(normals (s.planes w)).det| := he.symm ▸ abs_pos.mpr hz
  have h₁ : |(normals (s.planes w)).det|⁻¹ ≤ (r.d:ℝ)/s.scale n := by
    rw [scale,show n+1-n=1 by omega,pow_one,← one_div,div_le_div_iff₀ hn ht,one_mul,he]
    exact hd
  refine (Fee.estimate_leaf ha ho.good (abs_pos.mp hn)).mono (Set.Subset.refl _) h₁ ?_
  calc
    _ ≤ (r.d:ℝ)/s.scale n * v.cost :=
      mul_le_mul h₁ ho.upper (s.F.nonneg ho.good) (div_nonneg (by positivity) (s.scale_pos _).le)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (s.scale_pos _).le

end FanModel

end WangS7.Poly.Cert
end

end

section

/-! Integer arithmetic on the volume and first moment of each certified face. -/
noncomputable section
namespace WangS7.Poly.Cert
open Finset
open scoped ENNReal

variable {n k : ℕ}

structure Arc where
  side : Side
  row : Tag

def Arc.vol (e : Arc) := e.side.h * e.row.d
def Arc.wgt (C : ℕ) (e : Arc) := e.side.h * (e.row.m + e.row.d*C)

namespace FanModel
variable {s : FanModel n}

theorem fan (hk : k < n) (v : Spot) (r : Tag) (L : List Arc)
    (hv : s.Correct v) (hc : cover r.key v.tight)
    (hw : L.map Arc.side = v.sides)
    (he : ∀ e ∈ L, e.row.key = next r.key e.side.i ∧ s.Sound (k+1) e.row)
    (hd : (L.map Arc.vol).sum ≤ r.d)
    (hm : (L.map (Arc.wgt v.cost)).sum ≤ r.m) :
    s.Sound k r := by
  obtain ⟨o,ho⟩ := hv
  intro u hu
  let p (i : Fin L.length) := s.p (L.get i).side.i
  let D (i : Fin L.length) := ((L.get i).row.d:ℝ)/s.scale (k+1)
  let M (i : Fin L.length) := ((L.get i).row.m:ℝ)/s.scale (k+1)
  have hz (i : Fin k) : (s.planes u i).atPoint o = 0 :=
    ho.zero (u i) (cover_hit hc ((hu _).mpr ⟨i,rfl⟩))
  have hE : Exits s.U (s.planes u) o univ p := by
    intro a ha hpos _ _ _
    obtain ⟨t,ht,ht'⟩ := ho.all a ha hpos
    rw [← hw] at ht
    obtain ⟨e,hmem,rfl⟩ := List.mem_map.mp ht
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
    refine ⟨i,mem_univ _,?_⟩
    unfold p
    rw [hi,ht']
    assumption
  have hs (i : Fin L.length) : (p i).atPoint o = ((L.get i).side.h:ℝ)/s.T := by
    apply ho.eval
    rw [← hw]
    exact List.mem_map.mpr ⟨_,List.get_mem L i,rfl⟩
  have htop (i : Fin L.length) (_ : i ∈ univ) :
      s.F.Estimate (face s.U (Fin.cons (p i) (s.planes u))) (Fin.cons (p i) (s.planes u))
        (D i) (M i) := by
    obtain ⟨ha,hq⟩ := he _ (List.get_mem L i)
    have hh := hq (Fin.cons (L.get i).side.i u) (by rw [ha]; exact hu.cons _)
    rw [planes_cons] at hh
    exact hh
  refine (Fee.estimate_fan univ p D M hk s.control ho.good hz hE
    (fun i _ => by rw [hs]; positivity) htop).mono (Set.Subset.refl _) ?_ ?_
  · calc
      _ = (↑(L.map Arc.vol).sum:ℝ)/s.scale k := by
        rw [← sum_get,Nat.cast_sum,sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [hs,scale_step s hk]
        unfold Arc.vol D
        push_cast
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hd) (s.scale_pos _).le
  · calc
      _ ≤ (↑(L.map (Arc.wgt v.cost)).sum:ℝ)/s.scale k := by
        rw [← sum_get,Nat.cast_sum,sum_div]
        refine sum_le_sum fun i _ => ?_
        rw [hs,scale_step s hk]
        have hD : 0 ≤ D i := div_nonneg (Nat.cast_nonneg _) (s.scale_pos _).le
        refine (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left ho.upper hD)) (by positivity)).trans_eq ?_
        unfold Arc.wgt D M
        push_cast
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (s.scale_pos _).le

end FanModel

end WangS7.Poly.Cert
end

end

section

/-! Add an independent marked interval to the prime atoms. -/
noncomputable section
namespace WangS7.Poly.Transfer
open Finset MeasureTheory
open scoped ENNReal
variable {n : ℕ} {ι : Type*} {A : Finset ℕ} {z w : ℕ → ℝ} {δ c : ℝ}

theorem marked (F : Fee (n+1)) (P : Set (Vec (n+1))) (J : Finset ι)
    (x : ι → Fin n → ℕ) (j : ι → ℕ) (a b m : ℕ → ℝ) (rate : ι → ℝ)
    (hr : Regular A z w δ)
    (hinj : Set.InjOn (fun i => (j i,x i)) (↑J))
    (ha : ∀ i ∈ J, StrictAnti (x i))
    (hx : ∀ i ∈ J, ∀ l, x i l ∈ A)
    (hn : ∀ i ∈ J, 0 ≤ rate i) (hc : 0 ≤ c)
    (hm : ∀ i ∈ J, 0 ≤ a (j i) ∧ a (j i) < b (j i) ∧ 0 ≤ m (j i) ∧
      m (j i) * b (j i) ≤ c * (b (j i)-a (j i)))
    (hj : ∀ i ∈ J, ∀ t ∈ J, ∀ y : ℝ, y ∈ Set.Ioc (a (j i)) (b (j i)) →
      y ∈ Set.Ioc (a (j t)) (b (j t)) → j i = j t)
    (hp : ∀ i ∈ J, ∀ y : Vec (n+1), y 0 ∈ Set.Ioc (a (j i)) (b (j i)) →
      (∀ l : Fin n, z (x i l)-δ ≤ y l.succ ∧ y l.succ ≤ z (x i l)) →
      Antitone (fun l : Fin n => y l.succ) →
      y ∈ P ∧ rate i / (b (j i) * ∏ l, z (x i l)) ≤ F.cost y) :
    ENNReal.ofReal (∑ i ∈ J, rate i * m (j i) * ∏ l, w (x i l)) ≤
      ENNReal.ofReal c * F.content P := by
  obtain ⟨u,h⟩ := hr.placement
  let cells (i : ι) : Set (Vec (n+1)) :=
    Set.univ.pi (Fin.cons (Set.Ioc (a (j i)) (b (j i))) (fun l => atom z w u (x i l)))
  have mem {i : ι} {y : Vec (n+1)} (hy : y ∈ cells i) :
      y 0 ∈ Set.Ioc (a (j i)) (b (j i)) ∧
        ∀ l : Fin n, y l.succ ∈ atom z w u (x i l) := by
    exact ⟨hy 0 (Set.mem_univ _),fun l => hy l.succ (Set.mem_univ _)⟩
  refine sum_cells F P J cells (fun i => rate i * m (j i) * ∏ l, w (x i l))
    (fun i => rate i / (b (j i) * ∏ l, z (x i l)))
    (fun i hi => mul_nonneg (mul_nonneg (hn i hi) (hm i hi).2.2.1)
      (prod_nonneg fun l _ => hr.nn _ (hx i hi l))) ?_ ?_ ?_ ?_
  · intro i hi t ht hne
    refine Set.disjoint_left.mpr ?_
    intro y hy hy'
    obtain ⟨h₁,h₂⟩ := mem hy
    obtain ⟨h₃,h₄⟩ := mem hy'
    exact hne (hinj hi ht (Prod.ext (hj i hi t ht _ h₁ h₃) (funext fun l =>
      h.unique (hx i hi l) (hx t ht l) (h₂ l) (h₄ l))))
  · intro i _
    refine MeasurableSet.pi (Set.to_countable _) fun l _ => ?_
    cases l using Fin.cases with
    | zero => exact measurableSet_Ioc
    | succ l => exact measurableSet_Ioc
  · intro i hi y hy
    obtain ⟨hy₀,hy₁⟩ := mem hy
    have hh (l : Fin n) : (fun l : Fin n => y l.succ) l ∈ atom z w u (x i l) := hy₁ l
    exact hp i hi y hy₀ (near (y:=fun l : Fin n => y l.succ) h (hx i hi) hh)
      (ordered h (hx i hi) (ha i hi) hh)
  intro i hi
  obtain ⟨h₁,h₂,_,h₃⟩ := hm i hi
  have hz : 0 < ∏ l, z (x i l) :=
    prod_pos fun l _ => hr.slack.trans_lt (hr.bound _ (hx i hi l)).1
  have hb : 0 < b (j i) := h₁.trans_lt h₂
  have hv : volume (cells i) = ENNReal.ofReal
      ((b (j i)-a (j i)) * ∏ l, z (x i l)*w (x i l)) := by
    unfold cells
    rw [volume_pi_pi,Fin.prod_univ_succ,Fin.cons_zero,Real.volume_Ioc,
      ENNReal.ofReal_mul (sub_nonneg.mpr h₂.le),
      ENNReal.ofReal_prod_of_nonneg (fun l _ => h.nn _ (hx i hi l))]
    simp only [Fin.cons_succ,atom,primeBox,Real.volume_Ioc,sub_sub_cancel]
  have hd := mul_pos hb hz
  rw [hv,← ENNReal.ofReal_mul (div_nonneg (hn i hi) hd.le),← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  rw [prod_mul_distrib,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ hd]
  have ht := mul_le_mul_of_nonneg_right h₃ (mul_nonneg (hn i hi)
    (mul_nonneg hz.le (prod_nonneg (s:=univ) fun l _ => hr.nn _ (hx i hi l))))
  linarith only [ht]

end WangS7.Poly.Transfer
end

end

section

/-! All positive slack values and the exact set of usable tight equations are checked. -/
noncomputable section
namespace WangS7.Poly.Cert
open Finset
open scoped ENNReal

variable {n k : ℕ}

structure Vertex where
  x : List ℕ
  li : List ℕ
  info : Spot
  deriving Inhabited

abbrev Rate := List ℕ → ℕ → Bool

namespace Grid
variable {G : Grid} {F : Fee n} {ht : 0 < G.T} {hc : Controls (G.box n)} {rate : Rate}

def Accurate (G : Grid) (F : Fee n) (rate : Rate) : Prop :=
  ∀ x c, rate x c → F.Good (G.vec n x) ∧ F.cost (G.vec n x) ≤ c

def vertexOK (G : Grid) (n : ℕ) (rate : Rate) (v : Vertex) : Bool :=
  rate v.x v.info.cost &&
  (v.info.tight == mask v.li) &&
  v.li.all (fun i => G.atI n v.x i == 0) &&
  (List.range G.rows.length).all (fun j =>
    decide (G.atI n v.x j ≤ 0) || v.info.sides.any fun t => t.i == j) &&
  v.info.sides.all (fun t => G.atI n v.x t.i == (t.h:ℤ))

theorem vertex_ok (ha : G.Accurate F rate) {v : Vertex} (h : G.vertexOK n rate v) :
    (G.setup F ht hc).Correct v.info := by
  simp only [vertexOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hval,hmask⟩,hz⟩,hmem⟩,he⟩ := h
  obtain ⟨hg,hu⟩ := ha _ _ hval
  refine ⟨G.vec n v.x,hg,hu,?_,?_,?_⟩
  · intro j hj
    rw [hmask,mask_hit] at hj
    change (G.plane n j).atPoint _ = 0
    rw [eval,hz _ hj,Int.cast_zero,zero_div]
  · intro a had hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp had
    have hm := hmem j hj
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at hm
    rcases hm with h|⟨t,h₁,h₂⟩
    · rw [eval] at hp
      exact ((div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h : (G.atI n v.x j:ℝ) ≤ 0)
        (Nat.cast_nonneg G.T)).not_gt hp).elim
    · exact ⟨t,h₁,congrArg _ h₂⟩
  · intro t hmem'
    change (G.plane n t.i).atPoint _ = (t.h:ℝ)/G.T
    rw [eval,he _ hmem',Int.cast_natCast]

theorem atlas (ha : G.Accurate F rate) {V : List Vertex} (h : V.all (G.vertexOK n rate)) :
    ∀ v ∈ V.map Vertex.info, (G.setup F ht hc).Correct v := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  exact vertex_ok ha (List.all_eq_true.mp h _ hu)

end Grid

end WangS7.Poly.Cert
end

end

section

/-! Verification of a layer, with references to already established smaller faces. -/
noncomputable section
namespace WangS7.Poly.Cert
open Finset
open scoped ENNReal

variable {n k : ℕ}

structure Move where
  tag : Tag
  v : ℕ
  refs : List ℕ

def child (R : List Tag) (a i : ℕ) : Option Tag :=
  match R[i]? with
  | none => none
  | some t =>
    if t.d = 0 then if cover t.key a then some ⟨a,0,0⟩ else none
    else if t.key = a then some t else none

def gather (R : List Tag) (a : ℕ) : List Side → List ℕ → Option (List Arc)
  | [], _ => some []
  | _::_, [] => none
  | p::ps, i::is => do
    let t ← child R (next a p.i) i
    let rest ← gather R a ps is
    return ⟨p,t⟩::rest

def run (V : List Spot) (R : List Tag) (w : Move) : Bool :=
  match V[w.v]? with
  | none => false
  | some o =>
    match gather R w.tag.key o.sides w.refs with
    | none => false
    | some L =>
      (w.tag.d != 0) && cover w.tag.key o.tight &&
        decide ((L.map Arc.vol).sum ≤ w.tag.d) &&
        decide ((L.map (Arc.wgt o.cost)).sum ≤ w.tag.m)

namespace FanModel

def Backed (s : FanModel n) (k : ℕ) (t : Tag) :=
  if t.d = 0 then s.Conflict t.key else s.Sound k t

variable {s : FanModel n} {V : List Spot} {R : List Tag} {t : Tag} {a i : ℕ}

theorem child_ok (hR : ∀ z ∈ R, s.Backed k z) (h : child R a i = some t) :
    t.key = a ∧ s.Sound k t := by
  unfold child at h
  split at h
  · contradiction
  next z hz =>
    have hu := hR z (List.mem_of_getElem? hz)
    unfold Backed at hu
    split at h
    next hd =>
      rw [ite_eq_left hd] at hu
      split at h
      next hc =>
        cases h
        exact ⟨rfl,hu.empty hc k⟩
      · contradiction
    next hd =>
      rw [ite_eq_right hd] at hu
      split at h
      next he =>
        cases h
        exact ⟨he,hu⟩
      · contradiction

theorem gather_ok (hR : ∀ z ∈ R, s.Backed k z) {W : List Side} {I : List ℕ} {L : List Arc}
    (h : gather R a W I = some L) :
    L.map Arc.side = W ∧ ∀ e ∈ L, e.row.key = next a e.side.i ∧ s.Sound k e.row := by
  induction W generalizing I L with
  | nil =>
    rw [gather] at h
    cases h
    simp
  | cons p ps ih =>
    cases I with
    | nil => simp [gather] at h
    | cons i is =>
      rw [gather] at h
      cases ht : child R (next a p.i) i with
      | none => simp [ht] at h
      | some z =>
        cases hg : gather R a ps is with
        | none => simp [ht,hg] at h
        | some zs =>
          simp only [ht,hg,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at h
          subst L
          obtain ⟨he,hz⟩ := ih hg
          refine ⟨by simp [he],?_⟩
          intro e hm
          rcases List.mem_cons.mp hm with rfl|hm
          · exact child_ok hR ht
          · exact hz _ hm

theorem run_ok (hk : k < n) (hV : ∀ z ∈ V, s.Correct z) (hR : ∀ z ∈ R, s.Backed (k+1) z)
    {w : Move} (h : run V R w) : s.Backed k w.tag := by
  unfold run at h
  split at h
  · contradiction
  next v hv =>
    have hq := hV _ (List.mem_of_getElem? hv)
    split at h
    · contradiction
    next L hL =>
      simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h
      obtain ⟨⟨⟨hd,hc⟩,hb⟩,hm⟩ := h
      obtain ⟨hw,he⟩ := gather_ok hR hL
      rw [Backed,ite_eq_right hd]
      exact fan hk v _ L hq hc hw he hb hm

def Ready (s : FanModel n) (k : ℕ) (R : List Tag) := ∀ z ∈ R, s.Backed k z

theorem Ready.step (hk : k < n) (hV : ∀ z ∈ V, s.Correct z) (hR : s.Ready (k+1) R)
    {W : List Move} (h : W.all (run V R)) : s.Ready k (W.map Move.tag) := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  exact run_ok hk hV hR (List.all_eq_true.mp h _ hw)

theorem Ready.add {L : List Tag} (h : s.Ready k L) (h' : s.Ready k R) :
    s.Ready k (L ++ R) := fun z hz => (List.mem_append.mp hz).elim (h z) (h' z)

theorem Ready.block {B : List ℕ} (h : ∀ z ∈ B, s.Conflict z) (hr : s.Ready k R) :
    s.Ready k (B.map (fun z => ⟨z,0,0⟩) ++ R) := by
  refine Ready.add ?_ hr
  intro t ht
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
  simpa [Backed] using h z hz

theorem Ready.root {d m : ℕ} (h : s.Ready 0 [⟨0,d,m⟩]) (hd : d ≠ 0) :
    s.F.content {x | ∀ p ∈ s.U, 0 ≤ p.atPoint x} ≤
      ENNReal.ofReal (((m:ℝ)/s.scale 0)/(n.succ.factorial:ℝ)) := by
  have hx : s.Sound 0 ⟨0,d,m⟩ := by simpa [Backed,hd] using h _ (List.mem_singleton_self _)
  exact hx.root rfl

end FanModel

end WangS7.Poly.Cert
end

end

section

/-! Clearing the positive denominators in the harmonic and net prices. -/
noncomputable section
namespace WangS7.Poly.Cert
open Finset
open scoped ENNReal

variable {n k : ℕ}

namespace Grid
variable (G : Grid) {Q : ℕ}

def plainCheck (n : ℕ) : Rate := fun x c =>
  every n (fun i => decide (0 < nget x i)) &&
  decide (G.T^n ≤ c*mulN n (nget x))

def netCheck (n Q d e b w : ℕ) : Rate := fun x c =>
  let D := d*G.T-Q*sumN n (nget x)
  let E := e*G.T-Q*sumN n (nget x)
  every n (fun i => decide (0 < nget x i)) &&
    decide (0 < D) && decide (0 < E) &&
    decide (G.T^n * (b*G.T*E+w*Q*G.T^2) ≤ c * mulN n (nget x) * D * E)

theorem coords {x : List ℕ} (ht : 0 < G.T) (hx : every n (fun i => decide (0 < nget x i))) :
    Positive (G.vec n x) ∧ 0 < (mulN n (nget x):ℝ) ∧
    density (G.vec n x) = (G.T:ℝ)^n/mulN n (nget x) := by
  have hp (i : Fin n) : 0 < (nget x i:ℝ) := by
    exact_mod_cast (of_decide_eq_true ((every_iff.mp hx) i) : 0 < nget x i)
  refine ⟨fun i => div_pos (hp i) (by positivity),?_,?_⟩
  · rw [mulN_cast]
    exact prod_pos fun i _ => hp i
  · simp only [density,vec,mulN_cast,prod_div_distrib,prod_const,card_univ,
      Fintype.card_fin,inv_div]

theorem plain_correct (ht : 0 < G.T) : G.Accurate (Fee.plain n) (G.plainCheck n) := by
  intro x c h
  simp only [plainCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hx,he⟩ := h
  obtain ⟨hp,hh,hd⟩ := G.coords ht hx
  refine ⟨hp,?_⟩
  change density _ ≤ _
  rw [hd,div_le_iff₀ hh]
  exact_mod_cast he

theorem slack {x : List ℕ} {d : ℕ} (ht : 0 < G.T) (hq : 0 < Q)
    (h : 0 < d*G.T-Q*sumN n (nget x)) :
    (∑ i, G.vec n x i) < (d:ℝ)/Q ∧
      (d:ℝ)/Q - ∑ i, G.vec n x i =
      ((d*G.T-Q*sumN n (nget x):ℕ):ℝ)/((Q:ℝ)*G.T) := by
  have he : (d:ℝ)/Q - ∑ i, G.vec n x i =
      ((d*G.T-Q*sumN n (nget x):ℕ):ℝ)/((Q:ℝ)*G.T) := by
    simp only [vec,Nat.cast_sub (by omega : Q*sumN n (nget x) ≤ d*G.T),Nat.cast_mul,
      sumN_cast,← sum_div]
    field_simp
  exact ⟨sub_pos.mp (he.symm ▸ (by positivity : 0 <
    ((d*G.T-Q*sumN n (nget x):ℕ):ℝ)/((Q:ℝ)*G.T))),he⟩

theorem net_correct (ht : 0 < G.T) (hq : 0 < Q) (d e b w : ℕ) :
    G.Accurate (Fee.net n ((d:ℝ)/Q) ((e:ℝ)/Q) ((b:ℝ)/Q) ((w:ℝ)/Q)
      (by positivity) (by positivity)) (G.netCheck n Q d e b w) := by
  intro x c h
  let D := d*G.T-Q*sumN n (nget x)
  let E := e*G.T-Q*sumN n (nget x)
  simp only [netCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hx,hD⟩,hE⟩,hb⟩ := h
  obtain ⟨hp,hh,hd⟩ := G.coords ht hx
  obtain ⟨h₁,hd'⟩ := G.slack ht hq hD
  obtain ⟨h₂,he'⟩ := G.slack ht hq hE
  refine ⟨⟨⟨hp,h₁⟩,⟨hp,h₁,h₂⟩⟩,?_⟩
  simp only [Fee.net,Fee.combine,Fee.first,Fee.second,hd,hd',he']
  have hn : (0:ℝ) < D := by exact_mod_cast hD
  have hm : (0:ℝ) < E := by exact_mod_cast hE
  calc
    _ = (G.T:ℝ)^n * ((b:ℝ)*G.T*E+(w:ℝ)*Q*(G.T:ℝ)^2) /
        ((mulN n (nget x):ℝ)*D*E) := by
      change (b:ℝ)/Q * ((G.T:ℝ)^n/mulN n (nget x) / ((D:ℝ)/(Q*G.T:ℝ))) +
        (w:ℝ)/Q * ((G.T:ℝ)^n/mulN n (nget x) / ((E:ℝ)/(Q*G.T:ℝ)) / ((D:ℝ)/(Q*G.T:ℝ))) = _
      field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      have hh' : (G.T:ℝ)^n * ((b:ℝ)*G.T*E+(w:ℝ)*Q*(G.T:ℝ)^2) ≤
          (c:ℝ)*mulN n (nget x)*D*E := by exact_mod_cast hb
      exact hh'.trans_eq (by ring)

end Grid

end WangS7.Poly.Cert
end

end

section

/-! Exact tests for empty intersections and boundedness by nonnegative combinations. -/
noncomputable section
namespace WangS7.Poly.Cert
open Finset
open scoped ENNReal

variable {n k : ℕ}

namespace Grid
variable {G : Grid} {F : Fee n} {ht : 0 < G.T} {hc : Controls (G.box n)}

def total (G : Grid) (z : List ℤ) (j : ℕ) : ℤ :=
  sumZ G.rows.length fun i => zget z i * G.slope i j
def shift (G : Grid) (z : List ℤ) : ℤ :=
  sumZ G.rows.length fun i => zget z i * (G.row i).b

theorem combo (G : Grid) (z : List ℤ) (x : Vec n) :
    (∑ i : Fin G.rows.length, (zget z i:ℝ) * (G.plane n i).atPoint x) =
      (G.shift z:ℝ)/G.T + ∑ j : Fin n, (G.total z j:ℝ)*x j := by
  simp only [Plane.atPoint,plane,shift,total,sumZ_cast,Int.cast_mul,mul_add,
    sum_add_distrib,← mul_div_assoc,sum_div]
  congr 1
  simp only [mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

def reject (G : Grid) (n : ℕ) (z : List ℤ) : Bool :=
  decide (G.shift z < 0) && every n (fun j => G.total z j == 0)

def lock (G : Grid) (z : List ℤ) :=
  mask ((List.range G.rows.length).filter fun i => decide (zget z i < 0))

theorem reject_sound {z : List ℤ} (h : G.reject n z) :
    (G.setup F ht hc).Conflict (G.lock z) := by
  simp only [reject,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hb,ha⟩ := h
  intro x hx hm
  have hz : 0 ≤ ∑ i : Fin G.rows.length, (zget z i:ℝ) * (G.plane n i).atPoint x := by
    refine sum_nonneg fun i _ => ?_
    by_cases hi : zget z i < 0
    · have hh : hit (G.lock z) i := (mask_hit _ _).mpr
        (List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt,decide_eq_true hi⟩)
      have he : (G.plane n i).atPoint x = 0 := hm _ hh
      rw [he,mul_zero]
    exact mul_nonneg (by exact_mod_cast le_of_not_gt hi) (hx _ (G.mem_box i.isLt))
  have he (j : Fin n) : G.total z j = 0 := eq_of_beq (every_iff.mp ha j)
  rw [G.combo] at hz
  simp only [he,Int.cast_zero,zero_mul,sum_const_zero,add_zero] at hz
  exact (div_neg_of_neg_of_pos (by exact_mod_cast hb : (G.shift z:ℝ) < 0)
    (by exact_mod_cast ht : 0 < (G.T:ℝ))).not_ge hz

theorem locks {B : List (List ℤ)} (h : B.all (G.reject n)) :
    ∀ j ∈ B.map G.lock, (G.setup F ht hc).Conflict j := by
  intro j hj
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
  exact reject_sound (List.all_eq_true.mp h _ hz)

def polar (G : Grid) (n j : ℕ) (z : List ℤ) : Bool :=
  every G.rows.length (fun i => decide (0 ≤ zget z i)) &&
    every n (fun l => decide (l = j) || (G.total z l == 0))

theorem polar_sound {x y : Vec n} (h : ∀ p ∈ G.box n, p.atPoint x ≤ p.atPoint y)
    (j : Fin n) {z : List ℤ} (hp : G.polar n j z) :
    (G.total z j:ℝ)*x j ≤ (G.total z j:ℝ)*y j := by
  simp only [polar,Bool.and_eq_true] at hp
  have hx : ∀ v : Vec n, (∑ i : Fin n, (G.total z i:ℝ)*v i) = (G.total z j:ℝ)*v j := by
    intro v
    refine sum_eq_single_of_mem j (mem_univ j) ?_
    intro i _ hi
    have hm := every_iff.mp hp.2 i
    have hij : i.val ≠ j.val := fun he => hi (Fin.ext he)
    simp only [hij,decide_false,Bool.false_or,beq_iff_eq] at hm
    rw [hm,Int.cast_zero,zero_mul]
  have hh : (∑ i : Fin G.rows.length, (zget z i:ℝ)*(G.plane n i).atPoint x) ≤
      ∑ i : Fin G.rows.length, (zget z i:ℝ)*(G.plane n i).atPoint y := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ (G.mem_box i.isLt)) ?_
    exact_mod_cast (of_decide_eq_true (every_iff.mp hp.1 i) : 0 ≤ zget z i)
  rwa [combo,combo,hx,hx,add_le_add_iff_left] at hh

def controlOK (G : Grid) (n : ℕ) (P : List (List ℤ × List ℤ)) :=
  every n fun j =>
    let (a,b) := P[j]?.getD ([],[])
    G.polar n j a && G.polar n j b && decide (0 < G.total a j) && decide (G.total b j < 0)

theorem controls {P : List (List ℤ × List ℤ)} (htest : G.controlOK n P) :
    Controls (G.box n) := by
  intro x y h
  funext j
  have hh := every_iff.mp htest j
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hu,hv⟩,ha⟩,hb⟩ := hh
  symm
  apply le_antisymm (le_of_mul_le_mul_left (G.polar_sound h j hu) (by exact_mod_cast ha))
  by_contra! hn
  exact (not_lt.mpr (G.polar_sound h j hv)) (mul_lt_mul_of_neg_left hn (by exact_mod_cast hb))

end Grid

end WangS7.Poly.Cert
end

end

section

/-! Integer row elimination. The determinant bound is checked using two triangular matrices. -/
noncomputable section
namespace WangS7.Poly.Cert
open Finset
open scoped ENNReal

variable {n k : ℕ}

structure Pivot where
  perm : List ℕ
  elim : List (List ℤ)
  tag : Tag
  point : ℕ

namespace Grid
variable {G : Grid} {F : Fee n} {ht : 0 < G.T} {hc : Controls (G.box n)}

def lower (L : List (List ℤ)) (i j : ℕ) : ℤ :=
  if j ≤ i then zget (L[i]?.getD []) j else 0
def upper (G : Grid) (n : ℕ) (v : Pivot) (i j : ℕ) : ℤ :=
  sumZ n (fun l => lower v.elim i l * G.slope (nget v.perm l) j)
def lhs (v : Pivot) (n : ℕ) := (mulZ n (fun i => lower v.elim i i)).natAbs
def rhs (G : Grid) (n : ℕ) (v : Pivot) := (mulZ n (fun i => G.upper n v i i)).natAbs

def pivotOK (G : Grid) (n : ℕ) (v : Pivot) : Bool :=
  every n (fun i => every i fun j => G.upper n v i j == 0) &&
    decide (0 < lhs v n) && decide (G.T*lhs v n ≤ v.tag.d * G.rhs n v)

theorem pivot_bound {v : Pivot} (h : G.pivotOK n v) :
    (G.T:ℝ) ≤ (v.tag.d:ℝ) *
      |(normals (fun i : Fin n => G.plane n (nget v.perm i))).det| := by
  simp only [pivotOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h,hL⟩,hb⟩ := h
  let A := normals (fun i : Fin n => G.plane n (nget v.perm i))
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (lower v.elim i j:ℝ)
  have hlow : L.IsLowerTriangular := by
    intro i j hij
    have hi : i.val < j.val := hij
    simp only [L,Matrix.of_apply,lower,ite_eq_right hi.not_ge,Int.cast_zero]
  have hval (i j : Fin n) : (L*A) i j = (G.upper n v i j:ℝ) := by
    simp only [upper,sumZ_cast,Int.cast_mul,L,A,Matrix.mul_apply,normals,Matrix.of_apply,plane]
  have hup : (L*A).IsUpperTriangular := by
    intro i j hij
    have hz := every_iff.mp (every_iff.mp h i) ⟨j.val,hij⟩
    change (G.upper n v i j == 0) = true at hz
    rw [hval,eq_of_beq hz,Int.cast_zero]
  have he : (G.rhs n v:ℝ) = (lhs v n:ℝ)*|A.det| := by
    have h₁ : (lhs v n:ℝ) = |L.det| := by
      rw [Matrix.det_of_isLowerTriangular L hlow,lhs,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,mulZ_cast]
      rfl
    have h₂ : (G.rhs n v:ℝ) = |(L*A).det| := by
      rw [Matrix.det_of_isUpperTriangular hup,rhs,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,mulZ_cast]
      simp only [hval]
    rw [h₁,h₂,Matrix.det_mul,abs_mul]
  have hh : (G.T:ℝ)*lhs v n ≤ v.tag.d * (G.rhs n v:ℝ) := by exact_mod_cast hb
  rw [he,← mul_assoc,mul_right_comm] at hh
  exact le_of_mul_le_mul_right hh (by exact_mod_cast hL)

def endOK (G : Grid) (n : ℕ) (V : List Spot) (v : Pivot) : Bool :=
  match V[v.point]? with
  | none => false
  | some o => (v.tag.d != 0) && cover v.tag.key o.tight &&
    every n (fun i => v.tag.key.testBit (nget v.perm i)) &&
    decide (v.tag.d*o.cost ≤ v.tag.m) && G.pivotOK n v

theorem ends {V : List Spot} (hv : ∀ z ∈ V, (G.setup F ht hc).Correct z)
    {P : List Pivot} (h : P.all (G.endOK n V)) :
    (G.setup F ht hc).Ready n (P.map Pivot.tag) := by
  intro t ht'
  obtain ⟨v,hm,rfl⟩ := List.mem_map.mp ht'
  have hl := List.all_eq_true.mp h _ hm
  unfold endOK at hl
  split at hl
  · contradiction
  next o ho =>
    simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at hl
    obtain ⟨⟨⟨⟨hd,hc'⟩,ha⟩,hw⟩,hq⟩ := hl
    rw [FanModel.Backed,ite_eq_right hd]
    exact FanModel.terminal (hv o (List.mem_of_getElem? ho)) hc'
      (fun i : Fin n => nget v.perm i) (every_iff.mp ha) (pivot_bound hq) hw

end Grid

end WangS7.Poly.Cert
end

end
