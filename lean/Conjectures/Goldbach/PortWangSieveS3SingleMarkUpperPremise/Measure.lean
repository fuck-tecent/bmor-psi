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
