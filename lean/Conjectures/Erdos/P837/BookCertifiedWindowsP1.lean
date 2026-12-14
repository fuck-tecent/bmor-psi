import Mathlib

namespace ProofMesh.Node_p837_book_certified_windows_v1
section ProofMeshHelpers
section PMCombined0
open scoped BigOperators
namespace P837Glue
noncomputable def cubic (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) : ℝ :=
  6 * ∑ p ∈ T, w p.1 * (w p.2.1 * w p.2.2)

end P837Glue
open scoped BigOperators
open Filter
namespace P837Range
open P837Glue

def Valid (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) : Prop :=
  ∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
    p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R

def Weights (R : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ i ∈ R, 0 ≤ w i) ∧ ∑ i ∈ R, w i = 1

def Spectrum : Set ℝ := { x | 0 ≤ x ∧ ∀ ε > (0 : ℝ),
    ∃ (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ),
      Valid R T ∧ Weights R w ∧ x - ε < cubic T w ∧
      ∀ u, Weights R u → cubic T u ≤ x }

theorem spectrum_closed_from_below (x : ℝ)
    (h : ∀ ε > (0 : ℝ), ∃ y ∈ Spectrum, x - ε < y ∧ y ≤ x) :
    x ∈ Spectrum := by
  obtain ⟨z,hz,_,hzx⟩ := h 1 zero_lt_one
  refine ⟨hz.1.trans hzx,?_⟩
  intro ε hε
  obtain ⟨y,hy,hxy,hyx⟩ := h (ε/2) (by positivity)
  obtain ⟨R,T,w,hv,hw,hval,hupper⟩ := hy.2 (ε/2) (by positivity)
  exact ⟨R,T,w,hv,hw,by linarith,fun u hu => (hupper u hu).trans hyx⟩

end P837Range
open scoped BigOperators
namespace P837Pairs

def ltPairs (K : Finset ℕ) := (K ×ˢ K).filter (fun p => p.1 < p.2)

theorem two_sum_pair (K : Finset ℕ) (w : ℕ → ℝ) :
    2 * (∑ p ∈ ltPairs K, w p.1 * w p.2) =
      (∑ i ∈ K, w i)^2 - ∑ i ∈ K, w i ^ 2 := by
  classical
  let L := ltPairs K
  let R := (K ×ˢ K).filter (fun p => p.2 < p.1)
  let D := (K ×ˢ K).filter (fun p => p.1 = p.2)
  have hLR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro p hL hR
    exact lt_asymm (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hR).2
  have hLRD : Disjoint (L ∪ R) D := by
    rw [Finset.disjoint_left]
    intro p hU hD
    rcases Finset.mem_union.mp hU with hL|hR
    · exact (ne_of_lt (Finset.mem_filter.mp hL).2) (Finset.mem_filter.mp hD).2
    · exact (ne_of_gt (Finset.mem_filter.mp hR).2) (Finset.mem_filter.mp hD).2
  have hu : K ×ˢ K = (L ∪ R) ∪ D := by
    ext p
    simp [L,R,D,ltPairs]
    have hr := lt_trichotomy p.1 p.2
    tauto
  have hr : (∑ p ∈ R, w p.1*w p.2) = ∑ p ∈ L, w p.1*w p.2 := by
    refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simp [R] at hp
      simp [L,ltPairs,hp.1.1,hp.1.2,hp.2]
    · intro a ha b hb hab
      simpa using congrArg Prod.swap hab
    · intro p hp
      refine ⟨p.swap,?_,by simp⟩
      simp [L,ltPairs] at hp
      simp [R,hp.1.1,hp.1.2,hp.2]
    · intro p hp
      exact mul_comm _ _
  have hd : (∑ p ∈ D, w p.1*w p.2) = ∑ i ∈ K, w i^2 := by
    symm
    refine Finset.sum_bij (fun i _ => (i,i)) ?_ ?_ ?_ ?_
    · intro i hi
      simp [D,hi]
    · intro a ha b hb hab
      exact congrArg Prod.fst hab
    · intro p hp
      simp [D] at hp
      exact ⟨p.1,hp.1.1,Prod.ext rfl hp.2⟩
    · intro i hi
      exact pow_two _
  have h : (∑ i ∈ K, w i)^2 = (∑ p ∈ L, w p.1*w p.2) +
      (∑ p ∈ L, w p.1*w p.2) + ∑ i ∈ K, w i^2 := by
    rw [pow_two,Finset.sum_mul_sum,← Finset.sum_product K K (fun p : ℕ × ℕ => w p.1 * w p.2),hu,Finset.sum_union hLRD,
      Finset.sum_union hLR,hr,hd]
  change 2 * (∑ p ∈ L, w p.1*w p.2) = _
  linarith

theorem pair_upper (K : Finset ℕ) (hK : 0 < K.card) (w : ℕ → ℝ) :
    2 * ∑ p ∈ ltPairs K, w p.1*w p.2 ≤
      (1 - (K.card : ℝ)⁻¹) * (∑ i ∈ K, w i)^2 := by
  have hpos : (0 : ℝ) < K.card := by exact_mod_cast hK
  have hC := Finset.sum_mul_sq_le_sq_mul_sq K w (fun _ => (1 : ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul] at hC
  rw [two_sum_pair]
  have hD : (∑ i ∈ K, w i)^2 / (K.card : ℝ) ≤ ∑ i ∈ K, w i^2 :=
    (div_le_iff₀ hpos).2 (by simpa [mul_comm] using hC)
  rw [sub_mul,one_mul,inv_mul_eq_div]
  linarith

end P837Pairs
open scoped BigOperators
open Filter
namespace P837Product
open P837Range P837Glue
theorem cubic_congr (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (hT : Valid R T)
    {w u : ℕ→ℝ} (h : ∀ i ∈ R,w i = u i) : cubic T w = cubic T u := by
  unfold cubic
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨_,_,h1,h2,h3⟩ := hT _ hp
  rw [h _ h1,h _ h2,h _ h3]

end P837Product

namespace P837Substitution
open P837Range P837Glue

noncomputable def functional (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (coeff z : ℕ → ℝ) : ℝ :=
  cubic T z + ∑ i ∈ R, coeff i * (z i)^3

theorem functional_loss {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)} {q q' z : ℕ → ℝ}
    (hz : Weights R z) {δ : ℝ} (hδ : 0 ≤ δ)
    (hqq : ∀ i ∈ R,q i - δ ≤ q' i) :
    functional R T q z - δ ≤ functional R T q' z := by
  have h1 (i : ℕ) (hi : i ∈ R) : z i ≤ 1 :=
    (Finset.single_le_sum (f:=z) hz.1 hi).trans_eq hz.2
  have h3 (i : ℕ) (hi : i ∈ R) : (z i)^3 ≤ z i := by
    have hsq := pow_le_pow_left₀ (hz.1 i hi) (h1 i hi) 2
    have hprod := mul_le_mul_of_nonneg_left hsq (hz.1 i hi)
    rw [one_pow,mul_one] at hprod
    simpa only [pow_succ',pow_one] using hprod
  have hsum : ∑ i ∈ R,(z i)^3 ≤ 1 := (Finset.sum_le_sum h3).trans_eq hz.2
  have hbig : ∑ i ∈ R,(q i - δ)*(z i)^3 ≤ ∑ i ∈ R,q' i * (z i)^3 :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hqq i hi) (pow_nonneg (hz.1 i hi) 3))
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hbig
  have hprod := mul_le_mul_of_nonneg_left hsum hδ
  unfold functional
  linarith

end P837Substitution
open scoped BigOperators Topology
namespace P837Substitution
open P837Range P837Glue

noncomputable def extendWeight (R : Finset ℕ) (z : R → ℝ) (i : ℕ) : ℝ :=
  if h : i ∈ R then z ⟨i,h⟩ else 0

theorem sum_extend (R : Finset ℕ) (z : R → ℝ) :
    (∑ i ∈ R, extendWeight R z i) = ∑ i : R,z i := by
  classical
  rw [← Finset.sum_attach R (extendWeight R z)]
  apply Finset.sum_congr rfl
  intro i hi
  simp [extendWeight,i.2]

theorem extend_weights {R : Finset ℕ} {z : R → ℝ} (hz : z ∈ stdSimplex ℝ R) :
    Weights R (extendWeight R z) := by
  refine ⟨?_,(sum_extend R z).trans hz.2⟩
  intro i hi
  simpa [extendWeight,hi] using hz.1 ⟨i,hi⟩

theorem restrict_weights {R : Finset ℕ} {z : ℕ → ℝ} (hz : Weights R z) :
    (fun i : R => z i) ∈ stdSimplex ℝ R := by
  refine ⟨fun i => hz.1 i i.2,?_⟩
  change (∑ i ∈ R.attach,z i) = 1
  rw [Finset.sum_attach]
  exact hz.2

theorem extend_continuous (R : Finset ℕ) (i : ℕ) :
    Continuous (fun z : R → ℝ => extendWeight R z i) := by
  by_cases h : i ∈ R
  · simpa only [extendWeight,dite_eq_left h] using
      (continuous_apply (⟨i,h⟩ : R) : Continuous fun z : R → ℝ => z ⟨i,h⟩)
  · simpa only [extendWeight,dite_eq_right h] using
      (continuous_const : Continuous fun _ : R → ℝ => (0:ℝ))

theorem exists_functional_maximum (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ × ℕ × ℕ)) (hT : Valid R T) (q : ℕ → ℝ) :
    ∃ u, Weights R u ∧ ∀ v, Weights R v → functional R T q v ≤ functional R T q u := by
  classical
  let f (z : R → ℝ) := functional R T q (extendWeight R z)
  have hc : Continuous f := by
    unfold f functional cubic
    refine (continuous_const.mul (continuous_finsetSum T (fun p _ => ?_))).add
      (continuous_finsetSum R (fun i _ => continuous_const.mul ((extend_continuous R i).pow 3)))
    exact (extend_continuous R p.1).mul
      ((extend_continuous R p.2.1).mul (extend_continuous R p.2.2))
  obtain ⟨i,hi⟩ := hR
  obtain ⟨z,hz,hmax⟩ := (isCompact_stdSimplex ℝ R).exists_isMaxOn
    ⟨Pi.single ⟨i,hi⟩ 1,single_mem_stdSimplex ℝ (⟨i,hi⟩ : R)⟩ hc.continuousOn
  refine ⟨extendWeight R z,extend_weights hz,?_⟩
  intro v hv
  have hm := hmax (restrict_weights hv)
  change functional R T q (extendWeight R (fun i : R => v i)) ≤ _ at hm
  have he (j : ℕ) (hj : j ∈ R) :
      extendWeight R (fun i : R => v i) j = v j := by simp [extendWeight,hj]
  unfold functional at hm ⊢
  rwa [P837Product.cubic_congr R T hT he,
    Finset.sum_congr rfl (fun j hj => by rw [he j hj])] at hm

def IsOptimum (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (q : ℕ → ℝ) (y : ℝ) : Prop :=
  (∀ v, Weights R v → functional R T q v ≤ y) ∧
  ∃ u, Weights R u ∧ functional R T q u = y

theorem optimum_lipschitz {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {q q' : ℕ → ℝ} {y y' δ : ℝ} (hδ : 0 ≤ δ)
    (hy : IsOptimum R T q y) (hy' : IsOptimum R T q' y')
    (h : ∀ i ∈ R, |q i-q' i| ≤ δ) : |y-y'| ≤ δ := by
  obtain ⟨u,hu,huv⟩ := hy.2
  obtain ⟨v,hv,hvv⟩ := hy'.2
  have h1 : functional R T q u - δ ≤ y' := (functional_loss hu hδ (fun i hi => by
    linarith [(abs_le.mp (h i hi)).2])).trans (hy'.1 _ hu)
  have h2 : functional R T q' v - δ ≤ y := (functional_loss hv hδ (fun i hi => by
    linarith [(abs_le.mp (h i hi)).1])).trans (hy.1 _ hv)
  rw [huv] at h1
  rw [hvv] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem optimum_monotone {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {q q' : ℕ → ℝ} {y y' : ℝ}
    (hy : IsOptimum R T q y) (hy' : IsOptimum R T q' y')
    (h : ∀ i ∈ R, q i ≤ q' i) : y ≤ y' := by
  obtain ⟨u,hu,huv⟩ := hy.2
  have h1 := (functional_loss hu (show (0:ℝ) ≤ 0 by rfl) (fun i hi => by simpa using h i hi)).trans
    (hy'.1 _ hu)
  simpa [huv] using h1

end P837Substitution
open scoped BigOperators Topology
namespace P837Substitution
open P837Range

noncomputable def optimum (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ × ℕ × ℕ)) (hT : Valid R T) (q : ℕ → ℝ) : ℝ :=
  functional R T q (Classical.choose (exists_functional_maximum R hR T hT q))

theorem isOptimum_optimum (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ × ℕ × ℕ)) (hT : Valid R T) (q : ℕ → ℝ) :
    IsOptimum R T q (optimum R hR T hT q) := by
  refine ⟨(Classical.choose_spec (exists_functional_maximum R hR T hT q)).2,?_⟩
  exact ⟨_,(Classical.choose_spec (exists_functional_maximum R hR T hT q)).1,rfl⟩

theorem optimum_param_lipschitz (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ × ℕ × ℕ)) (hT : Valid R T) (q : ℝ → ℕ → ℝ)
    (h : ∀ a b, ∀ i ∈ R, |q a i - q b i| ≤ |a-b|) :
    LipschitzWith 1 (fun a => optimum R hR T hT (q a)) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have h' := optimum_lipschitz (abs_nonneg (a-b))
    (isOptimum_optimum R hR T hT (q a)) (isOptimum_optimum R hR T hT (q b)) (h a b)
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using h'

noncomputable def moveCoeff (q : ℕ → ℝ) (S : Finset ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  q i + (if i ∈ S then t else 0)

theorem functional_moveCoeff (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (q z : ℕ → ℝ)
    (S : Finset ℕ) (hS : S ⊆ R) (a b : ℝ) :
    functional R T (moveCoeff q S b) z =
      functional R T (moveCoeff q S a) z + (b-a) * ∑ i ∈ S, (z i)^3 := by
  have hf : ∑ i ∈ R, (if i ∈ S then b-a else 0)*z i^3 =
      (b-a) * ∑ i ∈ S, z i^3 := by
    rw [Finset.mul_sum]
    have hsum := Finset.sum_subset hS
      (f := fun i => (if i ∈ S then b-a else 0)*z i^3)
      (fun i _ hi => by simp [hi])
    rw [← hsum]
    exact Finset.sum_congr rfl (fun i hi => by simp [hi])
  have hs : ∑ i ∈ R, moveCoeff q S b i * z i^3 =
      (∑ i ∈ R, moveCoeff q S a i * z i^3) +
        ∑ i ∈ R, (if i ∈ S then b-a else 0)*z i^3 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : i ∈ S
    · simp [moveCoeff,h]
      ring
    · simp [moveCoeff,h]
  unfold functional
  rw [hs,hf,add_assoc]

theorem optimum_moveCoeff_bracket (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (q : ℕ → ℝ) (S : Finset ℕ) (hS : S ⊆ R) {a b y y' : ℝ}
    (hy : IsOptimum R T (moveCoeff q S a) y)
    (hy' : IsOptimum R T (moveCoeff q S b) y') :
    ∃ u v, Weights R u ∧ Weights R v ∧
      functional R T (moveCoeff q S a) u = y ∧
      functional R T (moveCoeff q S b) v = y' ∧
      (b-a)*(∑ i ∈ S,(u i)^3) ≤ y'-y ∧
      y'-y ≤ (b-a)*(∑ i ∈ S,(v i)^3) := by
  obtain ⟨u,hu,huv⟩ := hy.2
  obtain ⟨v,hv,hvv⟩ := hy'.2
  refine ⟨u,v,hu,hv,huv,hvv,?_,?_⟩
  · have hh := hy'.1 u hu
    rw [functional_moveCoeff R T q u S hS a b,huv] at hh
    linarith
  · have hh := hy.1 v hv
    rw [functional_moveCoeff R T q v S hS a b] at hvv
    linarith

end P837Substitution
open Filter
open scoped BigOperators Topology
namespace P837Substitution
open P837Range P837Glue

noncomputable def affineWeight (z d : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℝ :=
  z i + t*d i

theorem affine_total {R : Finset ℕ} {z d : ℕ → ℝ} (hz : Weights R z)
    (hd : ∑ i ∈ R,d i = 0) (t : ℝ) :
    ∑ i ∈ R,affineWeight z d t i = 1 := by
  unfold affineWeight
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hz.2,hd,mul_zero,add_zero]

@[local simp] theorem affine_zero (z d : ℕ → ℝ) : affineWeight z d 0 = z := by
  funext i
  simp [affineWeight]

theorem eventually_affine_weights {R : Finset ℕ} {z d : ℕ → ℝ} (hz : Weights R z)
    (hd : ∑ i ∈ R,d i = 0) (hs : ∀ i ∈ R,z i = 0 → d i = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Weights R (affineWeight z d t) := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ R,0 ≤ affineWeight z d t i := by
    apply (eventually_all_finset R).2
    intro i hi
    rcases (hz.1 i hi).eq_or_lt with he|he
    · exact Eventually.of_forall (fun t => by simp [affineWeight,← he,hs i hi he.symm])
    · have hc : Continuous fun t : ℝ => affineWeight z d t i := by
        unfold affineWeight
        fun_prop
      exact (hc.continuousAt (x:=0)).eventually_const_lt (by simpa using he) |>.mono
        (fun t ht => le_of_lt ht)
  exact h.mono (fun t ht => ⟨ht,affine_total hz hd t⟩)

theorem eventually_affine_right_weights {R : Finset ℕ} {z d : ℕ → ℝ} (hz : Weights R z)
    (hd : ∑ i ∈ R,d i = 0) (hs : ∀ i ∈ R,z i = 0 → 0 ≤ d i) :
    ∀ᶠ t in 𝓝[Set.Ici (0 : ℝ)] 0, Weights R (affineWeight z d t) := by
  have h : ∀ᶠ t in 𝓝[Set.Ici (0 : ℝ)] 0, ∀ i ∈ R,0 ≤ affineWeight z d t i := by
    apply (eventually_all_finset R).2
    intro i hi
    rcases (hz.1 i hi).eq_or_lt with he|he
    · filter_upwards [self_mem_nhdsWithin (s:=Set.Ici (0:ℝ)) (a:=0)] with t ht
      simpa [affineWeight,← he] using mul_nonneg ht (hs i hi he.symm)
    · have hc : Continuous fun t : ℝ => affineWeight z d t i := by
        unfold affineWeight
        fun_prop
      exact ((hc.continuousAt (x:=0)).eventually_const_lt (by simpa using he) |>.mono
        (fun t ht => le_of_lt ht)).filter_mono nhdsWithin_le_nhds
  exact h.mono (fun t ht => ⟨ht,affine_total hz hd t⟩)

noncomputable def functionalSlope (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (q z d : ℕ→ℝ) : ℝ :=
  6 * (∑ p ∈ T, (d p.1 * (z p.2.1 * z p.2.2) +
    z p.1 * (d p.2.1 * z p.2.2 + z p.2.1 * d p.2.2))) +
  ∑ i ∈ R, q i * (3 * (z i)^2 * d i)

theorem functional_directional (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (q z d : ℕ→ℝ) :
    HasDerivAt (fun t => functional R T q (affineWeight z d t))
      (functionalSlope R T q z d) 0 := by
  have h (i : ℕ) : HasDerivAt (fun t : ℝ => affineWeight z d t i) (d i) 0 := by
    unfold affineWeight
    apply (hasDerivAt_const_add_iff (z i)).2
    simpa only [one_mul,id_eq] using (hasDerivAt_id (0:ℝ)).mul_const (d i)
  unfold functional functionalSlope cubic
  apply HasDerivAt.add
  · apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro p hp
    have hh := (h p.1).fun_mul ((h p.2.1).fun_mul (h p.2.2))
    simpa [mul_comm,mul_left_comm,mul_assoc,add_comm] using hh
  · apply HasDerivAt.fun_sum
    intro i hi
    have hh := ((h i).fun_pow 3).const_mul (q i)
    simpa using hh

theorem optimum_directional_zero {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {q z d : ℕ→ℝ} (hz : Weights R z)
    (hmax : ∀ w, Weights R w → functional R T q w ≤ functional R T q z)
    (hd : ∑ i ∈ R,d i = 0) (hs : ∀ i ∈ R,z i = 0 → d i = 0) :
    functionalSlope R T q z d = 0 := by
  have hm : IsLocalMax (fun t => functional R T q (affineWeight z d t)) 0 := by
    exact (eventually_affine_weights hz hd hs).mono (fun t ht => by simpa using hmax _ ht)
  exact hm.hasDerivAt_eq_zero (functional_directional R T q z d)

theorem optimum_directional_nonpos {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {q z d : ℕ→ℝ} (hz : Weights R z)
    (hmax : ∀ w, Weights R w → functional R T q w ≤ functional R T q z)
    (hd : ∑ i ∈ R,d i = 0) (hs : ∀ i ∈ R,z i = 0 → 0 ≤ d i) :
    functionalSlope R T q z d ≤ 0 := by
  have hm : IsLocalMaxOn (fun t => functional R T q (affineWeight z d t)) (Set.Ici (0 : ℝ)) 0 := by
    exact (eventually_affine_right_weights hz hd hs).mono (fun t ht => by simpa using hmax _ ht)
  have hc : (1 : ℝ) ∈ posTangentConeAt (Set.Ici (0 : ℝ)) 0 := by
    rw [one_mem_posTangentConeAt_iff_frequently]
    have he : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0, t ∈ Set.Ioi (0:ℝ) := self_mem_nhdsWithin
    exact he.frequently.mono (fun t ht => Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le)
  simpa using hm.hasFDerivWithinAt_nonpos
    (functional_directional R T q z d).hasFDerivAt.hasFDerivWithinAt hc

end P837Substitution

namespace P837BookTaylor

variable {K : Type*} [Field K] [CharZero K]

def P (ρ q₁ q₂ a s d : K) : K :=
  let z := 1-a-s
  3*a*((1-a)^2-(s^2+d^2)/2-z^2*ρ) +
  (3/2)*(s^2-d^2)*z + q₁*((s+d)/2)^3 + q₂*((s-d)/2)^3 + 4*z^3*ρ^2/9

def grad (ρ q₁ q₂ a s d : K) : K × K × K :=
  let z := 1-a-s
  let u := (s+d)/2
  let v := (s-d)/2
  let b := (1-a)^2-(s^2+d^2)/2-z^2*ρ
  let ca := 4*z^2*ρ^2/3
  (3*b+3*a*(-2*(1-a)+2*z*ρ)-(3/2)*(s^2-d^2)-ca,
   3*a*(-s+2*z*ρ)+3*s*z-(3/2)*(s^2-d^2)+(3/2)*(q₁*u^2+q₂*v^2)-ca,
   -3*a*d-3*d*z+(3/2)*(q₁*u^2-q₂*v^2))

def hess (ρ q₁ q₂ a s d : K) : K × K × K × K × K × K :=
  let z := 1-a-s
  let u := (s+d)/2
  let v := (s-d)/2
  let k := 8*z*ρ^2/3
  let Q := (3/2)*(q₁*u+q₂*v)
  (6*(-2*(1-a)+2*z*ρ)+3*a*(2-2*ρ)+k,
   3*(-s+2*z*ρ)-6*a*ρ-3*s+k,
   0,
   3*a*(-1-2*ρ)+3*z-6*s+Q+k,
   3*d+(3/2)*(q₁*u-q₂*v),
   -3*a-3*z+Q)

def cubic (ρ q₁ q₂ x y w : K) : K :=
  3*x*(x^2-(y^2+w^2)/2-(x+y)^2*ρ) -
  (3/2)*(y^2-w^2)*(x+y) +
  q₁*((y+w)/2)^3+q₂*((y-w)/2)^3-4*(x+y)^3*ρ^2/9

theorem identity (ρ q₁ q₂ a s d x y w t : K) :
    let (g₁,g₂,g₃) := grad ρ q₁ q₂ a s d
    let (h₁,h₂,h₃,h₄,h₅,h₆) := hess ρ q₁ q₂ a s d
    P ρ q₁ q₂ (a+t*x) (s+t*y) (d+t*w) =
      P ρ q₁ q₂ a s d +
      t*(g₁*x+g₂*y+g₃*w) +
      (t^2/2)*(h₁*x^2+2*h₂*x*y+2*h₃*x*w+h₄*y^2+2*h₅*y*w+h₆*w^2) +
      t^3*cubic ρ q₁ q₂ x y w := by
  dsimp [P, grad, hess, cubic]
  ring

end P837BookTaylor

namespace P837SpectralArithmetic

theorem quadratic_nonneg_of_principal_minors (a b c d e f x y z : ℝ)
    (ha : 0 < a) (hB : 0 < a*d-b^2)
    (hC : 0 < a*d*f+2*b*c*e-a*e^2-d*c^2-f*b^2) :
    0 ≤ a*x^2+2*b*x*y+2*c*x*z+d*y^2+2*e*y*z+f*z^2 := by
  let B := a*d-b^2
  let C := a*d*f+2*b*c*e-a*e^2-d*c^2-f*b^2
  have hB0 : B ≠ 0 := ne_of_gt hB
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hB' : 0 < B := hB
  have hC' : 0 < C := hC
  have h : a*x^2+2*b*x*y+2*c*x*z+d*y^2+2*e*y*z+f*z^2 =
      a*(x+(b*y+c*z)/a)^2+(B/a)*(y+(a*e-b*c)*z/B)^2+(C/B)*z^2 := by
    field_simp [hB0,ha0]
    dsimp [B,C]
    ring
  rw [h]
  exact add_nonneg
    (add_nonneg (mul_nonneg ha.le (sq_nonneg _))
      (mul_nonneg (div_nonneg hB'.le ha.le) (sq_nonneg _)))
    (mul_nonneg (div_nonneg hC'.le hB'.le) (sq_nonneg _))

theorem cubic_stationary_value_bound
    (A B C D g₁ g₂ g₃ v₁ v₂ v₃ : ℝ)
    (hB : B = g₁*v₁+g₂*v₂+g₃*v₃)
    (hC : C ≤ -(v₁^2+v₂^2+v₃^2)/3)
    (hstat : B+2*C+3*D=0) :
    A+B+C+D ≤ A+(g₁^2+g₂^2+g₃^2) := by
  have h₀ : A+B+C+D = A+2*B/3+C/3 := by linarith
  have h₁ := sq_nonneg (g₁-v₁/3)
  have h₂ := sq_nonneg (g₂-v₂/3)
  have h₃ := sq_nonneg (g₃-v₃/3)
  rw [h₀,hB]
  nlinarith [h₁,h₂,h₃]

end P837SpectralArithmetic

open Filter
open scoped Topology
namespace P837BookStationarity
open P837BookTaylor

def feasible (a s d : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ s+d ∧ 0 ≤ s-d ∧ 0 ≤ 1-a-s

def strict (a s d : ℝ) : Prop :=
  0 < a ∧ 0 < s+d ∧ 0 < s-d ∧ 0 < 1-a-s

theorem eventually_feasible (a s d x y w : ℝ) (h : strict x y w) :
    ∀ᶠ t in 𝓝 (1 : ℝ), feasible (a+t*(x-a)) (s+t*(y-s)) (d+t*(w-d)) := by
  have hlin (c v : ℝ) : Tendsto (fun t : ℝ => c+t*(v-c)) (𝓝 1) (𝓝 v) := by
    have hc : Continuous (fun t : ℝ => c+t*(v-c)) := by fun_prop
    have he : c+1*(v-c) = v := by ring
    have ht : Tendsto (fun t : ℝ => c+t*(v-c)) (𝓝 1) (𝓝 (c+1*(v-c))) :=
      hc.continuousAt
    rwa [he] at ht
  have ha := hlin a x
  have hs := hlin s y
  have hd := hlin d w
  have hz := ((tendsto_const_nhds (x:=(1:ℝ))).sub ha).sub hs
  filter_upwards [ha.eventually_const_lt h.1, (hs.add hd).eventually_const_lt h.2.1,
    (hs.sub hd).eventually_const_lt h.2.2.1, hz.eventually_const_lt h.2.2.2] with t h1 h2 h3 h4
  exact ⟨h1.le,h2.le,h3.le,h4.le⟩

noncomputable def lin (ρ q₁ q₂ a s d u v w : ℝ) : ℝ :=
  let g := grad ρ q₁ q₂ a s d
  g.1*u+g.2.1*v+g.2.2*w

noncomputable def quad (ρ q₁ q₂ a s d u v w : ℝ) : ℝ :=
  let h := hess ρ q₁ q₂ a s d
  (h.1*u^2+2*h.2.1*u*v+2*h.2.2.1*u*w+h.2.2.2.1*v^2+
    2*h.2.2.2.2.1*v*w+h.2.2.2.2.2*w^2)/2

theorem line_value (ρ q₁ q₂ a s d u v w t : ℝ) :
    P ρ q₁ q₂ (a+t*u) (s+t*v) (d+t*w) =
    P ρ q₁ q₂ a s d + t*lin ρ q₁ q₂ a s d u v w +
      t^2*quad ρ q₁ q₂ a s d u v w + t^3*cubic ρ q₁ q₂ u v w := by
  simpa only [lin,quad,mul_div_assoc,div_mul_eq_mul_div] using identity ρ q₁ q₂ a s d u v w t

theorem polyDerivOne (A B C D : ℝ) :
    HasDerivAt (fun t => A+t*B+t^2*C+t^3*D) (B+2*C+3*D) 1 := by
  have h : HasDerivAt (fun t : ℝ => t) 1 1 := hasDerivAt_id _
  have ht := (((hasDerivAt_const (1:ℝ) A).add (h.mul_const B)).add
    ((h.fun_pow 2).mul_const C)).add ((h.fun_pow 3).mul_const D)
  change HasDerivAt (fun t : ℝ => A+t*B+t^2*C+t^3*D) _ 1 at ht
  norm_num at ht
  exact ht

theorem chart_max_stationary (ρ q₁ q₂ a s d x y w : ℝ) (h : strict x y w)
    (hmax : ∀ a' s' d', feasible a' s' d' → P ρ q₁ q₂ a' s' d' ≤ P ρ q₁ q₂ x y w) :
    lin ρ q₁ q₂ a s d (x-a) (y-s) (w-d) +
      2*quad ρ q₁ q₂ a s d (x-a) (y-s) (w-d) +
      3*cubic ρ q₁ q₂ (x-a) (y-s) (w-d) = 0 := by
  let F (t : ℝ) := P ρ q₁ q₂ (a+t*(x-a)) (s+t*(y-s)) (d+t*(w-d))
  have hF1 : F 1 = P ρ q₁ q₂ x y w := by
    unfold F
    simp
  have hm : IsLocalMax F 1 := (eventually_feasible a s d x y w h).mono
    (fun t ht => by rw [hF1]; exact hmax _ _ _ ht)
  apply hm.hasDerivAt_eq_zero
  have hh := polyDerivOne (P ρ q₁ q₂ a s d)
    (lin ρ q₁ q₂ a s d (x-a) (y-s) (w-d))
    (quad ρ q₁ q₂ a s d (x-a) (y-s) (w-d))
    (cubic ρ q₁ q₂ (x-a) (y-s) (w-d))
  have he : F = fun t => P ρ q₁ q₂ a s d +
      t*lin ρ q₁ q₂ a s d (x-a) (y-s) (w-d) +
      t^2*quad ρ q₁ q₂ a s d (x-a) (y-s) (w-d) +
      t^3*cubic ρ q₁ q₂ (x-a) (y-s) (w-d) :=
    funext (fun t => line_value ρ q₁ q₂ a s d (x-a) (y-s) (w-d) t)
  rw [he]
  exact hh

theorem certified_book_upper (ρ q₁ q₂ a s d x y w : ℝ) (h : strict x y w)
    (hmax : ∀ a' s' d', feasible a' s' d' → P ρ q₁ q₂ a' s' d' ≤ P ρ q₁ q₂ x y w)
    (hH : ∀ u v w, quad ρ q₁ q₂ a s d u v w ≤ -(u^2+v^2+w^2)/3) :
    let g := grad ρ q₁ q₂ a s d
    P ρ q₁ q₂ x y w ≤ P ρ q₁ q₂ a s d + (g.1^2+g.2.1^2+g.2.2^2) := by
  let A := P ρ q₁ q₂ a s d
  let B := lin ρ q₁ q₂ a s d (x-a) (y-s) (w-d)
  let C := quad ρ q₁ q₂ a s d (x-a) (y-s) (w-d)
  let D := cubic ρ q₁ q₂ (x-a) (y-s) (w-d)
  let g := grad ρ q₁ q₂ a s d
  have hval : P ρ q₁ q₂ x y w = A+B+C+D := by
    simpa [A,B,C,D] using line_value ρ q₁ q₂ a s d (x-a) (y-s) (w-d) 1
  change P ρ q₁ q₂ x y w ≤ A + (g.1^2+g.2.1^2+g.2.2^2)
  rw [hval]
  exact P837SpectralArithmetic.cubic_stationary_value_bound A B C D g.1 g.2.1 g.2.2
    (x-a) (y-s) (w-d) rfl (hH _ _ _) (chart_max_stationary ρ q₁ q₂ a s d x y w h hmax)

end P837BookStationarity
open scoped Topology
namespace P837BookStationarity
open P837BookTaylor

noncomputable def body (ρ q₁ q₂ a u v z : ℝ) : ℝ :=
  3*a*((1-a)^2-u^2-v^2-ρ*z^2) + 6*u*v*z +
    q₁*u^3+q₂*v^3+(4/9)*ρ^2*z^3

theorem p_eq_body (ρ q₁ q₂ a s d : ℝ) :
    P ρ q₁ q₂ a s d = body ρ q₁ q₂ a ((s+d)/2) ((s-d)/2) (1-a-s) := by
  unfold P body
  ring

theorem schur_book {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    u^3+v^3+z^3+24*u*v*z ≤ (u+v+z)^3 := by
  have he : (u+v+z)^3-(u^3+v^3+z^3+24*u*v*z) =
      3*(u*(v-z)^2+v*(u-z)^2+z*(u-v)^2) := by ring
  have h1 := mul_nonneg hu (sq_nonneg (v-z))
  have h2 := mul_nonneg hv (sq_nonneg (u-z))
  have h3 := mul_nonneg hz (sq_nonneg (u-v))
  linarith

theorem body_no_apex {ρ q₁ q₂ u v z : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) (hq₁ : q₁ ≤ 4/9) (hq₂ : q₂ ≤ 4/9)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) (hm : u+v+z = 1) :
    body ρ q₁ q₂ 0 u v z ≤ 4/9 := by
  have h := schur_book hu hv hz
  rw [hm] at h
  norm_num at h
  have hp := mul_nonneg (mul_nonneg hu hv) hz
  have h1 := mul_le_mul_of_nonneg_right hq₁ (pow_nonneg hu 3)
  have h2 := mul_le_mul_of_nonneg_right hq₂ (pow_nonneg hv 3)
  have hq : (4/9:ℝ)*ρ^2 ≤ 4/9 := by
    have hsq := pow_le_pow_left₀ hρ0 hρ 2
    linarith
  have h3 := mul_le_mul_of_nonneg_right hq (pow_nonneg hz 3)
  unfold body
  simp only [mul_zero,zero_mul,zero_add]
  nlinarith

theorem body_no_book {ρ q₁ q₂ a u v z : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) (hq₁ : q₁ ≤ 4/9) (hq₂ : q₂ ≤ 4/9)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hm : a+u+v+z = 1) (hbook : u*v*z = 0) :
    body ρ q₁ q₂ a u v z ≤ 4/9 := by
  let b := 1-a
  let Q := u^2+v^2+ρ*z^2
  have hb : b = u+v+z := by dsimp [b]; linarith
  have hb0 : 0 ≤ b := by linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hQ1 : Q ≤ b^2 := by
    rw [hb]
    unfold Q
    nlinarith [mul_le_mul_of_nonneg_right hρ (sq_nonneg z),mul_nonneg hu hv,
      mul_nonneg hu hz,mul_nonneg hv hz]
  have h1 : q₁*u^3 ≤ (4/9)*b*u^2 := by
    have h1a := mul_le_mul_of_nonneg_right hq₁ (pow_nonneg hu 3)
    nlinarith [mul_le_mul_of_nonneg_right (show u ≤ b by linarith) (sq_nonneg u)]
  have h2 : q₂*v^3 ≤ (4/9)*b*v^2 := by
    have h2a := mul_le_mul_of_nonneg_right hq₂ (pow_nonneg hv 3)
    nlinarith [mul_le_mul_of_nonneg_right (show v ≤ b by linarith) (sq_nonneg v)]
  have h3 : (4/9)*ρ^2*z^3 ≤ (4/9)*b*(ρ*z^2) := by
    have h3a := mul_le_mul_of_nonneg_right hρ hz
    have h3b := mul_le_mul_of_nonneg_right (show ρ*z ≤ b by linarith)
      (show 0 ≤ ρ*z^2 by positivity)
    nlinarith
  have hval : body ρ q₁ q₂ a u v z ≤ 3*a*b^2 + ((4/9)*b-3*a)*Q := by
    unfold body
    change 3*a*(b^2-u^2-v^2-ρ*z^2)+6*u*v*z+q₁*u^3+q₂*v^3+(4/9)*ρ^2*z^3 ≤ _
    unfold Q
    nlinarith
  by_cases hc : (4/9)*b-3*a ≤ 0
  · have hh := mul_nonpos_of_nonpos_of_nonneg hc hQ0
    have h0 := mul_nonneg (sq_nonneg (3*a-1)) (show 0 ≤ 4-3*a by dsimp [b] at hb0; linarith)
    dsimp [b] at hval
    nlinarith
  · have hh := mul_le_mul_of_nonneg_left hQ1 (le_of_lt (lt_of_not_ge hc))
    have hpow := pow_le_pow_left₀ hb0 hb1 3
    nlinarith

theorem strict_of_book_value {ρ q₁ q₂ a s d : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) (hq₁ : q₁ ≤ 4/9) (hq₂ : q₂ ≤ 4/9)
    (hf : feasible a s d) (hval : (4/9:ℝ) < P ρ q₁ q₂ a s d) :
    strict a s d := by
  let u := (s+d)/2
  let v := (s-d)/2
  let z := 1-a-s
  have hm : a+u+v+z = 1 := by dsimp [u,v,z]; ring
  have hu : 0 ≤ u := by dsimp [u]; linarith [hf.2.1]
  have hv : 0 ≤ v := by dsimp [v]; linarith [hf.2.2.1]
  have hz : 0 ≤ z := hf.2.2.2
  rw [p_eq_body] at hval
  change (4/9:ℝ) < body ρ q₁ q₂ a u v z at hval
  have ha : 0 < a := by
    by_contra! h
    have he : a = 0 := le_antisymm h hf.1
    rw [he] at hm hval
    exact (not_lt_of_ge (body_no_apex hρ0 hρ hq₁ hq₂ hu hv hz (by linarith))) hval
  have hn : u*v*z ≠ 0 := fun h => (not_lt_of_ge (body_no_book hρ0 hρ hq₁ hq₂ hf.1 hu hv hz hm h)) hval
  have hupos : 0 < u := lt_of_le_of_ne hu (by intro h; rw [←h,zero_mul,zero_mul] at hn; exact hn rfl)
  have hvpos : 0 < v := lt_of_le_of_ne hv (by intro h; rw [←h,mul_zero,zero_mul] at hn; exact hn rfl)
  have hzpos : 0 < z := lt_of_le_of_ne hz (by intro h; rw [←h,mul_zero] at hn; exact hn rfl)
  exact ⟨ha,by dsimp [u] at hupos; linarith,by dsimp [v] at hvpos; linarith,hzpos⟩

end P837BookStationarity
open scoped Topology
namespace P837BookStationarity
open P837BookTaylor

def chart : Set (ℝ × ℝ × ℝ) := {p | feasible p.1 p.2.1 p.2.2}

theorem compact_chart : IsCompact chart := by
  have h1 : IsClosed {p : ℝ×ℝ×ℝ | (0:ℝ) ≤ p.1} :=
    isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {p : ℝ×ℝ×ℝ | (0:ℝ) ≤ p.2.1+p.2.2} :=
    isClosed_le continuous_const (by fun_prop)
  have h3 : IsClosed {p : ℝ×ℝ×ℝ | (0:ℝ) ≤ p.2.1-p.2.2} :=
    isClosed_le continuous_const (by fun_prop)
  have h4 : IsClosed {p : ℝ×ℝ×ℝ | (0:ℝ) ≤ 1-p.1-p.2.1} :=
    isClosed_le continuous_const (by fun_prop)
  have hc : IsClosed chart := h1.inter (h2.inter (h3.inter h4))
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ((-1:ℝ),(-1:ℝ),(-1:ℝ))) (b := (1,1,1))) hc ?_
  intro p hp
  obtain ⟨a,s,d⟩ := p
  change feasible a s d at hp
  simp only [Set.mem_Icc,Prod.le_def]
  have h1 := hp.1
  have h2 := hp.2.1
  have h3 := hp.2.2.1
  have h4 := hp.2.2.2
  exact ⟨⟨by linarith,by linarith,by linarith⟩,⟨by linarith,by linarith,by linarith⟩⟩

theorem continuous_book_chart (ρ q₁ q₂ : ℝ) :
    Continuous (fun p : ℝ×ℝ×ℝ => P ρ q₁ q₂ p.1 p.2.1 p.2.2) := by
  have ha : Continuous (fun p : ℝ×ℝ×ℝ => p.1) := continuous_fst
  have hs : Continuous (fun p : ℝ×ℝ×ℝ => p.2.1) := continuous_fst.comp continuous_snd
  have hd : Continuous (fun p : ℝ×ℝ×ℝ => p.2.2) := continuous_snd.comp continuous_snd
  have ho : Continuous (fun _ : ℝ×ℝ×ℝ => (1:ℝ)) := continuous_const
  have hz : Continuous (fun p : ℝ×ℝ×ℝ => 1-p.1-p.2.1) := (ho.sub ha).sub hs
  have hb : Continuous (fun p : ℝ×ℝ×ℝ =>
      (1-p.1)^2-(p.2.1^2+p.2.2^2)/2-(1-p.1-p.2.1)^2*ρ) :=
    (((ho.sub ha).pow 2).sub (((hs.pow 2).add (hd.pow 2)).div_const 2)).sub ((hz.pow 2).mul_const ρ)
  have h1 := (ha.const_mul 3).mul hb
  have h2 := (((hs.pow 2).sub (hd.pow 2)).const_mul (3/2:ℝ)).mul hz
  have h3 := (((hs.add hd).div_const 2).pow 3).const_mul q₁
  have h4 := (((hs.sub hd).div_const 2).pow 3).const_mul q₂
  have h5 := (((hz.pow 3).const_mul 4).mul_const (ρ^2)).div_const 9
  change Continuous (fun p : ℝ×ℝ×ℝ =>
     3*p.1*((1-p.1)^2-(p.2.1^2+p.2.2^2)/2-(1-p.1-p.2.1)^2*ρ)+
     (3/2)*(p.2.1^2-p.2.2^2)*(1-p.1-p.2.1)+
     q₁*((p.2.1+p.2.2)/2)^3+q₂*((p.2.1-p.2.2)/2)^3+
     4*(1-p.1-p.2.1)^3*ρ^2/9)
  exact (((h1.add h2).add h3).add h4).add h5

theorem chart_nonempty : chart.Nonempty := by
  refine ⟨((0:ℝ),0,0),?_⟩
  change (0:ℝ) ≤ 0 ∧ 0 ≤ 0+0 ∧ 0 ≤ 0-0 ∧ 0 ≤ 1-0-0
  norm_num

theorem chart_has_maximum (ρ q₁ q₂ : ℝ) :
    ∃ a s d, feasible a s d ∧
      ∀ a' s' d', feasible a' s' d' → P ρ q₁ q₂ a' s' d' ≤ P ρ q₁ q₂ a s d := by
  let f : ℝ×ℝ×ℝ → ℝ := fun p => P ρ q₁ q₂ p.1 p.2.1 p.2.2
  have hc : Continuous f := continuous_book_chart ρ q₁ q₂
  have hEX : ∃ w ∈ chart, IsMaxOn f chart w :=
    IsCompact.exists_isMaxOn compact_chart chart_nonempty hc.continuousOn
  obtain ⟨x,hx,hmax⟩ := hEX
  refine ⟨x.1,x.2.1,x.2.2,?_ ,?_⟩
  · exact hx
  · intro a' s' d' hf'
    have hmem : (a',s',d') ∈ chart := hf'
    change f (a',s',d') ≤ f x
    exact hmax hmem

theorem half_hessian_le_of_minors (ρ q₁ q₂ a s d : ℝ)
    (hminor :
      let h := hess ρ q₁ q₂ a s d
      let A := -h.1-2/3
      let B := -h.2.1
      let C := -h.2.2.1
      let D := -h.2.2.2.1-2/3
      let E := -h.2.2.2.2.1
      let F := -h.2.2.2.2.2-2/3
      0 < A ∧ 0 < A*D-B^2 ∧ 0 < A*D*F+2*B*C*E-A*E^2-D*C^2-F*B^2) :
    ∀ u v w, quad ρ q₁ q₂ a s d u v w ≤ -(u^2+v^2+w^2)/3 := by
  intro u v w
  let h := hess ρ q₁ q₂ a s d
  have hpos := P837SpectralArithmetic.quadratic_nonneg_of_principal_minors
    (-h.1-2/3) (-h.2.1) (-h.2.2.1) (-h.2.2.2.1-2/3) (-h.2.2.2.2.1)
    (-h.2.2.2.2.2-2/3) u v w hminor.1 hminor.2.1 hminor.2.2
  change (h.1*u^2+2*h.2.1*u*v+2*h.2.2.1*u*w+h.2.2.2.1*v^2+
    2*h.2.2.2.2.1*v*w+h.2.2.2.2.2*w^2)/2 ≤ _
  linarith

theorem chart_certified_bounds (ρ q₁ q₂ a s d : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hq₁ : q₁ ≤ 4/9) (hq₂ : q₂ ≤ 4/9)
    (hf : feasible a s d) (hval : (4/9:ℝ) < P ρ q₁ q₂ a s d)
    (hH : ∀ u v w, quad ρ q₁ q₂ a s d u v w ≤ -(u^2+v^2+w^2)/3) :
    ∃ X, P ρ q₁ q₂ a s d ≤ X ∧
      X ≤ (let g := grad ρ q₁ q₂ a s d
        P ρ q₁ q₂ a s d + g.1^2+g.2.1^2+g.2.2^2) ∧
      (∀ a' s' d', feasible a' s' d' → P ρ q₁ q₂ a' s' d' ≤ X) := by
  obtain ⟨x,y,w,hm,hmax⟩ := chart_has_maximum ρ q₁ q₂
  have hlow := hmax a s d hf
  have hstrict := strict_of_book_value hρ0 hρ1 hq₁ hq₂ hm (hval.trans_le hlow)
  refine ⟨P ρ q₁ q₂ x y w,hlow,?_,hmax⟩
  have h := certified_book_upper ρ q₁ q₂ a s d x y w hstrict hmax hH
  simpa only [add_assoc] using h

end P837BookStationarity
open scoped Topology
namespace P837BookStationarity
open P837BookTaylor

theorem k4_cubic_bound {a u v z : ℝ}
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hm : a+u+v+z = 1) :
    6*(a*u*v+a*u*z+a*v*z+u*v*z)+(4/9)*(a^3+u^3+v^3+z^3) ≤ 4/9 := by
  have h1 := schur_book ha hu hv
  have h2 := schur_book ha hu hz
  have h3 := schur_book ha hv hz
  have h4 := schur_book hu hv hz
  have hp : 0 ≤ a*u*v+a*u*z+a*v*z+u*v*z := by positivity
  have hm3 := congrArg (fun x : ℝ => x^3) hm
  change (a+u+v+z)^3 = 1^3 at hm3
  nlinarith

theorem body_concentrated_bound {q₁ q₂ a u v z : ℝ}
    (hq₁ : q₁ ≤ 4/9) (hq₂ : q₂ ≤ 4/9)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hm : a+u+v+z = 1) :
    body 1 q₁ q₂ a u v z ≤ 4/9 := by
  have he : body 1 q₁ q₂ a u v z =
      6*(a*u*v+a*u*z+a*v*z+u*v*z)+q₁*u^3+q₂*v^3+(4/9)*z^3 := by
    have he' : 1-a = u+v+z := by linarith
    unfold body
    rw [he']
    ring
  rw [he]
  have h1 := mul_le_mul_of_nonneg_right hq₁ (pow_nonneg hu 3)
  have h2 := mul_le_mul_of_nonneg_right hq₂ (pow_nonneg hv 3)
  have h3 := pow_nonneg ha 3
  linarith [k4_cubic_bound ha hu hv hz hm]

end P837BookStationarity
open scoped Topology
namespace P837Substitution

theorem extend_by_halving {C : Set ℝ} {a b ε : ℝ} (hε : 0 < ε)
    (hbase : Set.Icc a (a+ε) ⊆ C)
    (hstep : ∀ x, a+ε < x → x ≤ b →
      ∃ y ∈ Set.Icc a (a+(x-a)/2), y ∈ C → x ∈ C) :
    Set.Icc a b ⊆ C := by
  have aux (n : ℕ) : ∀ x, x ∈ Set.Icc a b → x ≤ a+(2:ℝ)^n*ε → x ∈ C := by
    induction n with
    | zero =>
      intro x hx hb
      exact hbase ⟨hx.1,by simpa using hb⟩
    | succ n ih =>
      intro x hx hb
      by_cases h : x ≤ a+ε
      · exact hbase ⟨hx.1,h⟩
      · obtain ⟨y,hy,hxy⟩ := hstep x (lt_of_not_ge h) hx.2
        have hyx : y ≤ x := by linarith [hy.2,hx.1]
        apply hxy
        apply ih y ⟨hy.1,hyx.trans hx.2⟩
        rw [pow_succ] at hb
        linarith [hy.2]
  intro x hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((x-a)/ε) (show (1:ℝ) < 2 by norm_num)
  have hp := (div_lt_iff₀ hε).mp hn
  exact aux n x hx (by linarith)

end P837Substitution
open scoped BigOperators Topology
namespace P837BookStationarity

def leafFeasible {ι : Type*} [Fintype ι] (z : ℝ) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = z

noncomputable def leafOne (A B r : ℝ) : ℝ := -A*r^2+B*r^3

noncomputable def leafValue {ι : Type*} [Fintype ι] (A B : ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, leafOne A B (w i)

theorem leafCompact {ι : Type*} [Fintype ι] (z : ℝ) :
    IsCompact {w : ι → ℝ | leafFeasible z w} := by
  have hc : IsClosed {w : ι → ℝ | leafFeasible z w} := by
    have h1 : IsClosed {w : ι → ℝ | ∀ i, 0 ≤ w i} := by
      have he : {w : ι → ℝ | ∀ i, 0 ≤ w i} = ⋂ i, {w : ι → ℝ | 0 ≤ w i} := by
        ext w
        simp
      rw [he]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    have h2 : IsClosed {w : ι → ℝ | ∑ i, w i = z} := isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun _ => z)) hc ?_
  intro w hw
  change leafFeasible z w at hw
  refine ⟨hw.1,?_⟩
  intro i
  change w i ≤ z
  rw [← hw.2]
  exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

theorem leafMax {ι : Type*} [Fintype ι] (A B z : ℝ) {w : ι → ℝ} (hw : leafFeasible z w) :
    ∃ u : ι → ℝ, leafFeasible z u ∧ ∀ v : ι → ℝ, leafFeasible z v → leafValue A B v ≤ leafValue A B u := by
  have hc : Continuous (fun u : ι → ℝ => leafValue A B u) := by
    unfold leafValue leafOne
    fun_prop
  obtain ⟨u,hu,hm⟩ := (leafCompact (ι:=ι) z).exists_isMaxOn ⟨w,hw⟩ hc.continuousOn
  exact ⟨u,hu,fun v hv => hm (show v ∈ {v : ι → ℝ | leafFeasible z v} from hv)⟩

theorem sum_one_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (i : ι) (r : ℝ) :
    (∑ j, Function.update w i r j) = (∑ j,w j)-w i+r := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),Finset.sdiff_singleton_eq_erase]
  have hh := Finset.sum_erase_add Finset.univ w (Finset.mem_univ i)
  linarith

theorem leaf_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ℝ) (w : ι → ℝ) (i : ι) (r : ℝ) :
    leafValue A B (Function.update w i r) =
      leafValue A B w-leafOne A B (w i)+leafOne A B r := by
  unfold leafValue
  have h : (fun j => leafOne A B (Function.update w i r j)) =
      Function.update (fun j => leafOne A B (w j)) i (leafOne A B r) := by
    funext j
    by_cases hj : j=i <;> simp [hj,Function.update_of_ne]
  rw [h,sum_one_update]

noncomputable def leafSupport {ι : Type*} [Fintype ι] (w : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i => 0 < w i)

theorem pair_conserve {ι : Type*} [Fintype ι] [DecidableEq ι] {z : ℝ}
    {w : ι → ℝ} (hw : leafFeasible z w) {i j : ι} (hij : i≠j)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s=w i+w j) :
    leafFeasible z (Function.update (Function.update w i r) j s) := by
  constructor
  · intro x
    by_cases hxj : x=j
    · simpa [hxj] using hs
    · by_cases hxi : x=i
      · subst x
        simpa [Function.update_of_ne,hij] using hr
      · simpa [Function.update_of_ne,hxj,hxi] using hw.1 x
  · rw [sum_one_update,sum_one_update,Function.update_of_ne hij.symm,hw.2]
    linarith

theorem pair_value {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ℝ)
    (w : ι → ℝ) {i j : ι} (hij : i ≠ j) {r s : ℝ}
    (hrs : r+s=w i+w j) :
    leafValue A B (Function.update (Function.update w i r) j s) - leafValue A B w =
      (2*A-3*B*(w i+w j))*(r*s-w i*w j) := by
  rw [leaf_update,leaf_update,Function.update_of_ne hij.symm]
  unfold leafOne
  have hs : s = w i+w j-r := by linarith
  rw [hs]
  ring

theorem merge_support {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ)
    {i j : ι} (hij : i≠j) (hi : 0 < w i) (hj : 0 < w j) :
    leafSupport (Function.update (Function.update w i (w i+w j)) j 0) =
      (leafSupport w).erase j := by
  ext x
  by_cases hxj : x=j
  · simp [leafSupport,hxj]
  · by_cases hxi : x=i
    · subst x
      simp [leafSupport,Function.update_of_ne,hij,hi,add_pos hi hj]
    · simp [leafSupport,Function.update_of_ne,hxj,hxi]

theorem leaf_has_uniform_support_max {ι : Type*} [Fintype ι]
    (A B z : ℝ) {w : ι → ℝ} (hw : leafFeasible z w) :
    ∃ u : ι → ℝ, leafFeasible z u ∧ (∀ v : ι → ℝ, leafFeasible z v → leafValue A B v ≤ leafValue A B u) ∧
      ∀ i j, 0 < u i → 0 < u j → u i = u j := by
  classical
  obtain ⟨v,hv,hmax⟩ := leafMax A B z hw
  let F (n : ℕ) := ∃ u : ι → ℝ, leafFeasible z u ∧ leafValue A B u = leafValue A B v ∧ (leafSupport u).card=n
  have hF : ∃ n,F n := ⟨_,v,hv,rfl,rfl⟩
  obtain ⟨u,hu,huv,hcard⟩ := Nat.find_spec hF
  have hmaxu (y : ι → ℝ) (hy : leafFeasible z y) : leafValue A B y ≤ leafValue A B u :=
    (hmax y hy).trans_eq huv.symm
  refine ⟨u,hu,hmaxu,?_⟩
  intro i j hi hj
  by_contra! hne
  have hij : i ≠ j := fun h => hne (congrArg u h)
  let b := (u i+u j)/2
  let c := 2*A-3*B*(u i+u j)
  have hpos : 0 < b := by dsimp [b]; positivity
  have hb : b+b=u i+u j := by dsimp [b]; ring
  have hprod : u i*u j < b*b := by
    dsimp [b]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hc0 : c ≤ 0 := by
    by_contra! hc
    have hh := pair_value A B u hij hb
    have hm := hmaxu _ (pair_conserve hu hij hpos.le hpos.le hb)
    exact not_lt_of_ge (sub_nonpos.mpr hm) (hh.symm ▸ mul_pos hc (sub_pos.mpr hprod))
  let m := Function.update (Function.update u i (u i+u j)) j 0
  have hmass : u i+u j+0=u i+u j := by simp
  have hmf : leafFeasible z m := pair_conserve hu hij (by positivity) le_rfl hmass
  have hmv : leafValue A B m = leafValue A B u := by
    have hh := pair_value A B u hij hmass
    have hm := hmaxu m hmf
    have hp : c*((u i+u j)*0-u i*u j) ≥ 0 := by
      apply mul_nonneg_of_nonpos_of_nonpos hc0
      simpa using neg_nonpos.mpr (mul_nonneg hi.le hj.le)
    exact le_antisymm hm (sub_nonneg.mp (hh.symm ▸ hp))
  have hfind : Nat.find hF ≤ (leafSupport m).card :=
    Nat.find_min' hF ⟨m,hmf,hmv.trans huv,rfl⟩
  have hlt : (leafSupport m).card < (leafSupport u).card := by
    rw [merge_support u hij hi hj]
    exact Finset.card_erase_lt_of_mem (by simp [leafSupport,hj])
  omega

end P837BookStationarity
open scoped BigOperators
namespace P837BookStationarity

theorem leaf_endpoint_scalar {A B z l t : ℝ} (hB : 0 ≤ B) (hz : 0 ≤ z)
    (hlt : l ≤ t) (ht1 : t ≤ 1) :
    -A*z^2*t+B*z^3*t^2 ≤ max (-A*z^2+B*z^3) (-A*z^2*l+B*z^3*l^2) := by
  let C := B*z^3
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let D := C*(1+l)-A*z^2
  have hsec : -A*z^2*t+B*z^3*t^2 ≤ D*t-C*l := by
    have hh := mul_nonneg (sub_nonneg.mpr hlt) (sub_nonneg.mpr ht1)
    have hm := mul_nonneg hC hh
    dsimp [C,D] at *
    nlinarith
  by_cases hD : 0 ≤ D
  · have h := mul_le_mul_of_nonneg_left ht1 hD
    apply le_max_of_le_left
    dsimp [D,C] at hsec h
    linarith
  · have h := mul_le_mul_of_nonpos_left hlt (le_of_not_ge hD)
    apply le_max_of_le_right
    dsimp [D,C] at hsec h
    linarith

theorem leaf_bound_endpoints {ι : Type*} [Fintype ι] (A B z : ℝ)
    (hB : 0 ≤ B) (hz : 0 < z) {w : ι → ℝ} (hw : leafFeasible z w) :
    leafValue A B w ≤ max (-A*z^2+B*z^3)
      (-A*z^2*(Fintype.card ι : ℝ)⁻¹+B*z^3*((Fintype.card ι : ℝ)⁻¹)^2) := by
  classical
  obtain ⟨u,hu,hm,he⟩ := leaf_has_uniform_support_max A B z hw
  let S := leafSupport u
  have hp (i : ι) (hi : i ∈ S) : 0 < u i := (Finset.mem_filter.mp hi).2
  have hz0 (i : ι) (hi : i ∉ S) : u i = 0 :=
    le_antisymm (le_of_not_gt (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))) (hu.1 i)
  have hS : S.Nonempty := by
    by_contra h
    have hzero : ∀ i, u i = 0 := fun i => hz0 i (fun hi => h ⟨i,hi⟩)
    have hh := hu.2
    simp [hzero] at hh
    linarith
  have hcS : 0 < S.card := Finset.card_pos.mpr hS
  obtain ⟨i,hi⟩ := hS
  have hpos (j : ι) (hj : j ∈ S) : u j = u i := he j i (hp j hj) (hp i hi)
  have hs : (∑ j ∈ S,u j) = z := by
    rw [Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => hz0 j hj)]
    exact hu.2
  rw [Finset.sum_congr rfl hpos,Finset.sum_const,nsmul_eq_mul] at hs
  have hSz : (0:ℝ) < S.card := by exact_mod_cast hcS
  have hval : u i = z/(S.card:ℝ) := by
    apply (eq_div_iff hSz.ne').2
    linarith [mul_comm (u i) (S.card:ℝ)]
  have hSform : leafValue A B u = -A*z^2*(S.card:ℝ)⁻¹+B*z^3*((S.card:ℝ)⁻¹)^2 := by
    unfold leafValue
    have hsum : (∑ j ∈ S, leafOne A B (u j)) = ∑ j, leafOne A B (u j) :=
       Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [hz0 j hj,leafOne])
    rw [← hsum]
    rw [Finset.sum_congr rfl (fun j hj => by rw [hpos j hj,hval]),
      Finset.sum_const,nsmul_eq_mul]
    unfold leafOne
    simp only [div_eq_mul_inv]
    rw [← mul_one (-A*z^2*(S.card:ℝ)⁻¹+B*z^3*((S.card:ℝ)⁻¹)^2), ← mul_inv_cancel₀ hSz.ne']
    ring
  have hSle : (S.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ S
  have hS1 : (1:ℝ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card by exact hcS)
  have hleft : ((Fintype.card ι:ℝ)⁻¹) ≤ (S.card:ℝ)⁻¹ := inv_anti₀ hSz hSle
  have hright : (S.card:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
  calc
    leafValue A B w ≤ leafValue A B u := hm w hw
    _ = _ := hSform
    _ ≤ _ := leaf_endpoint_scalar hB hz.le hleft hright

end P837BookStationarity

namespace P837BookStationarity

theorem mass_relative_to_max {ι : Type*} [Fintype ι]
    {w β : ι → ℝ} {z H B : ℝ} {m : ι}
    (hw : leafFeasible z w) (hz : 0 < z) (hH : 0 < H)
    (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ B) (hsmall : B*z < H)
    (hmax : ∀ i, w i ≤ w m)
    (hstat : ∀ i, H*w i-β i*(w i)^2 = H*w m-β m*(w m)^2)
    (hD : 2 ≤ Fintype.card ι) :
    0 < w m ∧ w m < z/((Fintype.card ι : ℝ)-1) ∧
    ∀ i, w m*(1-(B/H)*w m) ≤ w i := by
  classical
  let Y := w m
  let K := B/H
  let D : ℝ := Fintype.card ι
  have hD' : 2 ≤ D := by dsimp [D]; exact_mod_cast hD
  have hDm : 0 < D-1 := by linarith
  have hYz : Y ≤ z := by
    rw [← hw.2]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ m)
  have hY : 0 < Y := by
    by_contra! hh
    have hz' : z ≤ 0 := by
      rw [← hw.2]
      exact Finset.sum_nonpos (fun i _ => (hmax i).trans hh)
    linarith
  have hlow (i : ι) : Y*(1-K*Y) ≤ w i := by
    have hm := mul_le_mul_of_nonneg_right (hβ m).2 (sq_nonneg Y)
    have hi := mul_nonneg (hβ i).1 (sq_nonneg (w i))
    have hx := hstat i
    change H*w i-β i*(w i)^2 = H*Y-β m*Y^2 at hx
    have hk : K*H = B := div_mul_cancel₀ B hH.ne'
    apply (mul_le_mul_iff_right₀ hH).mp
    calc
      H*(Y*(1-K*Y)) = H*Y-(K*H)*Y^2 := by ring
      _ ≤ H*w i := by rw [hk]; linarith
  have hmass : Y+(D-1)*(Y*(1-K*Y)) ≤ z := by
    have hsum := Finset.sum_le_sum (s := Finset.univ.erase m)
      (fun i _ => hlow i)
    have hpart := Finset.sum_erase_add Finset.univ w (Finset.mem_univ m)
    rw [hw.2] at hpart
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ m),
      Finset.card_univ,Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one] at hsum
    change (D-1)*(Y*(1-K*Y)) ≤ _ at hsum
    change _ + Y = z at hpart
    linarith
  have hkz : K*z < 1 := by
    dsimp [K]
    rw [div_mul_eq_mul_div]
    exact (div_lt_one hH).mpr hsmall
  refine ⟨hY, ?_, hlow⟩
  by_contra! hnot
  have hYlow : z ≤ Y*(D-1) := (div_le_iff₀ hDm).mp hnot
  have hinv : z⁻¹*z = 1 := inv_mul_cancel₀ hz.ne'
  have hk' : K < z⁻¹ := by
    apply (mul_lt_mul_iff_right₀ hz).mp
    simpa only [mul_comm z K,mul_comm z (z⁻¹),hinv] using hkz
  have hprod := mul_nonneg (sub_nonneg.mpr hYz) (sub_nonneg.mpr hYlow)
  have hfac := mul_nonneg (inv_nonneg.mpr hz.le) hprod
  have hf : z⁻¹*((z-Y)*(Y*(D-1)-z)) = D*Y-(D-1)*z⁻¹*Y^2-z := by
    calc
      _ = (z⁻¹*z)*Y*(D-1)-(z⁻¹*z)*z+(z⁻¹*z)*Y-(D-1)*z⁻¹*Y^2 := by ring
      _ = _ := by rw [hinv]; ring
  have hsec : z ≤ D*Y-(D-1)*z⁻¹*Y^2 := by rw [hf] at hfac; linarith
  have hlt := mul_lt_mul_of_pos_right hk' (mul_pos hDm (sq_pos_of_pos hY))
  have hstrict : D*Y-(D-1)*z⁻¹*Y^2 < Y+(D-1)*(Y*(1-K*Y)) := by nlinarith
  exact (not_lt_of_ge hmass) (hsec.trans_lt hstrict)

end P837BookStationarity

open scoped BigOperators
namespace P837BookStationarity

theorem star37_testOutside {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (h : a ≤ 1/4 ∨ 1/2 ≤ a) :
    (8/27:ℝ)*a^3+(108/37)*a*(1-a)^2+4/(9*37^2)*(1-a)^3 ≤ 4/9 := by
  have hfcone : (108/37:ℝ)*a*(1-a)^2 ≤ 3*a*(1-a)^2 := by
    have hh := mul_nonneg ha (sq_nonneg (1-a))
    nlinarith only [hh]
  have hfleaf : (4/(9*37^2):ℝ)*(1-a)^3 ≤ 4/(9*37^2) := by
    have hh := pow_le_pow_left₀ (sub_nonneg.mpr ha1) (show 1-a ≤ 1 by linarith) (3:ℕ)
    have := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4/(9*37^2))
    simpa using this
  rcases h with h|h
  · have hfa : (8/27:ℝ)*a^3 ≤ 1/216 := by
      have hh := pow_le_pow_left₀ ha h (3:ℕ)
      norm_num at hh
      linarith
    have hcone : 3*a*(1-a)^2 ≤ (27/64:ℝ) := by
      have hh := mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ 3*a^2-(21/4)*a+27/16 by nlinarith only [h,sq_nonneg a])
      nlinarith only [hh]
    linarith
  · have hc : 0 ≤ -356*a^2+470*a-89 := by
      have hh := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha1)
      nlinarith only [hh,ha1]
    have hh := mul_nonneg (show 0 ≤ 2*a-1 by linarith) hc
    have hcone : (8/27:ℝ)*a^3+3*a*(1-a)^2 ≤ 89/216 := by nlinarith only [hh]
    linarith

end P837BookStationarity

namespace P837BookStationarity
open P837BookTaylor

theorem book_a_small_scalar {a x : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/5) (hx : 0 ≤ x) :
    3*a*(1-a)^2+6*(1-2*a)*x^2-(100/9)*x^3 < (4/9:ℝ) := by
  let g (t : ℝ) := 3*t*(1-t)^2+(162/625)*(1-2*t)^3
  have hgap : 0 ≤ g a - (3*a*(1-a)^2+6*(1-2*a)*x^2-(100/9)*x^3) := by
    have hh : (100/9:ℝ)*(x-(9/25)*(1-2*a))^2*(x+(9/50)*(1-2*a)) ≥ 0 := by
      apply mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      linarith
    convert hh using 1
    dsimp [g]
    ring
  have hg : g a ≤ g (1/5) := by
    have hh := mul_nonneg (sub_nonneg.mpr ha')
      (show 0 ≤ 579*(a^2+a/5+1/25)-1806*(a+1/5)+903 by
        nlinarith only [sq_nonneg a,ha,ha'])
    have hid : 625*(g (1/5)-g a) =
        (1/5-a)*(579*(a^2+a/5+1/25)-1806*(a+1/5)+903) := by
      dsimp [g]
      ring
    linarith
  have hf : g (1/5) < 4/9 := by norm_num [g]
  linarith

end P837BookStationarity

open Filter
open scoped BigOperators Topology
namespace P837BookStationarity

noncomputable def leafVarValue {ι : Type*} [Fintype ι] (A : ℝ) (β w : ι → ℝ) : ℝ :=
  ∑ i, leafOne A (β i) (w i)

theorem leafVar_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ) (β w : ι → ℝ) (i : ι) (r : ℝ) :
    leafVarValue A β (Function.update w i r) =
      leafVarValue A β w-leafOne A (β i) (w i)+leafOne A (β i) r := by
  unfold leafVarValue
  have h : (fun j => leafOne A (β j) (Function.update w i r j)) =
      Function.update (fun j => leafOne A (β j) (w j)) i (leafOne A (β i) r) := by
    funext j
    by_cases hj : j=i <;> simp [hj,Function.update_of_ne]
  rw [h,sum_one_update]

theorem pairSlope_nonpos {ι : Type*} [Fintype ι]
    {z A : ℝ} {β w : ι → ℝ} (hw : leafFeasible z w)
    (hmax : ∀ v, leafFeasible z v → leafVarValue A β v ≤ leafVarValue A β w)
    {i j : ι} (hij : i ≠ j) (hj : 0 < w j) :
    -2*A*w i+3*β i*(w i)^2 - (-2*A*w j+3*β j*(w j)^2) ≤ 0 := by
  classical
  let f (t : ℝ) := leafOne A (β i) (w i+t) + leafOne A (β j) (w j-t)
  have hm : IsLocalMaxOn f (Set.Ici (0:ℝ)) 0 := by
    have hsmall : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), t < w j := Iio_mem_nhds hj
    filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin (s:=Set.Ici (0:ℝ)) (a:=0)]
      with t ht h0
    have h0' : 0 ≤ t := h0
    have h := hmax _
      (pair_conserve hw hij (show 0 ≤ w i+t by linarith [hw.1 i])
        (sub_nonneg.mpr ht.le) (by ring : (w i+t)+(w j-t)=w i+w j))
    rw [leafVar_update,leafVar_update,Function.update_of_ne hij.symm] at h
    change leafOne A (β i) (w i+t)+leafOne A (β j) (w j-t) ≤
      leafOne A (β i) (w i+0)+leafOne A (β j) (w j-0)
    simp only [add_zero,sub_zero]
    linarith
  have h1 : HasDerivAt (fun t : ℝ => w i+t) 1 0 := (hasDerivAt_id 0).const_add _
  have h2 : HasDerivAt (fun t : ℝ => w j-t) (-1) 0 := (hasDerivAt_id 0).const_sub _
  have hf : HasDerivAt f
      (-2*A*w i+3*β i*(w i)^2 - (-2*A*w j+3*β j*(w j)^2)) 0 := by
    unfold f leafOne
    convert (((h1.fun_pow 2).const_mul (-A)).add ((h1.fun_pow 3).const_mul (β i))).add
      (((h2.fun_pow 2).const_mul (-A)).add ((h2.fun_pow 3).const_mul (β j))) using 1
    simp only [add_zero,sub_zero,Nat.cast_ofNat]
    ring
  have hc : (1 : ℝ) ∈ posTangentConeAt (Set.Ici (0 : ℝ)) 0 := by
    rw [one_mem_posTangentConeAt_iff_frequently]
    have he : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0, t ∈ Set.Ioi (0:ℝ) := self_mem_nhdsWithin
    exact he.frequently.mono (fun t ht => Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le)
  simpa using hm.hasFDerivWithinAt_nonpos hf.hasFDerivAt.hasFDerivWithinAt hc

theorem leaf_positive_stationary {ι : Type*} [Fintype ι]
    {z A B : ℝ} {β w : ι → ℝ} (hw : leafFeasible z w) (hz : 0 < z)
    (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ B) (hsmall : 3*B*z < 2*A)
    (hmax : ∀ v, leafFeasible z v → leafVarValue A β v ≤ leafVarValue A β w) :
    (∀ i, 0 < w i) ∧
    ∀ i j, 2*A*w i-3*β i*(w i)^2 = 2*A*w j-3*β j*(w j)^2 := by
  classical
  have hpos : ∀ i, 0 < w i := by
    intro i
    by_contra! hh
    have hi : w i = 0 := le_antisymm hh (hw.1 i)
    obtain ⟨j,hj⟩ : ∃ j, 0 < w j := by
      by_contra! hn
      have hz' : z ≤ 0 := by rw [← hw.2]; exact Finset.sum_nonpos (fun i _ => hn i)
      linarith
    have hij : i ≠ j := fun h => by subst j; linarith
    have h := pairSlope_nonpos hw hmax hij hj
    rw [hi] at h
    ring_nf at h
    have hle : w j ≤ z := by
      rw [← hw.2]
      exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ j)
    have hB : 0 ≤ B := (hβ j).1.trans (hβ j).2
    have h' : 3 * β j * w j < 2*A := by
      calc
        _ ≤ 3*B*w j := by gcongr; exact (hβ j).2
        _ ≤ 3*B*z := by gcongr
        _ < _ := hsmall
    have hbad := mul_lt_mul_of_pos_right h' hj
    nlinarith only [h,hbad]
  refine ⟨hpos,?_⟩
  intro i j
  by_cases h : i=j
  · simp [h]
  · have h1 := pairSlope_nonpos hw hmax h (hpos j)
    have h2 := pairSlope_nonpos hw hmax (Ne.symm h) (hpos i)
    linarith

end P837BookStationarity
open scoped BigOperators
namespace P837BookStationarity
open P837BookTaylor

noncomputable def fullBook {ι : Type*} [Fintype ι]
    (q₁ q₂ a u v z : ℝ) (y : ι → ℝ) : ℝ :=
  3*a*((1-a)^2-u^2-v^2)+6*u*v*z+q₁*u^3+q₂*v^3+leafValue (3*a) (4/9) y

theorem fullBook_le_max_reduced {ι : Type*} [Fintype ι]
    {q₁ q₂ a u v z : ℝ} {y : ι → ℝ} (hy : leafFeasible z y) (hz : 0 ≤ z) :
    fullBook q₁ q₂ a u v z y ≤
      max (body 1 q₁ q₂ a u v z) (body (Fintype.card ι : ℝ)⁻¹ q₁ q₂ a u v z) := by
  rcases hz.eq_or_lt with hz0|hzpos
  · have hy0 (i : ι) : y i = 0 := by
      refine le_antisymm ((Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)).trans_eq
        (hy.2.trans hz0.symm)) (hy.1 i)
    apply le_max_of_le_left
    simp [fullBook,body,leafValue,leafOne,hy0,←hz0]
  · have hh := leaf_bound_endpoints (3*a) (4/9) z (by norm_num) hzpos hy
    rcases le_total (- (3*a)*z^2+(4/9)*z^3)
      (-(3*a)*z^2*(Fintype.card ι:ℝ)⁻¹+(4/9)*z^3*((Fintype.card ι:ℝ)⁻¹)^2) with h|h
    · rw [max_eq_right h] at hh
      apply le_max_of_le_right
      unfold fullBook body
      linarith
    · rw [max_eq_left h] at hh
      apply le_max_of_le_left
      unfold fullBook body
      linarith

theorem fullBook_le_of_chart_bound {ι : Type*} [Fintype ι]
    {q₁ q₂ a u v z M : ℝ} {y : ι → ℝ}
    (hq₁ : q₁ ≤ 4/9) (hq₂ : q₂ ≤ 4/9) (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hm : a+u+v+z=1) (hy : leafFeasible z y) (hM : (4/9:ℝ) ≤ M)
    (H : ∀ a s d, feasible a s d → P (Fintype.card ι:ℝ)⁻¹ q₁ q₂ a s d ≤ M) :
    fullBook q₁ q₂ a u v z y ≤ M := by
  refine (fullBook_le_max_reduced hy hz).trans (max_le (le_trans
    (body_concentrated_bound hq₁ hq₂ ha hu hv hz hm) hM) ?_)
  have hh := H a (u+v) (u-v) ⟨ha,by linarith,by linarith,by linarith⟩
  rw [p_eq_body] at hh
  have hu' : ((u+v)+(u-v))/2=u := by ring
  have hv' : ((u+v)-(u-v))/2=v := by ring
  have hz' : 1-a-(u+v)=z := by linarith
  simpa only [hu',hv',hz'] using hh

end P837BookStationarity
namespace P837BookStationarity
open P837BookTaylor

theorem certified_full_book_upper {ι : Type*} [Fintype ι] [Nonempty ι]
    {q₁ q₂ a₀ s₀ d₀ : ℝ}
    (hq₁ : q₁ ≤ 4/9) (hq₂ : q₂ ≤ 4/9)
    (hf : feasible a₀ s₀ d₀)
    (hval : (4/9:ℝ) < P (Fintype.card ι:ℝ)⁻¹ q₁ q₂ a₀ s₀ d₀)
    (hH : ∀ u v w, quad (Fintype.card ι:ℝ)⁻¹ q₁ q₂ a₀ s₀ d₀ u v w ≤
      -(u^2+v^2+w^2)/3) :
    ∀ a u v z : ℝ, ∀ y : ι → ℝ, 0 ≤ a → 0 ≤ u → 0 ≤ v → 0 ≤ z →
      a+u+v+z=1 → leafFeasible z y →
      fullBook q₁ q₂ a u v z y ≤
        (let g := grad (Fintype.card ι:ℝ)⁻¹ q₁ q₂ a₀ s₀ d₀
         P (Fintype.card ι:ℝ)⁻¹ q₁ q₂ a₀ s₀ d₀+g.1^2+g.2.1^2+g.2.2^2) := by
  have hcard : (1:ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  have hρ0 : 0 ≤ (Fintype.card ι:ℝ)⁻¹ := by positivity
  have hρ1 : (Fintype.card ι:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcard
  obtain ⟨X,hL,hU,hchart⟩ := chart_certified_bounds _ _ _ _ _ _ hρ0 hρ1 hq₁ hq₂ hf hval hH
  intro a u v z y ha hu hv hz hm hy
  exact (fullBook_le_of_chart_bound hq₁ hq₂ ha hu hv hz hm hy (hval.le.trans hL) hchart).trans hU

end P837BookStationarity

namespace P837BookStationarity

theorem leaf_bounded_ratio {ι : Type*} [Fintype ι]
    {z A B : ℝ} {β w : ι → ℝ} (hw : leafFeasible z w) (hz : 0 < z) (hB : 0 < B)
    (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ B) (hsmall : 3*B*z < 2*A)
    (hmax : ∀ v, leafFeasible z v → leafVarValue A β v ≤ leafVarValue A β w)
    (hD : 2 ≤ Fintype.card ι) :
    ∃ m : ι, let D := (Fintype.card ι:ℝ); let K := B/(2*A/3)
      w m < z/(D-1) ∧ ∀ i, w i ≤ w m ∧
      w m*(1-K*(z/(D-1))) < w i ∧
      (z/D)*(1-K*(z/(D-1))) < w i := by
  classical
  have hne : Finset.Nonempty (Finset.univ : Finset ι) :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨m,hm,hmm⟩ := Finset.exists_max_image Finset.univ w hne
  have hdom (i : ι) : w i ≤ w m := hmm i (Finset.mem_univ i)
  have hD' : 0 < (Fintype.card ι:ℝ)-1 := by
    have h₂ : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hD
    linarith
  have hD0 : 0 < (Fintype.card ι:ℝ) := by linarith
  have hA : 0 < 2*A/3 := by nlinarith only [mul_pos hB hz,hsmall]
  have hs := (leaf_positive_stationary hw hz hβ hsmall hmax).2
  have hstat (i : ι) : (2*A/3)*w i-β i*(w i)^2 = (2*A/3)*w m-β m*(w m)^2 := by
    linarith only [hs i m]
  obtain ⟨hpos,hupper,hlower⟩ := mass_relative_to_max hw hz hA hβ
    (by linarith only [hsmall]) hdom hstat hD
  have hmean : z/(Fintype.card ι:ℝ) ≤ w m := by
    apply (div_le_iff₀ hD0).2
    rw [← hw.2]
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hdom i)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] at h
    exact h
  let K := B/(2*A/3)
  have hK : 0 < K := div_pos hB hA
  have hkz : K*z < 1 := by
    dsimp [K]
    rw [div_mul_eq_mul_div]
    exact (div_lt_one hA).mpr (by linarith only [hsmall])
  have hD1 : (1:ℝ) ≤ (Fintype.card ι:ℝ)-1 := by
    have h₂ : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hD
    linarith
  have hdiv : z/((Fintype.card ι:ℝ)-1) ≤ z := div_le_self hz.le hD1
  have hcoef : 0 ≤ 1-K*(z/((Fintype.card ι:ℝ)-1)) := by
    have h := mul_le_mul_of_nonneg_left hdiv hK.le
    linarith
  have hg : 1-K*(z/((Fintype.card ι:ℝ)-1)) < 1-K*w m := by
    have h := mul_lt_mul_of_pos_left hupper hK
    linarith
  refine ⟨m,hupper,?_⟩
  intro i
  have hh : w m*(1-K*(z/((Fintype.card ι:ℝ)-1))) < w i :=
    (mul_lt_mul_of_pos_left hg hpos).trans_le (hlower i)
  exact ⟨hdom i,hh,(mul_le_mul_of_nonneg_right hmean hcoef).trans_lt hh⟩

end P837BookStationarity

namespace P837BookStationarity

theorem body_endpoints_in_rho {ρ a u v z q₁ q₂ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hz : 0 ≤ z) :
    body ρ q₁ q₂ a u v z ≤ max (body 1 q₁ q₂ a u v z) (body 0 q₁ q₂ a u v z) := by
  have h := leaf_endpoint_scalar (A:=3*a) (B:=(4/9:ℝ)) (z:=z) (l:=0) (t:=ρ)
    (by norm_num) hz hρ0 hρ1
  rcases le_total (-(3*a)*z^2+(4/9)*z^3)
      (-(3*a)*z^2*0+(4/9)*z^3*0^2) with h'|h'
  · rw [max_eq_right h'] at h
    apply le_max_of_le_right
    unfold body
    linarith
  · rw [max_eq_left h'] at h
    apply le_max_of_le_left
    unfold body
    linarith

theorem body_zero_small_apex {a u v z : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1/5) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hm : a+u+v+z=1) : body 0 (4/9) (4/9) a u v z ≤ 4/9 := by
  let s := u+v
  let C := 6*(a+z)-(4/3)*s
  have hh (t w : ℝ) (hs : t+w = s) :
      body 0 (4/9) (4/9) a t w z = body 0 (4/9) (4/9) a s 0 z + C*t*w := by
    have ht : w=s-t := by linarith
    rw [ht]
    unfold C body
    ring
  have hno : body 0 (4/9) (4/9) a s 0 z ≤ 4/9 := by
    have hs : 0 ≤ s := add_nonneg hu hv
    have h₁ : s^2 ≤ (1-a)^2 := by
      apply pow_le_pow_left₀ hs
      dsimp [s]; linarith
    have h₂ : s ≤ 1-a := by dsimp [s]; linarith
    have hmix : s^3 ≤ (1-a)*s^2 := by
      have h := mul_le_mul_of_nonneg_right h₂ (sq_nonneg s)
      nlinarith only [h]
    have ht : 3*a*((1-a)^2-s^2)+(4/9)*((1-a)*s^2) ≤
        max (3*a*(1-a)^2) ((4/9)*(1-a)^3) := by
      let d := (4/9)*(1-a)-3*a
      have he : 3*a*((1-a)^2-s^2)+(4/9)*((1-a)*s^2) =
          3*a*(1-a)^2+d*s^2 := by dsimp [d]; ring
      rw [he]
      by_cases hd : 0 ≤ d
      · have h := mul_le_mul_of_nonneg_left h₁ hd
        apply le_max_of_le_right
        dsimp [d] at h ⊢
        linarith
      · have h := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hd) (sq_nonneg s)
        apply le_max_of_le_left
        linarith
    have hmax : max (3*a*(1-a)^2) ((4/9)*(1-a)^3) ≤ 4/9 := by
      apply max_le
      · have h := mul_nonneg (sub_nonneg.mpr (show a ≤ 4/3 by linarith)) (sq_nonneg (1-a))
        have hgap := mul_nonneg ha (sq_nonneg (a-1/3))
        have hroot : (4/9:ℝ)-3*a*(1-a)^2 = (4/3-a)*(3*(a-1/3)^2) := by ring
        have h := mul_nonneg (sub_nonneg.mpr (show a ≤ 4/3 by linarith))
          (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (sq_nonneg (a-1/3)))
        linarith
      · have h := pow_le_pow_left₀ (show 0 ≤ 1-a by linarith) (show 1-a ≤ 1 by linarith) (3:ℕ)
        norm_num at h
        linarith
    unfold body
    have hlast := ht.trans hmax
    linarith
  by_cases hC : 0 ≤ C
  · have hprod : u*v ≤ (s/2)*(s/2) := by dsimp [s]; nlinarith only [sq_nonneg (u-v)]
    have hmul := mul_le_mul_of_nonneg_right hprod hC
    have hEq : body 0 (4/9) (4/9) a (s/2) (s/2) z =
        3*a*(1-a)^2+6*(1-2*a)*(s/2)^2-(100/9)*(s/2)^3 := by
      have hz' : z=1-a-s := by dsimp [s]; linarith
      rw [hz']
      unfold body
      ring
    have htest := book_a_small_scalar ha ha' (show 0 ≤ s/2 by dsimp [s]; linarith)
    have hUpper : body 0 (4/9) (4/9) a u v z ≤
        body 0 (4/9) (4/9) a (s/2) (s/2) z := by
      rw [hh u v rfl, hh (s/2) (s/2) (by ring)]
      nlinarith only [hmul]
    exact hUpper.trans ((hEq.symm ▸ htest).le)
  · have h := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) (mul_nonneg hu hv)
    rw [hh u v rfl]
    nlinarith only [h,hno]

theorem fullBook_small_apex {ι : Type*} [Fintype ι] [Nonempty ι]
    {q₁ q₂ a u v z : ℝ} {y : ι → ℝ}
    (hq₁ : q₁ ≤ 4/9) (hq₂ : q₂ ≤ 4/9) (ha : 0 ≤ a) (ha' : a ≤ 1/5)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) (hm : a+u+v+z=1) (hy : leafFeasible z y) :
    fullBook q₁ q₂ a u v z y ≤ 4/9 := by
  have hρ0 : 0 ≤ (Fintype.card ι:ℝ)⁻¹ := by positivity
  have hρ1 : (Fintype.card ι:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (by exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos))
  have h1 := body_concentrated_bound hq₁ hq₂ ha hu hv hz hm
  apply (fullBook_le_max_reduced hy hz).trans
  apply max_le h1
  apply (body_endpoints_in_rho hρ0 hρ1 hz).trans
  apply max_le h1
  have h2 := body_zero_small_apex ha ha' hu hv hz hm
  have hq1 := mul_le_mul_of_nonneg_right hq₁ (pow_nonneg hu 3)
  have hq2 := mul_le_mul_of_nonneg_right hq₂ (pow_nonneg hv 3)
  unfold body at h2 ⊢
  linarith

end P837BookStationarity

end PMCombined0

section PMCombined2

namespace P837BookAudit

structure Row where
  D : ℕ
  m : ℕ
  n : ℕ
  a : ℚ
  u : ℚ
  v : ℚ
  z : ℚ

def base : ℚ := 4/9

def beta (m : ℕ) : ℚ :=
  if m = 0 then base else base * (1 - 1/(m:ℚ))

def width (r : Row) : ℚ := 3*((r.D:ℚ)-7)/(250*(r.D:ℚ)^3)

def poly (D : ℕ) (q₁ q₂ a s d : ℚ) : ℚ :=
  let z := 1-a-s
  3*a*((1-a)^2-(s^2+d^2)/2-z^2/(D:ℚ)) +
  (3/2)*(s^2-d^2)*z + q₁*((s+d)/2)^3 + q₂*((s-d)/2)^3 + 4*z^3/(9*(D:ℚ)^2)

def Row.hi (r : Row) : ℚ :=
  poly r.D (beta r.m) (beta r.n) r.a (r.u+r.v) (r.u-r.v)

def Row.grad (r : Row) : ℚ × ℚ × ℚ :=
  let a := r.a
  let s := r.u+r.v
  let d := r.u-r.v
  let z := 1-a-s
  let D : ℚ := r.D
  let q₁ := beta r.m
  let q₂ := beta r.n
  let b := (1-a)^2-(s^2+d^2)/2-z^2/D
  let ca := 4*z^2/(3*D^2)
  (3*b+3*a*(-2*(1-a)+2*z/D)-(3/2)*(s^2-d^2)-ca,
   3*a*(-s+2*z/D)+3*s*z-(3/2)*(s^2-d^2)+(3/2)*(q₁*r.u^2+q₂*r.v^2)-ca,
   -3*a*d-3*d*z+(3/2)*(q₁*r.u^2-q₂*r.v^2))

def Row.negHessShift (r : Row) : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ :=
  let a := r.a
  let s := r.u+r.v
  let d := r.u-r.v
  let z := 1-a-s
  let D : ℚ := r.D
  let q₁ := beta r.m
  let q₂ := beta r.n
  let k := 8*z/(3*D^2)
  let Q := (3/2)*(q₁*r.u+q₂*r.v)
  (-(6*(-2*(1-a)+2*z/D)+3*a*(2-2/D)+k)-2/3,
   -(3*(-s+2*z/D)-6*a/D-3*s+k),
   0,
   -(3*a*(-1-2/D)+3*z-6*s+Q+k)-2/3,
   -(3*d+(3/2)*(q₁*r.u-q₂*r.v)),
   -(-3*a-3*z+Q)-2/3)

def Row.minors (r : Row) : ℚ × ℚ × ℚ :=
  let (a,b,c,d,e,f) := r.negHessShift
  (a, a*d-b^2, a*d*f+2*b*c*e-a*e^2-d*c^2-f*b^2)

def Row.lo (r : Row) : ℚ :=
  let (x,y,z) := r.grad
  r.hi + (x^2+y^2+z^2) - width r

def Row.Good (r : Row) : Prop :=
  8 ≤ r.D ∧ 0 < r.a ∧ 0 < r.u ∧ 0 < r.v ∧ 0 < r.z ∧
  r.a+r.u+r.v+r.z=1 ∧ base < r.hi ∧ r.lo < r.hi ∧
  6 < r.minors.1 ∧ 2 < r.minors.2.1 ∧ 2 < r.minors.2.2

end P837BookAudit

namespace P837BookRow
open P837BookAudit P837BookTaylor P837BookStationarity

noncomputable def rho (r : Row) : ℝ := (r.D:ℝ)⁻¹
noncomputable def q1 (r : Row) : ℝ := (beta r.m:ℝ)
noncomputable def q2 (r : Row) : ℝ := (beta r.n:ℝ)
noncomputable def a (r : Row) : ℝ := r.a
noncomputable def s (r : Row) : ℝ := (r.u:ℝ)+r.v
noncomputable def d (r : Row) : ℝ := (r.u:ℝ)-r.v

theorem hi_cast (r : Row) :
    (r.hi:ℝ) = P (rho r) (q1 r) (q2 r) (a r) (s r) (d r) := by
  unfold Row.hi poly P rho q1 q2 a s d
  push_cast
  ring

theorem grad_cast (r : Row) :
    (((r.grad.1:ℚ):ℝ), ((r.grad.2.1:ℚ):ℝ), ((r.grad.2.2:ℚ):ℝ)) =
      grad (rho r) (q1 r) (q2 r) (a r) (s r) (d r) := by
  unfold Row.grad grad rho q1 q2 a s d
  simp only [Prod.mk.injEq,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,
    Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg]
  constructor
  · ring
  · constructor <;> ring

noncomputable def rowShift (r : Row) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  let H := hess (rho r) (q1 r) (q2 r) (a r) (s r) (d r)
  (-H.1-2/3,-H.2.1,-H.2.2.1,-H.2.2.2.1-2/3,-H.2.2.2.2.1,-H.2.2.2.2.2-2/3)

theorem shift_cast (r : Row) :
    (((r.negHessShift.1:ℚ):ℝ), ((r.negHessShift.2.1:ℚ):ℝ),
     ((r.negHessShift.2.2.1:ℚ):ℝ), ((r.negHessShift.2.2.2.1:ℚ):ℝ),
     ((r.negHessShift.2.2.2.2.1:ℚ):ℝ), ((r.negHessShift.2.2.2.2.2:ℚ):ℝ)) = rowShift r := by
  unfold rowShift hess Row.negHessShift rho q1 q2 a s d
  simp only [Prod.mk.injEq,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,
    Rat.cast_neg,Rat.cast_zero,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg]
  repeat' (first | constructor | ring)

theorem bounds (r : Row) (hr : r.Good) (h1 : q1 r ≤ 4/9) (h2 : q2 r ≤ 4/9) :
    ∃ X, (r.hi:ℝ) ≤ X ∧ X ≤ (r.lo:ℝ)+(width r:ℝ) ∧
      (∀ a' s' d', feasible a' s' d' → P (rho r) (q1 r) (q2 r) a' s' d' ≤ X) := by
  have hd : (1:ℝ) ≤ r.D := by exact_mod_cast (show 1 ≤ r.D by have := hr.1; omega)
  have hρ0 : 0 ≤ rho r := inv_nonneg.mpr (by linarith)
  have hρ1 : rho r ≤ 1 := inv_le_one_of_one_le₀ hd
  have ha : (0:ℝ) < r.a := Rat.cast_pos.mpr hr.2.1
  have hu : (0:ℝ) < r.u := Rat.cast_pos.mpr hr.2.2.1
  have hv : (0:ℝ) < r.v := Rat.cast_pos.mpr hr.2.2.2.1
  have hz : (0:ℝ) < r.z := Rat.cast_pos.mpr hr.2.2.2.2.1
  have hs : (r.a:ℝ)+r.u+r.v+r.z=1 := by exact_mod_cast hr.2.2.2.2.2.1
  have hf : feasible (a r) (s r) (d r) := by
    unfold feasible a s d
    exact ⟨ha.le,by linarith,by linarith,by linarith⟩
  have hhi : (4/9:ℝ) < (r.hi:ℝ) := by
    have hq : (4/9:ℚ) < r.hi := hr.2.2.2.2.2.2.1
    have hh : ((4/9:ℚ):ℝ) < (r.hi:ℝ) := Rat.cast_lt.mpr hq
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hh
  have hval : (4/9:ℝ) < P (rho r) (q1 r) (q2 r) (a r) (s r) (d r) :=
    hi_cast r ▸ hhi
  have hm1 : (0:ℝ) < (r.minors.1:ℝ) := by
    have h : (6:ℝ) < (r.minors.1:ℝ) := by exact_mod_cast hr.2.2.2.2.2.2.2.2.1
    linarith
  have hm2 : (0:ℝ) < (r.minors.2.1:ℝ) := by
    have h : (2:ℝ) < (r.minors.2.1:ℝ) := by exact_mod_cast hr.2.2.2.2.2.2.2.2.2.1
    linarith
  have hm3 : (0:ℝ) < (r.minors.2.2:ℝ) := by
    have h : (2:ℝ) < (r.minors.2.2:ℝ) := by exact_mod_cast hr.2.2.2.2.2.2.2.2.2.2
    linarith
  have hcast1 := congrArg Prod.fst (shift_cast r)
  have hcast2 := congrArg (fun x => x.2.1) (shift_cast r)
  have hcast3 := congrArg (fun x => x.2.2.1) (shift_cast r)
  have hcast4 := congrArg (fun x => x.2.2.2.1) (shift_cast r)
  have hcast5 := congrArg (fun x => x.2.2.2.2.1) (shift_cast r)
  have hcast6 := congrArg (fun x => x.2.2.2.2.2) (shift_cast r)
  dsimp only at hcast1 hcast2 hcast3 hcast4 hcast5 hcast6
  have hhess := half_hessian_le_of_minors (rho r) (q1 r) (q2 r) (a r) (s r) (d r)
  have hhess' : ∀ u v w, quad (rho r) (q1 r) (q2 r) (a r) (s r) (d r) u v w ≤
      -(u^2+v^2+w^2)/3 := by
    apply hhess
    change 0 < (rowShift r).1 ∧
      0 < (rowShift r).1*(rowShift r).2.2.2.1-(rowShift r).2.1^2 ∧
      0 < (rowShift r).1*(rowShift r).2.2.2.1*(rowShift r).2.2.2.2.2+
        2*(rowShift r).2.1*(rowShift r).2.2.1*(rowShift r).2.2.2.2.1-
        (rowShift r).1*(rowShift r).2.2.2.2.1^2-
        (rowShift r).2.2.2.1*(rowShift r).2.2.1^2-
        (rowShift r).2.2.2.2.2*(rowShift r).2.1^2
    rw [← hcast1,← hcast2,← hcast3,← hcast4,← hcast5,← hcast6]
    simp only [Row.minors,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow] at hm1 hm2 hm3
    exact ⟨hm1,hm2,hm3⟩
  obtain ⟨X,hL,hU,hcharts⟩ :=
    chart_certified_bounds (rho r) (q1 r) (q2 r) (a r) (s r) (d r) hρ0 hρ1 h1 h2 hf hval hhess'
  refine ⟨X,(hi_cast r).trans_le hL,hU.trans_eq ?_,hcharts⟩
  dsimp only
  have g1 := congrArg Prod.fst (grad_cast r)
  have g2 := congrArg (fun x => x.2.1) (grad_cast r)
  have g3 := congrArg (fun x => x.2.2) (grad_cast r)
  dsimp only at g1 g2 g3
  rw [← hi_cast,← g1,← g2,← g3]
  simp only [Row.lo,Rat.cast_add,Rat.cast_sub,Rat.cast_pow]
  ring

end P837BookRow

open scoped BigOperators Topology
namespace P837BookTemplate
open P837Pairs P837Glue P837Range P837Substitution P837BookStationarity

def leaves (D : ℕ) : Finset ℕ := Finset.Icc 3 (D+2)
def bottom (D : ℕ) : Finset ℕ := insert 1 (insert 2 (leaves D))
def verts (D : ℕ) : Finset ℕ := insert 0 (bottom D)
def cone (D : ℕ) : Finset (ℕ×ℕ×ℕ) := ({0} : Finset ℕ) ×ˢ ltPairs (bottom D)
def pages (D : ℕ) : Finset (ℕ×ℕ×ℕ) := ({1} : Finset ℕ) ×ˢ (({2} : Finset ℕ) ×ˢ leaves D)
def book (D : ℕ) : Finset (ℕ×ℕ×ℕ) := cone D ∪ pages D

theorem bottom_pos {D i : ℕ} (hi : i ∈ bottom D) : 0 < i := by
  simp only [bottom,Finset.mem_insert] at hi
  rcases hi with rfl|rfl|hi
  · decide
  · decide
  · exact lt_of_lt_of_le (by decide : 0 < 3) (Finset.mem_Icc.mp hi).1

theorem valid (D : ℕ) : Valid (verts D) (book D) := by
  intro p hp
  rcases Finset.mem_union.mp hp with hc|hp
  · have hh := Finset.mem_product.mp hc
    have h0 : p.1=0 := Finset.mem_singleton.mp hh.1
    obtain ⟨hp,hlt⟩ := Finset.mem_filter.mp hh.2
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
    exact ⟨by rw [h0]; exact bottom_pos hi,hlt,by simp [verts,h0],
      Finset.mem_insert_of_mem hi,Finset.mem_insert_of_mem hj⟩
  · obtain ⟨h1,hp⟩ := Finset.mem_product.mp hp
    obtain ⟨h2,h3⟩ := Finset.mem_product.mp hp
    have h1' : p.1=1 := Finset.mem_singleton.mp h1
    have h2' : p.2.1=2 := Finset.mem_singleton.mp h2
    have h3' := (Finset.mem_Icc.mp h3).1
    exact ⟨by omega,by omega,by simp [verts,bottom,h1'],
      by simp [verts,bottom,h2'],by simp [verts,bottom,h3]⟩

theorem cone_pages_disjoint (D : ℕ) : Disjoint (cone D) (pages D) := by
  rw [Finset.disjoint_left]
  intro p hc hp
  have h0 : p.1=0 := Finset.mem_singleton.mp (Finset.mem_product.mp hc).1
  have h1 : p.1=1 := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
  omega

theorem total_verts (D : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ verts D, f i) = f 0+f 1+f 2+∑ i∈leaves D,f i := by
  have h02 : 0 ∉ bottom D := fun h => by have hpos := bottom_pos h; omega
  have h12 : 1 ∉ insert 2 (leaves D) := by simp [leaves]
  have h2 : 2 ∉ leaves D := by simp [leaves]
  unfold verts
  rw [Finset.sum_insert h02]
  unfold bottom
  rw [Finset.sum_insert h12,Finset.sum_insert h2]
  abel

theorem exact_cubic (D : ℕ) {w : ℕ → ℝ} (hw : Weights (verts D) w) :
    P837Glue.cubic (book D) w =
      3*w 0*((1-w 0)^2-(w 1)^2-(w 2)^2-∑ i∈leaves D,(w i)^2) +
        6*w 1*w 2*(∑ i∈leaves D,w i) := by
  have h0 : 0 ∉ bottom D := fun h => by have hpos := bottom_pos h; omega
  have hm := hw.2
  rw [verts,Finset.sum_insert h0] at hm
  have hs : (∑ i∈bottom D,w i)=1-w 0 := by linarith
  have h12 : 1 ∉ insert 2 (leaves D) := by simp [leaves]
  have h2 : 2 ∉ leaves D := by simp [leaves]
  have hsq : (∑ i∈bottom D,(w i)^2) = (w 1)^2+(w 2)^2+∑ i∈leaves D,(w i)^2 := by
    unfold bottom
    rw [Finset.sum_insert h12,Finset.sum_insert h2]
    ring
  have hp := two_sum_pair (bottom D) w
  rw [hs,hsq] at hp
  have hcone :
      (∑ p ∈ cone D, w p.1*w p.2.1*w p.2.2) =
        w 0*(∑ p ∈ ltPairs (bottom D),w p.1*w p.2) := by
    unfold cone
    rw [Finset.sum_product,Finset.sum_singleton,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  have hpage :
      (∑ p ∈ pages D,w p.1*w p.2.1*w p.2.2) =
        w 1*w 2*(∑ i∈leaves D,w i) := by
    unfold pages
    rw [Finset.sum_product,Finset.sum_singleton,Finset.sum_product,
      Finset.sum_singleton,Finset.mul_sum]
  unfold P837Glue.cubic book
  rw [Finset.sum_union (cone_pages_disjoint D)]
  simp only [← mul_assoc]
  rw [hcone,hpage]
  linear_combination 3*w 0*hp

noncomputable def leafArray (D : ℕ) (w : ℕ → ℝ) : (i : ↑(leaves D)) → ℝ :=
  fun i => w i.val

theorem sum_leafArray (D : ℕ) (f : ℕ → ℝ) :
    (∑ i : ↑(leaves D), f i.val) = ∑ i ∈ leaves D, f i := by
  simpa only [Finset.univ_eq_attach] using Finset.sum_attach (leaves D) f

theorem full_book_generation (D : ℕ) (q : ℕ→ℝ) {w : ℕ→ℝ} (hw : Weights (verts D) w) :
    functional (verts D) (book D) q w =
      3*w 0*((1-w 0)^2-(w 1)^2-(w 2)^2) +
        6*w 1*w 2*(∑ i∈leaves D,w i) +
        q 0*(w 0)^3 + q 1*(w 1)^3 + q 2*(w 2)^3 +
        leafVarValue (3*w 0) (leafArray D q) (leafArray D w) := by
  unfold functional
  rw [exact_cubic D hw,total_verts D]
  unfold leafVarValue leafOne leafArray
  rw [sum_leafArray D (fun i => -(3 * w 0) * w i^2 + q i * w i^3),
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

end P837BookTemplate

open scoped BigOperators
namespace P837BookTemplate
open P837Range P837Glue P837Substitution P837BookStationarity P837BookTaylor

theorem leaves_card (D : ℕ) : (leaves D).card = D := by
  unfold leaves
  rw [Nat.card_Icc]
  omega

noncomputable def uniform (D : ℕ) (a u v z : ℝ) (i : ℕ) : ℝ :=
  if i=0 then a else if i=1 then u else if i=2 then v else z/(D:ℝ)

noncomputable def coeff (D : ℕ) (q₁ q₂ : ℝ) (i : ℕ) : ℝ := uniform D 0 q₁ q₂ ((D:ℝ)*(4/9)) i

theorem uniform_leaf {D i : ℕ} (h : i ∈ leaves D) (a u v z : ℝ) :
    uniform D a u v z i = z/(D:ℝ) := by
  have h3 := (Finset.mem_Icc.mp h).1
  simp [uniform,show i≠0 by omega,show i≠1 by omega,show i≠2 by omega]

theorem coeff_leaf {D i : ℕ} (hD : 0 < D) (h : i ∈ leaves D) (q₁ q₂ : ℝ) :
    coeff D q₁ q₂ i = 4/9 := by
  unfold coeff
  rw [uniform_leaf h]
  have hd : (D:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  field_simp

theorem uniform_weights {D : ℕ} (hD : 0 < D) {a u v z : ℝ}
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) (hm : a+u+v+z=1) :
    Weights (verts D) (uniform D a u v z) := by
  constructor
  · intro i _
    unfold uniform
    split_ifs
    · exact ha
    · exact hu
    · exact hv
    · positivity
  · rw [total_verts]
    have hsum : (∑ i ∈ leaves D, uniform D a u v z i) = z := by
      rw [Finset.sum_congr rfl (fun i hi => uniform_leaf hi a u v z),
        Finset.sum_const,nsmul_eq_mul,leaves_card]
      have hd : (D:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
      field_simp
    rw [hsum]
    simpa [uniform] using hm

theorem concrete_upper {D : ℕ} (hD : 0 < D) {q₁ q₂ : ℝ} {w : ℕ→ℝ}
    (hw : Weights (verts D) w) :
    functional (verts D) (book D) (coeff D q₁ q₂) w =
      fullBook q₁ q₂ (w 0) (w 1) (w 2) (∑ i∈leaves D,w i) (leafArray D w) := by
  have hq : leafArray D (coeff D q₁ q₂) = fun _ => (4/9:ℝ) := by
    funext i
    exact coeff_leaf hD i.property q₁ q₂
  rw [full_book_generation D _ hw,hq]
  simp [coeff,uniform,fullBook,leafVarValue,leafValue]

theorem uniform_value {D : ℕ} (hD : 0 < D) {q₁ q₂ a u v z : ℝ}
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) (hm : a+u+v+z=1) :
    functional (verts D) (book D) (coeff D q₁ q₂) (uniform D a u v z) =
      body (D:ℝ)⁻¹ q₁ q₂ a u v z := by
  have hw := uniform_weights hD ha hu hv hz hm
  let w := uniform D a u v z
  have hsum : (∑ i ∈ leaves D, w i) = z := by
    rw [Finset.sum_congr rfl (fun i hi => uniform_leaf hi a u v z),
      Finset.sum_const,nsmul_eq_mul,leaves_card]
    have hd : (D:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
    field_simp
  have hy : leafArray D w = fun _ => z/(D:ℝ) := by
    funext i
    exact uniform_leaf i.property a u v z
  rw [concrete_upper hD hw,hsum,hy]
  unfold fullBook leafValue leafOne body
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,leaves_card]
  norm_num [uniform]
  have hd : (D:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  field_simp
  ring

theorem verts_nonempty (D : ℕ) : (verts D).Nonempty :=
  ⟨0,Finset.mem_insert_self _ _⟩

theorem optimum_bounds {D : ℕ} (hD : 0 < D) {q₁ q₂ a s d L U X : ℝ}
    (hq₁ : q₁ ≤ 4/9) (hq₂ : q₂ ≤ 4/9)
    (hf : feasible a s d)
    (hL : (4/9:ℝ) < L) (hval : L=P (D:ℝ)⁻¹ q₁ q₂ a s d)
    (hX : L ≤ X) (hU : X ≤ U)
    (hchart : ∀ a' s' d', feasible a' s' d' → P (D:ℝ)⁻¹ q₁ q₂ a' s' d'≤X) :
    let O := optimum (verts D) (verts_nonempty D) (book D) (valid D) (coeff D q₁ q₂)
    L ≤ O ∧ O ≤ U := by
  dsimp only
  let O := optimum (verts D) (verts_nonempty D) (book D) (valid D) (coeff D q₁ q₂)
  have hO : IsOptimum (verts D) (book D) (coeff D q₁ q₂) O :=
    isOptimum_optimum (verts D) (verts_nonempty D) (book D) (valid D) _
  constructor
  · let u := (s+d)/2
    let v := (s-d)/2
    let z := 1-a-s
    have ha := hf.1
    have hu : 0 ≤ u := div_nonneg hf.2.1 (by norm_num)
    have hv : 0 ≤ v := div_nonneg hf.2.2.1 (by norm_num)
    have hz : 0 ≤ z := hf.2.2.2
    have hm : a+u+v+z=1 := by dsimp [u,v,z]; ring
    have h := hO.1 _ (uniform_weights hD ha hu hv hz hm)
    rw [uniform_value hD ha hu hv hz hm] at h
    rw [hval,p_eq_body]
    exact h
  · obtain ⟨w,hw,h⟩ := hO.2
    change O ≤ U
    rw [← h]
    apply le_trans _ hU
    rw [concrete_upper hD hw]
    let y := leafArray D w
    let z := ∑ i∈leaves D,w i
    have ha := hw.1 0 (by simp [verts])
    have hu := hw.1 1 (by simp [verts,bottom])
    have hv := hw.1 2 (by simp [verts,bottom])
    have hy : leafFeasible z y := by
      refine ⟨fun i => hw.1 i.val (by simp [verts,bottom,i.property]),?_⟩
      exact sum_leafArray D w
    have hz : 0 ≤ z := by rw [← hy.2]; exact Finset.sum_nonneg (fun i _ => hy.1 i)
    have hm := hw.2
    rw [total_verts D] at hm
    have hcard : Fintype.card ↑(leaves D) = D := by rw [Fintype.card_coe,leaves_card]
    apply fullBook_le_of_chart_bound hq₁ hq₂ ha hu hv hz hm hy (hL.le.trans hX)
    simpa only [hcard] using hchart

end P837BookTemplate

namespace P837BookRow
open P837BookAudit P837BookTemplate P837Substitution P837BookStationarity P837BookTaylor P837Range

theorem beta_real_range (m : ℕ) : (0:ℝ) ≤ (beta m:ℝ) ∧ (beta m:ℝ) ≤ 4/9 := by
  by_cases hm : m=0
  · subst m
    norm_num [beta,base]
  · have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hm'' : (0:ℝ) < m := by linarith only [hm']
    unfold beta base
    simp only [ite_eq_right hm,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_one,
      Rat.cast_natCast,Rat.cast_ofNat]
    have hI := inv_le_one_of_one_le₀ hm'
    have hI₀ := inv_nonneg.mpr hm''.le
    simp only [one_div]
    constructor <;> linarith only [hI,hI₀]

theorem row_actual_window (r : Row) (hr : r.Good) {p : ℝ}
    (hpL : (r.lo:ℝ) ≤ p) (hpR : p ≤ (r.hi:ℝ)) :
    let O := optimum (verts r.D) (verts_nonempty r.D) (book r.D) (P837BookTemplate.valid r.D)
      (coeff r.D (q1 r) (q2 r))
    O-(width r:ℝ) ≤ p ∧ p ≤ O := by
  have hD : 0 < r.D := by have := hr.1; omega
  have hQ1 := (beta_real_range r.m).2
  have hQ2 := (beta_real_range r.n).2
  have ha : (0:ℝ) < r.a := Rat.cast_pos.mpr hr.2.1
  have hu : (0:ℝ) < r.u := Rat.cast_pos.mpr hr.2.2.1
  have hv : (0:ℝ) < r.v := Rat.cast_pos.mpr hr.2.2.2.1
  have hz : (0:ℝ) < r.z := Rat.cast_pos.mpr hr.2.2.2.2.1
  have hs : (r.a:ℝ)+r.u+r.v+r.z=1 := by exact_mod_cast hr.2.2.2.2.2.1
  have hf : feasible (a r) (s r) (d r) := by
    unfold feasible a s d
    exact ⟨ha.le,by linarith,by linarith,by linarith⟩
  have hhi : (4/9:ℝ) < (r.hi:ℝ) := by
    have hq : ((4/9:ℚ):ℝ) < (r.hi:ℝ) := Rat.cast_lt.mpr hr.2.2.2.2.2.2.1
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hq
  obtain ⟨X,hL,hU,hchart⟩ := bounds r hr hQ1 hQ2
  obtain ⟨hOL,hOU⟩ := optimum_bounds hD hQ1 hQ2 hf hhi (hi_cast r) hL hU hchart
  change optimum (verts r.D) (verts_nonempty r.D) (book r.D) (P837BookTemplate.valid r.D)
      (coeff r.D (beta r.m : ℝ) (beta r.n : ℝ))-(width r:ℝ) ≤ p ∧
    p ≤ optimum (verts r.D) (verts_nonempty r.D) (book r.D) (P837BookTemplate.valid r.D)
      (coeff r.D (beta r.m : ℝ) (beta r.n : ℝ))
  exact ⟨by linarith only [hOU,hpL],hpR.trans hOL⟩

end P837BookRow

end PMCombined2

namespace P837BookReflection

structure Frac where
  num : ℤ
  den : ℕ
  den_pos : 0 < den

namespace Frac
def val (x : Frac) : ℚ := (x.num:ℚ)/(x.den:ℚ)
def ofNat (n : ℕ) : Frac := ⟨(n:ℤ), 1, by decide⟩
abbrev numInst (n : ℕ) : OfNat Frac n := ⟨ofNat n⟩
local instance (n : ℕ) : OfNat Frac n := numInst n
abbrev castInst : NatCast Frac := ⟨ofNat⟩
local instance : NatCast Frac := castInst
abbrev sumInst : Add Frac := ⟨fun x y => ⟨x.num*y.den+y.num*x.den, x.den*y.den, Nat.mul_pos x.den_pos y.den_pos⟩⟩
local instance : Add Frac := sumInst
abbrev negInst : Neg Frac := ⟨fun x => ⟨-x.num,x.den,x.den_pos⟩⟩
local instance : Neg Frac := negInst
abbrev diffInst : Sub Frac := ⟨fun x y => x + -y⟩
local instance : Sub Frac := diffInst
abbrev mulInst : Mul Frac := ⟨fun x y => ⟨x.num*y.num,x.den*y.den,Nat.mul_pos x.den_pos y.den_pos⟩⟩
local instance : Mul Frac := mulInst
def inv (x : Frac) : Frac :=
  match x.num with
  | .ofNat 0 => 0
  | .ofNat (n+1) => ⟨x.den,n+1,Nat.succ_pos _⟩
  | .negSucc n => ⟨-(x.den:ℤ),n+1,Nat.succ_pos _⟩
abbrev divInst : Div Frac := ⟨fun x y => x*y.inv⟩
local instance : Div Frac := divInst
def pow (x : Frac) : ℕ → Frac
  | 0 => 1
  | (n+1) => pow x n * x
abbrev powInst : Pow Frac ℕ := ⟨pow⟩
local instance : Pow Frac ℕ := powInst
def ltB (x y : Frac) : Bool := decide (x.num*y.den < y.num*x.den)
def eqB (x y : Frac) : Bool := decide (x.num*y.den = y.num*x.den)

theorem dpos (x : Frac) : (0:ℚ) < (x.den : ℚ) := by exact_mod_cast x.den_pos

theorem val_natCast (n : ℕ) : val (n:Frac) = (n:ℚ) := by
  change ((n:ℤ):ℚ) / (1:ℚ) = (n:ℚ)
  simp
theorem val_ofNat (n : ℕ) : val (OfNat.ofNat n : Frac) = (n:ℚ) := val_natCast n

theorem val_add (x y : Frac) : val (x+y)=val x+val y := by
  change (((x.num*y.den+y.num*x.den:ℤ):ℚ)/((x.den*y.den:ℕ):ℚ))=_
  unfold val
  push_cast
  field_simp [ne_of_gt x.dpos,ne_of_gt y.dpos]
theorem val_neg (x : Frac) : val (-x)= -val x := by
  change ((-x.num:ℤ):ℚ)/(x.den:ℚ)=_
  simp [val, neg_div]
theorem val_sub (x y : Frac) : val (x-y)=val x-val y := by
  change val (x + -y)=_
  rw [val_add,val_neg,sub_eq_add_neg]
theorem val_mul (x y : Frac) : val (x*y)=val x*val y := by
  change (((x.num*y.num:ℤ):ℚ)/((x.den*y.den:ℕ):ℚ))=_
  simp [val,div_mul_div_comm]
theorem val_inv (x : Frac) : val x.inv = (val x)⁻¹ := by
  cases x with
  | mk num den hd =>
    cases num with
    | ofNat n =>
      cases n with
      | zero =>
        change val (0:Frac) = ((0:ℚ)/(den:ℚ))⁻¹
        rw [val_ofNat]
        simp
      | succ n => simp [inv,val,inv_div]
    | negSucc n =>
      simp [inv,val,inv_div,Int.cast_negSucc,neg_div,Nat.cast_add]
      rw [show (-1:ℚ) + -(n:ℚ) = -((n:ℚ)+1) by ring, div_neg]
theorem val_div (x y : Frac) : val (x/y)=val x/val y := by
  change val (x*y.inv)=_
  rw [val_mul,val_inv,div_eq_mul_inv]
theorem val_pow (x : Frac) (n : ℕ) : val (x^n)=val x^n := by
  induction n with
  | zero =>
    change val (1:Frac) = x.val ^ (0:ℕ)
    rw [val_ofNat]
    simp
  | succ n ih =>
    change val ((x^n)*x)=_
    rw [val_mul,ih,pow_succ]

theorem ltB_true (x y : Frac) : ltB x y = true ↔ val x < val y := by
  rw [ltB,decide_eq_true_eq,val,val,div_lt_div_iff₀ x.dpos y.dpos]
  exact_mod_cast (Iff.rfl : x.num * y.den < y.num * x.den ↔
    x.num * y.den < y.num * x.den)
theorem eqB_true (x y : Frac) : eqB x y = true ↔ val x = val y := by
  rw [eqB,decide_eq_true_eq,val,val,div_eq_div_iff (ne_of_gt x.dpos) (ne_of_gt y.dpos)]
  exact_mod_cast (Iff.rfl : x.num * y.den = y.num * x.den ↔
    x.num * y.den = y.num * x.den)

example : ltB ((40000:Frac)/56789) ((50000:Frac)/67890) = true := by rfl
end Frac
end P837BookReflection

namespace P837BookReflection
local instance (n : ℕ) : OfNat P837BookReflection.Frac n := P837BookReflection.Frac.numInst n
local instance : NatCast P837BookReflection.Frac := P837BookReflection.Frac.castInst
local instance : Add P837BookReflection.Frac := P837BookReflection.Frac.sumInst
local instance : Neg P837BookReflection.Frac := P837BookReflection.Frac.negInst
local instance : Sub P837BookReflection.Frac := P837BookReflection.Frac.diffInst
local instance : Mul P837BookReflection.Frac := P837BookReflection.Frac.mulInst
local instance : Div P837BookReflection.Frac := P837BookReflection.Frac.divInst
local instance : Pow P837BookReflection.Frac ℕ := P837BookReflection.Frac.powInst
@[local simp] theorem vl0 : Frac.val (0:Frac) = (0:ℚ) := by simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using (Frac.val_ofNat 0)
@[local simp] theorem vl1 : Frac.val (1:Frac) = (1:ℚ) := by simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using (Frac.val_ofNat 1)
@[local simp] theorem vl2 : Frac.val (2:Frac) = (2:ℚ) := by simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using (Frac.val_ofNat 2)
@[local simp] theorem vl3 : Frac.val (3:Frac) = (3:ℚ) := by simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using (Frac.val_ofNat 3)
@[local simp] theorem vl4 : Frac.val (4:Frac) = (4:ℚ) := by simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using (Frac.val_ofNat 4)
@[local simp] theorem vl6 : Frac.val (6:Frac) = (6:ℚ) := by simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using (Frac.val_ofNat 6)
@[local simp] theorem vl7 : Frac.val (7:Frac) = (7:ℚ) := by simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using (Frac.val_ofNat 7)
@[local simp] theorem vl8 : Frac.val (8:Frac) = (8:ℚ) := by simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using (Frac.val_ofNat 8)
@[local simp] theorem vl9 : Frac.val (9:Frac) = (9:ℚ) := by simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using (Frac.val_ofNat 9)
@[local simp] theorem vl10 : Frac.val (10:Frac) = (10:ℚ) := by simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using (Frac.val_ofNat 10)
@[local simp] theorem vl250 : Frac.val (250:Frac) = (250:ℚ) := by simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using (Frac.val_ofNat 250)

structure IRow where
  D : ℕ
  m : ℕ
  n : ℕ
  a : Frac
  u : Frac
  v : Frac
  z : Frac

def base : Frac := 4/9

def beta (m : ℕ) : Frac :=
  if m = 0 then base else base * (1 - 1/(m:Frac))

def width (r : IRow) : Frac := 3*((r.D:Frac)-7)/(250*(r.D:Frac)^3)

def poly (D : ℕ) (q₁ q₂ a s d : Frac) : Frac :=
  let z := 1-a-s
  3*a*((1-a)^2-(s^2+d^2)/2-z^2/(D:Frac)) +
  (3/2)*(s^2-d^2)*z + q₁*((s+d)/2)^3 + q₂*((s-d)/2)^3 + 4*z^3/(9*(D:Frac)^2)

def IRow.hi (r : IRow) : Frac :=
  poly r.D (beta r.m) (beta r.n) r.a (r.u+r.v) (r.u-r.v)

def IRow.grad (r : IRow) : Frac × Frac × Frac :=
  let a := r.a
  let s := r.u+r.v
  let d := r.u-r.v
  let z := 1-a-s
  let D : Frac := r.D
  let q₁ := beta r.m
  let q₂ := beta r.n
  let b := (1-a)^2-(s^2+d^2)/2-z^2/D
  let ca := 4*z^2/(3*D^2)
  (3*b+3*a*(-2*(1-a)+2*z/D)-(3/2)*(s^2-d^2)-ca,
   3*a*(-s+2*z/D)+3*s*z-(3/2)*(s^2-d^2)+(3/2)*(q₁*r.u^2+q₂*r.v^2)-ca,
   -3*a*d-3*d*z+(3/2)*(q₁*r.u^2-q₂*r.v^2))

def IRow.negHessShift (r : IRow) : Frac × Frac × Frac × Frac × Frac × Frac :=
  let a := r.a
  let s := r.u+r.v
  let d := r.u-r.v
  let z := 1-a-s
  let D : Frac := r.D
  let q₁ := beta r.m
  let q₂ := beta r.n
  let k := 8*z/(3*D^2)
  let Q := (3/2)*(q₁*r.u+q₂*r.v)
  (-(6*(-2*(1-a)+2*z/D)+3*a*(2-2/D)+k)-2/3,
   -(3*(-s+2*z/D)-6*a/D-3*s+k),
   0,
   -(3*a*(-1-2/D)+3*z-6*s+Q+k)-2/3,
   -(3*d+(3/2)*(q₁*r.u-q₂*r.v)),
   -(-3*a-3*z+Q)-2/3)

def IRow.minors (r : IRow) : Frac × Frac × Frac :=
  let (a,b,c,d,e,f) := r.negHessShift
  (a, a*d-b^2, a*d*f+2*b*c*e-a*e^2-d*c^2-f*b^2)

def IRow.lo (r : IRow) : Frac :=
  let (x,y,z) := r.grad
  r.hi + (x^2+y^2+z^2) - width r

def IRow.erase (r : IRow) : P837BookAudit.Row :=
  ⟨r.D,r.m,r.n,r.a.val,r.u.val,r.v.val,r.z.val⟩

theorem val_beta (m : ℕ) : (beta m).val = P837BookAudit.beta m := by
  by_cases h : m=0 <;> simp [beta,P837BookAudit.beta,base,P837BookAudit.base,h,Frac.val_mul,Frac.val_sub,Frac.val_div,Frac.val_natCast]

theorem val_hi (r : IRow) : r.hi.val = r.erase.hi := by
  simp [IRow.hi,IRow.erase,P837BookAudit.Row.hi,poly,P837BookAudit.poly,val_beta,Frac.val_add,Frac.val_sub,Frac.val_mul,Frac.val_div,Frac.val_pow,Frac.val_natCast]

theorem val_lo (r : IRow) : r.lo.val = r.erase.lo := by
  simp [IRow.lo,IRow.grad,IRow.erase,width,P837BookAudit.Row.lo,
    P837BookAudit.Row.grad,P837BookAudit.width,val_hi,val_beta,Frac.val_neg,Frac.val_add,Frac.val_sub,Frac.val_mul,Frac.val_div,Frac.val_pow,Frac.val_natCast]

theorem val_minor_one (r : IRow) : r.minors.1.val = r.erase.minors.1 := by
  simp [IRow.minors,IRow.negHessShift,IRow.erase,P837BookAudit.Row.minors,
    P837BookAudit.Row.negHessShift,Frac.val_neg,Frac.val_add,Frac.val_sub,Frac.val_mul,Frac.val_div,Frac.val_pow,Frac.val_natCast]

theorem val_minor_two (r : IRow) : r.minors.2.1.val = r.erase.minors.2.1 := by
  simp [IRow.minors,IRow.negHessShift,IRow.erase,P837BookAudit.Row.minors,
    P837BookAudit.Row.negHessShift,Frac.val_neg,val_beta,Frac.val_add,Frac.val_sub,Frac.val_mul,Frac.val_div,Frac.val_pow,Frac.val_natCast]

theorem val_minor_three (r : IRow) : r.minors.2.2.val = r.erase.minors.2.2 := by
  simp [IRow.minors,IRow.negHessShift,IRow.erase,P837BookAudit.Row.minors,
    P837BookAudit.Row.negHessShift,Frac.val_neg,val_beta,Frac.val_add,Frac.val_sub,Frac.val_mul,Frac.val_div,Frac.val_pow,Frac.val_natCast]

def goodB (r : IRow) : Bool :=
  decide (8 ≤ r.D) && Frac.ltB 0 r.a && Frac.ltB 0 r.u && Frac.ltB 0 r.v &&
  Frac.ltB 0 r.z && Frac.eqB (r.a+r.u+r.v+r.z) 1 && Frac.ltB base r.hi &&
  Frac.ltB r.lo r.hi && Frac.ltB 6 r.minors.1 && Frac.ltB 2 r.minors.2.1 &&
  Frac.ltB 2 r.minors.2.2

theorem goodB_sound (r : IRow) (h : goodB r = true) : r.erase.Good := by
  simp only [goodB,Bool.and_eq_true,decide_eq_true_eq,Frac.ltB_true,Frac.eqB_true,
    Frac.val_add,val_hi,val_lo,val_minor_one,val_minor_two,val_minor_three] at h
  simpa only [P837BookAudit.Row.Good,IRow.erase,P837BookAudit.base,base,
    Frac.val_div,vl0,vl1,vl2,vl3,vl4,vl6,vl7,vl8,vl9,vl10,vl250,and_assoc] using h

def overlapB (r s : IRow) : Bool := Frac.ltB (s.lo+2/10^7) r.hi && Frac.ltB r.hi s.hi

theorem overlapB_sound (r s : IRow) (h : overlapB r s = true) :
    s.erase.lo + (2:ℚ)/10^7 < r.erase.hi ∧ r.erase.hi < s.erase.hi := by
  simpa [overlapB,Frac.ltB_true,val_hi,val_lo,Frac.val_add,Frac.val_div,Frac.val_pow] using h

def row0 : IRow := ⟨10,3,10,278584884/1000000000,175285512/1000000000,178051416/1000000000,368078188/1000000000⟩
def row1 : IRow := ⟨10,4,6,278515649/1000000000,176285945/1000000000,177276533/1000000000,367921873/1000000000⟩
example : row0.erase.Good := goodB_sound row0 rfl
example : row1.erase.Good := goodB_sound row1 rfl
example : row1.erase.lo + (2:ℚ)/10^7 < row0.erase.hi ∧ row0.erase.hi < row1.erase.hi :=
  overlapB_sound row0 row1 rfl
end P837BookReflection
end ProofMeshHelpers
end ProofMesh.Node_p837_book_certified_windows_v1
