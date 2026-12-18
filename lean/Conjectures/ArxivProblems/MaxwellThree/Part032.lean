import Conjectures.ArxivProblems.MaxwellThree.Part031

section

noncomputable section

open scoped BigOperators Gradient RealInnerProductSpace Topology
open MaxwellThreeData InnerProductSpace Filter

namespace MaxwellCausticExtremum

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
abbrev E := EuclideanSpace ℝ (Fin 3)

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def weight (q : Fin 3 → ℝ) (a : Fin 3 → E) (x : E) (i : Fin 3) : ℝ :=
  q i / ‖x - a i‖ ^ 3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def total (q : Fin 3 → ℝ) (a : Fin 3 → E) (x : E) : ℝ := ∑ i, weight q a x i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def bary (q : Fin 3 → ℝ) (a : Fin 3 → E) (x : E) (i : Fin 3) : ℝ :=
  (total q a x)⁻¹ * weight q a x i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem equilibrium_iff {q : Fin 3 → ℝ} {a : Fin 3 → E} {x : E} :
    x ∈ equilibria q a ↔ x ∉ Set.range a ∧ ∑ i, weight q a x i • (x - a i) = 0 := by
  simpa only [weight, neg_div, neg_smul, Finset.sum_neg_distrib, neg_eq_zero] using
    MaxwellIndexCount.mem_equilibria_iff q a x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem total_ne_zero {q : Fin 3 → ℝ} {a : Fin 3 → E} {x : E}
    (ha : AffineIndependent ℝ a) (hq : q 0 ≠ 0) (hx : x ∈ equilibria q a) :
    total q a x ≠ 0 := by
  obtain ⟨hoff,hforce⟩ := equilibrium_iff.mp hx
  intro hz
  have he := Finset.sum_smul_const_vsub_eq_neg_weightedVSub
    Finset.univ (weight q a x) a x hz
  rw [show ∑ i, weight q a x i • (x -ᵥ a i) = 0 from hforce, eq_comm, neg_eq_zero] at he
  have h := (affineIndependent_iff_of_fintype ℝ a).1 ha _ hz he 0
  exact (div_ne_zero hq (pow_ne_zero 3 (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr fun e => hoff ⟨0,e.symm⟩)))) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem equilibrium_barycentric {q : Fin 3 → ℝ} {a : Fin 3 → E} {x : E}
    (ha : AffineIndependent ℝ a) (hq : q 0 ≠ 0) (hx : x ∈ equilibria q a) :
    ∑ i, bary q a x i = 1 ∧ ∑ i, bary q a x i • a i = x := by
  have hs : ∑ i, bary q a x i = 1 := by
    simpa [bary, ← Finset.mul_sum, total] using inv_mul_cancel₀ (total_ne_zero ha hq hx)
  refine ⟨hs,?_⟩
  have hf : ∑ i, bary q a x i • (x - a i) = 0 := by
    simp only [bary,mul_smul, ← Finset.smul_sum,(equilibrium_iff.mp hx).2,smul_zero]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul, sub_eq_zero] at hf
  exact hf.symm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem potential_hessian (q : Fin 3 → ℝ) (a : Fin 3 → E) {x : E}
    (hx : x ∉ Set.range a) (v w : E) :
    iteratedFDeriv ℝ 2 (potential q a) x ![v,w] =
      ∑ i, ((3*q i/‖x-a i‖^5) * ⟪x-a i,v⟫_ℝ * ⟪x-a i,w⟫_ℝ -
        weight q a x i * ⟪v,w⟫_ℝ) := by
  simpa only [weight, sub_eq_add_neg, neg_div, neg_mul, add_comm] using
    MaxwellIndexCount.potential_hessian q a hx v w

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def nonvertex (l : Fin 3 → ℝ) : Prop :=
  (0 < l 0 ∧ 0 < l 1) ∨ (0 < l 1 ∧ 0 < l 2) ∨ (0 < l 0 ∧ 0 < l 2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem common_positive {l m : Fin 3 → ℝ} (hl : nonvertex l) (hm : nonvertex m) :
    ∃ i, 0 < l i ∧ 0 < m i := by
  rcases hl with hl|hl|hl <;> rcases hm with hm|hm|hm
    <;> first | exact ⟨0,hl.1,hm.1⟩ | exact ⟨1,hl.2,hm.1⟩ | exact ⟨1,hl.1,hm.2⟩
              | exact ⟨1,hl.1,hm.1⟩ | exact ⟨2,hl.2,hm.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bary_product {q : Fin 3 → ℝ} {a : Fin 3 → E} {x : E}
    (hx : x ∉ Set.range a) (hs : total q a x ≠ 0) (i : Fin 3) :
    bary q a x i * total q a x * ‖x-a i‖^3 = q i := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun e => hx ⟨i,e.symm⟩)
  unfold bary weight
  field_simp [hs,hn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem same_nonvertex_chamber {q : Fin 3 → ℝ} {a : Fin 3 → E} {x y : E}
    (ha : AffineIndependent ℝ a) (hq : ∀ i, q i ≠ 0)
    (hx : x ∈ equilibria q a) (hy : y ∈ equilibria q a)
    (hnx : nonvertex (bary q a x)) (hny : nonvertex (bary q a y)) :
    ∀ i, 0 < bary q a x i ↔ 0 < bary q a y i := by
  have sx := total_ne_zero ha (hq 0) hx
  have sy := total_ne_zero ha (hq 0) hy
  have hx' := (equilibrium_iff.mp hx).1
  have hy' := (equilibrium_iff.mp hy).1
  have rx (i : Fin 3) : 0 < ‖x-a i‖^3 := pow_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hx' ⟨i,e.symm⟩)) _
  have ry (i : Fin 3) : 0 < ‖y-a i‖^3 := pow_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hy' ⟨i,e.symm⟩)) _
  have signs (i : Fin 3) : (0 < bary q a x i * total q a x) ↔
      (0 < bary q a y i * total q a y) := by
    calc
      _ ↔ 0 < bary q a x i * total q a x * ‖x-a i‖^3 := (mul_pos_iff_of_pos_right (rx i)).symm
      _ ↔ 0 < bary q a y i * total q a y * ‖y-a i‖^3 := by rw [bary_product hx' sx i,bary_product hy' sy i]
      _ ↔ _ := mul_pos_iff_of_pos_right (ry i)
  obtain ⟨j,hj,kj⟩ := common_positive hnx hny
  have same := signs j
  rw [mul_pos_iff_of_pos_left hj,mul_pos_iff_of_pos_left kj] at same
  intro i
  rcases lt_or_gt_of_ne sx with h|h
  · have k : total q a y < 0 := lt_of_le_of_ne (not_lt.mp (fun e => h.not_gt (same.mpr e))) sy
    have e := signs i
    simp only [mul_pos_iff,h.not_gt,k.not_gt,h,k,and_false,and_true,false_or] at e
    have nx : bary q a x i ≠ 0 := fun t => hq i (by rw [← bary_product hx' sx i,t]; ring)
    have ny : bary q a y i ≠ 0 := fun t => hq i (by rw [← bary_product hy' sy i,t]; ring)
    grind
  · simpa only [mul_pos_iff_of_pos_right h,mul_pos_iff_of_pos_right (same.mp h)] using signs i

end MaxwellCausticExtremum

namespace MaxwellCausticExtremum.SecondVariation

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem min_second {f : ℝ → ℝ} (hm : IsLocalMin f 0) (hc : ContinuousAt f 0) :
    0 ≤ deriv (deriv f) 0 := by
  by_contra! hn
  have hmax := isLocalMax_of_deriv_deriv_neg hn hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hm,hmax] with x h k
    exact le_antisymm k h
  have he' := he.deriv.deriv_eq
  simp at he'
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem max_second {f : ℝ → ℝ} (hm : IsLocalMax f 0) (hc : ContinuousAt f 0) :
    deriv (deriv f) 0 ≤ 0 := by
  by_contra! hn
  have hmin := isLocalMin_of_deriv_deriv_pos hn hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hm,hmin] with x h k
    exact le_antisymm h k
  have he' := he.deriv.deriv_eq
  simp at he'
  linarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def line (x v : V) (t : ℝ) := x + t • v

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem line_deriv (x v : V) (t : ℝ) : HasDerivAt (line x v) v t := by
  change HasDerivAt (fun t : ℝ => x + t • v) v t
  convert! (((hasDerivAt_id t).smul_const v).const_add x) using 1
  simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem line_second {F : V → ℝ} {x : V} (v : V) (hc : ContDiffAt ℝ 2 F x) :
    deriv (deriv (F ∘ line x v)) 0 = iteratedFDeriv ℝ 2 F x ![v,v] := by
  have h0 : x = line x v 0 := by simp [line]
  have he : deriv (F ∘ line x v) =ᶠ[𝓝 0] fun t => fderiv ℝ F (line x v t) v := by
    have hlim := (line_deriv x v 0).continuousAt.tendsto
    rw [← h0] at hlim
    filter_upwards [hlim.eventually (hc.eventually (by norm_num))] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (line_deriv x v t)).deriv
  have hdiff : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (line_deriv x v 0) h0
  have hd := hg.clm_apply (hasDerivAt_const (0:ℝ) v)
  rw [he.deriv_eq,iteratedFDeriv_two_apply]
  simpa using hd.deriv

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem restricted_semidefinite {F : V → ℝ} {P : AffineSubspace ℝ V} {x : V}
    (hc : ContDiffAt ℝ 2 F x) (hx : x ∈ P) (hm : IsLocalExtrOn F (P : Set V) x) :
    (∀ v ∈ P.direction, 0 ≤ iteratedFDeriv ℝ 2 F x ![v,v]) ∨
    (∀ v ∈ P.direction, iteratedFDeriv ℝ 2 F x ![v,v] ≤ 0) := by
  have hmemb (v : V) (hv : v ∈ P.direction) (t : ℝ) : line x v t ∈ P := by
    simpa [line,add_comm] using P.vadd_mem_of_mem_direction (P.direction.smul_mem t hv) hx
  have hlim (v : V) (hv : v ∈ P.direction) : Tendsto (line x v) (𝓝 0) (𝓝[(P : Set V)] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa [line] using (line_deriv x v 0).continuousAt.tendsto,
      Eventually.of_forall (hmemb v hv)⟩
  have ct (v : V) : ContinuousAt (F ∘ line x v) 0 :=
    (by simpa [line] using hc.continuousAt : ContinuousAt F (line x v 0)).comp
      (line_deriv x v 0).continuousAt
  rcases hm with hm|hm
  · left
    intro v hv
    have hm' : IsLocalMinOn F (P : Set V) (line x v 0) := by
      rw [show line x v 0 = x by simp [line]]
      exact hm
    rw [← line_second v hc]
    exact min_second (hm'.comp_tendsto (by simpa [line] using hlim v hv)) (ct v)
  · right
    intro v hv
    have hm' : IsLocalMaxOn F (P : Set V) (line x v 0) := by
      rw [show line x v 0 = x by simp [line]]
      exact hm
    rw [← line_second v hc]
    exact max_second (hm'.comp_tendsto (by simpa [line] using hlim v hv)) (ct v)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
abbrev E := EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem coulomb_semidefinite {q : Fin 3 → ℝ} {a : Fin 3 → E} {x : E}
    {P : AffineSubspace ℝ E} (hx : x ∈ P) (he : x ∈ equilibria q a)
    (hm : IsLocalExtrOn (potential q a) (P : Set E) x) :
    (∀ v ∈ P.direction, 0 ≤ iteratedFDeriv ℝ 2 (potential q a) x ![v,v]) ∨
    (∀ v ∈ P.direction, iteratedFDeriv ℝ 2 (potential q a) x ![v,v] ≤ 0) := by
  apply restricted_semidefinite _ hx hm
  unfold potential
  apply ContDiffAt.sum
  intro i _
  have hn : x ≠ a i := fun e => he.1 ⟨i,e.symm⟩
  exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const hn) (dist_ne_zero.mpr hn)

end MaxwellCausticExtremum.SecondVariation

namespace MaxwellCausticExtremum

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def siteUnit (a : Fin 3 → E) (x : E) (i : Fin 3) : E := ‖x-a i‖⁻¹ • (x-a i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem norm_siteUnit {a : Fin 3 → E} {x : E} (hx : x ∉ Set.range a) (i : Fin 3) :
    ‖siteUnit a x i‖ = 1 := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun e => hx ⟨i,e.symm⟩)
  simp [siteUnit,norm_smul,hn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def normalizedForm (a : Fin 3 → E) (x : E) (l : Fin 3 → ℝ) (v w : E) : ℝ :=
  3*(∑ i, l i * ⟪siteUnit a x i,v⟫_ℝ * ⟪siteUnit a x i,w⟫_ℝ) - ⟪v,w⟫_ℝ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem normalized_hessian {q : Fin 3 → ℝ} {a : Fin 3 → E} {x : E}
    (ha : AffineIndependent ℝ a) (hq : q 0 ≠ 0) (he : x ∈ equilibria q a) (v w : E) :
    fderiv ℝ (fderiv ℝ (potential q a)) x v w =
      total q a x * normalizedForm a x (bary q a x) v w := by
  have hB : fderiv ℝ (fderiv ℝ (potential q a)) x v w =
      iteratedFDeriv ℝ 2 (potential q a) x ![v,w] := by rw [iteratedFDeriv_two_apply]; rfl
  have hs := total_ne_zero ha hq he
  have hsum := (equilibrium_barycentric ha hq he).1
  rw [hB,potential_hessian q a he.1]
  unfold normalizedForm
  conv_rhs => rw [← one_mul ⟪v,w⟫_ℝ, ← hsum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun e => he.1 ⟨i,e.symm⟩)
  simp only [bary,weight,siteUnit,real_inner_smul_left]
  field_simp [hs,hn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem normalized_second {q : Fin 3 → ℝ} {a : Fin 3 → E} {x : E}
    (ha : AffineIndependent ℝ a) (hq : q 0 ≠ 0) (he : x ∈ equilibria q a) (v : E) :
    iteratedFDeriv ℝ 2 (potential q a) x ![v,v] = total q a x *
      (3*(∑ i, bary q a x i * ⟪siteUnit a x i,v⟫_ℝ ^ 2)-‖v‖^2) := by
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ (potential q a)) x v v = _
  rw [normalized_hessian ha hq he]
  simp only [normalizedForm, real_inner_self_eq_norm_sq, pow_two, mul_assoc]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exists_transverse (D : Submodule ℝ E) (hd : Module.finrank ℝ D = 2) (n : E) :
    ∃ v ∈ D, v ≠ 0 ∧ ⟪n,v⟫_ℝ = 0 := by
  let f := ((innerSL ℝ n).toLinearMap).comp D.subtype
  have hker : LinearMap.ker f ≠ ⊥ := by
    intro h
    have le := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    simp [hd] at le
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨v,v.property,fun e => hne (Subtype.ext e),hv⟩

 


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclude_vertex {q : Fin 3 → ℝ} {a : Fin 3 → E} {x : E}
    (ha : AffineIndependent ℝ a) (hq : q 0 ≠ 0) (he : x ∈ equilibria q a)
    (hx : x ∈ affineSpan ℝ (Set.range a))
    (hm : IsLocalExtrOn (potential q a) (affineSpan ℝ (Set.range a) : Set E) x)
    (k : Fin 3) : ¬ (∀ i ≠ k, bary q a x i ≤ 0) := by
  intro hneg
  let P := affineSpan ℝ (Set.range a)
  let n := siteUnit a x
  let l := bary q a x
  let Q (v : E) := 3*(∑ i, l i * ⟪n i,v⟫_ℝ^2)-‖v‖^2
  have hs : ∑ i, l i = 1 := (equilibrium_barycentric ha hq he).1
  have hn (i : Fin 3) : ‖n i‖ = 1 := norm_siteUnit he.1 i
  have hk : n k ∈ P.direction := P.direction.smul_mem _
    (P.vsub_mem_direction hx (subset_affineSpan ℝ _ ⟨k,rfl⟩))
  have hd : Module.finrank ℝ P.direction = 2 := by
    rw [show P.direction = vectorSpan ℝ (Set.range a) from direction_affineSpan ..]
    exact ha.finrank_vectorSpan (by decide)
  obtain ⟨w,hw,hw0,hwk⟩ := exists_transverse P.direction hd (n k)
  have pos : 0 < Q (n k) := by
    have hcmp : ∑ i, l i ≤ ∑ i, l i * ⟪n i,n k⟫_ℝ^2 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases e : i=k
      · simp [e,hn]
      · have bound := abs_real_inner_le_norm (n i) (n k)
        rw [hn,hn,one_mul] at bound
        have sq : ⟪n i,n k⟫_ℝ^2 ≤ 1 := by
          have := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr bound
          simpa using this
        simpa using mul_le_mul_of_nonpos_left sq (hneg i e)
    rw [hs] at hcmp
    dsimp only [Q]
    rw [hn]
    linarith
  have neg : Q w < 0 := by
    have hsum : ∑ i, l i * ⟪n i,w⟫_ℝ^2 ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      by_cases e : i=k
      · simp [e,hwk]
      · exact mul_nonpos_of_nonpos_of_nonneg (hneg i e) (sq_nonneg _)
    dsimp only [Q]
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hw0)]
  have eq (v : E) : iteratedFDeriv ℝ 2 (potential q a) x ![v,v] = total q a x * Q v :=
    normalized_second ha hq he v
  have semi := SecondVariation.coulomb_semidefinite hx he hm
  rcases semi with semi|semi
  · have e := semi (n k) hk
    have f := semi w hw
    rw [eq] at e f
    rcases lt_or_gt_of_ne (total_ne_zero ha hq he) with s|s
    · exact (mul_neg_of_neg_of_pos s pos).not_ge e
    · exact (mul_neg_of_pos_of_neg s neg).not_ge f
  · have e := semi (n k) hk
    have f := semi w hw
    rw [eq] at e f
    rcases lt_or_gt_of_ne (total_ne_zero ha hq he) with s|s
    · exact (mul_pos_of_neg_of_neg s neg).not_ge f
    · exact (mul_pos s pos).not_ge e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem extremum_nonvertex {q : Fin 3 → ℝ} {a : Fin 3 → E} {x : E}
    (ha : AffineIndependent ℝ a) (hq : q 0 ≠ 0) (he : x ∈ equilibria q a)
    (hx : x ∈ affineSpan ℝ (Set.range a))
    (hm : IsLocalExtrOn (potential q a) (affineSpan ℝ (Set.range a) : Set E) x) :
    nonvertex (bary q a x) := by
  have hn := exclude_vertex ha hq he hx hm
  by_contra h
  unfold nonvertex at h
  by_cases h0 : 0 < bary q a x 0
  · apply hn 0
    intro i hi
    fin_cases i <;> simp_all
  by_cases h1 : 0 < bary q a x 1
  · apply hn 1
    intro i hi
    fin_cases i <;> simp_all
  · apply hn 2
    intro i hi
    fin_cases i <;> simp_all

end MaxwellCausticExtremum

namespace MaxwellCausticExtremum

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem expand_quadratic (B : E →L[ℝ] (E →L[ℝ] ℝ))
    (sym : ∀ v w, B v w = B w v) (u v : E) (t : ℝ) :
    B (t • u+v) (t • u+v) = B u u*(t*t) + (2*B u v)*t + B v v := by
  simp only [map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul,sym v u]
  ring

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem extremum_det_pos {q : Fin 3 → ℝ} {a : Fin 3 → E} {x : E}
    (he : x ∈ equilibria q a)
    (hnd : HasNondegenerateHessianAt (potential q a) x)
    (hx : x ∈ affineSpan ℝ (Set.range a))
    (hm : IsLocalExtrOn (potential q a) (affineSpan ℝ (Set.range a) : Set E) x)
    (v w : E) (hv : v ∈ (affineSpan ℝ (Set.range a)).direction)
    (hw : w ∈ (affineSpan ℝ (Set.range a)).direction)
    (hv0 : v ≠ 0) (hind : ∀ t : ℝ, t • v + w ≠ 0) :
    let B := fderiv ℝ (fderiv ℝ (potential q a)) x
    0 < B v v * B w w - (B v w)^2 := by
  let P := affineSpan ℝ (Set.range a)
  let D := P.direction
  let B := fderiv ℝ (fderiv ℝ (potential q a)) x
  have hb (u z : E) : iteratedFDeriv ℝ 2 (potential q a) x ![u,z] = B u z := by
    rw [iteratedFDeriv_two_apply]; rfl
  have sym (u z : E) : B u z = B z u := by
    rw [← hb, ← hb, potential_hessian q a he.1,potential_hessian q a he.1]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm z u]
    ring
  have semi := SecondVariation.coulomb_semidefinite hx he hm
  simp only [hb] at semi
  have nz (u : E) (hu : u ∈ D) (hne : u ≠ 0) : B u u ≠ 0 := by
    intro hz
    obtain ⟨d,hd,hy⟩ := MaxwellIndexCount.planar_hessian_nondegenerate q a he.1 hx hnd u hu hne
    rw [hb] at hy
    have quad (t : ℝ) := expand_quadratic B sym d u t
    have mem (t : ℝ) := D.add_mem (D.smul_mem t hd) hu
    have discr : discrim (B d d) (2*B d u) (B u u) ≤ 0 := by
      rcases semi with hp|hn
      · exact discrim_le_zero fun t => (quad t) ▸ hp _ (mem t)
      · exact discrim_le_zero_of_nonpos fun t => (quad t) ▸ hn _ (mem t)
    simp only [discrim,hz,mul_zero,sub_zero] at discr
    have e : B d u = 0 := by nlinarith [sq_nonneg (B d u)]
    exact hy ((sym u d).trans e)
  have lineMem (t : ℝ) := D.add_mem (D.smul_mem t hv) hw
  have expand := expand_quadratic B sym v w
  have discr : discrim (B v v) (2*B v w) (B w w) < 0 := by
    rcases semi with hp|hn
    · apply discrim_lt_zero (nz v hv hv0)
      intro t
      rw [← expand]
      exact lt_of_le_of_ne (hp _ (lineMem t)) (nz _ (lineMem t) (hind t)).symm
    · apply discrim_lt_zero_of_neg (nz v hv hv0)
      intro t
      rw [← expand]
      exact lt_of_le_of_ne (hn _ (lineMem t)) (nz _ (lineMem t) (hind t))
  change 0 < B v v * B w w - (B v w)^2
  unfold discrim at discr
  linarith

end MaxwellCausticExtremum

namespace MaxwellCausticExtremum

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def prescribed (a : Fin 3 → E) (x : E) (l : Fin 3 → ℝ) (i : Fin 3) :=
  l i * ‖x-a i‖^3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def logRatios (Q : Fin 3 → ℝ) : ℝ × ℝ :=
  (Real.log |Q 1/Q 0|, Real.log |Q 2/Q 0|)

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def positiveSheet (a : Fin 3 → E) (x : E) (l : Fin 3 → ℝ) : Prop :=
  let D := (affineSpan ℝ (Set.range a)).direction
  let H := normalizedForm a x l
  ∀ v ∈ D, ∀ w ∈ D, v ≠ 0 → (∀ t : ℝ, t • v+w ≠ 0) →
    0 < H v v*H w w-(H v w)^2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem extremum_on_positiveSheet {q : Fin 3 → ℝ} {a : Fin 3 → E} {x : E}
    (ha : AffineIndependent ℝ a) (hq : q 0 ≠ 0) (he : x ∈ equilibria q a)
    (hnd : HasNondegenerateHessianAt (potential q a) x)
    (hx : x ∈ affineSpan ℝ (Set.range a))
    (hm : IsLocalExtrOn (potential q a) (affineSpan ℝ (Set.range a) : Set E) x) :
    positiveSheet a x (bary q a x) := by
  intro v hv w hw hv0 hind
  have hp := extremum_det_pos he hnd hx hm v w hv hw hv0 hind
  dsimp only at hp
  simp only [normalized_hessian ha hq he] at hp
  let H := normalizedForm a x (bary q a x)
  have e : 0 < (total q a x)^2 * (H v v*H w w-(H v w)^2) := by
    dsimp only [H]
    linarith only [hp]
  exact (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero (total_ne_zero ha hq he))).mp e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem equilibrium_logRatios {q : Fin 3 → ℝ} {a : Fin 3 → E} {x : E}
    (ha : AffineIndependent ℝ a) (hq : q 0 ≠ 0) (he : x ∈ equilibria q a) :
    logRatios (prescribed a x (bary q a x)) = logRatios q := by
  have hs := total_ne_zero ha hq he
  have hp (i : Fin 3) : prescribed a x (bary q a x) i = q i / total q a x := by
    apply (eq_div_iff hs).mpr
    unfold prescribed
    rw [mul_right_comm,bary_product he.1 hs]
  simp [logRatios,hp,div_div_div_cancel_right₀ hs]

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem extremum_count_of_sheet_injectivity
    (hinj : ∀ (a : Fin 3 → E), AffineIndependent ℝ a → ∀ (x y : E) (l m : Fin 3 → ℝ),
      (∑ i, l i = 1) → (∑ i, l i • a i = x) →
      (∑ i, m i = 1) → (∑ i, m i • a i = y) →
      x ∉ Set.range a → y ∉ Set.range a →
      (∀ i, l i ≠ 0) → (∀ i, m i ≠ 0) → nonvertex l →
      (∀ i, 0 < l i ↔ 0 < m i) → positiveSheet a x l → positiveSheet a y m →
      logRatios (prescribed a x l) = logRatios (prescribed a y m) → x = y) :
    ∀ (q : Fin 3 → ℝ) (a : Fin 3 → E),
      AffineIndependent ℝ a → (∀ i, q i ≠ 0) →
      (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
      let P := (affineSpan ℝ (Set.range a) : Set E)
      {x | x ∈ P ∧ x ∈ equilibria q a ∧ IsLocalExtrOn (potential q a) P x}.encard ≤ 1 := by
  intro q a ha hq hnd
  apply Set.encard_le_one_iff_subsingleton.mpr
  intro x hx y hy
  obtain ⟨hpx,hex,hmx⟩ := hx
  obtain ⟨hpy,hey,hmy⟩ := hy
  have nz {z : E} (he : z ∈ equilibria q a) (i : Fin 3) : bary q a z i ≠ 0 := by
    intro e
    exact hq i (by rw [← bary_product he.1 (total_ne_zero ha (hq 0) he) i,e]; ring)
  obtain ⟨sx,mx⟩ := equilibrium_barycentric ha (hq 0) hex
  obtain ⟨sy,my⟩ := equilibrium_barycentric ha (hq 0) hey
  have nx := extremum_nonvertex ha (hq 0) hex hpx hmx
  have ny := extremum_nonvertex ha (hq 0) hey hpy hmy
  exact hinj a ha x y _ _ sx mx sy my hex.1 hey.1 (nz hex) (nz hey) nx
    (same_nonvertex_chamber ha hq hex hey nx ny)
    (extremum_on_positiveSheet ha (hq 0) hex (hnd x hex) hpx hmx)
    (extremum_on_positiveSheet ha (hq 0) hey (hnd y hey) hpy hmy)
    ((equilibrium_logRatios ha (hq 0) hex).trans (equilibrium_logRatios ha (hq 0) hey).symm)

end MaxwellCausticExtremum

end
end
