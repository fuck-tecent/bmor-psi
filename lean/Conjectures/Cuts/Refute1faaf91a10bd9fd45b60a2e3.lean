import Mathlib
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum

noncomputable section
namespace PairDistances
open Filter
open scoped Classical Topology IntermediateField

/-
Erdős–Ulam problem, L-erdos-p212, negative answer in the plane.
Question recorded by T. F. Bloom at https://www.erdosproblems.com/212
Statement from Google DeepMind, Formal Conjectures, Erdős Problems 212.
https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/212.lean#L35

Background on the reduction to a fixed number field and distance squares
includes the work of T. Tao and J. Shaffaf. See https://arxiv.org/abs/1501.00159
and the related higher dimensional approach by GPT-6 Astra and Claude Fable 5.2
at https://hexagonmath.org/pdf/2612.00825v3. No uniform Bombieri–Lang
hypothesis is needed here.

Normalize two points to zero and one. Write x and y for a point and its
conjugate in one fixed number field. Choose 60 distinct marked points in
20 triples and a nonzero form of bidegree at most (1,1) through each triple.
The marked line estimate bounds each radical below by 57 times the height
up to a constant. At finite places, even multiplicity follows from the square
condition. If both differences at one mark vanish modulo the prime, the
corresponding form also vanishes there, away from fixed bad places.
The two radicals taken together therefore have twice their sum bounded by
(4 + 60 + 2 * 20) times the sum of heights up to a constant. Since 104 < 114,
the heights stay bounded off these forms, contradicting density.

Arithmetic tools used below come from the community modules
Conjectures.Goldbach.AlpogeResearchOcticThreeSum and its dependencies
AlpogeResearchHeightExceptionCount and OaiDec12B01AbcVariantsLtConstantMul.
See https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/e602eeb0f/lean/Conjectures/Goldbach
and https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
under https://www.apache.org/licenses/LICENSE-2.0. See Pencil for adaptation details.
-/
open scoped ComplexConjugate IntermediateField

private theorem normalize {U : Set ℂ} (hu : Dense U)
    (hd : U.Pairwise fun x y => dist x y ∈ Set.range Rat.cast) :
    ∃ V : Set ℂ, Dense V ∧ 0 ∈ V ∧ 1 ∈ V ∧
      ∀ x ∈ V, ∀ y ∈ V, ∃ q : ℚ, (x - y) * (conj x - conj y) = (q : ℂ) ^ 2 := by
  obtain ⟨a,ha⟩ := hu.nonempty
  obtain ⟨b,hb,hba⟩ := hu.exists_mem_open (isOpen_ne_fun continuous_id (continuous_const (y := a)))
    (show {z : ℂ | id z ≠ a}.Nonempty from ⟨a+1, by simp⟩)
  change b ≠ a at hba
  have hn := sub_ne_zero.mpr hba
  let f : ℂ → ℂ := fun z => (z-a)/(b-a)
  have hf : Function.Surjective f := fun z => ⟨z*(b-a)+a, by simp [f,hn]⟩
  have hc : Continuous f := by unfold f; fun_prop
  refine ⟨Set.range (f ∘ ((↑) : U → ℂ)), hf.denseRange.comp hu.denseRange_val hc,
    ⟨⟨a,ha⟩,by simp [f]⟩, ⟨⟨b,hb⟩,by simp [f,hn]⟩, ?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  obtain ⟨r,hr⟩ : dist (x : ℂ) (y : ℂ) ∈ Set.range Rat.cast := by
    by_cases h : (x : ℂ) = (y : ℂ)
    · exact ⟨0,by simp [h]⟩
    exact hd x.property y.property h
  obtain ⟨s,hs⟩ := hd hb ha hba
  refine ⟨r/s, ?_⟩
  rw [← map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change ((‖f x - f y‖ ^ 2 : ℝ) : ℂ) = _
  rw [show f x - f y = ((x:ℂ) - y) / (b-a) by unfold f; rw [← sub_div]; ring,
      norm_div, ← dist_eq_norm, ← dist_eq_norm, ← hr, ← hs]
  push_cast
  ring

private theorem traces {V : Set ℂ} (h0 : (0 : ℂ) ∈ V) (h1 : (1 : ℂ) ∈ V)
    (hd : ∀ x ∈ V, ∀ y ∈ V, ∃ q : ℚ, (x-y) * (conj x - conj y) = (q : ℂ)^2)
    {x : ℂ} (hx : x ∈ V) :
    ∃ r s : ℚ, x + conj x = r ∧ x * conj x = s := by
  obtain ⟨p,hp⟩ := hd x hx 0 h0
  obtain ⟨q,hq⟩ := hd x hx 1 h1
  simp only [map_zero, sub_zero, map_one] at hp hq
  refine ⟨p^2+1-q^2,p^2,?_,by simpa using hp⟩
  push_cast
  linear_combination hp - hq

private theorem coordinates {V : Set ℂ} (hv : Dense V)
    (h0 : (0 : ℂ) ∈ V) (h1 : (1 : ℂ) ∈ V)
    (hd : ∀ x ∈ V, ∀ y ∈ V, ∃ q : ℚ, (x-y) * (conj x - conj y) = (q : ℂ)^2) :
    ∃ E : IntermediateField ℚ ℂ, NumberField E ∧
      ∀ x ∈ V, x ∈ E ∧ conj x ∈ E := by
  obtain ⟨z,hz,hne⟩ := hv.exists_mem_open
    (U := {z : ℂ | conj z ≠ z})
    (isOpen_ne_fun (by fun_prop) continuous_id)
    ⟨Complex.I, by simp [Complex.conj_I, neg_eq_self]⟩
  change conj z ≠ z at hne
  obtain ⟨p,q,hp,hq⟩ := traces h0 h1 hd hz
  have hza : IsAlgebraic ℚ z := by
    refine ⟨Polynomial.X^2 - Polynomial.C p * Polynomial.X + Polynomial.C q, ?_, ?_⟩
    · intro h
      have := congrArg (fun f : Polynomial ℚ => f.coeff 2) h
      simp [Polynomial.coeff_X_pow] at this
    · simp
      linear_combination z * hp - hq
  let E := ℚ⟮z⟯
  let _ : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hza.isIntegral
  have hrat (a : ℚ) : (a : ℂ) ∈ E := by simp
  have hzE : z ∈ E := IntermediateField.mem_adjoin_simple_self ℚ z
  have hczE : conj z ∈ E := by
    rw [show conj z = (p:ℂ) - z by linear_combination hp]
    exact E.sub_mem (hrat p) hzE
  refine ⟨E, NumberField.mk, ?_⟩
  intro x hx
  obtain ⟨r,s,hr,hs⟩ := traces h0 h1 hd hx
  obtain ⟨t,ht⟩ := hd x hx z hz
  have hxE : x ∈ E := by
    have he : x = ((s:ℂ) + q - (t:ℂ)^2 - r*z)/(conj z - z) := by
      apply (eq_div_iff (sub_ne_zero.mpr hne)).2
      linear_combination hs + hq - ht - z * hr
    rw [he]
    exact E.div_mem (E.sub_mem (E.sub_mem (E.add_mem (hrat s) (hrat q))
      (E.pow_mem (hrat t) (2 : ℕ))) (E.mul_mem (hrat r) hzE)) (E.sub_mem hczE hzE)
  refine ⟨hxE, ?_⟩
  rw [show conj x = (r:ℂ) - x by linear_combination hr]
  exact E.sub_mem (hrat r) hxE

private def form {E : Type} [Field E] (a : Fin 4 → E) (x y : E) :=
  (a 0*x + a 1)*y + (a 2*x + a 3)

private theorem through {E : Type} [Field E] (x y : Fin 3 → E)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ a : Fin 4 → E, (∀ i, form a (x i) (y i) = 0) ∧ form a (x 1) (y 0) ≠ 0 := by
  let s := (x 2 - x 1) * (y 2 - y 0)
  let t := (x 2 - x 0) * (y 2 - y 1)
  let a : Fin 4 → E :=
    ![s-t, t*x 1-s*x 0, t*y 0-s*y 1, s*x 0*y 1-t*x 1*y 0]
  have e (u v : E) : form a u v =
      s*(u-x 0)*(v-y 1) - t*(u-x 1)*(v-y 0) := by
    simp [form,a]
    ring
  refine ⟨a,fun i => ?_, ?_⟩
  · rw [e]
    fin_cases i <;> simp [s,t]
    ring
  · simp only [e, sub_self, mul_zero, sub_zero, s]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
       (sub_ne_zero.mpr (hx.ne (by decide))) (sub_ne_zero.mpr (hy.ne (by decide))))
       (sub_ne_zero.mpr (hx.ne (by decide)))) (sub_ne_zero.mpr (hy.ne (by decide)))

private theorem dense_form (a : Fin 4 → ℂ) {u v : ℂ} (h : form a u v ≠ 0) :
    Dense {z : ℂ | form a z (conj z) ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨z,hz⟩
  by_contra hh
  have hE : (fun x : ℂ => form a x (conj x)) =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [ho.mem_nhds hz] with x hx
    by_contra ne
    exact hh ⟨x,hx,ne⟩
  have ha : AnalyticOnNhd ℝ (fun x : ℂ => form a x (conj x)) Set.univ := by
    have hc : AnalyticOnNhd ℝ (fun x : ℂ => conj x) Set.univ :=
      Complex.conjCLE.toContinuousLinearMap.analyticOnNhd _
    exact ((((analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const).mul hc).add
      ((analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const))
  have eq := ha.eq_of_eventuallyEq analyticOnNhd_const hE
  have e₀ := congrFun eq 0
  have e₁ := congrFun eq 1
  have e₂ := congrFun eq (-1)
  have e₃ := congrFun eq Complex.I
  simp only [form,map_zero,map_one,map_neg,Complex.conj_I] at e₀ e₁ e₂ e₃
  have d : a 3 = 0 := by simpa using e₀
  have s : a 0 = 0 := by linear_combination e₁/2 + e₂/2 - d
  have t : a 2 - a 1 = 0 := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [s,d] at e₃
    linear_combination e₃
  apply h
  unfold form
  rw [s,d]
  rw [s,d] at e₁
  linear_combination (u+v)/2 * e₁ + (u-v)/2 * t

private abbrev Rows := Fin 20
private abbrev Ix := Rows × Fin 3

private theorem large {V : Set ℂ} (hv : Dense V) (T : ℝ)
    (f : Rows → Fin 4 → ℂ) (hn : ∀ j, ∃ u v, form (f j) u v ≠ 0) :
    ∃ x ∈ V, T < ‖x‖ ∧ ∀ j, form (f j) x (conj x) ≠ 0 := by
  let W := fun j => {z : ℂ | form (f j) z (conj z) ≠ 0}
  have ho : ∀ j, IsOpen (W j) := by
    intro j
    exact isOpen_ne_fun (by unfold form; fun_prop) continuous_const
  have he : ∀ j, Dense (W j) := by
    intro j
    obtain ⟨u,v,ne⟩ := hn j
    exact dense_form (f j) ne
  have hT : IsOpen {z : ℂ | T < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hT' : {z : ℂ | T < ‖z‖}.Nonempty := by
    refine ⟨((|T|+1:ℝ) : ℂ),?_⟩
    change T < ‖((|T|+1:ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith [le_abs_self T]
  have hi := dense_iff_inter_open.mp (dense_iInter_of_isOpen ho he) _ hT hT'
  obtain ⟨x,hx,hx',hw⟩ := hv.exists_mem_open (hT.inter (isOpen_iInter_of_finite ho)) hi
  exact ⟨x,hx,hx',Set.mem_iInter.mp hw⟩

private theorem reduction
    (HB : ∀ (E : IntermediateField ℚ ℂ) [NumberField E]
       (a b : Ix → E) (f : Rows → Fin 4 → E),
       Function.Injective a → Function.Injective b →
       (∀ j i, form (f j) (a (j,i)) (b (j,i)) = 0) →
       ∃ T : ℝ, ∀ x y : E,
         (∀ j, form (f j) x y ≠ 0) →
         (∀ i, (x - a i)*(y - b i) ≠ 0) →
         (∀ i, ∃ q : E, (x - a i)*(y - b i) = q^2) → ‖(x:ℂ)‖ ≤ T)
    {U : Set ℂ} (hu : Dense U)
    (hd : U.Pairwise fun x y => dist x y ∈ Set.range Rat.cast) : False := by
  obtain ⟨V,hv,h0,h1,hs⟩ := normalize hu hd
  obtain ⟨E,hE,hc⟩ := coordinates hv h0 h1 hs
  let r : Ix → V := fun i => Set.Infinite.natEmbedding V hv.infinite ((Fintype.equivFin Ix i).val)
  have ir : Function.Injective r := (Set.Infinite.natEmbedding V hv.infinite).injective.comp
    (Fin.val_injective.comp (Fintype.equivFin Ix).injective)
  let a : Ix → E := fun i => ⟨r i, (hc _ (r i).property).1⟩
  let b : Ix → E := fun i => ⟨conj (r i : ℂ),(hc _ (r i).property).2⟩
  have ia : Function.Injective a := fun i k h => ir (Subtype.ext (congrArg (fun u : E => (u:ℂ)) h))
  have ib : Function.Injective b := fun i k h =>
    ir (Subtype.ext ((starRingEnd ℂ).injective (congrArg (fun u : E => (u:ℂ)) h)))
  have triples (j : Rows) := through (fun i => a (j,i)) (fun i => b (j,i))
    (fun i k h => (Prod.mk.inj (ia h)).2) (fun i k h => (Prod.mk.inj (ib h)).2)
  choose f hf hn using triples
  obtain ⟨T,hT⟩ := HB E a b f ia ib hf
  let F : Rows → Fin 4 → ℂ := fun j i => f j i
  have cast (j) (u v : E) : form (F j) u v = ((form (f j) u v : E) : ℂ) := by
    simp [F,form]
  have hF (j : Rows) : ∃ u v, form (F j) u v ≠ 0 := by
    refine ⟨a (j,1), b (j,0), ?_⟩
    rw [cast]
    simpa using hn j
  obtain ⟨z,hz,big,nz⟩ := large hv T F hF
  let x : E := ⟨z,(hc z hz).1⟩
  let y : E := ⟨conj z,(hc z hz).2⟩
  apply big.not_ge
  have he (j : Rows) : form (f j) x y ≠ 0 := by
    intro hz'
    apply nz j
    change form (F j) x y = 0
    rw [cast,hz']
    simp
  refine hT x y he ?_ (fun i => ?_)
  · rintro ⟨j,i⟩
    have dx : x ≠ a (j,i) := by
      intro hx'
      have hy' : y = b (j,i) := Subtype.ext
        (congrArg (starRingEnd ℂ) (congrArg (fun u : E => (u:ℂ)) hx'))
      exact he j (by rw [hx',hy']; exact hf j i)
    have dy : y ≠ b (j,i) := fun eq => dx (Subtype.ext
      ((starRingEnd ℂ).injective (congrArg (fun u : E => (u:ℂ)) eq)))
    exact mul_ne_zero (sub_ne_zero.mpr dx) (sub_ne_zero.mpr dy)
  · obtain ⟨q,hq⟩ := hs z hz (r i) (r i).property
    refine ⟨(q : E), Subtype.ext ?_⟩
    simpa [a,b,x,y] using hq

private def rays {F : Type} [Field F] (a : Ix → F) (x : F) : Option Ix → F :=
  fun o => o.elim 1 (fun i => x - a i)

namespace Pencil
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.Four

/- This section adapts the curve estimate to a separate family of marked functions.
Source under Apache License 2.0, see LICENSE in the repository.
OpenAI math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1
OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.CurveEstimate
via Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part063CurveEstimate
in CGandGameEngineLearner/goldbach-proofs at e602eeb0f.
Changes include the namespace and specialization to a marked rational line.
-/

section
open scoped Topology in
private theorem shrink {m c d e : ℝ} (h : m < c * (d - e)) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ m < c * (α * d - e) := by
  have cont : Continuous (fun α : ℝ => c * (α * d - e)) := by fun_prop
  have H : ∀ᶠ α : ℝ in 𝓝[<] 1, m < c * (α * d - e) :=
    cont.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by simpa))
  obtain ⟨α, ha, h0, h1⟩ := (H.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one))).exists
  exact ⟨α, h0, h1, ha⟩

private theorem triple_form (H : Triple) {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {u : ℝ} (hu : 0 < u) :
    ∃ B : ℝ, ∀ (E : Four.Num) [NumberField E] (t : Fin 3 → K),
      (∀ i, t i ∈ E) → (∀ i, t i ≠ 0) → ∑ i, t i = 0 →
      α * hgt t ≤ rad E t + B * cost u E := by
  obtain ⟨C, hC⟩ := H α⁻¹ ((one_lt_inv₀ h0).mpr h1) u hu
  refine ⟨α * C, ?_⟩
  intro E _ t hmem ht hs
  apply (mul_le_mul_of_nonneg_left (hC E t hmem ht hs) h0.le).trans
  rw [mul_add, mul_inv_cancel_left₀ h0.ne', mul_assoc]

variable {F ι κ : Type} [Field F] [Algebra K F] [IsCurve F]
variable [Finite ι] [Finite κ] [Nonempty ι] [Nonempty κ]

/-- Use strict degree comparison on a real linear combination of divisors. -/
private theorem compareDiv [HeightMachine] (x : ι → F) (t : Fin 3 → F)
    (hx : ∀ i, x i ≠ 0) (ht : ∀ i, t i ≠ 0)
    (V : Divisor F) {c : ℝ} (hc : 0 < c)
    (h : (deg (lineDiv x) : ℝ) < c * (deg (lineDiv t) - (deg V : ℝ))) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ A, ∀ P : Place F,
      hgt (P.res ∘ x) ≤ c * (α * hgt (P.res ∘ t) - divHt P V) + A := by
  obtain ⟨α, h0, h1, ha⟩ := shrink h
  obtain ⟨B, hB⟩ :=
    divHt_lower ![lineDiv x, lineDiv t, V] ![-1, c * α, -c] (by
      simp [Fin.sum_univ_three]
      linear_combination ha)
  obtain ⟨X, hX⟩ := divHt_lineDiv x hx
  obtain ⟨T, hT⟩ := divHt_lineDiv t ht
  refine ⟨α, h0, h1, X + c * α * T - B, fun P => ?_⟩
  have hb := hB P
  simp [Fin.sum_univ_three] at hb
  simp only [Function.comp_def]
  linear_combination hb + (abs_le.mp (hX P)).1 + c * α * (abs_le.mp (hT P)).2

private theorem curve_eventually [FunctionFieldTheory] [HeightMachine] (H : Triple)
    (x : ι → F) (hx : ∀ i, x i ≠ 0)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (z : κ → F) (hz : ∀ i, z i ≠ 0)
    {c : ℝ} (hc : 0 < c)
    (h : (deg (lineDiv x) : ℝ) < c * (2 * (genus F : ℝ) - 2 + (marks z).ncard))
    {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, ∀ᶠ P : Place F in cofinite, ∀ (E : Four.Num) [NumberField E],
      (∀ i, P.res (x i) ∈ E) → (∀ i, P.res (z i) ∈ E) →
      hgt (P.res ∘ x) ≤ c * rad E (P.res ∘ z) + C * cost u E := by
  classical
  obtain ⟨t, V, ht, hs, hV, hm, hd⟩ := exists_marked_triple z
  obtain ⟨α, h0, h1, A, hA⟩ :=
    compareDiv x t hx ht V hc (h.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hc.le))
  obtain ⟨B, hB⟩ := triple_form H h0 h1 (half_pos hu)
  obtain ⟨s, D, hD⟩ := rad_compare t z ht hz V hV hm

  obtain ⟨k, _, hk⟩ := HeightMachine.res_mem _ hgen (s ∪ Finset.univ.image t)
  obtain ⟨M, hM⟩ := bound_sup_cost k hu
  refine ⟨|A + c * D| + c * |B| * M, ?_⟩
  have et : ∀ᶠ P : Place F in cofinite, ∀ i, P.res (t i) ≠ 0 :=
    eventually_all.mpr fun i => eventually_res_ne_zero (ht i)
  have ez : ∀ᶠ P : Place F in cofinite, ∀ i, P.res (z i) ≠ 0 :=
    eventually_all.mpr fun i => eventually_res_ne_zero (hz i)
  filter_upwards [hD, hk, et, ez] with P hDP hmem htP hzP
  intro E _ hEx hEz
  let L := E ⊔ k
  let : NumberField L := {}
  have hEL : E ≤ L := le_sup_left
  specialize hmem L le_sup_right (by rintro _ ⟨i,rfl⟩; exact hEL (hEx i))

  specialize hB L (P.res ∘ t)
    (fun i => hmem _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem t (Finset.mem_univ i)))) htP
    (by
      simp only [Function.comp_apply]
      rw [← P.res_sum (fun i _ => P.reg_of_res_ne (htP i)), hs, P.res_zero])
  have count : rad L (P.res ∘ t) ≤ rad E (P.res ∘ z) + divHt P V + D :=
    (hDP L (fun _ h => hmem _ (Finset.mem_union_left _ h))).trans
      (add_le_add_left (add_le_add_left (rad_anti hEL hEz hzP) _) _)
  have term : B * cost (u / 2) L ≤ |B| * (M * cost u E) :=
    mul_le_mul (le_abs_self _) (hM E) (cost_pos _ _).le (abs_nonneg _)
  have slack := (le_abs_self (A + c * D)).trans
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_cost E hu.le))
  linear_combination hA P + c * (hB + count + term) + slack

private theorem curve_estimate [FunctionFieldTheory] [HeightMachine] (H : Triple)
    (x : ι → F) (hx : ∀ i, x i ≠ 0)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (z : κ → F) (hz : ∀ i, z i ≠ 0)
    {c : ℝ} (hc : 0 < c)
    (h : (deg (lineDiv x) : ℝ) < c * (2 * (genus F : ℝ) - 2 + (marks z).ncard))
    {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, ∀ (P : Place F) (E : Four.Num) [NumberField E],
      (∀ i, P.res (x i) ∈ E) → (∀ i, P.res (z i) ∈ E) →
      hgt (P.res ∘ x) ≤ c * rad E (P.res ∘ z) + C * cost u E := by
  obtain ⟨A, hA⟩ := curve_eventually H x hx hgen z hz hc h hu
  obtain ⟨B, hB⟩ := ((eventually_cofinite.mp hA).image (fun P => hgt (P.res ∘ x))).bddAbove
  refine ⟨max A |B|, ?_⟩
  intro P E _ hEx hEz
  by_cases hp : hgt (P.res ∘ x) ≤ c * rad E (P.res ∘ z) + A * cost u E
  · exact hp.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (cost_pos _ _).le) _)
  have hb : hgt (P.res ∘ x) ≤ B := hB ⟨P, fun hh => hp (hh E hEx hEz), rfl⟩
  calc
    _ ≤ |B| := hb.trans (le_abs_self _)
    _ ≤ |B| * cost u E := le_mul_of_one_le_right (abs_nonneg _) (one_le_cost E hu.le)
    _ ≤ max A |B| * cost u E :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (cost_pos _ _).le
    _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hc.le (rad_nonneg _ _))
end

section
variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [FunctionFieldTheory]

private theorem fiber {t : F} (ht : Nonconstant t) (a : K) :
    ∃ P : Place F, P.Reg t ∧ P.res t = a ∧ 0 < P.ord (t - algebraMap K F a) := by
  obtain ⟨P,h⟩ := (ht.sub_algebraMap a).exists_zero
  have v : P.Van (t - algebraMap K F a) := .inr h
  exact ⟨P, by simpa using P.reg_add (P.reg_of_van v) (P.reg_algebraMap a),
    P.res_eq_of_van_sub v, h⟩

private theorem count_marks {t : F} (ht : Nonconstant t) (a : Ix → K)
    (ha : Function.Injective a) :
    60 ≤ (marks (rays (fun i => algebraMap K F (a i)) t)).ncard := by
  choose P _ hP vP using fun i => fiber ht (a i)
  have hinj : Function.Injective P := by
    intro i j h
    exact ha ((hP i).symm.trans (h ▸ hP j))
  let z := rays (fun i => algebraMap K F (a i)) t
  have hm : Set.range P ⊆ marks z := by
    rintro _ ⟨i,rfl⟩
    refine ⟨some i, none, ?_⟩
    change (P i).ord (t - algebraMap K F (a i)) ≠ (P i).ord 1
    rw [Place.ord_one]
    exact (vP i).ne'
  have h := Set.ncard_le_ncard hm (marks_finite _)
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card] at h
  simpa [Ix,Rows] using h

private theorem low_line {t : F} (ht : Nonconstant t)
    (gen : K⟮t⟯ = ⊤) (E : Four.Num) [NumberField E]
    (a : Ix → E) (ha : Function.Injective a) :
    ∃ C : ℝ, ∀ x : E, 57 * OAI.NumberTheory.Transcendence.Arith.height x ≤
      radical (rays a x) + C := by
  let A : Ix → K := fun i => a i
  let X : Fin 2 → F := ![t,1]
  let Z : Option Ix → F := rays (fun i => algebraMap K F (A i)) t
  have ia : Function.Injective A := fun _ _ h => ha (Subtype.ext h)
  have hx : ∀ i, X i ≠ 0 := by
    intro i
    fin_cases i
    · exact ht.ne_zero
    · exact one_ne_zero
  have hz : ∀ i, Z i ≠ 0 := by
    rintro (_ | i)
    · exact one_ne_zero
    · exact (ht.sub_algebraMap (A i)).ne_zero
  have hg : IntermediateField.adjoin K (Set.range X) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply IntermediateField.adjoin.mono
    exact Set.singleton_subset_iff.mpr ⟨0,rfl⟩
  have hd : deg (lineDiv X) ≤ 1 := by
    have hd' : lineDiv X ≤ poles t := by
      rw [lineDiv_le_iff]
      intro i
      fin_cases i
      · exact (poles_le_iff (poles_nonneg t)).mp le_rfl
      · change -divs (1 : F) ≤ poles t
        simpa using poles_nonneg t
    simpa only [deg_poles, (fdeg_eq_one_iff ht).mpr gen, Nat.cast_one] using deg_mono hd'
  have hm : 60 ≤ (marks Z).ncard := count_marks ht A ia
  have hm' : (60 : ℝ) ≤ (marks Z).ncard := by exact_mod_cast hm
  have hd' : (deg (lineDiv X) : ℝ) ≤ 1 := by exact_mod_cast hd
  have tr : Triple := triple (absoluteTriple_of_computableExceptionalDegree
    (computableExceptionalDegree_of_forms LinearForms.uniformFormsBound (n := 2) le_rfl))
  have := heightMachine
  obtain ⟨C,H⟩ := curve_estimate tr X hx hg Z hz (by norm_num : (0:ℝ) < 1/57)
    (by linarith [(Nat.cast_nonneg (genus F) : (0:ℝ) ≤ _)]) (by norm_num : (0:ℝ) < 1)
  refine ⟨57 * (C * cost 1 E), ?_⟩
  intro x
  obtain ⟨P,reg,he,_⟩ := fiber ht (x:K)
  have eX : P.res ∘ X = ![(x:K),1] := by
    funext i
    fin_cases i <;> simp [X,he]
  have eZ (i : Option Ix) : P.res (Z i) = ((rays a x i : E) : K) := by
    cases i with
    | none => exact P.res_one
    | some i =>
      change P.res (t - algebraMap K F (A i)) = (x:K) - A i
      rw [P.res_sub reg (P.reg_algebraMap _), he, P.res_algebraMap]
  have hXe : ∀ i, P.res (X i) ∈ E := by
    intro i
    change (P.res ∘ X) i ∈ E
    rw [eX]
    fin_cases i <;> simp
  have hZe : ∀ i, (P.res ∘ Z) i ∈ E := by
    intro i
    rw [Function.comp_apply, eZ]
    exact (rays a x i).property
  have eH : hgt (P.res ∘ X) = OAI.NumberTheory.Transcendence.Arith.height x := by
    have eq : ![(x:K),1] = fun i => E.val (![x,1] i) := by
      funext i
      fin_cases i <;> simp
    rw [eX, eq, hgt, OAI.NumberTheory.Transcendence.Arith.projectiveHeight_map,
      OAI.NumberTheory.ABC.projectiveHeight_pair, div_one]
  have eR : rad E (P.res ∘ Z) = radical (rays a x) := by
    rw [rad_eq hZe]
    congr 1
    exact funext (fun i => Subtype.ext (eZ i))
  have hi := H P E hXe hZe
  rw [eH,eR] at hi
  linarith

end

private theorem lower (E : Four.Num) [NumberField E] (a : Ix → E) (ha : Function.Injective a) :
    ∃ C : ℝ, ∀ x : E, 57 * OAI.NumberTheory.Transcendence.Arith.height x ≤
      radical (rays a x) + C := by
  have h : Nonconstant (RatFunc.X : RatFunc K) :=
    nonconstant_iff_transcendental.mpr RatFunc.transcendental_X
  let _ : IsCurve (RatFunc K) := ⟨RatFunc.X,h,by
    rw [RatFunc.adjoin_X]
    exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; decide)⟩
  have := functionFieldTheory
  exact low_line h RatFunc.adjoin_X E a ha

end Pencil

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory
open Real

section Costs
variable {E : Type} [Field E] [NumberField E]

private def hi (v : Place E) (x : E) : ℝ := log (max (v.abv x) 1)
private def lo (v : Place E) (x : E) : ℝ := hi v x - log (v.abv x)

private theorem hi_nn (v : Place E) (x : E) : 0 ≤ hi v x :=
  log_nonneg (le_max_right _ _)

private theorem lo_nn (v : Place E) (x : E) : 0 ≤ lo v x := by
  unfold lo hi
  by_cases hx : x = 0
  · simp [hx]
  exact sub_nonneg.mpr (log_le_log (v.abv.pos hx) (le_max_left _ _))

private theorem hi_mean (x : E) :
    Gauge.HasMean (fun v : Place E => hi v x) (height x) := by
  simpa only [hi,map_one,div_one] using ABC.hasMean_height_div x 1

private theorem lo_mean (x : E) :
    Gauge.HasMean (fun v : Place E => lo v x) (height x) := by
  have h := (hi_mean x).sub (Gauge.hasMean_log x)
  rw [sub_zero] at h
  exact h

private theorem rad_mean {ι : Type} [Finite ι] (a : ι → E) (ha : ∀ i, a i ≠ 0) :
    Gauge.HasMean (localRad a) (radical a) := by
  rw [radical_eq_mean]
  exact ⟨localRad_fin ha, rfl⟩

private theorem arch_bound (x : E) (v : Place E) :
    v.abv x ≤ exp (Module.finrank ℚ E * height x) :=
  ABC.abv_le_height v x

variable (v : FinPlace E)

private theorem lower_step {x : E} (hx : 1 < v.abv x) :
    step v.place ≤ log (v.abv x) := by
  rw [step_eq_log]
  exact log_le_log (lt_trans zero_lt_one v.one_lt_step) (ABC.step_le_abv v hx)

private theorem pay_hi {x : E} (hx : 1 < v.abv x) : step v.place ≤ hi v.place x :=
  (lower_step v hx).trans (log_le_log (by linarith : 0 < v.abv x) (le_max_left _ _))

private theorem pay_lo {x : E} (hx : x ≠ 0) (h : v.abv x < 1) :
    step v.place ≤ lo v.place x := by
  have h' : 1 < v.abv x⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ (v.abv.pos hx)).mpr h
  have hh := lower_step v h'
  rw [map_inv₀,log_inv] at hh
  change _ ≤ hi v.place x - log (v.abv x)
  linarith only [hh, hi_nn v.place x]

private theorem pay_double {x y : E} (hx : x ≠ 0) (h : v.abv x < 1)
    (hy : v.abv y = 1) (hs : ∃ q : E, x*y = q^2) :
    2 * step v.place ≤ lo v.place x := by
  obtain ⟨q,hq⟩ := hs
  have e : v.abv x = v.abv q ^ 2 := by
    simpa only [map_mul,hy,mul_one,map_pow] using congrArg v.abv hq
  have hq0 : q ≠ 0 := by
    intro he
    apply (v.abv.pos hx).ne'
    simp [e,he]
  have hn : v.abv q < 1 := by nlinarith [v.abv.nonneg q]
  have hh := pay_lo v hq0 hn
  change _ ≤ log (max (v.abv q) 1) - log (v.abv q) at hh
  rw [max_eq_right hn.le,log_one,zero_sub] at hh
  change _ ≤ log (max (v.abv x) 1) - log (v.abv x)
  rw [max_eq_right h.le, log_one, e,log_pow]
  norm_num
  linarith

private theorem small_form {f : Fin 4 → E} {x y a b : E}
    (hf : ∀ i, v.abv (f i) ≤ 1) (hx : v.abv x ≤ 1) (hb : v.abv b ≤ 1)
    (hp : v.abv (x-a) < 1) (hq : v.abv (y-b) < 1) (he : form f a b = 0) :
    v.abv (form f x y) < 1 := by
  have H (i j : Fin 4) {t : E} (ht : v.abv t ≤ 1) :
      v.abv (f i*t + f j) ≤ 1 := by
    refine (v.isNonarchimedean _ _).trans (max_le ?_ (hf j))
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) (hf i)).trans ht
  have hM {r s : E} (hr : v.abv r ≤ 1) (hs : v.abv s < 1) : v.abv (r*s) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (v.abv.nonneg _) hr) hs
  rw [show form f x y = (f 0*x+f 1)*(y-b) + (f 0*b+f 2)*(x-a) by
    unfold form at he ⊢
    linear_combination he]
  exact (v.isNonarchimedean _ _).trans_lt
    (max_lt (hM (H 0 1 hx) hq) (hM (H 0 2 hb) hp))

private theorem one_side (a b : Ix → E) (x y : E)
    (ha : ∀ i, v.abv (a i) ≤ 1) (hb : ∀ i, v.abv (b i) ≤ 1)
    (hx : v.abv x ≤ 1) (hy : v.abv y ≤ 1)
    (hn : ∀ i, x - a i ≠ 0)
    (hs : ∀ i, ∃ q : E, (x-a i)*(y-b i)=q^2)
    (hd : ∀ i, ¬ (v.abv (x-a i) < 1 ∧ v.abv (y-b i) < 1)) :
    2 * localRad (rays a x) v.place ≤ ∑ i, lo v.place (x-a i) := by
  have h1 {u w : E} (hu : v.abv u ≤ 1) (hw : v.abv w ≤ 1) :
      v.abv (u-w) ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (v.isNonarchimedean _ _).trans (max_le hu (by simpa using hw))
  by_cases h : ∃ i, v.abv (x-a i) < 1
  · obtain ⟨i,hi⟩ := h
    have he := le_antisymm (h1 hy (hb i)) (not_lt.mp fun hj => hd i ⟨hi,hj⟩)
    exact (mul_le_mul_of_nonneg_left (localRad_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
      ((pay_double v (hn i) hi he (hs i)).trans
        (Finset.single_le_sum (f := fun j => lo v.place (x-a j))
          (fun _ _ => lo_nn _ _) (Finset.mem_univ i)))
  have he : ∀ i, v.place.abv (rays a x i) = 1 := by
    rintro (_ | i)
    · exact map_one _
    · exact le_antisymm (h1 hx (ha i)) (not_lt.mp fun hi => h ⟨i,hi⟩)
  rw [localRad_eq_zero (fun i j => (he i).trans (he j).symm), mul_zero]
  exact Finset.sum_nonneg fun _ _ => lo_nn _ _

private def overhead (w : E → ℝ) (a b : Ix → E) (f : Rows → Fin 4 → E) :=
  (∑ i, w (a i)) + (∑ i, w (b i)) + ∑ j, ∑ k, w (f j k)

private theorem eval_local (w : Place E) (a b : Ix → E) (f : Rows → Fin 4 → E)
    (x y : E) (hf : ∀ j i, form (f j) (a (j,i)) (b (j,i)) = 0)
    (hn : ∀ j, form (f j) x y ≠ 0)
    (ha : ∀ i, x-a i ≠ 0) (hb : ∀ i, y-b i ≠ 0)
    (hs : ∀ i, ∃ q : E, (x-a i)*(y-b i) = q^2) :
    2 * (localRad (rays a x) w + localRad (rays b y) w) ≤
      4 * (hi w x + hi w y + overhead (hi w) a b f) +
      (∑ i, lo w (x-a i)) + (∑ i, lo w (y-b i)) + 2 * ∑ j, lo w (form (f j) x y) := by
  have sH {ι : Type} [Fintype ι] (p : ι → E) :
      0 ≤ ∑ i, hi w (p i) := Finset.sum_nonneg fun _ _ => hi_nn _ _
  have sL {ι : Type} [Fintype ι] (p : ι → E) :
      0 ≤ ∑ i, lo w (p i) := Finset.sum_nonneg fun _ _ => lo_nn _ _
  have lowX := sL (fun i => x-a i)
  have lowY := sL (fun i => y-b i)
  have lowF := sL (fun j => form (f j) x y)
  have highF : 0 ≤ ∑ j, ∑ k, hi w (f j k) := Finset.sum_nonneg fun j _ => sH (f j)
  have high : 0 ≤ hi w x + hi w y + overhead (hi w) a b f := by
    unfold overhead
    linarith only [sH a, sH b, highF, hi_nn w x, hi_nn w y]
  have hR := localRad_le (rays a x) w
  have hT := localRad_le (rays b y) w
  by_cases heavy : step w ≤ hi w x + hi w y + overhead (hi w) a b f
  · linarith only [heavy, hR, hT, lowX, lowY, lowF]
  cases w with
  | inf z =>
    rw [localRad_inf,localRad_inf]
    linarith only [high, lowX, lowY, lowF]
  | fin p =>
    have allInt (r : E) (he : hi (Place.fin p) r ≤ hi (Place.fin p) x + hi (Place.fin p) y +
        overhead (hi (Place.fin p)) a b f) : p.abv r ≤ 1 := by
      exact le_of_not_gt fun h => heavy ((pay_hi p h).trans he)
    have ax : p.abv x ≤ 1 := by
      apply allInt
      unfold overhead
      linarith only [sH a, sH b, highF, hi_nn (Place.fin p) y]
    have by' : p.abv y ≤ 1 := by
      apply allInt
      unfold overhead
      linarith only [sH a, sH b, highF, hi_nn (Place.fin p) x]
    have hix := hi_nn (Place.fin p) x
    have hiy := hi_nn (Place.fin p) y
    have ha' (i : Ix) : p.abv (a i) ≤ 1 := by
      apply allInt
      have h := Finset.single_le_sum (f := fun k => hi (Place.fin p) (a k))
        (fun _ _ => hi_nn _ _) (Finset.mem_univ i)
      unfold overhead
      linarith only [h,hix,hiy,sH b,highF]
    have hb' (i : Ix) : p.abv (b i) ≤ 1 := by
      apply allInt
      have h := Finset.single_le_sum (f := fun k => hi (Place.fin p) (b k))
        (fun _ _ => hi_nn _ _) (Finset.mem_univ i)
      unfold overhead
      linarith only [h,hix,hiy,sH a,highF]
    by_cases joint : ∃ i, p.abv (x-a i) < 1 ∧ p.abv (y-b i) < 1
    · obtain ⟨⟨j,i⟩,u,t⟩ := joint
      have hfj (k : Fin 4) : p.abv (f j k) ≤ 1 := by
        apply allInt
        have h := Finset.single_le_sum (f := fun l => hi (Place.fin p) (f j l))
          (fun _ _ => hi_nn _ _) (Finset.mem_univ k)
        have h' := Finset.single_le_sum (f := fun l => ∑ r, hi (Place.fin p) (f l r))
          (fun l _ => sH (f l)) (Finset.mem_univ j)
        unfold overhead
        linarith only [h,h',sH a,sH b,hix,hiy]
      have e := small_form p hfj ax (hb' (j,i)) u t (hf j i)
      have payX := (pay_lo p (ha _) u).trans
        (Finset.single_le_sum (f := fun k => lo (Place.fin p) (x-a k))
          (fun _ _ => lo_nn _ _) (Finset.mem_univ (j,i)))
      have payY := (pay_lo p (hb _) t).trans
        (Finset.single_le_sum (f := fun k => lo (Place.fin p) (y-b k))
          (fun _ _ => lo_nn _ _) (Finset.mem_univ (j,i)))
      have payF := (pay_lo p (hn j) e).trans
        (Finset.single_le_sum (f := fun k => lo (Place.fin p) (form (f k) x y))
          (fun _ _ => lo_nn _ _) (Finset.mem_univ j))
      linarith only [high, hR,hT,payX,payY,payF]
    · have ux := one_side p a b x y ha' hb' ax by' ha hs
        (fun i h => joint ⟨i,h⟩)
      have uy := one_side p b a y x hb' ha' by' ax hb
        (fun i => by rw [mul_comm]; exact hs i) (fun i h => joint ⟨i,h.symm⟩)
      linarith only [high,lowF,ux,uy]

private theorem mean_sum {ι : Type} [Fintype ι] (f : Place E → ι → ℝ) (g : ι → ℝ)
    (h : ∀ i, Gauge.HasMean (fun v => f v i) (g i)) :
    Gauge.HasMean (fun v => ∑ i, f v i) (∑ i, g i) :=
  Gauge.hasMean_sum (f := fun i v => f v i) (m := g) (fun i _ => h i)

private theorem eval_global (a b : Ix → E) (f : Rows → Fin 4 → E)
    (x y : E) (hf : ∀ j i, form (f j) (a (j,i)) (b (j,i)) = 0)
    (hn : ∀ j, form (f j) x y ≠ 0)
    (ha : ∀ i, x-a i ≠ 0) (hb : ∀ i, y-b i ≠ 0)
    (hs : ∀ i, ∃ q : E, (x-a i)*(y-b i) = q^2) :
    2 * (radical (rays a x) + radical (rays b y)) ≤
      4 * (height x + height y + overhead height a b f) +
      (∑ i, height (x-a i)) + (∑ i, height (y-b i)) +
      2 * ∑ j, height (form (f j) x y) := by
  have mx := rad_mean (rays a x) (by rintro (_ | i); exact one_ne_zero; exact ha i)
  have my := rad_mean (rays b y) (by rintro (_ | i); exact one_ne_zero; exact hb i)
  have mh : Gauge.HasMean (fun v : Place E => overhead (hi v) a b f)
      (overhead height a b f) :=
    ((mean_sum (fun v i => hi v (a i)) (fun i => height (a i)) (fun i => hi_mean (a i))).add
      (mean_sum (fun v i => hi v (b i)) (fun i => height (b i)) (fun i => hi_mean (b i)))).add
      (mean_sum (fun v j => ∑ k, hi v (f j k)) (fun j => ∑ k, height (f j k)) (fun j =>
        mean_sum (fun v k => hi v (f j k)) (fun k => height (f j k)) (fun k => hi_mean (f j k))))
  have hA := (((hi_mean x).add (hi_mean y)).add mh).const_mul 4
  have hX := mean_sum (fun v i => lo v (x-a i)) (fun i => height (x-a i)) (fun i => lo_mean _)
  have hY := mean_sum (fun v i => lo v (y-b i)) (fun i => height (y-b i)) (fun i => lo_mean _)
  have hF := (mean_sum (fun v j => lo v (form (f j) x y))
      (fun j => height (form (f j) x y)) (fun j => lo_mean _)).const_mul 2
  exact ((mx.add my).const_mul 2).le (((hA.add hX).add hY).add hF)
    (fun v => eval_local v a b f x y hf hn ha hb hs)

private def price (f : Fin 4 → E) : ℝ :=
  2 * log 2 + affineHeight ![f 0,f 2] + affineHeight ![f 1,f 3]

private theorem price_bound (f : Fin 4 → E) (x y : E) :
    height (form f x y) ≤ height x + height y + price f := by
  let A : Fin 2 → E := ![f 0,f 2]
  let B : Fin 2 → E := ![f 1,f 3]
  let Y : Fin 2 → E := ![y,1]
  let G := fun i => A i*x + B i
  let T := fun i => G i * Y i
  have hm := affineHeight_mul_le (Set.finite_range A)
    (Set.finite_range (fun _ : Fin 2 => x))
  rw [affineHeight_const] at hm
  have hA : affineHeight G ≤ log 2 + (affineHeight A + height x + affineHeight B) :=
    (affineHeight_add_le (Set.finite_range (fun i => A i * x)) (Set.finite_range B)).trans
      (add_le_add_right (add_le_add_left hm _) _)
  have hB : affineHeight T ≤ affineHeight G + height y := by
    have h := affineHeight_mul_le (Set.finite_range G) (Set.finite_range Y)
    rw [affineHeight_of_one (show 1 ∈ Set.range Y from ⟨1,rfl⟩)] at h
    change _ ≤ _ + projectiveHeight ![y,1] at h
    rwa [ABC.projectiveHeight_pair,div_one] at h
  have ht := height_sum_le_joint (Set.finite_range T) Finset.univ
  rw [show (∑ i, T i) = form f x y by simp [Fin.sum_univ_two,T,G,A,B,Y,form]] at ht
  rw [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at ht
  change height (form f x y) ≤ height x + height y +
    (2 * log 2 + affineHeight A + affineHeight B)
  linarith only [ht,hA,hB]

private theorem upper (a b : Ix → E) (f : Rows → Fin 4 → E)
    (hf : ∀ j i, form (f j) (a (j,i)) (b (j,i)) = 0) :
    ∃ C : ℝ, ∀ x y : E, (∀ j, form (f j) x y ≠ 0) →
      (∀ i, (x-a i)*(y-b i) ≠ 0) → (∀ i, ∃ q : E, (x-a i)*(y-b i) = q^2) →
      2 * (radical (rays a x) + radical (rays b y)) ≤ 104 * (height x + height y) + C := by
  refine ⟨4 * overhead height a b f + 120 * log 2 +
    (∑ i, height (a i)) + (∑ i, height (b i)) + 2 * ∑ j, price (f j), ?_⟩
  intro x y hn hne hs
  have ha i := left_ne_zero_of_mul (hne i)
  have hb i := right_ne_zero_of_mul (hne i)
  have sub (t : E) (c : Ix → E) :
      (∑ i, height (t-c i)) ≤ 60 * (log 2 + height t) + ∑ i, height (c i) := by
    calc
      _ ≤ ∑ i, (log 2 + height t + height (c i)) :=
        Finset.sum_le_sum fun i _ => by
          rw [add_assoc]
          exact height_sub_le t (c i)
      _ = _ := by simp [Finset.sum_add_distrib,Ix,Rows,mul_add]
  have pr : (∑ j, height (form (f j) x y)) ≤
      20 * (height x + height y) + ∑ j, price (f j) := by
    calc
      _ ≤ ∑ j, (height x + height y + price (f j)) :=
        Finset.sum_le_sum (fun j _ => price_bound _ _ _)
      _ = _ := by simp [Finset.sum_add_distrib,Rows,mul_add]
  linarith only [sub x a, sub y b, pr, eval_global a b f x y hf hn ha hb hs]

end Costs

private theorem bounded_num (E : Four.Num) [NumberField E]
    (a b : Ix → E) (f : Rows → Fin 4 → E)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hf : ∀ j i, form (f j) (a (j,i)) (b (j,i)) = 0) :
    ∃ T : ℝ, ∀ x y : E, (∀ j, form (f j) x y ≠ 0) →
      (∀ i, (x-a i)*(y-b i) ≠ 0) →
      (∀ i, ∃ q : E, (x-a i)*(y-b i)=q^2) → height x ≤ T := by
  obtain ⟨C,hC⟩ := Pencil.lower E a ha
  obtain ⟨D,hD⟩ := Pencil.lower E b hb
  obtain ⟨B,hB⟩ := upper a b f hf
  refine ⟨(B+2*C+2*D)/10, ?_⟩
  intro x y hn hp hq
  linarith only [hC x,hD y,hB x y hn hp hq,height_nonneg y]

private theorem bounded (E : IntermediateField ℚ ℂ) [NumberField E]
    (a b : Ix → E) (f : Rows → Fin 4 → E)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hf : ∀ j i, form (f j) (a (j,i)) (b (j,i)) = 0) :
    ∃ T : ℝ, ∀ x y : E, (∀ j, form (f j) x y ≠ 0) →
      (∀ i, (x-a i)*(y-b i) ≠ 0) →
      (∀ i, ∃ q : E, (x-a i)*(y-b i)=q^2) → ‖(x:ℂ)‖ ≤ T := by
  let j : E →ₐ[ℚ] Four.K := IsAlgClosed.lift
  let L := j.fieldRange
  let e : E ≃ₐ[ℚ] L := j.equivFieldRange
  let _ : FiniteDimensional ℚ L := Module.Finite.of_surjective e.toLinearMap e.surjective
  let _ : NumberField L := NumberField.mk
  let A := fun i => e (a i)
  let B := fun i => e (b i)
  let F := fun k i => e (f k i)
  have he (k : Rows) (x y : E) :
      form (F k) (e x) (e y) = e (form (f k) x y) := by simp [form,F]
  have hF (k : Rows) (i : Fin 3) : form (F k) (A (k,i)) (B (k,i)) = 0 := by
    unfold A B
    rw [he,hf,map_zero]
  obtain ⟨T,hT⟩ := bounded_num L A B F (e.injective.comp ha) (e.injective.comp hb) hF
  refine ⟨exp (Module.finrank ℚ E * T), ?_⟩
  intro x y hn hp hq
  have hx : height (e x) ≤ T := by
    refine hT (e x) (e y) ?_ ?_ ?_
    · intro k
      rw [he]
      exact map_ne_zero_iff e e.injective |>.mpr (hn k)
    · intro i
      change (e x - e (a i))*(e y - e (b i)) ≠ 0
      rw [← map_sub, ← map_sub, ← map_mul]
      exact map_ne_zero_iff e e.injective |>.mpr (hp i)
    · intro i
      obtain ⟨q,hq⟩ := hq i
      exact ⟨e q, by simpa [A,B] using congrArg e hq⟩
  rw [height_map] at hx
  let w : Place E := .inf (NumberField.InfinitePlace.mk E.val.toRingHom)
  exact (arch_bound x w).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (by positivity)))

end PairDistances

theorem Conjectures.Cuts.Refute1faaf91a10bd9fd45b60a2e3 : ¬ (letI := Classical.propDecidable;
∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast) := by
  rintro ⟨U,hu,hd⟩
  exact PairDistances.reduction PairDistances.bounded hu hd
