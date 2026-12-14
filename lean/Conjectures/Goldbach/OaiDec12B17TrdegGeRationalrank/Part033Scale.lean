import Conjectures.Goldbach.OaiDec12B19Schanuel.Part015Protocol
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part023ShearDiskBound

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.TensorPowers
section

/-!
# Tensor-power bounds for matrix kernels

A tensor-power estimate bounds the price of contracting against a
matrix kernel for a nonarchimedean absolute value. Over a field with
an embedding of ℂ, this recovers the bound from the complex layout
and its tensor-power certificate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat UltrametricAbsoluteValue
open Filter Topology
open scoped Classical Matrix

variable {X Y F : Type} [Field F]

lemma TensorSupplyBound.hom [Finite X] {L : Layout Plane X} {x : X → F}
    {a} (h : TensorSupplyBound L x a) {E : Type} [Field E] {H : Type*}
    [FunLike H F E] [RingHomClass H F E] (f : H) :
    TensorSupplyBound L (f ∘ x) a := by
  obtain ⟨s,hs,hL,p,I,_,z,W,h,rfl,hw⟩ := h
  refine ⟨s,hs,hL,p,I,inferInstance,fun i => f ∘ z i,W,h,by ext; simp,
    fun i => ⟨(hw i).1,?_⟩⟩
  rw [← show f ∘ (W i).tensor F = (W i).tensor E from by ext; simp [Wires.tensor,wire]]
  exact (hw i).2.hom f

lemma TensorSupplyBound.of_short [Finite X] {L : Layout Plane X} {x} {p r} (h : ShortSupply L x p r)
    (hr : 0 ≤ r) {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) :
    TensorSupplyBound L x (p + width s * r) := by
  obtain ⟨I,_,z,c,h,rfl⟩ := h
  choose W hw using h
  refine ⟨s,hs,hL,p,I,inferInstance,z,W,add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (PeriodRelations.TensorCost.width_nonneg s)),rfl,hw⟩
  rcases isEmpty_or_nonempty I with he | hn
  · simpa [bits] using hr
  · exact (bits_le_iff ..).mpr c

namespace NonarchimedeanPrice
variable {t : ℝ} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

section
variable [UltrametricAbsoluteValue F] (P : NonarchimedeanPrice F t)

lemma batch_upper {L : Layout Plane X} {x} {a} (h : TensorSupplyBound L x a) :
    P.ρ L x ≤ 2 ^ a * vectorSupNorm x ^ t := by
  obtain ⟨s,hs,hL,p,I,_,z,W,h,r,hw⟩ := h
  obtain ⟨i,hi⟩ := hs
  let N := Layout.atom i Unit
  let M : Matrix X Unit F := Matrix.of fun i _ => x i
  have b : TensorSupplyBound (L.prod N) (vec M) a :=
    ⟨s,⟨_,hi⟩,(L.supp_prod _).trans (Set.union_subset hL
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hi))),
      p,I,inferInstance,fun j => z j ∘ Prod.fst,W,h,
      by ext; simp [vec,M,r],
      fun j => ⟨(hw j).1,(hw j).2.trans (Layout.res_pull _ (L.local_fst N))⟩⟩
  have bound := P.batch b 1
  rw [show M *ᵥ 1 = x by ext; simp [M,Matrix.mulVec,dotProduct], P.unit, mul_one] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (matrixMaxNorm_nonneg _) (EntrywiseNormBound.col x).le P.tpos.le) (by positivity))

variable {H : Type*} [FunLike H ℂ F] [RingHomClass H ℂ F]

lemma upper_hom {L : Layout Plane X} {x} {a} (h : TP L x a) (f : H) :
    P.ρ L (f ∘ x) ≤ 2 ^ a * vectorSupNorm (f ∘ x) ^ t := by
  let s := insert 0 L.finite_supp.toFinset
  have cs : Continuous (fun ε : ℝ => 2 ^ (a + ε + width s * ε) * vectorSupNorm (f ∘ x) ^ t) := by
    fun_prop (disch := norm_num)
  rw [show a = a + 0 + width s * 0 by ring]
  refine ge_of_tendsto (cs.continuousWithinAt (s := Set.Ioi 0) (x := 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  obtain ⟨n,hn,g⟩ := ((eventually_gt_atTop 0).and (h ε he)).exists
  refine le_of_pow_le_pow_left₀ hn.ne' (by
    have := vectorSupNorm_nonneg (f ∘ x)
    positivity) ?_
  rw [mul_pow, Profile.pow_rpow_comm (vectorSupNorm_nonneg _), ← vectorSupNorm_tpow, ← P.pow,
      ← Real.rpow_mul_natCast (by positivity), add_mul, mul_assoc (width s),
      show tpow (f ∘ x) n = f ∘ tpow x n by ext; simp [tpow]]
  have sup : L.supp ⊆ s := by intro i hi; simp [s,hi]
  exact P.batch_upper ((TensorSupplyBound.of_short g (by positivity) (Finset.insert_nonempty ..)
    ((L.supp_pow n).trans sup)).hom f)

lemma kernel_hom {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y ℂ} {a b : ℝ}
    (h : TP (LX.prod LY) (vec M) a) (f : H) (hop : EntrywiseNormBound (M.map f) b) (y) :
    P.ρ LX (M.map f *ᵥ y) ≤ 2 ^ a * b ^ t * P.ρ LY y :=
  (P.contract ..).trans (mul_le_mul_of_nonneg_right
    ((P.upper_hom h f).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (vectorSupNorm_nonneg _) hop.le P.tpos.le) (by positivity)))
    (P.nonneg ..))

end
variable [UltrametricAbsoluteValue ℂ] (P : NonarchimedeanPrice ℂ t)

lemma upper {L : Layout Plane X} {x} {a : ℝ} (h : TP L x a) :
    P.ρ L x ≤ 2 ^ a * vectorSupNorm x ^ t :=
  P.upper_hom h (RingHom.id ℂ)

lemma kernel {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y ℂ} {a b : ℝ}
    (h : TP (LX.prod LY) (vec M) a) (hop : EntrywiseNormBound M b) (y) :
    P.ρ LX (M *ᵥ y) ≤ 2 ^ a * b ^ t * P.ρ LY y :=
  P.kernel_hom h (RingHom.id ℂ) hop y

lemma mask_tp {A : Type} [Finite A] [Nonempty A] {L : Layout Plane A}
    {m : A → ℂ} {a b} (h : TP L m a) (hb : ∀ i, ν (m i) ≤ b) (x) :
    P.ρ L (fun i => m i * x i) ≤ 2 ^ a * b ^ t * P.ρ L x := by
  cases nonempty_fintype A
  rw [show (fun i => m i * x i) = Matrix.diagonal m *ᵥ x by ext; simp [Matrix.mulVec_diagonal]]
  refine P.kernel ?_ (EntrywiseNormBound.diagonal m ((ν.nonneg _).trans (hb (Classical.arbitrary A))) hb) x
  have p := Layout.pure_eq (K := ℂ) (L.local_fst L) (L.local_snd L)
  rw [← add_zero a]
  apply ((h.pull (L.local_fst L)).mul p.tp).congr
  simp [vec, Matrix.diagonal_apply]

end NonarchimedeanPrice

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Ultralimit
section

/-!
# Compactness and ultralimit transfer of local weights

Represent field elements in a family of valued fields with addition,
multiplication and absolute values respected up to errors converging
to zero along an ultrafilter. Taking the coordinatewise limit of
thermal prices gives a price on the represented field. Specializing
this transfer to a constant field gives compactness.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat UltrametricAbsoluteValue
open Filter Topology
open scoped Classical Matrix

variable {X F : Type} {t : ℝ} {I : Type*} {E : I → Type}
variable [∀ i, Field (E i)] [∀ i, UltrametricAbsoluteValue (E i)]

namespace NonarchimedeanPrice
variable [Nonempty X]

section
variable [Field F] [UltrametricAbsoluteValue F] [Finite X]

lemma ext {P Q : NonarchimedeanPrice F t}
    (h : ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x), P.ρ L x = Q.ρ L x) :
    P = Q := by
  cases P; cases Q; congr
  funext _ _ _ L x; exact h L x

lemma embedding : IsEmbedding (eval (F := F) (t := t)) where
  eq_induced := rfl
  injective _ _ h := ext fun {X} _ _ L x => congrFun h ⟨X,L,x⟩

instance : T2Space (NonarchimedeanPrice F t) := embedding.t2Space

lemma tendsto_iff {l : Filter I} {f : I → NonarchimedeanPrice F t} {P} :
    Tendsto f l (𝓝 P) ↔ ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x),
      Tendsto (fun i => (f i).ρ L x) l (𝓝 (P.ρ L x)) := by
  rw [embedding.tendsto_nhds_iff, tendsto_pi_nhds]
  exact ⟨fun h {X} _ _ L x => h ⟨X,L,x⟩, fun h c => h _ _⟩

lemma continuous_iff [TopologicalSpace I] {f : I → NonarchimedeanPrice F t} :
    Continuous f ↔ ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x),
      Continuous (fun i => (f i).ρ L x) := by
  simp only [continuous_iff_continuousAt, ContinuousAt, tendsto_iff]
  exact ⟨fun h _ _ _ L x i => h i L x, fun h i _ _ _ L x => h L x i⟩

instance : Small.{0} (NonarchimedeanPrice F t) := by
  let f (P : NonarchimedeanPrice F t) (n : ℕ) [Nonempty (Fin n)] (L : Layout Plane (Fin n)) := P.ρ L
  refine small_of_injective (f := f) ?_
  intro P Q h
  apply ext
  intro X _ _ L x
  cases nonempty_fintype X
  let n := Fintype.card X
  let e := (Fintype.equivFin X).symm
  let : Nonempty (Fin n) := ⟨e.symm (Classical.arbitrary X)⟩
  rw [← P.comap L e x, ← Q.comap L e x]
  exact congrArg (fun g : ∀ n : ℕ, [Nonempty (Fin n)] → Layout Plane (Fin n) → (Fin n → F) → ℝ =>
    g n (L.comap e) (x ∘ e)) h

lemma continuous_const_ρ (t : ℝ) (L : Layout Plane X) (x : X → F) :
    Continuous (fun P : NonarchimedeanPrice F t => P.ρ L x) :=
  continuous_iff.mp continuous_id L x

lemma continuous_log (t : ℝ) (L : Layout Plane X) (x : X → F) :
    Continuous (fun P : NonarchimedeanPrice F t => P.log L x) := by
  by_cases h : x = 0
  · simp [h, log, zero, continuous_const]
  · exact (continuous_const_ρ t L x).log fun P => (P.pos L h).ne'

end

lemma transfer [Fintype X] {l : Filter I}
    {P : ∀ i, NonarchimedeanPrice (E i) t} (ht : 0 < t)
    {L : Layout Plane X} {x y : ∀ i, X → E i} {r} (hr : 0 ≤ r)
    (hx : Tendsto (fun i => (P i).ρ L (x i)) l (𝓝 r))
    (he : Tendsto (fun i => vectorSupNorm (x i - y i)) l (𝓝 0)) :
    Tendsto (fun i => (P i).ρ L (y i)) l (𝓝 r) := by
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := by simp [s]
  obtain ⟨u,hu⟩ := exists_gt (max (width s) 0)
  have hu' : 0 < u := (le_max_right ..).trans_lt hu
  have hw : width s ≤ u := (le_max_left ..).trans hu.le
  have vp := inv_pos.mpr hu'
  suffices h : Tendsto (fun i => (P i).ρ L (y i) ^ u⁻¹) l (𝓝 (r ^ u⁻¹)) by
    simpa only [Real.rpow_inv_rpow hr hu'.ne', Real.rpow_inv_rpow (nonneg ..) hu'.ne']
      using h.rpow_const (.inr hu'.le)
  apply (hx.rpow_const (.inr vp.le)).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun i => ((P i).dist_le L hs hL hu' hw _ _).trans
      (Real.rpow_le_rpow ((P i).nonneg ..) ((P i).crude hs hL _) vp.le)) ?_
  simpa only [Real.zero_rpow ht.ne', mul_zero, Real.zero_rpow vp.ne'] using
    ((he.rpow_const (.inr ht.le)).const_mul
      ((Fintype.card X : ℝ) ^ width s)).rpow_const (.inr vp.le)

variable [Finite X] [NormedField F] [UltrametricAbsoluteValue F] [UltrametricAbsoluteValue.IsNorm F]

lemma tendsto_ρ {l : Filter I} {f : I → NonarchimedeanPrice F t} {P} (hf : Tendsto f l (𝓝 P))
    (L : Layout Plane X) {x : I → X → F} {y} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => (f i).ρ L (x i)) l (𝓝 (P.ρ L y)) := by
  cases nonempty_fintype X
  refine transfer P.tpos (P.nonneg ..) (tendsto_iff.mp hf L y) ?_
  simp only [vectorSupNorm_eq_norm]
  simpa using (hx.const_sub y).norm

lemma continuous_ρ [TopologicalSpace I] {f : I → NonarchimedeanPrice F t} (hf : Continuous f)
    (L : Layout Plane X) {x : I → X → F} (hx : Continuous x) :
    Continuous (fun i => (f i).ρ L (x i)) :=
  continuous_iff_continuousAt.mpr fun i => tendsto_ρ (hf.tendsto i) L (hx.tendsto i)

lemma continuous (P : NonarchimedeanPrice F t) (L : Layout Plane X) : Continuous (P.ρ L) :=
  continuous_ρ continuous_const L continuous_id

end NonarchimedeanPrice

/-- An approximation relation. -/
structure UltralimitPriceModel (F : Type) [Field F] [UltrametricAbsoluteValue F] (E : I → Type)
    [∀ i, Field (E i)] [∀ i, UltrametricAbsoluteValue (E i)] (u : Ultrafilter I) where
  R : F → (∀ i, E i) → Prop
  total (a) : ∃ x, R a x
  zero : R 0 0
  one : R 1 1
  neg {a x} : R a x → R (-a) (-x)
  add {a b x y} : R a x → R b y → R (a+b) (x+y)
  mul {a b x y} : R a x → R b y → R (a*b) (x*y)
  norm {a x} : R a x → Tendsto (fun i => ν (x i)) u (𝓝 (ν a))

variable [Field F] [UltrametricAbsoluteValue F]

lemma tendsto_vectorSupNorm [Fintype X] (a : X → F) : vectorSupNorm a = ‖ν ∘ a‖ := by
  refine le_antisymm (vectorSupNorm_le (norm_nonneg _) fun j => ?_)
    ((pi_norm_le_iff_of_nonneg (vectorSupNorm_nonneg _)).mpr fun j => ?_)
  · simpa [abs_of_nonneg (ν.nonneg _)] using norm_le_pi_norm (ν ∘ a) j
  · simpa [abs_of_nonneg (ν.nonneg _)] using norm_le_vectorSupNorm a j

namespace UltralimitPriceModel

variable {u : Ultrafilter I} (m : UltralimitPriceModel F E u) {J : Type}

lemma sub {a b x y} (hx : m.R a x) (hy : m.R b y) : m.R (a-b) (x-y) := by
  simpa only [sub_eq_add_neg] using m.add hx (m.neg hy)

def rep (a : F) := if a = 0 then 0 else (m.total a).choose

lemma rep_zero : m.rep 0 = 0 := by simp [rep]

lemma represents (a) : m.R a (m.rep a) := by
  by_cases h : a = 0
  · simp [h, rep_zero, m.zero]
  · simpa only [rep, ite_eq_right h] using (m.total a).choose_spec

lemma sum (s : Finset J) {a : J → F} {x : ∀ i, J → E i}
    (hx : ∀ j, m.R (a j) (fun i => x i j)) :
    m.R (∑ j ∈ s, a j) (fun i => ∑ j ∈ s, x i j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact m.zero
  | insert j s h ih =>
      simp only [Finset.sum_insert h]; exact m.add (hx j) ih

lemma prod (s : Finset J) {a : J → F} {x : ∀ i, J → E i}
    (hx : ∀ j, m.R (a j) (fun i => x i j)) :
    m.R (∏ j ∈ s, a j) (fun i => ∏ j ∈ s, x i j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact m.one
  | insert j s h ih =>
      simp only [Finset.prod_insert h]; exact m.mul (hx j) ih

abbrev Vec (a : X → F) (x : ∀ i, X → E i) : Prop := ∀ j, m.R (a j) (fun i => x i j)

lemma eu [Fintype X] {a : X → F} {x} (h : m.Vec a x) :
    Tendsto (fun i => vectorSupNorm (x i)) u (𝓝 (vectorSupNorm a)) := by
  simp only [tendsto_vectorSupNorm]
  exact (tendsto_pi_nhds.mpr fun j => m.norm (h j)).norm

def cast (a : X → F) (i) (j) := m.rep (a j) i

lemma cast_vec (a : X → F) : m.Vec a (m.cast a) := fun _ => m.represents _

lemma vsum [Fintype J] {a : J → X → F} {x : ∀ i, J → X → E i}
    (h : ∀ j, m.Vec (a j) (fun i => x i j)) :
    m.Vec (∑ j, a j) (fun i => ∑ j, x i j) := by
  intro k
  simp only [Finset.sum_apply]
  exact m.sum _ (fun j => h j k)

/-- Lift batch presentations (cf. PeriodRelations ThermalPrice/Kernel). -/
lemma pure_lift {L : Layout Plane X} {a : X → F} (h : L.Pure a) :
    ∃ x, m.Vec a x ∧ ∀ i, L.Pure (x i) := by
  obtain ⟨s,c,f,hf,e⟩ := h
  refine ⟨fun i j => m.rep c i * ∏ k ∈ s, m.rep (f k j) i,
    fun j => ?_, fun i =>
      ⟨s,_,_,fun k j l h => congrArg (fun a => m.rep a i) (hf k j l h), fun _ => rfl⟩⟩
  rw [e]
  exact m.mul (m.represents c) (m.prod _ fun _ => m.represents _)

lemma wire (W : Wires Plane) :
    m.Vec (W.tensor F) (fun i => W.tensor (E i)) := by
  intro k
  simp only [Wires.tensor]
  refine m.prod _ fun j => ?_
  by_cases h : (k j).1 = (k j).2
  · simp only [Tensor.wire, ite_eq_left h]; exact m.one
  · simp only [Tensor.wire, ite_eq_right h]; exact m.zero

lemma res_lift (W : Wires Plane) {L : Layout Plane X} {a : X → F}
    (h : W.layout.Res (W.tensor F) L a) :
    ∃ x, m.Vec a x ∧ ∀ i, W.layout.Res (W.tensor (E i)) L (x i) := by
  cases nonempty_fintype W.Index
  obtain ⟨g,hg,e⟩ := (Layout.res_iff ..).mp h
  obtain ⟨f,hf,p⟩ := m.pure_lift hg
  refine ⟨fun i j => ∑ k, W.tensor (E i) k * f i (k,j), fun j => ?_,
    fun i => (Layout.res_iff ..).mpr ⟨_,p i,fun _ => rfl⟩⟩
  rw [e]
  exact m.sum _ fun k => m.mul (m.wire W k) (hf (k,j))

lemma batch_lift [Finite X] {L : Layout Plane X} {a : X → F} {b} (h : TensorSupplyBound L a b) :
    ∃ x, m.Vec a x ∧ ∀ i, TensorSupplyBound L (x i) b := by
  obtain ⟨s,hs,hL,p,K,_,z,W,h,rfl,hw⟩ := h
  choose f hf g using fun k => m.res_lift _ (hw k).2
  exact ⟨fun i => ∑ k, f k i, m.vsum hf, fun i =>
    ⟨s,hs,hL,p,K,inferInstance,fun k => f k i,W,h,rfl,
      fun k => ⟨(hw k).1, g k i⟩⟩⟩

variable (P : ∀ i, NonarchimedeanPrice (E i) t)

section
variable [Finite X] [Nonempty X]

def rate (L : Layout Plane X) (a) := limUnder u fun i => (P i).ρ L (m.cast a i)

lemma rate_cast (L : Layout Plane X) (a) :
    Tendsto (fun i => (P i).ρ L (m.cast a i)) u (𝓝 (m.rate P L a)) := by
  apply tendsto_nhds_limUnder
  cases nonempty_fintype X
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := by simp [s]
  obtain ⟨b,hb⟩ := exists_gt (vectorSupNorm a)
  have e : ∀ᶠ i in u, (P i).ρ L (m.cast a i) ∈
      Set.Icc 0 ((Fintype.card X : ℝ) ^ width s * b ^ t) := by
    filter_upwards [(m.eu (m.cast_vec a)).eventually (ge_mem_nhds hb)] with i hi
    exact ⟨(P i).nonneg .., ((P i).crude hs hL _).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (vectorSupNorm_nonneg _) hi (P i).tpos.le)
        (by positivity))⟩
  obtain ⟨r,_,hr⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map fun i => (P i).ρ L (m.cast a i))
    (le_principal_iff.mpr e)
  exact ⟨r,hr⟩

lemma rate_nonneg (L : Layout Plane X) (a) : 0 ≤ m.rate P L a :=
  ge_of_tendsto (m.rate_cast P L a) (.of_forall fun i => (P i).nonneg ..)

lemma temp (u : Ultrafilter I) (P : ∀ i, NonarchimedeanPrice (E i) t) : 0 < t := by
  obtain ⟨i,_⟩ := u.nonempty_of_mem (show Set.univ ∈ (u : Filter I) from univ_mem)
  exact (P i).tpos

lemma rate_lim (L : Layout Plane X) {a x} (h : m.Vec a x) :
    Tendsto (fun i => (P i).ρ L (x i)) u (𝓝 (m.rate P L a)) := by
  cases nonempty_fintype X
  refine NonarchimedeanPrice.transfer (temp u P) (m.rate_nonneg P L a) (m.rate_cast P L a) ?_
  have v : m.Vec (a - a) (fun i => m.cast a i - x i) :=
    fun j => m.sub (m.cast_vec a j) (h j)
  simpa using m.eu v

end

def price : NonarchimedeanPrice F t where
  ρ := m.rate P
  tpos := temp u P
  nonneg := m.rate_nonneg P
  prod := by
    intro J _ A _ _ L a
    have v : m.Vec (tpi a) (fun i => tpi (fun j => m.cast (a j) i)) :=
      fun k => m.prod _ fun j => m.cast_vec (a j) (k j)
    exact tendsto_nhds_unique_of_eventuallyEq (m.rate_lim P _ v)
      (tendsto_finsetProd _ fun j _ => m.rate_cast P (L j) (a j))
      (.of_forall fun i => (P i).prod L _)
  batch := by
    intro X Y _ _ _ _ L N M a h y
    obtain ⟨z,v,b⟩ := m.batch_lift h
    let A i := Matrix.of fun j k => z i (j,k)
    have w : m.Vec (M *ᵥ y) (fun i => A i *ᵥ m.cast y i) :=
      fun j => m.sum _ fun k => m.mul (v (j,k)) (m.cast_vec y k)
    have g : Tendsto (fun i => matrixMaxNorm (A i)) u (𝓝 (matrixMaxNorm M)) := m.eu v
    exact le_of_tendsto_of_tendsto' (m.rate_lim P L w)
      (((g.rpow_const (.inr (temp u P).le)).const_mul _).mul (m.rate_cast P N y))
      fun i => (P i).batch (b i) _
  sum := by
    intro X _ _ s L J _ hs hL b hb hw a
    have wb := (inv_pos.mpr hb).le
    exact le_of_tendsto_of_tendsto'
      ((m.rate_lim P L (m.vsum fun j => m.cast_vec (a j))).rpow_const (.inr wb))
      (tendsto_finsetSum _ fun j _ => (m.rate_cast P L (a j)).rpow_const (.inr wb))
      fun i => (P i).sum hs hL hb hw _
  direct := by
    intro X _ _ s L J _ a h hs hL hw
    have wb := (inv_pos.mpr hw).le
    refine tendsto_nhds_unique_of_eventuallyEq
      ((m.rate_lim P L (m.vsum fun j => m.cast_vec (a j))).rpow_const (.inr wb))
      (tendsto_finsetSum _ fun j _ => (m.rate_cast P L (a j)).rpow_const (.inr wb))
      (.of_forall fun i => (P i).direct ?_ hs hL hw)
    intro p hp j k x y r hj hk
    exact h p hp j k x y r (fun e => hj (by simp [cast,e,m.rep_zero]))
      (fun e => hk (by simp [cast,e,m.rep_zero]))

lemma price_lim [Finite X] [Nonempty X] (L : Layout Plane X) {a x} (h : m.Vec a x) :
    Tendsto (fun i => (P i).ρ L (x i)) u (𝓝 ((m.price P).ρ L a)) :=
  m.rate_lim P L h

end UltralimitPriceModel

instance : CompactSpace (NonarchimedeanPrice F t) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun u _ => ?_⟩
  let m : UltralimitPriceModel F (fun _ => F) u := {
    R a x := (fun _ => a) = x
    total := fun _ => ⟨_,rfl⟩
    zero := rfl
    one := rfl
    neg := by rintro _ _ rfl; rfl
    add := by rintro _ _ _ _ rfl rfl; rfl
    mul := by rintro _ _ _ _ rfl rfl; rfl
    norm := by rintro _ _ rfl; exact tendsto_const_nhds }
  exact ⟨m.price id, trivial, tendsto_id'.mp (NonarchimedeanPrice.tendsto_iff.mpr
    (fun L x => m.price_lim id L (fun _ => rfl)))⟩

lemma isClosed_localProfileBound (t : ℝ) (v : Profile) (σ : ℂ → F) (K : Subfield ℂ) :
    IsClosed {P : NonarchimedeanPrice F t | LocalProfileBound P v σ K} := by
  rw [isClosed_iff_frequently]
  intro P h
  change ∃ᶠ Q in 𝓝 P, LocalProfileBound Q v σ K at h
  exact
    { upper := fun L _ hx => le_of_tendsto_of_tendsto_of_frequently
        ((NonarchimedeanPrice.continuous_const_ρ t L _).tendsto P) tendsto_const_nhds
        (h.mono fun _ hQ => hQ.upper L hx) }

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Scale
section

/-!
# Scaling and restriction of nonarchimedean thermal prices

Translation and dilation act on the tensor layout and carry the
price bounds with them. An isometric field map restricts these
prices along an extension of scalars.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat UltrametricAbsoluteValue
open Filter Topology
open scoped Classical Matrix

variable {F : Type} [Field F]

lemma TensorSupplyBound.map {X : Type} [Finite X] {L : Layout Plane X} {x : X → F} {a} (h : TensorSupplyBound L x a)
    (f : Plane → Plane) {d : ℝ} (hd : 0 ≤ d)
    (hf : ∀ a b, dist (f a) (f b) ≤ d * dist a b)
    (hw : ∀ s : Finset Plane, width (s.image f) = d * width s) :
    TensorSupplyBound (L.map f) x (d * a) := by
  obtain ⟨s,hs,hL,p,J,_,z,W,b,e,w⟩ := h
  refine ⟨s.image f,hs.image _,?_,d*p,J,inferInstance,z,fun i => (W i).map f,?_,e,
    fun i => ⟨((W i).cost_map_le f hf).trans (mul_le_mul_of_nonneg_left (w i).1 hd),?_⟩⟩
  · simpa [Layout.supp_map] using Set.image_mono (f := f) hL
  · rw [hw,mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left b hd
  · rw [(W i).layout_map f]
    exact (w i).2.map f

variable [UltrametricAbsoluteValue F]

section

namespace NonarchimedeanPrice
variable {t u g : ℝ}

def resize (P : NonarchimedeanPrice F t) (hg : 0 < g) (hu : u = g * t) (f : Plane → Plane)
    (hd : ∀ a b, dist (f a) (f b) ≤ g⁻¹ * dist a b)
    (hw : ∀ s : Finset Plane, width (s.image f) = g⁻¹ * width s) :
    NonarchimedeanPrice F u where
  tpos := hu.symm ▸ mul_pos hg P.tpos
  ρ L x := P.ρ (L.map f) x ^ g
  nonneg L x := Real.rpow_nonneg (P.nonneg ..) _
  prod L x := by
    rw [Layout.map_pi, P.prod, Real.finsetProd_rpow _ _ (fun i _ => P.nonneg ..)]
  batch := by
    intro X Y _ _ _ _ LX LY M a h y
    have ht := h.map f (inv_pos.mpr hg).le hd hw
    rw [Layout.map_prod] at ht
    apply (Real.rpow_le_rpow (P.nonneg ..) (P.batch ht y) hg.le).trans
    have := matrixMaxNorm_nonneg M
    rw [Real.mul_rpow (by positivity) (P.nonneg ..), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul this, mul_comm t, ← hu,
      mul_comm (g⁻¹ * a), mul_inv_cancel_left₀ hg.ne']
  sum := by
    intro X _ _ s L I _ hs hL v hv hwv x
    have eq : g * v⁻¹ = (g⁻¹ * v)⁻¹ := by rw [mul_inv, inv_inv]
    simp only [← Real.rpow_mul (P.nonneg ..), eq]
    refine P.sum (hs.image f) ?_ (by positivity) ?_ x
    · simpa [Layout.supp_map] using Set.image_mono (f := f) hL
    · rw [hw]; gcongr
  direct := by
    intro X _ _ s L I _ x hx hs hL hw'
    have eq : g * (width s)⁻¹ = (width (s.image f))⁻¹ := by rw [hw,mul_inv,inv_inv]
    simp only [← Real.rpow_mul (P.nonneg ..), eq]
    refine P.direct ?_ (hs.image f) ?_ (by rw [hw]; positivity)
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact fun i j x y h => hx b hb i j x y (h b rfl)
    · simpa [Layout.supp_map] using Set.image_mono (f := f) hL

def translate (P : NonarchimedeanPrice F t) (z : Plane) : NonarchimedeanPrice F t :=
  P.resize (show (0:ℝ)<1 by norm_num) (one_mul t).symm (z + ·)
    (by simp) (fun s => by rw [width_shift, inv_one, one_mul])

def dilate (P : NonarchimedeanPrice F t) (hg : 0 < g) (hu : u = g * t) : NonarchimedeanPrice F u :=
  P.resize hg hu (g⁻¹ • ·)
    (fun a b => by rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr hg).le])
    (fun s => width_scale s (inv_pos.mpr hg).le)

variable {X : Type} [Finite X] [Nonempty X]

lemma translate_ρ (P : NonarchimedeanPrice F t) (z) (L : Layout Plane X) (x) :
    (P.translate z).ρ L x = P.ρ (L.map (z + ·)) x :=
  Real.rpow_one _

lemma translate_log (P : NonarchimedeanPrice F t) (z) (L : Layout Plane X) (x) :
    (P.translate z).log L x = P.log (L.map (z + ·)) x := by
  simp [log, translate_ρ]

lemma dilate_ρ (P : NonarchimedeanPrice F t) (hg : 0 < g) (hu : u = g * t) (L : Layout Plane X) (x) :
    (P.dilate hg hu).ρ L x = P.ρ (L.map (g⁻¹ • ·)) x ^ g := rfl

lemma dilate_log (P : NonarchimedeanPrice F t) (hg : 0 < g) (hu : u = g * t) (L : Layout Plane X) (x) :
    (P.dilate hg hu).log L x = g * P.log (L.map (g⁻¹ • ·)) x := by
  by_cases h : x = 0
  · simp [h, log, zero]
  · exact Real.log_rpow (P.pos _ h) _

lemma continuous_translate (z : Plane) : Continuous (fun P : NonarchimedeanPrice F t => P.translate z) := by
  apply continuous_iff.mpr
  intros
  simp only [translate_ρ]
  exact continuous_const_ρ t _ _

lemma continuous_dilate (hg : 0 < g) (hu : u = g * t) :
    Continuous (fun P : NonarchimedeanPrice F t => P.dilate hg hu) :=
  continuous_iff.mpr fun _ _ => (continuous_const_ρ t _ _).rpow_const fun _ => .inr hg.le

end NonarchimedeanPrice

variable {t u g : ℝ} {P : NonarchimedeanPrice F t} {v : Profile} {σ : ℂ → F} {K : Subfield ℂ}

lemma LocalProfileBound.translate (h : LocalProfileBound P v σ K) (hv : Stable v) (z : Plane) :
    LocalProfileBound (P.translate z) v σ K where
  upper L _ hx := by
    rw [P.translate_ρ, ← hv L _ z]
    exact h.upper _ hx

lemma LocalProfileBound.dilate (h : LocalProfileBound P v σ K) (hg : 0 < g) (hu : u = g * t)
    (hv : ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x),
      v.ρ (L.map (g⁻¹ • ·)) x ^ g = v.ρ L x) :
    LocalProfileBound (P.dilate hg hu) v σ K where
  upper L _ hx := by
    rw [P.dilate_ρ, ← hv L]
    refine (Real.rpow_le_rpow (P.nonneg ..) (h.upper _ hx) hg.le).trans ?_
    rw [Real.mul_rpow (v.nonneg ..) (Real.rpow_nonneg (vectorSupNorm_nonneg _) _),
        ← Real.rpow_mul (vectorSupNorm_nonneg _), mul_comm t, ← hu]

end

namespace NonarchimedeanPrice
variable [Nonempty (ℂ →+* F)]
variable {S X Y : Type} [Finite X] [Nonempty X]
variable {t : ℝ} (P : NonarchimedeanPrice F t)

lemma move [DecidableEq X] {L M : Layout Plane X} {a}
    (h : TP (L.prod M) (vec (1 : Matrix X X ℂ)) a) (x) :
    P.ρ L x ≤ 2 ^ a * P.ρ M x := by
  cases nonempty_fintype X
  let f := Classical.arbitrary (ℂ →+* F)
  have r : (1 : Matrix X X ℂ).map f = 1 := by ext; simp [Matrix.one_apply]
  simpa only [r, Matrix.one_mulVec, Real.one_rpow, mul_one] using
    P.kernel_hom h f (b := 1) (by rw [r]; exact EntrywiseNormBound.one) x

lemma log_move [DecidableEq X] {L M : Layout Plane X} {a}
    (h : TP (L.prod M) (vec (1 : Matrix X X ℂ)) a) (x) :
    |P.log L x - P.log M x| ≤ a * Real.log 2 := by
  have log_sub_le {L M : Layout Plane X} (k : TP (L.prod M) (vec (1 : Matrix X X ℂ)) a)
      {y} (hy : y ≠ 0) : P.log L y - P.log M y ≤ a * Real.log 2 := by
    rw [sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_add, P.exp_log L hy, P.exp_log M hy,
      mul_comm a, ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    exact P.move k _
  have sym : TP (M.prod L) (vec (1 : Matrix X X ℂ)) a := by
    apply (h.pull (M := M.prod L) (f := Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩)).congr
    intro p; simp [vec, Matrix.one_apply, eq_comm]
  by_cases hx : x = 0
  · simp only [hx, log, zero, sub_self, abs_zero]
    exact (abs_nonneg _).trans (abs_sub_le_iff.mpr ⟨log_sub_le h one_ne_zero, log_sub_le sym one_ne_zero⟩)
  exact abs_sub_le_iff.mpr ⟨log_sub_le h hx, log_sub_le sym hx⟩

lemma log_motion (L : Layout S X) (f g : S → Plane) {d} (hd : ∀ s ∈ L.supp, dist (f s) (g s) ≤ d)
    (x) :
    |P.log (L.map f) x - P.log (L.map g) x| ≤ d * bits X * Real.log 2 :=
  P.log_move (tp_motion_le L f g hd) x

lemma log_move_leg [Finite Y] [Nonempty Y] (L : Layout Plane X) (a b : Plane) (x) :
    |P.log (L.prod (Layout.atom a Y)) x - P.log (L.prod (Layout.atom b Y)) x| ≤
      dist a b * bits Y * Real.log 2 :=
  P.log_move (tp_move_leg L a b) x

omit P in
lemma continuous_translate_joint {I : Type*} [TopologicalSpace I] {f : I → NonarchimedeanPrice F t} {z : I → Plane}
    (hf : Continuous f) (hz : Continuous z) :
    Continuous (fun i => (f i).translate (z i)) := by
  apply continuous_iff.mpr
  intro X _ _ L x
  simp only [translate_ρ]
  by_cases hx : x = 0
  · simp [hx, zero, continuous_const]
  suffices c : Continuous (fun i => (f i).log (L.map (z i + ·)) x) by
    simpa only [exp_log _ _ hx] using c.rexp
  rw [continuous_iff_continuousAt]
  intro i
  apply ((continuous_log t (L.map (z i + ·)) x).continuousAt.tendsto.comp
    (hf.tendsto i)).congr_dist
  apply squeeze_zero (fun j => dist_nonneg) (g := fun j => dist (z i) (z j) * bits X * Real.log 2)
  · intro j
    rw [Real.dist_eq]
    exact (f j).log_motion L _ _ (fun s _ => (dist_add_right ..).le) x
  · simpa using ((((tendsto_const_nhds (x := z i)).dist (hz.tendsto i)).mul_const
      (bits X)).mul_const (Real.log 2))

end NonarchimedeanPrice

section Restrict

variable {E : Type} [Field E] [UltrametricAbsoluteValue E]
  {H : Type*} [FunLike H E F] [RingHomClass H E F] (f : H)

omit [RingHomClass H E F] in
lemma vectorSupNorm_map (hn : ∀ z, ν (f z) = ν z)
    {X : Type} [Fintype X] (x : X → E) :
    vectorSupNorm (f ∘ x) = vectorSupNorm x := by simp [tendsto_vectorSupNorm,Function.comp_def,hn]

variable {t : ℝ}

def NonarchimedeanPrice.restrict (hn : ∀ z, ν (f z) = ν z)
    (P : NonarchimedeanPrice F t) : NonarchimedeanPrice E t where
  tpos := P.tpos
  ρ L x := P.ρ L (f ∘ x)
  nonneg L x := P.nonneg ..
  prod L x := by
    rw [show f ∘ tpi x = tpi (fun i => f ∘ x i) from by ext; simp, P.prod]
  batch := by
    intro X Y _ _ _ _ LX LY M a h y
    have e : matrixMaxNorm (M.map f) = matrixMaxNorm M := vectorSupNorm_map f hn (vec M)
    rw [show f ∘ (M *ᵥ y) = M.map f *ᵥ (f ∘ y) from by ext; simp [Matrix.mulVec,dotProduct],
        ← e]
    exact P.batch (h.hom f) _
  sum hs hL _ hu hw x := by
    rw [show f ∘ ∑ i, x i = ∑ i, f ∘ x i from by ext; simp]
    exact P.sum hs hL hu hw _
  direct := by
    intro X _ _ s L I _ x hx hs hL hw
    rw [show f ∘ ∑ i, x i = ∑ i, f ∘ x i from by ext; simp]
    refine P.direct ?_ hs hL hw
    intro a ha i j x y e hi hj
    exact hx a ha i j x y e (fun h => hi (by simp [h])) (fun h => hj (by simp [h]))

lemma NonarchimedeanPrice.restrict_ρ (hn : ∀ z, ν (f z) = ν z)
    (P : NonarchimedeanPrice F t) {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x) :
    (P.restrict f hn).ρ L x = P.ρ L (f ∘ x) := rfl

lemma NonarchimedeanPrice.continuous_restrict (hn : ∀ z, ν (f z) = ν z) :
    Continuous (fun P : NonarchimedeanPrice F t => P.restrict f hn) :=
  continuous_iff.mpr fun _ _ => continuous_const_ρ t _ _

lemma localProfileBound_restrict_iff (hn : ∀ z, ν (f z) = ν z)
    (P : NonarchimedeanPrice F t) (v : Profile) (σ : ℂ → E) (K : Subfield ℂ) :
    LocalProfileBound (P.restrict f hn) v σ K ↔ LocalProfileBound P v (f ∘ σ) K := by
  constructor
  · exact fun h => ⟨fun L x hx => by
      rw [Function.comp_assoc, vectorSupNorm_map f hn]
      exact h.upper L hx⟩
  · exact fun h => ⟨fun L x hx => by
      rw [← vectorSupNorm_map f hn]
      exact h.upper L hx⟩

end Restrict

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end
end
