import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part055Place
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part064Multiplicity
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part035Feasibility
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part038Existence
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part009FinitePlace
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part018TensorHeightBudget
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part032LaurentCost
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part033Scale

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.GlobalProfiles
section

/-!
# Global profiles at archimedean and p-adic places

A generic profile extends compatibility from algebraic values to the
whole field at archimedean and p-adic places. Adjusting the law first
at the archimedean places gives a coupling for this profile.

The argument uses the orbit hull and global profile results in `Schanuel.Places`.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places Coupling Filter Topology

variable {p : ℕ} [Fact p.Prime] {X : Type} {v w : Profile}

section
variable [Finite X]

theorem dense_hullₚ (σ : ProductFormula.PadicAlgEquiv p) (x : X → ℂ) :
    σ ∘ x ∈ closure ((fun y => σ ∘ y) '' {y | y ∈ hull x ∧ ∀ i, y i ∈ alpha}) := by
  let S := {y | y ∈ hull x ∧ ∀ i, y i ∈ alpha}
  have hac : x ∈ closure S := by
    rw [← Set.image_id (s := S)]
    exact dense_hull 1 x
  have hx := closure_minimal Submodule.subset_span
    (Submodule.span ℂ S).closed_of_finiteDimensional hac
  suffices ∀ y ∈ Submodule.span ℂ S, σ ∘ y ∈ closure ((fun y => σ ∘ y) '' S) from this x hx
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z h => exact subset_closure ⟨z,h,rfl⟩
  | zero => exact subset_closure ⟨0,⟨(hull x).zero_mem,fun _ => alpha.zero_mem⟩,rfl⟩
  | add y z _ _ ih jh =>
      rw [show σ ∘ (y + z) = σ ∘ y + σ ∘ z from funext fun _ => map_add σ _ _]
      refine map_mem_closure₂ continuous_add ih jh ?_
      rintro _ ⟨v,⟨hv,hv'⟩,rfl⟩ _ ⟨w,⟨hw,hw'⟩,rfl⟩
      exact ⟨v+w,⟨(hull x).add_mem hv hw,fun i => alpha.add_mem (hv' i) (hw' i)⟩,
        funext fun _ => map_add σ _ _⟩
  | smul a y _ ih =>
      rw [show σ ∘ (a • y) = σ a • (σ ∘ y) from funext fun _ => map_mul σ _ _]
      have hd := Arith.Local.denseRange_qbar_cp
        (σ.toAlgHom.toRingHom.comp (algebraMap qbar ℂ))
      refine map_mem_closure₂ continuous_smul (hd _) ih ?_
      rintro _ ⟨b,rfl⟩ _ ⟨v,⟨hv,hv'⟩,rfl⟩
      exact ⟨b.val • v, ⟨(hull x).smul_mem _ hv,
        fun i => alpha.mul_mem b.property (hv' i)⟩, funext fun _ => map_mul σ _ _⟩

end

lemma map_pow_tensorₚ (σ : ProductFormula.PadicAlgEquiv p) (x : X → ℂ) (n : ℕ) :
    σ ∘ tpow x n = tpow (σ ∘ x) n := by
  ext
  simp

section
variable {σ : ProductFormula.PadicAlgEquiv p} {P : NonarchimedeanPrice ℂ_[p] 1} [Fintype X]

lemma eval_boundₚ [Nonempty X] (h : Generic w v) (hp : AdmissiblePadicPrice P w σ)
    (L : Layout Plane X) (x : X → ℂ) :
    P.ρ L (σ ∘ x) ≤ v.ρ L x * vectorSupNorm (σ ∘ x) := by
  refine ge_of_tendsto ((tendsto_id'.mpr
    (nhdsWithin_le_nhds (s := Set.Ioi (v.ρ L x)))).mul_const _) ?_

  filter_upwards [self_mem_nhdsWithin] with a ha
  obtain ⟨n,pos,bound⟩ := h.pay L x ha
  have hn : 0 ≤ a := le_of_lt ((v.nonneg ..).trans_lt ha)
  change _ ≤ a * _
  apply le_of_pow_le_pow_left₀ pos.ne' (mul_nonneg hn (vectorSupNorm_nonneg _))
  rw [← P.pow, mul_pow, ← vectorSupNorm_tpow, ← map_pow_tensorₚ]
  have hc : IsClosed {y | P.ρ (L.pow n) y ≤ a ^ n * vectorSupNorm y} :=
    isClosed_le (P.continuous _) (continuous_const.mul continuous_vectorSupNorm)
  refine closure_minimal ?_ hc (dense_hullₚ σ (tpow x n))
  rintro _ ⟨y,⟨hy,hya⟩, rfl⟩
  refine (hp.upper _ hya).trans ?_
  rw [Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (bound y hy) (vectorSupNorm_nonneg _)

end

lemma generic_arch_global (hw : Seed w) (h : Generic w v) : Global v := by
  have e {P} {σ} : AdmissiblePrice P v σ ↔ AdmissiblePrice P w σ := by
    constructor
    · intro hp
      exact ⟨fun L x hx => by rw [← h.agree L hx]; exact hp.upper L hx,
        fun L R M hM _ hop y => by
          rw [← h.agree _ (x := vec M) (fun _ => hM _ _)]
          exact hp.kernel L R hM hop y⟩
    · intro hp
      exact ⟨fun L x hx => by rw [h.agree L hx]; exact hp.upper L hx,
        fun L R M hM _ hop y => by
          rw [h.agree _ (x := vec M) (fun _ => hM _ _)]
          exact hp.kernel L R hM hop y⟩
  refine ⟨⟨h.toTightConic, fun σ => by simpa only [e] using hw.prices σ, ?_⟩,
    fun hp => ⟨?_,?_⟩, h.invariant⟩
  · intro X _ _ L L' r m x hx ints
    have alg i := integral_mem (ints i)
    obtain ⟨σ,P,hP,p⟩ := hw.weak m hx ints
    exact ⟨σ,P,e.mpr hP, by simpa [due,ice,h.agree _ alg] using p⟩
  · intro X _ _ L x _
    rw [Real.rpow_one]
    exact eval_bound h (e.mp hp) L x
  · intro X Y _ _ _ _ L R M _ b hop y
    rw [Real.rpow_one]
    exact kernel_bound L R h (e.mp hp) hop y

structure GlobalPadicProfile (p : ℕ) [Fact p.Prime] (v : Profile) : Prop extends PadicProfilePrices p v where
  extend {P} {σ : ProductFormula.PadicAlgEquiv p} : AdmissiblePadicPrice P v σ → LocalProfileBound P v σ ⊤
  invariant {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x)
    {σ : Arch} : Fix σ → v.ρ L (σ ∘ x) = v.ρ L x

lemma generic_p_global (hw : PadicProfilePrices p w) (h : Generic w v) : GlobalPadicProfile p v := by
  have e {P} {σ : ProductFormula.PadicAlgEquiv p} : AdmissiblePadicPrice P v σ ↔ AdmissiblePadicPrice P w σ := by
    constructor
    · intro hp
      exact ⟨fun L x hx => by rw [← h.agree L hx]; exact hp.upper L hx⟩
    · intro hp
      exact ⟨fun L x hx => by rw [h.agree L hx]; exact hp.upper L hx⟩
  refine ⟨⟨h.toTightConic, fun σ => by simpa only [e] using hw.prices σ, ?_⟩,
    fun hp => ⟨?_⟩, h.invariant⟩
  · intro X _ _ L L' r m x hx ints
    have alg i := integral_mem (ints i)
    obtain ⟨σ,P,τ,hP,pays⟩ := hw.weak m hx ints
    exact ⟨σ,P,τ,e.mpr hP, by simpa [due,ice,h.agree _ alg] using pays⟩
  · intro X _ _ L x _
    rw [Real.rpow_one]
    exact eval_boundₚ h (e.mp hp) L x

variable [Arith.TransferLaws]

lemma arch_adjust (hv' : Global v) :
    ProductFormula.Adjustable (fun μ : ProductFormula.Law p => Places.Source v μ.toLaw) := by
  intro μ
  have hv := hv'.toTightConic
  obtain ⟨M,h1,pos,stat⟩ := stationary_extension (fun s : Sample v 1 => Place.arch s.σ)
    (Ok μ.toLaw v) Ok.positive Ok.add Ok.bound (Ok.consistent (Coupling.clear hv' μ.toLaw))
    (shift hv) (fun _ _ => rfl) (shift_shift hv) (Ok.stable hv)
  change M (fun _ => 1) = 1 at h1
  have const (c : ℝ) : M (fun _ => c) = c := by
    simpa [h1] using mean_const_mul M c (fun _ => 1)
  have nn {f} (hf : SampleLogBounded f) (h : ∀ s, 0 ≤ f s) : 0 ≤ M f :=
    pos hf (Ok.positive h)
  let push := M.comp (LinearMap.funLeft ℝ ℝ Sample.σ)
  have proj {f} (hf : Cyl f) : push f = μ.arch f := by
    have ge {g} (hg : Cyl g) : μ.arch g ≤ push g := by
      change _ ≤ M (fun s => g s.σ)
      rw [← const (μ.arch g), ← sub_nonneg, ← mean_sub]
      exact pos ((hg.light.comp _).sub (SampleLogBounded.const _)) (Ok.via hg (fun _ => le_rfl))
    refine (ge hf).antisymm' ?_
    simpa only [mean_neg, neg_le_neg_iff] using ge hf.neg
  let ν : ProductFormula.Law p := { μ with
    arch := push
    arch_nonneg := fun {_} hf h => nn (hf.comp _) (fun _ => h _)
    arch_one := h1
    prod := fun x => by rw [proj (.log _)]; exact μ.prod x }
  refine ⟨ν, ?_, ?_, ?_⟩
  · refine source hv {
      arch := M
      nonneg := nn
      project := fun _ => rfl
      bridge := ?_
      slide := shift hv
      slide_σ := fun _ _ => rfl
      slide_ρ := fun z s _ _ _ L x => s.P.translate_ρ z L x
      stationary := stat }
    intro X _ _ L L' r h x hx
    let t : Ticket := ⟨X, L, L', r, h, x, hx⟩
    rw [one_mul, ← sub_le_iff_le_add]
    change t.hurdle μ.toLaw v ≤ _
    rw [← const (t.hurdle μ.toLaw v), ← sub_nonneg, ← mean_sub]
    exact pos ((SampleLogBounded.price ..).sub (SampleLogBounded.const _)) (Ok.ticket t)
  · ext x
    exact congrArg₂ (· + ·) (proj ((Cyl.log x).max (.const 0))) rfl
  · exact fun _ _ _ _ => rfl

theorem exists_globalPadicProfile (seed : JointArchimedeanPadicPrices) (p : ℕ) [Fact p.Prime] :
    ∃ v, GlobalPadicProfile p v ∧ ProductFormula.Adjustable (fun μ : ProductFormula.Law p => Places.Source v μ.toLaw) := by
  obtain ⟨w,ha,hp⟩ := seed p
  obtain ⟨v,h⟩ := generic ha.toTightConic
  exact ⟨v, generic_p_global hp h, arch_adjust (generic_arch_global ha h)⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.PositiveExtension
section

/-!
# Positive extension of the p-adic coupling

Tensorization reduces feasibility for a finite family of bridge requests
to the inequality for a single request. Positive extension and dilation
give the p-adic coupling for all positive temperatures.

The construction adapts `Schanuel.Places.Feasibility` and `Schanuel.Places.Dilation`.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places Coupling

variable {p : ℕ} [Fact p.Prime] {X : Type}

section

/-- Norm charges for the places away from p. -/
def awayLogMean (μ : ProductFormula.Law p) [Fintype X] (x : X → ℂ) : ℝ :=
  μ.arch (fun σ => Real.log (eu (σ ∘ x))) +
    μ.unpaid (fun w => (ProductFormula.awayPlace w).lmax x)

/-- Only depends on the values on a finite set. -/
def DependsOnFiniteSet (f : ProductFormula.PadicAlgEquiv p → ℝ) : Prop :=
  ∃ t : Set ℂ, t.Finite ∧ ∀ σ τ : ProductFormula.PadicAlgEquiv p, (∀ x ∈ t, σ x = τ x) → f σ = f τ

structure LogBoundedCylinder (f : ProductFormula.PadicAlgEquiv p → ℝ) : Prop where
  light : ProductFormula.PadicLogBounded f
  view : DependsOnFiniteSet f

def SatisfiesBridgeBound [UltrametricAbsoluteValue ℂ] (μ : ProductFormula.Law p) (u : LocalPriceExtension p) (v : Profile) : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X] {L L' : Layout Plane X} {r : ℝ},
    Move 1 L L' r →
    ∀ {x : X → ℂ}, x ≠ 0 →
    ∀ {f}, LogBoundedCylinder f → (∀ s : PadicSample u v 1, s.P.log L (s.π ∘ x) ≤ f s.σ) →
      due v L L' x r ≤ μ.paid f + awayLogMean μ x

end

lemma DependsOnFiniteSet.map₂ {f g : ProductFormula.PadicAlgEquiv p → ℝ}
    (hf : DependsOnFiniteSet f) (hg : DependsOnFiniteSet g) (op : ℝ → ℝ → ℝ) :
    DependsOnFiniteSet (fun σ => op (f σ) (g σ)) := by
  obtain ⟨t,ht,e⟩ := hf
  obtain ⟨u,hu,d⟩ := hg
  refine ⟨_, ht.union hu, fun σ τ h => ?_⟩
  dsimp only
  rw [e σ τ (fun _ hx => h _ (.inl hx)), d σ τ (fun _ hx => h _ (.inr hx))]

namespace LogBoundedCylinder

variable {f g : ProductFormula.PadicAlgEquiv p → ℝ}

lemma const (c : ℝ) : LogBoundedCylinder (fun _ : ProductFormula.PadicAlgEquiv p => c) :=
  ⟨ProductFormula.PadicLogBounded.const c, ∅, Set.finite_empty, fun _ _ _ => rfl⟩

lemma log (x : ℂ) : LogBoundedCylinder (fun σ : ProductFormula.PadicAlgEquiv p => (ProductFormula.padicPlace σ).log x) := by
  refine ⟨.log x, {x}, Set.finite_singleton _, fun σ τ h => ?_⟩
  exact congrArg (fun z => Real.log ‖z‖) (h x (Set.mem_singleton _))

lemma lmax [Finite X] [Nonempty X] (x : X → ℂ) :
    LogBoundedCylinder (fun σ : ProductFormula.PadicAlgEquiv p => (ProductFormula.padicPlace σ).lmax x) := by
  refine ⟨.lmax x, Set.range x, Set.finite_range _, fun σ τ h => ?_⟩
  exact congrArg Real.log (iSup_congr (fun i => congrArg norm (h _ ⟨i,rfl⟩)))

lemma add (hf : LogBoundedCylinder f) (hg : LogBoundedCylinder g) : LogBoundedCylinder (fun σ => f σ + g σ) :=
  ⟨hf.light.add hg.light, hf.view.map₂ hg.view (· + ·)⟩

lemma neg (hf : LogBoundedCylinder f) : LogBoundedCylinder (fun σ => -f σ) :=
  ⟨hf.light.neg, hf.view.map₂ hf.view (fun x _ => -x)⟩

lemma abs (hf : LogBoundedCylinder f) : LogBoundedCylinder (fun σ => |f σ|) :=
  ⟨hf.light.abs, hf.view.map₂ hf.view (fun x _ => |x|)⟩

lemma max (hf : LogBoundedCylinder f) (hg : LogBoundedCylinder g) : LogBoundedCylinder (fun σ => max (f σ) (g σ)) :=
  ⟨hf.light.max hg.light, hf.view.map₂ hg.view Max.max⟩

end LogBoundedCylinder

variable [UltrametricAbsoluteValue ℂ] {v : Profile} {u : LocalPriceExtension p} {μ : ProductFormula.Law p}

/-! ## Bridge requests -/

structure BridgeRequest where
  X : Type
  [fin : Fintype X]
  [nonempty : Nonempty X]
  L : Layout Plane X
  L' : Layout Plane X
  r : ℝ
  move : Move 1 L L' r
  x : X → ℂ
  nz : x ≠ 0

instance fieldbpd207p0 : OAI.projectionType (@BridgeRequest.fin) := @BridgeRequest.fin
instance fieldbpd207p1 : OAI.projectionType (@BridgeRequest.nonempty) := @BridgeRequest.nonempty

namespace BridgeRequest

def price (t : BridgeRequest) (s : PadicSample u v 1) : ℝ :=
  s.P.log t.L (s.π ∘ t.x)

def hurdle (μ : ProductFormula.Law p) (v : Profile) (t : BridgeRequest) : ℝ :=
  due v t.L t.L' t.x t.r - awayLogMean μ t.x

variable {I : Type} [Fintype I] [DecidableEq I] (t : I → BridgeRequest)

def pi : BridgeRequest where
  X := ∀ i, (t i).X
  L := Layout.pi (fun i => (t i).L)
  L' := Layout.pi (fun i => (t i).L')
  r := ∑ i, (t i).r
  move := Move.pi fun i => (t i).move
  x := tpi (fun i => (t i).x)
  nz := by
    choose j hj using fun i => Function.ne_iff.mp (t i).nz
    exact Function.ne_iff.mpr ⟨j, Finset.prod_ne_zero_iff.mpr fun i _ => hj i⟩

lemma price_pi (s : PadicSample u v 1) :
    (pi t).price s = ∑ i, (t i).price s := by
  dsimp [price, pi]
  rw [show s.π ∘ tpi (fun i => (t i).x) = tpi (fun i => s.π ∘ (t i).x) by ext; simp]
  exact s.P.log_prod _ (fun i => s.conjugated_ne (t i).nz)

omit [UltrametricAbsoluteValue ℂ]

lemma lmax_pi (w : Place) :
    w.lmax (pi t).x ≤ ∑ i, w.lmax (t i).x := by
  refine w.lmax_le (pi t).nz fun j => ?_
  change w.abv (∏ i, (t i).x (j i)) ≤ _
  rw [map_prod, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => w.abv.nonneg _) (fun _ _ => w.le_exp_lmax ..)

lemma arch_pi (σ : Arch) :
    Real.log (eu (σ ∘ (pi t).x)) = ∑ i, Real.log (eu (σ ∘ (t i).x)) := by
  change Real.log (eu (σ ∘ tpi (fun i => (t i).x))) = _
  rw [show σ ∘ tpi (fun i => (t i).x) = tpi (fun i => σ ∘ (t i).x) by ext; simp,
    eu_tpi, Real.log_prod (fun i _ => (eu_pos (conjugated_ne σ (t i).nz)).ne')]

lemma bill_pi (μ : ProductFormula.Law p) :
    awayLogMean μ (pi t).x ≤ ∑ i, awayLogMean μ (t i).x := by
  unfold awayLogMean
  rw [Finset.sum_add_distrib, ← mean_sum, ← mean_sum]
  exact add_le_add (congrArg _ (funext (arch_pi t))).le
    (μ.unpaid_mono (.lmax _) (.sum _ fun _ _ => .lmax _) (fun _ => lmax_pi t _))

lemma hurdle_pi (μ : ProductFormula.Law p) (v : Profile) :
    ∑ i, (t i).hurdle μ v ≤ (pi t).hurdle μ v := by
  unfold hurdle
  rw [Finset.sum_sub_distrib]
  refine sub_le_sub (le_of_eq ?_) (bill_pi t μ)
  have e (L : ∀ i, Layout Plane (t i).X) :
      ice v (Layout.pi L) (tpi (fun i => (t i).x)) = ∑ i, ice v (L i) (t i).x := by
    unfold ice
    rw [v.prod, Real.log_prod (fun i _ => (ice_pos_exp _ _ (t i).nz).ne')]
  simp only [pi, due, e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

end BridgeRequest

/-! ## Feasibility -/

def BridgeFeasible (μ : ProductFormula.Law p) (u : LocalPriceExtension p) (v : Profile) (f : PadicSample u v 1 → ℝ) : Prop :=
  ∃ (t : BridgeRequest) (g : ProductFormula.PadicAlgEquiv p → ℝ), LogBoundedCylinder g ∧ μ.paid g ≤ t.hurdle μ v ∧
    ∀ s : PadicSample u v 1, t.price s ≤ f s + g s.σ

namespace BridgeFeasible

lemma via {f : PadicSample u v 1 → ℝ} {g} (hg : LogBoundedCylinder g)
    (h : ∀ s, g s.σ - μ.paid g ≤ f s) : BridgeFeasible μ u v f := by
  refine ⟨BridgeRequest.pi (Empty.elim), _, hg.neg.add (.const (μ.paid g)), ?_, ?_⟩
  · rw [mean_add, mean_neg, μ.paid_const, neg_add_cancel]
    simpa using BridgeRequest.hurdle_pi Empty.elim μ v
  · intro s
    simp only [BridgeRequest.price_pi, Finset.univ_eq_empty, Finset.sum_empty]
    linarith only [h s]

lemma positive {f} (h : ∀ s, 0 ≤ f s) : BridgeFeasible μ u v f :=
  via (.const 0) (fun s => by simpa using h s)

lemma bound (x : ℂ) :
    ∃ c, BridgeFeasible μ u v (fun s => c - |(ProductFormula.padicPlace s.σ).log x|) :=
  ⟨μ.paid (fun σ => |(ProductFormula.padicPlace σ).log x|),
    via (LogBoundedCylinder.log x).abs.neg (fun s => by rw [mean_neg]; simp)⟩

lemma add {f g} (hf : BridgeFeasible μ u v f) (hg : BridgeFeasible μ u v g) : BridgeFeasible μ u v (fun s => f s + g s) := by
  obtain ⟨t,a,ha,la,pa⟩ := hf
  obtain ⟨u',b,hb,lb,pb⟩ := hg
  refine ⟨BridgeRequest.pi (cond · t u'), _, ha.add hb, ?_, fun s => ?_⟩
  · rw [mean_add]
    refine le_trans ?_ (BridgeRequest.hurdle_pi _ μ v)
    rw [Fintype.sum_bool]
    exact add_le_add la lb
  · rw [BridgeRequest.price_pi, Fintype.sum_bool, add_add_add_comm (f s)]
    exact add_le_add (pa s) (pb s)

lemma consistent (hc : SatisfiesBridgeBound μ u v) : ¬ BridgeFeasible μ u v (fun _ => -1) := by
  rintro ⟨t,g,hg,le,h⟩
  have k := hc t.move t.nz ((LogBoundedCylinder.const (-1)).add hg) h
  rw [mean_add, μ.paid_const] at k
  unfold BridgeRequest.hurdle at le
  linarith only [k, le]

lemma ticket (t : BridgeRequest) :
    BridgeFeasible μ u v (fun s => t.price s - t.hurdle μ v) :=
  ⟨t, _, .const (t.hurdle μ v), (μ.paid_const _).le, fun _ => (sub_add_cancel ..).ge⟩

end BridgeFeasible

/-- Adapt Haar's extension to the case of all our places finite,
using 1 for the order unit. Trick: add a dummy point of unit mass
over an archimedean place. -/
lemma realize (hc : SatisfiesBridgeBound μ u v) :
    ∃ M : (PadicSample u v 1 → ℝ) →ₗ[ℝ] ℝ, M (fun _ => 1) = 1 ∧
      ∀ {f}, PadicSampleLogBounded f → BridgeFeasible μ u v f → 0 ≤ M f := by
  let π : Option (PadicSample u v 1) → Place :=
    fun o => o.elim (.arch 1) (fun s => ProductFormula.padicPlace s.σ)
  obtain ⟨M,hM,pos⟩ := extension π (fun f => BridgeFeasible μ u v (fun s => f (some s) + f none))
    (fun h => BridgeFeasible.positive (fun _ => add_nonneg (h _) (h _)))
    (fun {f g} hf hg => by
      simp_rw [add_add_add_comm (f (some _)) (g (some _))]
      exact hf.add hg)
    (fun x => by
      obtain ⟨c,h⟩ := BridgeFeasible.bound (μ := μ) (u := u) (v := v) x
      refine ⟨c + |(π none).log x|, ?_⟩
      convert h using 1
      funext
      dsimp only
      rw [show (π (some _)).a = 0 from rfl, show (π none).a = 1 from rfl,
        mul_zero, zero_sub, mul_one, add_sub_cancel_right, add_comm]
      rfl)
    (fun h => BridgeFeasible.consistent hc (by simpa [π, ProductFormula.padicPlace] using h))
  let lift : (PadicSample u v 1 → ℝ) →ₗ[ℝ] Option (PadicSample u v 1) → ℝ :=
    { toFun := fun f o => o.elim 0 f
      map_add' := fun _ _ => funext fun o => by cases o; exact (add_zero _).symm; rfl
      map_smul' := fun c _ => funext fun o => by cases o; exact (smul_zero c).symm; rfl }
  have light {f} (hf : PadicSampleLogBounded f) : LogBoundedOn π (lift f) := by
    obtain ⟨g,hg,nn,h⟩ := hf.exists_global
    refine (hg.comp π).mono_abs ?_
    rintro (_ | s)
    · simpa [lift] using nn (π none)
    · exact h s
  refine ⟨M.comp lift, ?_, fun hf h => pos (light hf) ?_⟩
  · change M (lift (fun _ => 1)) = _
    have hl := light (PadicSampleLogBounded.const 1)
    refine Eq.trans (le_antisymm ?_ ?_) hM <;> rw [← sub_nonneg, ← mean_sub]
    · exact pos (.sub .a hl) (BridgeFeasible.positive (by simp [lift,π,ProductFormula.padicPlace]))
    · exact pos (hl.sub .a) (BridgeFeasible.positive (by simp [lift,π,ProductFormula.padicPlace]))
  · simpa [lift] using h

/-! ## All temperatures -/

def dilateSample (hv : TightConic v) {g : ℝ} (hg : 0 < g) (s : PadicSample u v 1) : PadicSample u v g :=
  ⟨s.σ, _, s.friendly.dilate hg (mul_one _).symm (cold_resize hv hg)⟩

theorem exists_jointMean (hv : TightConic v) (ℬ : PadicJointMean μ u v 1) :
    ∀ g : ℝ, 0 < g → Nonempty (PadicJointMean μ u v g) := by
  intro g hg
  refine ⟨{
    paid := ℬ.paid.comp (LinearMap.funLeft ℝ ℝ (dilateSample hv hg))
    nonneg := fun {f} hf h => ℬ.nonneg (hf.comp (dilateSample hv hg)) (fun _ => h _)
    project := ℬ.project
    bridge := ?_ }⟩
  intro X _ _ L L' r h x hx
  have h' : Move 1 (L.map (g⁻¹ • ·)) (L'.map (g⁻¹ • ·)) (g⁻¹*r) := by
    simpa using move_map h (inv_pos.mpr hg) (inv_mul_cancel₀ hg.ne').symm 0
  change due v L L' x r ≤ ℬ.paid (fun s => (dilateSample hv hg s).P.log L (s.π ∘ x)) + _
  rw [← due_resize hv hg hx]
  refine (mul_le_mul_of_nonneg_left (ℬ.bridge h' x hx) hg.le).trans_eq ?_
  simp only [one_mul, mul_add, dilateSample, NonarchimedeanPrice.dilate_log, mean_const_mul]

theorem adjustable_of_bridge_bound (hv : TightConic v)
    (first : ProductFormula.Adjustable (fun μ : ProductFormula.Law p => Places.Source v μ.toLaw))
    (hc : ∀ μ, SatisfiesBridgeBound μ u v) : ProductFormula.Adjustable (HasLocalCouplings u v) := by
  intro μ₀
  obtain ⟨μ,first,height,mass⟩ := first μ₀
  obtain ⟨M,h1,pos⟩ := realize (hc μ)
  have const (c : ℝ) : M (fun _ => c) = c := by
    simpa [h1] using mean_const_mul M c (fun _ => 1)
  have nn {f} (hf : PadicSampleLogBounded f) (h : ∀ s, 0 ≤ f s) : 0 ≤ M f :=
    pos hf (BridgeFeasible.positive h)
  let push := M.comp (LinearMap.funLeft ℝ ℝ PadicSample.σ)
  have proj {f} (hf : LogBoundedCylinder f) : push f = μ.paid f := by
    have ge {g} (hg : LogBoundedCylinder g) : μ.paid g ≤ push g := by
      change _ ≤ M (fun s => g s.σ)
      rw [← const (μ.paid g), ← sub_nonneg, ← mean_sub]
      exact pos ((hg.light.comp _).sub (PadicSampleLogBounded.const _)) (BridgeFeasible.via hg (fun _ => le_rfl))
    refine (ge hf).antisymm' ?_
    simpa only [mean_neg, neg_le_neg_iff] using ge hf.neg
  let ν : ProductFormula.Law p := { μ with
    paid := push
    paid_nonneg := fun {_} hf h => nn (hf.comp _) (fun _ => h _)
    prod := fun x => by rw [proj (.log _)]; exact μ.prod x }
  refine ⟨ν, ⟨?_, ?_⟩, Eq.trans ?_ height, ?_⟩
  · intro t ht
    obtain ⟨B⟩ := first t ht
    refine ⟨{ B with bridge := ?_ }⟩
    intro X _ _ L L' r h x hx
    refine (B.bridge h x hx).trans_eq ?_
    exact congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl
      (congrArg₂ (· + ·) (proj (.lmax x)).symm rfl))
  · refine exists_jointMean hv {
      paid := M
      nonneg := nn
      project := fun _ => rfl
      bridge := ?_ }
    intro X _ _ L L' r h x hx
    let t : BridgeRequest := ⟨X, L, L', r, h, x, hx⟩
    rw [one_mul, ← sub_le_iff_le_add]
    change t.hurdle μ v ≤ _
    rw [← const (t.hurdle μ v), ← sub_nonneg, ← mean_sub]
    exact pos ((PadicSampleLogBounded.price ..).sub (PadicSampleLogBounded.const _)) (BridgeFeasible.ticket t)
  · ext x
    exact congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (proj ((LogBoundedCylinder.log x).max (.const 0))) rfl)
  · intro s t ht he
    refine Eq.trans ?_ (mass s t ht he)
    refine proj ⟨(ProductFormula.PadicLogBounded.const 1).indicator s, t, ht, fun σ τ h => ?_⟩
    have e : σ ∈ s ↔ τ ∈ s := ⟨he σ τ h, he τ σ (fun x hx => (h x hx).symm)⟩
    by_cases hs : σ ∈ s
    · simp [hs, e.mp hs]
    · simp [hs, e.not.mp hs]

end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.ProductFormulaCouplings
section

/-!
# Archimedean and p-adic couplings from a product-formula law

At an embedding over p, bound the local price by a function constant on
norm-equivalent embeddings. Tensor spanning then supplies the local
bridge inequality used to construct the p-adic coupling.

The argument adapts `Schanuel.Places.Existence`.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places Coupling Filter Topology

variable {p : ℕ} [Fact p.Prime] {X I J : Type} {v : Profile} {x : X → ℂ}
  {f : ProductFormula.PadicAlgEquiv p → ℝ} {t : Tags} {L L' : Layout Plane X} {r b ε : ℝ}

lemma mapped_nz (σ : ProductFormula.PadicAlgEquiv p) (hx : x ≠ 0) : σ ∘ x ≠ 0 :=
  fun h => hx (funext fun i => σ.injective ((congrFun h i).trans (map_zero σ).symm))

lemma taggedₚ [Finite X] (x : X → ℂ) :
    ∃ t : Tags, ∀ σ τ : ProductFormula.PadicAlgEquiv p, CompatibleEmbeddings t σ τ →
      ∃ g : Arch, Fix g ∧ ∀ i, σ (g (x i)) = τ (x i) := by
  obtain ⟨t,tag⟩ := tagged x
  refine ⟨t, fun σ τ h => ?_⟩
  have nz : t.Pair (σ.trans σ.symm) (τ.trans σ.symm) := by
    have h' : σ.symm ((σ ∘ t.read) ⬝ᵥ (τ ∘ t.emit)) ≠ 0 :=
      (map_ne_zero _).mpr h
    simpa [Tags.Pair, dotProduct] using h'
  obtain ⟨g,hg,e⟩ := tag _ _ nz
  exact ⟨g,hg,fun i => σ.symm.injective (e i)⟩

section
variable [Fintype X] [Nonempty X]

def Major (v : Profile) (L : Layout Plane X) (x : X → ℂ) (f : ProductFormula.PadicAlgEquiv p → ℝ) : Prop :=
  ∀ {σ P}, AdmissiblePadicPrice P v σ → P.log L (σ ∘ x) ≤ f σ

lemma lower (hv : GlobalPadicProfile p v) (hx : x ≠ 0) (h : Major v L x f) (σ : ProductFormula.PadicAlgEquiv p) :
    (ProductFormula.padicPlace σ).lmax x ≤ f σ := by
  obtain ⟨P,hP⟩ := hv.prices σ
  refine le_trans ?_ (h hP)
  refine (ProductFormula.padicPlace σ).lmax_le hx (fun i => ?_)
  rw [P.exp_log L (mapped_nz σ hx)]
  exact (Real.rpow_one _).ge.trans (P.lower _ (σ ∘ x) i)

lemma major_of_warm [UltrametricAbsoluteValue ℂ] {u : LocalPriceExtension p} (hv : GlobalPadicProfile p v)
    (h : ∀ s : PadicSample u v 1, s.P.log L (s.π ∘ x) ≤ f s.σ) :
    Major v L x f := by
  intro σ P like
  have fr : LocalProfileBound (u.up P) v (u.emb σ) ⊤ := by
    constructor
    intro Y _ _ M y hy
    change (u.up P).ρ M (u.ι ∘ σ ∘ y) ≤ _ * vectorSupNorm (u.ι ∘ σ ∘ y) ^ (1:ℝ)
    rw [u.eq, u.eu_up]
    exact (hv.extend like).upper M hy
  exact le_trans (congrArg Real.log (u.eq P L (σ ∘ x))).ge (h ⟨σ,_,fr⟩)

/-- Symmetric means depending only on the norm, not an embedding at a
given place. -/
def EvenCost (f : ProductFormula.PadicAlgEquiv p → ℝ) : Prop :=
  ∀ σ τ : ProductFormula.PadicAlgEquiv p, (∀ z, ‖σ z‖ = ‖τ z‖) → f σ = f τ

lemma symmetrize (hv : GlobalPadicProfile p v) (hx : x ≠ 0) (h : Major v L x f) (hf : LogBoundedCylinder f) :
    ∃ g, Major v L x g ∧ LogBoundedCylinder g ∧ EvenCost g ∧ ∀ σ, g σ ≤ f σ := by
  let B (σ : ProductFormula.PadicAlgEquiv p) := f '' {τ | ∀ z, ‖τ z‖ = ‖σ z‖}
  have self (σ) : f σ ∈ B σ := ⟨σ,fun _ => rfl,rfl⟩
  let g σ := sInf (B σ)
  have bound {σ P} (like : AdmissiblePadicPrice P v σ) : ∀ b ∈ B σ, P.log L (σ ∘ x) ≤ b := by
    rintro _ ⟨τ,m,rfl⟩
    let e := τ.symm.trans σ
    have eq (z) : σ z = e (τ z) := by simp [e]
    have iso z : UltrametricAbsoluteValue.ν (e z) = UltrametricAbsoluteValue.ν z := by
      obtain ⟨z,rfl⟩ := τ.surjective z
      rw [← eq]
      exact (m z).symm
    have hl : AdmissiblePadicPrice (P.restrict e iso) v τ :=
      (localProfileBound_restrict_iff ..).mpr (like.congr (fun z _ => eq z))
    rw [show σ ∘ x = e ∘ τ ∘ x from funext fun _ => eq _]
    exact h hl
  have hm : Major v L x g :=
    fun {σ _} like => le_csInf ⟨_,self σ⟩ (bound like)
  have le (σ) : g σ ≤ f σ := by
    obtain ⟨P,like⟩ := hv.prices σ
    exact csInf_le ⟨_,fun _ hb => bound like _ hb⟩ (self σ)
  refine ⟨g, hm, ⟨(LogBoundedOn.lmax x).sandwich hf.light (lower hv hx hm) le, ?_⟩, ?_, le⟩
  · obtain ⟨s,hs,hv⟩ := hf.view
    have sub (σ σ' : ProductFormula.PadicAlgEquiv p) (e : ∀ z ∈ s, σ z = σ' z) : B σ ⊆ B σ' := by
      rintro _ ⟨τ,m,rfl⟩
      refine ⟨σ'.trans (σ.symm.trans τ), fun z => ?_, hv _ _ (fun z hz => ?_)⟩
      · simpa using m (σ.symm (σ' z))
      · simp [← e z hz]
    exact ⟨s,hs,fun _ _ e => congrArg sInf ((sub _ _ e).antisymm
      (sub _ _ fun z hz => (e z hz).symm))⟩
  · intro σ τ e
    simp only [g,B,e]

structure Match (v : Profile) (L : Layout Plane X) (x : X → ℂ) (f : ProductFormula.PadicAlgEquiv p → ℝ)
    (t : Tags) : Prop where
  icy {σ τ : ProductFormula.PadicAlgEquiv p} : CompatibleEmbeddings t σ τ → v.ρ L (σ.symm ∘ τ ∘ x) = v.ρ L x
  cap {σ τ P} : CompatibleEmbeddings t σ τ → AdmissiblePadicPrice P v σ → P.log L (τ ∘ x) ≤ f τ

lemma match_exists (hv : GlobalPadicProfile p v) (h : Major v L x f) (hf : LogBoundedCylinder f) :
    ∃ t, Match v L x f t := by
  obtain ⟨s,hs,view⟩ := hf.view
  have := hs.fintype
  obtain ⟨t,tag⟩ := taggedₚ (p := p) (Sum.elim x (Subtype.val : s → ℂ))
  refine ⟨t, ?_, ?_⟩
  · intro σ τ pair
    obtain ⟨g,hg,e⟩ := tag _ _ pair
    rw [← show g ∘ x = σ.symm ∘ τ ∘ x from funext fun i => σ.eq_symm_apply.mpr (e (.inl i))]
    exact hv.invariant L x hg
  · intro σ τ P pair like
    obtain ⟨g,hg,e⟩ := tag _ _ pair
    rw [← show (g.trans σ) ∘ x = τ ∘ x from funext fun i => e (.inl i),
      ← view (g.trans σ) τ (fun z hz => e (.inr ⟨z,hz⟩))]
    exact h (σ := g.trans σ) (like.congr (fun z hz => congrArg σ (hg z hz).symm))

end

section
variable [Finite X] [Nonempty X]

lemma ice_smul (v : Profile) (L : Layout Plane X) (x : X → ℂ) {c : ℂ} (hc : c ≠ 0) :
    ice v L (c • x) = ice v L x := by
  refine congrArg Real.log (le_antisymm (v.smul_le ..) ?_)
  simpa [hc] using v.smul_le L (c • x) c⁻¹

lemma extract (v : Profile) {s : Finset Plane} (hs : L.supp ⊆ s)
    (hx : x ≠ 0)
    [Fintype J] [Nonempty J] {d : ℝ} (hd : Fintype.card J ≤ Real.exp d)
    {c : J → ℂ} {y : J → X → ℂ} (eq : x = ∑ j, c j • y j) :
    ∃ j, c j ≠ 0 ∧ y j ≠ 0 ∧ ice v L x ≤ ice v L (y j) + v.overhead s * d := by
  obtain ⟨j,h⟩ := v.sum hs (fun j => c j • y j)
  rw [← eq, mul_comm (v.overhead s), Real.rpow_mul (by norm_num), rpow_bits] at h
  have hp := ice_pos_exp v L hx
  have nz : c j • y j ≠ 0 := by
    intro e
    rw [e,v.zero,zero_mul] at h
    exact hp.not_ge h
  obtain ⟨hc,hy⟩ := smul_ne_zero_iff.mp nz
  refine ⟨j,hc,hy,(Real.log_le_log hp h).trans ?_⟩
  rw [← ice_smul v L _ hc, Real.log_mul (ice_pos_exp v L nz).ne' (by positivity),
    Real.log_rpow (by positivity)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Real.log_le_iff_le_exp (by positivity)).mpr hd) (v.overhead_nn s))

lemma ice_tpi [Fintype I] (v : Profile) (L : Layout Plane X)
    {z : I → X → ℂ} (hz : ∀ i, z i ≠ 0) :
    ice v (Layout.pi fun _ : I => L) (tpi z) = ∑ i, ice v L (z i) := by
  unfold ice
  rw [v.prod, Real.log_prod (fun i _ => (ice_pos_exp v L (hz i)).ne')]

end

section
variable [Fintype X] [Nonempty X]

lemma seed_S (hv : GlobalPadicProfile p v) (h : Move 1 L L' r) (hx : x ≠ 0)
    (int : ∃ n : ℕ, ∀ w, IsIntegral ℤ ((p : ℂ) ^ n * x w)) :
    ∃ (σ : ProductFormula.PadicAlgEquiv p) (P : NonarchimedeanPrice ℂ_[p] 1) (τ : Arch), AdmissiblePadicPrice P v σ ∧
      due v L L' x r ≤ P.log L (σ ∘ x) + Real.log (eu (τ ∘ x)) := by
  obtain ⟨n,hn⟩ := int
  let c : ℂ := (p : ℂ) ^ n
  have hp := (Fact.out : p.Prime).pos
  have hc : c ≠ 0 := pow_ne_zero n (by exact_mod_cast hp.ne')
  obtain ⟨σ,P,τ,like,h⟩ := hv.weak h (smul_ne_zero hc hx) hn
  refine ⟨σ,P,τ,like,?_⟩
  unfold due at h ⊢
  rw [ice_smul _ _ _ hc, ice_smul _ _ _ hc,
    show σ ∘ (c • x) = σ c • (σ ∘ x) from funext fun _ => map_mul σ _ _,
    show τ ∘ (c • x) = τ c • (τ ∘ x) from funext fun _ => map_mul τ _ _,
    P.log_smul _ ((map_ne_zero _).mpr hc) (mapped_nz σ hx), one_mul, eu_smul,
    Real.log_mul (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hc))
      (eu_pos (conjugated_ne τ hx)).ne'] at h
  have debit : Real.log (UltrametricAbsoluteValue.ν (σ c)) = -Real.log ‖τ c‖ := by
    change (ProductFormula.padicPlace σ).log ((p : ℂ) ^ n) = _
    rw [Place.log_pow, ProductFormula.padicPlace_log_p]
    simp [c]
  linarith only [h, debit]

section
variable [Fintype I] [DecidableEq I] {y : (I → X) → ℂ} {s : Finset Plane}

omit [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X] in
lemma supp_repeat (hL : L.supp ⊆ s) :
    (Layout.pi fun _ : I => L).supp ⊆ s :=
  Set.Subset.trans (Layout.supp_pi _) (Set.iUnion_subset fun _ => hL)

lemma cold_cost (hL : L.supp ⊆ s)
    (hm : Match v L x f t) (hx : x ≠ 0)
    (hy : HasBoundedTensorExpansion t x f b ε y) (hne : y ≠ 0) (σ : ProductFormula.PadicAlgEquiv p) :
    ice v (Layout.pi fun _ : I => L) y ≤
      Fintype.card I * ice v L x + v.overhead s * (Fintype.card I * ε) := by
  obtain ⟨K,_,_,hk,τ,c,hc,eq⟩ := hy.rep σ
  have rep : y = ∑ k, σ.symm (c k) • tpi (fun i => σ.symm ∘ τ k i ∘ x) := by
    ext w
    simpa using congrArg σ.symm (congrFun eq w)
  obtain ⟨k,hk,-,h⟩ := extract v (supp_repeat hL) hne hk rep
  have pair := (hc k ((map_ne_zero _).mp hk)).1
  have nz i : σ.symm ∘ τ k i ∘ x ≠ 0 :=
    conjugated_ne ((τ k i).trans σ.symm) hx
  rw [ice_tpi v L nz] at h
  simpa [ice,hm.icy (pair _)] using h

lemma hot_cost (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hm : Match v L x f t) (hx : x ≠ 0)
    (hy : HasBoundedTensorExpansion t x f b ε y) (hne : y ≠ 0) {σ : ProductFormula.PadicAlgEquiv p} {P} (like : AdmissiblePadicPrice P v σ) :
    P.log (Layout.pi fun _ : I => L) (σ ∘ y) ≤
      Tensor.Flat.width s * (Fintype.card I * ε) + Fintype.card I * b := by
  obtain ⟨K,_,_,hk,τ,c,hc,eq⟩ := hy.rep σ
  rw [eq]
  refine (P.log_sum_le hs (supp_repeat hL) (eq ▸ mapped_nz σ hne) ?_).trans
    (add_le_add (mul_le_mul_of_nonneg_left
      ((Real.log_le_iff_le_exp (by positivity)).mpr hk)
      (PeriodRelations.TensorCost.width_nonneg _)) le_rfl)
  intro k hk
  obtain ⟨nz,tz⟩ := smul_ne_zero_iff.mp hk
  rw [P.log_smul _ nz tz, one_mul, P.log_prod _ (fun i => mapped_nz (τ k i) hx)]
  obtain ⟨pair,bound⟩ := hc k nz
  refine le_trans (add_le_add ((Real.log_le_iff_le_exp (norm_pos_iff.mpr nz)).mpr bound)
    (Finset.sum_le_sum (fun i _ => hm.cap (pair i) like))) ?_
  simp

end

lemma afford (packing : TensorSpanning) (μ : ProductFormula.Law p) (hv : GlobalPadicProfile p v)
    (mv : Move 1 L L' r) (hx : x ≠ 0)
    (h : Major v L x f) (hf : LogBoundedCylinder f) (even : EvenCost f)
    (budget : μ.paid f + awayLogMean μ x < b) :
    due v L L' x r ≤ b := by
  classical
  obtain ⟨t,hm⟩ := match_exists hv h hf
  have fin := L.finite_supp.union L'.finite_supp
  let s := insert 0 fin.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := fun _ hz =>
    Finset.mem_insert_of_mem (fin.mem_toFinset.mpr (Or.inl hz))
  have hL' : L'.supp ⊆ s := fun _ hz =>
    Finset.mem_insert_of_mem (fin.mem_toFinset.mpr (Or.inr hz))

  -- Compare as error ε→0
  let C := 3 * v.overhead s + Tensor.Flat.width s + 1
  have lim : Tendsto (fun ε : ℝ => b + C * ε) (𝓝[>] 0) (𝓝 b) := by
    have cont : Continuous (fun ε : ℝ => b + C * ε) := by fun_prop
    simpa only [ContinuousWithinAt,mul_zero,add_zero] using
      cont.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds lim ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨I,_,_,_,J,_,_,card,y,c,hy,eq⟩ :=
    packing μ t x f b ε hx he hf.light even (lower hv hx h) budget

  -- Spanning gives a y with cold target price not too low
  have nz : tpi (fun _ : I => x) ≠ 0 := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨fun _ => k, Finset.prod_ne_zero_iff.mpr (fun _ _ => hk)⟩
  obtain ⟨j,-,hne,tall⟩ := extract v (supp_repeat hL') nz card eq
  rw [ice_tpi v L' (fun _ => hx), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at tall

  -- But packed forces both hot and cold source prices down.
  -- Weak bridge brings target price down as well.
  obtain ⟨σ,P,τ,like,pays⟩ :=
    seed_S hv (Move.pi (fun _ : I => mv)) hne (hy j).integral
  have cold := cold_cost hL hm hx (hy j) hne σ
  have hot := hot_cost hs hL hm hx (hy j) hne like
  have arch := (Real.log_le_iff_le_exp (eu_pos (conjugated_ne τ hne))).mpr ((hy j).arch τ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at pays
  unfold C
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card I by positivity)
  unfold due at pays ⊢
  linarith only [pays, tall, hot, cold, arch]

end

lemma satisfiesBridgeBound [UltrametricAbsoluteValue ℂ] (packing : TensorSpanning) (hv : GlobalPadicProfile p v)
    (u : LocalPriceExtension p) (μ : ProductFormula.Law p) : SatisfiesBridgeBound μ u v := by
  intro X _ _ L L' r mv x hx f hf bound
  obtain ⟨g,h,hg,even,le⟩ := symmetrize hv hx (major_of_warm hv bound) hf
  exact le_of_forall_gt_imp_ge_of_dense fun b budget => afford packing μ hv mv hx h hg even
    ((add_le_add (μ.paid_mono hg.light hf.light le) le_rfl).trans_lt budget)

theorem GlobalCouplingExistence.of_tensor_spanning [Arith.TransferLaws]
    (seed : JointArchimedeanPadicPrices) (packing : TensorSpanning) (extend : NonarchimedeanPriceExtension) : GlobalCouplingExistence := by
  intro p _
  obtain ⟨inst,⟨u⟩⟩ := extend p
  obtain ⟨v,hv,first⟩ := exists_globalPadicProfile seed p
  exact ⟨inst,u,v,hv.tight,hv.conic,adjustable_of_bridge_bound hv.toTightConic first (satisfiesBridgeBound packing hv u)⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

end
end
