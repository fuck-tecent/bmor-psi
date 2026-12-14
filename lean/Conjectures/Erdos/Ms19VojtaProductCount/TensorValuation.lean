import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Fields_Kaehler
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_ArithmeticJacobian_WitnessExistence
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_ArithmeticLimit_Basic
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_ArithmeticJacobian_ConjugateSequences
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_ArithmeticJacobian_LocalDeterminant
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_ArithmeticJacobian_EtaleOrbits
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_ArithmeticJacobian_ConjugateTensor
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_ArithmeticJacobian_BoundedDegree
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_Slope_TangentTensorBound
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_LogDifferential_Isometry
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_InvariantTheory_TensorCertificate

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Limit Fields

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

structure Packet (G K : Type) [Group G] [Field K] where
  E : Type
  [fieldE : Field E]
  [charE : CharZero E]
  [fgE : Algebra.EssFiniteType ℚ E]
  [act : MulSemiringAction G E]
  θ : G → K →+* E
  smul_θ (g h z) : g • θ h z = θ (g * h) z
  L : Type
  [fieldL : Field L]
  [charL : CharZero L]
  [alg : Algebra L E]
  [finite : FiniteDimensional L E]
  fixed (z : E) : (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E)

namespace Packet
instance projectLimitFieldsfieldE : (fun {α : Sort _} (_ : α) => α) @fieldE := @fieldE
instance projectLimitFieldscharE : (fun {α : Sort _} (_ : α) => α) @charE := @charE
instance projectLimitFieldsfgE : (fun {α : Sort _} (_ : α) => α) @fgE := @fgE
instance projectLimitFieldsact : (fun {α : Sort _} (_ : α) => α) @act := @act
instance projectLimitFieldsfieldL : (fun {α : Sort _} (_ : α) => α) @fieldL := @fieldL
instance projectLimitFieldscharL : (fun {α : Sort _} (_ : α) => α) @charL := @charL
instance projectLimitFieldsalg : (fun {α : Sort _} (_ : α) => α) @alg := @alg
instance projectLimitFieldsfinite : (fun {α : Sort _} (_ : α) => α) @finite := @finite

end Packet

open IntermediateField OAI.NumberTheory.Transcendence.Fields

variable {U : Type} [Field U] [CharZero U]

private lemma capture (F k : IntermediateField ℚ U) (hF : F.FG) :
    ∃ k₀ : IntermediateField ℚ U, k₀.FG ∧ k₀ ≤ k ∧
      ∀ {I : Type} (x : I → U), (∀ i, x i ∈ k₀ ⊔ F) →
        AlgebraicIndependent k₀ x → AlgebraicIndependent k x := by
  let d (K : IntermediateField ℚ U) := dSpan ℚ (K : Set U)
  have hdF : (d F).FG := by
    obtain ⟨s, hs⟩ := hF
    rw [← hs]
    unfold d
    rw [dSpan_adjoin]
    exact Submodule.fg_span (s.finite_toSet.image _)

  obtain ⟨s, hs⟩ : (d F ⊓ d k).FG := hdF.of_le inf_le_left
  have h : Submodule.span U (s : Set _) ≤ d k := hs.symm ▸ inf_le_right
  obtain ⟨t, ht, hst⟩ := Submodule.subset_span_finite_of_subset_span (Submodule.span_le.mp h)
  obtain ⟨a, ha, hf, he⟩ := t.finite_toSet.exists_subset_finite_image_eq ht
  let k₀ := adjoin ℚ a
  have hk : k₀ ≤ k := adjoin_le_iff.mpr ha
  have h₀ : d F ⊓ d k ≤ d k₀ := by
    rw [← hs]
    unfold d k₀
    rw [dSpan_adjoin, dSpan, he]
    exact Submodule.span_le.mpr hst

  have h₁ : d (k₀ ⊔ F) ⊓ d k = d k₀ := by
    rw [show d (k₀ ⊔ F) = d k₀ ⊔ d F from dSpan_sup ..,
      sup_inf_assoc_of_le _ (dSpan_mono hk), sup_eq_left.mpr h₀]
  refine ⟨k₀, fg_adjoin_of_finite hf, hk, fun {I} x hm hx => ?_⟩
  rw [ai_field_iff] at hx ⊢
  have hx' : dSpan ℚ (Set.range x) ≤ d (k₀ ⊔ F) :=
    dSpan_mono (Set.range_subset_iff.mpr hm)
  exact ⟨hx.1, fun _ l r => hx.2 l ((le_inf (l.trans hx') r).trans h₁.le)⟩

private abbrev overQ (k : Subfield U) : IntermediateField ℚ U :=
  k.toIntermediateField fun q =>
    show (q : U) ∈ k from map_ratCast k.subtype q ▸ (q : k).property

variable {R : Type} [Field R] [CharZero R]

private lemma factor (r : R →+* U) {L : Type} [Field L] [CharZero L]
    (f : L →+* U) (hf : ∀ x, f x ∈ Set.range r) :
    ∃ ψ : L →+* R, ∀ x, r (ψ x) = f x := by
  let e := AlgEquiv.ofInjectiveField r.toRatAlgHom
  let g := f.toRatAlgHom.codRestrict r.toRatAlgHom.range hf
  exact ⟨(e.symm.toAlgHom.comp g).toRingHom, fun x =>
    congrArg Subtype.val (e.apply_symm_apply (g x))⟩

variable {G K : Type} [Group G] [MulSemiringAction G U]

private lemma augment (B : Subfield U) (F : Subfield U) [IsInvariantSubfield G F]
    [Algebra.EssFiniteType ℚ F] (hF : F ≤ B)
    (k : IntermediateField ℚ U) (hb : k ≤ overQ B)
    (hk : ∀ x ∈ k, ∀ g : G, g • x = x) :
    ∃ E : Subfield U, Algebra.EssFiniteType ℚ E ∧ IsInvariantSubfield G E ∧
      F ≤ E ∧ E ≤ B ∧
      ∀ {I : Type} (x : I → U), (∀ i, x i ∈ E) →
        AlgebraicIndependent (↥(k ⊓ overQ E)) x → AlgebraicIndependent k x := by
  have fg : (overQ F).FG := essFiniteType_iff.mp (inferInstanceAs (Algebra.EssFiniteType ℚ F))
  obtain ⟨k₀, fg₀, hk₀, h⟩ := capture _ k fg
  let e := k₀ ⊔ overQ F
  have left : k₀ ≤ e := le_sup_left
  have right : overQ F ≤ e := le_sup_right
  refine ⟨e.toSubfield, essFiniteType_iff.mpr (fg_sup fg₀ fg), ⟨?_⟩, right,
    show e ≤ overQ B from sup_le (hk₀.trans hb) hF, fun x hx hx' =>
      h x hx (algebraicIndependent_mono_base hx' (le_inf hk₀ left))⟩
  intro g x hx
  suffices e ≤ e.comap (MulSemiringAction.toRingHom G U g).toRatAlgHom from this hx
  refine sup_le (fun y hy => ?_) (fun _ hy => right (IsInvariantSubfield.smul_mem g hy))
  change g • y ∈ e
  rw [hk y (hk₀ hy)]
  exact left hy

variable [Finite G] [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]

lemma exists_packet
    (r : R →+* U) (hr : ∀ x, (∀ g : G, g • x = x) ↔ x ∈ Set.range r)
    (θ : G → K →+* U) (hθ : ∀ g h x, g • θ h x = θ (g * h) x)
    (B : Subfield U) (hb : ∀ g x, θ g x ∈ B)
    (k : Subfield R) (hk : ∀ x ∈ k, r x ∈ B)
    (u : R) (hu : r u ∈ B) :
    ∃ (W : Packet G K) (φ : W.E →+* U) (ψ : W.L →+* R),
      (∀ x, φ x ∈ B) ∧
      (∀ (g : G) x, φ (g • x) = g • φ x) ∧
      (∀ g x, φ (W.θ g x) = θ g x) ∧
      (∀ x, r (ψ x) = φ (algebraMap W.L W.E x)) ∧
      u ∈ Set.range ψ ∧
      ∀ {I : Type} (x : I → W.L), AlgebraicIndependent (k.comap ψ) x →
        AlgebraicIndependent k (ψ ∘ x) := by

  obtain ⟨F, _, _, hθF, huF, hFB⟩ :=
    OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.stable θ hθ (r u) ((hr _).mpr ⟨_, rfl⟩) B hb hu
  let kU := (overQ k).map r.toRatAlgHom
  have hkU : kU ≤ overQ B := map_le_iff_le_comap.mpr hk
  have hfix : ∀ x ∈ kU, ∀ g : G, g • x = x := by
    rintro _ ⟨y, _, rfl⟩
    exact (hr _).mpr ⟨y, rfl⟩
  obtain ⟨E, _, _, hFE, hEB, hai⟩ := augment B F hFB kU hkU hfix

  let L := FixedPoints.subfield G (↥E)
  let f := E.subtype.comp L.subtype
  obtain ⟨ψ, hψ⟩ := factor r f fun x =>
    (hr _).mp (fun g => congrArg Subtype.val (x.property g))
  have lift {z : R} (hz : r z ∈ E) : z ∈ Set.range ψ := by
    let y : L := ⟨⟨_, hz⟩, fun g => Subtype.ext ((hr _).mpr ⟨_, rfl⟩ g)⟩
    exact ⟨y, r.injective (hψ y)⟩
  let W : Packet G K := {
    E := E
    θ g := (θ g).codRestrict E (fun x => hFE (hθF g x))
    smul_θ g h x := Subtype.ext (hθ g h x)
    L := L
    fixed x := ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
  }
  refine ⟨W, E.subtype, ψ, fun x => hEB x.property, fun _ _ => rfl, fun _ _ => rfl,
    hψ, lift (hFE huF), ?_⟩

  intro I x hx
  let ι := (r.comp ψ).toRatAlgHom
  change AlgebraicIndependent (overQ (k.comap ψ)) x at hx
  change AlgebraicIndependent (overQ k) _
  apply (ai_map_iff r.toRatAlgHom).mp
  have mem (y : L) : ι y ∈ E := by
    show r (ψ y) ∈ E
    rw [hψ]
    exact y.val.property
  refine hai (ι ∘ x) (fun i => mem (x i)) (algebraicIndependent_mono_base ((ai_map_iff ι).mpr hx) ?_)
  rintro _ ⟨⟨z, hz, rfl⟩, hE⟩
  obtain ⟨y, rfl⟩ := lift hE
  exact ⟨y, hz, rfl⟩

end OAI.NumberTheory.EffectiveVojta.Transfer

end

-- Tensor Valuation

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Packet

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian MeasureTheory

variable {G K I : Type} [Group G] [Field K] (W : Packet G K)

instance : Countable W.E := OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.countable W.E
instance : Countable W.L := ((algebraMap (Packet.L W) (Packet.E W))).injective.countable

section Spot

variable (w : AbsoluteValue W.E ℝ) (hw : IsNonarchimedean w) (τ : ℝ) (g : G)

def Covers (x : I → K) (p : ℝ) : Prop :=
  0 ≤ p ∧
    (0 < τ →
     ¬ (∀ a, Real.log (w (tests (fun h i => W.θ h (x i)) a)) = 0) →
     (∃ t, Real.log (w ((algebraMap (Packet.L W) (Packet.E W)) t)) = -τ) ∧
     (∀ i, Real.log (w (W.θ g (x i))) ≠ 0 → τ ≤ p) ∧
     ∀ z, (∀ h : G, (∀ y, h • W.θ g y = W.θ g y) → h • z = z) →
       Real.log (w z) < τ → Real.log (w z) ≤ p)

private def ball : Set (Derivation ℚ W.L W.L) :=
  {d | ∀ z, (τ = 0 ∨ w ((algebraMap (Packet.L W) (Packet.E W)) z) = 1) → w ((algebraMap (Packet.L W) (Packet.E W)) (d z / z)) ≤ 1}

include hw in
private lemma ball_integral {d} (hd : d ∈ W.ball w τ)
    (z) (hz : w ((algebraMap (Packet.L W) (Packet.E W)) z) ≤ 1) :
    w (extend W.E d (KaehlerDifferential.D ℚ W.E ((algebraMap (Packet.L W) (Packet.E W)) z))) ≤ 1 := by
  rw [extend_D]
  have unit y (hy : w ((algebraMap (Packet.L W) (Packet.E W)) y) = 1) : w ((algebraMap (Packet.L W) (Packet.E W)) (d y)) ≤ 1 := by
    have h := hd y (Or.inr hy)
    rwa [map_div₀, map_div₀, hy, div_one] at h
  rcases hz.eq_or_lt with h|h
  · exact unit z h
  have h1 : w ((algebraMap (Packet.L W) (Packet.E W)) (z + 1)) = 1 := by
    rw [map_add, map_one, hw.add_eq_right_of_lt w.map_neg, map_one]
    rwa [map_one]
  simpa only [map_add, d.map_one_eq_zero, add_zero] using unit _ h1

private lemma powers (pos : 0 < τ)
    (gap : ∀ z, Real.log (w ((algebraMap (Packet.L W) (Packet.E W)) z)) ≤ 0 ∨ τ ≤ Real.log (w ((algebraMap (Packet.L W) (Packet.E W)) z)))
    {t} (he : Real.log (w ((algebraMap (Packet.L W) (Packet.E W)) t)) = -τ) (ht : 0 < w ((algebraMap (Packet.L W) (Packet.E W)) t))
    (z) (hz : z ≠ 0) :
    ∃ n : ℤ, w ((algebraMap (Packet.L W) (Packet.E W)) z) = w ((algebraMap (Packet.L W) (Packet.E W)) t) ^ n := by
  have hz' := w.pos ((map_ne_zero (algebraMap (Packet.L W) (Packet.E W))).mpr hz)
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico pos (Real.log (w ((algebraMap (Packet.L W) (Packet.E W)) z))) 0
  change _ ∈ Set.Ico _ _ at hn
  rw [zero_add, zsmul_eq_mul] at hn
  have h := gap (z * t ^ n)
  rw [map_mul, map_zpow₀, map_mul, map_zpow₀, Real.log_mul hz'.ne' (zpow_pos ht n).ne',
    Real.log_zpow, he, mul_neg, ← sub_eq_add_neg] at h
  refine ⟨-n, Real.log_injOn_pos hz' (zpow_pos ht _) ?_⟩
  rw [Real.log_zpow, he, Int.cast_neg, neg_mul_neg]
  exact sub_eq_zero.mp (le_antisymm (h.resolve_right hn.2.not_ge) hn.1)

private lemma unit (z : W.E) (h : Real.log (w z) = 0) (hz : z ≠ 0) :
    w z = 1 :=
  Real.log_injOn_pos (w.pos hz) (Set.mem_Ioi.mpr zero_lt_one) (h.trans Real.log_one.symm)

include hw

private lemma spot [Fintype I] [DecidableEq I] [Finite G] (nonneg : 0 ≤ τ)
    (gap : ∀ z, Real.log (w ((algebraMap (Packet.L W) (Packet.E W)) z)) ≤ 0 ∨ τ ≤ Real.log (w ((algebraMap (Packet.L W) (Packet.E W)) z)))
    (triv : ∀ q, w (algebraMap ℚ W.E q) ≤ 1)
    {x : I → K} (hx : ∀ i, x i ≠ 0) {p} (hp : W.Covers w τ g x p)
    (d : I → Derivation ℚ W.L W.L) (hd : ∀ i, d i ∈ W.ball w τ) :
    w (logdet d (fun i => W.θ g (x i))) ≤ Real.exp p := by
  have hn := Real.one_le_exp hp.1
  rcases nonneg.eq_or_lt with hτ | hτ
  ·
    refine le_trans ?_ hn
    apply DlogIsometry.det_log w hw W.L dlogIsometry triv
    intro i z
    rw [extend_dlog]
    exact hd i z (.inl hτ.symm)

  have integ i := W.ball_integral w hw τ (hd i)
  by_cases clean : ∀ a, Real.log (w (tests (fun h i => W.θ h (x i)) a)) = 0
  ·
    have hunit h i : w (W.θ h (x i)) = 1 :=
      W.unit w _ (clean (.inl (h, i))) ((map_ne_zero _).mpr (hx i))
    refine le_trans ?_ hn
    apply DlogIsometry.det_etale w hw W.L _ integ _ (hunit g)
    intro i
    apply DlogIsometry.orbit_etale w hw W.L G (fun z => (W.fixed z).mp)
    · intro h
      rw [W.smul_θ, hunit]
    · intro h
      rw [W.smul_θ]
      exact fun hne => W.unit w _ (clean (.inr (g, h * g, i))) (sub_ne_zero.mpr hne)

  obtain ⟨⟨t, he⟩, pay, round⟩ := hp.2 hτ clean
  have ht : 0 < w ((algebraMap (Packet.L W) (Packet.E W)) t) := lt_of_le_of_ne (w.nonneg _) (by
    intro h
    rw [← h, Real.log_zero] at he
    exact (neg_neg_of_pos hτ).ne he.symm)
  have hlt : w ((algebraMap (Packet.L W) (Packet.E W)) t) < 1 := (Real.log_neg_iff ht).mp (he ▸ neg_neg_of_pos hτ)
  have bounds := DlogIsometry.det_discrete w hw W.L dlogIsometry triv t ht hlt
    (W.powers w τ hτ gap he ht) _ integ (fun i => W.θ g (x i))
  rw [← Real.exp_log ht, he, Real.exp_neg, inv_inv] at bounds
  by_cases hu : ∀ i, Real.log (w (W.θ g (x i))) = 0
  · rcases le_or_gt (w (logdet d (fun i => W.θ g (x i)))) 0 with h|h
    · exact h.trans (Real.exp_pos _).le
    have hs := bounds.2 fun i => W.unit w _ (hu i) ((map_ne_zero _).mpr (hx i))
    apply (Real.log_le_iff_le_exp h).mp
    refine round _ ?_ ((Real.log_lt_iff_lt_exp h).mpr hs)
    intro h fix
    change conjugate W.fixed h _ = _
    rw [logdet_map]
    exact congrArg (logdet d) (funext fun i => fix (x i))
  · obtain ⟨i, hi⟩ := not_forall.mp hu
    exact bounds.1.trans (Real.exp_le_exp.mpr (pay i hi))

end Spot

theorem pay [Finite G] [CharZero K] {V A : Type} [MeasurableSpace V]
    (P : GloballyValuedField W.E V) (τ : V → ℝ)
    (triv : ∀ v q, P.abs v (algebraMap ℚ W.E q) ≤ 1)
    (hs : (ArithmeticLimit.restrict P (algebraMap (Packet.L W) (Packet.E W))).Steps τ)
    (hj : (ArithmeticLimit.restrict P (algebraMap (Packet.L W) (Packet.E W))).LogJac ℚ τ)
    [Fintype I] [DecidableEq I] (b : Module.Basis I K Ω[K⁄ℚ])
    (f : A → I → K) (J : A → K)
    (hf : ∀ a i, f a i ≠ 0)
    (hJ : ∀ a, J a = b.det (fun i => dlog ℚ (f a i)))
    (hn : ∀ a, J a ≠ 0)
    (C : G → V → ℝ)
    (hint : ∀ g, Integrable (C g) P.μ)
    (hC : ∀ g v, ∃ a,
      W.Covers (P.abs v) (τ v) g (f a) (C g v + Real.log (P.abs v (W.θ g (J a))))) :
    ∃ g, 0 ≤ ∫ v, C g v ∂P.μ := by
  let := Fintype.ofFinite G
  by_contra! neg
  have hneg : (∫ v, ∑ g, C g v ∂P.μ) < 0 := by
    rw [integral_finsetSum _ (fun g _ => hint g)]
    exact Finset.sum_neg (fun g _ => neg g) Finset.univ_nonempty

  obtain ⟨m, hm, localBound⟩ := exists_tensor W.fixed W.θ W.smul_θ b f J hJ hn
  let R := ArithmeticLimit.restrict P (algebraMap (Packet.L W) (Packet.E W))
  have tr v q : R.abs v (algebraMap ℚ W.L q) ≤ 1 := by
    change P.abs v ((algebraMap (Packet.L W) (Packet.E W)) _) ≤ 1
    rw [← IsScalarTower.algebraMap_apply]
    exact triv v q
  have := OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.finite_der W.L W.E
  refine hneg.not_ge (tensorBound InvariantTheory.tensorPrinciple dlogIsometry W.L V ℚ R τ
    (.of_forall tr) hs hj _ m hm _ (integrable_finsetSum _ (fun g _ => hint g)) ?_)
  filter_upwards [hs.nonneg, hs.discrete] with v nonneg gap
  refine localBound (P.abs v) (P.nonarch v) (W.ball (P.abs v) (τ v)) (fun g => C g v)
    (fun g => ?_)
  obtain ⟨a, hp⟩ := hC g v
  refine ⟨a, fun d hd => (W.spot (P.abs v) (P.nonarch v) (τ v) g nonneg gap
    (triv v) (hf a) hp d hd).trans_eq ?_⟩
  rw [Real.exp_add, Real.exp_log ((P.abs v).pos ((map_ne_zero _).mpr (hn a)))]

end OAI.NumberTheory.EffectiveVojta.Transfer.Packet

end
