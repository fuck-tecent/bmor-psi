import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationFermion
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationWick
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorBase
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-
SPDX-License-Identifier: Apache-2.0
Source: OpenAI math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changed for the platform: combined the files identified below, made instance
and proof arguments explicit and expanded local abbreviations.
-/

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Defs.lean
section TensorSourceWireGeometryDefs
section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

abbrev Distance (I : Type) := I → I → ℝ

variable {I J : Type}

def Distance.pull (d : Distance J) (f : I → J) : Distance I := fun x y => d (f x) (f y)

structure IsPseudo (d : Distance I) : Prop where
  self : ∀ x, d x x = 0
  comm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

abbrev IsPseudo.space {d : Distance I} (h : IsPseudo d) : PseudoMetricSpace I where
  dist := d
  dist_self := h.self
  dist_comm := h.comm
  dist_triangle := h.triangle

theorem isPseudo_dist (I : Type) [PseudoMetricSpace I] : IsPseudo (dist : Distance I) :=
  ⟨dist_self, dist_comm, dist_triangle⟩

def NonTree (d : Distance I) : Prop :=
  ∃ a b c e, max (d a c + d b e) (d a e + d b c) < d a b + d c e

def Between (d : Distance I) (a b z : I) (t : ℝ) : Prop :=
  d a z = t * d a b ∧ d z b = (1-t) * d a b

structure WireLaws (d : Distance I) : Prop extends IsPseudo d where

  convex : ∀ a b z a' b' z', ∀ t ∈ Set.Icc (0 : ℝ) 1,
    Between d a b z t → Between d a' b' z' t →
    d z z' ≤ (1-t) * d a a' + t * d b b'

  crossing : ∀ x y z w, ∀ t u δ : ℝ,
    0 < t → 0 < u → -(t^2+u^2) < δ → δ < t^2+u^2 → ∀ p p' m m',
    t * d x y + u * d z w ≤
    max
      (t * (d x p + d y p') + u * (d z p + d w p') + Real.sqrt (t^2+u^2+δ) * d p p')
      (t * (d x m + d y m') + u * (d w m + d z m') + Real.sqrt (t^2+u^2-δ) * d m m')

structure Family where
  good : ∀ {I : Type} [Fintype I] [Nonempty I], Distance I → Prop
  closed : ∀ (I : Type) [Fintype I] [Nonempty I], IsClosed {d : Distance I | good d}
  pull : ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance J}, good d → ∀ f : I → J, good (d.pull f)
  smul : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d →
    ∀ s : ℝ, 0 < s → good (s • d)
  insert : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d →
    ∀ a b : I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ d' : Distance (Option I), good d' ∧ d'.pull some = d ∧
      Between d' (some a) (some b) none t
  laws : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d → WireLaws d

structure Constraint (F : Family) (A : Type) where
  holds : ∀ {I : Type} [Fintype I] [Nonempty I], (A → I) → Distance I → Prop
  closed : ∀ {I : Type} [Fintype I] [Nonempty I] (i : A → I), IsClosed {d | holds i d}
  pull : ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance J} (f : I → J) (i : A → I), holds (f ∘ i) d → holds i (d.pull f)
  good : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I} {i : A → I},
    holds i d → F.good d
  insert : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I} {i : A → I},
    holds i d → ∀ a b : I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ d' : Distance (Option I), holds (some ∘ i) d' ∧ d'.pull some = d ∧
      Between d' (some a) (some b) none t

class MetricResults : Prop where

  extend (F : Family) {A : Type} (C : Constraint F A)
    {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance I} {i : A → I} (h : C.holds i d)
    (f : I → J) (hf : Function.Injective f)
    (p : J → EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 ≤ s)
    (hd : ∀ a b, d a b ≤ s * dist (p (f a)) (p (f b))) :
    ∃ d' : Distance J, C.holds (f ∘ i) d' ∧ d'.pull f = d ∧
      ∀ a b, d' a b ≤ s * dist (p a) (p b)

  plane (F : Family) {I : Type} [Fintype I] [Nonempty I] {d : Distance I}
    (hd : F.good d) (hnt : NonTree d) {J : Type} [Fintype J] [Nonempty J]
    (p : J → EuclideanSpace ℝ (Fin 2)) :
    F.good (fun x y => dist (p x) (p y))

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end TensorSourceWireGeometryDefs

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Realize.lean
section TensorSourceWireGeometryRealize
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set OAI.NumberTheory.Transcendence.Shared.SpectralBooks

variable {I J : Type}

theorem IsPseudo.nonneg {d : Distance I} (h : IsPseudo d) (x y : I) : 0 ≤ d x y := by
  let := h.space
  exact @dist_nonneg I _ x y

theorem Distance.of_pull_eq {d : Distance J} {e : Distance I} {f : I → J}
    (h : d.pull f = e) (x y : I) : d (f x) (f y) = e x y :=
  congrFun (congrFun h x) y

theorem Distance.continuous_pull (f : I → J) :
    Continuous (fun d : Distance J => d.pull f) := by unfold pull; fun_prop

def Local (F : Family) (d : Distance I) : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J] (p : J → I), F.good (d.pull p)

variable {F : Family}

theorem Local.laws {d : Distance I} (h : Local F d) : WireLaws d where
  self x := (F.laws (h ![x])).self 0
  comm x y := (F.laws (h ![x, y])).comm 0 1
  triangle x y z := (F.laws (h ![x, y, z])).triangle 0 1 2
  convex a b z a' b' z' t ht hz hz' :=
    (F.laws (h ![a, b, z, a', b', z'])).convex 0 1 2 3 4 5 t ht hz hz'
  crossing x y z w t u δ ht hu hl hr p p' m m' :=
    (F.laws (h ![x, y, z, w, p, p', m, m'])).crossing 0 1 2 3 t u δ ht hu hl hr 4 5 6 7

theorem Local.busemann [MetricSpace I] (h : Local F (dist : Distance I)) :
    SectorBusemann I :=
  fun _ _ _ _ _ _ => h.laws.convex _ _ _ _ _ _

theorem local_closed : IsClosed {d : Distance I | Local F d} := by
  simp only [Local, Set.ofPred_forall]
  exact isClosed_iInter fun J => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun p => (F.closed J).preimage (Distance.continuous_pull p)

inductive Term (I : Type) where
| leaf (i : I)
| mix (a b : Term I) (t : Icc (0 : ℝ) 1)

open Term

def height : Term I → ℕ
| .leaf _ => 0
| .mix a b _ => max (height a) (height b) + 1

structure Request (I : Type) where
  a : Term I
  b : Term I
  t : Icc (0 : ℝ) 1

def Request.z (v : Request I) := mix v.a v.b v.t

theorem Request.lt (v : Request I) :
    height v.a < height v.z ∧ height v.b < height v.z := by
  simp only [z, height]; omega

def req (v : Request I) : Set (Distance (Term I)) :=
  {d | Between d v.a v.b v.z v.t}

theorem req_closed (v : Request I) : IsClosed (req v) :=
  (isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (by fun_prop) (by fun_prop))

variable [Fintype I] [Nonempty I]

theorem satisfy_finite {d : Distance I} (hd : F.good d) {M : ℝ} (hdM : ∀ x y, d x y ≤ M)
    (s : Finset (Request I)) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (e : Distance J) (f : Term I → J),
      F.good e ∧ (∀ x y, e x y ≤ M) ∧ e.pull (f ∘ leaf) = d ∧
      ∀ v ∈ s, e.pull f ∈ req v := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hne
    · let f : Term I → I
        | .leaf i => i
        | .mix .. => Classical.arbitrary _
      exact ⟨I, inferInstance, inferInstance, d, f, hd, hdM, rfl, by simp [he]⟩
    obtain ⟨v, hv, hmax⟩ := s.exists_max_image (fun v => height v.z) hne
    obtain ⟨J, _, _, e, f, he, heM, hef, hi⟩ := ih _ (Finset.erase_ssubset hv)
    obtain ⟨e', he', hp, hz⟩ := F.insert he (f v.a) (f v.b) v.t v.t.property
    have hd' := Distance.of_pull_eq hp
    let f' (u : Term I) := if u = v.z then none else some (f u)
    refine ⟨Option J, inferInstance, inferInstance, e', f', he', ?_, ?_, ?_⟩
    · have h := F.laws he'
      have hh (x : J) : e' none (some x) ≤ M := by
        apply le_trans (h.convex _ _ _ (some x) (some x) _ _ v.t.property hz
          (by simp [Between, h.self]))
        rw [hd', hd']
        exact le_trans (add_le_add
          (mul_le_mul_of_nonneg_left (heM ..) (sub_nonneg.mpr v.t.property.2))
          (mul_le_mul_of_nonneg_left (heM ..) v.t.property.1)) (by linarith)
      rintro (_ | x) (_ | y)
      · simpa [h.self, (F.laws he).self] using heM (f v.a) (f v.a)
      · exact hh y
      · rw [h.comm]; exact hh x
      · rw [hd']; exact heM x y
    · rw [← hef]
      funext i j
      simp [Distance.pull, f', Request.z, hd']
    · intro w hw
      change Between e' (f' _) (f' _) (f' _) _
      have ha : w.a ≠ v.z := ne_of_apply_ne _ (lt_of_lt_of_le w.lt.1 (hmax w hw)).ne
      have hb : w.b ≠ v.z := ne_of_apply_ne _ (lt_of_lt_of_le w.lt.2 (hmax w hw)).ne
      by_cases hwv : w = v
      · subst w
        simpa [f', ha, hb] using hz
      · have hzw : w.z ≠ v.z := by cases w; cases v; simpa [Request.z] using hwv
        simp only [f', ite_eq_right ha, ite_eq_right hb, ite_eq_right hzw, Between, hd']
        exact hi w (Finset.mem_erase.mpr ⟨hwv, hw⟩)

theorem satisfy_all {d : Distance I} (hd : F.good d) :
    ∃ e : Distance (Term I), Local F e ∧ e.pull leaf = d ∧ ∀ v, e ∈ req v := by
  obtain ⟨M, hM⟩ := (finite_range (Function.uncurry d)).bddAbove
  have hc : IsCompact ({e : Distance (Term I) | ∀ x y, e x y ∈ Icc 0 M} ∩
      {e | Local F e ∧ e.pull leaf = d}) :=
    (isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc).inter_right
      (local_closed.inter (isClosed_eq (Distance.continuous_pull leaf) continuous_const))
  obtain ⟨e, ⟨-, he, he'⟩, hreq⟩ := hc.inter_iInter_nonempty req req_closed fun s => by
    obtain ⟨J, _, _, e, f, he, hM, hl, hr⟩ := satisfy_finite hd
      (fun x y => hM (mem_range_self (x, y))) s
    refine ⟨e.pull f, ⟨?_, fun p => F.pull he (f ∘ p), hl⟩, mem_iInter₂.mpr hr⟩
    exact fun x y => ⟨(F.laws he).nonneg _ _, hM ..⟩
  exact ⟨e, he, he', mem_iInter.mp hreq⟩

theorem geodesic_of_fraction {X : Type} [MetricSpace X] (hb : SectorBusemann X)
    (h : ∀ x y : X, ∀ t ∈ Icc (0 : ℝ) 1, ∃ z, SectorFraction x y z t) :
    IsGeodesic X := by
  intro x y
  have hz (t : ℝ) : ∃ z, t ∈ Icc (0 : ℝ) 1 → SectorFraction x y z t := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · simpa [ht] using h x y t ht
    · exact ⟨x, fun h => (ht h).elim⟩
  choose f hf using hz
  refine ⟨f, ?_, ?_, ?_⟩
  · exact (dist_eq_zero.mp (by simpa using (hf 0 (by simp)).1)).symm
  · exact dist_eq_zero.mp (by simpa using (hf 1 (by simp)).2)
  have hh {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t) :
      dist (f s) (f t) = (t - s) * dist x y := by
    have htp : 0 < t := lt_of_le_of_lt hs.1 hst
    obtain ⟨z, hz, hz'⟩ := h x (f t) (s/t) ⟨div_nonneg hs.1 ht.1, (div_le_one htp).mpr hst.le⟩
    rw [(hf t ht).1, ← mul_assoc, div_mul_cancel₀ _ htp.ne'] at hz
    rw [(hf t ht).1, ← mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ htp.ne'] at hz'
    have he : f s = z := hb.fraction_unique hs (hf s hs) ⟨hz, by
      linarith only [hz, hz', (hf t ht).2, dist_triangle z (f t) y, dist_triangle x z y]⟩
    rwa [he]
  intro s hs t ht
  rcases lt_trichotomy s t with hst | rfl | hts
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hst), hh hs ht hst]
  · simp
  · rw [abs_of_pos (sub_pos.mpr hts), dist_comm, hh ht hs hts]

theorem Family.realize (F : Family) {d : Distance I} (hd : F.good d) :
    ∃ (X : Type) (_ : MetricSpace X) (f : I → X),
      Local F (dist : Distance X) ∧ (∀ x y, dist (f x) (f y) = d x y) ∧ IsGeodesic X := by
  obtain ⟨e, he, hl, hr⟩ := satisfy_all hd
  let := he.laws.space
  let X := SeparationQuotient (Term I)
  let π : Term I → X := SeparationQuotient.mk
  have hp : Function.Surjective π := SeparationQuotient.surjective_mk
  have hX : Local F (dist : Distance X) := by
    intro J _ _ p
    choose q hq using fun j => hp (p j)
    rw [show p = π ∘ q from (funext hq).symm]
    exact he q
  refine ⟨X, inferInstance, π ∘ leaf, hX, Distance.of_pull_eq hl, ?_⟩
  apply geodesic_of_fraction hX.busemann
  intro x y t ht
  obtain ⟨a, rfl⟩ := hp x
  obtain ⟨b, rfl⟩ := hp y
  let v : Request I := ⟨a, b, t, ht⟩
  exact ⟨π v.z, hr v⟩

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end TensorSourceWireGeometryRealize

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/LogPrice.lean
section TensorSourceWireGeometryLogPrice
section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

structure LogPrice (S : Type) where
  val : ∀ {X : Type} [Finite X], Layout S X → (X → ℂ) → ℝ
  d : Distance S
  penalty : ℝ
  penalty_nonneg : 0 ≤ penalty
  restriction : ∀ {X Y : Type} [Finite X] [Finite Y]
    {L : Layout S X} {T : X → ℂ} {M : Layout S Y} {U : Y → ℂ},
    U ≠ 0 → L.Res T M U → val M U ≤ val L T
  prod : ∀ {X Y : Type} [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T : X → ℂ} {U : Y → ℂ},
    T ≠ 0 → U ≠ 0 → val (L.prod M) (tmul T U) = val L T + val M U
  pow : ∀ {X : Type} [Finite X] (L : Layout S X) {T : X → ℂ},
    T ≠ 0 → ∀ n, val (L.pow n) (tpow T n) = n * val L T
  wire : ∀ (s t : S) (X : Type) [Finite X] [Nonempty X],
    val (Layout.wire s t X) (wire X ℂ) = d s t * bits X
  add : ∀ {X : Type} [Finite X] (L : Layout S X) {T U : X → ℂ},
    T ≠ 0 → U ≠ 0 → T + U ≠ 0 → val L (T + U) ≤ max (val L T) (val L U) + penalty

class PriceGeometry : Prop where
  laws {S : Type} [Finite S] [Nonempty S] (P : LogPrice S) : WireLaws P.d

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end TensorSourceWireGeometryLogPrice

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Comparison.lean
section TensorSourceWireGeometryComparison
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set Filter Topology OAI.NumberTheory.Transcendence.Shared.SpectralBooks

variable {F : Family}

def HasPlane (F : Family) : Prop :=
  Local F (dist : Distance (EuclideanSpace ℝ (Fin 2)))

section Linear

variable {E : Type} [NormedAddCommGroup E]

theorem Local.shifted [NormedSpace ℝ E] (h : Local F (dist : Distance E)) :
    ShiftedCrossingCost E := by
  intro x y hx hy t u δ ht hu hl hr p m
  have ha (z : E) : dist z (-z) = 2 * ‖z‖ := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat]
  have hh := h.laws.crossing x (-x) y (-y) t u δ ht hu hl hr p (-p) m (-m)
  rw [ha, ha, ha, ha, hx, hy, dist_neg_neg, dist_neg_neg, dist_neg_neg,
    show dist y (-m) = dist (-y) m by simpa using dist_neg_neg (-y) m] at hh
  simp only [dist_eq_norm, le_max_iff] at hh
  rw [le_max_iff]
  rcases hh with h'|h'
  · left; linarith only [h']
  · right; linarith only [h']

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem isometry_of_dim {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (h : Module.finrank ℝ E ≤ Module.finrank ℝ E') :
    Nonempty (E →ₗᵢ[ℝ] E') := by
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp h
  let e := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ f.range)
    (finCongr (LinearMap.finrank_range_of_inj hf).symm)
  exact ⟨f.range.subtypeₗᵢ.comp e.toLinearIsometry⟩

theorem Local.line (h : Local F (dist : Distance E)) (hn : ¬HasPlane F) :
    Nonempty (E →ₗᵢ[ℝ] ℝ) := by
  apply isometry_of_dim
  rw [Module.finrank_self]
  by_contra! hdim
  have : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ≤ Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨e⟩ := isometry_of_dim this
  apply hn
  intro I _ _ p
  convert h (e ∘ p) using 1
  funext x y
  exact (e.dist_map _ _).symm

theorem Local.acute (h : Local F (dist : Distance E)) (hn : ¬HasPlane F) (x y : E)
    (hlt : ‖x-y‖ < ‖x‖ + ‖y‖) : ‖x-y‖^2 < ‖x‖^2 + ‖y‖^2 := by
  obtain ⟨e⟩ := h.line hn
  rw [← e.norm_map, ← e.norm_map x, ← e.norm_map y, map_sub] at *
  simp only [Real.norm_eq_abs] at *
  have hh := pow_lt_pow_left₀ hlt (abs_nonneg _) (show (2:ℕ) ≠ 0 by decide)
  rw [sq_abs, add_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul] at hh
  have hp : 0 < e x * e y := by
    by_contra! hh'
    rw [abs_of_nonpos hh'] at hh
    linarith only [hh]
  simp only [sq_abs]
  linarith only [hp]

end Linear

structure SectorLaws (F : Family) (a c d : ℝ) (D : ℝ → ℝ) : Prop where
  quadratic : ∀ t ∈ Icc (0 : ℝ) 1, D t ^2 = (1-t)*a^2 + t*d^2 - t*(1-t)*c^2
  acute : ¬HasPlane F → d < a+c → d^2 < a^2+c^2

theorem sector_E {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h : Local F (dist : Distance E))
    (x y : E) {D : ℝ → ℝ} (hD : ∀ t ∈ Icc (0 : ℝ) 1, D t = ‖x - t • y‖) :
    SectorLaws F ‖x‖ ‖y‖ ‖x-y‖ D := by

  let : InnerProductSpace ℝ E := InnerProductSpace.ofNorm ℝ (by
    obtain ⟨_⟩ := h.shifted.innerProductSpace
    exact parallelogram_law_with_norm_mul ℝ)
  refine ⟨?_, fun hn => h.acute hn x y⟩
  intro t ht
  rw [hD t ht, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1]
  ring

theorem sector_N {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (N : Seminorm ℝ E) (h : Local F (fun x y => N (x-y)))
    (x y : E) {D : ℝ → ℝ} (hD : ∀ t ∈ Icc (0 : ℝ) 1, D t = N (x - t • y)) :
    SectorLaws F (N x) (N y) (N (x-y)) D := by
  let := N.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace ℝ E := ⟨fun r z => (map_smul_eq_mul N r z).le⟩
  let π := (SeparationQuotient.mkCLM ℝ E).toLinearMap
  have hs : Function.Surjective π := SeparationQuotient.surjective_mk
  let := FiniteDimensional.of_surjective π hs
  have hn (z : E) : N z = ‖π z‖ := rfl
  rw [hn, hn y, hn (x-y), map_sub]
  refine sector_E ?_ _ _ fun t ht => ?_
  · intro I _ _ p
    choose q hq using fun i => hs (p i)
    convert h q using 1
    funext i j
    change dist _ _ = N _
    rw [hn, map_sub, hq, hq, dist_eq_norm]
  · rw [hD t ht, hn, map_sub, map_smul]

variable {X : Type} [MetricSpace X]

theorem patch (h : Local F (dist : Distance X))
    {C : Set (ℝ × ℝ)} (hc : (interior C).Nonempty)
    (H : ℝ × ℝ → X) (N : Seminorm ℝ (ℝ × ℝ))
    (hN : ∀ x ∈ C, ∀ y ∈ C, dist (H x) (H y) = N (x-y)) :
    Local F (fun x y => N (x-y)) := by
  intro I _ _ p
  obtain ⟨z, hz⟩ := hc
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, z + r • p i ∈ C := by
    apply eventually_all.mpr
    intro i
    have hh : ContinuousAt (fun r : ℝ => z + r • p i) 0 := by fun_prop
    apply hh.continuousWithinAt
    simpa using mem_interior_iff_mem_nhds.mp hz
  obtain ⟨r, hpos, hr⟩ := (eventually_mem_nhdsWithin.and hev).exists
  have hr0 : 0 < r := hpos
  convert F.smul (h (fun i => H (z + r • p i))) (r⁻¹) (inv_pos.mpr hr0) using 1
  funext i j
  change N _ = r⁻¹ * dist (H _) (H _)
  rw [hN _ (hr i) _ (hr j), add_sub_add_left_eq_sub, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg hr0.le, inv_mul_cancel_left₀ hr0.ne']

theorem sector (h : Local F (dist : Distance X)) (g : IsGeodesic X)
    {o x z : X} {a b : ℝ → X} (ha : IsSegment a o x) (hb : IsSegment b o z)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, dist (a t) (b t) = dist x z * t) :
    SectorLaws F (dist o x) (dist o z) (dist x z) (fun t => dist x (b t)) := by
  obtain ⟨N, hN⟩ := sectorMap_triangle_seminorm g h.busemann zero_lt_one ha.2.2 hb.2.2 hs
  have haxes (s) (hs' : s ∈ Icc (0 : ℝ) 1) (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (a s) (b t) = N ((s,0)-(0,t)) := by
    rw [← (sectorMap_axes g hs hs'.1 hs').1, ← (sectorMap_axes g hs ht.1 ht).2, hN]
    · exact ⟨hs'.1, le_rfl, by simpa⟩
    · exact ⟨le_rfl, ht.1, by simpa⟩
  have hx : dist o x = N (1,0) := by
    rw [dist_comm]
    simpa [ha.2.1, hb.1, ← Prod.zero_eq_mk] using haxes 1 (by simp) 0 (by simp)
  have hz : dist o z = N (0,1) := by
    simpa only [ha.1, hb.2.1, ← Prod.zero_eq_mk, zero_sub, map_neg_eq_map] using haxes 0 (by simp) 1 (by simp)
  have hxz := haxes 1 (by simp) 1 (by simp)
  rw [ha.2.1, hb.2.1] at hxz
  rw [hx, hz, hxz]
  refine sector_N N (patch h (sectorDomain_Icc_interior_nonempty zero_lt_one) _ _ hN)
    _ _ fun t ht => ?_
  simpa [ha.2.1, Prod.smul_mk] using haxes 1 (by simp) t ht

variable {I : Type} [Fintype I] [Nonempty I] {d : Distance I}

def Tight (F : Family) (o x y : I) (d : Distance I) : Prop :=
  ∀ e : Distance I, F.good e → e ≤ d → e o = d o → e x y = d x y → e = d

theorem tighten (hd : F.good d) (o x y : I) :
    ∃ e : Distance I, F.good e ∧ e ≤ d ∧ e o = d o ∧ e x y = d x y ∧ Tight F o x y e := by
  let K := Icc 0 d ∩ {e | F.good e ∧ e o = d o ∧ e x y = d x y}
  have hc : IsCompact K := isCompact_Icc.inter_right ((F.closed _).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)))
  have hk : d ∈ K := ⟨⟨(F.laws hd).nonneg, le_rfl⟩, hd, rfl, rfl⟩
  obtain ⟨e, ⟨⟨-, he⟩, hg, ho, hxy⟩, hm⟩ := hc.exists_isMinOn ⟨d, hk⟩
    (f := fun e => ∑ p : I × I, e p.1 p.2) (by fun_prop)
  refine ⟨e, hg, he, ho, hxy, ?_⟩
  intro b hb hle hbo hbxy
  funext i j
  by_contra hne
  refine not_lt_of_ge (isMinOn_iff.mp hm b
    ⟨⟨(F.laws hb).nonneg, hle.trans he⟩, hb, hbo.trans ho, hbxy.trans hxy⟩) ?_
  exact Finset.sum_lt_sum (fun _ _ => hle _ _) ⟨(i,j), Finset.mem_univ _, (hle i j).lt_of_ne hne⟩

variable {o x y : I}

theorem Tight.scaling (htg : Tight F o x y d) (hs : d o x + d o y = d x y)
    (h : Local F (dist : Distance X)) {p : I → X} (hp : ∀ i j, dist (p i) (p j) = d i j)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : I → X}
    (hq : ∀ i, SectorFraction (p o) (p i) (q i) t) (i j : I) :
    dist (q i) (q j) = t * d i j := by
  have hle (a b) : dist (q a) (q b) ≤ t * d a b := by
    simpa [dist_self, ← hp] using h.busemann _ _ _ _ _ _ _ ht (hq a) (hq b)
  rcases ht.1.eq_or_lt with h0|ht0
  · exact (hle i j).antisymm (by rw [← h0, zero_mul]; exact dist_nonneg)
  let e : Distance I := fun a b => t⁻¹ * dist (q a) (q b)
  have hed : e ≤ d := fun a b => (inv_mul_le_iff₀ ht0).mpr (hle a b)
  have hor : e o = d o := by
    funext a
    have he : p o = q o := dist_eq_zero.mp (by simpa using (hq o).1)
    dsimp [e]
    rw [← he, (hq a).1, hp, inv_mul_cancel_left₀ ht0.ne']
  have hxy : e x y = d x y := by
    refine (hed x y).antisymm ((le_inv_mul_iff₀ ht0).mpr ?_)
    have hx := dist_triangle (p x) (q x) (p y)
    rw [hp, dist_comm (p x), (hq x).2, hp] at hx
    have hy := dist_triangle (q x) (q y) (p y)
    rw [(hq y).2, hp] at hy
    rw [← hs] at hx ⊢
    linarith only [hx, hy]
  rw [← htg e (F.smul (h q) _ (inv_pos.mpr ht0)) hed hor hxy]
  exact (mul_inv_cancel_left₀ ht0.ne' _).symm

theorem glue {t L c dx dy : ℝ} {D E : ℝ → ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L)
    (hx : SectorLaws F (t*L) c dx D)
    (hy : SectorLaws F ((1-t)*L) c dy E)
    (hsum : ∀ s, L ≤ D s + E s) :
    c^2 ≤ (1-t)*dx^2 + t*dy^2 - t*(1-t)*L^2 ∧
      (¬HasPlane F → t*L+c ≤ dx ∨ (1-t)*L+c ≤ dy) := by
  have h0 := ht.1
  have h1 := sub_nonneg.mpr ht.2
  have he : c^2 ≤ (1-t)*dx^2 + t*dy^2 - t*(1-t)*L^2 := by
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        (1-s)*c^2 ≤ (1-t)*dx^2 + t*dy^2 - t*(1-t)*L^2 := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      have hw : t*(1-t)*L^2 ≤ (1-t)*D s^2 + t*E s^2 := by
        linear_combination t*(1-t) * (pow_le_pow_left₀ hL (hsum s) 2)
          + sq_nonneg ((1-t)*D s - t*E s)
      rw [hx.quadratic s ⟨hs.1.le,hs.2⟩, hy.quadratic s ⟨hs.1.le,hs.2⟩] at hw
      apply le_of_mul_le_mul_left _ hs.1
      linear_combination hw
    have hcont : ContinuousAt (fun s : ℝ => (1-s)*c^2) 0 := by fun_prop
    simpa using le_of_tendsto hcont.continuousWithinAt hev
  refine ⟨he, fun hn => ?_⟩
  by_contra! hh
  have hxa := hx.acute hn hh.1
  have hya := hy.acute hn hh.2
  rcases h0.eq_or_lt with h | h
  · rw [← h] at he hxa
    linarith only [he, hxa]
  · linarith only [he, mul_le_mul_of_nonneg_left hxa.le h1, mul_lt_mul_of_pos_left hya h]

theorem comparisons (hd : F.good d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ho : Between d x y o t) (z : I) :
    d o z^2 ≤ (1-t)*d x z^2 + t*d y z^2 - t*(1-t)*d x y^2 ∧
      (¬HasPlane F → d o x + d o z ≤ d x z ∨ d o y + d o z ≤ d y z) := by
  obtain ⟨e, he, hle, hor, hxy, htg⟩ := tighten hd o x y
  have hx : d o x = t * d x y := ((F.laws hd).comm o x).trans ho.1
  have hs : e o x + e o y = e x y := by rw [hor, hx, ho.2, hxy]; ring
  obtain ⟨X, _, p, hX, hp, g⟩ := F.realize he
  let f (i : I) := sectorSegment g (p o) (p i)
  have hf (i : I) : IsSegment (f i) (p o) (p i) := (g (p o) (p i)).choose_spec
  have hlaws (i : I) : SectorLaws F (d o i) (d o z) (e i z)
      (fun s => dist (p i) (f z s)) := by
    rw [← hor, ← hp, ← hp o z, ← hp i z]
    apply sector hX g (hf i) (hf z)
    intro s hs'
    rw [hp, mul_comm]
    exact htg.scaling hs hX hp hs' (q := fun j => f j s)
      (fun _ => sectorSegment_fraction g _ _ hs') i z
  have hxl := hlaws x
  have hyl := hlaws y
  rw [hx] at hxl
  rw [ho.2] at hyl
  obtain ⟨hc, ha⟩ := glue ht ((F.laws hd).nonneg _ _) hxl hyl fun s => by
    rw [← hxy, ← hp]; exact dist_triangle_right ..
  have hsq (i : I) : e i z^2 ≤ d i z^2 :=
    pow_le_pow_left₀ ((F.laws he).nonneg ..) (hle i z) 2
  rw [hx, ho.2]
  exact ⟨hc.trans (sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (hsq x) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (hsq y) ht.1)) le_rfl),
    fun hn => (ha hn).imp (·.trans (hle x z)) (·.trans (hle y z))⟩

theorem Family.cat (F : Family) (hd : F.good d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ho : Between d x y o t) (z : I) :
    d o z^2 ≤ (1-t)*d x z^2 + t*d y z^2 - t*(1-t)*d x y^2 :=
  (comparisons hd ht ho z).1

theorem Family.plane (F : Family) (hd : F.good d) (hnt : NonTree d)
    {J : Type} [Fintype J] [Nonempty J] (p : J → EuclideanSpace ℝ (Fin 2)) :
    F.good (fun x y => dist (p x) (p y)) := by
  suffices h : HasPlane F from h p
  obtain ⟨x, y, z, w, h⟩ := hnt
  rw [max_lt_iff] at h
  have hL := F.laws hd
  have hp : 0 < d x y := by
    linarith only [h.1, hL.triangle z x w, hL.triangle x y w, hL.comm x z]
  let a := (d x z - d y z + d x y)/2
  have ha : a ∈ Icc 0 (d x y) := by
    unfold a
    constructor <;> linarith only [hL.triangle x y z, hL.triangle y x z, hL.comm x y]
  have ht : a / d x y ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ha.1 hp.le, (div_le_one hp).mpr ha.2⟩
  obtain ⟨e, he, hef, ho⟩ := F.insert hd x y _ ht
  by_contra hn
  have heq := Distance.of_pull_eq hef
  have hLe := F.laws he
  have hx : e none (some x) = a := by
    rw [hLe.comm, ho.1, heq, div_mul_cancel₀ _ hp.ne']
  have hy : e none (some y) = d x y - a := by
    rw [ho.2, heq, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  have hz := (comparisons he ht ho (some z)).2 hn
  have hw := (comparisons he ht ho (some w)).2 hn
  rw [heq, heq, hx, hy] at hz hw
  have hzw := hLe.triangle (some z) none (some w)
  rw [heq, hLe.comm (some z)] at hzw
  unfold a at hz hw
  rcases hz with hz | hz <;> rcases hw with hw | hw <;>
    linarith only [hz, hw, hzw, h.1, h.2]

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end TensorSourceWireGeometryComparison

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Kirsz.lean
section TensorSourceWireGeometryKirsz
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set Filter Topology AffineMap

variable {F : Family} {A : Type} (C : Constraint F A)
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem dist_move (x y z : E) {t : ℝ} (ht : 0 ≤ t) :
    dist (lineMap x y t) z ^ 2 =
      (1-t) * dist x z ^ 2 + t * dist y z ^ 2 - t * (1-t) * dist x y ^ 2 := by
  rw [dist_comm, dist_comm x z, dist_comm y z, dist_comm x y]
  simp only [dist_eq_norm]
  rw [show z - lineMap x y t = z - x - t • (y - x) by
        simp [lineMap_apply]; abel, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg ht, show z - y = z - x - (y - x) by abel]
  rw [norm_sub_sq_real (x := z - x)]
  ring

theorem min_flip (x y z : E)
    (h : ∀ t ∈ Icc (0:ℝ) 1, dist x z ≤ dist (lineMap x y t) z)
    {t : ℝ} (ht : 0 ≤ t) : dist x y ≤ dist (lineMap x z t) y := by
  have he : dist x y ^ 2 ≤ dist y z ^ 2 - dist x z ^ 2 := by
    have ha : Continuous (fun t : ℝ => (1-t) * dist x y ^ 2) := by fun_prop
    simpa using le_of_tendsto (ha.continuousWithinAt (x := 0) (s := Ioi 0)) (b := dist y z ^ 2 - dist x z ^ 2) (by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      apply le_of_mul_le_mul_left _ hs.1
      have := pow_le_pow_left₀ dist_nonneg (h s ⟨hs.1.le, hs.2⟩) 2
      rw [dist_move _ _ _ hs.1.le] at this
      linarith only [this])
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_move _ _ _ ht, dist_comm z y]
  linarith only [mul_le_mul_of_nonneg_left he ht, mul_nonneg (sq_nonneg t) (sq_nonneg (dist x z))]

section Insert

def feasible (i : A → I) (d : Distance I) (p : I → E)
    (x : E) (e : Distance (Option I)) : Prop :=
  C.holds (some ∘ i) e ∧ e.pull some = d ∧
  ∀ a, e none (some a) ≤ dist x (p a)

variable {C} {i : A → I} {d : Distance I} {p : I → E}

theorem feasible.compact [FiniteDimensional ℝ E] (z : E) (R : ℝ) :
    IsCompact {P : E × Distance (Option I) | dist P.1 z ≤ R ∧ feasible C i d p P.1 P.2} := by
  let b : Distance (Option I)
    | none, none => 0
    | some a, none => R + dist z (p a)
    | none, some a => R + dist z (p a)
    | some a, some b => d a b
  let := FiniteDimensional.proper_real E
  apply ((isCompact_closedBall z R).prod
    (isCompact_Icc (a := 0) (b := b))).of_isClosed_subset
  · refine (isClosed_le (by fun_prop) continuous_const).and
      (((C.closed _).preimage continuous_snd).and
      ((isClosed_eq ((Distance.continuous_pull _).comp continuous_snd) continuous_const).and
        ?_))
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le (by fun_prop) (by fun_prop)
  · rintro ⟨x, e⟩ ⟨hx, he, hed, hr⟩
    change dist x z ≤ R at hx
    have hl : WireLaws e := F.laws (C.good he)
    refine ⟨hx, hl.nonneg, ?_⟩
    change e ≤ b
    have hub (a : I) : e none (some a) ≤ R + dist z (p a) :=
      (hr a).trans ((dist_triangle _ z _).trans (by gcongr))
    rintro (_|a) (_|c)
    · exact (hl.self _).le
    · exact hub _
    · rw [hl.comm]
      exact hub _
    · exact (Distance.of_pull_eq hed _ _).le

theorem feasible.move (hd : ∀ a b, d a b ≤ dist (p a) (p b))
    {x : E} {e : Distance (Option I)} (h : feasible C i d p x e)
    {a : I} (ha : e none (some a) = dist x (p a))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ e', feasible C i d p (lineMap x (p a) t) e' := by
  obtain ⟨e', he', he, hb⟩ := C.insert h.1 none (some a) _ ht
  let g : Option I → Option (Option I) := Option.map some
  refine ⟨e'.pull g, C.pull _ _ he', ?_, ?_⟩
  · change (e'.pull some).pull some = d
    rw [he, h.2.1]
  · intro b
    have hc := F.cat (C.good he') ht hb (some (some b))
    simp only [Distance.of_pull_eq he] at hc
    rw [ha] at hc
    apply le_of_sq_le_sq (hc.trans _) dist_nonneg
    rw [dist_move _ _ _ ht.1]
    have hpos := (F.laws (C.good h.1)).nonneg
    have ht' := sub_nonneg.mpr ht.2
    have ht0 := ht.1
    gcongr
    · exact hpos _ _
    · exact h.2.2 b
    · exact hpos _ _
    · rw [Distance.of_pull_eq h.2.1]
      exact hd _ _

theorem insert [FiniteDimensional ℝ E] (hc : C.holds i d)
    (hd : ∀ a b, d a b ≤ dist (p a) (p b)) (z : E) :
    ∃ e, feasible C i d p z e := by
  let a₀ : I := Classical.ofNonempty
  let g : Option I → I := (·.getD a₀)
  have hf : feasible C i d p (p a₀) (d.pull g) := ⟨C.pull _ _ hc, rfl, hd _⟩
  obtain ⟨⟨x,e⟩, ⟨hx, h⟩, hmin⟩ := (feasible.compact z (dist (p a₀) z)).exists_isMinOn
    ⟨(p a₀, _), le_rfl, hf⟩ (continuous_fst.dist (continuous_const (y := z))).continuousOn
  change feasible C i d p x e at h
  have hm {y e'} (hy : feasible C i d p y e') : dist x z ≤ dist y z := by
    rcases le_total (dist y z) (dist (p a₀) z) with hy' | hy'
    · exact @hmin (y,e') ⟨hy',hy⟩
    · exact hx.trans hy'
  have hr : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a, e none (some a) ≤ dist (lineMap x z t) (p a) := by
    rw [eventually_all]
    intro a
    rcases (h.2.2 a).lt_or_eq with ha | ha
    · have ct : Continuous (fun t : ℝ => dist (lineMap x z t) (p a)) := by fun_prop
      exact ct.continuousWithinAt.eventually (le_mem_nhds (by simpa))
    · rw [ha]
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply min_flip x _ _ _ (le_of_lt ht)
      intro s hs
      obtain ⟨_, hf'⟩ := h.move hd ha hs
      exact hm hf'
  obtain ⟨t, hr, ht⟩ := (hr.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one))).exists
  have hle := hm ⟨h.1, h.2.1, hr⟩
  rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at hle
  have he : x = z := by
    by_contra hne
    linarith only [hle, mul_pos ht.1 (dist_pos.mpr hne)]
  rw [← he]
  exact ⟨_, h⟩

end Insert

variable [FiniteDimensional ℝ E]
open Function

theorem extend (p : J → E) {I : Type} [Fintype I] [Nonempty I]
    {i : A → I} {d : Distance I} (hc : C.holds i d)
    (f : I → J) (hf : Injective f)
    (hd : ∀ a b, d a b ≤ dist (p (f a)) (p (f b))) :
    ∃ e : Distance J, C.holds (f ∘ i) e ∧ e.pull f = d ∧
      ∀ a b, e a b ≤ dist (p a) (p b) := by
  by_cases hs : Surjective f
  · obtain ⟨g, hg⟩ := hs.hasRightInverse
    have hl := hg.leftInverse_of_injective hf
    refine ⟨d.pull g, C.pull _ _ ?_, ?_, ?_⟩
    · simpa only [← comp_assoc, hl.id, id_comp]
    · funext a b; simp [Distance.pull, hl a, hl b]
    · intro a b; simpa only [Distance.pull, hg a, hg b] using hd (g a) (g b)
  simp only [Surjective, not_forall, not_exists] at hs
  obtain ⟨y, hy⟩ := hs
  let g : Option I → J := Option.elim' y f
  have hg : Injective g := by
    rintro (_|a) (_|b) h
    · rfl
    · exact (hy _ h.symm).elim
    · exact (hy _ h).elim
    · exact congrArg some (hf h)
  obtain ⟨e, he, heq, hr⟩ := insert hc (p := p ∘ f) hd (p y)
  have hl := F.laws (C.good he)
  have hd' : ∀ a b, e a b ≤ dist (p (g a)) (p (g b)) := by
    rintro (_|a) (_|b)
    · rw [hl.self]; exact dist_nonneg
    · exact hr _
    · rw [hl.comm, dist_comm]; exact hr _
    · rw [Distance.of_pull_eq heq]; exact hd _ _
  obtain ⟨e', he', he'e, hr'⟩ := extend p he g hg hd'
  refine ⟨e', he', ?_, hr'⟩
  change (e'.pull g).pull some = _
  rw [he'e, heq]
termination_by Fintype.card J - Fintype.card I
decreasing_by
  have := Fintype.card_le_of_injective _ hg
  rw [Fintype.card_option] at this ⊢
  omega

theorem MetricResults.assemblyStep : MetricResults where
  plane := by intro F _ _ _ _ hd hnt _ _ _ p; exact F.plane hd hnt p
  extend := by
    intro F A C I J _ _ _ _ d i h f hf p s hs hd
    simpa only [dist_smul₀, Real.norm_of_nonneg hs] using
      WireGeometry.extend C (fun j => s • p j) h f hf (fun a b => by
        simpa only [dist_smul₀, Real.norm_of_nonneg hs] using hd a b)

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end TensorSourceWireGeometryKirsz

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Crossing.lean
section TensorSourceWireGeometryCrossing
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Filter Topology

abbrev W (X : Type) := wire X ℂ
abbrev wl {S : Type} := @Layout.wire S
abbrev Quad (X Y : Type) := (X × X) × (Y × Y)
def rev {X Y : Type} (q : Quad X Y) : Quad X Y := (q.1, q.2.swap)

variable {X Y R R' : Type}

structure Cut (X Y R : Type) where
  left : X → Y → R → ℂ
  right : X → Y → R → ℂ

def Cut.eval [Fintype R] (f : Cut X Y R) (q : Quad X Y) : ℂ :=
  ∑ r, f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r

def Works [Fintype R] [Fintype R'] (f : Cut X Y R) (g : Cut X Y R') :=
  tmul (W X) (W Y) = f.eval + g.eval ∘ rev

open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

def CutSizes (x y r r' : ℝ) (n : ℕ) :=
  ∃ (X Y R R' : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
    (f : Cut X Y R) (g : Cut X Y R'),
    bits X = x * n ∧ bits Y = y * n ∧ bits R = r * n ∧ bits R' = r' * n ∧ Works f g

theorem shifted (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hl : -(t^2 + u^2) < δ) (hr : δ < t^2 + u^2) :
    ∃ x y r r' : ℕ → ℝ,
      Tendsto x atTop (𝓝 t) ∧ Tendsto y atTop (𝓝 u) ∧
      Tendsto r atTop (𝓝 (Real.sqrt (t^2 + u^2 + δ))) ∧
      Tendsto r' atTop (𝓝 (Real.sqrt (t^2 + u^2 - δ))) ∧
      ∀ᶠ n in atTop, CutSizes (x n) (y n) (r n) (r' n) n := by
  obtain ⟨H,E,s, _, hx,hy,hp,hm⟩ := exists_scaled_dimensions t u δ ht hu hl hr
  refine ⟨_,_,_,_, hx,hy,hp,hm, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨B,hB⟩ := pairing_left_inverse (H n)
  have h := coefficientIdentity_of_truncated
    (truncatedIdentity_of_laurent laurentCrossingIdentity)
  obtain ⟨F,hF⟩ := exists_integral_factors h
    (fun i j hij => by simp [pairing, stateMinor, Ne.symm hij]) (H n) (E n) (s n) B hB
  refine ⟨_,_,_,_, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun i a k => F.plusLeft i a k, fun j b k => F.plusRight j b k⟩,
    ⟨fun i a k => F.minusLeft i a k, fun j b k => F.minusRight j b k⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rw [bits_eq, div_mul_cancel₀ _ (by positivity)]
  · rw [Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · funext ⟨⟨i,j⟩,a,b⟩
    by_cases he : a = b <;> by_cases he' : i = j <;>
      simpa [W, wire, Cut.eval, rev, Factors.entry, he, he'] using congrArg (Int.cast : ℤ → ℂ) (hF i j a b).symm

theorem nonempty_of_bits_eq {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 < x)
    (he : bits X = x * n) : Nonempty X := by
  by_contra! he'
  rw [bits_subsingleton] at he
  exact (mul_pos hx (by exact_mod_cast hn)).ne he

def Cut.sub {X' : Type} (f : Cut X Y R) (i : X' → X) : Cut X' Y R :=
  ⟨f.left ∘ i, f.right ∘ i⟩

theorem Works.sub {X' : Type} [Fintype R] [Fintype R'] {f : Cut X Y R} {g : Cut X Y R'}
    (h : Works f g) {i : X' → X} (hi : Function.Injective i) :
    Works (f.sub i) (g.sub i) := by
  funext ⟨⟨a,b⟩,q⟩
  classical
  have he : W X' (a,b) = W X (i a, i b) := if_congr hi.eq_iff.symm rfl rfl
  rw [tmul_apply, he]
  exact congrFun h ((i a, i b), q)

theorem unbalanced (X : Type) [Fintype X] (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∃ (Y R R' : Type) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
        (_ : Nonempty Y) (_ : Nonempty R) (_ : Nonempty R')
        (f : Cut (Fin n → X) Y R) (g : Cut (Fin n → X) Y R'),
        Works f g ∧ bits R ≤ bits Y + (c + ε)*n ∧ bits R' ≤ bits Y + (-c + ε)*n := by
  obtain ⟨t,htx,htc⟩ := exists_gt (max (bits X) |c|) |>.imp fun _ => max_lt_iff.mp
  have ht := (bits_nonneg _).trans_lt htx
  have hsq : c^2 < t^2 := by simpa using pow_lt_pow_left₀ htc (abs_nonneg c) (two_ne_zero)
  obtain ⟨u,hu⟩ := exists_gt (max t (t^2 / (2*ε)))
  rw [max_lt_iff, div_lt_iff₀ (by positivity : 0 < 2*ε)] at hu
  have hp : 0 < t^2 + u^2 + 2*u*c := by linarith only [hsq, sq_nonneg (u+c)]
  have hm : 0 < t^2 + u^2 - 2*u*c := by linarith only [hsq, sq_nonneg (u-c)]
  obtain ⟨x,y,r,r', hx,hy,hr,hr', hs⟩ := shifted t u (2*u*c) ht (ht.trans hu.1)
    (by linarith only [hp]) (by linarith only [hm])
  have hpr : Real.sqrt (t^2 + u^2 + 2*u*c) < u + (c+ε) := by
    rw [Real.sqrt_lt' (by linarith only [hu.1,(abs_lt.mp htc).1,hε])]
    linarith only [hu.2, sq_nonneg (c+ε)]
  have hmr : Real.sqrt (t^2 + u^2 - 2*u*c) < u + (-c+ε) := by
    rw [Real.sqrt_lt' (by linarith only [hu.1,(abs_lt.mp htc).2,hε])]
    linarith only [hu.2, sq_nonneg (-c+ε)]
  filter_upwards [eventually_gt_atTop 0, hs, hx.eventually_const_lt htx,
    hy.eventually_const_lt (ht.trans hu.1), hr.eventually_const_lt (Real.sqrt_pos.mpr hp),
    hr'.eventually_const_lt (Real.sqrt_pos.mpr hm),
    hr.eventually_lt (hy.add_const _) hpr, hr'.eventually_lt (hy.add_const _) hmr]
    with n hn hcut hx' hy' hr0 hr'0 hrn hr'n
  obtain ⟨Z,Y,R,R',_,_,_,_,f,g,hZ,hY,hR,hR',h⟩ := hcut
  have := nonempty_of_bits_eq hn ((bits_nonneg _).trans_lt hx') hZ
  classical
  have hc : bits (Fin n → X) ≤ bits Z := by
    rw [bits_fun, Nat.card_fin, mul_comm, hZ]
    gcongr
  have he := (card_le_rpow_bits (Fin n → X)).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc)
  rw [rpow_bits] at he
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (Nat.cast_le.mp he)
  refine ⟨Y,R,R',inferInstance,_,_, nonempty_of_bits_eq hn hy' hY, nonempty_of_bits_eq hn hr0 hR,
    nonempty_of_bits_eq hn hr'0 hR', _, _, h.sub e.injective, ?_, ?_⟩
  · rw [hY,hR, ← add_mul]; exact mul_le_mul_of_nonneg_right hrn.le (by positivity)
  · rw [hY,hR', ← add_mul]; exact mul_le_mul_of_nonneg_right hr'n.le (by positivity)

theorem w_ne (X : Type) [Nonempty X] : W X ≠ 0 := by
  intro h
  let x : X := Classical.ofNonempty
  simpa [W, wire] using congrFun h (x,x)

theorem tmul_ne {T : X → ℂ} {U : Y → ℂ} :
    tmul T U ≠ 0 ↔ T ≠ 0 ∧ U ≠ 0 := by
  simp [Function.ne_iff, exists_and_right, exists_and_left]

namespace LogPrice

variable {S : Type} (P : LogPrice S)

def Charge [Finite X] (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  T ≠ 0 → P.val L T ≤ p

section Calculus

variable [Finite X]
variable {L : Layout S X} {T : X → ℂ} {M : Layout S Y} {U : Y → ℂ} {p q : ℝ}

theorem bound (L : Layout S X) (T : X → ℂ) : P.Charge L T (P.val L T) := fun _ => le_rfl

theorem winner (L : Layout S X) {T' : X → ℂ} (h : T + T' ≠ 0) :
    (T ≠ 0 ∧ P.val L (T+T') ≤ P.val L T + P.penalty) ∨
    (T' ≠ 0 ∧ P.val L (T+T') ≤ P.val L T' + P.penalty) := by
  by_cases hT : T = 0
  · rw [hT, zero_add] at h ⊢
    exact Or.inr ⟨h, le_add_of_nonneg_right P.penalty_nonneg⟩
  by_cases hT' : T' = 0
  · rw [hT', add_zero]
    exact Or.inl ⟨hT, le_add_of_nonneg_right P.penalty_nonneg⟩
  have hv := P.add L hT hT' h
  rcases le_total (P.val L T') (P.val L T) with hle|hle
  · rw [max_eq_left hle] at hv; exact Or.inl ⟨hT,hv⟩
  · rw [max_eq_right hle] at hv; exact Or.inr ⟨hT',hv⟩

variable {P}

theorem Charge.res [Finite Y] (h : P.Charge L T p) (hr : L.Res T M U) : P.Charge M U p := by
  intro hu
  apply (P.restriction hu hr).trans
  apply h
  rintro rfl
  obtain ⟨f,_,he⟩ := hr
  apply hu
  funext y
  simp [he]

theorem Charge.pull [Finite Y] (h : P.Charge L T p) {f : Y → X} (hf : M.Local L f) :
    P.Charge M (fun y => T (f y)) p :=
  h.res (Layout.res_pull _ hf)

theorem Charge.contract [Fintype Y] {V : X × Y → ℂ} (h : P.Charge (L.prod M) V p) :
    P.Charge L (fun x => ∑ y, V (x,y)) p :=
  h.res (Layout.res_contract ..)

theorem Charge.mul {T' : X → ℂ} (h : P.Charge L T p) (k : P.Charge L T' q) :
    P.Charge L (fun x => T x * T' x) (p+q) := by
  apply Charge.pull (T := tmul T T') _ (L.local_id.prod L.local_id)
  intro he
  obtain ⟨he,he'⟩ := tmul_ne.mp he
  rw [P.prod _ _ he he']
  exact add_le_add (h he) (k he')

theorem Charge.add {T' : X → ℂ} (h : P.Charge L T p) (k : P.Charge L T' q) :
    P.Charge L (T+T') (max p q + P.penalty) := by
  intro he
  rcases P.winner L he with ha|ha
  · exact ha.2.trans (add_le_add_left ((h ha.1).trans (le_max_left ..)) _)
  · exact ha.2.trans (add_le_add_left ((k ha.1).trans (le_max_right ..)) _)

variable (P)

theorem equiv [Finite Y] {e : Y ≃ X} (he : M.Local L e) (hne : T ≠ 0)
    (h : ∀ y, U y = T (e y)) :
    U ≠ 0 ∧ P.val M U = P.val L T := by
  have hr : T = fun x => U (e.symm x) := by funext; simp [h]
  have hu : U ≠ 0 := fun hv => hne (by rw [hr, hv]; rfl)
  refine ⟨hu, le_antisymm (P.restriction hu ?_) (P.restriction hne ?_)⟩
  · rw [funext h]; exact Layout.res_pull _ he
  · rw [hr]; exact Layout.res_pull _ he.symm

theorem wire_charge (a b : S) (X : Type) [Finite X] [Nonempty X] :
    P.Charge (wl a b X) (W X) (P.d a b * bits X) :=
  fun _ => (P.wire ..).le

theorem at_charge {a : S} (h : L.At a T) : P.Charge L T 0 := by
  have hr := Layout.res_pull_mul (W Unit) (L.local_const (wl a a Unit) ((),())) h.pure
  simpa [W, Tensor.wire, bits_subsingleton] using (P.wire_charge a a Unit).res hr

variable {P}

theorem Charge.send [Fintype Y] [Nonempty Y] {a b : S} {T : X × Y → ℂ}
    (h : P.Charge (L.prod (.atom b Y)) T p) {f : X → Y} (hf : L.At a f) :
    P.Charge L (fun x => T (x,f x)) (p + P.d a b * bits Y) := by
  have hk : (L.prod (.atom b Y)).Local (wl a b Y) (fun x => (f x.1, x.2)) :=
    (hf.local_atom.comp (Layout.local_fst _ _)).prod (Layout.local_snd _ _)
  classical
  simpa [W, Tensor.wire] using (h.mul ((P.wire_charge _ _ _).pull hk)).contract

end Calculus

theorem move_first [Fintype X] [Nonempty X] [Finite Y] (a b : S) (L : Layout S Y)
    {T : X × Y → ℂ} (ht : T ≠ 0) :
    P.val ((Layout.atom a X).prod L) T ≤
    P.val ((Layout.atom b X).prod L) T + P.d a b * bits X := by
  have he : (((Layout.atom a X).prod L).prod (.atom b X)).Local ((Layout.atom b X).prod L)
      (fun x => (x.2, x.1.2)) := fun _ _ _ h => ⟨h.2,h.1.2⟩
  have hf : ((Layout.atom a X).prod L).At a Prod.fst := fun _ _ h => h.1 rfl
  exact (((P.bound _ T).pull he).send hf) ht

theorem triangle (a b c : S) : P.d a c ≤ P.d a b + P.d b c := by
  have h := P.move_first a b (.atom c Bool) (w_ne Bool)
  change P.val (Layout.wire _ _ Bool) (Tensor.wire Bool ℂ) ≤ P.val (Layout.wire _ _ Bool) (Tensor.wire Bool ℂ) + _ at h
  rwa [P.wire, P.wire, bits_bool, mul_one, mul_one, mul_one, add_comm] at h

theorem comm (a b : S) : P.d a b = P.d b a := by
  have he : (Layout.wire a b Bool).Local (Layout.wire b a Bool) (Equiv.prodComm ..) :=
    fun _ _ _ h => ⟨h.2,h.1⟩
  have h := (P.equiv he (w_ne Bool) (U := W Bool)
    (fun _ => by simp [W, Tensor.wire, eq_comm])).2
  unfold W at h
  simpa [P.wire] using h

theorem self (a : S) : P.d a a = 0 := by
  have ha : (Layout.wire a a Bool).At a (Tensor.wire Bool ℂ) :=
    fun _ _ h => congrArg _ (Prod.ext (h.1 rfl) (h.2 rfl))
  have he := P.at_charge ha (w_ne _)
  rw [P.wire, bits_bool, mul_one] at he
  linarith only [he, P.triangle a a a]

theorem nonneg (a b : S) : 0 ≤ P.d a b := by
  linarith only [P.triangle a b a, P.self a, P.comm a b]

section Cut

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

theorem centered {I : Type} [Finite I] {L : Layout S I} (f : X → Y → R → ℂ)
    {i : I → X} {j : I → Y} {r : I → R} {x y p : S}
    (hi : L.At x i) (hj : L.At y j) (hr : L.At p r) :
    P.Charge L (fun a => f (i a) (j a) (r a)) (P.d x p * bits X + P.d y p * bits Y) := by
  have h : ((L.prod (.atom p Y)).prod (.atom p X)).At p
      (fun a => f a.2 a.1.2 (r a.1.1)) :=
    fun _ _ he => by dsimp only; rw [he.2 rfl, he.1.2 rfl, hr _ _ he.1.1]
  simpa only [zero_add] using
    ((P.at_charge h).send (hi.pull (L.local_fst _))).send hj

def cost (x y z w p p' : S) (t u v : ℝ) :=
  t * (P.d x p + P.d y p') + u * (P.d z p + P.d w p') + v * P.d p p'

theorem cut [Fintype R] [Nonempty R] (f : Cut X Y R) (x y z w p p' : S) :
    P.Charge ((wl x y X).prod (wl z w Y)) f.eval
      (P.cost x y z w p p' (bits X) (bits Y) (bits R)) := by
  let L := ((wl x y X).prod (wl z w Y)).prod (.atom p R)
  have hr : L.At p Prod.snd := fun _ _ h => h.2 rfl
  have hl := P.centered f.left (i := fun a : Quad X Y × R => a.1.1.1)
    (j := fun a => a.1.2.1) (x := x) (y := z) (L := L)
    (fun _ _ h => h.1.1.1 rfl) (fun _ _ h => h.1.2.1 rfl) hr
  have hh := P.centered f.right (L := L.prod (.atom p' R))
    (i := fun a => a.1.1.1.2) (j := fun a => a.1.1.2.2) (r := Prod.snd)
    (x := y) (y := w) (p := p')
    (fun _ _ h => h.1.1.1.2 rfl) (fun _ _ h => h.1.1.2.2 rfl) (fun _ _ h => h.2 rfl)
  convert (hl.mul (hh.send hr)).contract using 1
  · rfl
  · unfold cost; ring

theorem cut_rev [Fintype R] [Nonempty R] (f : Cut X Y R) (x y z w p p' : S) :
    P.Charge ((wl x y X).prod (wl z w Y)) (f.eval ∘ rev)
      (P.cost x y w z p p' (bits X) (bits Y) (bits R)) :=
  (P.cut f x y w z _ _).pull (f := rev) (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩)

end Cut

theorem crossing (x y z w : S) (t u δ : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hl : -(t^2+u^2) < δ) (hr : δ < t^2+u^2)
    (p p' m m' : S) :
    t * P.d x y + u * P.d z w ≤
      max (P.cost x y z w p p' t u (Real.sqrt (t^2+u^2+δ)))
          (P.cost x y w z m m' t u (Real.sqrt (t^2+u^2-δ))) := by
  obtain ⟨t',u',r,s,ht',hu',hr',hs,h⟩ := shifted t u δ ht hu hl hr
  have cp (z w p p' : S) {v : ℝ} {v' : ℕ → ℝ} (hv : Tendsto v' atTop (𝓝 v)) :
      Tendsto (fun n => P.cost x y z w p p' (t' n) (u' n) (v' n)) atTop
        (𝓝 (P.cost x y z w p p' t u v)) :=
    ((ht'.mul_const _).add (hu'.mul_const _)).add (hv.mul_const _)
  rw [← add_zero (max _ _)]
  apply le_of_tendsto_of_tendsto ((ht'.mul_const _).add (hu'.mul_const _))
    (((cp z w p p' hr').max (cp w z m m' hs)).add
      (tendsto_const_nhds.div_atTop (a := P.penalty) tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_gt_atTop 0, ht'.eventually_const_lt ht, hu'.eventually_const_lt hu,
    hr'.eventually_const_lt (Real.sqrt_pos.mpr (by linarith only [hl])),
    hs.eventually_const_lt (Real.sqrt_pos.mpr (by linarith only [hr])), h]
    with n hn ha hb hc hd he
  obtain ⟨X,Y,R,R',_,_,_,_,f,g,hX,hY,hR,hR',hw⟩ := he
  have := nonempty_of_bits_eq hn ha hX
  have := nonempty_of_bits_eq hn hb hY
  have := nonempty_of_bits_eq hn hc hR
  have := nonempty_of_bits_eq hn hd hR'
  have hq := (P.cut f x y z w p p').add (P.cut_rev g x y z w m m')
  rw [← hw] at hq
  have hv := hq (tmul_ne.mpr ⟨w_ne _,w_ne _⟩)
  rw [P.prod _ _ (w_ne _) (w_ne _)] at hv
  unfold W wl at hv
  rw [P.wire,P.wire,hX,hY,hR,hR'] at hv
  have hnp : 0 < (n : ℝ) := by positivity
  refine le_of_mul_le_mul_right ?_ hnp
  rw [add_mul (max _ _), div_mul_cancel₀ _ hnp.ne', max_mul_of_nonneg _ _ hnp.le]
  convert hv using 1
  · ring
  · unfold cost; ring_nf

variable {Z I : Type}
abbrev placed (X Z : Type) (L : Layout S I) (x y : S) :=
  (Layout.atom x X).prod ((Layout.atom y Z).prod L)

def Landscape (f : S → S → ℝ) : Prop :=
  ∃ (X Z I : Type) (_ : Fintype X) (_ : Fintype Z) (_ : Fintype I)
    (L : Layout S I) (T : X × Z × I → ℂ) (k b : ℝ),
    T ≠ 0 ∧ 0 < k ∧ ∀ x y, P.val (placed X Z L x y) T = k * f x y + b

theorem landscape_d : P.Landscape P.d := by
  let L := Layout.subsingle S Unit
  let e : Bool × Bool × Unit ≃ Bool × Bool :=
    ⟨fun v => (v.1,v.2.1), fun v => (v.1,v.2,()), fun _ => rfl, fun _ => rfl⟩
  refine ⟨_,_,_, inferInstance, inferInstance, inferInstance,
    L, W Bool ∘ e, 1, 0, ?_, zero_lt_one, ?_⟩
  · intro h
    apply w_ne Bool
    funext v
    obtain ⟨v,rfl⟩ := e.surjective v
    exact congrFun h v
  · intro x y
    have he : (placed Bool Bool L x y).Local (Layout.wire x y Bool) e :=
      fun _ _ _ h => ⟨h.1,h.2.1⟩
    simpa [W,P.wire] using (P.equiv he (w_ne Bool) (U := W Bool ∘ e) (fun _ => rfl)).2

variable {P} {f : S → S → ℝ}

theorem Landscape.swap [Nonempty S] (h : P.Landscape f) :
    P.Landscape (fun y x => f x y) := by
  obtain ⟨X,Z,I,_,_,_,L,T,k,b,ht,hk,h⟩ := h
  let e : Z × X × I ≃ X × Z × I :=
    ⟨fun v => (v.2.1,v.1,v.2.2), fun v => (v.2.1,v.1,v.2.2), fun _ => rfl, fun _ => rfl⟩
  have he (x y : S) := P.equiv
    (show (placed Z X L y x).Local (placed X Z L x y) e from
      fun _ _ _ h => ⟨h.2.1,h.1,h.2.2⟩)
    ht (U := T ∘ e) (fun _ => rfl)
  let s : S := Classical.ofNonempty
  exact ⟨_,_,_, inferInstance, inferInstance, inferInstance, L, T ∘ e, k, b, (he s s).1, hk,
    fun y x => (he x y).2.trans (h x y)⟩

variable (P)

def PullTo (a b : S) (f g : S → S → ℝ) (c : ℝ) : Prop :=
  ∀ {x : S} {t : ℝ}, t ∈ Set.Icc (0:ℝ) 1 → Between P.d a b x t → ∀ y,
    g x y ≤ f x y ∧ g x y ≤ f b y + (1-t)*c

theorem null_pull (h : P.Landscape f) {a b : S} (he : P.d a b = 0) {c : ℝ} (hc : 0 ≤ c) :
    P.PullTo a b f f c := by
  obtain ⟨X,Z,I,_,_,_,L,T,k,b₀,ht,hk,h⟩ := h
  have : Nonempty X := ⟨(Function.ne_iff.mp ht).choose.1⟩
  intro x t ht' hx y
  refine ⟨le_rfl, le_add_of_le_of_nonneg ?_ (mul_nonneg (by exact sub_nonneg.mpr ht'.2) hc)⟩
  have hv := P.move_first x b ((Layout.atom y Z).prod L) ht
  unfold placed at h
  rwa [h,h,hx.2,he,mul_zero,zero_mul,add_zero, add_le_add_iff_right, mul_le_mul_iff_right₀ hk] at hv

theorem pull_of_routes {a b : S} {g : S → S → ℝ} {k u v c : ℝ}
    (hk : 0 < k) (hv : (v-u)*P.d a b ≤ k*c)
    (hr : ∀ x y z, k * g x y + P.d a b * u ≤
      k * f z y + u*(P.d a x + P.d b z) + v*P.d x z) :
    P.PullTo a b f g c := by
  intro x t ht hx y
  constructor
  · have h := hr x y x
    rw [P.self,P.comm b x,hx.1,hx.2] at h
    apply le_of_mul_le_mul_left _ hk
    linarith only [h]
  · have h := hr x y b
    rw [P.self,hx.1,hx.2] at h
    apply le_of_mul_le_mul_left _ hk
    linarith only [h, mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht.2)]

def SplitGoal (f : S → S → ℝ) (a b x y : S) (c ε : ℝ) : Prop :=
  ∃ g, P.Landscape g ∧ f x y ≤ g x y + ε ∧
    (P.PullTo a b f g (c+ε) ∨ P.PullTo b a f g (-c+ε))

section Split

variable [Fintype X]

def insertCut (T : X × Z × I → ℂ) (V : Quad X Y → ℂ)
    (w : X × Z × I × (Y × Y)) :=
  ∑ j, T (j,w.2.1,w.2.2.1) * V ((w.1,j),w.2.2.2)

variable [Fintype Z] [Fintype I] [Fintype Y]

theorem charge_insert (L : Layout S I) (T : X × Z × I → ℂ)
    {x z a b : S} (y : S) {V : Quad X Y → ℂ} {q : ℝ}
    (h : P.Charge ((wl x z X).prod (wl a b Y)) V q) :
    P.Charge (placed X Z (L.prod (wl a b Y)) x y)
      (insertCut T V) (P.val (placed X Z L z y) T + q) := by
  let M := (placed X Z (L.prod (wl a b Y)) x y).prod (.atom z X)
  have h₁ : M.Local (placed X Z L z y) (fun w => (w.2,w.1.2.1,w.1.2.2.1)) :=
    fun _ _ _ hw => ⟨hw.2,hw.1.2.1,hw.1.2.2.1⟩
  have h₂ : M.Local ((wl x z X).prod (wl a b Y)) (fun w => ((w.1.1,w.2),w.1.2.2.2)) :=
    fun _ _ _ hw => ⟨⟨hw.1.1,hw.2⟩, hw.1.2.2.2⟩
  exact (((P.bound _ T).pull h₁).mul (h.pull h₂)).contract

variable [Nonempty Y]

theorem price_insert_sum {V V' : Quad X Y → ℂ}
    (hv : tmul (W X) (W Y) = V + V')
    (L : Layout S I) {T : X × Z × I → ℂ} (ht : T ≠ 0)
    (a b x y : S) :
    insertCut T V + insertCut T V' ≠ 0 ∧
    P.val (placed X Z (L.prod (wl a b Y)) x y) (insertCut T V + insertCut T V') =
      P.val (placed X Z L x y) T + P.d a b * bits Y := by
  rw [← P.wire, ← P.prod _ _ ht (w_ne _)]
  let e : (X × Z × I × (Y × Y)) ≃ (X × Z × I) × (Y × Y) :=
    ⟨fun w => ((w.1,w.2.1,w.2.2.1),w.2.2.2),
     fun w => (w.1.1,w.1.2.1,w.1.2.2,w.2), fun _ => rfl, fun _ => rfl⟩
  refine P.equiv (e := e) (fun _ _ _ hw => ⟨⟨hw.1,hw.2.1,hw.2.2.1⟩,hw.2.2.2⟩)
    (tmul_ne.mpr ⟨ht,w_ne _⟩) ?_
  intro w
  have he := congrFun hv
  unfold W at he
  simp only [tmul_apply, Pi.add_apply] at he
  classical
  simp only [Pi.add_apply, insertCut, ← Finset.sum_add_distrib, ← mul_add, ← he]
  simp [Tensor.wire, e]

theorem split_finite
    [Fintype R] [Nonempty R] [Fintype R'] [Nonempty R']
    {T : X × Z × I → ℂ} (ht : T ≠ 0) {k B : ℝ} (hk : 0 < k) (L : Layout S I)
    (h : ∀ x y, P.val (placed X Z L x y) T = k * f x y + B)
    {a b : S} (x₀ y₀ : S) {F : Cut X Y R} {G : Cut X Y R'} (hw : Works F G)
    {c ε : ℝ} (hp : (bits R - bits Y) * P.d a b ≤ k*(c+ε))
    (hm : (bits R' - bits Y) * P.d a b ≤ k*(-c+ε))
    (hpen : P.penalty ≤ k*ε) :
    P.SplitGoal f a b x₀ y₀ c ε := by
  have : Nonempty X := ⟨(Function.ne_iff.mp ht).choose.1⟩
  let M := L.prod (wl a b Y)
  let B' := B + P.d a b * bits Y
  let pr := fun V x y => P.val (placed X Z M x y) (insertCut T V)
  let g := fun V x y => (pr V x y - B') / k
  have hg V x y : pr V x y = k * g V x y + B' := by
    unfold g
    rw [mul_div_cancel₀ _ hk.ne', sub_add_cancel]
  have win (V : Quad X Y → ℂ)
      (hw : insertCut T V ≠ 0 ∧
        k * f x₀ y₀ + B + P.d a b * bits Y ≤ pr V x₀ y₀ + P.penalty)
      (hp : P.PullTo a b f (g V) (c+ε) ∨ P.PullTo b a f (g V) (-c+ε)) :
      P.SplitGoal f a b x₀ y₀ c ε := by
    refine ⟨_, ⟨_,_,_, inferInstance, inferInstance, inferInstance,
      M,_,_,_,hw.1,hk,hg V⟩, ?_, hp⟩
    have hv := hg V x₀ y₀
    unfold B' at hv
    apply le_of_mul_le_mul_left _ hk
    linarith only [hw.2,hv,hpen]
  obtain ⟨hne,hv⟩ := P.price_insert_sum hw L ht a b x₀ y₀
  have hor := P.winner (placed X Z M x₀ y₀) hne
  unfold M at hor
  rw [hv,h] at hor
  rcases hor with hw | hw
  · apply win F.eval hw
    left
    apply P.pull_of_routes hk hp
    intro x y z
    have hh := P.charge_insert L T y (P.cut F x z a b x z) hw.1
    change pr F.eval x y ≤ _ at hh
    rw [hg,h] at hh
    unfold B' cost at hh
    rw [P.self,P.self] at hh
    linarith only [hh]
  · apply win (G.eval ∘ rev) hw
    right
    rw [P.comm] at hm
    apply P.pull_of_routes hk hm
    intro x y z
    have hh := P.charge_insert L T y (P.cut_rev G x z a b x z) hw.1
    change pr (G.eval ∘ rev) x y ≤ _ at hh
    rw [hg,h] at hh
    unfold B' cost at hh
    rw [P.self,P.self,P.comm a b] at hh
    linarith only [hh]

end Split

variable {P}

theorem Landscape.split (hf : P.Landscape f) (a b x y : S) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    P.SplitGoal f a b x y c ε := by
  rcases (P.nonneg a b).eq_or_lt with he|he
  · refine ⟨f,hf,le_add_of_nonneg_right hε.le, ?_⟩
    rcases le_total 0 c with h|h
    · exact Or.inl (P.null_pull hf he.symm (add_nonneg h hε.le))
    · exact Or.inr (P.null_pull hf ((P.comm _ _).trans he.symm)
        (add_nonneg (neg_nonneg.mpr h) hε.le))
  obtain ⟨X,Z,I,_,_,_,L,T,k,B,ht,hk,h⟩ := hf
  let s := k / P.d a b
  have hs : 0 < s := div_pos hk he
  obtain ⟨n,hn,hpen,Y,R,R',_,_,_,_,_,_,F,G,hw,hp,hm⟩ := (eventually_gt_atTop (0:ℕ)).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (P.penalty/(k*ε)))).and
      (unbalanced X (s*c) (mul_pos hs hε))) |>.exists

  let e : ((Fin n → X) × (Fin n → Z) × (Fin n → I)) ≃ (Fin n → X × Z × I) :=
    ⟨fun w i => (w.1 i,w.2.1 i,w.2.2 i),
     fun w => (fun i => (w i).1, fun i => (w i).2.1, fun i => (w i).2.2),
     fun _ => rfl, fun _ => rfl⟩
  have hne : tpow T n ≠ 0 := by
    obtain ⟨w,hw⟩ := Function.ne_iff.mp ht
    exact Function.ne_iff.mpr ⟨fun _ => w, Finset.prod_ne_zero_iff.mpr (fun _ _ => hw)⟩
  have hl (x y : S) := P.equiv
    (show (placed _ _ (L.pow n) x y).Local ((placed X Z L x y).pow n) e from
      fun _ _ _ hv i => ⟨fun h => congrFun (hv.1 h) i, fun h => congrFun (hv.2.1 h) i, hv.2.2 i⟩)
    hne (U := tpow T n ∘ e) (fun _ => rfl)
  classical
  have hdim {D u : ℝ} (hd : D ≤ bits Y + (s*u + s*ε)*n) :
      (D - bits Y)*P.d a b ≤ (n*k)*(u+ε) := by
    rw [← mul_add] at hd
    rw [← show s * P.d a b = k from div_mul_cancel₀ _ he.ne']
    linarith only [mul_le_mul_of_nonneg_right hd he.le]
  rw [← mul_neg] at hm
  refine P.split_finite (k := n*k) (B := n*B) (hl x y).1 (by positivity) (L.pow n) ?_
    x y hw (hdim hp) (hdim hm) ?_
  · intro x y
    rw [(hl x y).2,P.pow _ ht,h]
    ring
  · rw [mul_assoc]
    exact (div_le_iff₀ (mul_pos hk hε)).mp hpen

open Set

variable {a b z a' b' z' : S} {t : ℝ}

theorem Landscape.single (hf : P.Landscape f)
    (ht : t ∈ Icc (0:ℝ) 1) (hz : Between P.d a b z t) (y : S) :
    f z y ≤ (1-t) * f a y + t * f b y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, _, h, hp|hp⟩ := hf.split a b z y (f a y - f b y) (half_pos hε)
  · linarith only [h, (hp ht hz y).2, mul_nonneg ht.1 hε.le]
  · have ht' : 1-t ∈ Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    have hz' : Between P.d b a z (1-t) := by
      unfold Between
      rw [P.comm b z, P.comm z a, P.comm b a, sub_sub_cancel]
      exact ⟨hz.2,hz.1⟩
    linarith only [h, (hp ht' hz' y).2, mul_nonneg ht'.1 hε.le]

variable {g : S → S → ℝ} {c ε : ℝ}

theorem PullTo.start (h : P.PullTo a b f g c) (y : S) :
    g a y ≤ f a y ∧ g a y ≤ f b y + c := by
  simpa using h (left_mem_Icc.mpr zero_le_one)
    (show Between P.d a b a 0 by simp [Between,P.self]) y

theorem PullTo.stop (h : P.PullTo a b f g c) (y : S) : g b y ≤ f b y :=
  (h (right_mem_Icc.mpr zero_le_one)
    (show Between P.d a b b 1 by simp [Between,P.self]) y).1

theorem Landscape.couple (hf : P.Landscape f)
    (a b z a' b' z' : S) (hε : 0 < ε) :
    ∃ g, P.Landscape g ∧ f z z' ≤ g z z' + ε ∧
      g a a' ≤ f a a' ∧ g b b' ≤ f b b' ∧
      g a b' + g b a' ≤ (f a a' + f b b' + f a b' + f b a')/2 + ε := by
  obtain ⟨g,hg,h,hp|hp⟩ := hf.split a b z z' ((f a a' - f b a' + f a b' - f b b')/2) hε
  · refine ⟨_,hg,h,(hp.start _).1,hp.stop _, ?_⟩
    linarith only [(hp.start b').2, hp.stop a']
  · refine ⟨_,hg,h,hp.stop _,(hp.start _).1, ?_⟩
    linarith only [(hp.start a').2, hp.stop b']

theorem Landscape.joint [Nonempty S] (hf : P.Landscape f)
    (ht : t ∈ Icc (0:ℝ) 1) (hz : Between P.d a b z t)
    (hz' : Between P.d a' b' z' t) :
    f z z' ≤ (1-t)*f a a' + t*f b b' := by
  let u := fun n : ℕ => (1-t)*t*(1/2:ℝ)^n
  let avg := fun (r : ℝ) (f : S → S → ℝ) =>
    (1-t-r)*f a a' + (t-r)*f b b' + r*(f a b' + f b a')
  suffices h : ∀ n, f z z' ≤ avg (u n) f by
    have hu : Tendsto u atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)).const_mul ((1-t)*t)
    have hc : Continuous (fun r => avg r f) := by unfold avg; fun_prop
    simpa [avg] using ge_of_tendsto (hc.continuousAt.tendsto.comp hu) (Eventually.of_forall h)
  have h1 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  intro n
  induction n generalizing f with
  | zero =>
    unfold avg u
    linarith only [hf.single ht hz z',
      mul_le_mul_of_nonneg_left (hf.swap.single ht hz' a) h1,
      mul_le_mul_of_nonneg_left (hf.swap.single ht hz' b) ht.1]
  | succ n ih =>
    have h0 : 0 ≤ u n := mul_nonneg (mul_nonneg h1 ht.1) (by positivity)
    have hu : u n ≤ (1-t)*t := mul_le_of_le_one_right (mul_nonneg h1 ht.1)
      (pow_le_one₀ (by norm_num) (by norm_num))
    have hl : 0 ≤ 1-t-u n :=
      sub_nonneg.mpr (hu.trans (mul_le_of_le_one_right h1 ht.2))
    have hr : 0 ≤ t-u n := by linarith only [hu, sq_nonneg t]
    have he : u n ≤ 1 := (sub_nonneg.mp hr).trans ht.2
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨g,hg,hz,ha,hb,hc⟩ := hf.couple a b z a' b' z' (half_pos hε)
    rw [show u (n+1) = u n * (1/2) by simp only [u,pow_succ,mul_assoc]]
    have hi := ih hg
    unfold avg at hi ⊢
    linarith only [hz, hi, mul_le_mul_of_nonneg_left ha hl, mul_le_mul_of_nonneg_left hb hr,
      mul_le_mul_of_nonneg_left hc h0, mul_le_mul_of_nonneg_right he hε.le]

end LogPrice

theorem PriceGeometry.assemblyStep : PriceGeometry := by
  constructor
  intro S _ _ P
  exact {
    self := P.self
    comm := P.comm
    triangle := P.triangle
    convex := fun _ _ _ _ _ _ _ => P.landscape_d.joint
    crossing := P.crossing
  }

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end TensorSourceWireGeometryCrossing
