import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.RieszMultiplicity
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

namespace FullMoment
open Dwork
open scoped Classical

variable {p : ℕ} [Fact p.Prime]
variable {I J : Type*} {w : I → PosReal} {v : J → PosReal}

lemma finite_error_surjective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
    (R : E →L[ℂ_[p]] E) [FiniteDimensional ℂ_[p] (LinearMap.range R.toLinearMap)]
    (h : Function.Injective (fun x => x - R x)) :
    Function.Surjective (fun x => x - R x) := by
  let W := LinearMap.range R.toLinearMap
  let T : W →ₗ[ℂ_[p]] W := (LinearMap.id - R.toLinearMap).restrict
    (fun x hx => W.sub_mem hx (LinearMap.mem_range_self R.toLinearMap x))
  have ht : Function.Injective T := by
    intro x y he
    exact Subtype.ext (h (congrArg Subtype.val he))
  intro y
  obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective ht
    (⟨R y, LinearMap.mem_range_self R.toLinearMap y⟩ : W)
  have hh : (z : E) - R z = R y := congrArg Subtype.val hz
  refine ⟨y + z.val, ?_⟩
  change y + z.val - R (y + z.val) = y
  rw [map_add, add_comm (R y), ← sub_sub, add_sub_assoc, hh, add_sub_cancel_right]

lemma finite_error_trunc (S : Finset I)
    (R : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)
    (hp : ∀ x i, i ∉ S → R x i = 0) :
    FiniteDimensional ℂ_[p] (LinearMap.range R.toLinearMap) := by
  let W := LinearMap.range R.toLinearMap
  let f : W →ₗ[ℂ_[p]] (↥S → ℂ_[p]) :=
    { toFun := fun x i => x.val i.val
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }
  apply FiniteDimensional.of_injective f
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply Subtype.ext
  apply WeightedC0.ext
  intro i
  by_cases hi : i ∈ S
  · exact congrFun hx ⟨i, hi⟩
  · obtain ⟨y, hy⟩ := x.property
    change x.val i = 0
    rw [← hy]
    exact hp y i hi

lemma nuclear_surjective
    (T : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)
    (hn : IsNuclear (1 - T)) (hinj : Function.Injective T) :
    Function.Surjective T := by
  obtain ⟨S, hS⟩ := hn.exists_finset_rowSup_le (by norm_num : (0 : ℝ) < 1 / 2)
  let A := (truncProj S).comp (1 - T)
  let W := (1 - T) - A
  have hw : ‖-W‖ < 1 := by
    rw [norm_neg]
    exact lt_of_le_of_lt (norm_sub_truncProj_comp_le S _ (by norm_num) hS) (by norm_num)
  obtain ⟨e, he, _⟩ := neumann_isUnit (-W) hw
  have hv (x : WeightedC0 p I w) : e x = T x + A x := by
    change e.toContinuousLinearMap x = _
    rw [he, add_apply, ContinuousLinearMap.id_apply,
      neg_apply, ← sub_eq_add_neg]
    dsimp only [W]
    rw [sub_apply, sub_apply,
      one_apply_eq_self, sub_sub_eq_add_sub, add_comm x, add_sub_assoc, sub_sub_cancel, add_comm]
  let R := A.comp e.symm.toContinuousLinearMap
  have : FiniteDimensional ℂ_[p] (LinearMap.range R.toLinearMap) := by
    apply finite_error_trunc S
    intro x i hi
    dsimp only [R, A, ContinuousLinearMap.comp_apply]
    rw [truncProj_apply, ite_eq_right hi]
  have ht (x : WeightedC0 p I w) : x - R x = T (e.symm x) := by
    have h := hv (e.symm x)
    rw [e.apply_symm_apply] at h
    exact sub_eq_of_eq_add h
  have hr : Function.Injective (fun x => x - R x) := by
    intro x y hxy
    exact e.symm.injective (hinj ((ht x).symm.trans (hxy.trans (ht y))))
  intro y
  obtain ⟨x, hx⟩ := finite_error_surjective R hr y
  exact ⟨e.symm x, (ht x).symm.trans hx⟩

section Split

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
    [NormedAddCommGroup F] [NormedSpace ℂ_[p] F]

structure StableSplit (T P : E →L[ℂ_[p]] E) : Prop where
  lands : ∀ x, T (P x) = 0
  fixes : ∀ x, T x = 0 → P x = x
  kills : ∀ x, P (T x) = 0
  rest : ∀ x, ∃ y, T y = x - P x

variable {T P : E →L[ℂ_[p]] E} {T' P' : F →L[ℂ_[p]] F}

lemma StableSplit.idempotent (h : StableSplit T P) : P.comp P = P := by
  ext x
  exact h.fixes _ (h.lands x)

lemma StableSplit.range_closed (h : StableSplit T P) :
    IsClosed (LinearMap.range T.toLinearMap : Set E) := by
  have he : LinearMap.range T.toLinearMap = LinearMap.ker P.toLinearMap := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact h.kills y
    · intro hx
      obtain ⟨y, hy⟩ := h.rest x
      change P x = 0 at hx
      rw [hx, sub_zero] at hy
      exact ⟨y, hy⟩
  rw [he]
  exact P.isClosed_ker

lemma StableSplit.intertwine (h : StableSplit T P) (g : StableSplit T' P')
    (D : E →ₗ[ℂ_[p]] F) (hd : ∀ x, D (T x) = T' (D x)) (x : E) :
    D (P x) = P' (D x) := by
  obtain ⟨y, hy⟩ := h.rest x
  have hz : T' (D (P x)) = 0 := by rw [← hd, h.lands, map_zero]
  have he : D x = D (P x) + T' (D y) := by
    rw [← hd, hy, map_sub, add_sub_cancel]
  conv_rhs => rw [he, map_add, g.fixes _ hz, g.kills, add_zero]

lemma StableSplit.intertwine_pow (h : StableSplit T P) (g : StableSplit T' P')
    (u : E →L[ℂ_[p]] E) (u' : F →L[ℂ_[p]] F) (z : ℂ_[p]) (m : ℕ)
    (ht : T = (1 - z • u)^m) (ht' : T' = (1 - z • u')^m)
    (D : E →ₗ[ℂ_[p]] F) (hd : ∀ x, D (u x) = u' (D x)) (x : E) :
    D (P x) = P' (D x) := by
  refine h.intertwine g D ?_ x
  rw [ht, ht']
  clear ht ht'
  induction m with
  | zero => simp
  | succ m ih =>
    intro x
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      sub_apply, sub_apply, one_apply_eq_self,
      one_apply_eq_self, smul_apply, smul_apply,
      map_sub, map_smul, hd, ih]

end Split

lemma nuclear_stable_split_exists
    (T : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)
    (hn : IsNuclear (1 - T)) [FiniteDimensional ℂ_[p] (LinearMap.ker T.toLinearMap)]
    (hs : ∀ x, T (T x) = 0 → T x = 0) :
    ∃ P : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w, StableSplit T P ∧ IsNuclear P := by
  obtain ⟨P, _, _, hP, _, _, _, hmem, hfix⟩ := exists_nuclear_proj (LinearMap.ker T.toLinearMap)
  have hp (x : WeightedC0 p I w) : T (P x) = 0 := hmem x
  have hinj : Function.Injective (T + P) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [add_apply] at hx
    have ht : T x = 0 := hs x (by rw [eq_neg_of_add_eq_zero_left hx, map_neg, hp, neg_zero])
    rwa [ht, zero_add, hfix x ht] at hx
  have hn' : IsNuclear (1 - (T + P)) := by rw [← sub_sub]; exact hn.sub hP
  have hsurj := nuclear_surjective (T + P) hn' hinj
  let e := ContinuousLinearEquiv.ofBijective (T + P) (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)
  let Q := P.comp e.symm.toContinuousLinearMap
  have hrest (x) : ∃ y, T y = x - Q x := by
    refine ⟨e.symm x, ?_⟩
    apply eq_sub_of_add_eq
    exact e.apply_symm_apply x
  have hq (x) : T (Q x) = 0 := hp _
  refine ⟨Q, ⟨hq, ?_, ?_, hrest⟩, hP.comp_right _⟩
  · intro x hx
    obtain ⟨y, hy⟩ := hrest x
    have he : T y = 0 := hs y (by rw [hy, map_sub, hq, hx, sub_zero])
    exact (sub_eq_zero.mp (hy.symm.trans he)).symm
  · intro x
    obtain ⟨y, hy⟩ := hrest (T x)
    have he : T (x-y) = Q (T x) := by rw [map_sub, hy, sub_sub_cancel]
    exact he.symm.trans (hs _ (by rw [he, hq]))

lemma nuclear_one_sub_pow {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}
    (hu : IsNuclear u) (m : ℕ) : IsNuclear (1 - (1 - u)^m) := by
  induction m with
  | zero => rw [pow_zero, sub_self]; exact IsNuclear.zero
  | succ m ih =>
    rw [pow_succ, mul_sub, mul_one, sub_sub_eq_add_sub, add_sub_right_comm]
    exact ih.add (IsNuclear.comp_left _ hu)

theorem riesz_projector [DecidableEq I]
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u)
    {z : ℂ_[p]} (hz : z ≠ 0) :
    ∃ (m : ℕ) (h : ℕ → ℂ_[p]), IsPadicEntire p h ∧ h 0 = 1 ∧ evalEntire h z ≠ 0 ∧
      fredholmDet u = oneSubInvX z ^ m * PowerSeries.mk h ∧
      ∀ k : ℕ, m ≤ k →
        FiniteDimensional ℂ_[p] (genEigenspace u z k) ∧
        Module.finrank ℂ_[p] (genEigenspace u z k) = m ∧
        ∃ P : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w,
          StableSplit ((1 - z • u)^k) P ∧ IsNuclear P := by
  obtain ⟨m, h, hh, hh0, hhne, hfac⟩ :=
    exists_vanishingOrder hu.isPadicEntire_fredholmCoeff (fredholmCoeff_zero u) hz
  have hdet : fredholmDet u = oneSubInvX z ^ m * PowerSeries.mk h := by
    rw [← hfac]
    ext n
    rw [PowerSeries.coeff_mk, coeff_fredholmDet]
  obtain ⟨hfd, hdim, hstab⟩ := finrank_genEigenspace_eq_vanishingOrder hu hz hh hhne hdet
  refine ⟨m, h, hh, hh0, hhne, hdet, fun k hk => ?_⟩
  have hfin : FiniteDimensional ℂ_[p] (genEigenspace u z k) := by rwa [hstab k hk]
  refine ⟨hfin, by rwa [hstab k hk], ?_⟩
  let : FiniteDimensional ℂ_[p] (LinearMap.ker ((1 - z • u)^k).toLinearMap) := hfin
  refine nuclear_stable_split_exists _ (nuclear_one_sub_pow (hu.smul z) k) ?_
  intro x hx
  have ha : x ∈ genEigenspace u z (k+k) := by
    rw [mem_genEigenspace, pow_add, mul_apply_eq_comp]
    exact hx
  rw [hstab _ (by omega), ← hstab k hk] at ha
  exact ha

section Inverse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
    [NormedAddCommGroup F] [NormedSpace ℂ_[p] F]

noncomputable def spectralSeries (u : E →L[ℂ_[p]] E) (z : ℂ_[p]) :
    ℕ → (E →L[ℂ_[p]] E)
  | 0 => 0
  | m + 1 => z • (1 : E →L[ℂ_[p]] E) + spectralSeries u z m * (1 - z • u)

lemma spectralSeries_intertwine (u : E →L[ℂ_[p]] E) (u' : F →L[ℂ_[p]] F)
    (z : ℂ_[p]) (k : ℕ) (D : E →ₗ[ℂ_[p]] F)
    (hd : ∀ x, D (u x) = u' (D x)) (x : E) :
    D (spectralSeries u z k x) = spectralSeries u' z k (D x) := by
  induction k generalizing x with
  | zero => simp [spectralSeries]
  | succ k ih =>
    simp only [spectralSeries, add_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp,
      sub_apply, map_add, map_smul, ih, map_sub, hd]

lemma spectralSeries_inverse (u : E →L[ℂ_[p]] E) (z : ℂ_[p]) (k : ℕ) (x : E) :
    u (spectralSeries u z k x) = x - ((1 - z • u)^k) x := by
  induction k generalizing x with
  | zero => simp [spectralSeries]
  | succ k ih =>
    rw [spectralSeries, add_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp,
      map_add, map_smul, ih, pow_succ, mul_apply_eq_comp, ← add_sub_assoc,
      sub_apply, one_apply_eq_self, smul_apply, add_sub_cancel]

noncomputable def spectralInverse (u P : E →L[ℂ_[p]] E) (z : ℂ_[p]) (k : ℕ) :=
  (spectralSeries u z k).comp P

variable {u P : E →L[ℂ_[p]] E} {v Q : F →L[ℂ_[p]] F} {z : ℂ_[p]} {k : ℕ}

lemma StableSplit.commute (h : StableSplit ((1 - z • u)^k) P) (x : E) :
    u (P x) = P (u x) := h.intertwine_pow h u u z k rfl rfl u.toLinearMap (fun _ => rfl) x

lemma StableSplit.spectral_left (h : StableSplit ((1 - z • u)^k) P) (x : E) :
    spectralInverse u P z k (u x) = P x := by
  rw [spectralInverse, ContinuousLinearMap.comp_apply, ← h.commute]
  refine (spectralSeries_intertwine u u z k u.toLinearMap (fun _ => rfl) (P x)).symm.trans ?_
  change u (spectralSeries u z k (P x)) = _
  rw [spectralSeries_inverse, h.lands, sub_zero]

lemma StableSplit.spectral_right (h : StableSplit ((1 - z • u)^k) P) (x : E) :
    u (spectralInverse u P z k x) = P x := by
  rw [spectralInverse, ContinuousLinearMap.comp_apply, spectralSeries_inverse, h.lands, sub_zero]

lemma StableSplit.spectral_natural (h : StableSplit ((1 - z • u)^k) P)
    (g : StableSplit ((1 - z • v)^k) Q)
    (D : E →ₗ[ℂ_[p]] F) (hd : ∀ x, D (u x) = v (D x)) (x : E) :
    D (spectralInverse u P z k x) = spectralInverse v Q z k (D x) := by
  rw [spectralInverse, spectralInverse, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, spectralSeries_intertwine u v z k D hd,
    h.intertwine_pow g u v z k rfl rfl D hd]

lemma StableSplit.eigenfunctional (h : StableSplit ((1 - z • u)^k) P)
    (hk : 1 ≤ k) (l : E →ₗ[ℂ_[p]] ℂ_[p]) (hl : ∀ x, z * l (u x) = l x) (x : E) :
    l (P x) = l x := by
  obtain ⟨y, hy⟩ := h.rest x
  have he : l (((1 - z • u)^k) y) = 0 := by
    cases k with
    | zero => omega
    | succ m =>
      rw [pow_succ', mul_apply_eq_comp, sub_apply, one_apply_eq_self, smul_apply,
        map_sub, map_smul, smul_eq_mul, hl, sub_self]
  rw [hy, map_sub, sub_eq_zero] at he
  exact he.symm

end Inverse

end FullMoment

namespace FullMoment

variable {p : ℕ} [Fact p.Prime] {z : ℂ_[p]} {k : ℕ}
variable {A A' : Type*} [NormedAddCommGroup A] [NormedSpace ℂ_[p] A]
  [NormedAddCommGroup A'] [NormedSpace ℂ_[p] A']
  {u P : A →L[ℂ_[p]] A} {u' P' : A' →L[ℂ_[p]] A'}

noncomputable abbrev spectralPart (u : A →L[ℂ_[p]] A) (z : ℂ_[p]) (k : ℕ) :=
  LinearMap.ker ((1 - z • u)^k).toLinearMap

lemma StableSplit.mem_part (h : StableSplit ((1 - z • u)^k) P) (x : A) :
    x ∈ spectralPart u z k ↔ P x = x :=
  ⟨h.fixes x, fun hx => (congrArg _ hx.symm).trans (h.lands x)⟩

lemma StableSplit.inverse_mem (h : StableSplit ((1 - z • u)^k) P) (x : A) :
    spectralInverse u P z k x ∈ spectralPart u z k := by
  rw [h.mem_part]
  have he : P (spectralInverse u P z k x) = spectralInverse u P z k (P x) :=
    h.spectral_natural h P.toLinearMap (fun y => (h.commute y).symm) x
  rw [he, spectralInverse, ContinuousLinearMap.comp_apply, h.fixes _ (h.lands x)]
  rfl

lemma StableSplit.map_part (h : StableSplit ((1 - z • u)^k) P)
    (g : StableSplit ((1 - z • u')^k) P') (D : A →ₗ[ℂ_[p]] A')
    (hd : ∀ x, D (u x) = u' (D x)) {x : A} (hx : x ∈ spectralPart u z k) :
    D x ∈ spectralPart u' z k := by
  rw [g.mem_part, ← h.intertwine_pow g u u' z k rfl rfl D hd, (h.mem_part _).mp hx]

section Dagger

variable {B B' : Type*} [AddCommGroup B] [Module ℂ_[p] B]
    [AddCommGroup B'] [Module ℂ_[p] B']

noncomputable def radiusTransfer (u P : A →L[ℂ_[p]] A) (z : ℂ_[p]) (k : ℕ)
    (V : B →ₗ[ℂ_[p]] A) : B →ₗ[ℂ_[p]] A :=
  (spectralInverse u P z k).toLinearMap.comp V

lemma StableSplit.transfer_mem (h : StableSplit ((1 - z • u)^k) P)
    (V : B →ₗ[ℂ_[p]] A) (y : B) :
    radiusTransfer u P z k V y ∈ spectralPart u z k := h.inverse_mem (V y)

lemma StableSplit.transfer_section (h : StableSplit ((1 - z • u)^k) P)
    (V : B →ₗ[ℂ_[p]] A) (J : A →ₗ[ℂ_[p]] B) (hu : ∀ x, V (J x) = u x)
    (x : A) : radiusTransfer u P z k V (J x) = P x := by
  change spectralInverse u P z k (V (J x)) = P x
  rw [hu, h.spectral_left]

lemma StableSplit.transfer_natural (h : StableSplit ((1 - z • u)^k) P)
    (g : StableSplit ((1 - z • u')^k) P')
    (V : B →ₗ[ℂ_[p]] A) (V' : B' →ₗ[ℂ_[p]] A')
    (D : A →ₗ[ℂ_[p]] A') (d : B →ₗ[ℂ_[p]] B')
    (hd : ∀ x, D (u x) = u' (D x)) (hv : ∀ y, D (V y) = V' (d y)) (y : B) :
    D (radiusTransfer u P z k V y) = radiusTransfer u' P' z k V' (d y) := by
  change D (spectralInverse u P z k (V y)) = spectralInverse u' P' z k (V' (d y))
  rw [h.spectral_natural g D hd, hv]

lemma StableSplit.lift_boundary (h : StableSplit ((1 - z • u)^k) P)
    (g : StableSplit ((1 - z • u')^k) P')
    (V : B →ₗ[ℂ_[p]] A) (V' : B' →ₗ[ℂ_[p]] A') (J' : A' →ₗ[ℂ_[p]] B')
    (D : A →ₗ[ℂ_[p]] A') (d : B →ₗ[ℂ_[p]] B')
    (hd : ∀ x, D (u x) = u' (D x)) (hv : ∀ y, D (V y) = V' (d y))
    (hu' : ∀ x, V' (J' x) = u' x)
    {x : A'} (hx : x ∈ spectralPart u' z k) {y : B} (hy : d y = J' x) :
    ∃ a ∈ spectralPart u z k, D a = x := by
  refine ⟨radiusTransfer u P z k V y, h.transfer_mem V y, ?_⟩
  rw [h.transfer_natural g V V' D d hd hv, hy, g.transfer_section V' J' hu',
    (g.mem_part _).mp hx]

lemma StableSplit.lift_exact (h : StableSplit ((1 - z • u)^k) P)
    (g : StableSplit ((1 - z • u')^k) P')
    (V : B →ₗ[ℂ_[p]] A) (V' : B' →ₗ[ℂ_[p]] A') (J' : A' →ₗ[ℂ_[p]] B')
    (D : A →ₗ[ℂ_[p]] A') (d : B →ₗ[ℂ_[p]] B')
    (hd : ∀ x, D (u x) = u' (D x)) (hv : ∀ y, D (V y) = V' (d y))
    (hu' : ∀ x, V' (J' x) = u' x)
    {A'' B'' : Type*} [AddCommGroup A''] [Module ℂ_[p] A'']
    [AddCommGroup B''] [Module ℂ_[p] B'']
    (J'' : A'' →ₗ[ℂ_[p]] B'') (D' : A' →ₗ[ℂ_[p]] A'') (d' : B' →ₗ[ℂ_[p]] B'')
    (hj : ∀ x, d' (J' x) = J'' (D' x))
    (he : ∀ y, d' y = 0 → ∃ t, d t = y)
    {x : A'} (hx : x ∈ spectralPart u' z k) (hclosed : D' x = 0) :
    ∃ a ∈ spectralPart u z k, D a = x := by
  obtain ⟨t, ht⟩ := he (J' x) (by rw [hj, hclosed, map_zero])
  exact h.lift_boundary g V V' J' D d hd hv hu' hx ht

end Dagger

section Comparing

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ_[p] B]
    {v Q : B →L[ℂ_[p]] B}

noncomputable def radiusReturn (u P : A →L[ℂ_[p]] A) (z : ℂ_[p]) (k : ℕ)
    (V : B →L[ℂ_[p]] A) : B →L[ℂ_[p]] A :=
  (spectralInverse u P z k).comp V

lemma radiusReturn_bound (u P : A →L[ℂ_[p]] A) (z : ℂ_[p]) (k : ℕ)
    (V : B →L[ℂ_[p]] A) (x : B) :
    ‖radiusReturn u P z k V x‖ ≤ ‖spectralSeries u z k‖ * (‖P‖ * (‖V‖ * ‖x‖)) := by
  exact ((spectralSeries u z k).le_opNorm (P (V x))).trans
    (mul_le_mul_of_nonneg_left ((P.le_opNorm (V x)).trans
      (mul_le_mul_of_nonneg_left (V.le_opNorm x) (norm_nonneg _))) (norm_nonneg _))

lemma radius_commute (J : A →L[ℂ_[p]] B) (V : B →L[ℂ_[p]] A)
    (hu : ∀ x, V (J x) = u x) (hv : ∀ y, J (V y) = v y) (x : A) :
    J (u x) = v (J x) := by rw [← hu, hv]

lemma StableSplit.return_right (h : StableSplit ((1 - z • u)^k) P)
    (g : StableSplit ((1 - z • v)^k) Q)
    (J : A →L[ℂ_[p]] B) (V : B →L[ℂ_[p]] A)
    (hu : ∀ x, V (J x) = u x) (hv : ∀ y, J (V y) = v y) (y : B) :
    J (radiusReturn u P z k V y) = Q y := by
  have he : J (spectralInverse u P z k (V y)) = spectralInverse v Q z k (J (V y)) :=
    h.spectral_natural g J.toLinearMap (radius_commute J V hu hv) (V y)
  rw [hv, g.spectral_left] at he
  exact he

noncomputable def radiusEquiv (h : StableSplit ((1 - z • u)^k) P)
    (g : StableSplit ((1 - z • v)^k) Q)
    (J : A →L[ℂ_[p]] B) (V : B →L[ℂ_[p]] A)
    (hu : ∀ x, V (J x) = u x) (hv : ∀ y, J (V y) = v y) :
    spectralPart u z k ≃L[ℂ_[p]] spectralPart v z k where
  toFun x := ⟨J x, h.map_part g J.toLinearMap (radius_commute J V hu hv) x.property⟩
  invFun y := ⟨radiusReturn u P z k V y, h.inverse_mem (V y)⟩
  left_inv x := Subtype.ext ((h.transfer_section V.toLinearMap J.toLinearMap hu x).trans
    ((h.mem_part _).mp x.property))
  right_inv y := Subtype.ext ((h.return_right g J V hu hv y).trans
    ((g.mem_part _).mp y.property))
  map_add' x y := Subtype.ext (map_add J x.val y.val)
  map_smul' c x := Subtype.ext (map_smul J c x.val)
  continuous_toFun := (J.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((radiusReturn u P z k V).continuous.comp continuous_subtype_val).subtype_mk _

lemma radiusEquiv_apply (h : StableSplit ((1 - z • u)^k) P)
    (g : StableSplit ((1 - z • v)^k) Q)
    (J : A →L[ℂ_[p]] B) (V : B →L[ℂ_[p]] A)
    (hu : ∀ x, V (J x) = u x) (hv : ∀ y, J (V y) = v y)
    (x : spectralPart u z k) :
    (radiusEquiv h g J V hu hv x).val = J x.val := rfl

lemma radiusEquiv_symm_apply (h : StableSplit ((1 - z • u)^k) P)
    (g : StableSplit ((1 - z • v)^k) Q)
    (J : A →L[ℂ_[p]] B) (V : B →L[ℂ_[p]] A)
    (hu : ∀ x, V (J x) = u x) (hv : ∀ y, J (V y) = v y)
    (y : spectralPart v z k) :
    ((radiusEquiv h g J V hu hv).symm y).val = radiusReturn u P z k V y.val := rfl

end Comparing

noncomputable def spectralMap (h : StableSplit ((1 - z • u)^k) P)
    (g : StableSplit ((1 - z • u')^k) P')
    (D : A →ₗ[ℂ_[p]] A') (hd : ∀ x, D (u x) = u' (D x)) :
    spectralPart u z k →ₗ[ℂ_[p]] spectralPart u' z k :=
  D.restrict (fun _ hx => h.map_part g D hd hx)

lemma radiusEquiv_natural {B B' : Type*} [NormedAddCommGroup B] [NormedSpace ℂ_[p] B]
    [NormedAddCommGroup B'] [NormedSpace ℂ_[p] B']
    {v Q : B →L[ℂ_[p]] B} {v' Q' : B' →L[ℂ_[p]] B'}
    (h : StableSplit ((1 - z • u)^k) P) (h' : StableSplit ((1 - z • u')^k) P')
    (g : StableSplit ((1 - z • v)^k) Q) (g' : StableSplit ((1 - z • v')^k) Q')
    (J : A →L[ℂ_[p]] B) (V : B →L[ℂ_[p]] A)
    (J' : A' →L[ℂ_[p]] B') (V' : B' →L[ℂ_[p]] A')
    (hu : ∀ x, V (J x) = u x) (hv : ∀ y, J (V y) = v y)
    (hu' : ∀ x, V' (J' x) = u' x) (hv' : ∀ y, J' (V' y) = v' y)
    (D : A →ₗ[ℂ_[p]] A') (d : B →ₗ[ℂ_[p]] B')
    (hD : ∀ x, D (u x) = u' (D x)) (hd : ∀ y, d (v y) = v' (d y))
    (hj : ∀ x, d (J x) = J' (D x)) (x : spectralPart u z k) :
    spectralMap g g' d hd (radiusEquiv h g J V hu hv x) =
      radiusEquiv h' g' J' V' hu' hv' (spectralMap h h' D hD x) :=
  Subtype.ext (hj x.val)

end FullMoment

namespace FullMoment

open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {z w : ℂ_[p]} {k m : ℕ}
variable {A A' : Type*} [NormedAddCommGroup A] [NormedSpace ℂ_[p] A]
    [NormedAddCommGroup A'] [NormedSpace ℂ_[p] A']
    {u : A →L[ℂ_[p]] A} {u' : A' →L[ℂ_[p]] A'}

lemma spectral_separation (hz : z ≠ w) {x : A} (h : ((1 - z • u)^k) x = 0)
    (g : ((1 - w • u)^m) x = 0) : x = 0 := by
  have hc : Commute (1 - z • u) (1 - w • u) :=
    (Commute.one_left _).sub_left
      ((Commute.one_right _).sub_right (((Commute.refl u).smul_left z).smul_right w))
  induction k generalizing m x with
  | zero => simpa using h
  | succ k ih =>
    have hx : (1 - z • u) x = 0 := by
      refine ih (m := m) ?_ ?_
      · rwa [pow_succ, mul_apply_eq_comp] at h
      · rw [← mul_apply_eq_comp, (hc.pow_right m).symm.eq, mul_apply_eq_comp, g, map_zero]
    have hx' : x = z • u x := by rwa [sub_apply, one_apply_eq_self, smul_apply, sub_eq_zero] at hx
    suffices u x = 0 by rw [hx', this, smul_zero]
    clear h hx ih
    induction m generalizing x with
    | zero =>
      simp only [pow_zero, one_apply_eq_self] at g
      rw [g, map_zero]
    | succ m ih =>
      have ht : (1 - w • u) x = 0 := by
        have hs : (1 - w • u) x = z • u ((1 - w • u) x) := by
          have h0 : (1 - z • u) x = 0 := by
            rwa [sub_apply, one_apply_eq_self, smul_apply, sub_eq_zero]
          have h1 : (1 - z • u) ((1 - w • u) x) = 0 := by
            rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, h0, map_zero]
          rwa [sub_apply, one_apply_eq_self, smul_apply, sub_eq_zero] at h1
        have hr : u ((1 - w • u) x) = 0 :=
          ih (x := (1 - w • u) x) (by rwa [pow_succ, mul_apply_eq_comp] at g) hs
        rw [hs, hr, smul_zero]
      rw [sub_apply, one_apply_eq_self, smul_apply, sub_eq_zero] at ht
      have he : (z - w) • u x = 0 := by rw [sub_smul, ← hx', ← ht, sub_self]
      exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hz)

lemma StableSplit.annihilate {P Q : A →L[ℂ_[p]] A}
    (h : StableSplit ((1 - z • u)^k) P) (g : StableSplit ((1 - w • u)^m) Q)
    (hz : z ≠ w) (x : A) : P (Q x) = 0 := by
  refine spectral_separation (m := m) hz (h.lands _) ?_
  have he : P (Q x) = Q (P x) :=
    g.intertwine_pow g u u w m rfl rfl P.toLinearMap (fun y => (h.commute y).symm) x
  rw [he]
  exact g.lands _

variable {s : Finset ℂ_[p]} {P : ℂ_[p] → A →L[ℂ_[p]] A}
    {P' : ℂ_[p] → A' →L[ℂ_[p]] A'}

def SpectralFamily (u : A →L[ℂ_[p]] A) (s : Finset ℂ_[p]) (k : ℕ)
    (P : ℂ_[p] → A →L[ℂ_[p]] A) : Prop :=
  ∀ z ∈ s, StableSplit ((1 - z • u)^k) (P z)

lemma SpectralFamily.sum_on_part (h : SpectralFamily u s k P) (hz : z ∈ s)
    {x : A} (hx : x ∈ spectralPart u z k) : ∑ w ∈ s, P w x = x := by
  have he := ((h z hz).mem_part x).mp hx
  rw [sum_eq_single_of_mem z hz, he]
  intro w hw hn
  exact (congrArg (P w) he.symm).trans ((h w hw).annihilate (h z hz) hn x)

lemma SpectralFamily.sum_idempotent (h : SpectralFamily u s k P) (x : A) :
    (∑ z ∈ s, P z (∑ w ∈ s, P w x)) = ∑ z ∈ s, P z x := by
  simp_rw [map_sum]
  rw [sum_comm]
  exact sum_congr rfl fun w hw => h.sum_on_part hw ((h w hw).lands x)

lemma SpectralFamily.lift_boundary (h : SpectralFamily u s k P)
    (g : SpectralFamily u' s k P')
    {B B' : Type*} [AddCommGroup B] [Module ℂ_[p] B] [AddCommGroup B'] [Module ℂ_[p] B']
    (V : B →ₗ[ℂ_[p]] A) (V' : B' →ₗ[ℂ_[p]] A') (J' : A' →ₗ[ℂ_[p]] B')
    (D : A →ₗ[ℂ_[p]] A') (d : B →ₗ[ℂ_[p]] B')
    (hd : ∀ x, D (u x) = u' (D x)) (hv : ∀ y, D (V y) = V' (d y))
    (hu' : ∀ x, V' (J' x) = u' x)
    {x : A'} (hx : ∑ z ∈ s, P' z x = x) {y : B} (hy : d y = J' x) :
    ∃ a : A, (∑ z ∈ s, P z a) = a ∧ D a = x := by
  let f := fun z => radiusTransfer u (P z) z k V y
  refine ⟨∑ z ∈ s, f z, ?_, ?_⟩
  · simp_rw [map_sum]
    rw [sum_comm]
    exact sum_congr rfl fun w hw => h.sum_on_part hw ((h w hw).transfer_mem V y)
  · rw [map_sum]
    refine Eq.trans (sum_congr rfl ?_) hx
    intro z hz
    dsimp only [f]
    rw [(h z hz).transfer_natural (g z hz) V V' D d hd hv, hy,
      (g z hz).transfer_section V' J' hu']

open Dwork

lemma riesz_family {I : Type*} [DecidableEq I] {a : I → PosReal}
    {u : WeightedC0 p I a →L[ℂ_[p]] WeightedC0 p I a} (hu : IsNuclear u)
    (s : Finset ℂ_[p]) (hs : ∀ z ∈ s, z ≠ 0) :
    ∃ m : ℕ, ∀ k : ℕ, m ≤ k →
      ∃ P : ℂ_[p] → WeightedC0 p I a →L[ℂ_[p]] WeightedC0 p I a,
        SpectralFamily u s k P ∧
        ∀ z ∈ s, FiniteDimensional ℂ_[p] (genEigenspace u z k) ∧ IsNuclear (P z) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, fun k _ => ⟨fun _ => 0, fun _ hz => (notMem_empty _ hz).elim,
      fun _ hz => (notMem_empty _ hz).elim⟩⟩
  | @insert z s hz ih =>
    obtain ⟨m, hm⟩ := ih (fun w hw => hs w (mem_insert_of_mem hw))
    obtain ⟨n, _, _, _, _, _, hn⟩ := riesz_projector hu (hs z (mem_insert_self _ _))
    refine ⟨max m n, fun k hk => ?_⟩
    obtain ⟨P, hP, hF⟩ := hm k ((le_max_left _ _).trans hk)
    obtain ⟨hfd, _, Q, hQ, hN⟩ := hn k ((le_max_right _ _).trans hk)
    refine ⟨fun w => if w = z then Q else P w, ?_, ?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | hws
      · simpa only [ite_true] using hQ
      simp only [ite_eq_right (show w ≠ z from fun h => hz (h ▸ hws))]
      exact hP w hws
    · intro w hw
      rcases mem_insert.mp hw with rfl | hws
      · simp only [ite_true]
        exact ⟨hfd, hN⟩
      simp only [ite_eq_right (show w ≠ z from fun h => hz (h ▸ hws))]
      exact hF w hws

end FullMoment

namespace FullMoment

open Finset Module
open scoped Classical

noncomputable section
namespace Coh

variable {K : Type*} [Field K] {E : ℕ → Type*} [∀ d, AddCommGroup (E d)]
  [∀ d, Module K (E d)] [∀ d, FiniteDimensional K (E d)]

def boundaries (D : ∀ d, E d →ₗ[K] E (d+1)) : ∀ d, Submodule K (E d)
  | 0 => ⊥
  | d+1 => LinearMap.range (D d)

def SquareZero (D : ∀ d, E d →ₗ[K] E (d+1)) : Prop :=
  ∀ d x, D (d+1) (D d x) = 0

def ExactAt (D : ∀ d, E d →ₗ[K] E (d+1)) (d : ℕ) : Prop :=
  ∀ x : E d, D d x = 0 → x ∈ boundaries D d

def hdim (D : ∀ d, E d →ₗ[K] E (d+1)) (d : ℕ) : ℕ :=
  finrank K (LinearMap.ker (D d)) - finrank K (boundaries D d)

omit [∀ d, FiniteDimensional K (E d)] in
lemma boundary_le {D : ∀ d, E d →ₗ[K] E (d+1)} (h : SquareZero D) (d : ℕ) :
    boundaries D d ≤ LinearMap.ker (D d) := by
  cases d with
  | zero => exact bot_le
  | succ d =>
    rintro x ⟨y, rfl⟩
    exact h d y

lemma hdim_quotient {D : ∀ d, E d →ₗ[K] E (d+1)} (h : SquareZero D) (d : ℕ) :
    hdim D d = finrank K (LinearMap.ker (D d) ⧸
      LinearMap.range (Submodule.inclusion (boundary_le h d))) := by
  have he := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (Submodule.inclusion (boundary_le h d)))
  rw [LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _)] at he
  unfold hdim
  omega

lemma hdim_at_exact {D : ∀ d, E d →ₗ[K] E (d+1)} {d : ℕ} (h : ExactAt D d) :
    hdim D d = 0 :=
  Nat.sub_eq_zero_of_le (Submodule.finrank_mono
    (show LinearMap.ker (D d) ≤ boundaries D d from fun x hx => h x hx))

lemma dim_decomp {D : ∀ d, E d →ₗ[K] E (d+1)} (h : SquareZero D) (d : ℕ) :
    finrank K (E d) = hdim D d + finrank K (boundaries D d) + finrank K (boundaries D (d+1)) := by
  have he := LinearMap.finrank_range_add_finrank_ker (D d)
  rw [hdim, Nat.sub_add_cancel (Submodule.finrank_mono (boundary_le h d)), add_comm]
  exact he.symm

lemma alt_cancel (b : ℕ → ℤ) (hb : b 0 = 0) (N : ℕ) :
    (∑ d ∈ range (N+1), (-1 : ℤ)^d * (b d + b (d+1))) = (-1 : ℤ)^N * b (N+1) := by
  induction N with
  | zero => simp [hb]
  | succ N ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

lemma euler {D : ∀ d, E d →ₗ[K] E (d+1)} (h : SquareZero D) (N : ℕ) (ht : D N = 0) :
    (∑ d ∈ range (N+1), (-1 : ℤ)^d * finrank K (E d)) =
      ∑ d ∈ range (N+1), (-1 : ℤ)^d * hdim D d := by
  have hb : (finrank K (boundaries D 0) : ℤ) = 0 := by
    rw [boundaries, finrank_bot, Nat.cast_zero]
  have ht' : finrank K (boundaries D (N+1)) = 0 := by
    rw [boundaries, ht, LinearMap.range_zero, finrank_bot]
  calc
    _ = ∑ d ∈ range (N+1), ((-1 : ℤ)^d * hdim D d +
          (-1 : ℤ)^d * ((finrank K (boundaries D d) : ℤ) + finrank K (boundaries D (d+1)))) := by
        refine sum_congr rfl fun d _ => ?_
        rw [dim_decomp h d, Nat.cast_add, Nat.cast_add]
        ring
    _ = _ := by
        rw [sum_add_distrib, alt_cancel (fun d => (finrank K (boundaries D d) : ℤ)) hb,
          ht', Nat.cast_zero, mul_zero, add_zero]

def altDim (K : Type*) [Field K] (E : ℕ → Type*) [∀ d, AddCommGroup (E d)]
    [∀ d, Module K (E d)] (N : ℕ) : ℤ :=
  ∑ d ∈ range (N+1), (-1 : ℤ)^d * finrank K (E d)

lemma top_only {D : ∀ d, E d →ₗ[K] E (d+1)} (h : SquareZero D)
    (N : ℕ) (ht : D N = 0) (he : ∀ d < N, ExactAt D d) :
    altDim K E N = (-1 : ℤ)^N * hdim D N := by
  rw [altDim, euler h N ht, sum_range_succ]
  have hz : (∑ d ∈ range N, (-1 : ℤ)^d * hdim D d) = 0 := by
    refine sum_eq_zero fun d hd => ?_
    rw [hdim_at_exact (he d (mem_range.mp hd)), Nat.cast_zero, mul_zero]
  rw [hz, zero_add]

lemma top_sign {D : ∀ d, E d →ₗ[K] E (d+1)} (h : SquareZero D)
    (N : ℕ) (ht : D N = 0) (he : ∀ d < N, ExactAt D d) :
    (-1 : ℤ)^N * altDim K E N = (hdim D N : ℤ) := by
  rw [top_only h N ht he, ← mul_assoc, ← pow_add,
    (show Even (N + N) from ⟨N,rfl⟩).neg_one_pow, one_mul]

lemma top_two {D : ∀ d, E d →ₗ[K] E (d+1)} (h : SquareZero D)
    (N : ℕ) (ht : D (N+1) = 0) (he : ∀ d < N, ExactAt D d) :
    altDim K E (N+1) = (-1 : ℤ)^(N+1) * ((hdim D (N+1) : ℤ) - hdim D N) := by
  rw [altDim, euler h _ ht, sum_range_succ, sum_range_succ]
  have hz : (∑ d ∈ range N, (-1 : ℤ)^d * hdim D d) = 0 := by
    refine sum_eq_zero fun d hd => ?_
    rw [hdim_at_exact (he d (mem_range.mp hd)), Nat.cast_zero, mul_zero]
  rw [hz, pow_succ]
  ring

lemma top_two_control {D : ∀ d, E d →ₗ[K] E (d+1)} (h : SquareZero D)
    (N : ℕ) (ht : D (N+1) = 0) (he : ∀ d < N, ExactAt D d) :
    ((-1 : ℤ)^(N+1) * altDim K E (N+1)).toNat ≤ hdim D (N+1) ∧
      (-((-1 : ℤ)^(N+1) * altDim K E (N+1))).toNat ≤ hdim D N := by
  rw [top_two h N ht he, ← mul_assoc, ← pow_add,
    (show Even (N + 1 + (N + 1)) from ⟨N + 1,rfl⟩).neg_one_pow, one_mul]
  omega

lemma dimension_two_control {D : ∀ d, E d →ₗ[K] E (d+1)} (h : SquareZero D)
    (ht : D 2 = 0) (he : Function.Injective (D 0)) :
    (altDim K E 2).toNat ≤ hdim D 2 ∧ (-altDim K E 2).toNat ≤ hdim D 1 := by
  have h0 : ExactAt D 0 := by
    intro x hx
    rw [boundaries, Submodule.mem_bot]
    exact (injective_iff_map_eq_zero (D 0)).mp he x hx
  have hc := top_two_control h 1 ht (by
    intro d hd
    obtain rfl : d = 0 := by omega
    exact h0)
  simpa using hc

section Wedge

variable {I : Type*} [Fintype I]
    (K : Type*) [Field K] (W : Finset I → Type*)
    [∀ s, AddCommGroup (W s)] [∀ s, Module K (W s)] [∀ s, FiniteDimensional K (W s)]

abbrev graded (W : Finset I → Type*) (d : ℕ) :=
  ∀ s : {t : Finset I // t.card = d}, W s.val

lemma graded_dimension (d : ℕ) :
    finrank K (graded W d) =
      ∑ s ∈ (univ : Finset (Finset I)).filter (fun s => s.card = d), finrank K (W s) := by
  unfold graded
  rw [finrank_pi_fintype]
  exact (sum_subtype _ (by intro s; simp) (fun s => finrank K (W s))).symm

omit [∀ s, FiniteDimensional K (W s)] in
lemma graded_top (D : ∀ d, graded W d →ₗ[K] graded W (d+1)) :
    D (Fintype.card I) = 0 := by
  apply LinearMap.ext
  intro x
  funext s
  have h := card_le_univ s.val
  rw [s.property] at h
  exact (Nat.not_succ_le_self _ h).elim

lemma graded_alt :
    altDim K (graded W) (Fintype.card I) =
      ∑ s : Finset I, (-1 : ℤ)^s.card * finrank K (W s) := by
  have hm (s : Finset I) (_ : s ∈ univ) : s.card ∈ range (Fintype.card I + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_univ s))
  rw [altDim, ← sum_fiberwise_of_maps_to hm
    (fun s => (-1 : ℤ)^s.card * finrank K (W s))]
  refine sum_congr rfl fun d _ => ?_
  rw [graded_dimension, Nat.cast_sum, mul_sum]
  exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]

lemma graded_parity :
    altDim K (graded W) (Fintype.card I) =
      ((∑ s : {t : Finset I // Even t.card}, finrank K (W s.val) : ℕ) : ℤ) -
      ((∑ s : {t : Finset I // Odd t.card}, finrank K (W s.val) : ℕ) : ℤ) := by
  rw [graded_alt, ← sum_filter_add_sum_filter_not (univ : Finset (Finset I))
    (fun s => Even s.card), sub_eq_add_neg, Nat.cast_sum, Nat.cast_sum, ← sum_neg_distrib]
  congr 1
  · refine Eq.trans ?_ (sum_subtype (p := fun s : Finset I => Even s.card)
      (univ.filter fun s : Finset I => Even s.card) (by intro s; simp)
      (fun s => (finrank K (W s) : ℤ)))
    exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2.neg_one_pow, one_mul]
  · refine Eq.trans ?_ (sum_subtype (p := fun s : Finset I => Odd s.card)
      (univ.filter fun s : Finset I => ¬ Even s.card) (by intro s; simp [Nat.not_even_iff_odd])
      (fun s => -(finrank K (W s) : ℤ)))
    exact sum_congr rfl fun s hs => by
      rw [(Nat.not_even_iff_odd.mp (mem_filter.mp hs).2).neg_one_pow, neg_one_mul]

end Wedge

end Coh
end
end FullMoment
