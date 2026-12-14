import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Norm.Transitivity
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior022
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior024
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior025
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior028
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior032
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior035
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior091
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior093
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior094
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior095
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior013

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Transcendence.Arith.Place.Relative
section
section
noncomputable section

open NumberField Function Filter

namespace OAI.NumberTheory.Transcendence.Arith

variable {F K L M : Type*} [Field F] [NumberField F]
  [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

instance [Algebra K L] : MulAction Gal(L/K) (Place L) where
  smul g := comap (g.symm : L →+* L)
  one_smul := comap_id
  mul_smul g k w := comap_comp w (k.symm : L →+* L) (g.symm : L →+* L)

omit [NumberField K] in
lemma smul_def [Algebra K L] (g : Gal(L/K)) (w : Place L) :
    g • w = w.comap (g.symm : L →+* L) := rfl

end Place

namespace FinPlace

instance [Algebra K L] : MulAction Gal(L/K) (FinPlace L) where
  smul g := comap (g.symm : L →+* L)
  one_smul v := Place.fin.inj (one_smul Gal(L/K) (Place.fin v))
  mul_smul g k v := Place.fin.inj (mul_smul g k (Place.fin v))

omit [NumberField K] in
lemma smul_def [Algebra K L] (g : Gal(L/K)) (w : FinPlace L) :
    g • w = w.comap (g.symm : L →+* L) := rfl

def relE (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.ramificationIdx (𝓞 K)

def relF (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.inertiaDeg (𝓞 K)

end FinPlace

namespace Place

def relDeg (i : K →+* L) (w : Place L) : ℕ := w.deg / (w.comap i).deg

def algebraUnits (v : Place K) : Kˣ →* v.Completionˣ :=
  Units.map (algebraMap _ _).toMonoidHom

@[simp] lemma coe_algebraUnits (v : Place K) (x : Kˣ) :
    (v.algebraUnits x : v.Completion) = algebraMap K v.Completion x := rfl

variable {i : K →+* L} {v : Place K} {w : Place L}

def mapUnits (h : w.comap i = v) : v.Completionˣ →* w.Completionˣ :=
  Units.map (map i h).toMonoidHom

def normMap (h : w.comap i = v) : w.Completionˣ →* v.Completionˣ :=
  letI := mapAlgebra i h
  Units.map (Algebra.norm v.Completion)

end Place

namespace FinPlace
open Place
variable (v : FinPlace K)

def ord (x : (fin v).Completionˣ) : ℤ := - (v.norm_eq_step x.ne_zero).choose

lemma norm_eq (x : (fin v).Completionˣ) : ‖(x : (fin v).Completion)‖ = v.step ^ (-v.ord x) :=
  neg_neg (v.norm_eq_step x.ne_zero).choose ▸ (v.norm_eq_step x.ne_zero).choose_spec

lemma ord_eq_iff (x : (fin v).Completionˣ) (n : ℤ) :
    v.ord x = n ↔ ‖(x : (fin v).Completion)‖ = v.step ^ (-n) := by
  rw [norm_eq, (zpow_right_strictMono₀ v.one_lt_step).injective.eq_iff, neg_inj]

@[simp] lemma ord_one : v.ord 1 = 0 := by simp [ord_eq_iff]

@[simp] lemma ord_mul (x y : (fin v).Completionˣ) : v.ord (x * y) = v.ord x + v.ord y := by
  rw [ord_eq_iff, Units.val_mul, norm_mul, norm_eq, norm_eq,
    ← zpow_add₀ v.step_pos.ne', neg_add]

def ordHom : (fin v).Completionˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (v.ord x)
  map_one' := v.ord_one
  map_mul' := v.ord_mul

lemma ord_surjective : Surjective v.ord := by
  intro n
  obtain ⟨a, ha⟩ := v.exists_norm_eq_step_zpow (-n)
  have ha0 : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ zpow_pos v.step_pos _)
  exact ⟨Units.mk0 a ha0, (v.ord_eq_iff ..).mpr ha⟩

def uniformizer : (fin v).Completionˣ := (v.ord_surjective 1).choose

@[simp] lemma ord_uniformizer : v.ord v.uniformizer = 1 := (v.ord_surjective 1).choose_spec

end FinPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas
section
section
noncomputable section

open NumberField Function Filter Topology
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L M : Type*} [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

variable {i : K →+* L} {j : L →+* M} {v : Place K} {w : Place L} {u : Place M}

abbrev Above (i : K →+* L) (v : Place K) := {w // comap i w = v}

instance (i : K →+* L) (v : Place K) : Fintype (Above i v) :=
  (finite_comap i v).fintype
instance (i : K →+* L) (v : Place K) : Nonempty (Above i v) := by
  obtain ⟨w, hw⟩ := comap_surjective i v
  exact ⟨w, hw⟩

lemma finrank_eq (h : w.comap i = v) :
    letI := mapAlgebra i h
    Module.finrank v.Completion w.Completion = w.relDeg i := by
  rw [relDeg, deg_eq_mul_finrank i h, h, Nat.mul_div_cancel_left _ v.deg_pos]

lemma deg_eq (h : w.comap i = v) : w.deg = v.deg * w.relDeg i := by
  rw [deg_eq_mul_finrank i h, finrank_eq h]

lemma relDeg_pos (i : K →+* L) (w : Place L) : 0 < w.relDeg i :=
  Nat.pos_of_mul_pos_left ((deg_eq (i := i) rfl (w := w)) ▸ w.deg_pos)

@[simp] lemma relDeg_id (v : Place K) : v.relDeg (RingHom.id K) = 1 := by
  rw [relDeg, comap_id, Nat.div_self v.deg_pos]

lemma relDeg_comp (i : K →+* L) (j : L →+* M) (u : Place M) :
    u.relDeg (j.comp i) = (u.comap j).relDeg i * u.relDeg j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).deg_pos
  rw [← deg_eq (i := j.comp i) rfl, u.comap_comp, ← mul_assoc, ← deg_eq (i := i) rfl,
    ← deg_eq (i := j) rfl]

lemma relDeg_equiv (e : K ≃+* L) (w : Place L) : w.relDeg e.toRingHom = 1 := by
  have := relDeg_comp e.symm.toRingHom e.toRingHom w
  rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id L from
    RingHom.ext e.apply_symm_apply, relDeg_id] at this
  exact Nat.eq_one_of_mul_eq_one_left this.symm

lemma sum_weight_above (i : K →+* L) (v : Place K) :
    ∑ w : Above i v, w.val.weight = v.weight := by
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
  simp only [finsum_eq_if]
  exact sum_weight_comap i v

lemma mul_relDeg_weight [Algebra K L] (h : w.comap (algebraMap K L) = v) :
    w.relDeg (algebraMap K L) * v.weight = Module.finrank K L * w.weight := by
  have h1 : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have h2 : (Module.finrank K L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [weight, weight, deg_eq h, ← Module.finrank_mul_finrank ℚ K L]
  push_cast
  field_simp

lemma sum_relDeg (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (v : Place K) :
    ∑ w : Above (algebraMap K L) v, w.val.relDeg (algebraMap K L) = Module.finrank K L := by
  apply_fun (Nat.cast : ℕ → ℝ)
  · apply mul_right_cancel₀ v.weight_pos.ne'
    rw [Nat.cast_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun w _ => mul_relDeg_weight w.property).trans ?_
    rw [← Finset.mul_sum, sum_weight_above]
  · exact Nat.cast_injective

lemma denseRange_algebraUnits (v : Place K) : DenseRange v.algebraUnits := by
  intro x
  rw [mem_closure_iff]
  intro s hs hx
  obtain ⟨y, z, hz, he⟩ := v.denseRange_algebraMap.exists_mem_open
    (Units.isOpenMap_val _ hs) (Set.Nonempty.image _ ⟨x, hx⟩)
  have hy : y ≠ 0 := by
    rintro rfl
    exact z.ne_zero (he.trans (map_zero _))
  exact ⟨z, hz, Units.mk0 y hy, Units.ext he.symm⟩

lemma continuous_mapUnits (h : w.comap i = v) : Continuous (mapUnits h) :=
  Units.continuous_map (continuous_map i h)

@[simp] lemma coe_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    (mapUnits h x : w.Completion) = map i h x := rfl

lemma norm_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    ‖(mapUnits h x : w.Completion)‖ = ‖(x : v.Completion)‖ := norm_map i h x

lemma mapUnits_injective (h : w.comap i = v) : Injective (mapUnits h) :=
  fun _ _ he => Units.ext ((map i h).injective (congrArg Units.val he))

@[simp] lemma mapUnits_algebraUnits (h : w.comap i = v) (x : Kˣ) :
    mapUnits h (v.algebraUnits x) = w.algebraUnits (Units.map i.toMonoidHom x) :=
  Units.ext (map_algebraMap i h x)

lemma mapUnits_comp (h : w.comap i = v) (h' : u.comap j = w) (x : v.Completionˣ) :
    mapUnits (comap_comp_eq h h') x = mapUnits h' (mapUnits h x) :=
  Units.ext (map_comp_apply i j h h' x)

lemma mapUnits_congr {k : K →+* L} (hik : i = k) (h : w.comap i = v) (h' : w.comap k = v) :
    mapUnits h = mapUnits h' := by subst k; rfl

@[simp] lemma mapUnits_id (v : Place K) (x : v.Completionˣ) :
    mapUnits v.comap_id x = x := Units.ext (DFunLike.congr_fun (map_id v) x.val)

lemma mapUnits_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x : v.Completionˣ) :
    mapUnits (comap_symm_eq e h) (mapUnits h x) = x :=
  Units.ext (map_symm_apply_apply e h x)

lemma coe_normMap (h : w.comap i = v) (x : w.Completionˣ) :
    letI := mapAlgebra i h
    (normMap h x : v.Completion) = Algebra.norm v.Completion (x : w.Completion) := rfl

lemma normMap_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    normMap h (mapUnits h x) = x ^ w.relDeg i := by
  let := mapAlgebra i h
  apply Units.ext
  rw [← finrank_eq h]
  exact Algebra.norm_algebraMap x.val

lemma mapAlgebra_comp_tower (h : w.comap i = v) (h' : u.comap j = w) :
    letI := mapAlgebra i h
    letI := mapAlgebra j h'
    letI := mapAlgebra (j.comp i) (comap_comp_eq h h')
    IsScalarTower v.Completion w.Completion u.Completion := by
  let := mapAlgebra i h
  let := mapAlgebra j h'
  let := mapAlgebra (j.comp i) (comap_comp_eq h h')
  exact IsScalarTower.of_algebraMap_eq (map_comp_apply i j h h')

lemma normMap_congr {k : K →+* L} (hik : i = k) (h : w.comap i = v) (h' : w.comap k = v) :
    normMap h = normMap h' := by subst k; rfl

lemma normMap_comp (h : w.comap i = v) (h' : u.comap j = w) (x : u.Completionˣ) :
    normMap (comap_comp_eq h h') x = normMap h (normMap h' x) := by
  let := mapAlgebra i h
  let := mapAlgebra j h'
  let := mapAlgebra (j.comp i) (comap_comp_eq h h')
  have := mapAlgebra_comp_tower h h'
  exact Units.ext Algebra.norm_norm.symm

@[simp] lemma normMap_id (v : Place K) (x : v.Completionˣ) :
    normMap v.comap_id x = x := by simpa using normMap_mapUnits v.comap_id x

lemma normMap_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    normMap h = mapUnits (comap_symm_eq e h) := by
  refine MonoidHom.ext fun x => ?_
  rw [← mapUnits_symm e.symm (comap_symm_eq e h) x]
  change normMap h (mapUnits h _) = mapUnits _ (mapUnits h _)
  rw [normMap_mapUnits, mapUnits_symm e, relDeg_equiv, pow_one]

lemma mapUnits_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    mapUnits h = normMap (comap_symm_eq e h) := (normMap_equiv e.symm _).symm

lemma normMap_mapEquiv {F : Type*} [Field F] [NumberField F]
    {k : M →+* F} {z : Place F} (e : K ≃+* M) (e' : L ≃+* F)
    (hi : w.comap i = v) (hk : z.comap k = u)
    (he : u.comap e.toRingHom = v) (he' : z.comap e'.toRingHom = w)
    (h : ∀ x, k (e x) = e' (i x)) (x : w.Completionˣ) :
    normMap hk (mapUnits he' x) = mapUnits he (normMap hi x) := by
  rw [mapUnits_equiv e', mapUnits_equiv e, ← normMap_comp, ← normMap_comp]
  refine DFunLike.congr_fun (normMap_congr (RingHom.ext fun y => ?_) _ _) x
  change e'.symm (k y) = i (e.symm y)
  apply e'.injective
  rw [← h, e'.apply_symm_apply, e.apply_symm_apply]

end Place

section norm
variable (F : Type*) [NontriviallyNormedField F] [CompleteSpace F]
    {E : Type*} [NormedField E] [NormedAlgebra F E] [FiniteDimensional F E]

omit [FiniteDimensional F E] in
lemma continuous_algebraNorm : Continuous (Algebra.norm F : E →* F) :=
  ContinuousLinearMap.continuous_det.comp (ContinuousLinearMap.mul F E).continuous

lemma norm_algebraNorm (x : E) : ‖Algebra.norm F x‖ = ‖x‖ ^ Module.finrank F E := by
  have lower (y : E) (h : Algebra.norm F y = 1) : 1 ≤ ‖y‖ := by
    by_contra! hy
    have t := ((continuous_algebraNorm F).tendsto _).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hy)
    simp only [Function.comp_def, map_pow, h, one_pow, Algebra.norm_zero] at t
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds t)
  obtain rfl | hx := eq_or_ne x 0
  · rw [Algebra.norm_zero, norm_zero, norm_zero, zero_pow Module.finrank_pos.ne']
  let y := x ^ Module.finrank F E / algebraMap F E (Algebra.norm F x)
  have h0 : Algebra.norm F x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  have hy : Algebra.norm F y = 1 := by
    dsimp only [y]
    rw [div_eq_mul_inv, map_mul, Algebra.norm_inv,
      Algebra.norm_algebraMap, map_pow, mul_inv_cancel₀ (pow_ne_zero _ h0)]
  have hy' := lower y⁻¹ (by rw [Algebra.norm_inv, hy, inv_one])
  rw [norm_inv, one_le_inv₀ (zero_lt_one.trans_le (lower y hy))] at hy'
  have hh := le_antisymm (lower y hy) hy'
  dsimp only [y] at hh
  rw [norm_div, norm_pow, norm_algebraMap', eq_div_iff (norm_ne_zero_iff.mpr h0), one_mul] at hh
  exact hh

end norm

namespace Place

variable {i : K →+* L} {v : Place K} {w : Place L}

lemma continuous_normMap (h : w.comap i = v) : Continuous (normMap h) := by
  let := mapAlgebra i h
  have := mapAlgebra_finite i h
  exact Units.continuous_map (continuous_algebraNorm _)

lemma norm_normMap (h : w.comap i = v) (x : w.Completionˣ) :
    ‖(normMap h x : v.Completion)‖ = ‖(x : w.Completion)‖ ^ w.relDeg i := by
  let := mapAlgebra i h
  have := mapAlgebra_finite i h
  rw [← finrank_eq h]
  exact norm_algebraNorm _ x.val

end Place

namespace FinPlace

open Place

variable (v : FinPlace K)

lemma ord_inv (x : (fin v).Completionˣ) : v.ord x⁻¹ = -v.ord x :=
  map_inv v.ordHom x

lemma ord_pow (x : (fin v).Completionˣ) (n : ℕ) : v.ord (x ^ n) = n * v.ord x :=
  map_pow v.ordHom x n

lemma ord_zpow (x : (fin v).Completionˣ) (n : ℤ) : v.ord (x ^ n) = n * v.ord x :=
  map_zpow v.ordHom x n

lemma ord_div (x y : (fin v).Completionˣ) : v.ord (x / y) = v.ord x - v.ord y :=
  map_div v.ordHom x y

lemma ord_eq_zero_iff (x : (fin v).Completionˣ) :
    v.ord x = 0 ↔ ‖(x : (fin v).Completion)‖ = 1 := by simp [ord_eq_iff]

lemma ord_nonneg_iff (x : (fin v).Completionˣ) :
    0 ≤ v.ord x ↔ ‖(x : (fin v).Completion)‖ ≤ 1 := by
  rw [norm_eq, ← zpow_zero v.step, (zpow_right_strictMono₀ v.one_lt_step).le_iff_le,
    neg_nonpos]

lemma ord_pos_iff (x : (fin v).Completionˣ) :
    0 < v.ord x ↔ ‖(x : (fin v).Completion)‖ < 1 := by
  rw [norm_eq, ← zpow_zero v.step, (zpow_right_strictMono₀ v.one_lt_step).lt_iff_lt,
    neg_neg_iff_pos]

lemma continuous_ord : Continuous v.ord := by
  rw [continuous_def]
  intro s _
  rw [show v.ord ⁻¹' s = ⋃ n ∈ s, v.ord ⁻¹' {n} by ext; simp]
  apply isOpen_biUnion
  intro n _
  rw [show v.ord ⁻¹' {n} = Units.val ⁻¹' Metric.sphere 0 (v.step ^ (-n)) by
    ext x; simp [ord_eq_iff]]
  exact (IsUltrametricDist.isOpen_sphere _ (zpow_ne_zero _ v.step_pos.ne')).preimage
    Units.continuous_val

lemma continuous_ordHom : Continuous v.ordHom := v.continuous_ord

open scoped nonZeroDivisors in
lemma ord_algebraUnits (x : Kˣ) :
    v.ord ((fin v).algebraUnits x) =
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x.val) := by
  rw [ord_eq_iff, coe_algebraUnits, Place.norm_algebraMap, abv_fin, ← radius_span]
  exact radius_eq _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)

lemma norm_pow_deg (x : (fin v).Completionˣ) :
    ‖(x : (fin v).Completion)‖ ^ v.deg = (v.asIdeal.absNorm : ℝ) ^ (-v.ord x) := by
  rw [norm_eq, ← step_pow_deg]
  rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast]

@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  Place.fin.inj (Place.comap_id (fin v))

variable {v} {w : FinPlace L} {i : K →+* L}

lemma comap_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.comap (j.comp i) = (u.comap j).comap i :=
  Place.fin.inj ((fin u).comap_comp j i)

omit [NumberField K] [NumberField L] in
lemma over (h : w.comap i = v) : (fin w).comap i = fin v := congrArg fin h

omit [NumberField K] [NumberField L] in
lemma liesOver_iff [Algebra K L] :
    w.asIdeal.LiesOver v.asIdeal ↔ w.comap (algebraMap K L) = v :=
  ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h.1.symm,
   fun h => ⟨congrArg _ h.symm⟩⟩

omit [NumberField L] in
lemma e_eq (h : w.comap i = v) : w.e = v.e * w.relE i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.ramificationIdx_tower v.asIdeal w.asIdeal

lemma relE_pos (i : K →+* L) (w : FinPlace L) : 0 < w.relE i :=
  Nat.pos_of_mul_pos_left ((e_eq (i := i) (w := w) rfl) ▸ w.e_pos)

omit [NumberField K] [NumberField L] in
lemma f_eq (h : w.comap i = v) : w.f = v.f * w.relF i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.inertiaDeg_tower v.asIdeal w.asIdeal

omit [NumberField K] in
lemma relF_pos (i : K →+* L) (w : FinPlace L) : 0 < w.relF i :=
  Nat.pos_of_mul_pos_left ((f_eq (i := i) (w := w) rfl) ▸ w.f_pos)

lemma relDeg_fin (i : K →+* L) (w : FinPlace L) :
    (fin w).relDeg i = w.relE i * w.relF i := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap i).deg_pos
  rw [show (w.comap i).deg = (fin (w.comap i)).deg from rfl,
    ← Place.deg_eq (over (i := i) rfl), deg_fin, deg_fin, deg, deg,
    e_eq (i := i) rfl, f_eq (i := i) rfl]
  exact mul_mul_mul_comm ..

lemma step_pow_relE (h : w.comap i = v) : w.step ^ w.relE i = v.step := by
  apply pow_left_inj₀ (pow_nonneg w.step_pos.le _) v.step_pos.le v.e_pos.ne' |>.mp
  rw [← pow_mul', ← e_eq h, step_pow_e, step_pow_e, ← h, resPrime_comap]

lemma absNorm_relF (h : w.comap i = v) :
    w.asIdeal.absNorm = v.asIdeal.absNorm ^ w.relF i := by
  rw [absNorm_eq, absNorm_eq, ← pow_mul, ← f_eq h, ← h, resPrime_comap]

lemma ord_mapUnits (h : (fin w).comap i = fin v) (x : (fin v).Completionˣ) :
    w.ord (mapUnits h x) = w.relE i * v.ord x := by
  have he : w.comap i = v := Place.fin.inj h
  rw [ord_eq_iff, norm_mapUnits, norm_eq, ← mul_neg, zpow_mul, zpow_natCast,
    step_pow_relE he]

lemma ord_normMap (h : (fin w).comap i = fin v) (x : (fin w).Completionˣ) :
    v.ord (normMap h x) = w.relF i * w.ord x := by
  have he : w.comap i = v := Place.fin.inj h
  rw [ord_eq_iff, norm_normMap, norm_eq, relDeg_fin, ← zpow_natCast, ← zpow_mul',
    Nat.cast_mul, mul_assoc, zpow_mul, zpow_natCast, step_pow_relE he, mul_neg]

lemma relE_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.relE (j.comp i) = (u.comap j).relE i * u.relE j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).e_pos
  rw [← e_eq (i := j.comp i) rfl, comap_comp, ← mul_assoc, ← e_eq (i := i) rfl, ← e_eq (i := j) rfl]

lemma relE_equiv (e : K ≃+* L) (w : FinPlace L) : w.relE e.toRingHom = 1 := by
  have := relDeg_equiv e (fin w)
  rw [relDeg_fin] at this
  exact Nat.eq_one_of_mul_eq_one_right this

@[simp] lemma relE_id (v : FinPlace K) : v.relE (RingHom.id K) = 1 :=
  relE_equiv (.refl _) v

lemma relF_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.relF (j.comp i) = (u.comap j).relF i * u.relF j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).f_pos
  rw [← f_eq (i := j.comp i) rfl, comap_comp, ← mul_assoc, ← f_eq (i := i) rfl, ← f_eq (i := j) rfl]

lemma relF_equiv (e : K ≃+* L) (w : FinPlace L) : w.relF e.toRingHom = 1 := by
  have := relDeg_equiv e (fin w)
  rw [relDeg_fin] at this
  exact Nat.eq_one_of_mul_eq_one_left this

@[simp] lemma relF_id (v : FinPlace K) : v.relF (RingHom.id K) = 1 :=
  relF_equiv (.refl _) v

lemma eventually_relE (i : K →+* L) : ∀ᶠ w : FinPlace L in cofinite, w.relE i = 1 := by
  let := i.toAlgebra
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ from differentIdeal_ne_bot)
  have hx' : (x : L) ≠ 0 := by exact_mod_cast hx0
  filter_upwards [eventually_iff_fin.mp (eventually_one hx')] with w hw
  have hunr : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    not_dvd_differentIdeal_iff.mp fun hd =>
      (w.abv_eq_one_iff x).mp hw ((Ideal.dvd_iff_le.mp hd) hx)
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

end FinPlace

namespace Place

lemma tendsto_comap (i : K →+* L) : Tendsto (comap i) cofinite cofinite :=
  fun _ h => Set.Finite.preimage' h (fun _ _ => finite_comap ..)

omit [NumberField K] [NumberField L] in
lemma eventually_above (i : K →+* L) {P : Place L → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : Place K in cofinite, ∀ w : Above i v, P w.val := by
  refine (Set.Finite.image (comap i) (show {w | ¬ P w}.Finite from h)).subset ?_
  intro v hv
  change ¬ ∀ w : Above i v, P w.val at hv
  obtain ⟨w, hw⟩ := not_forall.mp hv
  exact ⟨w.val, hw, w.property⟩

def aboveComp (i : K →+* L) (j : L →+* M) (v : Place K) :
    Above (j.comp i) v ≃ Σ w : Above i v, Above j w.val where
  toFun u := ⟨⟨u.val.comap j, (comap_comp ..).symm.trans u.property⟩, u.val, rfl⟩
  invFun z := ⟨z.2.val, comap_comp_eq z.1.property z.2.property⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨w, _⟩, u, (h : u.comap j = w)⟩; subst w; rfl

instance (e : K ≃+* L) (v : Place K) : Subsingleton (Above e.toRingHom v) where
  allEq w z := Subtype.ext
    ((comap_symm_eq e w.property).symm.trans (comap_symm_eq e z.property))

instance (v : Place K) : Subsingleton (Above (RingHom.id K) v) :=
  inferInstanceAs (Subsingleton (Above (RingEquiv.refl K).toRingHom v))

variable [Algebra K L] (g : Gal(L/K)) (w : Place L)

omit [NumberField K] in
lemma comap_smul_self : (g • w).comap (g : L →+* L) = w :=
  show (g⁻¹ • g • w) = w from inv_smul_smul ..

omit [NumberField K] in
lemma smul_eq_iff (z : Place L) :
    g • w = z ↔ z.comap (g : L →+* L) = w :=
  (eq_comm.trans (inv_smul_eq_iff ..).symm)

omit [NumberField K] in
@[simp] lemma base_smul : (g • w).base = w.base := base_comap ..

omit [NumberField K] in
@[simp] lemma deg_smul : (g • w).deg = w.deg := by
  rw [deg_eq (comap_smul_self g w)]
  exact (congrArg (w.deg * ·) (relDeg_equiv g.toRingEquiv _)).trans (mul_one _)

omit [NumberField K] in
@[simp] lemma weight_smul : (g • w).weight = w.weight := by simp [weight]

omit [NumberField K] in
lemma abv_smul (x : L) : (g • w).abv x = w.abv (g.symm x) := abv_comap ..

omit [NumberField K] in
@[simp] lemma abv_smul_apply (x : L) : (g • w).abv (g x) = w.abv x := by
  simp [abv_smul]

@[simp] lemma comap_smul :
    (g • w).comap (algebraMap K L) = w.comap (algebraMap K L) :=
  ext fun x => by simp [abv_smul]

@[simp] lemma relDeg_smul :
    (g • w).relDeg (algebraMap K L) = w.relDeg (algebraMap K L) := by simp [relDeg]

instance (v : Place K) : MulAction Gal(L/K) (Above (algebraMap K L) v) where
  smul s z := ⟨s • z.val, (comap_smul _ _).trans z.property⟩
  one_smul _ := Subtype.ext (one_smul Gal(L/K) _)
  mul_smul s t _ := Subtype.ext (mul_smul s t _)

@[simp] lemma Above.val_smul {v : Place K} (z : Above (algebraMap K L) v) :
    (g • z).val = g • z.val := rfl

omit [NumberField K] in
lemma smul_fin (z : FinPlace L) : g • fin z = fin (g • z) := rfl
omit [NumberField K] in
lemma smul_inf (z : InfinitePlace L) : g • inf z = inf (g • z) := rfl

lemma normMap_gal {v : Place K} {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v)
    (h : z.comap (g : L →+* L) = y) (x : y.Completionˣ) :
    normMap hz (mapUnits h x) = normMap hy x :=
  (normMap_mapEquiv (.refl K) g.toRingEquiv hy hz (comap_id v) h
    (fun a => (g.commutes a).symm) x).trans (mapUnits_id ..)

lemma mapUnits_gal {v : Place K} {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v)
    (h : z.comap (g : L →+* L) = y) (x : v.Completionˣ) :
    mapUnits h (mapUnits hy x) = mapUnits hz x := by
  rw [← mapUnits_comp, mapUnits_congr (RingHom.ext g.commutes) _ hz]

end Place

namespace FinPlace

abbrev Above (i : K →+* L) (v : FinPlace K) := {w // comap i w = v}

open Place

variable (i : K →+* L) (v : FinPlace K)

def aboveEquiv : Above i v ≃ Place.Above i (fin v) :=
  Equiv.ofBijective (fun w => ⟨fin w.val, over w.property⟩)
    ⟨fun _ _ h => Subtype.ext (Place.fin.inj (congrArg Subtype.val h)), by
      rintro ⟨_ | z, h⟩
      · cases h
      · exact ⟨⟨z, Place.fin.inj h⟩, rfl⟩⟩

instance : Fintype (Above i v) := Fintype.ofEquiv _ (aboveEquiv i v).symm
instance : Nonempty (Above i v) := ⟨(aboveEquiv i v).symm (Classical.arbitrary _)⟩

lemma finite_comap : {w | comap i w = v}.Finite :=
  Set.finite_coe_iff.mp (inferInstanceAs (Finite (Above i v)))

lemma comap_surjective : Surjective (comap i) := fun _ =>
  ⟨_, (Classical.arbitrary (Above i _)).property⟩

lemma tendsto_comap : Tendsto (comap i) cofinite cofinite :=
  fun _ h => Set.Finite.preimage' h (fun _ _ => finite_comap ..)

omit [NumberField K] [NumberField L] in
lemma eventually_above {P : FinPlace L → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ a : FinPlace K in cofinite, ∀ w : Above i a, P w.val := by
  refine (Set.Finite.image (comap i) (show {w | ¬ P w}.Finite from h)).subset ?_
  intro a ha
  obtain ⟨w, hw⟩ := not_forall.mp ha
  exact ⟨w.val, hw, w.property⟩

variable [Algebra K L] (g : Gal(L/K)) (w : FinPlace L)

omit [NumberField K] in
lemma comap_smul_self : (g • w).comap (g : L →+* L) = w :=
  Place.fin.inj (Place.comap_smul_self g (fin w))

@[simp] lemma comap_smul :
    (g • w).comap (algebraMap K L) = w.comap (algebraMap K L) :=
  Place.fin.inj (Place.comap_smul g (fin w))

omit [NumberField K] in
@[simp] lemma resPrime_smul : (g • w).resPrime = w.resPrime := resPrime_comap ..

omit [NumberField K] in
@[simp] lemma e_smul : (g • w).e = w.e := by
  rw [e_eq (comap_smul_self g w)]
  exact (congrArg _ (relE_equiv g.toRingEquiv _)).trans (mul_one _)

@[simp] lemma relE_smul :
    (g • w).relE (algebraMap K L) = w.relE (algebraMap K L) := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap (algebraMap K L)).e_pos
  rw [← e_eq (comap_smul g w), ← e_eq (i := algebraMap K L) rfl, e_smul]

omit [NumberField K] in
@[simp] lemma f_smul : (g • w).f = w.f := by
  rw [f_eq (comap_smul_self g w)]
  exact (congrArg _ (relF_equiv g.toRingEquiv _)).trans (mul_one _)

@[simp] lemma relF_smul :
    (g • w).relF (algebraMap K L) = w.relF (algebraMap K L) := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap (algebraMap K L)).f_pos
  rw [← f_eq (comap_smul g w), ← f_eq (i := algebraMap K L) rfl, f_smul]

omit [NumberField K] in
@[simp] lemma absNorm_smul : (g • w).asIdeal.absNorm = w.asIdeal.absNorm := by
  simp [absNorm_eq]

omit [NumberField K] in
lemma abv_smul (x : L) : (g • w).abv x = w.abv (g.symm x) := Place.abv_smul g (fin w) x

open scoped Pointwise in
omit [NumberField K] in
lemma asIdeal_smul : (g • w).asIdeal = g • w.asIdeal :=
  Ideal.ext fun _ => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl

end FinPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Descent
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Tensor Arith NumberField

variable {K F X : Type} [Field K] [NumberField K] [Field F] [NumberField F]

namespace Price

private def logArch (T : X → K) : Place K → ℝ
  | .inf v => Real.log (archEu v T)
  | .fin _ => 0

private lemma finite_arch (T : X → K) : Function.HasFiniteSupport (logArch T) :=
  (Set.finite_range Place.inf).subset (by
    rintro (_ | _) h
    · exact ⟨_, rfl⟩
    · exact (h rfl).elim)

private lemma arch_eq (T : X → K) :
    arch T = ∑ᶠ v, v.weight * logArch T v := by
  have hf : Function.HasFiniteSupport (fun v => v.weight * logArch T v) :=
    (finite_arch T).mul_right Place.weight
  rw [Place.finsum_split hf]
  simp [logArch, arch]

lemma arch_map (i : K →+* F) (T : X → K) : arch (i ∘ T) = arch T := by
  rw [arch_eq, arch_eq, ← Place.weighted_comap i (finite_arch T)]
  exact finsum_congr fun w => by cases w <;> rfl

end Price

namespace ColdPrice

variable [Finite X] {A : Type} [Field A]

private lemma weight_above (i : K →+* F) (v : FinPlace K) :
    ∑ w : FinPlace.Above i v, w.val.place.weight = v.place.weight := by
  rw [← Place.sum_weight_above i v.place, ← (FinPlace.aboveEquiv i v).sum_comp]
  rfl

theorem ProductFormulaAt.from_subfield {H : ColdPrice A} {j : F →+* A}
    (h : H.ProductFormulaAt j) (i : K →+* F) (L : Layout Plane X) {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (FinPlace K)) {t : ℝ} (ht : 0 < t) :
    ∃ P : s → (Σ w, Sample H j t w),
      (∀ v : s, ∀ x : K, (P v).2.av (j (i x)) = v.val.abv x ^ t) ∧
      0 ≤ (∑ v : s, v.val.place.weight *
        ((P v).2.price.real L (j ∘ i ∘ T) - H.real L (j ∘ i ∘ T))) + t * Price.arch T := by
  have hinj : Function.Injective
      (fun k : (Σ v : s, FinPlace.Above i v) => k.2.val) := by
    rintro ⟨v, w⟩ ⟨v', w'⟩ (e : w.val = w'.val)
    have ev : v = v' := Subtype.ext (by rw [← w.property, ← w'.property, e])
    subst v'
    cases Subtype.ext e
    rfl
  have hn' : i ∘ T ≠ 0 := by simpa [funext_iff] using hn
  have hi' : ∀ x, IsIntegral ℤ ((i ∘ T) x) := fun x =>
    (hi x).map_of_comp_eq (.id ℤ) i (Subsingleton.elim ..)
  obtain ⟨P, hP⟩ := h.query L hn' hi' hinj ht
  rw [Price.arch_map, Fintype.sum_sigma] at hP
  choose w hw using fun v : s => Finite.exists_max (fun w =>
    (P ⟨v, w⟩).price.real L (j ∘ i ∘ T))
  refine ⟨fun v => ⟨_, P ⟨v, w v⟩⟩, fun v x => ?_, ?_⟩
  · refine ((P ⟨v, w v⟩).av_map _).trans ?_
    change (w v).val.abv (i x) ^ t = _
    rw [← FinPlace.abv_comap, (w v).property]
  · refine hP.trans (add_le_add (Finset.sum_le_sum fun v _ => ?_) le_rfl)
    rw [← weight_above i v, Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (sub_le_sub (hw v z) le_rfl) z.val.place.weight_pos.le

end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence Tensor Arith Filter Topology IntermediateField

variable {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]

namespace Tower

variable {I : Type} {F : I → Type} [∀ i, Field (F i)]

def Grows (u : Ultrafilter I) (φ : ∀ i, A → F i) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (j : K →+* A),
    ∀ᶠ i in u, ∃ e : K →+* F i, φ i ∘ j = e

variable {u : Ultrafilter I} {φ : ∀ i, A → F i}

lemma in_number_field (x y : A) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* A) (a b : K),
      x = j a ∧ y = j b := by
  let K := adjoin ℚ ({x, y} : Set A)
  have : FiniteDimensional ℚ K :=
    finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  exact ⟨K, inferInstance, .mk, K.val.toRingHom,
    ⟨x, subset_adjoin _ _ (by simp)⟩, ⟨y, subset_adjoin _ _ (by simp)⟩, rfl, rfl⟩

lemma Grows.model (g : Grows u φ) : Model u φ := by
  have aux (x y : A) : ∀ᶠ i in u,
      φ i 0 = 0 ∧ φ i 1 = 1 ∧
      φ i (x+y) = φ i x + φ i y ∧ φ i (x*y) = φ i x * φ i y := by
    obtain ⟨K, _, _, j, a, b, rfl, rfl⟩ := in_number_field x y
    filter_upwards [g j] with i ⟨e, h⟩
    have h' (z : K) : φ i (j z) = e z := congrFun h z
    rw [← map_zero j, ← map_one j, ← map_add j, ← map_mul j]
    simp only [h']
    simp
  exact ⟨(aux 0 0).mono fun _ => And.left,
    (aux 0 0).mono fun _ h => h.2.1,
    fun x y => (aux x y).mono fun _ h => h.2.2.1,
    fun x y => (aux x y).mono fun _ h => h.2.2.2⟩

variable {K : Type} [Field K] [NumberField K]

lemma finite_range (x : K) :
    (Set.range (fun v : Place K => v.abv x)).Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact (Set.finite_singleton 0).subset (by rintro _ ⟨v, rfl⟩; simp)
  have hs := eventually_cofinite.mp (Place.eventually_one hx)
  apply ((hs.image (fun v => v.abv x)).insert 1).subset
  rintro _ ⟨v, rfl⟩
  exact (eq_or_ne (v.abv x) 1).imp id (fun h => ⟨v, h, rfl⟩)

variable [∀ i, NumberField (F i)]

lemma Grows.stable (g : Grows u φ) (w : ∀ i, FinPlace (F i)) (x : A) :
    ∃ b, ∀ᶠ i in u, (w i).abv (φ i x) = b := by
  obtain ⟨E, _, _, j, a, _, rfl, _⟩ := in_number_field x 0
  let s := Set.range (fun v : Place E => v.abv a)
  have : Finite s := (finite_range a).to_subtype
  have h : ∀ᶠ i in u, ∃ b : s, (w i).abv (φ i (j a)) = b := by
    filter_upwards [g j] with i ⟨e, h⟩
    rw [show φ i (j a) = e a from congrFun h a, ← FinPlace.abv_comap]
    exact ⟨⟨_, Place.fin _, rfl⟩, rfl⟩
  obtain ⟨b, hb⟩ := frequently_exists.mp h.frequently
  exact ⟨b, Ultrafilter.frequently_iff_eventually.mp hb⟩

abbrev Local (p : ColdPrice K) (t : ℝ) :=
  Σ w, p.Sample (.id K) t w

lemma local_nonempty (p : ColdPrice K) (hp : p.ProductFormulaAt (.id K)) {t : ℝ} (ht : 0 < t) :
    Nonempty (Local p t) := by
  obtain ⟨w, h⟩ := Place.base_surjective (K := K) (some ⟨2, Nat.prime_two⟩)
  cases w with
  | inf => cases h
  | fin w => exact ⟨⟨w, (hp.sample_nonempty ht w).some⟩⟩

variable {p : ∀ i, ColdPrice (F i)} {H : ColdPrice A} {j : K →+* A} {t : ℝ}

lemma Grows.sample (g : Grows u φ)
    (hH : Converges u φ (fun i => (p i).toFlexPrice) H.toFlexPrice)
    (P : ∀ i, Local (p i) t) {v : FinPlace K}
    (hv : ∀ᶠ i in u, ∀ x : K, (P i).2.av (φ i (j x)) = v.abv x ^ t) :
    ∃ Q : H.Sample j t v,
      Converges u φ (fun i => (P i).2.price.toFlexPrice) Q.price.toFlexPrice := by
  obtain ⟨av, tr⟩ : ∃ av, Tracks u φ (fun i => (P i).2.av) av := by
    apply g.model.track_of_stable
    intro x
    obtain ⟨b, hb⟩ := g.stable (fun i => (P i).1) x
    refine ⟨b ^ t, hb.mono fun i hi => ?_⟩
    exact ((P i).2.av_map _).trans (congrArg (· ^ t) hi)
  obtain ⟨Q, hQ⟩ := g.model.price_limit tr fun i => (P i).2.price
  refine ⟨⟨av, Q, ?_, ?_⟩, hQ⟩
  · intro x
    obtain ⟨i, hi, h⟩ := (hv.and (tr (j x))).exists
    exact h.symm.trans (hi x)
  · intro X _ L T h
    refine le_of_tendsto_of_tendsto (hQ L T) (hH L T) ?_
    filter_upwards [tr.all T] with i hi
    exact (P i).2.upper L fun x => (hi x).le.trans (h x)

lemma Grows.pf (g : Grows u φ)
    (h : ∀ i, ∃ q : ColdPrice (F i), q.ProductFormulaAt (.id _)) :
    ∃ q : ColdPrice A, q.ProductFormula := by
  choose p hp using h
  obtain ⟨H, hH⟩ := g.model.cold_limit p
  refine ⟨H, ?_⟩
  intro K _ _ j X _ L T hn hi s t ht

  have stage : ∀ᶠ i in u, ∃ P : s → Local (p i) t,
      (∀ v : s, ∀ x, (P v).2.av ((φ i ∘ j) x) = v.val.abv x ^ t) ∧
      0 ≤ (∑ v : s, v.val.place.weight *
        ((P v).2.price.real L (φ i ∘ j ∘ T) - (p i).real L (φ i ∘ j ∘ T))) + t * arch T := by
    filter_upwards [g j] with i ⟨e, he⟩
    rw [← Function.comp_assoc, he]
    exact ColdPrice.ProductFormulaAt.from_subfield (hp i) e L hn hi s ht

  obtain ⟨B, hB, h⟩ := eventually_iff_exists_mem.mp stage
  have : ∀ i, Nonempty (Local (p i) t) := fun i => local_nonempty (p i) (hp i) ht
  choose! P hP using h

  choose Q hQ using fun v : s =>
    g.sample hH (fun i => P i v) (v := v.val) (j := j)
      (mem_of_superset hB fun i hi => (hP i hi).1 v)

  exact ⟨Q, ge_of_tendsto ((tendsto_finsetSum _ fun v _ =>
    ((Converges.real (hQ v) g.model L _).sub (hH.real g.model L _)).const_mul _).add_const _)
    (mem_of_superset hB fun i hi => (hP i hi).2)⟩

end Tower

namespace Tower

open scoped Classical

structure Stage where
  field : IntermediateField ℚ ℂ
  [fd : FiniteDimensional ℚ field]
  mem : Complex.I ∈ field

local instance (a : Stage) : FiniteDimensional ℚ a.field := a.fd

instance : Nonempty Stage := by
  have := adjoin.finiteDimensional (Complex.isIntegral_I ℚ)
  exact ⟨⟨ℚ⟮Complex.I⟯, mem_adjoin_simple_self _ _⟩⟩

instance : Preorder Stage := Preorder.lift Stage.field

def Stage.enlarge (s : Stage) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] : Stage :=
  ⟨s.field ⊔ E, (le_sup_left : s.field ≤ s.field ⊔ E) s.mem⟩

instance : IsDirectedOrder Stage :=
  ⟨fun s t => ⟨s.enlarge t.field,
    (le_sup_left : s.field ≤ s.field ⊔ t.field),
    (le_sup_right : t.field ≤ s.field ⊔ t.field)⟩⟩

def project (σ : A →+* ℂ) (s : Stage) (x : A) : s.field.toSubfield :=
  if h : σ x ∈ s.field then ⟨σ x, h⟩ else 0

omit [CharZero A] [Algebra.IsAlgebraic ℚ A] in
lemma grows_project (σ : A →+* ℂ) : Grows (Ultrafilter.of atTop) (project σ) := by
  intro K _ _ j
  let f := (σ.comp j).toRatAlgHom
  have := f.equivFieldRange.toLinearEquiv.finiteDimensional
  let s₀ := (Classical.arbitrary Stage).enlarge f.fieldRange
  filter_upwards [(eventually_ge_atTop s₀).filter_mono (Ultrafilter.of_le _)] with s hs
  have hr : f.fieldRange ≤ s₀.field := le_sup_right
  have h (x : K) : σ (j x) ∈ s.field :=
    (hr.trans hs) (show f x ∈ f.fieldRange from ⟨x, rfl⟩)
  exact ⟨(σ.comp j).codRestrict _ h, funext fun x => dite_eq_left (h x)⟩

instance (s : Stage) : NumberField s.field.toSubfield :=
  @NumberField.mk _ _ _ s.fd

end Tower

open Tower

theorem LocalProductFormula.global (h : LocalProductFormula) : ∃ H : ColdPrice A, H.ProductFormula := by
  let σ : A →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact Grows.pf (grows_project σ.toRingHom) fun s => h _ s.mem

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

-- OpenAI math · OAI.NumberTheory.ABC.HeightPrice.Close
section
namespace OAI.NumberTheory.ABC.HeightPrice

open NumberField
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]

private theorem arch_restrict (i : K →+* F) {H : ColdPrice F} (ha : ArchOnly H) :
    ArchOnly (H.restrict i) := by
  intro X _ L T hT hi hall
  apply ha L (T := i ∘ T) (by simpa [funext_iff] using hT)
    (fun x => (hi x).map_of_comp_eq (.id ℤ) i (Subsingleton.elim ..))
  intro n
  obtain ⟨E, Z, he, hE, hZ⟩ := hall n
  refine ⟨i ∘ E, i ∘ Z, funext fun x => ?_, fun w => hE (w.comap i), hZ⟩
  have he' := congrArg i (congrFun he x)
  simpa [tpow_apply] using he'

private theorem pf_restrict (i : K →+* F) {H : ColdPrice F} (hp : H.ProductFormulaAt (.id F)) :
    (H.restrict i).ProductFormulaAt (.id K) := by
  intro X _ L T hT hi s t ht
  obtain ⟨P, hP, h⟩ := hp.from_subfield i L hT hi s ht
  let Q (v : s) : (H.restrict i).Sample (.id K) t v := {
    av := (P v).2.av.comp i.injective
    price := (P v).2.price.restrict i (fun _ => rfl)
    av_map := hP v
    upper := by
      intro X _ M T hi'
      exact (P v).2.upper (T := i ∘ T) M hi' }
  exact ⟨Q, h⟩

open IntermediateField in
theorem exists_price : HasPrice := by
  intro K _ _

  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let F := f.fieldRange
  let G := ℚ⟮Complex.I⟯
  let B := F ⊔ G
  have : FiniteDimensional ℚ F := f.equivFieldRange.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ G := adjoin.finiteDimensional (Complex.isIntegral_I ℚ)
  have : FiniteDimensional ℚ B := by unfold B; infer_instance
  let C := B.toSubfield
  have : NumberField C := show NumberField B from .mk
  have hI : Complex.I ∈ C :=
    (show G ≤ B from le_sup_right) (mem_adjoin_simple_self ℚ Complex.I)
  let i : K →+* C :=
    ((inclusion (show F ≤ B from le_sup_left)).comp f.equivFieldRange.toAlgHom).toRingHom

  obtain ⟨H, ha, htp⟩ := exists_of_heightObstruction heightObstruction C hI
  have hp : H.ProductFormulaAt (.id C) := Envelope.thermalize H (archOnly_height ha) htp
  exact ⟨H.restrict i, menu (arch_restrict i ha), pf_restrict i hp⟩

end OAI.NumberTheory.ABC.HeightPrice
end

-- OpenAI math · OAI.NumberTheory.ABC.Cost.UpperBasic
section
section

namespace OAI.NumberTheory.ABC.Cost.UpperPrice

open OAI.NumberTheory.Transcendence.Tensor

variable {F X Y : Type} [Field F]
variable {R : UpperPrice F}
variable {L : Layout Plane X} {M : Layout Plane Y}
variable {T T' : X → F} {U : Y → F} {b c : ℝ}

namespace Cheap

section
variable [Finite X] [Finite Y] (h : R.Cheap L T b)
include h

theorem mono (bc : b ≤ c) : R.Cheap L T c :=
  R.mono' h bc

theorem res (hr : L.Res T M U) : R.Cheap M U b :=
  R.res' h hr

theorem tmul (h' : R.Cheap M U c) :
    R.Cheap (L.prod M) (tmul T U) (b+c) :=
  R.tmul' h h'

theorem tpow (n : ℕ) :
    R.Cheap (L.pow n) (tpow T n) (n*b) := by
  simpa using R.tpi (fun (_ : Fin n) => h)

theorem congr {L' : Layout Plane X}
    (hL : L = L') (hT : ∀ x, T x = T' x) (hb : b = c) :
    R.Cheap L' T' c :=
  hL ▸ funext hT ▸ hb ▸ h

theorem neg : R.Cheap L (-T) b := by
  apply h.res
  change L.Res T L (fun x => -T x)
  simpa using Layout.res_mul T (L.pure_const (-1))

theorem pull {f : Y → X} (hf : M.Local L f) :
    R.Cheap M (fun y => T (f y)) b :=
  h.res (Layout.res_pull T hf)

theorem of_pull (f : Y → X) (hf : M.Local L f) (he : ∀ y, U y = T (f y)) :
    R.Cheap M U b :=
  funext he ▸ h.pull hf

theorem of_pull_mul (f : Y → X) (g : Y → F)
    (hf : M.Local L f) (hg : M.Pure g)
    (he : ∀ y, U y = T (f y) * g y) :
    R.Cheap M U b :=
  funext he ▸ h.res (Layout.res_pull_mul T hf hg)

theorem of_pull_contract {Z : Type} [Fintype Z] (N : Layout Plane Z)
    (f : Y × Z → X) (g : Y × Z → F)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g)
    (he : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    R.Cheap M U b :=
  funext he ▸ h.res (Layout.res_pull_contract T hf hg)

variable {s : Finset Plane}

theorem add (h' : R.Cheap L T' c) (hs : s.Nonempty) (hL : L.supp ⊆ s) :
    R.Cheap L (T + T') (max b c + Flat.width s * Real.log 2) := by
  have hi : ∀ i, R.Cheap L (![T,T'] i) (max b c) := by
    intro i
    fin_cases i
    · exact h.mono (le_max_left ..)
    · exact h'.mono (le_max_right ..)
  simpa [Fin.sum_univ_two] using R.sum hs hL hi

theorem sub (h' : R.Cheap L T' c) (hs : s.Nonempty) (hL : L.supp ⊆ s) :
    R.Cheap L (T - T') (max b c + Flat.width s * Real.log 2) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg hs hL

end

theorem of_kernel [Fintype X] [Finite Y] (h : R.Cheap L T b)
    (f : X × Y → F) (hf : (L.prod M).Pure f)
    (he : ∀ y, U y = ∑ x, T x * f (x,y)) :
    R.Cheap M U b :=
  h.res ((L.res_iff M _ _).mpr ⟨f, hf, he⟩)

end Cheap

open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Recovers.upper [Finite X] [Finite Y]
    {w n} {K : Type} [Field K] [NumberField K] {H : ColdPrice K} {red : 𝓞 K →+* F}
    {T : X → 𝓞 K} (h : R.Recovers w n H red L T) (M : Layout Plane Y) (U : Y → 𝓞 K) :
    R.Cheap M (red ∘ U) (H.real M (algebraMap _ K ∘ U)) :=
  h.reduce (H.val_le_real ..)

end OAI.NumberTheory.ABC.Cost.UpperPrice
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Cost.UpperCold
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {F : Type} [Field F]

theorem price_val_wire {v : AbsoluteValue F ℝ} (P : PlanePrice v)
    (a b : Plane) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X F) =
      ↑(dist a b * Real.log (Nat.card X)) := by
  classical
  rw [P.val_wire, Flat.Cap.width_pair]

theorem price_val_wire_le {v : AbsoluteValue F ℝ} (P : PlanePrice v)
    (a b : Plane) (X : Type) [Finite X] :
    P.val (Layout.wire a b X) (wire X F) ≤
      ↑(dist a b * Real.log (Nat.card X)) := by
  rcases isEmpty_or_nonempty X with h | h
  · rw [show wire X F = 0 from Subsingleton.elim .., P.val_zero]
    exact bot_le
  · exact (price_val_wire ..).le

def UpperPrice.ofCold (H : ColdPrice F) : UpperPrice F where
  Cheap L T b := H.val L T ≤ ↑b
  mono' h hb := h.trans (WithBot.coe_le_coe.mpr hb)
  zero L b := by rw [H.val_zero]; exact bot_le
  tmul' h h' := by
    rw [H.val_tmul, WithBot.coe_add]
    exact add_le_add h h'
  res' h hr := (H.val_le_of_res hr).trans h
  sum hs hL _ h := by
    rw [WithBot.coe_add]
    exact H.val_sum_le hs hL h
  tpi h := by
    rw [H.val_tpi, WithBot.coe_sum]
    exact Finset.sum_le_sum fun i _ => h i
  wire := price_val_wire_le H.toPrice

theorem UpperPrice.ofCold_cheap (H : ColdPrice F)
    {X : Type} [Finite X] {L : Layout Plane X} {T : X → F} {b : ℝ} :
    (UpperPrice.ofCold H).Cheap L T b ↔ H.val L T ≤ ↑b := Iff.rfl

end OAI.NumberTheory.ABC.Cost
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Cost.UpperLift
section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost.Lift

open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable {X Y : Type}

section

variable {R F : Type} [CommRing R] [CommRing F] (f : R →+* F)

lemma comp_tmul (T : X → R) (U : Y → R) :
    f ∘ tmul T U = tmul (f ∘ T) (f ∘ U) :=
  funext fun _ => map_mul ..

lemma comp_tpi {I : Type} [Fintype I] {X : I → Type} (T : ∀ i, X i → R) :
    f ∘ tpi T = tpi (fun i => f ∘ T i) :=
  funext fun _ => map_prod ..

lemma comp_wire :
    f ∘ wire X R = wire X F := by
  funext x
  simp [wire]

lemma comp_sum {I : Type} [Fintype I] (T : I → X → R) :
    f ∘ (∑ i, T i) = ∑ i, f ∘ T i := by
  funext x
  simp

variable {f}

lemma lift_pure (surj : Function.Surjective f)
    {S : Type} {L : Layout S X} {T : X → F} (h : L.Pure T) :
    ∃ U : X → R, L.Pure U ∧ f ∘ U = T := by
  choose g hg using surj
  obtain ⟨s, c, a, ha, e⟩ := h
  refine ⟨fun x => g c * ∏ i ∈ s, g (a i x),
    ⟨s, g c, fun i => g ∘ a i, fun i => (ha i).then_apply g, fun _ => rfl⟩, ?_⟩
  ext
  simp [e, hg]

end

variable {K F : Type} [Field K] [NumberField K] [Field F]
variable {H : ColdPrice K} {t : ℝ} {v : FinPlace K} {red : 𝓞 K →+* F}
variable (P : H.Sample (RingHom.id K) t v) (surj : Function.Surjective red)



lemma av_le_one (x : 𝓞 K) : P.av ((algebraMap (𝓞 K) K) x) ≤ 1 :=
  abv_le_one_of_isIntegral P.price.ultra x.property

include surj in
def upperPrice : UpperPrice F where
  Cheap {X} _ L T c := ∃ U, red ∘ U = T ∧ P.price.val L ((algebraMap (𝓞 K) K) ∘ U) ≤ ↑c
  mono' h hb := by
    obtain ⟨T, rfl, hT⟩ := h
    exact ⟨T, rfl, hT.trans (WithBot.coe_le_coe.mpr hb)⟩
  zero L b := ⟨0, by simp, by simp⟩
  tmul' h h' := by
    obtain ⟨T, rfl, hT⟩ := h
    obtain ⟨U, rfl, hU⟩ := h'
    refine ⟨tmul T U, comp_tmul .., ?_⟩
    rw [comp_tmul, P.price.val_tmul, WithBot.coe_add]
    exact add_le_add hT hU
  tpi h := by
    choose T he hT using h
    cases funext he
    refine ⟨tpi T, comp_tpi .., ?_⟩
    rw [comp_tpi, P.price.val_tpi, WithBot.coe_sum]
    exact Finset.sum_le_sum (fun i _ => hT i)
  sum hs hL _ h := by
    choose T he hT using h
    cases funext he
    refine ⟨_, comp_sum red T, ?_⟩
    rw [comp_sum, WithBot.coe_add]
    exact P.price.val_sum_le hs hL hT
  wire a b X := by
    refine ⟨wire _ _, comp_wire .., ?_⟩
    rw [comp_wire]
    exact price_val_wire_le ..
  res' := by
    intro X Y _ _ L M _ _ _ h hr
    obtain ⟨T, rfl, hT⟩ := h
    let := Fintype.ofFinite X
    obtain ⟨_, hp, e⟩ := (Layout.res_iff ..).mp hr
    obtain ⟨g, hg, rfl⟩ := lift_pure surj hp
    refine ⟨fun y => ∑ x, T x * g (x, y), ?_, le_trans ?_ hT⟩
    · ext; simp [e]
    · exact P.price.mono_kernel (hg.hom ((algebraMap (𝓞 K) K))) (fun _ => av_le_one P _) (by simp)

variable {w : ℝ} {n : ℕ}
variable (unit : ∀ x, red x ≠ 0 → P.av ((algebraMap (𝓞 K) K) x) = 1)
variable (small : ∀ x, red x = 0 → logBot (P.av ((algebraMap (𝓞 K) K) x)) ≤ ↑(-(w * Real.log n)))

section Comparison

variable [Finite X] {L : Layout Plane X} {s : Finset Plane}

include unit in
lemma val_nonneg (L : Layout Plane X) {T : X → 𝓞 K} (h : red ∘ T ≠ 0) :
    0 ≤ P.price.val L ((algebraMap (𝓞 K) K) ∘ T) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  refine le_trans ?_ (P.price.entry_le_val L ((algebraMap (𝓞 K) K) ∘ T) x)
  rw [Function.comp_apply, unit _ hx, logBot_one]

include small in
lemma val_sub_nonpos (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : Flat.width s ≤ w) (hn : Nat.card X ≤ n)
    {T U : X → 𝓞 K} (he : red ∘ T = red ∘ U) :
    P.price.val L (((algebraMap (𝓞 K) K) ∘ T) - ((algebraMap (𝓞 K) K) ∘ U)) ≤ 0 := by
  have logle : Real.log (Nat.card X) ≤ Real.log n := by
    by_cases hz : Nat.card X = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
    exact Real.log_le_log (by positivity) (by exact_mod_cast hn)
  refine le_trans (P.price.val_le_of_entry_le (b := ↑(-(w * Real.log n))) hs hL ?_) ?_
  · intro x
    rw [Pi.sub_apply, Function.comp_apply, Function.comp_apply, ← map_sub]
    exact small _ (by rw [map_sub, sub_eq_zero]; exact congrFun he x)
  rw [← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_le_coe, add_comm,
    ← sub_eq_add_neg, sub_nonpos]
  exact mul_le_mul hw logle (Real.log_natCast_nonneg _) ((P.price.width_nonneg _ hs).trans hw)

include unit small in

lemma val_lift_le {c : ℝ} {T : X → 𝓞 K} (h : red ∘ T ≠ 0)
    (hc : (upperPrice P surj).Cheap L (red ∘ T) c)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hw : Flat.width s ≤ w) (hn : Nat.card X ≤ n) :
    P.price.val L ((algebraMap (𝓞 K) K) ∘ T) ≤ ↑(c + Flat.width s * Real.log 2) := by
  obtain ⟨U, he, hU⟩ := hc
  have hu := val_nonneg P unit L (he.symm ▸ h : red ∘ U ≠ 0)
  have herr := (val_sub_nonpos P small hs hL hw hn he.symm).trans hu
  have hadd := P.price.val_add_le hs hL (((algebraMap (𝓞 K) K) ∘ T) - ((algebraMap (𝓞 K) K) ∘ U)) ((algebraMap (𝓞 K) K) ∘ U)
  rw [sub_add_cancel, max_eq_right herr] at hadd
  rw [WithBot.coe_add]
  exact hadd.trans (add_le_add hU le_rfl)

end Comparison

include unit small

lemma hasMid : (upperPrice P surj).HasMid w n := by
  intro X I _ L a b U u v ha hb s hs hL hw hn
  rcases eq_or_ne U 0 with rfl | h
  · exact (upperPrice P surj).zero ..
  obtain ⟨T, rfl, ha⟩ := ha
  have hb' := val_lift_le P surj unit small h hb hs hL hw hn
  refine ⟨T, rfl, ?_⟩
  by_cases hz : (algebraMap (𝓞 K) K) ∘ T = 0
  · simp [hz]
  rw [P.price.val_eq_real _ hz, WithBot.coe_le_coe] at ha hb' ⊢
  have h2 : 0 ≤ (2 : ℝ)⁻¹ := by norm_num
  refine le_trans ((P.price.convexOn_real L ((algebraMap (𝓞 K) K) ∘ T)).2
    (Set.mem_univ a) (Set.mem_univ b) h2 h2 (by norm_num)) ?_
  dsimp only [smul_eq_mul]
  linarith only [ha, hb']

include surj in

theorem exists_recovers [Finite X] {L : Layout Plane X} {T : X → 𝓞 K}
    (hnz : (algebraMap (𝓞 K) K) ∘ T ≠ 0 → red ∘ T ≠ 0)
    (close : H.val L ((algebraMap (𝓞 K) K) ∘ T) ≤ P.price.val L ((algebraMap (𝓞 K) K) ∘ T) + 1) :
    ∃ R : UpperPrice F, R.Recovers w n H red L T := by
  refine ⟨upperPrice P surj, hasMid P surj unit small, ?_, ?_⟩
  · intro Y _ M U _ h
    exact ⟨U, rfl, (P.upper M (fun _ => av_le_one P _)).trans h⟩
  intro Y _ _ a b c hc s hs hL ha hb hw hn
  by_cases hz : (algebraMap (𝓞 K) K) ∘ T = 0
  · simp [hz]

  have hnzw : tmul (red ∘ T) (wire Y F) ≠ 0 := by
    refine tmul_ne_zero (hnz hz) ?_
    exact Function.ne_iff.mpr ⟨(Classical.ofNonempty, Classical.ofNonempty), by simp [wire]⟩
  have hsupp : (L.prod (Layout.wire a b Y)).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset hL <|
      (Layout.supp_prod ..).trans <| Set.union_subset
        ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
        ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb)))
  rw [← comp_wire red, ← comp_tmul] at hc hnzw
  have h := val_lift_le P surj unit small hnzw hc hs hsupp hw
    (by simpa [Nat.card_prod, sq] using hn)
  rw [comp_tmul, comp_wire, P.price.val_tmul, price_val_wire] at h
  refine le_trans (add_le_add close le_rfl) ?_
  rw [add_right_comm, WithBot.coe_add, WithBot.coe_one]
  exact add_le_add h le_rfl

end OAI.NumberTheory.ABC.Cost.Lift
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Cost.UpperRecovery
section
namespace OAI.NumberTheory.ABC.Cost

open NumberField Filter OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K X : Type} [Field K] [NumberField K]
variable (H : ColdPrice K) (h : H.ProductFormulaAt (RingHom.id K))

include h in

lemma eventually_close [Finite X] (L : Layout Plane X) {T : X → K}
    (hi : ∀ x, IsIntegral ℤ (T x)) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ v in cofinite, ∃ P : H.Sample (RingHom.id K) t v,
      H.val L T ≤ P.price.val L T + 1 := by
  rcases eq_or_ne T 0 with rfl | hT
  · exact .of_forall fun v => ⟨(h.sample_nonempty ht v).some, by simp⟩

  rw [eventually_cofinite]
  by_contra bad
  let δ : ℝ := (Module.finrank ℚ K : ℝ)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by exact_mod_cast Module.finrank_pos)
  obtain ⟨m, hm⟩ := exists_nat_gt (t * Price.arch T / δ)
  obtain ⟨s, hs, e⟩ := Set.Infinite.exists_subset_card_eq bad m
  obtain ⟨P, hP⟩ := h L hT hi s ht
  refine hP.not_gt (lt_of_le_of_lt
    (add_le_add (Finset.sum_le_sum (g := fun _ => -δ) ?_) le_rfl) ?_)
  · intro v _
    have gap : (P v).price.real L T - H.real L T ≤ -1 := by
      by_contra! hg
      refine hs v.property ⟨P v, ?_⟩
      rw [H.val_eq_real _ hT, (P v).price.val_eq_real _ hT,
        ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe]
      linarith only [hg]
    refine le_trans (mul_le_mul_of_nonneg_left gap v.val.place.weight_pos.le) ?_
    simpa using neg_le_neg v.val.place.inv_finrank_le_weight
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, e, nsmul_eq_mul]
  linarith only [(div_lt_iff₀ hδ).mp hm]

lemma log_av_le {v : FinPlace K} {t w : ℝ} {D : ℕ}
    (P : H.Sample (RingHom.id K) t v)
    (ht : 0 < t) (hbig : w * D * v.e ≤ t)
    (x : 𝓞 K) (hx : x ∈ v.asIdeal) :
    logBot (P.av (algebraMap _ K x)) ≤ ↑(-(w * Real.log ((v.resPrime.val ^ D : ℕ) : ℝ))) := by
  have bound : v.abv (x : K) ≤ v.step⁻¹ := by
    simpa using (v.mem_pow_iff x 1).mp (by rwa [pow_one])
  change logBot (P.av ((RingHom.id K) (x : K))) ≤ _
  rw [P.av_map]
  refine le_trans (logBot_mono (Real.rpow_nonneg (v.abv.nonneg _) _)
    (Real.rpow_le_rpow (v.abv.nonneg _) bound ht.le)) ?_
  have pos := inv_pos.mpr v.step_pos
  rw [logBot_of_ne_zero (Real.rpow_pos_of_pos pos _).ne', WithBot.coe_le_coe,
    Real.log_rpow pos, Real.log_inv, mul_neg, neg_le_neg_iff, Nat.cast_pow, Real.log_pow,
    ← v.step_pow_e, Real.log_pow, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hbig (Real.log_nonneg v.one_lt_step.le)

lemma eventually_unit_entry (T : X → 𝓞 K) :
    ∀ᶠ v : FinPlace K in cofinite,
      algebraMap _ K ∘ T ≠ 0 → ∃ x, T x ∉ v.asIdeal := by
  rcases eq_or_ne (algebraMap _ K ∘ T) 0 with hz | hn
  · simp [hz]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_one hx)] with v hv _
  exact ⟨x, (v.abv_eq_one_iff _).mp hv⟩

include h in

theorem eventually_recovers [Finite X]
    (L : Layout Plane X) (T : X → 𝓞 K) (w : ℝ) (D : ℕ) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ {F : Type} [Field F] (red : 𝓞 K →+* F),
      RingHom.ker red = v.asIdeal → Function.Surjective red →
      ∃ R : UpperPrice F, R.Recovers w (v.resPrime.val ^ D) H red L T := by
  let t : ℝ := max (w * D) 1 * Module.finrank ℚ K
  have hmax := zero_lt_one.trans_le (le_max_right (w * D) 1)
  have ht : 0 < t := mul_pos hmax (by exact_mod_cast Module.finrank_pos)
  have hi : ∀ x, IsIntegral ℤ ((algebraMap _ K ∘ T) x) := fun x => (T x).property
  filter_upwards [eventually_close H h L hi ht, eventually_unit_entry T]
    with v hP hnz F _ red ker surj
  obtain ⟨P, hP⟩ := hP
  have kernel (x) : red x = 0 ↔ x ∈ v.asIdeal := by rw [← ker]; rfl
  refine Lift.exists_recovers P surj ?_ ?_ ?_ hP
  · intro x hx
    have hv := (v.abv_eq_one_iff x).mpr ((kernel x).not.mp hx)
    change P.av ((RingHom.id K) (x : K)) = 1
    rw [P.av_map, hv, Real.one_rpow]
  · intro x hx
    refine log_av_le H P ht ?_ x ((kernel x).mp hx)
    have he : v.e ≤ Module.finrank ℚ K :=
      (Nat.le_mul_of_pos_right _ v.f_pos).trans v.place.deg_le_finrank
    exact mul_le_mul (le_max_left ..) (by exact_mod_cast he) (by positivity) hmax.le
  · intro hz
    obtain ⟨x, hx⟩ := hnz hz
    exact Function.ne_iff.mpr ⟨x, (kernel _).not.mpr hx⟩

include h in

theorem recovery_of_productFormulaAt : Recovery H := by
  intro X _ L T w D
  have hcoe := (eventually_recovers H h L T w D).filter_mono
    (comap_cofinite_le fun v => v.resPrime.val)
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [eventually_comap.mp hcoe] with p hp _ red
  have prime : p.Prime := Fact.out
  have pmem : (p : 𝓞 K) ∈ RingHom.ker red := by simp
  have nb : RingHom.ker red ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at pmem
    exact prime.ne_zero (by exact_mod_cast pmem)
  let v : FinPlace K := ⟨_, RingHom.ker_isPrime red, nb⟩
  have res := (v.prime_mem_iff _ prime).mp pmem
  simpa only [res] using hp v res red rfl (ZMod.ringHom_surjective red)

end OAI.NumberTheory.ABC.Cost
end
