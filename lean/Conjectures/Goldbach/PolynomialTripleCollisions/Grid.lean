import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions.Columns
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationHeight
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationPlaces
import Conjectures.Goldbach.PolynomialTripleCollisions.GeoArithmetic
import Conjectures.Goldbach.PolynomialTripleCollisions.RowFields

-- BLArithHeight
section
namespace BLArith

open Filter BLHeight
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry

theorem height_rat (q : ℚ) :
    height q = Real.log (↑(max q.num.natAbs q.den) : ℝ) := by
  rw [height_eq, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]

theorem height_nat {p : ℕ} (hp : p ≠ 0) : height (p : ℚ) = Real.log p := by
  let : NeZero p := ⟨hp⟩
  rw [height_eq, Module.finrank_self, Nat.cast_one, div_one,
    Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_natCast]

theorem height_of_within {q : ℚ} {M d : ℕ} (h : Within (M ^ d) q) :
    height q ≤ d * Real.log M := by
  have hp : 0 < max q.num.natAbs q.den := (Nat.pos_of_ne_zero q.den_nz).trans_le (le_max_right ..)
  have hb : max q.num.natAbs q.den ≤ M ^ d := max_le h.1 h.2
  rw [height_rat, ← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast hp)
  exact_mod_cast hb

theorem height_of_bounded {ι : Type*} {l : Filter ι} {M : ι → ℕ} {x : ι → ℚ}
    (hx : Bounded l M x) :
    ∃ C : ℝ, ∀ᶠ i in l, height (x i) ≤ C * Real.log (M i) := by
  obtain ⟨d, hd⟩ := hx
  exact ⟨d, hd.mono fun _ h => height_of_within h⟩

variable {ι : Type} {u : Ultrafilter ι} {M : ι → ℕ}

abbrev U (u : Ultrafilter ι) := Ultrafield u (fun _ => ℚ)

noncomputable def embed (E : IntermediateField ℚ (BLHeight.K u)) : E →+* U u :=
  (Ultrafield.germEquiv u ℚ).symm.toRingHom.comp E.val.toRingHom

theorem embed_rep (E : IntermediateField ℚ (BLHeight.K u)) (x : E) :
    Germ.ofFun (embed E x).rep = (x : BLHeight.K u) := by
  change (Ultrafield.germEquiv u ℚ) (Ultrafield.mk (embed E x).rep) = _
  rw [Ultrafield.mk_rep]
  exact (Ultrafield.germEquiv u ℚ).apply_symm_apply _

theorem embed_mk (E : IntermediateField ℚ (BLHeight.K u))
    {x : E} {X : ι → ℚ} (hX : Germ.ofFun X = (x : BLHeight.K u)) :
    Ultrafield.mk X = embed E x := by
  apply (Ultrafield.germEquiv u ℚ).injective
  rw [Ultrafield.germEquiv_mk]
  exact hX.trans ((Ultrafield.germEquiv u ℚ).apply_symm_apply _).symm

theorem height_input {E : IntermediateField ℚ (BLHeight.K u)}
    (hM : Tendsto M (u : Filter ι) atTop) (hE : E ≤ growthField hM) (x : E) :
    ∃ C : ℝ, ∀ᶠ i in (u : Filter ι), height ((embed E x).rep i) ≤ C * Real.log (M i) := by
  apply height_of_bounded
  apply (mem_growthField_iff hM _).mp
  rw [embed_rep]
  exact hE x.property

theorem rational_image {F E : Type} [Field F] [Field E] (φ : F →+* U u) (σ : E →+* F) :
    ArithmeticLimit.RationalImage u φ σ := by
  intro x
  exact ⟨(φ (σ x)).rep, by simp⟩

theorem limit_of_bounded (ar : ArithmeticLimitTheorem)
    (hM : Tendsto M (u : Filter ι) atTop) {E : IntermediateField ℚ (BLHeight.K u)}
    [Countable E] (hE : E ≤ growthField hM) :
    ∃ L : ArithmeticLimit u (fun i => Real.log (M i)) (fun _ => ℚ) (embed E), L.Jacobian :=
  ar u _ _ (embed E)
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hM)) (height_input hM hE)

open Cardinal in
theorem limit_of_generators (ar : ArithmeticLimitTheorem)
    (hM : Tendsto M (u : Filter ι) atTop) {τ : Type} [Countable τ]
    (a : τ → ι → ℚ) (ha : ∀ j, Bounded (u : Filter ι) M (a j)) :
    let E := IntermediateField.adjoin ℚ (Set.range fun j => (Germ.ofFun (a j) : BLHeight.K u))
    ∃ L : ArithmeticLimit u (fun i => Real.log (M i)) (fun _ => ℚ) (embed E), L.Jacobian := by
  let s := Set.range fun j => (Germ.ofFun (a j) : BLHeight.K u)
  have hs : s.Countable := Set.countable_range _
  let : Countable (IntermediateField.adjoin ℚ s) := mk_le_aleph0_iff.mp
    ((IntermediateField.cardinalMk_adjoin_le ℚ s).trans
      (sup_le (sup_le mk_le_aleph0 hs.le_aleph0) le_rfl))
  exact limit_of_bounded ar hM (BLHeight.adjoin_le hM a ha)

end BLArith
end

-- BLArithIntegral
section
namespace BLArith

open Filter MeasureTheory
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open scoped Topology

theorem stage_height {E : Type} [Field E] [NumberField E] (x : E) :
    height x = ∑ᶠ w : Place E, w.weight * max (Real.log (w.abv x)) 0 := by
  rw [height_eq, Height.logHeight₁_eq_logHeight, Place.logHeight_eq _ (Set.finite_range _)]
  refine finsum_congr fun w => ?_
  have he : w.abvMax ![x, 1] = max (w.abv x) 1 := by
    apply le_antisymm
    · apply w.abvMax_le (zero_le_one.trans (le_max_right ..))
      intro i
      fin_cases i <;> simp
    · apply max_le
      · exact w.le_abvMax (Set.finite_range ![x, 1]) 0
      · simpa using w.le_abvMax (Set.finite_range ![x, 1]) 1
  change w.weight * Real.log (w.abvMax ![x, 1]) = _
  rw [he]
  rcases le_total (w.abv x) 1 with h | h
  · rw [max_eq_right h, Real.log_one, max_eq_right (Real.log_nonpos (w.abv.nonneg _) h)]
  · rw [max_eq_left h, max_eq_left (Real.log_nonneg h)]

variable {ι F : Type} [Field F] {u : Ultrafilter ι} {h : ι → ℝ}

section General
variable {N : ι → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    {φ : F →+* Ultrafield u N} (L : ArithmeticLimit u h N φ)

theorem height_limit {x : F} {X : ∀ i, N i} (hX : Ultrafield.mk X = φ x) :
    Integrable (fun v => max (Real.log (L.G.abs v x)) 0) L.G.μ ∧
      Tendsto (fun i => height (X i) / h i) (u : Filter ι)
        (𝓝 (∫ v, max (Real.log (L.G.abs v x)) 0 ∂L.G.μ)) := by
  let c (z : Σ i, Place (N i)) := max (Real.log (z.2.abv (X z.1))) 0
  have hc : ArithmeticLimit.Controlled u L.ρ c := by
    apply (L.ctrl hX).mono
    refine Eventually.of_forall fun i w => ?_
    unfold c
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hu (v : L.V) : Tendsto (fun z => c z / L.scl z) (L.spot v : Filter _)
      (𝓝 (max (Real.log (L.G.abs v x)) 0)) := by
    apply ((L.val_lim v hX).max (tendsto_const_nhds (x := (0 : ℝ)))).congr'
    refine Eventually.of_forall fun z => ?_
    dsimp only [c]
    rw [← max_div_div_right (L.scl_pos z).le, zero_div]
  obtain ⟨hI, hL⟩ := L.total_limit hc hu
  refine ⟨hI, ?_⟩
  simp_rw [stage_height]
  exact hL

theorem negative_height_limit {x : F} {X : ∀ i, N i} (hX : Ultrafield.mk X = φ x) :
    Integrable (fun v => max (-Real.log (L.G.abs v x)) 0) L.G.μ ∧
      Tendsto (fun i => height (X i) / h i) (u : Filter ι)
        (𝓝 (∫ v, max (-Real.log (L.G.abs v x)) 0 ∂L.G.μ)) := by
  obtain ⟨hI, hL⟩ := height_limit L hX
  have he (t : ℝ) : max (-t) 0 = max t 0 - t := by
    rcases le_total t 0 with ht | ht
    · rw [max_eq_left (neg_nonneg.mpr ht), max_eq_right ht, zero_sub]
    · rw [max_eq_right (neg_nonpos.mpr ht), max_eq_left ht, sub_self]
  simp_rw [he]
  rw [integral_sub hI (L.G.integrable x), L.G.prod_eq, sub_zero]
  exact ⟨hI.sub (L.G.integrable x), hL⟩

end General

theorem prime_mass {φ : F →+* U u} (L : ArithmeticLimit u h (fun _ => ℚ) φ)
    {x : F} {p : ι → ℕ} {θ : ℝ} (hp : ∀ i, (p i).Prime)
    (hX : Ultrafield.mk (fun i => (p i : ℚ)) = φ x)
    (hθ : Tendsto (fun i => Real.log (p i) / h i) (u : Filter ι) (𝓝 θ)) :
    (∫ v, max (Real.log (L.G.abs v x)) 0 ∂L.G.μ) = θ ∧
    (∫ v, max (-Real.log (L.G.abs v x)) 0 ∂L.G.μ) = θ := by
  have ht : Tendsto (fun i => height (p i : ℚ) / h i) (u : Filter ι) (𝓝 θ) := by
    simp_rw [fun i => height_nat (hp i).ne_zero]
    exact hθ
  exact ⟨tendsto_nhds_unique (height_limit L hX).2 ht,
    tendsto_nhds_unique (negative_height_limit L hX).2 ht⟩

end BLArith
end

-- BLArithPrime
section
namespace BLArith

open Filter NumberField
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open scoped Topology

theorem prime_place {p : ℕ} (hp : p.Prime) (w : Place ℚ) (hw : w.abv (p : ℚ) < 1)
    (x : ℚ) : w.abv x = (padicNorm p x : ℝ) := by
  let : Fact p.Prime := ⟨hp⟩
  cases w with
  | inf v =>
    change v (p : ℚ) < 1 at hw
    rw [InfinitePlace.map_natCast] at hw
    exact (hw.not_ge (by exact_mod_cast hp.one_lt.le)).elim
  | fin v =>
    have he : v.resPrime.val = p := by
      rw [← v.prime_mem_iff p hp, ← v.abv_lt_one_iff]
      simpa using hw
    let W : PPlace ℚ p := ⟨v, he⟩
    simpa only [Place.abv_fin, Rat.cast_id, Padic.eq_padicNorm] using W.abv_ratCast x

variable {ι F : Type} [Field F] {u : Ultrafilter ι} {h : ι → ℝ} {φ : F →+* U u}
    (L : ArithmeticLimit u h (fun _ => ℚ) φ)



theorem limit_le_one (v : L.V) {x : F} {X : ι → ℚ}
    (hX : Ultrafield.mk X = φ x)
    (h : ∀ᶠ z : (Σ _i : ι, Place ℚ) in L.spot v, z.2.abv (X z.1) ≤ 1) :
    L.G.abs v x ≤ 1 := by
  by_contra! hgt
  have hpos := (L.val_lim v hX).eventually (lt_mem_nhds (Real.log_pos hgt))
  obtain ⟨z, hz, hz'⟩ := (h.and hpos).exists
  exact (div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (z.2.abv.nonneg _) hz) (L.scl_pos z).le).not_gt hz'

theorem int_at_positive_step (v : L.V) (hv : 0 < L.τ v)
    {x : F} {X : ι → ℚ} (hX : Ultrafield.mk X = φ x)
    (hi : ∀ᶠ i in u, ∃ t : ℤ, X i = t) :
    L.G.abs v x ≤ 1 := by
  apply limit_le_one L v hX
  filter_upwards [L.eventual_fin hv, (L.proj v).eventually hi] with z hz hzi
  obtain ⟨t, ht⟩ := hzi
  change X z.1 = t at ht
  rw [ht]
  exact (z.2.isNonarchimedean hz).apply_intCast_le_one
    (map_zero_le z.2.abv 1) (map_one z.2.abv) (map_neg_eq_map z.2.abv)

section Prime
variable {p : ι → ℕ} {P : F} (hp : ∀ i, (p i).Prime)
    (hP : Ultrafield.mk (fun i => (p i : ℚ)) = φ P)
    (v : L.V) (hv : L.G.abs v P < 1)
include hp hP hv

theorem prime_spot :
    ∀ᶠ z : (Σ _i : ι, Place ℚ) in L.spot v, ∀ t : ℚ, z.2.abv t = (padicNorm (p z.1) t : ℝ) := by
  have hne : P ≠ 0 := by
    intro he
    rw [he, map_zero, Ultrafield.mk_eq_zero] at hP
    obtain ⟨i, hi⟩ := hP.exists
    exact (hp i).ne_zero (by exact_mod_cast hi)
  have hlo := (L.val_lim v hP).eventually (gt_mem_nhds
    (Real.log_neg ((L.G.abs v).pos hne) hv))
  filter_upwards [hlo] with z hz
  apply prime_place (hp z.1)
  by_contra! h
  exact (div_nonneg (Real.log_nonneg h) (L.scl_pos z).le).not_gt hz

theorem unit_at_prime {x : F} {X : ι → ℚ}
    (hX : Ultrafield.mk X = φ x) (hx : ∀ᶠ i in u, padicNorm (p i) (X i) = 1) :
    L.G.abs v x = 1 := by
  by_contra hne
  obtain ⟨z, hz, hz', hz''⟩ := ((prime_spot L hp hP v hv).and
    ((L.proj v).eventually hx |>.and (L.eventual_nonunit v hX hne))).exists
  exact hz'' (by rw [hz, hz', Rat.cast_one])

theorem integral_at_prime {x : F} {X : ι → ℚ}
    (hX : Ultrafield.mk X = φ x) (hx : ∀ᶠ i in u, padicNorm (p i) (X i) ≤ 1) :
    L.G.abs v x ≤ 1 := by
  apply limit_le_one L v hX
  filter_upwards [prime_spot L hp hP v hv, (L.proj v).eventually hx] with z hz hz'
  rw [hz]
  exact_mod_cast hz'

theorem int_at_prime {x : F} {X : ι → ℚ}
    (hX : Ultrafield.mk X = φ x) (hi : ∀ᶠ i in u, ∃ t : ℤ, X i = t) :
    L.G.abs v x ≤ 1 := by
  apply integral_at_prime L hp hP v hv hX
  filter_upwards [hi] with i ht
  obtain ⟨t, ht⟩ := ht
  let : Fact (p i).Prime := ⟨hp i⟩
  rw [ht]
  exact padicNorm.of_int _
end Prime
end BLArith
end

-- BLArithModel
section
namespace BLArith

open Filter MeasureTheory
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open scoped Topology

variable {ι : Type} {u : Ultrafilter ι} {M : ι → ℕ}
    {E : IntermediateField ℚ (BLHeight.K u)}

structure Model (M : ι → ℕ) (E : IntermediateField ℚ (BLHeight.K u))
    {V : Type} [MeasurableSpace V] (G : GloballyValuedField E V) (τ : V → ℝ) : Prop where
  steps : G.Steps τ
  jac : G.LogJac ℚ τ
  nonneg (v : V) : 0 ≤ τ v
  trivial_rat (v : V) (q : ℚ) (hq : q ≠ 0) : G.abs v (algebraMap ℚ E q) = 1
  positive_step (v : V) (hv : 0 < τ v) {x : E} {X : ι → ℚ}
    (hX : Germ.ofFun X = (x : BLHeight.K u)) (hx : ∀ᶠ i in u, ∃ t : ℤ, X i = t) :
    G.abs v x ≤ 1
  prime_unit {p : ι → ℕ} {P : E} (hp : ∀ i, (p i).Prime)
    (hP : Germ.ofFun (fun i => (p i : ℚ)) = (P : BLHeight.K u))
    (v : V) (hv : G.abs v P < 1) {x : E} {X : ι → ℚ}
    (hX : Germ.ofFun X = (x : BLHeight.K u)) (hx : ∀ᶠ i in u, padicNorm (p i) (X i) = 1) :
    G.abs v x = 1
  prime_integral {p : ι → ℕ} {P : E} (hp : ∀ i, (p i).Prime)
    (hP : Germ.ofFun (fun i => (p i : ℚ)) = (P : BLHeight.K u))
    (v : V) (hv : G.abs v P < 1) {x : E} {X : ι → ℚ}
    (hX : Germ.ofFun X = (x : BLHeight.K u)) (hx : ∀ᶠ i in u, padicNorm (p i) (X i) ≤ 1) :
    G.abs v x ≤ 1
  prime_int {p : ι → ℕ} {P : E} (hp : ∀ i, (p i).Prime)
    (hP : Germ.ofFun (fun i => (p i : ℚ)) = (P : BLHeight.K u))
    (v : V) (hv : G.abs v P < 1) {x : E} {X : ι → ℚ}
    (hX : Germ.ofFun X = (x : BLHeight.K u)) (hi : ∀ᶠ i in u, ∃ t : ℤ, X i = t) :
    G.abs v x ≤ 1
  height {x : E} {X : ι → ℚ} (hX : Germ.ofFun X = (x : BLHeight.K u)) :
    Integrable (fun v => max (Real.log (G.abs v x)) 0) G.μ ∧
      Tendsto (fun i => height (X i) / Real.log (M i)) (u : Filter ι)
        (𝓝 (∫ v, max (Real.log (G.abs v x)) 0 ∂G.μ))
  mass {p : ι → ℕ} {P : E} {θ : ℝ} (hp : ∀ i, (p i).Prime)
    (hP : Germ.ofFun (fun i => (p i : ℚ)) = (P : BLHeight.K u))
    (hθ : Tendsto (fun i => Real.log (p i) / Real.log (M i)) (u : Filter ι) (𝓝 θ)) :
    (∫ v, max (Real.log (G.abs v P)) 0 ∂G.μ) = θ ∧
    (∫ v, max (-Real.log (G.abs v P)) 0 ∂G.μ) = θ

theorem model_of_limit
    (L : ArithmeticLimit u (fun i => Real.log (M i)) (fun _ => ℚ) (embed E))
    (hj : L.Jacobian) : Model M E L.G L.τ := by
  have H := hj (RingHom.id E) (rational_image (embed E) (RingHom.id E))
  refine ⟨H.1, H.2, L.τ_nonneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v q hq
    have hi (t : ℤ) (ht : t ≠ 0) : L.G.abs v (t : E) = 1 := by
      obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg t
      · rw [Int.cast_natCast]
        exact L.trivial_nat v k (by simpa using ht)
      · rw [Int.cast_neg, Int.cast_natCast, (L.G.abs v).map_neg]
        exact L.trivial_nat v k (by simpa using ht)
    rw [← Rat.num_div_den q, map_div₀, map_intCast, map_natCast, map_div₀,
      hi q.num (Rat.num_ne_zero.mpr hq), L.trivial_nat v q.den q.den_nz, div_one]
  · intro v hv x X hX hx
    exact int_at_positive_step L v hv (embed_mk E hX) hx
  · intro p P hp hP v hv x X hX hx
    exact unit_at_prime L hp (embed_mk E hP) v hv (embed_mk E hX) hx
  · intro p P hp hP v hv x X hX hx
    exact integral_at_prime L hp (embed_mk E hP) v hv (embed_mk E hX) hx
  · intro p P hp hP v hv x X hX hx
    exact int_at_prime L hp (embed_mk E hP) v hv (embed_mk E hX) hx
  · intro x X hX
    exact height_limit L (embed_mk E hX)
  · intro p P θ hp hP hθ
    exact prime_mass L hp (embed_mk E hP) hθ

theorem exists_model (ar : ArithmeticLimitTheorem)
    (hM : Tendsto M (u : Filter ι) atTop) [Countable E] (hE : E ≤ BLHeight.growthField hM) :
    ∃ (V : Type) (_ : MeasurableSpace V) (G : GloballyValuedField E V) (τ : V → ℝ),
      Model M E G τ := by
  obtain ⟨L, hj⟩ := limit_of_bounded ar hM hE
  exact ⟨L.V, L.meas, L.G, L.τ, model_of_limit L hj⟩

end BLArith
end

-- BLArithGlobal
section
namespace BLArith

open Filter MeasureTheory
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry

variable {ι : Type} {u : Ultrafilter ι} {M : ι → ℕ}
    {E : IntermediateField ℚ (BLHeight.K u)}
    {V : Type} [MeasurableSpace V] {G : GloballyValuedField E V} {τ : V → ℝ}

noncomputable def H (M : ι → ℕ) (x : BLHeight.K u) : ℝ :=
  limUnder (u : Filter ι) fun i =>
    height (((Ultrafield.germEquiv u ℚ).symm x).rep i) / Real.log (M i)

theorem Model.H_eq (L : Model M E G τ) (x : E) :
    (∫ v, max (Real.log (G.abs v x)) 0 ∂G.μ) = H M (x : BLHeight.K u) :=
  (L.height (embed_rep E x)).2.limUnder_eq.symm

theorem Model.H_nonneg (L : Model M E G τ) (x : E) :
    0 ≤ H M (x : BLHeight.K u) := by
  rw [← L.H_eq x]
  exact integral_nonneg fun _ => le_max_right _ _

theorem Model.sum_H {B : Type} [Fintype B] (L : Model M E G τ) (x : B → E) :
    (∑ b, ∫ v, max (Real.log (G.abs v (x b))) 0 ∂G.μ) =
      ∑ b, H M (x b : BLHeight.K u) :=
  Finset.sum_congr rfl fun _ _ => L.H_eq _

end BLArith
end

-- BLPrime
section
namespace BLPrime

open Finset

theorem prime_pool {H : ℕ} (hH : 1 < H) (k : ℕ) :
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧ H < p ∧ p ≤ 2 ^ k * H := by
  induction k with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨P, hc, hp⟩ := ih
    have he : H ≤ 2 ^ k * H := Nat.le_mul_of_pos_left H (by positivity)
    obtain ⟨p, hprime, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ k * H)
      (ne_of_gt ((Nat.zero_lt_of_lt hH).trans_le he))
    have hout : p ∉ P := fun h => hlo.not_ge (hp p h).2.2
    refine ⟨insert p P, by rw [card_insert_of_notMem hout, hc], ?_⟩
    intro q hq
    rw [pow_succ', mul_assoc]
    rcases mem_insert.mp hq with rfl | hq
    · exact ⟨hprime, he.trans_lt hlo, hhi⟩
    · exact ⟨(hp q hq).1, (hp q hq).2.1, (hp q hq).2.2.trans (hlo.le.trans hhi)⟩

theorem bad_card {H C : ℕ} (hH : 1 < H) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ H < p) {z : ℤ} (hz : z ≠ 0) (hb : z.natAbs ≤ H ^ C) :
    (P.filter fun p : ℕ => (p : ℤ) ∣ z).card ≤ C := by
  let T := P.filter fun p : ℕ => (p : ℤ) ∣ z
  have hne : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hsub : T ⊆ z.natAbs.primeFactors := by
    intro p h
    obtain ⟨h₁, h₂⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨(hp p h₁).1, Int.natCast_dvd_natCast.mp
      (Int.dvd_natAbs.mpr h₂), hne⟩
  have hd : (∏ p ∈ T, p) ∣ z.natAbs :=
    (prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans (Nat.prod_primeFactors_dvd _)
  apply (Nat.pow_le_pow_iff_right hH).mp
  calc
    H ^ T.card = ∏ _p ∈ T, H := (prod_const _).symm
    _ ≤ ∏ p ∈ T, p := Finset.prod_le_prod fun p h =>
      (hp p (mem_filter.mp h).1).2.le
    _ ≤ H ^ C := (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd).trans hb

variable {α : Type*}

theorem avoid {H C : ℕ} (hH : 1 < H) (S : Finset α) (z : α → ℤ)
    (hz : ∀ x ∈ S, z x ≠ 0) (hb : ∀ x ∈ S, (z x).natAbs ≤ H ^ C) :
    ∃ p : ℕ, p.Prime ∧ H < p ∧ p ≤ 2 ^ (2*C+1) * H ∧
      S.card ≤ 2 * (S.filter fun x => ¬(p : ℤ) ∣ z x).card := by
  obtain ⟨P, hc, hp⟩ := prime_pool hH (2*C+1)
  have hn : P.Nonempty := card_pos.mp (by omega)
  let good (p : ℕ) := (S.filter fun x => ¬(p : ℤ) ∣ z x).card
  obtain ⟨p, hpm, hm⟩ := P.exists_max_image good hn
  refine ⟨p, (hp p hpm).1, (hp p hpm).2.1, (hp p hpm).2.2, ?_⟩
  have hx (x : α) (h : x ∈ S) : P.card ≤
      2 * (P.filter fun p : ℕ => ¬(p : ℤ) ∣ z x).card := by
    have hd := bad_card hH P (fun q hq => ⟨(hp q hq).1, (hp q hq).2.1⟩) (hz x h) (hb x h)
    have he := P.card_filter_add_card_filter_not (fun q : ℕ => (q : ℤ) ∣ z x)
    omega
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hn)
  calc
    P.card * S.card = ∑ _x ∈ S, P.card := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ S, 2 * (P.filter fun q : ℕ => ¬(q : ℤ) ∣ z x).card := sum_le_sum hx
    _ = 2 * ∑ q ∈ P, good q := by
      rw [← mul_sum]
      simp only [good, card_filter]
      rw [sum_comm]
    _ ≤ 2 * ∑ _q ∈ P, good p := Nat.mul_le_mul_left _ (sum_le_sum hm)
    _ = P.card * (2 * good p) := by simp [Nat.mul_left_comm]

theorem large_fiber {β : Type*} [Fintype β] [Nonempty β] [DecidableEq β]
    (S : Finset α) (f : α → β) :
    ∃ b : β, S.card ≤ Fintype.card β * (S.filter fun x => f x = b).card := by
  let n (b : β) := (S.filter fun x => f x = b).card
  obtain ⟨b, _, hb⟩ := univ.exists_max_image n univ_nonempty
  refine ⟨b, ?_⟩
  calc
    S.card = ∑ a : β, n a := by
      unfold n
      rw [sum_card_fiberwise_eq_card_filter]
      simp
    _ ≤ ∑ _a : β, n b := sum_le_sum hb
    _ = Fintype.card β * n b := by simp

theorem select {H C m : ℕ} (hH : 1 < H) (S : Finset α) (z : α → ℤ)
    (hz : ∀ x ∈ S, z x ≠ 0) (hb : ∀ x ∈ S, (z x).natAbs ≤ H ^ C)
    (v : α → Fin m → ℤ) :
    ∃ p : ℕ, p.Prime ∧ H < p ∧ p ≤ 2 ^ (2*C+1) * H ∧
      ∃ (a : Fin m → ZMod p) (T : Finset α), T ⊆ S ∧ S.card ≤ 2 * p ^ m * T.card ∧
        ∀ x ∈ T, ¬(p : ℤ) ∣ z x ∧ ∀ i, (v x i : ZMod p) = a i := by
  classical
  obtain ⟨p, hp, hlo, hhi, he⟩ := avoid hH S z hz hb
  let : NeZero p := ⟨hp.ne_zero⟩
  let G := S.filter fun x => ¬(p : ℤ) ∣ z x
  let f : α → Fin m → ZMod p := fun x i => v x i
  obtain ⟨a, ha⟩ := large_fiber G f
  rw [Fintype.card_pi_const, ZMod.card] at ha
  refine ⟨p, hp, hlo, hhi, a, G.filter fun x => f x = a,
    (filter_subset _ _).trans (filter_subset _ _), ?_, ?_⟩
  · rw [mul_assoc]
    exact he.trans (Nat.mul_le_mul_left _ ha)
  · intro x h
    obtain ⟨hx, hx'⟩ := mem_filter.mp h
    exact ⟨(mem_filter.mp hx).2, congrFun hx'⟩

theorem select_int {H C m : ℕ} (hH : 1 < H) (S : Finset α) (z : α → ℤ)
    (hz : ∀ x ∈ S, z x ≠ 0) (hb : ∀ x ∈ S, (z x).natAbs ≤ H ^ C)
    (v : α → Fin m → ℤ) :
    ∃ p : ℕ, p.Prime ∧ H < p ∧ p ≤ 2 ^ (2*C+1) * H ∧
      ∃ (a : Fin m → ℕ) (T : Finset α), (∀ i, a i < p) ∧ T ⊆ S ∧
        S.card ≤ 2 * p ^ m * T.card ∧ ∀ x ∈ T, ¬(p : ℤ) ∣ z x ∧
          ∀ i, ∃ t : ℤ, v x i - a i = p * t := by
  obtain ⟨p, hp, hlo, hhi, a, T, hT, hc, hg⟩ := select hH S z hz hb v
  let : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨p, hp, hlo, hhi, fun i => (a i).val, T, fun i => (a i).val_lt, hT, hc, ?_⟩
  intro x h
  refine ⟨(hg x h).1, ?_⟩
  intro i
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, (hg x h).2 i]

end BLPrime
end

-- BLPrimeScale
section
namespace BLPrime

variable {α : Type*}

theorem select_scale {M θ D : ℝ} {m : ℕ} (hM : 1 < M) (hθ : 0 < θ)
    (S : Finset α) (z : α → ℤ) (hz : ∀ x ∈ S, z x ≠ 0)
    (hb : ∀ x ∈ S, ((z x).natAbs : ℝ) ≤ M ^ D) (v : α → Fin m → ℤ) :
    ∃ p : ℕ, p.Prime ∧ M ^ θ < (p : ℝ) ∧
      (p : ℝ) ≤ 2 ^ (2*⌈D/θ⌉₊+2) * M ^ θ ∧
      ∃ (a : Fin m → ℕ) (T : Finset α), (∀ i, a i < p) ∧ T ⊆ S ∧
        S.card ≤ 2 * p ^ m * T.card ∧ ∀ x ∈ T, ¬(p : ℤ) ∣ z x ∧
          ∀ i, ∃ t : ℤ, v x i - a i = p * t := by
  let H := ⌈M ^ θ⌉₊
  let C := ⌈D/θ⌉₊
  have hθM := Real.one_lt_rpow hM hθ
  have hpos : 0 ≤ M ^ θ := zero_le_one.trans hθM.le
  have hH₁ : M ^ θ ≤ (H : ℝ) := Nat.le_ceil _
  have hH : 1 < H := by exact_mod_cast hθM.trans_le hH₁
  have hH₂ : (H : ℝ) ≤ 2 * M ^ θ := calc
    _ ≤ M ^ θ + 1 := (Nat.ceil_lt_add_one hpos).le
    _ ≤ M ^ θ + M ^ θ := add_le_add_right hθM.le _
    _ = _ := (two_mul _).symm
  have hd : D ≤ θ * (C : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hθ).mp (Nat.le_ceil _)
  have hb' (x) (hx : x ∈ S) : (z x).natAbs ≤ H ^ C := by
    have ht : ((z x).natAbs : ℝ) ≤ (H : ℝ) ^ C := calc
      _ ≤ M ^ D := hb x hx
      _ ≤ M ^ (θ * (C : ℝ)) := Real.rpow_le_rpow_of_exponent_le hM.le hd
      _ = (M ^ θ) ^ C := Real.rpow_mul_natCast (zero_le_one.trans hM.le) θ C
      _ ≤ _ := pow_le_pow_left₀ hpos hH₁ C
    exact_mod_cast ht
  obtain ⟨p, hp, hlo, hhi, rest⟩ := select_int hH S z hz hb' v
  refine ⟨p, hp, hH₁.trans_lt (by exact_mod_cast hlo), ?_, rest⟩
  calc
    (p : ℝ) ≤ 2 ^ (2*C+1) * H := by exact_mod_cast hhi
    _ ≤ 2 ^ (2*C+1) * (2 * M ^ θ) := mul_le_mul_of_nonneg_left hH₂ (by positivity)
    _ = 2 ^ (2*C+2) * M ^ θ := by rw [← mul_assoc, ← pow_succ]

theorem power_window {M θ A p : ℝ} (hM : 1 < M) (hA : A ≤ M ^ θ)
    (hp : p ≤ A * M ^ θ) : p ≤ M ^ (2 * θ) := by
  rw [two_mul, Real.rpow_add (zero_lt_one.trans hM)]
  exact hp.trans (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg
    (zero_le_one.trans hM.le) _))

theorem unit_of_avoid {p : ℕ} (hp : p.Prime) (q : ℚ)
    (h : ¬(p : ℤ) ∣ q.num * q.den) : padicNorm p q = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : padicNorm p q.num = 1 :=
    (padicNorm.int_eq_one_iff _).mpr fun e => h (dvd_mul_of_dvd_left e _)
  have hd : padicNorm p q.den = 1 :=
    (padicNorm.nat_eq_one_iff _).mpr fun e =>
      h (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr e) _)
  calc
    padicNorm p q = padicNorm p ((q.num : ℚ) / q.den) := by rw [Rat.num_div_den]
    _ = 1 := by rw [padicNorm.div, hn, hd, div_one]

theorem select_rat {M θ D : ℝ} {m : ℕ} (hM : 1 < M) (hθ : 0 < θ)
    (S : Finset α) (f : α → ℚ) (hf : ∀ x ∈ S, f x ≠ 0)
    (hb : ∀ x ∈ S, ((f x).num.natAbs : ℝ) ≤ M ^ D ∧ ((f x).den : ℝ) ≤ M ^ D)
    (v : α → Fin m → ℤ) :
    ∃ p : ℕ, p.Prime ∧ M ^ θ < (p : ℝ) ∧
      (p : ℝ) ≤ 2 ^ (2*⌈(D+D)/θ⌉₊+2) * M ^ θ ∧
      ∃ (a : Fin m → ℕ) (T : Finset α), (∀ i, a i < p) ∧ T ⊆ S ∧
        S.card ≤ 2 * p ^ m * T.card ∧ ∀ x ∈ T, padicNorm p (f x) = 1 ∧
          ∀ i, ∃ t : ℤ, v x i - a i = p * t := by
  let z : α → ℤ := fun x => (f x).num * (f x).den
  have hz (x) (hx : x ∈ S) : z x ≠ 0 :=
    mul_ne_zero (Rat.num_ne_zero.mpr (hf x hx)) (by exact_mod_cast Rat.den_nz _)
  have hb' (x) (hx : x ∈ S) : ((z x).natAbs : ℝ) ≤ M ^ (D+D) := by
    rw [Real.rpow_add (zero_lt_one.trans hM)]
    simp only [z, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
    exact mul_le_mul (hb x hx).1 (hb x hx).2 (by positivity)
      (Real.rpow_nonneg (zero_le_one.trans hM.le) _)
  obtain ⟨p, hp, hlo, hhi, a, T, ha, hT, hc, hg⟩ := select_scale hM hθ S z hz hb' v
  exact ⟨p, hp, hlo, hhi, a, T, ha, hT, hc, fun x hx =>
    ⟨unit_of_avoid hp _ (hg x hx).1, (hg x hx).2⟩⟩

end BLPrime
end

-- BLPrimeLimit
section
namespace BLPrime

open Filter
open scoped Topology

variable {ι α : Type*} {l : Filter ι} {M : ι → ℝ} {θ A : ℝ}

theorem exponent_limit (hM : Tendsto M l atTop) (hA : 0 < A) {p : ι → ℕ}
    (hp : ∀ᶠ i in l, M i ^ θ ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ A * M i ^ θ) :
    Tendsto (fun i => Real.log (p i) / Real.log (M i)) l (𝓝 θ) := by
  have hi : Tendsto (fun i => Real.log A / Real.log (M i) + θ) l (𝓝 θ) := by
    have hs : Tendsto (fun i => Real.log A / Real.log (M i)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hM)
    simpa only [zero_add] using hs.add_const θ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards [hM.eventually_gt_atTop 1, hp] with i h hpi
    have hm : 0 < M i := zero_lt_one.trans h
    apply (le_div_iff₀ (Real.log_pos h)).mpr
    rw [← Real.log_rpow hm]
    exact Real.log_le_log (Real.rpow_pos_of_pos hm _) hpi.1
  · filter_upwards [hM.eventually_gt_atTop 1, hp] with i h hpi
    have hm : 0 < M i := zero_lt_one.trans h
    apply (div_le_iff₀ (Real.log_pos h)).mpr
    rw [add_mul, div_mul_cancel₀ _ (Real.log_pos h).ne', ← Real.log_rpow hm,
      ← Real.log_mul hA.ne' (Real.rpow_pos_of_pos hm _).ne']
    exact Real.log_le_log ((Real.rpow_pos_of_pos hm θ).trans_le hpi.1) hpi.2

theorem retained_growth {m : ℕ} {b : ℝ} {S T : ι → Finset α} {p : ι → ℕ}
    (hM : Tendsto M l atTop) (hA : 0 < A)
    (hs : ∀ d < b, ∀ᶠ i in l, M i ^ d ≤ ((S i).card : ℝ))
    (hp : ∀ᶠ i in l, (p i : ℝ) ≤ A * M i ^ θ ∧
      (S i).card ≤ 2 * p i ^ m * (T i).card) :
    ∀ d < b - m * θ, ∀ᶠ i in l, M i ^ d ≤ ((T i).card : ℝ) := by
  intro d hd
  obtain ⟨e, hlo, hhi⟩ := exists_between (show m * θ + d < b by linarith)
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hlo)).comp hM
  filter_upwards [hM.eventually_gt_atTop 1, hs e hhi, hp,
    ht.eventually_ge_atTop (2 * A^m)] with i hm hsi hi hwi
  have hm₀ := zero_lt_one.trans hm
  change 2 * A^m ≤ M i ^ (e - (m * θ + d)) at hwi
  have hcard : ((S i).card : ℝ) ≤ 2 * (p i : ℝ) ^ m * (T i).card := by exact_mod_cast hi.2
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (A * M i ^ θ)^m by positivity)
  calc
    _ = (2 * A^m) * M i ^ (m * θ + d) := by
      rw [mul_pow, Real.rpow_add hm₀, mul_comm (m : ℝ) θ,
        Real.rpow_mul_natCast hm₀.le, mul_assoc 2 (A ^ m), mul_assoc 2 (A ^ m *
          (M i ^ θ)^m), mul_assoc (A ^ m)]
    _ ≤ M i ^ (e - (m * θ + d)) * M i ^ (m * θ + d) :=
      mul_le_mul_of_nonneg_right hwi (by positivity)
    _ = M i ^ e := by rw [← Real.rpow_add hm₀, sub_add_cancel]
    _ ≤ 2 * (p i : ℝ) ^ m * (T i).card := hsi.trans hcard
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hi.1 m) (by norm_num)) (by positivity)

theorem select_along {m : ℕ} {b D : ℝ} (hM : Tendsto M l atTop) (hθ : 0 < θ)
    (S : ι → Finset α) (f : ι → α → ℚ) (v : ι → α → Fin m → ℤ)
    (hs : ∀ d < b, ∀ᶠ i in l, M i ^ d ≤ ((S i).card : ℝ))
    (hf : ∀ᶠ i in l, ∀ x ∈ S i, f i x ≠ 0 ∧
      ((f i x).num.natAbs : ℝ) ≤ M i ^ D ∧ ((f i x).den : ℝ) ≤ M i ^ D) :
    ∃ (p : ι → ℕ) (a : ι → Fin m → ℕ) (T : ι → Finset α),
      (∀ i, (p i).Prime) ∧ Tendsto (fun i => Real.log (p i) / Real.log (M i)) l (𝓝 θ) ∧
      (∀ d < b - m * θ, ∀ᶠ i in l, M i ^ d ≤ ((T i).card : ℝ)) ∧
      ∀ᶠ i in l, M i ^ θ < (p i : ℝ) ∧ (p i : ℝ) ≤ M i ^ (2 * θ) ∧
        (∀ j, a i j < p i) ∧ T i ⊆ S i ∧ (S i).card ≤ 2 * p i ^ m * (T i).card ∧
        ∀ x ∈ T i, padicNorm (p i) (f i x) = 1 ∧
          ∀ j, ∃ t : ℤ, v i x j - a i j = p i * t := by
  classical
  let B : ℝ := 2 ^ (2*⌈(D+D)/θ⌉₊+2)
  have hB : 0 < B := by unfold B; positivity
  let ok (i : ι) := 1 < M i ∧ ∀ x ∈ S i, f i x ≠ 0 ∧
    ((f i x).num.natAbs : ℝ) ≤ M i ^ D ∧ ((f i x).den : ℝ) ≤ M i ^ D
  have hok : ∀ᶠ i in l, ok i := (hM.eventually_gt_atTop 1).and hf
  have ex (i : ι) : ∃ (p : ℕ) (a : Fin m → ℕ) (T : Finset α), p.Prime ∧
      (ok i → M i ^ θ < (p : ℝ) ∧ (p : ℝ) ≤ B * M i ^ θ ∧
        (∀ j, a j < p) ∧ T ⊆ S i ∧ (S i).card ≤ 2 * p ^ m * T.card ∧
        ∀ x ∈ T, padicNorm p (f i x) = 1 ∧ ∀ j, ∃ t : ℤ, v i x j - a j = p * t) := by
    by_cases h : ok i
    · obtain ⟨p, hp, lo, hi, a, T, he⟩ := select_rat (D := D) h.1 hθ (S i) (f i)
        (fun x hx => (h.2 x hx).1) (fun x hx => (h.2 x hx).2) (v i)
      exact ⟨p, a, T, hp, fun _ => ⟨lo, hi, he⟩⟩
    · exact ⟨2, 0, ∅, Nat.prime_two, fun h' => (h h').elim⟩
  choose p a T hp using ex
  refine ⟨p, a, T, fun i => (hp i).1, exponent_limit hM hB ?_,
    retained_growth hM hB hs (p := p) ?_, ?_⟩
  · filter_upwards [hok] with i hi
    exact ⟨((hp i).2 hi).1.le, ((hp i).2 hi).2.1⟩
  · filter_upwards [hok] with i hi
    exact ⟨((hp i).2 hi).2.1, ((hp i).2 hi).2.2.2.2.1⟩
  · filter_upwards [hok, ((tendsto_rpow_atTop hθ).comp hM).eventually_ge_atTop B] with i hi hwi
    obtain ⟨lo, hu, he⟩ := (hp i).2 hi
    exact ⟨lo, power_window hi.1 hwi hu, he⟩

end BLPrime
end

-- BLPrimeNat
section
namespace BLPrime

open Filter BLHeight
open scoped Topology

variable {ι α : Type*} {u : Ultrafilter ι} {M : ι → ℕ}
    {R S T : ι → Finset α} {m d : ℕ}

theorem growth_of_half (hM : Tendsto M (u : Filter ι) atTop)
    (hs : ∀ᶠ i in u, M i ≤ (S i).card ^ d) (hd : 0 < d)
    (hr : ∀ᶠ i in u, (S i).card ≤ 2 * (R i).card) :
    ∀ e < ((↑(2*d) : ℝ)⁻¹), ∀ᶠ i in u, (M i : ℝ) ^ e ≤ ((R i).card : ℝ) := by
  intro e he
  filter_upwards [hs, hr, hM.eventually_gt_atTop (2^d)] with i hi hri hm
  have hri' : 2 ≤ (R i).card := by
    by_contra h
    exact hm.not_ge (hi.trans (Nat.pow_le_pow_left (by omega) d))
  have hri'' : 2 * (R i).card ≤ (R i).card ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ hri'
  have hh : M i ≤ (R i).card ^ (2*d) := by
    rw [pow_mul]
    exact hi.trans (Nat.pow_le_pow_left (hri.trans hri'') d)
  have hmi : (1 : ℝ) ≤ M i := by
    exact_mod_cast (Nat.one_le_pow d 2 (by decide)).trans hm.le
  apply (Real.rpow_le_rpow_of_exponent_le hmi he.le).trans
  rw [Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity),
    Real.rpow_natCast]
  exact_mod_cast hh

theorem power_of_growth {b : ℝ} (hb : 0 < b)
    (ht : ∀ e < b, ∀ᶠ i in u, (M i : ℝ) ^ e ≤ ((T i).card : ℝ)) :
    ∃ k : ℕ, ∀ᶠ i in u, M i ≤ (T i).card ^ k := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hb
  have h : ((↑(k+1 : ℕ) : ℝ)⁻¹) < b := by simpa only [Nat.cast_add, Nat.cast_one, one_div] using hk
  refine ⟨k+1, ?_⟩
  filter_upwards [ht _ h] with i hi
  rw [Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity),
    Real.rpow_natCast] at hi
  exact_mod_cast hi

structure Selected (u : Ultrafilter ι) (M : ι → ℕ) (θ : ℝ) (S : ι → Finset α)
    (f : ι → α → ℚ) (v : ι → α → Fin m → ℤ) (p : ι → ℕ)
    (a : ι → Fin m → ℕ) (T : ι → Finset α) : Prop where
  prime : ∀ i, (p i).Prime
  exponent : Tendsto (fun i => Real.log (p i) / Real.log (M i)) (u : Filter ι) (𝓝 θ)
  large : ∃ k : ℕ, ∀ᶠ i in u, M i ≤ (T i).card ^ k
  small_prime : Bounded (u : Filter ι) M (fun i => (p i : ℚ))
  small_residue : ∀ j, Bounded (u : Filter ι) M (fun i => (a i j : ℚ))
  subset : ∀ᶠ i in u, T i ⊆ S i
  residues : ∀ᶠ i in u, ∀ j, a i j < p i
  good : ∀ᶠ i in u, ∀ x ∈ T i, padicNorm (p i) (f i x) = 1 ∧
    ∀ j, ∃ t : ℤ, v i x j - a i j = p i * t

theorem select_nat (hM : Tendsto M (u : Filter ι) atTop)
    (hs : ∃ d : ℕ, ∀ᶠ i in u, M i ≤ (S i).card ^ d) (m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ θ : ℝ, 0 < θ → θ < η →
      ∀ (R : ι → Finset α), (∀ᶠ i in u, (S i).card ≤ 2 * (R i).card) →
      ∀ (f : ι → α → ℚ), Uniform u M R f → (∀ᶠ i in u, ∀ x ∈ R i, f i x ≠ 0) →
      ∀ (v : ι → α → Fin m → ℤ), ∃ p a T, Selected u M θ R f v p a T := by
  obtain ⟨d, hd⟩ := hs
  have hd' : 0 < d := by
    obtain ⟨i, hi, hi'⟩ := (hd.and (hM.eventually_gt_atTop 1)).exists
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hi
    exact hi'.not_ge hi
  let b := (↑(2*d) : ℝ)⁻¹
  have hb : 0 < b := by unfold b; positivity
  refine ⟨min 1 (b / (m+1)), lt_min (by norm_num) (by positivity), ?_⟩
  intro θ hθ hη R hR f hf hn v
  have hθ₁ := (lt_min_iff.mp hη).1
  have hpos : 0 < b - m * θ := by
    have hh := (lt_div_iff₀ (by positivity : (0 : ℝ) < m + 1)).mp (lt_min_iff.mp hη).2
    nlinarith
  obtain ⟨D, hD⟩ := hf
  have hval : ∀ᶠ i in u, ∀ x ∈ R i, f i x ≠ 0 ∧
      ((f i x).num.natAbs : ℝ) ≤ (M i : ℝ) ^ (D : ℝ) ∧
      ((f i x).den : ℝ) ≤ (M i : ℝ) ^ (D : ℝ) := by
    filter_upwards [hD, hn] with i hi hi'
    intro x hx
    rw [Real.rpow_natCast]
    exact ⟨hi' x hx, by exact_mod_cast (hi x hx).1, by exact_mod_cast (hi x hx).2⟩
  obtain ⟨p, a, T, hp, he, ht, hgood⟩ := select_along
    (tendsto_natCast_atTop_atTop.comp hM) hθ R f v (growth_of_half hM hd hd' hR) hval
  have hp₂ : ∀ᶠ i in u, p i ≤ M i ^ 2 := by
    filter_upwards [hgood, hM.eventually_ge_atTop 1] with i hi hm
    have hm' : (1 : ℝ) ≤ M i := by exact_mod_cast hm
    have h := hi.2.1.trans (Real.rpow_le_rpow_of_exponent_le hm'
      (show 2 * θ ≤ ((2 : ℕ) : ℝ) by norm_num; linarith))
    simp only [Real.rpow_natCast, Function.comp_apply] at h
    exact_mod_cast h
  have hbd (k : ι → ℕ) (hk : ∀ᶠ i in u, k i ≤ p i) :
      Bounded (u : Filter ι) M (fun i => (k i : ℚ)) := by
    have h := Bounded.int (a := fun i => (k i : ℤ)) hM (d := 2)
      ((hk.and hp₂).mono fun _ hh => by simpa using hh.1.trans hh.2)
    simpa only [Int.cast_natCast] using h
  refine ⟨p, a, T, hp, he, power_of_growth hpos ht, hbd p (Eventually.of_forall fun _ => le_rfl),
    fun j => hbd _ (hgood.mono fun _ h => (h.2.2.1 j).le), ?_, ?_, ?_⟩
  · exact hgood.mono fun _ h => h.2.2.2.1
  · exact hgood.mono fun _ h => h.2.2.1
  · exact hgood.mono fun _ h => h.2.2.2.2.2

end BLPrime
end

-- BLPrimeStable
section
namespace BLPrime

open Filter hiding map
open MvPolynomial BLLarge
open scoped Classical
noncomputable section

variable {ι σ : Type*} {u : Ultrafilter ι} {M : ι → ℕ}
    {S T : ι → Finset (σ → ℚ)} {m : ℕ} {θ : ℝ}

def fraction (u : Ultrafilter ι) (P Q : MvPolynomial σ (K u))
    (i : ι) (x : σ → ℚ) : ℚ := eval x (rep u P i) / eval x (rep u Q i)

theorem fraction_rep (u : Ultrafilter ι) (P Q : MvPolynomial σ (K u))
    (x : ι → σ → ℚ) :
    Germ.ofFun (fun i => fraction u P Q i (x i)) =
      eval (point u x) P / eval (point u x) Q := by
  rw [rep_spec u P x, rep_spec u Q x]
  rfl

theorem fraction_rep_map {E : IntermediateField ℚ (K u)} (P Q : MvPolynomial σ E)
    (x : ι → σ → ℚ) :
    Germ.ofFun (fun i => fraction u (map (algebraMap E (K u)) P)
      (map (algebraMap E (K u)) Q) i (x i)) =
      aeval (point u x) P / aeval (point u x) Q := by
  rw [fraction_rep, eval_map, eval_map, aeval_def, aeval_def]

theorem half_away (hM : Tendsto M (u : Filter ι) atTop)
    (hs : Large u M S) (ht : Stable u M S)
    {P Q : MvPolynomial σ (K u)} (hp : P ∉ ideal u S) (hq : Q ∉ ideal u S) :
    ∃ R : ι → Finset (σ → ℚ), (∀ i, R i ⊆ S i) ∧
      (∀ᶠ i in u, (S i).card ≤ 2 * (R i).card) ∧
      (∀ i, ∀ x ∈ R i, fraction u P Q i x ≠ 0) := by
  let r := fun i => rep u P i * rep u Q i
  have hrep : Represents u (P*Q) r := by
    intro x
    rw [map_mul, rep_spec u P x, rep_spec u Q x]
    simp only [r, map_mul]
    rfl
  have hpq : P * Q ∉ ideal u S := fun h =>
    ((ht.prime hM hs).mem_or_mem h).elim hp hq
  have hsmall := (ht.dichotomy hrep).resolve_left (fun h => hpq (hrep.mem_ideal_iff.mpr h))
  let B := hits S r
  have hB (i) : B i ⊆ S i := Finset.filter_subset _ _
  refine ⟨fun i => S i \ B i, fun i => Finset.sdiff_subset, ?_, ?_⟩
  · by_contra h
    apply (small_iff.mp hsmall)
    apply hs.of_le_double hM
    filter_upwards [Ultrafilter.eventually_not.mpr h] with i hi
    change ¬ (S i).card ≤ 2 * (S i \ B i).card at hi
    change (S i).card ≤ 2 * (B i).card
    have he := Finset.card_sdiff_add_card_eq_card (hB i)
    omega
  · intro i x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_sdiff.mp hx
    have he : eval x (r i) ≠ 0 := fun h => hx₂ (Finset.mem_filter.mpr ⟨hx₁, h⟩)
    simp only [r, map_mul] at he
    exact div_ne_zero (mul_ne_zero_iff.mp he).1 (mul_ne_zero_iff.mp he).2

theorem select_stable (hM : Tendsto M (u : Filter ι) atTop)
    (hs : Large u M S) (ht : Stable u M S)
    (hv : ∀ j : σ, BLHeight.Uniform u M S (fun _ x => x j)) (m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ θ : ℝ, 0 < θ → θ < η →
      ∀ (E : IntermediateField ℚ (K u)), E ≤ BLHeight.growthField hM →
      ∀ (P Q : MvPolynomial σ E),
        map (algebraMap E (K u)) P ∉ ideal u S →
        map (algebraMap E (K u)) Q ∉ ideal u S →
      ∀ (v : ι → (σ → ℚ) → Fin m → ℤ), ∃ p a T,
        Selected u M θ S (fraction u (map (algebraMap E (K u)) P)
          (map (algebraMap E (K u)) Q)) v p a T ∧ Stable u M T ∧ ideal u T = ideal u S := by
  obtain ⟨η, hη, hchoose⟩ := select_nat hM hs m
  refine ⟨η, hη, ?_⟩
  intro θ hθ he E hE P Q hp hq v
  obtain ⟨R, hR, hh, hn⟩ := half_away hM hs ht hp hq
  let f := fraction u (map (algebraMap E (K u)) P) (map (algebraMap E (K u)) Q)
  have hF : BLHeight.Uniform u M S f :=
    BLHeight.uniform_aeval_div hM (fun _ x => x) hv hE P Q
      (fun x _ => fraction_rep_map P Q x)
  have hF' : BLHeight.Uniform u M R f := by
    obtain ⟨d, hd⟩ := hF
    exact ⟨d, hd.mono fun i hi x hx => hi x (hR i hx)⟩
  obtain ⟨p, a, T, h⟩ := hchoose θ hθ he R hh f hF' (Eventually.of_forall hn) v
  have hsub : ∀ᶠ i in u, T i ⊆ S i := h.subset.mono fun i hi => hi.trans (hR i)
  exact ⟨p, a, T, ⟨h.prime, h.exponent, h.large, h.small_prime, h.small_residue,
    hsub, h.residues, h.good⟩, ht.restrict hsub h.large, ht _ hsub h.large⟩

end
end BLPrime
end

-- BLPrimeRows
section
namespace BLPrime

open Filter hiding map
open MvPolynomial BLLarge
open scoped Classical Topology
noncomputable section

variable {ι σ J : Type*} {u : Ultrafilter ι} {M : ι → ℕ}
    {S T : ι → Finset (σ → ℚ)} {θ : ℝ}

structure Grid (u : Ultrafilter ι) (M : ι → ℕ) (θ : ℝ)
    (S : ι → Finset (σ → ℚ)) (f : ι → (σ → ℚ) → ℚ) (j : J → σ)
    (p : ι → ℕ) (a : ι → J → ℕ) (T : ι → Finset (σ → ℚ)) : Prop where
  prime : ∀ i, (p i).Prime
  exponent : Tendsto (fun i => Real.log (p i) / Real.log (M i)) (u : Filter ι) (𝓝 θ)
  small_prime : BLHeight.Bounded (u : Filter ι) M (fun i => (p i : ℚ))
  small_residue : ∀ k, BLHeight.Bounded (u : Filter ι) M (fun i => (a i k : ℚ))
  subset : ∀ᶠ i in u, T i ⊆ S i
  large : Large u M T
  stable : Stable u M T
  same : ideal u T = ideal u S
  uniform : ∀ k : σ, BLHeight.Uniform u M T (fun _ x => x k)
  integral : ∀ᶠ i in u, ∀ x ∈ T i, ∀ k, ∃ z : ℤ, x k = z
  residues : ∀ᶠ i in u, ∀ k, a i k < p i
  good : ∀ᶠ i in u, ∀ x ∈ T i, padicNorm (p i) (f i x) = 1 ∧
    ∀ k, ∃ z : ℤ, (x (j k) - (a i k : ℚ)) / (p i : ℚ) = z

theorem select_grid (hM : Tendsto M (u : Filter ι) atTop)
    (hs : Large u M S) (ht : Stable u M S)
    (hv : ∀ k : σ, BLHeight.Uniform u M S (fun _ x => x k))
    (hi : ∀ᶠ i in u, ∀ x ∈ S i, ∀ k, ∃ z : ℤ, x k = z)
    [Finite J] (j : J → σ) :
    ∃ η : ℝ, 0 < η ∧ ∀ θ : ℝ, 0 < θ → θ < η →
      ∀ (E : IntermediateField ℚ (K u)), E ≤ BLHeight.growthField hM →
      ∀ (P Q : MvPolynomial σ E),
        map (algebraMap E (K u)) P ∉ ideal u S →
        map (algebraMap E (K u)) Q ∉ ideal u S →
      ∃ p a T, Grid u M θ S (fraction u (map (algebraMap E (K u)) P)
          (map (algebraMap E (K u)) Q)) j p a T := by
  let := Fintype.ofFinite J
  let e := Fintype.equivFin J
  obtain ⟨η, hη, H⟩ := select_stable hM hs ht hv (Fintype.card J)
  refine ⟨η, hη, ?_⟩
  intro θ hθ hη' E hE P Q hp hq
  let v := fun (_ : ι) (x : σ → ℚ) (k : Fin (Fintype.card J)) => (x (j (e.symm k))).num
  obtain ⟨p, b, T, h, ht', he⟩ := H θ hθ hη' E hE P Q hp hq v
  have hi' : ∀ᶠ i in u, ∀ x ∈ T i, ∀ k, ∃ z : ℤ, x k = z := by
    filter_upwards [h.subset, hi] with i hs' hi' x hx
    exact hi' x (hs' hx)
  refine ⟨p, fun i k => b i (e k), T, h.prime, h.exponent, h.small_prime,
    (fun k => h.small_residue (e k)), h.subset, h.large, ht', he, ?_, hi', ?_, ?_⟩
  · intro k
    obtain ⟨d, hd⟩ := hv k
    refine ⟨d, ?_⟩
    filter_upwards [hd, h.subset] with i hdi hsi x hx
    exact hdi x (hsi hx)
  · exact h.residues.mono (fun _ hb k => hb (e k))
  · filter_upwards [h.good, hi'] with i hg hit x hx
    refine ⟨(hg x hx).1, ?_⟩
    intro k
    obtain ⟨t, ht⟩ := (hg x hx).2 (e k)
    obtain ⟨z, hz⟩ := hit x hx (j k)
    simp only [v, Equiv.symm_apply_apply, hz, Rat.num_intCast] at ht
    refine ⟨t, ?_⟩
    rw [hz, div_eq_iff (by exact_mod_cast (h.prime i).ne_zero : (p i : ℚ) ≠ 0),
      mul_comm (t : ℚ)]
    exact_mod_cast ht

namespace Grid

variable {f : ι → (σ → ℚ) → ℚ} {j : J → σ} {p : ι → ℕ} {a : ι → J → ℕ}
    {P Q : MvPolynomial σ (K u)}

theorem prime_mem (h : Grid u M θ S f j p a T) (hM : Tendsto M (u : Filter ι) atTop) :
    Germ.ofFun (fun i => (p i : ℚ)) ∈ BLHeight.growthField hM :=
  (BLHeight.mem_growthField_iff hM _).mpr h.small_prime

theorem residue_mem (h : Grid u M θ S f j p a T) (hM : Tendsto M (u : Filter ι) atTop)
    (k : J) : Germ.ofFun (fun i => (a i k : ℚ)) ∈ BLHeight.growthField hM :=
  (BLHeight.mem_growthField_iff hM _).mpr (h.small_residue k)

theorem point_mem (h : Grid u M θ S f j p a T) (hM : Tendsto M (u : Filter ι) atTop)
    {x : σ → K u} (hx : x ∈ points u T) (k : σ) : x k ∈ BLHeight.growthField hM := by
  obtain ⟨X, hX, rfl⟩ := hx
  exact (BLHeight.mem_growthField_iff hM _).mpr ((h.uniform k).along hX)

theorem prime_ne_zero (h : Grid u M θ S f j p a T) :
    (Germ.ofFun (fun i => (p i : ℚ)) : K u) ≠ 0 := by
  intro he
  obtain ⟨i, hi⟩ := (Germ.coe_eq (l := (u : Filter ι))
    (f := fun i => (p i : ℚ)) (g := fun _ => 0) |>.mp he).exists
  change (p i : ℚ) = 0 at hi
  exact (h.prime i).ne_zero (by exact_mod_cast hi)

theorem eval_ne_zero (h : Grid u M θ S (fraction u P Q) j p a T)
    {x : σ → K u} (hx : x ∈ points u T) : eval x P / eval x Q ≠ 0 := by
  obtain ⟨X, hX, rfl⟩ := hx
  rw [← fraction_rep]
  intro he
  have hh := (Germ.coe_eq (l := (u : Filter ι))
    (f := fun i => fraction u P Q i (X i)) (g := fun _ => 0)).mp he
  obtain ⟨i, hi, hi', hz⟩ := (h.good.and (hX.and hh)).exists
  have hu := (hi _ hi').1
  change fraction u P Q i (X i) = 0 at hz
  rw [hz, padicNorm.zero] at hu
  exact zero_ne_one hu

end Grid

end
end BLPrime
end

-- BLPrimeModel
section
namespace BLPrime

open Filter MeasureTheory BLLarge MvPolynomial
open OAI.NumberTheory.Vojta.Geometry

variable {ι σ J I ρ : Type} {u : Ultrafilter ι} {M : ι → ℕ}
    {S T : ι → Finset (σ → ℚ)} {θ : ℝ} {j : J → σ}
    {p : ι → ℕ} {a : ι → J → ℕ} {P Q : MvPolynomial σ (K u)}
    {E : IntermediateField ℚ (K u)} {V : Type} [MeasurableSpace V]
    {G : GloballyValuedField E V} {τ : V → ℝ}

structure RowData (G : GloballyValuedField E V) (τ : V → ℝ) (θ : ℝ)
    (π : E) (A : J → E) (t : I ⊕ (J × ρ) → E) (f : ρ → E) : Prop where
  nonzero : π ≠ 0
  values : ∀ r, f r ≠ 0
  mass : (∫ v, max (Real.log (G.abs v π⁻¹)) 0 ∂G.μ) = θ
  prime : ∀ v, G.abs v π < 1 → ∀ r, G.abs v (f r) = 1 ∧
    ∀ k, G.abs v ((t (.inr (k,r)) - A k) / π) ≤ 1
  positive : ∀ v, 0 < τ v → ∀ k r, G.abs v (t (.inr (k,r))) ≤ 1

theorem Grid.positive {g : ι → (σ → ℚ) → ℚ} (h : Grid u M θ S g j p a T)
    (L : BLArith.Model M E G τ) {x : σ → K u} (hx : x ∈ points u T)
    {y : E} {k : σ} (hy : (y : K u) = x k) (v : V) (hv : 0 < τ v) :
    G.abs v y ≤ 1 := by
  obtain ⟨X,hX,rfl⟩ := hx
  apply L.positive_step v hv (X := fun i => X i k) hy.symm
  filter_upwards [h.integral, hX] with i hi hi'
  exact hi _ hi' _

theorem Grid.to_model (h : Grid u M θ S (fraction u P Q) j p a T)
    (L : BLArith.Model M E G τ)
    {π : E} {A : J → E} {x : ρ → σ → K u} {t : I ⊕ (J × ρ) → E} {f : ρ → E}
    (hπ : (π : K u) = Germ.ofFun (fun i => (p i : ℚ)))
    (hA : ∀ k, (A k : K u) = Germ.ofFun (fun i => (a i k : ℚ)))
    (hx : ∀ r, x r ∈ points u T)
    (ht : ∀ k r, (t (.inr (k,r)) : K u) = x r (j k))
    (hf : ∀ r, (f r : K u) = eval (x r) P / eval (x r) Q) :
    RowData G τ θ π A t f := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply h.prime_ne_zero
    rw [← hπ, h0]
    rfl
  · intro r h0
    apply h.eval_ne_zero (hx r)
    rw [← hf, h0]
    rfl
  · simpa only [map_inv₀, Real.log_inv] using (L.mass h.prime hπ.symm h.exponent).2
  · intro v hv r
    obtain ⟨X, hX, he⟩ := hx r
    have hg := h.good.and hX
    constructor
    · have hF : Germ.ofFun (fun i => fraction u P Q i (X i)) = (f r : K u) := by
        rw [fraction_rep, he, hf]
      exact L.prime_unit h.prime hπ.symm v hv hF (hg.mono fun _ h' => (h'.1 _ h'.2).1)
    · intro k
      have hY : Germ.ofFun (fun i => (X i (j k) - (a i k : ℚ)) / (p i : ℚ)) =
          (((t (.inr (k,r)) - A k) / π : E) : K u) := by
        change _ = ((t (.inr (k,r)) : K u) - (A k : K u)) / (π : K u)
        rw [ht, ← he, hA, hπ]
        rfl
      exact L.prime_int h.prime hπ.symm v hv hY (hg.mono fun _ h' => (h'.1 _ h'.2).2 k)
  · exact fun v hv k r => h.positive L (hx r) (ht k r) v hv

end BLPrime
end

-- BLPrimeBase
section
namespace BLPrime.Grid

open Filter BLLarge
noncomputable section

variable {ι σ J : Type*} {u : Ultrafilter ι} {M : ι → ℕ}
    {S T : ι → Finset (σ → ℚ)} {θ : ℝ} {f : ι → (σ → ℚ) → ℚ} {j : J → σ}
    {p : ι → ℕ} {a : ι → J → ℕ} {F : IntermediateField ℚ (K u)}

def baseField (_h : Grid u M θ S f j p a T) (F : IntermediateField ℚ (K u)) :
    IntermediateField ℚ (K u) :=
  F ⊔ IntermediateField.adjoin ℚ
    (insert (Germ.ofFun (fun i => (p i : ℚ)) : K u)
      (Set.range fun k => (Germ.ofFun (fun i => (a i k : ℚ)) : K u)))

theorem le_baseField (h : Grid u M θ S f j p a T) (F : IntermediateField ℚ (K u)) :
    F ≤ h.baseField F := le_sup_left

theorem baseField_le (h : Grid u M θ S f j p a T)
    (hM : Tendsto M (u : Filter ι) atTop) (hF : F ≤ BLHeight.growthField hM) :
    h.baseField F ≤ BLHeight.growthField hM := by
  refine sup_le hF (IntermediateField.adjoin_le_iff.mpr ?_)
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl | ⟨k, rfl⟩
  · exact h.prime_mem hM
  · exact h.residue_mem hM k

theorem baseField_fg [Finite J] (h : Grid u M θ S f j p a T) (hF : F.FG) :
    (h.baseField F).FG :=
  IntermediateField.fg_sup hF (IntermediateField.fg_adjoin_of_finite
    ((Set.finite_range _).insert _))

theorem baseField_countable [Finite J] (h : Grid u M θ S f j p a T) (hF : F.FG) :
    Countable ↥(h.baseField F) :=
  BLBasisPick.countable_fg _ (h.baseField_fg hF)

theorem prime_in_base (h : Grid u M θ S f j p a T) (F : IntermediateField ℚ (K u)) :
    Germ.ofFun (fun i => (p i : ℚ)) ∈ h.baseField F := by
  unfold baseField
  apply SetLike.le_def.mp le_sup_right
  exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)

theorem residue_in_base (h : Grid u M θ S f j p a T) (F : IntermediateField ℚ (K u))
    (k : J) : Germ.ofFun (fun i => (a i k : ℚ)) ∈ h.baseField F := by
  unfold baseField
  apply SetLike.le_def.mp le_sup_right
  exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨k, rfl⟩)

end
end BLPrime.Grid
end

-- BLGridBudget
section
noncomputable section
namespace BLGridBudget
open Filter MeasureTheory MvPolynomial
open BLRowField BLBasisPick BLLarge BLRowsFrame BLPrime
open OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry

variable {ι σ J I ρ : Type} {u : Ultrafilter ι} {M : ι → ℕ}
  {S T : ι → Finset (σ → ℚ)} {θ : ℝ} {j : J → σ}
  {p : ι → ℕ} {a : ι → J → ℕ}
  {F₀ F : IntermediateField ℚ (K u)} {P Q : MvPolynomial σ F₀}
  {x : σ → K u} {y : ρ → σ → K u} {t₀ : I → F}
  [Fintype J] [Fintype I] [Fintype ρ]
  [DecidableEq J] [DecidableEq I] [DecidableEq ρ]

theorem budget (ar : ArithmeticLimitTheorem) (iso : DlogIsometry)
    (hM : Tendsto M (u : Filter ι) atTop)
    (g : Grid u M θ S (fraction u (map (algebraMap F₀ (K u)) P)
      (map (algebraMap F₀ (K u)) Q)) j p a T)
    (hle : F₀ ≤ F) (hF : F ≤ BLHeight.growthField hM)
    (h₀ : IsTranscendenceBasis ℚ t₀)
    (π₀ : F) (a₀ : J → F)
    (hπ : (π₀ : K u) = Germ.ofFun (fun i => (p i : ℚ)))
    (ha : ∀ k, (a₀ k : K u) = Germ.ofFun (fun i => (a i k : ℚ)))
    (hx : Law F₀ (points u S) x) (hy : ∀ r, y r ∈ points u T)
    (hl : ∀ r, Law F₀ (points u S) (y r))
    (A : Frame F t₀ y j)
    {f : H F₀ x} {n q c : ℕ} {B : Fin n → F₀}
    (hf : f = aeval (coord F₀ x) P / aeval (coord F₀ x) Q)
    (hq : 0 < q)
    {hz : IsTranscendenceBasis F₀ (coord F₀ x ∘ j)}
    (cert : BLRowCert.Bound (coord F₀ x) j hz B q c f) :
    (Fintype.card ρ : ℝ) * (Fintype.card J * θ -
        c * (∑ i, BLArith.H M (B i : K u)) / q) ≤
      2 * ∑ i, BLArith.H M (t₀ i : K u) := by
  let : Countable ↥A.E := A.countable
  obtain ⟨V,meas,G,τ,L⟩ := BLArith.exists_model ar hM
    (A.le hF (fun r => g.point_mem hM (hy r)))
  have hd : G.DetBound ℚ τ := by
    intro I' M' hM' hM'' hI' hI'' z hi
    refine L.jac.detBound L.steps ?_ iso hi
    exact Eventually.of_forall fun v z => by
      by_cases he : z = 0
      · simp [he]
      exact (L.trivial_rat v z he).le
  choose φ hφ hcommon heval using fun r => BLRowPlace.place A hle r hx (hl r)
  let inc := IntermediateField.inclusion A.hf
  let π := inc π₀
  let a' := fun k => inc (a₀ k)
  let f' := fun r => φ r f
  let B' := fun i => inc (IntermediateField.inclusion hle (B i))
  have ht (k : J) (r : ρ) : (A.t (.inr (k,r)) : K u) = y r (j k) := by
    rw [A.inr]
    exact A.coe_y _ _
  have he (r : ρ) : (f' r : K u) =
      eval (y r) (map (algebraMap F₀ (K u)) P) / eval (y r) (map (algebraMap F₀ (K u)) Q) := by
    rw [eval_map, eval_map]
    exact heval r f P Q hf
  have Hdata := g.to_model (π:=π) (A:=a') (f:=f') L hπ ha hy ht he
  let b := kaehlerBasis A.basis
  have hb : ∀ i, b i = KaehlerDifferential.D ℚ A.E (A.t i) :=
    kaehlerBasis_apply A.basis
  have hc : ∀ z, BLJacColumns.common b (inc z) :=
    BLRowCert.common_field h₀ hb inc.toRingHom (fun i => (A.inl i).symm)
  have hc' (v : V) (r : ρ) (R : ℝ) (hR : 0 ≤ R) (hu : BLJacGain.upper G τ v b r R) :
      G.abs v (f' r) ≤ R ^ q * Real.exp (BLJacBudget.loss G c B' v) := by
    have hcf (z : F₀) : BLJacColumns.common b (φ r (algebraMap F₀ (H F₀ x) z)) := by
      rw [hcommon]
      exact hc _
    have hv (k) : φ r (coord F₀ x (j k)) = A.t (.inr (k,r)) := by
      rw [hφ,A.inr]
    have hi (hv : 0 < τ v) (i) : G.abs v (φ r (coord F₀ x i)) ≤ 1 :=
      g.positive L (hy r) (k:=i) (by rw [hφ]; exact A.coe_y _ _) v hv
    have hr := BLRowCert.propagate cert hb (φ r) r hcf hv (L.trivial_rat v) hi R hR hu
    simp only [hcommon] at hr
    exact hr
  have hbnd := BLJacBudget.budget hd L.steps L.trivial_rat A.basis.1 hb
    Hdata.nonzero (fun k => hc (a₀ k)) (hc π₀) Hdata.values hq Hdata.prime hc'
  have hbase : (∑ i, BLJacBudget.H G (A.t (.inl i))) =
      ∑ i, BLArith.H M (t₀ i : K u) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [A.inl]
    exact L.H_eq (inc (t₀ i))
  have hpen : (∑ i, BLJacBudget.H G (B' i)) = ∑ i, BLArith.H M (B i : K u) :=
    L.sum_H B'
  have hm : BLJacBudget.H G π⁻¹ = θ := Hdata.mass
  rwa [hbase,hpen,hm] at hbnd

end BLGridBudget
end
end

-- BLGridEnd
section
namespace BLGridEnd
open Filter MvPolynomial BLPower BLRowsStable BLBasisPick BLLarge
open BLRowField BLPrime BLRowsFrame
open OAI.NumberTheory.Vojta.Geometry
noncomputable section

variable {P : Polynomial ℤ} {d : ℕ} {l : Ultrafilter Stage}
    {M : Stage → ℕ} {n : Stage → ℤ} {S : Stage → Finset Coord}

theorem choose_rate {θ : ℝ} (ht : 0 < θ) (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q c : ℕ, 0 < q → (c:ℝ) / q < ε → (c:ℝ) * C / q < θ := by
  have hr : 0 < |C| + 1 := by positivity
  refine ⟨θ / (|C| + 1), div_pos ht hr, fun q c _ h => ?_⟩
  rw [mul_div_right_comm]
  apply lt_of_le_of_lt _ ((lt_div_iff₀ hr).mp h)
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by simp)) (by positivity)

theorem no_certificate (ar : ArithmeticLimitTheorem) (iso : DlogIsometry)
    (A : Data P d l M n S) {x : Fin 3 → K l} (hx : x ∈ points l A.T)
    (hl : Law A.F₀ (points l A.T) x)
    {hz : IsTranscendenceBasis A.F₀ (coord A.F₀ x ∘ (Subtype.val : ↥A.s → Fin 3))} :
    ¬ BLRowCert.Available (coord A.F₀ x) Subtype.val hz := by
  classical
  rintro ⟨b,B,hB⟩
  obtain ⟨η,hη,hs⟩ :=
    select_grid A.rows.1 A.large A.stable A.hv A.hInt (Subtype.val : ↥A.s → Fin 3)
  let θ := η / 2
  have ht : 0 < θ := half_pos hη
  obtain ⟨ε,hε,hcost⟩ := choose_rate ht (∑ i, BLArith.H M (B i : K l))
  obtain ⟨q,c,hq,hc,f,hf,cert⟩ := hB ε hε
  obtain ⟨U,W,hu,hw,he⟩ := represent x f hf
  have good (u : MvPolynomial (Fin 3) A.F₀) (h : aeval x u ≠ 0) :
      map (algebraMap A.F₀ (K l)) u ∉ ideal l A.T := by
    intro h'
    have hr := mem_vanishingIdeal_iff.mp h' x hx
    change eval x (map (algebraMap A.F₀ (K l)) u) = 0 at hr
    rw [eval_map] at hr
    exact h hr
  obtain ⟨p,a,T,g⟩ := hs θ ht (half_lt_self hη) A.F₀ A.le U W (good U hu) (good W hw)
  let F := g.baseField A.F₀
  have hle : A.F₀ ≤ F := g.le_baseField _
  have hF : F ≤ BLHeight.growthField A.rows.1 := g.baseField_le A.rows.1 A.le
  have hfg : F.FG := g.baseField_fg A.fg
  let : Countable ↥F := g.baseField_countable A.fg
  obtain ⟨s,h₀⟩ := finite_basis hfg
  let π₀ : F := ⟨_,g.prime_in_base A.F₀⟩
  let a₀ := fun i => (⟨_, g.residue_in_base A.F₀ i⟩ : F)
  obtain ⟨k,hk⟩ := BLJacBudget.many_rows ht (hcost _ _ hq hc)
    (B := 2 * ∑ i : ↥s, BLArith.H M (i.val : K l))
  obtain ⟨y,hy,hi,hy'⟩ := A.sample (Fin k) hle g.subset g.large
  obtain ⟨T'⟩ := BLRowsFrame.build (j:=Subtype.val) (x:=y) hfg hle h₀ hi
    (fun r => (hy' r).2.2)
  have h := BLGridBudget.budget ar iso A.rows.1 g hle hF h₀ π₀ a₀ rfl
    (fun _ => rfl) hl hy (fun i => (hy' i).2.1) T' he hq cert
  rw [Fintype.card_fin] at h
  have hp : 0 < Fintype.card ↥A.s := by
    rw [Fintype.card_coe]
    rcases A.card with e|e <;> omega
  exact (not_lt_of_ge h) (hk _ hp)

theorem witness (ar : ArithmeticLimitTheorem) (iso : DlogIsometry)
    (A : Data P d l M n S) :
    ∃ x : Fin 3 → K l, x ∈ points l A.T ∧
      ∃ hz : IsTranscendenceBasis A.F₀
        (coord A.F₀ x ∘ (Subtype.val : ↥A.s → Fin 3)),
        ¬ BLRowCert.Available (coord A.F₀ x) Subtype.val hz := by
  let : Countable ↥A.F₀ := A.countable
  obtain ⟨x,hx,_,hl⟩ := A.sample Unit (le_refl A.F₀)
    (Eventually.of_forall fun _ => Finset.Subset.refl _) A.large
  have hi := Law.independent A.dense (hl ()).2.1
  have hz := BLRowPlace.basis (j:=(Subtype.val : ↥A.s → Fin 3)) hi (hl ()).2.2
  exact ⟨x (),hx (),hz,no_certificate ar iso A (hx ()) (hl ()).2.1⟩

end
end BLGridEnd
end
