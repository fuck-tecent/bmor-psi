import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part016

namespace Erdos322Aux
abbrev rootZpowMul := @zpow_mul
abbrev rootZpowNeg := @zpow_neg
end Erdos322Aux


open IntermediateField
open Matrix

namespace Port322
section Source181
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}
namespace FinPlace
variable (v : FinPlace K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def valToReal : ℤᵐ⁰ → ℝ :=
  fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z : ℝ≥0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z := NNReal.coe_nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma valToReal_strictMono : StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma toNNReal_exp {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp), NNReal.coe_zpow]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma valToReal_zero : v.valToReal 0 = 0 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma valToReal_one : v.valToReal 1 = 1 := by simp [valToReal]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma valToReal_exp (n : ℤ) : v.valToReal (exp n) = v.step ^ n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_eq_val (x : K) : v.abv x = v.valToReal (v.valuation K x) := by
  apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
  rw [abv_pow_deg, mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz : z = 0
  · simp [hz, valToReal_zero, zero_pow v.deg_pos.ne']
  rw [← exp_log hz, toNNReal_exp, valToReal_exp, ← zpow_natCast, ← Erdos322Aux.rootZpowMul, mul_comm,
    Erdos322Aux.rootZpowMul, zpow_natCast, step_pow_deg, NNReal.coe_natCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_eq_step {x : K} (hx : x ≠ 0) :
    v.abv x = v.step ^ log (v.valuation K x) := by
  rw [abv_eq_val, ← valToReal_exp, exp_log (by simpa)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_eq_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_le_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.le_iff_le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_abv_eq_step_zpow (n : ℤ) : ∃ x, v.abv x = v.step ^ n := by
  simp_rw [abv_eq_step_zpow_iff]
  exact v.valuation_surjective K _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_le_iff (x y : K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [abv_eq_val, abv_eq_val, v.valToReal_strictMono.le_iff_le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_le_one_iff (x : K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using v.abv_le_iff x 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_eq_one_iff (x : 𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff, not_lt, (v.abv_le_one x).ge_iff_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_pow_iff (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.abv (x:K) ≤ v.step ^ (-(n:ℤ)) := by
  rw [abv_le_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma valuation_resPrime :
    v.valuation K v.resPrime.val = exp (-(v.e : ℤ)) := by
  have hp := v.resPrime.property.ne_zero
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa
  rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp), he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [abv_eq_val, valuation_resPrime, valToReal_exp, Erdos322Aux.rootZpowNeg, zpow_natCast, step_pow_e]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isNontrivial : v.abv.IsNontrivial :=
  ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩
end FinPlace
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_le_one_of_isIntegral {R : Type*} [CommRing R] [Nontrivial R]
    {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  let u : Valuation R ℝ≥0 :=
    { toFun := fun x => ⟨w x, w.nonneg x⟩
      map_zero' := Subtype.ext (map_zero w)
      map_one' := Subtype.ext (map_one w)
      map_mul' := fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max' := fun x y => by
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
        · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top
namespace FinPlace
variable (v : FinPlace K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isEquiv_iff {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) :
    v.abv.IsEquiv w ↔ ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff, ?_⟩
  intro h
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
  intro x hx
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb : b.val ∉ v.asIdeal := b.property
  have ha : a ∈ v.asIdeal := by
    rw [← abv_lt_one_iff, ← e, map_mul, (v.abv_eq_one_iff _).mpr hb, mul_one]
    exact hx
  have bw : w (b.val:K) = 1 :=
    (abv_le_one_of_isIntegral hw b.val.property).antisymm
      (not_lt.mp ((h _).not.mp hb))
  have aw := (h _).mp ha
  rw [← e, map_mul, bw, mul_one] at aw
  exact aw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eq_of_equiv {v v' : FinPlace K} (h : v.abv.IsEquiv v'.abv) : v = v' := by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_injective : Function.Injective (abv (K := K)) := fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_equiv {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) (hn : w.IsNontrivial) :
    ∃ v : FinPlace K, v.abv.IsEquiv w := by
  have hle (x : 𝓞 K) := abv_le_one_of_isIntegral hw x.property
  let I : Ideal (𝓞 K) :=
    { carrier := {x | w x < 1}
      zero_mem' := by simp
      , add_mem' := by
        intro x y hx hy
        change w _ < 1
        exact (hw x y).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro a x hx
        change w (↑a * ↑x) < 1
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.nonneg _) (hle a)).trans_lt hx }
  have prime : I.IsPrime := by
    constructor
    · exact ((Ideal.eq_top_iff_one I).not).mpr (show ¬w ((1:𝓞 K) : K) < 1 by simp)
    · intro x y h
      change w (↑x * ↑y) < 1 at h
      rw [map_mul] at h
      by_contra! e
      exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp e.1) (not_lt.mp e.2))
  have bot : I ≠ ⊥ := by
    intro he
    have aux (x : 𝓞 K) (hx : x ≠ 0) : w x = 1 := by
      refine (hle x).antisymm (not_lt.mp ?_)
      change x ∉ I
      rwa [he, Ideal.mem_bot]
    obtain ⟨z, hz, wz⟩ := hn
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
    rw [map_div₀, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      aux, aux, div_one] at wz
    · exact wz rfl
    · rintro rfl; simp at hz
    · rintro rfl; simp at hz
  let v : FinPlace K := ⟨I, prime, bot⟩
  exact ⟨v, (v.isEquiv_iff hw).mpr fun _ => Iff.rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_eq_of_equiv {w : AbsoluteValue K ℝ} (h : v.abv.IsEquiv w)
    (hp : w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹) : v.abv = w := by
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1 := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [Real.rpow_one]
    exact (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  ext x
  simpa using congrFun e x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_comap (f : K →+* L) (w : FinPlace L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  let u := w.abv.comp f.injective
  have hu : IsNonarchimedean u := by
    intro x y
    change w.abv (f (x+y)) ≤ _
    rw [map_add]
    exact w.isNonarchimedean ..
  have e : (w.comap f).abv = u := by
    apply abv_eq_of_equiv
    · rw [isEquiv_iff _ hu]
      intro y
      rw [mem_comap_asIdeal, ← abv_lt_one_iff]
      rfl
    · rw [resPrime_comap]
      change w.abv (f _) = _
      rw [map_natCast, abv_resPrime]
  rw [e]
  rfl
end FinPlace
namespace PPlace
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_p (v : PPlace K p) : v.val.abv p = (p : ℝ)⁻¹ := by
  simpa only [v.property] using v.val.abv_resPrime
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_comap (f : K →+* L) (w : PPlace L p) (x : K) :
    (w.comap f).val.abv x = w.val.abv (f x) :=
  FinPlace.abv_comap ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) :
    ∃ v : PPlace K p, v.val.abv = w := by
  have hl : w p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  obtain ⟨v, hv⟩ := FinPlace.exists_equiv hw ⟨p, by exact_mod_cast h.ne_zero, hl.ne⟩
  have e : v.resPrime.val = p := by
    rw [← v.prime_mem_iff p h, ← FinPlace.abv_lt_one_iff, hv.lt_one_iff]
    simpa
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv hv (by rwa [e])⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_injective :
    Function.Injective (fun v : PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective
end PPlace
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma FinPlace.rat_resPrime_injective : Function.Injective (resPrime (K := ℚ)) := by
  intro v w h
  apply HeightOneSpectrum.ext
  refine Ideal.ext fun x => ?_
  let n := Rat.ringOfIntegersEquiv x
  have e : x = (n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_intCast]; rfl)
  rw [e, intCast_mem, intCast_mem, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma PPlace.ratSubsingleton : Subsingleton (PPlace ℚ p) :=
  ⟨fun v w => Subtype.ext (FinPlace.rat_resPrime_injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩
namespace Place
variable (v : Place K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_comap (f : K →+* L) (w : Place L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  cases w with
  | inf _ => rfl
  | fin _ => exact FinPlace.abv_comap ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isNontrivial : v.abv.IsNontrivial := by
  obtain ⟨x, hx⟩ := v.exists_one_lt_abv
  exact ⟨x, v.abv.pos_iff.mp (zero_lt_one.trans hx), hx.ne'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma not_isEquiv_fin_inf (w : FinPlace K) (z : InfinitePlace K) :
    ¬w.abv.IsEquiv z.val := by
  intro h
  have hp : z w.resPrime.val < 1 := h.lt_one_iff.mp w.abv_resPrime_lt_one
  rw [InfinitePlace.map_natCast] at hp
  exact hp.not_ge (by exact_mod_cast w.resPrime.property.one_lt.le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isEquiv_iff_eq (w : Place K) : v.abv.IsEquiv w.abv ↔ v = w := by
  refine ⟨fun h => ?_, by rintro rfl; exact AbsoluteValue.IsEquiv.rfl⟩
  cases v <;> cases w
  · exact congrArg inf (InfinitePlace.eq_iff_isEquiv.mpr h)
  · exact False.elim (not_isEquiv_fin_inf _ _ h.symm)
  · exact False.elim (not_isEquiv_fin_inf _ _ h)
  · exact congrArg fin (FinPlace.eq_of_equiv h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_injective : Function.Injective (abv (K := K)) :=
  fun v w h => (v.isEquiv_iff_eq w).mp (h ▸ AbsoluteValue.IsEquiv.rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ext {v w : Place K} (h : ∀ x, v.abv x = w.abv x) : v = w :=
  abv_injective (AbsoluteValue.ext h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_id : v.comap (RingHom.id K) = v :=
  ext (by simp [abv_comap])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_comp {M : Type*} [Field M] [NumberField M]
    (f : L →+* K) (g : M →+* L) : v.comap (f.comp g) = (v.comap f).comap g :=
  ext (by simp [abv_comap])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rat_base_injective : Function.Injective (base (K := ℚ)) := by
  intro v w h
  cases v <;> cases w <;> simp [base] at h
  · exact congrArg inf (Subsingleton.elim ..)
  · exact congrArg fin (FinPlace.rat_resPrime_injective h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  apply (Set.finite_range (inf (K := K))).subset
  intro v h
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eventually_not_isInf : ∀ᶠ v : Place K in cofinite, ¬v.IsInf := by
  simpa [eventually_cofinite] using finite_isInf (K := K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ w in cofinite, P (fin w) := by
  rw [eventually_cofinite, eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj), fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_, hv, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eventually_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  rw [eventually_iff_fin]
  have h : ∀ᶠ w : FinPlace K in cofinite, w.mathlib x = 1 := by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx : {w : FinitePlace K | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin, w.abv_pow_deg, one_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eventually_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eventually_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hasFiniteSupport_log (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)
end Place
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma FinPlace.abv_lt_step_iff (v : FinPlace K) (x : K) :
    v.abv x < v.step ↔ v.abv x ≤ 1 := by
  refine ⟨?_, fun h => h.trans_lt v.one_lt_step⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [v.abv_eq_step hx]
  generalize log (v.valuation K x) = n
  intro h
  rw [← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step]
  exact Int.le_of_lt_add_one ((zpow_lt_zpow_iff_right₀ v.one_lt_step).mp (by simpa using h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma FinPlace.finite_resPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    {v : FinPlace K | v.resPrime.val = p}.Finite := by
  by_cases h : p.Prime
  · have hf := Place.eventually_iff_fin.mp
      (Place.eventually_one (x := (p : K)) (by exact_mod_cast h.ne_zero))
    apply (Filter.eventually_cofinite.mp hf).subset
    rintro v rfl
    exact v.abv_resPrime_lt_one.ne
  · apply Set.finite_empty.subset
    rintro v rfl
    exact (h v.resPrime.property).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PPlace.enum : Fintype (PPlace K p) :=
  (FinPlace.finite_resPrime K p).fintype
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Place.finite_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    {v : Place K | v.base = b}.Finite := by
  cases b with
  | none => exact finite_isInf
  | some p =>
    apply ((FinPlace.finite_resPrime K p.val).image fin).subset
    rintro (_ | w) h
    · cases h
    · exact ⟨w, congrArg Subtype.val (Option.some.inj h), rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Place.baseFiberFinite (b : Option Nat.Primes) : Finite {v : Place K // v.base = b} :=
  (Place.finite_base K b).to_subtype
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Place.finite_comap (f : K →+* L) (v : Place K) :
    {w : Place L | w.comap f = v}.Finite := by
  apply (finite_base L v.base).subset
  rintro w rfl
  exact (w.base_comap f).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Place.countable : Countable (Place K) :=
  let _finite := Place.baseFiberFinite (K := K)
  Countable.of_equiv _ (Equiv.sigmaFiberEquiv Place.base)
end OAI.NumberTheory.Transcendence.Arith
end
end
end Source181
section Source182
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
universe uK uL
variable {K : Type uK} {L : Type uL} [Field K] [NumberField K] [Field L] [NumberField L]
namespace PPlace
variable (p : ℕ) [Fact p.Prime]
variable {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_place (σ : K →+* F) :
    ∃ v : PPlace K p, v.val.abv = NumberField.place σ := by
  refine exists_abv_eq ?_ Fact.out ?_
  · intro x y
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  · change ‖σ p‖ = _
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ofHom (σ : K →+* F) : PPlace K p :=
  (exists_place p σ).choose
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_ofHom (σ : K →+* F) (x) :
    (ofHom p σ).val.abv x = ‖σ x‖ := by
  change _ = NumberField.place σ x
  rw [ofHom, (exists_place p σ).choose_spec]
variable {p}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ofHom_eq_iff (σ : K →+* F) (v : PPlace K p) :
    ofHom p σ = v ↔ ∀ x, ‖σ x‖ = v.val.abv x := by
  refine ⟨?_, fun h => abv_injective (AbsoluteValue.ext (by simpa only [abv_ofHom] using h))⟩
  rintro rfl
  simp [abv_ofHom]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_ofHom (σ : L →+* F) (f : K →+* L) :
    (ofHom p σ).comap f = ofHom p (σ.comp f) :=
  ((ofHom_eq_iff _ _).mpr (by simp [abv_comap, abv_ofHom])).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hasPlace : Nonempty (PPlace K p) := ⟨ofEmb (Classical.arbitrary _)⟩
variable (v : PPlace K p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_ratCast (x : ℚ) : v.val.abv x = ‖(x : ℚ_[p])‖ := by
  let _ss := @ratSubsingleton
  have h : v.comap (Rat.castHom K) = ofHom p (Rat.castHom ℚ_[p]) := Subsingleton.elim ..
  simpa [abv_comap] using ((ofHom_eq_iff _ _).mp h.symm x).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_padicMap :
    letI := @Place.completionNormedField.{uK}
    ∃ f : ℚ_[p] →+* v.place.Completion, ∀ x, ‖f x‖ = ‖x‖ := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  let _cK := @Place.completionCompleteSpace.{uK}
  let _n0 := @Place.completionNormedField.{0}
  let _a0 := @Place.completionAlgebra.{0}
  let _c0 := @Place.completionCompleteSpace.{0}
  let w := v.comap (Rat.castHom K)
  let f := Rat.castHom ℚ_[p]
  let g := (algebraMap K v.place.Completion).comp (Rat.castHom K)
  have hf (x : ℚ) : ‖f x‖ = w.place.abv x := (v.abv_ratCast x).symm.trans
    (v.abv_comap (Rat.castHom K) x).symm
  have hg (x : ℚ) : ‖g x‖ = w.place.abv x := by simp only [w, g, RingHom.comp_apply,
    Place.norm_algebraMap, abv_place, abv_comap]
  have surj : Function.Surjective (w.place.extend f hf) := by
    intro x
    apply (w.place.extend_isometry f hf).isClosedEmbedding.isClosed_range.closure_subset
    apply closure_mono _ (Padic.denseRange_ratCast p x)
    rintro _ ⟨q, rfl⟩
    exact ⟨_, w.place.extend_apply f hf q⟩
  let e := RingEquiv.ofBijective _ ⟨(w.place.extend f hf).injective, surj⟩
  refine ⟨(w.place.extend g hg).comp e.symm.toRingHom, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  change ‖w.place.extend g hg (e.symm (e y))‖ = _
  rw [RingEquiv.symm_apply_apply, Place.norm_extend]
  exact (w.place.norm_extend f hf y).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev completionNormedAlgebra :
    letI := @Place.completionNormedField.{uK}; NormedAlgebra ℚ_[p] v.place.Completion :=
  letI := @Place.completionNormedField.{uK}
  { toAlgebra := v.exists_padicMap.choose.toAlgebra
    norm_smul_le x y := by
      change ‖v.exists_padicMap.choose x * y‖ ≤ _
      rw [norm_mul, v.exists_padicMap.choose_spec]
  }
variable (p) in
open IntermediateField in
omit [IsUltrametricDist F] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_intermediate (σ : K →+* F) :
    ∃ E : IntermediateField ℚ_[p] F, FiniteDimensional ℚ_[p] E ∧ ∀ x, σ x ∈ E := by
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have h : IsIntegral ℚ_[p] (σ α) :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) α).map σ.toRatAlgHom).tower_top
  let E := ℚ_[p]⟮σ α⟯
  refine ⟨E, adjoin.finiteDimensional h, fun x => ?_⟩
  have he : ⊤ ≤ (E.restrictScalars ℚ).comap σ.toRatAlgHom := by
    rw [← hα, adjoin_le_iff, Set.singleton_subset_iff]
    exact mem_adjoin_simple_self _ _
  exact he (show x ∈ (⊤ : IntermediateField ℚ K) from mem_top)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma completionFinite : letI := @Place.completionNormedField.{uK}; letI := @PPlace.completionNormedAlgebra.{uK}; FiniteDimensional ℚ_[p] v.place.Completion := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  let _pK := @PPlace.completionNormedAlgebra.{uK}
  obtain ⟨E, fd, h⟩ := exists_intermediate p (algebraMap K v.place.Completion)
  let ι := E.val.toLinearMap
  apply FiniteDimensional.of_surjective ι
  intro x
  refine v.place.denseRange_algebraMap.induction_on (p := fun x => x ∈ ι.range) x ?_ ?_
  · exact ι.range.closed_of_finiteDimensional
  · intro y
    exact ⟨⟨_, h y⟩, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma proper : letI := @Place.completionNormedField.{uK}; ProperSpace v.place.Completion :=
  letI := @Place.completionNormedField.{uK}
  letI := @PPlace.completionNormedAlgebra.{uK}
  letI := @PPlace.completionFinite.{uK}
  FiniteDimensional.proper ℚ_[p] _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_algHom (τ : letI := @Place.completionNormedField.{uK}; letI := @PPlace.completionNormedAlgebra.{uK}; v.place.Completion →ₐ[ℚ_[p]] F) : letI := @Place.completionNormedField.{uK}; Continuous τ :=
  letI := @Place.completionNormedField.{uK}
  letI := @PPlace.completionNormedAlgebra.{uK}
  letI := @PPlace.completionFinite.{uK}
  τ.toLinearMap.continuous_of_finiteDimensional
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_extension (σ : K →+* F) (h : ofHom p σ = v) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    letI := @PPlace.completionNormedAlgebra.{uK}
    ∃ τ : v.place.Completion →ₐ[ℚ_[p]] F, ∀ x, τ (algebraMap K _ x) = σ x := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  let _pK := @PPlace.completionNormedAlgebra.{uK}
  let _zK := @Place.completionCharZero.{uK}
  obtain ⟨E, fd, hE⟩ := exists_intermediate p σ
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] _
  let f := σ.codRestrict E hE
  have hf (x) : ‖f x‖ = v.place.abv x := ((ofHom_eq_iff σ v).mp h x)
  let g := E.val.toRingHom.comp (v.place.extend f hf)
  have hg : Continuous g :=
    continuous_subtype_val.comp (v.place.extend_isometry f hf).continuous
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  have comm (r : ℚ_[p]) : g (algebraMap ℚ_[p] _ r) = algebraMap ℚ_[p] F r := by
    refine (Padic.denseRange_ratCast p).induction_on r ?_ ?_
    · exact isClosed_eq (hg.comp (continuous_algebraMap ..)) (continuous_algebraMap ..)
    · intro q
      simp
  refine ⟨{ g with commutes' := comm }, fun x => ?_⟩
  exact congrArg Subtype.val (v.place.extend_apply f hf x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ofHom_restrict (τ : letI := @Place.completionNormedField.{uK}; letI := @PPlace.completionNormedAlgebra.{uK}; v.place.Completion →ₐ[ℚ_[p]] F) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    letI := @PPlace.completionNormedAlgebra.{uK}
    ofHom p (τ.toRingHom.comp (algebraMap K _)) = v := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  let _pK := @PPlace.completionNormedAlgebra.{uK}
  symm
  apply Subtype.ext
  apply FinPlace.eq_of_equiv
  apply AbsoluteValue.isEquiv_of_lt_one_imp v.val.isNontrivial
  intro x hx
  have hy : ‖algebraMap K v.place.Completion x‖ < 1 := by simpa [Place.norm_algebraMap, abv_place] using hx
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hy
  rw [abv_ofHom, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa [Function.comp_def] using ((v.continuous_algHom τ).tendsto 0).comp hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_algHom (τ : letI := @Place.completionNormedField.{uK}; letI := @PPlace.completionNormedAlgebra.{uK}; v.place.Completion →ₐ[ℚ_[p]] F) (y) : letI := @Place.completionNormedField.{uK}; ‖τ y‖ = ‖y‖ := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  let _pK := @PPlace.completionNormedAlgebra.{uK}
  refine v.place.denseRange_algebraMap.induction_on y ?_ ?_
  · exact isClosed_eq (v.continuous_algHom τ).norm continuous_norm
  · intro x
    rw [Place.norm_algebraMap]
    exact (ofHom_eq_iff _ _).mp (v.ofHom_restrict τ) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma algHom_ext {τ₁ τ₂ : letI := @Place.completionNormedField.{uK}; letI := @PPlace.completionNormedAlgebra.{uK}; v.place.Completion →ₐ[ℚ_[p]] F}
    (h : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; ∀ x : K, τ₁ (algebraMap K _ x) = τ₂ (algebraMap K _ x)) :
    τ₁ = τ₂ :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionAlgebra.{uK}
  letI := @PPlace.completionNormedAlgebra.{uK}
  DFunLike.coe_injective <| v.place.denseRange_algebraMap.equalizer
    (v.continuous_algHom _) (v.continuous_algHom _) (funext h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def extension (σ : K →+* F) (h : ofHom p σ = v) :
    letI := @Place.completionNormedField.{uK}
    letI := @PPlace.completionNormedAlgebra.{uK}
    v.place.Completion →ₐ[ℚ_[p]] F :=
  letI := @Place.completionNormedField.{uK}
  letI := @PPlace.completionNormedAlgebra.{uK}
  (v.exists_extension σ h).choose
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma extension_apply (σ : K →+* F) (h : ofHom p σ = v) (x) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    letI := @PPlace.completionNormedAlgebra.{uK}
    v.extension σ h (algebraMap K _ x) = σ x :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionAlgebra.{uK}
  letI := @PPlace.completionNormedAlgebra.{uK}
  (v.exists_extension σ h).choose_spec x
variable (F) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def extensionEquiv :
    letI := @Place.completionNormedField.{uK}
    letI := @PPlace.completionNormedAlgebra.{uK}
    {σ : K →+* F // ofHom p σ = v} ≃ (v.place.Completion →ₐ[ℚ_[p]] F) :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionAlgebra.{uK}
  letI := @PPlace.completionNormedAlgebra.{uK}
  { toFun σ := v.extension σ.val σ.property
    invFun τ := ⟨_, v.ofHom_restrict τ⟩
    left_inv _ := Subtype.ext (RingHom.ext (v.extension_apply _ _))
    right_inv _ := v.algHom_ext (v.extension_apply _ _) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def embedding : K →+* PadicAlgCl p :=
  letI := @Place.completionNormedField.{uK}
  letI := @PPlace.completionNormedAlgebra.{uK}
  letI := @PPlace.completionFinite.{uK}
  ((v.extensionEquiv _).symm IsAlgClosed.lift).val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ofHom_embedding : ofHom p v.embedding = v :=
  letI := @Place.completionNormedField.{uK}
  letI := @PPlace.completionNormedAlgebra.{uK}
  letI := @PPlace.completionFinite.{uK}
  ((v.extensionEquiv _).symm IsAlgClosed.lift).property
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ofEmb_embedding : ofEmb v.embedding = v := v.ofHom_embedding
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.val.abv x :=
  (ofHom_eq_iff _ _).mp v.ofHom_embedding x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ofHom_postcomp {F' : Type*} [NormedField F'] [NormedAlgebra ℚ_[p] F']
    [IsUltrametricDist F'] (σ : K →+* F) (f : F →ₐ[ℚ_[p]] F') :
    ofHom p (f.toRingHom.comp σ) = ofHom p σ := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  let _pK := @PPlace.completionNormedAlgebra.{uK}
  let u := ofHom p σ
  let τ := f.comp (u.extension σ rfl)
  have : f.toRingHom.comp σ = τ.toRingHom.comp (algebraMap K _) := by
    ext x
    change f (σ x) = f (u.extension σ _ _)
    rw [extension_apply]
  rw [this]
  exact u.ofHom_restrict τ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ofHom_eq_iff_exists_aut [Normal ℚ_[p] F] (σ τ : K →+* F) :
    ofHom p σ = ofHom p τ ↔ ∃ g : Gal(F/ℚ_[p]), ∀ x, g (σ x) = τ x := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  let _pK := @PPlace.completionNormedAlgebra.{uK}
  let _fK := @PPlace.completionFinite.{uK}
  refine ⟨fun h => ?_, ?_⟩
  · let u := ofHom p τ
    let a := u.extension σ h
    let b := u.extension τ rfl
    let : Algebra u.place.Completion F := a.toRingHom.toAlgebra
    let : IsScalarTower ℚ_[p] u.place.Completion F :=
      IsScalarTower.of_algebraMap_eq (fun x => (a.commutes x).symm)
    let f := b.liftNormal F
    refine ⟨AlgEquiv.ofBijective f (AlgHom.normal_bijective _ _ _ _), fun x => ?_⟩
    have e := b.liftNormal_commutes F (algebraMap K _ x)
    change f (a _) = b _ at e
    rw [show a _ = σ x from u.extension_apply .., show b _ = τ x from u.extension_apply ..] at e
    exact e
  · rintro ⟨g,h⟩
    rw [show τ = g.toAlgHom.toRingHom.comp σ from (RingHom.ext h).symm,
      ofHom_postcomp]
end PPlace
namespace FinPlace
open scoped nonZeroDivisors
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_common_principal_pow (K : Type*) [Field K] [NumberField K] :
    ∃ n : ℕ, 0 < n ∧ ∀ w : FinPlace K, ∃ x : 𝓞 K, Ideal.span {x} = w.asIdeal ^ n := by
  let : Fintype (ClassGroup (𝓞 K)) :=
    ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
  let n := Fintype.card (ClassGroup (𝓞 K))
  refine ⟨n, Fintype.card_pos, fun w => ?_⟩
  let I : (Ideal (𝓞 K))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have : Submodule.IsPrincipal (w.asIdeal ^ n) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
    change ClassGroup.mk0 (I ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,h⟩ := Submodule.IsPrincipal.principal (w.asIdeal ^ n)
  exact ⟨x,h.symm⟩
open IsDedekindDomain
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_of_span_eq_pow (v : FinPlace K) {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) :
    v.abv x = (v.step ^ n)⁻¹ := by
  have hx : x ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
  rw [← zpow_natCast, ← Erdos322Aux.rootZpowNeg, abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx,
    h, multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_of_span_eq_pow_ne {v w : FinPlace K} {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) (hw : w ≠ v) :
    w.abv x = 1 := by
  rw [abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, h]
  exact fun hle => hw.symm (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))
end FinPlace
namespace PPlace
variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma card_fiber (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card {σ : K →+* F // ofHom p σ = v} = v.val.deg := by
  have : CharZero F :=
    (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨x, hx⟩ := h v.val
  have hp : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
  have hq : ‖(v.val.asIdeal.absNorm : F)‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, hp, inv_pow]
  have hz (z : ℤ) : ‖(z : F)‖ = ‖(z.natAbs : F)‖ := by
    rcases Int.natAbs_eq z with h | h
    · exact congrArg norm (by conv => lhs; rw [h, Int.cast_natCast])
    · calc ‖(z : F)‖ = ‖-(z.natAbs : F)‖ := congrArg norm (by
              conv => lhs; rw [h, Int.cast_neg, Int.cast_natCast])
           _ = _ := norm_neg _
  rw [Nat.card_eq_fintype_card]
  refine (pow_right_strictAnti₀ (a := v.val.abv x) ?_ ?_).injective ?_
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_pos.mpr (pow_pos v.val.step_pos n)
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.one_lt_step hn.ne')
  calc
    _ = ∏ _ : {σ : K →+* F // ofHom p σ = v}, v.val.abv x := by simp
    _ = ∏ σ : K →+* F, ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ = v)]
      have h1 (σ : {σ : K →+* F // ofHom p σ = v}) : ‖σ.val x‖ = v.val.abv x :=
        (ofHom_eq_iff _ _).mp σ.property x
      have h2 (σ : {σ : K →+* F // ¬ofHom p σ = v}) : ‖σ.val x‖ = 1 := by
        rw [← abv_ofHom p]
        exact FinPlace.abv_of_span_eq_pow_ne hx fun h => σ.property (Subtype.ext h)
      simp_rw [h1, h2, Finset.prod_const_one, mul_one]
    _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, hz, ← Ideal.absNorm_span_singleton, hx, map_pow,
        Nat.cast_pow, norm_pow, hq, v.val.abv_of_span_eq_pow hx, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finrank : letI := @Place.completionNormedField.{uK}; letI := @PPlace.completionNormedAlgebra.{uK}; Module.finrank ℚ_[p] v.place.Completion = v.val.deg := by
  let _nK := @Place.completionNormedField.{uK}
  let _pK := @PPlace.completionNormedAlgebra.{uK}
  let _fK := @PPlace.completionFinite.{uK}
  rw [← v.card_fiber (PadicAlgCl p), Nat.card_congr (v.extensionEquiv _),
    Nat.card_eq_fintype_card, AlgHom.card]
end PPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end Source182
section Source183
section
noncomputable section
open NumberField
open scoped Classical BigOperators
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finprod_split {M : Type*} [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w : InfinitePlace K, f (inf w)) * ∏ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f, ← he, finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finsum_split {M : Type*} [AddCommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteSupport f) :
    ∑ᶠ v, f v = (∑ w : InfinitePlace K, f (inf w)) + ∑ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finsum_mem_univ f, ← he, finsum_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finsum_mem_range inf_injective, finsum_mem_range fin_injective,
    finsum_eq_sum_of_fintype]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finprod_abv_pow_deg {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, v.abv x ^ v.deg = 1 := by
  have h : Function.HasFiniteMulSupport (fun v : Place K => v.abv x ^ v.deg) := by
    refine (hasFiniteMulSupport hx).subset ?_
    exact fun v hv (e : v.abv x = 1) => hv (by change v.abv x ^ _ = _; rw [e, one_pow])
  have hf : (∏ᶠ v : FinPlace K, v.mathlib x) = ∏ᶠ v : FinitePlace K, v x :=
    finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x)
  rw [finprod_split h]
  simp_rw [abv_fin, deg_fin, FinPlace.abv_pow_deg]
  rw [hf]
  exact prod_abs_eq_one hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma product_formula (x : K) :
    ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one, Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight, Real.log_pow]
          ring
    _ = 0 := by rw [h, zero_mul]
end Place
open Function
section
variable {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
variable (p : α → β) {f : α → M}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finsum_fiber (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hasFiniteSupport_fiber (hf : HasFiniteSupport f) :
    HasFiniteSupport fun b => ∑ᶠ a, if p a = b then f a else 0 := by
  refine (hf.image p).subset ?_
  intro b h
  by_contra! hb
  apply h
  refine finsum_eq_zero_of_forall_eq_zero ?_
  intro a
  split
  · exact not_not.mp fun h0 => hb ⟨a,h0,by assumption⟩
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hasSum_finsum [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ a, f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hasSum_fiber [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum (fun b => ∑ᶠ a, if p a = b then f a else 0) (∑ᶠ a, f a) := by
  rw [← finsum_fiber p hf]
  exact hasSum_finsum (hasFiniteSupport_fiber p hf)
end
namespace Emb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def place (e : Emb K) : Place K :=
  let _pf := @primes_fact
  match e with
  | ⟨none, σ⟩ => .inf (.mk σ)
  | ⟨some _, σ⟩ => (PPlace.ofEmb σ).place
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma place_none (σ : K →+* ℂ) : place ⟨none, σ⟩ = .inf (.mk σ) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma place_some (p : Nat.Primes) (σ : letI := @primes_fact; K →+* PadicAlgCl p.val) :
    letI := @primes_fact; place ⟨some p, σ⟩ = (PPlace.ofEmb σ).place := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma base_place (σ : Emb K) : σ.place.base = σ.base := by
  let _PK := @primes_fact
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact congrArg some (Subtype.ext (PPlace.ofEmb σ).property)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma place_abv (σ : Emb K) : σ.place.abv = σ.abv := by
  let _PK := @primes_fact
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact AbsoluteValue.ext (PPlace.abv_ofHom p.val σ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma place_comap (f : K →+* L) (σ : Emb L) :
    (σ.comap f).place = σ.place.comap f :=
  Place.ext (by simp [place_abv, Place.abv_comap, Emb.abv_comap])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma card_place_fiber (v : Place K) :
    letI := @closureAt.nf
    Nat.card {σ : K →+* closureAt v.base // place ⟨v.base,σ⟩ = v} = v.deg := by
  let _HK := @closureAt.nf
  let _PK := @primes_fact
  cases v with
  | inf w =>
    have h : Nat.card {σ : K →+* ℂ // InfinitePlace.mk σ = w} = w.mult := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u : PPlace K w.resPrime.val := ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma place_surjective : Surjective (place (K := K)) := by
  let _HK := @closureAt.nf
  intro v
  have h := card_place_fiber v
  have : 0 < _ := h.symm ▸ v.deg_pos
  obtain ⟨σ⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨_, σ.property⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expect_place (b : Option Nat.Primes) (f : Place K → ℝ) :
    letI := @closureAt.nf
    letI := @closureAt.cz
    letI := @closureAt.ac
    (𝔼 σ : K →+* closureAt b, f (place ⟨b,σ⟩)) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 := by
  let _HK := @closureAt.nf
  let _CK := @closureAt.cz
  let _AK := @closureAt.ac
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (fun σ => place ⟨b,σ⟩), finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h := card_place_fiber v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, nsmul_eq_mul,
      Place.weight]
    · ring
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
  · rename_i h
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans
      (base_place _))).elim
variable {E : Type*} [Field E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma light_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ : Emb E => f (σ.comap i).place := by
  have h : HasFiniteSupport fun v => |f v| :=
    hf.subset fun v hv h0 => hv (by simp [h0])
  refine ⟨_, (hasSum_fiber Place.base h).summable, fun σ => ?_⟩
  refine le_trans ?_ (single_le_finsum (σ.comap i).place ?_ ?_)
  · simp [base_place, base_comap]
  · exact hf.subset fun v hv h0 => hv (by simp [h0])
  · intro v
    split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma light_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ => f σ.place :=
  light_comp_place (RingHom.id K) f hf
variable [CharZero E] [Algebra.IsAlgebraic ℚ E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma contribution_comp_place (i : K →+* E) (f : Place K → ℝ) (b) :
    contribution b (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 :=
  letI := @closureAt.nf
  letI := @closureAt.cz
  letI := @closureAt.ac
  (localMean_comp i (fun σ => f (place ⟨b,σ⟩))).trans (expect_place b f)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mean_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean E (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, v.weight * f v := by
  apply mean_eq_of_hasSum
  simp_rw [contribution_comp_place]
  exact hasSum_fiber Place.base (hf.mul_right Place.weight)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mean_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean K (fun σ => f σ.place) = ∑ᶠ v, v.weight * f v :=
  mean_comp_place (RingHom.id K) f hf
end Emb
namespace Place
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hasFiniteSupport_comap (i : K →+* L) {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun w : Place L => f (w.comap i)) :=
  hf.preimage' fun v _ => finite_comap i v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma weighted_comap (i : K →+* L) {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ w : Place L, w.weight * f (w.comap i)) = ∑ᶠ v, v.weight * f v := by
  rw [← Emb.mean_comp_place i f hf]
  simp_rw [Emb.place_comap]
  exact (Emb.mean_place _ (hasFiniteSupport_comap i hf)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_weight_comap [DecidableEq (Place K)] (i : K →+* L) (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have hf : HasFiniteSupport (fun u => if u = v then (1 : ℝ) else 0) :=
    (Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu (ite_eq_right (show u ≠ v from h))
  have hh := weighted_comap i hf
  rw [finsum_eq_single (fun v' : Place K => _) v (by intros; simp_all)] at hh
  simpa [mul_ite] using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_surjective (i : K →+* L) : Surjective (comap i) := by
  intro v
  by_contra! hv
  exact v.weight_pos.ne' (by simpa [hv] using (sum_weight_comap i v).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_weight_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  let _HK := @closureAt.nf
  let _CK := @closureAt.cz
  let _AK := @closureAt.ac
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _ : Place K => 1)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma base_surjective : Surjective (base (K := K)) := by
  intro b
  by_contra! h
  simpa [h] using sum_weight_base K b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hasFiniteSupport_base {M : Type*} [Zero M] {f : Option Nat.Primes → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun v : Place K => f v.base) :=
  hf.preimage' fun b _ => finite_base K b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma weighted_base (K : Type*) [Field K] [NumberField K]
    {f : Option Nat.Primes → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ v : Place K, v.weight * f v.base) = ∑ᶠ b, f b := by
  rw [← finsum_fiber (f := fun v : Place K => v.weight * f v.base) base
    ((hasFiniteSupport_base (K := K) hf).mul_right weight)]
  refine finsum_congr fun b => ?_
  calc _ = (∑ᶠ v : Place K, if v.base = b then v.weight else 0) * f b := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          change (if _ then v.weight * _ else _) = _
          split <;> simp_all
       _ = _ := by rw [sum_weight_base, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma weight_le_one (v : Place K) : v.weight ≤ 1 := by
  rw [← sum_weight_base K v.base]
  refine le_trans ?_ (single_le_finsum v ?_ ?_)
  · simp
  · exact (finite_base K v.base).subset fun u hu => of_not_not fun h => hu (ite_eq_right h)
  · intro u
    split
    · exact u.weight_pos.le
    · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma inv_finrank_le_weight (v : Place K) : (Module.finrank ℚ K : ℝ)⁻¹ ≤ v.weight := by
  rw [weight, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast v.deg_pos) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma deg_le_finrank (v : Place K) : v.deg ≤ Module.finrank ℚ K := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one hd).mp v.weight_le_one
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rat_deg (v : Place ℚ) : v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le_finrank) v.deg_pos
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rat_weight (v : Place ℚ) : v.weight = 1 := by simp [weight, rat_deg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_weight_inf (K : Type*) [Field K] [NumberField K] :
    (∑ v : InfinitePlace K, (inf v).weight) = 1 := by
  have hf : HasFiniteSupport (fun w : Place K => if w.base = none then w.weight else 0) :=
    (finite_base K none).subset fun w hw => of_not_not fun h => hw (ite_eq_right h)
  rw [← sum_weight_base K none, finsum_split hf]
  simp [base_inf, base_fin]
end Place
end OAI.NumberTheory.Transcendence.Arith
end
end
end Source183
end Port322
namespace Port322
section Source144
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Scene where
  g : ℝ
  t : ℝ
  gone : 1 ≤ g
  th : t ∈ Set.Icc (-1) 1
namespace Scene
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pt (x y : ℝ) : Plane := !₂[x, y]
variable (s : Scene)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def A (_s : Scene) : Plane := pt (-1) 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def L : Plane := pt 0 s.t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def M : Plane := pt 1 s.t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def T : Plane := pt (1 + s.g) 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sites : Finset Plane := {s.A, s.L, s.M, s.T}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma A_mem : s.A ∈ s.sites := by simp [sites]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma L_mem : s.L ∈ s.sites := by simp [sites]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma M_mem : s.M ∈ s.sites := by simp [sites]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma T_mem : s.T ∈ s.sites := by simp [sites]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sites_nonempty : s.sites.Nonempty := ⟨_, s.A_mem⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def L0 (_s : Scene) : Plane := pt 0 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def M0 (_s : Scene) : Plane := pt 1 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def flat : Scene := ⟨s.g, 0, s.gone, by constructor <;> norm_num⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def flip : Scene := ⟨s.g, -s.t, s.gone, by
  constructor <;> linarith only [s.th.1, s.th.2]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mid_L :
    (1 / 2 : ℝ) • s.L + (1 / 2 : ℝ) • s.flip.L = s.flat.L := by
  ext i
  fin_cases i <;> simp [L, pt, flat, flip]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mid_M :
    (1 / 2 : ℝ) • s.M + (1 / 2 : ℝ) • s.flip.M = s.flat.M := by
  ext i
  fin_cases i <;> norm_num [M, pt, flat, flip]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dist_pt (x y x' y' : ℝ) :
    dist (pt x y) (pt x' y') = Real.sqrt ((x' - x) ^ 2 + (y' - y) ^ 2) := by
  rw [dist_comm, EuclideanSpace.dist_eq]
  simp [pt, Fin.sum_univ_two, Real.dist_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dist_AT : dist s.A s.T = 2 + s.g := by
  rw [A, T, dist_pt, sub_self, pow_two (0 : ℝ), zero_mul, add_zero,
      show 1 + s.g - -1 = 2 + s.g by ring]
  exact Real.sqrt_sq (by linarith only [s.gone])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dist_LM : dist s.L s.M = 1 := by
  rw [L, M, dist_pt]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dist_AL0 : dist s.A s.L0 = 1 := by
  rw [A, L0, dist_pt]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dist_M0T : dist s.M0 s.T = s.g := by
  rw [M0, T, dist_pt]
  simp [Real.sqrt_sq (show 0 ≤ s.g from zero_le_one.trans s.gone)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dist_AL : dist s.A s.L = Real.sqrt (1 + s.t ^ 2) := by
  rw [A, L, dist_pt]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dist_MT : dist s.M s.T = Real.sqrt (s.g ^ 2 + s.t ^ 2) := by
  rw [M, T, dist_pt]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dist_AM : dist s.A s.M = Real.sqrt (4 + s.t ^ 2) := by
  rw [A, M, dist_pt]
  norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dist_flip_AL : dist s.flip.A s.flip.L = dist s.A s.L := by
  rw [dist_AL, dist_AL]
  simp [flip]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dist_flip_MT : dist s.flip.M s.flip.T = dist s.M s.T := by
  rw [dist_MT, dist_MT]
  simp [flip]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma gap {a b : ℝ} (ha : 0 < a) :
    Real.sqrt (a ^ 2 + b ^ 2) - a ∈ Set.Icc 0 (b ^ 2 / (2 * a)) := by
  constructor
  · rw [sub_nonneg]
    exact (Real.sqrt_sq ha.le).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  · refine (le_div_iff₀ (by positivity : 0 < 2 * a)).mpr ?_
    linarith only [sq_nonneg (Real.sqrt (a ^ 2 + b ^ 2) - a),
      Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma al : dist s.A s.L - 1 ∈ Set.Icc 0 (s.t ^ 2 / 2) := by
  rw [dist_AL]
  simpa using gap (b := s.t) zero_lt_one
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mt : dist s.M s.T - s.g ∈ Set.Icc 0 (s.t ^ 2 / (2 * s.g)) := by
  rw [dist_MT]
  exact gap (zero_lt_one.trans_le s.gone)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mt' : (dist s.M s.T - s.g) * s.g ≤ s.t ^ 2 / 2 := by
  have := s.mt.2
  rw [← div_div, le_div_iff₀ (zero_lt_one.trans_le s.gone)] at this
  exact this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma am : 2 + s.t ^ 2 / 5 ≤ dist s.A s.M := by
  rw [dist_AM]
  refine Real.le_sqrt_of_sq_le ?_
  have h : s.t ^ 2 ≤ 1 := by
    linarith only [mul_nonneg (sub_nonneg.mpr s.th.1) (sub_nonneg.mpr s.th.2)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg s.t), sq_nonneg s.t]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ofScale (S : ℝ) (hS : 1 ≤ S) : Scene :=
  have hs : 1 ≤ S ^ 40 := one_le_pow₀ hS
  ⟨S ^ 20, 1 / S ^ 40, one_le_pow₀ hS,
    (show 0 ≤ 1 / S ^ 40 from by positivity).trans' (by norm_num),
    (div_le_one (zero_lt_one.trans_le hs)).mpr hs⟩
end Scene
end OAI.NumberTheory.ABC.Cost
end
end
end Source144
section Source146
section
noncomputable section
namespace OAI.NumberTheory.ABC
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Scale.scene (σ : Scale) : Cost.Scene :=
  .ofScale σ.S (le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 10) σ.hS)
namespace Cost.Data
open NumberField OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log)
variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev MinusN := Fin σ.n → d.Minus
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PlusN := Fin σ.n → d.Plus
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev DN := Fin σ.n → d.D
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev MLeg := Fin σ.N × d.Alt × d.DN × d.Col
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Base := d.MinusN × d.DN × d.MLeg × d.PlusN
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev X := d.Base × d.Row
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteX : Finite d.X := by
  let _ := d.finMinus
  let _ := d.finD
  let _ := d.finPlus
  let _ := d.altFin
  let _ := d.rowFin
  let _ := d.colFin
  infer_instance
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def baseLayout : Layout Plane d.Base :=
  (Layout.atom σ.scene.A _).prod
    ((Layout.atom σ.scene.L _).prod
      ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def layout : Layout Plane d.X :=
  d.baseLayout.prod (.atom σ.scene.T _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Blocks := Fin σ.N → d.Alt → Matrix d.Row d.Col (𝓞 K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def stack (z : d.Blocks) : d.X → 𝓞 K :=
  letI := d.decMinus
  letI := d.decPlus
  fun ((a, x, (i, l, y, c), b), r) =>
    if a = d.minus ∘ x ∧ b = d.plus ∘ y then
      (∏ j, (d.R i j (y j) (x j) : 𝓞 K)) * z i l r c
    else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def old (j : ℕ) : d.Blocks :=
  fun i l => if i.val < j then d.probe i d.first - d.probe i l else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def spike (target : Fin σ.N) (z : Matrix d.Row d.Col (𝓞 K)) : d.Blocks :=
  letI := d.altDec
  fun i l => if i = target ∧ l = d.first then z else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def U (j : ℕ) : d.X → 𝓞 K :=
  d.stack (d.old j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def C (target : Fin σ.N) : d.X → 𝓞 K :=
  d.stack (d.spike target (d.probe target d.first))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def P : ℝ :=
  letI := d.finMinus
  letI := d.finD
  letI := d.finPlus
  letI := d.rowFin
  dist σ.scene.A σ.scene.L * log (card d.MinusN) +
  dist σ.scene.L σ.scene.M * log (card d.DN) +
  dist σ.scene.M σ.scene.T * log (card d.PlusN) +
  dist σ.scene.M σ.scene.T * log (card d.Row)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma layout_supp : d.layout.supp ⊆ σ.scene.sites := by
  unfold layout baseLayout
  repeat' first
  | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
  | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp [Scene.sites]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma stack_apply (z : d.Blocks) (a x i l y c b r) :
    letI := d.decMinus
    letI := d.decPlus
    d.stack z ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, (d.R i j (y j) (x j) : 𝓞 K)) * z i l r c
      else 0 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_stack_apply {A : Type} [CommRing A] (f : 𝓞 K →+* A)
    (z : d.Blocks) (a x i l y c b r) :
    letI := d.decMinus
    letI := d.decPlus
    (f ∘ d.stack z) ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, (d.R i j (y j) (x j) : A)) * f (z i l r c)
      else 0 := by
  simp only [Function.comp_apply, stack_apply, apply_ite f, map_mul, map_prod,
    map_intCast, map_zero]
end Cost.Data
end OAI.NumberTheory.ABC
end
end
end Source146
section Source147
section
namespace OAI.NumberTheory.ABC.Cost
open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Data
variable {K : Type} [Field K] [NumberField K] {σ : Scale}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure InRange (d : Data K σ) (H : ColdPrice K) (z : d.X → 𝓞 K) : Prop where
  ne : algebraMap (𝓞 K) K ∘ z ≠ 0
  lower : letI := d.finiteX; d.P - 3 * σ.n * σ.S ^ 120 ≤ H.real d.layout (algebraMap (𝓞 K) K ∘ z)
  upper : letI := d.finiteX; H.real d.layout (algebraMap (𝓞 K) K ∘ z) ≤ d.P
end Data
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def BoundSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale}
    (d : Data K σ) (H : ColdPrice K), d.Decodable →
    (∀ j, 0 < j → d.InRange H (d.U j)) ∧
    ∀ i, d.InRange H (d.C i)
end OAI.NumberTheory.ABC.Cost
end
end Source147
section Source148
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor
variable {S X R R' : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def wave (L : Layout S X) (M : S) (m : ℕ) : Layout S (Fin m × (Fin m → X)) :=
  (Layout.atom M _).prod (L.pow m)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def markedTensor [CommMonoid R] (m : ℕ) (U C : X → R)
    (z : Fin m × (Fin m → X)) : R :=
  ∏ j, (if j = z.1 then C else U) (z.2 j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma wave_supp {L : Layout S X} {M : S} (m : ℕ) {s : Set S}
    (hL : L.supp ⊆ s) (hM : M ∈ s) : (wave L M m).supp ⊆ s :=
  (Layout.supp_prod _ _).trans (Set.union_subset
    ((Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr hM))
    ((L.supp_pow _).trans hL))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma markedTensor_eq_mul_prod_erase [CommMonoid R] (m : ℕ) (U C : X → R)
    (k : Fin m) (x : Fin m → X) :
    markedTensor m U C (k,x) = C (x k) * ∏ j ∈ Finset.univ.erase k, U (x j) := by
  unfold markedTensor
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [↓reduceIte]
  exact congrArg _ (Finset.prod_congr rfl fun j hj => by
    rw [ite_eq_right (Finset.mem_erase.mp hj).1])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma markedTensor_map [CommMonoid R] [CommMonoid R'] {F : Type*} [FunLike F R R']
    [MonoidHomClass F R R'] (f : F) (m : ℕ) (U C : X → R) :
    f ∘ markedTensor m U C = markedTensor m (f ∘ U) (f ∘ C) := by
  funext ⟨k,x⟩
  simp only [Function.comp_apply, markedTensor_eq_mul_prod_erase, map_mul, map_prod]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma markedTensor_sub [CommRing R] (m : ℕ) (U C C' : X → R) :
    markedTensor m U (C - C') = markedTensor m U C - markedTensor m U C' := by
  funext ⟨k,x⟩
  simp only [Pi.sub_apply, markedTensor_eq_mul_prod_erase, sub_mul]
end OAI.NumberTheory.ABC.Cost
end
end
end Source148
section Source151
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Real (log)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def markingCost (σ : Scale) : ℝ :=
  1 + (Flat.width σ.scene.sites + 1) * 300 / σ.zeta
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def intercept (σ : Scale) : ℝ :=
  σ.n * σ.B + log σ.N + log σ.S + σ.n * (σ.cmask * σ.B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def threshold (σ : Scale) : ℝ :=
  (16 + 8 * (log σ.mstar + σ.mstar * (intercept σ + 2 * σ.n))) / σ.zeta
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def MarkedBound : Prop :=
  ∀ {σ : Scale} {K : Type} [Field K] [NumberField K]
    (d : Data K σ) (H : ColdPrice K) (i : Fin σ.N),
    letI := d.finiteX
    d.Tall (threshold σ) → HeightPrice.Menu H → d.Wins i →
    H.real d.layout (algebraMap _ K ∘ d.U (i.val + 1)) ≤
      H.real d.layout (algebraMap _ K ∘ d.U i.val) + 1 / σ.mstar →
    ∀ m : ℕ, 1 ≤ m → m ≤ σ.mstar →
      H.val (wave d.layout σ.scene.M m)
          (markedTensor m (algebraMap _ K ∘ d.U i.val) (algebraMap _ K ∘ d.C i)) ≤
        ↑((m : ℝ) * H.real d.layout (algebraMap _ K ∘ d.U i.val) + markingCost σ)
end OAI.NumberTheory.ABC.Cost
end
end
end Source151
end Port322
namespace Port322
section Source027
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport
open Decoder Real
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def boxWidth (L : ℝ) {s : ℕ} (r : Root s) : ℕ :=
  ⌈exp (r.step * L)⌉₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Box (s : ℕ) (L : ℝ) where
  coord : (r : Root s) → Fin (boxWidth L r)
namespace Box
variable {s : ℕ} {L : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def equivCoord : Box s L ≃ ((r : Root s) → Fin (boxWidth L r)) :=
  ⟨coord, Box.mk, fun _ => rfl, fun _ => rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev enum : Fintype (Box s L) :=
  letI := @Root.eqDec
  letI := @Root.enum
  Fintype.ofEquiv _ equivCoord.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev inh : Nonempty (Box s L) :=
  ⟨⟨fun _ => ⟨0, Nat.ceil_pos.mpr (exp_pos _)⟩⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def val (g : Box s L) : G s ℤ :=
  G.ofEntry fun r => (g.coord r).val
end Box
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def wordLength (s : ℕ) : ℕ := (s + 1) ^ 2 * 8 ^ s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure BoxTheorems : Prop where
  wordLength_le {s : ℕ} (hs : 1000 ≤ s) :
    (wordLength s : ℝ) ≤ exp ((s : ℝ) ^ 2)
  log_card {s : ℕ} {L : ℝ} (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L) :
    letI := @Box.enum
    Real.log (Fintype.card (Box s L)) ≤ 4 * (s : ℝ) ^ 3 * L
  match_central {s : ℕ} [NeZero s] {L : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L) (y : ℤ) (hy : |(y : ℝ)| ≤ exp (L / 2)) :
    letI := @Box.enum
    letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
    Match (fun g : Box s L => g.val) (fun g => central s y * g.val)
      (exp (-L / (16 * s)))
  match_mul {s : ℕ} {L L' : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L)
      (hL' : L' = (1 + 1 / (8 * (s : ℝ))) * L) (g : Box s L) :
    letI := @Box.enum
    letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
    Match (fun u : Box s L' => g.val * u.val) (fun u => u.val)
      (exp (-L / (16 * s)))
  exists_word {s : ℕ} {L L' : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L)
      (hL' : L' = (1 + 1 / (8 * (s : ℝ))) * L) (u : Box s L') :
    letI := @Box.enum
    letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
    ∃ F : ℕ → G s ℤ, F 0 = 1 ∧ F (wordLength s) = u.val ∧
      (∀ k, ∃ (i : Fin s) (t : ℤ), |(t : ℝ)| ≤ exp (2 * L) ∧
        F (k + 1) = F k * simple i t) ∧
      ∀ k (i : Fin s) (j : ℤ), |(j : ℝ)| ≤ exp (L / 4) →
        Match (fun g : Box s L => g.val * F k)
          (fun g => g.val * F k * simple i j)
          (exp (-L / (16 * s)))
end OAI.NumberTheory.ABC.Transport
end
end
end Source027
section Source029
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport
open Decoder OAI.NumberTheory.Transcendence.MatrixApprox Filter
variable {G ι κ : Type} [Mul G] [Fintype ι] [Fintype κ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Leaks {p : ℕ} [Fact p.Prime] (P : Packet G p) (x y : ι → G)
    (R : Matrix ι ι ℤ) (ℓ : ℝ) : Prop :=
  letI := P.finB
  LowRank (ℓ * Fintype.card ι * Fintype.card P.B)
    (discrepancy (P.F ∘ x) (P.F ∘ y) (red p R))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Good (P : PacketSys G) (x y : ι → G)
    (R : Matrix ι ι ℤ) (h ℓ : ℝ) : Prop where
  det_ne [DecidableEq ι] : R.det ≠ 0
  row : RowCost R h
  leaks : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : G), Leaks (P p) (g * x ·) (g * y ·) R ℓ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Trip (P : PacketSys G) (x y : ι → G) (h ℓ : ℝ) : Prop :=
  ∃ R, Good P x y R h ℓ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Ride (P : PacketSys G) (x y : ι → G) (h ℓ : ℝ) : Prop where
  forward : Trip P x y h ℓ
  backward : Trip P y x h ℓ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Shuttle (P : PacketSys G) (x : ι → G) (y : κ → G) (h ℓ : ℝ) (D : ℕ) : Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      Ride P (x ∘ f) (y ∘ g) h ℓ
end OAI.NumberTheory.ABC.Transport
end
end
end Source029
section Source031
section
namespace OAI.NumberTheory.ABC.Transport.Expansion
open Decoder Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Spec : Prop :=
  letI := @Box.enum
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  ∀ {s : ℕ} {a R L : ℝ}, 10^6 ≤ s → 0 < a → a ≤ 1 / 4 →
    (s : ℝ) ≤ R → 1 / a ≤ R → R^8 ≤ L →
    ∀ (j : ℕ) {L' : ℝ}, L' = (1 + 1 / (8 * (s : ℝ))) ^ j * L →
      ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
        ∃ D : ℕ, D ≤ q ^ e ∧
          Shuttle P (fun g : Box s L => g.val) (fun g : Box s L' => g.val)
            ((q : ℝ) * L' * Real.exp L) (Real.exp (-L / (64 * (s : ℝ)))) D
end OAI.NumberTheory.ABC.Transport.Expansion
end
end Source031
section Source032
section
noncomputable section
namespace OAI.NumberTheory.ABC.Assembly
open Decoder Transport Real
variable {σ : Scale} {seed : Seed σ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PlanCore.y {ν μ : ℕ} {seed : SeedCore σ ν} (r : PlanCore ν μ seed) (i : Fin ν) (j : Fin μ) : ℤ :=
  letI := seed.axisFin
  ∑ x, r.A j x * seed.z i x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure NetworkCore (ν μ : ℕ) (seed : SeedCore σ ν) (r : PlanCore ν μ seed) (q : ℕ) (P : PacketSys (G seed.s ℤ)) where
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  [nonempty : Nonempty D]
  minus : D → Box seed.s r.start
  plus : D → Box seed.s r.hub
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  via : Matrix D D ℤ
  leg : Fin ν → Fin μ → Matrix D D ℤ
  via_good :
    letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
    Good P (fun x => (minus x).val) (fun x => (plus x).val) via
      (q * r.hub * exp r.start) (exp (-σ.lam * σ.B))
  leg_good :
    letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
    letI : NeZero seed.s := ⟨(lt_of_lt_of_le (by norm_num : 0 < 10 ^ 6) seed.s_lo).ne'⟩
    ∀ i j,
    let c := q * r.far i * exp r.hub
    Good P (fun x => (plus x).val) (fun x => (plus x).val * central seed.s (PlanCore.y r i j))
      (leg i j) (c + 0 + c) (exp (-σ.kappa * σ.B))
abbrev Network (r : Plan seed) (q : ℕ) (P : PacketSys (G seed.s ℤ)) := NetworkCore σ.N σ.n seed r q P

abbrev Network.fin {r : Plan seed} {q : ℕ} {P : PacketSys (G seed.s ℤ)} (n : Network r q P) : Fintype n.D := NetworkCore.fin n
abbrev Network.dec {r : Plan seed} {q : ℕ} {P : PacketSys (G seed.s ℤ)} (n : Network r q P) : DecidableEq n.D := NetworkCore.dec n

open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def NetworksExist : Prop :=
  letI := @Network.fin
  ∀ {σ : Scale} {seed : Seed σ} (r : Plan seed),
    ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G seed.s ℤ),
      P.Strong σ.a q → ∃ n : Network r q P, Fintype.card n.D ≤ q ^ e
end OAI.NumberTheory.ABC.Assembly
end
end
end Source032
section Source033
section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Polarization {I J : Type} [Fintype J] [DecidableEq I]
    (A : I → J → ℤ) (p s : ℕ) [Fact p.Prime] (D d : ℝ) where
  T : WP J s (ZMod p) →ₗ[ZMod p] WP I s (ZMod p)
  one : T 1 = 1
  deg (f) (i : I) : Deg (fun x => if x.1 = i then wt p x else 0) d (T f)
  jet {f g z r} :
    letI := @W.ringData.{0}
    Deg (wt p) D f → Deg (wt p) D g → Jet z r f g →
    Jet (fun i => ∑ j, (A i j : W p s (ZMod p)) * z j) r (T f) (T g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PolarStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq I]
    {A : I → J → ℤ} {s q : ℕ},
    Moments A → 0 < s → 2 ≤ q →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Nonempty (Polarization A p s
        ((Fintype.card I : ℝ) * q * (p : ℝ) ^ (s - 1) / 10000)
        ((s : ℝ) * q * (p : ℝ) ^ (s - 1)))
end OAI.NumberTheory.ABC.Polar
end
end Source033
section Source034
section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Witt Polar Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Packet.Robust {s p : ℕ} [NeZero s] [Fact p.Prime]
    (P : Packet (G s ℤ) p) (a : ℝ) (q : ℕ) : Prop :=
  letI := @W.ringData.{0}
  letI := P.finV
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  ∀ {n : ℕ} {σ L Alt Row Col : Type}
    [Fintype σ] [Fintype Row] [DecidableEq Col]
    {A : Fin n → σ → ℤ}
    {z : L → σ → ℤ} {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
    {D degree radius β : ℝ},
    Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)) →
    (∀ target, HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius) →
    0 ≤ D → degree ≤ D → 0 ≤ β →
    (a + β * (4 * (s : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius →
    HasDecode β S first P.π
      (fun i j mask => P.F (mask * central s (∑ x, A j x * z i x)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Spec : Prop :=
  ∀ (s : ℕ) [NeZero s], 2 ≤ s →
    ∀ (a : ℝ), 0 < a → a ≤ 1/4 →
      ∀ q : ℕ, s^3 ≤ q → ∃ P : PacketSys (G s ℤ),
        P.Strong a q ∧ ∀ (p : ℕ) [Fact p.Prime], (P p).Robust a q
end OAI.NumberTheory.ABC.Decoder
end
end Source034
section Source039
section
namespace OAI.NumberTheory.ABC.Transport
open Decoder Matrix Port322.Matrix OAI.NumberTheory.Transcendence.MatrixApprox Filter
variable {G ι κ : Type} [Fintype ι] [Fintype κ]
namespace Good
section
variable [Mul G] {P : PacketSys G} {x y z : ι → G}
  {R S : Matrix ι ι ℤ} {h h' ℓ ℓ' : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mk' [i : DecidableEq ι]
    (hd : R.det ≠ 0) (hr : RowCost R h)
    (hl : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : G),
      Leaks (P p) (g * x ·) (g * y ·) R ℓ) :
    Good P x y R h ℓ := by
  refine ⟨?_, hr, hl⟩
  intro i'
  obtain rfl : i' = i := Subsingleton.elim _ _
  exact hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (t : Good P x y R h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Good P x y R h' ℓ' := by
  refine ⟨t.det_ne, t.row.mono hh, ?_⟩
  filter_upwards [t.leaks] with p hp
  intro _ g
  let _finB := (P p).finB
  apply LowRank.mono (hp g)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trans (t : Good P x y R h ℓ) (u : Good P y z S h' ℓ') :
    Good P x z (S * R) (h + h') (ℓ + ℓ') := by
  constructor
  · intro _
    rw [det_mul]
    exact mul_ne_zero u.det_ne t.det_ne
  · rw [add_comm]; exact u.row.mul t.row
  filter_upwards [t.leaks, u.leaks] with p ht hu
  intro _ g
  let _finV := (P p).finV
  let _finB := (P p).finB
  let _decV := (P p).decV
  let _decB := (P p).decB
  unfold Leaks
  rw [red_mul, discrepancy_mul _ ((P p).F ∘ (g * y ·)), add_mul, add_mul]
  exact (LowRank.mul_left (ht g) _).add (LowRank.mul_right (hu g) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reindex (t : Good P x y R h ℓ) (e f : κ ≃ ι) :
    Good P (x ∘ e) (y ∘ f) (R.submatrix f e) h ℓ := by
  classical
  apply mk'
  · rw [← abs_ne_zero, abs_det_submatrix_equiv_equiv, abs_ne_zero]
    exact t.det_ne
  · exact t.row.submatrix f e
  filter_upwards [t.leaks] with p ht
  intro _ g
  let _finB := (P p).finB
  unfold Leaks
  rw [Fintype.card_congr e]
  have eq :
      discrepancy ((P p).F ∘ (g * (x ∘ e) ·)) ((P p).F ∘ (g * (y ∘ f) ·))
          (red p (R.submatrix f e)) =
        (discrepancy ((P p).F ∘ (g * x ·)) ((P p).F ∘ (g * y ·)) (red p R)).submatrix
          (fun i => (f i.1, i.2)) (fun j => (e j.1, j.2)) := by
    ext
    rfl
  rw [eq]
  exact LowRank.submatrix (ht g) _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockDiagonal [DecidableEq κ] {A : κ → Matrix ι ι ℤ}
    {x y : ι × κ → G}
    (t : ∀ k, Good P (fun i => x (i, k)) (fun i => y (i, k)) (A k) h ℓ) :
    Good P x y (blockDiagonal A) h ℓ := by
  classical
  apply mk'
  · rw [det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => (t k).det_ne
  · exact RowCost.blockDiagonal (fun k => (t k).row)
  filter_upwards [eventually_all.mpr fun k => (t k).leaks] with p ht
  intro _ g
  let _finV := (P p).finV
  let _finB := (P p).finB
  unfold Leaks
  rw [red_blockDiagonal, discrepancy_blockDiagonal]
  refine ((LowRank.blockDiagonal (fun k => ht k g)).submatrix _ _).mono ?_
  rw [Fintype.card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one [DecidableEq ι] (P : PacketSys G)
    (hxy : (Nat.card {i // x i ≠ y i} : ℝ) ≤ ℓ * Fintype.card ι) :
    Good P x y 1 0 ℓ := by
  classical
  refine mk' (by rw [det_one]; exact one_ne_zero) RowCost.one ?_
  apply Eventually.of_forall
  intro p _ g
  let _finB := (P p).finB
  unfold Leaks
  rw [red_one]
  refine (LowRank.of_cols (fun j => x j.1 ≠ y j.1) ?_).mono ?_
  · rintro ⟨i, v⟩ ⟨j, b⟩ h
    have hj : x j = y j := not_not.mp h
    by_cases hij : i = j
    · subst j
      simp only [discrepancy_apply, Function.comp_apply, hj, sub_self, mul_zero]
    · simp only [discrepancy_apply, one_apply_ne hij, zero_mul]
  · rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
          (p := fun i => x i ≠ y i)), Fintype.card_prod, Nat.cast_mul,
          ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem leftTranslate [Semigroup G] {P : PacketSys G} {x y : ι → G}
    {R : Matrix ι ι ℤ} {h ℓ : ℝ} (t : Good P x y R h ℓ) (g : G) :
    Good P (g * x ·) (g * y ·) R h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks] with p ht
  intro _ a
  simpa only [mul_assoc] using ht (a * g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_leaks [Monoid G] {P : PacketSys G} {x y : ι → G}
    {R : Matrix ι ι ℤ} {h ℓ : ℝ} (t : Good P x y R h ℓ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Leaks (P p) x y R ℓ := by
  filter_upwards [t.leaks] with p ht
  intro _
  simpa only [one_mul] using ht 1
end Good
end OAI.NumberTheory.ABC.Transport
end
end Source039
end Port322
namespace Port322
section Source206
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open Filter Topology
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev sh (s : Finset Plane) (I : Type) := Layout.shared (fun x : s => x.val) I
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Profile where
  ρ {X : Type} (L : Layout Plane X) (T : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (T) : 0 ≤ ρ L T
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T U} :
    L.Res T M U → ρ M U ≤ ρ L T
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (T) :
    ρ (Layout.pi L) (tpi T) = ∏ i, ρ (L i) (T i)
  weak (s : Finset Plane) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X), L.supp ⊆ s →
    ∀ {I} [Fintype I] [Nonempty I] (T : I → X → ℂ), ∃ i,
      ρ L (∑ i, T i) ≤ ρ L (T i) * 2 ^ (c * bits I)
namespace Profile
variable (v : Profile) {s : Finset Plane}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pull {f : Y → X} (hf : M.Local L f) (h : ∀ y, U y = T (f y)) : v.ρ M U ≤ v.ρ L T := by
  rw [funext h]
  exact v.mono (Layout.res_pull _ hf)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma equiv (e : Y ≃ X) (hf : M.Local L e) (h : ∀ y, U y = T (e y)) : v.ρ M U = v.ρ L T :=
  le_antisymm (v.pull hf h) (v.pull hf.symm (fun x => by rw [h, e.apply_symm_apply]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mul (L : Layout Plane X) (M : Layout Plane Y) (T U) :
    v.ρ (L.prod M) (tmul T U) = v.ρ L T * v.ρ M U := by
  let A (i : Bool) := cond i X Y
  have fa (i) : Finite (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  have ne (i) : Nonempty (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  let l (i : Bool) : Layout Plane (A i) := Bool.rec M L i
  let t (i : Bool) : A i → ℂ := Bool.rec U T i
  let e : (∀ i, A i) ≃ X × Y :=
    ⟨fun a => (a true, a false), fun p i => Bool.rec p.2 p.1 i,
      fun _ => funext (by rintro (_|_) <;> rfl), fun _ => rfl⟩
  rw [← v.equiv e (M := Layout.pi l) (U := tpi t), v.prod]
  · rw [Fintype.prod_bool]
  · exact fun _ _ _ h => ⟨h true, h false⟩
  · intro; rw [tpi_apply, Fintype.prod_bool]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pow (L : Layout Plane X) (T) (n : ℕ) :
    v.ρ (L.pow n) (tpow T n) = v.ρ L T ^ n :=
  (v.prod _ _).trans (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pure_le (h : M.Pure U) (hne : T ≠ 0) : v.ρ M U ≤ v.ρ L T := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (fun h => hne (funext h))
  simpa only [← mul_assoc, mul_inv_cancel₀ hx, one_mul] using
    v.mono (Layout.res_pull_mul T (M.local_const L x) ((M.pure_const (T x)⁻¹).mul h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma one_le (L : Layout Plane X) (h : T ≠ 0) : 1 ≤ v.ρ L T := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  exact v.pure_le (((L.pow 0).pure_const 1).congr (fun x => by simp [tpow_apply])) h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le_one (h : L.Pure T) : v.ρ L T ≤ 1 := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  apply v.pure_le h
  intro hz
  simpa [tpow_apply] using congrFun hz (Classical.arbitrary _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma smul_le (L : Layout Plane X) (T) (c : ℂ) : v.ρ L (c • T) ≤ v.ρ L T := by
  rw [show c • T = fun x => T x * c from funext (fun x => mul_comm ..)]
  exact v.mono (Layout.res_mul T (L.pure_const c))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def log (L : Layout Plane X) (T : X → ℂ) := Real.logb 2 (v.ρ L T)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma log_nn (L : Layout Plane X) (T : X → ℂ) : 0 ≤ v.log L T := by
  by_cases h : T = 0
  · simp [log, h, v.zero]
  exact Real.logb_nonneg (by norm_num) (v.one_le L h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rpow_log (L : Layout Plane X) (h : T ≠ 0) : (2:ℝ) ^ v.log L T = v.ρ L T :=
  Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le (v.one_le L h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def shPrice (s : Finset Plane) (I : Type) := v.log (sh s I) (shared _ _ ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def overhead (s : Finset Plane) := v.shPrice s Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma overhead_nn (s : Finset Plane) : 0 ≤ v.overhead s := v.log_nn ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma shared_ne (J I : Type) [Nonempty I] : shared J I ℂ ≠ 0 := fun h => by
  simpa [shared] using congrFun h (fun _ => Classical.arbitrary I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sh_pow (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] (n : ℕ) :
    v.shPrice s (Fin n → I) = n * v.shPrice s I := by
  unfold shPrice log
  rw [← Real.logb_pow, ← v.pow]
  refine congrArg _ (v.equiv (Equiv.piComm _) (fun _ _ _ h i j t => congrFun (h j t) i) ?_)
  intro y
  simp [tpow_apply, shared, Finset.prod_boole, funext_iff]
  exact if_congr ⟨fun h i a b c d => h a b c d i, fun h a b c d i => h i a b c d⟩ rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sh_mono (s : Finset Plane) (h : bits X ≤ bits Y) :
    v.shPrice s X ≤ v.shPrice s Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _)))
    (v.pull (f := fun a i => e (a i)) (fun _ _ _ h i t => congrArg e (h i t)) ?_)
  simp [shared]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sh_eq (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.shPrice s I = v.overhead s * bits I := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := exists_nat_gt (v.overhead s / |v.shPrice s I - v.overhead s * bits I|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n * bits I⌋₊
  have lo : (m:ℝ) ≤ n * bits I :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi : n * bits I ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have h1 : m * v.overhead s ≤ n * v.shPrice s I := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun, bits_bool] using lo
  have h2 : n * v.shPrice s I ≤ ↑(m + 1 : ℕ) * v.overhead s := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun, bits_bool] using hi
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1, h2, mul_le_mul_of_nonneg_right lo (v.overhead_nn s),
    mul_le_mul_of_nonneg_right hi (v.overhead_nn s)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sh_eq_exp (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (sh s I) (shared _ _ ℂ) = 2 ^ (v.overhead s * bits I) := by
  rw [← v.sh_eq]
  exact (v.rpow_log _ (shared_ne _ _)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le_of_slow (I : Type) [Finite I] {x y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : ∀ n : ℕ, x ^ n ≤ y ^ n * 2 ^ (c * bits (I → Fin (n + 1)))) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ => y * (2:ℝ) ^ (c * ε)) (𝓝[>] 0)
      (𝓝 (y * (2:ℝ) ^ (c * (0:ℝ)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.rpow
      (tendsto_const_nhds.mul nhdsWithin_le_nhds) (.inl (by norm_num)))
  rw [mul_zero, Real.rpow_zero, mul_one] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and
    (eventually_bits_types I (show 0 < ε from hε))).exists
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ((h n).trans ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
  gcongr
  norm_num
variable {I : Type} [Fintype I] {n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev fiber (f : Fin n → I) := {g // wordType g = wordType f}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev word (t : I → X → ℂ) (f : Fin n → I) := tpi (fun j => t (f j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def weight (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) (f : Fin n → I) :=
  v.ρ (L.pow n) (word t f) * 2 ^ (v.overhead s * bits (fiber f))
omit [Finite X] [Nonempty X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pow_words (t : I → X → ℂ) (n : ℕ) :
    tpow (∑ i, t i) n = ∑ f, word t f := by
  funext x
  simp [tpow_apply, word, tpi_apply, Fintype.prod_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le_of_weight (hL : L.supp ⊆ s) (t : I → X → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n (f : Fin n → I), v.weight s L t f ≤ B ^ n) :
    v.ρ L (∑ i, t i) ≤ B := by
  obtain ⟨c, hc, weak⟩ := v.weak s
  refine le_of_slow I hB hc fun n => ?_
  rw [← v.pow, pow_words, ← Fintype.sum_fiberwise wordType]
  have hL' := (L.supp_pow n).trans hL
  obtain ⟨a, ha⟩ := weak _ hL' (fun a => ∑ f : {f // wordType f = a}, word t f.val)
  refine ha.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|hne
  · simpa only [Fintype.sum_empty, v.zero] using pow_nonneg hB n
  obtain ⟨⟨f, rfl⟩⟩ := hne
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  refine le_trans ?_ (h n f)
  rw [weight, ← v.sh_eq_exp, ← v.mul]
  apply v.mono
  simpa only [← Finset.sum_apply] using Layout.res_sum_shared s hL' hL'
    (fun g : fiber f => res_of_wordType_eq g.property.symm L t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum [Nonempty I] (hL : L.supp ⊆ s) (t : I → X → ℂ) :
    ∃ i, v.ρ L (∑ i, t i) ≤ v.ρ L (t i) * 2 ^ (v.overhead s * bits I) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => v.ρ L (t i))
    Finset.univ_nonempty
  refine ⟨i, v.le_of_weight hL t (mul_nonneg (v.nonneg ..) (by positivity)) (fun n f => ?_)⟩
  rw [weight, mul_pow]
  refine mul_le_mul ?_ ?_ (by positivity) (pow_nonneg (v.nonneg ..) _)
  · refine (v.prod _ _).trans_le ((Finset.prod_le_prod₀
      (fun _ _ => v.nonneg ..) (fun j _ => hi (f j) (Finset.mem_univ _))).trans_eq ?_)
    simp
  · rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    refine mul_le_mul_of_nonneg_left ?_ (v.overhead_nn s)
    have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
    have h : bits (fiber f) ≤ bits (Fin n → I) := by
      rw [bits_le_iff, rpow_bits, Nat.cast_le]
      exact Fintype.card_subtype_le _
    simpa [bits_fun, mul_comm] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def group (L : Layout Plane X) (t : I → X → ℂ) (p : ℝ) (a : I → Fin (n + 1)) : ℝ :=
  ∑ f : {f // wordType f = a}, v.ρ (L.pow n) (word t f) ^ p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma group_nn (t : I → X → ℂ) (p : ℝ) (a : I → Fin (n + 1)) : 0 ≤ v.group L t p a :=
  Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma group_eq (t : I → X → ℂ) (f : Fin n → I) (hd : 0 < v.overhead s) :
    v.group L t (v.overhead s)⁻¹ (wordType f) = v.weight s L t f ^ (v.overhead s)⁻¹ := by
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  rw [weight, Real.mul_rpow (v.nonneg ..) (by positivity),
    mul_comm (v.overhead s), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_rpow_inv (by positivity) hd.ne', rpow_bits, mul_comm, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl (fun g _ => congrArg (· ^ (v.overhead s)⁻¹)
    (le_antisymm (v.mono (res_of_wordType_eq g.property.symm L t))
      (v.mono (res_of_wordType_eq g.property L t))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pow_sum (t : I → X → ℂ) (p : ℝ) (n : ℕ) :
    (∑ i, v.ρ L (t i) ^ p) ^ n = ∑ a : I → Fin (n + 1), v.group L t p a := by
  unfold group
  rw [Fintype.sum_fiberwise wordType (fun f => v.ρ (L.pow n) (word t f) ^ p)]
  have h (f : Fin n → I) : ∏ j, v.ρ L (t (f j)) ^ p = v.ρ (L.pow n) (word t f) ^ p :=
    (Real.finsetProd_rpow _ _ (fun _ _ => v.nonneg ..) p).trans
      (congrArg (· ^ p) (v.prod _ _).symm)
  rw [Finset.sum_congr rfl (fun f _ => (h f).symm), ← Fintype.prod_sum (fun (_ : Fin n) i => v.ρ L (t i) ^ p)]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pow_rpow_comm {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (p : ℝ) :
    (x ^ p) ^ n = (x ^ n) ^ p := by
  rw [← Real.rpow_mul_natCast hx, mul_comm, Real.rpow_natCast_mul hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_le (hL : L.supp ⊆ s) (t : I → X → ℂ) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hh : 0 ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ :=
    Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (v.nonneg ..) _) hh hd,
    Real.rpow_inv_rpow (v.nonneg ..) hd.ne']
  refine v.le_of_weight hL t (by positivity) (fun n f => ?_)
  have hw : 0 ≤ v.weight s L t f := mul_nonneg (v.nonneg ..) (by positivity)
  rw [pow_rpow_comm hh, ← Real.rpow_inv_rpow hw hd.ne', ← v.group_eq _ f hd, v.pow_sum]
  exact Real.rpow_le_rpow (v.group_nn ..) (Finset.single_le_sum
    (fun a _ => v.group_nn (L := L) t (v.overhead s)⁻¹ a) (Finset.mem_univ _)) hd.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Block (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → t i x ≠ 0 → t j y ≠ 0 → i = j
omit [Nonempty X] [Finite Y] [Nonempty Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Block.extract {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    {J : Type} (e : J → I) (he : Function.Injective e) (h : ∀ j, L.Res (t (e j)) M U) :
    L.Res (∑ i, t i) (M.prod (sh s J)) (tmul U (shared _ _ ℂ)) := by
  let := Fintype.ofFinite X
  simp only [Layout.res_iff] at h ⊢
  choose F hF hU using h
  choose g hg hprod using fun j => (hF j).factor_nonempty s hs
    ((L.supp_prod M).trans (Set.union_subset hL hM))
  let P (a : s) (x : X) (j : J) := ∃ z, L.rel a x z ∧ t (e j) z ≠ 0
  let k (a : s) (p : X × Y × (s → J)) :=
    if P a p.1 (p.2.2 a) then g (p.2.2 a) a (p.1, p.2.1) else 0
  refine ⟨fun p => ∏ a, k a p, Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q r
    dsimp only [k]
    rw [r.2.2 a rfl]
    exact if_congr (exists_congr (fun z => and_congr_left (fun _ =>
      ⟨L.trans (L.symm r.1), L.trans r.1⟩))) (hg _ _ _ _ ⟨r.1, r.2.1⟩) rfl
  rintro ⟨y, f⟩
  let b : s := ⟨hs.choose, hs.choose_spec⟩
  rw [tmul_apply, hU (f b) y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have zero (i) (a : s) (hi : i ≠ e (f a)) : t i x * ∏ c, k c (x, y, f) = 0 := by
    refine mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun hx => ?_)
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    refine ite_eq_right ?_
    rintro ⟨z, r, hz⟩
    exact hi (ht _ a.property _ _ _ _ r hx hz)
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_eq_single (e (f b))
    (fun i _ hi => zero i b hi) (by simp)]
  unfold shared
  split
  · rename_i hf
    rw [mul_one]
    by_cases hx : t (e (f b)) x = 0
    · simp [hx]
    rw [hprod, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
    refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
    dsimp only [k]
    have heq : f a = f b := hf a b
    rw [ite_eq_left (show P a x (f a) from heq.symm ▸ (show P a x (f b) from ⟨x, L.refl _ _, hx⟩)), heq]
  · rename_i hf
    obtain ⟨a, ha⟩ : ∃ a, f b ≠ f a := not_forall.mp (fun h => hf (fun i j => (h i).symm.trans (h j)))
    rw [mul_zero, zero _ a (he.ne ha)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma weight_le {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (f : Fin n → I) :
    v.weight s L t f ≤ v.ρ L (∑ i, t i) ^ n := by
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  rw [← v.pow, pow_words, weight, ← v.sh_eq_exp, ← v.mul]
  have hL' := (L.supp_pow n).trans hL
  refine v.mono (Block.extract ?_ hs hL' hL' Subtype.val Subtype.val_injective
    (fun g => res_of_wordType_eq g.property L t))
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => ht a ha _ _ _ _ (r k) (hx k) (hy k))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma direct {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ = ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hy : 0 ≤ v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ :=
    Real.rpow_nonneg (v.nonneg ..) _
  refine le_antisymm (v.sum_le hL t hd) (le_of_slow I hy zero_le_one (fun n => ?_))
  rw [v.pow_sum, one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|⟨⟨f, rfl⟩⟩
  · rw [group, Fintype.sum_empty]
    positivity
  rw [v.group_eq _ _ hd, pow_rpow_comm (v.nonneg ..)]
  exact Real.rpow_le_rpow (mul_nonneg (v.nonneg ..) (by positivity)) (v.weight_le ht hs hL f)
    (by positivity)
end Profile
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sh_supp (s : Finset Plane) (I : Type) : (sh s I).supp ⊆ s :=
  (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
    (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr i.property))
section
variable {K : Type} [CommSemiring K] {s t : Finset Plane} {I : Type} [Fintype I]
  {a b : Plane}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Push {X Y : Type} [Fintype X] [Fintype Y]
    (L : Layout Plane X) (T : X → K) (M : Layout Plane Y) (U : Y → K) : Prop :=
  ∃ f, L.Local M f ∧ ∀ g : Y → K, ∑ x, T x * g (f x) = ∑ y, U y * g y
namespace Push
variable {X Y : Type} [Fintype X] [Fintype Y] {L : Layout Plane X} {M : Layout Plane Y}
  {T : X → K} {U : Y → K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma formula (h : Push L T M U) [DecidableEq Y] :
    ∃ f, L.Local M f ∧ ∀ y, U y = ∑ x, T x * (if f x = y then 1 else 0) := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨f, hf, fun y => by simpa using (e (fun z => if z = y then 1 else 0)).symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma res (h : Push L T M U) : L.Res T M U := by
  obtain ⟨_, hf, e⟩ := h.formula
  rw [Layout.res_iff]
  exact ⟨_, Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M), e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sh_drop (h : t ⊆ s) (ht : t.Nonempty) :
    Push (sh s I) (shared _ _ K) (sh t I) (shared _ _ K) := by
  have := ht.to_subtype
  have := (ht.mono h).to_subtype
  refine ⟨fun x i => x ⟨_, h i.property⟩, fun _ _ _ r i e => r _ e, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (fun i => x ⟨_, h i.property⟩)), Layout.sum_shared_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma wire_mul (g : I × I → K) : ∑ x, wire I K x * g x = ∑ i, g (i, i) := by
  simp [Fintype.sum_prod_type, wire]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sh_wire (ha : a ∈ s) (hb : b ∈ s) :
    Push (sh s I) (shared _ _ K) (Layout.wire a b I) (wire I K) := by
  have : Nonempty (↥s) := ⟨⟨a, ha⟩⟩
  refine ⟨fun x => (x ⟨_, ha⟩, x ⟨_, hb⟩), fun _ _ _ r => ⟨r ⟨_, ha⟩, r ⟨_, hb⟩⟩, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (x ⟨_, ha⟩, x ⟨_, hb⟩)), wire_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma wire_sh (a b : Plane) :
    Push (Layout.wire a b I) (wire I K) (sh {a, b} I) (shared _ _ K) := by
  refine ⟨fun x i => if i.val = a then x.1 else x.2, ?_, fun g => ?_⟩
  · intro z x y r i e
    have h : i.val = a ∨ i.val = b := by simpa only [Finset.mem_insert, Finset.mem_singleton] using i.property
    dsimp only
    split
    · exact r.1 (e.trans ‹_›)
    · exact r.2 (e.trans (h.resolve_left ‹_›))
  · have : Nonempty (↥({a, b} : Finset Plane)) := ⟨⟨a, by simp⟩⟩
    rw [wire_mul (fun x => g (fun i => if i.val = a then x.1 else x.2)), Layout.sum_shared_mul]
    simp
end Push
end
namespace Profile
variable (v : Profile) {s t : Finset Plane}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma overhead_subsingleton (hs : s.card ≤ 1) : v.overhead s = 0 := by
  have : Subsingleton (↥s) := Fintype.card_le_one_iff_subsingleton.mp (by simpa)
  have hp : (sh s Bool).Pure (shared _ _ ℂ) :=
    ((sh s Bool).pure_const 1).congr (fun x => (ite_eq_left
      (show ∀ i j, x i = x j from fun i j => congrArg x (Subsingleton.elim _ _))).symm)
  unfold overhead shPrice log
  rw [le_antisymm (v.le_one hp) (v.one_le _ (shared_ne _ _)), Real.logb_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma overhead_mono (h : s ⊆ t) : v.overhead s ≤ v.overhead t := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [v.overhead_subsingleton (by simp)]
    exact v.overhead_nn _
  exact Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _))) (v.mono (Push.sh_drop h hs).res)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma wire_eq (a b : Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (Layout.wire a b I) (wire I ℂ) = 2 ^ (v.overhead {a, b} * bits I) := by
  let := Fintype.ofFinite I
  rw [← v.sh_eq_exp]
  exact le_antisymm (v.mono (Push.sh_wire (by simp) (by simp)).res) (v.mono (Push.wire_sh _ _).res)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Good : Prop := ∀ a b, v.overhead {a, b} ≤ dist a b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Tight : Prop := ∀ a b, v.overhead {a, b} = dist a b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bound_sum {X I : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    (hL : L.supp ⊆ s) [Fintype I] {T : I → X → ℂ} {p : ℝ} (h : ∀ i, v.ρ L (T i) ≤ 2 ^ p) :
    v.ρ L (∑ i, T i) ≤ 2 ^ (p + v.overhead s * bits I) := by
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
  obtain ⟨i, hi⟩ := v.sum hL T
  exact hi.trans (mul_le_mul_of_nonneg_right (h i) (by positivity))
variable {v} {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → ℂ} {p : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tight.good (h : v.Tight) : v.Good := fun a b => (h a b).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Good.supply (hv : v.Good) (h : Supply L T p) : v.ρ L T ≤ 2 ^ p := by
  obtain ⟨W, hc, hr⟩ := h
  let _fE := W.finE
  let _fA := W.finA
  let _nA := W.nonempty
  refine (v.mono hr).trans (le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc))
  rw [Wires.layout, Wires.tensor, Wires.cost, v.prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg ..) fun i _ => ?_
  rw [v.wire_eq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (hv _ _) (bits_nonneg _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le_exp_of_forall {x : ℝ} (h : ∀ ε : ℝ, 0 < ε → x ≤ 2 ^ (p+ε)) : x ≤ 2 ^ p := by
  rcases le_or_gt x 0 with hx|hx
  · exact hx.trans (by positivity)
  simp only [← Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hx] at h ⊢
  exact le_of_forall_pos_le_add h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Good.tp (hv : v.Good) (h : TP L T p) : v.ρ L T ≤ 2 ^ p := by
  let s := L.finite_supp.toFinset
  have sub : L.supp ⊆ s := by simp [s]
  have hnn := v.overhead_nn s
  refine le_exp_of_forall fun ε hε => ?_
  obtain ⟨n, hn, I, _, U, hc, hU, he⟩ := ((eventually_gt_atTop 0).and
    (h (ε / (1 + v.overhead s)) (by positivity))).exists
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [← v.pow, he]
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  refine (v.bound_sum ((L.supp_pow n).trans sub) (fun i => hv.supply (hU i))).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ((add_le_add_right
    (mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr hc) hnn) _).trans_eq ?_)
  field_simp
  ring
open SensorTwo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tight.pos (hv : v.Tight) (hs : 2 ≤ s.card) : 0 < v.overhead s := by
  obtain ⟨a, ha, b, hb, h⟩ := Finset.one_lt_card.mp hs
  have h' : ({a, b} : Finset Plane) ⊆ s := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  exact (show 0 < v.overhead {a, b} from (hv _ _).symm ▸ dist_pos.mpr h).trans_le
    (v.overhead_mono h')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma directSum (hs : s.Nonempty) (hL : L.supp ⊆ s) (hd : 0 < v.overhead s)
    {I : Type} [Fintype I] [Nonempty I] (t : I → X → ℂ) :
    v.ρ (L.prod (sh s I)) (blockTensor s t) ^ (v.overhead s)⁻¹ =
      ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  let d (i : I) (z : s → I) := if z = (fun _ => i) then (1:ℂ) else 0
  have he : blockTensor s t = ∑ i, tmul (t i) (d i) := by funext; simp [blockTensor, d, tmul_apply]
  have hb : Block s (L.prod (sh s I)) (fun i => tmul (t i) (d i)) := by
    intro a ha i j x y r hx hy
    simp [d, tmul_apply] at hx hy
    have hr := r.2 ⟨a, ha⟩ rfl
    rwa [hx.1, hy.1] at hr
  rw [he, v.direct hb hs ((L.supp_prod _).trans
    (Set.union_subset hL (sh_supp _ _))) hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : (sh s I).Pure (d i) :=
    Layout.pure_eq (Layout.local_id _) (Layout.local_const _ _ (fun _ => i))
  have hn : d i ≠ 0 := fun h => by simpa [d] using congrFun h (fun _ => i)
  rw [v.mul, le_antisymm (v.le_one hp) (v.one_le _ hn), mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Tight.test (hv : v.Tight) : FlatTest where
  ρ := v.ρ
  nonneg := v.nonneg
  zero := v.zero
  mono := v.mono
  prod := v.prod
  directSum _ hs := ⟨_, hv.pos hs, fun _ hL =>
    directSum (Finset.card_pos.mp (by omega)) hL (hv.pos hs)⟩
  bit a b := by rw [v.wire_eq, hv, bits_bool, mul_one]
omit [Nonempty X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma block_res {I : Type} [Fintype I] (t : I → X → ℂ) :
    (L.prod (sh s I)).Res (blockTensor s t) L (∑ i, t i) := by
  have eq : ∑ i, t i = fun x => ∑ y, blockTensor s t (x, y) := by
    funext
    unfold blockTensor
    rw [Finset.sum_comm]
    simp
  rw [eq]
  exact Layout.res_contract ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ofTest (w : FlatTest) : Profile where
  ρ := w.ρ
  nonneg := w.nonneg
  zero := w.zero
  mono := w.mono
  prod := w.prod
  weak s := by
    obtain ⟨a, b, h⟩ := exists_pair_ne Plane
    let s' := insert a (insert b s)
    obtain ⟨c, hc, he⟩ := w.directSum s' (Finset.one_lt_card.mpr
      ⟨a, by simp [s'], b, by simp [s'], h⟩)
    refine ⟨c, hc.le, ?_⟩
    intro X _ _ L hL I _ _ T
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun i => w.ρ L (T i)) Finset.univ_nonempty
    refine ⟨i, (w.mono (block_res (s := s') T)).trans ?_⟩
    have sub : L.supp ⊆ s' := fun x hx => Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hL hx))
    unfold sh
    rw [← Real.rpow_le_rpow_iff (w.nonneg ..) (mul_nonneg (w.nonneg ..) (by positivity))
        (inv_pos.mpr hc), he L sub,
      Real.mul_rpow (w.nonneg ..) (by positivity), mul_comm c,
      Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_rpow_inv (by positivity) hc.ne',
      rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun j hj => Real.rpow_le_rpow (w.nonneg ..) (hi j hj) (by positivity))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tight_ofTest (w : FlatTest) : (ofTest w).Tight := by
  intro a b
  have h := (ofTest w).wire_eq a b Bool
  rw [bits_bool, mul_one] at h
  exact (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ)<2)).injective (h.symm.trans (w.bit ..))
omit [Finite X] [Nonempty X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ftp_iff : FTP L T p ↔ ∀ v : Profile, v.Tight → v.ρ L T ≤ 2 ^ p :=
  ⟨fun h _ hv => h hv.test, fun h w => h _ (tight_ofTest w)⟩
end Profile
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end Source206
end Port322

