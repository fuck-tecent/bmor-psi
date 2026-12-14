import Mathlib.RingTheory.Frobenius
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.Rectangle
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PrimesRound
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PeriodRelationsFrobenius
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Target.lean -/
section

/- # From zeros to prime excess

Statement interface. For the proof see `Primes.Theorem`. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter

/- Prime excess lemma needed for the main argument (cf. Lemma a:target).

Here we select the top field; `q` can be any prime;
split/principal hypotheses are not needed until we do arithmetic with digits, and
primes for that purpose are supplied separately (see `HasDigitPrimes`).
Frequency in `Scale.large` means arbitrarily large scale with fixed parameters including `q`;
see `Primes.Scale` for our exponents, regularity, and asymptotic conventions.
`Chebotarev` is the qualitative input also needed for the same field in the boost step. -/
def PrimeTarget : Prop :=
  ¬ CriticalLine →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      Chebotarev K ∧
        ∀ q : ℕ, q.Prime → ∃ (h : Gal(K/ℚ)) (P : ScaleParams),
          ∃ᶠ s in Scale.large q P, s.Excess h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/ChebotarevProof.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter Real
open scoped Topology
open OAI.NumberTheory.Transcendence.Arith.Prime.PIT

namespace ChebAux

variable {w : Nat.Primes → ℝ} {a b t s : ℝ}

def segment (s a : ℝ) : Finset Nat.Primes :=
  primes ⌊a / s⌋₊

lemma mem_segment {p : Nat.Primes} (hs : 0 < s) :
    p ∈ segment s a ↔ s * (p.val : ℝ) ≤ a := by
  rw [segment, mem_primes, Nat.le_floor_iff' p.prop.ne_zero, le_div_iff₀' hs]

lemma segment_mono (hs : 0 < s) (h : a ≤ b) :
    segment s a ⊆ segment s b :=
  fun _ hp ↦ (mem_segment hs).mpr (((mem_segment hs).mp hp).trans h)

structure DensityOne (w : Nat.Primes → ℝ) : Prop where
  nn : ∀ p, 0 ≤ w p
  limit {a : ℝ} : 0 < a →
    Tendsto (fun s ↦ ∑ p ∈ segment s a, s * p.val * w p) (𝓝[>] 0) (𝓝 a)

lemma DensityOne.of_boundary (nn : ∀ p, 0 ≤ w p)
    {m : Nat.Primes → ℝ} {C : ℝ} (hm : Tauberian.Weight m C)
    (eq : ∀ p, (p.val : ℝ) * w p = m p * log p.val)
    (bd : Boundary m) : DensityOne w where
  nn := nn
  limit {a} ha := by
    have tendsto : Tendsto (fun s ↦ a / s) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop ha
    have h := ((hm.theta_tendsto bd).comp tendsto).const_mul a
    rw [mul_one] at h
    apply h.congr'
    filter_upwards with s
    simp only [Function.comp_apply, div_div_eq_mul_div, Tauberian.theta,
      segment, mul_assoc, eq, ← Finset.mul_sum]
    field_simp

/- On a short interval, use `sp ≤ b` to pass to the logarithmic weight. -/
lemma DensityOne.short (hw : DensityOne w) (ha : 0 < a) (hab : a < b) (ht : b * t ≤ a) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), t * (log b - log a) ≤
      ∑ p ∈ segment s b, w p - ∑ p ∈ segment s a, w p := by
  have hb := ha.trans hab
  have hlog : b * (t * (log b - log a)) < b - a := by
    rw [← mul_assoc]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht
      (sub_nonneg.mpr (log_le_log ha hab.le)))
    rw [← log_div hb.ne' ha.ne', ← lt_div_iff₀' ha, sub_div, div_self ha.ne']
    exact log_lt_sub_one_of_pos (div_pos hb ha) ((one_lt_div ha).mpr hab).ne'
  filter_upwards [self_mem_nhdsWithin, ((hw.limit hb).sub (hw.limit ha)).eventually
    (lt_mem_nhds hlog)] with s hs hs'
  rw [← mul_le_mul_iff_right₀ hb]
  apply le_trans (le_of_lt hs')
  rw [← Finset.sum_sdiff_eq_sub (segment_mono hs hab.le),
    ← Finset.sum_sdiff_eq_sub (segment_mono hs hab.le), Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right
    ((mem_segment hs).mp (Finset.mem_sdiff.mp hp).1) (hw.nn p)

/- Subdivide into short intervals with endpoint ratio `≤ 1/t` (for positive `t`). -/
lemma DensityOne.interval (hw : DensityOne w) (ha : 0 < a) (hab : a < b) (ht : t < 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), t * (log b - log a) ≤
      ∑ p ∈ segment s b, w p - ∑ p ∈ segment s a, w p := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos ha (ha.trans hab)) ht
  rw [lt_div_iff₀' (ha.trans hab)] at hn
  induction n generalizing b with
  | zero => simp [not_lt_of_ge hab.le] at hn
  | succ n ih =>
    rcases le_or_gt (b * t) a with h | h
    · exact hw.short ha hab h
    have h' : b * t < b := mul_lt_of_lt_one_right (ha.trans hab) ht
    rw [pow_succ', ← mul_assoc] at hn
    filter_upwards [ih h hn, hw.short (ha.trans h) h' le_rfl] with _ h1 h2
    linarith only [h1, h2]

variable {d : ℕ} {r : ℂ → ℂ}

/- Put the residue-one boundary hypothesis of `Tauberian` in the weight
convention of this proof. Our `w` includes the `log p / p` scale. -/
set_option maxHeartbeats 1600000 in
lemma densityOne (hd : 0 < d) (hw : PrimeAnalytic w r d) :
    DensityOne (fun p ↦ d * w p) := by
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have pp (p : Nat.Primes) : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.prop.pos
  have lp (p : Nat.Primes) : 0 < log p.val := log_pos (by exact_mod_cast p.prop.one_lt)
  let m (p : Nat.Primes) := p.val * (d * w p) / log p.val
  have eq (p : Nat.Primes) : m p * log p.val = p.val * (d * w p) :=
    div_mul_cancel₀ _ (lp p).ne'
  have nn (p : Nat.Primes) : 0 ≤ d * w p := mul_nonneg dp.le (hw.nonneg _)
  have hm : Tauberian.Weight m d := by
    refine ⟨fun p ↦ div_nonneg (mul_nonneg (pp p).le (nn p)) (lp p).le,
      fun p ↦ (div_le_iff₀ (lp p)).mpr ?_, dp.le⟩
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (pp p)).mp (hw.le p)) dp.le
  apply DensityOne.of_boundary nn hm (fun p ↦ (eq p).symm)
  obtain ⟨F, hF, hsum⟩ := hw.hasResidues
  have r1 : r 1 = 1 / d := (hw.boundary 1 rfl).trans (ite_eq_left rfl)
  refine ⟨fun z ↦ d * (F z - r 1 / (z - 1)), fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · change 1 ≤ z.re at hz
    have h := (hF z ((by norm_num : (1 : ℝ) / 2 < 1).trans_le hz)).continuousAt
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.const_mul
    by_cases e : z = 1
    · subst z; exact h
    have rz : r z = 0 := by
      rcases hz.eq_or_lt with hz | hz
      · exact (hw.boundary z hz.symm).trans (ite_eq_right e)
      exact (hsum z hz).1
    simp only [rz, zero_div, sub_zero] at h
    exact h.sub (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr e))
  · have hdz : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    dsimp only
    rw [mul_sub, ← mul_div_assoc, r1, mul_one_div_cancel hdz, sub_add_cancel]
    apply ((hsum z hz).2.mul_left (d : ℂ)).congr_fun
    intro p
    rw [eq, sub_eq_add_neg, add_mul, one_mul, Complex.exp_add, ← Complex.ofReal_exp,
      exp_log (pp p), Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast d]
    ring

lemma exists_aux_prime (hd : 0 < d) (hw : PrimeAnalytic w r d) :
    ∀ᶠ x in atTop, ∃ p : Nat.Primes, x ≤ log p.val ∧ log p.val ≤ 2 * x ∧ w p ≠ 0 := by
  have he := one_lt_exp_iff.mpr (show (0 : ℝ) < 1 from zero_lt_one)
  have hint := (densityOne hd hw).interval zero_lt_one he
    (show (1 : ℝ) / 2 < 1 from one_half_lt_one)
  have ht : Tendsto (fun x ↦ exp (-x)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_neg_atTop_nhds_zero,
      .of_forall fun _ ↦ exp_pos _⟩
  filter_upwards [eventually_ge_atTop 1, ht.eventually hint] with x hx h
  have hs := exp_pos (-x)
  rw [log_exp, log_one, ← Finset.sum_sdiff_eq_sub (segment_mono hs he.le)] at h
  obtain ⟨p, hp, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((lt_of_lt_of_le (by norm_num) h).ne')
  rw [Finset.mem_sdiff, mem_segment hs, mem_segment hs, not_le] at hp
  have lower := log_pos hp.2
  have upper := log_le_log (zero_lt_one.trans hp.2) hp.1
  rw [log_mul hs.ne' (Nat.cast_ne_zero.mpr p.prop.ne_zero), log_exp] at lower upper
  rw [log_exp] at upper
  exact ⟨p, by linarith, by linarith, right_ne_zero_of_mul hw⟩

lemma band (hd : 0 < d) (hw : PrimeAnalytic w r d) (B : Band)
    {c : ℝ} (hc : c < B.logLength / d) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ B.weight s w := by
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨t, ht, hct⟩ : ∃ t : ℝ, t < 1 ∧ d * c < t * B.logLength := by
    have hlim : Tendsto (fun t ↦ t * B.logLength) (𝓝[<] 1) (𝓝 B.logLength) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (show Tendsto id (𝓝 (1 : ℝ)) _ from tendsto_id) (s := Set.Iio 1)).mul_const B.logLength
    exact (eventually_mem_nhdsWithin.and
      (hlim.eventually (lt_mem_nhds ((lt_div_iff₀' dp).mp hc)))).exists
  have dens := densityOne hd hw
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset B.intervals).mpr
    fun i hi ↦ dens.interval (B.pos i hi) (B.lt i hi) ht] with s hs h
  let U (i : ℝ × ℝ) := segment s i.2 \ segment s i.1
  have mem {i} {p} (hp : p ∈ U i) :
      s * p.val ∈ Set.Ioc i.1 i.2 :=
    ⟨lt_of_not_ge (fun h ↦ (Finset.mem_sdiff.mp hp).2 ((mem_segment hs).mpr h)),
      (mem_segment hs).mp (Finset.mem_sdiff.mp hp).1⟩
  have disj : (B.intervals : Set _).PairwiseDisjoint U := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun p hpi hpj ↦ ?_
    rcases B.separated i hi j hj hij with h | h
    · exact (mem hpj).1.not_ge ((mem hpi).2.trans h)
    · exact (mem hpi).1.not_ge ((mem hpj).2.trans h)
  apply (mul_le_mul_iff_right₀ dp).mp
  calc
    d * c ≤ t * B.logLength := hct.le
    _ ≤ ∑ p ∈ B.intervals.biUnion U, d * w p := by
      rw [Band.logLength, Finset.mul_sum, Finset.sum_biUnion disj]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      dsimp only [U]
      rw [Finset.sum_sdiff_eq_sub (segment_mono hs (B.lt i hi).le)]
      exact h i hi
    _ ≤ d * B.weight s w := by
      rw [Band.weight, Finset.mul_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun p _ _ ↦ dens.nn p)
      obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
      exact B.mem_primes.mpr (B.interval_subset hi (Set.Ioc_subset_Icc_self (mem hp)))

end ChebAux

/- Chebotarev input for activation. -/
theorem chebotarev (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (h : FrobAnalytic K) : Chebotarev K where
  band g B := by
    obtain ⟨r, hr⟩ := h g
    exact ChebAux.band Module.finrank_pos hr B
  auxPrime := by
    obtain ⟨r, hr⟩ := h 1
    filter_upwards [(tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).eventually
      (ChebAux.exists_aux_prime Module.finrank_pos hr)] with m hm
    obtain ⟨p, h₁, h₂, hp⟩ := hm
    refine ⟨p, h₁, h₂, ?_⟩
    by_contra hsplit
    exact hp (by rw [primeWeight, mass_one, ite_eq_right hsplit, zero_mul])

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/FrobRestrict.lean -/
section

/- # Frobenius and restriction

If `v` is unramified, its Frobenius fixes an embedded subfield iff
the restricted place has absolute inertia degree one. -/

open Filter NumberField OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K]

variable (K) in
lemma eventually_unramified :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v ∈ pPlaces K p.val, v.e = 1 := by
  -- Cf. OAI.NumberTheory.Transcendence.Arith.Local.Frob (`eventually_inertia_le`).
  have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [ht.eventually (eventually_gt_atTop (discr K).natAbs)] with p hp v hv
  have hnd : ¬ (p.val : ℤ) ∣ discr K := by
    rw [Int.natCast_dvd]
    exact fun he => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) he)
  have hun := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp p.property)).mp hnd
  exact hun.ramificationIdx_eq_one ⟨by rw [v.under_int, mem_pPlaces_iff.mp hv]⟩

variable [IsGalois ℚ K] {v : FinPlace K} {g h : Gal(K/ℚ)}

lemma exists_isFrob (hv : v.e = 1) :
    ∃ g, IsFrob v g := by
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) v.asIdeal
  refine ⟨g, hv, fun x => ?_⟩
  change g • x - x ^ Ideal.absNorm (v.asIdeal.under ℤ) ∈ v.asIdeal
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact hg x

lemma IsFrob.unique (hg : IsFrob v g) (hh : IsFrob v h) :
    g = h := by
  have : Algebra.IsUnramifiedAt ℤ v.asIdeal := Ideal.ramificationIdx_eq_one_iff.mp hg.1
  have hg' : IsArithFrobAt ℤ g v.asIdeal := by
    intro x
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact hg.2 x
  have hh' : IsArithFrobAt ℤ h v.asIdeal := by
    intro x
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact hh.2 x
  have he := hg'.eq_of_isUnramifiedAt hh' (v.asIdeal.primeCompl_le_nonZeroDivisors)
  have : FaithfulSMul Gal(K/ℚ) (𝓞 K) := IsGaloisGroup.faithful ℤ
  exact FaithfulSMul.eq_of_smul_eq_smul fun x : 𝓞 K => DFunLike.congr_fun he x

lemma IsFrob.eq_relative [Algebra k K] [IsGalois k K] (hg : IsFrob v g)
    (hf : (v.comap (algebraMap k K)).f = 1)
    (x : Gal(K/k)) (hx : IsArithFrobAt (𝓞 k) x v.asIdeal) :
    g = x.restrictScalars ℚ := by
  have hc : Nat.card (𝓞 k ⧸ v.asIdeal.under (𝓞 k)) = v.resPrime.val := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    change Ideal.absNorm (v.comap (algebraMap k K)).asIdeal = _
    rw [FinPlace.absNorm_eq, hf, FinPlace.resPrime_comap, pow_one]
  refine hg.unique ⟨hg.1, fun y => ?_⟩
  rw [← hc]
  exact hx y

lemma IsFrob.fixes_iff (hg : IsFrob v g) (i : k →+* K) :
    (∀ x, g (i x) = i x) ↔ (v.comap i).f = 1 := by
  constructor
  · intro h
    rw [← pow_fixed_iff]
    intro x
    rw [FinPlace.resPrime_comap, FinPlace.mem_comap_asIdeal, map_sub, map_pow]
    let y := RingOfIntegers.mapRingHom i x
    have he : g • y = y := Subtype.ext (h _)
    simpa only [he] using hg.2 y
  · intro hf
    let := i.toAlgebra
    have : IsGalois k K := IsGalois.tower_top_of_isGalois ℚ k K
    have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    obtain ⟨g', hg'⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 k) Gal(K/k) v.asIdeal
    rw [hg.eq_relative hf g' hg']
    exact fun x => g'.commutes x

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/FrobZeta.lean -/
section

/- # Frobenius Dirichlet series and the subfield zeta functions

We show that for **any** number field `k` embedded into the Galois
extension `K/ℚ`, summing the Frobenius residue functions (w.r.t. `K`)
over `g` fixing `k` gives, up to the degree factor, the residue function for
the Dirichlet series detecting degree-one primes of `k`.

For an off-line zeta zero of `k`, this will give a pole of at least one
of the Frobenius Dirichlet series. Thus no separate normal-closure
transfer via Artin functions is needed. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Finset Filter Module OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Prime.PIT
open scoped Classical

variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K]
  [IsGalois ℚ K] [Fintype Gal(K/ℚ)]

/- Push down a linear combination of Frobenius masses along a
subfield `k`. If at each place the Frobenius weight `C g` equals
the given `W` of the restricted place (or zero away from degree
one), we get the degree-one prime sum for `W`. -/
lemma eventually_sum_ones (i : k →+* K)
    (C : Gal(K/ℚ) → ℂ) (W : FinPlace k → ℂ)
    (h : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ v ∈ pPlaces K p.val, ∀ g, IsFrob v g →
        C g = if (v.comap i).f = 1 then W (v.comap i) else 0) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∑ u ∈ ones k p, W u = finrank ℚ k * ∑ g, C g * mass g p := by
  filter_upwards [h, eventually_unramified K, eventually_unramified k] with p hp hK hk
  let F := fun u : FinPlace k => if u.f = 1 then W u else 0
  have hsum : ∑ g, C g * mass g p =
      ∑ v ∈ pPlaces K p.val, (v.place.weight : ℂ) * F (v.comap i) := by
    simp only [mass, frobPlaces, Complex.ofReal_sum, mul_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨g, hg⟩ := exists_isFrob (hK v hv)
    rw [sum_eq_single g, ite_eq_left hg, mul_comm, hp v hv g hg]
    · intro g' _ hne
      have : ¬IsFrob v g' := fun hf => hne (hf.unique hg)
      simp [this]
    · simp
  rw [hsum, weight_push, mul_sum, ones, sum_filter]
  refine sum_congr rfl fun u hu => ?_
  unfold F
  split
  · rename_i hf
    rw [← mul_assoc]
    have hd : (finrank ℚ k : ℂ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
    simp [Place.weight, FinPlace.deg, hk u hu, hf, hd]
  · simp

theorem frobZeta (i : k →+* K)
    {r : Gal(K/ℚ) → ℂ → ℂ}
    (hr : ∀ g, PrimeAnalytic (primeWeight g) (r g) (finrank ℚ K)) :
    HasResidues (fun p => ((ones k p).card : ℂ) * dLog p)
      (fun s => finrank ℚ k * ∑ g, if ∀ x, g (i x) = i x then r g s else 0) := by
  let C (g : Gal(K/ℚ)) : ℂ := if ∀ x, g (i x) = i x then 1 else 0
  have hsum := eventually_sum_ones i C (fun _ => 1)
    (Eventually.of_forall fun _ v _ g hg => by simp only [C, hg.fixes_iff i])
  have h : HasResidues (fun p => finrank ℚ k * ∑ g, C g * primeWeight g p)
      (fun s => finrank ℚ k * ∑ g, C g * r g s) :=
    (HasResidues.sum fun g _ => (hr g).hasResidues.mul (C g)).mul _
  have he (g) (s) : C g * r g s = if ∀ x, g (i x) = i x then r g s else 0 := by
    simp [C]
  simp only [he] at h
  refine h.congr_cofinite ?_
  filter_upwards [hsum] with p hp
  simp only [sum_const, nsmul_eq_mul, mul_one] at hp
  simp only [primeWeight, Complex.ofReal_mul, hp, mul_assoc, sum_mul]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/FrobExpansion.lean -/
section

/- # Frobenius: expansion in Hecke characters

Compute the Frobenius prime weights, outside a finite set, using
Hecke characters over a cyclic subextension. We use the abelian
orthogonality lemma and adapt the finite-level Frobenius argument
from `Transcendence.PeriodRelations.Frobenius.Chebotarev.CyclicPreimages`.

Idea: for `g`, take the cyclic fixed field `L` and all characters `i`
of `Gal(K/L)`, with corresponding Hecke characters `χ i`. On a prime
of norm `p` in `L`, the Hecke Euler coefficient evaluates `i` on the
Frobenius of any prime above it in `K`. Summing over `i`, weighted
by its value at the inverse of `g`, selects exactly Frobenius `g`.
Conversely, a prime in `K` with Frobenius `g` lies over a prime in `L`
of norm `p`. Thus we can apply the weight pushforward formula
`eventually_sum_ones`. As usual this description excludes finitely
many `p`. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Finset Filter Module NumberField
open OAI.NumberTheory.Transcendence Arith Local PeriodRelations.Frobenius Chebotarev.Abelian
open scoped Classical

local instance (priority := high) instAlgebraToModule.{u_1, u_2} :
    {R : Type u_1} → {A : Type u_2} → {x : CommSemiring R} → {x_1 : Semiring A} → [Algebra R A] → Module R A :=
  @Algebra.toModule

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [IsGalois ℚ K]

open IntermediateField in
omit [IsGalois ℚ K] in
/- Take the fixed field of the cyclic group generated by `g`. -/
lemma abelian_subextension (g : Gal(K/ℚ)) :
    ∃ L : IntermediateField ℚ ℂ, ∃ h : L ≤ K, NumberField L ∧
      letI := incAlg h
      IsMulCommutative Gal(K/L) ∧ ∃ x : Gal(K/L), x.restrictScalars ℚ = g := by
  let H := Subgroup.zpowers g
  let L := (fixedField H).map K.val
  have h : L ≤ K := by
    rintro _ ⟨x, -, rfl⟩
    exact x.prop
  let := incAlg h
  refine ⟨L, h, NumberField.of_tower ℚ K L, ?_, ?_⟩
  · have hmem (x : Gal(K/L)) : x.restrictScalars ℚ ∈ H := by
      rw [← fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
      intro a ha
      exact x.commutes ⟨a, a, ha, rfl⟩
    refine ⟨⟨fun x y => AlgEquiv.restrictScalars_injective ℚ ?_⟩⟩
    change x.restrictScalars ℚ * y.restrictScalars ℚ =
      y.restrictScalars ℚ * x.restrictScalars ℚ
    obtain ⟨i, hi⟩ := hmem x
    obtain ⟨j, hj⟩ := hmem y
    rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]
  · refine ⟨{ g with commutes' := ?_ }, rfl⟩
    rintro ⟨_, a, ha, rfl⟩
    exact (mem_fixedField_iff H a).mp ha g (Subgroup.mem_zpowers g)

section
variable [NumberField L] (h : L ≤ K) [(GKrel L K).Normal]

/- Bridge to pointed geometric Frobenius. -/
lemma IsFrob.lift {v : FinPlace K} {g} (hg : IsFrob v g)
    (hf : (v.comap (inc h)).f = 1) :
    letI := incAlg h
    ∃ σ ∈ Frobs (v.comap (inc h)), g = ((restrictRel h σ)⁻¹).restrictScalars ℚ := by
  let := incAlg h
  have : IsGalois L K := galoisRel h
  obtain ⟨ι, he⟩ := exists_finPlace K v
  obtain ⟨σ, hσ⟩ := exists_geoFrobK L ι
  refine ⟨σ, ⟨v.resPrime, ι, ?_, hσ⟩, ?_⟩
  · simpa only [he] using (comap_finPlace ι h).symm
  · apply hg.eq_relative hf
    simpa only [he, map_inv] using isArithFrobAt_restrictRel h ι σ⁻¹ (by rwa [inv_inv])

end

open scoped IsMulCommutative in
lemma finite_dual (G : Type) [Group G] [IsMulCommutative G] [Finite G] :
    Finite (G →* (↥qbar)ˣ) :=
  (Nat.card_pos_iff.mp
    (by rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]; exact Nat.card_pos)).2

/- Frobenius mass is, up to the degree factor, a linear combination of
Hecke characters' degree-one prime weights, with the trivial-character
part of total coefficient 1. -/
theorem frobExpansion [CFT.Reciprocity] (g : Gal(K/ℚ)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L)
      (I : Type) (_ : Fintype I) (χ : I → CFT.Hecke L) (c : I → ℂ),
      (∑ i, if χ i = 1 then c i else 0) = 1 ∧
      ∀ᶠ p : Nat.Primes in cofinite,
        ∑ i, c i * CharacterSums.weight (χ i) p = finrank ℚ K * (mass g p : ℂ) := by
  obtain ⟨L, h, hL, hc, x, hx⟩ := abelian_subextension g
  let := incAlg h
  have : IsGalois L K := IsGalois.tower_top_of_isGalois ℚ _ _
  have : (GKrel L K).Normal := (normal_GKrel_iff h).mpr inferInstance
  have ho : IsOpen ((restrictRel h).ker : Set (GK L)) := by
    rw [ker_restrictRel]
    exact isOpen_GKrel
  have := finite_dual Gal(K/L)
  let := Fintype.ofFinite (Gal(K/L) →* (↥qbar)ˣ)
  let χ := ψ (restrictRel h) ho
  let c := (eval · x⁻¹)
  refine ⟨L, hL, _, inferInstance, χ, c, ?_, ?_⟩
  · simp [χ, c, ψ_eq_one _ (restrictRel_surjective h) ho, eval]
  let C (g' : Gal(K/ℚ)) : ℂ := if g' = g then (Nat.card Gal(K/L) : ℂ) else 0
  let W u := ∑ i, c i * ((χ i).euler u : ℂ)
  have hloc : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ v ∈ pPlaces K p.val, ∀ g', IsFrob v g' →
        C g' = if (v.comap (inc h)).f = 1 then W (v.comap (inc h)) else 0 := by
    have hu := eventually_all.mpr (fun i => (χ i).eventually_unramified)
    filter_upwards [((eventually_cofinite.mp hu).image FinPlace.resPrime).compl_mem_cofinite]
      with p hp v hv g' hg
    split
    · rename_i hf
      have huv : ∀ i, (χ i).Unramified (v.comap (inc h)) :=
        of_not_not fun hn => hp ⟨_, hn, by simp [mem_pPlaces_iff.mp hv]⟩
      obtain ⟨σ, hσ, rfl⟩ := hg.lift h hf
      dsimp only [W, χ, c, C]
      rw [local_sum _ ho _ _ huv σ hσ, ← hx,
        (AlgEquiv.restrictScalars_injective ℚ).eq_iff, inv_eq_iff_eq_inv]
    · rename_i hf
      refine ite_eq_right ?_
      rintro rfl
      exact hf ((hg.fixes_iff _).mp (by rw [← hx]; exact x.commutes))
  let := Fintype.ofFinite Gal(K/ℚ)
  filter_upwards [eventually_sum_ones _ C W hloc] with p hp
  simp only [CharacterSums.weight, mul_sum]
  rw [sum_comm, hp, ← finrank_mul_finrank ℚ L K, ← IsGalois.card_aut_eq_finrank L K]
  simp [C, mul_assoc]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Hecke.lean -/
section

-- We also need the internal explicit difference with log derivative.

/- # The degree-one prime series for Hecke characters

`hecke_hasResidues`, `hecke_residue`: the prime series with weight at
`p` given by the sum of Euler coefficients at primes of norm `p` times
`(p-1)/p² * log p` (exponent `1-s` on `p`, as in `HasResidues`) has
a simple-pole meromorphic continuation in `Re s > 1 / 2`. Its residues are
minus the orders of the Hecke L-function; in `Re s ≥ 1` these vanish
except for the trivial character at 1.

See `OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums` for the boundary analysis. We need
to reach inside the critical strip: on any closed half-plane of real
part `≥ 1 / 2 + 2ε` the correction for excluding higher degrees and
higher powers is dominated by a sum of `p⁻¹⁻²ᵋ`. The adjustment in
our prime series by `1 - 1/p` is another convergent correction. -/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter OAI.NumberTheory.Transcendence Arith PeriodRelations.Frobenius.CharacterSums
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] (χ : CFT.Hecke K)

-- place, `d` is the Euler denominator `1 - x`, and `error` is the
-- correction (to subtract from its log derivative) for higher powers
-- or higher residue degree. These errors are summed over places above
-- each `p` into `term`, then over `p` into `E`. `res` is minus the
-- order of the L-function; `F_sum` supplies the Dirichlet series in
-- the right half-plane after error subtraction.

local instance instThesisAssemblyStepLTheory :
    Thesis.LTheory :=
  @Thesis.assemblyStepLTheory

namespace HeckePrimeAux

section Error

open Arith.Prime.PIT.Analytic (normReal norm_two norm_eq norm_pos card_bound)

-- A uniform lower bound for all the Euler denominators.
private def lower : ℝ := 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))

private lemma lower_pos : 0 < lower :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

private lemma lower_le_d (v : FinPlace K) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    lower ≤ ‖d χ v s‖ := by
  have h := norm_add_le (d χ v s) (x χ v s)
  rw [show d χ v s + x χ v s = 1 by simp [d], norm_one] at h
  exact sub_le_iff_le_add.mpr (h.trans (by
    gcongr
    exact (x_bound χ v hs).trans
      (Real.rpow_le_rpow_of_nonpos (by norm_num) (norm_two v) (by norm_num))))

private lemma bound_error {ε : ℝ} (hε : 0 < ε) (v : FinPlace K) {s : ℂ}
    (hs : 1 / 2 + 2 * ε ≤ s.re) :
    ‖error χ v s‖ ≤ 1 / ε / lower * (v.resPrime.val : ℝ) ^ (-1 - 2 * ε) := by
  let j : ℕ := if v.f = 1 then 2 else 1
  have hl := lower_pos
  have hv := norm_pos v
  have hp : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  rw [error, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_two v]))]
  calc
    _ ≤ normReal v ^ ε / ε * (normReal v ^ (-(1 / 2 + 2 * ε))) ^ j / lower := by
      gcongr
      · exact Real.log_le_rpow_div hv.le hε
      · exact x_bound χ v hs
      · exact lower_le_d χ v (by linarith)
    _ = 1 / ε / lower * normReal v ^ (ε + -(1 / 2 + 2 * ε) * (j : ℝ)) := by
      rw [Real.rpow_add hv, Real.rpow_mul_natCast hv.le]; ring
    _ ≤ _ := by
      rw [norm_eq, ← Real.rpow_natCast_mul (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp.le ?_)
        (by positivity)
      unfold j
      split
      · next h => rw [h]; push_cast; linarith
      · have : 2 ≤ (v.f : ℝ) := by
          exact_mod_cast (show 2 ≤ v.f by have := v.f_pos; omega)
        push_cast
        nlinarith

set_option maxHeartbeats 1600000 in
private lemma analyticAt_E {s : ℂ} (hs : 1 / 2 < s.re) : AnalyticAt ℂ (E χ) s := by
  obtain ⟨ε, hε, hsε⟩ : ∃ ε : ℝ, 0 < ε ∧ 1 / 2 + 2 * ε < s.re :=
    ⟨(s.re - 1 / 2) / 4, by linarith, by linarith⟩
  have hU : IsOpen {z : ℂ | 1 / 2 + 2 * ε < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  let majorant (p : Nat.Primes) := 1 / ε / lower * (p.val : ℝ) ^ (-1 - 2 * ε)
  have hsum : Summable majorant :=
    ((Real.summable_nat_rpow.mpr (by linarith)).subtype Nat.Prime).mul_left _
  refine (Complex.differentiableOn_tsum_of_summable_norm (F := term χ)
    (hsum.mul_left (Module.finrank ℚ K : ℝ)) ?_ hU ?_).analyticAt (hU.mem_nhds hsε)
  · intro p
    refine DifferentiableOn.fun_sum fun v _ => ?_
    have hx : Differentiable ℂ (x χ v) :=
      differentiable_const _ |>.mul ((differentiable_id.neg.mul (differentiable_const _)).cexp)
    have hd : Differentiable ℂ (d χ v) := (differentiable_const _).add hx.neg
    have hn : Differentiable ℂ (fun z => (Real.log (normReal v) : ℂ) *
        (x χ v z) ^ (if v.f = 1 then 2 else 1 : ℕ)) :=
      (differentiable_const _).mul (hx.pow _)
    refine hn.differentiableOn.div hd.differentiableOn ?_
    intro z (hz : 1 / 2 + 2 * ε < z.re)
    exact norm_pos_iff.mp (lower_pos.trans_le (lower_le_d χ v (by linarith)))
  · intro p z (hz : 1 / 2 + 2 * ε < z.re)
    refine (norm_sum_le_of_le _ (n := fun _ => majorant p) (fun v hv => ?_)).trans ?_
    · have he : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
      exact he ▸ bound_error χ hε v hz.le
    rw [Finset.sum_const, nsmul_eq_mul]
    have := lower_pos
    exact mul_le_mul_of_nonneg_right (card_bound K p) (by unfold majorant; positivity)

end Error

section Log

-- `HasResidues` uses the value of the regular part at the center,
-- so we need the constant term of the Laurent expansion at every point.
private def regular (s : ℂ) :=
  limUnder (𝓝[≠] s) (fun z => logDeriv (L χ)⁻¹ z - res χ s / (z - s))

private lemma res_eq_zero {s : ℂ} (hne : L χ s ≠ 0) :
    res χ s = 0 := by
  have hnf : MeromorphicNFAt (L χ) s := χ.L_meromorphicNFAt ∅ s
  simp [res, hnf.meromorphicOrderAt_eq_zero_iff.mpr hne]

private lemma regular_eq {s : ℂ} (hne : L χ s ≠ 0) :
    regular χ s = logDeriv (L χ)⁻¹ s := by
  have hnf : MeromorphicNFAt (L χ) s := χ.L_meromorphicNFAt ∅ s
  have ha : AnalyticAt ℂ (L χ) s := hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    (hnf.meromorphicOrderAt_eq_zero_iff.mpr hne).ge
  have hc : ContinuousAt (logDeriv (L χ)⁻¹) s :=
    ((ha.inv hne).deriv.div (ha.inv hne) (inv_ne_zero hne)).continuousAt
  simpa [regular, res_eq_zero χ hne] using
    (continuousAt_iff_punctured_nhds.mp hc).limUnder_eq

private lemma analytic_regular_sub (s : ℂ) :
    AnalyticAt ℂ (fun z => regular χ z - res χ s / (z - s)) s := by
  have hm : MeromorphicAt (L χ) s := χ.L_meromorphicAt ∅ s
  have hEq : logDeriv (L χ)⁻¹ =ᶠ[𝓝[≠] s] regular χ := by
    have ho : meromorphicOrderAt (L χ) s ≠ ⊤ := by rw [order_eq]; simp
    filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).mp ho]
      with z hz using (regular_eq χ hz).symm
  have hm' : MeromorphicAt (regular χ) s :=
    (hm.inv.deriv.div hm.inv).congr hEq
  refine MeromorphicAt.analyticAt (hm'.sub (by fun_prop)) ?_
  obtain ⟨g, hg, he⟩ := pole χ s
  have ht : Tendsto (fun z => logDeriv (L χ)⁻¹ z - res χ s / (z - s))
      (𝓝[≠] s) (𝓝 (g s)) := by
    apply (continuousAt_iff_punctured_nhds.mp hg).congr'
    filter_upwards [he] with z hz
    rw [hz]
    ring
  have hreg : regular χ s = g s := ht.limUnder_eq
  rw [continuousAt_iff_punctured_nhds, sub_self, div_zero, sub_zero, hreg]
  exact ht.congr' (hEq.sub (EventuallyEq.refl ..))

end Log

private def series (s : ℂ) : ℂ := regular χ s - E χ s

private theorem series_sub {s : ℂ} (hs : 1 / 2 < s.re) :
    AnalyticAt ℂ (fun z => series χ z - res χ s / (z - s)) s := by
  simp_rw [series, sub_right_comm _ (E χ _)]
  exact (analytic_regular_sub χ s).sub (analyticAt_E χ hs)

private theorem series_sum {s : ℂ} (hs : 1 < s.re) :
    res χ s = 0 ∧ HasSum (fun p => summand (weight χ) p s) (series χ s) := by
  have h : L χ s ≠ 0 := χ.L_ne_zero ∅ hs
  refine ⟨res_eq_zero χ h, ?_⟩
  rw [series, regular_eq χ h]
  exact F_sum χ hs

private theorem summand_diff (a : Nat.Primes → ℂ) (p : Nat.Primes) (s : ℂ) :
    a p * dLog p * Complex.exp ((1 - s) * Real.log p.val) =
      summand a p s - summand a p (s + 1) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have he : Complex.exp (Real.log p.val) = (p.val : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hp, Complex.ofReal_natCast]
  have hp' : (p.val : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [summand, summand, neg_add_rev, add_mul, neg_one_mul, Complex.exp_add, Complex.exp_neg, he,
    show 1 - s = 1 + -s from sub_eq_add_neg _ _, add_mul, one_mul, Complex.exp_add, he, dLog]
  push_cast
  field_simp

end HeckePrimeAux

open HeckePrimeAux

/- The Dirichlet series on degree-one primes from Euler coefficients of a Hecke
character (including the `1-1/p` adjustment) has a simple-pole meromorphic
continuation to the half-plane of real part greater than one half, with
residues minus the orders of the corresponding L-function. -/
theorem hecke_hasResidues :
    HasResidues (fun p => weight χ p * dLog p)
      (fun s => -((meromorphicOrderAt (χ.L ∅) s).untop₀ : ℂ)) := by
  suffices HasResidues (fun p => weight χ p * dLog p) (fun s => (res χ s : ℂ)) by
    simpa only [res, L, Int.cast_neg] using this
  refine ⟨fun s => series χ s - series χ (s + 1), fun s hs => ?_, fun s hs => ?_⟩
  · simp_rw [sub_right_comm _ (series χ (_ + 1))]
    have h : 1 < (s + 1).re := by simp; linarith
    have ha : AnalyticAt ℂ (series χ) (s + 1) := by
      simpa [(series_sum χ h).1] using series_sub χ (lt_trans (by norm_num) h)
    exact (series_sub χ hs).sub (ha.comp (f := fun z => z + 1) (by fun_prop))
  · have h : 1 < (s + 1).re := by simp; linarith
    refine ⟨by simp [(series_sum χ hs).1], ?_⟩
    simp_rw [summand_diff]
    exact (series_sum χ hs).2.sub (series_sum χ h).2

/- The boundary normalization of the residues in `hecke_hasResidues`. -/
theorem hecke_residue {s : ℂ} (hs : 1 ≤ s.re) :
    -((meromorphicOrderAt (χ.L ∅) s).untop₀ : ℂ) =
      if s = 1 ∧ χ = 1 then 1 else 0 := by
  rw [← Int.cast_neg]
  change (res χ s : ℂ) = _
  by_cases h : s = 1
  · subst s; simp [res_one]
  · simp [h, res_eq_zero χ (nonvanishing χ hs h)]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/FrobHecke.lean -/
section

/- # Analytic continuation for the Frobenius prime weights -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Finset Filter Module
open scoped Classical

/- For all `g`, the prime Dirichlet series `D_g` has a simple-pole
meromorphic continuation to `Re s > 1/2`, with the only pole on
`Re s ≥ 1` at 1, of residue `1/[K:ℚ]`. -/
theorem frobAnalytic (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K] :
    FrobAnalytic K := by
  intro g
  have := classFieldTheory
  obtain ⟨L, hL, I, hI, χ, c, hmain, hexp⟩ := frobExpansion g
  let a := (finrank ℚ K : ℂ)⁻¹
  have h := (HasResidues.sum (t := univ)
    (fun i _ => (hecke_hasResidues (χ i)).mul (c i))).mul a
  refine ⟨_, h.congr_cofinite ?_, ?_, primeWeight_nonneg g, primeWeight_le g⟩
  · filter_upwards [hexp] with p hp
    simp only [primeWeight, Complex.ofReal_mul, ← mul_assoc, ← sum_mul, hp]
    have hd : (finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
    rw [inv_mul_cancel₀ hd, one_mul]
  · intro s hs
    simp only [hecke_residue _ hs.ge]
    by_cases he : s = 1
    · simp [he, a, hmain]
    · simp [he]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Gaussian/Contour.lean -/
section

/- # Shift over a fixed finite rectangle

Uses `Rectangle.residues`. The only global bound on the
meromorphic input we use is on the line at 2, automatic from
absolute convergence there. On the compact rectangle boundary a
bound is also automatic, because we use pole-free edges.

The rectangle is chosen separately (common across a finite family
of prime weights). It does not vary with logarithmic scale `T`. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

/- The rectangle with left edge at `a`, right at 2, height from
`-H` to `H`. `S` includes all poles there with nonzero residue; we
also allow dummy points of zero residue. -/
structure GoodBox (F r : ℂ → ℂ) (S : Finset ℂ) (δ c a H : ℝ) : Prop where
  left : a ∈ Icc (1 / 2) (1 / 2 + δ)
  width : a < 2
  pos : 0 < H
  high : 32 ≤ c * H ^ 2
  interior (z : ℂ) (hz : z ∈ S) : z.re ∈ Ioo a 2 ∧ z.im ∈ Ioo (-H) H
  regular (z : ℂ) (hx : z.re ∈ Icc a 2) (hy : z.im ∈ Icc (-H) H) (hz : z ∉ S) :
    DifferentiableAt ℂ F z
  residue (z : ℂ) (hz : z ∈ S) :
    Tendsto (fun s => F s * (s - z)) (𝓝[≠] z) (𝓝 (r z))

open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle
open Complex (I)

variable {F r : ℂ → ℂ} {S : Finset ℂ} {δ c a H T t : ℝ}

private lemma GoodBox.eval (B : GoodBox F r S δ c a H) (v t : ℝ) :
    boundaryIntegral (fun z => F z * kernel v t z) a 2 (-H) H = ∑ z ∈ S, r z * kernel v t z := by
  apply residues
  · intro z hz
    exact Complex.mem_reProdIm.mpr (B.interior z hz)
  · intro z hz
    have hm := Complex.mem_reProdIm.mp hz.1
    rw [uIcc_of_le B.width.le, uIcc_of_le (by linarith [B.pos] : -H ≤ H)] at hm
    exact ((B.regular z hm.1 hm.2 hz.2).mul (differentiable_kernel _ _ z)).differentiableWithinAt
  · intro z hz
    refine ((B.residue z hz).mul
      ((differentiable_kernel _ _ z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
    exact Eventually.of_forall fun s => mul_right_comm (F s) _ _

private lemma edge {p q : ℝ} (hpq : p ≤ q) (z : ℝ → ℂ) (d : ℂ)
    (hz : Continuous z)
    (hF : ∀ x ∈ Icc p q, DifferentiableAt ℂ F (z x))
    (hk : ∀ T t : ℝ, Window δ c T t → ∀ x ∈ Icc p q,
      ‖kernel (c * T) t (z x)‖ ≤ err δ T) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖(∫ x in p..q, F (z x) * kernel (c * T) t (z x)) / d‖ ≤ C * err δ T := by
  have hc : ContinuousOn (fun x => F (z x)) (Icc p q) :=
    fun x hx => ((hF x hx).continuousAt.comp hz.continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨M * |q - p| / ‖d‖, fun T t ht => ?_⟩
  rw [norm_div, div_mul_eq_mul_div, mul_right_comm M]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [uIoc_of_le hpq] at hx
  have hx' := Ioc_subset_Icc_self hx
  rw [norm_mul]
  exact mul_le_mul (hM x hx') (hk T t ht x hx') (norm_nonneg _)
    ((norm_nonneg _).trans (hM x hx'))

private lemma GoodBox.bound_verticalEdge (B : GoodBox F r S δ c a H) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖verticalEdge (fun z => F z * kernel (c * T) t z) a (-H) H‖ ≤ C * err δ T := by
  refine edge (by linarith [B.pos] : -H ≤ H) (xy a) _ (by unfold xy; fun_prop) ?_ ?_
  · intro y hy
    apply B.regular _ (by simp [B.width.le]) (by simpa)
    intro h
    simpa using (B.interior _ h).1.1
  · intro T t ht y _
    exact ht.left (by simpa using B.left)

private lemma GoodBox.bound_horizontalEdge (B : GoodBox F r S δ c a H) {y : ℝ} (hy : |y| = H) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖horizontalEdge (fun z => F z * kernel (c * T) t z) y a 2‖ ≤ C * err δ T := by
  refine edge B.width.le (fun x => xy x y) _ (by unfold xy; fun_prop) ?_ ?_
  · intro x hx
    apply B.regular _ (by simpa) (by simpa using abs_le.mp hy.le)
    intro h
    exact hy.not_lt (abs_lt.mpr (by simpa using (B.interior _ h).2))
  · intro T t ht x hx
    refine (ht.high ?_ ?_).trans (mul_le_of_le_one_right (err_nonneg _ _) ?_)
    · simpa using (show x ∈ Icc (1 / 2) 2 from ⟨B.left.1.trans hx.1, hx.2⟩)
    · rw [xy_im, ← sq_abs, hy]
      exact B.high
    · rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

variable {w : Nat.Primes → ℝ}

private lemma AtTwo.bound_tails (h : AtTwo F w) (hp : 0 < H) (hH : 32 ≤ c * H ^ 2) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖vertical (fun z => F z * kernel (c * T) t z) -
        verticalEdge (fun z => F z * kernel (c * T) t z) 2 (-H) H‖ ≤ C * err δ T := by
  refine ⟨(∫ y in (Ioc (-H) H)ᶜ, massTwo w * Real.exp (-(1 / 2) * y ^ 2)) /
    ‖(2 * π : ℂ)‖, fun T t ht => ?_⟩
  unfold vertical verticalEdge xy
  simp only [Complex.ofReal_ofNat]
  rw [intervalIntegral.integral_of_le (by linarith),
    ← integral_add_compl (measurableSet_Ioc (a := -H) (b := H))
      (h.integrable_vertical ht.var_pos t),
    ← sub_div, add_sub_cancel_left, norm_div, div_mul_eq_mul_div, ← integral_mul_const]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine norm_integral_le_of_norm_le
    (((integrable_exp_neg_mul_sq ?_).const_mul _).mul_const _).restrict ?_
  · norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with y hy
    have hy' : H ≤ |y| := le_of_not_gt (fun hlt =>
      hy (Ioo_subset_Ioc_self (abs_lt.mp hlt)))
    rw [norm_mul, mul_right_comm, mul_assoc]
    refine mul_le_mul (h.bound (by simp)) ?_ (norm_nonneg _) (massTwo_nonneg w)
    have hi : 32 ≤ c * y ^ 2 := hH.trans <|
      mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ hp.le hy' 2) ht.cpos.le
    simpa using ht.high (z := 2 + y * I) (by norm_num) (by simpa)

/- Finite-height contour shift. -/
lemma GoodBox.shift (B : GoodBox F r S δ c a H) (h : AtTwo F w) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖(∑ z ∈ S, r z * kernel (c * T) t z) -
        vertical (fun z => F z * kernel (c * T) t z)‖ ≤ C * err δ T := by
  obtain ⟨L, hL⟩ := B.bound_verticalEdge
  obtain ⟨P, hP⟩ := B.bound_horizontalEdge (abs_of_pos B.pos)
  obtain ⟨N, hN⟩ := B.bound_horizontalEdge ((abs_neg H).trans (abs_of_pos B.pos))
  obtain ⟨R, hR⟩ := h.bound_tails (δ := δ) B.pos B.high
  refine ⟨(R + L) + (N + P), fun T t ht => ?_⟩
  rw [← B.eval, boundaryIntegral, add_sub_right_comm, sub_right_comm, add_mul, add_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ?_ (hL T t ht)))
    ((norm_sub_le _ _).trans (add_le_add (hN T t ht) (hP T t ht))))
  rw [norm_sub_rev]
  exact hR T t ht

/- Pure Gaussian explicit formula, lower bound, allowing truncation
to any finite prime set containing the narrow log window. -/
lemma GoodBox.lower (B : GoodBox F r S δ c a H) (h : AtTwo F w) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t → ∀ s : Finset Nat.Primes,
      (∀ p ∉ s, δ * T / 20000 ≤ |Real.log p.val - t|) →
      ∑ z ∈ S, (r z * kernel (c * T) t z).re ≤
        (∑ p ∈ s, w p * density (c * T) (Real.log p.val - t)) + C * err δ T := by
  obtain ⟨C, hC⟩ := B.shift h
  refine ⟨massTwo w + C, fun T t ht s hs => ?_⟩
  have hreal := (Complex.re_le_norm _).trans (hC T t ht)
  rw [Complex.sub_re, Complex.re_sum, sub_le_iff_le_add'] at hreal
  rw [add_mul, ← add_assoc]
  exact hreal.trans (add_le_add_left (h.vertical_le ht.var_pos (err_nonneg _ _) s
    (fun p hp => ht.density_tail _ (hs p hp))) _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Gaussian/Smoothing.lean -/
section

/- # Smoothing and truncation

Integrate the pure Gaussian estimate over an interval, using a
single finite prime cutoff throughout. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

private lemma integrate {w : Nat.Primes → ℝ} {r : ℂ → ℂ}
    {S : Finset ℂ} {s : Finset Nat.Primes} {v t E b : ℝ}
    (hb : 0 ≤ b)
    (h : ∀ y ∈ Icc 0 b,
      ∑ z ∈ S, (r z * kernel v (t + y) z).re ≤
        (∑ p ∈ s, w p * density v (Real.log p.val - (t + y))) + E) :
    ∑ z ∈ S, (r z * intervalFactor b z * kernel v t z).re ≤
      (∑ p ∈ s, w p * weight b v (Real.log p.val - t)) + b * E := by
  have hi (z : ℂ) : IntervalIntegrable (fun y => (r z * kernel v (t + y) z).re)
      volume 0 b := Continuous.intervalIntegrable (by unfold kernel; fun_prop) _ _
  have hd (p : Nat.Primes) : IntervalIntegrable
      (fun y => w p * density v (Real.log p.val - (t + y))) volume 0 b :=
    Continuous.intervalIntegrable
      (continuous_const.mul ((continuous_density v).comp' (by fun_prop))) _ _
  have his : IntervalIntegrable (fun y => ∑ z ∈ S, (r z * kernel v (t + y) z).re)
      volume 0 b := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum S (fun z _ => hi z)
  have hds : IntervalIntegrable
      (fun y => ∑ p ∈ s, w p * density v (Real.log p.val - (t + y))) volume 0 b := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum s (fun p _ => hd p)
  have hx := intervalIntegral.integral_mono_on hb his (hds.add intervalIntegrable_const) h
  rw [intervalIntegral.integral_finsetSum (fun z _ => hi z),
    intervalIntegral.integral_add hds intervalIntegrable_const,
    intervalIntegral.integral_finsetSum (fun p _ => hd p)] at hx
  simp_rw [integral_residue_kernel] at hx
  simpa only [intervalIntegral.integral_const_mul, ← sub_sub, weight,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hx

private lemma finite_cutoff (t R : ℝ) :
    ∃ s : Finset Nat.Primes, ∀ p, p ∈ s ↔ |Real.log p.val - t| ≤ R := by
  have hfin : {p : Nat.Primes | |Real.log p.val - t| ≤ R}.Finite := by
    apply Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    refine (finite_Iic ⌈Real.exp (R + t)⌉₊).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    have h : Real.log p.val ≤ R + t := sub_le_iff_le_add.mp (abs_le.mp hp).2
    exact mem_Iic.mpr (by exact_mod_cast (Real.le_exp_of_log_le h).trans (Nat.le_ceil _))
  exact ⟨hfin.toFinset, fun _ => hfin.mem_toFinset⟩

private lemma absorb {δ : ℝ} (hδ : 0 < δ) (b C : ℝ) :
    ∀ᶠ T : ℝ in atTop, b * (C * err δ T) ≤ Real.exp ((-1 / 2 + 5 * δ) * T) := by
  have ht : Tendsto (fun T => Real.exp (2 * δ * T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [ht.eventually (eventually_ge_atTop (b * C))] with T hT
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hT (err_nonneg _ _)).trans ?_
  rw [err, ← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

lemma GoodBox.smoothed {F r : ℂ → ℂ} {w : Nat.Primes → ℝ}
    {S : Finset ℂ} {δ c a H : ℝ}
    (B : GoodBox F r S δ c a H)
    (h : AtTwo F w)
    (hδ : 0 < δ) (hδ' : δ < 1 / 1000)
    (hc : 0 < c) (hc' : c ≤ δ ^ 2 / 10 ^ 12)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ T : ℝ in atTop, ∀ u R : ℝ, |u| ≤ δ * T → δ * T / 10000 ≤ R →
      ∑ z ∈ S, (r z * intervalFactor b z * kernel (c * T) (T - u) z).re -
        Real.exp ((-1 / 2 + 5 * δ) * T) ≤
      ∑' p : Nat.Primes, w p * (if |Real.log p.val - T + u| ≤ R then
        weight b (c * T) (Real.log p.val - T + u) else 0) := by
  obtain ⟨C, hC⟩ := B.lower h
  filter_upwards [absorb hδ b C,
    (tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop 2),
    (tendsto_id.const_mul_atTop hδ).eventually (eventually_ge_atTop (20000 * b))]
    with T hE hvar hbuf u R hu hR
  obtain ⟨s, hs⟩ := finite_cutoff (T - u) R
  simp only [id_eq] at hvar hbuf
  simp_rw [show ∀ x : ℝ, x - T + u = x - (T - u) by intro; ring]
  rw [tsum_eq_sum (s := s)]
  · simp_rw [← hs]
    apply sub_le_iff_le_add.mpr
    refine (integrate (s := s) (w := w) hb.le ?_).trans (add_le_add ?_ hE)
    · intro y hy
      have hw : Window δ c T (T - u + y) := by
        refine ⟨hδ, hδ', hc, hc', hvar, abs_le.mpr ?_⟩
        constructor <;> linarith [hy.1, hy.2, (abs_le.mp hu).1, (abs_le.mp hu).2]
      apply hC T _ hw
      intro p hp
      have hf : R < |Real.log p.val - (T - u)| := not_le.mp (mt (hs p).mpr hp)
      have ht := abs_sub_le (Real.log p.val) (T - u + y) (T - u)
      rw [add_sub_cancel_left, abs_of_nonneg hy.1] at ht
      linarith [hy.2]
    · exact Finset.sum_le_sum fun p hp => by rw [ite_eq_left hp]
  · intro p hp
    rw [ite_eq_right (mt (hs p).mpr hp), mul_zero]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Gaussian/Proof.lean -/
section

/- # Gaussian explicit formula

Choose a common rectangle for a finite family and apply the smoothed
contour estimate to each member.

Module map:

* `Spec`: standalone specification `Explicit`, the form used by
  the pole selection argument. See its docstrings for the normalizations.
* `Kernel`: pure Gaussian density and its transform; interval
  smoothing and elementary properties of the weight.
* `Mellin`: inversion against a Dirichlet series on the full line at 2.
* `Bounds`: truncation estimates, with explicit slack in exponents.
* `Contour`: lower bound via a fixed rectangle (using
  `Rectangle`'s simple-pole rectangle theorem).
* `Smoothing`: integrate over an interval of length the log period,
  after truncation; all relevant prime sums are now finite.
* This module: prove `Explicit` given `PrimeAnalytic` for each member. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter Set
open scoped Topology ComplexConjugate

variable {δ c : ℝ}

private lemma avoid {s : Set ℝ} (hs : s.Finite) {x y : ℝ} (hxy : x < y) :
    ∃ z ∈ Ioo x y, z ∉ s := by
  by_contra! h
  exact (Ioo_infinite hxy) (hs.subset h)

/- Choose a rectangle around the pole using only local finiteness. -/
private lemma rectangle (s : Set ℂ) (ρ : ℂ)
    (hδ : 0 < δ) (hc : 0 < c)
    (hf : ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, 1 / 2 < z.re) → (K ∩ s).Finite) :
    ∃ a ∈ Ioo (1 / 2) (1 / 2 + δ), ∃ H > |ρ.im|, 32 ≤ c * H ^ 2 ∧
    ∃ S : Finset ℂ,
      (∀ z ∈ S, a < z.re ∧ |z.im| < H) ∧
      ∀ z, z ∈ S ↔ a ≤ z.re ∧ z.re < 1 ∧ |z.im| ≤ H ∧ z ∈ s := by
  obtain ⟨x, hx₁, hx₂⟩ := exists_between (show (1 : ℝ) / 2 < 1 / 2 + δ by linarith)
  let L := max |ρ.im| (Real.sqrt (32 / c))
  let K := (Icc x 1) ×ℂ (Icc (-(L + 1)) (L + 1))
  have hK := hf K (isCompact_Icc.reProdIm isCompact_Icc)
    (fun z hz => hx₁.trans_le (Complex.mem_reProdIm.mp hz).1.1)
  obtain ⟨a, ha, hn⟩ := avoid (hK.image Complex.re) hx₂
  obtain ⟨H, hH, hm⟩ := avoid (hK.image (fun z => |z.im|)) (show L < L + 1 by linarith)
  refine ⟨a, ⟨hx₁.trans ha.1, ha.2⟩, H, (le_max_left _ _).trans_lt hH.1, ?_, ?_⟩
  · rw [← div_le_iff₀' hc]
    calc
      _ = Real.sqrt (32 / c) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hH.1.le) _
  · let t := {z : ℂ | a ≤ z.re ∧ z.re < 1 ∧ |z.im| ≤ H ∧ z ∈ s}
    have hsub : t ⊆ K ∩ s := by
      rintro z ⟨hle, hlt, hy, hs⟩
      exact ⟨Complex.mem_reProdIm.mpr
        ⟨⟨ha.1.le.trans hle, hlt.le⟩, abs_le.mp (hy.trans hH.2.le)⟩, hs⟩
    have ht := hK.subset hsub
    refine ⟨ht.toFinset, ?_, fun _ => ht.mem_toFinset⟩
    intro z hz
    have hz' := ht.mem_toFinset.mp hz
    exact ⟨hz'.1.lt_of_ne (fun e => hn ⟨z, hsub hz', e.symm⟩),
      hz'.2.2.1.lt_of_ne (fun e => hm ⟨z, hsub hz', e⟩)⟩

private lemma exists_goodBox
    {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {d : ℕ}
    (h : PrimeAnalytic w r d)
    (hδ : δ < 1 / 1000)
    {a H : ℝ} (ha : a ∈ Ioo (1 / 2) (1 / 2 + δ))
    (hH : 0 < H) (hhigh : 32 ≤ c * H ^ 2)
    {S : Finset ℂ}
    (hint : ∀ z ∈ S, z.re ∈ Ioo a 1 ∧ |z.im| < H)
    (hS : ∀ z : ℂ, a ≤ z.re → z.re < 1 → |z.im| ≤ H → r z ≠ 0 → z ∈ S) :
    ∃ F : ℂ → ℂ, AtTwo F w ∧ GoodBox F r (insert 1 S) δ c a H := by
  classical
  obtain ⟨F, han, hr⟩ := h.hasResidues
  have inside (z : ℂ) (hz : z ∈ insert 1 S) :
      z.re ∈ Ioo a 2 ∧ z.im ∈ Ioo (-H) H := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simpa [hH] using (show a < 1 by linarith [ha.2])
    · exact ⟨⟨(hint z hz).1.1, (hint z hz).1.2.trans (by norm_num)⟩,
        abs_lt.mp (hint z hz).2⟩
  refine ⟨F, fun z hz => (hr z (by rw [hz]; norm_num)).2, Ioo_subset_Icc_self ha,
    by linarith [ha.2], hH, hhigh, inside, ?_, ?_⟩
  · intro z hx hy hz
    rw [Finset.mem_insert, not_or] at hz
    have hzero : r z = 0 := by
      rcases lt_trichotomy z.re 1 with lt | eq | gt
      · by_contra ne
        exact hz.2 (hS z hx.1 lt (abs_le.mpr hy) ne)
      · rw [h.boundary z eq, ite_eq_right hz.1]
      · exact (hr z gt).1
    simpa [hzero] using (han z (ha.1.trans_le hx.1)).differentiableAt
  · intro z hz
    have hz' := ha.1.trans (inside z hz).1.1
    simpa only [mul_comm] using HasResidues.tendsto_residue (han z hz')

/- Gaussian finite-height explicit formula for a finite family. -/
theorem explicit {G : Type} [Finite G]
    {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ} {d : ℕ}
    (h : ∀ g, PrimeAnalytic (w g) (r g) d) :
    Explicit w r := by
  classical
  intro δ hδ hδ' ρ hρ hρ' hρpole
  filter_upwards [Ioc_mem_nhdsGT (show 0 < δ ^ 2 / 10 ^ 12 by positivity)] with c hc
  -- Choose the common pole set `S`, excluding 1.
  let s := ⋃ g, Function.support (r g)
  have hf (K : Set ℂ) (hK : IsCompact K) (hRe : ∀ z ∈ K, 1 / 2 < z.re) :
      (K ∩ s).Finite := by
    rw [show K ∩ s = ⋃ g, K ∩ Function.support (r g) from inter_iUnion K _]
    exact finite_iUnion (fun g => (h g).hasResidues.finite hK hRe)
  obtain ⟨a, ha, H, hH, hhigh, S, hlo, hS⟩ := rectangle s ρ hδ hc.1 hf
  have hi (z : ℂ) (hz : z ∈ S) : z.re ∈ Ioo a 1 ∧ |z.im| < H :=
    ⟨⟨(hlo z hz).1, ((hS z).mp hz).2.1⟩, (hlo z hz).2⟩
  have hr (z : ℂ) (hz : z ∈ S) : ∃ g, r g z ≠ 0 :=
    mem_iUnion.mp ((hS z).mp hz).2.2.2
  refine ⟨S, (hS ρ).mpr ⟨by linarith [ha.2], hρ', hH.le, mem_iUnion.mpr hρpole⟩, ?_,
    fun z hz => ⟨ha.1.trans (hi z hz).1.1, (hi z hz).1.2⟩, hr, ?_⟩
  · intro z hz
    obtain ⟨g, hg⟩ := hr z hz
    refine (hS _).mpr ⟨(hi z hz).1.1.le, (hi z hz).1.2, by simpa using (hi z hz).2.le,
      mem_iUnion.mpr ⟨g, ?_⟩⟩
    rw [Function.mem_support, (h g).conj (ha.1.trans (hi z hz).1.1)]
    simpa
  -- Use the common rectangle with poles in `insert 1 S`.
  intro b hb
  refine ⟨intervalFactor b, fun z hz => intervalFactor_ne_zero hb (hi z hz).1.2,
    fun z _ => intervalFactor_conj hb.le z, fun _ _ him => intervalFactor_pos hb him, ?_⟩
  choose F hF box using fun g =>
    exists_goodBox (h g) hδ' ha ((abs_nonneg _).trans_lt hH) hhigh hi
      (fun z hz hz' hy hn => (hS z).mpr ⟨hz, hz', hy, mem_iUnion.mpr ⟨g, hn⟩⟩)
  filter_upwards [
    eventually_all.mpr (fun g => (box g).smoothed (hF g) hδ hδ' hc.1 hc.2 hb),
    (tendsto_id.const_mul_atTop hc.1).eventually (eventually_ge_atTop 1)] with T hT hv
  refine ⟨weight b (c * T), weight_nonneg hb.le _,
    fun x y => sub_le_iff_le_add'.mp (abs_le.mp (weight_lipschitz hv b x y)).2,
    weight_periodic_sum hb.le (lt_of_lt_of_le zero_lt_one hv), ?_⟩
  intro g u R hu hR
  specialize hT g u R hu hR
  have h1 : (1 : ℂ) ∉ S := fun hn => (by simpa using (hi 1 hn).1.2)
  have lone : (r g 1 * intervalFactor b 1 * kernel (c * T) (T - u) 1).re =
      b * (r g 1).re := by simp [intervalFactor_one, kernel, mul_comm]
  rw [Finset.sum_insert h1, lone] at hT
  simpa only [kernel, Complex.ofReal_mul, Complex.ofReal_sub] using hT

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Round/BandLift.lean -/
section

/- Exponentiate cells from the sampling argument to obtain bands. Before trimming the band
is fundamental. After trimming it lies buffered inside the fundamental band, retaining
almost all its length, and its prime weights dominate our scores. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh

open Finset Real

variable {B : ℝ} {N : ℕ}

private def Encodes (g : Mesh B N) (a : Fin N → ℤ) (r : ℝ) (L : Band) : Prop :=
  ∀ x, x ∈ L.carrier ↔ ∃ i,
    exp (g.left i (a i) + r) ≤ x ∧ x ≤ exp (g.right i (a i) - r)

private theorem exists_band (g : Mesh B N) (a : Fin N → ℤ) {r : ℝ} (hr : 0 ≤ r)
    (hsmall : 2 * r < B / N / 2) :
    ∃ L, g.Encodes a r L ∧ L.card ≤ N ∧ L.logLength = B - N * (2 * r) := by
  let I (i : Fin N) := (exp (g.left i (a i) + r), exp (g.right i (a i) - r))
  have hlt (i : Fin N) : (I i).1 < (I i).2 := by
    apply exp_lt_exp.mpr
    linarith [(g.length i (a i)).1]
  have hsep (i j) (hne : i ≠ j) :
      (I i).2 ≤ (I j).1 ∨ (I j).2 ≤ (I i).1 := by
    rcases g.separated hne (a i) (a j) with h | h
    · left; apply exp_le_exp.mpr; linarith
    · right; apply exp_le_exp.mpr; linarith
  let L : Band := {
    intervals := univ.image I
    pos := by
      intro J hJ
      obtain ⟨_, -, rfl⟩ := mem_image.mp hJ
      exact exp_pos _
    lt := by
      intro J hJ
      obtain ⟨_, -, rfl⟩ := mem_image.mp hJ
      apply hlt
    separated := by
      intro J hJ K hK hne
      obtain ⟨i, -, rfl⟩ := mem_image.mp hJ
      obtain ⟨j, -, rfl⟩ := mem_image.mp hK
      exact hsep _ _ (fun he ↦ hne (congrArg I he))
  }
  refine ⟨L, ?_, ?_, ?_⟩
  · intro x; simp [L.mem_carrier, L, I]
  · exact card_image_le.trans (by simp)
  · have hinj : Function.Injective I := by
      intro i j he
      by_contra h
      rcases hsep _ _ h with hj | hj <;> rw [he] at hj <;>
        exact (hlt j).not_ge hj
    change ∑ J ∈ univ.image I, (log J.2 - log J.1) = _
    rw [sum_image hinj.injOn]
    calc
      _ = ∑ i : Fin N, ((g.cut (i.val + 1) - g.cut i.val) - 2 * r) := by
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [I, log_exp, left, right]
        ring
      _ = _ := by
        rw [sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun n ↦ g.cut (n + 1) - g.cut n),
          sum_range_sub, g.last, g.zero]
        simp

private theorem covers {q : ℝ} (hq : 0 < q) {g : Mesh (log q) N} {a : Fin N → ℤ} {L : Band}
    (h : g.Encodes a 0 L) : L.Covers q := by
  intro x hx
  obtain ⟨i, k, hl, hr⟩ := g.cover (log x)
  refine ⟨a i - k, (h _).mpr ⟨i, ?_, ?_⟩⟩
  · rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp,
      log_mul hx.ne' (by positivity), log_zpow]
    push_cast
    unfold left at hl ⊢
    linarith
  · rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp,
      log_mul hx.ne' (by positivity), log_zpow]
    push_cast
    unfold right at hr ⊢
    linarith

private theorem exp_gap {r : ℝ} (hr : 0 ≤ r) {c s : ℝ} (hs : c ≤ exp s) :
    r * c ≤ exp (s + r) - exp s := by
  rw [exp_add]
  calc
    _ ≤ r * exp s := mul_le_mul_of_nonneg_left hs hr
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left (add_one_le_exp r) (exp_pos s).le]

private theorem buffer {g : Mesh B N} {a : Fin N → ℤ} {L core : Band} {δ c : ℝ}
    (hδ : 0 ≤ δ) (hL : g.Encodes a 0 L) (hcore : g.Encodes a δ core)
    (hleft : ∀ i, c ≤ exp (g.left i (a i)))
    {x y : ℝ} (hx : x ∈ core.carrier) (hy : |y - x| < δ * c) :
    y ∈ interior L.carrier := by
  obtain ⟨i, hl, hr⟩ := (hcore x).mp hx
  have hright : c ≤ exp (g.right i (a i) - δ) := by
    apply (hleft i).trans
    exact le_trans (exp_le_exp.mpr (le_add_of_nonneg_right hδ)) (hl.trans hr)
  have hgap := exp_gap hδ hright
  rw [sub_add_cancel] at hgap
  have hint : Set.Icc (exp (g.left i (a i))) (exp (g.right i (a i))) ⊆ L.carrier := by
    intro z hz
    exact (hL z).mpr ⟨i, by rw [add_zero, sub_zero]; exact hz⟩
  apply interior_mono hint
  rw [interior_Icc]
  obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hy
  constructor <;> linarith [exp_gap hδ (hleft i)]

private theorem score_le_weight {g : Mesh B N} {a : Fin N → ℤ}
    {core : Band} {δ : ℝ} (hδ : 0 < δ) (hcore : g.Encodes a δ core)
    (P : Finset Nat.Primes) {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p)
    {s X : ℝ} (hs : 0 < s) (hX : 0 < X) :
    (∑ i, g.score P (fun p ↦ log p.val - log X) w δ i (a i) (log s)) ≤
      core.weight (s / X) w := by
  unfold score
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ P, if p ∈ core.primes (s / X) then w p else 0 := by
      apply sum_le_sum
      intro p _
      refine sum_ite_le_unique ?_ ?_ ?_
      · split <;> [apply hw; exact le_rfl]
      · rintro i _ ⟨hl, hr⟩
        have he : (s / X) * p.val = exp (log p.val - log X + log s) := by
          rw [exp_add, exp_sub, exp_log (by exact_mod_cast p.property.pos), exp_log hX, exp_log hs]
          ring
        have : p ∈ core.primes (s / X) := by
          rw [core.mem_primes, he]
          exact (hcore _).mpr ⟨i, exp_le_exp.mpr hl, exp_le_exp.mpr hr⟩
        rw [ite_eq_left this]
      · rintro i _ ⟨hil, hir⟩ j _ ⟨hjl, hjr⟩
        by_contra h
        rcases g.separated h (a i) (a j) with h | h <;> linarith
    _ ≤ _ := by
      rw [← sum_filter]
      unfold Band.weight
      exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
        (fun p _ _ ↦ hw p)

/- Make a regular band and its core from lifted mesh cells; the band weights on the core
bound all our prime scores at trim `δ`. -/
set_option maxRecDepth 10000 in
theorem realize {b m q : ℕ} (hb : 0 < (b : ℝ)) (hq : 0 < (q : ℝ))
    (g : Mesh (log q) N) {a : Fin N → ℤ}
    (ha : ∀ i, -log b ≤ g.left i (a i) ∧ g.right i (a i) ≤ log b)
    (hN : N ≤ m ^ 100) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : 2 * δ < log q / N / 2)
    (hbuffer : 1 / (m : ℝ) ^ 100 < δ * (1 / (b : ℝ)))
    (hloss : N * (2 * δ) ≤ 1 / (m : ℝ) ^ 3) :
    ∃ L core, RegularL b m q L core ∧
      ∀ (P : Finset Nat.Primes) {w : Nat.Primes → ℝ}, (∀ p, 0 ≤ w p) →
        ∀ {s X : ℝ}, 0 < s → 0 < X →
          (∑ i, g.score P (fun p ↦ log p.val - log X) w δ i (a i) (log s)) ≤
            core.weight (s / X) w := by
  obtain ⟨L, hL, hc, hl⟩ := g.exists_band a (show 0 ≤ (0 : ℝ) from le_rfl) (by linarith)
  obtain ⟨core, hcore, -, hcl⟩ := g.exists_band a hδ.le hsmall
  have hleft (i) : 1 / (b : ℝ) ≤ exp (g.left i (a i)) := by
    simpa [exp_neg, exp_log hb] using exp_le_exp.mpr (ha i).1
  refine ⟨L, core, ?_, ?_⟩
  · refine {
      subset := ?_
      card_le := hc.trans hN
      fundamental := ⟨covers hq hL, by simpa using hl⟩
      core_subset := ?_
      buffer := fun _ hx _ hy ↦ buffer hδ.le hL hcore hleft hx (hy.trans_lt hbuffer)
      core_length := by rw [hcl]; exact sub_le_sub_left hloss _
    }
    · intro x hx
      obtain ⟨i, hx₀, hx₁⟩ := (hL x).mp hx
      rw [add_zero] at hx₀
      rw [sub_zero] at hx₁
      exact ⟨(hleft i).trans hx₀,
        hx₁.trans ((exp_le_exp.mpr (ha i).2).trans_eq (exp_log hb))⟩
    · intro x hx
      apply interior_subset
      refine buffer hδ.le hL hcore hleft hx ?_
      rw [sub_self, abs_zero]
      positivity
  · intro P w hw s X hs hX
    exact score_le_weight hδ hcore P hw hs hX

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Round/Numerics.lean -/
section

/- Parameters for finite sampling at prime scale `X = m² b^100` and period `B`.

* Sample: relevant primes in `[X/b², X b²]`. Size at most `U = X b²`; log separation
  at least `1/U`; individual weight at most `M = b³/X`.
* Mesh: `n = X b^4` cells, log-trim `δ = 1/m^32`. Width smaller than sample separation,
  so the score in a lifted cell (sum of weights on that cell) is still bounded by `M`.
* Hoeffding step: exponential tilt `m`, error `(b/m)/2`. We have `n (m M)^2 = b^(-90)`,
  so the error contributes `b/2` to the exponent against a negligible second moment cost
  and `O(log m)` log-cardinality of the net.

We collect numerical requirements and check monomial comparisons by logging both sides. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Real Filter

/- Requirements of the finite sampling argument. -/
set_option maxRecDepth 10000 in
structure Fits (B b m U M n δ : ℝ) : Prop where
  one_lt : 1 < b
  m_pos : 0 < m
  n_pos : 0 < n
  trim_pos : 0 < δ
  -- to ensure the weight bound
  log_bound : log U ≤ b
  -- periods and lifts
  window : 4 * B ≤ log b
  -- width narrower than sample spacing
  width : 2 * (B / n) < 1 / U
  -- deterministic dispersion of boundary losses
  spaced : 6 * δ < 1 / U
  room : n * (U * U) * (18 * δ) ≤ (B / n / 2) / n
  -- Hoeffding and net
  tilt : m * M ≤ 1
  union_bd : 2 * log b / δ + 1 ≤ exp (m * (b / m / 2) - n * (m * M) ^ 2)
  -- combined boundary and Lipschitz error
  errors : 2 * log b / B * M + U * (M * (2 * (B / n))) ≤ b / m / 2
  -- bands
  count : n ≤ m ^ 100
  small : 2 * δ < B / n / 2
  buffer : 1 / m ^ 100 < δ * (1 / b)
  loss : n * (2 * δ) ≤ 1 / m ^ 3

private theorem fit {B b m U M n δ : ℝ}
    (hB : 0 < B) (hb : 1 < b) (hm : 0 < m) (hU : 0 < U) (hM : 0 < M) (hn : 0 < n) (hδ : 0 < δ)
    (hwindow : 4 * B ≤ log b)
    (hBlo : -log b ≤ log B)
    (hlarge : 100 ≤ log b)
    (hmlo : 1000 * log b ≤ log m)
    (hmhi : 1000 * log m ≤ b)
    (hUlog : log U = 2 * log m + 102 * log b)
    (hMlog : log M = -(2 * log m + 97 * log b))
    (hnlog : log n = 2 * log m + 104 * log b)
    (hδlog : log δ = -(32 * log m)) :
    Fits B b m U M n δ := by
  have hb' : 0 < b := zero_lt_one.trans hb
  have hlog : 0 < log b := log_pos hb
  have hb2 := log_le_self hlog.le
  have hBhi := log_le_self hB.le
  have h2 := log_le_self (by norm_num : (0 : ℝ) ≤ 2)
  have h6 := log_le_self (by norm_num : (0 : ℝ) ≤ 6)
  have h18 := log_le_self (by norm_num : (0 : ℝ) ≤ 18)
  refine {
    one_lt := hb
    m_pos := hm
    n_pos := hn
    trim_pos := hδ
    log_bound := by linarith
    window := hwindow
    width := by (first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith
    spaced := by (first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith
    room := by (first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith
    tilt := by (first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith
    union_bd := ?_
    errors := ?_
    count := by (first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith
    small := by (first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith
    buffer := by (first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith
    loss := by (first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith
  }
  · have hv : n * (m * M) ^ 2 ≤ 1 := by (first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith
    rw [show m * (b / m / 2) = b / 2 by field_simp]
    apply le_trans _ (exp_le_exp.mpr (show b / 2 - 1 ≤ _ from sub_le_sub_left hv _))
    refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    · (first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith
    · (first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith
  · refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    · (first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith
    · (first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith

private theorem instantiate {B b m : ℝ} (hB : 0 < B) (hb : 1 < b) (hm : 0 < m)
    (hwindow : 4 * B ≤ log b) (hBlo : -log b ≤ log B) (hlarge : 100 ≤ log b)
    (hmlo : 1000 * log b ≤ log m) (hmhi : 1000 * log m ≤ b) :
    let X := m ^ 2 * b ^ 100
    Fits B b m (X * b ^ 2) (b ^ 3 / X) (m ^ 2 * b ^ 104) (1 / m ^ 32) := by
  have hb' : 0 < b := zero_lt_one.trans hb
  dsimp
  refine fit hB hb hm (by positivity) (by positivity) (by positivity) (by positivity)
    hwindow hBlo hlarge hmlo hmhi ?_ ?_ ?_ ?_
  all_goals
    simp (disch := positivity) only [log_pow, log_div, log_mul, log_one]
    push_cast
    ring

private theorem eventually_log_mul_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, c * log b ≤ b := by
  filter_upwards [eventually_gt_atTop 1,
    isLittleO_log_id_atTop.bound (one_div_pos.mpr hc)] with b hb h
  have hb' : 0 < b := zero_lt_one.trans hb
  rw [norm_of_nonneg (log_pos hb).le, id_eq, norm_of_nonneg hb'.le, one_div, ← div_eq_inv_mul] at h
  exact (le_div_iff₀' hc).mp h

theorem eventually_fits {B : ℝ} (hB : 0 < B) {J : ℕ} (hJ : 100000 ≤ J) :
    ∀ᶠ b : ℕ in atTop,
      let m := b ^ J
      ∃ (N : ℕ) (δ : ℝ), Fits B b m (Xval b m * (b : ℝ) ^ 2) ((b : ℝ) ^ 3 / Xval b m) N δ := by
  have hb : Tendsto (fun b : ℕ ↦ (b : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun b : ℕ ↦ log b) atTop atTop := tendsto_log_atTop.comp hb
  have hj : (1000 : ℝ) ≤ J := by exact_mod_cast (by omega : 1000 ≤ J)
  filter_upwards [hb.eventually (eventually_gt_atTop 1),
    hl.eventually (eventually_ge_atTop (4 * B)),
    hl.eventually (eventually_ge_atTop (-log B)),
    hl.eventually (eventually_ge_atTop 100),
    hb.eventually (eventually_log_mul_le (1000 * J) (by positivity))]
    with b hb hwindow hBlo hlarge hmhi
  have hb' : 0 < (b : ℝ) := zero_lt_one.trans hb
  refine ⟨(b ^ J) ^ 2 * b ^ 104, 1 / ((b : ℝ) ^ J) ^ 32, ?_⟩
  unfold Xval
  push_cast
  refine instantiate hB hb (by positivity) hwindow (by linarith) hlarge ?_ ?_
  · rw [log_pow]; exact mul_le_mul_of_nonneg_right hj (log_pos hb).le
  · rw [log_pow, ← mul_assoc]; exact hmhi

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Round/Proof.lean -/
section

/- Prime rounding proof. Apply finite sampling to the shifted logs of relevant primes.
The resulting lifts give the two bands `L` and `core`. This finishes the transition
from smooth weights to a single fundamental domain, uniform throughout the dilation
band `H`.

* `Round.Statement` states the passage from `Smoothed` to `BandExcess`.
* `Round.Choice` is the finite exponential moment rounding step (`choose_options`).
* `Round.Mesh` builds the mesh in log coordinates. We derandomize cut placement: avoid
  cut differences nearly aligned with log-sample differences.
* `Round.Sampling` proves `Mesh.sample`: choose one lift per mesh cell so as to
  approximately capture the smoothed mass simultaneously at many shifts.
* `Round.BandLift` exponentiates mesh cells and transfers mass bounds to band weights.
* `Round.Numerics` supplies parameter choices, including checking the concentration
  exponent.
* This module puts the steps together.

As in the manuscript the concentration step uses the strict inequality
`(exponent of m relative to X) < 1/2`. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter Real

namespace Round

open Finset

private theorem primeWindow {b X : ℝ} (hb : 0 < b) (hX : 0 < X) :
    ∃ P : Finset Nat.Primes, P.card ≤ X * b ^ 2 ∧
      ∀ p : Nat.Primes, p ∈ P ↔ X / b ^ 2 ≤ p.val ∧ p.val ≤ X * b ^ 2 := by
  let s := Icc 1 ⌊X * b ^ 2⌋₊
  refine ⟨(s.preimage (fun p : Nat.Primes ↦ p.val) Nat.Primes.coe_nat_injective.injOn).filter
    (fun p ↦ X / b ^ 2 ≤ p.val), ?_, ?_⟩
  · apply le_trans _ (Nat.floor_le (by positivity))
    rw [Nat.cast_le]
    have hc : s.card = ⌊X * b ^ 2⌋₊ := by simp [s]
    refine le_trans ?_ hc.le
    exact card_le_card_of_injOn (fun p : Nat.Primes ↦ p.val)
      (fun _ hp ↦ mem_preimage.mp (mem_filter.mp hp).1) Nat.Primes.coe_nat_injective.injOn
  · intro p
    have hp : 1 ≤ p.val := p.property.pos
    erw [mem_filter, mem_preimage]
    simp [s, hp, Nat.le_floor_iff (by positivity : 0 ≤ X * b ^ 2), and_comm]

private theorem log_separation {U : ℝ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpu : p ≤ U) (hqu : q ≤ U) (hne : p ≠ q) :
    1 / U ≤ |log p - log q| := by
  wlog h : q < p
  · rw [abs_sub_comm]
    exact this hq hp hqu hpu hne.symm ((not_lt.mp h).lt_of_ne hne)
  have hp' : 0 < (p : ℝ) := by positivity
  calc
    _ ≤ 1 / (p : ℝ) := one_div_le_one_div_of_le hp' hpu
    _ ≤ 1 - (p / (q : ℝ))⁻¹ := by
      rw [inv_div, one_sub_div hp'.ne']
      exact div_le_div_of_nonneg_right (le_sub_iff_add_le'.mpr (by exact_mod_cast h)) hp'.le
    _ ≤ log (p / (q : ℝ)) := one_sub_inv_le_log_of_pos (by positivity)
    _ ≤ _ := by rw [log_div hp'.ne' (by positivity)]; exact le_abs_self _

private theorem smooth_support {b X t v : ℝ} (hb : 1 < b) (hX : 0 < X) (ht : |t| ≤ log b)
    (hv : 0 < v) (hs : |log v - log X + t| ≤ log b / 2) :
    X / b ^ 2 ≤ v ∧ v ≤ X * b ^ 2 := by
  have hb' : 0 < b := zero_lt_one.trans hb
  obtain ⟨ht₀, ht₁⟩ := abs_le.mp ht
  obtain ⟨hs₀, hs₁⟩ := abs_le.mp hs
  constructor
  · rw [← log_le_log_iff (by positivity) hv, log_div hX.ne' (by positivity), log_pow]
    push_cast; linarith
  · rw [← log_le_log_iff hv (by positivity), log_mul hX.ne' (by positivity), log_pow]
    push_cast; linarith

private theorem weight_bound {b X v : ℝ} (hb : 0 < b) (hX : 0 < X)
    (hlog : log (X * b ^ 2) ≤ b) (h : X / b ^ 2 ≤ v ∧ v ≤ X * b ^ 2) :
    log v / v ≤ b ^ 3 / X := by
  have hv : 0 < v := (show 0 < X / b ^ 2 by positivity).trans_le h.1
  calc
    _ ≤ b / (X / b ^ 2) := div_le_div₀ hb.le ((log_le_log hv h.2).trans hlog)
      (by positivity) h.1
    _ = _ := by field_simp

set_option maxRecDepth 10000 in
private theorem roundScale {b m q N : ℕ} {δ : ℝ} (hq : 1 < (q : ℝ))
    (hf : Fits (log q) b m (Xval b m * (b : ℝ) ^ 2) ((b : ℝ) ^ 3 / Xval b m) N δ)
    (H : Band) (d : ℕ) (w : Nat.Primes → ℝ)
    (hH : H.carrier ⊆ Set.Icc (1 / (b : ℝ)) b)
    (hw : ∀ p, 0 ≤ w p)
    (hw' : ∀ p, w p ≤ log p.val / p.val)
    (h : Smoothed b m q H d w) :
    ∃ L core, RegularL b m q L core ∧ BandExcess b m q H core d w := by
  obtain ⟨W, hW, hlip, hprob, hsmooth⟩ := h
  let X := Xval b m
  let U := X * (b : ℝ) ^ 2
  let M := (b : ℝ) ^ 3 / X
  let x (p : Nat.Primes) := log p.val - log X
  have hb : 0 < (b : ℝ) := zero_lt_one.trans hf.one_lt
  have hX : 0 < X := mul_pos (pow_pos hf.m_pos _) (pow_pos hb _)
  have hU : 0 < U := by unfold U; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hN : 0 < N := by exact_mod_cast hf.n_pos
  have hB : 0 < log q := log_pos hq
  have hδ := hf.trim_pos
  -- Relevant sample: size, spacing, weights.
  obtain ⟨P, hcard, hP⟩ := primeWindow hb hX
  have hspace : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → 1 / U ≤ |x p - x p'| := by
    intro p hp p' hp' hne
    unfold x
    rw [sub_sub_sub_cancel_right]
    exact log_separation p.property.pos p'.property.pos ((hP _).mp hp).2 ((hP _).mp hp').2
      (fun he ↦ hne (Nat.Primes.coe_nat_injective he))
  have hbound : ∀ p ∈ P, w p ∈ Set.Icc 0 M := fun p hp ↦ ⟨hw p,
    (hw' p).trans (weight_bound hb hX hf.log_bound ((hP _).mp hp))⟩
  -- Sample and exponentiate.
  have hmcard : N ≤ m ^ 100 := by exact_mod_cast hf.count
  have room : ((N : ℝ) * (P.card * P.card)) * (18 * δ) ≤ (log q / N / 2) / N := by
    refine le_trans ?_ hf.room
    gcongr
  obtain ⟨g, hdisp⟩ := exists_dispersing_mesh hB hN P x hδ
    (fun p hp p' hp' hne ↦ hf.spaced.trans_le (hspace p hp p' hp' hne)) room
  obtain ⟨a, ha, hsample⟩ := g.sample hdisp hW hlip hprob hf.window hδ
    (fun p hp p' hp' hne ↦ hf.width.trans_le (hspace p hp p' hp' hne))
    hM hbound hf.m_pos hf.tilt hf.union_bd
  obtain ⟨L, core, hreg, hscore⟩ := g.realize hb (zero_lt_one.trans hq) ha hmcard hδ
    hf.small hf.buffer hf.loss
  -- Transfer the excess throughout H.
  refine ⟨L, core, hreg, ?_⟩
  intro s hs
  have hs0 := H.pos_of_mem hs
  have ht : |log s| ≤ log b := by
    obtain ⟨hs₀, hs₁⟩ := hH hs
    refine abs_le.mpr ⟨?_, log_le_log hs0 hs₁⟩
    simpa using log_le_log (by positivity) hs₀
  have hsm := hsmooth s hs
  rw [tsum_eq_sum (s := P)] at hsm
  swap
  · intro p hp
    rw [ite_eq_right, mul_zero]
    intro hv
    exact hp ((hP p).mpr (smooth_support hf.one_lt hX ht (by exact_mod_cast p.property.pos) hv))
  have herr : 2 * log b / log q * M + P.card * (M * (2 * (log q / N))) ≤
      (b : ℝ) / m / 2 := by
    refine le_trans ?_ hf.errors
    gcongr
  have Hfin := hsm.trans ((hsample _ ht).trans
    (add_le_add (add_le_add_left (hscore P hw hs0 hX) _) herr))
  change _ ≤ core.weight (s / X) w
  linarith only [Hfin]

end Round

/- Uniform prime rounding; see the logical statement in `Round.Statement`. -/
theorem round_statement : RoundStatement := by
  intro q J hq hJ
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  filter_upwards [Round.eventually_fits (log_pos hq') hJ] with b h
  obtain ⟨_, _, hf⟩ := h
  exact Round.roundScale hq' hf

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Select/Dominance.lean -/
section

/- # Dominant exponential

Selection sublemma for a:weighted in the manuscript (dominance and phase part). We work with a
*finite* list of terms
`C g z * exp((z-1)(T-u) + (c T / 2)(z-1)^2)`,
indexed by `z ∈ S`. `T` is large, `u` can vary in `[0, radius * T]`, and `g` is a choice.
At one distinguished `z`, the real part of the exponent at `u=0` exceeds a target.

Real exponents completely order the terms (up to conjugation) for generic `u/T`. Here we use
generic `u/T` rather than generic `c`, so that there is no difficulty if the selection of
the finite list `S` depends on `c`. Thus on an interval of `u/T` we have uniform strict
dominance by a single `z` (possibly paired with its conjugate), exceeding the target.
Then by choosing `g` we can get positivity of the leading contribution (and hence of
the whole sum) on a regularly spaced family of intervals of `u`. For a real leader
we use that its amplitudes `C g z` can't all have negative sign. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection

noncomputable section

open Filter Real Set Topology
open scoped ComplexConjugate

/- Exponent in the explicit formula. -/
def phase (c T u : ℝ) (z : ℂ) : ℂ :=
  (z - 1) * (T - u) + c * T / 2 * (z - 1) ^ 2

/- Real part of the exponent divided by `T`, as a function of `u/T`. -/
def score (c : ℝ) (z : ℂ) (v : ℝ) : ℝ :=
  (z.re - 1) * (1 - v) + c / 2 * ((z.re - 1) ^ 2 - z.im ^ 2)

variable {c : ℝ} {S : Finset ℂ}

lemma re_phase (c T u : ℝ) (z : ℂ) (hT : T ≠ 0) :
    (phase c T u z).re = score c z (u / T) * T := by
  simp [phase, score, pow_two]
  field_simp

lemma score_cont (c : ℝ) (z : ℂ) : Continuous (score c z) := by
  unfold score
  fun_prop

/- For generic small positive `v`, the scores distinguish all the given distinct
points (except conjugates). -/
lemma scores_tie (hc : 0 < c) :
    ∀ᶠ v in 𝓝[>] (0 : ℝ), ∀ z ∈ S, ∀ w ∈ S,
      score c z v = score c w v → z = w ∨ z = conj w := by
  rw [S.eventually_all]
  intro z _
  rw [S.eventually_all]
  intro w _
  by_cases h : score c z 0 = score c w 0
  · filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v) using by
      intro hv'
      unfold score at h hv'
      have hreal : z.re = w.re := mul_right_cancel₀ hv.ne' (by linarith)
      rw [hreal] at h
      have him : z.im ^ 2 = w.im ^ 2 := mul_left_cancel₀ hc.ne' (by linarith)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with hi | hi
      · left; exact Complex.ext hreal hi
      · right; exact Complex.ext hreal hi
  · have h' := ((score_cont c z).sub (score_cont c w)).continuousAt.eventually_ne
      (show (score c z 0 - score c w 0) ≠ 0 from sub_ne_zero.mpr h)
    filter_upwards [h'.filter_mono nhdsWithin_le_nhds] using fun v hv e =>
      (sub_ne_zero.mp hv e).elim

/- Find a leader and a whole interval of `u/T` on which it has a strict lead. -/
lemma leading_score (hc : 0 < c) {B radius : ℝ} (hr : 0 < radius)
    {ρ : ℂ} (hρ : ρ ∈ S) (hB : B < score c ρ 0) :
    ∃ z ∈ S, ∃ a b gap, 0 < a ∧ a < b ∧ b < radius ∧ 0 < gap ∧
      ∀ v ∈ Icc a b, B + gap ≤ score c z v ∧
        ∀ w ∈ S, w ≠ z → w ≠ conj z → score c w v + gap ≤ score c z v := by
  have hy : ∀ᶠ y in 𝓝[>] (0 : ℝ), B < score c ρ y :=
    ((score_cont c ρ).continuousAt.eventually (lt_mem_nhds hB)).filter_mono nhdsWithin_le_nhds
  obtain ⟨y, hy, ⟨hy₀, hyr⟩, hsep⟩ :=
    (hy.and ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hr)).and (scores_tie (S := S) hc))).exists
  obtain ⟨z, hz, hmax⟩ := S.exists_max_image (fun z => score c z y) ⟨ρ, hρ⟩
  have htop : ∀ᶠ v in 𝓝 y, B + (v - y) < score c z v :=
    (continuousAt_const.add (continuousAt_id.sub continuousAt_const)).eventually_lt
      (score_cont c z).continuousAt (by simpa using hy.trans_le (hmax _ hρ))
  have hrest : ∀ᶠ v in 𝓝 y, ∀ w ∈ S, w ≠ z → w ≠ conj z →
      score c w v + (v - y) < score c z v := by
    rw [S.eventually_all]
    intro w hw
    rw [eventually_all]
    intro hwz
    rw [eventually_all]
    intro hwz'
    apply ((score_cont c w).continuousAt.add
      (continuousAt_id.sub continuousAt_const)).eventually_lt (score_cont c z).continuousAt
    have : score c w y < score c z y := (hmax w hw).lt_of_ne (by
      intro e
      exact (hsep w hw z hz e).elim hwz hwz')
    simpa
  obtain ⟨b, hyb, hb⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds ((eventually_lt_nhds hyr).and (htop.and hrest)))
  obtain ⟨a, hya, hab⟩ := exists_between hyb
  refine ⟨z, hz, a, b, a - y, hy₀.trans hya, hab, (hb (right_mem_Icc.mpr hyb.le)).1,
    sub_pos.mpr hya, ?_⟩
  rintro v ⟨hav, hvb⟩
  obtain ⟨_, htop', hrest'⟩ := hb ⟨hya.le.trans hav, hvb⟩
  exact ⟨by linarith, fun w hw hwz hwz' => by linarith [hrest' w hw hwz hwz']⟩

lemma cos_interval_pos {γ : ℝ} (hγ : 0 < γ) :
    ∃ L ℓ : ℝ, 0 < L ∧ 0 < ℓ ∧ ∀ θ t : ℝ, ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧
      ∀ u ∈ Icc x (x + ℓ), 1 / 2 ≤ cos (θ - γ * u) := by
  have h : ∀ᶠ v in 𝓝 (0 : ℝ), 1 / 2 < cos (-γ * v) :=
    (show ContinuousAt (fun v => cos (-γ * v)) 0 from by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  obtain ⟨ℓ, hℓ, hinterval⟩ :=
    mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds h)
  have hperiod : 0 < 2 * π / γ := by positivity
  refine ⟨2 * π / γ + ℓ, ℓ, add_pos hperiod hℓ, hℓ, fun θ t => ?_⟩
  obtain ⟨n, ⟨hn, hn'⟩, _⟩ := existsUnique_add_zsmul_mem_Ico hperiod (θ / γ) t
  let x := θ / γ + n • (2 * π / γ)
  refine ⟨x, hn, by simpa [x, add_assoc] using add_le_add_left hn'.le ℓ, ?_⟩
  rintro u ⟨hu, hu'⟩
  have he : θ - γ * u = -γ * (u - x) - n * (2 * π) := by
    simp only [x, zsmul_eq_mul]
    field_simp
    ring
  rw [he, cos_sub_int_mul_two_pi]
  have : 1 / 2 < cos (-γ * (u - x)) := hinterval ⟨by linarith, by linarith⟩
  exact this.le

/- Good-phase windows of positive length in every sufficiently long block. -/
lemma phase_windows (c : ℝ) (z A : ℂ) (harg : z.im = 0 → A.arg = 0) :
    ∃ L ℓ : ℝ, 0 < L ∧ 0 < ℓ ∧ ∀ T t : ℝ, ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧
      ∀ u ∈ Icc x (x + ℓ), 1 / 2 ≤ cos (A.arg + (phase c T u z).im) := by
  have lin (T u : ℝ) :
      A.arg + (phase c T u z).im = A.arg + (phase c T 0 z).im - z.im * u := by
    simp [phase]
    ring
  rcases lt_trichotomy 0 z.im with h | h | h
  · obtain ⟨L, ℓ, hL, hℓ, hw⟩ := cos_interval_pos h
    refine ⟨L, ℓ, hL, hℓ, fun T t => ?_⟩
    obtain ⟨x, lo, hi, hx⟩ := hw (A.arg + (phase c T 0 z).im) t
    exact ⟨x, lo, hi, fun u hu => by rw [lin]; exact hx _ hu⟩
  · refine ⟨1, 1, one_pos, one_pos, fun T t => ⟨t, le_rfl, le_rfl, fun u _ => ?_⟩⟩
    norm_num [phase, harg h.symm, ← h, pow_two]
  · obtain ⟨L, ℓ, hL, hℓ, hw⟩ := cos_interval_pos (neg_pos.mpr h)
    refine ⟨L, ℓ, hL, hℓ, fun T t => ?_⟩
    obtain ⟨x, lo, hi, hx⟩ := hw (-(A.arg + (phase c T 0 z).im)) t
    refine ⟨x, lo, hi, fun u hu => ?_⟩
    rw [lin, ← cos_neg]
    convert hx u hu using 2
    ring

lemma leading_term (A e : ℂ) (hcos : 1 / 2 ≤ cos (A.arg + e.im)) :
    (‖A‖ / 2) * exp e.re ≤ (A * Complex.exp e).re := by
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I A, mul_assoc, ← Complex.exp_add]
  simpa [Complex.exp_re, mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hcos (mul_nonneg (norm_nonneg A) (exp_pos e.re).le)

/- Once the coefficient and leader are fixed and nonzero, strict dominance of the score
implies that the real exponential sum beats the target for good phases. -/
lemma sum_lower_bound {z : ℂ} (hz : z ∈ S) (C : ℂ → ℂ) (hnz : C z ≠ 0)
    (hconj : C (conj z) = conj (C z)) {B gap : ℝ} (hgap : 0 < gap) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
      B + gap ≤ score c z (u / T) →
      (∀ w ∈ S, w ≠ z → w ≠ conj z → score c w (u / T) + gap ≤ score c z (u / T)) →
      1 / 2 ≤ cos ((C z).arg + (phase c T u z).im) →
      exp (B * T) ≤ ∑ w ∈ S, (C w * Complex.exp (phase c T u w)).re := by
  classical
  let K := ∑ w ∈ S.erase z, ‖C w‖
  have hsmall : ∀ᶠ T in atTop, (1 + K) * exp (-gap * T) ≤ ‖C z‖ / 2 := by
    have hl : Tendsto (fun T => exp (-gap * T)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hgap))
    exact (hl.const_mul (1 + K)).eventually (ge_mem_nhds (by rw [mul_zero]; positivity))
  filter_upwards [hsmall, eventually_gt_atTop 0] with T hsmall hT u hB hrest hcos
  -- The minor terms are down by an exponential factor compared to `lead`.
  let lead := exp (phase c T u z).re
  let minor := exp (-gap * T) * lead
  have lead_nn : 0 ≤ lead := (exp_pos _).le
  have minor_nn : 0 ≤ minor := by unfold minor; positivity
  have hlead : ‖C z‖ / 2 * lead ≤ (C z * Complex.exp (phase c T u z)).re :=
    leading_term _ _ hcos
  have minor_bound {s} (hs : s + gap ≤ score c z (u / T)) : exp (s * T) ≤ minor := by
    unfold minor lead
    rw [← exp_add, re_phase _ _ _ _ hT.ne', exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hs hT.le]
  have htail : -(K * minor) ≤
      ∑ w ∈ S.erase z, (C w * Complex.exp (phase c T u w)).re := by
    dsimp only [K]
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun w hw => ?_
    rcases eq_or_ne w (conj z) with rfl | hwz
    · have hphase : phase c T u (conj z) = conj (phase c T u z) := by simp [phase, map_ofNat]
      rw [hphase, hconj, Complex.exp_conj, ← map_mul, Complex.conj_re]
      exact (neg_nonpos.mpr (by positivity)).trans (le_trans (by positivity) hlead)
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
    rw [neg_le]
    apply le_trans (le_trans (neg_le_abs _) (Complex.abs_re_le_norm _))
    rw [norm_mul, Complex.norm_exp, re_phase _ _ _ _ hT.ne']
    exact mul_le_mul_of_nonneg_left (minor_bound (hrest _ hmem hne hwz)) (norm_nonneg _)
  -- Thus the sum meets the target.
  have hlast : minor + K * minor ≤ ‖C z‖ / 2 * lead := by
    simpa [minor, mul_assoc, add_mul] using mul_le_mul_of_nonneg_right hsmall lead_nn
  rw [← Finset.add_sum_erase _ _ hz]
  linarith [minor_bound hB]

variable {G : Type*} [Fintype G]

lemma choose_coefficient {z : ℂ} (C : G → ℂ → ℂ) (hnz : ∃ g, C g z ≠ 0)
    (hconj : ∀ g, C g (conj z) = conj (C g z)) (hsum : z.im = 0 → ∑ g, C g z = 0) :
    ∃ g, C g z ≠ 0 ∧ (z.im = 0 → (C g z).arg = 0) := by
  obtain ⟨g, hg⟩ := hnz
  by_cases h : z.im = 0
  swap
  · exact ⟨g, hg, fun H => (h H).elim⟩
  have him (k) : (C k z).im = 0 := Complex.conj_eq_iff_im.mp (by
    rw [← hconj, Complex.conj_eq_iff_im.mpr h])
  have hpos : ∃ k, 0 < (C k z).re := by
    by_contra! hnonpos
    have : ∑ k, (C k z).re < 0 :=
      Finset.sum_neg' (fun _ _ => hnonpos _) ⟨g, Finset.mem_univ _, (hnonpos g).lt_of_ne
        (fun e => hg (Complex.ext e (him _)))⟩
    rw [← Complex.re_sum, hsum h, Complex.zero_re] at this
    exact lt_irrefl _ this
  obtain ⟨k, hk⟩ := hpos
  exact ⟨k, fun e => by simp [e] at hk, fun _ => Complex.arg_eq_zero_iff.mpr ⟨hk.le, him _⟩⟩

/- A regularly spaced family of windows with large real part of the exponential sum.
For all large `T`, in every block of some fixed length `L` contained in `[a*T,b*T]`
there is a good window of fixed positive length `ℓ`. -/
theorem dominant_windows (hc : 0 < c) {B radius : ℝ} (hr : 0 < radius)
    {ρ : ℂ} (hρ : ρ ∈ S) (hB : B < score c ρ 0)
    (C : G → ℂ → ℂ) (hnz : ∀ z ∈ S, ∃ g, C g z ≠ 0)
    (hconj : ∀ z ∈ S, ∀ g, C g (conj z) = conj (C g z))
    (hsum : ∀ z ∈ S, z.im = 0 → ∑ g, C g z = 0) :
    ∃ g : G, ∃ a b L ℓ : ℝ, 0 < a ∧ a < b ∧ b < radius ∧ 0 < L ∧ 0 < ℓ ∧
      ∀ᶠ T in atTop, ∀ t, a * T ≤ t → t + L ≤ b * T →
        ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Icc x (x + ℓ),
          exp (B * T) ≤ ∑ z ∈ S, (C g z * Complex.exp (phase c T u z)).re := by
  obtain ⟨z, hz, a, b, gap, ha, hab, hb, hgap, hs⟩ := leading_score hc hr hρ hB
  obtain ⟨g, hnz', harg⟩ := choose_coefficient C (hnz z hz) (hconj z hz) (hsum z hz)
  obtain ⟨L, ℓ, hL, hℓ, hwin⟩ := phase_windows c z (C g z) harg
  refine ⟨g, a, b, L, ℓ, ha, hab, hb, hL, hℓ, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    sum_lower_bound (c := c) (B := B) hz (C g) hnz' (hconj z hz g) hgap] with T hT hsum' t ht ht'
  obtain ⟨x, hx, hx', hw⟩ := hwin T t
  refine ⟨x, hx, hx', fun u hu => ?_⟩
  have hinter : u / T ∈ Icc a b :=
    ⟨(le_div_iff₀ hT).mpr ((ht.trans hx).trans hu.1),
     (div_le_iff₀ hT).mpr ((hu.2.trans hx').trans ht')⟩
  exact hsum' u (hs _ hinter).1 (hs _ hinter).2 (hw _ hu)

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Select/Proof.lean -/
section

/- # Weighted excess via a dominant pole

We apply the dominance lemma from `Primes.Select.Dominance` to the finite
Gaussian explicit formula. The quantitative parameters are tailored to the
integer scales of `Primes.Scale` and to the subsequent rounding step. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Selection

noncomputable section

open Filter Real Set Topology

/- ### The exponents

Take `δ = 50 / (2 J + 100)`, so at log scale `T = log(m^2 b^100)`,

* `δ T = 50 log b`,
* `log m = (1/2 - δ) T`.

This allows log dilations in `[0, log b]` and a cutoff radius of
`(log b)/2` in the finite explicit formula. With this choice the
dominant contribution from the pole set can exceed both the error
term and the excess margin `2 b / m`. -/

def delta (J : ℕ) : ℝ := 50 / (2 * J + 100)

lemma delta_pos (J : ℕ) : 0 < delta J := by
  unfold delta
  positivity

lemma delta_limit : Tendsto delta atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_atTop_add_const_right _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))

lemma error_margin {b m T δ : ℝ} (hb : 4 ≤ b) (hm : 0 < m)
    (hb' : δ * T = 50 * log b) (hm' : log m = (1 / 2 - δ) * T) :
    2 * (b / m) + exp ((-1 / 2 + 5 * δ) * T) ≤ exp ((-1 / 2 + 6 * δ) * T) := by
  have hb₀ : 0 < b := by linarith
  have hb₁ : 0 < log b := log_pos (by linarith)
  have hsurplus : 4 ≤ exp (δ * T) :=
    le_trans hb ((log_le_iff_le_exp hb₀).mp (by linarith))
  have hbase : b / m ≤ exp ((-1 / 2 + 5 * δ) * T) := by
    rw [← log_le_iff_le_exp (by positivity), log_div hb₀.ne' hm.ne']
    linarith
  rw [show (-1 / 2 + 6 * δ) * T = δ * T + (-1 / 2 + 5 * δ) * T by ring, exp_add]
  exact le_trans (by linarith [exp_pos ((-1 / 2 + 5 * δ) * T)])
    (mul_le_mul_of_nonneg_right hsurplus (exp_pos _).le)

lemma scale_logs (J : ℕ) (b : ℕ) :
    let m := b ^ J
    let T := log (Xval b m)
    delta J * T = 50 * log b ∧ log m = (1 / 2 - delta J) * T := by
  simp only [delta, Xval, Nat.cast_pow, ← pow_mul, ← pow_add, log_pow]
  constructor <;> push_cast <;> field_simp
  ring

lemma scale_limit (J : ℕ) :
    Tendsto (fun b : ℕ => log (Xval b (b ^ J))) atTop atTop := by
  refine tendsto_log_atTop.comp ?_
  simpa only [Function.comp_def, Xval, Nat.cast_pow, ← pow_mul, ← pow_add] using
    (tendsto_pow_atTop (α := ℝ) (show J * 2 + 100 ≠ 0 by omega)).comp
      tendsto_natCast_atTop_atTop

/- ### Producing a band -/

/- Fill a dilation band with interior-disjoint windows from consecutive blocks on log scale. -/
lemma pack {lo hi L ℓ : ℝ} (hlo : 0 < lo) (hwidth : lo < hi) (hL : 0 < L) (hℓ : 0 < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (b m : ℕ) (T : ℝ) (P : ℝ → Prop), 1 ≤ b →
      1 / c ≤ log m → log m ≤ T → hi * T ≤ log b →
      (∀ t, lo * T ≤ t → t + L ≤ hi * T →
        ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Icc x (x + ℓ), P u) →
      ∃ H, RegularH b m c H ∧
        ∀ s ∈ H.carrier, log s ∈ Icc 0 (log b) ∧ P (log s) := by
  classical
  obtain ⟨c, hc, hc₁, hcℓ, hcL⟩ :
      ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ c ≤ ℓ ∧ c ≤ (hi - lo) / (2 * L) :=
    ⟨min _ (min _ _), by positivity, min_le_left ..,
      (min_le_right ..).trans (min_le_left ..), (min_le_right ..).trans (min_le_right ..)⟩
  refine ⟨c, hc, ?_⟩
  intro b m T P hb hm hmT hTb hblock
  have hlogm : 0 < log m := lt_of_lt_of_le (by positivity) hm
  have hT := hlogm.trans_le hmT
  -- How many blocks fit?
  let n := ⌈c * log m⌉₊
  have hn : (n : ℝ) ≤ 2 * c * log m := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ c * log m by positivity),
      (div_le_iff₀ hc).mp hm]
  have hfit : lo * T + n * L ≤ hi * T := by
    calc
      _ ≤ lo * T + 2 * c * T * L := by gcongr; exact hn.trans (by gcongr)
      _ ≤ lo * T + (hi - lo) * T := by
        rw [show 2 * c * T * L = (c * (2 * L)) * T by ring]
        gcongr
        exact (le_div_iff₀ (by positivity)).mp hcL
      _ = _ := by ring
  -- Place the windows.
  let t (i : Fin n) := lo * T + (i.val : ℝ) * L
  have htlo (i : Fin n) : lo * T ≤ t i := le_add_of_nonneg_right (by positivity)
  have hthi (i : Fin n) : t i + L ≤ hi * T := by
    have hin : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    unfold t
    linarith [mul_le_mul_of_nonneg_right hin hL.le]
  choose x hlo' hhi' hP using fun i => hblock (t i) (htlo i) (hthi i)
  let p (i : Fin n) := (exp (x i), exp (x i + ℓ))
  have hlt (i) : (p i).1 < (p i).2 := exp_lt_exp.mpr (lt_add_of_pos_right _ hℓ)
  have hsep {i j} (h : i < j) : (p i).2 ≤ (p j).1 := by
    apply exp_le_exp.mpr
    refine (hhi' i).trans (le_trans ?_ (hlo' j))
    have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    unfold t
    linarith [mul_le_mul_of_nonneg_right this hL.le]
  have hmono : StrictMono (fun i => (p i).1) := fun _ _ h => (hlt _).trans_le (hsep h)
  let emb : Fin n ↪ ℝ × ℝ :=
    ⟨p, fun _ _ e => hmono.injective (congrArg Prod.fst e)⟩
  let H : Band :=
    { intervals := Finset.univ.map emb
      pos := by
        intro z hz
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
        exact exp_pos _
      lt := by
        intro z hz
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
        exact hlt _
      separated := by
        intro z hz z' hz' h
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hz'
        exact (lt_or_gt_of_ne (ne_of_apply_ne _ h)).imp hsep hsep }
  have hcard : H.card = n := by simp [Band.card, H]
  -- Verify excess predicate and band requirements.
  have hgood : ∀ s ∈ H.carrier, log s ∈ Icc 0 (log b) ∧ P (log s) := by
    intro s hs
    have hpos := H.pos_of_mem hs
    obtain ⟨z, hz, hs₁, hs₂⟩ := H.mem_carrier.mp hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
    have hinter : log s ∈ Icc (x i) (x i + ℓ) :=
      ⟨(le_log_iff_exp_le hpos).mpr hs₁, (log_le_iff_le_exp hpos).mpr hs₂⟩
    exact ⟨⟨le_trans (by positivity) (((htlo i).trans (hlo' i)).trans hinter.1),
      ((hinter.2.trans (hhi' i)).trans (hthi i)).trans hTb⟩, hP _ _ hinter⟩
  refine ⟨H, ⟨?_, ?_, ?_, ?_⟩, hgood⟩
  · intro s hs
    have hb₁ : 1 ≤ (b : ℝ) := by exact_mod_cast hb
    have hpos := H.pos_of_mem hs
    obtain ⟨⟨hs₁, hs₂⟩, -⟩ := hgood s hs
    exact ⟨(div_le_one_of_le₀ hb₁ (by linarith)).trans ((log_nonneg_iff hpos).mp hs₁),
      (log_le_log_iff hpos (by linarith)).mp hs₂⟩
  · rw [hcard]
    exact Nat.le_ceil _
  · rw [hcard]
    refine hn.trans (mul_le_mul_of_nonneg_right ?_ hlogm.le)
    exact le_trans (by linarith) ((one_le_inv₀ hc).mpr (by linarith))
  · intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
    change c ≤ log (exp (x i + ℓ)) - log (exp (x i))
    simpa

end
end Selection

open Selection Filter Real Set Topology

/- Weighted excess by selection of the dominant pole contribution. -/
theorem selects : Selects := by
  intro G _ w r d hexp hmain hconj hreal hpole
  obtain ⟨g₀, ρ, hρ₀, hρ₁, hρ⟩ := hpole
  -- For all sufficiently large J we can use ρ as the witness.
  have hsmall := delta_limit.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 1000 by norm_num))
  have hsmall' := delta_limit.eventually
    (gt_mem_nhds (div_pos (sub_pos.mpr hρ₀) (show (0 : ℝ) < 10 by norm_num)))
  filter_upwards [eventually_gt_atTop 0, hsmall, hsmall'] with J hJ hδ₁ hδ₂ q hq
  let δ := delta J
  have hδ := delta_pos J
  have hρδ : 1 / 2 + 10 * δ < ρ.re := by
    change δ < _ at hδ₂
    linarith
  -- Get the explicit formula at period log q for one sufficiently small
  -- c > 0 so that ρ's score is high.
  let B := -1 / 2 + 6 * δ
  have hnear : ∀ᶠ c in 𝓝[>] (0 : ℝ), B < score c ρ 0 := by
    have hc : Continuous (fun c => score c ρ 0) := by unfold score; fun_prop
    have : B < score 0 ρ 0 := by unfold score B; linarith
    exact (hc.continuousAt.eventually (lt_mem_nhds this)).filter_mono nhdsWithin_le_nhds
  specialize hexp δ hδ hδ₁ ρ hρδ hρ₁ ⟨g₀, hρ⟩
  obtain ⟨c, hc, hscore, S, hρS, _, hS, hnz, hexp⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hnear.and hexp)).exists
  obtain ⟨A, hA, hAc, _, hexp⟩ := hexp (log q) (log_pos (by exact_mod_cast hq))
  -- Apply dominance lemma. No sign choice outside this lemma.
  let C (g : G) (z : ℂ) := r g z * A z
  have hd := dominant_windows hc (div_pos hδ (show (0 : ℝ) < 50 by norm_num)) hρS hscore C
    (fun z hz => (hnz z hz).imp fun g hg => mul_ne_zero hg (hA _ hz))
    (by
      intro z hz g
      unfold C
      rw [map_mul, hconj _ _ (hS _ hz).1, hAc _ hz])
    (by
      intro z hz him
      have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
      have h := hreal z.re (hS z hz).1 (hS z hz).2
      simp only [he] at h
      simp only [C, ← Finset.sum_mul, h, zero_mul])
  obtain ⟨g, lo, hi, L, ℓ, hlo, hwidth, hhi, hL, hℓ, hd⟩ := hd
  -- Pack the good windows into regular bands.
  obtain ⟨k, hk, hpack⟩ := pack hlo hwidth hL hℓ
  refine ⟨g, k, hk, ?_⟩
  have hm : Tendsto (fun b : ℕ => log ((b ^ J : ℕ) : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop hJ.ne'))
  filter_upwards [eventually_ge_atTop 4, hm.eventually (eventually_ge_atTop (1 / k)),
    (scale_limit J).eventually hd, (scale_limit J).eventually hexp] with b hb hm₁ hd hexp
  let m := b ^ J
  let T := log (Xval b m)
  obtain ⟨hscale, hm₂⟩ := scale_logs J b
  have hb' : 1 < (b : ℝ) := by exact_mod_cast show 1 < b from by omega
  have hlog := log_pos hb'
  have hT : 0 < T := pos_of_mul_pos_right (by rw [hscale]; positivity) hδ.le
  have hmT : log m ≤ T := by
    rw [hm₂]
    exact mul_le_of_le_one_left hT.le (by linarith)
  have hhiT : hi * T ≤ log b := by
    linarith [mul_le_mul_of_nonneg_right hhi.le hT.le]
  obtain ⟨H, hH, hgood⟩ := hpack b m T _ (by omega) hm₁ hmT hhiT hd
  obtain ⟨W, hW, hlip, hper, hbound⟩ := hexp
  refine ⟨H, hH, W, hW, hlip, hper, ?_⟩
  -- The dominant signal more than absorbs the error.
  intro s hs
  obtain ⟨⟨hs₀, hslog⟩, hsum⟩ := hgood s hs
  refine le_trans ?_ (hbound g (log s) _ (by rw [abs_of_nonneg hs₀]; linarith) (by linarith))
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast pow_pos (show 0 < b by omega) J
  have hmarg := error_margin (by exact_mod_cast hb) hm₀ hscale hm₂
  have hmain' : log q / d = log q * (r g 1).re := by
    rw [hmain, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.ofReal_re, mul_one_div]
  rw [hmain', add_sub_assoc]
  exact add_le_add le_rfl (le_sub_iff_add_le.mpr (hmarg.trans hsum))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Zeta.lean -/
section

/- # The degree-one prime series for Dedekind zeta -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open OAI.NumberTheory.Transcendence Arith

/- For every continuation, the prime series counting degree-one places
gives the (negative) orders in the half-plane as residues. -/
theorem zeta_hasResidues {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ}
    (hg : IsContinuation K g) :
    HasResidues (fun p => ((Arith.Prime.PIT.ones K p).card : ℂ) * dLog p)
      (fun s => -((meromorphicOrderAt (meromorphicZeta g) s).untop₀ : ℂ)) := by
  have := Thesis.assemblyStepLTheory.{0}
  rw [hg.meromorphicZeta_eq_L]
  simpa [PeriodRelations.Frobenius.CharacterSums.weight] using hecke_hasResidues (1 : CFT.Hecke K)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Theorem.lean -/
section

/- # Prime excess from a strip zero off the line

This module gives the prime excess reduction of Chapter 2.
We bypass the normal closure transfer of zeros: the cyclic analysis of
Frobenius Dirichlet series still applies on the normal closure, and we
transport a pole from the violating field to these Dirichlet series via
`frobZeta` and `zeta_hasResidues`. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter NumberField

/- Reflection lets us assume our zero is on the right. -/
private lemma violating_field (h : ¬ CriticalLine) :
    ∃ (k : Type) (_ : Field k) (_ : NumberField k) (g : ℂ → ℂ) (ρ : ℂ),
      IsContinuation k g ∧ 1 / 2 < ρ.re ∧ ρ.re < 1 ∧ g ρ = 0 := by
  by_contra h'
  apply h
  intro k _ _
  obtain ⟨g, hg, hrefl⟩ := existsContinuation k
  refine ⟨g, hg.entire, hg.one_ne_zero, hg.eqOn, ?_⟩
  intro s h0 h1 hz
  rcases lt_trichotomy s.re (1 / 2) with hl | he | hr
  · exfalso
    apply h'
    refine ⟨k, inferInstance, inferInstance, g, 1 - s, hg, ?_, ?_, hrefl s h0 h1 hz⟩ <;>
      simp only [Complex.sub_re, Complex.one_re] <;> linarith
  · exact he
  · exact (h' ⟨k, inferInstance, inferInstance, g, s, hg, hr, h1, hz⟩).elim

open IntermediateField in
private lemma exists_top_field (k : Type) [Field k] [NumberField k] :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ IsGalois ℚ K ∧
      Nonempty (k →+* K) := by
  let K := normalClosure ℚ k ℂ
  have : IsNormalClosure ℚ k K :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have : Normal ℚ K := IsNormalClosure.normal (K := k)
  exact ⟨K, of_module_finite ℚ K, ⟨⟩,
    ⟨((normalClosure.algHomEquiv ℚ k ℂ).symm IsAlgClosed.lift).toRingHom⟩⟩

variable {K : Type} [Field K] [NumberField K]

/- Restrict to scales with `b` a power of `q`, apply the rounding theorem
and assemble a regular scale at each sufficiently large such point. -/
private lemma frequently_of_smoothed
    (q : ℕ) (hq : 1 < q) (P : ScaleParams) (g : Gal(K/ℚ))
    {r : ℂ → ℂ} (hr : PrimeAnalytic (primeWeight g) r (Module.finrank ℚ K))
    (hs : ∀ᶠ b : ℕ in atTop, ∃ H, RegularH b (b ^ P.J) P.c H ∧
      Smoothed b (b ^ P.J) q H (Module.finrank ℚ K) (primeWeight g)) :
    ∃ᶠ s in Scale.large q P, s.Excess g⁻¹ := by
  rw [Scale.large, frequently_comap, frequently_atTop]
  intro b₀
  obtain ⟨t, ⟨⟨h₀, h₂⟩, H, hH, hsm⟩, hround⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually <|
      (((eventually_ge_atTop b₀).and (eventually_ge_atTop 2)).and hs).and
        (round_statement q P.J hq P.J_large)).exists
  obtain ⟨L, core, hL, hex⟩ := hround H _ _ hH.subset hr.nonneg hr.le hsm
  refine ⟨_, h₀, ⟨_, _, t * P.J, h₂, rfl, (pow_mul ..).symm, L, core, H, hL, hH⟩, rfl, ?_⟩
  rwa [Scale.Excess, inv_inv]

variable [IsGalois ℚ K] {k : Type} [Field k] [NumberField k]

open scoped Classical in
/- Residue formula for any embedded field; at the pole `meromorphicZeta` returns zero. -/
private lemma residue_sum_zero_iff [Fintype Gal(K/ℚ)]
    {r : Gal(K/ℚ) → ℂ → ℂ}
    (hr : ∀ g, PrimeAnalytic (primeWeight g) (r g) (Module.finrank ℚ K))
    (i : k →+* K) {f : ℂ → ℂ} (hf : IsContinuation k f)
    {z : ℂ} (hz : 1 / 2 < z.re) :
    (∑ g, if ∀ x, g (i x) = i x then r g z else 0) = 0 ↔ meromorphicZeta f z ≠ 0 := by
  have h := congrArg (· = 0) ((frobZeta i hr).unique (zeta_hasResidues hf) hz)
  have hd : Module.finrank ℚ k ≠ 0 := Module.finrank_pos.ne'
  simpa [hd, WithTop.untop₀_eq_zero, hf.order_ne_top,
    (hf.meromorphicNFAt z).meromorphicOrderAt_eq_zero_iff, eq_iff_iff] using h

private lemma excess_of_zero
    (i : k →+* K) (ha : FrobAnalytic K)
    {f : ℂ → ℂ} (hf : IsContinuation k f) {ρ : ℂ}
    (hl : 1 / 2 < ρ.re) (hu : ρ.re < 1) (hz : f ρ = 0)
    (q : ℕ) (hq : 1 < q) :
    ∃ (h : Gal(K/ℚ)) (P : ScaleParams), ∃ᶠ s in Scale.large q P, s.Excess h := by
  classical
  let := Fintype.ofFinite Gal(K/ℚ)
  choose r hr using ha
  -- Some Frobenius Dirichlet series has a pole.
  have hpole : ∃ g, r g ρ ≠ 0 := by
    by_contra! h
    exact (residue_sum_zero_iff hr i hf hl).mp (by simp [h]) (by simp [meromorphicZeta, hz])
  obtain ⟨g, hpole⟩ := hpole
  -- For the sign choice at real poles.
  have hsum (x : ℝ) (hx : 1 / 2 < x) (hx' : x < 1) : ∑ g, r g x = 0 := by
    obtain ⟨G, hG, -⟩ := existsContinuation ℚ
    have h : meromorphicZeta G x ≠ 0 := by
      rw [hG.meromorphicZeta_eq_riemannZeta (by exact_mod_cast hx'.ne)]
      exact riemannZeta_real_ne_zero (by linarith) hx'
    simpa using (residue_sum_zero_iff hr (algebraMap ℚ K) hG (z := ↑x) hx).mpr h
  -- Select a weight using the explicit formula and round to bands.
  have hs := selects (d := Module.finrank ℚ K) (Gaussian.explicit hr)
    (fun g => by rw [(hr g).boundary 1 rfl, ite_eq_left rfl])
    (fun g _ => (hr g).conj) hsum ⟨g, ρ, hl, hu, hpole⟩
  obtain ⟨J, hJ, h⟩ := ((eventually_ge_atTop 100000).and hs).exists
  obtain ⟨g', c, hc, h⟩ := h q hq
  exact ⟨g'⁻¹, ⟨J, hJ, c, hc⟩, frequently_of_smoothed q hq _ _ (hr g') h⟩

/- Prime excess lemma. -/
theorem primeTarget : PrimeTarget := by
  intro h
  obtain ⟨k, _, _, f, ρ, hf, hl, hu, hz⟩ := violating_field h
  obtain ⟨K, _, _, i⟩ := exists_top_field k
  have ha := frobAnalytic K
  exact ⟨K, inferInstance, inferInstance, inferInstance, chebotarev K ha,
    fun q hq => excess_of_zero i.some ha hf hl hu hz q hq.one_lt⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Exists.lean -/
section

/- # Existence of digit primes

* Build reduction maps by contraction of ideal powers and equality of cardinalities.
* Representatives: round coordinates (we allow ties up instead of down;
  no need for rounding independence since we choose one preimage per residue).
* Use principal primes and balanced generators. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

variable {K : Type} [Field K] [NumberField K]

private lemma exists_red (v : HeightOneSpectrum (𝓞 K))
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hp : v.asIdeal.absNorm.Prime)
    (j : ℕ) :
    ∃ f : 𝓞 K →+* ZMod (v.asIdeal.absNorm ^ j), RingHom.ker f = v.asIdeal ^ j := by
  let w := v.under ℤ
  have : v.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  let q := v.asIdeal.absNorm
  have hw : w.asIdeal = Ideal.span {(q : ℤ)} := (Ideal.span_singleton_absNorm hp).symm
  let I := v.asIdeal ^ j
  have : CharP (𝓞 K ⧸ I) (q ^ j) := by
    constructor
    intro n
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem,
      ← map_natCast (algebraMap ℤ (𝓞 K)), ← v.intValuation_le_pow_iff_mem,
      ← intValuation_liesOver w v,
      he, pow_one, w.intValuation_le_pow_iff_mem, hw, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    norm_cast
  have hc : Nat.card (𝓞 K ⧸ I) = q ^ j := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact map_pow Ideal.absNorm _ j
  have : Finite (𝓞 K ⧸ I) := (Nat.card_pos_iff.mp (hc.symm ▸ pow_pos hp.pos j)).2
  let := Fintype.ofFinite (𝓞 K ⧸ I)
  rw [Nat.card_eq_fintype_card] at hc
  let e := (ZMod.ringEquiv _ hc).symm
  exact ⟨e.toRingHom.comp (Ideal.Quotient.mk I),
    (RingHom.ker_comp_of_injective _ e.injective).trans Ideal.mk_ker⟩

private lemma approx_int (x : K) :
    ∃ y : 𝓞 K, WidthLE (x - y) (widthCoordCost K) := by
  let f i : ℝ := (integralBasis K).repr x i
  obtain ⟨y, hy⟩ := (RingOfIntegers.basis K).equivFun.surjective (round ∘ f)
  refine ⟨y, ?_⟩
  rw [← zero_add (widthCoordCost K)]
  apply widthLE_of_coordK
  intro i
  have he : (RingOfIntegers.basis K).repr y i = round (f i) := congrFun hy i
  rw [map_sub, Finsupp.sub_apply, RingOfIntegers.coe_eq_algebraMap, integralBasis_repr_apply,
    he, algebraMap_int_eq, eq_intCast, Rat.cast_sub, Rat.cast_intCast, Real.exp_zero]
  exact (abs_sub_round (f i)).trans (by norm_num)

private lemma exists_rep {n : ℕ} (f : 𝓞 K →+* ZMod n)
    (β : 𝓞 K) (hb : β ≠ 0) (hfb : f β = 0) {h : ℝ} (hw : WidthLE β h)
    (x : ZMod n) :
    ∃ y, f y = x ∧ WidthLE y (h + widthCoordCost K) := by
  obtain ⟨x, rfl⟩ := ZMod.ringHom_surjective f x
  obtain ⟨t, ht⟩ := approx_int ((x : K) / β)
  refine ⟨x - β * t, by rw [map_sub, map_mul, hfb, zero_mul, sub_zero], ?_⟩
  have e : ((x - β * t : 𝓞 K) : K) = (β : K) * ((x : K) / β - t) := by
    rw [mul_sub, mul_div_cancel₀ _ (show (β : K) ≠ 0 by simpa using hb)]
    rfl
  apply WidthLE.of_embedding
  rw [e]
  exact (hw.map (algebraMap _ K)).mul ht

/- There are digit primes with arbitrarily large `q`; uniformly bounded loss. -/
theorem exists_digit_prime_uniform (K : Type) [Field K] [NumberField K] :
    ∃ C, ∀ n, ∃ P : DigitPrime K, n < P.q ∧ P.C = C := by
  obtain ⟨B, hBpos, hB⟩ := exists_balanced_generator K
  refine ⟨B + widthCoordCost K, ?_⟩
  intro n
  obtain ⟨v, hprin, he, hp, hn⟩ := hasPrincipalPrimes K n
  let q := v.asIdeal.absNorm
  choose red hred using exists_red v he hp
  have generators (j : ℕ) :
      ∃ y, (j = 0 → y = 1) ∧ Ideal.span {y} = v.asIdeal ^ j ∧ ∀ σ : 𝓞 K →+* ℂ,
        Real.exp (j * digitCost K q - B) ≤ ‖σ y‖ ∧
        ‖σ y‖ ≤ Real.exp (j * digitCost K q + B) := by
    by_cases hz : j = 0
    · subst j
      exact ⟨1, by simp [hBpos.le]⟩
    simp only [hz, false_implies, true_and]
    apply hB
    · obtain ⟨x, hx⟩ := hprin
      change v.asIdeal = Ideal.span {x} at hx
      exact ⟨x ^ j, by rw [hx, Ideal.span_singleton_pow]⟩
    · rw [map_pow, Nat.cast_pow, mul_left_comm, digitCost,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'),
        Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hp.pos)]
  choose β h0 hspan hbal using generators
  have hb (j) : β j ≠ 0 := by
    rw [Ne, ← Ideal.span_singleton_eq_bot, hspan]
    exact pow_ne_zero _ v.ne_bot
  have hfb (j) : red j (β j) = 0 := by
    rw [← RingHom.mem_ker, hred, ← hspan, Ideal.mem_span_singleton]
  have hw (j) : WidthLE (β j) (j * digitCost K q + B) := fun σ => (hbal j σ).2
  choose rep hrep hwrep using fun j => exists_rep (red j) (β j) (hb j) (hfb j) (hw j)
  have hle : B ≤ B + widthCoordCost K := le_add_of_nonneg_right (widthCoordCost_pos K).le
  exact ⟨{
    q := q
    prime_q := hp
    p := v
    β := β
    β_zero := h0 0 rfl
    span_β := hspan
    red := red
    ker_red := hred
    rep := rep
    red_rep := hrep
    C := B + widthCoordCost K
    C_pos := hBpos.trans_le hle
    width_rep' j x := by rw [← add_assoc]; exact hwrep j x
    width_β' j := (hw j).mono (by gcongr)
    β_lower' j σ := le_trans (by gcongr) (hbal j σ).1
  }, hn, rfl⟩

theorem hasDigitPrimes : HasDigitPrimes := by
  intro K _ _ n
  obtain ⟨C, hC⟩ := exists_digit_prime_uniform K
  obtain ⟨P, h, -⟩ := hC n
  exact ⟨P, h⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
