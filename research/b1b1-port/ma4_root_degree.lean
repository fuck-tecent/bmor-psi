import Mathlib

/-!
# MA4: root-degree encoding for the ATG bridge

This file formalizes the algebraically checkable parts of `ATG.md` MA4:

* the positive root atoms `q^(1/r) - 1` as algebraic integers in the algebraic
  numbers inside `ℂ`, together with their exact house bound;
* the degree-one split-power calculation for a witness supported on tuples with
  one `Q` and one `P` coordinate;
* the exact bridge limit
  `r² * A_r → Σ f(q,p) log q log p`;
* the sharp Archimedean budget rearrangement from MA4 §2.

The open Diophantine approximation obligation and the finite-place sign
argument of MA4 remain paper-level and are not asserted here.
-/

namespace B1B1Port.MA4

open Polynomial Filter
open scoped Topology BigOperators

noncomputable section

/-! ## The algebraic root atoms -/

/-- The algebraic numbers inside `ℂ`. -/
abbrev qbar : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

lemma real_pos_nat_rpow_pow {q r : ℕ} (hr : 0 < r) :
    ((q : ℝ) ^ (1 / (r : ℝ))) ^ r = (q : ℝ) := by
  have h1 : (1 / (r : ℝ)) = ((r : ℝ)⁻¹) := by rw [one_div]
  rw [h1]
  exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg q) hr.ne'

lemma complex_pos_nat_rpow_pow {q r : ℕ} (hr : 0 < r) :
    ((((q : ℝ) ^ (1 / (r : ℝ)) : ℝ) : ℂ) ^ r) = (q : ℂ) := by
  rw [← Complex.ofReal_pow]
  rw [real_pos_nat_rpow_pow hr]
  norm_num

/-- The positive real `r`-th root of `q`, regarded as an algebraic number. -/
def positiveRoot (q r : ℕ) (hr : 0 < r) : qbar := by
  let x : ℝ := (q : ℝ) ^ (1 / (r : ℝ))
  let z : ℂ := (x : ℂ)
  have hzpow : z ^ r = (q : ℂ) := complex_pos_nat_rpow_pow hr
  have hzint : IsIntegral ℚ z := by
    let p : ℚ[X] := X ^ r - C (q : ℚ)
    have hroot : Polynomial.aeval z p = 0 := by
      simp only [p, map_sub, map_pow, aeval_X, aeval_C]
      rw [hzpow]
      norm_num
    exact IsIntegral.of_aeval_monic (monic_X_pow_sub_C (q : ℚ) hr.ne')
      (by rw [natDegree_X_pow_sub_C]; omega)
      (by rw [hroot]; exact isIntegral_zero)
  exact ⟨z, (mem_integralClosure_iff ℚ ℂ).mpr hzint⟩

@[simp] lemma positiveRoot_coe (q r : ℕ) (hr : 0 < r) :
    (positiveRoot q r hr : ℂ) = (((q : ℝ) ^ (1 / (r : ℝ)) : ℝ) : ℂ) := rfl

lemma positiveRoot_pow (q r : ℕ) (hr : 0 < r) :
    (positiveRoot q r hr) ^ r = (q : qbar) := by
  apply Subtype.ext
  change (((positiveRoot q r hr : ℂ)) ^ r) = (q : ℂ)
  rw [positiveRoot_coe]
  exact complex_pos_nat_rpow_pow hr

/-- `q^(1/r)` is integral over `ℤ`, being a root of `X^r - q`. -/
lemma positiveRoot_isIntegral_int (q r : ℕ) (hr : 0 < r) :
    IsIntegral ℤ (positiveRoot q r hr) := by
  let p : ℤ[X] := X ^ r - C (q : ℤ)
  have hp : p.Monic := monic_X_pow_sub_C (q : ℤ) hr.ne'
  have hroot : Polynomial.aeval (positiveRoot q r hr) p = 0 := by
    simp only [p, map_sub, map_pow, aeval_X, aeval_C]
    rw [positiveRoot_pow (q := q) (r := r) hr]
    norm_num
  exact IsIntegral.of_aeval_monic hp
    (by rw [natDegree_X_pow_sub_C]; omega)
    (by rw [hroot]; exact isIntegral_zero)

/-- All embeddings of `q^(1/r)` have modulus `q^(1/r)`. -/
lemma positiveRoot_norm_map (q r : ℕ) (hr : 0 < r)
    (σ : qbar →+* ℂ) :
    ‖σ (positiveRoot q r hr)‖ = (q : ℝ) ^ (1 / (r : ℝ)) := by
  have hpowC : (σ (positiveRoot q r hr)) ^ r = (q : ℂ) := by
    rw [← map_pow, positiveRoot_pow (q := q) (r := r) hr]
    norm_num
  have hnormpow : ‖σ (positiveRoot q r hr)‖ ^ r = (q : ℝ) := by
    have := congrArg norm hpowC
    simpa [Complex.norm_pow, Complex.norm_natCast] using this
  let y : ℝ := (q : ℝ) ^ (1 / (r : ℝ))
  have hy_nonneg : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg q) _
  have hynorm_nonneg : 0 ≤ ‖σ (positiveRoot q r hr)‖ := norm_nonneg _
  have hypow : y ^ r = (q : ℝ) := real_pos_nat_rpow_pow hr
  have hle : ‖σ (positiveRoot q r hr)‖ ≤ y := by
    by_contra h
    have hlt : y < ‖σ (positiveRoot q r hr)‖ := lt_of_not_ge h
    have := (pow_lt_pow_iff_left₀ hy_nonneg hynorm_nonneg hr.ne').mpr hlt
    rw [hypow, hnormpow] at this
    exact lt_irrefl _ this
  have hge : y ≤ ‖σ (positiveRoot q r hr)‖ := by
    by_contra h
    have hlt : ‖σ (positiveRoot q r hr)‖ < y := lt_of_not_ge h
    have := (pow_lt_pow_iff_left₀ hynorm_nonneg hy_nonneg hr.ne').mpr hlt
    rw [hypow, hnormpow] at this
    exact lt_irrefl _ this
  exact le_antisymm hle hge

/-- Total version of the positive root (zero at `r = 0`). -/
def rootOfNat (q r : ℕ) : qbar :=
  if hr : 0 < r then positiveRoot q r hr else 0

@[simp] lemma rootOfNat_eq_positiveRoot {q r : ℕ} (hr : 0 < r) :
    rootOfNat q r = positiveRoot q r hr := by
  unfold rootOfNat
  rw [dite_eq_left hr]

/-- The root-degree atom `q^(1/r) - 1`. -/
def rootLeg (q r : ℕ) : qbar := rootOfNat q r - 1

lemma rootLeg_isIntegral {q r : ℕ} (hr : 0 < r) :
    IsIntegral ℤ (rootLeg q r) := by
  unfold rootLeg
  rw [rootOfNat_eq_positiveRoot hr]
  exact (positiveRoot_isIntegral_int q r hr).sub isIntegral_one

lemma rootLeg_norm_map {q r : ℕ} (hr : 0 < r)
    (σ : qbar →+* ℂ) :
    ‖σ (rootLeg q r)‖ ≤ (q : ℝ) ^ (1 / (r : ℝ)) + 1 := by
  unfold rootLeg
  rw [rootOfNat_eq_positiveRoot hr]
  simp only [map_sub, map_one]
  calc
    ‖σ (positiveRoot q r hr) - 1‖ ≤ ‖σ (positiveRoot q r hr)‖ + ‖(1 : ℂ)‖ :=
      norm_sub_le _ _
    _ = (q : ℝ) ^ (1 / (r : ℝ)) + 1 := by
      rw [positiveRoot_norm_map q r hr σ]
      simp

lemma rootLeg_coe_complex {q r : ℕ} (hr : 0 < r) :
    ((rootLeg q r : qbar) : ℂ) =
      ((((q : ℝ) ^ (1 / (r : ℝ)) : ℝ) : ℂ) - 1) := by
  unfold rootLeg
  rw [rootOfNat_eq_positiveRoot hr]
  simp [positiveRoot_coe]

/-- The bits-scale house bound `log₂(q^(1/r) + 1)`. -/
def rootHouse (q r : ℕ) : ℝ :=
  Real.log ((q : ℝ) ^ (1 / (r : ℝ)) + 1) / Real.log 2

lemma rootHouse_nonneg (q r : ℕ) : 0 ≤ rootHouse q r := by
  unfold rootHouse
  apply div_nonneg
  · apply Real.log_nonneg
    have : 0 ≤ (q : ℝ) ^ (1 / (r : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg q) _
    linarith
  · exact Real.log_nonneg (by norm_num)

/-- Every embedding of `q^(1/r) - 1` has modulus at most `2^(rootHouse q r)`. -/
lemma rootLeg_house {q r : ℕ} (hr : 0 < r) (σ : qbar →+* ℂ) :
    ‖σ (rootLeg q r)‖ ≤ (2 : ℝ) ^ (rootHouse q r) := by
  have hxpos : 0 < (q : ℝ) ^ (1 / (r : ℝ)) + 1 := by
    have := Real.rpow_nonneg (Nat.cast_nonneg q) (1 / (r : ℝ))
    linarith
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hpow : (2 : ℝ) ^ (rootHouse q r) =
      (q : ℝ) ^ (1 / (r : ℝ)) + 1 := by
    unfold rootHouse
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have harg : Real.log 2 * (Real.log ((q : ℝ) ^ (1 / (r : ℝ)) + 1) / Real.log 2) =
        Real.log ((q : ℝ) ^ (1 / (r : ℝ)) + 1) := by
      field_simp [hlog2]
    rw [harg, Real.exp_log hxpos]
  rw [hpow]
  exact rootLeg_norm_map hr σ

/-! ## Split powers and the pair-supported witness -/

/-- Coefficient of `t^j` in `∏ k, (a(i k) + t*b(i k))`. -/
def splitPower {I R : Type} [CommSemiring R]
    (n j : ℕ) (a b : I → R) (i : Fin n → I) : R :=
  (∏ k, (C (a (i k)) + X * C (b (i k)))).coeff j

lemma coeff_prod_affine {I R : Type} [DecidableEq I] [CommSemiring R]
    (s : Finset I) (a b : I → R) (j : ℕ) :
    (∏ k ∈ s, (C (a k) + X * C (b k))).coeff j =
      ∑ t ∈ s.powersetCard j, (∏ k ∈ t, b k) * ∏ k ∈ s \ t, a k := by
  have h : s.powersetCard j = s.powerset.filter (fun t ↦ j = t.card) := by
    ext; simp [eq_comm]
  simp_rw [add_comm (C _) (X * _)]
  rw [Finset.prod_add, finsetSum_coeff, h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc,
    ← _root_.map_prod C, ← _root_.map_prod C, ← _root_.map_mul C,
    mul_comm, coeff_C_mul_X_pow]

lemma splitPower_sum {I R : Type} [CommSemiring R]
    (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        (∏ k ∈ s, b (i k)) * ∏ k ∈ (Finset.univ : Finset (Fin n)) \ s, a (i k) := by
  classical
  exact coeff_prod_affine Finset.univ (a ∘ i) (b ∘ i) j

lemma splitPower_two_one {I R : Type} [CommSemiring R]
    (a b : I → R) (i0 i1 : I) :
    splitPower 2 1 a b ![i0, i1] = a i0 * b i1 + b i0 * a i1 := by
  classical
  rw [splitPower_sum]
  have hset : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by
    decide
  rw [hset]
  have h0 : (Finset.univ \ ({0} : Finset (Fin 2))) = {1} := by decide
  have h1 : (Finset.univ \ ({1} : Finset (Fin 2))) = {0} := by decide
  rw [Finset.sum_pair (by decide : ({0} : Finset (Fin 2)) ≠ {1})]
  rw [h0, h1]
  simp
  ring

/-- Integral pairing with a split power. -/
def splitDot {I R : Type} [Fintype I] [CommRing R] {n : ℕ}
    (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) : R :=
  ∑ i : Fin n → I, (f i : R) * splitPower n j a b i

/-- Index type `Q ⊕ P ⊕ {1}` from MA4. -/
abbrev MA4Index (Q P : Type) := Q ⊕ P ⊕ Unit

def ma4Q {Q P : Type} (q : Q) : MA4Index Q P := Sum.inl q
def ma4P {Q P : Type} (p : P) : MA4Index Q P := Sum.inr (Sum.inl p)
def ma4One (Q P : Type) : MA4Index Q P := Sum.inr (Sum.inr ())

/-- `a_r` on the three-way index type. -/
def rootA {Q P : Type} (qval : Q → ℕ) (r : ℕ) : MA4Index Q P → qbar
  | Sum.inl q => rootLeg (qval q) r
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 1

/-- `b_r` on the three-way index type. -/
def rootB {Q P : Type} (pval : P → ℕ) (r : ℕ) : MA4Index Q P → qbar
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl p) => rootLeg (pval p) r
  | Sum.inr (Sum.inr _) => 0

/-- Integer functional supported on the canonical `(Q q, P p)` tuples. -/
def pairWeight {Q P : Type} [Fintype Q] [Fintype P]
    (F : Q → P → ℤ) (i : Fin 2 → MA4Index Q P) : ℤ := by
  classical
  exact ∑ q : Q, ∑ p : P, if i = ![ma4Q q, ma4P p] then F q p else 0

/-- On a canonical support tuple, the first split power is the product of the
two root-degree atoms. -/
lemma splitPower_rootPair {Q P : Type} {qval : Q → ℕ} {pval : P → ℕ}
    (r : ℕ) (q : Q) (p : P) :
    splitPower 2 1 (rootA qval r) (rootB pval r) ![ma4Q q, ma4P p] =
      rootLeg (qval q) r * rootLeg (pval p) r := by
  rw [splitPower_two_one]
  simp [rootA, rootB, ma4Q, ma4P]

/-- The supported witness computes the double sum `A_r` from MA4. -/
lemma splitDot_pairWeight {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (pval : P → ℕ) (F : Q → P → ℤ) (r : ℕ) :
    splitDot (pairWeight F) 1 (rootA qval r) (rootB pval r) =
      ∑ q : Q, ∑ p : P,
        (F q p : qbar) * (rootLeg (qval q) r * rootLeg (pval p) r) := by
  classical
  unfold splitDot pairWeight
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single (![ma4Q q, ma4P p])]
  · simp [splitPower_rootPair]
  · intro i _ hi
    simp [hi]
  · intro h
    simp at h

/-! ## The exact `r²` bridge limit -/

lemma tendsto_nat_inv_nhdsGT_zero :
    Tendsto (fun r : ℕ => ((r : ℝ)⁻¹)) atTop (𝓝[>] 0) := by
  have h0 : Tendsto (fun r : ℕ => ((r : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
    have hnat : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact hnat.inv_tendsto_atTop
  rw [tendsto_nhdsWithin_iff]
  refine ⟨h0, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr
  simp only [Set.mem_Ioi]
  positivity

/-- `r * (x^(1/r) - 1) → log x` for fixed `x > 0`. -/
lemma tendsto_nat_mul_rpow_sub_one_log {x : ℝ} (hx : 0 < x) :
    Tendsto (fun r : ℕ => (r : ℝ) * (x ^ (1 / (r : ℝ)) - 1))
      atTop (𝓝 (Real.log x)) := by
  have hcomp := (tendsto_rpow_sub_one_log hx).comp tendsto_nat_inv_nhdsGT_zero
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  simp only [Function.comp_apply]
  rw [inv_inv, one_div]

/-- Double-sum bridge sum `A_r`. -/
def rootBridgeSum {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (pval : P → ℕ) (F : Q → P → ℤ) (r : ℕ) : ℝ :=
  ∑ q : Q, ∑ p : P,
    (F q p : ℝ) *
      (((qval q : ℝ) ^ (1 / (r : ℝ)) - 1) *
       ((pval p : ℝ) ^ (1 / (r : ℝ)) - 1))

/-- Limiting double sum `T^× = Σ f(q,p) log q log p`. -/
def rootBridgeLimit {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (pval : P → ℕ) (F : Q → P → ℤ) : ℝ :=
  ∑ q : Q, ∑ p : P,
    (F q p : ℝ) * Real.log (qval q) * Real.log (pval p)

lemma tendsto_finset_sum' {ι β : Type} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → ℕ → β} {a : ι → β}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun r : ℕ => ∑ i ∈ s, f i r) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      have hx' := h x (Finset.mem_insert_self x s)
      have ih' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      exact hx'.add ih'

/-- The MA4 bridge limit: `r² A_r → T^×`. -/
theorem rootBridge_tendsto {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (pval : P → ℕ) (F : Q → P → ℤ)
    (hq : ∀ q, 0 < qval q) (hp : ∀ p, 0 < pval p) :
    Tendsto (fun r : ℕ => (r : ℝ) ^ 2 * rootBridgeSum qval pval F r)
      atTop (𝓝 (rootBridgeLimit qval pval F)) := by
  have hterm (q : Q) (p : P) :
      Tendsto (fun r : ℕ =>
        (F q p : ℝ) *
          (((r : ℝ) * ((qval q : ℝ) ^ (1 / (r : ℝ)) - 1)) *
           ((r : ℝ) * ((pval p : ℝ) ^ (1 / (r : ℝ)) - 1))))
        atTop (𝓝 ((F q p : ℝ) * Real.log (qval q) * Real.log (pval p))) := by
    have h1 := tendsto_nat_mul_rpow_sub_one_log
      (show (0 : ℝ) < (qval q : ℝ) by exact_mod_cast hq q)
    have h2 := tendsto_nat_mul_rpow_sub_one_log
      (show (0 : ℝ) < (pval p : ℝ) by exact_mod_cast hp p)
    have h12 := h1.mul h2
    have hc := (tendsto_const_nhds (x := (F q p : ℝ))).mul h12
    simpa [mul_assoc] using hc
  have hfun : (fun r : ℕ => (r : ℝ) ^ 2 * rootBridgeSum qval pval F r) =
      fun r : ℕ => ∑ q : Q, ∑ p : P,
        (F q p : ℝ) *
          (((r : ℝ) * ((qval q : ℝ) ^ (1 / (r : ℝ)) - 1)) *
           ((r : ℝ) * ((pval p : ℝ) ^ (1 / (r : ℝ)) - 1))) := by
    funext r
    unfold rootBridgeSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hfun]
  have hsumQ : Tendsto
      (fun r : ℕ => ∑ q : Q, ∑ p : P,
        (F q p : ℝ) *
          (((r : ℝ) * ((qval q : ℝ) ^ (1 / (r : ℝ)) - 1)) *
           ((r : ℝ) * ((pval p : ℝ) ^ (1 / (r : ℝ)) - 1))))
      atTop (𝓝 (∑ q : Q, ∑ p : P,
        (F q p : ℝ) * Real.log (qval q) * Real.log (pval p))) := by
    apply tendsto_finset_sum' Finset.univ
    intro q _
    apply tendsto_finset_sum' Finset.univ
    intro p _
    exact hterm q p
  exact hsumQ

/-- The algebraic `splitDot` bridge is the real sum `A_r` after coercion to
`ℂ`. -/
lemma rootBridgeSum_eq_splitDot_map {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (pval : P → ℕ) (F : Q → P → ℤ) {r : ℕ} (hr : 0 < r) :
    rootBridgeSum qval pval F r =
      Complex.re (((splitDot (pairWeight F) 1 (rootA qval r) (rootB pval r) : qbar) : ℂ)) := by
  classical
  rw [splitDot_pairWeight]
  have hcomplex :
      ((∑ q : Q, ∑ p : P,
        (F q p : qbar) * (rootLeg (qval q) r * rootLeg (pval p) r) : qbar) : ℂ) =
      ((rootBridgeSum qval pval F r : ℝ) : ℂ) := by
    rw [rootBridgeSum]
    simp [rootLeg_coe_complex hr]
  rw [hcomplex, Complex.ofReal_re]


/-- The bridge in MA4's `splitDot` form:
`r² · Re(cast(splitDot f 1 a_r b_r)) → T^×`. -/
theorem splitDot_root_bridge_tendsto {Q P : Type} [Fintype Q] [Fintype P]
    (qval : Q → ℕ) (pval : P → ℕ) (F : Q → P → ℤ)
    (hq : ∀ q, 0 < qval q) (hp : ∀ p, 0 < pval p) :
    Tendsto (fun r : ℕ => (r : ℝ) ^ 2 *
      Complex.re (((splitDot (pairWeight F) 1 (rootA qval r) (rootB pval r) : qbar) : ℂ)))
      atTop (𝓝 (rootBridgeLimit qval pval F)) := by
  have h := rootBridge_tendsto qval pval F hq hp
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hrpos : 0 < r := by omega
  rw [rootBridgeSum_eq_splitDot_map qval pval F hrpos]

/-! ## Sharp budget arithmetic from MA4 §2 -/

/-- The Archimedean budget rearrangement: the format lower bound and the
allowed-size upper bound force the stated multiplicity-gain lower bound. -/
theorem ma4_sharp_gain_inequality
    {N r D F H P n θ θ' : ℝ}
    (_hN : 0 < N)
    (hformat :
      2 * (Real.log N - Real.log (Real.log N) - Real.log 2) ≤ n * D)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hn : 0 < n)
    (hstep :
      n * (D + F + 4 + H - (θ' - θ) * P) ≤ Real.log N - 2 * Real.log r) :
    Real.log N + 2 * Real.log r - 2 * Real.log (Real.log N) - 2 * Real.log 2 ≤
      (θ' - θ) * P * n := by
  have hgain :
      n * D + n * (F + 4 + H) - (Real.log N - 2 * Real.log r) ≤
        (θ' - θ) * P * n := by
    nlinarith [hstep]
  have hF4H : 0 ≤ n * (F + 4 + H) := by positivity
  nlinarith

/-- In terms of the multiplicity parameters, the format bound reads
`2(log N − log log N − log 2) ≤ nD`; this convenience lemma records the
rearranged lower bound with the `4` and `H,F ≥ 0` terms absorbed. -/
theorem ma4_gain_lower_bound_from_step
    {N r D F H P n θ θ' : ℝ}
    (hN : 0 < N)
    (hformat :
      2 * (Real.log N - Real.log (Real.log N) - Real.log 2) ≤ n * D)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hn : 0 < n)
    (hstep :
      n * (D + F + 4 + H - (θ' - θ) * P) ≤ Real.log N - 2 * Real.log r) :
    Real.log N + 2 * Real.log r - 2 * Real.log (Real.log N) - 2 * Real.log 2 ≤
      (θ' - θ) * P * n :=
  ma4_sharp_gain_inequality hN hformat hF hH hn hstep

end

end B1B1Port.MA4
