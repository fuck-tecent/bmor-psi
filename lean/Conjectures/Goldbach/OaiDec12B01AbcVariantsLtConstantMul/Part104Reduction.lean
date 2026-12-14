import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part001Infinity
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part013Pull
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part014Determinant
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part027Expand
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part028Basic
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part040Main
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part046NFLaws
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part059Main
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part075Target
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part090Split
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part099ProbesMain

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ABC.Rational.Deduction
section

/-!
# From finite lists to Theorem A -/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

/-- Reorder an abc triple. -/
theorem reorder {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = c) (hcop : a.Coprime b) :
    ∃ t : Triple, t.c = c ∧ t.a * t.b = a * b := by
  rcases le_total a b with h | h
  · exact ⟨⟨a, b, c, ha, h, hab, hcop⟩, rfl, rfl⟩
  · exact ⟨⟨b, a, c, hb, h, (add_comm ..).trans hab, hcop.symm⟩, rfl, mul_comm ..⟩

private theorem one_le_radical (n : ℕ) : 1 ≤ radical n :=
  Nat.succ_le_of_lt (Finset.prod_pos fun _p hp => (Nat.prime_of_mem_primeFactors hp).pos)

/-- If there is no long finite list, then all exceptional heights are bounded.
Otherwise one could greedily form even an infinite list. -/
private theorem exceptional_bound (hf : Forbidden) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ B : ℝ, ∀ t : Triple, t.R ≤ (1 - η) * t.H → t.H ≤ B := by
  obtain ⟨P, hP, rfl, _⟩ := Param.choose hη hη'
  by_contra! hu
  have h : ∀ s : Finset Triple, (∀ t ∈ s, P.Bad t) →
      ∃ y : Triple, P.Bad y ∧ ∀ t ∈ s, P.scale.separation * t.H ≤ y.H := by
    intro s _
    obtain ⟨B, hB⟩ := (s.finite_toSet.image (fun t => P.scale.separation * t.H)).bddAbove
    obtain ⟨y, hyR, hyH⟩ := hu (max ((P.k : ℝ) ^ 3) B)
    exact ⟨y, ⟨le_trans (le_max_left ..) hyH.le, hyR⟩, fun t ht =>
      le_trans (hB (Set.mem_image_of_mem _ ht)) ((le_max_right ..).trans hyH.le)⟩
  obtain ⟨t, hbad, hspace⟩ := exists_seq_of_forall_finset_exists P.Bad
    (fun x y => P.scale.separation * x.H ≤ y.H) h
  exact hf P hP (fun i => t i.val) (fun i => hbad i.val)
    (fun i j => hspace i.val j.val)

/-- The exceptional heights, if bounded, can be absorbed into one constant.
This is deliberately ineffective; the finite-list argument does not locate
the largest exceptional height. -/
theorem of_forbidden (hf : Forbidden) : Conjecture := by
  intro ε hε
  have hd : 0 < 1 + ε := by positivity
  let η := ε / (1 + ε)
  obtain ⟨B, hB⟩ := exceptional_bound hf (η := η)
    (div_pos hε hd) ((div_le_one hd).mpr (by linarith))
  refine ⟨Real.exp (max B 0), Real.exp_pos _, ?_⟩
  intro a b c ha hb hc hab hcop
  have hr : 1 ≤ (radical (a * b * c) : ℝ) := by exact_mod_cast one_le_radical _
  have hr' : 0 < (radical (a * b * c) : ℝ) := zero_lt_one.trans_le hr
  have hp := Real.rpow_pos_of_pos hr' (1 + ε)
  rw [← Real.log_le_log_iff (by exact_mod_cast hc) (mul_pos (Real.exp_pos _) hp),
      Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, Real.log_rpow hr']
  obtain ⟨t, rfl, ht⟩ := reorder ha hb hab hcop
  rw [← ht] at hr ⊢
  change t.H ≤ max B 0 + (1 + ε) * t.R
  rcases le_total t.R ((1 - η) * t.H) with h | h
  · exact ((hB t h).trans (le_max_left ..)).trans
      (le_add_of_nonneg_right (mul_nonneg hd.le (Real.log_nonneg hr)))
  · calc
      _ = (1 + ε) * ((1 - η) * t.H) := by unfold η; field_simp; ring
      _ ≤ (1 + ε) * t.R := mul_le_mul_of_nonneg_left h hd.le
      _ ≤ _ := le_add_of_nonneg_left (le_max_right ..)

end OAI.NumberTheory.ABC.Rational

end
end
end

-- OAI.NumberTheory.ABC.Rational.Transfer
section

/-!
# Transfer the finite obstruction to integer probes

We apply the finite obstruction over ℚ. The norm argument itself
works over any number field, using the product formula normalized as in
`Transcendence.Arith.Gauge`.

For three divisors `d i` and desired saving `s`, the place cost budget is

`(∑ i, log |d i|ᵥ) - arch(v,s)`.

Its mean is exactly `-s`. At infinity pay from the size bound on
the first probe. At a finite place at most one divisor can be a non-unit,
so we can take its probe; if there is none, any probe works.
-/

namespace OAI.NumberTheory.ABC.Rational
open Real NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge

variable {K : Type} [Field K] [NumberField K]

private lemma choose_divisor {d : Fin 3 → ℕ}
    (hc : Pairwise fun i j => (d i).Coprime (d j)) (v : FinPlace K) :
    ∃ i, ∀ j ≠ i, v.abv (d j) = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, ∀ j ≠ i, ¬ v.resPrime.val ∣ d j := by
    by_cases h : ∃ i, v.resPrime.val ∣ d i
    · obtain ⟨i, hi⟩ := h
      refine ⟨i, fun j hji hj => ?_⟩
      exact Nat.not_coprime_of_dvd_of_dvd v.resPrime.property.one_lt hj hi (hc hji)
    · exact ⟨0, fun j _ hj => h ⟨j, hj⟩⟩
  refine ⟨i, fun j hji => ?_⟩
  have hn : (d j : 𝓞 K) ∉ v.asIdeal := mt (v.natCast_mem _).mp (hi j hji)
  simpa only [map_natCast] using (v.abv_eq_one_iff _).mpr hn

private lemma inf_abv_int (v : InfinitePlace K) (n : ℤ) :
    (Place.inf v).abv n = |(n : ℝ)| :=
  (v.map_intCast n).trans (Int.norm_eq_abs n)

private lemma fin_abv_le_one (v : FinPlace K) (n : ℤ) : v.abv n ≤ 1 := by
  simpa only [map_intCast] using v.abv_le_one (n : 𝓞 K)

section
variable {Row Col : Type} {M : Fin 3 → Matrix Row Col ℤ} {s h : ℝ}

lemma Saving.place (hs : Saving s M) :
    ∃ f : Place K → ℝ, HasMean f (-s) ∧
      ∀ v, ∃ i, ∀ r c, v.abv (M i r c) ≤ exp (f v) := by
  obtain ⟨d, -, hc, hdiv, hbound⟩ := hs
  have hm : HasMean (fun v : Place K => ∑ i, log (v.abv (d i))) 0 := by
    simpa only [Finset.sum_const_zero] using
      hasMean_sum (s := Finset.univ)
        (f := fun i (v : Place K) => log (v.abv (d i)))
        (m := fun _ => 0) (fun i _ => hasMean_log _)
  refine ⟨fun v => (∑ i, log (v.abv (d i))) - arch v s, ?_, ?_⟩
  · simpa only [zero_sub] using hm.sub (hasMean_arch s)
  intro v
  cases v with
  | inf w =>
    refine ⟨0, fun r c => ?_⟩
    have he (i) : (Place.inf w).abv (d i) = d i := w.map_natCast _
    simpa only [he, arch_eq (v := Place.inf w) rfl, inf_abv_int] using hbound r c
  | fin w =>
    obtain ⟨i, hi⟩ := choose_divisor hc w
    refine ⟨i, fun r c => ?_⟩
    dsimp only
    rw [Place.abv_fin, arch_eq_zero (v := Place.fin w) (Place.not_isInf_fin w), sub_zero,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · obtain ⟨k, hk⟩ := hdiv i r c
      refine le_trans ?_ (le_exp_log _)
      rw [hk, Int.cast_mul, Int.cast_natCast, map_mul]
      exact mul_le_of_le_one_right (w.abv.nonneg _) (fin_abv_le_one w k)
    · intro j _ hji
      rw [hi j hji, log_one]

lemma place_upper {b : ℝ} {n : ℤ} (h : |(n : ℝ)| ≤ exp b) (v : Place K) :
    v.abv n ≤ exp (arch v b) := by
  cases v with
  | inf w =>
    rw [inf_abv_int, arch_eq (v := Place.inf w) rfl]
    exact h
  | fin w =>
    rw [arch_eq_zero (v := Place.fin w) (Place.not_isInf_fin w), exp_zero]
    exact fin_abv_le_one w _

private lemma GoodProbe.upper (hs : GoodProbe s h M) (v : Place K) (i r c) :
    v.abv (M i r c) ≤ exp (arch v (3 * h)) :=
  place_upper (hs.1 i r c) v

end

private noncomputable def mkData (K : Type) [Field K] [NumberField K]
    {σ : Scale} (seed : Seed σ) {T : ℕ} (hT : 0 < T)
    {Row Col : Type} [Fintype Row] [Fintype Col] [DecidableEq Col]
    [Nonempty Row] [Nonempty Col]
    (M : Fin σ.N → Fin 3 → Matrix Row Col ℤ)
    (aspect : log (Fintype.card Row) ≤ σ.n + log (Fintype.card Col))
    (hM : ∀ i, GoodProbe (σ.zeta * (T * seed.H i)) (T * seed.H i) (M i)) :
    ProbeData K σ where
  Row := Row
  Col := Col
  Alt := Fin 3
  rowDec := Classical.typeDecidableEq Row
  first := 0
  another := ⟨1, by decide⟩
  halt := le_trans (by norm_num) σ.hS
  h i := T * seed.H i
  h_pos i :=
    have hk : 0 < seed.k := (exp_pos _).trans_le seed.k_lo
    mul_pos (Nat.cast_pos.mpr hT) ((pow_pos hk _).trans_le (seed.H_ge_sq i))
  h_sep i j hij := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (seed.H_sep i j hij) (Nat.cast_nonneg _)
  probe i l := (M i l).map Int.cast
  upper i l v r c := by simpa only [Matrix.map_apply, map_intCast] using (hM i).upper v l r c
  saving i := by
    obtain ⟨f, hf, h⟩ := (hM i).2.1.place (K := K)
    refine ⟨f, hf.light, ?_, ?_⟩
    · rw [hf.eq, neg_mul]
    · simpa only [Matrix.map_apply, map_intCast] using h
  disjoint i l hl r c h c' := by
    apply (mul_eq_zero.mp ?_).resolve_left h
    rw [Matrix.map_apply, Matrix.map_apply, ← Int.cast_mul,
      (hM i).2.2 l hl r c c', Int.cast_zero]
  aspect := aspect

open Filter

/-- The number-field obstruction with K=ℚ implies the integer one. -/
theorem integerObstruction_of_finiteObstruction :
    FiniteObstruction → IntegerObstruction := by
  rintro h σ seed ⟨growth, hT⟩
  apply h σ seed ℚ
  refine ⟨growth, (hT.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro T ⟨⟨Row, Col, _, _, _, _, _, M, hr, hc, ha, hM, hp⟩, hTpos⟩
  let d := mkData ℚ seed hTpos M ha hM
  refine ⟨d, fun _ => rfl, hr, hc, hp.mono ?_⟩
  rintro p ⟨hp, hcert⟩
  let red : 𝓞 ℚ →+* ZMod p :=
    (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
  refine ⟨hp, red, fun target => ?_⟩
  have hprobe : (fun i l => (d.probe i l).map red) =
      fun i l => (M i l).map Int.cast := by
    funext i l r c
    exact map_intCast red _
  rw [hprobe, mul_assoc, mul_assoc]
  exact hcert target

end OAI.NumberTheory.ABC.Rational

end

-- OAI.NumberTheory.ABC.Residual.Formal
section

/-!
# Removing the powers on independent variables

We will represent the jets in §4.5 by first expanding on a family
of independent Witt variables, truncating in an increment, and removing
a common monomial, all before substituting digits. This ordering
also occurs in the proof of `branch:result` in §15 of the manuscript,
where it is useful to control weights across root manipulations.

Here are the definitions of the expansion `formal` and the remainder
`residual` after truncating and dividing.

In detail:

* `formal p e f` evaluates the auxiliary polynomial (written in the
  coordinates for one direction) at `((∏ᵢ Gᵢ ^ eᵢ) + Δ, Y)` with
  independent variables for `Gᵢ`, `Δ`, `Y`.
* We keep terms up to weight `r = ρD` in `Δ`. When substituting,
  higher terms will make no contribution to the desired jets.
  In two of the directions we plug in `Δ = 0` anyway.
* By stability and the direction hypotheses, each kept term contains
  `∏ᵢ (Gᵢ)₀ ^ (b i)`, with `b` here the full order to be removed,
  `b_e * P` in the manuscript. It's crucial to divide by this
  monomial before substituting; this controls degrees for the residual
  with no primality or exact-degree requirement on the substituted
  polynomials.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open OAI.NumberTheory.ABC.Witt MvPolynomial

/-- Variable indices for the expansion. -/
inductive Var (ι : Type*)
  | factor (i : ι)
  | inc
  | other

variable {s : ℕ} {ι R : Type*}

namespace Var

/-- Specify the variables. -/
def assign (g : ι → R) (inc other : R) : Var ι → R
  | .factor i => g i
  | .inc => inc
  | .other => other

/-- Slot-zero index of a factor. -/
def base [NeZero s] (i : ι) : Var ι × Fin s := (.factor i, 0)

end Var

/-- Weight in the increment. -/
def incWt (p : ℕ) : Var ι × Fin s → ℝ :=
  scaledWt p (Var.assign 0 1 0)

variable (p : ℕ) [Fact p.Prime] [Fintype ι] [CommRing R]

/-- Formal expansion on independent variables. -/
def formal (e : ι → ℕ) (f : WP (Fin 2) s R) : WP (Var ι) s R :=
  waeval (p := p)
    ![(∏ i, wx (.factor i) ^ e i) + wx .inc, wx .other] f

/-- The kept part of that expansion. -/
def kept (r : ℝ) (e : ι → ℕ) (f : WP (Fin 2) s R) : WP (Var ι) s R :=
  keep (fun m => Finsupp.weight (incWt p) m ≤ r) (formal p e f)

/-- Residual in the independent variables. -/
def residual [NeZero s] (r : ℝ) (e b : ι → ℕ) (f : WP (Fin 2) s R) :
    WP (Var ι) s R :=
  divAxes (kept p r e f) Var.base b

end OAI.NumberTheory.ABC.Residual

end
end
end

-- OAI.NumberTheory.ABC.Rational.Representatives
section

/-!
# Witnesses for `HasResidual`

In each direction, take the formal residual and substitute according to
the digit polynomials. This is the construction used in proving
`ResidualLemma`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Representatives

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count Residual MvPolynomial

variable {σ : Type} {E : ℕ}

/-- Slot expansion of a digit polynomial. -/
def digitW (p s : ℕ) [Fact p.Prime] :
    MvPolynomial σ ℤ →+* W p s (WP σ s (ZMod p)) :=
  expandW.comp (map (Int.castRingHom _))

/-- Powers removed formally in the factor variables. -/
def powers (p s : ℕ) (ε : ℝ) (T : ℕ) (i : Fin E) : ℕ :=
  p ^ (s - 1) * quota ε T i

variable (p s : ℕ) [Fact p.Prime]

/-- Polynomials to substitute into the formal expansion in direction `ℓ`. -/
def inputs (F : Form σ E) (ℓ : Fin 3) : Var (Fin E) → W p s (WP σ s (ZMod p)) :=
  Var.assign (fun i => digitW p s (F.g ℓ i))
    (digitW p s (discrepancy F.a ℓ)) (digitW p s (F.a (complementCoord ℓ)))

variable {p s}

/-- Common polynomial `Φ` whose jets we want to match. -/
def common (F : Form σ E) (f : WP (Fin 2) s (ZMod p)) : WP σ s (ZMod p) :=
  waeval ![digitW p s (F.a 0), digitW p s (F.a 1)] f

/-- Witness for the residual in direction `ℓ`. -/
def rep [NeZero s] (F : Form σ E) (ε ρ : ℝ) (T : ℕ) (f : WP (Fin 2) s (ZMod p)) (ℓ : Fin 3) :
    WP σ s (ZMod p) :=
  waeval (inputs p s F ℓ)
    (residual p (ρ * (T * (p : ℝ) ^ (s - 1))) powIdx (powers p s ε T)
      (pull (p := p) (fromDir ℓ) f))

end OAI.NumberTheory.ABC.Rational.Representatives

end
end
end

-- OAI.NumberTheory.ABC.Residual.Extract
section

/-!
# Getting the power savings in the formal expansion

Proof of the divisibility of the low-order terms described
in `Formal`. The central lemma `extract` uses §3 stability to
show the divisibility for each factor variable separately. The
simultaneous division is then just monomial division.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Count Vanishing

variable {p s : ℕ} {R ι : Type} [CommRing R]

variable [NeZero s] [DecidableEq (Var ι)]

/-- Weight charging the base slot of factor `i`, plus `pen` times
the increment weight. -/
private def penalized (p : ℕ) (pen : ℝ) (i : ι) : Var ι × Fin s → ℝ :=
  Pi.single (Var.base i) 1 + pen • incWt p

private theorem penalized_nonneg (p : ℕ) (i : ι) {pen : ℝ} (hpen : 0 ≤ pen)
    (j : Var ι × Fin s) :
    0 ≤ penalized p pen i j := by
  apply add_nonneg
  · rw [Pi.single_apply]
    split <;> simp
  · apply mul_nonneg hpen
    apply mul_nonneg
    · rcases j with ⟨_ | _ | _, _⟩ <;> simp [Var.assign]
    · unfold wt
      positivity

variable [Fact p.Prime] [Fintype ι] [CharP R p]

/-- Applying stability once gives a lower weight bound on the entire
expansion. The weight can be different for each factor. -/
private theorem low_penalized (stability : StabilityLemma)
    (e : ι → ℕ) {f : WP (Fin 2) s R}
    (i : ι) (he : 0 < e i) (hp : e i < p)
    {d : ℝ} (hf : Low xBase d (powX p (e i) f)) :
    Low (penalized p (e i * s) i) d (formal p e f) := by
  classical
  unfold formal
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  apply stability (penalized_nonneg p i (by positivity)) he hp hf
  · exact Low.X (by simp [penalized, Var.base, incWt, scaledWt, Var.assign])
  · intro j
    exact Low.X (by simp [penalized, Var.base, incWt, scaledWt, Var.assign, wt])

omit [DecidableEq (Var ι)] in
/-- **Extracting the powers** in the formal expansion.

Apply the second direction property for each factor `i`, retaining
terms through increment weight `r`. If before perturbing the input
we know divisibility to order `ord i`, then by stability we get
divisibility through the required powers as long as the order loss
of `(e i * s) * r` is acceptable.
-/
theorem extract (stability : StabilityLemma)
    {e : ι → ℕ} (he : ∀ i, 0 < e i) (hp : ∀ i, e i < p)
    {f : WP (Fin 2) s R} {ord : ι → ℝ}
    (hf : ∀ i, Low xBase (ord i) (powX p (e i) f))
    {r : ℝ} {b : ι → ℕ}
    (hb : ∀ i, (b i : ℝ) ≤ max 0 (ord i - (e i * (s : ℝ)) * r)) :
    (∏ i, X (Var.base i) ^ b i) * residual p r e b f = kept p r e f := by
  classical
  apply prod_mul_divAxes
  · intro i j h
    exact Var.factor.inj (congrArg Prod.fst h)
  intro m hm i
  obtain ⟨mh, mh'⟩ := mem_support_keep.mp hm
  have hm' := low_penalized stability e i (he i) (hp i) (hf i) m mh
  rw [penalized, Witt.weight_add, Finsupp.weight_single_index,
    nsmul_eq_mul, mul_one, Witt.weight_smul] at hm'
  rw [← Nat.cast_le (α := ℝ)]
  refine (hb i).trans (max_le (by positivity) (sub_le_iff_le_add.mpr ?_))
  exact hm'.trans (by gcongr)

end OAI.NumberTheory.ABC.Residual

end
end
end

-- OAI.NumberTheory.ABC.Residual.Substitute
section

/-!
# Substituting after truncation

The terms discarded from `formal` are high-weight in the increment.
If this increment itself vanishes to high weighted order in each slot
(as it will, by §2 and the relation at each label), the substitution
of the formal residual gives the desired identity on Witt jets.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {p s : ℕ} {ι R : Type*} [CommRing R] [Fact p.Prime]

/-- The discarded terms are of high weight in the increment. -/
theorem high_formal_sub_kept [Fintype ι] (r : ℝ)
    (e : ι → ℕ) (f : WP (Fin 2) s R) :
    High (incWt p) r (formal p e f - kept p r e f) :=
  fun m hm => lt_of_not_ge (onSupp_sub_keep _ _ m hm)

theorem waeval_formal [Fintype ι] {A : Type*} [CommRing A] [Algebra R A]
    (e : ι → ℕ) (f : WP (Fin 2) s R) (g : ι → W p s A) (Δ y : W p s A) :
    waeval (Var.assign g Δ y) (formal p e f) =
      waeval ![(∏ i, g i ^ e i) + Δ, y] f := by
  rw [formal, algHom_waeval]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp [Var.assign], by simp [Var.assign]⟩

variable [Fintype ι] {σ : Type*}

/-- Substituting after extraction recovers the original jets. It's
enough that the slot polynomials substituted for the increment are low
after shifting. That is, their indices respect the slot weights. -/
theorem jet_substitute [NeZero s]
    {e b : ι → ℕ} {f : WP (Fin 2) s R} {r : ℝ}
    (hextract : (∏ i, X (Var.base i) ^ b i) * residual p r e b f = kept p r e f)
    {z : σ → W p s R}
    (g : ι → W p s (WP σ s R)) (Δ y : W p s (WP σ s R))
    (hΔ : WLow (wt p) 1 (W.map (shift z) Δ)) :
    Jet z r (waeval ![(∏ i, g i ^ e i) + Δ, y] f)
      ((∏ i, W.base (g i) ^ b i) *
       waeval (Var.assign g Δ y) (residual p r e b f)) := by
  have eq : (∏ i, W.base (g i) ^ b i) *
      waeval (Var.assign g Δ y) (residual p r e b f) =
      waeval (Var.assign g Δ y) (kept p r e f) := by
    simp [← hextract, Var.base, Var.assign, W.base_apply]
  rw [eq, ← waeval_formal, Jet, ← map_sub, algHom_waeval]
  apply (high_formal_sub_kept r e f).aeval
  have hw (i : σ × Fin s) : 0 ≤ wt p i := by unfold wt; positivity
  rintro ⟨v, j⟩
  cases v
  · simp [incWt, scaledWt, Var.assign]
    exact Low.any hw
  · exact hΔ j
  · simp [incWt, scaledWt, Var.assign]
    exact Low.any hw

end OAI.NumberTheory.ABC.Residual

end
end
end

-- OAI.NumberTheory.ABC.Rational.Agreement
section

/-!
# Comparing the three representatives at the label points

We can extract the specified powers since the jet length is short.
The powers, on substitution, take the desired form by Frobenius.
The residuals therefore recover the common jets at every point.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Representatives

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count Vanishing Residual MvPolynomial

variable {p s T : ℕ} {ε ρ : ℝ} {σ : Type} {E : ℕ}

private theorem powers_le (h : s * ρ ≤ ε / 2) (i : Fin E) :
    let D := T * (p : ℝ) ^ (s - 1)
    (powers p s ε T i : ℝ) ≤
      max 0 ((((powIdx i : ℝ) - 1)/2 - (3/2) * ε * powIdx i) * D -
        (powIdx i * (s : ℝ)) * (ρ * D)) := by
  intro D
  unfold powers quota
  let rate := ((powIdx i : ℝ) - 1)/2 - 2 * ε * powIdx i
  by_cases hrate : 0 ≤ T * rate
  · apply le_max_of_le_right
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (p : ℝ) ^ (s - 1) * (T * rate) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le hrate) (by positivity)
      _ = rate * D := by dsimp only [D]; ring
      _ ≤ _ := by
        have e := mul_le_mul_of_nonneg_left h
          (show 0 ≤ powIdx i * D by unfold D; positivity)
        dsimp only [rate]
        linarith only [e]
  · rw [Nat.floor_eq_zero.mpr ((not_le.mp hrate).trans zero_lt_one), mul_zero, Nat.cast_zero]
    exact le_max_left _ _

variable [Fact p.Prime]

theorem common_eval (F : Form σ E) (f : WP (Fin 2) s (ZMod p)) (z : σ → ℤ) :
    waeval (p := p) (A := ZMod p) (fun i => z i) (common F f) =
      waeval (p := p) ![eval z (F.a 0), eval z (F.a 1)] f := by
  have hd (g : MvPolynomial σ ℤ) :
      W.map (waeval (p := p) (A := ZMod p) (fun i => z i)) (digitW p s g) = eval z g := by
    rw [digitW, RingHom.comp_apply, map_waeval_expandW_self]
    exact (MvPolynomial.map_eval (Int.castRingHom (W p s (ZMod p))) z g).symm
  rw [common, algHom_waeval]
  exact waeval_congr (Fin.forall_fin_two.mpr ⟨hd _, hd _⟩) _

variable [NeZero s]

private theorem base_digitW_pow (g : MvPolynomial σ ℤ) :
    W.base (digitW p s g) ^ (p ^ (s - 1)) = evalU p s g := by
  let q := (iterateFrobenius (WP σ s (ZMod p)) p (s-1)).comp (W.base.comp (digitW p s))
  have h : q = evalU p s := by
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim ..) ?_
    intro j
    simp [q, iterateFrobenius_def, digitW, evalU]
  rw [← h]
  simp [q, iterateFrobenius_def]

omit [NeZero s] in
/-- The auxiliary polynomial written in adapted coordinates and evaluated
on the digits, before truncating in the increment, gives exactly the common
polynomial `Φ`. -/
private theorem adapted_eq (F : Form σ E) (f : WP (Fin 2) s (ZMod p)) (ℓ : Fin 3) :
    waeval ![
        (∏ i, digitW p s (F.g ℓ i) ^ powIdx i) + digitW p s (discrepancy F.a ℓ),
        digitW p s (F.a (complementCoord ℓ))]
        (pull (p := p) (fromDir ℓ) f) = common F f := by
  have he : (∏ i, digitW p s (F.g ℓ i) ^ powIdx i) = digitW p s (F.a ℓ) := by
    simp [Form.a]
  rw [waeval_pull, he, fromDir_corrected]
  rfl

/-- Agreement of a residual with the common jet.
At this step we take as input the increment estimates coming from
the addition relation at the point (see the proof of
`residual_of_stability`). -/
theorem jet_rep (stability : StabilityLemma)
    (F : Form σ E) (hp : E < p) (h : s * ρ ≤ ε / 2)
    {f : WP (Fin 2) s (ZMod p)}
    (hf : TargetGood (p := p) ε (T * (p : ℝ) ^ (s - 1)) fromDir f)
    (ℓ : Fin 3) (z : σ → W p s (ZMod p))
    (hz : WLow (wt p) 1 (W.map (shift z) (digitW p s (discrepancy F.a ℓ)))) :
    Jet z (ρ * (T * (p : ℝ) ^ (s - 1)))
      (common F f)
      ((∏ i, evalU p s (F.g ℓ i) ^ quota ε T i) * rep F ε ρ T f ℓ) := by
  have eq (i : Fin E) :
      evalU p s (F.g ℓ i) ^ quota ε T i =
        (W.base (digitW p s (F.g ℓ i))) ^ powers p s ε T i := by
    rw [powers, pow_mul, base_digitW_pow]
  rw [Finset.prod_congr rfl (fun i _ => eq i), ← adapted_eq F f ℓ, rep, inputs]
  refine jet_substitute ?_ _ _ _ hz
  have less (i : Fin E) : powIdx i < p := (powIdx_le i).trans_lt hp
  exact extract stability powIdx_pos less
    (fun i => (hf.2 ℓ).2 _ (powIdx_pos i) (less i)) (powers_le h)

end OAI.NumberTheory.ABC.Rational.Representatives

end
end
end

-- OAI.NumberTheory.ABC.Residual.CutCost
section

/-!
# Weight account after extraction

Carries weight bounds through the two operations on the formal
expansion: keeping only terms low in increment weight, and
dividing by the extracted powers.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} {ι R : Type*} [CommRing R] [Fact p.Prime] [NeZero s] [Fintype ι]

/-- Bound in any auxiliary weight, for example energy. -/
theorem deg_residual {e : ι → ℕ} {f : WP (Fin 2) s R}
    {w : Var ι × Fin s → ℝ} {d : ℝ}
    (hf : Deg w d (formal p e f)) (r : ℝ) (b : ι → ℕ) :
    Deg w (d - ∑ i, b i * w (Var.base i)) (residual p r e b f) :=
  (hf.keep _).divAxes _ _

/-- Bound in a weight with specified costs at each variable.
Removes the costs for the extracted powers. Allows boosting
the cost of the increment after keeping terms through weight `r`;
for this we add `r` times the increase per unit.
-/
theorem deg_residual_scaled {e : ι → ℕ} {f : WP (Fin 2) s R}
    {g : ι → ℝ} {c c' y d : ℝ}
    (hf : Deg (scaledWt p (Var.assign g c y)) d (formal p e f))
    (hc : c ≤ c') (r : ℝ) (b : ι → ℕ) :
    Deg (scaledWt p (Var.assign g c' y)) (d + (c' - c) * r - ∑ i, b i * g i)
      (residual p r e b f) := by
  have hd : Deg (incWt p) r (kept p r e f) := onSupp_keep _ _
  have h : Deg (scaledWt p (Var.assign g c' y)) (d + (c' - c) * r) (kept p r e f) := by
    rw [show scaledWt p (s := s) (Var.assign g c' y) =
      scaledWt p (Var.assign g c y) + (c' - c) • incWt p by
        funext ⟨v, j⟩
        cases v <;> simp [incWt, scaledWt, Var.assign]
        ring]
    exact (hf.keep _).add_weight (hd.scaled (sub_nonneg.mpr hc))
  simpa [residual, scaledWt, Var.base, Var.assign, wt] using h.divAxes Var.base b

end OAI.NumberTheory.ABC.Residual

end
end
end

-- OAI.NumberTheory.ABC.Residual.Budget
section

/-!
# Weight budgets for the formal expansion

The auxiliary polynomial controls the degree budgets before substitution.
This gives bounds for the residual, with the expected savings. We'll apply
these when substituting digit expressions in `Bounds`.

Besides the case of total slot weight, we allow the first Witt variable of
the direction to have a cheaper cost; then we save by the lower weight
bound in that variable.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count

variable {p s : ℕ} {R ι : Type*} [CommRing R] [Fintype ι]
  {e : ι → ℕ} {f : WP (Fin 2) s R} {D : ℝ}

theorem deg_cheaper {x y d : ℝ}
    (hy : 0 ≤ y) (hx : x ≤ y)
    (hf : Deg (wt p) D f) (hf' : Low (xWt p) d f) :
    Deg (scaledWt p ![x, y]) (y * D - (y - x) * d) f := by
  rw [show scaledWt p (s := s) ![x, y] =
    y • wt p - (y - x) • xWt p by
      funext ⟨i, j⟩
      fin_cases i <;> simp [scaledWt, xWt]
      ring]
  exact (hf.scaled hy).sub_weight (hf'.scaled (sub_nonneg.mpr hx))

variable [Fact p.Prime]

theorem deg_formal {g : ι → ℝ} {x y : ℝ}
    (hf : Deg (scaledWt p ![x, y]) D f)
    (hg : ∑ i, e i * g i ≤ x) :
    Deg (scaledWt p (Var.assign g x y)) D (formal p e f) := by
  apply hf.waeval_scaled
  refine Fin.forall_fin_two.mpr ⟨?_, WDeg.wx_scaled⟩
  refine WDeg.add (WDeg.mono ?_ hg) WDeg.wx_scaled
  exact WDeg.prod fun i _ => WDeg.wx_scaled.pow _

theorem deg_formal_energy [CharP R p]
    (hf : Deg (energy p) D f) :
    Deg (energy p) D (formal p e f) := by
  apply hf.waeval_energy
  refine Fin.forall_fin_two.mpr ⟨?_, WEnergy.wx⟩
  refine WEnergy.add ?_ WEnergy.wx
  exact WEnergy.prod fun i _ => WEnergy.wx.pow _

variable [NeZero s]

/-- The weight budget from a cheaper coordinate. Once terms have been
discarded we can allow extra cost for the increment; the bound changes
only by (extra rate) times (jet length). -/
theorem deg_residual_cheaper {g : ι → ℝ} {x y d c : ℝ}
    (hy : 0 ≤ y) (hx : x ≤ y) (hc : x ≤ c)
    (hf : Deg (wt p) D f) (hf' : Low (xWt p) d f)
    (hg : ∑ i, e i * g i ≤ x) (r : ℝ) (b : ι → ℕ) :
    Deg (scaledWt p (Var.assign g c y))
      (y * D - (y - x) * d + (c - x) * r - ∑ i, b i * g i)
      (residual p r e b f) :=
  deg_residual_scaled (deg_formal (deg_cheaper hy hx hf hf') hg) hc _ _

theorem deg_residual_energy [CharP R p]
    (hf : Deg (energy p) D f) (r : ℝ) (b : ι → ℕ) :
    Deg (energy p) D (residual p r e b f) := by
  simpa [Var.base, energy] using
    deg_residual (deg_formal_energy (e := e) hf) r b

end OAI.NumberTheory.ABC.Residual

end
end
end

-- OAI.NumberTheory.ABC.Rational.ResidualBounds
section

/-!
# Weight bounds in the residual lemma

After removing powers on the formal variables, substitute the digits into
the residual. This preserves the weight and energy bounds as long as
the costs assigned above reflect the degree of the digit polynomials.

The formal expansion allows extra cost on the increment, but here we do
not need it: in the first direction, where the cheap variable is used, the
increment actually vanishes.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Representatives

open OAI.NumberTheory.ABC.Witt Residual Vanishing OAI.NumberTheory.ABC.Count MvPolynomial

variable {σ : Type} {E : ℕ}
variable (F : Form σ E)

/-- The cost assigned to the first coordinate (and increment) for
expansion in direction `ℓ`. -/
private def rate (ℓ : Fin 3) : ℝ :=
  if ℓ = 0 then F.k ℓ else F.K

private theorem rate_le (ℓ : Fin 3) : rate F ℓ ≤ F.K := by
  unfold rate
  split
  · exact_mod_cast F.k_le ℓ
  · exact le_rfl

private theorem k_le_rate (ℓ : Fin 3) :
    ∑ i, powIdx i * (F.n ℓ i : ℝ) ≤ rate F ℓ := by
  unfold rate
  split
  · simp [Form.k]
  · exact_mod_cast F.bound ℓ

private theorem deg_a (ℓ : Fin 3) : Deg 1 F.K (F.a ℓ) := by
  refine Deg.mono ?_ ((k_le_rate F ℓ).trans (rate_le F ℓ))
  exact Deg.prod fun i _ => ((deg_one_nat_iff _).mpr (F.deg ℓ i)).pow _

private theorem deg_discrepancy (ℓ : Fin 3) :
    Deg 1 (rate F ℓ) (discrepancy F.a ℓ) := by
  unfold discrepancy
  split
  · subst ℓ
    rw [rate, ite_eq_right (by decide)]
    exact ((deg_a F 0).add (deg_a F 1)).sub (deg_a F 2)
  · exact Deg.zero

private theorem mu_eq (ℓ : Fin 3) (ε : ℝ) :
    F.mu ε ℓ = F.K - ((F.K : ℝ) - rate F ℓ) * (1/2 - ε) := by
  unfold Form.mu rate
  split
  · subst ℓ; rfl
  · ring

variable {p s : ℕ} [Fact p.Prime]

private theorem deg_digitW {a : MvPolynomial σ ℤ} {d : ℝ} (ha : Deg 1 d a) :
    WDeg (wt p) d (digitW p s a) :=
  (ha.map _).expandW

private theorem deg_inputs (ℓ : Fin 3) (i : Var (Fin E)) :
    WDeg (wt p) (Var.assign (fun j => (F.n ℓ j : ℝ)) (rate F ℓ) F.K i)
      (inputs p s F ℓ i) := by
  cases i
  · exact deg_digitW ((deg_one_nat_iff _).mpr (F.deg ℓ _))
  · exact deg_digitW (deg_discrepancy F ℓ)
  · exact deg_digitW (deg_a F _)

private theorem energy_digitW (a : MvPolynomial σ ℤ) :
    WEnergy (energy p) (digitW p s a) :=
  WEnergy.expandW _

private theorem energy_inputs (ℓ : Fin 3) (i : Var (Fin E)) :
    WEnergy (energy p) (inputs p s F ℓ i) := by
  cases i <;> exact energy_digitW _

variable [NeZero s] {f : WP (Fin 2) s (ZMod p)} {ε ρ : ℝ} {T : ℕ}

theorem deg_rep (ℓ : Fin 3)
    (hf : Deg (wt p) (T * (p : ℝ) ^ (s - 1))
      (pull (p := p) (fromDir ℓ) f))
    (hf' : Low (xWt p) ((1/2 - ε) * (T * (p : ℝ) ^ (s - 1)))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (wt p) ((F.mu ε ℓ * T - ∑ i, (quota ε T i : ℝ) * F.n ℓ i) *
      (p : ℝ) ^ (s - 1)) (rep F ε ρ T f ℓ) := by
  unfold rep
  refine Deg.waeval_scaled ?_ (deg_inputs F ℓ)
  refine Deg.mono (deg_residual_cheaper (by positivity) (rate_le F ℓ) le_rfl hf hf'
    (k_le_rate F ℓ) _ _) ?_
  apply le_of_eq
  conv_rhs => rw [mu_eq, sub_mul, Finset.sum_mul]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [powers, Nat.cast_mul, Nat.cast_pow]
    ring

theorem energy_rep (ℓ : Fin 3)
    (hf : Deg (wt p) (T * (p : ℝ) ^ (s - 1))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (energy p) (((s : ℝ) - 1) * (T * (p : ℝ) ^ (s - 1)))
      (rep F ε ρ T f ℓ) := by
  unfold rep
  exact (deg_residual_energy hf.to_energy _ _).waeval_energy (energy_inputs F ℓ)

end OAI.NumberTheory.ABC.Rational.Representatives

end
end
end

-- OAI.NumberTheory.ABC.Rational.Residual
section

section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count Vanishing Representatives

/-- Estimate on the increment used to correct any discrepancy in the
addition relation: we assume the relation at the point, not a polynomial
identity. -/
private theorem low_inc {p s : ℕ} [Fact p.Prime]
    {σ : Type} {E : ℕ} (F : Form σ E) (ℓ : Fin 3)
    (z : σ → ℤ) (h : eval z (F.a 0) + eval z (F.a 1) = eval z (F.a 2)) :
    WLow (wt p) 1 (W.map (shift (p := p) (fun i => z i))
      (digitW p s (discrepancy F.a ℓ))) := by
  have hd : eval z (discrepancy F.a ℓ) = 0 := by
    unfold discrepancy
    split <;> simp [h]
  rw [digitW, RingHom.comp_apply]
  apply WLow.expandW_shift
  simpa [hd, Function.comp_def] using
    (MvPolynomial.map_eval (Int.castRingHom (W p s (ZMod p))) z (discrepancy F.a ℓ)).symm

/-- Transfer from an auxiliary polynomial as in §3 to the residuals
in three directions (§4.5). -/
theorem residual_of_stability (stability : StabilityLemma) :
    ResidualLemma := by
  intro p s _ _ ε ρ h σ ι E T F hp z iStar hz f hf htarget
  refine ⟨common F f, ?_, fun ℓ => ?_⟩
  · rwa [common_eval]
  · have hd := deg_pull (p := p) (fromDir ℓ) hf.1
    exact ⟨rep F ε ρ T f ℓ,
      deg_rep F ℓ hd (hf.2 ℓ).1,
      energy_rep F ℓ hd,
      fun i => jet_rep stability F hp h hf ℓ _ (low_inc F ℓ _ (hz i))⟩

end OAI.NumberTheory.ABC.Rational

end
end

-- OAI.NumberTheory.ABC.Rational.Reduction
section

/-!
# Theorem A reduced to the finite obstruction
-/

namespace OAI.NumberTheory.ABC.Rational

/-- Finite-list result, from the finite obstruction. -/
theorem forbidden (h : FiniteObstruction) : Forbidden :=
  assemble (integerObstruction_of_finiteObstruction h)
    (Vanishing.target_of_aux_bad Count.auxBound Zero.badBound) probeLemma
    (residual_of_stability Vanishing.stability) splitLemma

/-- Classical abc, from the finite obstruction. -/
theorem reduction (h : FiniteObstruction) : Conjecture :=
  of_forbidden (forbidden h)

end OAI.NumberTheory.ABC.Rational

end
