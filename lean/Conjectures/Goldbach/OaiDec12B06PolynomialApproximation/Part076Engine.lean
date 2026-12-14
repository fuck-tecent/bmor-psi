import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic
import Mathlib.Combinatorics.Pigeonhole
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part056TorusInterpolation
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part002PumpBound
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part005RootGrid
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part007Sum
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part040Spec
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part060Growth
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part061Price

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Descent.Walk
section

/-!
# Concentration of loads

This is the potential descent of §i11 of paper 6. We state the impossibility
of any walk game with the following properties:

* Initial state (a monomial of bounded total mass).
* From each state, one can name a divisor (the result of stripping
  parameter dependence). It still has many heavy lanes.
* For any selection of n of those heavy lanes, there is a successor
  state, obtained from the divisor by rearranging the monomial within
  the selected lanes. It must satisfy a bias condition.
* We require these moves only within a bounded depth; with the scales
  used, that is already enough for a contradiction.

The `Walk` below uses predicates on monomials, so a state may
implicitly record additional information.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Descent

open Pace Filter Topology
open Real (log)

variable {L : ℕ}

abbrev Mono (L : ℕ) := Vars L →₀ ℕ

section
variable (p : Pace L) (k : ℕ)

def threshold : ℝ := lam L ^ 2 * k * p.N

def heavy (β : Mono L) : Finset (Lane L) :=
  Finset.univ.filter fun l => threshold p k ≤ laneMass p.w β l

def Light (β : Mono L) : Prop :=
  (∑ l, laneMass p.w β l) ≤ (m L : ℝ)^2 * k * p.N

variable {n S : Type} [Fintype n]

structure Walk (ν : S → n → ℝ) (κ : ℝ)
    (W : ℕ → Mono L → Prop) : Prop where
  start : ∃ β, W 0 β ∧ Light p k β
  step (s) (hs : s < depth L) (α : Mono L) (hα : W s α) (ha : Light p k α) :
    ∃ β, β ≤ α ∧ L^3 < (heavy p k β).card ∧
      ∀ e : n ↪ Lane L, threshold p k ≤ blockMass e p.w β →
      ∃ γ u, W (s+1) γ ∧ SameGrade e β γ ∧
        charge e p.w (ν u) γ ≤ κ/2 * blockMass e p.w β

end

section
variable {p : Pace L} {k : ℕ} {α β : Mono L}

theorem threshold_pos (p : Pace L) (hk : 0 < k) : 0 < threshold p k := by
  have := p.N_pos
  have := lam_pos L
  unfold threshold
  positivity

theorem Light.mono (h : Light p k α) (hle : β ≤ α) : Light p k β :=
  (Finset.sum_le_sum fun l _ => laneMass_mono p.w hle l).trans h

theorem Light.grade {n : Type} [Fintype n] {e : n ↪ Lane L}
    (h : Light p k α) (hg : SameGrade e α β) : Light p k β := by
  refine le_of_eq_of_le ?_ h
  apply Eq.symm
  rw [sum_eq_block_add_off e, sum_eq_block_add_off e (laneMass p.w β)]
  exact congrArg₂ (· + ·) (hg.blockMass_eq p.w) (Finset.sum_congr rfl fun _ hl =>
    hg.laneMass_off p.w (by simpa [Set.mem_range] using hl))
end

namespace Walk

/-! ### Strict loss under biased redistribution

A weighted log tangent inequality. Suppose before redistribution
all the numbers c+x are between exp(−δ) M and M, with x ≥ c.
The redistributed y satisfies ⟨w, y⟩ ≤ 0 for a fixed slope vector w
of strictly positive sum. We sum the inequality
`log((c+y)/M) ≤ (1+tw)(c+y)/M − 1 − log(1+tw)`.
In aggregate the linear y term costs ≤ its value for w=0;
the linear c term costs at most t/2 times the sum of w; and
the last logarithmic discount saves more than that.
-/

variable {n S : Type} [Fintype n]

private theorem tangential (y : n → ℝ) (hy : ∀ i, 0 ≤ y i)
    {c M : ℝ} (hc : 0 < c) (hM : 2 * c ≤ M)
    (hs : ∑ i, (c + y i) ≤ (Fintype.card n : ℝ) * M)
    (w : n → ℝ) (hw : 0 ≤ ∑ i, w i)
    (hbias : ∑ i, w i * y i ≤ 0) (hpos : ∀ i, 0 < 1 + w i) :
    (∑ i, log (c + y i)) + ∑ i, log (1 + w i) ≤
      (Fintype.card n : ℝ) * log M + (∑ i, w i) / 2 := by
  have hm : 0 < M := by linarith
  rw [← Finset.sum_add_distrib]
  apply le_trans (Finset.sum_le_sum (g := fun i =>
    log M - 1 + ((c + y i) + w i * c + w i * y i) / M) ?_)
  · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← le_sub_iff_add_le', div_le_iff₀ hm]
    linarith only [hs, hbias, mul_le_mul_of_nonneg_left hM hw]
  · intro i _
    have h : 0 < c + y i := add_pos_of_pos_of_nonneg hc (hy i)
    have hz := Real.log_le_sub_one_of_pos (div_pos (mul_pos h (hpos i)) hm)
    rw [Real.log_div (mul_pos h (hpos i)).ne' hm.ne', Real.log_mul h.ne' (hpos i).ne'] at hz
    linear_combination hz

private theorem discount {ε : ℝ} (hε : 0 < ε) (v : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < 1 + t * v ∧ t*v - t*ε ≤ log (1 + t*v) := by
  have hs : ContinuousAt (fun t => 1 + t * v) (0 : ℝ) := by fun_prop
  have ha := (continuousAt_const (y := (0:ℝ))).eventually_lt hs (by simp)
  have hb := (continuousAt_const (y := v - ε)).eventually_lt
    ((continuousAt_const (y := v)).div hs (by simp)) (by simpa using hε)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ha, mem_nhdsWithin_of_mem_nhds hb,
    self_mem_nhdsWithin] with t hpos hlt ht
  refine ⟨hpos, le_trans ?_ (Real.one_sub_inv_le_log_of_pos hpos)⟩
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left hlt.le (le_of_lt ht)).trans_eq ?_
  rw [Pi.div_apply]
  field_simp
  ring

private def Drop (ν : S → n → ℝ) (κ δ : ℝ) : Prop :=
  ∀ (x y : n → ℝ) (c : ℝ), 0 < c → (∀ i, c ≤ x i) → (∀ i, 0 ≤ y i) →
    (∀ i j, log (c + x i) ≤ log (c + x j) + δ) →
    ∑ i, x i = ∑ i, y i →
    ∀ u : S, (∑ i, ν u i * y i) ≤ κ/2 * ∑ i, y i →
    (∑ i, log (c + y i)) + δ ≤ ∑ i, log (c + x i)

private theorem exists_drop [Nonempty n] [Finite S]
    {ν : S → n → ℝ} {κ : ℝ} (hκ : 0 < κ) (hν : ∀ u, κ * Fintype.card n ≤ ∑ i, ν u i) :
    ∃ δ > 0, Drop ν κ δ := by
  have he : 0 < κ / 16 := by positivity
  have disc := eventually_all.mpr fun u => eventually_all.mpr fun i =>
    discount he (ν u i - κ/2)
  obtain ⟨t, ha, ht⟩ := (disc.and self_mem_nhdsWithin).exists
  change 0 < t at ht
  let δ := t * (κ / 16)
  have hd : 0 < δ := mul_pos ht he
  refine ⟨δ, hd, ?_⟩
  intro x y c hc hx hy hxy hs u hbias
  let w (i) := t * (ν u i - κ / 2)
  have hw : (Fintype.card n : ℝ) * (8 * δ) ≤ ∑ i, w i := by
    simp only [w, δ, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ]
    linear_combination t * (hν u)
  have disc : ∑ i, (w i - δ) ≤ ∑ i, log (1 + w i) :=
    Finset.sum_le_sum fun i _ => (ha u i).2
  have bias : ∑ i, w i * y i ≤ 0 := by
    simp only [w, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hbias)
  obtain ⟨j, hj⟩ := Finite.exists_max x
  have hMax : (∑ i, (c + y i)) ≤ (Fintype.card n : ℝ) * (c + x j) := by
    rw [Finset.sum_add_distrib, ← hs, ← Finset.sum_add_distrib]
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => add_le_add_right (hj i) c)
  have h := tangential y hy hc (by linarith only [hx j]) hMax w
    ((by positivity : (0:ℝ) ≤ Fintype.card n * (8 * δ)).trans hw) bias (fun i => (ha u i).1)
  have hLow := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hxy j i)
  have hcδ : δ ≤ Fintype.card n * δ :=
    le_mul_of_one_le_left hd.le (by exact_mod_cast Fintype.card_pos)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at disc
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hLow
  linarith only [hd, hw, disc, h, hLow, hcδ]

/-! ### Bucket selection -/

private theorem pigeon {ι : Type} (f : ι → ℝ) {s : Finset ι} {b : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (h : b * Fintype.card n < s.card)
    (h0 : ∀ i, 0 ≤ f i) (hb : ∀ i, f i < b * δ) :
    ∃ e : n ↪ ι, (∀ i, e i ∈ s) ∧ ∀ i j, f (e i) ≤ f (e j) + δ := by
  let bin (i) := ⌊f i / δ⌋₊
  have hn i := div_nonneg (h0 i) hδ.le
  have hr (i) (_ : i ∈ s) : bin i ∈ Finset.range b :=
    Finset.mem_range.mpr ((Nat.floor_lt (hn i)).mpr ((div_lt_iff₀ hδ).mpr (hb i)))
  rw [← Finset.card_range b] at h
  obtain ⟨k, _, hmany⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hr h
  rw [← Fintype.card_coe] at hmany
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hmany.le
  have he i := Finset.mem_filter.mp (e i).property
  refine ⟨e.trans (.subtype _), (fun i => (he i).1), fun i j => ?_⟩
  change f (e i) ≤ f (e j) + δ
  have lo : bin (e j) * δ ≤ f (e j) := (le_div_iff₀ hδ).mp (Nat.floor_le (hn _))
  have hi : f (e i) < (bin (e i) + 1) * δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  rw [(he i).2.trans (he j).2.symm] at hi
  linarith only [hi, lo]

/-! ### Potential and its bounds -/

private def part (p : Pace L) (k : ℕ) (α : Mono L) (l : Lane L) : ℝ :=
  log (threshold p k + laneMass p.w α l) - log (threshold p k)

variable {p : Pace L} {k : ℕ} {α : Mono L}

private theorem part_nonneg (hk : 0 < k) (l : Lane L) :
    0 ≤ part p k α l :=
  sub_nonneg.mpr <| Real.log_le_log (threshold_pos p hk)
    (le_add_of_nonneg_right (laneMass_nonneg ..))

private theorem max_range (hL : 1 ≤ L) :
    log (2 * (m L : ℝ)^2) - log (lam L ^ 2) ≤ 5 * (L : ℝ)^2 := by
  simp only [m, Nat.cast_pow, Nat.cast_ofNat, lam, Real.log_mul (by positivity : (2:ℝ) ≠ 0)
    (show ((2:ℝ)^L)^2 ≠ 0 by positivity), Real.log_pow, Real.log_inv]
  have h2 : log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (L : ℝ))]

private theorem part_le (hL : 1 ≤ L) (hk : 0 < k) (hα : Light p k α) (l : Lane L) :
    part p k α l ≤ 5 * (L : ℝ)^2 := by
  have := lam_pos L
  have hm : 1 ≤ (m L : ℝ) := by exact_mod_cast m_pos L
  have := p.N_pos
  have h : threshold p k ≤ (m L : ℝ)^2 * k * p.N := by
    unfold threshold
    gcongr
    exact (lam_le_one L).trans hm
  have hi : laneMass p.w α l ≤ (m L : ℝ)^2 * k * p.N :=
    le_trans (Finset.single_le_sum (f := laneMass p.w α)
      (fun _ _ => laneMass_nonneg ..) (Finset.mem_univ l)) hα
  have hi' : threshold p k + laneMass p.w α l ≤ 2 * (m L : ℝ)^2 * (k * (p.N : ℝ)) := by
    linarith only [h, hi]
  unfold part
  refine (sub_le_sub_right (Real.log_le_log
    (add_pos_of_pos_of_nonneg (threshold_pos p hk) (laneMass_nonneg ..)) hi') _).trans ?_
  rw [threshold, mul_assoc ((lam L)^2), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity : (lam L)^2 ≠ 0) (by positivity), add_sub_add_right_eq_sub]
  exact max_range hL

private def score (p : Pace L) (k : ℕ) (α : Mono L) : ℝ := ∑ l, part p k α l

private theorem score_nonneg (hk : 0 < k) : 0 ≤ score p k α :=
  Finset.sum_nonneg fun _ _ => part_nonneg hk _

private theorem score_max (hL : 1 ≤ L) (hk : 0 < k) (hα : Light p k α) :
    score p k α ≤ 5 * (L : ℝ)^7 := by
  refine (Finset.sum_le_sum fun _ _ => part_le hL hk hα _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, r, Nat.cast_pow]
  exact le_of_eq (by ring)

private theorem score_mono (hk : 0 < k) {β : Mono L} (hle : β ≤ α) :
    score p k β ≤ score p k α :=
  Finset.sum_le_sum fun _ _ => sub_le_sub_right (Real.log_le_log
    (add_pos_of_pos_of_nonneg (threshold_pos p hk) (laneMass_nonneg ..))
    (add_le_add le_rfl (laneMass_mono _ hle _))) _

variable {W : ℕ → Mono L → Prop} {ν : S → n → ℝ} {κ δ : ℝ}

private theorem score_drop (hk : 0 < k) (hdrop : Drop ν κ δ)
    {e : n ↪ Lane L} {β γ : Mono L} (hgrade : SameGrade e β γ)
    (hmem : ∀ i, threshold p k ≤ laneMass p.w β (e i))
    (hbin : ∀ i j, part p k β (e i) ≤ part p k β (e j) + δ)
    (u : S) (hbias : charge e p.w (ν u) γ ≤ κ/2 * blockMass e p.w β) :
    score p k γ + δ ≤ score p k β := by
  unfold score part
  rw [sum_eq_block_add_off e]
  conv_rhs => rw [sum_eq_block_add_off e]
  rw [add_right_comm]
  refine add_le_add ?_ (Finset.sum_le_sum fun l hl => ?_)
  · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_add_eq_add_sub]
    have hm := hgrade.blockMass_eq p.w
    rw [hm] at hbias
    refine sub_le_sub_right (hdrop (fun i => laneMass p.w β (e i))
      (fun i => laneMass p.w γ (e i)) _ (threshold_pos p hk) hmem
      (fun _ => laneMass_nonneg ..) (fun i j => ?_) hm u hbias) _
    unfold part at hbin
    linarith only [hbin i j]
  · rw [hgrade.laneMass_off p.w (by simpa [Set.mem_range] using hl)]

variable [Nonempty n]

private theorem range_obstruction (hW : Walk p k ν κ W)
    (hL : 1 ≤ L) (hk : 0 < k)
    (hδ : 0 < δ) (hdrop : Drop ν κ δ)
    (b : ℕ) (hb : b * Fintype.card n ≤ L^3) (hb' : 5 * (L:ℝ)^2 < b * δ) :
    depth L * δ ≤ 5 * (L : ℝ)^7 := by
  have claim (s : ℕ) (hs : s ≤ depth L) :
      ∃ α, W s α ∧ Light p k α ∧ score p k α + s * δ ≤ 5 * (L : ℝ)^7 := by
    induction s with
    | zero =>
      obtain ⟨α, hw, ha⟩ := hW.start
      exact ⟨_, hw, ha, by simpa using score_max hL hk ha⟩
    | succ s ih =>
      obtain ⟨α, hw, ha, hsc⟩ := ih (Nat.le_of_succ_le hs)
      obtain ⟨β, hle, hm, hstep⟩ := hW.step s hs α hw ha
      have hb0 := ha.mono hle
      obtain ⟨e, he, hbin⟩ := pigeon (part p k β) hδ (lt_of_le_of_lt hb hm)
        (part_nonneg hk) (fun _ => (part_le hL hk hb0 _).trans_lt hb')
      have hmem i := (Finset.mem_filter.mp (he i)).2
      obtain ⟨i⟩ := ‹Nonempty n›
      obtain ⟨γ, u, hγ, hg, hbias⟩ :=
        hstep e ((hmem i).trans (laneMass_le_blockMass ..))
      refine ⟨_, hγ, hb0.grade hg, ?_⟩
      have h := (score_drop hk hdrop hg hmem hbin u hbias).trans (score_mono hk hle)
      push_cast
      linarith only [h, hsc]
  obtain ⟨_, _, _, h⟩ := claim _ le_rfl
  exact le_trans (le_add_of_nonneg_left (score_nonneg hk)) h

/-- Impossibility of a walk game for large L. -/
theorem obstruction [Finite S] (hκ : 0 < κ) (hν : ∀ u, κ * Fintype.card n ≤ ∑ i, ν u i) :
    ∀ᶠ L in atTop, ∀ (p : Pace L) (k : ℕ), 0 < k → ∀ W, ¬Walk p k ν κ W := by
  obtain ⟨δ, hδ, hdrop⟩ := exists_drop hκ hν
  obtain ⟨d, hd⟩ := exists_nat_gt (5 / δ)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (d * Fintype.card n)] with
    L hL hL' p k hk W hW
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hd' := (div_lt_iff₀ hδ).mp hd
  have hl' : 5 < L * δ :=
    hd'.trans_le (mul_le_mul_of_nonneg_right (by
      exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ Fintype.card_pos) hL') hδ.le)
  have range : depth L * δ ≤ 5 * (L : ℝ)^7 := by
    refine range_obstruction hW hL hk hδ hdrop (d * L^2) ?_ ?_
    · rw [mul_right_comm, pow_succ' L 2]
      exact Nat.mul_le_mul_right _ hL'
    · push_cast
      rw [mul_right_comm (d:ℝ)]
      exact mul_lt_mul_of_pos_right hd' (by positivity)
  rw [depth, Nat.cast_pow, pow_succ' _ 7, mul_right_comm] at range
  exact (mul_lt_mul_of_pos_right hl' (by positivity : 0 < (L : ℝ)^7)).not_ge range

end Walk

end OAI.NumberTheory.Transcendence.CurvePeriods.Descent

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Descent.Signal
section

/-!
# Signals

Detection by a nonzero monomial of a probe, or one of its
derivatives. Here are the support properties we use for this
notion (paper 6 §§i10–11, in dual form):

* Lightness of an initial signal;
* Stripping off parameter dependence (the monomial gets divided);
* If the probe vanishes to high multiplicity on a trimmed family,
  it cannot detect a monomial with concentrated loads. After translation
  from the trimmed tensor to the original, terms above that multiplicity
  involve too many copies of the expensive difference for their combined
  monomial to fit.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Descent

open Pace MvPolynomial Tensor.Dual

variable {L : ℕ}

abbrev Pol (L : ℕ) := MvPolynomial (Vars L) ℂ

def load (p : Pace L) (s : Finset (Lane L)) : Mono L →+ ℝ where
  toFun α := ∑ l ∈ s, laneMass p.w α l
  map_zero' := by simp [laneMass]
  map_add' := by simp [laneMass_add, Finset.sum_add_distrib]

/-- Every support point has weight at least a. -/
def High (w : Mono L →+ ℝ) (f : Pol L) (a : ℝ) : Prop :=
  ∀ α ∈ f.support, a ≤ w α

namespace High
variable {w : Mono L →+ ℝ} {a b : ℝ} {f g : Pol L}
variable {I : Type} {s : Finset I} {F : I → Pol L}

theorem lower (h : High w f a) (hb : b ≤ a) : High w f b :=
  fun α hα => hb.trans (h α hα)

theorem bound {α : Mono L} (hα : α ∈ f.support) (h : High w f a) :
    a ≤ w α := h _ hα

theorem zero : High w 0 a := by simp [High]

theorem const (c : ℂ) : High w (C c) 0 := by
  intro α hα
  rw [eq_zero_of_mem_support_C hα, map_zero]

theorem sum (h : ∀ i ∈ s, High w (F i) a) : High w (∑ i ∈ s, F i) a := by
  intro α hα
  obtain ⟨i, hi, hm⟩ := mem_support_sum hα
  exact h i hi α hm

theorem mul (h : High w f a) (k : High w g b) :
    High w (f * g) (a + b) := by
  rintro α hα
  obtain ⟨_, h₁, _, h₂, rfl⟩ := mem_support_mul hα
  rw [map_add]
  exact add_le_add (h _ h₁) (k _ h₂)

theorem prod (h : ∀ i ∈ s, High w (F i) a) :
    High w (∏ i ∈ s, F i) (s.card * a) := by
  intro α hα
  obtain ⟨_, hm, rfl⟩ := mem_support_prod hα
  rw [map_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i hi => h i hi _ (hm i hi)

theorem mul_C (h : High w f a) (c : ℂ) : High w (f * C c) a :=
  (h.mul (const c)).lower (by simp)

variable {p : Pace L} {t : Finset (Lane L)}

theorem all (f : Pol L) : High (load p t) f 0 :=
  fun _ _ => Finset.sum_nonneg fun _ _ => laneMass_nonneg ..

theorem mul_any (h : High (load p t) f a) (g : Pol L) :
    High (load p t) (f * g) a :=
  (h.mul (all g)).lower (by simp)

theorem any_mul (g : Pol L) (h : High (load p t) f a) :
    High (load p t) (g * f) a :=
  ((all g).mul h).lower (by simp)

end High

/-- Support limit at launch. -/
abbrev Limited (p : Pace L) (f : Pol L) :=
  High (-load p Finset.univ) f (-((m L : ℝ)^2 * p.N))

/-- Difference allowed in trimming away from set t. -/
abbrev Discard (p : Pace L) (t : Finset (Lane L)) (f : Pol L) :=
  High (load p tᶜ) f (lam L * p.N)

variable {p : Pace L} {k : ℕ}

theorem light_side (p : Pace L) (k : ℕ) (α : Mono L) :
    load p (heavy p k α)ᶜ α ≤ r L * threshold p k := by
  unfold load
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine le_trans (Finset.sum_le_sum (g := fun _ => threshold p k) (fun l hl => ?_)) ?_
  · exact le_of_lt (by simpa [heavy] using hl)
  · rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold threshold; positivity)
    exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))

variable {I P : Type} [Fintype I] {f : (Fin k → I) → ℤ} {j : ℕ} {α : Mono L}

/-- Monomial detected by a probe. -/
def Signal (f : (Fin k → I) → ℤ) (j : ℕ) (T E : I → Pol L) (α : Mono L) : Prop :=
  coeff α (splitDot f j T E) ≠ 0

theorem Signal.light {T E : I → Pol L} (h : Signal f 0 T E α)
    (hlim : ∀ i, Limited p (T i)) : Light p k α := by
  suffices hi : High (-load p Finset.univ) (splitDot f 0 T E) (-((m L : ℝ)^2 * k * p.N)) from
    neg_le_neg_iff.mp (hi _ (mem_support_iff.mpr h))
  classical
  rw [splitDot_zero]
  refine High.sum fun i _ => ?_
  rw [mul_comm, ← map_intCast (C : ℂ →+* Pol L)]
  have hr := High.prod (s := Finset.univ) (fun l _ => hlim (i l))
  refine (hr.mul_C _).lower ?_
  rw [Finset.card_univ, Fintype.card_fin]
  exact le_of_eq (by ring)

abbrev Parametric (L : ℕ) (P : Type) := MvPolynomial P (Pol L)

/-- A parameter coefficient has a signal. -/
def Detect (f : (Fin k → I) → ℤ) (j : ℕ) (T E : I → Parametric L P) (α : Mono L) : Prop :=
  ∃ d, coeff α (coeff d (splitDot f j T E)) ≠ 0

variable {A E : I → Parametric L P}

theorem Signal.detach {q : P → Pol L}
    (h : Signal f j (eval q ∘ A) (eval q ∘ E) α) :
    ∃ β, β ≤ α ∧ Detect f j A E β := by
  unfold Signal at h
  rw [← map_splitDot] at h
  rw [eval_eq] at h
  obtain ⟨d, _, hd⟩ := mem_support_sum (mem_support_iff.mpr h)
  obtain ⟨β, hb, _, _, rfl⟩ := mem_support_mul hd
  exact ⟨β, le_self_add, d, mem_support_iff.mp hb⟩

theorem Detect.specialize (h : Detect f j A E α) :
    ∃ q : P → ℂ, Signal f j (eval (C ∘ q) ∘ A) (eval (C ∘ q) ∘ E) α := by
  obtain ⟨d, h⟩ := h
  obtain ⟨q, _, hq⟩ := exists_root_norm_ge_coeff (splitDot f j A E) d (lcoeff ℂ α)
  use q
  unfold Signal
  rw [← map_splitDot]
  exact norm_pos_iff.mp ((norm_pos_iff.mpr h).trans_le hq)

variable {θ : ℝ} {B T G : I → Pol L}

private theorem vanish_poly (h : ∀ x : Vars L → ℂ, ∀ y, PairVanishes f θ (eval x ∘ B) y)
    (Y : I → Polynomial (Pol L)) :
    PairVanishes f θ (Polynomial.C ∘ B) Y := by
  intro s hs
  apply Polynomial.funext
  intro z
  rw [← Polynomial.coe_evalRingHom]
  rw [map_zero, map_splitDot, show Polynomial.evalRingHom z ∘ (Polynomial.C ∘ B) = B
    by funext; simp]
  exact PairVanishes.of_grid (fun _ => Set.univ) (fun _ => Set.infinite_univ) (fun x _ => h x _) s hs

/-- Translation from B (of high multiplicity) to T (may detect the signal).
The mass of the signal must cover more than θk-j discarded copies. -/
theorem Signal.cost {t : Finset (Lane L)} (hsig : Signal f j T G α)
    (h : ∀ x : Vars L → ℂ, ∀ y, PairVanishes f θ (eval x ∘ B) y)
    (hd : ∀ i, Discard p t (T i - B i)) :
    (θ * k - j) * (lam L * p.N) < load p tᶜ α := by
  classical
  let D := T - B
  unfold Signal at hsig
  rw [show T = B + D by dsimp [D]; abel, splitDot_translate] at hsig
  obtain ⟨s, _, hs⟩ := mem_support_sum (mem_support_iff.mpr hsig)
  have hrate : θ * k < s := by
    by_contra! hle
    rw [vanish_poly h _ s hle] at hs
    simp at hs
  have := lam_pos L
  have := p.N_pos
  rw [coeff_splitDot] at hs
  refine (mul_lt_mul_of_pos_right (sub_lt_sub_right hrate (j:ℝ))
    (by positivity : 0 < lam L * p.N)).trans_le ?_
  refine High.bound hs ?_
  refine High.sum fun i _ => High.any_mul _ (High.sum fun u hu =>
    High.mul_any (High.sum fun v hv => High.any_mul _ ?_) _)
  obtain ⟨_, hcu⟩ := Finset.mem_powersetCard.mp hu
  obtain ⟨hvu, hcv⟩ := Finset.mem_powersetCard.mp hv
  have hprod := High.prod (F := fun l => D (i l)) (s := u \ v)
    (fun l _ => hd (i l))
  rwa [Finset.card_sdiff_of_subset hvu, Nat.cast_sub (Finset.card_le_card hvu),
    hcu, hcv] at hprod

/-- Order budget at step s. -/
def Within (L k s j : ℕ) : Prop :=
  (j : ℝ) ≤ s * (k / (m L : ℝ))

theorem Within.start : Within L k 0 0 := by simp [Within]

theorem Within.succ {s j' : ℕ} (h : Within L k s j)
    (h' : (j' : ℝ) ≤ j + k / (m L : ℝ)) : Within L k (s+1) j' := by
  rw [Within, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact h'.trans (add_le_add h le_rfl)

def Slack (L : ℕ) (θ : ℝ) : Prop :=
  (depth L : ℝ) / m L + lam L * r L ≤ θ

open Filter Topology in
theorem slack (hθ : 0 < θ) : ∀ᶠ L in atTop, Slack L θ := by
  unfold Slack depth r
  push_cast
  exact ((pow_little_m 8).tendsto_div_nhds_zero.add (lam_poly 5)).eventually
    (ge_mem_nhds (by simpa using hθ))

theorem Signal.no_trim (hsig : Signal f j T G α)
    (hslack : Slack L θ) {s : ℕ} (hs : s ≤ depth L) (hj : Within L k s j)
    (h : ∀ x : Vars L → ℂ, ∀ y, PairVanishes f θ (eval x ∘ B) y)
    (hd : ∀ i, Discard p (heavy p k α) (T i - B i)) : False := by
  apply (hsig.cost h hd).not_ge
  refine (light_side p k α).trans ?_
  have hrate : lam L * r L * k ≤ θ * k - j := by
    rw [le_sub_iff_add_le, add_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hslack (Nat.cast_nonneg k))
    rw [add_mul]
    refine add_le_add (le_trans hj ?_) le_rfl
    rw [mul_div_left_comm, mul_comm (k:ℝ)]
    gcongr
  have := lam_pos L
  exact le_of_eq_of_le (by unfold threshold; ring) (mul_le_mul_of_nonneg_right hrate (by positivity))

end OAI.NumberTheory.Transcendence.CurvePeriods.Descent

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Descent.Engine
section

/-!
# Descent engine

Assuming the input of the key obstruction and an abstract descent
engine (motivated by §i11–12), we use the arithmetic multiplicity
obstruction to select a probe and the boost to touch off a contradictory
walk.

We also include lemmas for tracking size and integrality of polynomial
constructions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Descent

open Pace MvPolynomial Tensor.Dual
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp)

variable {L : ℕ} {p : Pace L} {P : Type}

/-! ## Tiny objects -/

/-- A distinguished subring of integers. -/
class Whole (R : Type) [CommRing R] where
  whole : Subring R
export Whole (whole)

abbrev integers (R : Type) [CommRing R] [Whole R] : Subring R := whole

instance : Whole ℂ := ⟨⊥⟩

instance {R : Type} [CommRing R] [Whole R] : Whole (MvPolynomial P R) :=
  ⟨coeffsSubring _ whole⟩

structure Tiny {R : Type} [SeminormedCommRing R] [Whole R]
    (x : R) (a : ℝ) : Prop where
  norm : ‖x‖ ≤ exp a
  int : x ∈ integers R

namespace Tiny

variable {R : Type} [SeminormedCommRing R] [Whole R]
  {x y : R} {a b c : ℝ} {Q : Type}

theorem mono (hx : Tiny x a) (h : a ≤ b) : Tiny x b :=
  ⟨hx.norm.trans (Real.exp_le_exp.mpr h), hx.int⟩

theorem zero : Tiny (0 : R) a :=
  ⟨by simpa using (Real.exp_pos a).le, zero_mem _⟩

theorem add (hx : Tiny x a) (hy : Tiny y b)
    (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) : Tiny (x + y) c := by
  refine ⟨(norm_add_le ..).trans ?_, add_mem hx.int hy.int⟩
  have bound {d} (h : d + 1 ≤ c) : exp d * 2 ≤ exp c := by
    refine le_trans ?_ (Real.exp_le_exp.mpr h)
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1)
      (Real.exp_pos _).le
  linarith only [bound ha, bound hb, hx.norm, hy.norm]

theorem mul (hx : Tiny x a) (hy : Tiny y b) : Tiny (x * y) (a + b) := by
  refine ⟨(norm_mul_le ..).trans ?_, mul_mem hx.int hy.int⟩
  rw [Real.exp_add]
  exact mul_le_mul hx.norm hy.norm (norm_nonneg _) (Real.exp_pos _).le

theorem mul_free (hx : Tiny x 0) (hy : Tiny y b) : Tiny (x * y) b :=
  (hx.mul hy).mono (by simp)

theorem sum {I : Type} [Fintype I] {f : I → R}
    (hi : (Fintype.card I : ℝ) ≤ exp a) (h : ∀ i, Tiny (f i) b) :
    Tiny (∑ i, f i) (a + b) := by
  refine ⟨(norm_sum_le_of_le _ (fun i _ => (h i).norm)).trans ?_,
    sum_mem fun i _ => (h i).int⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le

theorem var [NormOneClass R] (i : P) : Tiny (X i : MvPolynomial P R) 0 :=
  ⟨by rw [norm_X, Real.exp_zero], X_mem_coeffsSubring _⟩

theorem const (hx : Tiny x a) : Tiny (C x : MvPolynomial P R) a :=
  ⟨by rw [norm_C]; exact hx.norm, C_mem_coeffsSubring.mpr hx.int⟩

variable {f : MvPolynomial P R}

theorem relabel (hf : Tiny f a) (i : P → Q) : Tiny (rename i f) a := by
  refine ⟨(norm_rename_le ..).trans hf.norm, ?_⟩
  rw [show rename i = bind₁ (X (R := R) ∘ i) by ext; simp]
  exact bind₁_mem_coeffsSubring (x := X ∘ i) hf.int (fun _ => X_mem_coeffsSubring _)

theorem map_C (hf : Tiny f a) :
    Tiny (map C f : MvPolynomial P (MvPolynomial Q R)) a :=
  ⟨by rw [MvPolynomial.norm_map norm_C]; exact hf.norm,
    map_mem_coeffsSubring hf.int (fun _ => C_mem_coeffsSubring.mpr)⟩

theorem flat {f : MvPolynomial P (MvPolynomial Q R)} (hf : Tiny f a) :
    Tiny ((sumAlgEquiv R P Q).symm f) a :=
  ⟨by rw [norm_sumAlgEquiv_symm]; exact hf.norm,
    (sumAlgEquiv_symm_mem_coeffsSubring ..).mpr hf.int⟩

/-- Evaluate at roots of unity: an algebraic integer; its conjugates
are the evaluations at the conjugate roots. -/
theorem roots {g : MvPolynomial P ℂ} (hg : Tiny g a)
    {q : P → qbar} (hq : ∀ i, IsOfFinOrder (q i)) :
    ∃ z : qbar, IsIntegral ℤ z ∧
      (∀ σ : qbar →+* ℂ, σ z = eval (σ ∘ q) g) ∧
      (∀ σ : qbar →+* ℂ, ‖σ z‖ ≤ exp a) := by
  have hi : g ∈ coeffsSubring _ ⊥ := hg.int
  rw [coeffsSubring_bot] at hi
  obtain ⟨f, rfl⟩ := hi
  let z := eval q (map (Int.castRingHom qbar) f)
  have hz (σ : qbar →+* ℂ) :
      σ z = eval (σ ∘ q) (map (Int.castRingHom ℂ) f) := by
    unfold z
    rw [map_eval, map_map, Subsingleton.elim (σ.comp _) (Int.castRingHom ℂ)]
  refine ⟨z, eval_mem (s := integralClosure ℤ qbar) ?_ (fun _ => isIntegral_root (hq _)),
    hz, fun σ => ?_⟩
  · intro d _
    rw [coeff_map]
    exact intCast_mem _ _
  · rw [hz]
    exact (norm_eval_le (fun i => (σ.toMonoidHom.isOfFinOrder (hq i)).norm_eq_one.le) _).trans hg.norm

end Tiny

/-! ## Probe -/

open Shape (Fits Price Full)
variable {O : Shape}

def cap (p : Pace L) : ℝ := (L : ℝ)^20 * p.light

def rate : ℝ := 1 / 10^8

theorem rate_pos : 0 < rate := by unfold rate; positivity

/-- Parametric trim certificate, sized under the cap. -/
structure Trim (p : Pace L) (B : O.Idx → Parametric L P) : Prop where
  tiny (z) : Tiny (B z) (cap p)
  cheap (q : P → ℂ) (x : Vars L → ℂ) :
    Price L (eval x ∘ (eval (C ∘ q) ∘ B)) (O.gather - 1)

/-- A small integral probe of a full target. -/
structure Probe (p : Pace L) (t : O.Idx → ℂ) {k : ℕ}
    (f : (Fin k → O.Idx) → ℤ) : Prop where
  small : Boost.SmallProbe p f
  ne : splitDot f 0 t t ≠ 0
  vanish {P : Type} {B : O.Idx → Parametric L P} (h : Trim p B)
      (q : P → ℂ) (x : Vars L → ℂ) (y : O.Idx → ℂ) :
    PairVanishes f rate (eval x ∘ (eval (C ∘ q) ∘ B)) y

private def atomSet (L : ℕ) (O : Shape) (b c : ℝ) : Set (O.Idx → ℂ) :=
  {v | ∃ t, Atom (Price L) b c t ∧ v = (algebraMap qbar ℂ) ∘ t}

theorem cap_nonneg (p : Pace L) : 0 ≤ cap p := by
  have := p.light_pos
  unfold cap
  positivity

private theorem atom_grid {c : ℝ} {g : O.Idx → MvPolynomial P ℂ}
    (hg : ∀ i, Tiny (g i) (cap p)) (h : ∀ x, Price L (eval x ∘ g) c) (x : P → ℂ) :
    eval x ∘ g ∈ zcl (atomSet L O (2 * cap p) c) := by
  refine mem_zcl_of_grid g _ (fun _ =>
    (infinite_roots qbar).image (algebraMap qbar ℂ).injective.injOn) ?_ x
  intro y hy
  choose q hq hqy using hy
  choose t hi he hb using fun i => (hg i).roots hq
  have e (σ : qbar →+* ℂ) : σ ∘ t = eval (σ ∘ q) ∘ g :=
    funext fun i => he i σ
  refine ⟨t, ⟨hi, fun σ i => (hb i σ).trans ?_, fun σ => ?_⟩, ?_⟩
  · exact Shape.exp_le_two_rpow (by have := cap_nonneg p; positivity) le_rfl
  · rw [e]
    exact h _
  · rw [e, show algebraMap qbar ℂ ∘ q = y from funext hqy]

private theorem flat_eval (q : P → ℂ) (x : Vars L → ℂ)
    (g : Parametric L P) :
    eval (Sum.elim q x) ((sumAlgEquiv ℂ P (Vars L)).symm g) =
      eval x (eval (C ∘ q) g) := by
  unfold eval
  rw [← eval₂Hom_sumAlgEquiv, AlgEquiv.apply_symm_apply]
  change eval₂Hom (eval x) q g = eval x (eval (C ∘ q) g)
  rw [map_eval, show eval x ∘ (C ∘ q) = q from funext fun _ => eval_C _, eval_map]
  rfl

private theorem trim_zcl {B : O.Idx → Parametric L P} (h : Trim p B)
    (q : P → ℂ) (x : Vars L → ℂ) :
    eval x ∘ (eval (C ∘ q) ∘ B) ∈ zcl (atomSet L O (2 * cap p) (O.gather - 1)) := by
  let g : O.Idx → MvPolynomial (P ⊕ Vars L) ℂ :=
    fun i => (sumAlgEquiv ℂ P (Vars L)).symm (B i)
  have e (a : P → ℂ) (b : Vars L → ℂ) :
      eval (Sum.elim a b) ∘ g = eval b ∘ (eval (C ∘ a) ∘ B) := by
    funext i
    exact flat_eval a b (B i)
  have eg (y : P ⊕ Vars L → ℂ) : Price L (eval y ∘ g) (O.gather - 1) := by
    rw [← Sum.elim_comp_inl_inr y, e]
    exact h.cheap _ _
  have hs (i : O.Idx) : Tiny (g i) (cap p) := Tiny.flat (h.tiny i)
  exact Eq.mp (congrArg (fun z => z ∈ zcl (atomSet L O (2 * cap p) (O.gather - 1))) (e q x))
    (atom_grid hs eg (Sum.elim q x))

private theorem all_zcl (p : Pace L) (y : O.Idx → ℂ) :
    y ∈ zcl (atomSet L O (2 * cap p) (O.gather + 1)) := by
  rw [← show eval y ∘ X = y from funext fun _ => eval_X _]
  exact atom_grid (g := X) (fun _ => (Tiny.var _).mono (cap_nonneg _)) (fun _ =>
    (Shape.price_gather _ _).mono (by simp)) _

theorem light_one (p : Pace L) : 1 ≤ p.light :=
  (show (1:ℝ) ≤ p.T by exact_mod_cast p.T_pos).trans p.T_le_light

private theorem ample (p : Pace L) (hL : 2 ≤ (L : ℝ)) :
    10^6 * (2 * cap p) ≤ Boost.budget p := by
  have := p.light_pos
  rw [← mul_assoc, cap, Boost.budget, ← mul_assoc, show 100 = 80 + 20 from rfl, pow_add]
  gcongr
  exact le_trans (by norm_num : (10:ℝ)^6 * 2 ≤ 2^80) (by gcongr)

theorem cap_le (p : Pace L) (hL : 2 ≤ (L : ℝ)) : cap p ≤ Boost.budget p := by
  linarith only [ample p hL, cap_nonneg p]

private theorem two_le_exp {x : ℝ} (hx : 0 ≤ x) : (2:ℝ)^x ≤ exp x := by
  nth_rw 2 [← one_mul x]
  rw [Real.exp_mul]
  exact Real.rpow_le_rpow (by norm_num) (by linarith [Real.add_one_le_exp 1]) hx

open Filter

/-- Tensor pricing makes testing probes. -/
theorem probe [Multiplicity] (hL : 2 ≤ (L : ℝ))
    {t : O.Idx → ℂ} (ht : Full L t) (hs : Fits O (cap p)) :
    ∃ k f, Probe p t (k := k) f := by
  classical
  obtain ⟨y, rfl⟩ : ∃ y : O.Idx → ℤ, t = (fun i => (y i : ℂ)) := by
    refine ⟨fun i => if t i = 0 then 0 else 1, funext fun i => ?_⟩
    rcases ht.target.zero_or_one i with e|e <;> simp [e]
  have := cap_nonneg p
  have hb : 100 ≤ 2 * cap p := by
    unfold cap
    refine le_trans (by norm_num : (100:ℝ) ≤ 2 * (2^20 * 1)) ?_
    gcongr
    exact light_one p
  have big (x) := (Shape.price_gather L x).mono (by simp : O.gather ≤ O.gather + 1)
  have hc : (Nat.card O.Idx : ℝ) ≤ (2:ℝ)^(2 * cap p) := by
    rw [Nat.card_eq_fintype_card]
    exact le_trans hs (Shape.exp_le_two_rpow (by positivity) le_rfl)
  have ev := Multiplicity.exists_sep ht.target (Shape.width_layout ..) hb hc
    zero_lt_one le_rfl le_rfl le_rfl big rate_pos.le (by norm_num [rate]) (by
      rw [show rate = (1/10000)^2 by norm_num [rate], Real.sqrt_sq (by positivity)]
      norm_num)
  obtain ⟨k, hk, f, hf, hn, hv⟩ := ((eventually_gt_atTop 0).and ev).exists
  refine ⟨k, f, ⟨hk, hs.mono (cap_le p hL), fun i => (hf i).trans ?_⟩, ?_, ?_⟩
  · rw [mul_one, div_one]
    exact (two_le_exp (by positivity)).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (ample p hL) (Nat.cast_nonneg _)))
  · change splitDot f 0 (Int.castRingHom ℂ ∘ y) (Int.castRingHom ℂ ∘ y) ≠ 0
    rw [← map_splitDot]
    exact Int.cast_ne_zero.mpr hn
  · intro P B h q x d
    apply PairVanishes.of_zcl_left (trim_zcl h q x)
    rintro _ ⟨a, ha, rfl⟩
    apply PairVanishes.of_zcl_right (all_zcl p d)
    rintro _ ⟨b, hb, rfl⟩
    exact (hv _ _ ha hb).map _

/-! ## The abstract engine -/

variable {n τ : Type} [Fintype n] [DecidableEq n]

abbrev wind (e : n ↪ Lane L) (m : Matrix n n ℂ) : Pol L →ₐ[ℂ] Pol L :=
  pump e (fun _ => m)

theorem unwind (e : n ↪ Lane L) {m : Matrix n n ℂ} (h : IsUnit m) (f : Pol L) :
    wind e m⁻¹ (wind e m f) = f := by
  unfold wind
  rw [pump_pump, show (fun _ : Samples L => m) * (fun _ => m⁻¹) = 1 by
    funext i; exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h), pump_one]
theorem unwind_comp (e : n ↪ Lane L) {m : Matrix n n ℂ} (h : IsUnit m)
    (X : O.Idx → Pol L) : wind e m⁻¹ ∘ (wind e m ∘ X) = X :=
  funext fun i => unwind e h (X i)

structure Chart (n τ : Type) [Fintype n] [DecidableEq n] where
  views : (qbar →+* ℂ) → τ → Prop
  high : Matrix n n ℂ
  low : τ → Matrix n n ℂ
  unit (t) : IsUnit (low t)

structure Maker (p : Pace L) (c : Chart n τ)
    (next : (O.Idx → Pol L) → Prop) (A : O.Idx → Parametric L P) : Prop where
  tiny (z) : Tiny (A z) (cap p)
  deform (e : n ↪ Lane L) (q : P → qbar) (hq : ∀ a, IsOfFinOrder (q a)) :
    Boost.Deform c.views (fun t Z => next (wind e (c.low t)⁻¹ ∘ Z))
      (Boost.height p) (Boost.precision p)
      (wind e c.high ∘ (eval (fun a => C (q a : ℂ)) ∘ A))
  trim (t : Finset (Lane L)) (ht : t.card ≤ L^3) :
    ∃ B : O.Idx → Parametric L P, Trim p B ∧
      ∀ (q : P → ℂ) z, Discard p t (eval (C ∘ q) (A z) - eval (C ∘ q) (B z))

def Makes (p : Pace L) (c : Chart n τ) (next : (O.Idx → Pol L) → Prop)
    (T : O.Idx → Pol L) : Prop :=
  ∀ G : O.Idx → Pol L,
    ∃ (P : Type) (A E : O.Idx → Parametric L P) (q : P → Pol L),
      eval q ∘ A = T ∧ eval q ∘ E = G ∧ Maker p c next A ∧
      (∀ z, Tiny (E z) (cap p))

structure Engine (p : Pace L) (c : Chart n τ)
    (pool : ℕ → (O.Idx → Pol L) → Prop) : Prop where
  fits : Fits O (cap p)
  launch : ∃ t : O.Idx → ℂ, Full L t ∧ t ∈ closure
    {y | ∃ T, pool 0 T ∧ (∀ z, Limited p (T z)) ∧ ∃ x, eval x ∘ T = y}
  step (s) (hs : s < depth L) (T) (hT : pool s T) : Makes p c (pool (s+1)) T

def Runs (p : Pace L) (c : Chart n τ) : Prop :=
  ∃ (O : Shape) (pool : ℕ → (O.Idx → Pol L) → Prop), Engine p c pool

open Arith NumberField

variable {K : Type} [Field K] [NumberField K] {i : RootI K}
  {cmp : Comparison K n} {S : Marks K}

def chart (D : KeyData i cmp S) (h : ℕ) {l : ℕ} (hl : 0 < l) :
    Chart n (InfinitePlace K × S) where
  views := D.views
  high := D.High h
  low := D.Low l
  unit := D.unit_Low hl

private theorem toSmall {A : O.Idx → Parametric L P} (hL : 2 ≤ (L : ℝ))
    (h : ∀ z, Tiny (A z) (cap p)) : Boost.SmallFamily p A :=
  ⟨fun z => ((h z).mono (cap_le p hL)).norm, fun z => (h z).int⟩

set_option maxHeartbeats 600000 in

theorem no_runs [Multiplicity] (D : KeyData i cmp S) (h : ℕ) {l : ℕ} (hl : 0 < l) :
    ∀ᶠ L in atTop, ∀ p : Pace L,
      Boost.Works D h l p → ¬Runs p (chart D h hl) := by
  classical
  have : Nonempty n := ⟨D.k⟩
  filter_upwards [eventually_ge_atTop 2, Walk.obstruction D.κ_pos D.mean, slack rate_pos] with
    L hL hobs hslack p hb
  have hL' : 2 ≤ (L : ℝ) := by exact_mod_cast hL
  rintro ⟨O, pool, he⟩
  obtain ⟨t, ht, ht'⟩ := he.launch
  obtain ⟨k, f, hf⟩ := probe hL' ht he.fits
  apply hobs p k hf.small.pos (fun s α =>
    ∃ j T G, Within L k s j ∧ pool s T ∧ Signal f j T G α)
  constructor
  · have ho : IsOpen {y : O.Idx → ℂ | splitDot f 0 y y ≠ 0} :=
      isOpen_ne_fun (by simp only [splitDot_zero]; fun_prop) continuous_const
    obtain ⟨_, hne, T, hT, hlim, x, rfl⟩ := mem_closure_iff.mp ht' _ ho hf.ne
    obtain ⟨α, ha⟩ : ∃ α, Signal f 0 T T α := by
      by_contra! hn
      apply hne
      rw [← map_splitDot, show splitDot f 0 T T = 0 from MvPolynomial.ext _ _ fun α =>
        (not_not.mp (hn α)).trans (coeff_zero_apply α).symm, map_zero]
    exact ⟨_, ⟨_, _, _, Within.start, hT, ha⟩, ha.light hlim⟩
  · rintro s hs α ⟨j, T, G, hj, hT, ha⟩ hlight
    obtain ⟨P, A, E, q, rfl, rfl, hm, hE⟩ := he.step s hs _ hT G
    obtain ⟨β, hle, hβ⟩ := ha.detach
    refine ⟨_, hle, ?_, ?_⟩
    · by_contra! hcard
      obtain ⟨B, hB, hd⟩ := hm.trim _ hcard
      obtain ⟨q', hq⟩ := hβ.specialize
      exact hq.no_trim hslack hs.le hj (hf.vanish hB q') (hd q')
    · intro e he
      obtain ⟨u, X, E', j', γ, hpool, hγ, hj', hg, hbias⟩ :=
        hb.boost e hf.small (toSmall hL' hm.tiny) (toSmall hL' hE) _ (hm.deform e)
          he (hlight.mono hle) hβ
      refine ⟨_, _, ⟨_, X, _, hj.succ hj', ?_, hγ⟩, hg, hbias⟩
      exact Eq.mp (congrArg (pool _) (unwind_comp e (D.unit_Low hl u) X)) hpool

private theorem pace_freq {D : KeyData i cmp S} (h : D.Unbounded) (L : ℕ) :
    ∃ᶠ p in fast L, ∀ j, ∃ X, D.Sample (p.w j) X := by
  rw [fast, frequently_comap, frequently_atTop]
  intro b
  let T := b+1
  have ht : 0 < T := Nat.succ_pos _
  have ht' : T ≤ T^10 := Nat.le_self_pow (by decide) _
  obtain ⟨w, X, hX, hw, hsep⟩ := h.spaced (m L) (T^10)
  refine ⟨T, Nat.le_succ _, {
    T := T
    w := w
    D j := (∏ k ∈ Finset.univ.erase j, w k) * (T.factorial * T^10)
    N := (∏ k, w k) * (T.factorial * T^10)
    T_pos := ht
    N_eq := ?_
    w_lb j := by exact_mod_cast hw j
    D_lb := ?_
    sep := ?_
    div := ?_
  }, rfl, fun j => ⟨_, hX j⟩⟩
  · intro j
    rw [← mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
  · intro j
    rw [← mul_assoc]
    exact Nat.le_mul_of_pos_left _
      (mul_pos (Finset.prod_pos fun k _ => (hX k).pos) T.factorial_pos)
  · intro j k hjk
    refine le_trans (Nat.mul_le_mul_right _ ht') ?_
    exact_mod_cast hsep _ _ hjk
  · intro d hd hdt j
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (Nat.dvd_factorial (Nat.pos_of_ne_zero hd) hdt) _) _

theorem obstruction [Multiplicity] [Boost.Results] (D : KeyData i cmp S)
    {h l : ℕ} (hh : 0 < h) (hl : 0 < l)
    (heng : ∀ᶠ L in atTop, ∀ᶠ p in fast L, Runs p (chart D h hl)) :
    ¬D.Unbounded := by
  intro hu
  obtain ⟨L, hn, hb, he⟩ :=
    ((no_runs D h hl).and ((Boost.Results.works D hh hl).and heng)).exists
  obtain ⟨p, hp, hb, he⟩ := ((pace_freq hu L).and_eventually (hb.and he)).exists
  exact hn p (hb hp) he

end OAI.NumberTheory.Transcendence.CurvePeriods.Descent

end
end
end
