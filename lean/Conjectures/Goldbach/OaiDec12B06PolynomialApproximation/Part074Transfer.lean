import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part060Orbit
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part056TorusInterpolation
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part002PumpBound
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part005RootGrid
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part040Spec
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part043Global
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part060Growth

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Stage
section

/-!
# A stage of propagation by the product formula

The arithmetic heart of dual boosting. We pass from an integral
polynomial detected by a high jet to a conjugate with a not-too-small
low-view coefficient whose charge is favorable. See `Stage.propagate`. Also prepare
such stages and budgets asymptotically via the jet estimate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Boost

open NumberField OAI.NumberTheory.Transcendence.Arith MvPolynomial Pace
open Real (exp)
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {K : Type} [Field K] [NumberField K] {i : RootI K}
  {n : Type} [Fintype n] [DecidableEq n]
  {cmp : Comparison K n} {S : Marks K}

/-- Integral transition to rational finite-test coordinates, viewed
as a matrix from base variables to variables in the finite-test chart.
A scalar is allowed to clear denominators. -/
structure FinAdj (D : KeyData i cmp S) (lo : ℕ) (R : ℝ)
    (p : S.finite) (J : Matrix n n K) (c : K) : Prop where
  integral j k : IsIntegral ℤ (J j k)
  cancels : J * (c • D.finiteTest p) = 1
  scale : p.val.abv c ≤ exp R
  compat v : RespectsWeight (D.wt (S.fin p))
    (D.Low lo (v, S.fin p) * J.map (i.embedding v))
  bound v j k : ‖(D.Low lo (v, S.fin p) * J.map (i.embedding v)) j k‖ ≤ exp R

structure Bounds (D : KeyData i cmp S) (hi lo : ℕ) (R : ℝ) : Prop where
  lo_pos : 0 < lo
  one_le : 1 ≤ R
  kappa : D.κ ≤ R
  card : (Fintype.card n : ℝ) ≤ R
  big : D.A ≤ R / 2
  abswt u j : |D.wt u j| ≤ R / 2
  high j : ∑ k, ‖D.High hi j k‖ ≤ exp R
  low t j k : ‖(D.Low lo t)⁻¹ j k‖ ≤ exp R
  finite (p : S.finite) : ∃ J c, FinAdj D lo R p J c

section Bounds

open Filter

private lemma eventually_finAdj (D : KeyData i cmp S) (lo : ℕ) (p : S.finite) :
    ∀ᶠ R : ℝ in atTop, ∃ J c, FinAdj D lo R p J c := by
  let M := D.finiteTest p
  obtain ⟨b, hb, _, h⟩ := Place.exists_denominator
    (fun jk : n × n => M⁻¹ jk.1 jk.2) (Set.finite_range _)
  let J := (b : K) • M⁻¹
  let c := (b : K)⁻¹
  have hscale : ∀ᶠ R in atTop, p.val.abv c ≤ exp R :=
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  have hbound : ∀ᶠ R in atTop, ∀ v j k,
      ‖(D.Low lo (v, S.fin p) * J.map (i.embedding v)) j k‖ ≤ exp R := by
    simp only [eventually_all]; intros
    exact Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hscale, hbound] with R hs hd
  refine ⟨J, c, fun j k => h (j, k), ?_, hs, ?_, hd⟩
  · let := (D.unit_finiteTest p).invertible
    change ((b : K) • M⁻¹) * ((b : K)⁻¹ • M) = _
    rw [smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ (by exact_mod_cast hb.ne'),
      Matrix.inv_mul_of_invertible]
  · intro v
    have : J.map (i.embedding v) = (b : ℂ) • (M.map (i.embedding v))⁻¹ := by
      rw [← map_matrix_inv]
      ext; simp [J]
    rw [this, mul_smul_comm]
    exact (D.Low_compat lo v p).smul _

lemma eventually_bounds (D : KeyData i cmp S) (hi : ℕ) {lo : ℕ} (hlo : 0 < lo) :
    ∀ᶠ R : ℝ in atTop, Bounds D hi lo R := by
  have hw : ∀ᶠ R : ℝ in atTop, ∀ u j, |D.wt u j| ≤ R / 2 := by
    simp only [eventually_all]
    intro u j
    filter_upwards [eventually_ge_atTop (2 * |D.wt u j|)] with R h
    linarith
  have hh : ∀ᶠ R in atTop, ∀ j, ∑ k, ‖D.High hi j k‖ ≤ exp R :=
    eventually_all.mpr fun j => Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  have hl : ∀ᶠ R in atTop, ∀ t j k, ‖(D.Low lo t)⁻¹ j k‖ ≤ exp R := by
    simp only [eventually_all]; intros
    exact Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  have hf : ∀ᶠ R in atTop, ∀ p, ∃ J c, FinAdj D lo R p J c :=
    eventually_all.mpr (eventually_finAdj D lo)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop D.κ,
      eventually_ge_atTop (Fintype.card n : ℝ), eventually_ge_atTop (2 * D.A),
      hw, hh, hl, hf]
    with R h1 hk hc hA hw hh hl hf
  exact ⟨hlo, h1, hk, hc, by linarith only [hA], hw, hh, hl, hf⟩

end Bounds

/-- Vanishing by the product formula; orientation at infinity suffices. -/
private lemma vanish {x : qbar} {a : ℝ} (ha : a < 0)
    (ha' : ∀ σ : qbar →+* ℂ, RootI.Good σ → ‖σ x‖ ≤ exp a)
    (hf : ∀ v : Emb qbar, v.base ≠ none → v.abv x ≤ 1) :
    x = 0 := by
  by_contra hx
  apply not_le.mpr ha
  rw [← Emb.product_formula x, ← Emb.mean_arch (K := ↥qbar) a]
  refine Emb.mean_mono (Emb.light_log x) (Emb.light_arch a) fun v => ?_
  rw [Real.log_le_iff_le_exp (v.abv.pos hx), Emb.arch]
  split
  · rename_i hv
    obtain ⟨base, σ⟩ := v
    change base = none at hv
    subst base
    by_cases hσ : RootI.Good σ
    · exact ha' σ hσ
    · have h := ha' _ (RootI.good_conj hσ)
      rw [RingHom.comp_apply, Complex.norm_conj] at h
      exact h
  · rw [Real.exp_zero]
    exact hf v ‹_›

variable {D : KeyData i cmp S} {hi lo : ℕ} {R : ℝ} {L : ℕ}

/--
A stage at which the high jet is located: `d` is its exponent, `G`
the total weighted mass in the block. Ordinary degree is negligible there.
-/
structure Stage (D : KeyData i cmp S) (hi lo : ℕ) (R : ℝ) (p : Pace L)
    (X : Samples L → Matrix n n K) (e : n ↪ Lane L)
    (d : Vars L →₀ ℕ) (G : ℝ) : Prop extends Bounds D hi lo R where
  sample j : D.Sample (p.w j) (X j)
  mass : blockMass e p.w d = G
  pos : 0 < G
  deg : R * d.degree ≤ D.κ / 64 * G
  last : R * laneMass p.w d (e D.k) ≤ D.κ / 16 * G

variable {p : Pace L} {X : Samples L → Matrix n n K} {e : n ↪ Lane L}
  {d : Vars L →₀ ℕ} {G : ℝ}

namespace Stage

variable (st : Stage D hi lo R p X e d G)
include st

lemma Rpos : 0 < R := zero_lt_one.trans_le st.one_le

lemma kGpos : 0 < D.κ * G := mul_pos D.κ_pos st.pos

lemma kG_le : D.κ * G ≤ R * G := mul_le_mul_of_nonneg_right st.kappa st.pos.le

lemma cost :
    (R + 2 * Fintype.card n) * selectedDegree e d ≤ (3 / 64) * D.κ * G := by
  have h := mul_le_mul
    (show R + 2 * Fintype.card n ≤ 3 * R by linarith only [st.card])
    (Nat.cast_le.mpr (selectedDegree_le e d)) (Nat.cast_nonneg _) (by linarith only [st.Rpos])
  linarith only [h, st.deg]

/-- Cost bound for taking an individual coefficient after a change of chart,
or the high jet after moving from the base variables. -/
lemma operator_bound {M : Samples L → Matrix n n ℂ}
    (hM : ∀ j a b, ‖M j a b‖ ≤ exp (R + R * p.w j))
    {b : Vars L →₀ ℕ} (hb : SameGrade e d b)
    {f : MvPolynomial (Vars L) ℂ} {C : ℝ} (hf : damp R f ≤ exp C) :
    ‖coeff b (pump e M f)‖ ≤ exp (C + 2 * R * G) := by
  refine (norm_coeff_pump_of_damp e p.w hM hf b).trans (Real.exp_le_exp.mpr ?_)
  rw [← hb.blockMass_eq, st.mass, ← hb.degree_eq, ← hb.selectedDegree_eq]
  linarith only [st.deg, st.cost, st.kG_le, st.kGpos]

lemma high_entries (j : Samples L) (a b : n) :
    ‖((X j).map (i.embedding D.star)) a b‖ ≤ exp (R + R * p.w j) := by
  rw [Matrix.map_apply, i.norm_embedding]
  refine ((st.sample j).bound (S.inf D.star) a b).trans (Real.exp_le_exp.mpr ?_)
  have hAR : D.A ≤ R := by linarith only [st.big, st.Rpos]
  exact (mul_le_mul_of_nonneg_right hAR (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_left st.Rpos.le)

lemma low_entries (t : InfinitePlace K × S) (j : Samples L) (a b : n) :
    ‖(D.Low lo t)⁻¹ a b‖ ≤ exp (R + R * p.w j) :=
  (st.low t a b).trans (Real.exp_le_exp.mpr
    (le_add_of_nonneg_right (mul_nonneg st.Rpos.le (Nat.cast_nonneg _))))

/-- Local decay at a marked place, given small coefficients through
half the target slope. -/
private lemma decay {F : Type} [Field F] (v : AbsoluteValue F ℝ)
    (u : S) {M : Samples L → Matrix n n F}
    (hM : ∀ j a b, v (M j a b) ≤ exp R * ‖D.eval i u (X j) a b‖)
    {f : MvPolynomial (Vars L) F}
    (hf : ∀ a, SameGrade e d a → v (coeff a f) ≤ exp (D.κ / 4 * G))
    (htiny : ∀ a, SameGrade e d a → charge e p.w (D.wt u) a ≤ D.κ / 2 * G →
      v (coeff a f) ≤ exp (-2 * R * G)) :
    v (coeff d (pump e M f)) ≤ exp (-D.κ / 8 * G) := by
  let χ (b : n) := if b = D.k then R else 0
  have hentry j a b : v (M j a b) ≤ exp (R + (χ b - D.wt u a) * p.w j) := by
    rw [Real.exp_add]
    refine (hM ..).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    by_cases h : b = D.k
    · have : D.A ≤ χ b - D.wt u a := by
        simp only [χ, h, ↓reduceIte]
        linarith only [st.big, (abs_le.mp (st.abswt u a)).2]
      exact ((st.sample j).eval_le u a b).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)))
    · simpa [χ, h] using (st.sample j).small u a b h
  have hcoeff a (ha : SameGrade e d a) :
      v (coeff a f) ≤ exp (-D.κ / 4 * G + charge e p.w (D.wt u) a) := by
    by_cases h : charge e p.w (D.wt u) a ≤ D.κ / 2 * G
    · have hwt (j : n) : -R ≤ D.wt u j := by
        linarith only [(abs_le.mp (st.abswt u j)).1, st.Rpos]
      have hl := charge_mono e p.w hwt a
      rw [charge_const, ← ha.blockMass_eq, st.mass] at hl
      exact (htiny a ha h).trans
        (Real.exp_le_exp.mpr (by linarith only [hl, st.kG_le, st.kGpos]))
    · exact (hf a ha).trans (Real.exp_le_exp.mpr (by linarith only [h]))
  refine (abv_coeff_pump_charge e v p.w (D.wt u) χ hentry
    (fun a _ ha _ => hcoeff a ha.symm)).trans (Real.exp_le_exp.mpr ?_)
  unfold χ
  rw [charge_ite]
  linarith only [st.cost, st.last, st.kGpos]

/-- Factor an arbitrary change from base coordinates via low coordinates. -/
lemma via_low (t : InfinitePlace K × S) (M : Samples L → Matrix n n ℂ)
    (f : MvPolynomial (Vars L) ℂ) :
    pump e M f =
      pump e (fun j => D.Low lo t * M j)
        (pump e (fun _ => (D.Low lo t)⁻¹) f) := by
  let := (D.unit_Low st.lo_pos t).invertible
  rw [pump_pump]
  congr 2
  funext j
  rw [Pi.mul_apply, ← mul_assoc, Matrix.inv_mul_of_invertible, one_mul]

variable {P : MvPolynomial (Vars L) qbar}
  (hint : ∀ a, IsIntegral ℤ (coeff a P))
  (hhouse : ∀ σ : qbar →+* ℂ, damp R (map σ P) ≤ exp (D.κ / 8 * G))
  (htiny : ∀ σ t, D.views σ t → ∀ a,
    SameGrade e d a → charge e p.w (D.wt t.2) a ≤ D.κ / 2 * G →
      ‖coeff a (pump e (fun _ => (D.Low lo t)⁻¹) (map σ P))‖ ≤ exp (-2 * R * G))

include hhouse htiny in
private lemma decay_arch (σ : qbar →+* ℂ) (hσ : RootI.Good σ) :
    ‖σ (coeff d (pump e (fun j => (X j).map (i.embedQ D.star)) P))‖ ≤
      exp (-D.κ / 8 * G) := by
  let v := i.move D.star σ
  let t := (v, S.inf v)
  rw [← coeff_map, map_pump, st.via_low t]
  refine st.decay (NormedField.toAbsoluteValue ℂ) (S.inf v) ?_ ?_
    (htiny σ t ⟨hσ, rfl⟩)
  · intro j a b
    have hmap : ((X j).map (i.embedQ D.star)).map σ = (X j).map (i.embedding v) := by
      rw [i.embedding_move _ hσ]; rfl
    rw [hmap, D.norm_eval_inf, KeyData.Low, smul_mul_assoc, Matrix.smul_apply]
    change ‖(lo : ℂ)⁻¹ • (_ : ℂ)‖ ≤ _
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have h1 : (1 : ℝ) ≤ lo := by exact_mod_cast st.lo_pos
    exact mul_le_mul_of_nonneg_right
      ((inv_le_one_of_one_le₀ h1).trans (Real.one_le_exp st.Rpos.le)) (norm_nonneg _)
  · intro a ha
    have hM (j : Samples L) z b : ‖(D.Low lo t)⁻¹ z b‖ ≤ exp (R + 0 * p.w j) := by
      simpa using st.low t z b
    refine (norm_coeff_pump_of_damp e p.w hM (hhouse σ) a).trans (Real.exp_le_exp.mpr ?_)
    rw [← ha.degree_eq, ← ha.selectedDegree_eq]
    linarith only [st.deg, st.cost, st.kGpos]

include htiny

/-- At a finite marked place, switch to the integral matrix J.
All the relevant low-charge coefficients vanish exactly: they are
integral, and at every infinite place they can be built from low-view
coefficients that are assumed tiny. -/
private lemma vanish_finite {u : S.finite} {J : Matrix n n K} {c : K}
    (hj : FinAdj D lo R u J c)
    (a : Vars L →₀ ℕ) (ha : SameGrade e d a)
    (hw : charge e p.w (D.wt (S.fin u)) a ≤ D.κ / 2 * G)
    (haint : IsIntegral ℤ (coeff a (pump e (fun _ => J.map (i.embedQ D.star)) P))) :
    coeff a (pump e (fun _ => J.map (i.embedQ D.star)) P) = 0 := by
  apply vanish (a := -(D.κ * G)) (neg_neg_of_pos st.kGpos) _
    (fun v hv => abv_le_one_of_isIntegral (v.isNonarchimedean hv) haint)
  intro σ hσ
  let v := i.move D.star σ
  let t := (v, S.fin u)
  have hmap : (J.map (i.embedQ D.star)).map σ = J.map (i.embedding v) := by
    rw [i.embedding_move _ hσ]; rfl
  rw [← coeff_map, map_pump]
  simp only [hmap]
  rw [st.via_low t]
  refine (abv_coeff_pump_fixed e (NormedField.toAbsoluteValue ℂ)
    (B := -2 * R * G) (fun _ => hj.bound v) ?_).trans (Real.exp_le_exp.mpr ?_)
  · intro b _ hb hne
    have hq := charge_eq_of_pump_monomial e _ p.w (D.wt (S.fin u))
      (fun _ _ _ h => hj.compat v h) hne
    exact htiny σ t ⟨hσ, rfl⟩ b (ha.trans hb.symm) (hq.le.trans hw)
  · rw [← ha.selectedDegree_eq]
    linarith only [st.cost, st.kG_le, st.kGpos]

include hint

private lemma decay_finite (v : Emb qbar) (hv : v.base ≠ none)
    (u : S.finite)
    (habv : ∀ x, v.abv (i.embedQ D.star x) = u.val.abv x) :
    v.abv (coeff d (pump e (fun j => (X j).map (i.embedQ D.star)) P)) ≤
      exp (-D.κ / 8 * G) := by
  obtain ⟨J, c, hj⟩ := st.finite u
  let τ := i.embedQ D.star
  let M (j : Samples L) := ((c • D.finiteTest u) * X j).map τ
  have hM (j : Samples L) (a b : n) :
      v.abv (M j a b) ≤ exp R * ‖D.eval i (S.fin u) (X j) a b‖ := by
    unfold M
    rw [smul_mul_assoc, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      habv, map_mul, D.norm_eval_fin]
    exact mul_le_mul_of_nonneg_right hj.scale (u.val.abv.nonneg _)
  have hprod : (fun _ => J.map τ) * M = (fun j => (X j).map τ) := by
    funext j
    unfold M
    rw [Pi.mul_apply, ← Matrix.map_mul, ← mul_assoc, hj.cancels, one_mul]
  have hJint : ∀ a, IsIntegral ℤ (coeff a (pump e (fun _ => J.map τ) P)) :=
    pump_mem_coeffsSubring e (fun _ => J.map τ)
      (s := (integralClosure ℤ (↥qbar)).toSubring)
      (fun _ a b => (hj.integral a b).map τ.toIntAlgHom) hint
  rw [← hprod, ← pump_pump]
  refine st.decay v.abv (S.fin u) hM ?_ ?_
  · intro a _
    exact (abv_le_one_of_isIntegral (v.isNonarchimedean hv) (hJint a)).trans
      (Real.one_le_exp (by linarith only [st.kGpos]))
  · intro a ha hw
    rw [st.vanish_finite htiny hj a ha hw (hJint a), map_zero]
    exact (Real.exp_pos _).le

private lemma decay_nonarch (v : Emb qbar) (hv : v.base ≠ none) :
    v.abv (coeff d (pump e (fun j => (X j).map (i.embedQ D.star)) P)) ≤ 1 := by
  let τ := i.embedQ D.star
  let w := (v.comap τ).place
  have habv x : v.abv (τ x) = w.abv x := by simp [w]
  by_cases hw : w ∈ S
  · have hbase : w.base ≠ none := by simpa [w] using hv
    cases he : w with
    | inf _ =>
      rw [he] at hbase
      exact (hbase rfl).elim
    | fin u =>
      rw [he] at hw habv
      exact (st.decay_finite hint htiny v hv ⟨u, hw⟩ habv).trans
        (Real.exp_le_one_iff.mpr (by linarith only [st.kGpos]))
  · let A : Subring (↥qbar) :=
      { carrier := {x | v.abv x ≤ 1}
        zero_mem' := show v.abv 0 ≤ 1 by simp
        one_mem' := show v.abv 1 ≤ 1 by simp
        , add_mem' := fun {_ _} h g => (v.isNonarchimedean hv ..).trans (max_le h g)
        neg_mem' := fun {x} h => (v.abv.map_neg x).le.trans h
        mul_mem' := fun {x y} h g =>
          (map_mul v.abv x y).le.trans ((mul_le_of_le_one_left (v.abv.nonneg _) h).trans g) }
    exact pump_mem_coeffsSubring e (fun j => (X j).map τ) (s := A)
      (fun j a b => (habv _).le.trans ((st.sample j).integral hw a b))
      (fun a => abv_le_one_of_isIntegral (v.isNonarchimedean hv) (hint a)) d

omit htiny
include hhouse

/--
Propagation. An integral base polynomial obeying a small height budget
(in a fixed damped norm) which does not vanish on the high jet has
a favorable low-view coefficient at least exponentially large
(in the sense of not **smaller** than a fixed negative exponential
in the block mass).

If not, the coefficient at the jet itself would be forced to vanish:
it is integral outside the marked places, and exponentially small
at the marked places by `decay`, using additionally `vanish_finite`
at the finite ones.
-/
theorem propagate
    (hne : coeff d (pump e (fun j => (X j).map (i.embedding D.star))
      (map (algebraMap qbar ℂ) P)) ≠ 0) :
    ∃ σ t, D.views σ t ∧ ∃ a, SameGrade e d a ∧
      charge e p.w (D.wt t.2) a ≤ D.κ / 2 * G ∧
      exp (-2 * R * G) ≤
        ‖coeff a (pump e (fun _ => (D.Low lo t)⁻¹) (map σ P))‖ := by
  by_contra! h
  apply hne
  have hneg : -D.κ / 8 * G < 0 := by linarith only [st.kGpos]
  have he := vanish hneg (st.decay_arch hhouse
      (fun σ t hv a ha hw => (h σ t hv a ha hw).le))
    (st.decay_nonarch hint (fun σ t hv a ha hw => (h σ t hv a ha hw).le))
  have hh := congrArg (algebraMap qbar ℂ) he
  rw [map_zero, ← coeff_map, map_pump] at hh
  exact hh

end Stage

/-! ## Preparing stages -/

open Filter

/-- Budgets for a step. -/
structure Active (D : KeyData i cmp S) (hi lo : ℕ) (R : ℝ) (p : Pace L)
    (X : Samples L → Matrix n n K) (e : n ↪ Lane L)
    (d : Vars L →₀ ℕ) (G : ℝ) (k : ℕ) : Prop extends Stage D hi lo R p X e d G where
  budget_one : 1 ≤ budget p
  budget_le : budget p ≤ height p
  vars : (Fintype.card (Vars L) : ℝ) ≤ height p
  small : height p * k ≤ D.κ / 64 * G
  saving : 100 * R * G < precision p * (k / (2 * (m L : ℝ)))

structure Ready (D : KeyData i cmp S) (hi lo : ℕ) (p : Pace L)
    (X : Samples L → Matrix n n K) : Prop where
  budget_one : 1 ≤ budget p
  start (e : n ↪ Lane L) {k : ℕ} (hk : 0 < k) {β : Vars L →₀ ℕ}
    (hmin : lam L ^ 2 * k * p.N ≤ blockMass e p.w β)
    (hmax : ∑ l, laneMass p.w β l ≤ (m L : ℝ)^2 * k * p.N)
    (f : MvPolynomial (Vars L) ℂ) (hne : coeff β f ≠ 0)
    (hint : f ∈ coeffsSubring _ ⊥)
    (hb : ‖f‖ ≤ exp (4 * budget p * k)) :
    ∃ R d G, Active D hi lo R p X e d G k ∧ SameGrade e β d ∧
      exp (-R * G) ≤ ‖coeff d (pump e (fun j => D.HighX hi (X j)) f)‖

private lemma eventually_light (L : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ p in fast L, b * p.light ≤ a * p.N := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ).comp (tendsto_T L)
  filter_upwards [ht.eventually (eventually_ge_atTop (b / a))] with p hp
  change b / a ≤ p.T at hp
  calc
    _ ≤ (a * p.T) * p.light :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀' ha).mp hp) p.light_pos.le
    _ = _ := by rw [mul_assoc, mul_comm (p.T : ℝ), p.light_mul]

private lemma w_le_light (p : Pace L) (j : Samples L) :
    (p.w j : ℝ) ≤ p.light := by
  rw [Pace.light, le_div_iff₀ (by exact_mod_cast p.T_pos), ← p.wD j]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (p.T_le_D j)) (Nat.cast_nonneg _)

private lemma ordinary_degree (p : Pace L) {β : Vars L →₀ ℕ} {k : ℕ}
    (hmax : ∑ l, laneMass p.w β l ≤ (m L : ℝ)^2 * k * p.N) :
    (β.degree : ℝ) ≤ (m L : ℝ)^2 * k * p.light := by
  rw [Pace.light, ← mul_div_assoc, le_div_iff₀ (by exact_mod_cast p.T_pos)]
  refine le_trans ?_ hmax
  rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type, mul_comm]
  simp only [Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (p.T_le_w j)) (Nat.cast_nonneg _)

omit [DecidableEq n] in
private lemma block_le_total (e : n ↪ Lane L) (p : Pace L) (β : Vars L →₀ ℕ) :
    blockMass e p.w β ≤ ∑ l, laneMass p.w β l := by
  rw [sum_eq_block_add_off e]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => laneMass_nonneg ..)

private lemma saving {k : ℕ} (hk : 0 < k) (hR : 0 ≤ R) (hm : 200 * R < (m L : ℝ)^7)
    (hG : G ≤ (m L : ℝ)^2 * k * p.N) :
    100 * R * G < precision p * (k / (2 * (m L : ℝ))) := by
  have hm0 : 0 < (m L : ℝ) := by exact_mod_cast m_pos L
  have hN : 0 < (p.N : ℝ) := by exact_mod_cast p.N_pos
  rw [precision, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  calc
    _ ≤ 100 * R * ((m L : ℝ)^2 * k * p.N) * (2 * m L) := by gcongr
    _ = 200 * R * ((m L : ℝ)^3 * k * p.N) := by ring
    _ < (m L : ℝ)^7 * ((m L : ℝ)^3 * k * p.N) :=
      mul_lt_mul_of_pos_right hm (by positivity)
    _ = _ := by ring

/-- Asymptotically, one can locate high jets in valid stages for any
probe power and block in the allowed budget. -/
theorem eventually_ready [JetEstimate] (D : KeyData i cmp S)
    {hi lo : ℕ} (hhi : 0 < hi) (hlo : 0 < lo) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ X,
      (∀ j, D.Sample (p.w j) (X j)) → Ready D hi lo p X := by
  obtain ⟨C, _, hjet⟩ := JetEstimate.detect D hi hhi
  obtain ⟨R, bounds, hC⟩ := ((eventually_bounds D hi hlo).and (eventually_ge_atTop C)).exists
  have hR : 0 < R := zero_lt_one.trans_le bounds.one_le
  have hκ := D.κ_pos
  have hm : ∀ᶠ L in atTop, 200 * R < (m L : ℝ)^7 :=
    ((tendsto_pow_atTop (n := 7) (by decide)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_m)).eventually (eventually_gt_atTop _)
  filter_upwards [eventually_ge_atTop 1, hm,
    tendsto_lam.eventually (ge_mem_nhds (show 0 < D.κ / 64 by positivity))]
    with L hL hm hsmall
  change lam L ≤ D.κ / 64 at hsmall
  let δ := (D.κ / 16) / R
  obtain ⟨c, hc, _, B, hB, test⟩ := hjet (m L) δ (by unfold δ; positivity)
  have hlam := lam_pos L
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (tendsto_T L)
  filter_upwards [ht.eventually (eventually_ge_atTop B),
    eventually_light L (pow_pos hlam 3) (L^100),
    eventually_light L (pow_pos hlam 3) (Fintype.card (Vars L)),
    eventually_light L (pow_pos hlam 2) B,
    eventually_light L (mul_pos hc (pow_pos hlam 2)) (4 * L^100),
    eventually_light L (mul_pos (show 0 < D.κ / 64 by positivity) (pow_pos hlam 2))
      (R * (m L : ℝ)^2)]
    with p hT hbudget hvars hlight hc' hdeg X hX
  change B ≤ p.T at hT
  have hb : 1 ≤ budget p :=
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by exact_mod_cast hL)) p.light_ge_one
  refine ⟨hb, ?_⟩
  intro e k hk β hmin hmax f hne hint hf
  let G := blockMass e p.w β
  change _ ≤ G at hmin
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hN : 0 < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hG : 0 < G := lt_of_lt_of_le (by positivity) hmin
  have hlight' : B * p.light ≤ G := by
    refine hlight.trans (le_trans ?_ hmin)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hk') hN.le
  have hsmallprobe : 4 * budget p * k ≤ c * G := by
    calc
      _ = 4 * (L : ℝ)^100 * p.light * k := by rw [budget, ← mul_assoc]
      _ ≤ c * lam L ^ 2 * p.N * k :=
        mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg _)
      _ = c * (lam L ^ 2 * k * p.N) := by ring
      _ ≤ _ := by gcongr
  have sep (j k : Samples L) (hjk : j < k) : B * p.w j ≤ (p.w k : ℝ) :=
    (mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg _)).trans (by exact_mod_cast p.sep hjk)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨d, hd, hlast, hcoef⟩ := test p.w X hX
    (fun j => hT.trans (Nat.cast_le.mpr (p.T_le_w j))) sep e β G rfl
    ((le_mul_of_one_le_right hB0 p.light_ge_one).trans hlight')
    (fun j => (mul_le_mul_of_nonneg_left (w_le_light p j) hB0).trans hlight')
    f hne
    (fun a => by simpa [eq_comm] using Subring.mem_bot.mp (mem_coeffsSubring.mp hint a))
    (fun a => (norm_coeff_le a f).trans (hf.trans (Real.exp_le_exp.mpr hsmallprobe)))
  refine ⟨R, d, G, ?_, hd, (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hC) hG.le)).trans hcoef⟩
  refine
    { toBounds := bounds
      sample := hX
      mass := (hd.blockMass_eq p.w).symm
      pos := hG
      deg := ?_
      last := ?_
      budget_one := hb
      budget_le := hbudget
      vars := (le_mul_of_one_le_right (Nat.cast_nonneg _) p.light_ge_one).trans hvars
      small := ?_
      saving := saving hk hR.le hm ((block_le_total ..).trans hmax) }
  · rw [← hd.degree_eq]
    calc
      _ ≤ R * ((m L : ℝ)^2 * k * p.light) :=
        mul_le_mul_of_nonneg_left (ordinary_degree p hmax) hR.le
      _ = R * (m L : ℝ)^2 * p.light * k := by ring
      _ ≤ D.κ / 64 * lam L ^ 2 * p.N * k :=
        mul_le_mul_of_nonneg_right hdeg (Nat.cast_nonneg _)
      _ = D.κ / 64 * (lam L ^ 2 * k * p.N) := by ring
      _ ≤ _ := by gcongr
  · refine (mul_le_mul_of_nonneg_left hlast hR.le).trans ?_
    rw [← mul_assoc]
    rw [show R * δ = D.κ / 16 from mul_div_cancel₀ _ hR.ne']
  · calc
      _ = lam L * (lam L ^ 2 * k * p.N) := by unfold height; ring
      _ ≤ _ := by gcongr

end OAI.NumberTheory.Transcendence.CurvePeriods.Boost

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Transfer
section

/-!
# One-step dual boosting

Taylor coefficients against the probe function can be transferred
through small displacements at a small cost to the order of nonvanishing,
as in the local split-power argument. Here we have nonvanishing **at a
specified jet**, to be maintained through the displacement. The key
arithmetic step `Stage.propagate` then moves to a conjugate, low-price
coefficient in a low chart; one final displacement cuts a descendant.

This completes the boost step of paper 6 in a dual form, assuming the
jet estimate.

Guide to the proof (see `Spec` for the statement).
Keep the integral probe fixed. A split below is a Taylor coefficient
`splitDot` of the probe at a polynomial tuple along a direction.
`Goal` asks for nonvanishing in a descendant, i.e., after returning to
chart coordinates at some low model and taking an admissible coefficient,
with order increase at most `k / m`.

* `Ready.works`: find a stage by `JetEstimate` applied to a split with
  integral inputs (more precisely a coefficient in the parameters).
  This gives quantitative nonvanishing after the high substitution and
  application of the stage's jet functional.
* `of_family`: specialize the parameters to roots of unity retaining
  this lower bound. Work now in base coordinates.
* `of_deform`: move to an approximable tuple on the deformation,
  retaining the jet bound (again by Fourier filtering). Move to the
  arithmetic approximant by `displace`, retaining at least nonvanishing
  and allowing order increase at most `k / (2m)`.
* `of_arith`: replace the direction also with an arithmetic direction.
  Now the split is an arithmetic polynomial of controlled height,
  detected by the jet. Propagate (`via_den`, using the product formula)
  to quantitatively detect a conjugate of the split by an admissible
  coefficient functional in a low chart.
* `of_low`: second displacement to a low model; conclude `Goal`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Boost

open NumberField OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)

variable {L : ℕ} {p : Pace L}
  {I : Type} [Fintype I] {k : ℕ} {f : (Fin k → I) → ℤ}

section Estimates

variable {R : Type} [CommRing R]

open Finset

private lemma mem_splitDot {A E : I → R} {S : Subring R}
    (ha : ∀ z, A z ∈ S) (he : ∀ z, E z ∈ S) (j : ℕ) :
    splitDot f j A E ∈ S := by
  rw [splitDot_sum]
  refine S.sum_mem fun i _ => S.mul_mem (intCast_mem S _) ?_
  rw [splitPower_sum]
  exact S.sum_mem fun _ _ => S.mul_mem (S.prod_mem fun _ _ => he _) (S.prod_mem fun _ _ => ha _)

variable {v : RingSeminorm R}

private lemma bound_mul {x y : R} {a b : ℝ}
    (hx : v x ≤ exp a) (hy : v y ≤ exp b) :
    v (x * y) ≤ exp (a + b) := by
  rw [Real.exp_add]
  exact (map_mul_le_mul ..).trans (mul_le_mul hx hy (apply_nonneg ..) (Real.exp_pos _).le)

private lemma bound_sum {J : Type} {s : Finset J} {g : J → R} {a b : ℝ}
    (hs : (s.card : ℝ) ≤ exp a) (h : ∀ j ∈ s, v (g j) ≤ exp b) :
    v (∑ j ∈ s, g j) ≤ exp (a + b) := by
  refine ((MvPolynomial.map_sum_le_sum ..).trans (sum_le_sum h)).trans ?_
  rw [sum_const, nsmul_eq_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le

private lemma bound_prod {J : Type} (hv : v 1 = 1) {g : J → R} {a : ℝ}
    (h : ∀ j, v (g j) ≤ exp a) (s : Finset J) :
    v (∏ j ∈ s, g j) ≤ exp (a * s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hv]
  | @insert j s hj ih =>
    rw [prod_insert hj, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℝ), mul_add, mul_one]

    exact bound_mul (h j) ih

private lemma bound_cast (hv : v 1 = 1) (z : ℤ) :
    v z ≤ |(z : ℝ)| := by
  let := v.toSeminormedRing
  have : ‖(1 : R)‖ = 1 := hv
  change ‖(z : R)‖ ≤ _
  simpa [this, Int.norm_eq_abs] using norm_zsmul_le z (1 : R)

private lemma two_le_exp {a : ℝ} (ha : 1 ≤ a) : 2 ≤ exp a := by
  linarith only [Real.add_one_le_exp a, ha]

private lemma SmallProbe.estimate (hf : SmallProbe p f)
    (hv : v 1 = 1) {a : ℝ} (ha : 1 ≤ a) (hb : budget p ≤ a)
    {A E : I → R} (hA : ∀ z, v (A z) ≤ exp a) (hE : ∀ z, v (E z) ≤ exp a)
    (j : ℕ) :
    v (splitDot f j A E) ≤ exp (4 * a * k) := by
  have hc : ((univ : Finset (Fin k → I)).card : ℝ) ≤ exp (a * k) := by
    simpa [Fintype.card_fun, mul_comm a, Real.exp_nat_mul] using
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hf.card.trans (Real.exp_le_exp.mpr hb)) k
  have hs : (((univ : Finset (Fin k)).powersetCard j).card : ℝ) ≤ exp (a * k) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin, mul_comm, Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast Nat.choose_le_two_pow k j)
      (pow_le_pow_left₀ (by norm_num) (two_le_exp ha) k)
  rw [splitDot_sum, show 4 * a * k = a*k + (a*k + (a*k + a*k)) by ring]
  refine bound_sum hc fun i _ => bound_mul ?_ ?_
  · exact ((bound_cast hv _).trans (hf.bound i)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)))
  · rw [splitPower_sum_ite]
    refine bound_sum hs fun s _ => ?_
    have h (l : Fin k) : v (if l ∈ s then E (i l) else A (i l)) ≤ exp a := by
      split
      · exact hE _
      · exact hA _
    simpa using bound_prod hv h univ

end Estimates

section Shift

open Polynomial
variable {R : Type} [CommRing R] [Algebra ℂ R]

private lemma shift (J : R →ₗ[ℂ] ℂ) (j : ℕ) (A U E : I → R) :
    ∃ (h : ℕ) (t : ℂ), ‖t‖ = 1 ∧
      ‖J (splitDot f j (A + U) E)‖ ≤
        exp k * ‖J (splitDot f h A (U + algebraMap ℂ R t • E))‖ := by
  let P (h : ℕ) := splitDot f h (C ∘ A) (C ∘ U + (X : R[X]) • (C ∘ E))
  obtain ⟨h, -, hmax⟩ := Finset.exists_max_image (Finset.range (k+1))
    (fun h => ‖J ((P h).coeff j)‖) (by simp)
  obtain ⟨t, ht, hroot⟩ := (P h).exists_root_norm_ge_coeff j J
  have he : evalRingHom (algebraMap ℂ R t) (P h) =
      splitDot f h A (U + algebraMap ℂ R t • E) := by
    unfold P
    rw [map_splitDot]
    congr 1 <;> funext <;> simp
    rw [Algebra.smul_def, mul_comm]
  refine ⟨h, t, ht.norm_eq_one, ?_⟩
  rw [splitDot_translate, map_sum, ← he]
  refine (norm_sum_le_of_le _ hmax).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul (Real.add_one_le_exp k) hroot (norm_nonneg _) (Real.exp_pos _).le

private lemma shift_scaled (J : R →ₗ[ℂ] ℂ) (j : ℕ) (A U E : I → R) (z : ℂ) :
    ∃ (h : ℕ) (t : ℂ), ‖t‖ = 1 ∧
      ‖z‖ ^ j * ‖J (splitDot f j (A + algebraMap ℂ R z • U) E)‖ ≤
        exp k * (‖z‖ ^ h * ‖J (splitDot f h A (U + algebraMap ℂ R t • E))‖) := by
  obtain ⟨h, t, ht, hle⟩ := shift (f := f) J j A (algebraMap ℂ R z • U) (algebraMap ℂ R z • E)
  rw [smul_comm _ _ E, ← smul_add] at hle
  simp only [splitDot_smul_right, ← map_pow, ← Algebra.smul_def,
    map_smul, norm_smul, norm_pow] at hle
  exact ⟨h, t, ht, hle⟩

end Shift

open MvPolynomial Pace
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

section Specialize

variable {A T : Type} [CommRing A] [Algebra ℂ A]

private lemma root_grid (P : MvPolynomial T A) (a : T →₀ ℕ) (J : A →ₗ[ℂ] ℂ) :
    ∃ q : T → qbar, (∀ t, IsOfFinOrder (q t)) ∧ ‖J (coeff a P)‖ ≤
      ‖J (eval (fun t => algebraMap ℂ A (q t : ℂ)) P)‖ := by
  obtain ⟨z, hz, h⟩ := P.exists_root_norm_ge_coeff a J
  have hq t : z t ∈ qbar := mem_algebraicClosure_iff.mpr
    ((isIntegral_root (hz t)).tower_top.isAlgebraic)
  refine ⟨fun t => ⟨z t, hq t⟩, fun t => ?_, h⟩
  obtain ⟨n, hn, he⟩ := (hz t).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext he⟩

private lemma root_grid_ne (P : MvPolynomial T A) (J : A →ₗ[ℂ] ℂ)
    (y : T → ℂ) (hy : J (eval (fun t => algebraMap ℂ A (y t)) P) ≠ 0) :
    ∃ q : T → qbar, (∀ t, IsOfFinOrder (q t)) ∧
      J (eval (fun t => algebraMap ℂ A (q t : ℂ)) P) ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, J (coeff a P) ≠ 0 := by
    by_contra! h
    apply hy
    rw [P.as_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [eval_monomial, Finsupp.prod]
    simp only [← map_pow, ← map_prod]
    rw [mul_comm, ← Algebra.smul_def, map_smul, h, smul_zero]
  obtain ⟨q, hq, h⟩ := root_grid P a J
  exact ⟨q, hq, norm_pos_iff.mp ((norm_pos_iff.mpr ha).trans_le h)⟩

/-- If a split probe is detected by the linear observation for an
arbitrary polynomial direction, one can specialize the coefficients
of that direction to roots of unity. -/
private lemma arith_direction {V : Type} (J : MvPolynomial V ℂ →ₗ[ℂ] ℂ)
    {H E : I → MvPolynomial V ℂ} {j : ℕ} (h : J (splitDot f j H E) ≠ 0) :
    ∃ W : I → MvPolynomial V qbar,
      (∀ z a, IsIntegral ℤ (coeff a (W z))) ∧
      (∀ (σ : qbar →+* ℂ) z a, ‖σ (coeff a (W z))‖ ≤ 1) ∧
      J (splitDot f j H (map (algebraMap qbar ℂ) ∘ W)) ≠ 0 := by
  classical
  let D (z : I) : MvPolynomial (I × (V →₀ ℕ)) (MvPolynomial V ℂ) :=
    ∑ a ∈ (E z).support, X (z, a) * C (monomial a 1)
  let P := splitDot f j (C ∘ H) D
  have evalP (u : I × (V →₀ ℕ) → ℂ) :
      eval (fun t => C (u t)) P =
        splitDot f j H (fun z => ∑ a ∈ (E z).support, monomial a (u (z, a))) := by
    unfold P
    rw [map_splitDot]
    congr 1 <;> funext <;> simp [D, C_mul_monomial]
  let y (t : I × (V →₀ ℕ)) := coeff t.2 (E t.1)
  have hy : J (eval (fun t => C (y t)) P) ≠ 0 := by
    rw [evalP]
    simpa only [y, ← as_sum] using h
  obtain ⟨q, hq, hne⟩ := root_grid_ne P J y hy
  let W (z : I) := ∑ a ∈ (E z).support, monomial a (q (z, a))
  have hc z a : coeff a (W z) = if a ∈ (E z).support then q (z, a) else 0 := by
    simp only [W, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  refine ⟨W, fun z a => ?_, fun σ z a => ?_, ?_⟩
  · rw [hc]
    split
    · exact isIntegral_root (hq _)
    · exact isIntegral_zero
  · rw [hc]
    split
    · exact (σ.toMonoidHom.isOfFinOrder (hq _)).norm_eq_one.le
    · simp
  · change J (eval (fun t => C (q t : ℂ)) P) ≠ 0 at hne
    rw [evalP (fun t => (q t : ℂ))] at hne
    simpa [Function.comp_def, W, map_monomial] using hne

end Specialize

variable {K : Type} [Field K] [NumberField K] {i : Arith.RootI K}
  {n : Type} [Fintype n] [DecidableEq n]
  {cmp : Comparison K n} {S : Marks K}
  {D : KeyData i cmp S} {hi lo : ℕ} {R : ℝ}
  {X : Samples L → Matrix n n K} {e : n ↪ Lane L}
  {d : Vars L →₀ ℕ} {G : ℝ}

private abbrev Poly (L : ℕ) := MvPolynomial (Vars L) ℂ

private def observe (e : n ↪ Lane L) (M : Samples L → Matrix n n ℂ)
    (a : Vars L →₀ ℕ) : Poly L →ₗ[ℂ] ℂ :=
  (lcoeff ℂ a).comp (pump e M).toLinearMap

private lemma damp_one : damp R (1 : Poly L) = 1 := by
  simpa using damp_C (σ := Vars L) R (1 : ℂ)

private lemma precision_nonneg (p : Pace L) : 0 ≤ precision p := by
  unfold precision
  positivity

namespace Active

variable (s : Active D hi lo R p X e d G k)
include s

private lemma hone : 1 ≤ height p := s.budget_one.trans s.budget_le

private lemma double : exp (height p) ≤ exp (2 * height p) :=
  Real.exp_le_exp.mpr (by linarith only [s.hone])

private lemma double_plus : 1 + exp (height p) ≤ exp (2 * height p) := by
  rw [two_mul, Real.exp_add]
  have h := two_le_exp s.hone
  linarith only [h, mul_le_mul_of_nonneg_right h (Real.exp_pos (height p)).le]

/-- Perturb the direction at the normalized scale. -/
private lemma direction_bound (t : ℂ) (ht : ‖t‖ = 1)
    (z : ℂ) (hz : ‖z‖ = exp (-precision p))
    {u w : Poly L} (hu : ‖u‖ ≤ exp (-precision p))
    (hw : damp R w ≤ exp (height p)) :
    damp R (C z⁻¹ * u + C t * w) ≤ exp (2 * height p) := by
  refine le_trans ?_ s.double_plus
  refine (map_add_le_add ..).trans (add_le_add ((map_mul_le_mul ..).trans ?_)
    ((map_mul_le_mul ..).trans ?_))
  · rw [damp_C, norm_inv, hz, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact (damp_le_norm s.Rpos.le _).trans hu
  · rw [damp_C, ht, one_mul]
    exact hw

/-- Cost comparison forces small order increase. -/
private lemma order_le (j h : ℕ) {M : ℝ}
    (hle : exp (-precision p) ^ j * exp (-3 * R * G) ≤
      exp k * (exp (-precision p) ^ h * M))
    (hb : M ≤ exp (4 * (2 * height p) * k + 2 * R * G)) :
    (h : ℝ) ≤ j + k / (2 * (m L : ℝ)) := by
  have hle' := hle.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by positivity)) (Real.exp_pos _).le)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at hle'
  have hk := le_mul_of_one_le_left (Nat.cast_nonneg k) s.hone
  by_contra! h
  linarith only [mul_le_mul_of_nonneg_left h.le (precision_nonneg p), hle', hk,
    s.small, s.saving, s.kG_le, s.kGpos]

/-- Retain detection under displacement. Scale the auxiliary variable
as well as the displacement to get gain from any large order jump. -/
private lemma displace (hf : SmallProbe p f)
    {M : Samples L → Matrix n n ℂ}
    (hM : ∀ l a b, ‖M l a b‖ ≤ exp (R + R * p.w l))
    {b : Vars L →₀ ℕ} (hb : SameGrade e d b)
    {j : ℕ} {A B E : I → Poly L}
    (hlarge : exp (-3 * R * G) ≤ ‖observe e M b (splitDot f j A E)‖)
    (hclose : ∀ i, ‖A i - B i‖ ≤ exp (-precision p))
    (hB : ∀ i, ‖B i‖ ≤ exp (2 * height p))
    (hE : ∀ i, damp R (E i) ≤ exp (height p)) :
    ∃ h E', observe e M b (splitDot f h B E') ≠ 0 ∧
      (h : ℝ) ≤ j + k / (2 * (m L : ℝ)) := by
  let z : ℂ := exp (-precision p)
  have hz : ‖z‖ = exp (-precision p) := Complex.norm_of_nonneg (Real.exp_pos _).le
  have hz0 : z ≠ 0 := by unfold z; exact_mod_cast (Real.exp_pos _).ne'
  let U := algebraMap ℂ (Poly L) z⁻¹ • (A - B)
  have hA : B + algebraMap ℂ (Poly L) z • U = A := by
    unfold U
    rw [smul_smul, ← map_mul, mul_inv_cancel₀ hz0, map_one, one_smul, add_sub_cancel]
  obtain ⟨h, t, ht, hle⟩ := shift_scaled (f := f) (observe e M b) j B U E z
  rw [hA, hz] at hle
  have hle' := (mul_le_mul_of_nonneg_left hlarge
    (pow_nonneg (Real.exp_pos _).le _)).trans hle
  refine ⟨h, U + algebraMap ℂ (Poly L) t • E, ?_, s.order_le _ _ hle' ?_⟩
  · intro h0
    rw [h0, norm_zero, mul_zero, mul_zero] at hle'
    exact not_lt_of_ge hle' (by positivity)
  · exact s.operator_bound hM hb (hf.estimate damp_one (by linarith only [s.hone])
      (by linarith only [s.hone, s.budget_le])
      (fun i => (damp_le_norm s.Rpos.le _).trans (hB i))
      (fun i => s.direction_bound t ht z hz (hclose i) (hE i)) h)

omit s in
private def Goal (_s : Active D hi lo R p X e d G k)
    (model : InfinitePlace K × S → (I → Poly L) → Prop)
    (f : (Fin k → I) → ℤ) (j : ℕ) : Prop :=
  ∃ t Y E' j' β',
    model t (fun z => pump e (fun _ => D.Low lo t) (Y z)) ∧
    coeff β' (splitDot f j' Y E') ≠ 0 ∧
    (j' : ℝ) ≤ j + k / (m L : ℝ) ∧
    SameGrade e d β' ∧
    charge e p.w (D.wt t.2) β' ≤ D.κ / 2 * G

omit s in
private def jet (_s : Active D hi lo R p X e d G k) : Poly L →ₗ[ℂ] ℂ :=
  observe e (fun l => (X l).map (i.embedding D.star)) d

omit s in
private def lowObs (_s : Active D hi lo R p X e d G k)
    (t : InfinitePlace K × S) (b : Vars L →₀ ℕ) : Poly L →ₗ[ℂ] ℂ :=
  observe e (fun _ => (D.Low lo t)⁻¹) b

private lemma via_den {P : MvPolynomial (Vars L) qbar} (den : qbar) (hd : den ≠ 0)
    (hd' : ∀ σ : qbar →+* ℂ, ‖σ den‖ ≤ exp (height p * k))
    (hint : ∀ a, IsIntegral ℤ (coeff a (C den * P)))
    (hb : ∀ σ : qbar →+* ℂ, damp R (map σ P) ≤ exp (4 * height p * k))
    (hne : s.jet (map (algebraMap qbar ℂ) P) ≠ 0) :
    ∃ σ t, D.views σ t ∧ ∃ b, SameGrade e d b ∧
      charge e p.w (D.wt t.2) b ≤ D.κ / 2 * G ∧
      exp (-3 * R * G) ≤ ‖s.lowObs t b (map σ P)‖ := by
  have he (σ : qbar →+* ℂ) : map σ (C den * P) = σ den • map σ P := by
    rw [map_mul, map_C, Algebra.smul_def]
    rfl
  have hne' : s.jet (map (algebraMap qbar ℂ) (C den * P)) ≠ 0 := by
    rw [he, map_smul, smul_eq_mul]
    exact mul_ne_zero ((map_ne_zero _).mpr hd) hne
  have hb' (σ : qbar →+* ℂ) : damp R (map σ (C den * P)) ≤ exp (D.κ / 8 * G) := by
    rw [map_mul, map_C]
    have : damp R (C (σ den) : Poly L) ≤ exp (height p * k) :=
      (damp_C ..).le.trans (hd' σ)
    exact (bound_mul this (hb σ)).trans (Real.exp_le_exp.mpr
      (by linarith only [s.small, s.kGpos]))
  obtain ⟨σ, t, hv, b, hb, hc, h⟩ := s.propagate hint hb' hne'
  refine ⟨σ, t, hv, b, hb, hc, ?_⟩
  change _ ≤ ‖s.lowObs t b _‖ at h
  rw [he, map_smul, norm_smul] at h
  apply le_of_mul_le_mul_left _ (Real.exp_pos (height p * k))
  rw [← Real.exp_add]
  refine le_trans (Real.exp_le_exp.mpr ?_)
    (h.trans (mul_le_mul_of_nonneg_right (hd' σ) (norm_nonneg _)))
  linarith only [s.small, s.kGpos, s.kG_le]

variable {model : InfinitePlace K × S → (I → Poly L) → Prop}
  {T : I → Poly L} {den : qbar} {H : I → MvPolynomial (Vars L) qbar} {j h : ℕ}

private lemma of_low (hf : SmallProbe p f)
    (ha : ArithApprox D.views model (height p) (precision p) T den H)
    (hh : (h : ℝ) ≤ j + k / (2 * (m L : ℝ)))
    {σ t} (hv : D.views σ t) {b} (hb : SameGrade e d b)
    (hc : charge e p.w (D.wt t.2) b ≤ D.κ / 2 * G)
    {E : I → Poly L}
    (hlarge : exp (-3 * R * G) ≤
      ‖s.lowObs t b (splitDot f h (map σ ∘ H) E)‖)
    (hE : ∀ i, damp R (E i) ≤ exp (height p)) :
    s.Goal model f j := by
  obtain ⟨B, hm, he⟩ := ha.low σ t hv
  have hbnd z : ‖B z‖ ≤ exp (2 * height p) := by
    rw [← sub_add_cancel (B z) (map σ (H z))]
    refine ((norm_add_le ..).trans (add_le_add ?_ (ha.house σ z))).trans s.double_plus
    rw [norm_sub_rev]
    exact (he z).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (precision_nonneg p)))
  obtain ⟨h', E', hne, hle⟩ := s.displace hf (s.low_entries t) hb hlarge he hbnd hE
  let φ : Poly L →+* Poly L := (pump e (fun _ => (D.Low lo t)⁻¹)).toRingHom
  refine ⟨t, φ ∘ B, φ ∘ E', h', b, ?_, ?_, ?_, hb, hc⟩
  · have hcancel : (fun z => pump e (fun _ => D.Low lo t) ((φ ∘ B) z)) = B := by
      funext z
      change pump _ _ (pump _ _ _) = _
      rw [pump_pump]
      refine Eq.trans ?_ (pump_one e (B z))
      congr 2
      let := (D.unit_Low s.lo_pos t).invertible
      funext l
      exact Matrix.inv_mul_of_invertible _
    rwa [hcancel]
  · rw [← map_splitDot]
    exact hne
  · rw [mul_comm 2, div_mul_eq_div_div] at hh hle
    linarith only [hh, hle]

private lemma of_arith (hf : SmallProbe p f)
    (ha : ArithApprox D.views model (height p) (precision p) T den H)
    (hh : (h : ℝ) ≤ j + k / (2 * (m L : ℝ))) {E : I → Poly L}
    (hne : s.jet (splitDot f h (map (algebraMap qbar ℂ) ∘ H) E) ≠ 0) :
    s.Goal model f j := by
  obtain ⟨W, hint, hc, hne⟩ := arith_direction s.jet hne
  have hw (σ : qbar →+* ℂ) (z : I) : damp R (map σ (W z)) ≤ exp (height p) := by
    refine (damp_le_exp_card s.one_le ?_).trans (Real.exp_le_exp.mpr s.vars)
    simpa only [coeff_map] using hc σ z
  have hb (σ : qbar →+* ℂ) :
      damp R (map σ (splitDot f h H W)) ≤ exp (4 * height p * k) := by
    rw [map_splitDot]
    exact hf.estimate damp_one s.hone s.budget_le
      (fun z => (damp_le_norm s.Rpos.le _).trans (ha.house σ z)) (hw σ) h
  have hi : ∀ a, IsIntegral ℤ (coeff a (C (den ^ (k-h)) * splitDot f h H W)) := by
    rw [map_pow, ← splitDot_smul_left]
    change splitDot _ _ _ _ ∈ coeffsSubring _ (integralClosure ℤ (↥qbar)).toSubring
    apply mem_splitDot _ hint
    intro z a
    rw [Pi.smul_apply, smul_eq_mul, coeff_C_mul_apply]
    exact ha.integral z a
  have hd (σ : qbar →+* ℂ) : ‖σ (den ^ (k-h))‖ ≤ exp (height p * k) := by
    rw [map_pow, norm_pow, mul_comm, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (ha.house_den σ) (k-h)).trans
      (pow_le_pow_right₀ (Real.one_le_exp (zero_le_one.trans s.hone)) (Nat.sub_le _ _))
  rw [← map_splitDot] at hne
  obtain ⟨σ, t, hv, b, hb, hc, hn⟩ := s.via_den _ (pow_ne_zero _ ha.ne) hd hi hb hne
  rw [map_splitDot] at hn
  exact s.of_low hf ha hh hv hb hc hn (hw σ)

private lemma of_deform (hf : SmallProbe p f)
    (hd : Deform D.views model (height p) (precision p) T)
    {E : I → Poly L} (hE : ∀ i, damp R (E i) ≤ exp (height p))
    (hlarge : exp (-R * G) ≤ ‖s.jet (splitDot f j T E)‖) :
    s.Goal model f j := by
  obtain ⟨curve, h0, ha⟩ := hd
  let val (x : Poly L) (z : I) := (curve z).eval x
  let P := splitDot f j curve (Polynomial.C ∘ E)
  have evalP x : P.eval x = splitDot f j (val x) E := by
    change Polynomial.evalRingHom x (splitDot _ _ _ _) = _
    rw [map_splitDot]
    congr 1
    funext; simp
  obtain ⟨z, hz, h⟩ := P.exists_root_norm_ge_coeff 0 s.jet
  rw [Polynomial.coeff_zero_eq_eval_zero, evalP, evalP, show val 0 = T from funext h0] at h
  obtain ⟨den, H, ha⟩ := ha z hz.norm_eq_one
  have hlarge' : exp (-3 * R * G) ≤ ‖s.jet (splitDot f j (val (C z)) E)‖ :=
    (Real.exp_le_exp.mpr (by linarith only [s.kGpos, s.kG_le])).trans (hlarge.trans h)
  let incl := algebraMap qbar ℂ
  have hc i : ‖val (C z) i - (map incl ∘ H) i‖ ≤ exp (-precision p) :=
    (norm_sub_rev ..).le.trans (ha.high i)
  obtain ⟨h, E', hne, hh⟩ := s.displace hf s.high_entries (.refl _ _) hlarge' hc
    (fun i => (ha.house _ i).trans s.double) hE
  exact s.of_arith hf ha hh hne

private lemma of_family (hf : SmallProbe p f) {Param : Type}
    {A E : I → MvPolynomial Param (Poly L)} (hE : SmallFamily p E)
    (hd : ∀ q : Param → qbar, (∀ a, IsOfFinOrder (q a)) →
      Deform D.views model (height p) (precision p)
        (fun z => pump e (fun _ => D.High hi) (eval (fun a => C (q a : ℂ)) (A z))))
    (a : Param →₀ ℕ)
    (hlarge : exp (-R * G) ≤ ‖coeff d (pump e (fun l => D.HighX hi (X l))
      (coeff a (splitDot f j A E)))‖) :
    s.Goal model f j := by
  obtain ⟨q, hq, h⟩ := root_grid (splitDot f j A E) a
    (observe e (fun l => D.HighX hi (X l)) d)
  let φ : MvPolynomial Param (Poly L) →+* Poly L :=
    (pump e (fun _ => D.High hi)).toRingHom.comp (eval (fun a => C (q a : ℂ)))
  have hd' : Deform D.views model (height p) (precision p) (φ ∘ A) := hd q hq
  apply s.of_deform hf hd' (E := φ ∘ E)
  · intro z
    refine (damp_pump_le e s.Rpos.le (fun _ => s.high) _).trans ?_
    refine (norm_eval_le ?_ _).trans ((hE.norm z).trans (Real.exp_le_exp.mpr s.budget_le))
    intro a
    exact (norm_C _).le.trans (hq a).norm_eq_one.le
  · rw [← map_splitDot]
    change _ ≤ ‖coeff d (pump e (fun l => (X l).map (i.embedding D.star))
      (pump e (fun _ => D.High hi) (eval (fun a => C (q a : ℂ)) (splitDot f j A E))))‖
    rw [pump_pump]
    exact hlarge.trans h

end Active

private theorem Ready.works (r : Ready D hi lo p X) : Works D hi lo p := by
  constructor
  intro e I _ k f hf Param A E hA hE model hd j β hmin hmax hne
  obtain ⟨a, ha⟩ := hne
  have hint : coeff a (splitDot f j A E) ∈ coeffsSubring _ ⊥ :=
    mem_coeffsSubring.mp (mem_splitDot hA.integer hE.integer j) a
  have hb : ‖splitDot f j A E‖ ≤ exp (4 * budget p * k) :=
    hf.estimate (v := SeminormedRing.toRingSeminorm (MvPolynomial Param (Poly L)))
      (by simp) r.budget_one le_rfl hA.norm hE.norm j
  obtain ⟨R, d, G, s, hs, h⟩ := r.start e hf.pos hmin hmax _ ha hint
    ((norm_coeff_le ..).trans hb)
  obtain ⟨t, Y, E', j', β', hm, hne, hj, hs', hc⟩ := s.of_family hf hE hd a h
  rw [hs.blockMass_eq, s.mass]
  exact ⟨t, Y, E', j', β', hm, hne, hj, hs.trans hs', hc⟩

theorem Results.assemblyStep [JetEstimate] : Results := by
  constructor
  intro K _ _ i n _ _ cmp S D hi lo hhi hlo
  filter_upwards [eventually_ready D hhi hlo] with L h
  filter_upwards [h] with p h sample
  choose X hX using sample
  exact (h X hX).works

end OAI.NumberTheory.Transcendence.CurvePeriods.Boost

end
end
