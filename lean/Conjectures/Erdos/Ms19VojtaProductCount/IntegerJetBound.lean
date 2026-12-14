import Mathlib.Algebra.MvPolynomial.PDeriv
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Transcendence_Arith_AlgHeight_Int
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part016Sum
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part002Coords
import Mathlib.Algebra.MvPolynomial.Funext
import Conjectures.Erdos.Ms19VojtaProductCount.WittHomogenization
import Mathlib.Data.Finsupp.Order
import Conjectures.EmberEdisonNumberTheory.OaiVojtaDifferentRamificationBound.Geometry_ArithmeticJacobian_Ramification
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part032Budget
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaIntegerJacobianTower.Jacobian_IntegerEstimate
import Conjectures.Erdos.Ms19VojtaProductCount.ChartBounds
import Conjectures.Erdos.Ms19VojtaProductCount.AuxiliaryCoordinates

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Polynomial Jet

section

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World

open MvPolynomial Real OAI.NumberTheory.Transcendence.Arith
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

def Whole (q : ℚ) : Prop := ∃ z : ℤ, ↑z = q

theorem abs_le_exp {z : ℤ} {L : ℝ} (h : height (z : ℚ) ≤ L) : |(z : ℝ)| ≤ exp L := by
  rw [height_intCast, log_le_iff_le_exp (by positivity), Int.norm_eq_abs] at h
  exact le_trans (le_max_right ..) h

abbrev ev {d : ℕ} (x : ℕ → ℚ) : MvPolynomial (Fin d) ℤ →ₐ[ℤ] ℚ :=
  aeval (fun j => x j.val)

def diff {d : ℕ} (x ξ : ℕ → ℚ) (P : MvPolynomial (Fin d) ℤ) : ℚ :=
  ∑ j : Fin d, ξ j * ev x (pderiv j P)

def Jet (d : ℕ) (x : ℕ → ℚ) (ξ : ℕ → ℕ → ℚ) (D L : ℝ)
    (v : ℚ) (t : ℕ → ℚ) : Prop :=
  ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ D ∧ ‖P‖ ≤ exp L ∧
    ev x P = v ∧ ∀ j < d, diff x (ξ j) P = t j

variable {d : ℕ} {x : ℕ → ℚ} {ξ : ℕ → ℕ → ℚ} {D D' L L' : ℝ} {v w : ℚ} {t t₁ t₂ : ℕ → ℚ}

theorem Jet.mono (h : Jet d x ξ D L v t) (hd : D ≤ D') (hl : L ≤ L') :
    Jet d x ξ D' L' v t := by
  obtain ⟨P, hdP, hlP, rest⟩ := h
  exact ⟨P, hdP.trans hd, hlP.trans (exp_le_exp.mpr hl), rest⟩

theorem jet_const (hv : Whole v) (ht : ∀ j < d, t j = 0) :
    Jet d x ξ 0 (height v) v t := by
  obtain ⟨z, rfl⟩ := hv
  refine ⟨C z, by rw [totalDegree_C, Nat.cast_zero], ?_, by simp [ev], ?_⟩
  · rw [norm_C, Int.norm_eq_abs]
    exact abs_le_exp le_rfl
  · intro j hj
    simp [diff, ht j hj]

theorem jet_coord {i : ℕ} (hi : i < d) (ht : ∀ j < d, t j = ξ j i) :
    Jet d x ξ 1 0 (x i) t := by
  refine ⟨X ⟨i, hi⟩, by simp, by simp, by simp [ev], ?_⟩
  intro j hj
  simp [diff, ht j hj, pderiv_X, Pi.single_apply, apply_ite]

theorem Jet.neg (hv : Jet d x ξ D L v t₁) (ht : ∀ j < d, t j = -t₁ j) :
    Jet d x ξ D L (-v) t := by
  obtain ⟨P, hd, hl, rfl, hp⟩ := hv
  refine ⟨-P, by simpa using hd, by simpa using hl, map_neg _ _, fun j hj => ?_⟩
  rw [ht j hj, ← hp j hj]
  simp [diff]

theorem Jet.add (hv : Jet d x ξ D L v t₁) (hw : Jet d x ξ D' L' w t₂)
    (ht : ∀ j < d, t j = t₁ j + t₂ j) :
    Jet d x ξ (max D D') (1 + max L L') (v + w) t := by
  obtain ⟨P, hd, hl, rfl, hp⟩ := hv
  obtain ⟨Q, hd', hl', rfl, hq⟩ := hw
  refine ⟨P + Q, ?_, (norm_add_le ..).trans ?_, map_add _ _ _, fun j hj => ?_⟩
  · apply le_trans (Nat.cast_le.mpr (totalDegree_add ..))
    rw [Nat.cast_max]
    exact max_le_max hd hd'
  · rw [exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos _).le)
    rw [add_mul, one_mul]
    exact add_le_add
      (hl.trans <| exp_le_exp.mpr (le_max_left ..))
      (hl'.trans <| exp_le_exp.mpr (le_max_right ..))
  · rw [ht j hj, ← hp j hj, ← hq j hj]
    simp [diff, mul_add, Finset.sum_add_distrib]

theorem Jet.mul (hv : Jet d x ξ D L v t₁) (hw : Jet d x ξ D' L' w t₂)
    (ht : ∀ j < d, t j = v * t₂ j + w * t₁ j) :
    Jet d x ξ (D + D') (L + L') (v * w) t := by
  obtain ⟨P, hd, hl, rfl, hp⟩ := hv
  obtain ⟨Q, hd', hl', rfl, hq⟩ := hw
  refine ⟨P * Q, ?_, (norm_mul_le ..).trans ?_, map_mul _ _ _, fun j hj => ?_⟩
  · apply le_trans (Nat.cast_le.mpr (totalDegree_mul ..))
    rw [Nat.cast_add]
    exact add_le_add hd hd'
  · rw [exp_add]
    exact mul_le_mul hl hl' (norm_nonneg _) (exp_pos _).le
  · rw [ht j hj, ← hp j hj, ← hq j hj]
    simp only [diff, pderiv_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World

end
end
end

-- Polynomial Relations

section

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World

open MvPolynomial Real OAI.NumberTheory.Transcendence.Arith

def Pair (d : ℕ) (x y : ℕ → ℚ) (L : ℝ) : ℕ → ℚ → ℚ → Prop
  | 0, a, b => a = b ∧ height a ≤ L
  | n + 1, a, b =>
    Pair d x y L n a b ∨
    (∃ u v s t, Pair d x y L n u v ∧ Pair d x y L n s t ∧ a = u + s ∧ b = v + t) ∨
    (∃ u v i, Pair d x y L n u v ∧ i < d ∧ a = u * x i ∧ b = v * y i)

variable {d n D : ℕ} {x y : ℕ → ℚ} {L : ℝ}

private theorem Pair.mono {a b : ℚ} (p : Pair d x y L n a b) (h : n ≤ D) :
    Pair d x y L D a b := by
  induction D, h using Nat.le_induction with
  | base => exact p
  | succ _ _ ih => rw [Pair]; exact .inl ih

private theorem pair_monomial (m : Fin d →₀ ℕ) (z : ℤ) (hz : height (z : ℚ) ≤ L) :
    Pair d x y L m.degree (ev x (monomial m z)) (ev y (monomial m z)) := by
  induction m using Finsupp.induction_single_one with
  | zero =>
    rw [map_zero, Pair, show monomial 0 z = (C z : MvPolynomial (Fin d) ℤ) from rfl]
    simpa [ev] using hz
  | step m i ih =>
    rw [map_add, Finsupp.degree_single, monomial_add_single, pow_one, map_mul, map_mul, Pair]
    exact .inr (.inr ⟨_, _, i.val, ih, i.isLt, by simp [ev], by simp [ev]⟩)

private theorem pair_sum {ι : Type} (s : Finset ι) (a b : ι → ℚ)
    (h : ∀ i ∈ s, Pair d x y L n (a i) (b i)) (hL : 0 ≤ L) :
    Pair d x y L (n + s.card) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    apply Pair.mono _ (Nat.zero_le _)
    rw [Pair, ← Int.cast_zero (R := ℚ), height_intCast]
    simpa using hL
  | @insert i s hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs, Finset.card_insert_of_notMem hs, ← add_assoc,
      Pair]
    exact .inr (.inl ⟨_, _, _, _,
      (h i (Finset.mem_insert_self ..)).mono (Nat.le_add_right ..),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj)), rfl, rfl⟩)

variable {p : MvPolynomial (Fin d) ℤ}

private theorem pair_ev (hd : p.totalDegree ≤ D) (hL : 0 ≤ L)
    (hc : ∀ m, |((p.coeff m : ℤ) : ℝ)| ≤ exp L) :
    Pair d x y L (D + (D + 1) ^ d) (ev x p) (ev y p) := by
  have hc' (m) : height ((p.coeff m : ℤ) : ℚ) ≤ L := by
    rw [height_intCast, log_le_iff_le_exp (by positivity), Int.norm_eq_abs]
    exact max_le (one_le_exp hL) (hc _)
  have hs : p.support.card ≤ (D + 1) ^ d := by
    apply p.card_support_le.trans
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_left (Nat.add_le_add_right hd _) _
  apply Pair.mono _ (Nat.add_le_add_left hs D)
  conv => arg 6; rw [p.as_sum, map_sum]
  conv => arg 7; rw [p.as_sum, map_sum]
  exact pair_sum _ _ _ (fun m hm =>
    (pair_monomial m _ (hc' m)).mono ((degree_le_totalDegree hm).trans hd)) hL

theorem cast_eval (z : Fin d → ℤ) (hz : ∀ i, (z i : ℚ) = x i) :
    (eval z p : ℚ) = ev x p := by
  change Int.castRingHom ℚ (eval z p) = _
  rw [map_eval, eval_map,
    show ⇑(Int.castRingHom ℚ) ∘ z = (fun i => x i.val) from OAI.projectionFunext hz]
  rfl

theorem eval_ne_zero_of_pair
    (avoid : ∀ y b, Pair d x y L (D + (D + 1) ^ d) 0 b → b = 0)
    (z : Fin d → ℤ) (hz : ∀ i, (z i : ℚ) = x i)
    (hp : p ≠ 0) (hd : p.totalDegree ≤ D) (hL : 0 ≤ L)
    (hc : ∀ m, |((p.coeff m : ℤ) : ℝ)| ≤ exp L) :
    eval z p ≠ 0 := by
  intro he
  have hx : ev x p = 0 := by rw [← cast_eval z hz, he, Int.cast_zero]
  apply hp
  apply MvPolynomial.funext
  intro w
  let y : ℕ → ℚ := fun i => if h : i < d then w ⟨i, h⟩ else 0
  have hwy : ∀ i, (w i : ℚ) = y i := by intro i; simp [y, i.isLt]
  apply Int.cast_injective (α := ℚ)
  rw [map_zero, Int.cast_zero, cast_eval w hwy]
  exact avoid y _ (hx ▸ pair_ev hd hL hc)

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World

end
end
end

-- Standard Number Field

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.StandardArithmetic

open OAI.NumberTheory.Transcendence.Arith
open Filter
open scoped Classical

abbrev Cost (K : Type) [Field K] [NumberField K] := Place K →₀ ℝ

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

def mean (f : Cost K) : ℝ := ∑ᶠ v : Place K, v.weight * f v

def prime (v : Place K) : ℕ := v.base.elim 0 Subtype.val

def logAbs (x : K) : Cost K :=
  Finsupp.ofSupportFinite _ (Place.hasFiniteSupport_log x)

def mask (p : Place K → Prop) (f : Cost K) : Cost K := Finsupp.filter p f

def onSupport (d : Cost K) (f : Place K → ℝ) : Cost K :=
  Finsupp.ofSupportFinite (fun v => if d v = 0 then 0 else f v) <|
    Set.Finite.subset d.hasFiniteSupport fun _ h h' => h (ite_eq_left h')

def hit (x : K) : Cost K :=
  onSupport (logAbs x) OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step

def ram (K : Type) [Field K] [NumberField K] : Cost K :=
  Finsupp.ofSupportFinite _ OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.finiteSupport_ram

def arch (K : Type) [Field K] [NumberField K] (r : ℝ) : Cost K :=
  Finsupp.ofSupportFinite (fun v => if v.IsInf then r else 0) <|
    eventually_cofinite.mp <| Place.eventually_iff_fin.mpr <|
      .of_forall fun v => ite_eq_right (Place.not_isInf_fin v)

def pull (i : K →+* L) (d : Cost K) : Cost L :=
  Finsupp.ofSupportFinite (fun v => d (v.comap i)) (by
    exact Place.hasFiniteSupport_comap i d.hasFiniteSupport)

end OAI.NumberTheory.EffectiveVojta.Transfer.StandardArithmetic

end
end
end

-- Integer Jet Bound

section

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World

open Real MvPolynomial OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.Jacobian (clearedJacobian)
open OAI.NumberTheory.Vojta.Geometry.Boundary

def block (d : ℕ) (A : ℕ → ℕ → ℚ) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of fun i j => A i j

def det (d : ℕ) (A : ℕ → ℕ → ℚ) : ℚ := (block d A).det

def cost (d : ℕ) (y : ℕ → ℚ) (v : Place ℚ) : ℝ :=
  full v (fun i : Fin d => y i)

def Estimate (T : ℝ → ℝ) : Prop :=
  ∀ (d s : ℕ) (n c H : ℝ) (D : ℕ),
    0 < d → 0 < s → d ≤ n → s ≤ n →
    10 ≤ n → 1 ≤ c → 0 ≤ H → T (n + c) ≤ H → T n ≤ D →
  ∀ (x : ℕ → ℚ),
    (∀ y b, Pair d x y (H / c) (D + (D + 1) ^ d) 0 b → b = 0) →
    (∀ i < d, Whole (x i) ∧ height (x i) ≤ H) →
  ∀ (ξ : ℕ → ℕ → ℚ) (z : ℚ) (t : ℕ → ℚ),
    det d ξ ≠ 0 → z ≠ 0 →
    Jet d x ξ n (H / T (n + c)) z t →
  ∀ (y : ℕ → ℕ → ℚ) (η : ℕ → ℕ → ℕ → ℚ),
    (∀ a < s, det d (η a) ≠ 0) →
    (∀ a < s, ∀ i < d, Whole (y a i) ∧ y a i ≠ 0 ∧ height (y a i) ≤ H) →
    (∀ a < s, ∀ i < d, ∃ t',
      Jet d x ξ n (H / T (n + c)) (z * y a i) t' ∧
      ∀ j < d, t' j = z * (y a i * η a j i) + y a i * t j) →
  ∀ (f : StandardArithmetic.Cost ℚ),
    (∀ v, ∃ a, a < s ∧ f v = StandardArithmetic.logAbs (det d (η a)) v - cost d (y a) v) →
    StandardArithmetic.mean f ≤ H / n

section

variable {d : ℕ} {x y : ℕ → ℚ} {ξ η : ℕ → ℕ → ℚ} {z : ℚ}
  {Z : MvPolynomial (Fin d) ℤ} {N : Fin d → MvPolynomial (Fin d) ℤ}

private lemma ev_clearedJac (hξ : det d ξ ≠ 0) (hZ : ev x Z = z)
    (hN : ∀ i : Fin d, ev x (N i) = z * y i)
    (hd : ∀ (i j : Fin d), diff x (ξ j) (N i) =
      z * (y i * η j i) + y i * diff x (ξ j) Z) :
    ev x (clearedJacobian Z N) = ((z ^ 2) ^ d / det d ξ) * det d η * ∏ i : Fin d, y i := by
  let J := (ev x).mapMatrix (Matrix.of fun i k =>
    Z * pderiv k (N i) - N i * pderiv k Z)
  let B := Matrix.of fun j i : Fin d => y i * block d η j i
  have he : block d ξ * J.transpose = (z ^ 2) • B := by
    ext j i
    rw [Matrix.mul_apply]
    change (∑ k : Fin d, ξ j k * ev x (Z * pderiv k (N i) - N i * pderiv k Z)) =
      z ^ 2 * (y i * η j i)
    calc
      _ = z * diff x (ξ j) (N i) - z * y i * diff x (ξ j) Z := by
        unfold diff
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [map_sub, map_mul, map_mul, hN, hZ]
        ring
      _ = _ := by rw [hd]; ring
  have hB : B.det = (∏ i : Fin d, y i) * det d η :=
    Matrix.det_mul_row (fun i : Fin d => y i.val) (block d η)
  have he' := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, hB, Fintype.card_fin] at he'
  rw [clearedJacobian, AlgHom.map_det, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hξ, mul_comm]
  exact he'.trans (by ring)

end

open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

theorem estimate {k : ℕ} (hb : Jacobian.IntegerJacobianEstimate k) : Estimate (exp^[k]) := by
  intro d s n c H D hd hs hdn hsn hn hc hH hlarge hD
    x avoid hx ξ z t hξ hz hj y η hη hy hnumer f hf
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩

  choose X hX using fun i : Fin d => (hx i i.isLt).1
  choose Y hY using fun (a : Fin s) (i : Fin d) => (hy a a.isLt i i.isLt).1
  obtain ⟨Z, hdZ, hcZ, hZ, hdifZ⟩ := hj
  choose t' hj' ht' using fun (a : Fin s) (i : Fin d) => hnumer a a.isLt i i.isLt
  choose N hdN hcN hN hdifN using hj'

  let r := (z ^ 2) ^ d / det d ξ
  have jac (a : Fin s) :
      (eval X (clearedJacobian Z (N a)) : ℚ) =
        r * det d (η a) * ∏ i : Fin d, y a i := by
    rw [cast_eval X hX]
    refine ev_clearedJac hξ hZ (hN a) ?_
    intro i j
    rw [hdifN a i j j.isLt, hdifZ j j.isLt, ht' a i j j.isLt]
  have hy0 (a : Fin s) (i : Fin d) : y a i ≠ 0 := (hy a a.isLt i i.isLt).2.1
  have jac_ne (a : Fin s) : (eval X (clearedJacobian Z (N a)) : ℚ) ≠ 0 := by
    have hr : r ≠ 0 := div_ne_zero (pow_ne_zero _ (pow_ne_zero _ hz)) hξ
    rw [jac]
    exact mul_ne_zero (mul_ne_zero hr (hη a a.isLt))
      (Finset.prod_ne_zero_iff.mpr fun i _ => hy0 a i)

  choose chart hchart using show ∀ v, ∃ a : Fin s,
      f v = logv v (det d (η a)) - cost d (y a) v from by
    intro v
    obtain ⟨a, ha, e⟩ := hf v
    exact ⟨⟨a, ha⟩, e⟩
  have loc (v : Place ℚ) :
      log (v.abv (eval X (clearedJacobian Z (N (chart v))))) -
        arch v (∑ i, log |(Y (chart v) i : ℝ)|) =
      logv v r + f v := by
    rw [hchart v]
    exact OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.local_identity v (y := fun i : Fin d => y (chart v) i)
      (hY _) (jac_ne _) (jac _)
  have hf' : HasMean f (StandardArithmetic.mean f) :=
    Light.hasMean (show Light ⇑f from f.hasFiniteSupport)
  have hmean := ((hasMean_logv r).add hf').eq
  rw [zero_add, ← OAI.projectionFunext loc] at hmean
  rw [← hmean]

  refine hb n c H hn hc hlarge
    (by simpa using hdn) (by simpa using hsn) Z N hdZ hdN
    ?_ ?_ X Y ?_ ?_ ?_ ?_ (fun a => Int.cast_ne_zero.mp (jac_ne a)) ?_ ?_ chart
  · intro m
    rw [← Int.norm_eq_abs]
    exact (norm_coeff_le ..).trans hcZ
  · intro a i m
    rw [← Int.norm_eq_abs]
    exact (norm_coeff_le ..).trans (hcN a i)
  · intro i
    apply abs_le_exp
    rw [hX]
    exact (hx i i.isLt).2
  · intro a i
    apply abs_le_exp
    rw [hY]
    exact (hy a a.isLt i i.isLt).2.2
  · intro a i
    apply (Int.cast_ne_zero (α := ℚ)).mp
    rw [hY]
    exact hy0 a i
  · apply (Int.cast_ne_zero (α := ℚ)).mp
    rwa [cast_eval X hX, hZ]
  · intro a i
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, cast_eval X hX, cast_eval X hX, hN, hZ, hY]
  · intro p hp hd
    exact eval_ne_zero_of_pair avoid X hX hp (Nat.cast_le.mp (hd.trans hD))
      (div_nonneg hH (zero_le_one.trans hc))

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World

end
end
end
