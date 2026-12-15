import Mathlib
import Conjectures.Erdos.P323.Volume
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Geometry_ArithmeticJacobian_HeightCriterion
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Geometry_Ultrafield_BoundedHeight
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part046NFLaws
/-
Erdős 323. Peilin Liu and OpenAI Dot, adapted for Goldbach and v4.36.0.
https://github.com/peilinliu66-dev/number-theory-notes/tree/4806cba98f15e64781335a06422da12e14761411/Erdos323
Arithmetic Jacobian results by OpenAI Math, with community ports on Goldbach.
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
Count and statement copyright 2025–2026 The Formal Conjectures Authors.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Changes include grouping files, expanding local abbreviations, making instances
explicit, updating proofs, and identifying the two counting functions.
-/
-- JSP737.Basic
section
noncomputable section

open OAI.NumberTheory.Transcendence.Arith

open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (step)
open NumberField Real
open scoped Classical

namespace ShortDivisors

lemma unit_of_dvd (w : FinPlace ℚ) {M a : ℕ} (hw : w.abv (M : ℚ) = 1)
    (ha : a ∣ M) : w.abv (a : ℚ) = 1 := by
  have h (j : ℕ) : w.abv (j : ℚ) = 1 ↔ ¬ w.resPrime.val ∣ j := by
    simpa [w.natCast_mem]
      using w.abv_eq_one_iff (j : 𝓞 ℚ)
  exact (h a).mpr fun hd => (h M).mp hw (hd.trans ha)

lemma step_bound (w : FinPlace ℚ) {M : ℕ} (hM : 0 < M) (hw : w.abv (M : ℚ) ≠ 1) :
    step (Place.fin w) ≤ -log (w.abv (M : ℚ)) := by
  have hmem : (M : 𝓞 ℚ) ∈ w.asIdeal := by
    by_contra hn
    exact hw (by simpa using (w.abv_eq_one_iff _).mpr hn)
  have hle : w.abv (M : ℚ) ≤ w.step⁻¹ := by
    simpa using (w.mem_pow_iff (M : 𝓞 ℚ) 1).mp (by simpa using hmem)
  have hp : 0 < w.abv (M : ℚ) := w.abv.pos (by positivity)
  have h := log_le_log hp hle
  rw [Real.log_inv, FinPlace.step, Real.log_rpow (by exact_mod_cast w.resPrime.property.pos)] at h
  simp only [step, div_eq_mul_inv]
  linarith
end ShortDivisors
end
end

-- RadPrice
section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open NumberField Real
open scoped Classical
noncomputable section
namespace JSP269.Scale
def covers (M : ℕ) (z : ℚ) : Prop :=
  ∀ w : FinPlace ℚ, w.abv (M : ℚ) = 1 → w.abv z = 1

lemma covers_of_dvd {M A : ℕ} {z : ℚ} (h : covers A z) (hd : A ∣ M) :
    covers M z := fun w hw => h w (ShortDivisors.unit_of_dvd w hw hd)
variable {I : Type}

lemma penalty_window (y : I → ℚ) {M : ℕ} (hM : 0 < M) (h : ∀ i, covers M (y i))
    (v : Place ℚ) :
    0 ≤ penalty v y ∧
    penalty v y ≤ Gauge.arch v (log M) - log (v.abv (M : ℚ)) := by
  cases v with
  | inf w =>
    have hw : w.val (M : ℚ) = M := w.map_natCast M
    unfold penalty
    split <;> simp [Gauge.arch,step,hw]
  | fin w =>
    simp only [Gauge.arch,Gauge.isArch_place,Place.not_isInf_fin,ite_false,
      Place.abv_fin,zero_sub]
    by_cases hw : w.abv (M : ℚ) = 1
    · simp [penalty, hw, fun i => h i w hw]
    · unfold penalty
      split
      · exact ⟨le_rfl,neg_nonneg.mpr (Real.log_nonpos (w.abv.nonneg _)
          (by simpa using w.abv_le_one (M : 𝓞 ℚ)))⟩
      · exact ⟨div_nonneg (log_nonneg (by exact_mod_cast w.resPrime.property.one_le))
          (Nat.cast_nonneg _),ShortDivisors.step_bound w hM hw⟩
end JSP269.Scale
end
end

-- RatioJac
section
noncomputable section
open Filter Real Module
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Classical
namespace JSP269.Scale
abbrev U (u : Ultrafilter ℕ) := Ultrafield u (fun _ => ℚ)
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {K : Type} [Field K] [CharZero K]

def evalK (φ : K →+* U u) (x : K) : ℕ → ℚ := (φ x).rep

lemma isEvalK (φ : K →+* U u) : IsEval (F := fun _ => ℚ) u (evalK φ) := by
  constructor
  · exact (Ultrafield.mk_eq_zero (u := u) (x := (φ 0).rep)).mp (by simp)
  · exact (Ultrafield.mk_eq_mk (u := u) (x := (φ 1).rep) (y := 1)).mp (by simp)
  · intro x y
    exact (Ultrafield.mk_eq_mk (u := u) (x := (φ (x+y)).rep)
      (y := (φ x).rep + (φ y).rep)).mp (by simp)
  · intro x y
    exact (Ultrafield.mk_eq_mk (u := u) (x := (φ (x*y)).rep)
      (y := (φ x).rep * (φ y).rep)).mp (by simp)
end JSP269.Scale
end
end

-- Price and OAI IntegerProbes
section
noncomputable section
open Module Matrix Finset Real
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open JSP269.Scale
open scoped Classical

namespace JSP269.Vertical
variable {I J : Type} [Fintype I] [DecidableEq I]

lemma unit_at (w : FinPlace ℚ) (z : ℤ) (hz : ¬ (w.resPrime.val : ℤ) ∣ z) :
    w.abv (z : ℚ) = 1 := by
  have h := (w.abv_eq_one_iff (z : NumberField.RingOfIntegers ℚ)).mpr
    (fun h => hz ((w.intCast_mem z).mp h))
  simpa using h

def bill (x : J → ℕ) (e : I → J) : ℕ := ∏ i, x (e i)

omit [DecidableEq I] in
lemma bill_pos {x : J → ℕ} (hx : ∀ j, 0 < x j) (e : I → J) :
    0 < bill x e := prod_pos (fun _ _ => hx _)

omit [DecidableEq I] in
lemma bill_price {x : J → ℕ} (hx : ∀ j, 0 < x j) (e : I → J)
    (v : Place ℚ) :
    0 ≤ penalty v (fun i => (x (e i) : ℚ)) ∧
    penalty v (fun i => (x (e i) : ℚ)) ≤
     Gauge.arch v (log (bill x e)) - log (v.abv (bill x e : ℚ)) := by
  refine penalty_window _ (bill_pos hx e) (fun i => ?_) v
  exact covers_of_dvd (M := bill x e) (A := x (e i)) (fun _ h => h)
    (Finset.dvd_prod_of_mem (f := fun l => x (e l)) (mem_univ i))

def chart (M : Matrix I J ℚ) (x : J → ℕ) (e : I → J) (v : Place ℚ) : ℝ :=
  log (v.abv (minor M e / (bill x e : ℚ))) - penalty v (fun i => (x (e i) : ℚ))

lemma chart_light (M : Matrix I J ℚ) {x : J → ℕ} (hx : ∀ j, 0 < x j)
    (e : I → J) : Gauge.Light (chart M x e) := by
  have h := (Gauge.hasMean_arch (P := Place ℚ) (log (bill x e))).sub
    (Gauge.hasMean_log (bill x e : ℚ))
  have hp : Gauge.Light (fun v : Place ℚ => penalty v (fun i => (x (e i) : ℚ))) :=
    Gauge.light_squeeze Gauge.light_zero h.light
      (fun v => (bill_price hx e v).1) (fun v => (bill_price hx e v).2)
  exact ((Gauge.hasMean_log _).sub hp.hasMean).light

lemma chart_lift (M : Matrix I J ℚ) {x : J → ℕ} (hx : ∀ j, 0 < x j)
    (e : I → J) (v : Place ℚ) (u : ℚ) (hu : u ≠ 0)
    (z : ℤ) (hz : z ≠ 0) (hez : (z:ℚ) = u * minor M e) :
    (log (v.abv (z : ℚ)) - Gauge.arch v (log (bill x e))) - log (v.abv u) ≤
      chart M x e v := by
  have hn : minor M e ≠ 0 := right_ne_zero_of_mul (hez ▸ Int.cast_ne_zero.mpr hz :
    u * minor M e ≠ 0)
  have hb : (bill x e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (bill_pos hx e).ne'
  unfold chart
  rw [hez, map_mul,map_div₀,log_mul (v.abv.pos hu).ne' (v.abv.pos hn).ne',
    log_div (v.abv.pos hn).ne' (v.abv.pos hb).ne']
  linarith [(bill_price hx e v).2]

variable [Fintype J]

theorem light_select {α : Type} [Finite α] {f : α → Place ℚ → ℝ}
    (hf : ∀ a, Gauge.Light (f a)) (a : Place ℚ → α) :
    Gauge.Light (fun v => f (a v) v) := by
  have h (a) : (Function.support (f a)).Finite := hf a
  change (Function.support (fun v => f (a v) v)).Finite
  exact (Set.finite_iUnion h).subset (fun v hv => Set.mem_iUnion.mpr ⟨a v, hv⟩)

theorem weighted_price (M : Matrix I J ℚ) (e₀ : I → J) (he₀ : minor M e₀ ≠ 0)
    {x : J → ℕ} (hx : ∀ j, 0 < x j)
    (B : J → ℝ) (hB : ∀ j, 0 < B j)
    (N : ℝ) (hN : 0 < N)
    (hbill : ∀ e : I → J, minor M e ≠ 0 → (bill x e : ℝ) ≤ N * ∏ i, B (e i))
    (C : ℝ) (hC : 0 < C)
    (hs : ∀ z : J → ℤ, (∃ a : I → ℚ, ∀ j, (z j : ℚ) = ∑ i, a i * M i j) →
      (∀ j, |(z j : ℝ)| ≤ B j * ((Fintype.card I : ℝ) * C)) → z = 0) :
    ∃ sel : Place ℚ → (I → J), (∀ v, minor M (sel v) ≠ 0) ∧
    log (C ^ Fintype.card I) - log N ≤ ∑ᶠ v : Place ℚ, v.weight * chart M x (sel v) v := by
  obtain ⟨V,u,hu,hv,hm,hp⟩ := saturated M e₀ he₀
  have hiff (g : I → J) : minor V g ≠ 0 ↔ minor M g ≠ 0 := by
    rw [← Int.cast_ne_zero (α := ℚ),hm,mul_ne_zero_iff,and_iff_right hu]
  have hl (c : I → ℤ)
      (hc : ∀ j, |((c ᵥ* V) j : ℝ)| ≤ B j * ((Fintype.card I : ℝ) * C)) :
      c ᵥ* V = 0 := by
    apply hs _ _ hc
    obtain ⟨A,hA⟩ := hv.matrix
    let b : I → ℚ := fun i => c i
    refine ⟨b ᵥ* A,fun j => ?_⟩
    change _ = ((b ᵥ* A) ᵥ* M) j
    rw [Matrix.vecMul_vecMul,← hA]
    simp [b,Matrix.vecMul,dotProduct]
  obtain ⟨g,hg⟩ := volume B hB V ⟨e₀,(hiff _).mpr he₀⟩ C hC hl
  have h₁ : 0 < ∏ i, B (g i) := prod_pos (fun _ _ => hB _)
  have h₂ : 0 < C ^ Fintype.card I := pow_pos hC _
  have h₃ := abs_pos.mp ((mul_pos h₂ h₁).trans_le hg)
  have hg' : minor V g ≠ 0 := Int.cast_ne_zero.mp h₃
  have hg'' : minor M g ≠ 0 := (hiff _).mp hg'
  let cost := log (C ^ Fintype.card I) - log N
  have hpoint (v : Place ℚ) : ∃ e : I → J, minor M e ≠ 0 ∧
      Gauge.arch v cost - log (v.abv u) ≤ chart M x e v := by
    cases v with
    | fin w =>
      obtain ⟨e,he⟩ := hp _ w.resPrime.property
      have hne : minor V e ≠ 0 := fun h => he (h ▸ dvd_zero _)
      refine ⟨e,(hiff _).mp hne,?_⟩
      simpa [Gauge.arch,unit_at w _ he] using chart_lift M hx e (.fin w) u hu _ hne (hm e)
    | inf w =>
      refine ⟨g,hg'',?_⟩
      apply le_trans _ (chart_lift M hx g (.inf w) u hu _ hg' (hm g))
      refine sub_le_sub ?_ le_rfl
      have he : w.val ((minor V g : ℤ) : ℚ) = |((minor V g : ℤ) : ℝ)| := by
        have hn : w.val ((minor V g).natAbs : ℚ) = ((minor V g).natAbs:ℝ) :=
          w.map_natCast _
        rw [Nat.cast_natAbs (α := ℝ), Int.cast_abs] at hn
        rcases abs_choice ((minor V g : ℤ) : ℚ) with hp' | hp'
        · rw [Nat.cast_natAbs (α := ℚ), Int.cast_abs,hp'] at hn; exact hn
        · rw [Nat.cast_natAbs (α := ℚ), Int.cast_abs,hp',w.val.map_neg] at hn; exact hn
      have h₄ := log_le_log (mul_pos h₂ h₁) hg
      have h₅ := log_le_log (Nat.cast_pos.mpr (bill_pos hx g)) (hbill g hg'')
      rw [log_mul h₂.ne' h₁.ne'] at h₄
      rw [log_mul hN.ne' h₁.ne'] at h₅
      simp only [Gauge.arch,Gauge.isArch_place,Place.isInf_inf,ite_true,Place.abv_inf,
        he,cost]
      linarith
  choose f hne hf using hpoint
  refine ⟨f,hne,?_⟩
  have hlit := light_select (f := chart M x) (chart_light M hx) f
  have h0 := (Gauge.hasMean_arch (P := Place ℚ) cost).sub (Gauge.hasMean_log u)
  rw [sub_zero] at h0
  exact h0.le hlit.hasMean hf

end JSP269.Vertical
end
end

