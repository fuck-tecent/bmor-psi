import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part029SinglePlace
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part055Place
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part060Orbit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part030Selection
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part009FinitePlace

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.ArchimedeanBound
section

/-!
# Archimedean bounds from a finite-place splitting

A tensor over a number field is written as the sum of a summand with
prescribed finite-place bounds and a summand of small cold price. A
strict gap in the cold price and an Archimedean bound for the second
summand bound the sum of the Archimedean rate and the weighted
finite-place rates from below. The proof uses the Archimedean
thermal price to control the first summand.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open Tensor Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places.Coupling
open Arith Filter Topology
open scoped Classical Matrix

variable {K : Subfield ℂ} {v : Profile}
variable {I X Y : Type} {L : Layout Plane X} {s : Finset Plane}

def realises (K : Subfield ℂ) (σ : Places.Arch) : K →+* ℂ :=
  σ.toAlgHom.toRingHom.comp K.subtype

def ArchimedeanNormBound [Fintype X] (x : X → K) (a : ℝ) : Prop :=
  ∀ σ, eu (realises K σ ∘ x) ≤ Real.exp a

section
variable [Fintype X]

lemma ArchimedeanNormBound.mul [Fintype Y] {x : X → K} {y : Y → K} {a b : ℝ}
    (h : ArchimedeanNormBound x a) (h' : ArchimedeanNormBound y b) : ArchimedeanNormBound (tmul x y) (a+b) := by
  intro σ
  rw [show realises K σ ∘ tmul x y = tmul (realises K σ ∘ x) (realises K σ ∘ y) by ext; simp,
    eu_tmul, Real.exp_add]
  exact mul_le_mul (h _) (h' _) (eu_nonneg _) (Real.exp_pos _).le

lemma ArchimedeanNormBound.prod [Fintype I] [DecidableEq I] {x : I → X → K} {a : I → ℝ}
    (h : ∀ i, ArchimedeanNormBound (x i) (a i)) : ArchimedeanNormBound (tpi x) (∑ i, a i) := by
  intro σ
  rw [show realises K σ ∘ tpi x = tpi (fun i => realises K σ ∘ x i) by ext; simp,
    eu_tpi, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => eu_nonneg _) (fun _ _ => h _ _)

lemma ArchimedeanNormBound.pow {x : X → K} {a : ℝ} (h : ArchimedeanNormBound x a) (n : ℕ) :
    ArchimedeanNormBound (tpow x n) (n * a) := by
  simpa using prod (fun _ : Fin n => h)

lemma ArchimedeanNormBound.sum [Fintype I] [Nonempty I] {x : I → X → K} {a : ℝ}
    (h : ∀ i, ArchimedeanNormBound (x i) a) :
    ArchimedeanNormBound (∑ i, x i) (Real.log (Fintype.card I) + a) := by
  intro σ
  rw [show realises K σ ∘ ∑ i, x i = ∑ i, realises K σ ∘ x i by ext; simp,
    Real.exp_add, Real.exp_log (by positivity)]
  refine (eu_sum ..).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i σ)

lemma ArchimedeanNormBound.at_max [NumberField K] {x : X → K} (hx : x ≠ 0) :
    ∃ σ, ArchimedeanNormBound x (Real.log (eu (realises K σ ∘ x))) := by
  obtain ⟨⟨_,σ,rfl⟩, h⟩ := Finite.exists_max (fun f : Set.range (realises K) => eu (f.val ∘ x))
  refine ⟨σ, fun τ => ?_⟩
  rw [Real.exp_log (show 0 < eu (realises K σ ∘ x) from eu_pos (Places.conjugated_ne σ (inj_ne hx)))]
  exact h ⟨_,τ,rfl⟩

lemma arch_zero (a : ℝ) : ArchimedeanNormBound (0 : X → K) a := by
  intro σ
  rw [show realises K σ ∘ (0 : X → K) = 0 by ext; simp, eu_zero]
  exact (Real.exp_pos _).le

lemma ArchimedeanNormBound.mono {x : X → K} {a b : ℝ} (h : ArchimedeanNormBound x a) (hab : a ≤ b) : ArchimedeanNormBound x b :=
  fun σ => (h σ).trans (Real.exp_le_exp.mpr hab)

lemma arch_exists [NumberField K] (x : X → K) : ∃ a, ArchimedeanNormBound x a := by
  by_cases h : x = 0
  · subst x; exact ⟨_,arch_zero 0⟩
  obtain ⟨σ,h⟩ := ArchimedeanNormBound.at_max h
  exact ⟨_,h⟩

end

section
variable [Finite X] [Nonempty X]

lemma cold_merge [Fintype I] (hL : L.supp ⊆ s) {x : I → X → K} {a : ℝ}
    (h : ∀ i, cold v L (x i) ≤ Real.exp a) :
    cold v L (∑ i, x i) ≤ Real.exp (a + v.overhead s * Real.log (Fintype.card I)) := by
  rcases isEmpty_or_nonempty I with hI|hI
  · rw [Finset.univ_eq_empty, Finset.sum_empty, cold_zero]
    exact (Real.exp_pos _).le
  unfold cold
  rw [show K.subtype ∘ ∑ i, x i = ∑ i, K.subtype ∘ x i by ext; simp, Real.exp_add]
  obtain ⟨i,hi⟩ := v.sum hL (fun i => K.subtype ∘ x i)
  refine hi.trans (mul_le_mul (h i) (le_of_eq ?_) (by positivity) (by positivity))
  rw [← two_exp,bits,Nat.card_eq_fintype_card]
  congr 1
  unfold Real.logb
  rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]

lemma cold_plus (hL : L.supp ⊆ s) {x y : X → K} {a : ℝ}
    (h : cold v L x ≤ Real.exp a) (h' : cold v L y ≤ Real.exp a) :
    cold v L (x+y) ≤ Real.exp (a + v.overhead s * Real.log 2) := by
  simpa using cold_merge (v := v) (a := a) hL (x := fun i : Bool => cond i x y)
    (by intro i; cases i; exact h'; exact h)

lemma cold_smul (v : Profile) (L : Layout Plane X) (c : K) (x : X → K) :
    cold v L (c • x) ≤ cold v L x := v.smul_le L (K.subtype ∘ x) c

lemma cold_neg (v : Profile) (L : Layout Plane X) (x : X → K) :
    cold v L (-x) ≤ cold v L x := by simpa using cold_smul v L (-1 : K) x

lemma dilate (hv : TightConic v) (L : Layout Plane X) {g : ℝ} (hg : 0 < g) (x : X → K) :
    cold v (L.map (g • ·)) x = cold v L x ^ g := by
  by_cases hx : x = 0
  · simp [hx,hg.ne']
  unfold cold
  rw [← v.rpow_log _ (inj_ne hx), ← v.rpow_log L (inj_ne hx),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  rw [mul_comm]
  simpa using Score.Conic.log_smul hv.conic L (K.subtype ∘ x) id hg.le
end

variable [NumberField K] {S : Finset (FinPlace K)}

def weightedSum (f : S → ℝ) := ∑ w : S, w.val.place.weight * f w

lemma weightedSum_mono {a b : S → ℝ} (h : a ≤ b) : weightedSum a ≤ weightedSum b :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (Place.weight_pos _).le

lemma weightedSum_add (a b : S → ℝ) :
    weightedSum (fun w => a w + b w) = weightedSum a + weightedSum b := by
  simp [weightedSum,mul_add,Finset.sum_add_distrib]

lemma weightedSum_mul (t : ℝ) (a : S → ℝ) :
    weightedSum (fun w => t * a w) = t * weightedSum a := by
  simp only [weightedSum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

def FinitePlaceNormBound (w : FinPlace K) (x : X → K) (a : ℝ) : Prop :=
  ∀ i, w.abv (x i) ≤ Real.exp a

variable [Gauge.ScalarCover.{0}]

lemma coat [Finite X] [Nonempty X] {x : X → K} (hx : NonzeroIntegral x) {b : S → ℝ}
    (bill : ∀ w, FinitePlaceNormBound w.val x (b w)) :
    ∃ c : K, c ≠ 0 ∧ NonzeroIntegral (c • x) ∧
      ∀ σ, ‖realises K σ c‖ ≤ Real.exp (Gauge.fieldLoss K + weightedSum b) := by
  let A := Gauge.fieldLoss K + weightedSum b
  let fin (w : FinPlace K) :=
    if w ∈ S then -Real.log (w.place.abvMax x) else 0
  let R : Place K → ℝ := fun | .inf _ => A | .fin w => fin w
  have fs : Function.HasFiniteSupport R := by
    change ∀ᶠ w in cofinite, R w = 0
    rw [Place.eventually_iff_fin]
    exact (show ∀ᶠ w in cofinite, w ∉ S from
      mem_cofinite.mpr (S.finite_toSet.subset (fun _ => not_not.mp))).mono
        (fun w h => ite_eq_right h)
  have pos (w : Place K) := w.abvMax_pos (Set.finite_range x) hx.ne
  have step : ∀ w : Place K, ¬ w.IsInf → ∃ c, w.abv c = Real.exp (R w) := by
    rintro (w|w) h
    · exact (h (by simp)).elim
    · change ∃ c, w.place.abv c = Real.exp (fin w)
      unfold fin
      split
      · obtain ⟨i,hi⟩ := w.place.exists_eq_abvMax (Set.finite_range x)
        exact ⟨(x i)⁻¹, by rw [map_inv₀, Real.exp_neg, Real.exp_log (pos _)]; exact congrArg Inv.inv hi⟩
      · exact ⟨1, by simp⟩
  have hm : Gauge.fieldLoss K ≤ Gauge.mean R := by
    rw [Gauge.mean_place, Place.finsum_split (f := fun w => w.weight * R w) (fs.mul_right _)]
    change _ ≤ ∑ w, (Place.inf w).weight * A + ∑ᶠ w : FinPlace K, w.place.weight * fin w
    rw [← Finset.sum_mul, Place.sum_weight_inf, one_mul,
      finsum_eq_sum_of_support_subset (s := S) _ ?_]
    · rw [← Finset.sum_attach]
      suffices -weightedSum b ≤ ∑ w : S, w.val.place.weight * fin w by
        exact (add_neg_cancel_right (Gauge.fieldLoss K) (weightedSum b)).symm.le.trans
          (add_le_add le_rfl this)
      rw [weightedSum,← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ (Place.weight_pos _).le
      unfold fin
      rw [ite_eq_left w.property,neg_le_neg_iff,Real.log_le_iff_le_exp (pos _)]
      exact Place.abvMax_le _ (Real.exp_pos _).le (bill w)
    · intro w hw; by_contra h
      change w ∉ S at h
      exact hw (by simp [fin,h])
  obtain ⟨c,hc,h⟩ := Gauge.ScalarCover.cover ((Gauge.light_place _).mpr fs) step hm
    (fun _ => 0) Function.hasFiniteSupport_zero
  simp only [sub_zero] at h
  refine ⟨c,hc,⟨smul_ne_zero hc hx.ne,fun i => (FinPlace.isIntegral_iff _).mpr (fun w => ?_)⟩,
    fun σ => h (Place.inf (NumberField.InfinitePlace.mk (realises K σ)))⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  refine (mul_le_mul_of_nonneg_right (h w.place) (w.abv.nonneg _)).trans ?_
  change Real.exp (fin w) * w.abv _ ≤ _
  unfold fin
  split
  · rw [Real.exp_neg,Real.exp_log (pos _), inv_mul_le_iff₀ (pos _),mul_one]
    exact w.place.le_abvMax (Set.finite_range x) i
  · rw [Real.exp_zero,one_mul]
    exact (FinPlace.isIntegral_iff _).mp (hx.int _) _

section
variable [Fintype X] [Nonempty X]

lemma basis_bound (hv : Seed v) {z : X → K} (hz : ∀ i, IsIntegral ℤ (z i))
    {b : S → ℝ} (bill : ∀ w, FinitePlaceNormBound w.val z (b w))
    {d : ℝ} (bound : ∀ P σ, AdmissiblePrice P v σ → P.ρ L (realises K σ ∘ z) ≤ Real.exp d) :
    cold v L z ≤ Real.exp (Gauge.fieldLoss K + weightedSum b + d) := by
  by_cases h : z = 0
  · rw [h, cold_zero]; exact (Real.exp_pos _).le
  obtain ⟨c,hc,hcz,r⟩ := coat ⟨h,hz⟩ bill
  obtain ⟨σ,P,hp,pay⟩ := hv.weak (Move.refl 1 L) (inj_ne hcz.ne)
    (fun i => (hcz.int i).map (Algebra.ofId K ℂ |>.restrictScalars ℤ))
  simp only [due, add_zero, two_mul, add_sub_cancel_right] at pay
  calc
    _ ≤ cold v L (c • z) := by
      simpa only [inv_smul_smul₀ hc] using cold_smul v L c⁻¹ (c • z)
    _ ≤ P.ρ L (realises K σ ∘ (c • z)) := by
      rw [← exp_frost _ _ hcz.ne,
          ← P.exp_log L (show realises K σ ∘ (c • z) ≠ 0 from Places.conjugated_ne σ (inj_ne hcz.ne))]
      exact Real.exp_le_exp.mpr pay
    _ ≤ _ := by
      rw [show realises K σ ∘ (c • z) =
          realises K σ c • (realises K σ ∘ z) by ext; simp,
          P.smul, Real.rpow_one, Real.exp_add]
      exact mul_le_mul (r σ) (bound _ _ hp) (P.nonneg ..) (Real.exp_pos _).le

omit [Gauge.ScalarCover.{0}] in
lemma upper_est {P σ} (hp : AdmissiblePrice P v σ) {x : X → K}
    {m a : ℝ} (hc : cold v L x ≤ Real.exp m) (ha : ArchimedeanNormBound x a) :
    P.ρ L (realises K σ ∘ x) ≤ Real.exp (m + a) := by
  have halg : ∀ i, (x i : ℂ) ∈ alpha :=
    fun i => mem_algebraicClosure_iff.mpr
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x i)).algHom (IsScalarTower.toAlgHom ℚ K ℂ))
  refine (hp.upper L halg).trans ?_
  rw [Real.exp_add,Real.rpow_one]
  exact mul_le_mul hc (ha σ) (eu_nonneg _) (Real.exp_pos _).le

lemma block (hv : Seed v) (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {x y : X → K} {m n a d : ℝ} (hc : cold v L x = Real.exp m) (ha : ArchimedeanNormBound x a)
    (hn : cold v L y ≤ Real.exp n) (hd : ArchimedeanNormBound y d) (he : n + d ≤ m + a)
    (hz : ∀ i, IsIntegral ℤ ((x-y) i))
    {b : S → ℝ} (bill : ∀ w, FinitePlaceNormBound w.val (x-y) (b w)) :
    m ≤ n + v.overhead s * Real.log 2 ∨
      0 ≤ a + weightedSum b +
        (Gauge.fieldLoss K + (Tensor.Flat.width s + 1) * Real.log 2 + v.overhead s * Real.log 2) := by
  let e := (Tensor.Flat.width s + 1) * Real.log 2 + (m+a)
  let f := Gauge.fieldLoss K + weightedSum b + e
  have cold_z : cold v L (x-y) ≤ Real.exp f := by
    refine basis_bound hv hz bill (fun P σ hp => ?_)
    let pair := fun i : Bool => cond i (realises K σ ∘ x) (-(realises K σ ∘ y))
    have h i : P.ρ L (pair i) ≤ Real.exp (m+a) := by
      cases i
      · simpa [pair,Thermal.neg] using (upper_est hp hn hd).trans (Real.exp_le_exp.mpr he)
      · exact upper_est hp hc.le ha
    unfold e
    rw [show realises K σ ∘ (x-y) = ∑ i, pair i by ext; simp [pair,sub_eq_add_neg],
      Real.exp_add,two_exp]
    simpa using P.sum_le hs hL h
  have e' := cold_plus hL (cold_z.trans (Real.exp_le_exp.mpr (le_max_left f n)))
    (hn.trans (Real.exp_le_exp.mpr (le_max_right ..)))
  rw [sub_add_cancel, hc, Real.exp_le_exp] at e'
  rcases le_total f n with h|h
  · left; rwa [max_eq_right h] at e'
  · right
    rw [max_eq_left h] at e'
    dsimp only [f,e] at e'
    linarith only [e']

end

theorem add_weightedSum_nonneg_of_splittings (hv : Seed v) (hs : s.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    {a d : ℝ} {b : S → ℝ}
    (many : ∀ k : ℕ, ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X)
      (L : Layout Plane X) (x y : X → K) (m : ℝ),
      L.supp ⊆ s ∧ cold v L x = Real.exp m ∧ ArchimedeanNormBound x (k*a) ∧
      cold v L y ≤ Real.exp (m-k*δ) ∧ ArchimedeanNormBound y (k*d) ∧
      (∀ i, IsIntegral ℤ ((x-y) i)) ∧ (∀ w, FinitePlaceNormBound w.val (x-y) (k*b w))) :
    0 ≤ a + weightedSum b := by
  obtain ⟨g,hg⟩ := exists_gt (max 0 ((d-a) / δ))
  rw [max_lt_iff, div_lt_iff₀ hδ] at hg
  let u := s.image (g • ·)
  have claim (k : ℕ) : k * (g*δ) ≤ v.overhead u * Real.log 2 ∨
      k * (-(a+weightedSum b)) ≤ Gauge.fieldLoss K +
        (Tensor.Flat.width u + 1) * Real.log 2 + v.overhead u * Real.log 2 := by
    obtain ⟨X,fx,nx,L,x,y,m,hL,hc,ha,hn,hd,hz,bill⟩ := many k
    have hu : (L.map (g • ·)).supp ⊆ u := by
      rw [Layout.supp_map]
      exact (Set.image_mono hL).trans (Finset.coe_image ..).symm.subset
    have he : (m-k*δ)*g + k*d ≤ m*g + k*a := by
      linear_combination (k:ℝ) * hg.2.le
    have hc' : cold v (L.map (g • ·)) x = Real.exp (m*g) := by
      rw [dilate hv.toTightConic L hg.1, hc, Real.exp_mul]
    have hn' : cold v (L.map (g • ·)) y ≤ Real.exp ((m-k*δ)*g) := by
      rw [dilate hv.toTightConic L hg.1, Real.exp_mul]
      exact Real.rpow_le_rpow (cold_nn ..) hn hg.1.le
    rcases block hv (hs.image ..) hu hc' ha hn' hd he hz bill with h | h
    · left; linarith only [h]
    · right
      rw [weightedSum_mul] at h
      linarith only [h]
  by_contra! h
  obtain ⟨k,h₁,h₂⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const
      (mul_pos hg.1 hδ)).eventually (eventually_gt_atTop (v.overhead u * Real.log 2))).and
      ((tendsto_natCast_atTop_atTop.atTop_mul_const
        (neg_pos.mpr h)).eventually (eventually_gt_atTop
          (Gauge.fieldLoss K + (Tensor.Flat.width u + 1) * Real.log 2 + v.overhead u * Real.log 2))) |>.exists
  exact h₂.not_ge ((claim k).resolve_left h₁.not_ge)

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.FinitePlaceBound
section

/-!
# The finite-place obstruction from tensor powers

HasUniformTriangleBound approximation gives a splitting with the prescribed finite-place
bounds. After choosing a tensor power large enough to control the
rates, split the powers at a weight threshold and use the Archimedean
bound to derive the finite-place obstruction.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open Tensor Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places.Coupling
open Arith Filter Topology
open scoped Classical Matrix

variable {K : Subfield ℂ} {v : Profile}
variable {I X Y : Type} {L : Layout Plane X} {s : Finset Plane}

variable [NumberField K] {S : Finset (FinPlace K)}

namespace FinitePlaceNormBound
variable {w : FinPlace K} {x y : X → K} {a b : ℝ}

lemma zero : FinitePlaceNormBound w (0 : X → K) a := by
  intro i; rw [Pi.zero_apply,map_zero]; positivity

lemma mono (h : FinitePlaceNormBound w x a) (hab : a ≤ b) : FinitePlaceNormBound w x b :=
  fun i => (h i).trans (Real.exp_le_exp.mpr hab)

lemma add (h : FinitePlaceNormBound w x a) (h' : FinitePlaceNormBound w y a) : FinitePlaceNormBound w (x+y) a :=
  fun i => (w.isNonarchimedean _ _).trans (max_le (h i) (h' i))

lemma neg (h : FinitePlaceNormBound w x a) : FinitePlaceNormBound w (-x) a := by
  intro i
  simpa using h i

lemma sub (h : FinitePlaceNormBound w x a) (h' : FinitePlaceNormBound w y a) : FinitePlaceNormBound w (x-y) a := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

lemma sum [Fintype I] {x : I → X → K} (h : ∀ i, FinitePlaceNormBound w (x i) a) :
    FinitePlaceNormBound w (∑ i, x i) a :=
  Finset.sum_induction _ (fun z => FinitePlaceNormBound w z a) (fun _ _ => add) zero (fun i _ => h i)

lemma prod [Fintype I] {x : I → X → K} {a : I → ℝ} (h : ∀ i, FinitePlaceNormBound w (x i) (a i)) :
    FinitePlaceNormBound w (tpi x) (∑ i, a i) := by
  intro f
  rw [tpi, map_prod, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => w.abv.nonneg _) (fun _ _ => h _ _)

lemma integral_iff : (∀ i, IsIntegral ℤ (x i)) ↔ ∀ w, FinitePlaceNormBound w x 0 := by
  simp only [FinitePlaceNormBound,Real.exp_zero,FinPlace.isIntegral_iff]
  exact forall_comm

lemma int (h : ∀ i, IsIntegral ℤ (x i)) : FinitePlaceNormBound w x 0 := integral_iff.mp h w

end FinitePlaceNormBound

lemma stencil [Finite X] (w : FinPlace K) (x : X → K) {r : FinPlace K → ℝ}
    (hr : ∀ᶠ u in cofinite, r u = 0) :
    ∃ c : K, ∀ u, FinitePlaceNormBound u ((if u = w then x else 0) - c • x) (r u) := by
  let D (u : FinPlace K) := max 1 (u.place.abvMax x)
  let R u := Real.exp (r u) / D u
  have pos u : 0 < D u := zero_lt_one.trans_le (le_max_left ..)
  have rp u : 0 < R u := div_pos (Real.exp_pos _) (pos _)
  have he : ∀ᶠ u in cofinite, 1 ≤ R u := by
    filter_upwards [hr,Place.eventually_iff_fin.mp
      (Place.eventually_abvMax_le_one (Set.finite_range x))] with u hu hu'
    unfold R D
    rw [hu,Real.exp_zero,max_eq_left hu',div_one]
  obtain ⟨c,hc,hc'⟩ := FinPlace.integral_cutoff (Set.finite_singleton w)
    (fun u _ => rp u) rp he
  have bound (u : FinPlace K) (t : K) (ht : u.abv t ≤ R u) : FinitePlaceNormBound u (-(t • x)) (r u) := by
    refine FinitePlaceNormBound.neg (fun i => ?_)
    rw [Pi.smul_apply,smul_eq_mul,map_mul]
    have hx := u.place.le_abvMax (Set.finite_range x) i
    exact (mul_le_mul_of_nonneg_left (hx.trans (le_max_right ..)) (u.abv.nonneg _)).trans
      ((le_div_iff₀ (pos _)).mp ht)
  refine ⟨c,fun u => ?_⟩
  split
  · next h => simpa [sub_smul] using bound u _ (hc u h).le
  · next h => simpa using bound u _ (hc' u h)

lemma glue [Finite X] [Nonempty X] (hL : L.supp ⊆ s)
    {x : X → K} (hx : ∀ i, IsIntegral ℤ (x i)) {b : S → ℝ} (hb : ∀ w, b w ≤ 0)
    {n : ℝ}
    (split : ∀ w, ∃ y, FinitePlaceNormBound w.val (x - y) (b w) ∧ cold v L y ≤ Real.exp n) :
    ∃ y, (∀ i, IsIntegral ℤ (y i)) ∧ (∀ w, FinitePlaceNormBound w.val (x - y) (b w)) ∧
      cold v L y ≤ Real.exp (n + v.overhead s * Real.log S.card) := by
  choose y hy cheap using split
  let r u := if h : u ∈ S then b ⟨u,h⟩ else 0
  have hr : ∀ᶠ u in cofinite, r u = 0 :=
    mem_cofinite.mpr (S.finite_toSet.subset fun u h =>
      by_contradiction fun hu => h (dite_eq_right hu))
  choose c hc using fun w => stencil w.val (y w) hr
  let z := ∑ w, c w • y w
  have bill u : FinitePlaceNormBound u (x-z) (r u) := by
    let t := ∑ w : S, if u = w.val then y w else 0
    have a := FinitePlaceNormBound.sum (fun w => hc w u)
    rw [Finset.sum_sub_distrib] at a
    have q : FinitePlaceNormBound u (x-t) (r u) := by
      unfold r
      split
      · next h =>
        have ht : t = y ⟨u,h⟩ := by
          unfold t
          rw [Finset.sum_eq_single_of_mem ⟨u,h⟩ (Finset.mem_univ _)
            (fun w _ ne => ite_eq_right (fun eq => ne (Subtype.ext eq.symm))), ite_eq_left rfl]
        rw [ht]; exact hy ⟨_,h⟩
      · next h =>
        rw [show t = 0 from Finset.sum_eq_zero (fun w _ =>
          ite_eq_right (by rintro rfl; exact h w.property)), sub_zero]
        exact .int hx
    simpa using q.add (show FinitePlaceNormBound u (t-z) (r u) from a)
  refine ⟨z, FinitePlaceNormBound.integral_iff.mpr (fun u => ?_),fun w =>
    (bill w).mono (by simp [r]),?_⟩
  · rw [← sub_sub_cancel x z]
    exact FinitePlaceNormBound.sub (.int hx) ((bill u).mono (by unfold r; split; exact hb _; exact le_rfl))
  · rw [← Fintype.card_coe]
    exact cold_merge hL (fun w => (cold_smul ..).trans (cheap w))

variable [Fintype X] [Nonempty X]

omit [NumberField K] in
lemma cold_pow {x : X → K} {m : ℝ} (hx : cold v L x = Real.exp m) (k : ℕ) :
    cold v (L.pow k) (tpow x k) = Real.exp (k*m) := by
  rw [Layout.pow,tpow,cold_prod,Real.exp_nat_mul]
  simp [hx]

variable [Gauge.ScalarCover.{0}]

lemma amplify [Fintype I] [Nonempty I] (hv : Seed v)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) {x : X → K} {a m : ℝ}
    (ha : ArchimedeanNormBound x a) (hx : cold v L x = Real.exp m)
    {c : ℝ} (hc : 0 ≤ c)
    {slope : S → ℝ} (hn : ∀ w, 0 ≤ slope w)
    (r : I → ℝ)
    (y : I → X → K) (hy : ∑ i, y i = x) (hi : ∀ i j, IsIntegral ℤ (y i j))
    (cheap : ∀ i, cold v L (y i) ≤
      Real.exp ((m - 1 - v.overhead s * Real.log (Fintype.card I)) + c*r i))
    {b : S → ℝ} (bill : ∀ i w, FinitePlaceNormBound w.val (y i) (b w - slope w * r i)) :
    0 ≤ a + weightedSum b := by
  let j := Real.log (Fintype.card I)
  let n := m - 1 - v.overhead s * j
  obtain ⟨d,hd⟩ : ∃ d, ∀ i, ArchimedeanNormBound (y i) d := by
    choose D h using fun i => arch_exists (y i)
    obtain ⟨i,maxi⟩ := Finite.exists_max D
    exact ⟨D i, fun j => (h j).mono (maxi j)⟩
  refine add_weightedSum_nonneg_of_splittings hv hs (show (0 : ℝ) < 1 from zero_lt_one) (d := j+d) fun k => ?_
  have hP := (L.supp_pow k).trans hL
  have size : Real.log (Fintype.card (Fin k → I)) = k*j := by
    simp [j, Real.log_pow]
  let R (f : Fin k → I) := ∑ l, r (f l)
  let z (f : Fin k → I) := tpi (fun l => y (f l))
  let cool f := if R f ≤ 0 then z f else 0
  let warm f := if R f ≤ 0 then 0 else z f
  have split : tpow x k - ∑ f, cool f = ∑ f, warm f := by
    rw [sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
    calc
      _ = ∑ f, z f := by
        rw [← hy]
        ext; simp [z,Fintype.prod_sum]
      _ = _ := Finset.sum_congr rfl fun f _ => by unfold warm cool; split <;> simp
  refine ⟨_, inferInstance, inferInstance, L.pow k, tpow x k, ∑ f, cool f, k*m,
    hP, cold_pow hx k, ha.pow k, ?_, ?_, ?_, ?_⟩
  · refine (cold_merge hP (a := k*n) (fun f => ?_)).trans (le_of_eq ?_)
    · unfold cool
      split
      · next h =>
        unfold z
        rw [Layout.pow,cold_prod]
        refine (Finset.prod_le_prod₀ (fun _ _ => cold_nn ..)
          (fun l _ => cheap (f l))).trans ?_
        rw [← Real.exp_sum,Real.exp_le_exp,Finset.sum_add_distrib,← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact add_le_of_nonpos_right (a := k*n) (mul_nonpos_of_nonneg_of_nonpos hc h)
      · rw [cold_zero]; positivity
    · rw [size]; congr 1; dsimp only [n]; ring
  · rw [mul_add, ← size]
    refine ArchimedeanNormBound.sum (fun f => ?_)
    unfold cool
    split
    · simpa using ArchimedeanNormBound.prod (fun l => hd (f l))
    · exact arch_zero _
  · rw [split]
    intro g
    rw [Finset.sum_apply]
    refine IsIntegral.sum _ (fun f _ => ?_)
    unfold warm
    split
    · exact isIntegral_zero
    · exact IsIntegral.prod _ (fun _ _ => hi _ _)
  · rw [split]
    refine fun w => FinitePlaceNormBound.sum fun f => ?_
    unfold warm
    split
    · exact .zero
    · next h =>
      refine (FinitePlaceNormBound.prod (fun l => bill (f l) w)).mono ?_
      rw [Finset.sum_sub_distrib,← Finset.mul_sum]
      simpa using sub_le_self (k*b w) (mul_nonneg (hn w) (not_le.mp h).le)

def AdmitsTensorPowerSplitting (v : Profile) (L : Layout Plane X) (x : X → K)
    (w : FinPlace K) (rate δ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ y, FinitePlaceNormBound w (tpow x n - y) (n * rate) ∧
    cold v (L.pow n) y ≤ Real.exp (n * (frost v L x - δ))

theorem add_weightedSum_nonneg_of_tensorPowerSplitting (hv : Seed v) (L : Layout Plane X) (x : X → K) (hx : NonzeroIntegral x)
    {a : ℝ} (ha : ArchimedeanNormBound x a) {b : S → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (split : ∀ w, AdmitsTensorPowerSplitting v L x w.val (b w) δ) :
    0 ≤ a + weightedSum b := by
  have st n : NonzeroIntegral (tpow x n) := sturdy_prod (fun _ => hx)
  wlog neg : ∀ w, b w ≤ 0 generalizing b
  · refine le_trans (this (b := fun w => min (b w) 0) ?_ (fun _ => min_le_right ..))
      (add_le_add le_rfl (weightedSum_mono (fun _ => min_le_left ..)))
    intro w
    rcases le_total (b w) 0 with h | h
    · rw [min_eq_left h]; exact split w
    rw [min_eq_right h]
    refine Eventually.of_forall (fun n => ⟨0, ?_, ?_⟩)
    · rw [sub_zero,mul_zero]; exact .int (st n).int
    · rw [cold_zero]; positivity
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := by simp [s]
  let W := v.overhead s * Real.log 2
  let E := v.overhead s * Real.log S.card
  suffices H : ∀ α : ℝ, 0 < α → 0 ≤ a + (1-α)*weightedSum b by
    have cont : Continuous (fun α : ℝ => a + (1-α)*weightedSum b) := by fun_prop
    simpa using ge_of_tendsto
      (cont.continuousWithinAt (x := 0) (s := Set.Ioi 0))
      (eventually_nhdsWithin_of_forall H)
  intro α hα
  obtain ⟨c,hc⟩ := exists_gt (max 0 ((W + 1 + W) / α))
  rw [max_lt_iff, div_lt_iff₀ hα] at hc
  obtain ⟨n,hn,large,localSplits⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_natCast_atTop_atTop.atTop_mul_const hδ).eventually
      (eventually_gt_atTop (E + max 0 (1 + W - c*(α-1))))).and
      (eventually_all.mpr split))).exists
  rw [add_comm, ← lt_sub_iff_add_lt, max_lt_iff] at large
  have hP := (L.supp_pow n).trans hL
  obtain ⟨y,yi,hbill,cheap⟩ := glue hP (st n).int
    (fun w => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (neg w))
    localSplits
  let m := frost v L x
  have hp : cold v (L.pow n) (tpow x n) = Real.exp (n*m) :=
    cold_pow (exp_frost v L hx.ne).symm n
  change _ ≤ Real.exp (n*(m-δ) + E) at cheap
  have sz : cold v (L.pow n) (tpow x n - y) ≤ Real.exp (n*m + W) := by
    rw [sub_eq_add_neg]
    refine cold_plus hP hp.le ((cold_neg ..).trans (cheap.trans (Real.exp_le_exp.mpr ?_)))
    linarith only [large.1]
  suffices h : 0 ≤ n*a + weightedSum (fun w => (n*(1-α))*b w) by
    rw [weightedSum_mul, mul_assoc, ← mul_add] at h
    exact nonneg_of_mul_nonneg_right h (by positivity)
  refine amplify hv hs hP (ha.pow n) hp hc.1.le
    (slope := fun w => -(n*b w)) (fun w => neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (neg w)))
    (fun i : Bool => cond i α (α-1))
    (fun i => cond i (tpow x n - y) y) (by simp) ?_ ?_ ?_
  · rintro (_|_) i
    · exact yi i
    · exact ((st n).int _).sub (yi _)
  · simp only [Fintype.card_bool,Nat.cast_ofNat]
    change ∀ _, _ ≤ Real.exp (n*m - 1 - W + _)
    rintro (_|_)
    · exact cheap.trans (Real.exp_le_exp.mpr (by
        simp only [Bool.cond_false]
        linarith only [large.2]))
    · exact sz.trans (Real.exp_le_exp.mpr (by
        simp only [Bool.cond_true]
        linarith only [hc.2]))
  · rintro (_|_) w
    · exact (FinitePlaceNormBound.int yi).mono (le_of_eq (by simp only [Bool.cond_false]; ring))
    · exact (hbill w).mono (le_of_eq (by simp only [Bool.cond_true]; ring))

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end
end
