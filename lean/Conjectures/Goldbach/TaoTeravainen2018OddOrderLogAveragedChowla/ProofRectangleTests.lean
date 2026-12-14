import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofDilationComparison
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofDyadicEntropy
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

section

namespace OddLogChowla

open Finset Filter
open scoped Topology

noncomputable section

def integerMean (L : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ n ∈ Icc 1 L, f n)/(L:ℝ)
  map_add' f g := by simp only [Pi.add_apply, sum_add_distrib, add_div]
  map_smul' c f := by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc]

theorem integerMean_mono (L : ℕ) {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) :
    integerMean L f ≤ integerMean L g :=
  div_le_div_of_nonneg_right (sum_le_sum fun n _ => h n) (Nat.cast_nonneg _)

theorem integerMean_const {L : ℕ} (hL : 0 < L) (c : ℝ) : integerMean L (fun _ => c) = c := by
  change (∑ _n ∈ Icc 1 L, c)/(L:ℝ) = c
  simp [Nat.card_Icc, hL.ne']

theorem integerSquareMean_sub_le (f g : ℕ → ℝ) (L : ℕ) :
    integerSquareMean (fun n => f n-g n) L ≤ 2*integerSquareMean f L+2*integerSquareMean g L := by
  let x (n : ℕ) := (f n)^2
  let y (n : ℕ) := (g n)^2
  have he : integerMean L ((2:ℝ) • x + (2:ℝ) • y) = 2*integerSquareMean f L+2*integerSquareMean g L := by
    rw [map_add, map_smul, map_smul]
    rfl
  apply (integerMean_mono L (g := (2:ℝ) • x + (2:ℝ) • y) ?_).trans_eq he
  intro n
  change (f n-g n)^2 ≤ 2*(f n)^2 + 2*(g n)^2
  nlinarith only [sq_nonneg (f n+g n)]

def primeDilationMean (g : ℕ → ℝ) (a : ℕ) (Q : Finset Nat.Primes) (n : ℕ) : ℝ :=
  (∑ q ∈ Q, g ((a*(q:ℕ))*n))/(Q.card:ℝ)

theorem dilationDifference_eq_sub (g : ℕ → ℝ) (p : Nat.Primes) (Q : Finset Nat.Primes) :
    dilationDifference g p Q = fun n => primeDilationMean g 1 Q n - primeDilationMean g p Q n := by
  funext n
  simp only [dilationDifference, primeDilationMean, Nat.one_mul, sum_sub_distrib, sub_div]

private theorem mean_square_expansion {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ) (L : ℕ) :
    integerSquareMean (fun n => (∑ i ∈ S, f i n)/(S.card:ℝ)) L =
      (∑ i ∈ S, ∑ j ∈ S, integerMean L (fun n => f i n * f j n))/(S.card:ℝ)^2 := by
  have hid : (fun n => ((∑ i ∈ S, f i n)/(S.card:ℝ))^2) =
      ((S.card:ℝ)^2)⁻¹ • ∑ i ∈ S, ∑ j ∈ S, (fun n => f i n*f j n) := by
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, div_pow]
    have hprod : (∑ i ∈ S, f i n)^2 = ∑ i ∈ S, ∑ j ∈ S, f i n*f j n := by
      rw [sq, sum_mul]
      simp only [mul_sum]
    rw [hprod, div_eq_inv_mul]
  change integerMean L _ = _
  rw [hid, map_smul]
  simp only [map_sum, smul_eq_mul, div_eq_inv_mul]

/-- Vanishing integer correlations for two different, positive dilation factors. -/
def DilationOrthogonal (g : ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a ≠ b →
    Tendsto (fun L => integerMean L (fun n => g (a*n)*g (b*n))) atTop (𝓝 0)

/-- Off-diagonal correlations disappear once the finite set of factors has
been fixed. The diagonal costs at most B² divided by the family size. -/
theorem DilationOrthogonal.mean_small {g : ℕ → ℝ} (hg : DilationOrthogonal g) (B : ℝ)
    (hB : ∀ n, |g n| ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : ℕ, 0 < J ∧ ∀ a : ℕ, 0 < a → ∀ Q : Finset Nat.Primes, J ≤ Q.card →
      ∀ᶠ L : ℕ in atTop, integerSquareMean (primeDilationMean g a Q) L ≤ δ := by
  obtain ⟨j,hj⟩ := exists_nat_gt (B^2/(δ/2))
  refine ⟨max 1 j, by omega, ?_⟩
  intro a ha Q hQ
  let x (q : Nat.Primes) (n : ℕ) := g ((a*(q:ℕ))*n)
  have hpair : ∀ᶠ L : ℕ in atTop, ∀ q ∈ Q, ∀ r ∈ Q, q ≠ r →
      integerMean L (fun n => x q n*x r n) ≤ δ/2 := by
    refine (eventually_all_finset Q).mpr (fun q _ => (eventually_all_finset Q).mpr (fun r _ => ?_))
    by_cases he : q = r
    · exact Eventually.of_forall (fun _ hr => (hr he).elim)
    · have hne : a*(q:ℕ) ≠ a*(r:ℕ) := fun h => he (Subtype.ext (Nat.eq_of_mul_eq_mul_left ha h))
      exact ((hg _ _ (Nat.mul_pos ha q.property.pos) (Nat.mul_pos ha r.property.pos) hne).eventually_le_const
        (show 0 < δ/2 by positivity)).mono fun L hL _ => hL
  filter_upwards [hpair, eventually_ge_atTop 1] with L hl hL
  have hentry (q r : Nat.Primes) (hq : q ∈ Q) (hr : r ∈ Q) :
      integerMean L (fun n => x q n*x r n) ≤ (if q=r then B^2 else 0)+δ/2 := by
    by_cases he : q = r
    · subst r
      have h := integerMean_mono L (f := fun n => x q n*x q n) (g := fun _ => B^2) (fun n => by
        simpa only [sq_abs, ← sq] using pow_le_pow_left₀ (abs_nonneg _) (hB ((a*(q:ℕ))*n)) 2)
      rw [integerMean_const hL] at h
      simpa using h.trans (le_add_of_nonneg_right (by positivity : 0 ≤ δ/2))
    · simpa [he] using hl q hq r hr he
  have hsum : (∑ q ∈ Q, ∑ r ∈ Q, integerMean L (fun n => x q n*x r n)) ≤
      (Q.card:ℝ)*(B^2+(Q.card:ℝ)*(δ/2)) := by
    calc
      _ ≤ ∑ q ∈ Q, ∑ r ∈ Q, ((if q=r then B^2 else 0)+δ/2) :=
        sum_le_sum fun q hq => sum_le_sum fun r hr => hentry q r hq hr
      _ = _ := by simp [sum_add_distrib,mul_add]
  have hcard : (0:ℝ) < Q.card := by exact_mod_cast (show 0 < Q.card by omega)
  have hj' : B^2 ≤ (Q.card:ℝ)*(δ/2) :=
    ((div_lt_iff₀ (show 0 < δ/2 by positivity)).mp hj).le.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show j ≤ Q.card by omega)) (by positivity))
  change integerSquareMean (fun n => (∑ q ∈ Q, x q n)/(Q.card:ℝ)) L ≤ δ
  rw [mean_square_expansion, div_le_iff₀ (sq_pos_of_pos hcard)]
  apply hsum.trans
  nlinarith only [mul_le_mul_of_nonneg_left hj' hcard.le]

theorem DilationOrthogonal.integer_cancellation {g : ℕ → ℝ} (hg : DilationOrthogonal g)
    (B : ℝ) (hB : ∀ n, |g n| ≤ B) : IntegerDilationCancellation g := by
  intro δ hδ
  obtain ⟨J,_,hj⟩ := hg.mean_small B hB (show 0 < δ/4 by positivity)
  refine ⟨1,by decide,J,?_⟩
  intro p _ Q hQ
  filter_upwards [hj 1 (by decide) Q hQ, hj p p.property.pos Q hQ] with L h1 hp
  rw [dilationDifference_eq_sub]
  apply (integerSquareMean_sub_le _ _ L).trans
  linarith only [h1,hp]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Finset Filter
open scoped Topology

noncomputable section

theorem integerSquareMean_nonneg (f : ℕ → ℝ) (L : ℕ) : 0 ≤ integerSquareMean f L :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem integerSquareMean_add_le (f g : ℕ → ℝ) (L : ℕ) :
    integerSquareMean (f+g) L ≤ 2*integerSquareMean f L+2*integerSquareMean g L := by
  simpa only [integerSquareMean, Pi.add_apply, sub_neg_eq_add, neg_sq] using
    integerSquareMean_sub_le f (fun n => -g n) L

/-- A sequence negligible in the square Cesàro mean. -/
def IntegerMeanNull (f : ℕ → ℝ) : Prop :=
  Tendsto (integerSquareMean f) atTop (𝓝 0)

theorem IntegerMeanNull.add {f g : ℕ → ℝ} (hf : IntegerMeanNull f) (hg : IntegerMeanNull g) :
    IntegerMeanNull (f+g) := by
  apply squeeze_zero (integerSquareMean_nonneg _) (integerSquareMean_add_le _ _)
  simpa using (hf.const_mul 2).add (hg.const_mul 2)

theorem IntegerMeanNull.sub {f g : ℕ → ℝ} (hf : IntegerMeanNull f) (hg : IntegerMeanNull g) :
    IntegerMeanNull (fun n => f n - g n) := by
  apply squeeze_zero (integerSquareMean_nonneg _) (integerSquareMean_sub_le _ _)
  simpa using (hf.const_mul 2).add (hg.const_mul 2)

theorem IntegerMeanNull.const_mul {f : ℕ → ℝ} (hf : IntegerMeanNull f) (r : ℝ) :
    IntegerMeanNull (fun n => r*f n) := by
  change Tendsto (fun L => integerSquareMean (fun n => r*f n) L) atTop (𝓝 0)
  have he (L : ℕ) : integerSquareMean (fun n => r*f n) L = r^2 * integerSquareMean f L := by
    simp only [integerSquareMean,mul_pow,← mul_sum,mul_div_assoc]
  simp_rw [he]
  simpa using Filter.Tendsto.const_mul (r^2) (show Tendsto (integerSquareMean f) atTop (𝓝 0) from hf)

theorem integerSquareMean_dilate_le (f : ℕ → ℝ) {a : ℕ} (ha : 0 < a) (L : ℕ) :
    integerSquareMean (fun n => f (a*n)) L ≤ (a:ℝ)*integerSquareMean f (a*L) := by
  have hs : (∑ n ∈ Icc 1 L, (f (a*n))^2) ≤ ∑ m ∈ Icc 1 (a*L), (f m)^2 := by
    apply sum_le_sum_of_injOn (fun n => a*n) (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left ha he)
    · intro n hn
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
      have hp := mem_Icc.mp hm
      exact mem_Icc.mpr ⟨Nat.mul_pos ha hp.1,Nat.mul_le_mul_left _ hp.2⟩
    · exact fun _ _ => le_rfl
    · exact fun _ _ _ => sq_nonneg _
  calc
    _ ≤ (∑ m ∈ Icc 1 (a*L), (f m)^2)/(L:ℝ) := div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)
    _ = _ := by
      unfold integerSquareMean
      have hn : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
      push_cast
      field_simp

theorem IntegerMeanNull.dilate {f : ℕ → ℝ} (hf : IntegerMeanNull f) {a : ℕ} (ha : 0 < a) :
    IntegerMeanNull (fun n => f (a*n)) := by
  have hlim : Tendsto (fun L : ℕ => a*L) atTop atTop :=
    tendsto_atTop_mono (fun L => by change L ≤ a*L; nlinarith) tendsto_id
  apply squeeze_zero (integerSquareMean_nonneg _) (integerSquareMean_dilate_le f ha)
  simpa using (hf.comp hlim).const_mul (a:ℝ)

theorem integerMeanNull_zero : IntegerMeanNull 0 := by
  change Tendsto (fun L => integerSquareMean 0 L) atTop (𝓝 0)
  simp [integerSquareMean]

theorem integerMeanNull_sum {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ S, IntegerMeanNull (f i)) : IntegerMeanNull (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using integerMeanNull_zero
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (hf _ (mem_insert_self ..)).add (ih (fun j hj => hf _ (mem_insert_of_mem hj)))

theorem IntegerMeanNull.integer_cancellation {f : ℕ → ℝ} (hf : IntegerMeanNull f) :
    IntegerDilationCancellation f := by
  intro δ hδ
  refine ⟨1,by decide,0,?_⟩
  intro p _ Q _
  have hsum (a : ℕ) (ha : 0<a) : IntegerMeanNull (primeDilationMean f a Q) := by
    let x (q : Nat.Primes) (n : ℕ) := f ((a*(q:ℕ))*n)
    have hs := integerMeanNull_sum Q x (fun q _ => hf.dilate (Nat.mul_pos ha q.property.pos))
    have he : primeDilationMean f a Q = fun n => (Q.card:ℝ)⁻¹ * (∑ q ∈ Q, x q) n := by
      funext n
      simp only [primeDilationMean,Finset.sum_apply,div_eq_inv_mul,x]
    rw [he]
    exact hs.const_mul _
  rw [dilationDifference_eq_sub]
  exact ((hsum 1 (by decide)).sub (hsum p p.property.pos)).eventually_le_const hδ

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Finset Filter
open scoped Topology

noncomputable section

theorem integerMeanNull_of_windowMean {v : ℕ → ℝ}
    (hv : Tendsto (fun N => windowMean N (fun n => (v n)^2)) atTop (𝓝 0)) : IntegerMeanNull v := by
  have h : Tendsto (fun N => 2*windowMean (N+1) (fun n => (v n)^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (hv.comp (tendsto_add_atTop_nat 1)).const_mul 2
  apply squeeze_zero (integerSquareMean_nonneg v) _ h
  intro N
  by_cases hN : N = 0
  · simp [hN,integerSquareMean,windowMean,sq_nonneg]
  have hNr : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hs : ∑ n ∈ Icc 1 N, (v n)^2 ≤ ∑ n ∈ range (N+1), (v n)^2 :=
    sum_le_sum_of_subset_of_nonneg (fun _ hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2))
      (fun _ _ _ => sq_nonneg _)
  rw [windowMean_real,integerSquareMean]
  apply (div_le_div_of_nonneg_right hs hNr.le).trans
  rw [Nat.cast_add,Nat.cast_one,←mul_div_assoc]
  rw [div_le_div_iff₀ hNr (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sum_nonneg (s := range (N+1)) (fun n _ => sq_nonneg (v n)))]

structure UnitObservation (X : Type*) [MeasurableSpace X] where
  val : X → ℝ
  measurable : Measurable val
  unit : ∀ x, |val x| ≤ 1

instance {X : Type*} [MeasurableSpace X] : CoeFun (UnitObservation X) (fun _ => X → ℝ) := ⟨UnitObservation.val⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def UnitObservation.halfDiff (f g : UnitObservation X) : UnitObservation X where
  val x := (f x-g x)/2
  measurable := (f.measurable.sub g.measurable).div_const _
  unit x := by
    have hv := (abs_sub (f x) (g x)).trans (add_le_add (f.unit x) (g.unit x))
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith

private theorem integrable_product (T : StationaryIntAction X μ) (a b c : ℤ) (n : ℕ)
    (f g h : UnitObservation X) :
    Integrable (fun x => f (T.shift (a*n) x)*(g (T.shift (b*n) x)*h (T.shift (c*n) x))) μ := by
  apply (boundedReal_memLp_two _ _).integrable (by norm_num : (1:ENNReal) ≤ 2)
  · exact ((f.measurable.comp (T.preserves _).measurable).mul
      ((g.measurable.comp (T.preserves _).measurable).mul (h.measurable.comp (T.preserves _).measurable))).aestronglyMeasurable
  · intro x
    have hgh := mul_le_mul (g.unit (T.shift (b*n) x)) (h.unit (T.shift (c*n) x))
      (abs_nonneg _) zero_le_one
    simpa only [abs_mul,one_mul] using mul_le_mul (f.unit (T.shift (a*n) x)) hgh
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one

omit [IsProbabilityMeasure μ] in
private theorem swap_first (T : StationaryIntAction X μ) (a b c : ℤ) (f g h : UnitObservation X) :
    threeOrbitCorrelation T a b c f g h = threeOrbitCorrelation T b a c g f h := by
  funext n
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp; ring)

omit [IsProbabilityMeasure μ] in
private theorem swap_last (T : StationaryIntAction X μ) (a b c : ℤ) (f g h : UnitObservation X) :
    threeOrbitCorrelation T a b c f g h = threeOrbitCorrelation T a c b f h g := by
  funext n
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp; ring)

/-- Each of the three observations can be replaced independently when its
normalized residual has zero third Host–Kra power. The entire discrepancy is
null for the positive-integer square means used in the prime-dilation step. -/
theorem threeOrbitCorrelation_replacement (T : StationaryIntAction X μ)
    (a b c : ℤ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f g h F G H : UnitObservation X)
    (hf : realHostKraPower T 3 (f.halfDiff F) = 0)
    (hg : realHostKraPower T 3 (g.halfDiff G) = 0)
    (hh : realHostKraPower T 3 (h.halfDiff H) = 0) :
    IntegerMeanNull (fun n => threeOrbitCorrelation T a b c f g h n-threeOrbitCorrelation T a b c F G H n) := by
  let C := threeOrbitCorrelation T a b c
  have mid (a b c : ℤ) (hba : b ≠ a) (hbc : b ≠ c) (u v w : UnitObservation X)
      (hz : realHostKraPower T 3 v = 0) : IntegerMeanNull (threeOrbitCorrelation T a b c u v w) :=
    integerMeanNull_of_windowMean (threeOrbitCorrelation_null_middle T a b c hba hbc u.measurable v.measurable
      w.measurable u.unit v.unit w.unit hz)
  have hl : IntegerMeanNull (C (f.halfDiff F) g h) := by
    rw [show C (f.halfDiff F) g h = _ from swap_first T a b c (f.halfDiff F) g h]
    exact mid _ _ _ hab hac _ _ _ hf
  have hr : IntegerMeanNull (C F G (h.halfDiff H)) := by
    rw [show C F G (h.halfDiff H) = _ from swap_last T a b c F G (h.halfDiff H)]
    exact mid _ _ _ hac.symm hbc.symm _ _ _ hh
  have hm := mid a b c hab.symm hbc F (g.halfDiff G) h hg
  have he (n : ℕ) : C f g h n-C F G H n =
      2*(C (f.halfDiff F) g h n+C F (g.halfDiff G) h n+C F G (h.halfDiff H) n) := by
    let z (u v w : UnitObservation X) (x : X) := u (T.shift (a*n) x)*(v (T.shift (b*n) x)*w (T.shift (c*n) x))
    let A := z (f.halfDiff F) g h
    let B := z F (g.halfDiff G) h
    let D := z F G (h.halfDiff H)
    have hi (u v w) : Integrable (z u v w) μ := integrable_product T a b c n u v w
    have hA : Integrable A μ := hi ..
    have hB : Integrable B μ := hi ..
    have hD : Integrable D μ := hi ..
    have hAB : Integrable (fun x => A x+B x) μ := hA.add hB
    calc
      _ = ∫ x, z f g h x-z F G H x ∂μ := (integral_sub (hi ..) (hi ..)).symm
      _ = ∫ x, 2*(A x+B x+D x) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by dsimp [A,B,D,z,UnitObservation.halfDiff]; ring
      _ = _ := by rw [integral_const_mul,integral_add hAB hD,integral_add hA hB]; rfl
  change IntegerMeanNull (fun n => C f g h n-C F G H n)
  simp only [he]
  exact ((hl.add hm).add hr).const_mul 2

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem UnitObservation.integrable (f : UnitObservation X) : Integrable f μ :=
  (boundedReal_memLp_two f.measurable.aestronglyMeasurable f.unit).integrable (by norm_num : (1 : ENNReal) ≤ 2)

def orbitTripleValue (T : StationaryIntAction X μ) (a b c : ℤ) (f g h : UnitObservation X)
    (x : X) (n : ℕ) : ℝ := f (T.shift (a*n) x)*(g (T.shift (b*n) x)*h (T.shift (c*n) x))

omit [IsProbabilityMeasure μ] in
theorem orbitTripleValue_measurable (T : StationaryIntAction X μ) (a b c : ℤ)
    (f g h : UnitObservation X) (n : ℕ) : Measurable (fun x => orbitTripleValue T a b c f g h x n) :=
  (f.measurable.comp (T.preserves _).measurable).mul ((g.measurable.comp (T.preserves _).measurable).mul
    (h.measurable.comp (T.preserves _).measurable))

omit [IsProbabilityMeasure μ] in
theorem orbitTripleValue_unit (T : StationaryIntAction X μ) (a b c : ℤ)
    (f g h : UnitObservation X) (x : X) (n : ℕ) : |orbitTripleValue T a b c f g h x n| ≤ 1 := by
  have hgh := mul_le_mul (g.unit (T.shift (b*n) x)) (h.unit (T.shift (c*n) x)) (abs_nonneg _) zero_le_one
  simpa only [orbitTripleValue,abs_mul,one_mul] using mul_le_mul (f.unit (T.shift (a*n) x)) hgh
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one

private theorem product_difference_le {f g h F G H : ℝ}
    (hg : |g| ≤ 1) (hh : |h| ≤ 1) (hF : |F| ≤ 1) (hG : |G| ≤ 1) :
    |f*(g*h)-F*(G*H)| ≤ |f-F|+|g-G|+|h-H| := by
  have hpair : |g| * |h| ≤ 1 := by simpa using mul_le_mul hg hh (abs_nonneg _) zero_le_one
  have hpair' : |F| * |G| ≤ 1 := by simpa using mul_le_mul hF hG (abs_nonneg _) zero_le_one
  rw [show f*(g*h)-F*(G*H) = (f-F)*(g*h)+F*((g-G)*h)+(F*G)*(h-H) by ring]
  apply (abs_add_le ..).trans
  apply add_le_add ((abs_add_le ..).trans ?_) ?_
  · simp only [abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hpair)
      ((mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hF).trans
        (mul_le_of_le_one_right (abs_nonneg _) hh))
  · simp only [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hpair'

set_option maxHeartbeats 800000 in
/-- Approximation in L¹ of each bounded observable on a stationary probability
system controls the correlation uniformly over all times and slopes. -/
theorem threeOrbitCorrelation_L1_bound (T : StationaryIntAction X μ) (a b c : ℤ)
    (f g h F G H : UnitObservation X) (n : ℕ) :
    |threeOrbitCorrelation T a b c f g h n-threeOrbitCorrelation T a b c F G H n| ≤
      (∫ x, |f x-F x| ∂μ)+(∫ x, |g x-G x| ∂μ)+(∫ x, |h x-H x| ∂μ) := by
  let C (u v w : UnitObservation X) (x : X) := orbitTripleValue T a b c u v w x n
  have hi (u v w) : Integrable (C u v w) μ :=
    (boundedReal_memLp_two (orbitTripleValue_measurable T a b c u v w n).aestronglyMeasurable
      (fun x => orbitTripleValue_unit T a b c u v w x n)).integrable (by norm_num : (1:ENNReal) ≤ 2)
  let D (u v : UnitObservation X) (k : ℤ) (x : X) := |u (T.shift k x)-v (T.shift k x)|
  have hD (u v k) : Integrable (D u v k) μ :=
    (T.preserves k).integrable_comp_of_integrable ((u.integrable (μ := μ)).sub v.integrable).abs
  have hI (u v k) : (∫ x, D u v k x ∂μ) = ∫ x, |u x-v x| ∂μ :=
    T.integral_shift k _ (u.measurable.sub v.measurable).abs
  have hfg := (hi f g h).sub (hi F G H)
  have hsum : Integrable (fun x => D f F (a*n) x+D g G (b*n) x) μ := (hD ..).add (hD ..)
  change |(∫ x, C f g h x ∂μ)-(∫ x, C F G H x ∂μ)| ≤ _
  rw [←integral_sub (hi ..) (hi ..)]
  calc
    _ ≤ ∫ x, |C f g h x-C F G H x| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => C f g h x-C F G H x) (μ := μ)
    _ ≤ ∫ x, D f F (a*n) x+D g G (b*n) x+D h H (c*n) x ∂μ :=
      integral_mono hfg.abs (hsum.add (hD ..)) (fun x => product_difference_le (g.unit _) (h.unit _) (F.unit _) (G.unit _))
    _ = _ := by rw [integral_add hsum (hD ..),integral_add (hD ..) (hD ..),hI,hI,hI]

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Filter
open scoped Topology

noncomputable section

universe u

variable {X : Type u} [MeasurableSpace X] {μ : Measure X}

theorem UnitObservation.ext {f g : UnitObservation X} (h : ∀ x, f x = g x) : f = g := by
  cases f with | mk f hf hf' =>
    cases g with | mk g hg hg' =>
      have he : f = g := funext h
      subst g
      rfl

def UnitObservation.squareTensor (f : UnitObservation X) : UnitObservation (X × X) where
  val z := f z.1 * f z.2
  measurable := (f.measurable.comp measurable_fst).mul (f.measurable.comp measurable_snd)
  unit z := by simpa only [abs_mul,one_mul] using mul_le_mul (f.unit z.1) (f.unit z.2) (abs_nonneg _) zero_le_one

def UnitObservation.lag (f : UnitObservation X) (T : StationaryIntAction X μ) (p : ℕ) : UnitObservation X where
  val := lagDerivative T p f
  measurable := lagDerivative_measurable T p f.measurable
  unit := lagDerivative_unit T p f.unit

/-- The Host–Kra cube moment, formed by successive relative squares over the invariant fields
of their diagonal actions. The zeroth moment is the ordinary integral. -/
def cubeMoment (d : ℕ) {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (T : StationaryIntAction X μ) (f : UnitObservation X) : ℝ :=
  match d with
  | 0 => ∫ x, f x ∂μ
  | k+1 => cubeMoment k T.cubeStep f.squareTensor

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

theorem cubeMoment_one (T : StationaryIntAction X μ) (f : UnitObservation X) :
    cubeMoment 1 T f = invariantPower T f := by
  have hf := boundedReal_memLp_two (μ := μ) f.measurable.aestronglyMeasurable f.unit
  rw [invariantPower_eq_condExp_sq T hf]
  simpa only [cubeMoment,UnitObservation.squareTensor,sq] using
    integral_relativeSquare_mul μ (MeasurableSpace.invariants_le (T.shift 1)) f.integrable f.integrable
      (f.squareTensor.integrable (μ := relativeSquare μ (MeasurableSpace.invariants_le (T.shift 1))))

private theorem lag_squareTensor (T : StationaryIntAction X μ) (f : UnitObservation X) (p : ℕ) :
    (f.lag T p).squareTensor = f.squareTensor.lag T.cubeStep p := by
  apply UnitObservation.ext
  intro z
  change (f z.1 * f (T.shift p z.1)) * (f z.2 * f (T.shift p z.2)) =
    (f z.1 * f z.2) * (f (T.shift p z.1) * f (T.shift p z.2))
  ring

/-- The recursive derivative average is a true limit for every dimension, including on
nonergodic probability systems. Only the Hilbert mean ergodic theorem is used at the base. -/
theorem tendsto_cubeMoment_derivative (d : ℕ) (T : StationaryIntAction X μ) (f : UnitObservation X) :
    Tendsto (fun K => windowMean K (fun p => cubeMoment d T (f.lag T p))) atTop (𝓝 (cubeMoment (d+1) T f)) := by
  induction d generalizing X with
  | zero =>
    rw [cubeMoment_one]
    have hf := boundedReal_memLp_two (μ := μ) f.measurable.aestronglyMeasurable f.unit
    simpa only [cubeMoment,UnitObservation.lag,lagDerivative,invariantPower,dite_eq_left hf] using
      tendsto_autocorrelation_projection T hf
  | succ d ih =>
    change Tendsto (fun K => windowMean K (fun p => cubeMoment d T.cubeStep (f.lag T p).squareTensor)) _
      (𝓝 (cubeMoment (d+1) T.cubeStep f.squareTensor))
    simp_rw [lag_squareTensor]
    exact ih T.cubeStep f.squareTensor

/-- The earlier recursively defined dynamical powers are exactly the moments of the genuine
cube probability measures, in every positive dimension. -/
theorem realHostKraPower_eq_cubeMoment (d : ℕ) (T : StationaryIntAction X μ) (f : UnitObservation X) :
    realHostKraPower T (d+1) f = cubeMoment (d+1) T f := by
  induction d generalizing f with
  | zero => exact (cubeMoment_one T f).symm
  | succ d ih =>
    change limsup (fun K => windowMean K (fun p => realHostKraPower T (d+1) (f.lag T p))) atTop = _
    simp_rw [ih]
    exact (tendsto_cubeMoment_derivative (d+1) T f).limsup_eq

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter
open scoped MeasureTheory ProbabilityTheory

noncomputable section

variable {X Ω : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [MeasurableSpace Ω]

def UnitObservation.mul (f g : UnitObservation X) : UnitObservation X where
  val x := f x*g x
  measurable := f.measurable.mul g.measurable
  unit x := by simpa only [abs_mul,one_mul] using mul_le_mul (f.unit x) (g.unit x) (abs_nonneg _) zero_le_one

def UnitObservation.pullback (f : UnitObservation X) (p : Ω → X) (hp : Measurable p) : UnitObservation Ω where
  val := f ∘ p
  measurable := f.measurable.comp hp
  unit x := f.unit (p x)

private theorem abs_unitIntegral (μ : Measure X) [IsProbabilityMeasure μ] (f : UnitObservation X) :
    |∫ x, f x ∂μ| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f.val)
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (f.unit x))
  simpa only [Real.norm_eq_abs,show μ.real Set.univ = 1 by simp [Measure.real],mul_one] using h

/-- A version of conditional expectation bounded by one everywhere, even on exceptional fibers. -/
def UnitObservation.conditioned [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hm : m ≤ mX) (f : UnitObservation X) : UnitObservation X where
  val x := ∫ y, f y ∂condExpKernel μ m x
  measurable := (f.measurable.stronglyMeasurable.integral_condExpKernel.measurable).mono hm le_rfl
  unit _ := abs_unitIntegral _ f

theorem integral_conditioned_halfDiff_mul [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hm : m ≤ mX) (f g : UnitObservation X) (hg : Measurable[m] g.val) :
    (∫ x, f.halfDiff (f.conditioned μ hm) x * g x ∂μ) = 0 := by
  let F := f.conditioned μ hm
  let u := f.mul g
  let v := F.mul g
  have he : (∫ x, u x ∂μ) = ∫ x, v x ∂μ := by
    rw [← integral_condExp hm (f := u.val)]
    apply integral_congr_ae
    have h := condExp_mul_of_stronglyMeasurable_right hg.stronglyMeasurable
      (show Integrable (f.val * g.val) μ from u.integrable) f.integrable
    filter_upwards [h,condExp_ae_eq_integral_condExpKernel hm f.integrable] with x hx hx'
    change μ[(f.val * g.val)|m] x = (F x * g x)
    simpa only [Pi.mul_apply,hx',F,UnitObservation.conditioned] using hx
  have valEq (x : X) : f.halfDiff F x * g x = (2:ℝ)⁻¹ * (u x-v x) := by
    change (f x-F x)/2*g x = _ * (f x*g x-F x*g x)
    ring
  calc
    _ = ∫ x, (2:ℝ)⁻¹*(u x-v x) ∂μ := integral_congr_ae (ae_of_all _ valEq)
    _ = 0 := by rw [integral_const_mul,integral_sub u.integrable v.integrable,he,sub_self,mul_zero]

/-- Average an observable under a regular conditional law of its domain given the base point. -/
def UnitObservation.conditionalOn [StandardBorelSpace Ω] [Nonempty Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : Ω → X) (v : UnitObservation Ω) : UnitObservation X where
  val x := ∫ y, v y ∂condDistrib id p ν x
  measurable := (v.measurable.stronglyMeasurable.integral_kernel (κ := condDistrib id p ν)).measurable
  unit _ := abs_unitIntegral _ v

theorem integral_mul_conditionalOn [StandardBorelSpace Ω] [Nonempty Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) (p : Ω → X) (hp : MeasurePreserving p ν μ) (f : UnitObservation X) (v : UnitObservation Ω) :
    (∫ y, f (p y)*v y ∂ν) = ∫ x, f x * v.conditionalOn ν p x ∂μ := by
  let u := f.pullback p hp.measurable
  let w := v.conditionalOn ν p
  have hu : StronglyMeasurable[mX.comap p] u.val :=
    (f.measurable.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have h : ν[u.val * v.val | mX.comap p] =ᵐ[ν] u.val * ν[v.val | mX.comap p] :=
    condExp_mul_of_stronglyMeasurable_left hu (u.mul v).integrable v.integrable
  have hv := condExp_ae_eq_integral_condDistrib hp.measurable (aemeasurable_id (μ := ν))
    v.measurable.stronglyMeasurable (show Integrable (v.val ∘ id) ν from v.integrable)
  calc
    _ = ∫ y, ν[u.val * v.val | mX.comap p] y ∂ν := (integral_condExp hp.measurable.comap_le).symm
    _ = ∫ y, f (p y) * w (p y) ∂ν := by
      apply integral_congr_ae
      filter_upwards [h,hv] with x hx hvx
      change (ν[v.val | mX.comap p]) x = w (p x) at hvx
      simpa only [Pi.mul_apply,hvx,u,UnitObservation.pullback,Function.comp_apply] using hx
    _ = _ := by
      have he := integral_map (μ := ν) (f := (f.mul w).val) hp.measurable.aemeasurable (f.mul w).measurable.aestronglyMeasurable
      rw [hp.map_eq] at he
      exact he.symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

noncomputable section

private theorem conserved_functional_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U : E →L[ℝ] E) (hU : ‖U‖ ≤ 1) (l : E →L[ℝ] ℝ) (hl : ∀ x, l (U x) = l x) (v : E) :
    l ((U.eqLocus (1 : E →L[ℝ] E)).orthogonalProjectionOnto v) = l v := by
  let A (n : ℕ) := windowMean n (fun k => U^[k] v)
  have hlim : Tendsto (fun n => l (A n)) atTop (𝓝 (l ((U.eqLocus (1 : E →L[ℝ] E)).orthogonalProjectionOnto v))) :=
    l.continuous.continuousAt.tendsto.comp (U.tendsto_birkhoffAverage_orthogonalProjection hU v)
  have hi (k : ℕ) : l (U^[k] v) = l v := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',hl,ih]
  have hconst : (fun n => l (A n)) =ᶠ[atTop] fun _ => l v := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [A,windowMean,map_smul,map_sum,hi,sum_const,card_range,nsmul_eq_mul,smul_eq_mul]
    field_simp
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hconst.symm)

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {μ : Measure X} {ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A bounded weight fixed on an extension only tests the invariant projection of a base
observable pulled back along a factor map. The fixedness of the weight is required only a.e. -/
theorem integral_fixed_weight_factor [StandardBorelSpace X] (T : StationaryIntAction X μ)
    (S : StationaryIntAction Ω ν) (p : Ω → X) (hp : MeasurePreserving p ν μ)
    (hsem : T.shift 1 ∘ p = p ∘ S.shift 1) (w : UnitObservation Ω) (g : UnitObservation X)
    (hw : w.val ∘ S.shift 1 =ᵐ[ν] w.val) :
    (∫ z, w z*g (p z) ∂ν) = ∫ z, w z*(g.conditioned μ (MeasurableSpace.invariants_le (T.shift 1))) (p z) ∂ν := by
  let U := T.koopman
  let V := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) (S.shift 1) (S.preserves 1)
  let J := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) p hp
  have hwL := boundedReal_memLp_two (μ := ν) w.measurable.aestronglyMeasurable w.unit
  have hgL := boundedReal_memLp_two (μ := μ) g.measurable.aestronglyMeasurable g.unit
  let W := hwL.toLp w.val
  let G := hgL.toLp g.val
  let l := (innerSL ℝ W).comp J.toContinuousLinearMap
  have hW : V W = W := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving W (S.preserves 1)).trans
      (((S.preserves 1).quasiMeasurePreserving.ae_eq_comp hwL.coeFn_toLp).trans (hw.trans hwL.coeFn_toLp.symm))
  have hJ (v : Lp ℝ 2 μ) : J (U v) = V (J v) := by
    change Lp.compMeasurePreserving p hp (Lp.compMeasurePreserving _ (T.preserves 1) v) =
      Lp.compMeasurePreserving _ (S.preserves 1) (Lp.compMeasurePreserving p hp v)
    rw [← Lp.compMeasurePreserving_comp_apply,← Lp.compMeasurePreserving_comp_apply]
    have he {a b : Ω → X} (ha : MeasurePreserving a ν μ) (hb : MeasurePreserving b ν μ) (hab : a = b) :
        Lp.compMeasurePreserving a ha v = Lp.compMeasurePreserving b hb v := by subst b; rfl
    exact he _ _ hsem
  have hl (v : Lp ℝ 2 μ) : l (U v) = l v := by
    change inner ℝ W (J (U v)) = inner ℝ W (J v)
    rw [hJ]
    calc
      _ = inner ℝ (V W) (V (J v)) := by rw [hW]
      _ = _ := V.inner_map_map ..
  let P : Lp ℝ 2 μ := (U.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).orthogonalProjectionOnto G
  let f := g.conditioned μ (MeasurableSpace.invariants_le (T.shift 1))
  have hP : (P : X → ℝ) =ᵐ[μ] f.val :=
    (koopman_projection_ae_condExp T hgL).trans (condExp_ae_eq_integral_condExpKernel (MeasurableSpace.invariants_le (T.shift 1)) g.integrable)
  have eval (v : Lp ℝ 2 μ) (b : UnitObservation X) (hb : (v : X → ℝ) =ᵐ[μ] b.val) :
      l v = ∫ z, w z * b (p z) ∂ν := by
    change inner ℝ W (J v) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hwL.coeFn_toLp,(Lp.coeFn_compMeasurePreserving v hp).trans (hp.quasiMeasurePreserving.ae_eq_comp hb)]
      with z hz hv
    change inner ℝ (W z) (J v z) = _
    change (J v) z = b (p z) at hv
    change W z = w z at hz
    rw [Real.inner_apply,hz,hv]
  have h := conserved_functional_projection U (LinearIsometry.norm_toContinuousLinearMap_le _) l hl G
  exact (eval G g hgL.coeFn_toLp).symm.trans ((show l G = l P from h.symm).trans (eval P f hP))

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory Filter
open scoped MeasureTheory

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def UnitObservation.indicatorOne (s : Set X) (hs : MeasurableSet s) : UnitObservation X where
  val := s.indicator (fun _ => 1)
  measurable := measurable_const.indicator hs
  unit x := by by_cases hx : x ∈ s <;> simp [hx]

/-- Rectangle tests determine a bounded density for any probability measure on the product,
including singular joinings and measures concentrated on a diagonal. -/
theorem ae_zero_of_rectangle_tests (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (r : UnitObservation (X × Y))
    (htest : ∀ (a : UnitObservation X) (b : UnitObservation Y), (∫ z, r z*a z.1*b z.2 ∂ρ) = 0) :
    r.val =ᵐ[ρ] 0 := by
  have hrect {s : Set X} {t : Set Y} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      (∫ z in s ×ˢ t, r z ∂ρ) = 0 := by
    rw [←integral_indicator (hs.prod ht)]
    apply Eq.trans _ (htest (.indicatorOne s hs) (.indicatorOne t ht))
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      by_cases hx : z.1 ∈ s <;> by_cases hy : z.2 ∈ t <;> simp [UnitObservation.indicatorOne,Set.indicator,Set.mem_prod,hx,hy]
  have huniv : ∫ z, r z ∂ρ = 0 := by simpa only [univ_prod_univ,setIntegral_univ] using hrect .univ .univ
  apply r.integrable.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro s hs _
  suffices ∀ t : Set (X × Y), MeasurableSet t → ∫ z in t, r z ∂ρ = 0 from this s hs
  intro t ht
  induction t, ht using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic _ hs => obtain ⟨s,hs,t,ht,rfl⟩ := hs; exact hrect hs ht
  | compl s hs ih => rw [setIntegral_compl hs r.integrable,huniv,ih,sub_zero]
  | iUnion g hdisj hg ih => rw [integral_iUnion hg hdisj r.integrable.integrableOn]; simp [ih]

/-- The normalized residual from conditioning on a point projection integrates to zero
against every bounded test on the projected space. -/
theorem integral_residual_pullback [StandardBorelSpace Y] [Nonempty Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (μ : Measure X) (p : Y → X) (hp : MeasurePreserving p ν μ) (H : UnitObservation Y) (u : UnitObservation X) :
    (∫ z, H.halfDiff ((H.conditionalOn ν p).pullback p hp.measurable) z * u (p z) ∂ν) = 0 := by
  let G := H.conditionalOn ν p
  let a := u.pullback p hp.measurable
  let b := G.pullback p hp.measurable
  have hH := integral_mul_conditionalOn ν μ p hp u H
  have he := integral_map (μ := ν) (f := (u.mul G).val) hp.measurable.aemeasurable (u.mul G).measurable.aestronglyMeasurable
  rw [hp.map_eq] at he
  have hit : (∫ z, a z*H z ∂ν) = ∫ z, a z*b z ∂ν := hH.trans he
  calc
    _ = ∫ z, (2 : ℝ)⁻¹ * (a z*H z-a z*b z) ∂ν := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by change (H z-b z)/2*a z = _; ring
    _ = 0 := by
      have hi : Integrable (fun z => a z*H z) ν := (a.mul H).integrable
      have hj : Integrable (fun z => a z*b z) ν := (a.mul b).integrable
      rw [integral_const_mul,integral_sub hi hj,hit,sub_self,mul_zero]

end

end OddLogChowla

end
