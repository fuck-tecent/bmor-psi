import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaRiemannHypothesis
import Mathlib

section

namespace B33FinitePeriodCRT
open Finset
open scoped Classical
noncomputable section

theorem zero_mean_prefix {f : ℕ → ℝ} {P : ℕ} (hP : 0 < P)
    (hp : Function.Periodic f P) (hz : ∑ n ∈ range P, f n = 0)
    (hb : ∀ n, |f n| ≤ 1) (B : ℕ) :
    |∑ n ∈ range B, f n| ≤ P := by
  have hp' : ∀ n, f (P+n) = f n := fun n => by rw [add_comm]; exact hp n
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    by_cases hB : B < P
    · calc
        _ ≤ ∑ n ∈ range B, |f n| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ range B, (1 : ℝ) := sum_le_sum fun n _ => hb n
        _ = B := by simp
        _ ≤ P := by exact_mod_cast hB.le
    · have he : P+(B-P) = B := Nat.add_sub_of_le (not_lt.mp hB)
      rw [← he, sum_range_add, hz, zero_add]
      simp_rw [hp']
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hP (not_lt.mp hB)) hP)

def periodMean (P : ℕ) (f : ℕ → ℝ) : ℝ := (∑ n ∈ range P, f n)/(P : ℝ)

theorem prefix_mean_error {f : ℕ → ℝ} {P : ℕ} (hP : 0 < P)
    (hp : Function.Periodic f P) (hb : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (B : ℕ) :
    |(∑ n ∈ range B, f n)-(B : ℝ)*periodMean P f| ≤ P := by
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hm0 : 0 ≤ periodMean P f := by
    exact div_nonneg (sum_nonneg fun n _ => (hb n).1) hPR.le
  have hm1 : periodMean P f ≤ 1 := by
    apply (div_le_one hPR).mpr
    calc
      _ ≤ ∑ _n ∈ range P, (1 : ℝ) := sum_le_sum fun n _ => (hb n).2
      _ = _ := by simp
  let g := fun n => f n-periodMean P f
  have hgp : Function.Periodic g P := fun n => by dsimp [g]; rw [hp n]
  have hgz : ∑ n ∈ range P, g n = 0 := by
    dsimp [g,periodMean]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp [hPR.ne'] <;> ring
  have hgb (n : ℕ) : |g n| ≤ 1 := by
    apply abs_le.mpr
    dsimp [g]
    constructor <;> linarith [(hb n).1,(hb n).2]
  have hh := zero_mean_prefix hP hgp hgz hgb B
  simpa only [g,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] using hh

theorem crt_product_sum {ι : Type*} [Fintype ι] (a : ι → ℕ)
    [∀ i, NeZero (a i)] [NeZero (∏ i, a i)]
    (hc : Pairwise (fun i j => (a i).Coprime (a j)))
    (f : ∀ i, ZMod (a i) → ℝ) :
    (∑ x : ZMod (∏ i, a i), ∏ i, f i (ZMod.prodEquivPi a hc x i)) =
      ∏ i, ∑ x : ZMod (a i), f i x := by
  calc
    _ = ∑ x : ∀ i, ZMod (a i), ∏ i, f i (x i) :=
      (ZMod.prodEquivPi a hc).toEquiv.sum_comp _
    _ = _ := (Fintype.prod_sum f).symm

theorem crt_product_mean {ι : Type*} [Fintype ι] (a : ι → ℕ)
    [∀ i, NeZero (a i)] [NeZero (∏ i, a i)]
    (hc : Pairwise (fun i j => (a i).Coprime (a j)))
    (f : ∀ i, ZMod (a i) → ℝ) :
    (∑ x : ZMod (∏ i, a i), ∏ i, f i (ZMod.prodEquivPi a hc x i)) /
        (∏ i, a i : ℕ) =
      ∏ i, ((∑ x : ZMod (a i), f i x)/(a i : ℝ)) := by
  rw [crt_product_sum a hc f, prod_div_distrib, Nat.cast_prod]

theorem sum_range_zmod {P : ℕ} [NeZero P] (F : ZMod P → ℝ) :
    (∑ n ∈ range P, F (n : ZMod P)) = ∑ x : ZMod P, F x := by
  rw [← Fin.sum_univ_eq_sum_range]
  have he := (ZMod.finEquiv P).toEquiv.sum_comp F
  cases P with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ P =>
    calc
      _ = ∑ i : Fin (P+1), F (i : Fin (P+1)) := by
        apply sum_congr rfl
        intro i _
        congr 1
        exact Fin.cast_val_eq_self i
      _ = _ := he

theorem zmod_prefix_error {P : ℕ} [NeZero P] (F : ZMod P → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (B : ℕ) :
    |(∑ n ∈ range B, F (n : ZMod P))-
      (B : ℝ)*((∑ x : ZMod P, F x)/(P : ℝ))| ≤ P := by
  have hp : Function.Periodic (fun n : ℕ => F (n : ZMod P)) P := by
    intro n
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero]
  have hh := prefix_mean_error (NeZero.pos P) hp (fun n => hF (n : ZMod P)) B
  unfold periodMean at hh
  rwa [sum_range_zmod] at hh

theorem product_prefix_error {ι : Type*} [Fintype ι] (a : ι → ℕ)
    [∀ i, NeZero (a i)] [NeZero (∏ i, a i)]
    (hc : Pairwise (fun i j => (a i).Coprime (a j)))
    (f : ∀ i, ZMod (a i) → ℝ)
    (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) (B : ℕ) :
    |(∑ n ∈ range B, ∏ i, f i (n : ZMod (a i)))-
      (B : ℝ)*(∏ i, ((∑ x : ZMod (a i), f i x)/(a i : ℝ)))| ≤
        (∏ i, a i : ℕ) := by
  let F := fun x : ZMod (∏ i, a i) => ∏ i, f i (ZMod.prodEquivPi a hc x i)
  have hF (x : ZMod (∏ i, a i)) : 0 ≤ F x ∧ F x ≤ 1 := by
    exact ⟨prod_nonneg fun i _ => (hf i _).1,
      prod_le_one₀ (fun i _ => (hf i _).1) (fun i _ => (hf i _).2)⟩
  have hnat (n : ℕ) : F (n : ZMod (∏ i, a i)) = ∏ i, f i (n : ZMod (a i)) := by
    simp only [F, map_natCast, Pi.natCast_apply]
  have hh := zmod_prefix_error F hF B
  rw [show ((∑ x : ZMod (∏ i, a i), F x)/(∏ i, a i : ℕ)) =
      ∏ i, ((∑ x : ZMod (a i), f i x)/(a i : ℝ)) from
        crt_product_mean a hc f] at hh
  simpa only [hnat] using hh

end
end B33FinitePeriodCRT

end

section

namespace B33WeightedBonferroni
open Finset
open scoped Classical
noncomputable section

private theorem sum_powerset_insert_split {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {p : ι} (hp : p ∉ s) (f : Finset ι → ℝ) :
    (∑ t ∈ (insert p s).powerset, f t) =
      (∑ t ∈ s.powerset, f t) + ∑ t ∈ s.powerset, f (insert p t) := by
  have hdis : Disjoint s.powerset (s.powerset.image (insert p)) := by
    refine Finset.disjoint_left.mpr fun t ht hIm => ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hIm
    exact hp (Finset.mem_powerset.mp ht (Finset.mem_insert_self _ _))
  rw [Finset.powerset_insert, Finset.sum_union hdis, Finset.sum_image]
  intro x hx y hy he
  have hx' := Finset.notMem_of_mem_powerset_of_notMem hx hp
  have hy' := Finset.notMem_of_mem_powerset_of_notMem hy hp
  simpa only [Finset.erase_insert hx', Finset.erase_insert hy'] using
    congrArg (fun t : Finset ι => t.erase p) he

def weightedTrunc {ι : Type*} (w : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powerset, if t.card ≤ k then (-1 : ℝ) ^ t.card * (∏ i ∈ t, w i) else 0

def weightedLayer {ι : Type*} (w : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powerset, if t.card = k then ∏ i ∈ t, w i else 0

private theorem weightedTrunc_zero {ι : Type*} (w : ι → ℝ) (s : Finset ι) :
    weightedTrunc w s 0 = 1 := by
  unfold weightedTrunc
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset _)]
  · simp
  · intro t _ ht
    simp [Finset.card_eq_zero, ht]

private theorem weightedLayer_zero {ι : Type*} (w : ι → ℝ) (s : Finset ι) :
    weightedLayer w s 0 = 1 := by
  unfold weightedLayer
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset _)]
  · simp
  · intro t _ ht
    simp [Finset.card_eq_zero, ht]

private theorem weightedTrunc_insert_succ {ι : Type*} [DecidableEq ι] (w : ι → ℝ)
    {s : Finset ι} {p : ι} (hp : p ∉ s) (k : ℕ) :
    weightedTrunc w (insert p s) (k + 1) = weightedTrunc w s (k + 1) - w p * weightedTrunc w s k := by
  unfold weightedTrunc
  rw [sum_powerset_insert_split hp, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hpt := Finset.notMem_of_mem_powerset_of_notMem ht hp
  simp only [Finset.card_insert_of_notMem hpt, Nat.succ_le_succ_iff, Finset.prod_insert hpt, pow_succ]
  by_cases hk : t.card ≤ k
  · simp [hk]
    ring
  · simp [hk]

private theorem weightedLayer_insert_succ {ι : Type*} [DecidableEq ι] (w : ι → ℝ)
    {s : Finset ι} {p : ι} (hp : p ∉ s) (k : ℕ) :
    weightedLayer w (insert p s) (k + 1) = weightedLayer w s (k + 1) + w p * weightedLayer w s k := by
  unfold weightedLayer
  rw [sum_powerset_insert_split hp, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hpt := Finset.notMem_of_mem_powerset_of_notMem ht hp
  simp only [Finset.card_insert_of_notMem hpt, Nat.succ.injEq, Finset.prod_insert hpt]
  by_cases hk : t.card = k <;> simp [hk]

def weightedRemainder {ι : Type*} (w : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * ((∏ i ∈ s, (1 - w i)) - weightedTrunc w s k)

theorem weightedRemainder_bounds {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (k : ℕ) :
    0 ≤ weightedRemainder w s k ∧ weightedRemainder w s k ≤ weightedLayer w s (k + 1) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp [weightedRemainder, weightedTrunc, weightedLayer]
  | insert p s hp ih =>
    have hwp := hw p (Finset.mem_insert_self _ _)
    have hws := fun i hi => hw i (Finset.mem_insert_of_mem hi)
    have hbase := ih hws k
    cases k with
    | zero =>
      have hP₀ : 0 ≤ ∏ i ∈ s, (1 - w i) :=
        Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hws i hi).2
      have hP₁ : (∏ i ∈ s, (1 - w i)) ≤ 1 :=
        Finset.prod_le_one₀ (fun i hi => sub_nonneg.mpr (hws i hi).2)
          (fun i hi => sub_le_self _ (hws i hi).1)
      have hf :
          weightedRemainder w (insert p s) 0 =
            weightedRemainder w s 0 + w p * (∏ i ∈ s, (1 - w i)) := by
        simp only [weightedRemainder, weightedTrunc_zero, Finset.prod_insert hp, zero_add, pow_one]
        ring
      rw [hf, weightedLayer_insert_succ w hp 0, weightedLayer_zero, mul_one]
      exact ⟨add_nonneg hbase.1 (mul_nonneg hwp.1 hP₀),
        (add_le_add) hbase.2 (mul_le_of_le_one_right hwp.1 hP₁)⟩
    | succ k =>
      have hprev := ih hws k
      have hf : weightedRemainder w (insert p s) (k + 1) =
          weightedRemainder w s (k + 1) + w p * weightedRemainder w s k := by
        simp only [weightedRemainder, weightedTrunc_insert_succ w hp, Finset.prod_insert hp, pow_succ]
        ring
      change 0 ≤ weightedRemainder w (insert p s) (k + 1) ∧
        weightedRemainder w (insert p s) (k + 1) ≤ weightedLayer w (insert p s) ((k + 1) + 1)
      rw [hf, weightedLayer_insert_succ w hp (k + 1)]
      exact ⟨add_nonneg hbase.1 (mul_nonneg hwp.1 hprev.1),
        (add_le_add) hbase.2 (mul_le_mul_of_nonneg_left hprev.2 hwp.1)⟩

theorem weighted_bonferroni {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (k : ℕ) :
    |(∏ i ∈ s, (1 - w i)) - weightedTrunc w s k| ≤
      ∑ t ∈ s.powersetCard (k + 1), ∏ i ∈ t, w i := by
  obtain ⟨h₀, h⟩ := weightedRemainder_bounds s w hw k
  have he : |weightedRemainder w s k| = |(∏ i ∈ s, (1 - w i)) - weightedTrunc w s k| := by
    simp only [weightedRemainder, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hf : weightedLayer w s (k + 1) = ∑ t ∈ s.powersetCard (k + 1), ∏ i ∈ t, w i := by
    unfold weightedLayer
    rw [← Finset.sum_filter]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  rw [← he, abs_of_nonneg h₀, ← hf]
  exact h

theorem bonferroni_from_intersections {ι σ : Type*} (S : Finset ι) (A : Finset σ)
    (b : σ → ι → ℝ) (v : ι → ℝ) (X : ℝ) (hX : 0 ≤ X) (k : ℕ)
    (hb : ∀ y ∈ A, ∀ p ∈ S, 0 ≤ b y p ∧ b y p ≤ 1)
    (hv : ∀ p ∈ S, 0 ≤ v p ∧ v p ≤ 1) (E F : Finset ι → ℝ)
    (h₀ : ∀ t ∈ S.powerset.filter (fun t => t.card ≤ k),
      |(∑ y ∈ A, ∏ p ∈ t, b y p) - X * ∏ p ∈ t, v p| ≤ E t)
    (h₁ : ∀ t ∈ S.powersetCard (k + 1),
      (∑ y ∈ A, ∏ p ∈ t, b y p) ≤ X * (∏ p ∈ t, v p) + F t) :
    |(∑ y ∈ A, ∏ p ∈ S, (1 - b y p)) - X * ∏ p ∈ S, (1 - v p)| ≤
      2 * X * (∑ t ∈ S.powersetCard (k + 1), ∏ p ∈ t, v p) +
        (∑ t ∈ S.powerset.filter (fun t => t.card ≤ k), E t) +
        ∑ t ∈ S.powersetCard (k + 1), F t := by
  let T := S.powerset.filter (fun t => t.card ≤ k)
  let U := S.powersetCard (k + 1)
  let D := ∑ t ∈ U, ∏ p ∈ t, v p
  let W (y : σ) := ∏ p ∈ S, (1 - b y p)
  have htail :
      |(∑ y ∈ A, W y) - ∑ y ∈ A, weightedTrunc (b y) S k| ≤ X * D + ∑ t ∈ U, F t := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ y ∈ A, |W y - weightedTrunc (b y) S k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ A, ∑ t ∈ U, ∏ p ∈ t, b y p :=
        sum_le_sum fun y hy => weighted_bonferroni S _ (hb y hy) k
      _ = ∑ t ∈ U, ∑ y ∈ A, ∏ p ∈ t, b y p := sum_comm
      _ ≤ ∑ t ∈ U, (X * (∏ p ∈ t, v p) + F t) := sum_le_sum h₁
      _ = _ := by rw [sum_add_distrib, ← mul_sum]
  have hmain :
      |(∑ y ∈ A, weightedTrunc (b y) S k) - X * weightedTrunc v S k| ≤ ∑ t ∈ T, E t := by
    simp only [weightedTrunc, ← sum_filter]
    change |(∑ y ∈ A, ∑ t ∈ T, (-1 : ℝ) ^ t.card * ∏ p ∈ t, b y p) -
      X * ∑ t ∈ T, (-1 : ℝ) ^ t.card * ∏ p ∈ t, v p| ≤ _
    rw [sum_comm, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
    rw [← mul_sum, mul_comm X, mul_assoc, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simpa only [mul_comm (∏ p ∈ t, v p) X] using h₀ t ht
  have hmodel : |X * weightedTrunc v S k - X * ∏ p ∈ S, (1 - v p)| ≤ X * D := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hX, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (weighted_bonferroni S v hv k) hX
  calc
    _ ≤ |(∑ y ∈ A, W y) - ∑ y ∈ A, weightedTrunc (b y) S k| +
      |(∑ y ∈ A, weightedTrunc (b y) S k) - X * ∏ p ∈ S, (1 - v p)| := abs_sub_le _ _ _
    _ ≤ (X * D + ∑ t ∈ U, F t) + (∑ t ∈ T, E t) + X * D := by
      have hh := (abs_sub_le (∑ y ∈ A, weightedTrunc (b y) S k)
        (X * weightedTrunc v S k) _).trans (add_le_add hmain hmodel)
      linarith only [htail, hh]
    _ = _ := by ring

end
end B33WeightedBonferroni

end

section

namespace B33CRTWeightedSieve
open Finset
open scoped Classical
noncomputable section

def localMean (p : ℕ) (f : ZMod p → ℝ) : ℝ :=
  (∑ r ∈ range p, f (r : ZMod p))/(p : ℝ)

theorem localMean_bounds {p : ℕ} (hp : 0 < p) (f : ZMod p → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ localMean p f ∧ localMean p f ≤ 1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  constructor
  · exact div_nonneg (sum_nonneg fun r _ => (hf _).1) hpR.le
  · apply (div_le_one hpR).mpr
    calc
      _ ≤ ∑ _r ∈ range p, (1 : ℝ) := sum_le_sum fun r _ => (hf _).2
      _ = _ := by simp

theorem localMean_complement {p : ℕ} (hp : 0 < p) (f : ZMod p → ℝ) :
    localMean p (fun x => 1-f x) = 1-localMean p f := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold localMean
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  field_simp [hpR] <;> ring

theorem prime_intersection_error (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (f : ∀ p : ℕ, ZMod p → ℝ)
    (hf : ∀ p ∈ S, ∀ x, 0 ≤ f p x ∧ f p x ≤ 1) (B : ℕ) :
    |(∑ n ∈ range B, ∏ p ∈ S, f p (n : ZMod p))-
      (B : ℝ)*(∏ p ∈ S, localMean p (f p))| ≤ (∏ p ∈ S, p : ℕ) := by
  let a : S → ℕ := fun p => p.val
  letI : ∀ p : S, NeZero (a p) := fun p => ⟨(hS p.val p.property).ne_zero⟩
  letI : NeZero (∏ p : S, a p) := ⟨by
    apply prod_ne_zero_iff.mpr
    intro p _
    exact (hS p.val p.property).ne_zero⟩
  have hc : Pairwise (fun p q : S => (a p).Coprime (a q)) := by
    intro p q hpq
    apply (Nat.coprime_primes (hS p.val p.property) (hS q.val q.property)).mpr
    intro he
    exact hpq (Subtype.ext he)
  have hh := B33FinitePeriodCRT.product_prefix_error a hc (fun p => f p.val)
    (fun p x => hf p.val p.property x) B
  have hm (p : S) : ((∑ x : ZMod (a p), f p.val x)/(a p : ℝ)) =
      localMean p.val (f p.val) := by
    rw [localMean,B33FinitePeriodCRT.sum_range_zmod]
  simp_rw [hm] at hh
  have hn (n : ℕ) : (∏ p : S, f p.val (n : ZMod p.val)) =
      ∏ p ∈ S, f p (n : ZMod p) :=
    Finset.prod_coe_sort S (fun p : ℕ => f p (n : ZMod p))
  have hmean : (∏ p : S, localMean p.val (f p.val)) =
      ∏ p ∈ S, localMean p (f p) :=
    Finset.prod_coe_sort S (fun p : ℕ => localMean p (f p))
  have hp : (∏ p : S, p.val) = ∏ p ∈ S, p := Finset.prod_coe_sort S id
  change |(∑ n ∈ range B, ∏ p : S, f p.val (n : ZMod p.val))-
    (B : ℝ)*(∏ p : S, localMean p.val (f p.val))| ≤ ((∏ p : S, p.val : ℕ) : ℝ) at hh
  simpa only [hn,hmean,hp] using hh

theorem bounded_local_sieve (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (f : ∀ p : ℕ, ZMod p → ℝ)
    (hf : ∀ p ∈ S, ∀ x, 0 ≤ f p x ∧ f p x ≤ 1) (B k : ℕ) :
    |(∑ n ∈ range B, ∏ p ∈ S, f p (n : ZMod p))-
      (B : ℝ)*(∏ p ∈ S, localMean p (f p))| ≤
      2*(B : ℝ)*(∑ t ∈ S.powersetCard (k+1),
        ∏ p ∈ t, (1-localMean p (f p)))+
      (∑ t ∈ S.powerset.filter (fun t => t.card ≤ k), (∏ p ∈ t, p : ℕ))+
      (∑ t ∈ S.powersetCard (k+1), (∏ p ∈ t, p : ℕ)) := by
  let b := fun n p : ℕ => 1-f p (n : ZMod p)
  let v := fun p : ℕ => 1-localMean p (f p)
  let E := fun t : Finset ℕ => ((∏ p ∈ t, p : ℕ) : ℝ)
  have hb : ∀ n ∈ range B, ∀ p ∈ S, 0 ≤ b n p ∧ b n p ≤ 1 := by
    intro n _ p hp
    dsimp [b]
    constructor <;> linarith [(hf p hp (n : ZMod p)).1,(hf p hp (n : ZMod p)).2]
  have hv : ∀ p ∈ S, 0 ≤ v p ∧ v p ≤ 1 := by
    intro p hp
    have hh := localMean_bounds (hS p hp).pos (f p) (hf p hp)
    dsimp [v]
    constructor <;> linarith only [hh.1,hh.2]
  have hInt (t : Finset ℕ) (ht : t ⊆ S) :
      |(∑ n ∈ range B, ∏ p ∈ t, b n p)-(B : ℝ)*(∏ p ∈ t, v p)| ≤ E t := by
    have hbf : ∀ p ∈ t, ∀ x : ZMod p, 0 ≤ 1-f p x ∧ 1-f p x ≤ 1 := by
      intro p hp x
      constructor <;> linarith [(hf p (ht hp) x).1,(hf p (ht hp) x).2]
    have hh := prime_intersection_error t (fun p hp => hS p (ht hp))
      (fun p x => 1-f p x) hbf B
    have hm : (∏ p ∈ t, localMean p (fun x => 1-f p x)) = ∏ p ∈ t, v p := by
      apply prod_congr rfl
      intro p hp
      exact localMean_complement (hS p (ht hp)).pos (f p)
    rw [hm] at hh
    exact hh
  have hh := B33WeightedBonferroni.bonferroni_from_intersections S (range B)
    b v (B : ℝ) (Nat.cast_nonneg B) k hb hv E E
    (fun t ht => hInt t (mem_powerset.mp (mem_filter.mp ht).1))
    (fun t ht => by
      have hh := (abs_le.mp (hInt t (mem_powersetCard.mp ht).1)).2
      linarith only [hh])
  simpa only [b,v,E,sub_sub_cancel,Nat.cast_sum] using hh

end
end B33CRTWeightedSieve

end

section

namespace B33AffineTiltLocal
open Finset
open scoped Classical
noncomputable section

def localWeight {F : Type*} [Zero F] [DecidableEq F]
    (v : ℝ) (a x : F) : ℝ :=
  (if x = 0 then v else 1) * (if x = a then 0 else 1)

theorem localWeight_expand {F : Type*} [Zero F] [DecidableEq F]
    (v : ℝ) {a : F} (ha : a ≠ 0) (x : F) :
    localWeight v a x =
      1 + (if x = 0 then v-1 else 0) - (if x = a then 1 else 0) := by
  by_cases h0 : x = 0
  · subst x
    simp [localWeight, ha.symm]
  · by_cases ha' : x = a <;> simp [localWeight, h0, ha', ha]

theorem localWeight_sum {F : Type*} [Fintype F] [Zero F] [DecidableEq F]
    (v : ℝ) {a : F} (ha : a ≠ 0) :
    (∑ x : F, localWeight v a x) = (Fintype.card F : ℝ)-2+v := by
  simp_rw [localWeight_expand v ha]
  simp only [sum_sub_distrib, sum_add_distrib]
  simp
  ring

theorem prime_local_sum {p : ℕ} [NeZero p] (v : ℝ)
    {a : ZMod p} (ha : a ≠ 0) :
    (∑ x : ZMod p, localWeight v a x) = (p : ℝ)-2+v := by
  simpa only [ZMod.card] using localWeight_sum v ha

def affineWeight {F : Type*} [Field F] [DecidableEq F]
    (v : ℝ) (n q x : F) : ℝ :=
  (if x = 0 then v else 1) * (if n-q*x = 0 then 0 else 1)

theorem affineWeight_eq_local {F : Type*} [Field F] [DecidableEq F]
    (v : ℝ) (n : F) {q : F} (hq : q ≠ 0) (x : F) :
    affineWeight v n q x = localWeight v (n/q) x := by
  have he : n-q*x = 0 ↔ x = n/q := by
    rw [sub_eq_zero, eq_div_iff hq]
    constructor <;> intro h <;> simpa only [mul_comm] using h.symm
  simp only [affineWeight, localWeight, he]

theorem affineWeight_sum {F : Type*} [Fintype F] [Field F] [DecidableEq F]
    (v : ℝ) {n q : F} (hn : n ≠ 0) (hq : q ≠ 0) :
    (∑ x : F, affineWeight v n q x) = (Fintype.card F : ℝ)-2+v := by
  simp_rw [affineWeight_eq_local v n hq]
  exact localWeight_sum v (div_ne_zero hn hq)

theorem localWeight_zero {F : Type*} [Zero F] [DecidableEq F]
    (v : ℝ) {a : F} (ha : a ≠ 0) : localWeight v a 0 = v := by
  simp [localWeight, ha.symm]

def omittedWeight {F : Type*} [Zero F] [DecidableEq F] (v : ℝ) (x : F) : ℝ :=
  if x = 0 then v else 1

theorem omittedWeight_sum {F : Type*} [Fintype F] [Zero F] [DecidableEq F]
    (v : ℝ) :
    (∑ x : F, omittedWeight v x) = (Fintype.card F : ℝ)-1+v := by
  have he (x : F) : omittedWeight v x = 1+(if x = 0 then v-1 else 0) := by
    by_cases h : x = 0 <;> simp [omittedWeight, h]
  simp_rw [he, sum_add_distrib]
  simp
  ring

def meanWeight (p v : ℝ) (bad : Bool) : ℝ :=
  1-(if bad then 1-v else 2-v)/p

def normalizedKernel (p v : ℝ) (bad : Bool) : ℝ := v/meanWeight p v bad

theorem normalizedKernel_bounds {p : ℝ} (hp : 1000 ≤ p) (bad : Bool) :
    (3/4 : ℝ) ≤ normalizedKernel p (3/4) bad ∧
      normalizedKernel p (3/4) bad ≤ 751/1000 := by
  have hp0 : 0 < p := by linarith
  have hm : 0 < meanWeight p (3/4) bad := by
    cases bad <;> dsimp [meanWeight] <;>
      apply sub_pos.mpr <;> apply (div_lt_one hp0).mpr <;> linarith
  constructor
  · apply (le_div_iff₀ hm).mpr
    cases bad <;> dsimp [meanWeight] <;>
      nlinarith [div_nonneg (by norm_num : (0:ℝ) ≤ 1/4) hp0.le,
        div_nonneg (by norm_num : (0:ℝ) ≤ 5/4) hp0.le]
  · apply (div_le_iff₀ hm).mpr
    cases bad <;> dsimp [meanWeight] <;>
      field_simp <;> nlinarith

end
end B33AffineTiltLocal

end

section

namespace B33ActualAffineWeight
open Finset B33CRTWeightedSieve
open scoped Classical
noncomputable section

def factor (v : ℝ) (N q p : ℕ) (x : ZMod p) : ℝ :=
  (if x = 0 then v else 1) *
    (if p ∣ N*q then 1 else if (N : ZMod p)-(q : ZMod p)*x = 0 then 0 else 1)

theorem factor_bounds {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (N q p : ℕ) (x : ZMod p) : 0 ≤ factor v N q p x ∧ factor v N q p x ≤ 1 := by
  unfold factor
  split_ifs <;> simp only [mul_one,mul_zero] <;> constructor <;> linarith

theorem factor_forced {l p : ℕ} (hpl : p ∣ l) (v : ℝ) (N q : ℕ) (x : ZMod p) :
    factor v N q p ((l : ZMod p)*x) = v := by
  have hl : (l : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff l p).mpr hpl
  by_cases hb : p ∣ N*q
  · simp [factor,hl,hb]
  · have hn : (N : ZMod p) ≠ 0 := by
      intro hz
      exact hb (dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff N p).mp hz) q)
    simp [factor,hl,hb,hn]

theorem factor_mean {p : ℕ} (hp : p.Prime) (v : ℝ) (N q : ℕ) :
    localMean p (factor v N q p) =
      1-(if p ∣ N*q then 1-v else 2-v)/(p : ℝ) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases hb : p ∣ N*q
  · have hs : (∑ x : ZMod p, factor v N q p x) = (p : ℝ)-1+v := by
      simpa only [factor,hb,ite_true,mul_one,B33AffineTiltLocal.omittedWeight,ZMod.card] using
        (B33AffineTiltLocal.omittedWeight_sum (F := ZMod p) v)
    rw [localMean,B33FinitePeriodCRT.sum_range_zmod,hs,if_pos hb]
    field_simp [hpR] <;> ring
  · have hn : (N : ZMod p) ≠ 0 := by
      intro hz
      exact hb (dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff N p).mp hz) q)
    have hq : (q : ZMod p) ≠ 0 := by
      intro hz
      exact hb (dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff q p).mp hz) N)
    have hs : (∑ x : ZMod p, factor v N q p x) = (p : ℝ)-2+v := by
      simpa only [factor,hb,ite_false,B33AffineTiltLocal.affineWeight,ZMod.card] using
        (B33AffineTiltLocal.affineWeight_sum v hn hq)
    rw [localMean,B33FinitePeriodCRT.sum_range_zmod,hs,if_neg hb]
    field_simp [hpR] <;> ring

theorem factor_mean_rescale {p l : ℕ} (hp : p.Prime) (hpl : ¬p ∣ l)
    (v : ℝ) (N q : ℕ) :
    localMean p (fun x => factor v N q p ((l : ZMod p)*x)) =
      localMean p (factor v N q p) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hl : (l : ZMod p) ≠ 0 := by
    intro hz
    exact hpl ((ZMod.natCast_eq_zero_iff l p).mp hz)
  unfold localMean
  rw [B33FinitePeriodCRT.sum_range_zmod (fun x : ZMod p => factor v N q p ((l : ZMod p)*x)),
    B33FinitePeriodCRT.sum_range_zmod (factor v N q p)]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft₀ (l : ZMod p) hl) (factor v N q p)

end
end B33ActualAffineWeight

end

section

namespace B33SieveInterval
open Finset B33CRTWeightedSieve
open scoped Classical
noncomputable section

theorem sum_Ioc_range (F : ℕ → ℝ) (B : ℕ) :
    (∑ n ∈ Ioc 0 B, F n) = (∑ n ∈ range B, F n)+F B-F 0 := by
  have hset : range (B+1) = insert 0 (Ioc 0 B) := by
    ext n
    simp only [mem_range,mem_insert,mem_Ioc]
    omega
  have hh := sum_range_succ F B
  rw [hset,sum_insert (by simp only [mem_Ioc]; omega)] at hh
  linarith only [hh]

theorem Ioc_error_of_prefix (F : ℕ → ℝ) (B : ℕ) {main error : ℝ}
    (hb : ∀ n, 0 ≤ F n ∧ F n ≤ 1)
    (hpre : |(∑ n ∈ range B, F n)-main| ≤ error) :
    |(∑ n ∈ Ioc 0 B, F n)-main| ≤ error+1 := by
  rw [sum_Ioc_range]
  have hedge : |F B-F 0| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [(hb B).1,(hb B).2,(hb 0).1,(hb 0).2]
  calc
    _ = |((∑ n ∈ range B, F n)-main)+(F B-F 0)| := by congr 1; ring
    _ ≤ |(∑ n ∈ range B, F n)-main|+|F B-F 0| := abs_add_le _ _
    _ ≤ error+1 := add_le_add hpre hedge

def sieveError (S : Finset ℕ) (f : ∀ p : ℕ, ZMod p → ℝ) (B k : ℕ) : ℝ :=
  2*(B : ℝ)*(∑ t ∈ S.powersetCard (k+1), ∏ p ∈ t, (1-localMean p (f p)))+
    (∑ t ∈ S.powerset.filter (fun t => t.card ≤ k), (∏ p ∈ t, p : ℕ))+
    (∑ t ∈ S.powersetCard (k+1), (∏ p ∈ t, p : ℕ))

theorem bounded_local_sieve_Ioc (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (f : ∀ p : ℕ, ZMod p → ℝ)
    (hf : ∀ p ∈ S, ∀ x, 0 ≤ f p x ∧ f p x ≤ 1) (B k : ℕ) :
    |(∑ n ∈ Ioc 0 B, ∏ p ∈ S, f p (n : ZMod p))-
      (B : ℝ)*(∏ p ∈ S, localMean p (f p))| ≤ sieveError S f B k+1 := by
  apply Ioc_error_of_prefix
  · intro n
    exact ⟨prod_nonneg fun p hp => (hf p hp _).1,
      prod_le_one₀ (fun p hp => (hf p hp _).1) (fun p hp => (hf p hp _).2)⟩
  · exact bounded_local_sieve S hS f hf B k

end
end B33SieveInterval

end

section

namespace B33AffineProgression
open Finset B33ActualAffineWeight B33CRTWeightedSieve B33SieveInterval
open scoped Classical
noncomputable section

def weight (S : Finset ℕ) (v : ℝ) (N q n : ℕ) : ℝ :=
  ∏ p ∈ S, factor v N q p (n : ZMod p)

def forced (S : Finset ℕ) (v : ℝ) (l : ℕ) : ℝ :=
  ∏ _p ∈ S.filter (fun p => p ∣ l), v

def pulled (v : ℝ) (N q l p : ℕ) (x : ZMod p) : ℝ :=
  factor v N q p ((l : ZMod p)*x)

theorem weight_mul (S : Finset ℕ) (v : ℝ) (N q l y : ℕ) :
    weight S v N q (l*y) = forced S v l *
      ∏ p ∈ S.filter (fun p => ¬p ∣ l), pulled v N q l p (y : ZMod p) := by
  unfold weight forced pulled
  simp_rw [Nat.cast_mul]
  rw [← prod_filter_mul_prod_filter_not S (fun p => p ∣ l)
    (fun p => factor v N q p ((l : ZMod p)*(y : ZMod p)))]
  congr 1
  apply prod_congr rfl
  intro p hp
  exact factor_forced (mem_filter.mp hp).2 v N q (y : ZMod p)

theorem forced_bounds (S : Finset ℕ) {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) (l : ℕ) :
    0 ≤ forced S v l ∧ forced S v l ≤ 1 := by
  exact ⟨prod_nonneg fun _ _ => hv,prod_le_one₀ (fun _ _ => hv) (fun _ _ => hv1)⟩

theorem real_div_rounding (B l : ℕ) (hl : 0 < l) :
    |((B/l : ℕ) : ℝ)-(B : ℝ)/(l : ℝ)| ≤ 1 := by
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hmod : ((Nat.mod B l : ℕ) : ℝ)+(l : ℝ)*((B/l : ℕ) : ℝ) = B := by
    exact_mod_cast Nat.mod_add_div B l
  have hrem : ((Nat.mod B l : ℕ) : ℝ) < l := by exact_mod_cast Nat.mod_lt B hl
  have hlo : ((B/l : ℕ) : ℝ) ≤ (B : ℝ)/(l : ℝ) := by
    apply (le_div_iff₀ hlR).mpr
    nlinarith only [hmod,Nat.cast_nonneg (α := ℝ) (Nat.mod B l)]
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hlo)]
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ hlR).mpr
  nlinarith only [hmod,hrem]

theorem positive_progression (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) (N q l B k : ℕ) (hl : 0 < l) :
    |(∑ y ∈ Ioc 0 (B/l), weight S v N q (l*y))-
      forced S v l*((B : ℝ)/(l : ℝ))*
        (∏ p ∈ S.filter (fun p => ¬p ∣ l), localMean p (factor v N q p))| ≤
      forced S v l *
        (sieveError (S.filter (fun p => ¬p ∣ l)) (pulled v N q l) (B/l) k+2) := by
  let T := S.filter (fun p => ¬p ∣ l)
  let A := ∏ p ∈ T, localMean p (factor v N q p)
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime := hS p (mem_filter.mp hp).1
  have hbounds (p : ℕ) (_hp : p ∈ T) (x : ZMod p) :
      0 ≤ pulled v N q l p x ∧ pulled v N q l p x ≤ 1 :=
    factor_bounds hv hv1 N q p _
  have hmean : (∏ p ∈ T, localMean p (pulled v N q l p)) = A := by
    apply prod_congr rfl
    intro p hp
    exact factor_mean_rescale (hT p hp) (mem_filter.mp hp).2 v N q
  have hA0 : 0 ≤ A := prod_nonneg fun p hp =>
    (localMean_bounds (hT p hp).pos (factor v N q p) (factor_bounds hv hv1 N q p)).1
  have hA1 : A ≤ 1 := prod_le_one₀ (fun p hp =>
      (localMean_bounds (hT p hp).pos (factor v N q p) (factor_bounds hv hv1 N q p)).1)
    (fun p hp => (localMean_bounds (hT p hp).pos (factor v N q p)
      (factor_bounds hv hv1 N q p)).2)
  have hsieve := bounded_local_sieve_Ioc T hT (pulled v N q l) hbounds (B/l) k
  rw [hmean] at hsieve
  have hround : |((B/l : ℕ) : ℝ)*A-((B : ℝ)/(l : ℝ))*A| ≤ 1 := by
    rw [← sub_mul,abs_mul,abs_of_nonneg hA0]
    exact (mul_le_mul_of_nonneg_right (real_div_rounding B l hl) hA0).trans
      (by simpa only [one_mul] using hA1)
  have hinner : |(∑ y ∈ Ioc 0 (B/l), ∏ p ∈ T, pulled v N q l p (y : ZMod p))-
      ((B : ℝ)/(l : ℝ))*A| ≤ sieveError T (pulled v N q l) (B/l) k+2 := by
    have hh := (abs_sub_le _ (((B/l : ℕ) : ℝ)*A) _).trans (add_le_add hsieve hround)
    simpa only [add_assoc,one_add_one_eq_two] using hh
  have hsum : (∑ y ∈ Ioc 0 (B/l), weight S v N q (l*y)) =
      forced S v l*(∑ y ∈ Ioc 0 (B/l), ∏ p ∈ T, pulled v N q l p (y : ZMod p)) := by
    rw [mul_sum]
    exact sum_congr rfl fun y _ => weight_mul S v N q l y
  rw [hsum,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (forced_bounds S hv hv1 l).1]
  exact mul_le_mul_of_nonneg_left hinner (forced_bounds S hv hv1 l).1

end
end B33AffineProgression

end

section

namespace B33AffineTiltKernel
open Finset
open scoped Classical
noncomputable section

theorem forced_prime_replacement (S T : Finset ℕ) (v a : ℕ → ℝ)
    (ha : ∀ p ∈ S, a p ≠ 0) :
    (∏ p ∈ S.filter (fun p => p ∈ T), v p) *
        (∏ p ∈ S.filter (fun p => p ∉ T), a p) =
      (∏ p ∈ S, a p) * (∏ p ∈ T, if p ∈ S then v p/a p else 1) := by
  have hfilter : T.filter (fun p => p ∈ S) = S.filter (fun p => p ∈ T) := by
    ext p
    simp only [mem_filter, and_comm]
  have hlocal : (∏ p ∈ T, if p ∈ S then v p/a p else 1) =
      ∏ p ∈ S.filter (fun p => p ∈ T), v p/a p := by
    rw [← prod_filter, hfilter]
  have hsplit : (∏ p ∈ S, a p) =
      (∏ p ∈ S.filter (fun p => p ∈ T), a p) *
        (∏ p ∈ S.filter (fun p => p ∉ T), a p) :=
    (prod_filter_mul_prod_filter_not S (fun p => p ∈ T) a).symm
  have hcancel : (∏ p ∈ S.filter (fun p => p ∈ T), a p) *
      (∏ p ∈ S.filter (fun p => p ∈ T), v p/a p) =
        ∏ p ∈ S.filter (fun p => p ∈ T), v p := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    field_simp [ha p (mem_filter.mp hp).1]
  rw [hlocal, hsplit]
  calc
    _ = ((∏ p ∈ S.filter (fun p => p ∈ T), a p) *
        (∏ p ∈ S.filter (fun p => p ∈ T), v p/a p)) *
          (∏ p ∈ S.filter (fun p => p ∉ T), a p) := by
      rw [hcancel]
    _ = _ := by ring

theorem squarefree_main_density (S : Finset ℕ) (v a : ℕ → ℝ)
    (ha : ∀ p ∈ S, a p ≠ 0) {l : ℕ} (hl : Squarefree l) (X : ℝ) :
    (∏ p ∈ S.filter (fun p => p ∈ l.primeFactors), v p) * (X/(l : ℝ)) *
        (∏ p ∈ S.filter (fun p => p ∉ l.primeFactors), a p) =
      X * (∏ p ∈ S, a p) *
        ∏ p ∈ l.primeFactors, (if p ∈ S then v p/a p else 1)/(p : ℝ) := by
  have hprod : (∏ p ∈ l.primeFactors, (p : ℝ)) = (l : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hl]
  rw [prod_div_distrib, hprod]
  calc
    _ = (X/(l : ℝ)) *
        ((∏ p ∈ S.filter (fun p => p ∈ l.primeFactors), v p) *
          (∏ p ∈ S.filter (fun p => p ∉ l.primeFactors), a p)) := by ring
    _ = _ := by rw [forced_prime_replacement S l.primeFactors v a ha]; ring

def kernel (S : Finset ℕ) (bad : ℕ → Bool) (p : ℕ) : ℝ :=
  if p ∈ S then B33AffineTiltLocal.normalizedKernel p (3/4) (bad p) else 1

theorem kernel_bounds (S : Finset ℕ) (bad : ℕ → Bool)
    (hS : ∀ p ∈ S, 1000 ≤ p) :
    (∀ p, (3/4 : ℝ) ≤ kernel S bad p ∧ kernel S bad p ≤ 1) ∧
      (∀ p ∈ S, kernel S bad p ≤ 751/1000) := by
  have hb (p : ℕ) (hp : p ∈ S) :=
    B33AffineTiltLocal.normalizedKernel_bounds (p := (p : ℝ))
      (by exact_mod_cast hS p hp) (bad p)
  constructor
  · intro p
    by_cases hp : p ∈ S
    · rw [kernel, if_pos hp]
      exact ⟨(hb p hp).1, (hb p hp).2.trans (by norm_num)⟩
    · simp only [kernel, if_neg hp]
      norm_num
  · intro p hp
    simpa only [kernel, if_pos hp] using (hb p hp).2

end
end B33AffineTiltKernel

end

section

namespace B33AffineSquare
open Finset B33ActualAffineWeight B33CRTWeightedSieve B33AffineProgression B33SieveInterval
open scoped Classical
noncomputable section

theorem sum_multiples_rescale (X k : ℕ) (hk : 0 < k) (F : ℕ → ℝ) :
    (∑ m ∈ (Ioc 0 X).filter (fun m => k ∣ m), F m) =
      ∑ y ∈ Ioc 0 (X/k), F (k*y) := by
  refine Finset.sum_bij' (fun m _ => m/k) (fun y _ => k*y) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm,hdiv⟩ := mem_filter.mp hm
    obtain ⟨hpos,hle⟩ := mem_Ioc.mp hm
    have he := Nat.mul_div_cancel' hdiv
    have hp : 0 < m/k := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,mul_zero] at he
      omega
    exact mem_Ioc.mpr ⟨hp,Nat.div_le_div_right hle⟩
  · intro y hy
    obtain ⟨hpos,hle⟩ := mem_Ioc.mp hy
    have hle' : k*y ≤ X := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hk).1 hle
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hk hpos,hle'⟩,dvd_mul_right _ _⟩
  · intro m hm
    exact Nat.mul_div_cancel' (mem_filter.mp hm).2
  · intro y _
    rw [mul_comm k y,Nat.mul_div_cancel _ hk]
  · intro m hm
    rw [Nat.mul_div_cancel' (mem_filter.mp hm).2]

theorem cutoff_square_expand (B : ℕ) (D : Finset ℕ) (c F : ℕ → ℝ) :
    (∑ b ∈ Ioc 0 B, F b*(∑ d ∈ D.filter (fun d => d ∣ b), c d)^2) =
      ∑ d ∈ D, ∑ e ∈ D, c d*c e*
        (∑ b ∈ (Ioc 0 B).filter (fun b => Nat.lcm d e ∣ b), F b) := by
  have hpoint (b : ℕ) :
      F b*(∑ d ∈ D.filter (fun d => d ∣ b), c d)^2 =
        ∑ d ∈ D, ∑ e ∈ D, if Nat.lcm d e ∣ b then c d*c e*F b else 0 := by
    rw [sum_filter,pow_two,sum_mul,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases hd : d ∣ b <;> by_cases he : e ∣ b <;>
      simp [Nat.lcm_dvd_iff,hd,he,mul_comm,mul_left_comm]
  simp_rw [hpoint]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [sum_filter,mul_sum,mul_ite,mul_zero]

def progressionMain (S : Finset ℕ) (v : ℝ) (N q B l : ℕ) : ℝ :=
  forced S v l*((B : ℝ)/(l : ℝ))*
    ∏ p ∈ S.filter (fun p => ¬p ∣ l), localMean p (factor v N q p)

def progressionError (S : Finset ℕ) (v : ℝ) (N q B l k : ℕ) : ℝ :=
  forced S v l*
    (sieveError (S.filter (fun p => ¬p ∣ l)) (pulled v N q l) (B/l) k+2)

theorem progression_bound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) (N q B l k : ℕ) (hl : 0 < l) :
    |(∑ b ∈ (Ioc 0 B).filter (fun b => l ∣ b), weight S v N q b)-
      progressionMain S v N q B l| ≤ progressionError S v N q B l k := by
  rw [sum_multiples_rescale B l hl]
  exact positive_progression S hS hv hv1 N q l B k hl

theorem affine_cutoff_square_main (S D : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) (N q B k : ℕ) (c : ℕ → ℝ)
    (hD : ∀ d ∈ D, 0 < d) :
    |(∑ b ∈ Ioc 0 B, weight S v N q b*
        (∑ d ∈ D.filter (fun d => d ∣ b), c d)^2)-
      (∑ d ∈ D, ∑ e ∈ D, c d*c e*progressionMain S v N q B (Nat.lcm d e))| ≤
      ∑ d ∈ D, ∑ e ∈ D, |c d*c e| *
        progressionError S v N q B (Nat.lcm d e) k := by
  let F (d e : ℕ) := ∑ b ∈ (Ioc 0 B).filter (fun b => Nat.lcm d e ∣ b),
    weight S v N q b
  let M (d e : ℕ) := progressionMain S v N q B (Nat.lcm d e)
  have hstep (d e : ℕ) (hd : d ∈ D) (he : e ∈ D) :
      |F d e-M d e| ≤ progressionError S v N q B (Nat.lcm d e) k := by
    exact progression_bound S hS hv hv1 N q B (Nat.lcm d e) k
      (Nat.lcm_pos (hD d hd) (hD e he))
  rw [cutoff_square_expand]
  change |(∑ d ∈ D, ∑ e ∈ D, c d*c e*F d e)-
    (∑ d ∈ D, ∑ e ∈ D, c d*c e*M d e)| ≤ _
  simp_rw [← sum_sub_distrib,← mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun d hd => (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun e he => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hstep d e hd he) (abs_nonneg _)

end
end B33AffineSquare

end

section

namespace B33InverseTiltExpansion
open Finset B33ActualAffineWeight B33AffineProgression B33AffineSquare
open scoped Classical
noncomputable section

def divisor (T : Finset ℕ) : ℕ := ∏ p ∈ T, p

def omega (S : Finset ℕ) (b : ℕ) : ℕ := (S.filter (fun p => p ∣ b)).card

theorem divisor_pos (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) : 0 < divisor T :=
  prod_pos fun p hp => (hT p hp).pos

theorem divisor_dvd_iff (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (b : ℕ) :
    divisor T ∣ b ↔ ∀ p ∈ T, p ∣ b := by
  constructor
  · intro hd p hp
    exact (dvd_prod_of_mem id hp).trans hd
  · intro hall
    by_cases hb : b = 0
    · simp [hb]
    · have he : (divisor T).primeFactors = T := Nat.primeFactors_prod hT
      have hs : (divisor T).primeFactors ⊆ b.primeFactors := by
        rw [he]
        intro p hp
        exact (Nat.mem_primeFactors_of_ne_zero hb).mpr ⟨hT p hp,hall p hp⟩
      have hh := (Nat.prod_primeFactors_dvd_iff (n := divisor T) hb).mpr hs
      rw [he] at hh
      exact hh

theorem divisor_injective (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Set.InjOn divisor (S.powerset : Set (Finset ℕ)) := by
  intro T hT V hV heq
  have ht : ∀ p ∈ T, p.Prime := fun p hp => hS p (mem_powerset.mp hT hp)
  have hv : ∀ p ∈ V, p.Prime := fun p hp => hS p (mem_powerset.mp hV hp)
  have hh := congrArg Nat.primeFactors heq
  simpa only [divisor,Nat.primeFactors_prod ht,Nat.primeFactors_prod hv] using hh

theorem small_products_card (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (D : ℕ) :
    (S.powerset.filter (fun T => divisor T ≤ D)).card ≤ D := by
  let A := S.powerset.filter (fun T => divisor T ≤ D)
  have hi : Set.InjOn divisor (A : Set (Finset ℕ)) :=
    (divisor_injective S hS).mono (by intro T hT; exact (mem_filter.mp hT).1)
  have hs : A.image divisor ⊆ Icc 1 D := by
    intro d hd
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hd
    obtain ⟨hTS,hTD⟩ := mem_filter.mp hT
    exact mem_Icc.mpr ⟨divisor_pos T (fun p hp => hS p (mem_powerset.mp hTS hp)),hTD⟩
  calc
    A.card = (A.image divisor).card := (card_image_of_injOn hi).symm
    _ ≤ (Icc 1 D).card := card_le_card hs
    _ = D := by simp

theorem power_expansion (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (w : ℝ) (b : ℕ) :
    w^(omega S b) = ∑ T ∈ S.powerset,
      if divisor T ∣ b then (w-1)^T.card else 0 := by
  have hprod : (∏ p ∈ S, if p ∣ b then w else 1) = w^(omega S b) := by
    simp [Finset.prod_ite,omega]
  rw [← hprod]
  calc
    _ = ∏ p ∈ S, (1+(if p ∣ b then w-1 else 0)) := by
      apply prod_congr rfl
      intro p hp
      split_ifs <;> ring
    _ = ∑ T ∈ S.powerset, ∏ p ∈ T, (if p ∣ b then w-1 else 0) := prod_one_add S
    _ = _ := by
      apply sum_congr rfl
      intro T hT
      have ht : ∀ p ∈ T, p.Prime := fun p hp => hS p (mem_powerset.mp hT hp)
      by_cases hd : divisor T ∣ b
      · rw [if_pos hd]
        calc
          _ = ∏ _p ∈ T, (w-1) := prod_congr rfl fun p hp =>
            if_pos ((divisor_dvd_iff T ht b).mp hd p hp)
          _ = _ := prod_const _
      · rw [if_neg hd]
        have hn : ¬∀ p ∈ T, p ∣ b := fun h => hd ((divisor_dvd_iff T ht b).mpr h)
        push_neg at hn
        obtain ⟨p,hp,hpb⟩ := hn
        exact prod_eq_zero hp (if_neg hpb)

theorem weight_factorization (S : Finset ℕ) (w : ℝ) (N q b : ℕ) :
    weight S w N q b = w^(omega S b)*weight S 1 N q b := by
  have hprod : (∏ p ∈ S, if p ∣ b then w else 1) = w^(omega S b) := by
    simp [Finset.prod_ite,omega]
  rw [← hprod,weight,weight,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hz : (b : ZMod p) = 0 ↔ p ∣ b := ZMod.natCast_eq_zero_iff b p
  by_cases hb : p ∣ b <;> simp [factor,hb,hz.mpr,hz.not.mpr]

theorem weighted_prefix_expansion (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (w : ℝ) (N q B : ℕ) :
    (∑ b ∈ Ioc 0 B, weight S w N q b) =
      ∑ T ∈ S.powerset, (w-1)^T.card*
        (∑ b ∈ (Ioc 0 B).filter (fun b => divisor T ∣ b), weight S 1 N q b) := by
  simp_rw [weight_factorization S w, power_expansion S hS w,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  simp only [sum_filter,mul_sum,ite_mul,zero_mul,mul_ite,mul_zero]

end
end B33InverseTiltExpansion

end

section

namespace B33InverseTiltRankin
open Finset B33InverseTiltExpansion B33AffineProgression B33AffineSquare
open scoped Classical
noncomputable section

theorem divisor_rpow (T : Finset ℕ) (s : ℝ) :
    (divisor T : ℝ)^s = ∏ p ∈ T, (p : ℝ)^s := by
  induction T using Finset.induction_on with
  | empty => simp [divisor]
  | @insert p T hp ih =>
    simp only [divisor,prod_insert hp,Nat.cast_mul]
    rw [Real.mul_rpow (Nat.cast_nonneg p) (by positivity)]
    exact congrArg (fun x : ℝ => (p : ℝ)^s*x) ih

theorem weighted_power_euler (S : Finset ℕ) (a s : ℝ) :
    (∑ T ∈ S.powerset, a^T.card*(divisor T : ℝ)^s) =
      ∏ p ∈ S, (1+a*(p : ℝ)^s) := by
  rw [prod_one_add]
  apply sum_congr rfl
  intro T hT
  rw [divisor_rpow,← prod_const a,← prod_mul_distrib]

theorem large_divisor_mass (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (D : ℕ) (hD : 0 < D) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) :
    (∑ T ∈ S.powerset.filter (fun T => D < divisor T), a^T.card/(divisor T : ℝ)) ≤
      (D : ℝ)^(-β)*Real.exp (a*∑ p ∈ S, (p : ℝ)^(-1+β)) := by
  let A := S.powerset.filter (fun T => D < divisor T)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hterm (T : Finset ℕ) (hT : T ∈ A) :
      a^T.card/(divisor T : ℝ) ≤
        (D : ℝ)^(-β)*(a^T.card*(divisor T : ℝ)^(-1+β)) := by
    have ht := mem_filter.mp hT
    have hp := divisor_pos T (fun p hp => hS p (mem_powerset.mp ht.1 hp))
    have hpR : (0 : ℝ) < divisor T := by exact_mod_cast hp
    have hle : (D : ℝ) ≤ divisor T := by exact_mod_cast ht.2.le
    have hpow : (divisor T : ℝ)^(-β) ≤ (D : ℝ)^(-β) :=
      Real.rpow_le_rpow_of_nonpos hDR hle (neg_nonpos.mpr hβ)
    have hexp : (divisor T : ℝ)^(-β)*(divisor T : ℝ)^(-1+β) =
        (divisor T : ℝ)⁻¹ := by
      rw [← Real.rpow_add hpR,show -β+(-1+β) = (-1 : ℝ) by ring,Real.rpow_neg_one]
    calc
      _ = (divisor T : ℝ)^(-β)*(a^T.card*(divisor T : ℝ)^(-1+β)) := by
        calc
          _ = a^T.card*((divisor T : ℝ)^(-β)*(divisor T : ℝ)^(-1+β)) := by rw [hexp]; ring
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
  have hsum : (∑ T ∈ A, a^T.card*(divisor T : ℝ)^(-1+β)) ≤
      ∑ T ∈ S.powerset, a^T.card*(divisor T : ℝ)^(-1+β) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  calc
    _ ≤ ∑ T ∈ A, (D : ℝ)^(-β)*(a^T.card*(divisor T : ℝ)^(-1+β)) := sum_le_sum hterm
    _ = (D : ℝ)^(-β)*(∑ T ∈ A, a^T.card*(divisor T : ℝ)^(-1+β)) := (mul_sum _ _ _).symm
    _ ≤ (D : ℝ)^(-β)*(∑ T ∈ S.powerset, a^T.card*(divisor T : ℝ)^(-1+β)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (D : ℝ)^(-β)*(∏ p ∈ S, (1+a*(p : ℝ)^(-1+β))) := by rw [weighted_power_euler]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∏ p ∈ S, Real.exp (a*(p : ℝ)^(-1+β)) := by
          apply prod_le_prod₀ (fun _ _ => by positivity)
          intro p hp
          simpa only [add_comm] using Real.add_one_le_exp (a*(p : ℝ)^(-1+β))
        _ = _ := by rw [← Real.exp_sum,mul_sum]

theorem rough_progression_upper (S : Finset ℕ) (N q B d : ℕ) (hd : 0 < d) :
    (∑ b ∈ (Ioc 0 B).filter (fun b => d ∣ b), weight S 1 N q b) ≤
      (B : ℝ)/(d : ℝ) := by
  rw [sum_multiples_rescale B d hd]
  have hweight (b : ℕ) : weight S 1 N q b ≤ 1 :=
    prod_le_one₀ (fun p hp => (B33ActualAffineWeight.factor_bounds (by norm_num)
      (by norm_num) N q p _).1) (fun p hp =>
        (B33ActualAffineWeight.factor_bounds (by norm_num) (by norm_num) N q p _).2)
  calc
    _ ≤ ∑ _y ∈ Ioc 0 (B/d), (1 : ℝ) := sum_le_sum fun y hy => hweight (d*y)
    _ = ((B/d : ℕ) : ℝ) := by simp
    _ ≤ _ := by
      apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
      exact_mod_cast Nat.div_mul_le_self B d

theorem large_prefix_tail (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (N q B D : ℕ) (hD : 0 < D) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) :
    (∑ T ∈ S.powerset.filter (fun T => D < divisor T), a^T.card*
      (∑ b ∈ (Ioc 0 B).filter (fun b => divisor T ∣ b), weight S 1 N q b)) ≤
        (B : ℝ)*(D : ℝ)^(-β)*Real.exp (a*∑ p ∈ S, (p : ℝ)^(-1+β)) := by
  calc
    _ ≤ ∑ T ∈ S.powerset.filter (fun T => D < divisor T),
        a^T.card*((B : ℝ)/(divisor T : ℝ)) := by
      apply sum_le_sum
      intro T hT
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha _)
      exact rough_progression_upper S N q B (divisor T)
        (divisor_pos T (fun p hp => hS p (mem_powerset.mp (mem_filter.mp hT).1 hp)))
    _ = (B : ℝ)*∑ T ∈ S.powerset.filter (fun T => D < divisor T),
        a^T.card/(divisor T : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro T hT
      ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (large_divisor_mass S hS D hD ha hβ)
        (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
      simpa only [mul_assoc] using hh

end
end B33InverseTiltRankin

end

section

namespace B33InverseTiltMoment
open Finset B33InverseTiltExpansion B33InverseTiltRankin B33AffineProgression
  B33AffineSquare B33ActualAffineWeight B33CRTWeightedSieve
open scoped Classical
noncomputable section

def mean (N q p : ℕ) : ℝ := localMean p (factor 1 N q p)

theorem divisor_reciprocal_product (T : Finset ℕ) (a : ℝ) :
    a^T.card/(divisor T : ℝ) = ∏ p ∈ T, a/(p : ℝ) := by
  simp only [div_eq_mul_inv]
  rw [prod_mul_distrib,prod_const,← Real.rpow_neg_one,divisor_rpow]
  simp only [Real.rpow_neg_one]

theorem progression_main_subset (S T : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hT : T ⊆ S) (N q B : ℕ) :
    progressionMain S 1 N q B (divisor T) =
      ((B : ℝ)/(divisor T : ℝ))*(∏ p ∈ S \ T, mean N q p) := by
  have ht : ∀ p ∈ T, p.Prime := fun p hp => hS p (hT hp)
  have hd : divisor T ≠ 0 := Nat.ne_of_gt (divisor_pos T ht)
  have he : (divisor T).primeFactors = T := Nat.primeFactors_prod ht
  have hfilter : S.filter (fun p => ¬p ∣ divisor T) = S \ T := by
    ext p
    by_cases hp : p ∈ S
    · have hpd : p ∣ divisor T ↔ p ∈ T := by
        have hh := Nat.mem_primeFactors_of_ne_zero (p := p) hd
        rw [he] at hh
        simpa only [hS p hp,true_and] using hh.symm
      simp only [mem_filter,mem_sdiff,hp,true_and,hpd]
    · simp [hp]
  simp only [progressionMain,forced,prod_const_one,one_mul,hfilter,mean]

theorem full_progression_main (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (a : ℝ) (N q B : ℕ) :
    (∑ T ∈ S.powerset, a^T.card*progressionMain S 1 N q B (divisor T)) =
      (B : ℝ)*∏ p ∈ S, (mean N q p+a/(p : ℝ)) := by
  have hterm (T : Finset ℕ) (hT : T ∈ S.powerset) :
      a^T.card*progressionMain S 1 N q B (divisor T) =
        (B : ℝ)*((∏ p ∈ T, a/(p : ℝ))*(∏ p ∈ S \ T, mean N q p)) := by
    rw [progression_main_subset S T hS (mem_powerset.mp hT),← divisor_reciprocal_product]
    ring
  calc
    _ = ∑ T ∈ S.powerset,
        (B : ℝ)*((∏ p ∈ T, a/(p : ℝ))*(∏ p ∈ S \ T, mean N q p)) :=
      sum_congr rfl hterm
    _ = (B : ℝ)*∏ p ∈ S, (a/(p : ℝ)+mean N q p) := by rw [prod_add,mul_sum]
    _ = _ := by simp only [add_comm]

theorem main_nonneg (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (N q B d : ℕ) : 0 ≤ progressionMain S 1 N q B d := by
  unfold progressionMain forced
  simp only [prod_const_one,one_mul]
  apply mul_nonneg (by positivity)
  apply prod_nonneg
  intro p hp
  exact (localMean_bounds (hS p (mem_filter.mp hp).1).pos (factor 1 N q p)
    (factor_bounds (by norm_num) (by norm_num) N q p)).1

theorem truncated_inverse_moment (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (N q B D k : ℕ) (hD : 0 < D) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) :
    (∑ b ∈ Ioc 0 B, weight S (1+a) N q b) ≤
      (B : ℝ)*(∏ p ∈ S, (mean N q p+a/(p : ℝ)))+
      (∑ T ∈ S.powerset.filter (fun T => divisor T ≤ D),
        a^T.card*progressionError S 1 N q B (divisor T) k)+
      (B : ℝ)*(D : ℝ)^(-β)*Real.exp (a*∑ p ∈ S, (p : ℝ)^(-1+β)) := by
  let A := S.powerset.filter (fun T => divisor T ≤ D)
  let Z := S.powerset.filter (fun T => D < divisor T)
  let F := fun T => a^T.card*
    (∑ b ∈ (Ioc 0 B).filter (fun b => divisor T ∣ b), weight S 1 N q b)
  let M := fun T => a^T.card*progressionMain S 1 N q B (divisor T)
  let E := fun T => a^T.card*progressionError S 1 N q B (divisor T) k
  have hpart : (∑ T ∈ A, F T)+(∑ T ∈ Z, F T) = ∑ T ∈ S.powerset, F T := by
    simpa only [not_le] using
      (sum_filter_add_sum_filter_not S.powerset (fun T => divisor T ≤ D) F)
  have hsmall : (∑ T ∈ A, F T) ≤ (∑ T ∈ A, M T)+(∑ T ∈ A, E T) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro T hT
    have ht : ∀ p ∈ T, p.Prime := fun p hp =>
      hS p (mem_powerset.mp (mem_filter.mp hT).1 hp)
    have hh := progression_bound S hS (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 1) N q B (divisor T) k (divisor_pos T ht)
    have hup : (∑ b ∈ (Ioc 0 B).filter (fun b => divisor T ∣ b), weight S 1 N q b) ≤
        progressionMain S 1 N q B (divisor T)+progressionError S 1 N q B (divisor T) k := by
      have hsub := (abs_le.mp hh).2
      linarith only [hsub]
    simpa only [F,M,E,mul_add] using mul_le_mul_of_nonneg_left hup (pow_nonneg ha T.card)
  have hmain : (∑ T ∈ A, M T) ≤ (B : ℝ)*∏ p ∈ S, (mean N q p+a/(p : ℝ)) := by
    rw [← full_progression_main S hS a N q B]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun T hT _ =>
      mul_nonneg (pow_nonneg ha _) (main_nonneg S hS N q B (divisor T)))
  have heq := weighted_prefix_expansion S hS (1+a) N q B
  rw [show (1+a)-1 = a by ring] at heq
  rw [heq,← hpart]
  have htail := large_prefix_tail S hS N q B D hD ha hβ
  exact (add_le_add hsmall htail).trans (by gcongr)

theorem main_euler_bound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (N q : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∏ p ∈ S, (mean N q p+a/(p : ℝ))) ≤
      Real.exp (-(1-a)*(∑ p ∈ S, (1 : ℝ)/(p : ℝ))+
        (∑ p ∈ S.filter (fun p => p ∣ N*q), (1 : ℝ)/(p : ℝ))) := by
  have hterm (p : ℕ) (hp : p ∈ S) :
      mean N q p+a/(p : ℝ) ≤
        Real.exp (-(1-a)/(p : ℝ)+(if p ∣ N*q then 1/(p : ℝ) else 0)) := by
    have he : mean N q p+a/(p : ℝ) =
        1+(-(1-a)/(p : ℝ)+(if p ∣ N*q then 1/(p : ℝ) else 0)) := by
      rw [mean,factor_mean (hS p hp)]
      split_ifs <;> ring
    rw [he]
    simpa only [add_comm] using Real.add_one_le_exp
      (-(1-a)/(p : ℝ)+(if p ∣ N*q then 1/(p : ℝ) else 0))
  calc
    _ ≤ ∏ p ∈ S, Real.exp (-(1-a)/(p : ℝ)+(if p ∣ N*q then 1/(p : ℝ) else 0)) := by
      apply prod_le_prod₀ _ hterm
      intro p hp
      exact add_nonneg ((localMean_bounds (hS p hp).pos (factor 1 N q p)
        (factor_bounds (by norm_num) (by norm_num) N q p)).1) (by positivity)
    _ = _ := by
      rw [← Real.exp_sum,sum_add_distrib,sum_filter,mul_sum]
      congr 2
      apply sum_congr rfl
      intro p hp
      ring

end
end B33InverseTiltMoment

end

section

namespace B33PrimeMertens
open Finset Filter
open scoped Classical
noncomputable section

def upto (K : ℕ) : Finset ℕ := (Ioc 0 K).filter Nat.Prime
def band (Z K : ℕ) : Finset ℕ := (Ioc Z K).filter Nat.Prime

theorem reciprocal_error : ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 2 ≤ K →
    |(∑ p ∈ upto K, (1 : ℝ)/(p : ℝ))-Real.log (Real.log (K : ℝ))| ≤ C := by
  obtain ⟨C,hC,hbound⟩ := Erdos12Proof.prime_reciprocal_error_bound
  refine ⟨C,hC,?_⟩
  intro K hK
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  simpa only [upto,Erdos12Proof.primeReciprocalSum,Nat.floor_natCast] using hbound K hKR

theorem reciprocal_band_eq {Z K : ℕ} (hZK : Z ≤ K) :
    (∑ p ∈ band Z K, (1 : ℝ)/(p : ℝ)) =
      (∑ p ∈ upto K, (1 : ℝ)/(p : ℝ))-(∑ p ∈ upto Z, (1 : ℝ)/(p : ℝ)) := by
  have he : upto Z ∪ band Z K = upto K := by
    ext p
    simp only [upto,band,mem_union,mem_filter,mem_Ioc]
    constructor
    · rintro (hp | hp)
      · exact ⟨⟨hp.1.1,hp.1.2.trans hZK⟩,hp.2⟩
      · exact ⟨⟨by omega,hp.1.2⟩,hp.2⟩
    · intro hp
      by_cases h : p ≤ Z
      · exact Or.inl ⟨⟨hp.1.1,h⟩,hp.2⟩
      · exact Or.inr ⟨⟨by omega,hp.1.2⟩,hp.2⟩
  have hd : Disjoint (upto Z) (band Z K) := by
    apply disjoint_left.mpr
    intro p hp hq
    have h1 := mem_Ioc.mp (mem_filter.mp hp).1
    have h2 := mem_Ioc.mp (mem_filter.mp hq).1
    omega
  rw [← he,sum_union hd]
  ring

theorem reciprocal_band_error : ∃ C : ℝ, 0 < C ∧ ∀ Z K : ℕ,
    2 ≤ Z → Z ≤ K →
    |(∑ p ∈ band Z K, (1 : ℝ)/(p : ℝ))-
      (Real.log (Real.log (K : ℝ))-Real.log (Real.log (Z : ℝ)))| ≤ C := by
  obtain ⟨C,hC,hbound⟩ := reciprocal_error
  refine ⟨2*C,by positivity,?_⟩
  intro Z K hZ hZK
  rw [reciprocal_band_eq hZK]
  have hx := abs_le.mp (hbound Z hZ)
  have hy := abs_le.mp (hbound K (hZ.trans hZK))
  apply abs_le.mpr
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem shifted_generator_mass : ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 2 ≤ K →
    ∀ S ⊆ upto K, ∀ β : ℝ, 0 ≤ β → β*Real.log K ≤ 1 →
    (∑ p ∈ S, (p : ℝ)^(-1+β)) ≤ Real.exp 1*(Real.log (Real.log (K : ℝ))+C) := by
  obtain ⟨C,hC,hbound⟩ := reciprocal_error
  refine ⟨C,hC,?_⟩
  intro K hK S hS β hβ hcut
  have hpoint (p : ℕ) (hp : p ∈ S) :
      (p : ℝ)^(-1+β) ≤ Real.exp 1/(p : ℝ) := by
    obtain ⟨hpK,hprime⟩ := mem_filter.mp (hS hp)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hpK' : (p : ℝ) ≤ K := by exact_mod_cast (mem_Ioc.mp hpK).2
    have hl := Real.log_le_log hp0 hpK'
    have hexp : Real.exp (Real.log p*β) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hl hβ]
    rw [Real.rpow_add hp0,Real.rpow_neg_one,Real.rpow_def_of_pos hp0]
    simpa only [div_eq_mul_inv,mul_comm] using
      mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hp0.le)
  calc
    _ ≤ ∑ p ∈ S, Real.exp 1/(p : ℝ) := sum_le_sum hpoint
    _ = Real.exp 1*(∑ p ∈ S, (1 : ℝ)/(p : ℝ)) := by simp only [mul_sum]; congr 1; ext p; ring
    _ ≤ Real.exp 1*(∑ p ∈ upto K, (1 : ℝ)/(p : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)) (Real.exp_pos 1).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (by have hh := (abs_le.mp (hbound K hK)).2; linarith)
      (Real.exp_pos 1).le

end
end B33PrimeMertens

end

section

namespace B33CopiedMertens
open Finset
open scoped Classical
noncomputable section

def primesUpTo (N : ℕ) : Finset ℕ := (range (N+1)).filter Nat.Prime
def primeReciprocalSum (N : ℕ) : ℝ := ∑ p ∈ primesUpTo N, (1 : ℝ)/(p : ℝ)
def mertensSecondConstant : ℝ := Mertens.M

theorem mem_primesUpTo {p N : ℕ} : p ∈ primesUpTo N ↔ p.Prime ∧ p ≤ N := by
  simp [primesUpTo,Nat.lt_succ_iff,and_comm]

theorem upto_eq_Ioc (N : ℕ) : primesUpTo N = (Ioc 0 N).filter Nat.Prime := by
  ext p
  simp only [primesUpTo,mem_filter,mem_range,mem_Ioc,Nat.lt_succ_iff]
  by_cases hp : p.Prime
  · simp only [hp,and_true]
    have hpos := hp.pos
    omega
  · simp only [hp,and_false]

theorem mertensSecond : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    |primeReciprocalSum ⌊x⌋₊-Real.log (Real.log x)-mertensSecondConstant| ≤ C/Real.log x := by
  let C := max 1 (Real.log 4+6+Mertens.E₁)
  refine ⟨C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  rw [primeReciprocalSum,upto_eq_Ioc]
  change |Mertens.E₂p x| ≤ C/Real.log x
  exact (Mertens.E₂p.abs_le hx).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) hlog.le)

end
end B33CopiedMertens

end

section

namespace B33MobiusReciprocalTail
open Complex Real Filter Set Asymptotics
open scoped Topology
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.RiemannZeta
noncomputable section

def coeff (n : ℕ) : ℂ := ((ArithmeticFunction.moebius n : ℤ) : ℂ)

theorem half_abscissa (hRH : RiemannHypothesis) :
    abscissaOfConvergence coeff ≤ (1/2 : ℝ) :=
  riemannHypothesisProp_iff_abscissaOfConvergence_moebius_le_half.mp
    (riemannHypothesisProp_iff_mathlib.mpr hRH)

private theorem zeta_regularized_one : riemannZeta₁ 1 = 1 := by
  have hev : (fun s : ℂ => (s-1)*riemannZeta s) =ᶠ[𝓝[≠] (1 : ℂ)] riemannZeta₁ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [riemannZeta_eq_inv_sub_mul hs,← mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hs),one_mul]
  have hc : Tendsto riemannZeta₁ (𝓝[≠] (1 : ℂ)) (𝓝 (riemannZeta₁ 1)) :=
    differentiable_riemannZeta₁_bridge.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hc (tendsto_sub_one_mul_riemannZeta.congr' hev)

theorem sum_at_one_zero (hRH : RiemannHypothesis) : dirichletSum coeff 1 = 0 := by
  let U : Set ℂ := {s : ℂ | 1/2 < s.re}
  let G : ℂ → ℂ := fun s => dirichletSum coeff s*riemannZeta₁ s
  have hsub : U ⊆ {s : ℂ | abscissaOfConvergence coeff < (s.re : EReal)} := by
    intro s hs
    exact lt_of_le_of_lt (half_abscissa hRH) (EReal.coe_lt_coe_iff.mpr hs)
  have hds : AnalyticOnNhd ℂ (dirichletSum coeff) U :=
    (dirichletSum_analyticOnNhd coeff).mono hsub
  have hz : AnalyticOnNhd ℂ riemannZeta₁ U :=
    (differentiable_riemannZeta₁_bridge.differentiableOn.analyticOnNhd isOpen_univ).mono
      (Set.subset_univ U)
  have hG : AnalyticOnNhd ℂ G U := hds.mul hz
  have hlin : AnalyticOnNhd ℂ (fun s : ℂ => s-1) U :=
    ((differentiable_id.sub_const (1 : ℂ)).differentiableOn.analyticOnNhd isOpen_univ).mono
      (Set.subset_univ U)
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt (1/2 : ℝ)).isPreconnected
  have htwo : (2 : ℂ) ∈ U := by simp [U]; norm_num
  have hev : G =ᶠ[𝓝 (2 : ℂ)] fun s : ℂ => s-1 := by
    have hopen : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (1 : ℝ) < ((2 : ℂ)).re)] with s hs
    have ha : LSeriesSummable coeff s := LSeriesSummable_moebius_iff.mpr hs
    have hds_eq : dirichletSum coeff s = LSeries coeff s := ha.dirichletSum_eq_LSeries
    have hL : LSeries coeff s = (riemannZeta s)⁻¹ := by
      change LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s = _
      exact LSeries_moebius_eq_inv_riemannZeta hs
    have hs1 : s ≠ 1 := fun h => by simp [h] at hs
    have hz1 : riemannZeta₁ s = (s-1)*riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs1,← mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hs1),one_mul]
    have hn : riemannZeta s ≠ 0 :=
      AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re hs
    dsimp only [G]
    rw [hds_eq,hL,hz1]
    field_simp [hn]
  have heq : Set.EqOn G (fun s : ℂ => s-1) U :=
    hG.eqOn_of_preconnected_of_eventuallyEq hlin hpre htwo hev
  have h1 : (1 : ℂ) ∈ U := by simp [U]; norm_num
  have hh := heq h1
  change dirichletSum coeff 1*riemannZeta₁ 1 = (1 : ℂ)-1 at hh
  simpa only [zeta_regularized_one,mul_one,sub_self] using hh

theorem reciprocal_partial_bound (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ,
      ‖dirichletPartialSum coeff 1 M‖ ≤ C*((M+1 : ℕ) : ℝ)^(-(1/4) : ℝ) := by
  have hab := half_abscissa hRH
  have hc0 : DirichletConvergesAt coeff (3/4 : ℂ) :=
    dirichletConvergesAt_of_abscissaOfConvergence_lt_re
      (lt_of_le_of_lt hab (EReal.coe_lt_coe_iff.mpr (by norm_num)))
  have hc1 : DirichletConvergesAt coeff (1 : ℂ) :=
    dirichletConvergesAt_of_abscissaOfConvergence_lt_re
      (lt_of_le_of_lt hab (EReal.coe_lt_coe_iff.mpr (by norm_num)))
  obtain ⟨B,hB,hbound⟩ := hc0.exists_bound
  refine ⟨2*B,by positivity,?_⟩
  intro M
  have hzero : Tendsto (dirichletPartialSum coeff 1) atTop (𝓝 0) := by
    simpa only [sum_at_one_zero hRH] using hc1.tendsto
  have hlim : Tendsto (fun N => ‖dirichletPartialSum coeff 1 N-
      dirichletPartialSum coeff 1 M‖) atTop (𝓝 ‖dirichletPartialSum coeff 1 M‖) := by
    simpa only [zero_sub,norm_neg] using (hzero.sub tendsto_const_nhds).norm
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop M] with N hMN
  have hdiff : ∀ k ∈ Finset.Icc M N,
      ‖dirichletPartialSum coeff (3/4 : ℂ) k-dirichletPartialSum coeff (3/4 : ℂ) M‖ ≤ 2*B := by
    intro k hk
    exact (norm_sub_le _ _).trans ((add_le_add (hbound k) (hbound M)).trans_eq (by ring))
  have hh := norm_dirichletPartialSum_sub_le coeff (s₀ := (3/4 : ℂ)) (s := (1 : ℂ))
    (by norm_num) hMN hdiff
  have hratio : ‖(1 : ℂ)-(3/4 : ℂ)‖/
      (((1 : ℂ)).re-((3/4 : ℂ)).re) = 1 := by norm_num [Complex.norm_def]
  have hexp : ((3/4 : ℂ)).re-((1 : ℂ)).re = -(1/4 : ℝ) := by norm_num
  rw [hratio,hexp,mul_one] at hh
  exact hh

theorem real_reciprocal_bound (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ,
      |∑ n ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius n : ℝ)/(n : ℝ)| ≤
        C*((M+1 : ℕ) : ℝ)^(-(1/4) : ℝ) := by
  obtain ⟨C,hC,hbound⟩ := reciprocal_partial_bound hRH
  refine ⟨C,hC,?_⟩
  intro M
  have he : dirichletPartialSum coeff 1 M =
      ((∑ n ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius n : ℝ)/(n : ℝ) : ℝ) : ℂ) := by
    unfold dirichletPartialSum
    push_cast
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    simp [LSeries.term_of_ne_zero hn0,coeff]
  simpa only [he,Complex.norm_real,Real.norm_eq_abs] using hbound M

end
end B33MobiusReciprocalTail

end
