import Conjectures.Goldbach.FfsumOdd.CutGrowth
import Conjectures.Goldbach.FfsumOdd.PatternRows
import Conjectures.Goldbach.FfsumOdd.EdgeLaw
import Conjectures.Goldbach.FfsumOdd.PatternMoments
import Conjectures.Goldbach.FfsumOdd.RowTails
import Conjectures.Goldbach.FfsumOdd.WindowSupply
import Conjectures.Goldbach.FfsumOdd.RoughTools
import Conjectures.Goldbach.FfsumOdd.FieldAndSieve
import Conjectures.Goldbach.FfsumOdd.BandCover
import Conjectures.Goldbach.FfsumOdd.SignedSurface

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFModelFinal in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFModelPower

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k p : ℕ}

structure Range (Q n p : ℕ) : Prop where
  large : 12*(p+2) ≤ Q
  nLarge : Q ≤ n
  small : err (n/Q) ≤ (8/(Q:ℝ))^p
  tail : (n:ℝ)^2 * (1/3:ℝ)^(n/Q) ≤ (8/(Q:ℝ))^p

theorem eventual_range (hQ : 12*(p+2) ≤ Q) : ∀ᶠ n : ℕ in atTop, Range Q n p := by
  have hq : 0 < Q := by omega
  have hp : 0 < (8/(Q:ℝ))^p := by positivity
  filter_upwards [eventually_ge_atTop Q,
    (PolyBound.const 6).decay hq (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) hp,
    (PolyBound.arg.pow 2).decay hq (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) hp]
    with n hn he ht
  rw [abs_of_pos (by norm_num : (0:ℝ)<6)] at he
  rw [abs_of_nonneg (sq_nonneg _)] at ht
  exact ⟨hQ,hn,he,ht⟩

theorem Range.q (z : Range Q n p) : 8 ≤ Q := by have := z.large;omega

theorem Range.height (z : Range Q n p) : 1 ≤ n/Q :=
  Nat.div_pos z.nLarge (by have := z.q; omega)

theorem Range.block (z : Range Q n p) (hj : (n:ℝ)/4 ≤ j) :
    2*(n/Q:ℕ) ≤ (j:ℝ)*(8/(Q:ℝ)) := by
  have hq : 0 < Q := by have := z.q;omega
  have h₁ : (↑(n/Q):ℝ)*Q ≤ n := by exact_mod_cast Nat.div_mul_le_self n Q
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [h₁,hj]

theorem Range.smooth (z : Range Q n p) (hk : k ≤ p)
    (hj : (n:ℝ)/4 + (k:ℝ)*(n/Q:ℕ) ≤ j) :
    S (n/Q) j ≤ (8/(Q:ℝ))^k := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero]
    exact (density_bounds _ _).2
  | succ k ih =>
    have hq : 8 ≤ (Q:ℝ) := by exact_mod_cast z.q
    have hn : (0:ℝ)<n := by
      have hp := z.nLarge
      exact_mod_cast (show 0 < n by have := z.q; omega)
    rw [Nat.cast_succ,add_mul,one_mul] at hj
    have hky : 0 ≤ (k:ℝ)*(n/Q:ℕ) := by positivity
    have hy : n/Q ≤ j := by exact_mod_cast (show ((n/Q:ℕ):ℝ) ≤ j by linarith)
    have hu := smooth_step (B := (8/(Q:ℝ))^k) hy (fun i hi _ => by
      have hi' : ((j-n/Q:ℕ):ℝ) ≤ i := by exact_mod_cast hi
      rw [Nat.cast_sub hy] at hi'
      exact ih (by omega) (by linarith))
    have hp : 0 ≤ (8/(Q:ℝ))^k := by positivity
    have he : err (n/Q) ≤ (n/Q:ℕ) * (8/(Q:ℝ))^k :=
      (z.small.trans (pow_le_pow_of_le_one (by positivity)
        (div_le_one_of_le₀ hq (by positivity)) (show k ≤ p by omega))).trans
          (le_mul_of_one_le_left hp (by exact_mod_cast z.height))
    have hw := z.block (j := j) (by linarith)
    apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ) by linarith)
    rw [pow_succ',← mul_assoc]
    linarith only [hu,he,mul_le_mul_of_nonneg_right hw hp]

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFModelPower

section FFModelLong

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k p : ℕ}

theorem Range.clear (z : Range Q n p) :
    (n:ℝ)/4 + ((p:ℝ)+2)*(n/Q:ℕ) ≤ (n:ℝ)/3 := by
  have hi : 12 * (p+2)*(n/Q) ≤ n := (Nat.mul_le_mul_right (n/Q) z.large).trans
    (by rw [mul_comm Q]; exact Nat.div_mul_le_self n Q)
  have hh : (12:ℝ)*(p+2:ℝ)*(n/Q:ℕ) ≤ n := by exact_mod_cast hi
  linarith

theorem Range.signed (z : Range Q n p) (hj : (n:ℝ)/3 ≤ j) :
    n * |signedR (n/Q) j| ≤ 6*(8/(Q:ℝ))^p := by
  have hn : (8:ℝ) ≤ n := by exact_mod_cast z.q.trans z.nLarge
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (show j ≠ 0 by rintro rfl;norm_num at hj;linarith)
  rw [Nat.cast_succ] at hj
  have ht : (1:ℝ) ≤ (n/Q:ℕ) := by exact_mod_cast z.height
  have h₀ : 0 ≤ (p:ℝ)*(n/Q:ℕ) := by positivity
  have hy : n/Q ≤ i := by
    exact_mod_cast (show ((n/Q:ℕ):ℝ) ≤ i by linarith [z.clear])
  have he := z.smooth (j := i-n/Q) (le_refl p) (by
    rw [Nat.cast_sub hy]
    linarith only [z.clear,ht,hj])
  have hs := signed_abs hy
  linarith only [he,hs,z.small,
    mul_le_mul_of_nonneg_right hj (abs_nonneg (signedR (n/Q) (i+1)))]

theorem Range.avoids (z : Range Q n p) (hd : d ≤ n) (hi : i ≤ d)
    (hj : (n:ℝ)/3 ≤ j) (ha : E ∈ modelSet (n/Q) i) :
    d * |Degree.avoid (n/Q) j E| ≤ 7*(8/(Q:ℝ))^p := by
  have he : |Degree.avoid (n/Q) j E| ≤ |signedR (n/Q) j| + i*(1/3)^(n/Q) := by
    have hs := abs_sub (signedR (n/Q) j) (signedR (n/Q) j - Degree.avoid (n/Q) j E)
    rw [sub_sub_cancel] at hs
    exact hs.trans (add_le_add_right (avoid_error ha j) _)
  have hy : (i:ℝ)*(1/3)^(n/Q) ≤ (n:ℝ)*(1/3)^(n/Q) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi.trans hd) (by positivity)
  refine (mul_le_mul (by exact_mod_cast hd : (d:ℝ) ≤ n) (he.trans (add_le_add_right hy _))
    (abs_nonneg _) (by positivity)).trans ?_
  linarith only [z.signed hj,z.tail]

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFModelLong

section FFModelGrade

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k p : ℕ}

theorem Range.grade (z : Range Q n p) (hd : n-1 ≤ d) (hd' : d ≤ n)
    (hi : i ≤ d) (hb : Growth 8 2 b) (hs : ∀ S, b S ≠ 0 → mass (normDeg d) S ≤ 6/10) :
    d * |paired (n/Q) i (d-i) (signedMark b)| ≤
      14 * (8/(Q:ℝ))^p * mean (n/Q) (colors 8) i := by
  have hn : (6:ℝ) ≤ n := by exact_mod_cast (show 6 ≤ n by have := z.q.trans z.nLarge; omega)
  have hn' : (n:ℝ) ≤ d+1 := by exact_mod_cast (show n ≤ d+1 by omega)
  have hp : (0:ℝ) < d := by linarith
  rw [signed_pair,abs_div,abs_of_pos (by positivity : (0:ℝ)<(𝓺:ℝ)^i),mean,
    ← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le).trans ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun A ha => ?_
  rw [abs_mul,abs_mul,show |sign (factors A)| = 1 by simp [sign,abs_pow],one_mul,
    mul_comm |b (factors A)|,← mul_assoc]
  by_cases he : b (factors A) = 0
  · rw [he,abs_zero,mul_zero]
    unfold colors
    positivity
  have hu := hs _ he
  rw [mass_sample d ha] at hu
  have hj : (n:ℝ)/3 ≤ ((d-i:ℕ):ℝ) := by
    rw [Nat.cast_sub hi]
    linarith only [(div_le_iff₀ hp).mp hu,hn,hn']
  exact (mul_le_mul (z.avoids hd' hi hj ha) (hb _) (abs_nonneg _) (by positivity)).trans_eq
    (by ring)

theorem Range.cost (z : Range Q n p) (hd : n-1 ≤ d) (hd' : d ≤ n)
    (hb : Growth 8 2 b) (hs : ∀ S, b S ≠ 0 → mass (normDeg d) S ≤ 6/10) :
    |model (n/Q) d (Pattern.signed b)| ≤ 14 * (8/(Q:ℝ))^p * (3*Q:ℝ)^8 := by
  have hq : 0 < Q := by have := z.q; omega
  have hp : (0:ℝ)<d := by exact_mod_cast (show 0 < d by have := z.q.trans z.nLarge; omega)
  rw [signed_split,model_split,abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun i hi => z.grade hd hd' (Nat.le_of_lt_succ (mem_range.mp hi)) hb hs).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ((colors_bound z.height 8 d).trans ?_) (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    (by linarith only [quotient_ratio hq z.height hd',show (1:ℝ) ≤ Q by exact_mod_cast hq]) _

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFModelGrade

section PatternEdgeScreen

/-!
# 有限层分块筛

对每个大素数块应用近似联合矩的上、下夹逼。小素数中的线性因子
预先处理，因此每块只付统一的常数四。测试族的个数通过把素因子集合
送到它们的乘积来控制。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical SuperPolyChar2.Part52DyadicModel SuperPolyChar2.Part52JointBinBound

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C E : ℝ} {S B D G R : Finset Poly} {z : ℕ}

/-- 限制到一处分块筛所需的测试族大小。 -/
theorem test_number (z k : ℕ) (hz : 1 ≤ z) :
    (Sieve.tests (range (z+1)) (bin tinyProduct z) k).card ≤ 𝓺^(OddGoldbach.budget z k + 1) := by
  have key (D : Finset Poly) (hD : D ∈ Sieve.tests (range (z+1)) (bin tinyProduct z) k) :
      primeFamily D ∧ (modulus D).natDegree ≤ OddGoldbach.budget z k := by
    obtain ⟨hd,hc⟩ := mem_filter.mp hD
    rw [part_all,larger] at hd
    have hh := mem_powerset.mp hd
    have hf := monic_family (hh.trans sdiff_subset)
    exact ⟨hf,(modulus_degree hf).trans_le ((sum_le_sum_of_subset subset_union_right).trans
      (degree_cost z k D hh hc hz))⟩
  rw [← card_vectors]
  apply card_le_card_of_injOn modulus
  · intro D hd
    obtain ⟨hf,he⟩ := key D hd
    rw [mem_coe,mem_vectors,degree_eq_natDegree (modulus_monic hf).ne_zero]
    exact_mod_cast Nat.lt_succ_of_le he
  · intro D hd B hb h
    apply Finset.val_injective
    exact (product_factors (key D hd).1).symm.trans
      ((congrArg normalizedFactors h).trans (product_factors (key B hb).1))

/-- 一切线性素数和其他素数合在一起，正好得到完整的通过条件。 -/
theorem total_eq (hz : 1 ≤ z) (S : Finset Poly) (F : Poly) (u v d : ℕ) (c : Poly → ℝ) :
    Sieve.total (larger z) (universeAt S u d) (ticket F v c (primeSet tinyCut))
      (reject F (larger z)) = ∑ A ∈ S, tested F A u v d (primeSet z) (c A) := by
  have clean (x : Triple) : Disjoint (reject F (larger z) x) (larger z) ↔
      passed (larger z) F (x.2.2*x.2.1) := by
    rw [disjoint_left]
    simp only [reject,mem_filter,passed]
    grind
  have pair (W : Poly) : passed (primeSet z) F W ↔
      passed (primeSet tinyCut) F W ∧ passed (larger z) F W := by
    have hh : primeSet tinyCut ∪ larger z = primeSet z := union_sdiff_of_subset (tiny_subset hz)
    exact (congrArg (fun B => passed B F W) hh.symm).to_iff.trans
      (by simp only [passed,forall_mem_union])
  simp only [Sieve.total,universeAt,sum_product,ticket,Sieve.clean,clean,tested,pair]
  refine sum_congr rfl fun A _ => sum_congr rfl fun Y _ => sum_congr rfl fun J _ => ?_
  by_cases hh : passed (larger z) F (J*Y) <;> simp [hh]

/-- 联合矩的绝对误差，包括测试数和失败事件展开的代价。 -/
def absoluteLoss (n L s z k : ℕ) : ℝ :=
  (1+((z:ℝ)+1)*2) * (𝓺:ℝ)^(OddGoldbach.budget z k + 1) * (2^OddGoldbach.budget z k * testLoss n L s (OddGoldbach.budget z k))

/-- 分块筛的相对误差与绝对误差之和。 -/
def overallLoss (S : Finset Poly) (F : Poly) (n r L s z k : ℕ) : ℝ :=
  initial S n r * likelihood F (primeSet z) * rate 4 k + absoluteLoss n L s z k

namespace Prepared

variable (m : Prepared F S N L n u v r d i s z (OddGoldbach.budget z k))

include m in
/-- 对任意行符号，筛后的完整样本都逼近同一主项。 -/
theorem screen (c : Poly → ℝ) (hc : ∀ A ∈ S, |c A| ≤ 1) :
    |(∑ A ∈ S, tested F A u v d (primeSet z) (c A)) -
      initial S n r * likelihood F (primeSet z)| ≤ overallLoss S F n r L s z k := by
  have hw (x : Triple) (hx : x ∈ universeAt S u d) : 0 ≤ ticket F v c (primeSet tinyCut) x := by
    unfold ticket
    split
    · exact signedWeight_pos (hc _ (mem_product.mp hx).1) _
    · exact le_rfl
  have hZ := mul_nonneg (initial_nonneg m.moduli n)
    (likelihood_nonneg F (monic_family (Subset.refl (primeSet tinyCut))))
  have hE := mul_nonneg (show (0:ℝ) ≤ 2^OddGoldbach.budget z k by positivity)
    (testLoss_nonneg n L s (OddGoldbach.budget z k))
  have h := Sieve.approx_sieve (range (z+1)) (bin tinyProduct z)
    (fun _ _ _ _ h => bins_disjoint _ _ h) k (rejection F) (rejection_nonneg F)
    (fun _ _ _ h => rejection_half F h) (by norm_num : (0:ℝ) ≤ 4)
    (fun j _ => rejection_bin F z j) (universeAt S u d) (ticket F v c (primeSet tinyCut))
    (reject F (larger z)) hZ hw hE
  rw [part_all] at h
  have hh := h fun D hd hg => m.joint_bound c hc hd (degree_cost z k D hd hg m.pos)
  have hh' : likelihood F (primeSet tinyCut) * Sieve.model (larger z) (rejection F) =
      likelihood F (primeSet z) := (likelihood_join F sdiff_disjoint.symm).trans
        (congrArg _ (union_sdiff_of_subset (tiny_subset m.pos)))
  rw [total_eq m.pos,mul_assoc (initial S n r),hh',card_range,Nat.cast_add,Nat.cast_one] at hh
  refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) hE))
  exact_mod_cast test_number z k m.pos

end Prepared

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeScreen

section PatternEdgeRowLoss

/-!
# 逐行绝对值的恢复

在每一行中选择莫比乌斯和的符号。取这一组系数及其负系数分别使用
非负筛估计，两次的共同主项完全抵消，差恰为行绝对值之和的两倍。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical SuperPolyChar2.Part52DyadicModel SuperPolyChar2.Part52JointBinBound

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C E : ℝ} {S B D G R : Finset Poly} {z : ℕ}

/-- 行实值的符号，零时任选正号。 -/
def orient (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- 行符号的绝对值等于一。 -/
theorem abs_orient (x : ℝ) : |orient x| = 1 := by unfold orient; split <;> norm_num

/-- 行符号乘回原始行值等于其绝对值。 -/
theorem orient_mul (x : ℝ) : orient x * x = |x| := by
  by_cases h : 0 ≤ x
  · simp [orient,h,abs_of_nonneg h]
  · simp [orient,h,abs_of_neg (not_le.mp h)]

/-- 所有局部通过条件正好给出两侧粗糙。 -/
theorem passed_full (F W : Poly) (z : ℕ) :
    passed (primeSet z) F W ↔ rough z W ∧ rough z (F-W) := by
  simp only [passed,rough,forall_and]

/-- 两个加权和相减得到原始行。 -/
theorem row_difference (F A : Poly) (u v d z : ℕ) (c : ℝ) :
    tested F A u v d (primeSet z) c - tested F A u v d (primeSet z) (-c) =
      2 * (c * factorRow F A z u v d) := by
  rw [factorRow,sum_comm (s:=monics u)]
  simp only [tested,← sum_sub_distrib,mul_sum,passed_full,fits,and_assoc]
  refine sum_congr rfl fun Y _ => sum_congr rfl fun J _ => ?_
  unfold signedWeight
  split <;> ring

/-- 边缘带固定次数的有限形式，只剩相对和绝对误差参数的选择。 -/
theorem Prepared.signed_rows (m : Prepared F S N L n u v r d i s z (OddGoldbach.budget z k)) :
    (∑ A ∈ S, |factorRow F A z u v d|) ≤ overallLoss S F n r L s z k := by
  let c (A : Poly) := orient (factorRow F A z u v d)
  have hp := abs_le.mp (m.screen c (fun A _ => (abs_orient _).le))
  have hm := abs_le.mp (m.screen (fun A => -c A) (fun A _ => by simp [c,abs_orient]))
  have he : (∑ A ∈ S, tested F A u v d (primeSet z) (c A)) -
      (∑ A ∈ S, tested F A u v d (primeSet z) (-c A)) =
      2 * ∑ A ∈ S, |factorRow F A z u v d| := by
    simp only [← sum_sub_distrib,row_difference,c,orient_mul,mul_sum]
  linarith only [he,hp.2,hm.1]

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeRowLoss

section PatternEdgeDensity

/-!
# 主项中的四个密度因子

模数本身粗糙贡献一个密度因子。其余三个因子分别来自 Y 可逆和
JY 与 F−JY 的联合筛选。以有限乘积的奇异因子为尺度，主项至多为
该尺度乘以筛阈值的负四次方及一个固定常数。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical SuperPolyChar2.Part52DyadicModel SuperPolyChar2.Part52JointBinBound

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C E : ℝ} {S B D G R : Finset Poly} {z : ℕ}

/-- 粗糙模数的一层不超过对应无符号粗糙密度。 -/
theorem initial_bound (n : ℕ) (hz : 0 < z) (hr : 0 < r)
    (hs : S ⊆ (monics r).filter (rough z)) : initial S n r * z ≤ (𝓺:ℝ)^(n-1) := by
  have h₁ : (∑ A ∈ S, fraction (factors A)) ≤ (((monics r).filter (rough z)).card:ℝ) := by
    refine (sum_le_sum fun A hA =>
      (fraction_bounds (factor_family (mem_monics.mp (mem_filter.mp (hs hA)).1).1)).2).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast card_le_card hs
  have h₂ := Degree.R_crude hz hr
  unfold Degree.R Degree.density at h₂
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul] at h₂
  have h₃ := (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg z)).trans h₂
  rw [initial,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))

/-- 全体通过概率等于一个欧拉乘积与两个禁值的乘积。 -/
theorem likelihood_full (z : ℕ) (F : Poly) :
    likelihood F (primeSet z) = euler z * avoid z F := by
  unfold likelihood chance
  rw [prod_mul_distrib]
  rfl

/-- 主项上界，不需要知道粗糙密度的渐近常数。 -/
theorem baseline_bound (hz : 1 ≤ z) (hr : 0 < r) (hn : z ≤ n)
    (hs : S ⊆ (monics r).filter (rough z)) (F : Poly) :
    initial S n r * likelihood F (primeSet z) * (z:ℝ)^4 ≤ 2 * (𝓺:ℝ)^(n-1) * singular n F := by
  have he := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (euler_pos z).le).trans (euler_upper z)
  have hq := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg z) (le_add_of_nonneg_right zero_le_one) 2)
    (avoid_positive z F).le).trans (avoid_upper z F)
  have hu : avoid z F * (z:ℝ)^2 ≤ 2 * singular n F := by
    linarith only [hq,singular_tail_lower hz hn F,singular_pos z F]
  have hj := mul_le_mul (initial_bound n hz hr hs) he
    (mul_nonneg (euler_pos z).le (Nat.cast_nonneg _)) (by positivity)
  have ht := mul_le_mul hj hu (mul_nonneg (avoid_positive z F).le (sq_nonneg _)) (by positivity)
  rw [likelihood_full]
  linarith only [ht]

/-- 参数 Q 对应的主项，去除筛阈值的取整。 -/
theorem relative_bound {Q : ℕ} (hz : 1 ≤ z) (hr : 0 < r) (hn : z ≤ n)
    (hs : S ⊆ (monics r).filter (rough z)) (hq : n ≤ 2*Q*z) (F : Poly) :
    initial S n r * likelihood F (primeSet z) * (n:ℝ)^4 ≤
      (𝓺:ℝ)^(n-1)*singular n F*(32*(Q:ℝ)^4) := by
  have hq' : (n:ℝ) ≤ 2*Q*z := by exact_mod_cast hq
  have hi := initial_nonneg (hs.trans (filter_subset _ _)) n
  have h₁ := likelihood_nonneg F (monic_family (Subset.refl (primeSet z)))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hq' 4)
    (mul_nonneg hi h₁)).trans ?_
  rw [mul_pow,mul_left_comm _ ((2*(Q:ℝ))^4)]
  exact (mul_le_mul_of_nonneg_left (baseline_bound hz hr hn hs F) (by positivity)).trans_eq (by ring)

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeDensity

section PatternEdgeAbsolute

/-!
# 固定参数后的绝对误差

设筛预算至多一个整数单位 U，短多项式的除子函数至多 (𝓺:ℝ)^U。
二十个单位的频谱节省足以吸收标签、失败展开、全部测试模数以及
除数损失。最后用一个单位吸收预先指定的常数和次数的有限次幂。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical SuperPolyChar2.Part52DyadicModel SuperPolyChar2.Part52JointBinBound

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C E : ℝ} {S B D G R : Finset Poly} {z : ℕ}

variable {U Q K : ℕ}

/-- 固定指数节省中的纯幂次比较。 -/
theorem exponent_cost (hU : 1 ≤ U) (hn : 20*U ≤ n-1) (ht : t ≤ U) :
    (𝓺:ℝ)^U * ((𝓺:ℝ)^(t+1) * 2^t * (((𝓺:ℝ)^U)^4 * (𝓺:ℝ)^(1+t) * (𝓺:ℝ)^(n-1-20*U))) ≤ (𝓺:ℝ)^(n-1) := by
  refine le_trans (b := (𝓺:ℝ)^U * ((𝓺:ℝ)^(t+1) * (𝓺:ℝ)^t * (((𝓺:ℝ)^U)^4 *
      (𝓺:ℝ)^(1+t) * (𝓺:ℝ)^(n-1-20*U)))) ?_ ?_
  · gcongr
    linarith [order_ge_real]
  · simp only [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ order_gt_one_real.le (by omega)

/-- 所有显式多项式因子统一压到一个六次幂。 -/
theorem polynomial_cost (hn : 1 ≤ n) (hz : z ≤ n) (Q K : ℕ) :
    8 * (1+((z:ℝ)+1)*2) * (2*(n:ℝ)+7) * ((n:ℝ)^4 * (Q:ℝ)^K) ≤
      360 * (Q:ℝ)^K * (n:ℝ)^6 := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (z:ℝ) ≤ n := by exact_mod_cast hz
  have ha : 1+((z:ℝ)+1)*2 ≤ 5*n := by linarith
  have hb : 2*(n:ℝ)+7 ≤ 9*n := by linarith
  refine le_trans (b:=8 * (5*(n:ℝ)) * (9*n) * ((n:ℝ)^4 * (Q:ℝ)^K)) ?_ (le_of_eq (by ring))
  gcongr

/-- 完整绝对误差不超过归一化目标的一半。 -/
theorem absolute_bound (hU : 1 ≤ U) (hn : 20*U ≤ n-1) (hz : z ≤ n)
    (ht : OddGoldbach.budget z k ≤ U) (hp : 360 * Q^K * n^6 ≤ 𝓺^U) (F : Poly) :
    absoluteLoss n (𝓺^U) (20*U) z k * ((n:ℝ)^4 * (Q:ℝ)^K) ≤
      (𝓺:ℝ)^(n-1) * singular n F / 2 := by
  have ht' : 360 * (Q:ℝ)^K * (n:ℝ)^6 ≤ (𝓺:ℝ)^U := by exact_mod_cast hp
  have hb := (polynomial_cost (by omega : 1 ≤ n) hz Q K).trans ht'
  let t := OddGoldbach.budget z k
  have hh := (mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ (𝓺:ℝ)^(t+1) * 2^t *
      (((𝓺:ℝ)^U)^4 * (𝓺:ℝ)^(1+t) * (𝓺:ℝ)^(n-1-20*U)) by positivity)).trans (exponent_cost hU hn ht)
  have he : 8 * (absoluteLoss n (𝓺^U) (20*U) z k * ((n:ℝ)^4 * (Q:ℝ)^K)) ≤ 𝓺^(n-1) := by
    refine le_trans (le_of_eq ?_) hh
    unfold absoluteLoss testLoss t
    rw [Nat.cast_pow]
    ring
  linarith only [he,mul_le_mul_of_nonneg_left (singular_lower n F)
    (show (0:ℝ) ≤ (𝓺:ℝ)^(n-1) by positivity)]

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeAbsolute

section PatternEdgeGeometry

/-!
# 边缘带中保留指数余量

取一个远小于网格严格余量的整数单位 U。小模数最多使用一个单位，
双线性和与完全和均保留二十个单位的节省。把原先的实数条件先化为
整数线性不等式，随后所有舍入和截断差均可在自然数上直接检查。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical SuperPolyChar2.Part52DyadicModel SuperPolyChar2.Part52JointBinBound

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C E : ℝ} {S B D G R : Finset Poly} {z : ℕ}

variable {U : ℕ}

/-- 用于测量指数节省的固定分母。 -/
def divisorScale : ℕ := 100000000000000000000000000000

/-- 以整数记录边缘带需要的几条严格余量。 -/
structure Region (n u v r d i U : ℕ) : Prop where
  unit : 1 ≤ U
  full : 100000000000000000000000000000*U ≤ n
  side : Side n u v r d i
  order : u ≤ v+1
  upper : 1000*v ≤ 501*n
  room₁ : 2*n+300*U+30 ≤ 5*u
  room₂ : 5*n+300*U+30 ≤ 6*v+5*u
  room₃ : 6*n+300*U+30 ≤ 8*v+5*u

/-- 原始实数余量足以覆盖三条独立整数不等式。 -/
theorem region (hU : 1 ≤ U) (hN : divisorScale*U ≤ n) (he : Side n u v r d i)
    (ho : (u:ℝ) ≤ v+1) (hl : (6+Degree.margin)*n ≤ 8*(v:ℝ)+5*(u:ℝ)+13)
    (hv : (v:ℝ) ≤ 501/1000*n) (hh : (v:ℝ) ≤ 1/2*n ∨ 45/100*n ≤ (u:ℝ)+1) :
    Region n u v r d i U := by
  unfold divisorScale at hN
  have h₁ : (1:ℝ) ≤ U := by exact_mod_cast hU
  have h₂ : 100000000000000000000000000000*(U:ℝ) ≤ n := by exact_mod_cast hN
  have h₃ : (6:ℝ)*n+300*U+30 ≤ 8*(v:ℝ)+5*(u:ℝ) := by
    norm_num [Degree.margin,Grid.q,Grid.D] at hl
    linarith only [h₁,h₂,hl]
  have h₄ : (1000:ℝ)*v ≤ 501*(n:ℝ) := by linarith only [hv]
  refine ⟨hU,hN,he,by exact_mod_cast ho,by exact_mod_cast h₄,?_,?_,by exact_mod_cast h₃⟩
  · have h : (2:ℝ)*n+300*U+30 ≤ 5*(u:ℝ) := by
      rcases hh with h|h <;> linarith only [h₁,h₂,h₃,h]
    exact_mod_cast h
  · have h : (5:ℝ)*n+300*U+30 ≤ 6*(v:ℝ)+5*(u:ℝ) := by
      by_cases h : (v:ℝ) ≤ 1/2*n
      · linarith only [h₃,h]
      · rcases hh with h'|h' <;> linarith only [h₁,h₂,h,h']
    exact_mod_cast h

/-- 固定筛模数的自由窗口满足短窗口、长变量与双线性和全部条件。 -/
theorem Region.allowed (m : Region n u v r d i U) (ht : t ≤ U) :
    0 < n ∧ 0 < r ∧ i+t ≤ u ∧ 1+t ≤ d ∧
      Arc (4*n) r d (r-(u-i-t)) (20*U) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := m
  rcases h₃ with ⟨rfl,hv,hu⟩|⟨rfl,hv,hu⟩
  · exact ⟨by omega,by omega,by omega,by omega,by constructor <;> omega⟩
  · exact ⟨by omega,by omega,by omega,by omega,by constructor <;> omega⟩

/-- 在粗糙模数上，任意一组通过条件只用到互素的小模数。 -/
theorem Region.prepare (m : Region n u v r d i U) (hz : 1 ≤ z) (ht : t ≤ U)
    (hf : monicAt n F) (hl : DivisorBound (4*n) L) (hL : 4*n+2 ≤ L)
    (hs : ∀ A ∈ S, monicAt r A ∧ rough z A ∧ Squarefree A ∧ IsCoprime A F) :
    Prepared F S (4*n) L n u v r d i (20*U) z t := by
  refine ⟨hz,fun A hA => mem_monics.mpr (hs A hA).1,?_⟩
  intro B hb hd
  have hu := hd.trans ht
  have h₀ := m.unit
  obtain ⟨hn,_,hj,hy,ha⟩ := m.allowed hu
  refine ⟨hf,hn,m.side,⟨ha,modulus_monic (monic_family hb),by omega,hl,hL,?_⟩,
    fun A hA => (hs A hA).2.2.2,hj,hy⟩
  intro A hA
  obtain ⟨ha,hr,hq,_⟩ := hs A hA
  refine ⟨ha,(squarefree_iff_nodup_normalizedFactors ha.1.ne_zero).mp hq,?_⟩
  exact IsCoprime.prod_left fun P hp => (mem_primeSet.mp (hb hp)).2.1.coprime_iff_not_dvd.mpr
    (hr P (hb hp))

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeGeometry

section PatternEdgeRelative

/-!
# 筛的相对误差

每块的失败概率和有统一常数上界，分块筛误差因而随允许的截断深度
几何衰减。取深度为粗糙参数的一个固定小比例，就足以吸收任意预定次数
的参数损失。选择这个比例与之后取总次数趋于无穷互不干扰。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical SuperPolyChar2.Part52DyadicModel SuperPolyChar2.Part52JointBinBound

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C E : ℝ} {S B D G R : Finset Poly} {z : ℕ}

open Filter
open Degree (PolyBound)

variable {U Q K : ℕ}

/-- 每块概率之和至多四时，筛余项非负。 -/
theorem rate_four_pos (k : ℕ) : 0 ≤ rate 4 k := by
  unfold rate
  dsimp
  positivity

/-- 常数四时的几何上界。 -/
theorem rate_four :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, rate 4 k ≤ M*(1/2)^k := by
  let B : ℝ := (4/3)*Real.exp (4*4)
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨Real.exp B * B,by positivity,fun k => ?_⟩
  let E := B*(1/2:ℝ)^(2*k+2)
  have he : E ≤ B := mul_le_of_le_one_right hb (pow_le_one₀ (by norm_num) (by norm_num))
  have ht : E ≤ B*(1/2)^k := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hb
  change Real.exp E * E ≤ _
  rw [mul_assoc (Real.exp B)]
  exact mul_le_mul (Real.exp_le_exp.mpr he) ht (by unfold E; positivity) (by positivity)

/-- 粗糙参数足够大时，相对误差已小于指定多项式的倒数。 -/
theorem choose_depth (K D : ℕ) (hd : 0 < D) :
    ∀ᶠ Q : ℕ in atTop, 32*(Q:ℝ)^4 * (rate 4 (Q/D) * (Q:ℝ)^K) ≤ 1/2 := by
  obtain ⟨M,hm,h⟩ := rate_four
  have hp : PolyBound (fun Q => 32*(Q:ℝ)^4 * (Q:ℝ)^K * M) :=
    (((PolyBound.const 32).mul (PolyBound.arg.pow 4)).mul
      (PolyBound.arg.pow K)).mul (PolyBound.const M)
  filter_upwards [hp.decay hd (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (by norm_num : (0:ℝ) < 1/2)] with Q hQ
  rw [abs_of_nonneg (by positivity)] at hQ
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (h (Q/D)) (by positivity : 0 ≤ (Q:ℝ)^K)) (by positivity)).trans ?_
  linarith only [hQ]

/-- 两种独立误差各自占用目标的一半。 -/
theorem combined_bound (hU : 1 ≤ U) (hn : 20*U ≤ n-1)
    (ht : OddGoldbach.budget (n/Q) k ≤ U) (hp : 360 * Q^K * n^6 ≤ 𝓺^U)
    (hd : 32*(Q:ℝ)^4 * (rate 4 k * (Q:ℝ)^K) ≤ 1/2)
    (hq : 0 < Q) (hz : 1 ≤ n/Q) (hr : 0 < r)
    (hs : S ⊆ (monics r).filter (rough (n/Q))) (F : Poly) :
    overallLoss S F n r (𝓺^U) (20*U) (n/Q) k ≤
      (𝓺:ℝ)^(n-1)*singular n F / (n:ℝ)^4 / (Q:ℝ)^K := by
  have hn' : 0 < n := by omega
  have ho := Nat.div_le_self n Q
  have h₁ := absolute_bound hU hn ho ht hp F
  have h₂ := relative_bound hz hr ho hs (Degree.quotient_range hq hz) F
  have h₃ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg (rate_four_pos k)
    (show (0:ℝ) ≤ (Q:ℝ)^K by positivity))
  have h₄ := mul_le_mul_of_nonneg_left hd
    (mul_nonneg (show (0:ℝ) ≤ (𝓺:ℝ)^(n-1) by positivity) (singular_pos n F).le)
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),overallLoss]
  linarith only [h₁,h₃,h₄]

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeRelative

section PatternEdgeBound

/-!
# 边缘带的最终固定次数定理

先取粗糙参数 Q 充分大，使分块相对误差吸收任意指定的 Q 的幂次。
再固定 Q 令总次数趋于无穷，此时每个模数的除数损失和测试预算
都受到保留的指数余量控制。所有估计对两个端点方向同时成立。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical SuperPolyChar2.Part52DyadicModel SuperPolyChar2.Part52JointBinBound

noncomputable section

variable {A T P Q H J Y F W : Poly} {d b h k n u v r i j N L s t : ℕ}
  {C E : ℝ} {S B D G R : Finset Poly} {z : ℕ}

open Filter

variable {U Q K : ℕ}

/-- 选择截断深度的分母。 -/
def depthScale : ℕ := 32*divisorScale

/-- 深度与粗糙阈值的乘积足够小，任意通过测试只占一个单位。 -/
theorem budget_unit (hk : 1 ≤ k) (hQ : depthScale*k ≤ Q) (hz : Q*z ≤ n)
    (hu : 12 ≤ U) (hn : n ≤ 2*divisorScale*U) : OddGoldbach.budget z k ≤ U := by
  have hx : depthScale*(k*z) ≤ n := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right z hQ).trans hz
  have hj := Nat.mul_le_mul_right z hk
  rw [one_mul] at hj
  rw [OddGoldbach.budget,mul_assoc,add_mul]
  unfold depthScale divisorScale at hx
  unfold divisorScale at hn
  omega

/-- 固定参数后，需要的三条最终增长界。 -/
theorem eventual_cost (Q K : ℕ) :
    ∀ᶠ U : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ 2*divisorScale*U →
      DivisorBound (4*n) (𝓺^U) ∧ 4*n+2 ≤ 𝓺^U ∧ 360*Q^K*n^6 ≤ 𝓺^U := by
  filter_upwards [div_uniform (8*divisorScale),exp_uniform (2*divisorScale) 6 1,
    exp_uniform (2*divisorScale) (360*Q^K) 6] with U hd he hp n hn ht
  have ht' : 4*n ≤ (8*divisorScale)*U := by
    exact (Nat.mul_le_mul_left 4 ht).trans_eq (by ring)
  have he' := he n ht
  rw [pow_one] at he'
  refine ⟨?_,by omega,hp n ht⟩
  intro X hx hm B hb
  exact (divisor_loss (4*(8*divisorScale)) (4*n) X hx hm B hb).trans (hd _ ht')

/-- 边缘带行估计。每个模数单独取绝对值后，所得总和仍有任意幂次的节省。 -/
theorem edge_bound (K : ℕ) : EdgeEstimate K := by
  have hδ : 0 < divisorScale := by unfold divisorScale; norm_num
  have hΔ : 0 < depthScale := by unfold depthScale; positivity
  filter_upwards [eventually_ge_atTop depthScale,choose_depth K depthScale hΔ] with Q hQ he
  have hq : 0 < Q := hΔ.trans_le hQ
  have hk : 1 ≤ Q/depthScale := (Nat.le_div_iff_mul_le hΔ).mpr (by simpa using hQ)
  have hu := div_to_top divisorScale hδ
  filter_upwards [hu.eventually (eventually_ge_atTop 12),
    hu.eventually (eventual_cost Q K),(div_to_top Q hq).eventually (eventually_ge_atTop 1)]
    with n hU hCost hz F hf u v r d hside ho hl hv hh S hs
  let U := n/divisorScale
  have h₀ : 1 ≤ U := le_trans (by decide : 1 ≤ 12) hU
  have h₁ := Nat.mul_div_le n divisorScale
  have h₂ := Degree.quotient_range hδ h₀
  have hn : 20*U ≤ n-1 := by
    change divisorScale*U ≤ n at h₁
    unfold divisorScale at h₁
    omega
  have ht := budget_unit hk (Nat.mul_div_le Q depthScale) (Nat.mul_div_le n Q) hU h₂
  obtain ⟨hb,hL,hp⟩ := hCost n (by omega) h₂
  obtain ⟨i,hi⟩ : ∃ i, Side n u v r d i := by
    rcases hside with h|h
    · exact ⟨0,Or.inl ⟨rfl,h⟩⟩
    · exact ⟨1,Or.inr ⟨rfl,h⟩⟩
  have hg := region h₀ h₁ hi ho hl hv hh
  have hP := hg.prepare hz ht hf hb hL hs
  have hr := (hg.allowed (Nat.zero_le U)).2.1
  exact hP.signed_rows.trans (combined_bound h₀ hn ht hp he hq hz hr
    (fun A hA => mem_filter.mpr ⟨mem_monics.mpr (hs A hA).1,(hs A hA).2.1⟩) F)

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeBound

section PatternOriginApi

/-!
# 空标记的原始目标

对短端的所有首一多项式求和，两侧只要求粗糙。重因子由莫比乌斯函数
自动消去，公共因子在后续转入实测模型时另行控制。
-/

open Polynomial hiding wronskian
open Finset Filter UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked


noncomputable section

variable {A B C D E F G H I J K L M P Q R S W Y Z x y z : Poly}
  {a b c d e f h i j k l m n r s t u v N U T q : ℕ}
  {ε δ : ℝ}

/-- 两端在给定切分点上的双莫比乌斯符号。 -/
def duoSign (F P : Poly) : ℝ := μ P * μ (F-P)

/-- 双符号的模至多为一。 -/
theorem duoSign_le (F P : Poly) : |duoSign F P| ≤ 1 := by
  rw [duoSign,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mu_le _)).trans (mu_le _)

/-- 固定次数中没有外部因子时的筛后平均。 -/
def EmptyEstimate (K : ℕ) : Prop :=
  ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F →
    |∑ P ∈ monics (n-1), if rough (n/Q) P ∧ rough (n/Q) (F-P)
      then μ P * μ (F-P) else 0| ≤ (𝓺:ℝ)^(n-1)*singular n F / (n:ℝ)^2 / (Q:ℝ)^K

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginApi

section FFClosure

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}

variable {Γ : Pairing Poly Poly} {Z₀ ε : ℝ} {C : ℕ} {o : Bool}


theorem signed_rows (hrw : RowExtension) (ho : ∀ K, Unmarked.EmptyEstimate K) (hm : ModelEstimate) :
    SignedAnalytic := by
  have he : 0 < rowError := by norm_num [rowError,epsilon]
  have h₀ : OriginEstimate := ho
  filter_upwards [direct_transfer hrw h₀ hm,edge_transfer (Reciprocal.edge_bound 1) hm,
    erase_transfer hrw hm he,old_transfer hrw hm] with Q h₁ h₂ h₃ h₄
  filter_upwards [h₁,h₂,h₃,h₄] with n ha hb hc hd F hf o
  exact ⟨ha F hf o,hb F hf o,erase_of (hc F hf o),hd F hf o⟩

theorem mass_step (hrw : RowExtension) (ho : ∀ K, Unmarked.EmptyEstimate K) (hm : ModelEstimate) : Mass :=
  mass_of_signed (signed_rows hrw ho hm)

theorem all_steps (hrw : RowExtension) (ho : ∀ K, Unmarked.EmptyEstimate K) (hm : ModelEstimate) :
    Witnesses := consequences_of_signed (signed_rows hrw ho hm)

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFClosure

section FFModelFinal

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k p : ℕ}

theorem model_scale (hp : p = K+9) (hq : 0 < Q)
    (hl : 14*8^p*3^8/(Q:ℝ) ≤ 1) :
    14 * (8/(Q:ℝ))^p * (3*Q:ℝ)^8 ≤ 1/(Q:ℝ)^K := by
  have hpow : (Q:ℝ)^p = (Q:ℝ)^K*(Q:ℝ)^8*Q := by
    rw [hp,show K+9 = K+8+1 by omega,pow_succ,pow_add]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ (Q:ℝ)^K))
  rw [div_pow,mul_pow,hpow]
  field_simp

theorem independent : ModelEstimate := by
  intro K
  let p := K+9
  filter_upwards [eventually_ge_atTop (12*(p+2)),
    inv_limit (by norm_num : (0:ℝ)<1) (14*8^p*3^8)] with Q hQ hl
  filter_upwards [eventual_range hQ] with n z
  intro d hd hd' b hb hs
  exact (z.cost hd hd' hb hs).trans (model_scale rfl (by omega) hl)

theorem remaining (hrw : RowExtension) (ho : ∀ K, Unmarked.EmptyEstimate K) :
    Witnesses := all_steps hrw ho independent

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFModelFinal
