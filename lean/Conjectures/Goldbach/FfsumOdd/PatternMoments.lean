import Conjectures.Goldbach.FfsumOdd.RoughTools
import Conjectures.Goldbach.FfsumOdd.FieldAndSieve
import Conjectures.Goldbach.FqMonicThreeIrreducibles.HayesSpectralPart1
import Conjectures.Goldbach.FfsumOdd.Rectangle

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternSquarePrice in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternDensity

/-!
# 首一多项式上的离散粗糙与光滑密度

对次数 n，所有计数都除以 (𝓺:ℝ)^n。以下直接使用有限域上的对数导数卷积，
不把首一多项式换成随机置换。卷积中的非素幂项由冯·曼戈尔特权自动消去。
-/

namespace OddGoldbach.Pattern.Degree

open Polynomial Finset
open scoped Classical

noncomputable section

/-- 光滑表示每个首一不可约因子的次数均不超过 y。 -/
def smooth (y : ℕ) (F : Poly) : Prop :=
  ∀ P : Poly, P.Monic → Irreducible P → P ∣ F → P.natDegree ≤ y

/-- 次数恰为 n 的首一多项式满足给定性质的比例。 -/
def density (A : Poly → Prop) (n : ℕ) : ℝ :=
  (((monics n).filter A).card : ℝ) / (𝓺:ℝ)^n

/-- 同一集合按冯·曼戈尔特权求和后的比例。 -/
def logWeight (A : Poly → Prop) (n : ℕ) : ℝ :=
  ((∑ F ∈ (monics n).filter A, von F : ℕ) : ℝ) / (𝓺:ℝ)^n

/-- 粗糙正密度，允许大素因子重复。 -/
def R (y : ℕ) := density (rough y)

/-- 光滑正密度。 -/
def S (y : ℕ) := density (smooth y)

/-- 粗糙正密度的对数导数系数。 -/
def rLog (y : ℕ) := logWeight (rough y)

/-- 光滑正密度的对数导数系数。 -/
def sLog (y : ℕ) := logWeight (smooth y)

/-- 光滑性对乘法完全分解。 -/
theorem smooth_mul {y : ℕ} {F G : Poly} : smooth y (F*G) ↔ smooth y F ∧ smooth y G := by
  constructor
  · intro h
    exact ⟨fun P hm hi hp => h P hm hi (dvd_mul_of_dvd_left hp _),
      fun P hm hi hp => h P hm hi (dvd_mul_of_dvd_right hp _)⟩
  · rintro ⟨hf,hg⟩ P hm hi hp
    exact (hi.prime.dvd_or_dvd hp).elim (hf P hm hi) (hg P hm hi)

/-- 粗糙性对乘法完全分解。 -/
theorem rough_mult {y : ℕ} {F G : Poly} : rough y (F*G) ↔ rough y F ∧ rough y G := by
  constructor
  · intro h
    exact ⟨fun P hp hP => h P hp (dvd_mul_of_dvd_left hP _),
      fun P hp hP => h P hp (dvd_mul_of_dvd_right hP _)⟩
  · rintro ⟨hf,hg⟩ P hp h
    exact ((mem_primeSet.mp hp).2.1.prime.dvd_or_dvd h).elim (hf P hp) (hg P hp)

/-- 任意首一子集的比例介于零和一之间。 -/
theorem density_bounds (A : Poly → Prop) (n : ℕ) : 0 ≤ density A n ∧ density A n ≤ 1 := by
  unfold density
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast (card_le_card (filter_subset A (monics n))).trans_eq (card_monics n)

/-- 粗糙正密度非负。 -/
theorem R_nonneg (y n : ℕ) : 0 ≤ R y n := (density_bounds _ _).1

/-- 光滑正密度非负。 -/
theorem S_nonneg (y n : ℕ) : 0 ≤ S y n := (density_bounds _ _).1

/-- 冯·曼戈尔特加权密度非负。 -/
theorem log_nonneg (A : Poly → Prop) (n : ℕ) : 0 ≤ logWeight A n := by
  unfold logWeight
  positivity

/-- 正次数上，冯·曼戈尔特加权比例至多为一。 -/
theorem log_le (A : Poly → Prop) {n : ℕ} (hn : 0 < n) : logWeight A n ≤ 1 := by
  unfold logWeight
  apply (div_le_one (by positivity)).mpr
  have h := sum_le_sum_of_subset (f := von) (filter_subset A (monics n))
  exact_mod_cast h.trans_eq (von_total n hn)

/-- 次数不超过门槛时，任何首一多项式都光滑。 -/
theorem all_smooth {n y : ℕ} (h : n ≤ y) : (monics n).filter (smooth y) = monics n := by
  apply filter_true_of_mem
  intro F hf P _ _ hp
  obtain ⟨hm,hd⟩ := mem_monics.mp hf
  exact (natDegree_le_of_dvd hp hm.ne_zero).trans (hd.le.trans h)

/-- 光滑密度在门槛及以下恰为一。 -/
theorem S_short {n y : ℕ} (h : n ≤ y) : S y n = 1 := by
  rw [S,density,all_smooth h,card_monics,Nat.cast_pow,div_self (by positivity)]

/-- 光滑对数导数在正次数且门槛及以下恰为一。 -/
theorem sLog_short {n y : ℕ} (hn : 0 < n) (h : n ≤ y) : sLog y n = 1 := by
  rw [sLog,logWeight,all_smooth h,von_total n hn,Nat.cast_pow,div_self (by positivity)]

/-- 常数一总是粗糙的。 -/
theorem R_zero (y : ℕ) : R y 0 = 1 := by
  have he : monics 0 = {1} := by
    ext F
    rw [mem_monics,mem_singleton]
    exact ⟨fun h => eq_one_of_monic_natDegree_zero h.1 h.2,by rintro rfl; exact ⟨monic_one,natDegree_one⟩⟩
  have ho : rough y 1 := fun P hp hd => (mem_primeSet.mp hp).2.1.not_isUnit (isUnit_of_dvd_one hd)
  have hf : ({1} : Finset Poly).filter (rough y) = {1} := by
    refine filter_true_of_mem fun F hF => ?_
    rw [mem_singleton.mp hF]
    exact ho
  simp [R,density,he,hf]

/-- 门槛及以下正次数不可能粗糙。 -/
theorem no_rough {n y : ℕ} (hn : 0 < n) (h : n ≤ y) :
    (monics n).filter (rough y) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro F hf
  obtain ⟨hf,hr⟩ := mem_filter.mp hf
  obtain ⟨hm,hd⟩ := mem_monics.mp hf
  obtain ⟨P,hP,hi,hp⟩ := exists_monic_irreducible_factor F
    (not_isUnit_of_natDegree_pos F (by omega))
  exact hr P (mem_primeSet.mpr ⟨hP,hi,(natDegree_le_of_dvd hp hm.ne_zero).trans (by omega)⟩) hp

/-- 粗糙密度的初始零段。 -/
theorem R_short {n y : ℕ} (hn : 0 < n) (h : n ≤ y) : R y n = 0 := by
  simp [R,density,no_rough hn h]

/-- 粗糙对数导数的初始零段。 -/
theorem rLog_short {n y : ℕ} (hn : 0 < n) (h : n ≤ y) : rLog y n = 0 := by
  simp [rLog,logWeight,no_rough hn h]

/-- 将已核验的复数完全乘性卷积应用于集合的零一指示函数。 -/
private theorem raw_recurrence (A : Poly → Prop) (h : ∀ F G, A (F*G) ↔ A F ∧ A G) (n : ℕ) :
    n * ((monics n).filter A).card =
      ∑ j ∈ Icc 1 n, (∑ P ∈ (monics j).filter A, von P) * ((monics (n-j)).filter A).card := by
  let w : Poly → ℂ := fun F => if A F then 1 else 0
  have hw (F G : Poly) (_ : F.Monic) (_ : G.Monic) : w (F*G) = w F * w G := by
    by_cases hf : A F <;> by_cases hg : A G <;> simp [w,h,hf,hg]
  have he := FqMonicThree.TrueL.convolution_exact (𝓚) w hw n
  have hc (i : ℕ) : ∑ F ∈ monics i, w F = (((monics i).filter A).card:ℂ) := by
    simp only [w,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hv (i : ℕ) : ∑ F ∈ monics i, (von F:ℂ)*w F =
      ((∑ F ∈ (monics i).filter A, von F : ℕ):ℂ) := by
    rw [Nat.cast_sum]
    simp only [w,mul_ite,mul_one,mul_zero,sum_filter]
  have hvon (F : Poly) : FqMonicThree.TracePolynomial.polyMangoldt (𝓚) F = von F := rfl
  simp only [monicDegree_eq,hvon,hc,hv] at he
  exact_mod_cast he.symm

/-- 归一化消去两个因子的三次幂，得到离散的实数递推。 -/
theorem recurrence (A : Poly → Prop) (h : ∀ F G, A (F*G) ↔ A F ∧ A G) (n : ℕ) :
    (n:ℝ) * density A n = ∑ j ∈ Icc 1 n, logWeight A j * density A (n-j) := by
  have he := congrArg (Nat.cast : ℕ → ℝ) (raw_recurrence A h n)
  simp only [Nat.cast_sum,Nat.cast_mul] at he
  unfold density logWeight
  rw [← mul_div_assoc,he,sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [div_mul_div_comm,← pow_add,Nat.add_sub_of_le (mem_Icc.mp hj).2,Nat.cast_sum]

/-- 粗糙密度的精确离散递推。 -/
theorem R_rec (y n : ℕ) : (n:ℝ) * R y n = ∑ j ∈ Icc 1 n, rLog y j * R y (n-j) :=
  recurrence (rough y) (fun _ _ => rough_mult) n

/-- 光滑密度的精确离散递推。 -/
theorem S_rec (y n : ℕ) : (n:ℝ) * S y n = ∑ j ∈ Icc 1 n, sLog y j * S y (n-j) :=
  recurrence (smooth y) (fun _ _ => smooth_mul) n

end

end OddGoldbach.Pattern.Degree

end PatternDensity

section PatternLargePart

/-!
# 粗糙除子的 Möbius 和

每个非零首一多项式有唯一的最大粗糙除子，它是全部大次数素因子的乘积，
重数保留。于是原多项式所有首一粗糙除子的 Möbius 和恰好检测光滑性。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

noncomputable section

/-- 规范分解的多重集与首一不可约因子等价。 -/
theorem normalized_mem {D P : Poly} (hd : D.Monic) :
    P ∈ normalizedFactors D ↔ P.Monic ∧ Irreducible P ∧ P ∣ D :=
  (Multiset.mem_toFinset).symm.trans (mem_factors hd.ne_zero)

/-- 粗糙性在规范因子多重集上的描述。 -/
theorem rough_iff {D : Poly} (hd : D.Monic) (y : ℕ) :
    rough y D ↔ ∀ P ∈ normalizedFactors D, y < P.natDegree := by
  constructor
  · intro h P hp
    obtain ⟨hm,hi,hh⟩ := (normalized_mem hd).mp hp
    exact lt_of_not_ge fun he => h P (mem_primeSet.mpr ⟨hm,hi,he⟩) hh
  · intro h P hp hh
    obtain ⟨hm,hi,he⟩ := mem_primeSet.mp hp
    exact he.not_gt (h _ ((normalized_mem hd).mpr ⟨hm,hi,hh⟩))

/-- 大素因子的乘积。 -/
def roughPart (y : ℕ) (F : Poly) : Poly := (largePart y F).prod

/-- 大素因子的乘积仍为首一。 -/
theorem roughPart_monic (y : ℕ) (F : Poly) : (roughPart y F).Monic := by
  have hm := monic_multiset_prod_of_monic (largePart y F) (fun P => P)
    (fun P hp => factor_monic (A := F) (Multiset.mem_filter.mp hp).1)
  simpa only [Multiset.map_id',roughPart] using hm

/-- 对大素因子部分重新分解得到原来的过滤多重集。 -/
theorem roughPart_factors (y : ℕ) (F : Poly) :
    normalizedFactors (roughPart y F) = largePart y F := by
  have h (P : Poly) (hp : P ∈ largePart y F) : P ∈ normalizedFactors F :=
    (Multiset.mem_filter.mp hp).1
  rw [roughPart,normalizedFactors_prod_eq _ (fun P hp => irreducible_of_normalized_factor P (h P hp))]
  exact (Multiset.map_congr (f := normalize) (g := fun x => x) rfl
    (fun P hp => (factor_monic (h P hp)).normalize_eq_self)).trans (Multiset.map_id' _)

/-- 大素因子部分按定义粗糙。 -/
theorem roughPart_rough (y : ℕ) (F : Poly) : rough y (roughPart y F) := by
  rw [rough_iff (roughPart_monic _ _),roughPart_factors]
  exact fun _ hp => (Multiset.mem_filter.mp hp).2

/-- 大素因子部分整除原多项式。 -/
theorem roughPart_dvd {F : Poly} (hf : F.Monic) (y : ℕ) : roughPart y F ∣ F := by
  exact (Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)).trans
    (monic_factorization hf).dvd

/-- 首一因子整除粗糙部分恰好等价于它是粗糙除子。 -/
theorem dvd_roughPart {F D : Poly} (hf : F.Monic) (hd : D.Monic) (y : ℕ) :
    D ∣ roughPart y F ↔ rough y D ∧ D ∣ F := by
  constructor
  · intro h
    exact ⟨fun P hp hc => roughPart_rough y F P hp (hc.trans h),h.trans (roughPart_dvd hf y)⟩
  · rintro ⟨hr,h⟩
    -- 多重集过滤保留 D 的全部素因子及其重数。
    have hm := (dvd_iff_normalizedFactors_le_normalizedFactors hd.ne_zero hf.ne_zero).mp h
    have hl := Multiset.filter_le_filter (fun P : Poly => y < P.natDegree) hm
    rw [Multiset.filter_eq_self.mpr ((rough_iff hd y).mp hr)] at hl
    exact (monic_factorization hd).symm.dvd.trans (Multiset.prod_dvd_prod_of_le hl)

/-- 粗糙部分为一当且仅当原多项式光滑。 -/
theorem roughPart_one {F : Poly} (hf : F.Monic) (y : ℕ) : roughPart y F = 1 ↔ smooth y F := by
  constructor
  · intro he P hm hi hp
    by_contra! hu
    have hh : P ∈ largePart y F :=
      Multiset.mem_filter.mpr ⟨(normalized_mem hf).mpr ⟨hm,hi,hp⟩,hu⟩
    rw [← roughPart_factors,he,normalizedFactors_one] at hh
    exact Multiset.notMem_zero _ hh
  · intro h
    have he : largePart y F = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro P hp
      obtain ⟨hh,hu⟩ := Multiset.mem_filter.mp hp
      obtain ⟨hm,hi,hd⟩ := (normalized_mem hf).mp hh
      exact hu.not_ge (h _ hm hi hd)
    rw [roughPart,he,Multiset.prod_zero]

/-- 所有次数不超过 n 的首一粗糙多项式。 -/
def roughBox (y n : ℕ) : Finset Poly := (polyBox n).filter fun D => D.Monic ∧ rough y D

/-- 粗糙多项式盒的成员条件。 -/
theorem mem_roughBox {D : Poly} {y n : ℕ} :
    D ∈ roughBox y n ↔ D.natDegree ≤ n ∧ D.Monic ∧ rough y D := by
  rw [roughBox,mem_filter,mem_polyBox]

/-- 首一粗糙除子的 Möbius 和恰是光滑性指示函数。 -/
theorem sum_rough_divisors {F : Poly} {n : ℕ} (hf : F ∈ monics n) (y : ℕ) :
    ∑ D ∈ (roughBox y n).filter (fun D => D ∣ F), μ D = if smooth y F then 1 else 0 := by
  obtain ⟨hm,hd⟩ := mem_monics.mp hf
  refine Eq.trans (b := if roughPart y F = 1 then (1:ℝ) else 0) ?_ ?_
  swap
  · simp only [roughPart_one hm y]
  refine moebius_divisors (roughPart_monic y F) _ fun D => ?_
  rw [mem_filter,mem_roughBox]
  constructor
  · rintro ⟨⟨_,hD,hr⟩,h⟩
    exact ⟨hD,(dvd_roughPart hm hD y).mpr ⟨hr,h⟩⟩
  · rintro ⟨hD,h⟩
    obtain ⟨hr,hf'⟩ := (dvd_roughPart hm hD y).mp h
    exact ⟨⟨(natDegree_le_of_dvd hf' hm.ne_zero).trans hd.le,hD,hr⟩,hf'⟩

end

end OddGoldbach.Pattern.Degree

end PatternLargePart

section PatternMoebius

/-!
# 粗糙带符号密度及其精确前缀和

把一个粗糙除子与任意首一余因子相乘，在固定次数上重新按乘积汇总。
对不带限制的余因子得到光滑正密度，对同样粗糙的余因子得到卷积单位元。
所有除子重数都由乘法消去律精确处理。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

/-- 带符号的粗糙密度。非无平方部分的 Möbius 权本身为零。 -/
def signedR (y n : ℕ) : ℝ := (∑ D ∈ (monics n).filter (rough y), μ D) / (𝓺:ℝ)^n

/-- 将粗糙盒按次数分层。 -/
theorem roughBox_grade (y n : ℕ) (f : Poly → ℝ) :
    ∑ D ∈ roughBox y n, f D =
      ∑ i ∈ range (n+1), ∑ D ∈ (monics i).filter (rough y), f D := by
  have hm (D : Poly) (hd : D ∈ roughBox y n) : D.natDegree ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_roughBox.mp hd).1)
  rw [← sum_fiberwise_of_maps_to (g := fun D : Poly => D.natDegree) hm]
  refine sum_congr rfl fun i hi => sum_congr ?_ fun _ _ => rfl
  ext D
  simp only [mem_filter,mem_roughBox,mem_monics]
  have hin := Nat.le_of_lt_succ (mem_range.mp hi)
  exact ⟨fun h => ⟨⟨h.1.2.1,h.2⟩,h.1.2.2⟩,
    fun h => ⟨⟨h.1.2.le.trans hin,h.1.1,h.2⟩,h.1.2⟩⟩

/-- 在固定的首一粗糙除子 D 上建立余因子与倍数的双射。 -/
theorem multiple_count {A : Poly → Prop} {y i n : ℕ} {D : Poly}
    (ha : ∀ D G, rough y D → (A (D*G) ↔ A G))
    (hi : i ≤ n) (hd : D ∈ (monics i).filter (rough y)) :
    (((monics n).filter A).filter fun F => D ∣ F).card = ((monics (n-i)).filter A).card := by
  obtain ⟨hd,hr⟩ := mem_filter.mp hd
  obtain ⟨hm,he⟩ := mem_monics.mp hd
  have hs : ((monics (n-i)).filter A).image (fun G => D*G) =
      ((monics n).filter A).filter fun F => D ∣ F := by
    ext F
    simp only [mem_image,mem_filter,mem_monics]
    constructor
    · rintro ⟨G,⟨⟨hg,hk⟩,hw⟩,rfl⟩
      refine ⟨⟨⟨hm.mul hg,?_⟩,(ha _ _ hr).mpr hw⟩,dvd_mul_right _ _⟩
      rw [natDegree_mul hm.ne_zero hg.ne_zero,he,hk,Nat.add_sub_of_le hi]
    · rintro ⟨⟨⟨hf,hk⟩,hw⟩,G,rfl⟩
      have hg := hm.of_mul_monic_left hf
      rw [natDegree_mul hm.ne_zero hg.ne_zero,he] at hk
      exact ⟨G,⟨⟨hg,by omega⟩,(ha _ _ hr).mp hw⟩,rfl⟩
  rw [← hs,card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hm.ne_zero h)]

/-- 固定次数上按除子和按完整乘积计算同一个加权和。 -/
private theorem divisor_reindex {A : Poly → Prop} {y : ℕ}
    (ha : ∀ D G, rough y D → (A (D*G) ↔ A G)) (n : ℕ) :
    ∑ F ∈ (monics n).filter A, (if smooth y F then (1:ℝ) else 0) =
      ∑ i ∈ range (n+1), (∑ D ∈ (monics i).filter (rough y), μ D) *
        (((monics (n-i)).filter A).card:ℝ) := by
  calc
    _ = ∑ F ∈ (monics n).filter A, ∑ D ∈ roughBox y n, if D ∣ F then μ D else 0 := by
      refine sum_congr rfl fun F hf => ?_
      rw [← sum_filter,sum_rough_divisors (mem_filter.mp hf).1]
    _ = _ := by
      rw [sum_comm,roughBox_grade]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_mul]
      refine sum_congr rfl fun D hd => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,multiple_count ha (Nat.le_of_lt_succ (mem_range.mp hi)) hd,
        mul_comm]

/-- 除以三的 n 次幂后得到统一的卷积公式。 -/
theorem signed_convolution {A : Poly → Prop} {y : ℕ}
    (ha : ∀ D G, rough y D → (A (D*G) ↔ A G)) (n : ℕ) :
    ∑ i ∈ range (n+1), signedR y i * density A (n-i) =
      (∑ F ∈ (monics n).filter A, (if smooth y F then (1:ℝ) else 0)) / (𝓺:ℝ)^n := by
  rw [divisor_reindex ha n,sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [signedR,density,div_mul_div_comm,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

/-- 余因子不受约束时，粗糙带符号密度前缀和恰等于光滑密度。 -/
theorem signed_prefix (y n : ℕ) : ∑ i ∈ range (n+1), signedR y i = S y n := by
  have h := signed_convolution (y := y) (A := fun _ => True) (fun _ _ _ => Iff.rfl) n
  have he (m : ℕ) : density (fun _ => True) m = 1 := by
    simp only [density,filter_true,card_monics,Nat.cast_pow,div_self (show (𝓺:ℝ)^m ≠ 0 by positivity)]
  simp only [he,mul_one,filter_true] at h
  rw [h,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

/-- 正次数的带符号密度是光滑密度的一次离散差分。 -/
theorem signed_succ (y n : ℕ) : signedR y (n+1) = S y (n+1) - S y n := by
  rw [← signed_prefix,← signed_prefix,sum_range_succ,add_sub_cancel_left]

/-- 同时粗糙和光滑的首一多项式只能是常数一。 -/
theorem rough_smooth_degree {F : Poly} {y : ℕ}
    (hr : rough y F) (hs : smooth y F) : F.natDegree = 0 := by
  by_contra! h
  obtain ⟨P,hP,hi,hp⟩ := exists_monic_irreducible_factor F
    (not_isUnit_of_natDegree_pos F (Nat.pos_of_ne_zero h))
  exact hr P (mem_primeSet.mpr ⟨hP,hi,hs P hP hi hp⟩) hp

/-- 余因子也要求粗糙时，带符号与正密度卷积恰等于单位元。 -/
theorem signed_inverse (y n : ℕ) :
    ∑ i ∈ range (n+1), signedR y i * R y (n-i) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · have hu : signedR y 0 = 1 := by simpa using (signed_prefix y 0).trans (S_short (Nat.zero_le _))
    simp [hn,hu,R_zero]
  have ha (D G : Poly) (hd : rough y D) : rough y (D*G) ↔ rough y G := by
    rw [rough_mult,and_iff_right hd]
  unfold R
  rw [signed_convolution ha n,ite_eq_right hn]
  refine (div_eq_zero_iff.mpr (Or.inl (sum_eq_zero fun F hf => ?_)))
  obtain ⟨hf,hr⟩ := mem_filter.mp hf
  obtain ⟨_,he⟩ := mem_monics.mp hf
  exact ite_eq_right fun h => hn (he.symm.trans (rough_smooth_degree hr h))

end

end OddGoldbach.Pattern.Degree

end PatternMoebius

section PatternRough

/-!
# 粗糙正密度的离散 Buchstab 界

写 P(m) = ∑_{k<m} R(k)。对数导数递推给 n R(n) ≤ P(n−y)。
先用 1/y 的逐点粗界得到 y ≤ m ≤ 2y 上的 P(m) ≤ m/y。此区间内
它至多为 2(m+y)/(3y)，此后利用同一递推归纳延续后一条直线。
该方法在所有有限次数上成立，无需连续密度近似。
-/

namespace OddGoldbach.Pattern.Degree

open Finset

noncomputable section

/-- 正密度的前缀和，不含上端点。 -/
def P (y m : ℕ) : ℝ := ∑ k ∈ range m, R y k

/-- 递推的首个差分。 -/
theorem P_succ (y m : ℕ) : P y (m+1) = P y m + R y m := sum_range_succ _ _

/-- 把卷积中超过门槛的次数反向编号。 -/
theorem reflect (f : ℕ → ℝ) (n y : ℕ) :
    ∑ j ∈ Icc (y+1) n, f (n-j) = ∑ k ∈ range (n-y), f k := by
  refine sum_bij' (fun j _ => n-j) (fun k _ => n-k) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_Icc] at hj
    rw [mem_range]
    omega
  · intro k hk
    rw [mem_range] at hk
    rw [mem_Icc]
    omega
  · intro j hj
    rw [mem_Icc] at hj
    omega
  · intro k hk
    rw [mem_range] at hk
    omega
  · intros
    rfl

/-- 丢掉大于 y 的冯·曼戈尔特比例后，得到粗糙密度递推的上界。 -/
theorem R_step (y n : ℕ) : (n:ℝ) * R y n ≤ P y (n-y) := by
  rw [R_rec,P,← reflect]
  calc
    _ = ∑ j ∈ Icc (y+1) n, rLog y j * R y (n-j) := by
      symm
      refine sum_subset (Icc_subset_Icc (by omega) le_rfl) ?_
      intro j hj hn
      rw [mem_Icc] at hj hn
      rw [rLog_short (by omega : 0 < j) (by omega : j ≤ y),zero_mul]
    _ ≤ _ := by
      refine sum_le_sum fun j hj => ?_
      rw [mem_Icc] at hj
      exact mul_le_of_le_one_left (R_nonneg _ _) (log_le _ (by omega))

/-- 门槛及以下，除常数项外前缀中没有非零项。 -/
theorem P_short {m y : ℕ} (hm : m ≤ y+1) : P y m ≤ 1 := by
  by_cases hz : m = 0
  · simp [P,hz]
  unfold P
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),R_zero]
  · intro i hi hn
    rw [mem_range] at hi
    exact R_short (by omega) (by omega)

/-- 所有正次数上的粗略密度界。 -/
theorem R_crude {y n : ℕ} (hy : 0 < y) (hn : 0 < n) : R y n ≤ 1 / (y:ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : n ≤ y
    · rw [R_short hn hs]
      positivity
    have hy' : (0:ℝ) < y := by exact_mod_cast hy
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    apply le_of_mul_le_mul_left _ hn'
    refine (R_step y n).trans ?_
    -- 单独保留 0 项的 1，其他各项以归纳假设上界。
    calc
      _ ≤ ∑ i ∈ range (n-y), ((if i = 0 then 1 else 0 : ℝ) + 1/y) := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_range] at hi
        by_cases hz : i = 0
        · rw [hz,R_zero,ite_eq_left rfl]
          exact le_add_of_nonneg_right (by positivity)
        · rw [ite_eq_right hz,zero_add]
          exact ih i (by omega) (by omega)
      _ = _ := by
        rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr (by omega : 0 < n-y)),
          sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega : y ≤ n)]
        field_simp
        ring

/-- 起始区间上的前缀直线界。 -/
theorem P_crude {y m : ℕ} (hy : 0 < y) (hm : y ≤ m) : P y m ≤ m/(y:ℝ) := by
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have he : P y m = P y y + ∑ i ∈ range (m-y), R y (y+i) := by
    unfold P
    rw [← sum_range_add,Nat.add_sub_of_le hm]
  rw [he]
  calc
    _ ≤ 1 + ∑ _i ∈ range (m-y), (1:ℝ)/y := add_le_add (P_short (by omega)) (sum_le_sum fun _ _ => R_crude hy (by omega))
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hm]
      field_simp
      ring

/-- 初始区间上尚无两个大因子的贡献。 -/
theorem R_first {y n : ℕ} (hn : 0 < n) (hs : n ≤ 2*y+1) : R y n ≤ 1/(n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn',mul_comm]
  exact (R_step y n).trans (P_short (by omega))

/-- Sum the first terms before the recurrence reaches length two. -/
theorem P_early {y m : ℕ} (hy : 0 < y) (ha : y ≤ m) (hb : m ≤ 2*y) :
    P y (m+1) ≤ 1 + Real.log m - Real.log y := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le ha with he | he
    · rw [← he,add_sub_cancel_right]
      exact P_short le_rfl
    have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hl := Real.log_le_sub_one_of_pos (show 0 < (k:ℝ)/(↑(k+1 : ℕ)) by positivity)
    rw [Real.log_div hk.ne' (by positivity)] at hl
    have e : (k:ℝ)/(↑(k+1 : ℕ)) - 1 = -(1 / (↑(k+1 : ℕ):ℝ)) := by
      rw [Nat.cast_succ]
      field_simp
      ring
    rw [e] at hl
    rw [P_succ y (k+1)]
    refine (add_le_add (ih (by omega) (by omega)) (R_first (y:=y) (by omega) (by omega))).trans ?_
    linarith only [hl]

theorem log_early {x : ℝ} (hx : 0 < x) :
    1 + Real.log x ≤ (x+1)*(4/7) := by
  have h : Real.log (7/4) ≤ 4/7 := by
    rw [Real.log_le_iff_le_exp (by norm_num),show (4:ℝ)/7 = (↑(16:ℕ):ℝ)*(1/28) by norm_num,
      Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (1/28)) 16)
  have hc := Real.log_le_sub_one_of_pos (show 0 < x/(7/4) by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at hc
  linarith

/-- 精确斜率 4/(7y) 的全段前缀直线界。 -/
theorem P_line {y m : ℕ} (hy : 0 < y) (hm : y ≤ m) :
    P y m ≤ ((m:ℝ)+y) * (4/(7*y)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hy' : (0:ℝ) < y := by exact_mod_cast hy
    by_cases hb : m ≤ 2*y
    · have hl := P_early hy hm hb
      rw [P_succ] at hl
      have ha := (le_add_of_nonneg_right (R_nonneg _ _)).trans hl
      have hm' : 0 < (m:ℝ) := by exact_mod_cast hy.trans_le hm
      have hx := log_early (show 0 < (m:ℝ)/y by positivity)
      rw [Real.log_div hm'.ne' hy'.ne'] at hx
      refine ha.trans (le_trans (by linarith only [hx] :
        1 + Real.log m - Real.log y ≤ ((m:ℝ)/y+1)*(4/7)) ?_)
      exact le_of_eq (by field_simp)
    -- 后续一步的增长量 R(k) 由更早的前缀 P(k−y) 控制。
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hr : R y k ≤ 4/(7*y) := by
      apply le_of_mul_le_mul_left _ hk
      have hi := ih (k-y) (by omega) (by omega)
      rw [Nat.cast_sub (by omega : y ≤ k),sub_add_cancel] at hi
      exact (R_step y k).trans hi
    rw [P_succ,Nat.cast_succ]
    refine (add_le_add (ih k (by omega) (by omega)) hr).trans_eq ?_
    ring

/-- 至少达到两倍门槛的次数，适用精确密度常数 4/7。 -/
theorem R_long {y n : ℕ} (hy : 0 < y) (hn : 2*y ≤ n) : R y n ≤ 4/(7*y) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_left _ hn'
  have he := P_line hy (show y ≤ n-y by omega)
  rw [Nat.cast_sub (by omega : y ≤ n),sub_add_cancel] at he
  exact (R_step y n).trans he

/-- 按总次数 d 归一化后，直接对接矩形预算的密度上界。
正门槛 z 只要满足 zd ≤ y 即可，不要求恰好为整数倍。 -/
theorem R_density {y n : ℕ} {d t z : ℝ} (hd : 0 < d) (ht : 0 < t) (hz : 0 < z)
    (hn : t*d ≤ n) (hy : z*d ≤ y) : d * R y n ≤ Grid.density t z := by
  have hy' : (0:ℝ) < y := (mul_pos hz hd).trans_le hy
  have hn' : (0:ℝ) < n := (mul_pos ht hd).trans_le hn
  by_cases hl : 2*y ≤ n
  · refine le_max_of_le_right ((mul_le_mul_of_nonneg_left
      (R_long (by exact_mod_cast hy') hl) hd.le).trans ?_)
    field_simp
    linarith
  · refine le_max_of_le_left ((mul_le_mul_of_nonneg_left
      (R_first (y := y) (by exact_mod_cast hn') (by omega : n ≤ 2*y+1)) hd.le).trans ?_)
    field_simp
    linarith

end

end OddGoldbach.Pattern.Degree

end PatternRough

section PatternConvolution

/-!
# 光滑与粗糙正密度的卷积

带符号密度的前缀和是光滑密度，因此与粗糙正密度卷积得到常数列一。
这给出对任意截断的前缀乘积界，后续估价公共标记时不需要 Euler 常数。
-/

namespace OddGoldbach.Pattern.Degree

open Finset

noncomputable section

/-- 包括两个端点的有限前缀和。 -/
def pref (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n+1), f i

/-- 普通形式幂级数的系数卷积。 -/
def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n+1), f i * g (n-i)

/-- 前缀和的递推。 -/
theorem prefix_succ (f : ℕ → ℝ) (n : ℕ) : pref f (n+1) = pref f n + f (n+1) :=
  sum_range_succ _ _

/-- 非负序列的前缀和非负。 -/
theorem prefix_nonneg {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (n : ℕ) : 0 ≤ pref f n :=
  sum_nonneg fun _ _ => hf _

/-- 非负序列的前缀和单调。 -/
theorem prefix_mono {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) : Monotone (pref f) := by
  intro m n h
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => hf _)

/-- 交换卷积两端。 -/
theorem conv_comm (f g : ℕ → ℝ) (n : ℕ) : conv f g n = conv g f n := by
  unfold conv
  refine sum_bij' (fun i _ => n-i) (fun j _ => n-j) ?_ ?_ ?_ ?_ ?_
  · intro i _
    rw [mem_range]
    omega
  · intro j _
    rw [mem_range]
    omega
  · intro i hi
    exact Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))
  · intro j hj
    exact Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hj))
  · intro i hi
    rw [Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi)),mul_comm]

/-- 在卷积一端取前缀，等价于对整条卷积取前缀。 -/
theorem conv_prefix (f g : ℕ → ℝ) (n : ℕ) : conv f (pref g) n = pref (conv f g) n := by
  induction n with
  | zero => simp [conv,pref]
  | succ n ih =>
    rw [prefix_succ,← ih]
    unfold conv
    rw [sum_range_succ,sum_range_succ (fun i => f i * g (n+1-i)),← add_assoc,
      ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [show n+1-i = n-i+1 by omega,prefix_succ,mul_add]
    · simp [pref]

/-- 光滑正密度与粗糙正密度的卷积在每个次数都等于一。 -/
theorem RS (y n : ℕ) : conv (R y) (S y) n = 1 := by
  have h : pref (signedR y) = S y := funext (signed_prefix y)
  have hi : conv (R y) (signedR y) = fun i => if i = 0 then 1 else 0 := by
    funext i
    rw [conv_comm]
    exact signed_inverse y i
  rw [← h,conv_prefix,hi]
  simp [pref]

/-- 光滑前缀与粗糙前缀的乘积至多为相应总长度加一。 -/
theorem prefix_RS (y m k : ℕ) :
    pref (R y) m * pref (S y) k ≤ (m:ℝ)+k+1 := by
  calc
    _ ≤ conv (R y) (pref (S y)) (m+k) := by
      rw [pref,sum_mul,conv]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (range_mono (show m+1 ≤ m+k+1 by omega)) ?_)
      · refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (prefix_mono (S_nonneg y) ?_) (R_nonneg y i)
        rw [mem_range] at hi
        omega
      · exact fun i _ _ => mul_nonneg (R_nonneg y i) (prefix_nonneg (S_nonneg y) _)
    _ = _ := by
      rw [conv_prefix,pref]
      simp [RS]

/-- 非负序列在有限截断内卷积的总质量不超过各自总质量乘积。 -/
theorem prefix_conv_le {f g : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (n : ℕ) :
    pref (conv f g) n ≤ pref f n * pref g n := by
  rw [← conv_prefix,conv]
  conv_rhs => rw [pref,sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (prefix_mono hg (Nat.sub_le n i)) (hf i)

/-- 任意固定规模上，粗糙前缀乘以同规模光滑质量的粗界。 -/
theorem short_prefix_RS {y : ℕ} (hy : 0 < y) (m : ℕ) :
    pref (R y) m ≤ 1 + m/(y:ℝ) := by
  have ht : 0 < (y:ℝ) := by exact_mod_cast hy
  unfold pref
  rw [sum_range_succ',R_zero,add_comm]
  refine add_le_add_right ?_ _
  calc
    _ ≤ ∑ _i ∈ range m, (1:ℝ)/y := sum_le_sum fun _ _ => R_crude hy (Nat.succ_pos _)
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      field_simp

end

end OddGoldbach.Pattern.Degree

end PatternConvolution

section PatternLog

/-!
# 门槛以外的对数导数尾项

在冯·曼戈尔特权的支撑上，每个多项式是某个单一素因子的幂。
光滑与粗糙两类因此精确互补。次数高于门槛的光滑项都是真素幂，
故它们在任意长度上的总误差至多为 6(2/3)^y。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

/-- 有限域真素幂带来的统一误差。 -/
def err (y : ℕ) : ℝ := 6 * (2/3)^y

/-- 误差为正。 -/
theorem err_pos (y : ℕ) : 0 < err y := by unfold err; positivity

/-- 对数导数的非零项中，粗糙性与光滑性恰好互补。 -/
private theorem log_choice {F : Poly} (h : von F ≠ 0) (y : ℕ) :
    rough y F ↔ ¬smooth y F := by
  obtain ⟨P,hm,hi,k,hk,rfl⟩ :=
    (FqMonicThree.TracePolynomial.polyMangoldt_ne_zero_iff F).mp h
  have he (Q : Poly) (hq : Q.Monic) (hi' : Irreducible Q) (hd : Q ∣ P^k) :
      Q.natDegree = P.natDegree := by
    have hd' := hi'.prime.dvd_of_dvd_pow hd
    have ha := hi'.associated_of_dvd hi hd'
    exact (natDegree_le_of_dvd hd' hm.ne_zero).antisymm (natDegree_le_of_dvd ha.dvd' hq.ne_zero)
  constructor
  · intro hr hs
    have hp := dvd_pow_self P hk.ne'
    exact hr P (mem_primeSet.mpr ⟨hm,hi,hs P hm hi hp⟩) hp
  · intro hs Q hq hd
    obtain ⟨hm',hi',hle⟩ := mem_primeSet.mp hq
    rw [he Q hm' hi' hd] at hle
    exact hs fun T ht hu hv => (he T ht hu hv).le.trans hle

/-- 光滑和粗糙的对数导数在正次数上恰好补成一。 -/
theorem log_sum (y : ℕ) {j : ℕ} (hj : 0 < j) : rLog y j + sLog y j = 1 := by
  have hs : (∑ F ∈ (monics j).filter (rough y), von F) +
      (∑ F ∈ (monics j).filter (smooth y), von F) = 𝓺^j := by
    rw [sum_filter,sum_filter,← sum_add_distrib,← von_total j hj]
    refine sum_congr rfl fun F _ => ?_
    by_cases h : von F = 0
    · simp [h]
    · by_cases he : smooth y F <;> simp [log_choice h y,he]
  rw [rLog,sLog,logWeight,logWeight,← add_div,← Nat.cast_add,hs,Nat.cast_pow,
    div_self (by positivity)]

/-- 超过门槛的光滑项不含素多项式，按真素幂总量上界。 -/
theorem sLog_tail {y j : ℕ} (h : y < j) : sLog y j ≤ 2 * (2/3:ℝ)^j := by
  have hs : (monics j).filter (smooth y) ⊆ (monics j).filter (fun F => ¬Irreducible F) := by
    intro F hf
    obtain ⟨hf,hu⟩ := mem_filter.mp hf
    obtain ⟨hm,he⟩ := mem_monics.mp hf
    exact mem_filter.mpr ⟨hf,fun hi => h.not_ge (he.ge.trans (hu F hm hi dvd_rfl))⟩
  have hh := (sum_le_sum_of_subset (f := von) hs).trans
    (von_powers j (show 0 < j by omega)).le
  have he : (3:ℕ)^(j/2) ≤ 2^j := by
    calc
      _ ≤ (2^2:ℕ)^(j/2) := Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [sLog,logWeight,div_pow,← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hk : 𝓺 ^ (j/2) * 3^j ≤ 2^j * 𝓺^j := by
    calc
      _ = 𝓺^(j/2) * (3^(j/2) * 3^(j-j/2)) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      _ ≤ 𝓺^(j/2) * (2^j * 𝓺^(j-j/2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul he (Nat.pow_le_pow_left order_ge _))
      _ = _ := by rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (by omega)]
  exact_mod_cast (Nat.mul_le_mul_right (3^j) hh).trans
    (by rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left 2 hk :
      2 * 𝓺^(j/2) * 3^j ≤ 2*2^j*𝓺^j)

/-- 从任一截断点开始的几何尾和。 -/
private theorem geom_tail (y n : ℕ) :
    ∑ i ∈ range n, 2*(2/3:ℝ)^(y+i) ≤ err y := by
  have ht : (∑ i ∈ range n, 2*(2/3:ℝ)^(y+i)) + err (y+n) = err y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,← Nat.add_assoc]
      unfold err at ih ⊢
      rw [pow_succ]
      linarith
  linarith [err_pos (y+n)]

/-- 光滑对数导数尾和对上限一致地指数小。 -/
theorem sLog_sum_tail (y m : ℕ) :
    ∑ j ∈ Icc (y+1) m, sLog y j ≤ err y := by
  calc
    _ ≤ ∑ j ∈ Icc (y+1) m, 2*(2/3:ℝ)^j :=
      sum_le_sum fun _ hj => sLog_tail (mem_Icc.mp hj).1
    _ ≤ ∑ j ∈ Ico y (m+1), 2*(2/3:ℝ)^j := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro j hj
      rw [mem_Icc] at hj
      rw [mem_Ico]
      omega
    _ ≤ _ := by
      rw [sum_Ico_eq_sum_range]
      exact geom_tail y _

/-- 总的正次数光滑对数导数质量至多为 y 加指数误差。 -/
theorem sLog_sum (y m : ℕ) : ∑ j ∈ Icc 1 m, sLog y j ≤ (y:ℝ) + err y := by
  calc
    _ ≤ ∑ j ∈ Icc 1 y ∪ Icc (y+1) m, sLog y j := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => log_nonneg _ _)
      intro j hj
      rw [mem_Icc] at hj
      rw [mem_union,mem_Icc,mem_Icc]
      omega
    _ ≤ _ := by
      have hd : Disjoint (Icc 1 y) (Icc (y+1) m) := by
        rw [disjoint_left]
        intro j hj hk
        rw [mem_Icc] at hj hk
        omega
      rw [sum_union hd]
      refine add_le_add ?_ (sLog_sum_tail y m)
      rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi =>
        sLog_short (mem_Icc.mp hi).1 (mem_Icc.mp hi).2),sum_const,nsmul_eq_mul,Nat.card_Icc]
      simp

end

end OddGoldbach.Pattern.Degree

end PatternLog

section PatternMoments

/-!
# 光滑前缀的一阶矩与公共部分预算

令 M_L 为光滑正密度到 L 为止的和，W_L 为其次数加权和。
对数导数递推和非负性给 W_L ≤ (y+err y) M_L。每个系数至多为一又给
M_L² ≤ 2(W_L+M_L)，所以 M_L ≤ 3y。在公共标记预算中，把矩形截断
超出卷积三角形的部分按次数分层，额外代价仅为 W_L/y。
-/

namespace OddGoldbach.Pattern.Degree

open Finset

noncomputable section

/-- 光滑前缀质量。 -/
def M (y L : ℕ) : ℝ := pref (S y) L

/-- 光滑前缀的一阶原点矩。 -/
def W (y L : ℕ) : ℝ := pref (fun i => (i:ℝ)*S y i) L

/-- 常数项已经提供单位质量。 -/
theorem M_one (y L : ℕ) : 1 ≤ M y L := by
  have he : pref (S y) 0 = 1 := by simp [pref,S_short (Nat.zero_le y)]
  exact he.ge.trans (prefix_mono (S_nonneg y) (Nat.zero_le _))

/-- 光滑前缀正性。 -/
theorem M_pos (y L : ℕ) : 0 < M y L := zero_lt_one.trans_le (M_one _ _)

/-- 光滑前缀质量不超过项数。 -/
theorem M_count (y L : ℕ) : M y L ≤ (L:ℝ)+1 := by
  calc
    _ ≤ ∑ _i ∈ range (L+1), (1:ℝ) := sum_le_sum fun _ _ => (density_bounds _ _).2
    _ = _ := by simp

/-- 对数导数递推去除 0 项。 -/
private def logSeq (y j : ℕ) : ℝ := if j = 0 then 0 else sLog y j

/-- 在包含零的前缀中重写从 1 开始的求和。 -/
private theorem sum_remove_zero (f : ℕ → ℝ) (n : ℕ) (h : f 0 = 0) :
    ∑ j ∈ range (n+1), f j = ∑ j ∈ Icc 1 n, f j := by
  symm
  refine sum_subset ?_ ?_
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)
  · intro j hj hn
    rw [mem_range] at hj
    rw [mem_Icc] at hn
    rwa [show j = 0 by omega]

/-- 光滑一阶矩由对数导数前缀与光滑前缀的乘积控制。 -/
theorem W_bound (y L : ℕ) : W y L ≤ ((y:ℝ) + err y)*M y L := by
  have h₀ (i : ℕ) : 0 ≤ logSeq y i := by
    unfold logSeq
    split
    · exact le_rfl
    · exact log_nonneg _ _
  have he : (fun i : ℕ => (i:ℝ)*S y i) = conv (logSeq y) (S y) := by
    funext n
    rw [S_rec,conv,sum_remove_zero _ _ (by simp [logSeq])]
    exact sum_congr rfl fun i hi => by
      rw [logSeq,ite_eq_right (Nat.ne_of_gt (mem_Icc.mp hi).1)]
  have hs : pref (logSeq y) L ≤ (y:ℝ) + err y := by
    rw [pref,sum_remove_zero _ _ (by simp [logSeq])]
    refine le_trans (le_of_eq ?_) (sLog_sum y L)
    refine sum_congr rfl fun i hi => ?_
    rw [logSeq,ite_eq_right (Nat.ne_of_gt (mem_Icc.mp hi).1)]
  rw [W,he]
  exact (prefix_conv_le h₀ (S_nonneg y) L).trans
    (mul_le_mul_of_nonneg_right hs (M_pos _ _).le)

/-- 用每一项至多为一来下界给定总质量所需的一阶矩。 -/
theorem M_square (y L : ℕ) : M y L ^ 2 ≤ 2 * (W y L + M y L) := by
  induction L with
  | zero => norm_num [M,W,pref,S_short (Nat.zero_le y)]
  | succ n ih =>
    have hm : M y (n+1) = M y n + S y (n+1) := prefix_succ _ _
    have hw : W y (n+1) = W y n + (↑(n+1:ℕ):ℝ)*S y (n+1) := prefix_succ _ _
    have hs := S_nonneg y (n+1)
    have hu : S y (n+1) ≤ 1 := (density_bounds _ _).2
    have hx := mul_le_mul_of_nonneg_right (M_count y n) hs
    rw [hm,hw,Nat.cast_succ]
    nlinarith only [ih,hs,hu,hx]

/-- 不需要无穷级数就能得到的总质量界。 -/
theorem M_bound (y L : ℕ) : M y L ≤ 2 * ((y:ℝ)+err y+1) := by
  apply le_of_mul_le_mul_right _ (M_pos y L)
  nlinarith only [M_square y L,W_bound y L]

/-- 对实际使用的门槛取简单常数三。 -/
theorem M_three {y : ℕ} (hy : 4 ≤ y) (hδ : err y ≤ 1) (L : ℕ) : M y L ≤ 3*y := by
  have hy' : (4:ℝ) ≤ y := by exact_mod_cast hy
  linarith only [M_bound y L,hδ,hy']

/-- 将前缀长度增加 j，每个新加入的正次数项至多为 1/y。 -/
theorem P_diff {y L j : ℕ} (hy : 0 < y) (hj : j ≤ L) :
    pref (R y) L ≤ pref (R y) (L-j) + j/(y:ℝ) := by
  have he : pref (R y) L = pref (R y) (L-j) +
      ∑ i ∈ range j, R y (L-j+1+i) := by
    unfold pref
    rw [← sum_range_add,show L-j+1+j = L+1 by omega]
  rw [he]
  refine add_le_add_right ?_ _
  calc
    _ ≤ ∑ _i ∈ range j, (1:ℝ)/y := sum_le_sum fun _ _ => R_crude hy (by omega)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,mul_one]

/-- 两个同长前缀相乘，只比完整卷积三角形多一阶矩除以门槛。 -/
theorem PM_bound {y : ℕ} (hy : 0 < y) (L : ℕ) :
    pref (R y) L * M y L ≤ (L:ℝ) + 1 + W y L / y := by
  have he : conv (S y) (pref (R y)) L = (L:ℝ) + 1 := by
    rw [conv_prefix,pref]
    have hs (n : ℕ) : conv (S y) (R y) n = 1 := (conv_comm _ _ _).trans (RS y n)
    simp [hs]
  rw [← he,conv]
  change pref (R y) L * (∑ j ∈ range (L+1), S y j) ≤
    _ + (∑ j ∈ range (L+1), (j:ℝ)*S y j) / y
  rw [mul_sum,sum_div,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hm := mul_le_mul_of_nonneg_left (P_diff hy (Nat.le_of_lt_succ (mem_range.mp hj)))
    (S_nonneg y j)
  rw [mul_comm (pref (R y) L)]
  exact hm.trans_eq (by ring)

/-- 公共标记成本中可直接使用的线性余项。 -/
theorem PM_linear {y : ℕ} (hy : 4 ≤ y) (hδ : err y ≤ 1) (L : ℕ) :
    pref (R y) L * M y L ≤ (L:ℝ) + 1 + 4*y := by
  have hy' : (4:ℝ) ≤ y := by exact_mod_cast hy
  have hw := W_bound y L
  have he := M_three hy hδ L
  have hm := mul_le_mul (add_le_add_right hδ (y:ℝ)) he (M_pos y L).le (by positivity)
  refine (PM_bound (by omega : 0 < y) L).trans (add_le_add_right ?_ _)
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hw,hm,hy']

end

end OddGoldbach.Pattern.Degree

end PatternMoments

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternSquarePrice in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternSteps

/-!
# 去除真素幂主项后的递推与差分

把粗糙对数导数中的量写成 1−sLog，将所有真素幂误差收集到非负的 E 中。
对光滑、粗糙两种正密度均有 0 ≤ E ≤ err y。相邻两次递推相减，
分别得到粗糙密度的一阶差分及带符号密度的近似非正性。
-/

namespace OddGoldbach.Pattern.Degree

open Finset

noncomputable section

/-- 对数导数中高于门槛的小余项。 -/
def E (y : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Icc (y+1) n, sLog y j * f (n-j)

/-- 粗糙或光滑正密度与尾项卷积后仍在同一误差范围内。 -/
theorem E_bound (y n : ℕ) (A : Poly → Prop) :
    0 ≤ E y (density A) n ∧ E y (density A) n ≤ err y := by
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (log_nonneg _ _) (density_bounds _ _).1),?_⟩
  refine le_trans (sum_le_sum fun i _ => ?_) (sLog_sum_tail y n)
  exact mul_le_of_le_one_right (log_nonneg _ _) (density_bounds _ _).2

/-- 同一密度在相邻次数上的尾项之差。 -/
theorem E_change (y n : ℕ) (A : Poly → Prop) :
    |E y (density A) (n+1) - E y (density A) n| ≤ err y := by
  apply abs_le.mpr
  constructor <;> linarith only [E_bound y n A,E_bound y (n+1) A]

/-- 只剩大次数的粗糙对数导数卷积。 -/
theorem rLog_conv (y n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Icc 1 n, rLog y j * f (n-j) = (∑ k ∈ range (n-y), f k) - E y f n := by
  rw [← reflect,E,← sum_sub_distrib]
  have he : ∑ j ∈ Icc 1 n, rLog y j * f (n-j) =
      ∑ j ∈ Icc (y+1) n, rLog y j * f (n-j) := by
    symm
    refine sum_subset (Icc_subset_Icc (by omega) le_rfl) ?_
    intro j hj h
    rw [mem_Icc] at hj h
    rw [rLog_short (by omega : 0 < j) (by omega : j ≤ y),zero_mul]
  rw [he]
  refine sum_congr rfl fun j hj => ?_
  have h := log_sum y (show 0 < j from (Nat.succ_pos y).trans_le (mem_Icc.mp hj).1)
  rw [eq_sub_of_add_eq h,sub_mul,one_mul]

/-- 粗糙密度的主项与有符号余项。 -/
theorem R_main (y n : ℕ) : (n:ℝ)*R y n = P y (n-y) - E y (R y) n := by
  rw [R_rec,rLog_conv,P]

/-- 光滑密度递推恰与粗糙密度互补。 -/
theorem S_main (y n : ℕ) : (n:ℝ)*S y n =
    (∑ k ∈ range n, S y k) - (∑ k ∈ range (n-y), S y k) + E y (S y) n := by
  have he := rLog_conv y n (S y)
  have hf : (∑ j ∈ Icc 1 n, rLog y j * S y (n-j)) + (n:ℝ)*S y n =
      ∑ k ∈ range n, S y k := by
    rw [S_rec,← sum_add_distrib]
    have h₀ := reflect (S y) n 0
    rw [Nat.sub_zero] at h₀
    rw [← h₀]
    refine sum_congr rfl fun j hj => ?_
    rw [← add_mul,log_sum y (mem_Icc.mp hj).1,one_mul]
  linarith only [he,hf]

/-- 邻项粗糙递推之差，两个相邻前缀只剩最末项。 -/
theorem R_change {y n : ℕ} (h : y ≤ n) :
    ((n:ℝ)+1)*(R y (n+1)-R y n) =
      R y (n-y) - R y n - (E y (R y) (n+1) - E y (R y) n) := by
  have he := R_main y (n+1)
  rw [Nat.cast_succ,show n+1-y = n-y+1 by omega,P_succ] at he
  linarith only [he,R_main y n]

/-- 粗糙带符号密度的显式公式。在主项之外只剩指数小的差。 -/
theorem signed_main {y n : ℕ} (h : y ≤ n) :
    ((n:ℝ)+1)*signedR y (n+1) =
      -S y (n-y) + (E y (S y) (n+1) - E y (S y) n) := by
  have he := S_main y (n+1)
  rw [Nat.cast_succ,show n+1-y = n-y+1 by omega,sum_range_succ,sum_range_succ _ (n-y)] at he
  rw [signed_succ]
  linarith only [he,S_main y n]

/-- 正次数的带符号密度至多有指数小的正部分。 -/
theorem signed_upper {y n : ℕ} (hn : 0 < n) : (n:ℝ)*signedR y n ≤ err y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  by_cases h : y ≤ k
  · rw [Nat.cast_succ,signed_main h]
    have he : E y (S y) (k+1) - E y (S y) k ≤ err y :=
      (abs_le.mp (E_change y k (smooth y))).2
    exact (add_le_of_nonpos_left (neg_nonpos.mpr (S_nonneg _ _))).trans he
  · rw [signed_succ,S_short (by omega : k+1 ≤ y),S_short (by omega : k ≤ y),sub_self,mul_zero]
    exact (err_pos _).le

/-- 大次数的带符号系数绝对值由提前 y+1 步的光滑密度控制。 -/
theorem signed_abs {y n : ℕ} (h : y ≤ n) :
    ((n:ℝ)+1)*|signedR y (n+1)| ≤ S y (n-y) + err y := by
  rw [← abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),← abs_mul,signed_main h]
  refine (abs_add_le _ _).trans (add_le_add ?_ (E_change y n (smooth y)))
  rw [abs_neg,abs_of_nonneg (S_nonneg _ _)]

end

end OddGoldbach.Pattern.Degree

end PatternSteps

section PatternVariation

/-!
# 长余因子的离散差分

给定实数尺度 D，假设粗糙度门槛 y 不超过 D，真素幂误差不超过 D⁻²。
第一次直接估计只得到 2/(Dy)，但代回递推并在 y 步内累加可改善为 3/D²。
再对递推作一次差分得到 11/D³。以下估计全部有限且不含渐近记号。
-/

namespace OddGoldbach.Pattern.Degree

open Finset

noncomputable section

/-- 真素幂误差已足够小的工作尺度。 -/
structure Wide (y : ℕ) (D : ℝ) : Prop where
  pos : 0 < y
  cover : (y:ℝ) ≤ D
  small : err y ≤ 1/D^2

variable {y n : ℕ} {D : ℝ}

/-- 尺度为正。 -/
theorem Wide.D_pos (h : Wide y D) : 0 < D :=
  lt_of_lt_of_le (by exact_mod_cast h.pos : (0:ℝ) < y) h.cover

/-- 尺度不小于一。 -/
theorem Wide.D_one (h : Wide y D) : 1 ≤ D :=
  le_trans (by exact_mod_cast h.pos : (1:ℝ) ≤ y) h.cover

/-- 放宽一阶的真素幂误差。 -/
theorem Wide.err_D (h : Wide y D) : err y ≤ 1/D := by
  exact h.small.trans (one_div_le_one_div_of_le h.D_pos (by nlinarith [h.D_one]))

/-- 一段整数区间上由相邻差分界控制总变化。 -/
theorem telescope {f : ℕ → ℝ} {m : ℕ} {C : ℝ} (h : ∀ k ≥ m, |f (k+1)-f k| ≤ C)
    (j : ℕ) : |f (m+j) - f m| ≤ (j:ℝ)*C := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,Nat.cast_succ,add_mul,one_mul]
    have he := h (m+j) (Nat.le_add_right _ _)
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp ih,abs_le.mp he]

/-- 利用两个正次数密度都在 [0,1/y] 内得到第一步界。 -/
theorem Wide.step (h : Wide y D) (hn : D+y ≤ n) :
    |R y (n+1)-R y n| ≤ 2/(D*y) := by
  have hy : (0:ℝ) < y := by exact_mod_cast h.pos
  have hd := h.D_pos
  have hny : y < n := by exact_mod_cast (show (y:ℝ) < n by linarith)
  have hl : |R y (n-y) - R y n| ≤ 1/(y:ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith only [R_nonneg y (n-y),R_nonneg y n,
      R_crude h.pos (by omega : 0 < n-y),R_crude h.pos (by omega : 0 < n)]
  have he : err y ≤ 1/(y:ℝ) := h.err_D.trans (one_div_le_one_div_of_le hy h.cover)
  have hb : ((n:ℝ)+1) * |R y (n+1)-R y n| ≤ 1/(y:ℝ) + err y := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),← abs_mul,R_change hny.le]
    exact (abs_sub _ _).trans (add_le_add hl (E_change y n (rough y)))
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ ((n:ℝ)+1)*|R y (n+1)-R y n| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ 2/(y:ℝ) := by
      simp only [div_eq_mul_inv] at hb he ⊢
      linarith only [hb,he]
    _ = _ := by field_simp

/-- 在递推中用 y 个相邻差分控制相距 y 的密度差。 -/
theorem Wide.first (h : Wide y D) (hn : D+2*y ≤ n) :
    |R y (n+1)-R y n| ≤ 3/D^2 := by
  have hy : (0:ℝ) < y := by exact_mod_cast h.pos
  have hd := h.D_pos
  have hny : y ≤ n := by exact_mod_cast (show (y:ℝ) ≤ n by linarith)
  have hs (k : ℕ) (hk : n-y ≤ k) : |R y (k+1)-R y k| ≤ 2/(D*y) := by
    apply h.step
    have he : ((n-y:ℕ):ℝ) ≤ k := by exact_mod_cast hk
    rw [Nat.cast_sub hny] at he
    linarith
  have hl := telescope hs y
  rw [Nat.sub_add_cancel hny,abs_sub_comm,show (y:ℝ)*(2/(D*y)) = 2/D by field_simp] at hl
  have hb : ((n:ℝ)+1) * |R y (n+1)-R y n| ≤ 2/D + err y := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),← abs_mul,R_change hny]
    exact (abs_sub _ _).trans (add_le_add hl (E_change y n (rough y)))
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ ((n:ℝ)+1)*|R y (n+1)-R y n| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ 3/D := by
      have he := h.err_D
      simp only [div_eq_mul_inv] at hb he ⊢
      linarith only [hb,he]
    _ = _ := by field_simp

/-- 相邻两次递推相减。右端只含三个第一差分及两个误差。 -/
theorem Wide.second (h : Wide y D) (hn : D+3*y ≤ n) :
    |(R y (n+2)-R y (n+1)) - (R y (n+1)-R y n)| ≤ 11/D^3 := by
  have hy : (0:ℝ) < y := by exact_mod_cast h.pos
  have hd := h.D_pos
  have hny : y ≤ n := by exact_mod_cast (show (y:ℝ) ≤ n by linarith)
  have h₀ := R_change hny
  have h₁ := R_change (show y ≤ n+1 by omega)
  rw [show n+1-y = n-y+1 by omega,Nat.cast_succ] at h₁
  have he :
      ((n:ℝ)+2) * ((R y (n+2)-R y (n+1)) - (R y (n+1)-R y n)) =
        (R y (n-y+1)-R y (n-y)) - 2*(R y (n+1)-R y n) -
        (E y (R y) (n+2) - E y (R y) (n+1)) + (E y (R y) (n+1) - E y (R y) n) := by
    linarith only [h₀,h₁]
  have hb : ((n:ℝ)+2) * |(R y (n+2)-R y (n+1)) - (R y (n+1)-R y n)| ≤ 11/D^2 := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+2),← abs_mul,he]
    have ha := h.first (show D+2*y ≤ ((n-y:ℕ):ℝ) by rw [Nat.cast_sub hny]; linarith)
    have hc := h.first (show D+2*y ≤ n by linarith)
    have hf : |E y (R y) (n+2)-E y (R y) (n+1)| ≤ err y := E_change y (n+1) (rough y)
    have hg : |E y (R y) (n+1)-E y (R y) n| ≤ err y := E_change y n (rough y)
    have hδ := h.small
    simp only [div_eq_mul_inv] at ha hc hδ ⊢
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp hc,abs_le.mp hf,abs_le.mp hg,hδ]
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ ((n:ℝ)+2)*|(R y (n+2)-R y (n+1)) - (R y (n+1)-R y n)| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ 11/D^2 := hb
    _ = _ := by field_simp

/-- 用精确卷积控制 R(n) 与光滑前缀的乘积。误差只通过一阶矩出现。 -/
theorem Wide.RM (h : Wide y D) {L : ℕ} (hn : D+2*y+L ≤ n) :
    R y n * M y L ≤ 1 + 3/D^2 * W y L := by
  have hy : (0:ℝ) < y := by exact_mod_cast h.pos
  have hd := h.D_pos
  have hln : L ≤ n := by exact_mod_cast (show (L:ℝ) ≤ n by linarith)
  have ht : ∑ j ∈ range (L+1), S y j * R y (n-j) ≤ 1 := by
    rw [← RS y n,conv_comm]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun j _ _ => mul_nonneg (S_nonneg y j) (R_nonneg y _))
  refine le_trans ?_ (add_le_add_left ht _)
  unfold M W pref
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hjn := hj'.trans hln
  have hs (k : ℕ) (hk : n-j ≤ k) : |R y (k+1)-R y k| ≤ 3/D^2 := by
    apply h.first
    have he : ((n-j:ℕ):ℝ) ≤ k := by exact_mod_cast hk
    have hjL : (j:ℝ) ≤ L := by exact_mod_cast hj'
    rw [Nat.cast_sub hjn] at he
    linarith
  have hl := (abs_le.mp (telescope hs j)).2
  rw [Nat.sub_add_cancel hjn] at hl
  linarith only [mul_le_mul_of_nonneg_right hl (S_nonneg y j)]

end

end OddGoldbach.Pattern.Degree

end PatternVariation

section PatternAbel

/-!
# 对未标记平方作两次离散分部求和

带符号的粗糙密度记作 signedR，其前缀和已经证明等于光滑正密度 S。
对两个不同的标记部分分别作一次分部求和，把符号全部转成余因子密度和
线性权的混合差分。所用截止长度 L 可以不是整数。
-/

namespace OddGoldbach.Pattern.Degree

open Finset

noncomputable section

/-- 保留末端项的一维离散分部求和。 -/
theorem abel_end (y K : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (K+1), signedR y i * f i) =
      (∑ i ∈ range (K+1), S y i * (f i - f (i+1))) + S y K * f (K+1) := by
  induction K with
  | zero =>
    have he : signedR y 0 = S y 0 := by simpa using signed_prefix y 0
    simp only [zero_add,sum_range_one,he]
    ring
  | succ K ih =>
    rw [sum_range_succ,sum_range_succ (fun i => S y i * (f i - f (i+1))),ih,signed_succ]
    ring

/-- 在后一项已经消失的截断点作分部求和。 -/
theorem abel (y K : ℕ) (f : ℕ → ℝ) (h : f (K+1) = 0) :
    (∑ i ∈ range (K+1), signedR y i * f i) =
      ∑ i ∈ range (K+1), S y i * (f i - f (i+1)) := by
  rw [abel_end,h,mul_zero,add_zero]

/-- 相邻四个点的混合差分。 -/
def mixed (f : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  (f i j - f i (j+1)) - (f (i+1) j - f (i+1) (j+1))

/-- 固定公共标记之后，在两个非公共部分同时去掉符号。 -/
theorem abel_twice (y K : ℕ) (f : ℕ → ℕ → ℝ)
    (h₁ : ∀ j, f (K+1) j = 0) (h₂ : ∀ i, f i (K+1) = 0) :
    (∑ i ∈ range (K+1), signedR y i * ∑ j ∈ range (K+1), signedR y j * f i j) =
      ∑ i ∈ range (K+1), S y i * ∑ j ∈ range (K+1), S y j * mixed f i j := by
  have he (i : ℕ) := abel y K (f i) (h₂ i)
  simp only [he]
  rw [abel y K (fun i => ∑ j ∈ range (K+1), S y j * (f i j - f i (j+1))) (by simp [h₁])]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  simp only [mixed,mul_sub]

/-- 未归一化的线性截断权。 -/
def line (L : ℝ) (n : ℕ) : ℝ := max (L-n) 0

/-- 截断权非负。 -/
theorem line_nonneg (L : ℝ) (n : ℕ) : 0 ≤ line L n := le_max_right _ _

/-- 截断权至多为截断长度。 -/
theorem line_le {L : ℝ} (hL : 0 ≤ L) (n : ℕ) : line L n ≤ L :=
  max_le (sub_le_self _ (Nat.cast_nonneg n)) hL

/-- 截断权超过末端后为零。 -/
theorem line_zero {L : ℝ} {n : ℕ} (h : L ≤ n) : line L n = 0 :=
  max_eq_right (sub_nonpos.mpr h)

/-- 每步下降量非负且不超过一。 -/
theorem line_change (L : ℝ) (n : ℕ) :
    0 ≤ line L n - line L (n+1) ∧ line L n - line L (n+1) ≤ 1 := by
  unfold line
  rw [Nat.cast_succ]
  constructor
  · exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  · have h := abs_max_sub_max_le_abs (L-n) (L-((n:ℝ)+1)) 0
    rw [show L-n-(L-((n:ℝ)+1)) = 1 by ring,abs_one] at h
    exact (abs_le.mp h).2

/-- 未标记平方展开后，固定公共部分 t、两个单独部分 i 与 j 的核。 -/
def kernel (y n : ℕ) (L : ℝ) (t i j : ℕ) : ℝ :=
  line L (t+i) * line L (t+j) * R y (n-t-i-j)

/-- 几何条件确保在最大的截断格外不再有贡献。 -/
theorem kernel_cut {L : ℝ} {K : ℕ} (hK : L ≤ (K:ℝ)+1) (y n t : ℕ) :
    (∀ j, kernel y n L t (K+1) j = 0) ∧ (∀ i, kernel y n L t i (K+1) = 0) := by
  have he : line L (t+(K+1)) = 0 := line_zero (by
    rw [Nat.cast_add,Nat.cast_succ]
    exact hK.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  constructor <;> intro i <;> simp [kernel,he]

/-- 两次分部求和中出现的四点式，分成线性权差分、一次密度差分、二次密度差分。 -/
private theorem mixed_terms (a a' b b' u v w : ℝ) :
    (a*b*u - a*b'*v) - (a'*b*v - a'*b'*w) =
      (a-a')*(b-b')*u + (a'*(b-b') + b'*(a-a'))*(u-v) +
      a'*b'*((u-v)-(v-w)) := by ring

/-- 对混合差分的上界，保留密度主项，只给差分取绝对值。 -/
theorem mixed_line_bound {a a' b b' u v w L B C : ℝ}
    (ha : 0 ≤ a') (hb : 0 ≤ b') (ha' : a' ≤ L) (hb' : b' ≤ L)
    (da : 0 ≤ a-a' ∧ a-a' ≤ 1) (db : 0 ≤ b-b' ∧ b-b' ≤ 1)
    (hu : 0 ≤ u) (hv : |u-v| ≤ B) (hw : |(u-v)-(v-w)| ≤ C) :
    (a*b*u - a*b'*v) - (a'*b*v - a'*b'*w) ≤ u + 2*L*B + L^2*C := by
  have hL := ha.trans ha'
  have hB := (abs_nonneg _).trans hv
  have hC := (abs_nonneg _).trans hw
  have hmain : (a-a')*(b-b') ≤ 1 :=
    (mul_le_of_le_one_right da.1 db.2).trans da.2
  have hp : a'*(b-b') + b'*(a-a') ≤ 2*L := by
    rw [two_mul]
    exact add_le_add ((mul_le_of_le_one_right ha db.2).trans ha')
      ((mul_le_of_le_one_right hb da.2).trans hb')
  rw [mixed_terms]
  refine add_le_add (add_le_add (mul_le_of_le_one_left hu hmain) ?_) ?_
  · exact (mul_le_mul_of_nonneg_left (abs_le.mp hv).2
      (add_nonneg (mul_nonneg ha db.1) (mul_nonneg hb da.1))).trans
      (mul_le_mul_of_nonneg_right hp hB)
  · rw [sq]
    exact (mul_le_mul_of_nonneg_left (abs_le.mp hw).2 (mul_nonneg ha hb)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul ha' hb' hb hL) hC)

end

end OddGoldbach.Pattern.Degree

end PatternAbel

section PatternWindow

/-!
# 未标记平方的单个混合差分估价

L 是以次数计的半径，K 可取其整数部分。n 至少还要留出 K 步的余量，
用于光滑前缀与长余因子的比较。取 D 为整个端点次数的四分之一已足够。
-/

namespace OddGoldbach.Pattern.Degree

noncomputable section

/-- 允许两次差分与光滑前缀比较的参数范围。 -/
structure Window (y n K : ℕ) (D L : ℝ) : Prop where
  wide : Wide y D
  y_min : 4 ≤ y
  L_pos : 0 < L
  L_le : L ≤ D
  K_le : (K:ℝ) ≤ L
  L_cut : L ≤ (K:ℝ)+1
  room : D+3*y+4*L+2 ≤ n

variable {y n K t i j : ℕ} {D L : ℝ}

/-- 所有估计都只需要真素幂误差不超过一这一推论。 -/
theorem Wide.err_one (h : Wide y D) : err y ≤ 1 :=
  h.err_D.trans (div_le_self zero_le_one h.D_one)

/-- 光滑一阶矩的便用上界。 -/
theorem Wide.W_four (h : Wide y D) (hy : 4 ≤ y) (K : ℕ) : W y K ≤ 4*(y:ℝ)^2 := by
  have hx := mul_le_mul (add_le_add_right h.err_one (y:ℝ)) (M_three hy h.err_one K)
    (M_pos y K).le (by positivity)
  have hy' : (4:ℝ) ≤ y := by exact_mod_cast hy
  nlinarith only [W_bound y K,hx,hy']

/-- 三组标记均未超过 K 时，余因子次数仍足够大。 -/
theorem Window.remaining (h : Window y n K D L) (ht : t ≤ K) (hi : i ≤ K) (hj : j ≤ K) :
    D+3*y+K+2 ≤ ((n-t-i-j:ℕ):ℝ) := by
  have ha : (t:ℝ) ≤ K := by exact_mod_cast ht
  have hb : (i:ℝ) ≤ K := by exact_mod_cast hi
  have hc : (j:ℝ) ≤ K := by exact_mod_cast hj
  have hd := h.wide.D_pos
  have hz : t+i+j ≤ n := by
    have hz' : ((t+i+j:ℕ):ℝ) ≤ n := by
      push_cast
      linarith [h.K_le,h.room,Nat.cast_nonneg (α := ℝ) y]
    exact_mod_cast hz'
  rw [Nat.sub_sub,Nat.sub_sub,← Nat.add_assoc t i j,Nat.cast_sub hz,Nat.cast_add,Nat.cast_add]
  linarith [h.K_le,h.room]

/-- 将第一、第二密度差分的上界代入单格四点式。 -/
theorem Window.mixed (h : Window y n K D L) (ht : t ≤ K) (hi : i ≤ K) (hj : j ≤ K) :
    Degree.mixed (kernel y n L t) i j ≤ R y (n-t-i-j) + 2*L*(3/D^2) + L^2*(11/D^3) := by
  let m := n-t-i-j-2
  have hm := h.remaining ht hi hj
  have hd := h.wide.D_pos
  have hy : 0 ≤ (y:ℝ) := Nat.cast_nonneg _
  have hk : 0 ≤ (K:ℝ) := Nat.cast_nonneg _
  have hh : 2 ≤ n-t-i-j := by
    exact_mod_cast (show (2:ℝ) ≤ ((n-t-i-j:ℕ):ℝ) by linarith)
  have he : n-t-i-j = m+2 := by unfold m; omega
  have hm' : D+3*y ≤ m := by
    rw [he,Nat.cast_add,Nat.cast_ofNat] at hm
    linarith
  have hs := h.wide.second hm'
  have hf := h.wide.first (show D+2*y ≤ ((m+1:ℕ):ℝ) by rw [Nat.cast_succ]; linarith)
  -- 四个余次数分别为 m+2、m+1、m+1 与 m。
  unfold Degree.mixed kernel
  rw [← Nat.add_assoc t j 1,← Nat.add_assoc t i 1,
    show n-t-i-(j+1) = m+1 by omega,
    show n-t-(i+1)-j = m+1 by omega,
    show n-t-(i+1)-(j+1) = m by omega,he]
  exact mixed_line_bound (line_nonneg _ _) (line_nonneg _ _)
    (line_le h.L_pos.le _) (line_le h.L_pos.le _) (line_change _ _) (line_change _ _)
    (R_nonneg y _) hf hs

/-- 将辅助差分代价统一为 y/D 的倍数，避免任何依赖于标记位置的常数。 -/
private theorem extra_bound (h : Window y n K D L) :
    3/D^2 * W y K + (2*L*(3/D^2) + L^2*(11/D^3))*M y K ≤ 64*y/D := by
  have hd := h.wide.D_pos
  have hy : (0:ℝ) < y := by exact_mod_cast h.wide.pos
  have hl := h.L_pos
  have hb := M_three h.y_min h.wide.err_one K
  have he : 3/D^2 * W y K ≤ 12*y/D := by
    refine (mul_le_mul_of_nonneg_left (h.wide.W_four h.y_min K) (by positivity)).trans ?_
    field_simp
    linarith [h.wide.cover]
  have hf : 2*L*(3/D^2)*M y K ≤ 18*y/D := by
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    field_simp
    linarith [h.L_le]
  have hg : L^2*(11/D^3)*M y K ≤ 33*y/D := by
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    field_simp
    nlinarith [h.L_le]
  rw [add_mul]
  have hp : 0 < (y:ℝ)/D := by positivity
  simp only [div_eq_mul_inv] at he hf hg hp ⊢
  linarith only [he,hf,hg,hp]

/-- 乘以光滑前缀质量后，每个混合差分的代价均至多为 1+64y/D。 -/
theorem Window.mixed_mass (h : Window y n K D L) (ht : t ≤ K) (hi : i ≤ K) (hj : j ≤ K) :
    Degree.mixed (kernel y n L t) i j * M y K ≤ 1 + 64*y/D := by
  have hm := h.remaining ht hi hj
  have hr := h.wide.RM (L := K) (n := n-t-i-j)
    (by linarith [Nat.cast_nonneg (α := ℝ) y])
  have he := mul_le_mul_of_nonneg_right (h.mixed ht hi hj) (M_pos y K).le
  linarith only [hr,he,extra_bound h]

end

end OddGoldbach.Pattern.Degree

end PatternWindow

section PatternSquarePrice

/-!
# 未标记平方的四元卷积预算

t 表示两个标记的公共部分，i 与 j 是两个非公共部分。末尾的正密度
记录余因子次数。把之前的两次分部求和代入，得到有限误差
(1+5y/L)(1+64y/D)。固定 L 与总次数的比例时此因子可以任意接近一，
而变尺度应用中只需要一个固定常数。
-/

namespace OddGoldbach.Pattern.Degree

open Finset

noncomputable section

/-- 固定公共次数 t 的两个带符号卷积。 -/
def box (y n K : ℕ) (L : ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ range (K+1), signedR y i *
    ∑ j ∈ range (K+1), signedR y j * kernel y n L t i j

/-- 以 L 归一化线性权后的完整四元卷积。 -/
def squarePrice (y n K : ℕ) (L : ℝ) : ℝ :=
  (∑ t ∈ range (K+1), R y t * box y n K L t) / L^2

variable {y n K t : ℕ} {D L : ℝ}

/-- 固定公共部分后，两个带符号变量一起至多贡献一份光滑前缀质量。 -/
theorem Window.box_le (h : Window y n K D L) (ht : t ≤ K) :
    box y n K L t ≤ M y K * (1 + 64*y/D) := by
  obtain ⟨ha,hb⟩ := kernel_cut h.L_cut y n t
  rw [box,abel_twice _ _ _ ha hb]
  have hs (i : ℕ) (hi : i ≤ K) :
      ∑ j ∈ range (K+1), S y j * Degree.mixed (kernel y n L t) i j ≤ 1 + 64*y/D := by
    calc
      _ ≤ ∑ j ∈ range (K+1), S y j * ((1+64*y/D)/M y K) := by
        refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
          ((le_div_iff₀ (M_pos y K)).mpr ?_) (S_nonneg _ _)
        exact h.mixed_mass ht hi (Nat.le_of_lt_succ (mem_range.mp hj))
      _ = _ := by
        rw [← sum_mul]
        change M y K * _ = _
        exact mul_div_cancel₀ _ (M_pos y K).ne'
  change _ ≤ (∑ i ∈ range (K+1), S y i) * _
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (hs i (Nat.le_of_lt_succ (mem_range.mp hi))) (S_nonneg _ _)

/-- 连同公共部分的完整离散平方估计。 -/
theorem Window.bound (h : Window y n K D L) :
    squarePrice y n K L ≤ (1+5*y/L)*(1+64*y/D)/L := by
  have hd := h.wide.D_pos
  have hl := h.L_pos
  have h₀ : 0 ≤ 1+64*y/D := by positivity
  have hy : (4:ℝ) ≤ y := by exact_mod_cast h.y_min
  have hb := PM_linear h.y_min h.wide.err_one K
  have he : pref (R y) K * M y K ≤ L + 5*y := by linarith only [hb,h.K_le,hy]
  calc
    _ ≤ (∑ t ∈ range (K+1), R y t * (M y K * (1 + 64*y/D))) / L^2 := by
      refine div_le_div_of_nonneg_right (sum_le_sum fun t ht => ?_) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (h.box_le (Nat.le_of_lt_succ (mem_range.mp ht))) (R_nonneg _ _)
    _ = (pref (R y) K * M y K) * (1 + 64*y/D) / L^2 := by
      rw [← sum_mul,← mul_assoc,pref]
    _ ≤ (L + 5*y) * (1 + 64*y/D) / L^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he h₀) (sq_nonneg _)
    _ = _ := by field_simp

/-- 对固定矩形，两个相对误差均小于 δ 时保留主系数一。 -/
theorem Window.fixed (h : Window y n K D L) {δ : ℝ} (hδ : δ ≤ 1)
    (hy : 5*y/L ≤ δ) (hd : 64*y/D ≤ δ) :
    squarePrice y n K L ≤ (1+3*δ)/L := by
  have hl := h.L_pos
  have hD := h.wide.D_pos
  have h₀ : 0 ≤ δ := le_trans (by positivity) hd
  refine h.bound.trans (div_le_div_of_nonneg_right ?_ hl.le)
  refine (mul_le_mul (add_le_add_right hy 1) (add_le_add_right hd 1)
    (by positivity) (by positivity)).trans ?_
  nlinarith

/-- 对随粗糙度缩小的半径，尺度不小于 y/4 时固定常数 42 足够。 -/
theorem Window.dynamic (h : Window y n K D L) (hy : (y:ℝ) ≤ 4*L) (hd : 64*y ≤ D) :
    squarePrice y n K L ≤ 42/L := by
  have hL := h.L_pos
  have hD := h.wide.D_pos
  have h₁ : 1+5*y/L ≤ 21 := by
    have he : 5*y/L ≤ 20 := (div_le_iff₀ hL).mpr (by linarith)
    linarith
  have h₂ : 1+64*y/D ≤ 2 := by
    have he := (div_le_one hD).mpr hd
    linarith
  refine h.bound.trans (div_le_div_of_nonneg_right ?_ hL.le)
  exact (mul_le_mul h₁ h₂ (by positivity) (by norm_num)).trans_eq (by norm_num)

end

end OddGoldbach.Pattern.Degree

end PatternSquarePrice

end
