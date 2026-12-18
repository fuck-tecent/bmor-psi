import Conjectures.Goldbach.FfsumOdd.RoughTools
import Conjectures.Goldbach.FfsumOdd.DirectionMean
import Conjectures.Goldbach.FfsumOdd.RowParameters
import Conjectures.Goldbach.FfsumOdd.RegularData
import Conjectures.Goldbach.FfsumOdd.CriticalSpaces
import Conjectures.Goldbach.FfsumOdd.JetCells
import Conjectures.Goldbach.FfsumOdd.WindowSupply

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalOriginTail in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalOriginBase

/-!
# 固定首尾类中的素数方向和平移平均

短端和辅助素数分别写为 A + I x 与 B + I d。模数 I 允许有重因子。
d 的素数条件与 x 的两侧粗糙条件按不同的局部乘积计算。
下文的窗口长度 m、l、c 均指扣除固定首尾后的自由位数。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 固定首尾类里的所有辅助素数，以自由坐标 d 编号。 -/
def primeDirections (I B : Poly) (l : ℕ) : Finset Poly :=
  (vectors l).filter (fun d => Irreducible (B+I*d))

/-- 模数的不同素因子所占用的单位密度。 -/
def unitMass (I : Poly) : ℝ :=
  ∏ P ∈ factors I, (1 - normRecip P)

/-- 双侧筛去除模数的全部素因子后剩下的预期密度。 -/
def offMass (y : ℕ) (F I : Poly) : ℝ :=
  ∏ P ∈ (primeSet y).filter (fun P => ¬P ∣ I), localWeight F P

/-- 对新模 J 和自由高位长度 n 作无筛的陪集平均。 -/
def originProject (J : Poly) (n : ℕ) (g : Poly → ℝ) (x : Poly) : ℝ :=
  (∑ t ∈ shifts J n, g (x+t)) / (shifts J n).card

/-- 素数方向类的数目下界，常数与固定首尾条件无关。 -/
def OriginDensity (I B : Poly) (l : ℕ) : Prop :=
  (𝓺:ℝ)^l ≤ 16 * (l:ℝ) * (primeDirections I B l).card * unitMass I

/-- 给定误差和秩截断，在任意符合长度条件的固定类上作筛后投影。 -/
def OriginTail (ε : ℝ) (j : ℕ) : Prop :=
  ∀ {m y l c s n : ℕ} {F I A B J : Poly} {G : Poly → Poly → ℝ},
  I ≠ 0 → monicAt s B → I.natDegree + l ≤ s →
  s + (𝓹-1)*I.natDegree + 𝓹*c ≤ m →
  1 ≤ y → y ≤ c → 3 + 8*y ≤ l → j < c →
  ((fixedMod j)^𝓹).natDegree + 𝓹 ≤ l →
  I^𝓹 * (fixedMod j)^𝓹 ∣ J →
  n + 𝓹*(j+1) ≤ l + 𝓹*c + 𝓹*I.natDegree →
  OriginDensity I B l →
  (∀ d ∈ primeDirections I B l, ∀ x ∈ vectors m, |G d x| ≤ 1) →
  (∀ d ∈ primeDirections I B l, ∀ z ∈ vectors c, ∀ x ∈ vectors m,
    G d (x+(B+I*d)*I^(𝓹-1)*z^𝓹) = G d x) →
  (∑ x ∈ sifted m y F A I, |(∑ d ∈ primeDirections I B l, G d x) -
      originProject J n (fun u => ∑ d ∈ primeDirections I B l, G d u) x|) ≤
    (𝓺:ℝ)^m * offMass y F I * (primeDirections I B l).card * ε

end
end OddGoldbach.Critical

end CriticalOriginBase

section CriticalOriginModel

/-!
# 固定模数以外的筛积

不要求原模数避开小素因子。每层只用不整除模数的素因子，
再把它们的乘积与全体素因子的乘积比较。略去低次层时仍只损失
一个关于最低测试次数的二次因子。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Sieve SuperPolyChar2.Part52JointBinBound

variable {I : Poly} {d z : ℕ}

/-- 给定筛深度下不整除 I 的素数。 -/
def offPrimes (z : ℕ) (I : Poly) := (primeSet z).filter (fun P => ¬P ∣ I)

/-- 不含模数素因子的筛积至少是完整筛积。 -/
theorem avoid_le_offMass (z : ℕ) (F I : Poly) : avoid z F ≤ offMass z F I := by
  apply prod_le_prod_of_subset_of_le_one₀ (filter_subset _ _)
  · intro P hp
    obtain ⟨hm,hi,_⟩ := mem_primeSet.mp hp
    exact (localWeight_pos F P (prime_deg_pos hm hi)).le
  · exact fun P _ _ => sub_le_self _ (badProb_nonneg F P)

/-- 剩余的双侧密度是正数。 -/
theorem offMass_pos (z : ℕ) (F I : Poly) : 0 < offMass z F I :=
  (avoid_positive _ _).trans_le (avoid_le_offMass _ _ _)

/-- 提高阈值只会增加筛素因子。 -/
theorem offPrimes_mono (hz : d ≤ z) (I : Poly) : offPrimes d I ⊆ offPrimes z I :=
  filter_subset_filter _ (primeSet_mono hz)

/-- 两个截止点之间的可用筛素数属于相应的次数区间。 -/
theorem offPrimes_diff (d z : ℕ) (I : Poly) :
    offPrimes z I \ offPrimes d I ⊆ primeSet z \ primeSet d := by
  intro P hp
  obtain ⟨hp,ht⟩ := mem_sdiff.mp hp
  obtain ⟨hp,hi⟩ := mem_filter.mp hp
  exact mem_sdiff.mpr ⟨hp,fun h => ht (mem_filter.mpr ⟨h,hi⟩)⟩

/-- 筛积分成互不相交的上下两层。 -/
theorem offMass_split (F I : Poly) (hz : d ≤ z) :
    offMass z F I =
      offMass d F I * model (offPrimes z I \ offPrimes d I) (badProb F) := by
  change offMass z F I = (∏ P ∈ offPrimes d I, localWeight F P) *
    ∏ P ∈ offPrimes z I \ offPrimes d I, localWeight F P
  rw [← prod_union sdiff_disjoint.symm,union_sdiff_of_subset (offPrimes_mono hz I)]
  rfl

/-- 截断至 d 次以上时，密度代价不超过 d 的平方乘绝对常数。 -/
theorem origin_layer_model (hd : 1 ≤ d) (hz : d ≤ z) (F I : Poly) (k : ℕ) :
    model (offPrimes z I \ offPrimes d I) (badProb F) * (1+rate 2 k) ≤
      offMass z F I * d^2 * sieveFactor k := by
  let M := model (offPrimes z I \ offPrimes d I) (badProb F)
  have hm : 0 ≤ M := by
    apply prod_nonneg
    intro P hP
    obtain ⟨hm,hi,_⟩ := mem_primeSet.mp (mem_sdiff.mp (offPrimes_diff d z I hP)).1
    exact (localWeight_pos F P (prime_deg_pos hm hi)).le
  have hr : 0 ≤ 1 + rate 2 k := (add_pos zero_lt_one (positive_rate k)).le
  have hq : 1 ≤ (d:ℝ)^2 * offMass d F I * (4 / (euler 1)^2) :=
    inverse_floor (euler_pos _) ((avoid_floor F hd).trans
      (mul_le_mul_of_nonneg_left (avoid_le_offMass d F I) (sq_nonneg _)))
  rw [offMass_split F I hz,sieveFactor]
  calc
    _ ≤ M * (1+rate 2 k) * ((d:ℝ)^2 * offMass d F I * (4/(euler 1)^2)) :=
      le_mul_of_one_le_right (mul_nonneg hm hr) hq
    _ = _ := by unfold M; ring

end
end OddGoldbach.Critical

end CriticalOriginModel

section CriticalOriginSeparation

/-!
# 带公共模因子的秩与筛的分离

方向中的自由变量乘有 I 的三次幂。低秩关系可在频率上预乘这个因子，
并在投影窗口中消去。筛系数仅测试不整除 I 的素数，因而它们的乘积
也与 I 互素。借此把任意余数搬入关系的消去窗口。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {I J : Poly} {m n l c j : ℕ} {f : Frequency} {T : Finset Frequency}

/-- 将行上的公因子转移到频率里不改变探测秩。 -/
theorem origin_probe (f : Frequency) (I : Poly) (l c : ℕ) :
    probeRank (f.comp (LinearMap.mul (𝓚) Poly (I^𝓹))) 1 l c =
      probeRank f (I^𝓹) l c := by
  have he : probe (f.comp (LinearMap.mul (𝓚) Poly (I^𝓹))) 1 l c =
      probe f (I^𝓹) l c := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro z
    rw [probe_apply,probe_apply,one_mul]
    change f (I^𝓹*(x.val*(untwist z.val)^𝓹)) = _
    rw [← mul_assoc]
  rw [probeRank,he]
  rfl

/-- 所有低秩频率在所选的更小投影窗口内不变。 -/
theorem origin_kept (hi : I ≠ 0) (hf : f ∈ modes m)
    (hr : probeRank f (I^𝓹) l c ≤ j) (hc : j < c)
    (hl : ((fixedMod j)^𝓹).natDegree+𝓹 ≤ l)
    (hd : I^𝓹*(fixedMod j)^𝓹 ∣ J)
    (hn : n+𝓹*(j+1) ≤ l+𝓹*c+𝓹*I.natDegree) :
    f ∈ keptModes m J n := by
  refine mem_filter.mpr ⟨hf,?_⟩
  intro x hx hJ
  obtain ⟨y,he⟩ := hd.trans hJ
  rw [mul_assoc] at he
  rw [he] at hx ⊢
  have hv : (fixedMod j)^𝓹*y ∈ vectors (l+𝓹*c-𝓹*(j+1)) := by
    rw [← vector_mul (pow_ne_zero 𝓹 hi)]
    apply mem_vectors.mpr
    apply (mem_vectors.mp hx).trans_le
    rw [natDegree_pow]
    exact_mod_cast (show n ≤ 𝓹*I.natDegree+(l+𝓹*c-𝓹*(j+1)) by omega)
  rw [← origin_probe] at hr
  exact low_rank_digits hr hc (fixedMod_universal _) hl (le_refl (l+𝓹*c))
    (dvd_mul_right _ _) hv

/-- 筛模数与公共因子及短关系同时互素，故每个非零频率都能在筛模的倍数中探测。 -/
theorem origin_shift (hi : I ≠ 0) (hr : probeRank f (I^𝓹) l c ≤ j) (hc : j < c)
    (hm : 𝓹*I.natDegree+l+𝓹*j ≤ m) {S : Finset Poly}
    (hs : ∀ P ∈ S, Irreducible P ∧ j < P.natDegree ∧ ¬P ∣ I)
    (hd : (∏ P ∈ S, P).natDegree ≤ l) (hne : ∃ x ∈ vectors m, f x ≠ 0) :
    ∃ g ∈ vectors m, (∏ P ∈ S, P) ∣ g ∧ f g ≠ 0 := by
  obtain ⟨p,hp,hp0,hrel⟩ := probe_relation hr (a := 0) (by omega)
  let D := ∏ P ∈ S, P
  have hd0 : D ≠ 0 := prod_ne_zero_iff.mpr fun _ hP => (hs _ hP).1.ne_zero
  have hu : IsCoprime D I :=
    IsCoprime.prod_left fun P hP => (hs P hP).1.coprime_iff_not_dvd.mpr (hs P hP).2.2
  have hu' : IsCoprime D p := rough_coprime
    (fun P hP => ⟨(hs P hP).1,(hs P hP).2.1⟩) hp hp0
  let R := (I*p)^𝓹
  have hr0 : R ≠ 0 := pow_ne_zero 𝓹 (mul_ne_zero hi hp0)
  obtain ⟨x,hx,hx'⟩ := hne
  have hcop : IsCoprime D R := (hu.mul_right hu').pow_right
  obtain ⟨a,b,he⟩ := hcop
  let y := (b*x) % D
  have hy' : y ∈ vectors l := by
    apply mem_vectors.mpr
    apply (degree_mod_lt (b*x) hd0).trans_le
    rw [degree_eq_natDegree hd0]
    exact_mod_cast hd
  have hy : D ∣ R*y-x := by
    refine ⟨-(a*x + R*((b*x)/D)),?_⟩
    unfold y
    linear_combination x*he + R*(EuclideanDomain.mod_add_div (b*x) D)
  have hv : R*y ∈ vectors m := by
    apply mem_vectors.mpr
    apply (mem_vectors.mp ((vector_mul hr0).mpr hy')).trans_le
    have hp' := short_degree hp hp0
    unfold R
    rw [natDegree_pow,natDegree_mul hi hp0]
    have := Nat.mul_le_mul_left 𝓹 (show p.natDegree ≤ j by omega)
    exact_mod_cast (show 𝓹*(I.natDegree+p.natDegree)+l ≤ m by rw [mul_add];omega)
  have hf : f (R*y) = 0 := by
    rw [show R*y = I^𝓹*y*(X^0*p)^𝓹 by unfold R; rw [mul_pow,pow_zero,one_mul]; ring]
    exact hrel _ hy'
  exact ⟨R*y-x,vector_sub hv hx,hy,by rw [map_sub,hf,zero_sub]; exact neg_ne_zero.mpr hx'⟩

/-- 周期权重的正交性，包括保留筛素因子上可能的任意并集。 -/
theorem origin_separated {F : Poly → ℂ} (hi : I ≠ 0) (ht : T ⊆ modes m)
    (hr : ∀ f ∈ T, probeRank f (I^𝓹) l c ≤ j)
    (hc : 2*j < c) (hm : 𝓹*I.natDegree+l+𝓹*(2*j) ≤ m)
    {S : Finset Poly} (hs : ∀ P ∈ S, Irreducible P ∧ 2*j < P.natDegree ∧ ¬P ∣ I)
    (hd : (∏ P ∈ S, P).natDegree ≤ l)
    (hF : ∀ x ∈ vectors m, ∀ y ∈ vectors m, (∏ P ∈ S, P) ∣ x-y → F x = F y) :
    Separated m T F := by
  intro f hf g hg hne
  have h₁ : probeRank (f-g) (I^𝓹) l c ≤ 2*j :=
    (probeRank_sub _ _ _ _ _).trans ((Nat.add_le_add (hr _ hf) (hr _ hg)).trans_eq
      (two_mul j).symm)
  obtain ⟨t,ht,hd,hn⟩ := origin_shift hi h₁ hc hm hs hd (modes_separate (ht hf) (ht hg) hne)
  apply phase_sum_zero ht hn
  exact fun a x hx => hF _ (vector_add hx (vector_scale ht a)) _ hx (by rw [add_sub_cancel_left]; exact scale_dvd hd a)

end
end OddGoldbach.Critical

end CriticalOriginSeparation

section CriticalOriginWave

/-!
# 固定模数以外的周期权重筛

对整个频带的平方模作筛。联合失败事件只依赖于筛模数的余数，
而频带的差频率已与这些模数分离，故加权联合矩等于未加权局部密度
乘全空间上的平方和。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Sieve SuperPolyChar2.Part52JointBinBound

variable {S D : Finset Poly} {z k m l c j : ℕ} {T : Finset Frequency} {I : Poly}

/-- 对任意一组短筛测试直接使用正交公式和余数均匀分布。 -/
theorem origin_joint_wave (hi : I ≠ 0) (ht : T ⊆ modes m)
    (hr : ∀ f ∈ T, probeRank f (I^𝓹) l c ≤ j)
    (hc : 2*j < c) (hm : 𝓹*I.natDegree+l+𝓹*(2*j) ≤ m)
    (hd : D ⊆ S) (hp : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ 2*j < P.natDegree ∧ ¬P ∣ I)
    (hx : (∑ P ∈ D, P.natDegree) ≤ l) (U : Tests) (b : Frequency → ℂ) :
    joint (vectors m) (fun x => ‖wave T b x‖^2) (failures U S) D =
      ((𝓺:ℝ)^m * ∑ f ∈ T, ‖b f‖^2) * ∏ P ∈ D, freq P (U P) := by
  let R (x : Poly) := ∀ P ∈ D, AdjoinRoot.mk P x ∈ U P
  let H (x : Poly) : ℝ := if R x then 1 else 0
  have hsep : Separated m T (fun x => H x) := by
    apply origin_separated hi ht hr hc hm (S := D) (fun P hP => (hp P hP).2)
    · rw [natDegree_prod_of_monic _ _ (fun P hP => (hp P hP).1)]
      exact hx
    · intro x _ y _ hxy
      have he : R x ↔ R y := joint_congr U D hxy
      simp only [H,he]
  have hH : ∑ x ∈ vectors m, H x = ((selected m D U).card:ℝ) := by
    unfold H
    rw [sum_boole]
    rfl
  rw [joint,sum_filter]
  calc
    _ = ∑ x ∈ vectors m, H x * ‖wave T b x‖^2 :=
      sum_congr rfl fun x _ => by
        have he : D ⊆ failures U S x ↔ R x :=
          ⟨fun h P hP => (mem_filter.mp (h hP)).2,fun h _ hP =>
            mem_filter.mpr ⟨hd hP,h _ hP⟩⟩
        simp only [H,he,ite_mul,one_mul,zero_mul]
    _ = _ := by
      rw [energy hsep,hH,crt_freq m D (fun P hP => ⟨(hp P hP).1,(hp P hP).2.1⟩)
        (hx.trans (by omega)) U]
      ring

/-- 以全部筛后点或其中任意子集为目标，允许额外剔除点。 -/
theorem origin_wave_sieve (k : ℕ) (F : Poly) (hi : I ≠ 0) (ht : T ⊆ modes m)
    (hr : ∀ f ∈ T, probeRank f (I^𝓹) l c ≤ j)
    (hc : 2*j < c) (hm : 𝓹*I.natDegree+l+𝓹*(2*j) ≤ m) (hb : 3+4*(k+2)*z ≤ l)
    (hs : S ⊆ larger z) (hd : ∀ P ∈ S, 2*j < P.natDegree ∧ ¬P ∣ I)
    (U : Tests) (hU : ∀ P ∈ S, freq P (U P) = badProb F P)
    (B : Finset Poly) (hB : B ⊆ vectors m) (hR : ∀ x ∈ B, survives U S x)
    (b : Frequency → ℂ) :
    ∑ x ∈ B, ‖wave T b x‖^2 ≤
      ((𝓺:ℝ)^m * ∑ f ∈ T, ‖b f‖^2) * (model S (badProb F) * (1+rate 2 k)) := by
  let w (x : Poly) := ‖wave T b x‖^2
  let A := failures U S
  have hw (x : Poly) : 0 ≤ w x := sq_nonneg _
  have hle : ∑ x ∈ B, ‖wave T b x‖^2 ≤ total S (vectors m) w A := by
    have he : ∑ x ∈ B, ‖wave T b x‖^2 = ∑ x ∈ B, w x * clean S (A x) := by
      refine sum_congr rfl fun x hx => ?_
      rw [clean,ite_eq_left ((survives_iff U S x).mp (hR _ hx)),mul_one]
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg hB fun x _ _ => mul_nonneg (hw _) (by
      unfold clean
      split <;> norm_num)
  apply hle.trans
  apply sub_sieve_upper k F hs _ w A _ (by positivity) (fun _ _ => hw _)
    (fun P _ => ⟨badProb_nonneg F P,le_rfl⟩)
  intro D hD hdeg
  rw [origin_joint_wave hi ht hr hc hm hD _ (hdeg.trans hb) U b]
  · rw [prod_congr rfl (fun P hP => hU P (hD hP))]
  · intro P hP
    obtain ⟨hP₁,hP₂,_⟩ := extra_primes (hs (hD hP))
    exact ⟨hP₁,hP₂,hd P (hD hP)⟩

end
end OddGoldbach.Critical

end CriticalOriginWave

section CriticalOriginEnergy

/-!
# 固定首尾类内的点数与频带能量

即使在模 I 处没有点能通过筛选，以下上界依然适用。
点数只舍去一次素数和 I 的素因子，频带上则舍去二倍秩以下的素数。
两者均以模数外的筛生存概率归一化。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Sieve SuperPolyChar2.Part52JointBinBound

variable {m z l c k j : ℕ} {T : Finset Frequency} {F A I : Poly}

/-- 上层筛的每个局部测试都按双侧模型精确计数。 -/
theorem origin_local (F A I : Poly) {P : Poly} (hp : P ∈ offPrimes z I) :
    freq P (affineTests F A I P) = badProb F P :=
  affineTests_freq F A I P (mem_primeSet.mp (mem_filter.mp hp).1).2.1 (mem_filter.mp hp).2

/-- 模数外筛后的点数上界，不要求仿射行在模数处为单位。 -/
theorem origin_card (F A I : Poly) (hz : 1 ≤ z) (hb : 3+4*(k+2)*z ≤ m) :
    ((sifted m z F A I).card:ℝ) ≤ (𝓺:ℝ)^m * offMass z F I * sieveFactor k := by
  let S := offPrimes z I \ offPrimes 1 I
  let U := affineTests F A I
  have hs : S ⊆ larger z := (offPrimes_diff _ _ _).trans (sdiff_subset_sdiff (Subset.refl _) (primeSet_mono tiny_le))
  have hsub : sifted m z F A I ⊆ selected m (∅ ∪ S) (fun P => (U P)ᶜ) := by
    rw [sifted_eq,empty_union]
    intro x hx
    simp only [selected,mem_filter,Set.mem_compl_iff] at hx ⊢
    exact ⟨hx.1,fun P hP => hx.2 P (mem_sdiff.mp (hs hP)).1⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card hsub)) ?_
  rw [← total_count]
  have h₁ : total S (vectors m) (initialWeight U ∅) (failures U S) ≤
      (𝓺:ℝ)^m * (model S (badProb F) * (1+rate 2 k)) := by
    apply sub_sieve_upper k F hs _ _ _ _ (by positivity) (by
      intro x _
      unfold initialWeight
      split <;> norm_num) (fun P _ => ⟨badProb_nonneg F P,le_rfl⟩)
    intro D hD hd
    have hp (P : Poly) (hP : P ∈ ∅ ∪ D) : P.Monic ∧ Irreducible P := by
      rw [empty_union] at hP
      obtain ⟨hm,hi,_⟩ := extra_primes (hs (hD hP))
      exact ⟨hm,hi⟩
    rw [joint_product U ∅ S D (by simp) hD m hp
      (by rw [empty_union]; exact hd.trans hb),prod_empty,mul_one]
    exact congrArg ((𝓺:ℝ)^m * ·) (prod_congr rfl (fun P hP =>
      origin_local F A I (mem_sdiff.mp (hD hP)).1))
  have h₂ := origin_layer_model le_rfl hz F I k
  rw [Nat.cast_one,one_pow,mul_one] at h₂
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq (mul_assoc _ _ _).symm)

/-- 对秩至多 j 的频带，只保留模数外次数大于二倍秩的测试。 -/
theorem origin_layer (h : Room m z l c k) (F A : Poly) (hi : I ≠ 0)
    (hm : 𝓹*I.natDegree+l+𝓹*c ≤ m)
    (ht : T ⊆ modes m) (hr : ∀ f ∈ T, probeRank f (I^𝓹) l c ≤ j)
    (b : Frequency → ℂ) :
    ∑ x ∈ sifted m z F A I, ‖wave T b x‖^2 ≤
      ((𝓺:ℝ)^m * ∑ f ∈ T, ‖b f‖^2) *
      (model (offPrimes z I \ offPrimes (min z (2*j+1)) I) (badProb F) * (1+rate 2 k)) := by
  have hsub : sifted m z F A I ⊆ vectors m := filter_subset _ _
  by_cases hz : z ≤ 2*j+1
  · rw [min_eq_left hz,sdiff_self,show (⊥ : Finset Poly) = ∅ from rfl,model,prod_empty,
      one_mul,← energy_wave ht]
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      (le_mul_of_one_le_right (sum_nonneg fun _ _ => sq_nonneg _)
        (le_add_of_nonneg_right (positive_rate k).le))
  rw [min_eq_right (le_of_not_ge hz)]
  have hc : 2*j < c := lt_of_lt_of_le (by omega) h.columns
  have hs : offPrimes z I \ offPrimes (2*j+1) I ⊆ larger z :=
    (offPrimes_diff _ _ _).trans (sdiff_subset_sdiff (Subset.refl _) (tiny_subset (by omega)))
  have := Nat.mul_le_mul_left 𝓹 hc.le
  apply origin_wave_sieve k F hi ht hr hc (by omega) h.budget hs _
    (affineTests F A I) _ _ hsub _ b
  · intro P hP
    exact ⟨lt_trans (Nat.lt_succ_self _) (extra_primes (offPrimes_diff _ _ _ hP)).2.2.1,
      (mem_filter.mp (mem_sdiff.mp hP).1).2⟩
  · exact fun P hP => origin_local _ _ _ (mem_sdiff.mp hP).1
  · intro x hx P hP
    rw [tests_iff]
    have hp := (mem_sdiff.mp (hs hP)).1
    exact ⟨(mem_filter.mp hx).2.1 P hp,(mem_filter.mp hx).2.2 P hp⟩

/-- 用完整的模数外生存概率写出平方能量上界。 -/
theorem origin_band_energy (h : Room m z l c k) (F A : Poly) (hi : I ≠ 0)
    (hm : 𝓹*I.natDegree+l+𝓹*c ≤ m)
    (ht : T ⊆ modes m) (hr : ∀ f ∈ T, probeRank f (I^𝓹) l c ≤ j)
    (b : Frequency → ℂ) :
    ∑ x ∈ sifted m z F A I, ‖wave T b x‖^2 ≤
      ((𝓺:ℝ)^m * ∑ f ∈ T, ‖b f‖^2) *
      (offMass z F I * (2*(j:ℝ)+1)^2 * sieveFactor k) := by
  apply (origin_layer h F A hi hm ht hr b).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hd : 1 ≤ min z (2*j+1) := le_min h.positive (by omega)
  apply (origin_layer_model hd (min_le_left _ _) F I k).trans
  have hd' : ((min z (2*j+1) : ℕ):ℝ) ≤ 2*(j:ℝ)+1 := by exact_mod_cast (min_le_right z (2*j+1))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd' _) (offMass_pos _ _ _).le)
    (sieveFactor_pos _).le

end
end OddGoldbach.Critical

end CriticalOriginEnergy

section CriticalOriginSum

/-!
# 固定首尾类中筛后误差的有限秩尾

先在每个秩上用两次柯西不等式。第一次比较筛点总数及频带能量，
第二次把有效方向的比例转为能量节省。最后把投影误差按秩相加，
只出现严格大于截断值的秩。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {m z l c k j n : ℕ} {T : Finset Frequency} {F A I J : Poly}
  {ι : Type*} {U : Finset ι} {Q : ι → Poly} {G : ι → Poly → ℂ}

/-- 单个频带的筛后绝对值总和。 -/
theorem origin_band_sum {d : ℝ} (hd : 0 ≤ d)
    (h : Room m z l c k) (F A : Poly) (hi : I ≠ 0)
    (hm : 𝓹*I.natDegree+l+𝓹*c ≤ m)
    (ht : T ⊆ modes m) (hr : ∀ f ∈ T, probeRank f (I^𝓹) l c ≤ j)
    (hg : ∀ a ∈ U, ∀ x ∈ vectors m, ‖G a x‖ ≤ 1)
    (hs : Stable m c U Q G) (hl : ∀ f ∈ T, ((live U Q c f).card:ℝ) ≤ d^2 * U.card) :
    ∑ x ∈ sifted m z F A I, ‖wave T (combined m U G) x‖ ≤
      (𝓺:ℝ)^m * offMass z F I * U.card * sieveFactor k * ((2*(j:ℝ)+1)*d) := by
  let b := combined m U G
  let R := sifted m z F A I
  have he : ∑ f ∈ T, ‖b f‖^2 ≤ d^2 * (U.card:ℝ)^2 :=
    combined_energy (sq_nonneg _) ht hg hs hl
  have hz : ∑ x ∈ R, ‖wave T b x‖^2 ≤
      ((𝓺:ℝ)^m*(d^2 * (U.card:ℝ)^2)) * (offMass z F I * (2*(j:ℝ)+1)^2 * sieveFactor k) := by
    apply (origin_band_energy h F A hi hm ht hr b).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
      (mul_nonneg (mul_nonneg (offMass_pos _ _ _).le (sq_nonneg _)) (sieveFactor_pos _).le)
  have heq : Real.sqrt (sieveFactor k * sieveFactor k) = sieveFactor k := by
    rw [← sq,Real.sqrt_sq (sieveFactor_pos _).le]
  have hcard := origin_card F A I h.positive
    (h.budget.trans ((Nat.le_add_right _ _).trans h.length))
  have hb := band_cs (by positivity) (offMass_pos _ _ _).le
    (sieveFactor_pos k).le (by positivity) hd (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _) sq_sum_le_card_mul_sum_sq
    hcard hz
  rwa [heq] at hb

/-- 三元临界类投影的显式有限尾界。 -/
theorem origin_concentrated (h : Room m z l c k) (F A : Poly) (hi : I ≠ 0)
    (hm : 𝓹*I.natDegree+l+𝓹*c ≤ m) (hc : j < c)
    (hl : ((fixedMod j)^𝓹).natDegree+𝓹 ≤ l)
    (hd : I^𝓹*(fixedMod j)^𝓹 ∣ J) (hn : n+𝓹*(j+1) ≤ l+𝓹*c+𝓹*I.natDegree)
    (hg : ∀ a ∈ U, ∀ x ∈ vectors m, ‖G a x‖ ≤ 1)
    (hs : Stable m c U Q G) (δ : ℕ → ℝ) (hδ : ∀ t, 0 ≤ δ t)
    (hu : ∀ f ∈ modes m, j < probeRank f (I^𝓹) l c →
      ((live U Q c f).card:ℝ) ≤ (δ (probeRank f (I^𝓹) l c))^2 * U.card) :
    ∑ x ∈ sifted m z F A I, ‖(∑ a ∈ U, G a x) -
      wave (keptModes m J n) (combined m U G) x‖ ≤
      (𝓺:ℝ)^m * offMass z F I * U.card * sieveFactor k * ∑ t ∈ Ioc j c, (2*(t:ℝ)+1)*δ t := by
  let T := modes m \ keptModes m J n
  let b := combined m U G
  let R := sifted m z F A I
  let r (f : Frequency) := probeRank f (I^𝓹) l c
  have ht (f : Frequency) (hf : f ∈ T) : r f ∈ Ioc j c := by
    obtain ⟨hf,hne⟩ := mem_sdiff.mp hf
    exact mem_Ioc.mpr ⟨lt_of_not_ge (fun hr => hne (origin_kept hi hf hr hc hl hd hn)),
      (probeRank_le _ _ _ _).2⟩
  calc
    _ = ∑ x ∈ R, ‖wave T b x‖ := by
      refine sum_congr rfl fun x hx => ?_
      rw [← combined_total U G (mem_filter.mp hx).1,difference_wave]
    _ ≤ ∑ x ∈ R, ∑ t ∈ Ioc j c, ‖wave (T.filter fun f => r f = t) b x‖ := by
      refine sum_le_sum fun x _ => ?_
      unfold wave
      rw [← sum_fiberwise_of_maps_to ht]
      exact norm_sum_le _ _
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro t ht'
      refine origin_band_sum (hδ t) h F A hi hm ?_ ?_ hg hs ?_
      · exact (filter_subset _ _).trans sdiff_subset
      · exact fun _ hf => ((mem_filter.mp hf).2 : r _ = t).le
      · intro f hf
        obtain ⟨hf,he⟩ := mem_filter.mp hf
        have hj := (mem_Ioc.mp (ht f hf)).1
        exact (show ((live U Q c f).card:ℝ) ≤ (δ (r f))^2 * U.card from
          hu f (mem_sdiff.mp hf).1 hj).trans_eq (by rw [he])

end
end OddGoldbach.Critical

end CriticalOriginSum

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalOriginTail in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalOriginSieve

/-!
# 模数以外的仿射筛

不再假设素数的唯一限制是首一条件。对不整除 I 的素因子，
集合 B + I d 被筛去的仍是一个余数类，故保留的余数测试完全均匀。
-/

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Sieve SuperPolyChar2.Part52JointBinBound

variable {s l z : ℕ} {S D : Finset Poly} {V : Type*} [AddCommGroup V] [Module (𝓚) V]
  {G : Poly →ₗ[𝓚] V} {I B : Poly}

/-- 余数均匀性转成联合矩恒等式。 -/
theorem origin_joint (U : Tests) (hu : ∀ P ∈ S, freq P (U P) = normRecip P)
    (b : V) (hs : D ⊆ S)
    (hp : ∀ P ∈ D, P.Monic ∧ Irreducible P) (hd : (∑ P ∈ D, P.natDegree) ≤ s)
    (he : residueRange (restrictLine s G) D = LinearMap.range (restrictLine s G)) :
    joint (affineFiber s G b) (fun _ => 1) (failures U S) D =
      (affineFiber s G b).card * ∏ P ∈ D, normRecip P := by
  let R (x : Poly) := D ⊆ failures U S x
  let W (x : Poly) : ℝ := if R x then 1 else 0
  have hh (x : Poly) : R x ↔ ∀ P ∈ D, AdjoinRoot.mk P x ∈ U P :=
    ⟨fun h P hP => (mem_filter.mp (h hP)).2,fun h _ hP =>
      mem_filter.mpr ⟨hs hP,h _ hP⟩⟩
  have hw (x y : Poly) (h : ∀ P ∈ D, AdjoinRoot.mk P x = AdjoinRoot.mk P y) :
      W x = W y := by
    have hr : R x ↔ R y := by
      rw [hh,hh]
      exact forall_congr' fun P => forall_congr' fun hp => by rw [h P hp]
    simp only [W,hr]
  have ht : ∑ x ∈ vectors s, W x = (𝓺:ℝ)^s * ∏ P ∈ D, normRecip P := by
    have hc : ((vectors s).filter R) = selected s D U := by
      ext x
      rw [mem_filter,selected,mem_filter,hh]
    unfold W
    rw [sum_boole,hc,crt_freq _ _ hp hd,prod_congr rfl (fun P hp => hu P (hs hp))]
  have hT : joint (affineFiber s G b) (fun _ => 1) (failures U S) D =
      ∑ x ∈ affineFiber s G b, W x := by
    rw [joint,sum_filter]
    exact sum_congr rfl fun x _ => by simp only [W,R]; split_ifs <;> rfl
  rw [hT]
  apply mul_left_cancel₀ (by positivity : (𝓺:ℝ)^s ≠ 0)
  rw [affine_periodic he b W hw,ht]
  ring

/-- 在素数方向内再施加一个任意指定的线性方程。 -/
def originFiber (I B : Poly) (l : ℕ) (G : Poly →ₗ[𝓚] V) (b : V) : Finset Poly :=
  (primeDirections I B l).filter (fun d => G d = b)

/-- 非零模数的仿射变化不改变端点的主项。 -/
theorem primeDirections_degree (hi : I ≠ 0) (hb : monicAt s B) (hl : I.natDegree+l ≤ s)
    {d : Poly} (hd : d ∈ primeDirections I B l) : monicAt s (B+I*d) := by
  apply monicAt_add hb
  rw [small_mul_iff hi (by omega)]
  exact (mem_vectors.mp (mem_filter.mp hd).1).trans_le
    (by exact_mod_cast (show l ≤ s-I.natDegree by omega))

/-- 每个素数方向都通过次数较低的所有除性测试。 -/
theorem origin_survivors (hi : I ≠ 0) (hb : monicAt s B) (hl : I.natDegree+l ≤ s)
    (G : Poly →ₗ[𝓚] V) (b : V) (hs : S ⊆ primeSet z) (hz : z < s) :
    ((originFiber I B l G b).card:ℝ) ≤
      total S (affineFiber l G b) (fun _ => 1) (failures (affineTests 0 B I) S) := by
  let T := affineFiber l G b
  let Y := T.filter (survives (affineTests 0 B I) S)
  have hsub : originFiber I B l G b ⊆ Y := by
    intro d hd
    obtain ⟨hd,he⟩ := mem_filter.mp hd
    obtain ⟨hm,hdeg⟩ := primeDirections_degree hi hb hl hd
    obtain ⟨hv,hir⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,he⟩,?_⟩
    intro P hp
    obtain ⟨hp,hp',hp''⟩ := mem_primeSet.mp (hs hp)
    have hn : ¬P ∣ B+I*d := by
      intro h
      have heq := eq_of_monic_of_associated hp hm (hp'.associated_of_dvd hir h)
      rw [heq,hdeg] at hp''
      exact hz.not_ge hp''
    apply (tests_iff 0 B I P d).mpr
    exact ⟨hn,by rw [zero_sub,dvd_neg]; exact hn⟩
  have he : total S T (fun _ => 1) (failures (affineTests 0 B I) S) = (Y.card:ℝ) := by
    unfold Y
    rw [← sum_boole]
    exact sum_congr rfl fun x _ => by simp only [clean,one_mul,← survives_iff]
  rw [he]
  exact Nat.cast_le.mpr (card_le_card hsub)

/-- 在保留测试的乘积密度下估计仿射纤维中的素数方向。 -/
theorem origin_sift (hi : I ≠ 0) (hb : monicAt s B) (hl : I.natDegree+l ≤ s)
    (k : ℕ) (b : V) (hs : S ⊆ larger z) (hz : z < s) (hI : ∀ P ∈ S, ¬P ∣ I)
    (he : ∀ D ⊆ S, (∑ P ∈ D, P.natDegree) ≤ 3+4*(k+2)*z →
      residueRange (restrictLine l G) D = LinearMap.range (restrictLine l G) ∧
        (∑ P ∈ D, P.natDegree) ≤ l) :
    ((originFiber I B l G b).card:ℝ) ≤
      (affineFiber l G b).card * (model S normRecip * (1+rate 2 k)) := by
  apply (origin_survivors hi hb hl G b (hs.trans sdiff_subset) hz).trans
  apply sub_sieve_upper k 0 hs _ _ _ _ (Nat.cast_nonneg _) (by intros; simp)
  · intro P _
    exact ⟨(recip_pos _).le,by simp [normRecip,badProb]⟩
  · intro D hd hD
    obtain ⟨hr,hdeg⟩ := he D hd hD
    refine origin_joint _ ?_ _ hd (fun P hP => ⟨(extra_primes (hs (hd hP))).1,
      (extra_primes (hs (hd hP))).2.1⟩) hdeg hr
    intro P hp
    rw [affineTests_freq _ _ _ _ (extra_primes (hs hp)).2.1 (hI P hp)]
    simp [badProb,normRecip]

end
end OddGoldbach.Critical

end CriticalOriginSieve

section CriticalOriginUnit

/-!
# 固定模数的单位密度

只需欧拉函数的上界。把每个单位选为其最短余数，
则余数避开模数的每个素因子。对这些互异素因子作一次中国剩余计数，
无需假设原模数平方自由。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open UniqueFactorizationMonoid FqMonicThree.RayApprox

variable {I B : Poly} {l : ℕ}

/-- 单位局部密度严格为正。 -/
theorem unitMass_pos (hi : I ≠ 0) : 0 < unitMass I := by
  apply prod_pos
  intro P hp
  obtain ⟨hm,hir,_⟩ := (mem_factors hi).mp hp
  exact one_minus_recip_pos (prime_deg_pos hm hir)

/-- 有正密度的首尾类包含素数。 -/
theorem OriginDensity.nonempty (hd : OriginDensity I B l) : (primeDirections I B l).Nonempty := by
  by_contra h
  unfold OriginDensity at hd
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hd
  exact (not_lt.mpr hd) (by positivity)

/-- 不同素因子只取一次时，总次数在原模数范围之内。 -/
theorem support_budget (hi : I ≠ 0) :
    ∑ P ∈ factors I, P.natDegree ≤ I.natDegree := by
  have hm (P) (hp : P ∈ factors I) : P.Monic := ((mem_factors hi).mp hp).1
  rw [← natDegree_prod_of_monic (factors I) (fun P => P) hm]
  apply natDegree_le_of_dvd _ hi
  change (factors I).prod id ∣ I
  rw [← prod_val,factors,Multiset.toFinset_val]
  exact (Multiset.prod_dvd_prod_of_le (Multiset.dedup_le _)).trans (prod_normalizedFactors hi).dvd

/-- 在完整余数窗口内同时避开不同素因子的向量数。 -/
theorem count_coprime_window (hi : I ≠ 0) :
    ((selected I.natDegree (factors I) (fun P => (affineTests 0 0 1 P)ᶜ)).card:ℝ) =
       (𝓺:ℝ)^I.natDegree * unitMass I := by
  have hs (P) (hp : P ∈ factors I) : P.Monic ∧ Irreducible P :=
    ⟨((mem_factors hi).mp hp).1,((mem_factors hi).mp hp).2.1⟩
  rw [crt_freq _ _ hs (support_budget hi)]
  refine congrArg ((𝓺:ℝ)^I.natDegree * ·) (prod_congr rfl ?_)
  intro P hp
  obtain ⟨hm,hir⟩ := hs P hp
  rw [affineTests_compl _ _ _ _ hm hir (fun h => hir.not_isUnit (isUnit_of_dvd_one h)),
    localWeight,ite_eq_left (dvd_zero P)]
  rfl

/-- 不要求平方自由的欧拉函数上界。 -/
theorem phi_le_unitMass (hi : I.Monic) :
    (phi I:ℝ) ≤ (𝓺:ℝ)^I.natDegree * unitMass I := by
  let _ := residueUnitsFintype I hi
  rw [← count_coprime_window hi.ne_zero,phi,Nat.card_eq_fintype_card,← card_univ]
  apply Nat.cast_le.mpr
  have rep (u : (AdjoinRoot I)ˣ) :=
    residue_onto hi.ne_zero (le_refl I.natDegree) u.val
  let f (u : (AdjoinRoot I)ˣ) := (rep u).choose.val
  have hf (u) : AdjoinRoot.mk I (f u) = u.val := (rep u).choose_spec
  apply card_le_card_of_injOn f
  · intro u _
    have hc := (GoldbachDesk.Hayes.coprimeIffResidueUnit I (f u)).mpr
      (by rw [hf]; exact u.isUnit)
    have hh (U : Tests) : f u ∈ selected I.natDegree (factors I) U ↔
        f u ∈ vectors I.natDegree ∧ ∀ P ∈ factors I, AdjoinRoot.mk P (f u) ∈ U P := mem_filter
    apply (hh _).mpr
    refine ⟨mem_vectors.mpr (mem_degreeLT.mp (rep u).choose.property),?_⟩
    intro P hp
    obtain ⟨_,hir,hd⟩ := (mem_factors hi.ne_zero).mp hp
    have hn : ¬P ∣ f u := fun hh => hir.not_isUnit (hc.isUnit_of_dvd' hd hh)
    apply (tests_iff 0 0 1 P (f u)).mpr
    simpa using hn
  · intro u _ v _ he
    exact Units.ext ((hf u).symm.trans ((congrArg (AdjoinRoot.mk I) he).trans (hf v)))

end
end OddGoldbach.Critical

end CriticalOriginUnit

section CriticalOriginHit

/-!
# 固定模数时的仿射命中率

先删去造成线性秩损失的一小族素因子，再删去模数的素因子。
第二步的乘积损失由同一首尾类的素数密度抵消，因此常数不依赖模数。
-/

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Sieve SuperPolyChar2.Part52JointBinBound

variable {s l z : ℕ} {S : Finset Poly} {I B : Poly}
  {V : Type*} [AddCommGroup V] [Module (𝓚) V]

/-- 删去模数的素因子后，补乘单位密度只会降低原来的模型。 -/
theorem origin_model (hi : I ≠ 0) (hs : S ⊆ larger z) :
    model (S \ factors I) normRecip * unitMass I ≤ model S normRecip := by
  unfold model unitMass
  rw [← prod_union sdiff_disjoint]
  apply prod_le_prod_of_subset_of_le_one₀
  · intro P hp
    by_cases ht : P ∈ factors I
    · exact mem_union.mpr (Or.inr ht)
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hp,ht⟩))
  · intro P hp
    apply (one_minus_recip_pos _).le
    rcases mem_union.mp hp with h|h
    · obtain ⟨hm,hir,_⟩ := extra_primes (hs (mem_sdiff.mp h).1)
      exact prime_deg_pos hm hir
    · obtain ⟨hm,hir,_⟩ := (mem_factors hi).mp h
      exact prime_deg_pos hm hir
  · exact fun P _ _ => sub_le_self _ (recip_pos P).le

variable [Module.Finite (𝓚) V]

/-- 选择保留全部余数均匀性的筛素因子，给出带单位密度的估计。 -/
theorem origin_selection (hi : I ≠ 0) (hb : monicAt s B) (hls : I.natDegree+l ≤ s)
    (hs : 0 < l) (G : Poly →ₗ[𝓚] V) (b : V) :
    let z := affineCut l (lineRank l G)
    ∃ R ⊆ larger z, R.card ≤ lineRank l G ∧
      ((originFiber I B l G b).card:ℝ)*unitMass I ≤
        (affineFiber l G b).card * (model (larger z \ R) normRecip * (1+rate 2 8)) := by
  let r := lineRank l G
  let z := affineCut l r
  let L := restrictLine l G
  have hp' (P : Poly) (hP : P ∈ larger z) : P.Monic ∧ Irreducible P :=
    ⟨(extra_primes hP).1,(extra_primes hP).2.1⟩
  obtain ⟨R,hR,hr,hgood⟩ := discard_primes L hp' (Nat.mul_div_le l (r+1))
  have hv : ∀ D ⊆ larger z \ R, (∑ P ∈ D, P.natDegree) ≤ 3+4*(8+2)*z →
      residueRange L D = LinearMap.range L ∧ (∑ P ∈ D, P.natDegree) ≤ l := by
    intro D hD hdeg
    have he : (∑ P ∈ D, P.natDegree) ≤ l/(r+1) := by
      by_cases h₀ : z = 0
      · have ht : larger z = ∅ := by
          rw [h₀]
          exact sdiff_eq_empty_iff_subset.mpr (primeSet_mono (Nat.zero_le _))
        have hd : D = ∅ := by
          have hsub : D ⊆ larger z := hD.trans sdiff_subset
          rw [ht] at hsub
          exact Subset.antisymm hsub (empty_subset _)
        rw [hd,sum_empty]
        exact Nat.zero_le _
      · change (∑ P ∈ D, P.natDegree) ≤ 3+4*(8+2)*(l/(r+1)/43) at hdeg
        change l/(r+1)/43 ≠ 0 at h₀
        omega
    exact ⟨hgood D hD he,he.trans (Nat.div_le_self _ _)⟩
  let S := larger z \ R
  have hI (P) (hp : P ∈ S \ factors I) : ¬P ∣ I := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨hm,hir⟩ := hp' P (mem_sdiff.mp h₁).1
    exact fun hd => h₂ ((mem_factors hi).mpr ⟨hm,hir,hd⟩)
  have hz : z < s := (affineCut_room hs r).1.trans_le (by omega)
  have hu := origin_sift hi hb hls (G := G) 8 b
    (show S \ factors I ⊆ larger z from sdiff_subset.trans sdiff_subset) hz hI
    (fun D hD => hv D (hD.trans sdiff_subset))
  refine ⟨R,hR,hr,(mul_le_mul_of_nonneg_right hu (unitMass_pos hi).le).trans ?_⟩
  rw [mul_assoc,mul_right_comm (model _ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (origin_model hi (z := z) (S := S) sdiff_subset)
      (add_pos zero_lt_one (positive_rate _)).le) (Nat.cast_nonneg _)

/-- 单位密度在分子分母抵消，得到仅依赖秩的几何节省。 -/
theorem origin_hit (hi : I ≠ 0) (hb : monicAt s B) (hls : I.natDegree+l ≤ s)
    (hs : 0 < l) (hd : OriginDensity I B l) (G : Poly →ₗ[𝓚] V) (b : V) :
    ((originFiber I B l G b).card:ℝ) ≤
      (16*hitFactor)*(3/4:ℝ)^lineRank l G*(primeDirections I B l).card := by
  let r := lineRank l G
  let z := affineCut l r
  obtain ⟨R,hR,hr,ha⟩ := origin_selection hi hb hls hs G b
  have hh : 0 ≤ 1+rate 2 8 := (add_pos zero_lt_one (positive_rate _)).le
  have hy : ((affineFiber l G b).card:ℝ) ≤ (𝓺:ℝ)^(l-r) := by
    exact_mod_cast affineFiber_card l G b
  have hM : 0 ≤ model (larger z \ R) normRecip := norm_model_nonneg (z := z) sdiff_subset
  have hp : 0 ≤ 16*((primeDirections I B l).card:ℝ)*unitMass I :=
    mul_nonneg (by positivity) (unitMass_pos hi).le
  have hu : (𝓺:ℝ)^l ≤ 3*(l:ℝ)*(16*((primeDirections I B l).card:ℝ)*unitMass I) := by
    refine le_trans hd ?_
    have hn := mul_nonneg (Nat.cast_nonneg l) hp
    linarith only [hn]
  have hm := retained_model (z := z) (r := r) hR hr
  apply le_of_mul_le_mul_right _ (unitMass_pos hi)
  have aux (n : ℕ) (hn : n = tinyCut) :
      ((originFiber I B l G b).card:ℝ)*unitMass I ≤
        (16*(2*(129*(1+rate 2 8)/euler n)))*(3/4:ℝ)^r*(primeDirections I B l).card*unitMass I := by
    have hm' : model (larger z \ R) normRecip * (2/3:ℝ)^r * (euler n * ((z:ℝ)+1)) ≤ 1 :=
      by rw [hn]; exact hm
    exact (affine_combine (z := z) (r := r) (s := l) (lineRank_le l G) hM (euler_pos n)
      hh hp ha hy hm' hu (affineCut_room hs r).2).trans_eq (by ring)
  exact aux tinyCut rfl

end
end OddGoldbach.Critical

end CriticalOriginHit

section CriticalOriginDirection

/-!
# 受限素数方向的有效率

平移量是素数乘 I^(p−1) 再乘一个特征次幂。把素数写成 B + I d，
非零贡献要求 d 落在平移后的线性核内。相应的秩恰是
公共乘子为 I^p 的探测秩。固定首尾类的筛界给出一致的衰减率。
-/

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {I B : Poly} {m s l c : ℕ}

/-- 特征次幂平移方向的非特征次幂部分。 -/
def originDirection (I B d : Poly) : Poly := (B+I*d)*I^(𝓹-1)

/-- 固定自由长度时，允许的平移仍在原空间内。 -/
theorem origin_shift_mem (hi : I ≠ 0) (hb : monicAt s B) (hl : I.natDegree+l ≤ s)
    (hm : s+(𝓹-1)*I.natDegree+𝓹*c ≤ m)
    {d z : Poly} (hd : d ∈ primeDirections I B l) (hz : z ∈ vectors c) :
    originDirection I B d * z^𝓹 ∈ vectors m := by
  obtain ⟨hD,hdeg⟩ := primeDirections_degree hi hb hl hd
  by_cases hz0 : z = 0
  · rw [hz0,zero_pow (char_pos.ne'),mul_zero]
    exact (mem_filter.mp (zero_shift I m)).1
  have hn := short_degree hz hz0
  have h₁ := mul_ne_zero hD.ne_zero (pow_ne_zero (𝓹-1) hi)
  rw [mem_vectors,originDirection,degree_eq_natDegree (mul_ne_zero h₁ (pow_ne_zero 𝓹 hz0)),
    natDegree_mul h₁ (pow_ne_zero 𝓹 hz0),natDegree_mul hD.ne_zero (pow_ne_zero (𝓹-1) hi),
    natDegree_pow,natDegree_pow,hdeg]
  norm_cast
  have := Nat.mul_lt_mul_of_pos_left hn char_pos
  omega

/-- 固定项决定了仿射方程的右端，变量系数不依赖于它。 -/
theorem origin_live (I B : Poly) (l c : ℕ) (f : Frequency) :
    live (primeDirections I B l) (originDirection I B) c f ⊆
      originFiber I B l (fullProbe f (I^𝓹) c) (-(fullProbe f (I^(𝓹-1)) c B)) := by
  intro d hd
  obtain ⟨hd,he⟩ := mem_filter.mp hd
  refine mem_filter.mpr ⟨hd,?_⟩
  apply LinearMap.ext
  intro z
  change f (I^𝓹*d*cubeLine c z) = -f (I^(𝓹-1)*B*cubeLine c z)
  rw [eq_neg_iff_add_eq_zero,← map_add,cubeLine_apply]
  rw [show I^𝓹*d*(untwist z.val)^𝓹+I^(𝓹-1)*B*(untwist z.val)^𝓹 = originDirection I B d*(untwist z.val)^𝓹 by
    unfold originDirection; rw [← pow_pred I]; ring]
  exact he (untwist z.val) (untwist_mem (mem_vectors.mpr (mem_degreeLT.mp z.property)))

/-- 标准差估计的绝对常数。 -/
def originFactor : ℝ := Real.sqrt (16*hitFactor)

/-- 命中率的几何衰减，取平方根后与已有的秩尾界共用同一公比。 -/
theorem origin_rate (hi : I ≠ 0) (hb : monicAt s B) (hls : I.natDegree+l ≤ s)
    (hs : 0 < l) (hd : OriginDensity I B l) (f : Frequency) (c : ℕ) :
    ((live (primeDirections I B l) (originDirection I B) c f).card:ℝ) ≤
      (originFactor * rankBase 1 ^ probeRank f (I^𝓹) l c)^2 * (primeDirections I B l).card := by
  apply (Nat.cast_le.mpr (card_le_card (origin_live I B l c f))).trans
  apply (origin_hit hi hb hls hs hd _ _).trans
  have hs' : 0 ≤ 16*hitFactor := mul_nonneg (by norm_num) hitFactor_pos.le
  have ht : (3/4:ℝ) ≤ rankBase 1 ^ 2 := rankBase_block (by decide : 0 < 1)
  rw [fullProbe_rank,originFactor,mul_pow,Real.sq_sqrt hs',← pow_mul,mul_comm _ 2,pow_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht _) hs') (Nat.cast_nonneg _)

end
end OddGoldbach.Critical

end CriticalOriginDirection

section CriticalOriginProject

/-!
# 投影的实值表示与乘数方向不变性

把实值函数嵌入复数域便于傅里叶计算。投影后的频率和
精确等于原实值函数的无筛陪集平均，因而无需比较不同的归一化。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {m s l n c : ℕ} {I B J x : Poly} {G : Poly → Poly → ℝ}

/-- 复值频带投影在实值输入上就是实值的平移平均。 -/
theorem origin_project_wave (A : Finset Poly) (G : Poly → Poly → ℝ)
    (hx : x ∈ vectors m) (hn : n ≤ m) (J : Poly) :
    (originProject J n (fun u => ∑ d ∈ A, G d u) x : ℂ) =
      wave (keptModes m J n) (combined m A (fun d u => (G d u:ℂ))) x := by
  have hpos : 0 < (shifts J n).card := card_pos.mpr ⟨0,zero_shift _ _⟩
  rw [originProject,Complex.ofReal_div,Complex.ofReal_natCast]
  simp only [Complex.ofReal_sum]
  rw [probe_projection A (fun d u => (G d u:ℂ)) hx hn J,mul_comm,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hpos.ne')]

/-- 实数绝对误差等于对应复数波的范数。 -/
theorem origin_project_norm (A : Finset Poly) (G : Poly → Poly → ℝ)
    (hx : x ∈ vectors m) (hn : n ≤ m) (J : Poly) :
    |(∑ d ∈ A, G d x) - originProject J n (fun u => ∑ d ∈ A, G d u) x| =
      ‖(∑ d ∈ A, (G d x:ℂ)) -
        wave (keptModes m J n) (combined m A (fun d u => (G d u:ℂ))) x‖ := by
  rw [← origin_project_wave A G hx hn J,← Complex.ofReal_sum,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

/-- 几何条件给出傅里叶估计所需的完整平移不变性。 -/
theorem origin_stable (hi : I ≠ 0) (hb : monicAt s B) (hl : I.natDegree+l ≤ s)
    (hm : s+(𝓹-1)*I.natDegree+𝓹*c ≤ m)
    (hs : ∀ d ∈ primeDirections I B l, ∀ z ∈ vectors c, ∀ x ∈ vectors m,
      G d (x+(B+I*d)*I^(𝓹-1)*z^𝓹) = G d x) :
    Stable m c (primeDirections I B l) (originDirection I B) (fun d x => (G d x:ℂ)) := by
  intro d hd z hz
  exact ⟨origin_shift_mem hi hb hl hm hd hz,fun x hx => congrArg Complex.ofReal (hs _ hd _ hz _ hx)⟩

end
end OddGoldbach.Critical

end CriticalOriginProject

section CriticalOriginClass

/-!
# 首尾固定的单素数槽

以单槽 Hayes 估计计数。每个命中规定标签的素数都能唯一写成
B + I d，余数条件给出整除关系，高位标签控制商 d 的自由位数。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open FqMonicThree.Jet

variable {I B P : Poly} {l s h : ℕ}

/-- 次数大于模数的所有素数槽都计入主项。 -/
theorem origin_unit_slots (hi : I.Monic) (hs : I.natDegree < s) :
    (primes s).card ≤ (unitSlots (fun _ : Unit => s) I).card := by
  apply card_le_card_of_injOn (fun P : Poly => fun _ : Unit => P)
  · intro P hp
    obtain ⟨hm,hir,hd⟩ := mem_primes.mp hp
    refine mem_filter.mpr ⟨mem_slots.mpr (fun _ => mem_primes.mp hp),?_⟩
    have hu : IsCoprime P I := hir.coprime_iff_not_dvd.mpr fun he =>
      hs.not_ge (hd.symm.trans_le (natDegree_le_of_dvd he hi.ne_zero))
    simpa [slotProduct] using hu
  · intro P _ Q _ he
    exact congrFun he ()

/-- 一个 Hayes 类中的首一多项式对应窗口内的整商。 -/
theorem origin_digits (hi : I.Monic) (hb : monicAt s B) (hu : IsCoprime I B)
    (hl : l+I.natDegree+h=s) (hp : monicAt s P)
    (hx : falls (MonoidHom.id _) (mixedRayAt (𝓚) h I ⟨B,hb.1,hu.symm⟩) P) :
    (P-B)/I ∈ vectors l ∧ I*((P-B)/I) = P-B := by
  obtain ⟨ht,he⟩ := hx
  simp only [MonoidHom.id_apply,mixedRayAt,Prod.mk.injEq,equal_residue] at he
  have hd : I ∣ P-B := by simpa only [neg_sub] using dvd_neg.mpr he.1
  have hh : high h P = high h B := by
    simp only [high,dite_eq_left hp.1,dite_eq_left hb.1]
    exact he.2
  have heq := EuclideanDomain.mul_div_cancel' hi.ne_zero hd
  refine ⟨?_,heq⟩
  have hv := (high_eq hp hb (show h ≤ s by omega)).mp hh
  rw [mem_vectors,← heq,small_mul_iff hi.ne_zero (by omega),
    show s-h-I.natDegree=l by omega] at hv
  exact mem_vectors.mpr hv

/-- 将命中标签的单槽计数下界转给素数方向数。 -/
theorem origin_slot_lower (hi : I.Monic) (hb : monicAt s B) (hu : IsCoprime I B)
    (hl : l+I.natDegree+h=s) (hp : 0 < l) :
    (primes s).card / ((phi I:ℝ)*(𝓺:ℝ)^h) ≤
      (primeDirections I B l).card + ((I.natDegree:ℝ)+h+2)*Real.sqrt ((𝓺:ℝ)^s) := by
  let D := fun _ : Unit => s
  let t := mixedRayAt (𝓚) h I ⟨B,hb.1,hu.symm⟩
  let S := classSlots D (MonoidHom.id _) t
  have hd (x : Unit → Poly) (hx : x ∈ S) :
      (x ()-B)/I ∈ vectors l ∧ I*((x ()-B)/I) = x ()-B := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    obtain ⟨hm,_,he⟩ := mem_slots.mp h₁ ()
    apply origin_digits hi hb hu hl ⟨hm,he⟩
    simpa [slotProduct,t] using h₂
  have hs : S.card ≤ (primeDirections I B l).card := by
    apply card_le_card_of_injOn (fun x : Unit → Poly => (x ()-B)/I)
    · intro x hx
      obtain ⟨hv,he⟩ := hd x hx
      refine mem_filter.mpr ⟨hv,?_⟩
      rw [he,add_sub_cancel]
      exact (mem_slots.mp (mem_filter.mp hx).1 ()).2.1
    · intro x hx y hy he
      have hh := congrArg (fun z => I*z) he
      change I*((x ()-B)/I) = I*((y ()-B)/I) at hh
      rw [(hd x hx).2,(hd y hy).2] at hh
      exact funext fun i => by cases i; exact sub_left_inj.mp hh
  have hv := (abs_le.mp (full_slots hi D (fun _ => by unfold D; omega) t)).1
  rw [hayes_card,Nat.cast_mul,Nat.cast_pow] at hv
  have herr : slotError I h D = ((I.natDegree:ℝ)+h+2)*Real.sqrt ((𝓺:ℝ)^s) := by
    simp [slotError,D]
  rw [← herr]
  refine (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (origin_unit_slots hi (show I.natDegree < s by omega))) (by positivity)).trans ?_
  have he : (S.card:ℝ) ≤ (primeDirections I B l).card := Nat.cast_le.mpr hs
  unfold S at he
  linarith only [hv,he]

end
end OddGoldbach.Critical

end CriticalOriginClass

section CriticalOriginDensity

/-!
# 辅助素数在任意固定首尾类中的统一下界

将槽误差乘上 Hayes 群大小及多项式次数，随后与素数计数主项比较。
首尾窗口总长度有固定上界时，平方根节省可吸收这些损失。
单位密度保留在不等式中，以便和后续丢弃筛素数造成的损失抵消。
-/

open Polynomial Finset Filter
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {I B : Poly} {l h s T : ℕ}

/-- 固定窗口总长度后，槽估计的平方根误差可以一致吸收。 -/
theorem origin_error (T : ℕ) :
    ∀ᶠ s : ℕ in atTop, ∀ {I : Poly} {h : ℕ}, I.Monic → I.natDegree+h ≤ T →
    6*(s:ℝ)*((I.natDegree:ℝ)+h+2)*((phi I:ℝ)*(𝓺:ℝ)^h)*Real.sqrt ((𝓺:ℝ)^s) ≤ (𝓺:ℝ)^s := by
  filter_upwards [exp_eventually ((6*(T+2)*𝓺^T)^2) 2] with s hs I h hi ht
  have ht' : (I.natDegree:ℝ) + h ≤ T := by exact_mod_cast ht
  have hφ : (phi I:ℝ)*(𝓺:ℝ)^h ≤ (𝓺:ℝ)^T := by
    exact_mod_cast (Nat.mul_le_mul_right (𝓺^h) (phi_le hi)).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right order_pos ht)
  have hb : (6*((T:ℝ)+2)*(𝓺:ℝ)^T*s)^2 ≤ (𝓺:ℝ)^s := by
    rw [mul_pow]
    exact_mod_cast hs
  have hh : 6*(s:ℝ)*((I.natDegree:ℝ)+h+2)*((phi I:ℝ)*(𝓺:ℝ)^h) ≤ Real.sqrt ((𝓺:ℝ)^s) :=
    calc
      _ ≤ 6*(s:ℝ)*((T:ℝ)+2)*(𝓺:ℝ)^T := mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add ht' le_rfl) (by positivity))
        hφ (by positivity) (by positivity)
      _ = 6*((T:ℝ)+2)*(𝓺:ℝ)^T*s := by ring
      _ ≤ _ := (Real.le_sqrt (by positivity) (by positivity)).mpr hb
  exact (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by positivity))

/-- 主项和误差项的简化，先不代入具体群大小。 -/
theorem origin_balance {N p a r k z u : ℝ}
    (hr : 0 < r) (hz : 0 ≤ z) (hp : N ≤ 3*z*p)
    (ha : p/r ≤ a + k*u) (he : 6*z*k*r*u ≤ N) :
    N ≤ 6*z*a*r := by
  have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mp ha) hz
  linarith only [hp,h,he]

/-- 首尾总长度在 T 以内时，素数方向下界对所有类一致成立。 -/
theorem origin_density (T : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ {I B : Poly} {s h : ℕ}, I.Monic → monicAt s B → IsCoprime I B →
    I.natDegree+h ≤ T → l+I.natDegree+h=s → OriginDensity I B l := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 (origin_error T)
  filter_upwards [eventually_ge_atTop (r+T+1)] with l hl I B s h hi hb hu ht hs
  have hn : 0 < l := by omega
  have he := origin_balance
    (mul_pos (Nat.cast_pos.mpr (phi_pos hi)) (pow_pos (by positivity : (0:ℝ) < 𝓺) h))
    (Nat.cast_nonneg s) (prime_count_lower (s := s) (by omega))
    (origin_slot_lower hi hb hu hs hn) (hr s (by omega) hi ht)
  have hsl : 6*(s:ℝ) ≤ 16*l := by exact_mod_cast (show 6*s ≤ 16*l by omega)
  unfold OriginDensity
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (𝓺:ℝ)^I.natDegree*(𝓺:ℝ)^h by positivity)
  calc
    _ = (𝓺:ℝ)^s := by rw [← pow_add,← pow_add,← add_assoc,hs]
    _ ≤ _ := he
    _ ≤ 16*(l:ℝ)*(primeDirections I B l).card * ((𝓺:ℝ)^I.natDegree*unitMass I*(𝓺:ℝ)^h) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hsl (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right (phi_le_unitMass hi) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

end
end OddGoldbach.Critical

end CriticalOriginDensity

section CriticalOriginTail

/-!
# 固定首尾类上高秩尾的统一消去

任给正误差，先选择一个与模数及窗口长度无关的秩阈值。
对所有通过素数方向密度下界的类作傅里叶估计，
在规定的筛生存概率单位下得到同一个误差界。
-/

open Polynomial Finset Filter
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 筛后绝对误差可以一致控制，阈值不依赖首尾窗口和各类标签。 -/
theorem origin_tail {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, OriginTail ε j := by
  have hk := sieveFactor_pos 0
  obtain ⟨r,hr⟩ := rank_tail (by decide : 0 < 1) originFactor (div_pos he hk)
  filter_upwards [eventually_ge_atTop r] with j hj
  intro m y l c s n F I A B J G hi hb hls hm hy hc hl hjc hdeg hd hn hD hG hS
  have hh := congrArg (· * I.natDegree) char_pred
  rw [add_mul,one_mul] at hh
  have hu : 𝓹*I.natDegree+l+𝓹*c ≤ m := by omega
  have hcy := Nat.mul_le_mul_left 𝓹 hc
  have hroom : Room m y l c 0 := ⟨hy,hl,hc,by omega⟩
  let U := primeDirections I B l
  let H (d x : Poly) := (G d x:ℂ)
  have hg (d : Poly) (hd : d ∈ U) (x : Poly) (hx : x ∈ vectors m) : ‖H d x‖ ≤ 1 :=
    by simpa only [H,Complex.norm_real,Real.norm_eq_abs] using hG d hd x hx
  have hs : Stable m c U (originDirection I B) H := origin_stable hi hb hls hm hS
  have hδ (t : ℕ) : 0 ≤ originFactor * rankBase 1 ^ t :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (rankBase_bounds (by decide : 0 < 1)).1.le _)
  -- 从投影未保留的频率得到一个显式的有限秩尾。
  have htail := origin_concentrated hroom F A hi hu hjc hdeg hd hn hg hs
    (fun t => originFactor * rankBase 1 ^ t) hδ
    (fun f _ _ => origin_rate hi hb hls (by omega) hD f c)
  -- 投影是无筛的陪集平均，只在最后对原坐标作筛。
  have hv (x : Poly) (hx : x ∈ sifted m y F A I) :=
    origin_project_norm U G (mem_filter.mp hx).1 (show n ≤ m by omega) J
  rw [sum_congr rfl hv]
  apply htail.trans
  rw [mul_assoc (_ * _ * _) (sieveFactor _)]
  exact mul_le_mul_of_nonneg_left
    (by rw [mul_comm]; exact ((lt_div_iff₀ hk).mp (hr j hj c hjc)).le)
    (mul_nonneg (mul_nonneg (by positivity) (offMass_pos _ _ _).le) (Nat.cast_nonneg _))

end
end OddGoldbach.Critical

end CriticalOriginTail

end
