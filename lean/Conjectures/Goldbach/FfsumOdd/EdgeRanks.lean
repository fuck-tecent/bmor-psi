import Conjectures.Goldbach.FfsumOdd.CriticalEnergy
import Conjectures.Goldbach.FfsumOdd.RoughTools
import Conjectures.Goldbach.FfsumOdd.Profile
import Conjectures.Goldbach.FfsumOdd.CriticalBilinear

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternEdgeMixed in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternEdgeCharacter

/-!
# 商环的标准加法特征及低次窗口正交性

取除以首一模数后余项的最高一位作加法参数。次数不足以相乘到最高一位
的两个窗口互相正交，反过来乘一个恰好升至该位的单项式即可检出非零余类。
-/

open Finset Polynomial
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical

noncomputable section

variable {A B H Y : Poly} {j h : ℕ}

/-- 余类惟一的低次代表元。 -/
abbrev rep (hm : A.Monic) := AdjoinRoot.modByMonicHom hm

/-- 代表元必属于次数等于模数次数的窗口。 -/
theorem rep_mem (hm : A.Monic) (z : AdjoinRoot A) : rep hm z ∈ vectors A.natDegree := by
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective z
  rw [rep,AdjoinRoot.modByMonicHom_mk,mem_vectors]
  exact (degree_modByMonic_lt f hm).trans_le degree_le_natDegree

/-- 低次多项式提升后再取代表等于原多项式。 -/
theorem rep_mk (hm : A.Monic) (hf : H ∈ vectors A.natDegree) :
    rep hm (AdjoinRoot.mk A H) = H := by
  rw [rep,AdjoinRoot.modByMonicHom_mk,modByMonic_eq_self_iff hm,
    degree_eq_natDegree hm.ne_zero]
  exact mem_vectors.mp hf

/-- 标准加法特征。 -/
def standard (hm : A.Monic) : AddChar (AdjoinRoot A) ℂ where
  toFun z := additive ((rep hm z).coeff (A.natDegree-1))
  map_zero_eq_one' := by simp [AddChar.map_zero_eq_one]
  map_add_eq_mul' _ _ := by rw [map_add,coeff_add,AddChar.map_add_eq_mul]

theorem standard_eq_one (hm : A.Monic) (z : AdjoinRoot A)
    (h : (rep hm z).coeff (A.natDegree-1) = 0) : standard hm z = 1 := by
  change additive _ = _
  rw [h,AddChar.map_zero_eq_one]

/-- 在模数内的两个互补短窗口相乘，达不到标准位。 -/
theorem low_pair (hm : A.Monic) (hh : j+h = A.natDegree) (z : AdjoinRoot A)
    (hz : rep hm z ∈ vectors j) (hH : H ∈ vectors h) :
    standard hm (z * AdjoinRoot.mk A H) = 1 := by
  by_cases hy : rep hm z = 0
  · have he := AdjoinRoot.mk_leftInverse hm z
    rw [show AdjoinRoot.modByMonicHom hm z = 0 from hy,map_zero] at he
    simp [← he]
  by_cases hx : H = 0
  · simp [hx]
  have h₁ := short_degree hz hy
  have h₂ := short_degree hH hx
  have hd : (rep hm z * H).natDegree < A.natDegree-1 := by
    rw [natDegree_mul hy hx]; omega
  have hk : rep hm z * H ∈ vectors A.natDegree := mem_vectors.mpr
    (degree_le_natDegree.trans_lt (by exact_mod_cast (show (rep hm z * H).natDegree <
      A.natDegree by omega)))
  have he : z * AdjoinRoot.mk A H = AdjoinRoot.mk A (rep hm z * H) := by
    rw [map_mul,rep,AdjoinRoot.mk_leftInverse hm z]
  rw [he]
  apply standard_eq_one
  rw [rep_mk hm hk]
  exact coeff_eq_zero_of_natDegree_lt hd

/-- 不在短窗口里的余类可由互补窗口内的一个单项式检出。 -/
theorem detect (hm : A.Monic) (hh : j+h = A.natDegree) (z : AdjoinRoot A)
    (hz : rep hm z ∉ vectors j) :
    ∃ H ∈ vectors h, standard hm (z * AdjoinRoot.mk A H) ≠ 1 := by
  have hy : rep hm z ≠ 0 := by
    intro he
    apply hz
    rw [he,mem_vectors,degree_zero]
    exact WithBot.bot_lt_coe _
  have h₁ := short_degree (rep_mem hm z) hy
  have h₂ : j ≤ (rep hm z).natDegree := by
    apply le_of_not_gt
    intro hd
    exact hz (mem_vectors.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast hd)))
  let H : Poly := X ^ (A.natDegree-1-(rep hm z).natDegree)
  have hH : H ≠ 0 := pow_ne_zero _ X_ne_zero
  have hg : H.natDegree = A.natDegree-1-(rep hm z).natDegree := natDegree_X_pow _
  have hv : H ∈ vectors h := mem_vectors.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast (show H.natDegree < h by omega)))
  have hd : (rep hm z * H).natDegree = A.natDegree-1 := by
    rw [natDegree_mul hy hH]; omega
  have hk : rep hm z * H ∈ vectors A.natDegree := mem_vectors.mpr
    (degree_le_natDegree.trans_lt (by exact_mod_cast (show (rep hm z * H).natDegree <
      A.natDegree by omega)))
  have he : z * AdjoinRoot.mk A H = AdjoinRoot.mk A (rep hm z * H) := by
    rw [map_mul,rep,AdjoinRoot.mk_leftInverse hm z]
  have hn : (rep hm z * H).coeff (A.natDegree-1) ≠ 0 := by
    rw [← hd]
    exact leadingCoeff_ne_zero.mpr (mul_ne_zero hy hH)
  obtain ⟨a,ha⟩ := additive_separates hn
  refine ⟨a • H,vector_scale hv a,?_⟩
  rw [show z * AdjoinRoot.mk A (a • H) = AdjoinRoot.mk A (a • (rep hm z * H)) by
    rw [← Polynomial.C_mul',← Polynomial.C_mul',map_mul,map_mul,mul_left_comm,he]]
  change additive ((rep hm _).coeff (A.natDegree-1)) ≠ 1
  rw [rep_mk hm (vector_scale hk a),← Polynomial.C_mul',coeff_C_mul]
  exact ha

/-- 标准加法特征本原。 -/
theorem primitive_standard (hm : A.Monic) : (standard hm).IsPrimitive := by
  intro z hz he
  have hh : rep hm z ∉ vectors 0 := by
    intro h
    have hn : rep hm z ≠ 0 := fun h₀ => hz (by
      rw [← AdjoinRoot.mk_leftInverse hm z,show AdjoinRoot.modByMonicHom hm z = 0 from h₀,map_zero])
    exact (Nat.not_lt_zero _) (short_degree h hn)
  obtain ⟨H,_,ht⟩ := detect hm (Nat.zero_add _) z hh
  exact ht (DFunLike.congr_fun he (AdjoinRoot.mk A H))

/-- 标准特征在完整的互补窗口上的和。 -/
theorem window_sum (hm : A.Monic) (hh : j+h = A.natDegree) (z : AdjoinRoot A) :
    (∑ H ∈ vectors h, standard hm (z * AdjoinRoot.mk A H)) =
      if rep hm z ∈ vectors j then (𝓺:ℂ)^h else 0 := by
  by_cases hx : rep hm z ∈ vectors j
  · rw [ite_eq_left hx,sum_congr rfl (fun _ hg => low_pair hm hh z hx hg)]
    simp [card_vectors]
  rw [ite_eq_right hx]
  obtain ⟨t,ht,hn⟩ := detect hm hh z hx
  have he := sum_shift ht (fun H => standard hm (z * AdjoinRoot.mk A H))
  simp only [map_add,mul_add,AddChar.map_add_eq_mul,← sum_mul] at he
  exact (mul_right_eq_self₀.mp he).resolve_left hn

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeCharacter

section PatternEdgeJet

/-!
# 二阶局部射线上的对数导数

有限处模 X² 的单位给出加法参数 −f₁/f₀。无穷处取同一参数，
应用到一次不可约 X−x 时分别给出 x⁻¹ 与 x。于是 Hayes 的混合平方根界
可以直接用于两个任意加法特征构成的 Kloosterman 和。
-/

open Polynomial Finset FqMonicThree.Jet FqMonicThree.TrueL
open FqMonicThree.RayApprox FqMonicThree.Twist
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {K : Type} [Field K]

/-- 单位的负对数导数。只取原点处常数项与一次项。 -/
def digit (u : (TruncAt K 1)ˣ) : K :=
  -((repAt K 1 u).coeff 1) / (repAt K 1 u).coeff 0

/-- 对单位代表元直接读取两位。 -/
theorem digit_mk {u : (TruncAt K 1)ˣ} {f : K[X]} (hu : (u : TruncAt K 1) = classAt K 1 f) :
    digit u = -f.coeff 1 / f.coeff 0 := by
  rw [digit,hu,coeff_classAt K 1 1 le_rfl,coeff_classAt K 1 0 (by decide)]

/-- 单位在原点取非零值。 -/
theorem digit_ne (u : (TruncAt K 1)ˣ) : (repAt K 1 u).coeff 0 ≠ 0 := by
  rw [← evalAtZero_mk K 1,class_repAt]
  exact (u.isUnit.map (evalAtZero K 1)).ne_zero

/-- 负对数导数把乘法变成加法。 -/
theorem digit_mul (u v : (TruncAt K 1)ˣ) : digit (u*v) = digit u + digit v := by
  have hzero (p q : K[X]) : (p*q).coeff 0 = p.coeff 0*q.coeff 0 := by
    simp only [coeff_zero_eq_eval_zero,eval_mul]
  have he (p q : K[X]) : (p*q).coeff 1 = p.coeff 1*q.coeff 0 + p.coeff 0*q.coeff 1 := by
    have h := congrArg (fun r : K[X] => r.coeff 0) (show derivative (p*q) = _ from derivative_mul)
    simpa only [coeff_add,hzero,coeff_derivative,zero_add,Nat.cast_zero,mul_one] using h
  have hm : ((u*v : (TruncAt K 1)ˣ) : TruncAt K 1) =
      classAt K 1 (repAt K 1 u * repAt K 1 v) := by rw [map_mul,class_repAt,class_repAt]; rfl
  rw [digit_mk hm,hzero,he,digit,digit]
  have h₁ := digit_ne u
  have h₂ := digit_ne v
  field_simp
  ring

/-- 乘法单位的加法参数为零。 -/
theorem digit_one : digit (1 : (TruncAt K 1)ˣ) = 0 := by
  rw [digit_mk (f:=1) (by rw [map_one]; rfl)]
  rw [coeff_one,ite_eq_right (by decide),neg_zero,zero_div]

/-- 取原点和无穷处各一位组成的角色。 -/
def twice (ψ φ : AddChar K ℂ) : ((TruncAt K 1)ˣ × unitsAt K 1) →* ℂˣ :=
  MonoidHom.toHomUnits {
    toFun := fun u => ψ (digit u.1) * φ (digit u.2.val)
    map_one' := by change ψ (digit 1) * φ (digit 1) = 1; simp [digit_one]
    map_mul' := by
      intro u v
      change ψ (digit (u.1*v.1)) * φ (digit (u.2.val*v.2.val)) = _
      rw [digit_mul,digit_mul,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
      ring }

/-- 计算混合角色的复数值。 -/
theorem twice_val (ψ φ : AddChar K ℂ) (u : (TruncAt K 1)ˣ) (v : unitsAt K 1) :
    (twice ψ φ (u,v) : ℂ) = ψ (digit u) * φ (digit v.val) := rfl

/-- 非零 x 对应的一次式在原点可逆。 -/
theorem linear_unit {x : K} (hx : x ≠ 0) : IsCoprime (X - C x) (X^2) := by
  apply IsCoprime.pow_right
  rw [isCoprime_comm,irreducible_X.coprime_iff_not_dvd,X_dvd_iff]
  simp [hx]

/-- 一次式在原点处的加法参数就是根的倒数。 -/
theorem digit_linear (x : K) (hu : IsCoprime (X-C x) (X^2)) :
    digit (K:=K) (residueUnit K (X-C x) (X^2) hu) = x⁻¹ := by
  rw [digit_mk (f:=X-C x) (residueUnit_val _ _ _ _)]
  simp

/-- 倒多项式的一次位恢复根本身。 -/
theorem digit_reverse (x : K) (hm : (X-C x).Monic) :
    digit (reciprocalAt K 1 (X-C x) hm).val = x := by
  rw [digit_mk (reciprocalAt_val K 1 (X-C x) hm),coeff_zero_reverse,
    coeff_one_reverse,nextCoeff_X_sub_C,hm,neg_neg,div_one]

/-- 只要倒数方向的加法特征非平凡，就能在固定的无穷处构造非平凡值。 -/
theorem twice_nontrivial {ψ : AddChar K ℂ} (hψ : ψ ≠ 0) (φ : AddChar K ℂ) :
    twice ψ φ ≠ 1 := by
  obtain ⟨z,hz⟩ := AddChar.ne_zero_iff.mp hψ
  have hz' : z ≠ 0 := fun h => hz (by rw [h,AddChar.map_zero_eq_one])
  let u := residueUnit K (X-C z⁻¹) (X^2) (linear_unit (inv_ne_zero hz'))
  intro h
  have hh := congrArg (fun χ : ((TruncAt K 1)ˣ × unitsAt K 1) →* ℂˣ =>
    (χ (u,1) : ℂ)) h
  change (twice ψ φ (u,1) : ℂ) = 1 at hh
  rw [twice_val,show (1 : unitsAt K 1).val = 1 by rfl,digit_one,
    AddChar.map_zero_eq_one,mul_one,digit_linear,inv_inv] at hh
  exact hz hh

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeJet

section PatternEdgeField

/-!
# 任意有限域上的倒数相位完全和

将一次闭点分成原点和非零点，先应用混合角色界。
线性频率为零时，倒数置换给出更精确的常数。
-/

open Polynomial Finset FqMonicThree.Jet FqMonicThree.TrueL
open FqMonicThree.RayApprox FqMonicThree.Twist
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- 在非单位处延拓为零的倒数相位。 -/
def wave {R : Type} [CommRing R] (ψ : AddChar R ℂ) (x : R) : ℂ :=
  if IsUnit x then ψ (Ring.inverse x) else 0

/-- 倒数相位与任意线性相位的完全和。 -/
def complete {R : Type} [CommRing R] [Fintype R] (ψ φ : AddChar R ℂ) : ℂ :=
  ∑ x : R, wave ψ x * φ x

omit [Fintype K] in
/-- 在有限域上，一次闭点的权恰是倒数相位乘线性相位。 -/
theorem ray_linear (ψ φ : AddChar K ℂ) (x : K) :
    rayWeight K (X^2) 1 (twice ψ φ) (X - C x) = wave ψ x * φ x := by
  by_cases hx : x = 0
  · subst x
    have hh : ¬((X-C (0:K)).Monic ∧ IsCoprime (X-C (0:K)) (X^2)) := by
      intro h
      have hc := h.2
      rw [map_zero,sub_zero,irreducible_X.coprime_iff_not_dvd] at hc
      exact hc (dvd_pow_self _ (by decide))
    rw [rayWeight,dite_eq_right hh,wave,ite_eq_right (not_isUnit_zero),zero_mul]
  have hh := And.intro (monic_X_sub_C x) (linear_unit hx)
  rw [rayWeight,dite_eq_left hh,mixedRayAt,twice_val,digit_linear,digit_reverse,wave,
    ite_eq_left (isUnit_iff_ne_zero.mpr hx),Ring.inverse_eq_inv]

/-- 一个有限环同时满足完全和界与零线性频率的精确界。 -/
structure Quality (R : Type) [CommRing R] [Fintype R] (L : ℝ) : Prop where
  general : ∀ ψ : AddChar R ℂ, ψ.IsPrimitive → ∀ φ, ‖complete ψ φ‖ ≤ L
  constant : ∀ ψ : AddChar R ℂ, ψ.IsPrimitive → ‖complete ψ 0‖ ≤ 1

/-- 有限域上取二倍平方根。 -/
theorem field_quality : Quality K (2 * Real.sqrt (Fintype.card K)) := by
  have hh (ψ : AddChar K ℂ) (hp : ψ.IsPrimitive) : ψ ≠ 0 := by
    intro he
    exact hp (one_ne_zero : (1:K) ≠ 0) (by ext; simp [he])
  constructor
  · intro ψ hp φ
    have h := mixed_root_bound K (X^2) (monic_X_pow _) 1 1 (by decide)
      (twice ψ φ) (twice_nontrivial (hh ψ hp) φ)
    have hsum := mixedLambda_eq_closedPoints K (X^2) 1 (twice ψ φ) K
    simp only [Module.finrank_self, minpoly.eq_X_sub_C', natDegree_X_sub_C, Nat.div_one,
      pow_one,ray_linear] at hsum
    rw [hsum,natDegree_X_pow,pow_one] at h
    norm_num [complete] at h ⊢
    exact h
  · intro ψ hp
    have hz : ∑ x : K, ψ x⁻¹ = 0 :=
      (Equiv.sum_comp (Equiv.inv K) ψ).trans (AddChar.sum_eq_zero_iff_ne_zero.mpr (hh ψ hp))
    have he (x : K) : wave ψ x * (0 : AddChar K ℂ) x = ψ x⁻¹ - if x = 0 then 1 else 0 := by
      by_cases hx : x = 0 <;> simp [wave,hx,Ring.inverse_eq_inv]
    rw [complete]
    simp only [he,sum_sub_distrib,hz]
    simp

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeField

section PatternEdgePair

/-!
# 完全和的中国剩余分解

把任意加法特征限制到两个坐标轴，用环同构在两坐标分别计算单位的逆。
本原性沿两个坐标保留，故平方根估计的系数相乘，而常数项始终以一控制。
-/

open Finset
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  (e : S × T ≃+* R)

/-- 限制到第一坐标。 -/
def fstChar (ψ : AddChar R ℂ) : AddChar S ℂ where
  toFun x := ψ (e (x,0))
  map_zero_eq_one' := by change ψ (e 0) = 1; simp
  map_add_eq_mul' x y := by
    rw [show (x+y,(0:T)) = (x,0)+(y,0) by simp,map_add,AddChar.map_add_eq_mul]

/-- 限制到第二坐标。 -/
def sndChar (ψ : AddChar R ℂ) : AddChar T ℂ where
  toFun y := ψ (e (0,y))
  map_zero_eq_one' := by change ψ (e 0) = 1; simp
  map_add_eq_mul' x y := by
    rw [show ((0:S),x+y) = (0,x)+(0,y) by simp,map_add,AddChar.map_add_eq_mul]

/-- 两个轴上的取值之积恢复原特征。 -/
theorem split_char (ψ : AddChar R ℂ) (x : S) (y : T) :
    ψ (e (x,y)) = fstChar e ψ x * sndChar e ψ y := by
  change _ = ψ (e (x,0)) * ψ (e (0,y))
  rw [← AddChar.map_add_eq_mul,← map_add]
  simp

/-- 两个限制保持本原性。 -/
theorem primitive_pair {ψ : AddChar R ℂ} (hp : ψ.IsPrimitive) :
    (fstChar e ψ).IsPrimitive ∧ (sndChar e ψ).IsPrimitive := by
  constructor
  · intro x hx he
    apply hp (show e (x,0) ≠ 0 by simpa using hx)
    ext z
    obtain ⟨⟨s,t⟩,rfl⟩ := e.surjective z
    rw [AddChar.mulShift_apply,← map_mul,Prod.mk_mul_mk,zero_mul]
    exact DFunLike.congr_fun he s
  · intro y hy he
    apply hp (show e (0,y) ≠ 0 by simpa using hy)
    ext z
    obtain ⟨⟨s,t⟩,rfl⟩ := e.surjective z
    rw [AddChar.mulShift_apply,← map_mul,Prod.mk_mul_mk,zero_mul]
    exact DFunLike.congr_fun he t

/-- 单位判定和逆运算在直积上分别计算。 -/
theorem split_wave (ψ : AddChar R ℂ) (x : S) (y : T) :
    wave ψ (e (x,y)) = wave (fstChar e ψ) x * wave (sndChar e ψ) y := by
  have hu : IsUnit (e (x,y)) ↔ IsUnit x ∧ IsUnit y := by
    rw [← Prod.isUnit_iff (x := (x,y))]
    exact ⟨fun h => by simpa using h.map e.symm,fun h => h.map e⟩
  by_cases hx : IsUnit x
  · by_cases hy : IsUnit y
    · have hh := hu.mpr ⟨hx,hy⟩
      have hm : Ring.inverse (e (x,y)) = e (Ring.inverse x,Ring.inverse y) := by
        rw [← mul_one (Ring.inverse _),Ring.inverse_mul_eq_iff_eq_mul _ _ _ hh,
          ← map_mul,Prod.mk_mul_mk,Ring.mul_inverse_cancel x hx,Ring.mul_inverse_cancel y hy]
        exact (map_one e).symm
      rw [wave,wave,wave,ite_eq_left hh,ite_eq_left hx,ite_eq_left hy,hm,split_char]
    · simp [wave,Prod.isUnit_iff,hy]
  · simp [wave,Prod.isUnit_iff,hx]

variable [Fintype R] [Fintype S] [Fintype T]

/-- 完全和恰好为两个小环上的完全和之积。 -/
theorem split_complete (ψ φ : AddChar R ℂ) :
    complete ψ φ = complete (fstChar e ψ) (fstChar e φ) *
      complete (sndChar e ψ) (sndChar e φ) := by
  rw [complete,← e.toEquiv.sum_comp (fun x => wave ψ x * φ x),Fintype.sum_prod_type,
    complete,complete,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change wave ψ (e (x,y)) * φ (e (x,y)) = _
  rw [split_wave,split_char]
  ring

/-- 两个环的完全和估计合成为直积环的估计。 -/
theorem quality_pair (e : S × T ≃+* R) {L M : ℝ} (hs : Quality S L) (ht : Quality T M) :
    Quality R (L*M) := by
  constructor
  · intro ψ hp φ
    obtain ⟨h₁,h₂⟩ := primitive_pair e hp
    rw [split_complete e,norm_mul]
    have h := hs.general _ h₁ (fstChar e φ)
    exact mul_le_mul h (ht.general _ h₂ _) (norm_nonneg _) ((norm_nonneg _).trans h)
  · intro ψ hp
    obtain ⟨h₁,h₂⟩ := primitive_pair e hp
    rw [split_complete e,norm_mul]
    exact (mul_le_mul (hs.constant _ h₁) (ht.constant _ h₂) (norm_nonneg _) zero_le_one).trans
      (by norm_num)

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgePair

section PatternEdgeCRT

/-!
# 无平方模数的完全倒数和

沿首一不可约因子的有限集合归纳。每个因子只付一个 2，
故粗糙模数上的额外费用仅依赖截断比。
-/

open Finset Polynomial UniqueFactorizationMonoid
open OddGoldbach.Crt
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {A B : Poly}

/-- 为首一模数选定一个有限枚举。 -/
abbrev residues (h : A.Monic) : Fintype (AdjoinRoot A) := by
  have : Finite (AdjoinRoot A) := (Nat.card_pos_iff.mp (by rw [rc h]; positivity)).2
  exact Fintype.ofFinite _

/-- 允许任意枚举，以便沿模数恒等式转移。 -/
def GoodMod (A : Poly) (L : ℝ) : Prop :=
  ∀ t : Fintype (AdjoinRoot A), @Quality (AdjoinRoot A) _ t L

/-- 单位模数的商环只有一个元素，两种完全和均至多为一。 -/
theorem quality_one : GoodMod 1 1 := by
  intro t
  have hc : Fintype.card (AdjoinRoot (1:Poly)) = 1 := by
    rw [← Nat.card_eq_fintype_card,rc monic_one]
    simp
  have hs : Subsingleton (AdjoinRoot (1:Poly)) := Fintype.card_le_one_iff_subsingleton.mp hc.le
  have hh (ψ φ : AddChar (AdjoinRoot (1:Poly)) ℂ) : ‖complete ψ φ‖ ≤ 1 := by
    have he (x : AdjoinRoot (1:Poly)) : wave ψ x * φ x = 1 := by
      rw [Subsingleton.elim x 1,wave,ite_eq_left isUnit_one,Ring.inverse_one,
        Subsingleton.elim (1 : AdjoinRoot (1:Poly)) 0]
      simp
    simp [complete,he,hc]
  exact ⟨fun ψ _ φ => hh ψ φ,fun ψ _ => hh ψ 0⟩

/-- 两个互素模数的商环直积同构。 -/
def splitEquiv (hc : IsCoprime A B) : AdjoinRoot (A*B) ≃+* AdjoinRoot A × AdjoinRoot B := by
  exact (Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton A B).symm).trans
    (Ideal.quotientMulEquivQuotientProd _ _ ((Ideal.isCoprime_span_singleton_iff A B).mpr hc))

/-- 分解等价在多项式代表上逐坐标约化。 -/
theorem splitEquiv_mk (hc : IsCoprime A B) (H : Poly) :
    splitEquiv hc (AdjoinRoot.mk _ H) = (AdjoinRoot.mk A H,AdjoinRoot.mk B H) := rfl

/-- 对任意互异首一不可约族逐个使用域上的完全和界。 -/
theorem quality_family (S : Finset Poly) (h : primeFamily S) :
    GoodMod (∏ P ∈ S, P) (2^S.card * Real.sqrt ((𝓺:ℝ)^(∏ P ∈ S, P).natDegree)) := by
  induction S using Finset.induction_on with
  | empty => simpa using quality_one
  | @insert P S hn ih =>
    obtain ⟨hm,hi⟩ := h P (mem_insert_self _ _)
    have hs : primeFamily S := fun Q hQ => h Q (mem_insert_of_mem hQ)
    have hb : (∏ Q ∈ S, Q).Monic := monic_prod_of_monic _ _ fun Q hQ => (hs Q hQ).1
    let _ : Fintype (AdjoinRoot P) := residues hm
    let _ : Fintype (AdjoinRoot (∏ Q ∈ S, Q)) := residues hb
    let _ : Fact (Irreducible P) := ⟨hi⟩
    have hp := field_quality (K := AdjoinRoot P)
    rw [← Nat.card_eq_fintype_card,rc hm,Nat.cast_pow] at hp
    have he : 2^(insert P S).card * Real.sqrt ((𝓺:ℝ)^(∏ Q ∈ insert P S, Q).natDegree) =
        (2 * Real.sqrt ((𝓺:ℝ)^P.natDegree)) *
          (2^S.card * Real.sqrt ((𝓺:ℝ)^(∏ Q ∈ S, Q).natDegree)) := by
      rw [card_insert_of_notMem hn,prod_insert hn,natDegree_mul hm.ne_zero hb.ne_zero,
        pow_add (𝓺:ℝ),Real.sqrt_mul (by positivity),pow_succ]
      ring
    rw [he]
    have eq := splitEquiv (family_coprime hs hm hi hn)
    rw [prod_insert hn]
    intro t
    exact quality_pair eq.symm hp (ih hs (residues hb))

/-- 在无平方首一模数上的完全和界。 -/
theorem quality_modulus (ha : A.Monic) (hs : (normalizedFactors A).Nodup)
    [Fintype (AdjoinRoot A)] :
    Quality (AdjoinRoot A) (2^(factors A).card * Real.sqrt ((𝓺:ℝ)^A.natDegree)) := by
  have hm : primeFamily (factors A) := by
    intro P hP
    obtain ⟨h₁,h₂,_⟩ := (mem_factors ha.ne_zero).mp hP
    exact ⟨h₁,h₂⟩
  have he : ∏ P ∈ factors A, P = A := by
    change (factors A).prod id = A
    rw [← prod_val,factors,Multiset.toFinset_val,hs.dedup,monic_factorization ha]
  have h := quality_family _ hm
  rw [he] at h
  exact h _

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeCRT

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternEdgeMixed in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternEdgeShift

/-!
# 非本原频率与公因子费用

分子 H 不必在模 A 下可逆。把同时整除 H 的素因子全部抽出为 G，
只在互素的剩余模数应用完全和估计。在 G 上采用平凡估计，
随后对所有非零分子平均时，用 |G| 对应的整除概率抵消费用。
-/

open Finset Polynomial UniqueFactorizationMonoid FqMonicThree.Jet
open OddGoldbach.Crt
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Degree

noncomputable section

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- 单位倍的本原特征仍本原。 -/
theorem primitive_scale {ψ : AddChar R ℂ} (hp : ψ.IsPrimitive) {a : R} (ha : IsUnit a) :
    (ψ.mulShift a).IsPrimitive := by
  intro b hb
  rw [AddChar.mulShift_mulShift]
  exact hp (fun he => hb (ha.mul_right_inj.mp (by rw [he,mul_zero])))

/-- 乘一个模数上的整体系数后，再限制到第二个坐标。 -/
theorem snd_scale (e : S × T ≃+* R) (ψ : AddChar R ℂ) (z : R) :
    sndChar e (ψ.mulShift z) = (sndChar e ψ).mulShift (e.symm z).2 := by
  obtain ⟨⟨s,t⟩,rfl⟩ := e.surjective z
  ext x
  change ψ (e (s,t)*e (0,x)) = ψ (e (0,(e.symm (e (s,t))).2*x))
  rw [← map_mul,e.symm_apply_apply,Prod.mk_mul_mk,mul_zero]

/-- 非本原一侧只需商环总数。 -/
theorem trivial_bound [Fintype R] (ψ φ : AddChar R ℂ) :
    ‖complete ψ φ‖ ≤ Fintype.card R := by
  refine (norm_sum_le _ _).trans ?_
  have hw (x : R) : ‖wave ψ x * φ x‖ ≤ 1 := by
    rw [norm_mul,AddChar.norm_apply,mul_one,wave]
    split <;> simp [AddChar.norm_apply]
  exact (sum_le_sum (fun x _ => hw x)).trans (by simp)

/-- 同一个分子在任意线性频率和零频率的估计。 -/
structure Payment [Fintype R] (ψ : AddChar R ℂ) (L D : ℝ) : Prop where
  general : ∀ φ : AddChar R ℂ, ‖complete ψ φ‖ ≤ D * L
  constant : ‖complete ψ 0‖ ≤ D

/-- 在互素的剩余因子上保留精细界。 -/
theorem pay_pair [Fintype R] [Fintype S] [Fintype T] (e : S × T ≃+* R)
    {ψ : AddChar R ℂ} (hp : ψ.IsPrimitive) {z : R} (hz : IsUnit (e.symm z).2)
    {L : ℝ} (ht : Quality T L) :
    Payment (ψ.mulShift z) L (Fintype.card S) := by
  have hh : (sndChar e (ψ.mulShift z)).IsPrimitive := by
    rw [snd_scale]
    exact primitive_scale (primitive_pair e hp).2 hz
  constructor
  · intro φ
    rw [split_complete e,norm_mul]
    exact mul_le_mul (trivial_bound _ _) (ht.general _ hh _) (norm_nonneg _) (by positivity)
  · rw [split_complete e,norm_mul]
    exact (mul_le_mul (trivial_bound _ _) (ht.constant _ hh) (norm_nonneg _) (by positivity)).trans
      (by simp)

variable {A B H G : Poly}

/-- 按同时整除 H 的因子子集，给每个分子分配费用。 -/
def charge (A H : Poly) : ℝ :=
  ∑ S ∈ (factors A).powerset, if S.val.prod ∣ H then (𝓺:ℝ)^S.val.prod.natDegree else 0

/-- 公因子费用非负。 -/
theorem charge_nonneg (A H : Poly) : 0 ≤ charge A H :=
  sum_nonneg fun _ _ => by split <;> positivity

/-- 选定子集给出的费用包含于总费用。 -/
theorem charge_le {S : Finset Poly} (hs : S ⊆ factors A) (hd : S.val.prod ∣ H) :
    (𝓺:ℝ)^S.val.prod.natDegree ≤ charge A H := by
  unfold charge
  have h := single_le_sum (s := (factors A).powerset)
    (f := fun U => if U.val.prod ∣ H then (𝓺:ℝ)^U.val.prod.natDegree else 0)
    (fun _ _ => by split <;> positivity) (mem_powerset.mpr hs)
  rwa [ite_eq_left hd] at h

/-- 公因子和余因子的构造，余因子与 H 互素。 -/
theorem charge_split (ha : A.Monic) (hs : (normalizedFactors A).Nodup) (H : Poly) :
    ∃ G B : Poly, A = G*B ∧ G.Monic ∧ B.Monic ∧ (normalizedFactors B).Nodup ∧
      IsCoprime G B ∧ IsCoprime H B ∧ (𝓺:ℝ)^G.natDegree ≤ charge A H := by
  let S := (factors A).filter (fun P => P ∣ H)
  let T := factors A \ S
  have ss : S ⊆ factors A := filter_subset _ _
  have st : T ⊆ factors A := sdiff_subset
  have hf (P) (hp : P ∈ factors A) : P.Monic ∧ Irreducible P ∧ P ∣ A :=
    (mem_factors ha.ne_zero).mp hp
  have hd : S.val.prod ∣ H := by
    rw [prod_val]
    refine prod_dvd_of_coprime (fun P hp Q hq hn => ?_) (fun P hp => (mem_filter.mp hp).2)
    obtain ⟨hm,hi,_⟩ := hf P (ss hp)
    obtain ⟨km,ki,_⟩ := hf Q (ss hq)
    exact hi.coprime_iff_not_dvd.mpr fun h => hn
      (eq_of_monic_of_associated hm km (hi.associated_of_dvd ki h))
  have hc : IsCoprime H T.val.prod := by
    rw [prod_val]
    refine IsCoprime.prod_right fun P hP => IsCoprime.symm
      ((hf P (st hP)).2.1.coprime_iff_not_dvd.mpr fun hd' => ?_)
    exact (mem_sdiff.mp hP).2 (mem_filter.mpr ⟨st hP,hd'⟩)
  refine ⟨S.val.prod,T.val.prod,?_,factor_choice_monic ss,factor_choice_monic st,?_,
    hc.of_isCoprime_of_dvd_left hd,hc,charge_le ss hd⟩
  · rw [prod_val,prod_val,mul_comm,prod_sdiff ss,← prod_val,factors_prod ha hs]
  · rw [factor_choice st]
    exact T.nodup

/-- 不分离模数时的完全和上界。上式给出的一切公因子费用已经显式列出。 -/
theorem pay_shift [Fintype (AdjoinRoot A)] (ha : A.Monic) (hs : (normalizedFactors A).Nodup)
    {ψ : AddChar (AdjoinRoot A) ℂ} (hp : ψ.IsPrimitive) (H : Poly) :
    Payment (ψ.mulShift (AdjoinRoot.mk A H))
      (2^(factors A).card * Real.sqrt ((𝓺:ℝ)^A.natDegree)) (charge A H) := by
  obtain ⟨G,B,rfl,hg,hb,hs',hc,hu,hG⟩ := charge_split ha hs H
  let _ := residues hg
  let _ := residues hb
  have hv : IsUnit ((splitEquiv hc) (AdjoinRoot.mk _ H)).2 := by
    rw [splitEquiv_mk]
    exact residue_isUnit _ _ _ hu
  have h := pay_pair (splitEquiv hc).symm hp hv (quality_modulus hb hs')
  rw [← Nat.card_eq_fintype_card,rc hg,Nat.cast_pow] at h
  constructor
  · intro φ
    refine (h.general φ).trans (mul_le_mul hG ?_ (by positivity) (charge_nonneg _ _))
    rw [factors_mul hg hb,natDegree_mul hg.ne_zero hb.ne_zero]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (card_le_card subset_union_right))
      (Real.sqrt_le_sqrt (pow_le_pow_right₀ order_gt_one_real.le (by omega))) (by positivity)
      (by positivity)
  · exact h.constant.trans hG

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeShift

section PatternEdgeWindow

/-!
# 余类窗口的精确 Fourier 展开

先数一个固定余类中的多项式数。在短窗口可选择零个或一个代表元，
长窗口内则是整次幂个代表。这给出一个不必区分长短的统一公式。
-/

open Finset Polynomial
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical

noncomputable section

variable {A B H Y : Poly} {j h : ℕ}

/-- 窗口仅保留非零多项式。 -/
def live (h : ℕ) : Finset Poly := (vectors h).erase 0

/-- 非零窗口的成员判据。 -/
theorem mem_live : H ∈ live h ↔ H ≠ 0 ∧ H ∈ vectors h := mem_erase

/-- 空间的零余类由模数的整倍数组成。 -/
theorem null_size (hm : A.Monic) (j : ℕ) :
    ((vectors j).filter (fun x => AdjoinRoot.mk A x = 0)).card = 𝓺^(j-A.natDegree) := by
  have hz : (0:Poly) ∈ vectors j := mem_vectors.mpr (by rw [degree_zero]; exact WithBot.bot_lt_coe _)
  by_cases hd : A.natDegree ≤ j
  · rw [← card_vectors]
    symm
    refine card_bij (fun x _ => A*x) ?_ ?_ ?_
    · intro x hx
      refine mem_filter.mpr ⟨?_,AdjoinRoot.mk_eq_zero.mpr (dvd_mul_right _ _)⟩
      rw [mem_vectors,small_mul_iff hm.ne_zero hd]
      exact mem_vectors.mp hx
    · exact fun _ _ _ _ => mul_left_cancel₀ hm.ne_zero
    · intro y hy
      obtain ⟨hy,hv⟩ := mem_filter.mp hy
      obtain ⟨x,rfl⟩ := AdjoinRoot.mk_eq_zero.mp hv
      rw [mem_vectors,small_mul_iff hm.ne_zero hd] at hy
      exact ⟨x,mem_vectors.mpr hy,rfl⟩
  have he : (vectors j).filter (fun x => AdjoinRoot.mk A x = 0) = {0} := by
    ext x
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hx,h⟩
      by_contra hn
      exact hd ((natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp h) hn).trans (short_degree hx hn).le)
    · rintro rfl
      exact ⟨hz,map_zero _⟩
  rw [he,card_singleton,Nat.sub_eq_zero_of_le (by omega),pow_zero]

/-- 任意余类内自由变量的重数。 -/
theorem fiber_size (hm : A.Monic) (j : ℕ) (z : AdjoinRoot A) :
    ((vectors j).filter (fun x => AdjoinRoot.mk A x = z)).card =
      if rep hm z ∈ vectors (min j A.natDegree) then 𝓺^(j-A.natDegree) else 0 := by
  by_cases hz : rep hm z ∈ vectors (min j A.natDegree)
  · rw [ite_eq_left hz,← null_size hm j]
    exact fiber_eq (fun _ h _ => vector_add h) (fun _ h _ => vector_sub h)
      (map_sub _) ⟨rep hm z,mem_vectors.mpr ((mem_vectors.mp hz).trans_le
        (by exact_mod_cast min_le_left j A.natDegree)), AdjoinRoot.mk_leftInverse hm z⟩
  have hj : j ≤ A.natDegree := by
    by_contra hn
    rw [min_eq_right (by omega)] at hz
    exact hz (rep_mem hm z)
  rw [ite_eq_right hz,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx',rfl⟩ := mem_filter.mp hx
  apply hz
  have hl : x ∈ vectors A.natDegree := mem_vectors.mpr
    ((mem_vectors.mp hx').trans_le (by exact_mod_cast hj))
  rwa [rep_mk hm hl,min_eq_left hj]

/-- 包含常数频率的精确余类计数。 -/
theorem fiber_fourier (hm : A.Monic) (j : ℕ) (z : AdjoinRoot A) :
    (((vectors j).filter (fun x => AdjoinRoot.mk A x = z)).card : ℂ) * (𝓺:ℂ)^(A.natDegree-j) =
      (𝓺:ℂ)^(j-A.natDegree) * ∑ H ∈ vectors (A.natDegree-j),
        standard hm (z * AdjoinRoot.mk A H) := by
  rw [fiber_size hm,window_sum hm (show min j A.natDegree + (A.natDegree-j) = A.natDegree
    by omega)]
  split <;> simp

/-- 用同一公式展开任意窗口的相位总和。 -/
theorem expand [Fintype (AdjoinRoot A)] (hm : A.Monic) (j : ℕ)
    (w : AdjoinRoot A → ℂ) :
    (∑ x ∈ vectors j, w (AdjoinRoot.mk A x)) * (𝓺:ℂ)^(A.natDegree-j) =
      (𝓺:ℂ)^(j-A.natDegree) * ∑ H ∈ vectors (A.natDegree-j), ∑ z : AdjoinRoot A,
        w z * standard hm (z * AdjoinRoot.mk A H) := by
  rw [← sum_fiberwise (vectors j) (AdjoinRoot.mk A),sum_mul,
    sum_comm (s:=vectors (A.natDegree-j)),mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have he := sum_congr (s₁ := (vectors j).filter (fun x => AdjoinRoot.mk A x = z))
    (g := fun _ => w z) rfl (fun x hx => congrArg w (mem_filter.mp hx).2)
  rw [he,sum_const,nsmul_eq_mul,mul_right_comm,fiber_fourier hm,← mul_sum]
  ring

/-- 长窗口的每个余类都精确重复相同次数。 -/
theorem expand_long [Fintype (AdjoinRoot A)] (hm : A.Monic) (hj : A.natDegree ≤ j)
    (w : AdjoinRoot A → ℂ) :
    (∑ x ∈ vectors j, w (AdjoinRoot.mk A x)) =
      (𝓺:ℂ)^(j-A.natDegree) * ∑ z : AdjoinRoot A, w z := by
  rw [← sum_fiberwise (vectors j) (AdjoinRoot.mk A),mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have he := sum_congr (s₁ := (vectors j).filter (fun x => AdjoinRoot.mk A x = z))
    (g := fun _ => w z) rfl (fun x hx => congrArg w (mem_filter.mp hx).2)
  rw [he,sum_const,nsmul_eq_mul,fiber_size hm,min_eq_right hj,ite_eq_left (rep_mem hm z),
    Nat.cast_pow]

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeWindow

section PatternEdgeDen

/-!
# 有理相等时的最小公分母

若两个既约分式的和也可以用分母 D 表示，则其分母 A、B 的最小公倍数
一定整除 gcd(A,B) D。对等式两边各用一次，直接得到所有四个分母的
最小公倍数次数至多为总次数之半，无需逐素数讨论赋值。
-/

open Finset Polynomial
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {A B D E H Y U V : Poly} {j h d : ℕ}

/-- 工作的有理函数域。 -/
abbrev Fr := FractionRing Poly

/-- 多项式到有理函数域的嵌入。 -/
abbrev inc := algebraMap Poly Fr

/-- 嵌入的单射性。 -/
theorem inc_injective : Function.Injective inc := IsFractionRing.injective Poly Fr

/-- 非零多项式映为非零有理函数。 -/
theorem inc_ne (h : A ≠ 0) : inc A ≠ 0 := by
  exact fun he => h (inc_injective (he.trans (map_zero _).symm))

/-- 分子为 U，分母为 A 的分式。 -/
def frac (U A : Poly) : Fr := inc U / inc A

/-- z 可表示成以 A 为分母的分式。 -/
def Clears (A : Poly) (z : Fr) : Prop := ∃ U : Poly, z * inc A = inc U

variable {z w : Fr}

/-- 普通分式都可用其分母消去。 -/
theorem clears_frac (h : A ≠ 0) (U : Poly) : Clears A (frac U A) :=
  ⟨U,div_mul_cancel₀ _ (inc_ne h)⟩

/-- 消去分母这一性质沿整除向上传递。 -/
theorem Clears.raise (hz : Clears A z) (hd : A ∣ B) : Clears B z := by
  obtain ⟨U,hU⟩ := hz
  obtain ⟨D,rfl⟩ := hd
  exact ⟨U*D,by rw [map_mul,← mul_assoc,hU,map_mul]⟩

/-- 对和封闭。 -/
theorem Clears.add (hz : Clears A z) (hw : Clears A w) : Clears A (z+w) := by
  obtain ⟨U,hU⟩ := hz
  obtain ⟨V,hV⟩ := hw
  exact ⟨U+V,by rw [add_mul,hU,hV,map_add]⟩

/-- 对差封闭。 -/
theorem Clears.sub (hz : Clears A z) (hw : Clears A w) : Clears A (z-w) := by
  obtain ⟨U,hU⟩ := hz
  obtain ⟨V,hV⟩ := hw
  exact ⟨U-V,by rw [sub_mul,hU,hV,map_sub]⟩

/-- 分式可由另一个分母消去时的整除关系。 -/
theorem Clears.dvd (hz : Clears B (frac U A)) (ha : A ≠ 0) : A ∣ U*B := by
  obtain ⟨T,hT⟩ := hz
  refine ⟨T,inc_injective ?_⟩
  rw [map_mul,map_mul,← hT,frac]
  field_simp [inc_ne ha]

/-- 既约分式只能由其分母的倍数消去。 -/
theorem Clears.reduced (hz : Clears B (frac U A)) (ha : A ≠ 0) (hc : IsCoprime U A) :
    A ∣ B := hc.symm.dvd_of_dvd_mul_left (hz.dvd ha)

/-- 两个既约分式的和，可以进一步限制共同分母。 -/
theorem clears_pair (ha : A ≠ 0) (hb : B ≠ 0) (hu : IsCoprime U A)
    (hv : IsCoprime V B) (hd : Clears D (frac U A + frac V B)) :
    lcm (lcm A B) D ∣ gcd A B * D := by
  have h₁ : A ∣ B*D := by
    have h := (hd.raise (dvd_mul_left D B)).sub ((clears_frac hb V).raise (dvd_mul_right B D))
    rw [add_sub_cancel_right] at h
    exact h.reduced ha hu
  have h₂ : B ∣ A*D := by
    have h := (hd.raise (dvd_mul_left D A)).sub ((clears_frac ha U).raise (dvd_mul_right A D))
    rw [add_sub_cancel_left] at h
    exact h.reduced hb hv
  refine lcm_dvd ?_ (dvd_mul_left D _)
  exact (dvd_gcd (lcm_dvd (dvd_mul_right _ _) h₂)
    (lcm_dvd h₁ (dvd_mul_right _ _))).trans (gcd_mul_right' D A B).dvd

/-- 最小公倍数次数与最大公因子次数之和。 -/
theorem gcd_lcm_length (ha : A ≠ 0) (hb : B ≠ 0) :
    (gcd A B).natDegree + (lcm A B).natDegree = A.natDegree + B.natDegree := by
  have hg : gcd A B ≠ 0 := fun he => ha ((zero_dvd_iff).mp (he ▸ gcd_dvd_left A B))
  rw [← natDegree_mul hg (lcm_ne_zero_iff.mpr ⟨ha,hb⟩),← natDegree_mul ha hb]
  exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (gcd_mul_lcm A B))

/-- 四个分母的最小公倍数。 -/
def joint (A B D E : Poly) := lcm (lcm A B) (lcm D E)

/-- 既约四元组的公分母次数只占总次数的一半。 -/
theorem joint_length (ha : A ≠ 0) (hb : B ≠ 0) (hd : D ≠ 0) (he : E ≠ 0)
    (hu : IsCoprime U A) (hv : IsCoprime V B) (hh : IsCoprime H D) (hy : IsCoprime Y E)
    (hf : frac U A + frac V B = frac H D + frac Y E) :
    2 * (joint A B D E).natDegree ≤ A.natDegree + B.natDegree + D.natDegree + E.natDegree := by
  have h₁ := clears_pair (D:=lcm D E) ha hb hu hv (by
    rw [hf]
    exact ((clears_frac hd H).raise (dvd_lcm_left _ _)).add
      ((clears_frac he Y).raise (dvd_lcm_right _ _)))
  have h₂ := clears_pair (D:=lcm A B) hd he hh hy (by
    rw [← hf]
    exact ((clears_frac ha U).raise (dvd_lcm_left _ _)).add
      ((clears_frac hb V).raise (dvd_lcm_right _ _)))
  rw [lcm_comm (lcm D E) (lcm A B)] at h₂
  have hg : gcd A B ≠ 0 := fun he => ha ((zero_dvd_iff).mp (he ▸ gcd_dvd_left A B))
  have hk : gcd D E ≠ 0 := fun he => hd ((zero_dvd_iff).mp (he ▸ gcd_dvd_left D E))
  have hl := lcm_ne_zero_iff.mpr ⟨ha,hb⟩
  have hm := lcm_ne_zero_iff.mpr ⟨hd,he⟩
  have h₃ := natDegree_le_of_dvd h₁ (mul_ne_zero hg hm)
  have h₄ := natDegree_le_of_dvd h₂ (mul_ne_zero hk hl)
  rw [natDegree_mul hg hm] at h₃
  rw [natDegree_mul hk hl] at h₄
  unfold joint
  have h₅ := gcd_lcm_length ha hb
  have h₆ := gcd_lcm_length hd he
  omega

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeDen

section PatternEdgeRank

/-!
# 分子窗口逐次加入时的重数

设已出现的分母都整除 A，再加入分母 B 时，记 d 为最小公倍数新增的次数。
若两个分子之差的次数小于 d，便无法通过旧分母抵消。因此固定和以后，
候选分子在相距小于 d 的每个仿射窗口内至多有一个。
这个离散论证只需对子窗口作不交平移，无需求导或计算矩阵的秩。
-/

open Finset Polynomial
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {A B D E H Y U V : Poly} {j h d : ℕ}

open Critical

/-- 平移不相交的小窗口数。 -/
theorem pack {S : Finset Poly} (hs : S ⊆ vectors h)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ (x-y).natDegree) :
    S.card ≤ 𝓺^(h-d) := by
  let k := min h d
  have hk : k ≤ h := min_le_left _ _
  have hv : vectors k ⊆ vectors h :=
    fun _ hx => mem_vectors.mpr ((mem_vectors.mp hx).trans_le (by exact_mod_cast hk))
  have he : (S ×ˢ vectors k).card ≤ (vectors h).card := by
    refine card_le_card_of_injOn (fun p => p.1+p.2) ?_ ?_
    · intro p hp
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      exact vector_add (hs ha) (hv hb)
    · rintro ⟨a,b⟩ hp ⟨c,e⟩ hq hEq
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      obtain ⟨hc,he⟩ := mem_product.mp hq
      change a+b=c+e at hEq
      have hh : a = c := by
        by_contra hn
        have hg : a-c ∈ vectors k := by
          rw [show a-c=e-b by linear_combination hEq]
          exact vector_sub he hb
        exact (short_degree hg (sub_ne_zero.mpr hn)).not_ge
          ((min_le_right h d).trans (hd a ha c hc hn))
      exact Prod.ext hh (add_left_cancel (hh ▸ hEq : c+b=c+e))
  rw [card_product,card_vectors,card_vectors] at he
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 𝓺^k)
  rw [← pow_add,show h-d+k = h by unfold k; omega]
  exact he

/-- 新分母增加的位数。 -/
def gain (A B : Poly) : ℕ := (lcm A B).natDegree-A.natDegree

/-- 若一个分式可以用旧公分母清除，其非零分子必须有足够的位数。 -/
theorem paid (ha : A ≠ 0) (hb : B ≠ 0) (hu : U ≠ 0) (hh : Clears A (frac U B)) :
    gain A B ≤ U.natDegree := by
  have hv := natDegree_le_of_dvd (lcm_dvd (dvd_mul_left A U) (hh.dvd hb)) (mul_ne_zero hu ha)
  rw [natDegree_mul hu ha] at hv
  unfold gain
  omega

variable {ι : Type} {S : Finset ι} {f : ι → Fr} {m : ℕ}

/-- 所有值有公分母 A，且每个值至多有给定幂次的原像。 -/
structure Layer (S : Finset ι) (f : ι → Fr) (A : Poly) (m : ℕ) : Prop where
  nonzero : A ≠ 0
  clear : ∀ i ∈ S, Clears A (f i)
  bound : ∀ z : Fr, (S.filter (fun i => f i = z)).card ≤ 𝓺^m

/-- 整体变号不改变纤维大小。 -/
theorem Layer.neg (hf : Layer S f A m) : Layer S (fun i => -f i) A m := by
  refine ⟨hf.nonzero,fun i hi => ?_,fun z => ?_⟩
  · obtain ⟨U,hU⟩ := hf.clear i hi
    exact ⟨-U,by rw [neg_mul,hU,map_neg]⟩
  · simpa only [neg_eq_iff_eq_neg] using hf.bound (-z)

/-- 第一层分子为短窗口里的任意多项式。 -/
theorem layer_first (ha : A ≠ 0) (h : ℕ) : Layer (vectors h) (fun U => frac U A) A 0 := by
  refine ⟨ha,fun i _ => clears_frac ha i,fun z => ?_⟩
  rw [pow_zero,card_le_one]
  intro U hU V hV
  have hh := (mem_filter.mp hU).2.trans (mem_filter.mp hV).2.symm
  exact inc_injective ((div_left_inj₀ (inc_ne ha)).mp hh)

/-- 新增一份独立分子的逐层重数界。 -/
theorem Layer.extend (hf : Layer S f A m) (hb : B ≠ 0) (h : ℕ) :
    Layer (S ×ˢ vectors h) (fun p => f p.1 + frac p.2 B)
      (lcm A B) (m + (h-gain A B)) := by
  refine ⟨lcm_ne_zero_iff.mpr ⟨hf.nonzero,hb⟩,?_,?_⟩
  · intro p hp
    exact ((hf.clear _ (mem_product.mp hp).1).raise (dvd_lcm_left _ _)).add
      ((clears_frac hb _).raise (dvd_lcm_right _ _))
  intro z
  let T := (S ×ˢ vectors h).filter fun p => f p.1 + frac p.2 B = z
  have hT {i : ι} {U : Poly} (hi : (i,U) ∈ T) :
      i ∈ S ∧ U ∈ vectors h ∧ f i + frac U B = z := by
    simpa only [T,mem_filter,mem_product,and_assoc] using hi
  -- 固定最后的分子后，旧的有理和值唯一确定。
  have h₁ (U : Poly) (_ : U ∈ T.image Prod.snd) :
      (T.filter (fun p => p.2 = U)).card ≤ 𝓺^m := by
    refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) (hf.bound (z-frac U B))
    · rintro ⟨i,V⟩ hi
      obtain ⟨ht,hv⟩ := mem_filter.mp hi
      obtain ⟨hs,_,he⟩ := hT ht
      change V=U at hv
      exact mem_filter.mpr ⟨hs,eq_sub_iff_add_eq.mpr (by rw [← hv]; exact he)⟩
    · intro p hp q hq he
      exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have h₂ : (T.image Prod.snd).card ≤ 𝓺^(h-gain A B) := by
    apply pack
    · intro U hU
      obtain ⟨⟨i,V⟩,hi,rfl⟩ := mem_image.mp hU
      exact (hT hi).2.1
    · intro U hU V hV huv
      obtain ⟨⟨i,P⟩,hi,rfl⟩ := mem_image.mp hU
      obtain ⟨⟨k,Q⟩,hk,rfl⟩ := mem_image.mp hV
      obtain ⟨hs,_,he⟩ := hT hi
      obtain ⟨ht,_,hg⟩ := hT hk
      refine paid hf.nonzero hb (sub_ne_zero.mpr huv) ?_
      have heq : frac (P-Q) B = f k - f i := by
        rw [frac,map_sub,sub_div]
        change frac P B - frac Q B = _
        linear_combination he - hg
      rw [heq]
      exact (hf.clear _ ht).sub (hf.clear _ hs)
  rw [pow_add]
  exact (card_le_mul_card_image T _ h₁).trans (Nat.mul_le_mul_left _ h₂)

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeRank

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternEdgeMixed in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternEdgeFixed

/-!
# 已固定四个分母时的分子计数

按 A、B、D、E 的次序添加分母。它们对公分母的次数增量均不超过 d。
一次的剩余位数为 h 减去相应增量，负值截为零。
当总增量不超过 2d 时，所有剩余位数之和至多为 2(d+h) 减去总增量。
-/

open Finset Polynomial
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {A B D E H Y U V : Poly} {j h d : ℕ}

/-- 加入新分母后的精确次数和增量上界。 -/
theorem gain_length (ha : A ≠ 0) (hb : B ≠ 0) :
    A.natDegree + gain A B = (lcm A B).natDegree ∧ gain A B ≤ B.natDegree := by
  have hx := natDegree_le_of_dvd (dvd_lcm_left A B) (lcm_ne_zero_iff.mpr ⟨ha,hb⟩)
  have hy := gcd_lcm_length ha hb
  unfold gain
  omega

/-- 四个等长分母和四个短分子所需的整数预算。 -/
theorem gain_cost {b c e : ℕ}
    (hl : d+b+c+e ≤ 2*d) (hh : h ≤ d) :
    (h-b)+(h-c)+(h-e) + (d+b+c+e) ≤ 2*(d+h) := by omega

/-- 四个分母的一组固定公倍数所允许的分子数。 -/
theorem fixed_numerators (ha : monicAt d A) (hb : monicAt d B)
    (hd : monicAt d D) (he : monicAt d E) (hh : h ≤ d)
    (hl : (joint A B D E).natDegree ≤ 2*d) :
    ((((vectors h ×ˢ vectors h) ×ˢ vectors h) ×ˢ vectors h).filter
      (fun p => frac p.1.1.1 A + frac p.1.1.2 B = frac p.1.2 D + frac p.2 E)).card ≤
      𝓺^(2*(d+h) - (joint A B D E).natDegree) := by
  have ht := ((((layer_first ha.1.ne_zero h).extend hb.1.ne_zero h).neg.extend
    hd.1.ne_zero h).extend he.1.ne_zero h).bound 0
  have hu := lcm_ne_zero_iff.mpr ⟨ha.1.ne_zero,hb.1.ne_zero⟩
  have hv := lcm_ne_zero_iff.mpr ⟨hu,hd.1.ne_zero⟩
  obtain ⟨hh₁,_⟩ := gain_length ha.1.ne_zero hb.1.ne_zero
  obtain ⟨hi₁,_⟩ := gain_length hu hd.1.ne_zero
  obtain ⟨hj₁,_⟩ := gain_length hv he.1.ne_zero
  have hq : d + gain A B + gain (lcm A B) D + gain (lcm (lcm A B) D) E =
      (joint A B D E).natDegree := by
    rw [← ha.2,hh₁,hi₁,hj₁,lcm_assoc (lcm A B) D E,joint]
  have hc := gain_cost (hq.le.trans hl) hh
  rw [hq] at hc
  refine le_trans (card_le_card ?_) (ht.trans (Nat.pow_le_pow_right order_pos (by omega)))
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,by rw [hp']; abel⟩

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeFixed

section PatternEdgeParseval

/-!
# 倒数相位的二阶和四阶矩

整个有限环上的正交性把相位和的二阶矩化为值相同的有序对。
对两份独立副本的和应用一次同样的结果，就得到四阶矩。
该步骤允许原像重复，且权重可以任意依赖每个原像。
-/

open Finset
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {ι κ R : Type} [CommRing R] {S : Finset ι} {T : Finset κ} {χ : ι → R} {η : κ → R}

/-- 映射的有序碰撞数，采用实计数以便直接代入上界。 -/
def collision (S : Finset ι) (χ : ι → R) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, if χ i = χ j then (1:ℝ) else 0

/-- 两份独立副本和的有序碰撞数，即二重加法能量。 -/
def energy (S : Finset ι) (χ : ι → R) : ℝ :=
  collision (S ×ˢ S) (fun ij => χ ij.1 + χ ij.2)

omit [CommRing R] in
/-- 碰撞数非负。 -/
theorem collision_nonneg (S : Finset ι) (χ : ι → R) : 0 ≤ collision S χ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

/-- 加法能量非负。 -/
theorem energy_nonneg (S : Finset ι) (χ : ι → R) : 0 ≤ energy S χ :=
  collision_nonneg _ _

/-- 相位振幅，系数按原像索引。 -/
def amplitudeSum (ψ : AddChar R ℂ) (S : Finset ι) (χ : ι → R) (w : ι → ℂ) (x : R) : ℂ :=
  ∑ i ∈ S, w i * ψ (χ i * x)

variable [Fintype R] {ψ : AddChar R ℂ} {w : ι → ℂ} {C : ℝ}

/-- 本原特征的正交公式。 -/
theorem orthogonal (hp : ψ.IsPrimitive) (x : R) :
    (∑ t : R, ψ (x*t)) = if x = 0 then (Fintype.card R : ℂ) else 0 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [ite_eq_right hx]
  exact AddChar.sum_eq_zero_iff_ne_zero.mpr (hp hx)

/-- 在商环上展开相位和的模方，用正交性消去不同值。 -/
theorem amplitude_moment (hp : ψ.IsPrimitive) (S : Finset ι) (χ : ι → R) (w : ι → ℂ) :
    ((∑ x : R, ‖amplitudeSum ψ S χ w x‖^2 : ℝ) : ℂ) =
    ∑ i ∈ S, ∑ j ∈ S, w i * starRingEnd ℂ (w j) *
      (if χ i = χ j then (Fintype.card R : ℂ) else 0) := by
  have he (x : R) : ((‖amplitudeSum ψ S χ w x‖^2 : ℝ):ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, w i * starRingEnd ℂ (w j) * ψ ((χ i-χ j)*x) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,amplitudeSum,map_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul (starRingEnd ℂ),sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv,
      Complex.inv_eq_conj (AddChar.norm_apply _ _)]
    ring
  rw [Complex.ofReal_sum,sum_congr rfl (fun x _ => he x),sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum,orthogonal hp,sub_eq_zero]

/-- 二阶矩界。 -/
theorem square_bound (hp : ψ.IsPrimitive) (χ : ι → R) (hw : ∀ i ∈ S, ‖w i‖ ≤ C) :
    (∑ x : R, ‖amplitudeSum ψ S χ w x‖^2) ≤
      Fintype.card R * C^2 * collision S χ := by
  rw [← Real.norm_of_nonneg (show 0 ≤ ∑ x : R, ‖amplitudeSum ψ S χ w x‖^2 from
    sum_nonneg fun _ _ => sq_nonneg _),← Complex.norm_real,amplitude_moment hp,collision,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  split
  · rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_natCast,mul_one,mul_comm,sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hw i hi) (hw j hj) (norm_nonneg _) ((norm_nonneg _).trans (hw i hi)))
      (by positivity)
  · simp

omit [Fintype R] in
/-- 二次振幅之平方对应两个副本。 -/
theorem amplitude_square (ψ : AddChar R ℂ) (S : Finset ι) (χ : ι → R) (w : ι → ℂ) (x : R) :
    amplitudeSum ψ S χ w x ^ 2 =
      amplitudeSum ψ (S ×ˢ S) (fun ij => χ ij.1 + χ ij.2) (fun ij => w ij.1 * w ij.2) x := by
  rw [sq,amplitudeSum,amplitudeSum,sum_product,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [add_mul,AddChar.map_add_eq_mul]
  ring

/-- 四阶矩界。 -/
theorem fourth_bound (hp : ψ.IsPrimitive) (χ : ι → R) (hw : ∀ i ∈ S, ‖w i‖ ≤ C) :
    (∑ x : R, ‖amplitudeSum ψ S χ w x‖^4) ≤
      Fintype.card R * C^4 * energy S χ := by
  have he (x : R) : ‖amplitudeSum ψ S χ w x‖^4 = ‖amplitudeSum ψ S χ w x ^ 2‖^2 :=
    by rw [norm_pow,← pow_mul]
  rw [sum_congr rfl (fun x _ => he x)]
  simp only [amplitude_square]
  rw [energy,show C^4=(C^2)^2 by ring]
  apply square_bound hp
  intro ij hij
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  rw [norm_mul,sq]
  exact mul_le_mul (hw _ hi) (hw _ hj) (norm_nonneg _) ((norm_nonneg _).trans (hw _ hi))

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeParseval

section PatternEdgeBilinear

/-!
# 双线性倒数和的两次柯西估计

第一遍按左端原像估计，第二遍按左端的值估计。右端只剩四阶矩，
从而只需左端的碰撞数和右端的四元组能量。
-/

open Finset
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {ι κ R : Type} [CommRing R] {S : Finset ι} {T : Finset κ} {χ : ι → R} {η : κ → R}

/-- 第一群体的各坐标重数。 -/
def population (S : Finset ι) (χ : ι → R) (x : R) : ℝ :=
  ((S.filter (fun i => χ i = x)).card : ℝ)

variable [Fintype R]

omit [CommRing R] in
/-- 将所有原像按它们的值分组。 -/
theorem population_sum (S : Finset ι) (χ : ι → R) (g : R → ℝ) :
    (∑ i ∈ S, g (χ i)) = ∑ x : R, population S χ x * g x := by
  rw [← sum_fiberwise S χ]
  refine sum_congr rfl fun x _ => ?_
  have he := sum_congr (s₁ := S.filter (fun i => χ i = x))
    (g := fun _ => g x) rfl (fun i hi => congrArg g (mem_filter.mp hi).2)
  rw [he,sum_const,nsmul_eq_mul,population]

omit [CommRing R] in
/-- 重数的平方和正是碰撞数。 -/
theorem collision_eq (S : Finset ι) (χ : ι → R) :
    collision S χ = ∑ x : R, (population S χ x)^2 := by
  have he (i : ι) : (∑ j ∈ S, if χ i = χ j then (1:ℝ) else 0) = population S χ (χ i) := by
    simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,population]
    congr 2
    exact filter_congr fun _ _ => eq_comm
  rw [collision,sum_congr rfl (fun i _ => he i),population_sum]
  simp only [sq]

omit [CommRing R] in
/-- 先对重数和振幅作柯西估计。 -/
theorem second_cs (S : Finset ι) (χ : ι → R) (g : R → ℂ) :
    (∑ i ∈ S, ‖g (χ i)‖^2)^2 ≤ collision S χ * ∑ x : R, ‖g x‖^4 := by
  rw [population_sum S χ (fun x => ‖g x‖^2),collision_eq]
  exact (sum_mul_sq_le_sq_mul_sq univ (population S χ) (fun x => ‖g x‖^2)).trans_eq
    (by simp only [← pow_mul])

omit [CommRing R] [Fintype R] in
/-- 逐项以统一界替换左权，再施行普通的平方和估计。 -/
theorem first_cs (χ : ι → R) (g : R → ℂ) {u : ι → ℂ} {C : ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ ≤ C) :
    ‖∑ i ∈ S, u i * g (χ i)‖^2 ≤
      S.card * C^2 * ∑ i ∈ S, ‖g (χ i)‖^2 := by
  have h : ‖∑ i ∈ S, u i * g (χ i)‖ ≤ ∑ i ∈ S, C * ‖g (χ i)‖ :=
    (norm_sum_le _ _).trans (sum_le_sum fun i hi => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hu i hi) (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sq_sum_le_card_mul_sum_sq.trans_eq ?_)
  simp only [mul_pow,← mul_sum,mul_assoc]

/-- 倒数双线性和的统一估计。系数可在任意原像置零。 -/
theorem bilinear {ψ : AddChar R ℂ} (hp : ψ.IsPrimitive) (χ : ι → R) (η : κ → R)
    {u : ι → ℂ} {v : κ → ℂ} {C D : ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ ≤ C) (hv : ∀ j ∈ T, ‖v j‖ ≤ D) :
    ‖∑ i ∈ S, ∑ j ∈ T, u i * v j * ψ (η j * χ i)‖^4 ≤
      (S.card:ℝ)^2 * C^4 * D^4 * Fintype.card R * collision S χ * energy T η := by
  let f := amplitudeSum ψ T η v
  have he (i : ι) : ∑ j ∈ T, u i * v j * ψ (η j * χ i) = u i * f (χ i) := by
    simp only [f,amplitudeSum,mul_sum,mul_assoc]
  rw [sum_congr rfl (fun i _ => he i)]
  have ht : ‖∑ i ∈ S, u i * f (χ i)‖^4 = (‖∑ i ∈ S, u i * f (χ i)‖^2)^2 := by ring
  rw [ht]
  refine (pow_le_pow_left₀ (sq_nonneg _) (first_cs χ f hu) 2).trans ?_
  rw [mul_pow]
  have hx : (∑ i ∈ S, ‖f (χ i)‖^2)^2 ≤
      collision S χ * (Fintype.card R * D^4 * energy T η) :=
    (second_cs S χ f).trans (mul_le_mul_of_nonneg_left
      (fourth_bound hp η hv) (collision_nonneg S χ))
  exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans_eq (by ring)

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeBilinear

section PatternEdgePoints

/-!
# 统一表示两类分式

每个点以分母和分子记录，允许同一数值多次出现。
参数 h 为零时表示唯一的常数分子一，否则表示次数小于 h 的任意非零分子。
-/

open Finset hiding normalize_lcm normalize_gcd
open Polynomial
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {A B D E H Y U V : Poly} {j h d : ℕ}

open Critical

variable {ι R : Type} [CommRing R]

/-- 参与二重加法能量的四元组。 -/
def quads (S : Finset ι) (χ : ι → R) :=
  ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun q => χ q.1.1 + χ q.1.2 = χ q.2.1 + χ q.2.2

/-- 判定四元组资格。 -/
theorem mem_quads {S : Finset ι} {χ : ι → R} {q : (ι × ι) × (ι × ι)} :
    q ∈ quads S χ ↔ q ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) ∧ χ q.1.1 + χ q.1.2 = χ q.2.1 + χ q.2.2 := mem_filter

/-- 能量正是四元组的计数。 -/
theorem energy_card (S : Finset ι) (χ : ι → R) :
    energy S χ = ((quads S χ).card : ℝ) := by
  rw [energy,collision,quads,← sum_product']
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

/-- 分子族。 -/
def tops (h : ℕ) := if h = 0 then ({1} : Finset Poly) else live h

/-- 分子不为零。 -/
theorem tops_ne (ht : H ∈ tops h) : H ≠ 0 := by
  unfold tops at ht
  split at ht
  · rw [mem_singleton] at ht
    exact ht ▸ one_ne_zero
  · exact (mem_live.mp ht).1

/-- 分子次数的统一上界。 -/
theorem tops_degree (ht : H ∈ tops h) : H.natDegree ≤ h := by
  unfold tops at ht
  split at ht
  · simp [mem_singleton.mp ht]
  · exact (short_degree (mem_live.mp ht).2 (mem_live.mp ht).1).le

/-- 分子个数至多为完整窗口的大小。 -/
theorem tops_card (h : ℕ) : (tops h).card ≤ 𝓺^h := by
  by_cases hh : h = 0
  · simp [tops,hh]
  rw [tops,ite_eq_right hh,← card_vectors]
  exact card_le_card (erase_subset _ _)

/-- 原始分式的索引。 -/
abbrev Point := Poly × Poly

/-- 所有分式的索引集。 -/
def points (d h : ℕ) : Finset Point := monics d ×ˢ tops h

/-- 既约分式的索引集。 -/
def reduced (d h : ℕ) : Finset Point :=
  (points d h).filter fun i => IsCoprime i.2 i.1

/-- 多项式分式的有理函数值。 -/
def rat (p : Point) : Fr := frac p.2 p.1

/-- 规定分母次数的原始分式个数上界。 -/
theorem points_card (d h : ℕ) : (points d h).card ≤ 𝓺^(d+h) := by
  rw [points,card_product,card_monics,pow_add]
  exact Nat.mul_le_mul_left _ (tops_card _)

/-- 点集成员的三个性质。 -/
theorem point_info {p : Point} (hp : p ∈ points d h) :
    monicAt d p.1 ∧ p.2 ∈ tops h := ⟨mem_monics.mp (mem_product.mp hp).1,(mem_product.mp hp).2⟩

/-- 既约分式还满足互素条件。 -/
theorem reduced_info {p : Point} (hp : p ∈ reduced d h) :
    monicAt d p.1 ∧ p.2 ∈ tops h ∧ IsCoprime p.2 p.1 := by
  obtain ⟨hx,hy⟩ := mem_filter.mp hp
  exact ⟨(point_info hx).1,(point_info hx).2,hy⟩

/-- 四个分式组成的加法关系。 -/
abbrev Four := (Point × Point) × (Point × Point)

/-- 四个分母的最小公倍数。 -/
def common (q : Four) := joint q.1.1.1 q.1.2.1 q.2.1.1 q.2.2.1

/-- 既约分式的有理相等四元组中，公分母首一并拥有二倍次数界。 -/
theorem common_bound {q : Four} (hq : q ∈ quads (reduced d h) rat) :
    (common q).Monic ∧ (common q).natDegree ≤ 2*d := by
  obtain ⟨hs,he⟩ := mem_quads.mp hq
  obtain ⟨h₁,h₂⟩ := mem_product.mp hs
  obtain ⟨ha,_,hx⟩ := reduced_info (mem_product.mp h₁).1
  obtain ⟨hb,_,hy⟩ := reduced_info (mem_product.mp h₁).2
  obtain ⟨hc,_,hz⟩ := reduced_info (mem_product.mp h₂).1
  obtain ⟨hd,_,hw⟩ := reduced_info (mem_product.mp h₂).2
  have hl := joint_length ha.1.ne_zero hb.1.ne_zero hc.1.ne_zero hd.1.ne_zero hx hy hz hw he
  rw [ha.2,hb.2,hc.2,hd.2] at hl
  unfold common
  refine ⟨?_,by omega⟩
  unfold joint
  have hn := lcm_ne_zero_iff.mpr ⟨lcm_ne_zero_iff.mpr ⟨ha.1.ne_zero,hb.1.ne_zero⟩,
    lcm_ne_zero_iff.mpr ⟨hc.1.ne_zero,hd.1.ne_zero⟩⟩
  simpa only [normalize_lcm] using monic_normalize hn

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgePoints

section PatternEdgeMixed

/-!
# 任意四个群体的混合能量

对有限支撑上的重数使用两次平方差非负。先按两两之和分组，
再按同一群体内部的差分分组。这样可以直接在有理函数域中分层，
不需要选择有限的加法子群及其对偶。
-/

open Finset
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {ι R : Type}

/-- 两个群体映到同一值的有序对。 -/
def agree (S T : Finset ι) (f : ι → R) :=
  (S ×ˢ T).filter fun p => f p.1 = f p.2

/-- 有序对的成员判据。 -/
theorem mem_agree {S T : Finset ι} {f : ι → R} {p : ι × ι} :
    p ∈ agree S T f ↔ (p.1 ∈ S ∧ p.2 ∈ T) ∧ f p.1 = f p.2 := by
  rw [agree,mem_filter,mem_product]

/-- 按公值分组。 -/
theorem agree_card {S T : Finset ι} {f : ι → R} {Z : Finset R}
    (hs : ∀ i ∈ S, f i ∈ Z) :
    (agree S T f).card =
      ∑ z ∈ Z, (S.filter (fun i => f i = z)).card * (T.filter (fun j => f j = z)).card := by
  rw [card_eq_sum_card_fiberwise (f:=fun p => f p.1) (t:=Z)
    (fun _ h => hs _ (mem_agree.mp h).1.1)]
  refine sum_congr rfl fun z _ => ?_
  rw [← card_product]
  congr 1
  ext p
  simp only [mem_filter,mem_agree,mem_product]
  grind

/-- 两个群体各自的有序碰撞数都至多为 M 时，相互间也至多为 M。 -/
theorem agree_bound {S T : Finset ι} {f : ι → R} {M : ℕ}
    (hs : (agree S S f).card ≤ M) (ht : (agree T T f).card ≤ M) :
    (agree S T f).card ≤ M := by
  let Z := S.image f ∪ T.image f
  have h₁ (i : ι) (hi : i ∈ S) : f i ∈ Z := mem_union_left _ (mem_image_of_mem _ hi)
  have h₂ (i : ι) (hi : i ∈ T) : f i ∈ Z := mem_union_right _ (mem_image_of_mem _ hi)
  rw [agree_card h₁] at hs ⊢
  rw [agree_card h₂] at ht
  have hh (x y : ℕ) : 2*(x*y) ≤ x*x+y*y := by
    zify
    nlinarith [sq_nonneg ((x:ℤ)-y)]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [mul_sum,two_mul M]
  refine le_trans ?_ (Nat.add_le_add hs ht)
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => hh _ _

variable [CommRing R]

/-- 同一碰撞按和或差计数完全等价。 -/
theorem switch_count (S T : Finset ι) (f : ι → R) :
    (agree (S ×ˢ T) (S ×ˢ T) (fun p => f p.1 + f p.2)).card =
      (agree (S ×ˢ S) (T ×ˢ T) (fun p => f p.1 - f p.2)).card := by
  refine card_bij' (fun p _ => ((p.1.1,p.2.1),(p.2.2,p.1.2)))
    (fun p _ => ((p.1.1,p.2.2),(p.1.2,p.2.1))) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro p hp
    simp only [mem_agree,mem_product] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1,hp.1.2.1⟩,⟨hp.1.2.2,hp.1.1.2⟩⟩,by linear_combination hp.2⟩
  · intro p hp
    simp only [mem_agree,mem_product] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1,hp.1.2.2⟩,⟨hp.1.1.2,hp.1.2.1⟩⟩,by linear_combination hp.2⟩

/-- 混合四元组的个数不会超过各层自身的统一能量界。 -/
theorem mixed_count {S T U V : Finset ι} {f : ι → R} {M : ℕ}
    (hs : (quads S f).card ≤ M) (ht : (quads T f).card ≤ M)
    (hu : (quads U f).card ≤ M) (hv : (quads V f).card ≤ M) :
    (agree (S ×ˢ T) (U ×ˢ V) (fun p => f p.1 + f p.2)).card ≤ M := by
  have hd (X : Finset ι) (h : (quads X f).card ≤ M) :
      (agree (X ×ˢ X) (X ×ˢ X) (fun p => f p.1 - f p.2)).card ≤ M := by
    rw [← switch_count]
    exact h
  apply agree_bound
  · rw [switch_count]
    exact agree_bound (hd _ hs) (hd _ ht)
  · rw [switch_count]
    exact agree_bound (hd _ hu) (hd _ hv)

/-- 按编号分层，最多损失四个独立的编号选择。 -/
theorem graded_count {S : Finset ι} {f : ι → R} {M : ℕ} {g : ι → ℕ} {G : Finset ℕ}
    (hg : ∀ i ∈ S, g i ∈ G)
    (hb : ∀ k ∈ G, (quads (S.filter (fun i => g i = k)) f).card ≤ M) :
    (quads S f).card ≤ M * G.card^4 := by
  let Z := (G ×ˢ G) ×ˢ (G ×ˢ G)
  let b (p : (ι × ι) × (ι × ι)) := ((g p.1.1,g p.1.2),(g p.2.1,g p.2.2))
  have hm (p) (hp : p ∈ quads S f) : b p ∈ Z := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_quads.mp hp).1
    exact mem_product.mpr ⟨mem_product.mpr ⟨hg _ (mem_product.mp h₁).1,hg _ (mem_product.mp h₁).2⟩,
      mem_product.mpr ⟨hg _ (mem_product.mp h₂).1,hg _ (mem_product.mp h₂).2⟩⟩
  have he : G.card^4=Z.card := by simp only [Z,card_product];ring
  rw [he]
  apply card_le_mul_card_image_of_maps_to hm
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp hz
  refine le_trans (card_le_card ?_) (mixed_count (hb _ (mem_product.mp h₁).1)
    (hb _ (mem_product.mp h₁).2) (hb _ (mem_product.mp h₂).1) (hb _ (mem_product.mp h₂).2))
  intro p hp
  simp only [mem_filter,mem_quads,mem_agree,mem_product,b,Prod.ext_iff] at hp ⊢
  tauto

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeMixed

end
