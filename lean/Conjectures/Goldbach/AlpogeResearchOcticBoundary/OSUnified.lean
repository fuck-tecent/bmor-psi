import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OSBase
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.ORResidue
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.OctEstimate

/-!
# 以第二个整数为最大坐标的高度与根基估计

数域高度和距离沿用 Goldbach.Octic 的 OctArith、OctRatio 所用接口，
底层为 OpenAI/math 的算术几何库（Apache-2.0）。这里用相同的四元组
同时处理两个图表，改变符号时局部绝对值不变。坐标 d 放在首位作分母，
坐标 b 放在第三位确定无穷处高度。
-/

noncomputable section
namespace Goldbach.Octic.Boundary

open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Real NumberField

namespace Solution

variable (s : Solution)

/-- 第一项严格较小，故第二项严格较大，左右两对没有公共项。 -/
theorem db : s.d < s.b := by
  have h := Nat.pow_lt_pow_left s.ac (show (8:ℕ) ≠ 0 by decide)
  have e := s.eq
  exact lt_of_pow_lt_pow_left' _ (show s.d^8 < s.b^8 by omega)

/-- 首位为分母的原始坐标。 -/
def base : Fin 4 → ℕ := ![s.d,s.a,s.b,s.c]

theorem base_pos (i : Fin 4) : 0 < s.base i := by
  fin_cases i
  · exact s.hd
  · exact s.ha
  · exact s.hb
  · exact s.hc

theorem base_le (i : Fin 4) : s.base i ≤ s.b := by
  fin_cases i
  · exact s.db.le
  · exact s.ab
  · exact le_rfl
  · exact s.cd.trans s.db.le

/-- 各有限素位至少有一个单位，来自原四元组整体本原性。 -/
theorem unit_index {p : ℕ} (hp : p.Prime) : ∃ i, ¬ p ∣ s.base i := by
  by_contra! hs
  have d := Nat.dvd_gcd (Nat.dvd_gcd (hs 1) (hs 2)) (Nat.dvd_gcd (hs 3) (hs 0))
  change p ∣ Nat.gcd (Nat.gcd s.a s.b) (Nat.gcd s.c s.d) at d
  exact hp.not_dvd_one (s.prim ▸ d)

/-- 符号图表的两项为负，另一个图表是原始的无符号取值。 -/
def raw (m : ℕ) (t : Bool) (i : Fin 4) : ℚ :=
  if t ∧ (i = 1 ∨ i = 2) then -((s.base i ^ m : ℕ) : ℚ) else ((s.base i ^ m : ℕ) : ℚ)

variable (m : ℕ) (t : Bool)

theorem raw_ne (i : Fin 4) : s.raw m t i ≠ 0 := by
  have h : ((s.base i ^ m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (pow_pos (s.base_pos i) m).ne'
  unfold raw
  split
  · exact neg_ne_zero.mpr h
  · exact h

theorem abs_raw (v : Place ℚ) (i : Fin 4) :
    v.abv (s.raw m t i) = v.abv ((s.base i ^ m : ℕ) : ℚ) := by
  unfold raw
  split <;> simp

/-- 无穷素位的最大值由 bᵐ 达到。 -/
theorem arch_max (v : NumberField.InfinitePlace ℚ) :
    (Place.inf v).abvMax (s.raw m t) = ((s.b ^ m : ℕ) : ℝ) := by
  refine le_antisymm ((Place.inf v).abvMax_le (by positivity) ?_) ?_
  · intro i
    rw [abs_raw]
    change v _ ≤ _
    rw [NumberField.InfinitePlace.map_natCast]
    exact_mod_cast Nat.pow_le_pow_left (s.base_le i) m
  · have h := (Place.inf v).le_abvMax (Set.finite_range (s.raw m t)) 2
    rw [abs_raw] at h
    change v ((s.b ^ m : ℕ) : ℚ) ≤ _ at h
    rwa [NumberField.InfinitePlace.map_natCast] at h

/-- 在每个有限素位，所有坐标均整，且最大局部绝对值为一。 -/
theorem finite_max (v : FinPlace ℚ) :
    v.place.abvMax (s.raw m t) = 1 := by
  refine le_antisymm (v.place.abvMax_le zero_le_one ?_) ?_
  · intro i
    rw [abs_raw]
    exact Splits.fin_le v _
  · obtain ⟨i,hi⟩ := s.unit_index v.resPrime.property
    have lo := v.place.le_abvMax (Set.finite_range (s.raw m t)) i
    rw [abs_raw] at lo
    change v.abv ((s.base i ^ m : ℕ) : ℚ) ≤ _ at lo
    rwa [Splits.fin_one v (mt v.resPrime.property.dvd_of_dvd_pow hi)] at lo

/-- 结合局部等式，得到不含有理分母的射影高度。 -/
theorem raw_height : projectiveHeight (s.raw m t) = m * log (s.b : ℝ) := by
  have A := OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range (s.raw m t))
  have B := Gauge.hasMean_arch (P := Place ℚ) ((m:ℝ)*log (s.b:ℝ))
  have loc (w : Place ℚ) :
      log (w.abvMax (s.raw m t)) = Gauge.arch w (m * log (s.b : ℝ)) := by
    cases w with
    | inf w =>
      rw [Gauge.arch_eq (Place.isInf_inf w), arch_max, Nat.cast_pow, log_pow]
    | fin w =>
      rw [Gauge.arch_eq_zero (Place.not_isInf_fin w)]
      exact (congrArg log (s.finite_max m t w)).trans log_one
  exact le_antisymm (A.le B fun w => (loc w).le) (B.le A fun w => (loc w).ge)

/-- 任意次数的非零坐标只有这四个底数所含的素因子。 -/
theorem raw_rad : radical (s.raw m t) ≤ 4 * log (s.b : ℝ) := by
  let u : Fin 4 → ℕ := fun i => s.base i ^ m
  have inv : radical (s.raw m t) = radical (fun i => (u i : ℚ)) := by
    rw [radical_eq_mean,radical_eq_mean]
    congr 1
    funext w
    simp only [localRad,abs_raw,u]
    split <;> rfl
  rw [inv]
  have hm : 0 < ∏ i, s.base i := Finset.prod_pos fun i _ => s.base_pos i
  have dvd (p : ℕ) (hp : p.Prime) (i : Fin 4) (h : p ∣ u i) : p ∣ ∏ j, s.base j :=
    dvd_trans (hp.dvd_of_dvd_pow h) (Finset.dvd_prod_of_mem s.base (Finset.mem_univ i))
  refine (Splits.rad_cover (f := u) hm (fun i => pow_pos (s.base_pos i) _) dvd).trans ?_
  have hs := Finset.prod_le_prod (s := Finset.univ) (fun i _ => s.base_le i)
  have H := log_le_log (by exact_mod_cast hm : 0 < ((∏ i, s.base i : ℕ) : ℝ))
    (Nat.cast_le.mpr hs)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
    log_pow, Nat.cast_ofNat] using H

end Solution
end Goldbach.Octic.Boundary
end

/-!
# 两个仿射图表和一个固定的例外多项式

初始不等式使用参数 n = 2，故可取系数 3/2。坐标取八次幂后，
高度是 8 log b，而其根基至多 4 log b。因而阈值以上有一个固定
非零多项式消失。返回一次图表时仍能控制高度和根基。
-/

noncomputable section
namespace Goldbach.Octic.Boundary

open Real OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Transcendence.Arith (projectiveHeight_map)

namespace Solution

variable (s : Solution)

/-- 同一分母下的有理坐标。 -/
def rational (m : ℕ) (t : Bool) : Fin 4 → ℚ := ((s.d:ℚ)^m)⁻¹ • s.raw m t

/-- 将四元组看作代数数域上的点。 -/
def chart (m : ℕ) (t : Bool) : Fin 4 → K :=
  fun i => algebraMap ℚ K (s.rational m t i)

variable (m : ℕ) (t : Bool)

theorem rational_ne (i : Fin 4) : s.rational m t i ≠ 0 :=
  mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast s.hd.ne'))) (s.raw_ne m t i)

theorem chart_ne (i : Fin 4) : s.chart m t i ≠ 0 :=
  (map_ne_zero (algebraMap ℚ K)).mpr (s.rational_ne m t i)

theorem chart_mem (i : Fin 4) : s.chart m t i ∈ Q := Q.algebraMap_mem _

/-- 射影高度不随公共缩放及数域嵌入改变。 -/
theorem chart_height : hgt (s.chart m t) = m * log (s.b:ℝ) := by
  have hd : ((s.d:ℚ)^m)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by exact_mod_cast s.hd.ne'))
  unfold chart
  rw [hgt,projectiveHeight_map,← tupleHeight_eq,rational,
    tupleHeight_smul _ hd,tupleHeight_eq,raw_height]

/-- 以有理子域计算根基，缩放前后共用一组素因子。 -/
theorem chart_rad : rad Q (s.chart m t) ≤ 4 * log (s.b:ℝ) := by
  have hd : ((s.d:ℚ)^m)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by exact_mod_cast s.hd.ne'))
  rw [rad_eq (s.chart_mem m t)]
  have coe : (fun i => (⟨s.chart m t i,s.chart_mem m t i⟩ : Q)) =
      fun i => algebraMap ℚ Q (s.rational m t i) := by
    funext i
    exact Subtype.ext rfl
  rw [coe]
  refine (radical_map_le _ (s.rational_ne m t)).trans ?_
  rw [rational, radical_smul _ hd]
  exact s.raw_rad m t

/-- 一次图表还原原点。 -/
theorem linear : s.chart 1 false = s.pt := by
  have hd : (s.d : K) ≠ 0 := by exact_mod_cast s.hd.ne'
  funext i
  fin_cases i <;> simp [chart,rational,raw,base,pt,ratio,div_eq_mul_inv,hd,mul_comm]

theorem pt_height : hgt s.pt = log (s.b:ℝ) := by
  simpa only [linear,Nat.cast_one,one_mul] using s.chart_height 1 false

theorem pt_rad : rad Q s.pt ≤ 4 * log (s.b:ℝ) := by
  rw [← linear]
  exact s.chart_rad _ _

theorem pt_mem (i : Fin 4) : s.pt i ∈ Q := by
  rw [← linear]
  exact s.chart_mem _ _ _

/-- 三个比值满足带符号的齐次关系。 -/
theorem eq_ratio :
    (s.ratio s.a)^8 + (s.ratio s.b)^8 = (s.ratio s.c)^8 + 1 := by
  have hd : (s.d:K)^8 ≠ 0 := pow_ne_zero _ (by exact_mod_cast s.hd.ne')
  have e : (s.a:K)^8 + (s.b:K)^8 = (s.c:K)^8 + (s.d:K)^8 := by exact_mod_cast s.eq
  unfold ratio
  rw [div_pow,div_pow,div_pow,← add_div,e,add_div,div_self hd]

/-- 初始四项估计的仿射参数。 -/
def input : Fin 2 → K := ![-((s.ratio s.a)^8),-((s.ratio s.b)^8)]

theorem coords_eq : coords s.input = s.chart 8 true := by
  have hd : (s.d : K) ≠ 0 := by exact_mod_cast s.hd.ne'
  have he : -1 - -((s.ratio s.a)^8) - -((s.ratio s.b)^8) = (s.ratio s.c)^8 := by
    linear_combination s.eq_ratio
  change ![1,-((s.ratio s.a)^8),-((s.ratio s.b)^8),
      -1 - -((s.ratio s.a)^8) - -((s.ratio s.b)^8)] = _
  rw [he]
  funext i
  fin_cases i <;>
    simp [chart,rational,raw,base,ratio,div_eq_mul_inv,mul_pow,inv_pow,hd,mul_comm]

end Solution

/-- 大高度解的带符号八次幂比值都落在同一条代数曲线上。 -/
theorem fixed_equation :
    ∃ p : Poly, p ≠ 0 ∧ ∃ A : ℝ, ∀ s : Solution, A < log (s.b:ℝ) →
      MvPolynomial.eval s.input p = 0 := by
  have h := initial (computableExceptionalDegree_of_forms LinearForms.uniformFormsBound
    (n := 3) (by decide))
  obtain ⟨p,hp,_,he⟩ := h.2 2 (by decide) (3/2) (by norm_num)
  obtain ⟨C,hC⟩ := he 1 one_pos
  refine ⟨p,hp,C * cost 1 Q / 2,?_⟩
  intro s hs
  have hu : U s.input := by rw [U,s.coords_eq]; exact s.chart_ne 8 true
  have hq : ∀ i, coords s.input i ∈ Q := by rw [s.coords_eq]; exact s.chart_mem 8 true
  by_contra hn
  have b := hC Q s.input hu (fun bad => hn bad.2) hq
  rw [s.coords_eq,s.chart_height] at b
  push_cast at b
  linarith only [b,hs,s.chart_rad 8 true]

end Goldbach.Octic.Boundary
end

/-!
# 从函数域的例外恒等式回到本原整数

非零的专门化值排除了极点。先在赋值环中计算，再应用其剩余域同态。
返回有理点时用原分母的八次幂同时放大四项，最后由整数嵌入的单射性反射等式。
-/

noncomputable section
namespace Goldbach.Octic.Boundary

open OAI.NumberTheory.Vojta.Unbounded.Four
open Goldbach.Boundary

section
variable {R S : Type*} [CommRing R] [CommRing S]

/-- 整系数的平面式与换环可交换。 -/
lemma map_plane (f : R →+* S) (x y z w : R) :
    f (plane x y z w) = plane (f x) (f y) (f z) (f w) := by
  simp only [plane, quartic, map_sub, map_add, map_mul, map_pow, map_ofNat]

/-- 三种配对均可沿环同态正向传递。 -/
lemma map_special (f : R →+* S) {x y z w : R} (h : special x y z w) :
    special (f x) (f y) (f z) (f w) := by
  unfold special
  rw [← map_plane, ← map_plane, ← map_plane]
  rcases h with h|h|h
  · exact Or.inl (by rw [h, map_zero])
  · exact Or.inr (Or.inl (by rw [h, map_zero]))
  · exact Or.inr (Or.inr (by rw [h, map_zero]))

/-- 单射同态还可反向传递相同的析取式。 -/
lemma reflect_special (f : R →+* S) (hf : Function.Injective f) {x y z w : R}
    (h : special (f x) (f y) (f z) (f w)) : special x y z w := by
  simp only [special, ← map_plane, map_eq_zero_iff f hf] at h
  exact h

end

/-- 规定的有限有理比值绝不为零。 -/
lemma Solution.ratio_ne (s : Solution) {n : ℕ} (h : 0 < n) : s.ratio n ≠ 0 :=
  div_ne_zero (by exact_mod_cast h.ne') (by exact_mod_cast s.hd.ne')

/-- 在任意零特征域将有理坐标恢复到整数。 -/
lemma clear_special {L : Type} [Field L] [CharZero L] (s : Solution)
    (h : special (((s.a:L) / s.d)^8) (((s.b:L) / s.d)^8) (-(((s.c:L) / s.d)^8)) (-1)) :
    special ((s.a:ℤ)^8) ((s.b:ℤ)^8) (-(s.c:ℤ)^8) (-(s.d:ℤ)^8) := by
  have hd : (s.d:L) ≠ 0 := by exact_mod_cast s.hd.ne'
  have clear (m : ℕ) : (s.d:L)^8 * ((m:L) / s.d)^8 = (m:L)^8 := by
    rw [← mul_pow, mul_div_cancel₀ _ hd]
  have hp := special_hom h ((s.d:L)^8)
  rw [clear, clear, mul_neg, clear, mul_neg, mul_one] at hp
  refine reflect_special (Int.castRingHom L) (Int.cast_injective (α := L)) ?_
  simpa only [map_neg, map_pow, Int.coe_castRingHom, Int.cast_natCast] using hp

/-- 整体乘 d⁸ 恢复四个原始整数幂，不引入新的公因子假设。 -/
lemma Solution.excludes (s : Solution) :
    ¬ special ((s.ratio s.a)^8) ((s.ratio s.b)^8) (-((s.ratio s.c)^8)) (-1) :=
  fun h => no_special s.prim s.eq (clear_special (L := K) s h)

/-- 即便剩余值函数在极点取零，也可由三个坐标非零推出三个正则条件。 -/
lemma specialization {F : Type} [Field F] [Algebra K F] [IsCurve F]
    {x y z : F} (h : special (x^8) (y^8) (-(z^8)) (-1))
    (P : Place F) (s : Solution) (hp : P.res ∘ ![1,x,y,z] = s.pt) : False := by
  have := functionFieldTheory
  have hx : P.res x = s.ratio s.a := congrFun hp 1
  have hy : P.res y = s.ratio s.b := congrFun hp 2
  have hz : P.res z = s.ratio s.c := congrFun hp 3
  let X : P.O := ⟨x,P.reg_of_res_ne (hx ▸ s.ratio_ne s.ha)⟩
  let Y : P.O := ⟨y,P.reg_of_res_ne (hy ▸ s.ratio_ne s.hb)⟩
  let Z : P.O := ⟨z,P.reg_of_res_ne (hz ▸ s.ratio_ne s.hc)⟩
  have lift : special (X^8) (Y^8) (-(Z^8)) (-1) := by
    apply reflect_special P.O.val.toRingHom (fun _ _ he => Subtype.ext he)
    rw [map_neg, map_neg, map_one, map_pow, map_pow, map_pow]
    exact h
  have r := map_special P.resHom.toRingHom lift
  rw [map_neg, map_neg, map_one, map_pow, map_pow, map_pow] at r
  change special ((P.res x)^8) ((P.res y)^8) (-((P.res z)^8)) (-1) at r
  rw [hx,hy,hz] at r
  exact s.excludes r

/-- 函数域分类加整数同余排除，得到每个低亏格专门化的矛盾。 -/
theorem low_of_exceptional (h : Exceptional) : Low := by
  intro F _ _ _ x y z hxyz hn hg hl
  exact specialization (h F x y z hxyz hn hg hl)

end Goldbach.Octic.Boundary
end

/-!
# 撤销第三个坐标的八次单位倍变换

原有 Goldbach.Octic.on_curve 可直接作用于 x⁸+y⁸+w⁸=1。
取 ζ⁸=−1，并写 w=ζz。变换只在构造函数域时使用。应用曲线估计、
判别例外及检验专门化时，第三个坐标都还原为原有的 z。
-/

noncomputable section
namespace Goldbach.Octic.Boundary
open OAI.NumberTheory.Vojta.Unbounded.Four

variable {F : Type} [Field F] [Algebra K F] {x y z w : F} {ζ : K}

/-- 撤销符号的常数倍变换。 -/
def unscale (ζ : K) (w : F) : F := algebraMap K F ζ⁻¹ * w

lemma undo (hζ : ζ ≠ 0) (w : F) : algebraMap K F ζ * unscale ζ w = w := by
  rw [unscale, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hζ, map_one, one_mul]

lemma zeta_ne (hζ : ζ^8 = -1) : ζ ≠ 0 := by
  intro hz
  rw [hz, zero_pow (by decide : (8:ℕ) ≠ 0)] at hζ
  exact neg_ne_zero.mpr one_ne_zero hζ.symm

/-- 从不含符号的三项方程恢复所有四项非退化条件。 -/
lemma unscale_shape (hζ : ζ^8 = -1) (h : Goldbach.Octic.Shape 8 x y w) :
    Shape x y (unscale ζ w) := by
  have hw : (unscale ζ w)^8 = -(w^8) := by
    rw [unscale, mul_pow, ← map_pow, inv_pow, hζ, inv_neg, inv_one,
      map_neg, map_one, neg_one_mul]
  have hn : unscale ζ w ≠ 0 :=
    mul_ne_zero ((map_ne_zero (algebraMap K F)).mpr (inv_ne_zero (zeta_ne hζ))) h.hz
  have e : x^8 + y^8 = (unscale ζ w)^8 + 1 := by
    rw [hw]
    linear_combination h.eq
  refine ⟨h.hx,h.hy,hn,h.nx,h.ny,?_,?_,?_,e⟩
  · intro he
    rw [he] at e
    exact h.ny (add_left_cancel e)
  · intro he
    rw [he,add_comm (x^8)] at e
    exact h.nx (add_left_cancel e)
  · intro he
    exact h.nz (by simpa only [he,zero_add] using h.eq)

/-- 乘以可逆标量不改变非常值性。 -/
lemma unscale_nc (hζ : ζ ≠ 0)
    (nc : Nonconstant x ∨ Nonconstant y ∨ Nonconstant w) :
    Nonconstant x ∨ Nonconstant y ∨ Nonconstant (unscale ζ w) := by
  refine nc.imp_right (Or.imp_right ?_)
  intro nw bad
  obtain ⟨c,hc⟩ := bad
  exact nw ⟨ζ*c,by rw [map_mul,hc,undo hζ]⟩

/-- 新的四个坐标仍然生成整个函数域。 -/
lemma unscale_gen (hζ : ζ ≠ 0)
    (g : IntermediateField.adjoin K (Set.range ![1,x,y,w]) = ⊤) :
    IntermediateField.adjoin K (Set.range ![1,x,y,unscale ζ w]) = ⊤ := by
  let t : Fin 4 → F := ![1,x,y,unscale ζ w]
  let L := IntermediateField.adjoin K (Set.range t)
  have inL (i : Fin 4) : t i ∈ L := IntermediateField.subset_adjoin K _ (Set.mem_range_self i)
  have sub : IntermediateField.adjoin K (Set.range ![1,x,y,w]) ≤ L := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact inL 0
    · exact inL 1
    · exact inL 2
    · change w ∈ L
      exact (undo hζ w) ▸ L.mul_mem (L.algebraMap_mem ζ) (show unscale ζ w ∈ L from inL 3)
  rw [g] at sub
  exact top_unique sub

/-- 只要第三个比值非零，剩余值函数对该项的乘法就可合法使用。 -/
lemma unscale_res [IsCurve F] (hpl : PlaceTheory) (hζ : ζ ≠ 0)
    (P : Place F) (a b c : K) (hc : c ≠ 0)
    (e : P.res ∘ ![1,x,y,w] = ![1,a,b,ζ*c]) :
    P.res ∘ ![1,x,y,unscale ζ w] = ![1,a,b,c] := by
  have := hpl
  have hw : P.res w = ζ*c := congrFun e 3
  have hr : P.Reg w := P.reg_of_res_ne (hw.symm ▸ mul_ne_zero hζ hc)
  funext i
  fin_cases i
  · exact congrFun e 0
  · exact congrFun e 1
  · exact congrFun e 2
  · change P.res (algebraMap K F ζ⁻¹ * w) = c
    rw [P.res_mul (P.reg_algebraMap _) hr,P.res_algebraMap,hw,inv_mul_cancel_left₀ hζ]

end Goldbach.Octic.Boundary
end

/-!
# 从无界解列提取低亏格曲线

利用已核验的 Goldbach.Octic.on_curve 取函数域及同时专门化的点。
非退化性由两对整数的严格错位保证。固定八次根仅在调用提取定理时出现，
撤销它后，四个坐标的剩余值都落在有理子域 Q。
-/

noncomputable section
namespace Goldbach.Octic.Boundary

open Filter Real OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.Four

/-- 对数高度无界的专门化族。有限多个例外点不会妨碍此版本的归约。 -/
def Many {F : Type} [Field F] [Algebra K F] (x y z : F) : Prop :=
  ∀ A : ℝ, ∃ (P : Place F) (s : Solution),
    P.res ∘ ![1,x,y,z] = s.pt ∧ A < log (s.b:ℝ)

/-- 最弱的曲线假设只需排除一个低亏格函数域上的无界专门化族。 -/
def Sparse : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [IsCurve F] (x y z : F),
    Shape x y z → (Nonconstant x ∨ Nonconstant y ∨ Nonconstant z) →
    IntermediateField.adjoin K (Set.range ![1,x,y,z]) = ⊤ → ¬2 ≤ genus F → ¬Many x y z

/-- 不存在此类专门化时当然没有无界族。 -/
theorem sparse_of_low (h : Low) : Sparse := by
  intro F _ _ _ x y z hs hn hg hl many
  obtain ⟨P,s,hp,_⟩ := many 0
  exact h F x y z hs hn hg hl P s hp

/-- 高亏格的曲线由高度机以任意小的正系数控制。取 1/8 便有余量。 -/
theorem genus_small {F : Type} [Field F] [Algebra K F] [IsCurve F]
    {x y z : F} (h : Shape x y z)
    (gen : IntermediateField.adjoin K (Set.range ![1,x,y,z]) = ⊤)
    (hm : Many x y z) : ¬2 ≤ genus F := by
  intro hi
  have := functionFieldTheory
  let f : Fin 4 → F := ![1,x,y,z]
  have hn (i : Fin 4) : f i ≠ 0 := by
    fin_cases i <;> simp [f,h.hx,h.hy,h.hz]
  obtain ⟨C,hC⟩ := curve_estimate F f hn gen (1/8) (by norm_num) (Or.inl hi) 1 one_pos
  obtain ⟨P,s,hp,hs⟩ := hm (2*(C*cost 1 Q))
  have mem (i : Fin 4) : P.res (f i) ∈ Q := by
    change (P.res ∘ ![1,x,y,z]) i ∈ Q
    rw [hp]
    exact s.pt_mem i
  have bound := hC P Q mem
  unfold f at bound
  rw [hp,s.pt_height] at bound
  linarith only [hs,bound,s.pt_rad]

namespace Solution

/-- 原正整数的比值不可能在八次幂后意外等于一。 -/
lemma not_one (s : Solution) {m : ℕ} (hm : m ≠ s.d) : (s.ratio m)^8 ≠ 1 := by
  have hd : (s.d:K)^8 ≠ 0 := pow_ne_zero _ (by exact_mod_cast s.hd.ne')
  rw [ratio,div_pow,Ne,div_eq_iff hd,one_mul]
  have h : m^8 ≠ s.d^8 := by
    rcases lt_or_gt_of_ne hm with hm|hm
    · exact (Nat.pow_lt_pow_left hm (show (8:ℕ) ≠ 0 by decide)).ne
    · exact (Nat.pow_lt_pow_left hm (show (8:ℕ) ≠ 0 by decide)).ne'
  exact_mod_cast h

/-- 八次根变换后的点满足已核验的三项坐标模板。 -/
theorem twist (s : Solution) {ζ : K} (hζ : ζ^8 = -1) :
    Goldbach.Octic.Shape 8 (s.ratio s.a) (s.ratio s.b) (ζ * s.ratio s.c) := by
  refine ⟨s.ratio_ne s.ha,s.ratio_ne s.hb,mul_ne_zero (zeta_ne hζ) (s.ratio_ne s.hc),
    s.not_one (s.ac.trans_le s.cd).ne,s.not_one s.db.ne',?_,?_⟩
  · have hd : (s.d:K)^8 ≠ 0 := pow_ne_zero _ (by exact_mod_cast s.hd.ne')
    rw [mul_pow,hζ,neg_one_mul,ratio,div_pow,← neg_div,Ne,div_eq_iff hd,one_mul]
    intro h
    have he : (s.c:K)^8 + (s.d:K)^8 = 0 := by rw [← h,add_neg_cancel]
    have e : s.c^8 + s.d^8 = 0 := by exact_mod_cast he
    exact (Nat.ne_of_gt (add_pos (pow_pos s.hc 8) (pow_pos s.hd 8))) e
  · rw [mul_pow,hζ,neg_one_mul,s.eq_ratio]
    ring

end Solution

/-- 沿无界整数解列取超滤子，得到同一低亏格曲线上的无界专门化族。 -/
theorem extract_low (u : Ultrafilter ℕ) (s : ℕ → Solution)
    (high : ∀ A : ℝ, ∀ᶠ n in u.toFilter, A < log ((s n).b:ℝ)) (h : Sparse) :
    False := by
  have := functionFieldTheory
  obtain ⟨ζ,hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) (show 0 < 8 by decide)
  let f := fun n => (s n).ratio (s n).a
  let g := fun n => (s n).ratio (s n).b
  let l := fun n => (s n).ratio (s n).c
  obtain ⟨p,hp,A,hA⟩ := fixed_equation
  refine on_curve u f g (fun n => ζ * l n) (show 0 < 8 by decide)
    (Eventually.of_forall fun n => (s n).twist hζ) ?_ p hp
    ((high A).mono fun n hn => hA _ hn) ?_
  · intro a b c stable
    obtain ⟨n,⟨ha,hb,hc⟩,ht⟩ :=
      (stable.and (high (hgt ![1,a,b,ζ⁻¹*c]))).exists
    have pt : (s n).pt = ![1,a,b,ζ⁻¹*c] := by
      change ![1,f n,g n,l n] = _
      rw [ha,hb,← hc,inv_mul_cancel_left₀ (zeta_ne hζ)]
    rw [← (s n).pt_height,pt] at ht
    exact lt_irrefl _ ht
  · intro F _ _ _ x y w sh nc gen pts
    -- 曲线坐标恢复为有理比值后，专门化集合仍然在高度上无界。
    have shape := unscale_shape hζ sh
    have g' := unscale_gen (zeta_ne hζ) gen
    have many : Many x y (unscale ζ w) := by
      intro B
      obtain ⟨n,⟨P,hP⟩,hn⟩ := (pts.and (high B)).exists
      exact ⟨P,s n,unscale_res (inferInstance : PlaceTheory) (zeta_ne hζ) P (f n) (g n)
        (l n) ((s n).ratio_ne (s n).hc) hP,hn⟩
    exact h F _ _ _ shape (unscale_nc (zeta_ne hζ) nc) g' (genus_small shape g' many) many

end Goldbach.Octic.Boundary
end

/-!
# 八次边界的最后归约

若没有统一界，最大项 b 可以任意大。取一条 b 比下标还大的序列，
以余有限方向的超滤子应用曲线提取。结论保留较弱的稀疏性版本和
便于连接平面八次恒等式的两个接口。
-/

noncomputable section
namespace Goldbach.Octic.Boundary
open Filter Real

/-- 恰为冻结题的自然数陈述。 -/
def Statement : Prop :=
  ∃ C : ℕ, ∀ a b c d : ℕ, 0<a → 0<b → 0<c → 0<d →
    Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
    a ≤ b → c ≤ d → a < c → a^8+b^8=c^8+d^8 → a+b+c+d ≤ C

/-- 高度反证给出最大项的统一自然数界。 -/
theorem bounded_b (h : Sparse) : ∃ B : ℕ, ∀ s : Solution, s.b ≤ B := by
  by_contra! unbounded
  choose s hs using unbounded
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  apply extract_low u s _ h
  intro A
  have growth : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(growth.eventually (eventually_gt_atTop A)).filter_mono hu,
    (eventually_gt_atTop 0).filter_mono hu] with n hn hn₀
  exact hn.trans (log_lt_log (by exact_mod_cast hn₀) (by exact_mod_cast hs n))

/-- 低亏格曲线上专门化族的稀疏性已经足够。 -/
theorem of_sparse (h : Sparse) : Statement := by
  obtain ⟨B,hB⟩ := bounded_b h
  refine ⟨4*B,?_⟩
  intro a b c d ha hb hc hd prim hab hcd hac eq
  let s : Solution := ⟨a,b,c,d,ha,hb,hc,hd,prim,hab,hcd,hac,eq⟩
  have h₀ : b ≤ B := hB s
  have h₁ : d < b := s.db
  omega

/-- 任意低亏格曲线上不存在规定的专门化时，冻结命题成立。 -/
theorem of_low (h : Low) : Statement := of_sparse (sparse_of_low h)

/-- 低亏格的例外八次型分类，经同余排除推出冻结命题。 -/
theorem boundary (h : Exceptional) : Statement := of_low (low_of_exceptional h)

end Goldbach.Octic.Boundary
end
