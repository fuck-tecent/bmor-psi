import Conjectures.Goldbach.AlreadSectorSlope.SectorIntegralScale
import Conjectures.Goldbach.AlreadSectorSlope.SectorCurvePackage
import Conjectures.Goldbach.AlreadSectorSlope.SectorOffSparse
import Conjectures.Goldbach.AlreadSectorSlope.SectorFoundation

/-!
# 斜率题的整数格点计数等价式

实系数的原题可先化成整系数多项式对整数扇区的双射问题。任意指定的
非零例外多项式都不能吸收几乎全部原像。因此若对高次整数模型能证明
曲线外有严格次线性的计数，就排除了这些次数。
-/

namespace Conjectures.Goldbach.SectorPacking
open MvPolynomial

/-- 整数模型中，值域为一个等差数列。 -/
def IntegralPacking (s : ℝ) (F : MvPolynomial (Fin 2) ℤ) (K : ℕ) : Prop :=
  Set.BijOn (fun z : ℤ × ℤ => eval ![z.1,z.2] F) {z | Inside s z.1 z.2}
    (Set.range (fun n : ℕ => (K:ℤ)*n))

/-- 把整数模型还原为满足原条件的实系数多项式。 -/
theorem return_real (s : ℝ) (F : MvPolynomial (Fin 2) ℤ) (K : ℕ)
    (hk : 0 < K) (hf : IntegralPacking s F K) :
    ∃ p : MvPolynomial (Fin 2) ℝ, F.totalDegree = p.totalDegree ∧
      Valid s (fun x y => eval ![x,y] p) := by
  -- 在实数域除以正整数步长，把值域从非负整倍数还原成自然数。
  let p : MvPolynomial (Fin 2) ℝ := C ((K:ℝ)⁻¹) * F.map (Int.castRingHom ℝ)
  have hK : (K:ℝ) ≠ 0 := by positivity
  have hm : F.map (Int.castRingHom ℝ) = C (K:ℝ)*p := by
    unfold p
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hK,map_one,one_mul]
  -- 放缩等式同时给出总次数不变和所有整数点处的求值关系。
  have he := integral_value p F K hm
  have hIn (x y : ℕ) (h : (y:ℝ) ≤ s*x) : Inside s x y :=
    ⟨by positivity,by positivity,by simpa using h⟩
  refine ⟨p,integral_degree p F K hk hm,?_,?_,?_⟩
  · rintro ⟨x,y⟩ hxy
    -- 先取得整数模型中对应的编号，再在实数域消去步长，证明每个像都是自然数。
    obtain ⟨n,hn⟩ := hf.mapsTo (x := ((x:ℤ),(y:ℤ))) (hIn x y hxy)
    refine ⟨n,?_⟩
    change (n:ℝ) = eval ![(x:ℝ),(y:ℝ)] p
    have e := he x y
    change (K:ℤ)*n = eval ![(x:ℤ),(y:ℤ)] F at hn
    rw [← hn] at e
    exact mul_left_cancel₀ hK (by simpa using e)
  · rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv h
    change eval ![(x:ℝ),(y:ℝ)] p = eval ![(u:ℝ),(v:ℝ)] p at h
    -- 把两个相等的实数值乘回步长，利用整数嵌入的单射性返回整数模型。
    have h' : eval ![(x:ℤ),(y:ℤ)] F = eval ![(u:ℤ),(v:ℤ)] F := by
      apply Int.cast_injective (α := ℝ)
      rw [he,he]
      simpa using congrArg (fun a => (K:ℝ)*a) h
    have eq := hf.injOn (x₁ := ((x:ℤ),(y:ℤ))) (x₂ := ((u:ℤ),(v:ℤ)))
      (hIn x y hxy) (hIn u v huv) h'
    simpa using eq
  · rintro _ ⟨n,rfl⟩
    -- 从整数模型取编号的原像，两坐标都非负，因此转成自然数不会改变取值。
    obtain ⟨⟨x,y⟩,⟨hx,hy,hxy⟩,hn⟩ := hf.surjOn (Set.mem_range_self n)
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    have cx : (x.toNat:ℝ) = (x:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx
    have cy : (y.toNat:ℝ) = (y:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hy
    refine ⟨(x.toNat,y.toNat),?_,?_⟩
    · change (y.toNat:ℝ) ≤ s*x.toNat
      rw [cx,cy]
      exact hxy
    · change eval ![(x.toNat:ℝ),(y.toNat:ℝ)] p = (n:ℝ)
      rw [cx,cy]
      have e := he x y
      change eval ![x,y] F = (K:ℤ)*n at hn
      rw [hn] at e
      exact mul_left_cancel₀ hK (by simpa using e.symm)

/-- 任何合法整数模型都违反曲线外次线性计数。 -/
theorem IntegralPacking.no_saving {s : ℝ} {F : MvPolynomial (Fin 2) ℤ} {K : ℕ}
    (hf : IntegralPacking s F K) (hs : 0 < s) (hk : 0 < K) :
    ¬ OffSparse F {z | Inside s z.1 z.2} := by
  intro h
  -- 稀疏估计只指定一条例外曲线，而曲线外的正比例下界对每条非零曲线都成立。
  exact h.not_dense (fun H hH => Curve.dense s hs F H hH K hk hf)

/-- 剩余目标，只需处理次数至少三的整系数模型。 -/
def HighDegreeCounting : Prop :=
  ∀ (s : ℝ) (F : MvPolynomial (Fin 2) ℤ) (K : ℕ), 0 < s → 0 < K →
    IntegralPacking s F K → 3 ≤ F.totalDegree → OffSparse F {z | Inside s z.1 z.2}

/-- 原斜率命题与剩余计数目标等价。 -/
theorem counting_iff : SectorSlope ↔ HighDegreeCounting := by
  constructor
  · intro h s F K hs hk hf hd
    -- 由原斜率命题可知还原后的模型次数为二，与高次假设矛盾。
    obtain ⟨p,hp,hv⟩ := return_real s F K hk hf
    have h2 := (h s p hs hv).1
    omega
  · intro h s p hs hv
    -- 反向先交给已证的低次分类，剩下的实系数模型再清除分母并保留次数。
    by_cases hd : p.totalDegree ≤ 2
    · exact slope_le_two p hs hv hd
    obtain ⟨K,F,hk,hdg,hf⟩ := integral_scale s p hs hv
    have hf' : IntegralPacking s F K := hf
    -- 高次计数给出严格次线性上界，与同一整数双射的曲线外正比例下界冲突。
    exact (hf'.no_saving hs hk (h s F K hs hk hf (by omega))).elim

end Conjectures.Goldbach.SectorPacking
