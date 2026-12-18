import Conjectures.Goldbach.AlreadSectorSlope.SectorOffSparse
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases

/-!
# 整格换元与清分母

换元 f 在整格上单射，逆向坐标允许有分母。只要求每个给定子格的像含另一个完整子格。
这使非零多项式拉回后仍非零，同时允许把原多项式在新坐标中表示成整系数多项式，
代价是值域整体乘以一个正整数。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open MvPolynomial

/-- 两个变量的整系数多项式。 -/
abbrev Poly := MvPolynomial (Fin 2) ℤ
/-- 整数格点，第一坐标为横坐标，第二坐标为纵坐标。 -/
abbrev Pt := ℤ × ℤ

/-- 在格点的两个坐标处同时代入多项式。 -/
noncomputable def value (P : Poly) (z : Pt) : ℤ := eval ![z.1,z.2] P

/-- 横纵坐标均为 m 的倍数的子格条件。 -/
def Grid (m : ℤ) (z : Pt) : Prop := m ∣ z.1 ∧ m ∣ z.2

/-- 整格换元所需的单射性、代入、子格覆盖与清分母性质。 -/
structure Chart (f : Pt → Pt) : Prop where
  /-- 不同整数格点有不同像。 -/
  inj : Function.Injective f
  /-- 目标多项式沿 f 复合仍由整系数多项式给出。 -/
  pull : ∀ H : Poly, ∃ K : Poly, ∀ z, value K z = value H (f z)
  /-- 给定正步长的原子格，像里包含某个正步长目标子格。 -/
  grid : ∀ m : ℤ, 0 < m → ∃ d : ℤ, 0 < d ∧
    ∀ z, Grid d z → ∃ w, Grid m w ∧ f w = z
  /-- 原多项式的某个正整数倍能在像坐标中用整系数多项式表示。 -/
  lift : ∀ P : Poly, ∃ (Q : Poly) (A : ℕ), 0 < A ∧
    ∀ z, value Q (f z) = (A : ℤ) * value P z

/-- 先把 U、V 代入 P 再在 z 处求值，等于先求 U、V 在 z 处的值再代入。 -/
theorem value_comp (U V P : Poly) (z : Pt) :
    value (aeval ![U,V] P) z = value P (value U z, value V z) := by
  unfold value
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

/-- 由两个清分母后的逆坐标多项式，归纳构造任意多项式经换元后的整数倍表示。 -/
theorem clear_inverse (f : Pt → Pt) (U V : Poly) (d : ℕ) (hd : 0 < d)
    (hU : ∀ z, value U (f z) = d * z.1) (hV : ∀ z, value V (f z) = d * z.2)
    (P : Poly) : ∃ (Q : Poly) (A : ℕ), 0 < A ∧
      ∀ z, value Q (f z) = (A : ℤ) * value P z := by
  -- 按常数、加法和乘坐标变量三种构造逐步清分母。
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨C a,1,one_pos,fun z => by simp [value]⟩
  | add p q hp hq =>
    -- 两个分母交叉相乘即可统一缩放因子。
    obtain ⟨p',a,ha,hp⟩ := hp
    obtain ⟨q',b,hb,hq⟩ := hq
    refine ⟨C (b : ℤ)*p'+C (a : ℤ)*q',a*b,Nat.mul_pos ha hb,?_⟩
    intro z
    unfold value at *
    rw [map_add,map_mul,map_mul,eval_C,eval_C,hp,hq,map_add,Nat.cast_mul]
    ring
  | mul_X p i hp =>
    -- 乘坐标变量时改乘相应逆坐标多项式，同时增加一个分母因子。
    obtain ⟨p',a,ha,hp⟩ := hp
    fin_cases i
    · refine ⟨p'*U,a*d,Nat.mul_pos ha hd,?_⟩
      intro z
      unfold value at *
      rw [map_mul,hp,hU,map_mul,eval_X,Nat.cast_mul]
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      ring
    · refine ⟨p'*V,a*d,Nat.mul_pos ha hd,?_⟩
      intro z
      unfold value at *
      rw [map_mul,hp,hV,map_mul,eval_X,Nat.cast_mul]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring

/-- 在正步长子格上恒为零的二元多项式恒等于零。 -/
theorem grid_zero {m : ℤ} (hm : 0 < m) {P : Poly}
    (h : ∀ z : Pt, Grid m z → value P z = 0) : P = 0 := by
  -- 每个坐标均有无限多个可取值，应用多元多项式的零点判别。
  have hi : (Set.range (fun a : ℤ => m*a)).Infinite :=
    Set.infinite_range_of_injective (fun _ _ he => mul_left_cancel₀ hm.ne' he)
  apply MvPolynomial.funext_set (fun _ => Set.range (fun a : ℤ => m*a)) (fun _ => hi)
  intro x hx
  have e : ![x 0,x 1] = x := by
    funext i
    fin_cases i <;> rfl
  -- 把两个一维倍数条件组合成完整子格条件。
  have hg : Grid m (x 0,x 1) := by
    obtain ⟨a,ha⟩ := hx 0 (Set.mem_univ _)
    obtain ⟨b,hb⟩ := hx 1 (Set.mem_univ _)
    exact ⟨⟨a,ha.symm⟩,⟨b,hb.symm⟩⟩
  have he := h (x 0,x 1) hg
  change eval ![x 0,x 1] P = 0 at he
  rw [e] at he
  rw [map_zero,he]

namespace Chart

/-- 恒等换元满足全部条件，放大倍数取一。 -/
theorem id : Chart (fun z => z) where
  inj := Function.injective_id
  pull H := ⟨H,fun _ => rfl⟩
  grid m h := ⟨m,h,fun z hz => ⟨z,hz,rfl⟩⟩
  lift P := ⟨P,1,one_pos,fun _ => by simp⟩

variable {f g : Pt → Pt}

/-- 先后实施两次合法换元仍合法，清分母倍数相乘。 -/
theorem comp (hg : Chart g) (hf : Chart f) : Chart (fun z => g (f z)) where
  inj := hg.inj.comp hf.inj
  pull H := by
    -- 多项式代入按换元的逆序进行。
    obtain ⟨L,hL⟩ := hg.pull H
    obtain ⟨K,hK⟩ := hf.pull L
    exact ⟨K,fun z => (hK z).trans (hL (f z))⟩
  grid m hm := by
    -- 先确定中间子格，再在最终子格上逐步取原像。
    obtain ⟨d,hd,hf'⟩ := hf.grid m hm
    obtain ⟨e,he,hg'⟩ := hg.grid d hd
    refine ⟨e,he,?_⟩
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hg' z hz
    obtain ⟨u,hu,rfl⟩ := hf' w hw
    exact ⟨u,hu,rfl⟩
  lift P := by
    -- 函数值的放大倍数为两步各自倍数的乘积。
    obtain ⟨Q,a,ha,hQ⟩ := hf.lift P
    obtain ⟨R,b,hb,hR⟩ := hg.lift Q
    refine ⟨R,b*a,Nat.mul_pos hb ha,fun z => ?_⟩
    rw [hR,hQ,Nat.cast_mul,mul_assoc]

/-- 非零多项式拉回后仍然非零，因为换元的像含一个正步长子格。 -/
theorem pull_ne (hf : Chart f) (H : Poly) (hH : H ≠ 0) :
    ∃ K : Poly, K ≠ 0 ∧ ∀ z, value K z = value H (f z) := by
  obtain ⟨K,hK⟩ := hf.pull H
  refine ⟨K,?_,hK⟩
  rintro rfl
  -- 若拉回恒零，原多项式在像中所含的整个子格上恒零。
  obtain ⟨d,hd,hg⟩ := hf.grid 1 one_pos
  apply hH
  apply grid_zero hd
  intro z hz
  obtain ⟨w,_,rfl⟩ := hg z hz
  rw [← hK]
  simp [value]

/-- 利用清分母恒等式和非零拉回，把像域的曲线外上界传回原域。 -/
theorem transfer (hf : Chart f) {P Q : Poly} {S U : Set Pt}
    (hmap : Set.MapsTo f S U) {A : ℕ} (ha : 0 < A)
    (he : ∀ z, value Q (f z) = (A : ℤ) * value P z)
    (hs : OffSparse Q U) : OffSparse P S := by
  refine hs.transfer f hf.inj hmap A ha ?_ hf.pull_ne
  intro z _
  change |(value Q (f z) : ℝ)| ≤ (A : ℝ)*|(value P z : ℝ)|
  rw [he, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]

end Chart

end Conjectures.Goldbach.SectorPacking.Newton
