import Conjectures.Goldbach.AlpogeResearchOcticBoundary.ORNonzero
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OSNorm

/- Some arguments in this module adapt the flow and divisor formulas from
Goldbach.Octic, in particular OctVelocity, OctWronskian and OctLine, and the
underlying OpenAI project at
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
The degree-eight equality case uses a second regular vector field. -/

/- The two-adic model, order tests and paired equations follow project 12
of Alpöge–Anonymous–Claude. Original code copyright 2026 Levent Alpöge.
Readable edition copyright 2026 Andrew V. Sutherland. Apache License 2.0.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
The argument here transfers nonconstant functions by lifting places and
descends the octic directly via two successive quadratic identities. -/

/-!
# 亏格一曲线的三次模型

将已核验的 Riemann–Roch 分类写成基域扩张所需的具体坐标。二进模型中的
点按赋值环定义，因此还给出每个几何点的赋值环有基域值剩余域的证明。
-/

noncomputable section

namespace Goldbach.Octic.Boundary

open Polynomial
open OAI.NumberTheory.Vojta.Unbounded.Four
open LowGenus
open scoped IntermediateField

/-- Weierstrass 判别式非零给出多项式与其导数的 Bézout 恒等式。 -/
private theorem cubic_squarefree {a b : K} (hs : 4 * a^3 + 27 * b^2 ≠ 0) :
    Squarefree (X^3 + C a * X + C b : K[X]) := by
  apply Polynomial.Separable.squarefree
  let w := (2 * C a * X - 3 * C b : K[X])
  let d := 4 * a^3 + 27 * b^2
  -- 先用 3f − Xf′ = 2aX + 3b 降为一次，再乘以共轭的一次式消去 X。
  refine ⟨C d⁻¹ * (-9 * w), C d⁻¹ * (4 * C a^2 + 3 * X * w), ?_⟩
  simp only [derivative_add, derivative_X_pow, derivative_C_mul, derivative_X, derivative_C]
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, map_ofNat]
  rw [mul_assoc (C d⁻¹) (-9 * w), mul_assoc (C d⁻¹) (4 * C a^2 + 3 * X * w), ← mul_add]
  have ed : (-9 * w) * (X^3 + C a * X + C b) +
      (4 * C a^2 + 3 * X * w) * (3 * X ^ 2 + C a * 1 + 0) = C d := by
    dsimp [d, w]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [ed, ← map_mul, inv_mul_cancel₀ hs, map_one]

variable {F : Type} [Field F] [Algebra K F] [IsCurve F]

/-- 亏格一时取一对极阶为二和三的函数。两者生成原函数域，前者给出二次覆盖。 -/
theorem cubic_model (hg : genus F = 1) :
    ∃ (f : K[X]) (t y : F), Squarefree f ∧ f.natDegree = 3 ∧
      Transcendental K t ∧ K⟮t, y⟯ = ⊤ ∧ y^2 = aeval t f ∧ Module.finrank K⟮t⟯ F = 2 := by
  have := functionFieldTheory
  obtain ⟨O⟩ := nonempty_place F
  obtain ⟨s⟩ := exists_chart hg O
  refine ⟨X^3 + C s.a * X + C s.b, s.x, s.y, cubic_squarefree s.smooth, ?_,
    (s.leading_x.nonconstant (by decide)).transcendental, s.upgrade.generate, ?_,
    s.leading_x.rank (by decide)⟩
  · have h : (C s.a * X : K[X]).natDegree < (X^3 : K[X]).natDegree := by
      rw [natDegree_X_pow]
      exact natDegree_mul_le.trans_lt (by simp)
    rw [natDegree_add_eq_left_of_natDegree_lt (by
      rw [natDegree_C, natDegree_add_eq_left_of_natDegree_lt h, natDegree_X_pow]
      decide), natDegree_add_eq_left_of_natDegree_lt h, natDegree_X_pow]
  · simpa only [map_add, map_mul, map_pow, aeval_X, aeval_C] using s.equation

/-- 对任意正则函数，减去它的剩余类就落在相应赋值环的极大理想。 -/
theorem point_valuation (P : Place F) :
    (∀ c : K, algebraMap K F c ∈ P.valSub) ∧
    ∀ y ∈ P.valSub, ∃ c : K, P.valSub.valuation (y - algebraMap K F c) < 1 := by
  have := functionFieldTheory
  refine ⟨fun c => P.reg_algebraMap c, ?_⟩
  intro y hy
  refine ⟨P.res y, ?_⟩
  rcases P.van_sub_res (P.mem_valSub.mp hy) with h | h
  · rw [h, map_zero]
    exact zero_lt_one
  -- 消失函数的逆有极点。故赋值的逆不满足整数性。
  have hv := P.valSub.valuation.val_le_one_or_val_inv_lt_one
    ((y - algebraMap K F (P.res y))⁻¹)
  rw [inv_inv, P.valSub.valuation_le_one_iff, P.mem_valSub, P.reg_inv_iff] at hv
  exact hv.resolve_left (not_le.mpr h)

/-- 常数在每个点均正则。基扩张保持所有这些点，就不会使非常数函数变成常数。 -/
theorem nonconstant_after_base {E : Type} [Field E] (j : F →+* E)
    (C : Set E) (ext : ∀ P : Place F, ∀ g, j g ∈ C → g ∈ P.valSub) {g : F}
    (h : Nonconstant g) : j g ∉ C := by
  have := functionFieldTheory
  exact fun hc => h (constant_of_reg (fun P => P.mem_valSub.mp (ext P g hc)))

end Goldbach.Octic.Boundary
end

/-!
# 基域扩张保持六个一阶子式非零

设扩域的导数不杀死原域中任一非常数函数。由于齐次一阶子式
除以首坐标的平方就是商函数的导数，这个条件足以原样传递非退化性。
不需要两个域的常数域同构，也不要求两边的导数严格相容。
-/

noncomputable section
namespace Goldbach.Octic.Boundary

open OAI.NumberTheory.Vojta.Unbounded.Four

variable {F k E : Type} [Field F] [Algebra K F] [Field k] [Field E] [Algebra k E]
  {x y z : F}

/-- 非零的子式阻止比值落在常数域。 -/
private theorem nonconstant_ratio (δ : Flow F) (hx : x ≠ 0) (ha : area δ x y ≠ 0) :
    Nonconstant (y/x) := by
  rintro ⟨c,hc⟩
  apply ha
  rw [← (eq_div_iff hx).mp hc]
  simp only [area, δ.D.leibniz, δ.D.map_algebraMap, smul_eq_mul]
  ring

/-- 商求导法则在扩域中检验子式。 -/
private theorem transport_area (j : F →+* E) (D : Derivation k E E)
    (act : ∀ g, Nonconstant g → D (j g) ≠ 0)
    (δ : Flow F) (hx : x ≠ 0) (ha : area δ x y ≠ 0) :
    j x * D (j y) - j y * D (j x) ≠ 0 := by
  intro h
  apply act (y/x) (nonconstant_ratio δ hx ha)
  rw [map_div₀, D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, h, mul_zero]

/-- 进入二进模型时选正、负、负、正的坐标顺序。 -/
theorem Shape.move_matrix [IsCurve F] (h : Shape x y z)
    (nc : Nonconstant x ∨ Nonconstant y ∨ Nonconstant z)
    (g : genus F ≤ 1) (j : F →+* E) (D : Derivation k E E)
    (act : ∀ t, Nonconstant t → D (j t) ≠ 0) :
    let a := ![j x,j z,1,j y]
    a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 ∧ (∀ i, a i ≠ 0) ∧
    (a 0 ^ 8 ≠ a 1 ^ 8 ∧ a 0 ^ 8 ≠ a 2 ^ 8 ∧ a 0 ^ 8 + a 3 ^ 8 ≠ 0) ∧
    ∀ i l, i ≠ l → a i * D (a l) - a l * D (a i) ≠ 0 := by
  have := functionFieldTheory
  obtain ⟨δ⟩ := flow_of_genus g
  obtain ⟨hxy,hxz,hx₁,hyz,hy₁,hz₁⟩ := h.areas nc δ
  let a : Fin 4 → F := ![x,z,1,y]
  have an (i) : a i ≠ 0 := by fin_cases i <;> simp [a,h.hx,h.hy,h.hz]
  have aa (i l) (il : i ≠ l) : area δ (a i) (a l) ≠ 0 := by
    have flip (u v : F) (e : area δ u v ≠ 0) : area δ v u ≠ 0 := by
      rw [area, ← neg_sub, neg_ne_zero]
      exact e
    fin_cases i <;> fin_cases l <;> first
      | exact (il rfl).elim
      | exact hxy
      | exact hxz
      | exact hx₁
      | exact hyz
      | exact hy₁
      | exact hz₁
      | exact flip _ _ hxy
      | exact flip _ _ hxz
      | exact flip _ _ hx₁
      | exact flip _ _ hyz
      | exact flip _ _ hy₁
      | exact flip _ _ hz₁
  have hj : ![j x,j z,1,j y] = fun i => j (a i) := by
    funext i
    fin_cases i <;> simp [a]
  rw [hj]
  refine ⟨?_, fun i => (map_ne_zero _).mpr (an i), ⟨?_,?_,?_⟩,
    fun i l il => transport_area j D act δ (an i) (aa i l il)⟩
  · simpa [a] using congrArg j h.eq
  · simpa [a] using j.injective.ne h.xz
  · simpa [a] using j.injective.ne h.nx
  · simpa [a] using (map_ne_zero j).mpr h.sum

end Goldbach.Octic.Boundary
end

/-!
# 八次幂在临界指数的归一化 Wronskian

沿用已经核验的体积记号。三个导数列的奇点至多消去每个坐标两次，
所以每个八次幂仍带有六次因子。四个这样的因子正好与三列总次数相等，
从而除去这些因子后的商在任意射影坐标片上都正则。
-/

noncomputable section
namespace Goldbach.Octic.Boundary

open OAI.NumberTheory.Vojta.Unbounded.Four
variable {F : Type} [Field F] [Algebra K F] (δ : Flow F) {P : Place F} {x y z s : F}

/-- 对正则坐标八次幂的前两阶导数同时提出六次幂。 -/
private theorem jets8 (h : P.Reg x) :
    ∃ b c, P.Reg b ∧ P.Reg c ∧ δ.D (x^8) = x^6*b ∧ δ.D (δ.D (x^8)) = x^6*c := by
  obtain ⟨u, hu, eu⟩ := extract_derivative δ 7 h P.reg_one
  rw [mul_one] at eu
  obtain ⟨v, hv, ev⟩ := extract_derivative δ 6 h hu
  exact ⟨x*u, v, P.reg_mul h hu, hv,
    by rw [eu, show x^(7:ℕ) = x^6*x by ring, mul_assoc], by rw [eu, ev]⟩

/-- 体积的每一项都含三个坐标乘积的六次幂。 -/
private theorem volume8 (hx : P.Reg x) (hy : P.Reg y) (hz : P.Reg z) :
    ∃ r, P.Reg r ∧ volume δ (x^8) (y^8) (z^8) = (x*y*z)^6*r := by
  obtain ⟨a,b,ha,hb,ea,eb⟩ := jets8 δ hx
  obtain ⟨c,d,hc,hd,ec,ed⟩ := jets8 δ hy
  obtain ⟨e,f,he,hf,ee,ef⟩ := jets8 δ hz
  refine ⟨x^2*(c*f-e*d)+y^2*(e*b-a*f)+z^2*(a*d-c*b), ?_, ?_⟩
  · exact P.reg_add (P.reg_add
      (P.reg_mul (P.reg_pow hx 2) (P.reg_sub (P.reg_mul hc hf) (P.reg_mul he hd)))
      (P.reg_mul (P.reg_pow hy 2) (P.reg_sub (P.reg_mul he hb) (P.reg_mul ha hf))))
      (P.reg_mul (P.reg_pow hz 2) (P.reg_sub (P.reg_mul ha hd) (P.reg_mul hc hb)))
  · unfold volume bracket
    rw [eb, ed, ef, ea, ec, ee]
    ring

/-- 线性关系可以用第四列替换任一列，反号的列也相应改变符号。 -/
theorem volume_balance {a b c d : F} (h : a+b=c+d) :
    volume δ a b c = volume δ d b c ∧ volume δ a b c = volume δ a d c ∧
      volume δ a b c = -volume δ a b d := by
  have hd : d = a+b-c := by rw [h]; ring
  simp only [hd, volume, bracket, map_add, map_sub]
  exact ⟨by ring, by ring, by ring⟩

/-- 一个坐标为一时，交换到另外三列提取全部因子。 -/
private theorem volume8_chart (hs : P.Reg s) (hx : P.Reg x) (hy : P.Reg y) (hz : P.Reg z)
    (h : s=1 ∨ x=1 ∨ y=1 ∨ z=1) (e : x^8 + y^8 = z^8 + s^8) :
    ∃ r, P.Reg r ∧ volume δ (x^8) (y^8) (z^8) = (s*x*y*z)^6*r := by
  obtain ⟨e₁,e₂,e₃⟩ := volume_balance δ e
  rcases h with h|h|h|h
  · rw [h, one_mul]
    exact volume8 δ hx hy hz
  · rw [e₁, h, mul_one]
    exact volume8 δ hs hy hz
  · rw [e₂, h, mul_one, mul_comm s x]
    exact volume8 δ hx hs hz
  · obtain ⟨r,hr,er⟩ := volume8 δ hx hy hs
    refine ⟨-r, P.reg_neg.mpr hr, ?_⟩
    rw [e₃, er, h, mul_one, show s*x*y = x*y*s by ring, mul_neg]

variable [IsCurve F]

/-- 归一化后的三阶行列式在全曲线上正则，故属于常数域。 -/
theorem Shape.volume_constant (h : Shape x y z) :
    ∃ a : K, volume δ (x^8) (y^8) (z^8) = (x*y*z)^6 * algebraMap K F a := by
  have := functionFieldTheory
  have hxyz := pow_ne_zero 6 (mul_ne_zero (mul_ne_zero h.hx h.hy) h.hz)
  let J := volume δ (x^8) (y^8) (z^8) / (x*y*z)^6
  have reg (Q : Place F) : Q.Reg J := by
    obtain ⟨u, hu, hr, i, hi⟩ := scale_chart Q ![1,x,y,z]
      (by intro j; fin_cases j <;> simp [h.hx,h.hy,h.hz])
    have h₀ : u=1 ∨ u*x=1 ∨ u*y=1 ∨ u*z=1 := by
      fin_cases i <;> simp at hi <;> simp [hi]
    have e : (u*x)^8 + (u*y)^8 = (u*z)^8 + u^8 := by
      rw [mul_pow, mul_pow, mul_pow, ← mul_add, h.eq, mul_add, mul_one]
    obtain ⟨r,hr',er⟩ := volume8_chart δ (by simpa using hr 0 : Q.Reg u)
      (show Q.Reg (u*x) from hr 1) (show Q.Reg (u*y) from hr 2) (show Q.Reg (u*z) from hr 3) h₀ e
    -- 这里指数恰为 8·3 = 4·6，无须再估计坐标缩放的阶。
    rw [mul_pow, mul_pow, mul_pow, scale, ← pow_mul, show u*(u*x)*(u*y)*(u*z) =
      u^4*(x*y*z) by ring, mul_pow, ← pow_mul, mul_assoc] at er
    have hrJ : J = r := by
      apply (div_eq_iff hxyz).mpr
      rw [mul_comm r]
      exact mul_left_cancel₀ (pow_ne_zero 24 hu) er
    rw [hrJ]
    exact hr'
  obtain ⟨a, ha⟩ := constant_of_reg reg
  exact ⟨a, by rw [ha, mul_comm]; exact (div_mul_cancel₀ _ hxyz).symm⟩

end Goldbach.Octic.Boundary
end

/-!
# 有理函数域的临界等号不可能成立

在有理坐标 t 上，向量场 ∂t 与 t∂t 都在全曲线上正则。两者的归一化
Wronskian 均为常数，且后者等于前者乘 t³。于是两个行列式都只能为零。
最后用已核验的三项直线排除，排除两八次幂间的非退化仿射关系。
-/

noncomputable section
namespace Goldbach.Octic.Boundary

open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Transcendence.FieldDerivation
open LowGenus
variable {F : Type} [Field F] [Algebra K F]

/-- 向量场乘 t，二阶 Leibniz 展开中含 t′ 的两项互消。 -/
private theorem bracket_scale (δ δ' : Flow F) {t : F} (he : ∀ g, δ'.D g = t * δ.D g)
    (a b : F) : bracket δ' a b = t^3 * bracket δ a b := by
  simp only [bracket, he, δ.D.leibniz, smul_eq_mul]
  ring

variable [IsCurve F]

/-- 由单极点模型得到两个正则向量场，其中一个等于另一个乘以非常数函数。 -/
private theorem two_flows (hg : genus F = 0) :
    ∃ (δ δ' : Flow F) (t : F), Nonconstant t ∧ ∀ g, δ'.D g = t * δ.D g := by
  have := functionFieldTheory
  obtain ⟨P⟩ := nonempty_place F
  obtain ⟨_,_,⟨M⟩⟩ := exists_model (g := 0) (by decide) hg P
  have hl (j : ℕ) : Leading P j (M.x ^ j) := by simpa [term] using M.leading j (.inl rfl)
  have ht : Nonconstant M.x := by simpa using (hl 1).nonconstant (by decide)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨D, hD⟩ := derivation_of_independent
    (algebraicIndependent_unique_type_iff.mpr ht.transcendental :
      AlgebraicIndependent K (fun _ : Unit => M.x)) (fun _ => 1)
  have dx : D M.x = 1 := hD ()
  -- 多项式基中求导不增加极阶，故乘以 M.x 后也只增加至多一阶。
  have filt {n f} (hf : Below P n f) : Below P n (D f) := by
    let S := Submodule.comap D.toLinearMap (space (Finsupp.single P (↑n)))
    refine below_iff.mpr (M.spans S ?_ hf)
    intro j hj _
    change D (term 0 j M.x M.y) ∈ space (Finsupp.single P (↑n))
    simp only [term, ite_true, D.leibniz_pow, dx, smul_eq_mul, mul_one, nsmul_eq_mul]
    rw [← map_natCast (algebraMap K F)]
    exact below_iff.mp (((hl (j-1)).toBelow.mono (by omega : j-1 ≤ n)).cmul j)
  have f₀ {n f} (hf : Below P n f) : Below P (n+1) (D f) :=
    (filt hf).mono (Nat.le_succ _)
  have f₁ {n f} (hf : Below P n f) : Below P (n+1) ((M.x • D) f) := by
    change Below P (n+1) (M.x * D f)
    have hs : Below P 1 M.x := by simpa using (hl 1).toBelow
    rw [Nat.add_comm]
    exact hs.mul (filt hf)
  exact ⟨⟨D, fun _ _ h => regular_of_filtered f₀ h, M.x, by rw [dx]; exact one_ne_zero⟩,
    ⟨M.x • D, fun _ _ h => regular_of_filtered f₁ h, M.x,
      by change M.x * D M.x ≠ 0; rw [dx, mul_one]; exact ht.ne_zero⟩,
    M.x, ht, fun _ => rfl⟩

variable {x y z : F}

omit [IsCurve F] in
/-- 三列中的第三列可替换为常数，从而把体积写成二元括号的负数。 -/
private theorem Shape.volume_eq (h : Shape x y z) (δ : Flow F) :
    volume δ (x^8) (y^8) (z^8) = -bracket δ (x^8) (y^8) := by
  rw [(volume_balance δ h.eq).2.2]
  simp [volume, bracket, δ.D.map_one_eq_zero]

/-- 两个正则场的体积均为常数乘同一六次因子。若括号不为零，则 t³ 也为常数。 -/
private theorem Shape.bracket_zero (h : Shape x y z) (hg : genus F = 0) :
    ∃ δ : Flow F, bracket δ (x^8) (y^8) = 0 := by
  have := functionFieldTheory
  obtain ⟨δ,δ',t,nt,he⟩ := two_flows hg
  obtain ⟨a,ha⟩ := h.volume_constant δ
  obtain ⟨b,hb⟩ := h.volume_constant δ'
  rw [h.volume_eq] at ha
  rw [h.volume_eq, bracket_scale δ δ' he, ← mul_neg, ha] at hb
  refine ⟨δ, ?_⟩
  by_cases az : a=0
  · rw [az,map_zero,mul_zero,neg_eq_zero] at ha
    exact ha
  apply (pow_nc (by decide : 0 < 3) nt ⟨b / a, ?_⟩).elim
  rw [map_div₀]
  apply (div_eq_iff ((map_ne_zero (algebraMap K F)).mpr az)).mpr
  apply mul_left_cancel₀ (pow_ne_zero 6 (mul_ne_zero (mul_ne_zero h.hx h.hy) h.hz))
  rw [← hb]
  ring

/-- 零括号使导数成常数比例。若截距为零，则两坐标的比为常数，否则出现禁线。 -/
theorem Shape.not_rational (h : Shape x y z)
    (nc : Nonconstant x ∨ Nonconstant y ∨ Nonconstant z) (hg : genus F = 0) : False := by
  have := functionFieldTheory
  obtain ⟨δ, hw⟩ := h.bracket_zero hg
  obtain ⟨hx,hy,-⟩ := h.move δ nc
  have dx : δ.D (x^8) ≠ 0 := fun hd => pow_nc (by decide : 0 < 8) hx (δ.kernel hd)
  have dy : δ.D (y^8) ≠ 0 := fun hd => pow_nc (by decide : 0 < 8) hy (δ.kernel hd)
  have zero : δ.D (δ.D (y^8) / δ.D (x^8)) = 0 := by
    unfold bracket at hw
    rw [δ.D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, hw, mul_zero]
  obtain ⟨a, ha⟩ := δ.kernel zero
  have eq := (eq_div_iff dx).mp ha
  have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero, zero_mul] at eq; exact dy eq.symm
  have deriv : δ.D (y^8 - algebraMap K F a * x^8) = 0 := by
    rw [map_sub, δ.D.leibniz, δ.D.map_algebraMap, smul_zero, add_zero, smul_eq_mul, eq, sub_self]
  obtain ⟨b,hb⟩ := δ.kernel deriv
  have ey : y^8 = algebraMap K F a * x^8 + algebraMap K F b := by rw [hb]; ring
  by_cases b0 : b = 0
  · rw [b0,map_zero,add_zero] at ey
    have nyx : Nonconstant (y / x) := by
      rintro ⟨c,hc⟩
      apply (h.areas nc δ).1
      rw [← (eq_div_iff h.hx).mp hc]
      simp only [area, δ.D.leibniz, δ.D.map_algebraMap, smul_eq_mul]
      ring
    exact pow_nc (by decide : 0 < 8) nyx ⟨a,
      by rw [div_pow, ey, mul_div_cancel_right₀ _ (pow_ne_zero 8 h.hx)]⟩
  exact forbid_line δ ha0 b0 h.hy ey (.inl hx)

end Goldbach.Octic.Boundary
end

/-!
# 从两条二次关系消去参数

设 β = α²，u = (AB)²，v = (CE)²。两个八次幂和相同，并且都等于
2(u²+v²) − 4βuv。将 m 写成和的平方减 4(u⁴+v⁴) 后，先消去 β，
再消去平方等于 u⁴v⁴ 的量 u²v²。第二次平方正好得到题中的四次式。

例外配对及其平面方程采用 Alpöge 等人 four-term-equation 项目中
TwoAdicResidueFields.Spec 与 PlaneOcticHeights.CenterInvariant2 的记号。
-/

namespace Goldbach.Octic.Boundary

open Goldbach.Boundary

variable {R : Type} [Field R]

/-- 先用配对的对称函数，把八次幂和降到 β 的一次式。 -/
private theorem eighth_sum {α A B C E : R} (ha : α^4=2) (h : A^2+B^2=α*C*E) :
    A^8+B^8 = 2*((A*B)^2)^2 + 2*((C*E)^2)^2 - 4*α^2*(A*B)^2*(C*E)^2 := by
  have h₀ : A^4+B^4 = (α*C*E)^2-2*(A*B)^2 := by rw [← h]; ring
  rw [show A^8+B^8 = (A^4+B^4)^2-2*(A*B)^4 by ring,h₀]
  linear_combination (C*E)^4 * ha

/-- 消去满足 d²=pt 的辅助量。保留分解式有利于核验大系数。 -/
private theorem eliminate_pair {m p t d : R} (hd : d^2=p*t)
    (hm : (m-40*d)^2 = 512*d*(p+t+2*d)) : quartic m p t = 0 := by
  have eq : m^2+576*(p*t) = d*(80*m+512*(p+t)) := by
    rw [← hd]
    linear_combination hm
  have sq := congrArg (fun z : R => z^2) eq
  rw [mul_pow, hd] at sq
  unfold quartic
  linear_combination sq

/-- β²=2 使第一次平方后的系数专门化为 512。 -/
private theorem quartic_pair {β u v : R} (hb : β^2=2) :
    quartic ((2*u^2+2*v^2-4*β*u*v)^2 - 4*(u^4+v^4)) (u^4) (v^4) = 0 := by
  apply eliminate_pair (d := u^2*v^2) (by ring)
  have aux : (2*u^2+2*v^2-4*β*u*v)^2 - 4*(u^4+v^4) - 40*(u^2*v^2) =
      -16*β*u*v*(u^2+v^2) := by
    linear_combination 16*u^2*v^2 * hb
  rw [aux]
  linear_combination 256*u^2*v^2*(u^2+v^2)^2 * hb

/-- 配对关系同时给出零和与对应的八次平面曲线方程。 -/
theorem plane_of_pair {α A B C E : R} (ha : α^4=2) (h : A^2+B^2=α*C*E)
    (k : C^2+E^2=α*A*B) :
    A^8+B^8+ -(C^8)+ -(E^8) = 0 ∧ plane (A^8) (B^8) (-(C^8)) (-(E^8)) = 0 := by
  constructor
  · rw [show A^8+B^8+ -(C^8)+ -(E^8) = (A^8+B^8)-(C^8+E^8) by ring,
      eighth_sum ha h, eighth_sum ha k]
    ring
  · rw [plane_sym, eighth_sum ha h, show A^8*B^8 = ((A*B)^2)^4 by ring,
      show -(C^8)* -(E^8) = ((C*E)^2)^4 by ring]
    exact quartic_pair (β := α^2) (by rw [← pow_mul]; exact ha)

end Goldbach.Octic.Boundary

/-!
# 配对的对称性与基域下降

四个带符号的八次幂之和为零。固定一个二元配对后，调换任一对的
两个元素，或交换两对，都不影响曲线方程。故在扩域中得到的配对
可以先化成三个标准方程之一，再用域嵌入的单射性下降。
-/

namespace Goldbach.Octic.Boundary

open Goldbach.Boundary

variable {R : Type} [Field R]

/-- 各对内部交换顺序时，差的平方与两对乘积均不变。 -/
private theorem switch_first (a b c d : R) : plane b a c d = plane a b c d := by
  unfold plane
  rw [show (b-a)^2 = (a-b)^2 by ring, mul_comm b a]

private theorem switch_last (a b c d : R) : plane a b d c = plane a b c d := by
  unfold plane
  rw [mul_comm d c]

/-- 交换两对时，利用零和条件使两对的和具有相同的平方。 -/
private theorem switch_pairs {a b c d : R} (hs : a+b+c+d=0) :
    plane c d a b = plane a b c d := by
  rw [plane_sym, plane_sym, show c+d = -(a+b) by linear_combination hs,
    neg_sq, add_comm (c*d)]
  unfold quartic
  ring

/-- 八种写法对应同一个无序配对。 -/
private theorem pair_orbit {a b c d : R} (hs : a+b+c+d=0) (hp : plane a b c d=0) :
    plane a b c d = 0 ∧ plane b a c d = 0 ∧ plane a b d c = 0 ∧ plane b a d c = 0 ∧
    plane c d a b = 0 ∧ plane d c a b = 0 ∧ plane c d b a = 0 ∧ plane d c b a = 0 := by
  have hq := (switch_pairs hs).trans hp
  exact ⟨hp, (switch_first ..).trans hp, (switch_last ..).trans hp,
    (switch_first ..).trans ((switch_last ..).trans hp), hq, (switch_first ..).trans hq,
    (switch_last ..).trans hq, (switch_first ..).trans ((switch_last ..).trans hq)⟩

/-- 枚举四个互异下标。输入按正、负、负、正排列，输出按正、正、负、负排列。 -/
private theorem from_reordering (u : Fin 4 → R) (i j k l : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hs : u i+u j+u k+u l=0) (hp : plane (u i) (u j) (u k) (u l) = 0) :
    special (u 0) (u 3) (u 1) (u 2) := by
  obtain ⟨p₁,p₂,p₃,p₄,p₅,p₆,p₇,p₈⟩ := pair_orbit hs hp
  unfold special
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals fin_cases k <;> try first | exact (hik rfl).elim | exact (hjk rfl).elim
  all_goals fin_cases l <;> first
    | exact (hil rfl).elim
    | exact (hjl rfl).elim
    | exact (hkl rfl).elim
    | exact Or.inl (by assumption)
    | exact Or.inr (Or.inl (by assumption))
    | exact Or.inr (Or.inr (by assumption))

variable {F : Type} [Field F]

/-- 平面方程是整系数多项式，故在扩域中成立就已在原域中成立。 -/
private theorem descend (j : F →+* R) {a b c d : F}
    (p : special (j a) (j b) (j c) (j d)) : special a b c d := by
  have lift (x y z w : F) (h : plane (j x) (j y) (j z) (j w)=0) : plane x y z w=0 := by
    apply j.injective
    simpa only [plane, quartic, map_sub, map_mul, map_pow, map_add, map_ofNat, map_zero] using h
  rcases p with h|h|h
  · exact .inl (lift _ _ _ _ h)
  · exact .inr (.inl (lift _ _ _ _ h))
  · exact .inr (.inr (lift _ _ _ _ h))

/-- 在扩域中得到配对二次式，只需下降平面方程，无须下降四个八次根。 -/
theorem descend_pair (j : F →+* R) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    {α A B C E : R} (ha : α^4=2) (e₀ : A^8 = j (u (σ 0))) (e₁ : B^8 = j (u (σ 1)))
    (e₂ : C^8 = -j (u (σ 2))) (e₃ : E^8 = -j (u (σ 3)))
    (h : A^2+B^2=α*C*E) (k : C^2+E^2=α*A*B) :
    special (u 0) (u 3) (u 1) (u 2) := by
  obtain ⟨hs,hp⟩ := plane_of_pair ha h k
  rw [e₀,e₁,e₂,e₃,neg_neg,neg_neg] at hs hp
  exact descend j (from_reordering (fun i => j (u i)) (σ 0) (σ 1) (σ 2) (σ 3)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) hs hp)

end Goldbach.Octic.Boundary

/-!
# 八次幂等和的低亏格分支

亏格零由两个全局正则向量场排除。亏格一时在代数数域上取三次模型，
然后将常数域嵌入二进代数闭包。原来每个点的赋值都能延拓，故原域的
非常数函数不可能成为新常数。这样就可以在二进模型上使用四项配对定理，
并仅把整系数平面方程降回原域。
-/

noncomputable section
namespace Goldbach.Octic.Boundary

open OAI.NumberTheory.Vojta.Unbounded.Four
open Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers

/-- 保持点的嵌入将非常数函数送到导数不为零的函数。 -/
private theorem active_transfer {F E : Type} [Field F] [Algebra K F] [IsCurve F]
    [Field E] [Algebra (PadicAlgCl 2) E] (j : F →+* E)
    {D : Derivation (PadicAlgCl 2) E E} (hd : PairSpaceCondition D)
    (ext : ∀ O ∈ pointsImpl K F, ∃ u, PlaceImpl (PadicAlgCl 2) u ∧ ∀ g, u (j g) ≤ 1 ↔ g ∈ O) :
    ∀ g : F, Nonconstant g → D (j g) ≠ 0 := by
  intro g hg hz
  obtain ⟨c,hc⟩ := hd.ker (j g) hz
  apply nonconstant_after_base j (Set.range (algebraMap (PadicAlgCl 2) E)) _ hg ⟨c,hc.symm⟩
  intro P f hf
  obtain ⟨b,hb⟩ := hf
  obtain ⟨u,hu,he⟩ := ext P.valSub (point_valuation P)
  exact (he f).mp (by rw [← hb]; exact constant_le hu b)

/-- 选择同一元组中的符号，消去四个八次根并把结果拉回原场。 -/
private theorem descend_box {F E : Type} [Field F] [Field E] (j : F →+* E) {x y z : F}
    (box : BoxCondition_2 (algebraMapIff ![j x,j z,1,j y])) :
    Goldbach.Boundary.special (x^8) (y^8) (-(z^8)) (-1) := by
  let u := ![x^8, -(z^8), -1, y^8]
  have e : algebraMapIff ![j x,j z,1,j y] = fun i => j (u i) := by
    funext i
    fin_cases i <;> simp [algebraMapIff, u]
  rw [e] at box
  obtain ⟨σ,α,A,B,C,E',ha,e₀,e₁,e₂,e₃,h,k⟩ := box
  exact descend_pair j u σ ha e₀ e₁ e₂ e₃ h k

/-- 两个二进定理给出所有低亏格解的三个例外方程。 -/
theorem exceptional (model : PadicAlgClCharZeroCondition) (pair : ForAllDataBoxConditionCondition) :
    Exceptional := by
  intro F _ _ _ x y z h nc _ low
  by_cases g : genus F = 0
  · exact (h.not_rational nc g).elim
  have g₁ : genus F = 1 := by omega
  obtain ⟨f,t,v,hf,hd,ht,hgen,he,hdeg⟩ := cubic_model g₁
  -- 原函数域的常数域只需嵌入二进代数闭包，无需对常数域作同构假设。
  let e : K →+* PadicAlgCl 2 := (IsAlgClosed.lift (R := ℚ) (S := K) (M := PadicAlgCl 2)).toRingHom
  obtain ⟨E,_,_,D,j,_,_,q,_,_,_,ext⟩ := model 2 K F e f t v (by decide) hf hd ⟨ht,hgen,he,hdeg⟩
  obtain ⟨reg,cur,tests⟩ := q rfl
  obtain ⟨eq,ne,off,area⟩ :=
    h.move_matrix nc g₁.le j D (active_transfer j reg ext)
  have hm : Arithmetic.FourTermEighthPowers.SubMatrixRelEqCases D ![j x,j z,1,j y] :=
    ⟨eq,ne,off,area⟩
  exact descend_box j (pair _ E D _ 1 norm_two reg cur tests hm)

end Goldbach.Octic.Boundary
end
