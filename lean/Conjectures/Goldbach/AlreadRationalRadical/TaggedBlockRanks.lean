import Conjectures.Goldbach.AlreadRationalRadical.CoordinateRenamings
import Conjectures.Goldbach.AlreadRationalRadical.TaggedLatticeApproximations

/-! 通过分块矩阵的秩与格的并交恒等式，比较不同参数下的截面。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M42316 -/
section
noncomputable section
namespace APF.PPM.WCP.SuppWt
open MvPolynomial
variable {K:Type} [Field K]
/-- 选取c满足r.IsHomogeneous -/
theorem rEqPow2 {n:ℕ} {F:MvPolynomial (Fin 2) K} (hF:F.IsHomogeneous n) :
    ∃ (c:K) (r:MvPolynomial (Fin 2) K), r.IsHomogeneous (n-1) ∧ (n = 0 → r = 0) ∧
      F = C c*X 0^n+X 1*r := by
  have key: ∀ s:Finset (Fin 2 →₀ ℕ), (∀ d ∈ s, d.degree = n) →
      ∃ (c:K) (r:MvPolynomial (Fin 2) K), r.IsHomogeneous (n-1) ∧ (n = 0 → r = 0) ∧
        ∑ d ∈ s, monomial d (F.coeff d) = C c*X 0^n+X 1*r := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨0, 0, isHomogeneous_zero _ _ _, fun _ => rfl, by simp⟩
    | insert d s hd ih =>
      intro hs
      obtain ⟨c, r, hr, hr0, e⟩ := ih fun d' hd' => hs d' (Finset.mem_insert_of_mem hd')
      have hdn:d 0+d 1 = n := by
        have := hs d (Finset.mem_insert_self _ _)
        rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at this
      have hm: ∀ a:K, monomial d a = C a*X 0^d 0*X 1^d 1 := fun a => by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, mul_assoc]
      rw [Finset.sum_insert hd, e, hm]
      rcases Nat.eq_zero_or_eq_succ_pred (d 1) with h1 | h1
      · refine ⟨F.coeff d+c, r, hr, hr0, ?_⟩
        rw [h1, add_zero] at hdn
        rw [h1, hdn, map_add]; ring
      · obtain ⟨k, hk⟩: ∃ k, d 1 = k+1 := ⟨_, h1⟩
        refine ⟨c, C (F.coeff d)*X 0^d 0*X 1^k+r, IsHomogeneous.add ?_ hr, fun h => by omega, ?_⟩
        · have := ((isHomogeneous_C (Fin 2) (F.coeff d)).mul (isHomogeneous_X_pow (0:Fin 2) (d 0))).mul
            (isHomogeneous_X_pow (1:Fin 2) k)
          convert this using 1
          omega
        · rw [hk]; ring
  obtain ⟨c, r, hr, hr0, e⟩ := key F.support fun d hd => by
    rw [Finsupp.degree_eq_weight_one]
    exact hF (mem_support_iff.1 hd)
  exact ⟨c, r, hr, hr0, by rw [← e]; exact F.as_sum⟩
/-- 选取q₁满足各项条件 -/
theorem isHomEqPow5 {d N:ℕ} {a:K} (ha:a ≠ 0) {s F:MvPolynomial (Fin 2) K} (hs:s.IsHomogeneous (d-1))
    (hs0:d = 0 → s = 0) (hF:F.IsHomogeneous N) (k:ℕ) (hk:d+k ≤ N) :
    ∃ q₁ q₂:MvPolynomial (Fin 2) K, q₁.IsHomogeneous (N-d) ∧ q₂.IsHomogeneous (N-k) ∧
      F = (C a*X 0^d+X 1*s)*q₁+X 1^k*q₂ := by
  induction k with
  | zero => exact ⟨0, F, isHomogeneous_zero _ _ _, hF, by simp⟩
  | succ k ih =>
    obtain ⟨q₁, q₂, h₁, h₂, e⟩ := ih (by omega)
    obtain ⟨c, r, hr, -, e₂⟩ := rEqPow2 h₂
    obtain ⟨t, ht⟩: ∃ t, N-k = t+d := ⟨N-k-d, by omega⟩
    have hX:(C (c/a)*X 0^t:MvPolynomial (Fin 2) K).IsHomogeneous t := by
      simpa using (isHomogeneous_C (Fin 2) (c/a)).mul (isHomogeneous_X_pow (0:Fin 2) t)
    refine ⟨q₁+X 1^k*(C (c/a)*X 0^t), r-C (c/a)*X 0^t*s, h₁.add ?_,
      IsHomogeneous.sub hr ?_, ?_⟩
    · convert (isHomogeneous_X_pow (1:Fin 2) k).mul hX using 1
      omega
    · rcases Nat.eq_zero_or_pos d with hd | hd
      · rw [hs0 hd, mul_zero]; exact isHomogeneous_zero _ _ _
      · convert hX.mul hs using 1
        omega
    · have hc:(C c:MvPolynomial (Fin 2) K) = C a*C (c/a) := by
        rw [← map_mul, mul_div_cancel₀ _ ha]
      rw [e, e₂, hc, ht]; ring
/-- 选取q₁满足各项条件 -/
theorem isHomEqPow {δ M:ℕ} {h F:MvPolynomial (Fin 2) K} (h0:h ≠ 0) (hh:h.IsHomogeneous δ)
    (hF:F.IsHomogeneous M) {G:ℕ} (hG:G ≤ M) :
    ∃ q₁ q₂:MvPolynomial (Fin 2) K, q₁.IsHomogeneous M ∧ q₂.IsHomogeneous (M+δ-G) ∧
      X 1^δ*F = h*q₁+X 1^G*q₂ := by
  induction δ generalizing h G with
  | zero =>
    obtain ⟨c, r, hr, hr0, e⟩ := rEqPow2 hh
    have hc:c ≠ 0 := by
      rintro rfl
      exact h0 (by rw [e, hr0 rfl]; simp)
    obtain ⟨q₁, q₂, h₁, h₂, e'⟩ := isHomEqPow5 hc hr hr0 hF G (by omega)
    exact ⟨q₁, q₂, h₁, h₂, by rw [pow_zero, one_mul, e, ← e']⟩
  | succ δ ih =>
    have indep44 := (isHomogeneous_X_pow (1:Fin 2) (δ+1)).mul hF
    obtain ⟨c, r, hr, hr0, e⟩ := rEqPow2 hh
    by_cases hc:c = 0
    · have erA:h = X 1*r := by rw [e, hc]; simp
      have hr':r ≠ 0 := by
        rintro rfl
        exact h0 (by rw [erA, mul_zero])
      rcases G with _ | G
      · exact ⟨0, X 1^(δ+1)*F,    isHomogeneous_zero _ _ _, by simpa [add_comm] using indep44, by simp⟩
      · obtain ⟨q₁, q₂, h₁, h₂, e'⟩     := ih hr' hr (G := G) (by omega)
        refine ⟨q₁, q₂, h₁, by convert  h₂ using 1; omega, ?_⟩
        rw [erA]
        linear_combination X 1*e'
    · obtain ⟨q₁, q₂, h₁, h₂, e'⟩ := isHomEqPow5 hc hr hr0 indep44 G (by omega)
      exact ⟨q₁, q₂, by convert h₁ using 1; omega, by convert h₂ using 1; omega, by rw [e', ← e]⟩
/-- 选取q₁满足各项条件 -/
theorem isHomEqPow2 {h:MvPolynomial (Fin 2) K} {δ G G':ℕ} (h0:h ≠ 0) (hh:h.IsHomogeneous δ)
    (h1:δ ≤ G') (h2:δ+G ≤ 2*G') :
    ∃ q₁ q₂:MvPolynomial (Fin 2) K, q₁.IsHomogeneous (2*G'-δ) ∧ q₂.IsHomogeneous (2*G'-G) ∧
      (X 1*(X 0+X 1))^G' = h*q₁+X 1^G*q₂ := by
  have hl:(X 0+X 1:MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
    (isHomogeneous_X K 0).add (isHomogeneous_X K 1)
  have hF := (isHomogeneous_X_pow (R := K) (1:Fin 2) (G'-δ)).mul (hl.pow G')
  obtain ⟨q₁, q₂, h₁, h₂, e⟩ := isHomEqPow h0 hh hF (G := G) (by omega)
  refine ⟨q₁, q₂, by convert h₁ using 1; omega, by convert h₂ using 1; omega, ?_⟩
  rw [← e, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h1, mul_pow]
variable (K) in
/-- 指定变量的代数求值 -/
def mvP604:MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := aeval ![-X 0, X 0+X 1]
/-- 分类得mvP604 K (mvP604 K f)=f -/
theorem mvPEqF2 (f:MvPolynomial (Fin 2) K):mvP604 K (mvP604 K f) = f := by
  have:(mvP604 K).comp (mvP604 K) = AlgHom.id K _ := algHom_ext fun i => by
    fin_cases i <;> simp [mvP604]
  exact DFunLike.congr_fun this f
/-- 分类得(mvP604 K f).IsHomogeneous n -/
theorem mvPIsHom33 {f:MvPolynomial (Fin 2) K} {n:ℕ} (hf:f.IsHomogeneous n) :
    (mvP604 K f).IsHomogeneous n := by
  have := hf.aeval (![-X 0, X 0+X 1]:Fin 2 → MvPolynomial (Fin 2) K) (n := 1) fun i => by
    fin_cases i
    · exact (isHomogeneous_X K 0).neg
    · exact (isHomogeneous_X K 0).add (isHomogeneous_X K 1)
  simpa [mvP604] using this
/-- 选取q₁满足各项条件 -/
theorem isHomEqPow3 {h:MvPolynomial (Fin 2) K} {δ G G':ℕ} (h0:h ≠ 0) (hh:h.IsHomogeneous δ)
    (h1:δ ≤ G') (h2:δ+G ≤ 2*G') :
    ∃ q₁ q₂:MvPolynomial (Fin 2) K, q₁.IsHomogeneous (2*G'-δ) ∧ q₂.IsHomogeneous (2*G'-G) ∧
      (X 1*(X 0+X 1))^G' = h*q₁+(X 0+X 1)^G*q₂ := by
  have h0Aux:mvP604 K h ≠ 0 := fun e => h0 (by rw [← mvPEqF2 h, e, map_zero])
  obtain ⟨q₁, q₂, h₁, h₂, e⟩ := isHomEqPow2 h0Aux (mvPIsHom33 hh) h1 h2
  refine ⟨mvP604 K q₁, mvP604 K q₂, mvPIsHom33 h₁, mvPIsHom33 h₂, ?_⟩
  have hb:mvP604 K (X 1) = X 0+X 1 := by simp [mvP604]
  have hc:mvP604 K (X 0+X 1) = X 1 := by simp [mvP604]
  have := congrArg (mvP604 K) e
  rw [map_pow, map_mul, hc, hb, map_add, map_mul, map_mul, map_pow, hb, mvPEqF2] at this
  rw [← this, mul_comm]
end APF.PPM.WCP.SuppWt
end
end

/- P.M96790 -/
section
open scoped ENNReal
open Finset
namespace Arithmetic.ChartPoly
/-- 把(1-r)⁻¹化为逆元 -/
theorem subEqENNReal {r:ℝ≥0∞} (hr:r < 1) :
    (1-r)⁻¹ = ENNReal.ofReal (1-r.toReal)⁻¹ := by
  simpa using WVD.MatZeroLocus.powEqReal2 hr one_pos
/-- 将ofReal值化为r*(1-r)⁻¹ -/
theorem eNNRealEqMul {r:ℝ≥0∞} (hr:r < 1) :
    ENNReal.ofReal (r.toReal/(1-r.toReal)) = r*(1-r)⁻¹ := by
  rw [subEqENNReal hr, div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ne_top_of_lt hr)]
/-- 把无穷和化为逆元 -/
theorem sumEqMul9 {r:ℝ≥0∞} (hr:r < 1) :
    ∑' k:ℕ, (k:ℝ≥0∞)*r^k = r*(1-r)⁻¹*(1-r)⁻¹ := by
  have hrtAux:r ≠ ⊤ := ne_top_of_lt hr
  have h0:0 ≤ r.toReal := ENNReal.toReal_nonneg
  have h1:r.toReal < 1 := WVD.MatZeroLocus.toRealLtOne hr
  have hn: ‖r.toReal‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have hs:Summable (fun k:ℕ => (k:ℝ)*r.toReal^k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have htermA: ∀ k:ℕ, (k:ℝ≥0∞)*r^k = ENNReal.ofReal ((k:ℝ)*r.toReal^k) := by
    intro k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast, ENNReal.ofReal_pow h0,
      ENNReal.ofReal_toReal hrtAux]
  simp_rw [htermA]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs,
    tsum_coe_mul_geometric_of_norm_lt_one hn, subEqENNReal hr,
    ← ENNReal.ofReal_toReal hrtAux, ENNReal.toReal_ofReal h0,
    ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_mul_inv, pow_two, mul_inv, mul_assoc]
/-- 分类，把积化为逆元 -/
theorem prod94 {n:ℕ} (r:Fin n → ℝ≥0∞) (hr: ∀ v, r v < 1) (j:Fin n) :
    ∑' a:Fin n → ℕ, (a j:ℝ≥0∞) * ∏ v, r v^a v = r j*(1-r j)⁻¹ * ∏ v, (1-r v)⁻¹ := by
  have h: ∀ a:Fin n → ℕ, (a j:ℝ≥0∞) * ∏ v, r v^a v =
      ∏ v, (if v = j then (a v:ℝ≥0∞) else 1)*r v^a v := by
    intro a
    rw [prod_mul_distrib, prod_ite_eq' univ j]
    simp
  simp_rw [h]
  rw [prodEqSum8 n (fun v k => (if v = j then (k:ℝ≥0∞) else 1)*r v^k)]
  have h2: ∀ v, ∑' k:ℕ, (if v = j then (k:ℝ≥0∞) else 1)*r v^k =
      (if v = j then r j*(1-r j)⁻¹ else 1)*(1-r v)⁻¹ := by
    intro v
    by_cases hvAux:v = j
    · subst hvAux
      simp [sumEqMul9 (hr v)]
    · simp [hvAux, ENNReal.tsum_geometric]
  simp_rw [h2]
  rw [prod_mul_distrib, prod_ite_eq' univ j]
  simp
/-- 用指数控制1/x-1 -/
theorem subLeExp2 {x:ℝ} (hx:0 < x) :
    1/x-1 ≤ Real.exp (-x)/(1-Real.exp (-x)) := by
  have hr:Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)
  have h := Real.add_one_le_exp (-x)
  rw [div_sub_one hx.ne', div_le_div_iff₀ hx (by linarith)]
  linarith
/-- 推出∑j∈range m,p^(j+1)≤2*p^m -/
theorem rangeLePow7 {p:ℝ} (hp:2 ≤ p) (m:ℕ) :
    ∑ j ∈ range m, p^(j+1) ≤ 2*p^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hp (by positivity:(0:ℝ) ≤ p^m)]
/-- 取辅助二元型中的幂 -/
private noncomputable def modularDiscriminant8 (p m:ℕ) (T:ℝ) (j:Fin m):ℝ≥0∞ :=
  mat3 p m T^(((j:ℕ)+1)*p^((j:ℕ)+1))
/-- 用积定义toRealA -/
private noncomputable def toRealA (p m:ℕ) (T:ℝ) (j:Fin m):ℝ :=
  (p:ℝ)^((j:ℕ)+1)*((modularDiscriminant8 p m T j).toReal/(1-(modularDiscriminant8 p m T j).toReal))
/-- 推出modularDiscriminant8 p m T j<1 -/
private theorem oneStrictBd89 {p m:ℕ} {T:ℝ} (hp:2 ≤ p) (hT:0 < T) (j:Fin m) :
    modularDiscriminant8 p m T j < 1 :=
  pow_lt_one₀ zero_le (matLtOne hp hT)
    (Nat.mul_pos (Nat.succ_pos _) (pow_pos (by omega) _)).ne'
/-- 将disjointUnionA展开为连乘 -/
private theorem disjointEqProd (p m:ℕ) (T:ℝ) :
    disjointUnionA p m T = ∏ j, (1-modularDiscriminant8 p m T j)⁻¹ :=
  sumEqProd5 _ fun j => ((j:ℕ)+1)*p^((j:ℕ)+1)
/-- 逐项，将积展开为有限和 -/
private theorem matEqSum {p m:ℕ} {T:ℝ} (hp:2 ≤ p) (hT:0 < T) :
    ∑' α:Fin m → ℕ, (logLeRk3 p α:ℝ≥0∞)*mat3 p m T^val5 p α =
      ∑ j:Fin m, (p:ℝ≥0∞)^((j:ℕ)+1) *
        (modularDiscriminant8 p m T j*(1-modularDiscriminant8 p m T j)⁻¹) *
        ∏ v, (1-modularDiscriminant8 p m T v)⁻¹ := by
  have rk23: ∀ α:Fin m → ℕ, mat3 p m T^val5 p α = ∏ j, modularDiscriminant8 p m T j^α j := by
    intro α
    simp only [val5, modularDiscriminant8, ← pow_mul, prod_pow_eq_pow_sum]
  have hLogBd50: ∀ α:Fin m → ℕ, (logLeRk3 p α:ℝ≥0∞)*mat3 p m T^val5 p α =
      ∑ j:Fin m, (p:ℝ≥0∞)^((j:ℕ)+1)*((α j:ℝ≥0∞) * ∏ v, modularDiscriminant8 p m T v^α v) := by
    intro α
    rw [rk23, logLeRk3, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp_rw [hLogBd50]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine sum_congr rfl fun j _ => ?_
  rw [ENNReal.tsum_mul_left, prod94 _ (oneStrictBd89 hp hT) j]
  ring
/-- 推出0≤toRealA p m T j -/
private theorem toRealNonneg {p m:ℕ} {T:ℝ} (hp:2 ≤ p) (hT:0 < T) (j:Fin m) :
    0 ≤ toRealA p m T j :=
  mul_nonneg (by positivity) (div_nonneg ENNReal.toReal_nonneg
    (sub_nonneg.2 (WVD.MatZeroLocus.toRealLtOne (oneStrictBd89 hp hT j)).le))
/-- 环化简，把实数值化为指数 -/
private theorem toRealEqExp (p m:ℕ) (T:ℝ) (j:Fin m) :
    (modularDiscriminant8 p m T j).toReal =
      Real.exp (-((((j:ℕ):ℝ)+1)*(p:ℝ)^((j:ℕ)+1)/(T*p^m))) := by
  simp only [modularDiscriminant8, mat3, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring
/-- 清分母时用toRealA控制差 -/
private theorem powLeReal {p m:ℕ} {T:ℝ} (hp:2 ≤ p) (hT:0 < T) (j:Fin m) :
    T*p^m/(((j:ℕ):ℝ)+1)-(p:ℝ)^((j:ℕ)+1) ≤ toRealA p m T j := by
  have hp0:(0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hx0:0 < (((j:ℕ):ℝ)+1)*(p:ℝ)^((j:ℕ)+1)/(T*p^m) := by positivity
  have h := mul_le_mul_of_nonneg_left (subLeExp2 hx0)
    (by positivity:(0:ℝ) ≤ (p:ℝ)^((j:ℕ)+1))
  rw [toRealA, toRealEqExp]
  refine le_of_eq_of_le ?_ h
  field_simp
/-- 用和式控制乘p^m的积 -/
private theorem harmonicLeReal {p m:ℕ} {T:ℝ} (hp:2 ≤ p) (hT:0 < T) :
    p^m*(T*(harmonic m:ℝ)-2) ≤ ∑ j, toRealA p m T j := by
  have hRangeEqBy_2 := sum_le_sum fun (j:Fin m) (_:j ∈ univ) => powLeReal hp hT j
  have hrange: ∑ j:Fin m, (T*p^m/(((j:ℕ):ℝ)+1)-(p:ℝ)^((j:ℕ)+1)) =
      ∑ i ∈ range m, (T*p^m/((i:ℝ)+1)-(p:ℝ)^(i+1)) :=
    Fin.sum_univ_eq_sum_range (fun i => T*p^m/((i:ℝ)+1)-(p:ℝ)^(i+1)) m
  have hRangeEqHarmonic: ∑ i ∈ range m, T*(p:ℝ)^m/((i:ℝ)+1) = T*p^m*harmonic m := by
    simp [harmonic, mul_sum, div_eq_mul_inv]
  have hgeom := rangeLePow7 (show (2:ℝ) ≤ p by exact_mod_cast hp) m
  rw [hrange, sum_sub_distrib, hRangeEqHarmonic] at hRangeEqBy_2
  linarith
/-- 由prod_ne_top推得mat385 -/
theorem mat385:DisjointHarmonic := by
  intro p m T hp hT
  have hp0:(0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ⟨?_, ?_, ∑ j, toRealA p m T j, sum_nonneg fun j _ => toRealNonneg hp hT j,
    harmonicLeReal hp hT, ?_⟩
  · rw [disjointEqProd]
    exact prod_ne_zero_iff.2 fun j _ => by simp
  · rw [disjointEqProd]
    exact ENNReal.prod_ne_top fun j _ =>
      ENNReal.inv_ne_top.2 (tsub_pos_of_lt (oneStrictBd89 hp hT j)).ne'
  · rw [matEqSum hp hT, disjointEqProd,
      ENNReal.ofReal_sum_of_nonneg fun j _ => toRealNonneg hp hT j, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [toRealA, ENNReal.ofReal_mul (by positivity),
      eNNRealEqMul (oneStrictBd89 hp hT j), ENNReal.ofReal_pow hp0.le,
      ENNReal.ofReal_natCast]
end Arithmetic.ChartPoly
end

/- P.M70114 -/
section
open scoped ENNReal
namespace Arithmetic.ChartPoly
/-- 由tsum_le_tsum推得sumBd194 -/
private theorem sumBd194 {y:ℝ≥0∞} (hy:y ≤ 1) {p:ℕ} (hp:0 < p) (g K:ℕ) :
    ∑' a:ℕ, (if g < p*a+K then y^(p*a) else 0) ≤ y^(g-K) * ∑' a:ℕ, y^(p*a) := by
  have hex: ∃ a, g < p*a+K := ⟨g+1, by nlinarith⟩
  have hspec:g < p*Nat.find hex+K := Nat.find_spec hex
  have hsupp:(Function.support fun a:ℕ => if g < p*a+K then y^(p*a) else 0) ⊆
      Set.range (· + Nat.find hex) := by
    intro a ha
    have hga:g < p*a+K := by
      by_contra h
      exact ha (by simp [h])
    exact ⟨a-Nat.find hex, Nat.sub_add_cancel (Nat.find_min' hex hga)⟩
  rw [← (add_left_injective (Nat.find hex)).tsum_eq hsupp, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun b => ?_
  split_ifs
  · rw [← pow_add]
    refine pow_le_pow_of_le_one zero_le hy ?_
    rw [mul_add]
    omega
  · exact zero_le
/-- 由val_castSucc推得prodBd22 -/
private theorem prodBd22 (A B:ℕ → ℝ≥0∞)
    (h: ∀ j:ℕ, ((j+1:ℕ):ℝ≥0∞)*A j ≤ ((j+2:ℕ):ℝ≥0∞)*B j) (n:ℕ) :
    ∏ j:Fin n, A j ≤ ((n+1:ℕ):ℝ≥0∞) * ∏ j:Fin n, B j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    calc (∏ j:Fin n, A j)*A n ≤ (((n+1:ℕ):ℝ≥0∞) * ∏ j:Fin n, B j)*A n :=
          mul_le_mul_left ih _
      _ = (∏ j:Fin n, B j)*(((n+1:ℕ):ℝ≥0∞)*A n) := by ring
      _ ≤ (∏ j:Fin n, B j)*(((n+2:ℕ):ℝ≥0∞)*B n) := mul_le_mul_right (h n) _
      _ = ((n+1+1:ℕ):ℝ≥0∞)*((∏ j:Fin n, B j)*B n) := by push_cast; ring
/-- 环化简，将val5化为和 -/
private theorem sum402 (p:ℕ) {n:ℕ} (a:ℕ) (β:Fin n → ℕ) :
    val5 p (Fin.cons a β:Fin (n+1) → ℕ) =
      p*a + ∑ j:Fin n, ((j:ℕ)+2)*p^((j:ℕ)+2)*β j := by
  simp only [val5, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  ring_nf
/-- 环化简，将logLeRk3化为和 -/
private theorem sum333 (p:ℕ) {n:ℕ} (a:ℕ) (β:Fin n → ℕ) :
    logLeRk3 p (Fin.cons a β:Fin (n+1) → ℕ) = p*a + ∑ j:Fin n, p^((j:ℕ)+2)*β j := by
  simp only [logLeRk3, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  ring_nf
/-- 将无穷和化为(1-y^p)⁻¹ -/
private theorem sumEqPow7 (y:ℝ≥0∞) (p:ℕ): ∑' a:ℕ, y^(p*a) = (1-y^p)⁻¹ := by
  simp_rw [pow_mul]
  exact ENNReal.tsum_geometric _
/-- 以乘y^g的积约束和式 -/
private theorem sumLePow32 {y:ℝ≥0∞} (hy:y < 1) {p:ℕ} (hp:0 < p)
    {g K D S:ℕ} (hS:S = K+D) :
    ∑' a:ℕ, (if g < p*a+K then y^(p*a+S) else 0) ≤ y^g*(1-y^p)⁻¹*y^D := by
  calc ∑' a:ℕ, (if g < p*a+K then y^(p*a+S) else 0)
        = (∑' a:ℕ, if g < p*a+K then y^(p*a) else 0)*y^S := by
          rw [← ENNReal.tsum_mul_right]
          congr 1
          funext a
          split_ifs <;> simp [pow_add]
    _ ≤ (y^(g-K) * ∑' a:ℕ, y^(p*a))*y^S :=
          mul_le_mul_left (sumBd194 hy.le hp g K) _
    _ = (1-y^p)⁻¹*y^(g-K+S) := by rw [sumEqPow7, pow_add]; ring
    _ ≤ (1-y^p)⁻¹*y^(g+D) :=
          mul_le_mul_right (pow_le_pow_of_le_one zero_le hy.le (by omega)) _
    _ = y^g*(1-y^p)⁻¹*y^D := by rw [pow_add]; ring
/-- 整数运算估计逆元的上界 -/
private theorem powBd580 {y:ℝ≥0∞} (hy:y < 1) {p:ℕ} (hp:0 < p) (j:ℕ) :
    ((j+1:ℕ):ℝ≥0∞)*(1-y^((j+1)*p^(j+2)))⁻¹ ≤
      ((j+2:ℕ):ℝ≥0∞)*(1-y^((j+2)*p^(j+2)))⁻¹ := by
  have hc:0 < (j+1)*p^(j+2) := by positivity
  have hle:(j+1)*p^(j+2) ≤ (j+2)*p^(j+2) := Nat.mul_le_mul_right _ (by omega)
  have h := WVD.powBd158 hy hc hle
  have hq0Aux:((p^(j+2):ℕ):ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine (ENNReal.mul_le_mul_iff_right hq0Aux (ENNReal.natCast_ne_top _)).mp ?_
  calc ((p^(j+2):ℕ):ℝ≥0∞)*(((j+1:ℕ):ℝ≥0∞)*(1-y^((j+1)*p^(j+2)))⁻¹)
        = (((j+1)*p^(j+2):ℕ):ℝ≥0∞)*(1-y^((j+1)*p^(j+2)))⁻¹ := by
          push_cast; ring
    _ ≤ (((j+2)*p^(j+2):ℕ):ℝ≥0∞)*(1-y^((j+2)*p^(j+2)))⁻¹ := h
    _ = ((p^(j+2):ℕ):ℝ≥0∞) *
          (((j+2:ℕ):ℝ≥0∞)*(1-y^((j+2)*p^(j+2)))⁻¹) := by
          push_cast; ring
/-- 逐项得ℕ,y^val5 p α -/
private theorem val250 {p:ℕ} (hp:0 < p) {y:ℝ≥0∞} (hy:y < 1) (n g:ℕ) :
    ∑' α:Fin (n+1) → ℕ, (if g < logLeRk3 p α then y^val5 p α else 0) ≤
      ((n+1:ℕ):ℝ≥0∞)*y^g * ∑' α:Fin (n+1) → ℕ, y^val5 p α := by
  have hFactorialEqBy: ∑' α:Fin (n+1) → ℕ, y^val5 p α =
      (1-y^p)⁻¹ * ∏ j:Fin n, (1-y^(((j:ℕ)+2)*p^((j:ℕ)+2)))⁻¹ := by
    rw [cons7]
    simp_rw [sum402, pow_add, ENNReal.tsum_mul_right, sumEqPow7, ENNReal.tsum_mul_left]
    rw [sumEqProd5]
  rw [cons7]
  simp_rw [sum333, sum402]
  calc ∑' β:Fin n → ℕ, ∑' a:ℕ, (if g < p*a + ∑ j:Fin n, p^((j:ℕ)+2)*β j
          then y^(p*a + ∑ j:Fin n, ((j:ℕ)+2)*p^((j:ℕ)+2)*β j) else 0)
        ≤ ∑' β:Fin n → ℕ,
          y^g*(1-y^p)⁻¹*y^(∑ j:Fin n, ((j:ℕ)+1)*p^((j:ℕ)+2)*β j) :=
        tsum_le_tsum fun β => sumLePow32 hy hp (by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring)
    _ = y^g*(1-y^p)⁻¹ * ∏ j:Fin n, (1-y^(((j:ℕ)+1)*p^((j:ℕ)+2)))⁻¹ := by
        rw [ENNReal.tsum_mul_left, sumEqProd5]
    _ ≤ y^g*(1-y^p)⁻¹ *
          (((n+1:ℕ):ℝ≥0∞) * ∏ j:Fin n, (1-y^(((j:ℕ)+2)*p^((j:ℕ)+2)))⁻¹) :=
        mul_le_mul_right (prodBd22 (fun j => (1-y^((j+1)*p^(j+2)))⁻¹)
          (fun j => (1-y^((j+2)*p^(j+2)))⁻¹) (powBd580 hy hp) n) _
    _ = ((n+1:ℕ):ℝ≥0∞)*y^g * ∑' α:Fin (n+1) → ℕ, y^val5 p α := by
        rw [hFactorialEqBy]; ring
/-- 用积控制ℕ -/
theorem val43:MatVal := by
  intro p m g T hp hT hm
  obtain ⟨n, rfl⟩: ∃ n, m = n+1 := ⟨m-1, by omega⟩
  exact val250 (by omega) (matLtOne hp hT) n g
end Arithmetic.ChartPoly
end

/- P.M07592 -/
section
open MvPolynomial
noncomputable section
namespace Arithmetic.WittVan
variable {K L φ:Type} [Field K] [Field L] [Algebra K L]
/-- 用并定义submPoly -/
def submPoly (U:Submodule K (MvPolynomial φ L)) (a:φ → ℕ) :
    Submodule K (Polynomial (MvPolynomial φ L)) :=
  Submodule.span K (Set.range fun v => Polynomial.C (X v^a v)) ⊔
    U.map ((Polynomial.monomial 1).restrictScalars K)
/-- 反证证K线性无关 -/
private theorem liGtMvP2 (a:φ → ℕ) (ha: ∀ v, a v ≠ 0) :
    LinearIndependent K (fun v => (X v^a v:MvPolynomial φ L)) := by
  classical
  have hinj:Function.Injective fun v => Finsupp.single v (a v) := by
    intro v w hvw
    by_contra hNeA
    have := congrArg (fun f => f v) hvw
    simp [Ne.symm hNeA] at this
    exact ha v this
  have hL:LinearIndependent L (fun v => (X v^a v:MvPolynomial φ L)) := by
    have := (MvPolynomial.basisMonomials φ L).linearIndependent.comp _ hinj
    convert this using 1
    funext v
    simp [X_pow_eq_monomial]
  refine hL.restrict_scalars ?_
  intro c d hcd
  simp only [Algebra.smul_def, mul_one] at hcd
  exact (algebraMap K L).injective hcd
/-- 验证和满足y.coeff -/
private theorem coeffEqPoly3 {U:Submodule K (MvPolynomial φ L)} {a:φ → ℕ}
    {y:Polynomial (MvPolynomial φ L)} (hy:y ∈ submPoly U a) :
    y.coeff 0 ∈ Submodule.span K (Set.range fun v => (X v^a v:MvPolynomial φ L)) ∧
      ∃ u ∈ U, y = Polynomial.C (y.coeff 0)+Polynomial.monomial 1 u := by
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hq
  have key:p = Polynomial.C (p.coeff 0) ∧
      p.coeff 0 ∈ Submodule.span K (Set.range fun v => (X v^a v:MvPolynomial φ L)) := by
    clear hy hq
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      dsimp only
      rw [Polynomial.coeff_C_zero]
      exact ⟨rfl, Submodule.subset_span ⟨v, rfl⟩⟩
    | zero => simp
    | add x y _ _ hx hy =>
      refine ⟨?_, by simpa using Submodule.add_mem _ hx.2 hy.2⟩
      rw [Polynomial.coeff_add, map_add, ← hx.1, ← hy.1]
    | smul c x _ hx =>
      refine ⟨?_, by simpa using Submodule.smul_mem _ c hx.2⟩
      rw [AddMonoidAlgebra.coeff_smul_apply, ← Polynomial.smul_C, ← hx.1]
  have hc:(p+((Polynomial.monomial 1).restrictScalars K) u).coeff 0 = p.coeff 0 := by simp
  rw [hc]
  exact ⟨key.2, u, hu, by rw [LinearMap.restrictScalars_apply, ← key.1]⟩
/-- 选取w使c•w=x -/
private theorem rankOneKer {k A Y:Type} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup Y] [Module k Y] (f:A →ₗ[k] Y) (V:Submodule k A) [FiniteDimensional k V]
    {n:ℕ} (h:Module.finrank k V ≤ n + 1) (h':Module.finrank k (V.map f) = n) :
    ∃ w:LinearMap.ker (f.domRestrict V), ∀ x:LinearMap.ker (f.domRestrict V), ∃ c:k, c • w = x := by

  have hr := LinearMap.finrank_range_add_finrank_ker (f.domRestrict V)
  rw [LinearMap.range_domRestrict, h'] at hr
  exact finrank_le_one_iff.mp (show Module.finrank k (LinearMap.ker (f.domRestrict V)) ≤ 1 by omega)
set_option maxHeartbeats 600000 in
/-- 选取函数f₀控制幂 -/
theorem mvPLeSm [Infinite K] [Fintype φ] (hDepPos_3:PolyMvP7)
    (hnorm:FamIndep) (U:Submodule K (MvPolynomial φ L)) (hU:U.FG) (a:φ → ℕ) (ha: ∀ v, a v ≠ 0) :
    ∃ f₀ ∈ U, ∃ (h:φ → MvPolynomial φ L) (s:ℕ), (∀ v, h v ∈ U) ∧
      Submodule.span L (submPoly U a:Set (Polynomial (MvPolynomial φ L)))^(s+1) ≤
        Submodule.span L (insert (Polynomial.monomial 1 f₀)
            (Set.range fun v => Polynomial.C (X v^a v)+Polynomial.monomial 1 (h v))) *
          Submodule.span L (submPoly U a:Set (Polynomial (MvPolynomial φ L)))^s ⊔
        ⨆ j ≤ s, Submodule.span L (submPoly U a:Set (Polynomial (MvPolynomial φ L)))^j := by
  classical
  let π:Polynomial (MvPolynomial φ L) →ₗ[K] MvPolynomial φ L :=
    (Polynomial.lcoeff (MvPolynomial φ L) 0).restrictScalars K
  have hπ: ∀ y, π y = y.coeff 0 := fun y => rfl
  have hli := liGtMvP2 (K := K) (L := L) a ha
  have hCmem: ∀ v, Polynomial.C (X v^a v) ∈ submPoly U a := fun v =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨v, rfl⟩)
  have hmapV:(submPoly U a).map π =
      Submodule.span K (Set.range fun v => (X v^a v:MvPolynomial φ L)) := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact (coeffEqPoly3 hy).1
    · rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      exact ⟨_, hCmem v, by rw [hπ, Polynomial.coeff_C_zero]⟩
  have hRk45:Module.finrank K (Submodule.span K (Set.range fun v => (X v^a v:MvPolynomial φ L))) =
      Fintype.card φ := finrank_span_eq_card hli
  have hSmEqSm:(submPoly U a).FG := (Submodule.fg_span (Set.finite_range _)).sup (hU.map _)
  obtain ⟨V', s, hVBound, hHnormPoly, hHnormPoly2, hpowA⟩ := hnorm K L (Polynomial (MvPolynomial φ L)) (MvPolynomial φ L)
    (Fintype.card φ+1) (submPoly U a) π (hDepPos_3 L φ) hSmEqSm (by rw [hmapV, hRk45]; omega)
  have hq: ∀ v, ∃ q ∈ V', π q = X v^a v := fun v => by
    have:X v^a v ∈ V'.map π := by rw [hHnormPoly2, hmapV]; exact Submodule.subset_span ⟨v, rfl⟩
    exact Submodule.mem_map.mp this
  choose q domRestrict2 hKaehlerDifferential using hq
  have hh: ∀ v, ∃ u ∈ U, q v = Polynomial.C (X v^a v)+Polynomial.monomial 1 u := fun v => by
    obtain ⟨-, u, hu, heq⟩ := coeffEqPoly3 (hVBound (domRestrict2 v))
    refine ⟨u, hu, ?_⟩
    rw [← hKaehlerDifferential v, hπ]
    exact heq
  choose h hSm20 coeffA59 using hh
  have:FiniteDimensional K (submPoly U a) := Module.Finite.iff_fg.mpr hSmEqSm
  have:FiniteDimensional K V' := Submodule.finiteDimensional_of_le hVBound
  obtain ⟨w, hw⟩ := rankOneKer π V' hHnormPoly (by rw [hHnormPoly2,hmapV,hRk45])





  have hw0:π ((w:V'):Polynomial (MvPolynomial φ L)) = 0 := w.2
  obtain ⟨-, f₀, hf₀, hwf⟩ := coeffEqPoly3 (hVBound (w:V').2)
  rw [← hπ, hw0, map_zero, zero_add] at hwf
  have hspanA:Submodule.span L (V':Set (Polynomial (MvPolynomial φ L))) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
        (Set.range fun v => Polynomial.C (X v^a v)+Polynomial.monomial 1 (h v))) := by
    rw [Submodule.span_le]
    intro y hy
    apply Submodule.span_le_restrictScalars K L
    have hyS:π y ∈ Submodule.span K (Set.range fun v => (X v^a v:MvPolynomial φ L)) := by
      rw [← hmapV, ← hHnormPoly2]; exact Submodule.mem_map_of_mem hy
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hyS
    have hr:y - ∑ v, c v • q v ∈ V' := V'.sub_mem hy (V'.sum_mem fun v _ => V'.smul_mem _ (domRestrict2 v))
    have hrk:(⟨_, hr⟩:V') ∈ LinearMap.ker (π.domRestrict V') := by
      rw [LinearMap.mem_ker]
      change π (y - ∑ v, c v • q v) = 0
      rw [map_sub, map_sum]
      simp only [map_smul, hKaehlerDifferential]
      rw [hc, sub_self]
    obtain ⟨d, hd⟩ := hw ⟨_, hrk⟩
    have hd':d • ((w:V'):Polynomial (MvPolynomial φ L)) = y - ∑ v, c v • q v :=
      congrArg (fun z:LinearMap.ker (π.domRestrict V') => ((z:V'):Polynomial (MvPolynomial φ L))) hd
    have hy':y = d • Polynomial.monomial 1 f₀ +
        ∑ v, c v • (Polynomial.C (X v^a v)+Polynomial.monomial 1 (h v)) := by
      rw [← hwf, hd']
      simp only [← coeffA59]
      abel
    rw [hy']
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨v, rfl⟩)))
  refine ⟨f₀, hf₀, h, s, hSm20, le_trans hpowA ?_⟩
  gcongr ?_*_ ⊔ _
end Arithmetic.WittVan
end
end

/- P.M37136 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
variable {σ φ K:Type} [Field K] {w:σ → ℕ} {u:φ → ℕ}
/-- 选取j使m=m₁+m₂ -/
private lemma coeffEqAdd3 {c d:Polynomial (MvPolynomial σ K)} {i:ℕ} {m:σ →₀ ℕ}
    (hm:m ∈ ((c*d).coeff i).support) :
    ∃ j k, ∃ m₁ ∈ (c.coeff j).support, ∃ m₂ ∈ (d.coeff k).support, m = m₁+m₂ := by
  classical
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  exact ⟨x.1, x.2, m₁, hm₁, m₂, hm₂, rfl⟩
/-- 化简得CoeffSupp3 w u (F+F') y -/
private lemma coeffUnion {F F':MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y:ℕ}
    (hF:CoeffSupp3 w u F y) (hF':CoeffSupp3 w u F' y):CoeffSupp3 w u (F+F') y := by
  classical
  intro β i m hm
  have haddAux:((F+F').coeff β).coeff i = (F.coeff β).coeff i+(F'.coeff β).coeff i := by simp
  rw [haddAux] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
  exacts [hF β i m hm, hF' β i m hm]
/-- 改写得CoeffSupp3 w u (-F) y -/
private lemma coeffNegPoly {F:MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y:ℕ}
    (hF:CoeffSupp3 w u F y):CoeffSupp3 w u (-F) y := by
  intro β i m hm
  rw [coeff_neg, Polynomial.coeff_neg, support_neg] at hm
  exact hF β i m hm
/-- 用h推出CoeffSupp3 -/
private lemma monomial7 {β:φ →₀ ℕ} {c:Polynomial (MvPolynomial σ K)} {y:ℕ}
    (hc: ∀ i, ∀ m ∈ (c.coeff i).support, weight w m+weight u β ≤ y) :
    CoeffSupp3 w u (monomial β c) y := by
  classical
  intro γ i m hm
  rw [coeff_monomial] at hm
  split_ifs at hm with h
  · exact h ▸ hc i m hm
  · simp at hm
/-- 要求存在R满足各项条件 -/
private def SuppIdeal (w:σ → ℕ) (u a:φ → ℕ) (G:φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (y:ℕ) (F:MvPolynomial φ (Polynomial (MvPolynomial σ K))):Prop :=
  ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F-R ∈ Ideal.span (Set.range G) ∧ CoeffSupp3 w u R y
variable {a:φ → ℕ} {G:φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y:ℕ}
/-- 化简得SuppIdeal w u a G y 0 -/
private lemma ar242:SuppIdeal w u a G y 0 :=
  ⟨0, by simp, by simp, fun β i m hm => by simp at hm⟩
/-- 改写得SuppIdeal w u a G y (F+F') -/
private lemma SuppIdeal.add {F F':MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF:SuppIdeal w u a G y F) (hF':SuppIdeal w u a G y F'):SuppIdeal w u a G y (F+F') := by
  classical
  obtain ⟨R, hR, hSubMemIdeal, natAdd5⟩ := hF
  obtain ⟨R', hR', hIsIntEqBy17, hToExtEqBy_2⟩ := hF'
  refine ⟨R+R', fun β hβ => ?_, ?_, coeffUnion natAdd5 hToExtEqBy_2⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hβ | hβ
    exacts [hR β hβ, hR' β hβ]
  · erw [add_sub_add_comm F F' R R']
    exact add_mem hSubMemIdeal hIsIntEqBy17
/-- 将monomial化为差 -/
private theorem monomialSplit {B ι:Type} [CommRing B] (G:MvPolynomial ι B) (v:ι) (a:ℕ)
    (c:B) (β:ι →₀ ℕ) :
    monomial (β + Finsupp.single v a) c = monomial β c*G -
      ∑ γ ∈ (G-X v^a).support, monomial (β+γ) (c*(G-X v^a).coeff γ) := by
  simp_rw [← monomial_mul_monomial, ← Finset.mul_sum, ← as_sum]
  rw [mul_sub, X_pow_eq_monomial, monomial_mul_monomial, mul_one, sub_sub_cancel]
/-- 改写证差属于I -/
private theorem idealNeg {B:Type} [CommRing B] (I:Ideal B) (x y:B) (h:x-y ∈ I) :
    -x - -y ∈ I := by rw [neg_sub_neg, ← neg_sub]; exact I.neg_mem h
/-- 改写得SuppIdeal w u a G y (-F) -/
private lemma SuppIdeal.exAlgClos {F:MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF:SuppIdeal w u a G y F):SuppIdeal w u a G y (-F) := by
  obtain ⟨R, hR, hSubMemIdeal, natAdd5⟩ := hF
  refine ⟨-R, fun β hβ => hR β (by rwa [support_neg] at hβ), ?_, coeffNegPoly natAdd5⟩
  exact idealNeg (Ideal.span (Set.range G)) F R hSubMemIdeal

/-- 改写得SuppIdeal w u a G y F -/
private lemma SuppIdeal.hFCancel {F F':MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF':SuppIdeal w u a G y F') (h:F-F' ∈ Ideal.span (Set.range G)):SuppIdeal w u a G y F := by
  obtain ⟨R, hR, hSubMemIdeal, natAdd5⟩ := hF'
  refine ⟨R, hR, ?_, natAdd5⟩
  rw [← sub_add_sub_cancel F F' R]
  exact add_mem h hSubMemIdeal
/-- 求和保持SuppIdeal -/
private lemma sumMem53 {ι:Type} (s:Finset ι) (F:ι → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (hF: ∀ i ∈ s, SuppIdeal w u a G y (F i)):SuppIdeal w u a G y (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => SuppIdeal.add) ar242 hF
set_option maxHeartbeats 700000 in
/-- 构造SuppIdeal所需见证 -/
private lemma polyMvP49 {g:ℕ} (hG:SuppWtH u a g G) (hFAux: ∀ v, CoeffSupp3 w u (G v) g)
    (n:ℕ): ∀ (β:φ →₀ ℕ) (c:Polynomial (MvPolynomial σ K)), weight u β = n →
      (∀ i, ∀ m ∈ (c.coeff i).support, weight w m+weight u β ≤ y) → SuppIdeal w u a G y (monomial β c) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β c hPowBd87 hc
  by_cases prodMulDistribHprod: ∀ v, β v < a v
  · refine ⟨monomial β c, fun γ hγ => ?_, by simp, monomial7 hc⟩
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact prodMulDistribHprod
  push Not at prodMulDistribHprod
  obtain ⟨v, hvAux⟩ := prodMulDistribHprod
  obtain ⟨hav, hlowAux⟩ := hG.2 v
  set β' := β-Finsupp.single v (a v)
  have hβ:β = β'+Finsupp.single v (a v) := (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hvAux)).symm
  have hVal13:weight u β = weight u β'+g := by
    rw [hβ, map_add, weight_single, smul_eq_mul, hav]
  set H := G v-X v^a v
  have hsplit:monomial β c = monomial β' c*G v - ∑ γ ∈ H.support, monomial (β'+γ) (c*H.coeff γ) := by
    rw [hβ]
    exact monomialSplit (G v) v (a v) c β'




  have hsum:SuppIdeal w u a G y (∑ γ ∈ H.support, monomial (β'+γ) (c*H.coeff γ)) := by
    refine sumMem53 _ _ fun γ hγ => ?_
    have hCardLeG_3 := hlowAux γ hγ
    have hNeA:Finsupp.single v (a v) ≠ γ := by
      rintro rfl
      rw [weight_single, smul_eq_mul, hav] at hCardLeG_3
      exact lt_irrefl _ hCardLeG_3
    have hCoeff16:H.coeff γ = (G v).coeff γ := by
      simp [H, coeff_X_pow, hNeA]
    refine ih _ ?_ _ _ rfl fun i m hm => ?_
    · rw [← hPowBd87, map_add, hVal13]
      omega
    obtain ⟨j, k, m₁, hm₁, m₂, hm₂, rfl⟩ := coeffEqAdd3 hm
    have h₁ := hc j m₁ hm₁
    have h₂ := hFAux v γ k m₂ (hCoeff16 ▸ hm₂)
    rw [map_add, map_add]
    omega
  rw [hsplit]
  refine hsum.exAlgClos.hFCancel ?_
  rw [sub_neg_eq_add, sub_add_cancel]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
/-- 选取R控制β v -/
theorem asSumMem:MvPPoly4 := by
  intro σ φ K _ _ w u a g y G F hG hFAux hF
  classical
  rw [as_sum F]
  exact sumMem53 _ _ fun β _ => polyMvP49 hG hFAux _ β _ rfl fun i m hm => hF β i m hm
end Arithmetic.WittVan
end
end

/- P.M78334 -/
section
open Matrix
open scoped NNReal
noncomputable section
namespace APF.FlatR.PreBlock
/-- MatCols含v及p -/
structure MatCols (C R:Type) where
  v:C → ℚ
  p:Matrix R C ℚ
variable {C R:Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R]
/-- 要求MatDistrib含col及row -/
structure MatCols.MatDistrib (τ τ':MatCols C R) (f:Matrix C C ℚ) (g:Matrix R R ℚ):Prop where
  col: ∀ c' c, f c' c ≠ 0 → c ≤ c'
  row: ∀ r' r, g r' r ≠ 0 → r ≤ r'
  out:τ'.v ᵥ* f = τ.v
  con:τ'.p*f = g*τ.p
/-- 高斯模型中有c≤c' -/
theorem cBd19 {s t:Matrix C C ℚ} (hs: ∀ c' c, s c' c ≠ 0 → c ≤ c') (ht: ∀ c' c, t c' c ≠ 0 → c ≤ c')
    (c' c:C) (h:(s*t) c' c ≠ 0):c ≤ c' := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ht _ _ (right_ne_zero_of_mul hx)).trans (hs _ _ (left_ne_zero_of_mul hx))
omit [Fintype C] in
/-- 化简得c≤c' -/
theorem cBd11 [DecidableEq C] (c' c:C) (h:(1:Matrix C C ℚ) c' c ≠ 0):c ≤ c' := by
  obtain rfl:c' = c := by simpa [Matrix.one_apply] using h
  exact le_rfl
/-- 化简得∃f g,τ.MatDistrib τ f g -/
theorem MatCols.exCOne (τ:MatCols C R): ∃ f g, τ.MatDistrib τ f g := by
  classical
  exact ⟨1, 1, cBd11, cBd11, vecMul_one _, by simp⟩
/-- 推出∃f g,τ.MatDistrib τ'' f g -/
theorem MatCols.exCCol (τ τ' τ'':MatCols C R) (h: ∃ f g, τ.MatDistrib τ' f g) (h': ∃ f g, τ'.MatDistrib τ'' f g) :
    ∃ f g, τ.MatDistrib τ'' f g := by
  obtain ⟨f, g, h⟩ := h
  obtain ⟨f', g', h'⟩ := h'
  refine ⟨f'*f, g'*g, cBd19 h'.col h.col, cBd19 h'.row h.row, ?_, ?_⟩
  · rw [← vecMul_vecMul, h'.out, h.out]
  · rw [← Matrix.mul_assoc, h'.con, Matrix.mul_assoc, h.con, Matrix.mul_assoc]
/-- 为MatCols C R给出Preorder -/
instance:Preorder (MatCols C R) where
  le τ τ' := ∃ f g, τ.MatDistrib τ' f g
  le_refl := MatCols.exCOne
  le_trans := MatCols.exCCol
/-- 选取f满足τ.MatDistrib -/
theorem MatCols.exDiagonalNotNot (τ:MatCols C R): ∃ f g, τ.MatDistrib ⟨fun _ => 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, fun c' c h => ?_, by simp, ?_, by simp⟩
  · exact (of_not_not fun e => h (diagonal_apply_ne _ e):c' = c).ge
  · ext c
    simp [vecMul_diagonal]
/-- 为MatCols C R给出OrderTop -/
instance:OrderTop (MatCols C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := MatCols.exDiagonalNotNot
variable (r:PreTag C R) {ι ι' κ κ' μ:Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
open Classical in
/-- 构造矩阵intSubr -/
def intSubr (τ:ι → MatCols C R):Matrix (ι × R) (ι × C) ℚ :=
  of fun x y => if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
/-- 用积定义matAckMem -/
def matAckMem (τ:ι → MatCols C R) (t:Matrix κ ι ℚ):Matrix (κ × R) (ι × C) ℚ :=
  of fun x y => t x.1 y.1*(τ y.1).v y.2
/-- 由r.N构造algMap -/
def algMap (τ:ι → MatCols C R):ℝ≥0 := r.N Prod.snd Prod.snd (intSubr τ)
/-- 由r.N构造smMem2 -/
def smMem2 (τ:ι → MatCols C R) (t:Matrix κ ι ℚ):ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (intSubr τ) (matAckMem τ t))
/-- 推出algMap r τ≤smMem2 r τ t -/
theorem smMemBd (τ:ι → MatCols C R) (t:Matrix κ ι ℚ):algMap r τ ≤ smMem2 r τ t := elimBd9 r _ _ _ _ _
/-- 用algMap r τ控制smMem2 -/
theorem smMemBd3 (τ:ι → MatCols C R):smMem2 r τ (0:Matrix κ ι ℚ) ≤ algMap r τ := by
  classical
  refine mulLeMax r (fromRows 1 0) 1 ?_ ?_ ?_
  · rintro (k | k) l h
    · obtain rfl:k = l := by simpa [Matrix.one_apply] using h
      exact le_rfl
    · simp at h
  · intro i j h
    obtain rfl:i = j := by simpa [Matrix.one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
    ext (k | k) l <;> simp [matAckMem]
/-- 比较smMem2在s*t和t处 -/
theorem smMemBd4 (τ:ι → MatCols C R) (s:Matrix μ κ ℚ) (t:Matrix κ ι ℚ):smMem2 r τ (s*t) ≤ smMem2 r τ t := by
  classical
  refine mulLeMax r (fromBlocks 1 0 0 (of fun x y => if x.2 = y.2 then s x.1 y.1 else 0)) 1 ?_ ?_ ?_
  · rintro (k | k) (l | l) h
    · obtain rfl:k = l := by simpa [Matrix.one_apply] using h
      exact le_rfl
    · simp at h
    · simp at h
    · exact (of_not_not fun e => h (by simp [e]):k.2 = l.2).ge
  · intro i j h
    obtain rfl:i = j := by simpa [Matrix.one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero,
      zero_add]
    congr 1
    ext k l
    simp [matAckMem, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]
/-- 反证估计和的上界 -/
theorem smMemBd2 (σ:κ → MatCols C R) (τ:ι → MatCols C R) (s:Matrix μ κ ℚ) (t:Matrix κ ι ℚ)
    (h: ∀ k i, t k i ≠ 0 → τ i ≤ σ k):smMem2 r τ (s*t)+algMap r σ ≤ algMap r τ+smMem2 r σ s := by
  classical
  have h': ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).MatDistrib (σ k) f g := fun k i => by
    by_cases e:t k i = 0
    · exact ⟨0, 0, fun e' => absurd e e'⟩
    · obtain ⟨f, g, hfg⟩ := h k i e
      exact ⟨f, g, fun _ => hfg⟩
  choose f g hfg using h'
  have hout:matAckMem σ s*(of fun (x:κ × C) (y:ι × C) => t x.1 y.1*f x.1 y.1 x.2 y.2) = matAckMem τ (s*t) := by
    ext ⟨m, b⟩ ⟨i, c⟩
    simp only [matAckMem, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases e:t k i = 0
    · simp [e]
    · rw [← (hfg k i e).out, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  unfold smMem2 algMap
  rw [← hout]
  refine elimBd5 r _ _ _ (of fun x y => t x.1 y.1*g x.1 y.1 x.2 y.2) ?_ ?_ ?_
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).col _ _ (right_ne_zero_of_mul e)
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).row _ _ (right_ne_zero_of_mul e)
  · ext ⟨k, b⟩ ⟨i, c⟩
    by_cases e:t k i = 0
    · simp [intSubr, Matrix.mul_apply, Fintype.sum_prod_type, e]
    · have := congrFun (congrFun (hfg k i e).con b) c
      simp only [Matrix.mul_apply] at this
      simp [intSubr, Matrix.mul_apply, Fintype.sum_prod_type, mul_left_comm _ (t k i), mul_assoc,
        ← Finset.mul_sum, this]
omit [Preorder C] [Preorder R] [Fintype C] [Fintype R] [Fintype ι] [Fintype ι'] in
/-- 分类，把intSubr化为fromBlocks -/
theorem elimEqBlocks (τ:ι → MatCols C R) (τ':ι' → MatCols C R) (x:(ι ⊕ ι') × R) (y:(ι ⊕ ι') × C) :
    intSubr (Sum.elim τ τ') x y =
      fromBlocks (intSubr τ) 0 0 (intSubr τ') (Equiv.sumProdDistrib _ _ _ x) (Equiv.sumProdDistrib _ _ _ y) := by
  obtain ⟨k | k, b⟩ := x <;> obtain ⟨i | i, c⟩ := y
  · by_cases h:k = i <;> simp [intSubr, h]
  · simp [intSubr]
  · simp [intSubr]
  · by_cases h:k = i <;> simp [intSubr, h]
/-- 按定义，将algMap化为和 -/
theorem elimEqAdd5 (τ:ι → MatCols C R) (τ':ι' → MatCols C R):algMap r (Sum.elim τ τ') = algMap r τ+algMap r τ' := by
  refine Eq.trans ?_ (r.block _ _ _ _ _ _ 0).1
  refine leHsEq r (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · exact elimEqBlocks τ τ'
/-- 按定义，把smMem2化为r.N -/
theorem smMemEqElim (τ:ι → MatCols C R) (τ':ι' → MatCols C R) (t:Matrix κ ι ℚ) (t':Matrix κ' ι' ℚ)
    (w:Matrix κ ι' ℚ):smMem2 r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd)) (Sum.elim Prod.snd Prod.snd)
        (fromBlocks (fromRows (intSubr τ) (matAckMem τ t)) (fromRows 0 (matAckMem τ' w)) 0 (fromRows (intSubr τ') (matAckMem τ' t'))) := by
  refine leHsEq r (((Equiv.sumProdDistrib _ _ _).sumCongr (Equiv.sumProdDistrib _ _ _)).trans
    (Equiv.sumSumSumComm _ _ _ _)) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) ⟨i | i, c⟩ <;> simp [elimEqBlocks, matAckMem]
/-- 验证和满足smMem2 -/
theorem smMem3 (τ:ι → MatCols C R) (τ':ι' → MatCols C R) (t:Matrix κ ι ℚ) (t':Matrix κ' ι' ℚ)
    (w:Matrix κ ι' ℚ):smMem2 r (Sum.elim τ τ') (fromBlocks t 0 0 t') = smMem2 r τ t+smMem2 r τ' t' ∧
      smMem2 r τ t+smMem2 r τ' t' ≤ smMem2 r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  have h0:(fromRows 0 (matAckMem τ' (0:Matrix κ ι' ℚ)):Matrix (ι × R ⊕ κ × R) (ι' × C) ℚ) = 0 := by
    ext (k | k) l <;> simp [matAckMem]
  rw [smMemEqElim, smMemEqElim, h0]
  exact r.block _ _ _ _ _ _ _
/-- 用差定义lengthA -/
def lengthA (τ:ι → MatCols C R) (t:Matrix κ ι ℚ):ℝ≥0 := smMem2 r τ t-algMap r τ
/-- 将lengthA化为差 -/
theorem smMemE (τ:ι → MatCols C R) (t:Matrix κ ι ℚ):(lengthA r τ t:ℝ) = smMem2 r τ t-algMap r τ :=
  NNReal.coe_sub (smMemBd r τ t)
/-- 高斯模型中lengthA为零 -/
theorem matEqZero126 (τ:ι → MatCols C R):lengthA r τ (0:Matrix κ ι ℚ) = 0 := tsub_eq_zero_of_le (smMemBd3 r τ)
/-- 构造lengthA所需见证 -/
theorem mulEqM (σ:κ → MatCols C R) (τ:ι → MatCols C R) (s:Matrix μ κ ℚ) (t:Matrix κ ι ℚ)
    (h: ∀ k i, t k i ≠ 0 → τ i ≤ σ k):lengthA r τ (s*t) ≤ lengthA r σ s ∧ lengthA r τ (s*t) ≤ lengthA r τ t := by
  refine ⟨?_, tsub_le_tsub_right (smMemBd4 r τ s t) _⟩
  have := NNReal.coe_le_coe.2 (smMemBd2 r σ τ s t h)
  rw [← NNReal.coe_le_coe, smMemE, smMemE]
  push_cast at this
  linarith
/-- 验证和满足lengthA -/
theorem elim71 (τ:ι → MatCols C R) (τ':ι' → MatCols C R) (t:Matrix κ ι ℚ) (t':Matrix κ' ι' ℚ)
    (w:Matrix κ ι' ℚ):lengthA r (Sum.elim τ τ') (fromBlocks t 0 0 t') = lengthA r τ t+lengthA r τ' t' ∧
      lengthA r τ t+lengthA r τ' t' ≤ lengthA r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  obtain ⟨h₁, h₂⟩ := smMem3 r τ τ' t t' w
  have h₃ := NNReal.coe_le_coe.2 h₂
  rw [← NNReal.coe_inj, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, smMemE, elimEqAdd5, h₁] at h₃ ⊢
  constructor <;> linarith
/-- 由t和τ构造rankElim -/
def rankElim:PreMatLam ℚ (MatCols C R) where
  rk _ τ t := lengthA r τ t
  eRkIffIsAlgebraic _ τ := matEqZero126 r τ
  rankBd3L _ σ τ s t _ h := mulEqM r σ τ s t h
  hMap_53 _ _ τ τ' t t' w _ _ _ := elim71 r τ τ' t t' w
end APF.FlatR.PreBlock
end
end

/- P.M13886 -/
section
open Matrix
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.PreBlock
variable {C R:Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R] (r:PreTag C R)
  {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
open Classical in
/-- 组合MatCols数据得到mvP507 -/
def mvP507 (R:Type) (a:C):MatCols C R := ⟨fun c => if c = a then 1 else 0, 0⟩
open Classical in
/-- 组合MatCols数据得到mvP107 -/
def mvP107 (C:Type) (b:R):MatCols C R := ⟨fun _ => 1, of fun k _ => if k = b then 1 else 0⟩
/-- 用外延性证mvP507单调 -/
theorem monotone42:Monotone (mvP507 R:C → MatCols C R) := by
  classical
  intro a a' h
  refine ⟨single a' a 1, 0, fun c' c e => ?_, by simp, ?_, by simp [mvP507]⟩
  · obtain ⟨rfl, rfl⟩:a' = c' ∧ a = c := by simpa [Matrix.single_apply] using e
    exact h
  · ext c
    by_cases e:a = c <;> simp [mvP507, vecMul, dotProduct, Matrix.single_apply, e, eq_comm (a := c)]
/-- 用外延性证mvP107单调 -/
theorem monotoneMvP9:Monotone (mvP107 C:R → MatCols C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, cBd11, fun k' k e => ?_, vecMul_one _, ?_⟩
  · obtain ⟨rfl, rfl⟩:b' = k' ∧ b = k := by simpa [Matrix.single_apply] using e
    exact h
  · ext k c
    by_cases e:k = b' <;> simp [mvP107, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply, e, eq_comm]
/-- 化简得algMap r (mvP507 R∘a)=0 -/
theorem mvPEqZero49 (a:ι → C):algMap r (mvP507 R ∘ a) = 0 := by
  have:intSubr (mvP507 R ∘ a) = 0 := by
    ext x y
    simp [intSubr, mvP507]
  rw [algMap, this, r.zero]
section split
variable [DecidableEq ι] [DecidableEq κ] (a:ι → C) (b:κ → R) (t:Matrix κ ι ℚ)
/-- 由fromRows构造valLtOne7 -/
def valLtOne7:Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (intSubr (Sum.elim (mvP507 R ∘ a) (mvP107 C ∘ b))) (matAckMem (Sum.elim (mvP507 R ∘ a) (mvP107 C ∘ b)) (fromCols t 1))
/-- 由fromBlocks构造mat15 -/
def mat15:Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (intSubr (mvP107 C ∘ b)) (matAckMem (mvP107 C ∘ b) 1))
/-- 用外延性比较r.N的取值 -/
theorem elimBd14:r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (valLtOne7 a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (mat15 (C := C) b t) := by
  classical
  refine mulLeMax r
    (of fun x y => match x, y with
      | .inl (.inr k, s), .inl k' => if k = k' ∧ s = b k then -1 else 0
      | .inl (.inr k, s), .inr (.inr z) => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr z, .inr (.inr z') => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl i', c) => if i = i' ∧ c = a i then 1 else 0
      | .inr (k, c'), (.inl i, c) => if c' = c ∧ c = a i then t k i else 0
      | .inr z, (.inr k, c) => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨i | k, s⟩ | z) (k' | z' | z') h <;> simp at h ⊢
    · simp [h.1 ▸ h.2]
    · simp [h.1]
    · simp [h]
  · rintro (i | ⟨k, c'⟩) ⟨i' | k', c⟩ h <;> simp at h ⊢
    · exact h.2.le
    · exact h.1.ge
    · exact h.2.ge
  · ext (⟨i | k, s⟩ | ⟨k, s⟩) ⟨i' | k', c⟩ <;>
      simp [valLtOne7, mat15, Matrix.mul_apply, intSubr, matAckMem, mvP507, mvP107, Fintype.sum_prod_type, Matrix.one_apply, ite_and] <;>
      grind
/-- 用外延性比较r.N的取值 -/
theorem elimMat5:r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (mat15 (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (valLtOne7 a b t) := by
  classical
  refine mulLeMax r
    (of fun x y => match x, y with
      | .inl k, .inl z => if z = (.inr k, b k) then -1 else 0
      | .inl k, .inr z => if z = (k, b k) then 1 else 0
      | .inr (.inl (k, s)), .inr z => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr (.inr z), .inr z' => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl i, c), .inl i' => if i = i' ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr k, c), .inr z => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, s⟩ | z) (z' | z') h <;> simp at h ⊢
    · simp [h]
    · simp [h]
    · simp [h.1]
    · simp [h]
  · rintro ⟨i | k, c⟩ (i' | z) h <;> simp at h ⊢
    · simp [h.2, h.1]
    · exact h.1.ge
    · simp [h]
  · ext (k | ⟨k, s⟩ | ⟨k, s⟩) (i' | ⟨k', c⟩) <;>
      simp [valLtOne7, mat15, Matrix.mul_apply, intSubr, matAckMem, mvP507, mvP107, Fintype.sum_prod_type, Matrix.one_apply, ite_and]
    grind
/-- 双向比较，将lengthA化为和 -/
theorem elimEqMvP2:lengthA r (Sum.elim (mvP507 R ∘ a) (mvP107 C ∘ b)) (fromCols t 1) =
    r.N b a t+lengthA r (mvP107 C ∘ b) (1:Matrix κ κ ℚ) := by
  have h:smMem2 r (Sum.elim (mvP507 R ∘ a) (mvP107 C ∘ b)) (fromCols t 1) =
      r.N b a t+smMem2 r (mvP107 C ∘ b) (1:Matrix κ κ ℚ) :=
    (le_antisymm (elimBd14 r a b t) (elimMat5 r a b t)).trans (r.block _ _ _ _ _ _ 0).1
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_add, smMemE, h, elimEqAdd5, mvPEqZero49, zero_add]
  ring
end split
/-- 化简证MonTag r非空 -/
theorem hcolsMat2:Nonempty (MonTag r) := by
  classical
  obtain ⟨M, U, hU, -, hlg⟩ := (rankElim r).surjEqRel
  have hcols: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (τ:ι → MatCols C R) (t:Matrix κ ι ℚ),
      FMS.rank (M := M) (detNeZero2 t (U ∘ τ)) = lengthA r τ t := fun τ t => by
    rw [detNeZero2, Finset.sup_univ_eq_iSup]
    exact hlg τ t
  refine ⟨⟨M.toCMS, U ∘ mvP507 R, U ∘ mvP107 C, hU.comp monotone42, hU.comp monotoneMvP9, fun a b p q => ?_⟩⟩
  rw [← Matrix.one_mul p, ← comapSmEqMul, ← mat65, ← M.rel_map, mul217, Matrix.one_mul,
    ← ENNReal.toReal_eq_toReal_iff' (FMS.relNe _ _) ENNReal.coe_ne_top, FMS.relEqSub le_sup_right,
    ← mat68, Function.comp_assoc, Function.comp_assoc, ← Sum.comp_elim, hcols, hcols, elimEqMvP2]
  simp
end APF.FlatR.PreBlock
end
end

/- P.M78772 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.IciSpace
/-- 按条件分段定义expBd -/
def expBd (c b x:ℝ):ℝ≥0∞ := if b ≤ x then ENNReal.ofReal (Real.exp c) else 0
/-- 将expBd (φ b) b x代入B.sup -/
def ofapplyA (φ:ℝ → ℝ) (B:Finset ℝ) (x:ℝ):ℝ≥0∞ := B.sup fun b => expBd (φ b) b x
section ofapplyA
variable {φ:ℝ → ℝ}
/-- 高斯模型中expBd c b可测 -/
theorem msExpBd (c b:ℝ):Measurable (expBd c b) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const
/-- 按定义，把积分化为积 -/
theorem expEqReal (μ:Measure ℝ) (c b:ℝ) :
    ∫⁻ x, expBd c b x ∂μ = ENNReal.ofReal (Real.exp c)*μ (Ici b) := by
  rw [← lintegral_indicator_const measurableSet_Ici]
  rfl
/-- 将ofapplyA化为并 -/
theorem ofApplyEqBd (b:ℝ) (B:Finset ℝ) (x:ℝ):ofapplyA φ (insert b B) x = expBd (φ b) b x ⊔ ofapplyA φ B x :=
  Finset.sup_insert
/-- 对B归纳证ofapplyA可测 -/
theorem msOfApply (B:Finset ℝ):Measurable (ofapplyA φ B) := by
  induction B using Finset.induction_on with
  | empty => exact measurable_const
  | insert b B _ ih => exact funext (ofApplyEqBd b B) ▸ (msExpBd _ _).sup ih
/-- 分类时用指数控制ofapplyA -/
theorem ofApplyLeReal (hφ:Monotone φ) (B:Finset ℝ) (x:ℝ):ofapplyA φ B x ≤ ENNReal.ofReal (Real.exp (φ x)) :=
  Finset.sup_le fun b _ => by
    unfold expBd
    split_ifs with hb
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb))
    · exact zero_le
/-- 分类，将交写作expBd值 -/
theorem expBdE2 (hφ:Monotone φ) {B:Finset ℝ} {b b':ℝ} (hb':b' ∈ B) (last: ∀ c ∈ B, c ≤ b')
    (hb:b' ≤ b) (x:ℝ):expBd (φ b) b x ⊓ ofapplyA φ B x = expBd (φ b') b x := by
  by_cases hx:b ≤ x
  · have top:ofapplyA φ B x = ENNReal.ofReal (Real.exp (φ b')) := by
      refine le_antisymm (Finset.sup_le fun c hc => ?_) (Finset.le_sup_of_le hb' (ite_eq_left (hb.trans hx)).ge)
      rw [expBd, ite_eq_left (((last c hc).trans hb).trans hx)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ (last c hc)))
    rw [top, expBd, expBd, ite_eq_left hx, ite_eq_left hx,
      inf_eq_right.2 (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb)))]
  · simp [expBd, hx]
/-- 由单调性核对ofReal条件 -/
theorem eNNRealLeOfApply (hφ:Continuous φ) (μ:Measure ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ ≤ ⨆ t:Finset ℚ, ∫⁻ x, ofapplyA φ (t.image (↑)) x ∂μ := by
  have mono:Monotone fun t:Finset ℚ => ofapplyA φ (t.image (↑)) :=
    fun _ _ hst _ => Finset.sup_mono (Finset.image_subset_image hst)
  rw [← lintegral_iSup_directed_of_measurable (fun _ => msOfApply _) mono.directed_le]
  refine lintegral_mono fun x => ?_
  obtain ⟨u, -, lt, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
  have cont:Continuous fun y => ENNReal.ofReal (Real.exp (φ y)) := ENNReal.continuous_ofReal.comp (by fun_prop)
  refine le_of_tendsto' ((cont.tendsto x).comp lim) fun n => le_iSup_of_le {u n} ?_
  simp [ofapplyA, expBd, (lt n).le]
end ofapplyA
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r:CardMono E E}
/-- 用并定义extendGt2 -/
def extendGt2 (ρ:MonTag r) (e:E) (φ:ℝ → ℝ) (B:Finset ℝ):ρ.Sub Unit :=
  (B.sup fun b => ρ.zRange e b ⟨0, φ b⟩) ⊔ ρ.K ⟨0, 0⟩
/-- 将extendGt2化为并 -/
theorem extendGtE (ρ:MonTag r) (e:E) (φ:ℝ → ℝ) (b:ℝ) (B:Finset ℝ) :
    extendGt2 ρ e φ (insert b B) = ρ.zRange e b ⟨0, φ b⟩ ⊔ extendGt2 ρ e φ B := by
  rw [extendGt2, Finset.sup_insert, sup_assoc, extendGt2]
/-- 用extendGt2控制ρ.K -/
theorem extendGtBd (ρ:MonTag r) (e:E) (φ:ℝ → ℝ) (B:Finset ℝ):ρ.K ⟨0, 0⟩ ≤ extendGt2 ρ e φ B := le_sup_right
/-- 用extendGt2控制ρ.zRange -/
theorem extendGtBd2 (ρ:MonTag r) (e:E) (φ:ℝ → ℝ) {b:ℝ} {B:Finset ℝ} (hb:b ∈ B) :
    ρ.zRange e b ⟨0, φ b⟩ ≤ extendGt2 ρ e φ B :=
  le_sup_of_le_left (Finset.le_sup (f := fun b => ρ.zRange e b ⟨0, φ b⟩) hb)
variable (h:TagIcc r) {ρ:MonTag r} (W:AMAlg ρ) {φ:ℝ → ℝ}
include h
/-- 将ρ.M.rel展开为积分 -/
theorem relEqBd (e:E) (b c:ℝ) :
    ρ.M.rel (ρ.zRange e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) = ∫⁻ x, expBd c b x ∂(exLogCard h W e).rankMes := by
  rw [expEqReal, h.relEqReal17, ← eNNRealEqRel h, ← real3 h W, ofReal_measureReal]
/-- 将交写作ρ.zRange值 -/
theorem extendGtE2 (hφ:Monotone φ) (e:E) {B:Finset ℝ} {b b':ℝ} (hb':b' ∈ B) (last: ∀ c ∈ B, c ≤ b')
    (hb:b' ≤ b):ρ.zRange e b ⟨0, φ b⟩ ⊓ extendGt2 ρ e φ B = ρ.zRange e b ⟨0, φ b'⟩ := by
  refine le_antisymm (le_trans (inf_le_inf_left _ ?_) (h.isGLBIdMatLe ρ e b _ ⟨0, φ b'⟩))
    (le_inf (univLe ρ e (hφ hb) le_rfl) ((univLe ρ e le_rfl hb).trans (extendGtBd2 ρ e φ hb')))
  refine sup_le (Finset.sup_le fun c hc => (univLe ρ e (hφ (last c hc)) le_rfl).trans ?_) le_sup_right
  exact leRflLe ρ e c _
/-- 将ρ.M.rel展开为积分 -/
theorem relEqApply (hφ:Monotone φ) (e:E) (B:Finset ℝ) :
    ρ.M.rel (extendGt2 ρ e φ B) (ρ.K ⟨0, 0⟩) = ∫⁻ x, ofapplyA φ B x ∂(exLogCard h W e).rankMes := by
  induction B using Finset.induction_on_max with
  | empty => simp [extendGt2, ofapplyA, ρ.M.relEqZero2]
  | insert b B hB ih =>
    rcases B.eq_empty_or_nonempty with rfl | ne
    · simp [extendGt2, ofapplyA, ρ.M.relE, relEqBd h W]
    have hb' := B.max'_mem ne
    have addBd58 := rel5 (leSupRightLe ρ e b ⟨0, φ b⟩) (extendGtBd ρ e φ B)
    rw [← extendGtE, extendGtE2 h hφ e hb' B.le_max' (hB _ hb').le, ih, relEqBd h W e b (φ b),
      ← lintegral_add_left (msExpBd _ _)] at addBd58
    refine (ENNReal.add_left_inj (relNe5 h ρ e b (φ (B.max' ne)))).1 (addBd58.trans ?_)
    rw [relEqBd h W, ← lintegral_add_left (msOfApply _)]
    refine lintegral_congr fun x => ?_
    rw [ofApplyEqBd, ← expBdE2 hφ hb' B.le_max' (hB _ hb').le, max_add_min]
/-- 将ρ.M.rel展开为积分 -/
theorem relEqReal34 (hφ:Monotone φ) (hφ':Continuous φ) (e:E) {T:ρ.Sub Unit} (hK:ρ.K ⟨0, 0⟩ ≤ T)
    (below: ∀ b, ρ.zRange e b ⟨0, φ b⟩ ≤ T) (span: ∀ ε > (0:ℝ≥0∞), ∃ B, ρ.M.rel T (extendGt2 ρ e φ B) ≤ ε) :
    ρ.M.rel T (ρ.K ⟨0, 0⟩) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂(exLogCard h W e).rankMes := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) ?_
  · obtain ⟨B, hB⟩ := span ε (by exact_mod_cast hε)
    refine (ρ.M.relBd2 T (extendGt2 ρ e φ B) _).trans ?_
    rw [add_comm, relEqApply h W hφ]
    exact add_le_add (lintegral_mono (ofApplyLeReal hφ B)) hB
  · refine (eNNRealLeOfApply hφ' _).trans (iSup_le fun t => ?_)
    rw [← relEqApply h W hφ]
    exact ρ.M.relBd3 (sup_le (Finset.sup_le fun b _ => below b) hK) _
/-- 把积分化为实数嵌入 -/
theorem eNNRealId5 (e:E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(exLogCard h W e).rankMes = ENNReal.ofReal (Real.exp (‖e‖ ^ 2/2)) := by
  have := relEqReal34 h W (φ := fun b => 0+b) (fun _ _ hb => by simpa using hb) (by fun_prop) e
    le_sup_right (fun b => addBd193 ρ e b 0) fun ε hε => by
      obtain ⟨B, hB⟩ := h.relBd32 ρ e 0 hε
      refine ⟨B, le_trans ?_ hB⟩
      simpa only [extendGt2, sup_assoc, sup_idem] using
        ρ.M.relLeReal (ρ.U ⟨e, 0⟩) (extendGt2 ρ e (fun b => 0+b) B) (ρ.K ⟨0, 0⟩)
  simpa only [relEqReal20 h, zero_add] using this.symm
/-- 选取b控制ρ.M.rel -/
theorem relBd65 (e:E) (c:ℝ) {ε:ℝ≥0∞} (hε:0 < ε) :
    ∃ b, ρ.M.rel (ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.zRange e b ⟨0, c⟩) ≤ ε := by
  have lim:Tendsto (fun b => ENNReal.ofReal (Real.exp c*(Real.exp (‖e‖ ^ 2/2)*Real.exp b))) atBot (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((Real.tendsto_exp_atBot.const_mul (Real.exp (‖e‖ ^ 2/2))).const_mul (Real.exp c))
  obtain ⟨b, hb⟩ := (lim.eventually (ge_mem_nhds hε)).exists
  refine ⟨b, le_trans ?_ hb⟩
  have add := ρ.M.rel_add (leSupRightLe ρ e b ⟨0, c⟩) (leRflLe ρ e b c)
  rw [relEqReal20 h, h.relEqReal17, ← eNNRealEqRel h, ← ENNReal.ofReal_mul (Real.exp_pos c).le] at add
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top add.symm,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (valNonneg100 ρ e b))]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left (subLeExp h ρ e b) (Real.exp_pos c).le
  simpa [mul_sub] using this
/-- 将ρ.M.rel展开为积分 -/
theorem relEqReal19 (ξ:E) (β β':ℝ):ρ.M.rel (ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩) (ρ.K ⟨0, 0⟩) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (max (x+β) β')) ∂(exLogCard h W ξ).rankMes := by
  rw [← ρ.M.relE]
  refine relEqReal34 h W (φ := fun x => max (x+β) β')
    (fun _ _ hb => max_le_max_right _ (by simpa using hb)) (by fun_prop) ξ le_sup_right (fun b => ?_) fun ε hε => ?_
  · rcases le_total (b+β) β' with hb | hb
    · rw [max_eq_right hb]
      exact (leRflLe ρ ξ b β').trans (sup_le_sup_right le_sup_right _)
    · rw [max_eq_left hb, add_comm]
      exact (addBd193 ρ ξ b β).trans (sup_le_sup_right le_sup_left _)
  obtain ⟨B, hB⟩ := h.relBd32 ρ ξ β (ENNReal.half_pos hε.ne')
  obtain ⟨b, hb⟩ := relBd65 h (ρ := ρ) ξ β' (ENNReal.half_pos hε.ne')
  refine ⟨insert b B, ?_⟩
  set φ:ℝ → ℝ := fun x => max (x+β) β'
  have h₁:ρ.M.rel (ρ.U ⟨ξ, β⟩) (extendGt2 ρ ξ φ (insert b B)) ≤ ε/2 := by
    refine (ρ.M.relBd _ (sup_le (Finset.sup_le fun c hc => ?_) (extendGtBd ρ ξ φ _))).trans hB
    exact (univLe ρ ξ ((add_comm β c).trans_le (le_max_left _ _)) le_rfl).trans
      (extendGtBd2 ρ ξ φ (Finset.mem_insert_of_mem hc))
  have h₂:ρ.M.rel (ρ.U ⟨0, β'⟩ ⊔ ρ.K ⟨0, 0⟩) (extendGt2 ρ ξ φ (insert b B)) ≤ ε/2 :=
    (ρ.M.relBd _ ((univLe ρ ξ (le_max_right _ _) le_rfl).trans
      (extendGtBd2 ρ ξ φ (Finset.mem_insert_self b B)))).trans hb
  rw [sup_assoc, ← ENNReal.add_halves ε]
  exact (relBd12 _ _ _).trans (add_le_add h₁ h₂)
end APF.FlatR.IciSpace
end
end

/- P.M71230 -/
section
open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.IciSpace
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r:CardMono E E}
  (h:TagIcc r) {ρ:MonTag r} (W:AMAlg ρ)
include h
/-- 由stepEqRead推得step75 -/
theorem step75 (e:E) {y:ℝ} (hy:0 < y) (b:ℝ) :
    (exLogCard h W (y • e)).step b = (exLogCard h W e).step (b/y) := by
  rw [stepEqRead, stepEqRead, ← pow32 ρ e hy, mul_div_cancel₀ b hy.ne']
/-- 把L2F.rankMeas化为映射 -/
theorem mes32 (ξ η:E) {s t:ℝ} (hs:0 < s) (ht:0 < t) :
    L2F.rankMeas (exLogCard h W (s • ξ)) (exLogCard h W (t • η)) =
      (L2F.rankMeas (exLogCard h W ξ) (exLogCard h W η)).map fun p => (s*p.1, t*p.2) :=
  L2F.mesE _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), step75 h W ξ hs,
      step75 h W η ht, ← L2F.jointIci]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, div_le_iff₀' hs, div_le_iff₀' ht]
/-- 用外延性证明mul688 -/
theorem mul688 (e:E) {y:ℝ} (hy:0 < y):(exLogCard h W (y • e)).rankMes = (exLogCard h W e).rankMes.map (y * ·) :=
  L2F.mesIciEq _ fun b => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, step75 h W e hy, ← L2F.rankstep]
    congr 1
    ext x
    simp [div_le_iff₀' hy]
/-- 用外延性，把rankMes化为差 -/
theorem tailNegRealGt (e:E):(exLogCard h W (-e)).rankMes = (exLogCard h W e).rankMes.map fun x => -x := by
  have tail_neg: ∀ c, ((exLogCard h W e).rankMes.map fun x => -x).real (Ici c) = (exLogCard h W e).rankMes.real (Iic (-c)) :=
    fun c => by
      rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
      congr 1
      ext x
      simp
  have lower: ∀ b, (exLogCard h W e).rankMes.real (Iio b) = 1-computableGtTail ρ e b := fun b => by
    rw [L2F.realEqStep2, subEqOne4 h, stepEqRead, read2]
  refine mesIciEq3 (fun c c' hc => ?_) fun c c' hc => ?_
  · have := addLeOne2 h ρ e (neg_lt_neg hc)
    rw [neg_neg] at this
    rw [real3, tail_neg]
    exact le_trans (by rw [lower]; linarith) (measureReal_mono Iio_subset_Iic_self)
  · have := oneLeAdd h ρ e (-c)
    rw [neg_neg] at this
    rw [real3, tail_neg]
    exact (measureReal_mono (Iic_subset_Iio.2 (neg_lt_neg hc))).trans (by rw [lower]; linarith)
/-- 把积分化为实数嵌入 -/
theorem eNNRealId13 (e:E) (t:ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂(exLogCard h W e).rankMes = ENNReal.ofReal (Real.exp ((t * ‖e‖)^2/2)) := by
  have pos: ∀ (e:E) {t:ℝ}, 0 < t → ∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂(exLogCard h W e).rankMes =
      ENNReal.ofReal (Real.exp ((t * ‖e‖)^2/2)) := fun e t ht => by
    have := eNNRealId5 h W (t • e)
    rwa [mul688 h W e ht, lintegral_map (by fun_prop) (by fun_prop), norm_smul, Real.norm_of_nonneg ht.le]
      at this
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := pos (-e) (neg_pos.2 ht)
    rw [tailNegRealGt, lintegral_map (by fun_prop) (by fun_prop)] at this
    simpa using this
  · simp
  · exact pos e ht
/-- 改写证Real.exp可积 -/
theorem intgGtExp (e:E) (t:ℝ):Integrable (fun x => Real.exp (t*x)) (exLogCard h W e).rankMes :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
    (by rw [eNNRealId13]; exact ENNReal.ofReal_ne_top)
/-- 把积分化为指数 -/
theorem exp145 (e:E) (t:ℝ) :
    ∫ x, Real.exp (t*x) ∂(exLogCard h W e).rankMes = Real.exp ((t * ‖e‖)^2/2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop),
    eNNRealId13, ENNReal.toReal_ofReal (Real.exp_pos _).le]
/-- 逐点，把rankMes化为映射 -/
theorem gsReal4 (e:E):(exLogCard h W e).rankMes = (gaussianReal 0 1).map (‖e‖ * ·) := by
  refine Measure.map_id.symm.trans (allSetEq measurable_id (by fun_prop) (intgGtExp h W e)
    (funext fun t => ?_))
  simp only [mgf, id, ← mul_assoc]
  rw [exp145, exp39]
/-- 改写得(exLogCard h W e).mom1=0 -/
theorem valEqZero766 (e:E):(exLogCard h W e).mom1 = 0 := by
  rw [L2F.mom1, gsReal4, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal,
    mul_zero]
/-- 将交写作W.read值 -/
theorem stepEqRead2 (ξ η:E) (a b:ℝ):(exLogCard h W ξ).step a ⊓ (exLogCard h W η).step b =
    W.read Unit (ρ.zRange ξ a ⟨0, 0⟩ ⊓ ρ.zRange η b ⟨0, 0⟩) :=
  (readE W (leSupRightLe ρ _ _ _) (leRflLe ρ _ _ _) (leSupRightLe ρ _ _ _) (leRflLe ρ _ _ _)).symm
/-- 由单调性，把rankMes化为和 -/
theorem addEqMes (ξ η:E) :
    (exLogCard h W (ξ+η)).rankMes = (L2F.rankMeas (exLogCard h W ξ) (exLogCard h W η)).map fun p => p.1+p.2 := by
  refine L2F.add180 (fun a b => ?_) (by simp [valEqZero766])
  rw [stepEqRead2, stepEqRead]
  exact (W.read Unit).mono (h.addBd163 ρ ξ η 0 a b)
/-- 把exp35化为指数 -/
theorem mesEqExp (ξ η:E) {s t:ℝ} (hs:0 < s) (ht:0 < t) :
    exp35 (L2F.rankMeas (exLogCard h W ξ) (exLogCard h W η)) s t = Real.exp (‖s • ξ+t • η‖ ^ 2/2) := by
  have := exp145 h W (s • ξ+t • η) 1
  rw [addEqMes, mes32 h W ξ η hs ht, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at this
  simpa only [one_mul, exp35] using this
/-- 改写验证IntgExp -/
theorem mesAux16 (ξ η:E):IntgExp (L2F.rankMeas (exLogCard h W ξ) (exLogCard h W η)) := by
  refine monoProp (fun s => ?_) fun t => ?_
  · have := intgGtExp h W ξ s
    rw [← L2F.mapMes _ (exLogCard h W η)] at this
    exact this.comp_measurable measurable_fst
  · have := intgGtExp h W η t
    rw [← L2F.mapsndMes (exLogCard h W ξ)] at this
    exact this.comp_measurable measurable_snd
/-- 将rankMeas值化为mes5 p q s -/
theorem mesId22 (ξ η:E) {p q s:ℝ} (hp:p^2 = ‖ξ‖ ^ 2) (hq:p*q = inner ℝ ξ η)
    (hs:q^2+s^2 = ‖η‖ ^ 2):L2F.rankMeas (exLogCard h W ξ) (exLogCard h W η) = mes5 p q s := by
  refine mesDualEq (mesAux16 h W ξ η) (mesAux9 p q s) fun a ha b hb => ?_
  rw [mesEqExp h W ξ η ha hb, exp24, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, ← hp, ← hq, ← hs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  congr 2
  ring
end APF.FlatR.IciSpace
end
end

/- P.M02363 -/
section
open Matrix Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.PreBlock
open SMS SMS.Sub
section prod
variable {I:Type} {M:I → SMS.{0} ℚ} {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
/-- 构造SubsmsSubmodules2 -/
def smsSubmodules2 (S: ∀ i, (M i).Sub ι):(SMS.prodSubms M).Sub ι :=
  ⟨Submodule.comap (LinearMap.pi fun i => LinearMap.pi fun k =>
      (LinearMap.proj i:(∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k) (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩
omit [Fintype ι] in
/-- 用量化式刻画x -/
theorem iffEqLeft (S: ∀ i, (M i).Sub ι) (x:ι → ∀ i, (M i).W) :
    x ∈ (smsSubmodules2 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := ⟨fun h i => h i trivial, fun h i _ => h i⟩
omit [Fintype κ] in
/-- 逐点证fun与arAct换序 -/
theorem arAct101 (t:Matrix κ ι ℚ) (x:ι → ∀ i, (M i).W) (i:I) :
    (fun k => arAct (∀ i, (M i).W) t x k i) = arAct (M i).W t fun k => x k i := by
  funext k
  simp [arEqSum]
/-- smsSubmodules2为底元 -/
theorem subEqBot18:smsSubmodules2 (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  le_bot_iff.1 fun x hx => subIff3.2 (funext₂ fun k i => congrFun (subIff3.1 ((iffEqLeft _ x).1 hx i)) k)
/-- smsSubmodules2为顶元 -/
theorem subEqTop17:smsSubmodules2 (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  top_le_iff.1 fun x _ => (iffEqLeft _ x).2 fun _ => xMemSub _
/-- smsSubmodules2保持交 -/
theorem forallAndAndCongrGt (S T: ∀ i, (M i).Sub ι):smsSubmodules2 (fun i => S i ⊓ T i) = smsSubmodules2 S ⊓ smsSubmodules2 T :=
  aEqB fun x => (iffEqLeft _ x).trans <|
    forall_and.trans (and_congr (iffEqLeft S x).symm (iffEqLeft T x).symm)
/-- 按定义证smsSubmodules2保持并 -/
theorem iffGt (S T: ∀ i, (M i).Sub ι):smsSubmodules2 (fun i => S i ⊔ T i) = smsSubmodules2 S ⊔ smsSubmodules2 T := by
  refine aEqB fun x => (iffEqLeft _ x).trans (Iff.trans ⟨fun h => ?_, ?_⟩ addIff3.symm)
  · choose y hy z hz e using fun i => addIff3.1 (h i)
    exact ⟨fun k i => y i k, (iffEqLeft _ _).2 hy, fun k i => z i k, (iffEqLeft _ _).2 hz,
      funext₂ fun k i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact addIff3.2 ⟨_, (iffEqLeft _ _).1 hy i, _, (iffEqLeft _ _).1 hz i, rfl⟩
/-- 将smsSubmodules2化为映射 -/
theorem diteEqLeftGt2 (t:Matrix κ ι ℚ) (S: ∀ i, (M i).Sub ι) :
    smsSubmodules2 (fun i => (S i).map t) = (smsSubmodules2 S).map t := by
  refine aEqB fun x => (iffEqLeft _ x).trans ⟨fun h => ?_, ?_⟩
  · choose y hy e using fun i => specIffTop.1 (h i)
    exact ⟨fun k i => y i k, (iffEqLeft _ _).2 hy,
      funext₂ fun k i => congrFun ((arAct101 t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (iffEqLeft _ _).1 hy i, (arAct101 t y i).symm⟩
/-- 将smsSubmodules2化为逆像 -/
theorem comapSm86 (t:Matrix κ ι ℚ) (S: ∀ i, (M i).Sub κ) :
    smsSubmodules2 (fun i => (S i).comap t) = (smsSubmodules2 S).comap t :=
  aEqB fun x => (iffEqLeft _ x).trans <| Iff.trans
    (forall_congr' fun i => by rw [arAct101 t x i]; exact sysActIff) (iffEqLeft S (arAct _ t x)).symm
/-- smsSubmodules2与detNeZero2换序 -/
theorem unfoldUnivGt2 (q:Matrix μ ι ℚ) (U:ι → ∀ i, (M i).Sub Unit) :
    smsSubmodules2 (fun i => detNeZero2 q fun j => U j i) = detNeZero2 q fun j => smsSubmodules2 (U j) := by
  classical
  unfold detNeZero2
  induction (Finset.univ:Finset ι) using Finset.induction_on with
  | empty => exact subEqBot18
  | insert j s _ ih =>
    simp only [Finset.sup_insert]
    rw [iffGt, ih]
    exact congrArg (· ⊔ _) (diteEqLeftGt2 _ _)
/-- smsSubmodules2与mvPIffEval换序 -/
theorem unfoldUnivGt (p:Matrix κ μ ℚ) (K:κ → ∀ i, (M i).Sub Unit) :
    smsSubmodules2 (fun i => mvPIffEval p fun j => K j i) = mvPIffEval p fun j => smsSubmodules2 (K j) := by
  classical
  unfold mvPIffEval
  induction (Finset.univ:Finset κ) using Finset.induction_on with
  | empty => exact subEqTop17
  | insert j s _ ih =>
    simp only [Finset.inf_insert]
    rw [forallAndAndCongrGt, ih]
    exact congrArg (· ⊓ _) (comapSm86 _ _)
end prod
variable {C R:Type} [Preorder C] [Preorder R] (r:PreTag C R)
/-- 由单调性证MonTag r非空 -/
theorem keySub {I:Type} (𝒰:Ultrafilter I) (hc: ∃ s:ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M:I → MSys.{0} ℚ) (U:C → ∀ i, (M i).toSMS.Sub Unit) (K:R → ∀ i, (M i).toSMS.Sub Unit)
    (hU: ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰:Filter I), U a i ≤ U a' i)
    (hK: ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰:Filter I), K b i ≤ K b' i)
    (hN: ∀ {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ] (a:ι → C) (b:κ → R)
      (p:Matrix κ μ ℚ) (q:Matrix μ ι ℚ), ∀ᶠ i in (𝒰:Filter I),
        (M i).rel (detNeZero2 q fun j => U (a j) i) (mvPIffEval p fun k => K (b k) i) = r.N b a (p*q)) :
    Nonempty (MonTag r) := by
  obtain ⟨N, φ, -, hφ⟩ := FMS.tendstoIff2 𝒰 M hc
  have key: ∀ (ι:Type) [Fintype ι] (S T: ∀ i, (M i).toSMS.Sub ι) (c:ℝ≥0∞),
      (∀ᶠ i in (𝒰:Filter I), (M i).rel (S i) (T i) = c) →
        N.rel (φ.app ι (smsSubmodules2 S)) (φ.app ι (smsSubmodules2 T)) = c := fun ι _ S T c h =>
    tendsto_nhds_unique (hφ ι S T _ _ (iffEqLeft S) (iffEqLeft T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (smsSubmodules2 (U a)), fun b => φ.app Unit (smsSubmodules2 (K b)),
    fun a a' h => N.strict (key _ _ _ _ ((hU a a' h).mono fun i => (M i).rel_eq_zero_of_le)),
    fun b b' h => N.strict (key _ _ _ _ ((hK b b' h).mono fun i => (M i).rel_eq_zero_of_le)), fun a b p q => ?_⟩⟩
  have := key _ _ _ _ (hN a b p q)
  rwa [unfoldUnivGt2, unfoldUnivGt, app30, app24] at this
/-- 组合s数据得到mvPId12 -/
def mvPId12 (s:Finset C):s →o C := ⟨Subtype.val, fun _ _ h => h⟩
/-- 由单调性证MonTag r非空 -/
theorem ufAtTop (h: ∀ (s:Finset C) (t:Finset R), Nonempty (MonTag (r.pull (mvPId12 s) (mvPId12 t)))) :
    Nonempty (MonTag r) := by
  classical
  let I := Finset C × Finset R × ℕ
  let 𝒰:Ultrafilter I := Ultrafilter.of atTop
  have h𝒰: ∀ i₀:I, ∀ᶠ i in (𝒰:Filter I), i₀ ≤ i := fun i₀ => Ultrafilter.of_le atTop (eventually_ge_atTop i₀)
  have hC: ∀ a:C, ∀ᶠ i in (𝒰:Filter I), a ∈ i.1 := fun a =>
    (h𝒰 ({a}, ∅, 0)).mono fun i hi => hi.1 (Finset.mem_singleton_self a)
  have hR: ∀ b:R, ∀ᶠ i in (𝒰:Filter I), b ∈ i.2.1 := fun b =>
    (h𝒰 (∅, {b}, 0)).mono fun i hi => hi.2.1 (Finset.mem_singleton_self b)
  let ρ: ∀ i:I, MonTag (r.pull (mvPId12 i.1) (mvPId12 i.2.1)) := fun i => (h i.1 i.2.1).some
  refine keySub r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => ?_, ?_⟩ (fun i => (ρ i).M.toMSys)
    (fun a i => if h:a ∈ i.1 then (ρ i).U ⟨a, h⟩ else ⊥) (fun b i => if h:b ∈ i.2.1 then (ρ i).K ⟨b, h⟩ else ⊤)
    (fun a a' e => ?_) (fun b b' e => ?_) fun a b p q => ?_
  · exact (h𝒰 (∅, ∅, n)).mono fun i hi => hi.2.2
  · exact Set.eq_empty_of_forall_notMem fun i hi => Nat.not_succ_le_self _ (Set.mem_iInter.1 hi (i.2.2+1))
  · filter_upwards [hC a, hC a'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).monotone7 e
  · filter_upwards [hR b, hR b'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).monotone10 e
  · filter_upwards [eventually_all.2 fun j => hC (a j), eventually_all.2 fun k => hR (b k)] with i h h'
    simp only [h, h', dite_eq_left]
    exact (ρ i).rel_eq (fun j => ⟨a j, h j⟩) (fun k => ⟨b k, h' k⟩) p q
end APF.FlatR.PreBlock
end
end

/- P.M65924 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
/-- 高斯模型中MonTag r非空 -/
theorem PreTag.hcolsMat {C R:Type} [Preorder C] [Preorder R] (r:PreTag C R):Nonempty (MonTag r) :=
  PreBlock.ufAtTop r fun _ _ => PreBlock.hcolsMat2 _
end APF.FlatR
end
end

/- P.M68708 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
open ProbabilityTheory MeasureTheory
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 用积分定义expMax -/
def expMax (σ β β':ℝ):ℝ := ∫ z, Real.exp (max (σ*z+β) β') ∂gaussianReal 0 1
/-- 用real定义gsReal2 -/
def gsReal2 (σ b:ℝ):ℝ := (gaussianReal 0 1).real {z | b ≤ σ*z}
namespace TagIcc
variable {r:CardMono E E} (h:TagIcc r) (ρ:MonTag r)
include h
/-- 把ρ.M.rel化为实数嵌入 -/
theorem relEqReal18 (e:E) (b:ℝ) :
    ρ.M.rel (ρ.zRange e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (gsReal2 ‖e‖ b) := by
  obtain ⟨W⟩ := IciSpace.leSupRightA h ρ
  rw [← IciSpace.eNNRealEqRel h, ← IciSpace.real3 h W, IciSpace.gsReal4,
    map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl
/-- 把ρ.M.rel化为实数嵌入 -/
theorem relEqReal21 (ξ η:E) {p q s:ℝ} (hp:p^2 = ‖ξ‖ ^ 2) (hq:p*q = inner ℝ ξ η)
    (hs:q^2+s^2 = ‖η‖ ^ 2) (a b:ℝ) :
    ρ.M.rel (ρ.zRange ξ a ⟨0, 0⟩ ⊓ ρ.zRange η b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (bivariateTail p q s a b) := by
  obtain ⟨W⟩ := IciSpace.leSupRightA h ρ
  have corner := L2F.jointIci (IciSpace.exLogCard h W ξ) (IciSpace.exLogCard h W η) a b
  rw [IciSpace.mesId22 h W ξ η hp hq hs, IciSpace.stepEqRead2, IciSpace.readEqRel W
      (le_inf (IciSpace.leSupRightLe ρ _ _ _) (IciSpace.leSupRightLe ρ _ _ _)) (inf_le_left.trans (IciSpace.leRflLe ρ _ _ _)),
    mes5, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)] at corner
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (IciSpace.relNe5 h ρ ξ a 0)
    (ρ.M.relBd3 inf_le_left _)), ← corner]
  rfl
/-- 把r.mat112化为expMax -/
theorem matEqMul13 (ξ:E) (β β':ℝ) :
    r.mat112 (fun _:Unit => ⟨0, 0⟩) (fun o:Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) = expMax ‖ξ‖ β β' := by
  obtain ⟨ρ⟩ := r.hcolsMat
  obtain ⟨W⟩ := IciSpace.leSupRightA h ρ
  have len := ρ.relEqReal7 (fun o:Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) fun _:Unit => ⟨0, 0⟩
  have high:ρ.high (fun o:Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) = ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩ := by
    simp [MonTag.high]
  have low:ρ.low (fun _:Unit => ⟨0, 0⟩) = ρ.K ⟨0, 0⟩ := by simp [MonTag.low]
  rw [high, low, IciSpace.relEqReal19 h W, IciSpace.gsReal4, lintegral_map (by fun_prop) (by fun_prop)] at len
  rw [expMax, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop), len]
  exact (ENNReal.toReal_ofReal (NNReal.coe_nonneg _)).symm
/-- 逐点，把r.mat112化为expMax -/
theorem matEqMul16 (ζ:E) (β β':ℝ) :
    r.mat112 (fun o:Bool => if o then ⟨ζ, -β⟩ else ⟨0, -β'⟩) (fun _:Unit => ⟨0, 0⟩) = expMax ‖ζ‖ β β' := by
  rw [← h.matGroup.matEqMul13]
  refine congrArg NNReal.toReal (Eq.trans ?_ (r.tagE _ _ _).symm)
  congr 1
  · funext o
    cases o <;> rfl


end TagIcc
end APF.FlatR
end
end

/- P.M31330 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.TagEqIic
variable {C R J:Type}
/-- 组合Tag数据得到tag7 -/
def tag7 (p:J → ℝ → C):Tag (J × ℝ≥0) →o Tag C :=
  ⟨Tag.map fun t => p t.1 t.2, fun _ _ h => ⟨congrArg (fun t:J × ℝ≥0 => p t.1 t.2) h.1, h.2⟩⟩
/-- 按定义求tag7的值 -/
theorem tagE9 (p:J → ℝ → C) (j:J) (y:ℝ≥0) (c:ℝ):tag7 p ⟨(j, y), c⟩ = ⟨p j y, c⟩ := rfl
/-- 将low值化为ρ.K k -/
private theorem low4 [Preorder C] [Preorder R] {r:PreTag C R} (ρ:MonTag r) (k:R) :
    ρ.low (fun _:Unit => k) = ρ.K k := by simp [MonTag.low]
/-- 将evRange写作ρ.evRange值 -/
theorem pull22 {r:CardMono C R} (ρ:MonTag r) (pc:J → ℝ → C) (pr:J → ℝ → R) (j₀ j:J) (c b:ℝ) :
    (ρ.pull (tag7 pc) (tag7 pr)).evRange ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b =
      ρ.evRange ⟨pr j₀ 0, 0⟩ (pc j) c b := by
  have htIffRoot2:{A | ∃ y ≥ (0:ℝ), A = ρ.U ⟨pc j y, c-y*b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} =
      {A | ∃ y ≥ (0:ℝ), A = ρ.U ⟨pc j y.toNNReal, c-y*b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} :=
    Set.ext fun A => exists_congr fun y => and_congr_right fun hy => by rw [Real.coe_toNNReal y hy]
  have ballContinuousAt := ρ.isGLBEqMul ⟨pr j₀ 0, 0⟩ (pc j) c b
  rw [htIffRoot2] at ballContinuousAt
  exact (MonTag.isGLBEqMul _ _ _ _ _).unique ballContinuousAt
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 取etaleCoord10为y•ξ j -/
def etaleCoord10 (ξ:J → E) (j:J) (y:ℝ):E := y • ξ j
/-- 要求EtaleCoord含tag2及hc -/
structure EtaleCoord (r:CardMono C R) (pc:J → ℝ → C) (pr:J → ℝ → R) (c₀:C) (r₀:R) (r':CardMono E E) (ξ:J → E) :
    Prop where
  tag2:TagIcc r'
  hc: ∀ j, pc j 0 = c₀
  hr: ∀ j, pr j 0 = r₀
  agree: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag (J × ℝ≥0)) (a:ι → Tag (J × ℝ≥0))
    (m:Matrix κ ι ℚ), r.N (tag7 pr ∘ b) (tag7 pc ∘ a) m =
      r'.N (tag7 (etaleCoord10 ξ) ∘ b) (tag7 (etaleCoord10 ξ) ∘ a) m
variable {r:CardMono C R} {pc:J → ℝ → C} {pr:J → ℝ → R} {c₀:C} {r₀:R} {r':CardMono E E} {ξ:J → E}
/-- 定义ReadH -/
def ReadH (pc:J → ℝ → C) (pr:J → ℝ → R) (ξ:J → E) (j₀:J) (ρ:MonTag r) (ρ':MonTag r')
    (A:ρ.Sub Unit) (A':ρ'.Sub Unit):Prop :=
  MonTag.SubInfCases (ρ.pull (tag7 pc) (tag7 pr)) (ρ'.pull (tag7 (etaleCoord10 ξ)) (tag7 (etaleCoord10 ξ)))
    (fun _:Unit => ⟨(j₀, 0), 0⟩) Unit A A'
namespace EtaleCoord
variable (h:EtaleCoord r pc pr c₀ r₀ r' ξ)
include h
/-- 把r.ackMem化为指数 -/
theorem ackEqExp (j j':J) {y y':ℝ} (hy:0 ≤ y) (hy':0 ≤ y') (c d:ℝ) :
    r.ackMem ⟨pr j' y', d⟩ ⟨pc j y, c⟩ = Real.exp (c-d + ‖y • ξ j-y' • ξ j'‖ ^ 2/2) :=
  (congrArg NNReal.toReal
    (h.agree (fun _:Unit => ⟨(j', .mk y' hy'), d⟩) (fun _:Unit => ⟨(j, .mk y hy), c⟩) 1)).trans
    (h.tag2.ackEqExp _ _ c d)
/-- 将r.mat112化为数乘 -/
theorem matEqMul13 (j:J) {y:ℝ} (hy:0 ≤ y) (β β':ℝ) :
    r.mat112 (fun _:Unit => ⟨r₀, 0⟩) (fun o:Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      expMax ‖y • ξ j‖ β β' := by
  have := h.agree (fun _:Unit => ⟨(j, 0), 0⟩)
    (fun o:Bool => if o then ⟨(j, .mk y hy), β⟩ else ⟨(j, 0), β'⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (tag7 _), tagE9, etaleCoord10, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.tag2.matEqMul13 _ β β')
/-- 将r.mat112化为数乘 -/
theorem matEqMul16 (j:J) {y:ℝ} (hy:0 ≤ y) (β β':ℝ) :
    r.mat112 (fun o:Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _:Unit => ⟨c₀, 0⟩) =
      expMax ‖y • ξ j‖ β β' := by
  have := h.agree (fun o:Bool => if o then ⟨(j, .mk y hy), -β⟩ else ⟨(j, 0), -β'⟩)
    (fun _:Unit => ⟨(j, 0), 0⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (tag7 _), tagE9, etaleCoord10, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.tag2.matEqMul16 _ β β')
variable (j₀:J) (ρ:MonTag r) (ρ':MonTag r')
/-- 改写得ρ.M.rel A B=ρ'.M.rel A' B' -/
theorem ideal5 {j₀:J} {ρ:MonTag r} {ρ':MonTag r'} {A B:ρ.Sub Unit} {A' B':ρ'.Sub Unit}
    (hA:ReadH pc pr ξ j₀ ρ ρ' A A') (hB:ReadH pc pr ξ j₀ ρ ρ' B B'):ρ.M.rel A B = ρ'.M.rel A' B' := by
  have := MonTag.SubInfCases.ideal5 (c := 1) (fun b a m => (h.agree b a m).symm.trans (one_mul _).symm) hA hB
  rw [ENNReal.coe_one, one_mul] at this
  exact this.symm
/-- 用word推出ReadH -/
private theorem readTag {ι κ:Type} [Fintype ι] [Fintype κ] (a:ι → Tag (J × ℝ≥0)) (b:κ → Tag (J × ℝ≥0)) :
    ReadH pc pr ξ j₀ ρ ρ' (ρ.high (tag7 pc ∘ a) ⊓ ρ.low (tag7 pr ∘ b) ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.high (tag7 (etaleCoord10 ξ) ∘ a) ⊓ ρ'.low (tag7 (etaleCoord10 ξ) ∘ b) ⊔ ρ'.K ⟨0, 0⟩) := by
  have word := IsModularSupLeSupRight.lowA5 (ρ.pull (tag7 pc) (tag7 pr)) (ρ'.pull (tag7 (etaleCoord10 ξ)) (tag7 (etaleCoord10 ξ)))
    (fun _:Unit => ⟨(j₀, 0), 0⟩) a b
  rw [low4, low4] at word
  rw [← h.hr j₀, ← zero_smul ℝ (ξ j₀)]
  exact word
/-- 化简验证ReadH -/
theorem read8:ReadH pc pr ξ j₀ ρ ρ' (ρ.K ⟨r₀, 0⟩) (ρ'.K ⟨0, 0⟩) := by
  simpa [MonTag.high] using h.readTag j₀ ρ ρ' (Empty.elim:Empty → _) (Empty.elim:Empty → _)
/-- 构造ReadH所需见证 -/
theorem read7 (j:J) {y:ℝ} (hy:0 ≤ y) (c:ℝ) :
    ReadH pc pr ξ j₀ ρ ρ' (ρ.U ⟨pc j y, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ'.U ⟨y • ξ j, c⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [MonTag.high, MonTag.low, tagE9, etaleCoord10] using
    h.readTag j₀ ρ ρ' (fun _:Unit => ⟨(j, .mk y hy), c⟩) (Empty.elim:Empty → _)
/-- 构造ReadH所需见证 -/
theorem read5 (j:J) {y:ℝ} (hy:0 ≤ y) (c d:ℝ) :
    ReadH pc pr ξ j₀ ρ ρ' (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, d⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.U ⟨0, c⟩ ⊓ ρ'.K ⟨y • ξ j, d⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [MonTag.high, MonTag.low, tagE9, etaleCoord10, h.hc] using
    h.readTag j₀ ρ ρ' (fun _:Unit => ⟨(j, 0), c⟩) fun _:Unit => ⟨(j, .mk y hy), d⟩
/-- 构造ReadH所需见证 -/
theorem read6 (j:J) (c b:ℝ) :
    ReadH pc pr ξ j₀ ρ ρ' (ρ.evRange ⟨r₀, 0⟩ (pc j) c b) (ρ'.zRange (ξ j) b ⟨0, c⟩) := by
  have cut := (ρ.pull (tag7 pc) (tag7 pr)).readGt (ρ'.pull (tag7 (etaleCoord10 ξ)) (tag7 (etaleCoord10 ξ)))
    ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b
  have e:etaleCoord10 ξ j = mvPEqLam 0 (ξ j) := funext fun y => (zero_add _).symm
  rwa [pull22, pull22, h.hr, e, etaleCoord10, zero_smul] at cut
/-- 取上确界保持ReadH -/
theorem readSup2 {α:Type} (B:Finset α) {A:α → ρ.Sub Unit} {A':α → ρ'.Sub Unit}
    (hA: ∀ b, ReadH pc pr ξ j₀ ρ ρ' (A b) (A' b)) :
    ReadH pc pr ξ j₀ ρ ρ' (B.sup A ⊔ ρ.K ⟨r₀, 0⟩) (B.sup A' ⊔ ρ'.K ⟨0, 0⟩) := by
  induction B using Finset.cons_induction with
  | empty => simpa only [sup_empty, bot_sup_eq] using h.read8 j₀ ρ ρ'
  | cons b B _ ih =>
    rw [sup_cons, sup_cons, sup_assoc, sup_assoc]
    exact MonTag.SubInfCases.sup (hA b) ih
/-- 把ρ.M.rel化为指数 -/
theorem relEqReal8 (j:J) (c b:ℝ):ρ.M.rel (ρ.evRange ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c*gsReal2 ‖ξ j‖ b) := by
  obtain ⟨ρ'⟩ := r'.hcolsMat
  rw [h.ideal5 (h.read6 j ρ ρ' j c b) (h.read8 j ρ ρ'), h.tag2.relEqReal17, h.tag2.relEqReal18,
    ENNReal.ofReal_mul (Real.exp_pos c).le]
/-- 把ρ.M.rel化为实数嵌入 -/
theorem relEqReal10 (j j':J) {p q s:ℝ} (hp:p^2 = ‖ξ j‖ ^ 2) (hq:p*q = inner ℝ (ξ j) (ξ j'))
    (hs:q^2+s^2 = ‖ξ j'‖ ^ 2) (a b:ℝ) :
    ρ.M.rel (ρ.evRange ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.evRange ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (bivariateTail p q s a b) := by
  obtain ⟨ρ'⟩ := r'.hcolsMat
  exact (h.ideal5 (MonTag.SubInfCases.inf (h.read6 j ρ ρ' j 0 a) (h.read6 j ρ ρ' j' 0 b)) (h.read8 j ρ ρ')).trans
    (h.tag2.relEqReal21 ρ' _ _ hp hq hs a b)
/-- 选取有限集控制ρ.M.rel -/
theorem relBd25 (j:J) {y:ℝ} (hy:0 < y) (c:ℝ) {ε:ℝ≥0∞} (hε:0 < ε): ∃ B:Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.evRange ⟨r₀, 0⟩ (pc j) (c+y*b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨ρ'⟩ := r'.hcolsMat
  obtain ⟨B, hB⟩ := h.tag2.relBd32 ρ' (y • ξ j) c hε
  refine ⟨B.image (· / y), (ρ.M.relBd3 (le_sup_left (b := ρ.K ⟨r₀, 0⟩)) _).trans ?_⟩
  rw [h.ideal5 (h.read7 j ρ ρ' j hy.le c) (h.readSup2 j ρ ρ' _ fun b => h.read6 j ρ ρ' j (c+y*b) b),
    sup_image]
  refine (IciSpace.relBd12 _ _ _).trans ?_
  rw [ρ'.M.rel_eq_zero_of_le le_sup_right, add_zero]
  convert hB using 4
  funext b
  rw [Function.comp_apply, ← IciSpace.pow32 ρ' (ξ j) hy, mul_div_cancel₀ b hy.ne']
/-- 构造ρ.M.SuccH所需见证 -/
theorem atTopGt4 (j:J) (c:ℝ) {b b':ℝ} (hb:b < b') :
    ρ.M.SuccH atTop (fun y:ℝ => ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, -(y*b')⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      fun _ => ρ.evRange ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨ρ'⟩ := r'.hcolsMat
  have opTgt := MSys.SuccH.degBd (h.tag2.tendstoGtRel8 ρ' (ξ j) c hb)
    (.lam2 (.of_forall fun _ => IciSpace.leSupRightLe ρ' (ξ j) b ⟨0, c⟩))
  refine opTgt.congr' ((eventually_ge_atTop 0).mono fun y hy => ?_)
  exact (h.ideal5 (h.read5 j ρ ρ' j hy c _) (h.read6 j ρ ρ' j c b)).symm
end EtaleCoord
end APF.FlatR.TagEqIic
end
end

/- P.M13889 -/
section
open Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.TagEqIic
open ProbabilityTheory MeasureTheory
section lattice
variable {L:Type*} [Lattice L] [IsModularLattice L] {U V K T:L}
/-- 改写得(U⊔K⊓T)⊓T≤U⊓T⊔K -/
theorem supSupInfLeLe:(U ⊔ K ⊓ T) ⊓ T ≤ U ⊓ T ⊔ K := by
  rw [sup_comm U, sup_inf_assoc_of_le U inf_le_right, sup_comm]
  exact sup_le_sup_left inf_le_left _
/-- 用U⊓T⊔K控制交 -/
theorem infSupCommLe (h:K ⊓ (U ⊔ V) ≤ T):(U ⊔ K) ⊓ (V ⊓ T ⊔ K) ≤ U ⊓ T ⊔ K := by
  rw [inf_comm, sup_comm (V ⊓ T), sup_inf_assoc_of_le _ le_sup_right]
  refine sup_le le_sup_right (le_trans (le_inf ?_ (inf_le_left.trans inf_le_right)) supSupInfLeLe)
  calc V ⊓ T ⊓ (U ⊔ K) ≤ (U ⊔ K) ⊓ (U ⊔ V) := le_inf inf_le_right (inf_le_left.trans (inf_le_left.trans le_sup_right))
    _ = U ⊔ K ⊓ (U ⊔ V) := sup_inf_assoc_of_le K le_sup_left
    _ ≤ U ⊔ K ⊓ T := sup_le_sup_left (le_inf inf_le_left h) U
end lattice
section len
variable (M:MSys.{0} ℚ) {X Y K T:M.toSMS.Sub Unit}
/-- 用实数嵌入控制M.rel Y X -/
theorem relLeReal5 (hK:K ≤ X) (hX:X ≤ Y) {s t:ℝ} (hY:M.rel Y K ≤ ENNReal.ofReal s) (ht:0 ≤ t)
    (hX':M.rel X K = ENNReal.ofReal t):M.rel Y X ≤ ENNReal.ofReal (s-t) := by
  rw [M.rel_add hK hX, hX'] at hY
  rw [ENNReal.ofReal_sub _ ht]
  exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hY
/-- 将M.rel化为和 -/
theorem rel53 (h:K ⊓ X ≤ T):M.rel X K = M.rel X T+M.rel (X ⊓ T) K := by
  have trace:M.rel (X ⊓ T) (X ⊓ K) = M.rel (X ⊓ T) K :=
    M.rel3 (by rw [← inf_assoc, inf_eq_left.2 inf_le_left])
  rw [← M.rel_inf X K, M.rel_add (B := X ⊓ T) (le_inf inf_le_left ((inf_comm X K).le.trans h)) inf_le_left, M.rel_inf,
    trace]
end len
/-- 推出0≤r.ackMem τ u -/
theorem ackNonneg {C R:Type} (r:CardMono C R) (τ:Tag R) (u:Tag C):0 ≤ r.ackMem τ u := NNReal.coe_nonneg _
/-- 将r.ackMem化为积 -/
theorem ackEqExp2 {C R:Type} {r:CardMono C R} (hs:r.LocSm2) (τ:R) (u:C) (c d:ℝ) :
    r.ackMem ⟨τ, d⟩ ⟨u, c⟩ = Real.exp (c-d)*r.ackMem ⟨τ, 0⟩ ⟨u, 0⟩ := by
  have hc := hs.col (fun _:Unit => (⟨τ, d⟩:Tag R)) (fun _:Unit => (⟨u, 0⟩:Tag C)) 1 c
  have hr := hs.row (fun _:Unit => (⟨τ, 0⟩:Tag R)) (fun _:Unit => (⟨u, 0⟩:Tag C)) 1 d
  simp only [Function.comp_def, Tag.up, zero_add] at hc hr
  rw [PreTag.ackMem, hc, hr, sub_eq_add_neg, Real.exp_add, mul_assoc]
  rfl
/-- 由单调性验证ρ.M.SuccH -/
theorem atTopGt2 {C R:Type} {r:CardMono C R} (ρ:MonTag r) {u:ℝ → Tag C} {τ:ℝ → Tag R} {c δ:ℝ}
    (hδ:0 < δ) (h: ∀ y ≥ (0:ℝ), r.ackMem (τ y) (u y) ≤ Real.exp (c-y*δ)) :
    ρ.M.SuccH atTop (fun y => ρ.U (u y)) fun y => ρ.K (τ y) := by
  have lim:Tendsto (fun y:ℝ => c-y*δ) atTop atBot :=
    tendsto_atBot_add_const_left _ c (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hδ))
  refine .tendstoLeLe (by simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp lim))
    ((eventually_ge_atTop 0).mono fun y hy => ?_)
  rw [ρ.relEqReal3]
  exact ENNReal.ofReal_le_ofReal (h y hy)
/-- 推出0≤gsReal2 σ b -/
theorem valNonneg139 (σ b:ℝ):0 ≤ gsReal2 σ b := measureReal_nonneg
/-- 逐点证(gsReal2的收敛性 -/
theorem tendstoGt19 {σ:ℝ} (hσ:0 < σ) (b:ℝ):Tendsto (gsReal2 σ) (𝓝[>] b) (𝓝 (gsReal2 σ b)) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have tail: ∀ b, gsReal2 σ b = 1-cdf (gaussianReal 0 1) (b/σ) := fun b => by
    have e:{z | b ≤ σ*z} = (Iio (b/σ))ᶜ := by
      ext z
      simp [div_le_iff₀' hσ]
    rw [gsReal2, e, probReal_compl_eq_one_sub measurableSet_Iio, cdf_eq_real, measureReal_congr Iio_ae_eq_Iic]
  have right:ContinuousWithinAt (fun x => cdf (gaussianReal 0 1) (x/σ)) (Ioi b) b :=
    ((cdf (gaussianReal 0 1)).right_continuous (b/σ)).comp (f := fun x => x/σ) (by fun_prop)
      fun x hx => div_le_div_of_nonneg_right (le_of_lt hx) hσ.le
  simp only [funext tail]
  exact right.tendsto.const_sub 1
end APF.FlatR.TagEqIic
end
end

/- P.M16707 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
open ProbabilityTheory MeasureTheory
variable {C R J:Type}
/-- 要求存在q满足各项条件 -/
def EuclideanInner (r:CardMono C R) (pc:J → ℝ → C) (pr:J → ℝ → R) (G:J → J → ℝ):Prop :=
  ∃ (q:ℕ) (ξ:J → EuclideanSpace ℝ (Fin q)) (r':CardMono (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    TagIcc r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → J × ℝ≥0 × ℝ) (a:ι → J × ℝ≥0 × ℝ) (m:Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1:ℝ) • ξ (b k).1, (b k).2.2⟩) (fun i => ⟨((a i).2.1:ℝ) • ξ (a i).1, (a i).2.2⟩) m
/-- 要求BelowKill含below及kill -/
structure BelowKill (r:CardMono C R) (c₀:C) (pr:ℝ → R) (σ b:ℝ) (u:C):Prop where
  below:r.TagMat u c₀
  kill: ∀ y ≥ (0:ℝ), r.ackMem ⟨pr y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y*b))
  mass:gsReal2 σ b ≤ r.ackMem ⟨pr 0, 0⟩ ⟨u, 0⟩
/-- 要求BelowKill2含below及kill -/
structure BelowKill2 (r:CardMono C R) (r₀:R) (pc:ℝ → C) (σ b:ℝ) (τ:R):Prop where
  below:r.TagMat2 τ r₀
  kill: ∀ y ≥ (0:ℝ), r.ackMem ⟨τ, 0⟩ ⟨pc y, 0⟩ ≤ Real.exp (y*b)
  mass:1-gsReal2 σ b ≤ r.ackMem ⟨τ, 0⟩ ⟨pc 0, 0⟩
namespace EuclideanInner
variable {r:CardMono C R} {pc:J → ℝ → C} {pr:J → ℝ → R} {G:J → J → ℝ} (h:EuclideanInner r pc pr G)
  {c₀:C} {r₀:R} (hc: ∀ j, pc j 0 = c₀) (hr: ∀ j, pr j 0 = r₀) (ρ:MonTag r)
include h hc hr
/-- 选取q满足各项条件 -/
private theorem exetaleChart: ∃ (q:ℕ) (ξ:J → EuclideanSpace ℝ (Fin q)) (r':CardMono _ _),
    TagEqIic.EtaleCoord r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧ (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧
      ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', tag2, gram, agree⟩ := h
  have sq: ∀ j, ‖ξ j‖ ^ 2 = G j j := fun j => by rw [← gram, real_inner_self_eq_norm_sq]
  exact ⟨q, ξ, r', ⟨tag2, hc, hr, fun b a m =>
      agree (fun k => ((b k).c.1, (b k).c.2, (b k).h)) (fun i => ((a i).c.1, (a i).c.2, (a i).h)) m⟩,
    gram, sq, fun j => by rw [← sq, Real.sqrt_sq (norm_nonneg _)]⟩
/-- 把r.ackMem化为指数 -/
theorem ackEqExp (j:J) {y:ℝ} (hy:0 ≤ y) (c d:ℝ) :
    r.ackMem ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c-d+y^2*G j j/2) := by
  obtain ⟨q, ξ, r', chartA, -, sq, -⟩ := exetaleChart h hc hr
  rw [← hr j, chartA.ackEqExp j j hy le_rfl, zero_smul, sub_zero, norm_smul, mul_pow, sq, Real.norm_eq_abs, sq_abs]
/-- 把ρ.M.rel化为指数 -/
theorem relEqReal8 (j:J) (c b:ℝ):ρ.M.rel (ρ.evRange ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c*gsReal2 √(G j j) b) := by
  obtain ⟨q, ξ, r', chartA, -, -, norm⟩ := exetaleChart h hc hr
  rw [chartA.relEqReal8, norm]
/-- 把ρ.M.rel化为实数嵌入 -/
theorem relEqReal10 (j j':J) {p q s:ℝ} (hp:p^2 = G j j) (hq:p*q = G j j') (hs:q^2+s^2 = G j' j')
    (a b:ℝ):ρ.M.rel (ρ.evRange ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.evRange ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (bivariateTail p q s a b) := by
  obtain ⟨_, ξ, r', chartA, gram, sq, -⟩ := exetaleChart h hc hr
  exact chartA.relEqReal10 ρ j j' (hp.trans (sq j).symm) (hq.trans (gram j j').symm) (hs.trans (sq j').symm) a b
/-- 把r.mat112化为expMax -/
theorem matEqMul13 (j:J) {y:ℝ} (hy:0 ≤ y) (β β':ℝ) :
    r.mat112 (fun _:Unit => ⟨r₀, 0⟩) (fun o:Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      expMax (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', chartA, -, -, norm⟩ := exetaleChart h hc hr
  rw [chartA.matEqMul13 j hy, norm_smul, Real.norm_of_nonneg hy, norm]
/-- 把r.mat112化为expMax -/
theorem matEqMul16 (j:J) {y:ℝ} (hy:0 ≤ y) (β β':ℝ) :
    r.mat112 (fun o:Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _:Unit => ⟨c₀, 0⟩) =
      expMax (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', chartA, -, -, norm⟩ := exetaleChart h hc hr
  rw [chartA.matEqMul16 j hy, norm_smul, Real.norm_of_nonneg hy, norm]
/-- 把r.ackMem化为指数 -/
theorem ackEqExp3 (j:J) {y:ℝ} (hy:0 ≤ y) (c d:ℝ) :
    r.ackMem ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c-d+y^2*G j j/2) := by
  obtain ⟨q, ξ, r', chartA, -, sq, -⟩ := exetaleChart h hc hr
  rw [← hc j, chartA.ackEqExp j j le_rfl hy, zero_smul, zero_sub, norm_neg, norm_smul, mul_pow, sq, Real.norm_eq_abs,
    sq_abs]
/-- 选取有限集控制ρ.M.rel -/
theorem relBd25 (j:J) {y:ℝ} (hy:0 < y) (c:ℝ) {ε:ℝ≥0∞} (hε:0 < ε): ∃ B:Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.evRange ⟨r₀, 0⟩ (pc j) (c+y*b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨q, ξ, r', chartA, -⟩ := exetaleChart h hc hr
  exact chartA.relBd25 ρ j hy c hε
omit h hc hr in
/-- 用ρ.evRange控制ρ.K -/
private theorem leSupRightLe5 (j:J) (c b:ℝ):ρ.K ⟨r₀, 0⟩ ≤ ρ.evRange ⟨r₀, 0⟩ (pc j) c b :=
  (ρ.isGLBEqMul _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)
/-- 用ρ.evRange控制ρ.U -/
private theorem chartChartLe (hs:r.LocSm2) (j:J) {b:ℝ} {u:C} (below:r.TagMat u c₀)
    (kill: ∀ y ≥ (0:ℝ), r.ackMem ⟨pr j y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y*b))) (c:ℝ) :
    ρ.U ⟨u, c⟩ ≤ ρ.evRange ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', chartA, -⟩ := exetaleChart h hc hr
  refine (ρ.isGLBId hs _ _ _ _).2 ?_
  rintro _ ⟨b'', hbAux, rfl⟩
  obtain ⟨b', hb, hb'⟩ := exists_between hbAux
  have sm89:ρ.M.SuccH atTop (fun _ => ρ.U ⟨u, c⟩) fun y:ℝ => ρ.K ⟨pr j y, -(y*b')⟩ := by
    refine TagEqIic.atTopGt2 ρ (c := c) (sub_pos.2 hb') fun y hy => ?_
    rw [TagEqIic.ackEqExp2 hs, (by ring:c-y*(b-b') = c - -(y*b') + -(y*b)), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have plain: ∀ y:ℝ, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y*b')⟩ := fun y => by
    simpa [MonTag.low, univ_fin2] using ρ.lowBd2 below c ![⟨r₀, 0⟩, ⟨pr j y, -(y*b')⟩]
  exact ρ.M.eLeDeg (((MSys.SuccH.lam2 (.of_forall plain)).infIdemGt sm89).trans
    ((MSys.SuccH.lam2 (.of_forall fun _ => TagEqIic.supSupInfLeLe)).trans (chartA.atTopGt4 ρ j c hb)))
/-- 将并写作ρ.evRange值 -/
theorem supLeBelowEq (hs:r.LocSm2) (j:J) (_hj:0 < G j j) {b:ℝ} {u:C}
    (hu:BelowKill r c₀ (pr j) √(G j j) b u) (c:ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.evRange ⟨r₀, 0⟩ (pc j) c b := by
  have le := sup_le (chartChartLe h hc hr ρ hs j hu.below hu.kill c) (leSupRightLe5 ρ j c b)
  have len:ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (Real.exp c*r.ackMem ⟨pr j 0, 0⟩ ⟨u, 0⟩) := by
    rw [ρ.M.relE, ρ.relEqReal3, TagEqIic.ackEqExp2 hs, sub_zero, hr]
  have sumSm2 := TagEqIic.relLeReal5 ρ.M.toMSys le_sup_right le (relEqReal8 h hc hr ρ j c b).le
    (mul_nonneg (Real.exp_pos c).le (TagEqIic.ackNonneg r _ _)) len
  rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 (mul_le_mul_of_nonneg_left hu.mass (Real.exp_pos c).le))] at sumSm2
  exact le_antisymm le (ρ.M.strict (le_zero_iff.1 sumSm2))
omit h hr in
/-- 用并控制ρ.evRange -/
private theorem rootIffPlainLe (hs:r.LocSm2) (j:J) {b b':ℝ} (hb:b < b') {τ:R} (below:r.TagMat2 τ r₀)
    (kill: ∀ y ≥ (0:ℝ), r.ackMem ⟨τ, 0⟩ ⟨pc j y, 0⟩ ≤ Real.exp (y*b)) (c:ℝ) :
    ρ.evRange ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
  have rootIff2: ∀ y ≥ (0:ℝ), ρ.evRange ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨pc j y, c-y*b'⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    fun y hy => (ρ.isGLBEqMul _ _ _ _).1 ⟨y, hy, rfl⟩
  have plain:ρ.evRange ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
    simpa only [hc, zero_mul, sub_zero] using rootIff2 0 le_rfl
  have sm89:ρ.M.SuccH atTop (fun y:ℝ => ρ.U ⟨pc j y, c-y*b'⟩) fun _ => ρ.K ⟨τ, 0⟩ := by
    refine TagEqIic.atTopGt2 ρ (c := c) (sub_pos.2 hb) fun y hy => ?_
    rw [TagEqIic.ackEqExp2 hs, (by ring:c-y*(b'-b) = c-y*b'-0+y*b), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have trace: ∀ y:ℝ, ρ.K ⟨r₀, 0⟩ ⊓ (ρ.U ⟨c₀, c⟩ ⊔ ρ.U ⟨pc j y, c-y*b'⟩) ≤ ρ.K ⟨τ, 0⟩ := fun y => by
    simpa [MonTag.high, univ_fin2] using ρ.tagIsGLBLe below 0 ![⟨c₀, c⟩, ⟨pc j y, c-y*b'⟩]
  have opTgt:ρ.M.SuccH atTop (fun _ => ρ.evRange ⟨r₀, 0⟩ (pc j) c b')
      fun y:ℝ => ρ.U ⟨pc j y, c-y*b'⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    (MSys.SuccH.lam2 ((eventually_ge_atTop 0).mono rootIff2)).trans
      (((MSys.SuccH.lam2 (.of_forall fun _ => le_rfl)).infIdemGt sm89).smEqTop (.lam2 (.of_forall fun _ => le_rfl)))
  exact ρ.M.eLeDeg (((MSys.SuccH.lam2 (.of_forall fun _ => plain)).infIdemGt opTgt).trans
    (.lam2 (.of_forall fun y => TagEqIic.infSupCommLe (trace y))))
/-- 用relLeReal5推出ρ.M.SuccH -/
private theorem limGtGt (j:J) (hj:0 < G j j) {c b:ℝ} {Y:ρ.Sub Unit}
    (above: ∀ b' > b, ρ.evRange ⟨r₀, 0⟩ (pc j) c b' ≤ Y)
    (len:ρ.M.rel Y (ρ.K ⟨r₀, 0⟩) ≤ ENNReal.ofReal (Real.exp c*gsReal2 √(G j j) b)) :
    ρ.M.SuccH (𝓝[>] b) (fun _ => Y) fun b' => ρ.evRange ⟨r₀, 0⟩ (pc j) c b' := by
  have lim := ((TagEqIic.tendstoGt19 (Real.sqrt_pos.2 hj) b).const_mul (Real.exp c)).const_sub
    (Real.exp c*gsReal2 √(G j j) b)
  refine .tendstoLeLe (by simpa using ENNReal.tendsto_ofReal lim) (eventually_mem_nhdsWithin.mono fun b' hb' => ?_)
  exact TagEqIic.relLeReal5 ρ.M.toMSys (leSupRightLe5 ρ j c b') (above b' hb') len
    (mul_nonneg (Real.exp_pos c).le (TagEqIic.valNonneg139 _ _)) (relEqReal8 h hc hr ρ j c b')
/-- 将并写作ρ.evRange值 -/
theorem aboveBelowEq (hs:r.LocSm2) (j:J) (hj:0 < G j j) {b:ℝ} {τ:R}
    (hτ:BelowKill2 r r₀ (pc j) √(G j j) b τ) (c:ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.evRange ⟨r₀, 0⟩ (pc j) c b := by
  have above := fun b' (hb:b < b') => rootIffPlainLe hc ρ hs j hb hτ.below hτ.kill c
  have mono := fun b' (hb:b < b') => ρ.univ2 ⟨r₀, 0⟩ (pc j) (le_refl c) hb.le
  have len:ρ.M.rel (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) ≤
      ENNReal.ofReal (Real.exp c*gsReal2 √(G j j) b) := by
    have trace:ρ.K ⟨r₀, 0⟩ ⊓ ρ.U ⟨c₀, c⟩ ≤ ρ.K ⟨τ, 0⟩ := by
      simpa [MonTag.high] using ρ.tagIsGLBLe hτ.below 0 fun _:Unit => ⟨c₀, c⟩
    have plain:r.ackMem ⟨r₀, 0⟩ ⟨c₀, c⟩ = Real.exp c := by simpa [hc] using ackEqExp h hc hr j le_rfl c 0
    have split := TagEqIic.rel53 ρ.M.toMSys trace
    rw [ρ.relEqReal3, ρ.relEqReal3, plain, TagEqIic.ackEqExp2 hs, sub_zero, ← hc j] at split
    rw [ρ.M.relE, ← hc j, ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ((add_comm _ _).trans split.symm),
      ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (TagEqIic.ackNonneg r _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hτ.mass (Real.exp_pos c).le
    linarith
  exact le_antisymm
    (ρ.M.eLeDeg ((limGtGt h hc hr ρ j hj above len).trans (.lam2 (eventually_mem_nhdsWithin.mono mono))))
    (ρ.M.eLeDeg ((limGtGt h hc hr ρ j hj mono (relEqReal8 h hc hr ρ j c b).le).trans
      (.lam2 (eventually_mem_nhdsWithin.mono above))))
end EuclideanInner
end APF.FlatR
end
end

/- P.M82639 -/
section
open Filter Topology ProbabilityTheory MeasureTheory
noncomputable section
namespace APF.FlatR.FlatLeTop
/-- 将expMax化为和 -/
theorem expMaxEqExp (σ β:ℝ):expMax σ β 0 =
    Real.exp (σ^2/2+β) + ∫ z, max (1-Real.exp (σ*z+β)) 0 ∂gaussianReal 0 1 := by
  have hint:Integrable (fun z => Real.exp (σ*z+β)) (gaussianReal 0 1) := by
    simpa only [Real.exp_add] using (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) σ).mul_const _
  have spanUniv_33: ∫ z, Real.exp (σ*z+β) ∂gaussianReal 0 1 = Real.exp (σ^2/2+β) := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) σ
    simp only [mgf, zero_mul, zero_add, NNReal.coe_one, one_mul] at h
    simp only [Real.exp_add, integral_mul_const, h]
  have hpos:Integrable (fun z => max (1-Real.exp (σ*z+β)) 0) (gaussianReal 0 1) :=
    ((integrable_const 1).sub hint).pos_part
  rw [← spanUniv_33, ← integral_add hint hpos, expMax]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  beta_reduce
  rw [Real.exp_monotone.map_max, Real.exp_zero]
  rcases le_total (Real.exp (σ*z+β)) 1 with h | h
  · simp [h]
  · simp [h]
/-- 分类证环化简核对Tendsto条件 -/
theorem tendstoGtExpMax (σ b:ℝ) :
    Tendsto (fun Ξ:ℕ => expMax (Ξ*σ) (-(Ξ*b)) 0-Real.exp (Ξ^2*σ^2/2-Ξ*b)) atTop
      (𝓝 (1-gsReal2 σ b)) := by
  have hm:MeasurableSet {z:ℝ | b ≤ σ*z} := measurableSet_le measurable_const (by fun_prop)
  have hlim:1-gsReal2 σ b = ∫ z, {z:ℝ | b ≤ σ*z}ᶜ.indicator 1 z ∂gaussianReal 0 1 := by
    rw [integral_indicator_one hm.compl, probReal_compl_eq_one_sub hm, gsReal2]
  have hfunAux (Ξ:ℕ):expMax (Ξ*σ) (-(Ξ*b)) 0-Real.exp (Ξ^2*σ^2/2-Ξ*b) =
      ∫ z, max (1-Real.exp (Ξ*σ*z + -(Ξ*b))) 0 ∂gaussianReal 0 1 := by
    rw [expMaxEqExp, mul_pow, ← sub_eq_add_neg, add_sub_cancel_left]
  simp only [hfunAux, hlim]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun Ξ => by fun_prop) (integrable_const 1)
    (fun Ξ => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (Real.exp_pos _).le) zero_le_one
  · have hargAux (Ξ:ℕ):Ξ*σ*z + -(Ξ*b) = Ξ*(σ*z-b) := by ring
    simp only [hargAux]
    by_cases hz:b ≤ σ*z
    · rw [Set.indicator_of_notMem (by simpa using hz)]
      refine tendsto_const_nhds.congr fun Ξ => (max_eq_right ?_).symm
      exact sub_nonpos.2 (Real.one_le_exp (mul_nonneg Ξ.cast_nonneg (sub_nonneg.2 hz)))
    · rw [Set.indicator_of_mem (by simpa using hz)]
      have h := Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.2   (not_le.1 hz)))
      simpa using (h.const_sub 1).max (tendsto_const_nhds (x := (0:ℝ)))
/-- 用外延性得gsReal2 σ b<1 -/
theorem oneBd10 {σ:ℝ} (hσ:0 < σ) (b:ℝ):gsReal2 σ b < 1 := by
  have hm:MeasurableSet {z:ℝ | b ≤ σ*z} := measurableSet_le measurable_const (by fun_prop)
  rw [← sub_pos, gsReal2, ← probReal_compl_eq_one_sub hm]
  refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
  have h0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  have hsetAux:{z:ℝ | b ≤ σ*z}ᶜ = Set.Iio (b/σ) := by
    ext z
    simp [lt_div_iff₀' hσ]
  simp [hsetAux] at h0
end APF.FlatR.FlatLeTop
end
end

/- P.M27840 -/
section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.TagLeOne
/-- 环化简，将积分化为p*q -/
theorem intEqMul5 (p q s:ℝ): ∫ z, z.1*z.2 ∂mes5 p q s = p*q := by
  have sq:Integrable (fun t:ℝ => t^2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have one:Integrable (fun t:ℝ => t) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable one_le_two
  have second: ∫ t:ℝ, t^2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have form: ∀ z:ℝ × ℝ, p*z.1*(q*z.1+s*z.2) = p*q*z.1^2+p*s*(z.1*z.2) := fun z => by ring
  rw [intEqReal p q s (f := fun z => z.1*z.2) (by fun_prop)]
  simp only [form]
  rw [integral_add ((sq.comp_fst _).const_mul _) ((one.mul_prod one).const_mul _), integral_const_mul,
    integral_const_mul, integral_prod_mul (fun t:ℝ => t) fun t:ℝ => t, integral_fun_fst fun t:ℝ => t^2, second]
  simp
variable {C R J:Type} {r:CardMono C R} {ρ:MonTag r} {c₀:C} {r₀:R}
/-- 用ρ.evRange控制ρ.K k₀ -/
theorem trEqZero2 (ρ:MonTag r) (k₀:Tag R) (γ:ℝ → C) (c b:ℝ):ρ.K k₀ ≤ ρ.evRange k₀ γ c b :=
  (ρ.isGLBEqMul k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right
/-- 用并控制ρ.evRange -/
theorem leZeroMulLe (ρ:MonTag r) (k₀:Tag R) {γ:ℝ → C} (h:γ 0 = c₀) (c b:ℝ) :
    ρ.evRange k₀ γ c b ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.isGLBEqMul k₀ γ c b).1 ⟨0, le_rfl, by rw [zero_mul, sub_zero, h]⟩
variable {pc:J → ℝ → C} {pr:J → ℝ → R} {G:J → J → ℝ} (h:EuclideanInner r pc pr G)
  (hc: ∀ j, pc j 0 = c₀) (hr: ∀ j, pr j 0 = r₀)
include h hc hr
/-- 化简证ρ.M.rel为一 -/
theorem relEqOne (ρ:MonTag r) (j:J):ρ.M.rel (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) = 1 := by
  have one := h.ackEqExp hc hr j le_rfl 0 0
  rw [hc] at one
  simp [ρ.M.relE, ρ.relEqReal3, one]
variable (W:SubRead ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩))
/-- 改写得W.N.mass=1 -/
theorem subEqOne3 (j:J):W.N.mass = 1 := by
  rw [← FMS.matEqRange, IciSpace.subEqRel2 W le_sup_right, relEqOne h hc hr ρ j, ENNReal.toReal_one]
/-- 用toReal_ofReal推出IsL2Fil -/
theorem readGt2 (j:J):IsL2Fil fun b => W.read Unit (ρ.evRange ⟨r₀, 0⟩ (pc j) 0 b) := by
  refine MsCompl.antitoneAnti (fun _ _ hb => (W.read Unit).mono (ρ.univ2 _ _ le_rfl hb))
    ((gaussianReal 0 1).map fun z => √(G j j)*z) ?_ (fun b => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2 ((memLp_id_gaussianReal 2).const_mul _)
  · rw [IciSpace.readEqRel W (trEqZero2 ρ _ _ _ _) (leZeroMulLe ρ _ (hc j) _ _), h.relEqReal8 hc hr, Real.exp_zero, one_mul,
      map_measureReal_apply (by fun_prop) measurableSet_Ici]
    exact ENNReal.toReal_ofReal measureReal_nonneg
  · rw [FMS.matEqRange, subEqOne3 h hc hr W j, probReal_univ]
variable {j j':J} {p q s:ℝ} (hp:p^2 = G j j) (hq:p*q = G j j') (hs:q^2+s^2 = G j' j')
include hp hq hs
/-- 把秩化为bivariateTail -/
theorem readRead (a b:ℝ):FMS.rank (M := W.N) (W.read Unit (ρ.evRange ⟨r₀, 0⟩ (pc j) 0 a) ⊓
    W.read Unit (ρ.evRange ⟨r₀, 0⟩ (pc j') 0 b)) = bivariateTail p q s a b := by
  rw [← IciSpace.readE W (trEqZero2 ρ _ _ _ _) (leZeroMulLe ρ _ (hc j) _ _) (trEqZero2 ρ _ _ _ _) (leZeroMulLe ρ _ (hc j') _ _),
    ← FMS.subCardEq, IciSpace.readEqRel W (le_inf (trEqZero2 ρ _ _ _ _) (trEqZero2 ρ _ _ _ _))
      (inf_le_left.trans (leZeroMulLe ρ _ (hc j) _ _)), h.relEqReal10 hc hr ρ j j' hp hq hs]
  exact ENNReal.toReal_ofReal measureReal_nonneg
/-- 改写得RMA.cPair x y=G j j' -/
theorem mat292 {x y:W.N.F} (hx: ∀ b, x.step b = W.read Unit (ρ.evRange ⟨r₀, 0⟩ (pc j) 0 b))
    (hy: ∀ b, y.step b = W.read Unit (ρ.evRange ⟨r₀, 0⟩ (pc j') 0 b)):RMA.cPair x y = G j j' := by
  have law:L2F.rankMeas x y = mes5 p q s := L2F.mesE x y fun a b => by
    rw [real2, hx, hy, FMS.subCardEq, readRead h hc hr W hp hq hs]
  rw [L2F.lowE, law, intEqMul5, hq]
end APF.FlatR.TagLeOne
end
end

/- P.M20905 -/
section
open Finset
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.KroneckerTag
open SMS SMS.Sub
section lattice
variable (M:MSys.{0} ℚ) {σ:Type} [Fintype σ] (K:M.toSMS.Sub σ)
/-- 取relReal2为(M.rel X K).toReal -/
def relReal2 (X:M.toSMS.Sub σ):ℝ := (M.rel X K).toReal
variable {M K} {T X Y:M.toSMS.Sub σ}
/-- 比较relReal2在X和Y处 -/
theorem eNNRealToRealMonoLe_2 (h:X ≤ Y) (hY:M.rel Y K ≠ ∞):relReal2 M K X ≤ relReal2 M K Y :=
  ENNReal.toReal_mono hY (M.relBd3 h K)
/-- 线性组合，将relReal2化为和 -/
theorem add205 (hT:M.rel T K ≠ ∞) (hX:K ≤ X) (hY:K ≤ Y) (hX':X ≤ T) (hY':Y ≤ T) :
    relReal2 M K (X ⊓ Y) = relReal2 M K X+relReal2 M K Y-relReal2 M K (X ⊔ Y) := by
  have fin {Z:M.toSMS.Sub σ} (h:Z ≤ T):M.rel Z K ≠ ∞ := ne_top_of_le_ne_top hT (M.relBd3 h K)
  have h := congrArg ENNReal.toReal (M.rel5 hX hY)
  rw [sup_idem, inf_idem, ENNReal.toReal_add (fin hX') (fin hY'),
    ENNReal.toReal_add (fin (sup_le hX' hY')) (fin (inf_le_left.trans hX'))] at h
  simp only [relReal2]
  linarith
/-- 用relReal2控制和 -/
theorem addBd145 {a b c d:M.toSMS.Sub σ} (ha:K ≤ a) (hb:K ≤ b) (hc:K ≤ c) (hd:K ≤ d)
    (hT:M.rel ((a ⊔ b) ⊔ (c ⊔ d)) K ≠ ∞) :
    relReal2 M K (a ⊓ c)+relReal2 M K (b ⊓ d)-relReal2 M K ((a ⊔ b) ⊓ (c ⊔ d)) ≤ relReal2 M K (a ⊓ d) := by
  have fin {Z:M.toSMS.Sub σ} (h:Z ≤ a ⊔ b):M.rel Z K ≠ ∞ :=
    ne_top_of_le_ne_top hT (M.relBd3 (h.trans le_sup_left) K)
  have cNePow := add205 (fin le_rfl) (le_inf ha hc) (le_inf hb hd) (inf_le_left.trans le_sup_left)
    (inf_le_left.trans le_sup_right)
  have meet:relReal2 M K ((a ⊓ c) ⊓ (b ⊓ d)) ≤ relReal2 M K (a ⊓ d) :=
    eNNRealToRealMonoLe_2 (inf_le_inf inf_le_left inf_le_right) (fin (inf_le_left.trans le_sup_left))
  have join:relReal2 M K ((a ⊓ c) ⊔ (b ⊓ d)) ≤ relReal2 M K ((a ⊔ b) ⊓ (c ⊔ d)) :=
    eNNRealToRealMonoLe_2 (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))
      (fin inf_le_left)
  linarith
end lattice
section detNeZero2
variable {M:SMS.{0} ℚ} {ι σ:Type} [Fintype ι] [Fintype σ]
/-- 用detNeZero2控制colImage -/
theorem scalarBd4 (q:Matrix σ ι ℚ) (U:ι → M.Sub Unit) (i:ι):colImage (fun m => q m i) (U i) ≤ detNeZero2 q U :=
  le_sup (f := fun i => colImage (fun m => q m i) (U i)) (mem_univ i)
/-- 化简得colImage v U≤pow σ U -/
theorem scalarBd (v:σ → ℚ) (U:M.Sub Unit):colImage v U ≤ pow σ U := by
  simpa only [nId, colImage] using arMemLe (Matrix.of fun i (_:Unit) => v i) U
/-- 将mvPIffEval值化为pow σ K -/
theorem mat109 [DecidableEq σ] (K:M.Sub Unit):mvPIffEval (1:Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  rw [powEqReal, mvPIffEval]
  congr 1
  funext k
  congr 1
  funext _ m
  simp [selA, Matrix.one_apply, eq_comm]
/-- 将detNeZero2值化为pow σ U -/
theorem mat65 [DecidableEq σ] (U:M.Sub Unit):detNeZero2 (1:Matrix σ σ ℚ) (fun _ => U) = pow σ U :=
  (PreBlock.mat65 _).trans (mat109 U)
end detNeZero2
section span
variable {C R:Type} [Preorder C] [Preorder R] {r:PreTag C R} (ρ:MonTag r) (k:R)
  {ι ι' σ:Type} [Fintype ι] [Fintype ι'] [Fintype σ]
/-- 用并定义isUnitGtElim -/
def isUnitGtElim (a:ι → C) (v:Matrix σ ι ℚ):ρ.Sub σ := detNeZero2 v (ρ.U ∘ a) ⊔ pow σ (ρ.K k)
/-- 用isUnitGtElim控制pow -/
theorem sumRangeLe (a:ι → C) (v:Matrix σ ι ℚ):pow σ (ρ.K k) ≤ isUnitGtElim ρ k a v := le_sup_right
/-- 用isUnitGtElim控制colImage -/
theorem scalarBd2 (a:ι → C) (v:Matrix σ ι ℚ) (i:ι):colImage (fun m => v m i) (ρ.U (a i)) ≤ isUnitGtElim ρ k a v :=
  (scalarBd4 v (ρ.U ∘ a) i).trans le_sup_left
/-- 推出isUnitGtElim ρ k a v≤T -/
theorem atomBd {a:ι → C} {v:Matrix σ ι ℚ} {T:ρ.Sub σ} (hK:pow σ (ρ.K k) ≤ T)
    (h: ∀ i, colImage (fun m => v m i) (ρ.U (a i)) ≤ T):isUnitGtElim ρ k a v ≤ T :=
  sup_le (Finset.sup_le fun i _ => h i) hK
/-- 把ρ.M.rel化为r.N -/
theorem rel51 (a:ι → C) (v:Matrix σ ι ℚ) :
    ρ.M.rel (isUnitGtElim ρ k a v) (pow σ (ρ.K k)) = r.N (fun _:σ => k) a v := by
  classical
  have h := ρ.rel_eq a (fun _:σ => k) 1 v
  rw [Matrix.one_mul] at h
  rw [isUnitGtElim, ρ.M.relE, ← mat109]
  exact h
/-- 改写证ρ.M.rel与∞不等 -/
theorem relNe11 (a:ι → C) (v:Matrix σ ι ℚ):ρ.M.rel (isUnitGtElim ρ k a v) (pow σ (ρ.K k)) ≠ ∞ := by
  rw [rel51]
  exact ENNReal.coe_ne_top
/-- 把relReal2化为r.N -/
theorem eNNRealToRealGt (a:ι → C) (v:Matrix σ ι ℚ) :
    relReal2 ρ.M.toMSys (pow σ (ρ.K k)) (isUnitGtElim ρ k a v) = r.N (fun _:σ => k) a v :=
  congrArg ENNReal.toReal (rel51 ρ k a v)
/-- 按定义，将isUnitGtElim化为并 -/
theorem matEqInl (a:ι → C) (a':ι' → C) (v:Matrix σ ι ℚ) (v':Matrix σ ι' ℚ) :
    isUnitGtElim ρ k (Sum.elim a a') (Matrix.fromCols v v') = isUnitGtElim ρ k a v ⊔ isUnitGtElim ρ k a' v' := by
  rw [isUnitGtElim, Sum.comp_elim, PreBlock.mat68, sup_sup_distrib_right]
  rfl
/-- 将relReal2化为和 -/
theorem elim28 (a:ι → C) (a':ι' → C) (v:Matrix σ ι ℚ) (v':Matrix σ ι' ℚ) :
    relReal2 ρ.M.toMSys (pow σ (ρ.K k)) (isUnitGtElim ρ k a v ⊓ isUnitGtElim ρ k a' v') =
      r.N (fun _:σ => k) a v+r.N (fun _:σ => k) a' v' -
        r.N (fun _:σ => k) (Sum.elim a a') (Matrix.fromCols v v') := by
  have hT := relNe11 ρ k (Sum.elim a a') (Matrix.fromCols v v')
  rw [matEqInl] at hT
  rw [add205 hT (sumRangeLe ..) (sumRangeLe ..) le_sup_left le_sup_right, ← matEqInl, eNNRealToRealGt, eNNRealToRealGt,
    eNNRealToRealGt]
/-- 按定义，把isUnitGtElim化为pow -/
theorem mat133 [DecidableEq σ] (c:C):isUnitGtElim ρ k (fun _:σ => c) 1 = pow σ (ρ.U c ⊔ ρ.K k) := by
  rw [leSupLeEq, ← mat65 (ρ.U c)]
  rfl
end span
/-- 将r.N化为积 -/
theorem card54 {C R:Type} [Preorder C] [Preorder R] (r:PreTag C R) (k:R) (c:C) (σ:Type) [Fintype σ]
    [DecidableEq σ]:(r.N (fun _:σ => k) (fun _:σ => c) 1:ℝ) = Fintype.card σ*r.ackMem k c := by
  obtain ⟨ρ⟩ := r.hcolsMat
  have h (τ:Type) [Fintype τ] [DecidableEq τ]:(r.N (fun _:τ => k) (fun _:τ => c) 1:ℝ) =
      Fintype.card τ*(ρ.M.rel (ρ.U c ⊔ ρ.K k) (ρ.K k)).toReal := by
    rw [← eNNRealToRealGt ρ, mat133, relReal2, ρ.M.relEqCard, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [PreTag.ackMem, h σ, h Unit, Fintype.card_unit, Nat.cast_one, one_mul]
section suppLeCard
variable {C C' R:Type} {r:CardMono (C × C') R} (ρ:MonTag r) (k:Tag R)
  {ι κ ι' κ' σ σ':Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype σ] [Fintype σ']
/-- 由isUnitGtElim构造suppLeCard -/
def suppLeCard (a:ι → Tag C) (v:Matrix σ ι ℚ) (a':ι' → Tag C') (v':Matrix σ' ι' ℚ):ρ.Sub (σ × σ') :=
  isUnitGtElim ρ k (fun i:ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v')
/-- 用suppLeCard控制pow -/
theorem leSupRightLe3 (a:ι → Tag C) (v:Matrix σ ι ℚ) (a':ι' → Tag C') (v':Matrix σ' ι' ℚ) :
    pow (σ × σ') (ρ.K k) ≤ suppLeCard ρ k a v a' v' := le_sup_right
/-- 用suppLeCard控制colImage -/
theorem scalarBd9 (a:ι → Tag C) (v:Matrix σ ι ℚ) (a':ι' → Tag C') (v':Matrix σ' ι' ℚ) (i:ι) (j:ι') :
    colImage (fun m:σ × σ' => v m.1 i*v' m.2 j) (ρ.U ((a i).mul (a' j))) ≤ suppLeCard ρ k a v a' v' :=
  scalarBd2 ρ k (fun i:ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') (i, j)
/-- 将并写作suppLeCard值 -/
theorem elim22 (a:ι → Tag C) (b:κ → Tag C) (v:Matrix σ ι ℚ) (w:Matrix σ κ ℚ) (a':ι' → Tag C')
    (v':Matrix σ' ι' ℚ) :
    suppLeCard ρ k a v a' v' ⊔ suppLeCard ρ k b w a' v' = suppLeCard ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' := by
  refine le_antisymm (sup_le (atomBd ρ k (sumRangeLe ..) fun i => ?_) (atomBd ρ k (sumRangeLe ..) fun i => ?_))
    (atomBd ρ k (le_sup_of_le_left (sumRangeLe ..)) ?_)
  · exact scalarBd9 ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inl i.1) i.2
  · exact scalarBd9 ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inr i.1) i.2
  · rintro ⟨i | i, j⟩
    · exact le_sup_of_le_left (scalarBd9 ρ k a v a' v' i j)
    · exact le_sup_of_le_right (scalarBd9 ρ k b w a' v' i j)
/-- 将并写作suppLeCard值 -/
theorem elim25 (a:ι → Tag C) (v:Matrix σ ι ℚ) (a':ι' → Tag C') (b':κ' → Tag C') (v':Matrix σ' ι' ℚ)
    (w':Matrix σ' κ' ℚ) :
    suppLeCard ρ k a v a' v' ⊔ suppLeCard ρ k a v b' w' = suppLeCard ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') := by
  refine le_antisymm (sup_le (atomBd ρ k (sumRangeLe ..) fun i => ?_) (atomBd ρ k (sumRangeLe ..) fun i => ?_))
    (atomBd ρ k (le_sup_of_le_left (sumRangeLe ..)) ?_)
  · exact scalarBd9 ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inl i.2)
  · exact scalarBd9 ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inr i.2)
  · rintro ⟨i, j | j⟩
    · exact le_sup_of_le_left (scalarBd9 ρ k a v a' v' i j)
    · exact le_sup_of_le_right (scalarBd9 ρ k a v b' w' i j)
end suppLeCard
/-- 线性组合估计和的上界 -/
theorem elimLeAdd {C R:Type} (r:CardMono C R) (k:Tag R) {c₀:C} (hc: ∀ c, r.TagMat c c₀) {ι σ:Type}
    [Fintype ι] [Fintype σ] [DecidableEq σ] (a:ι → C) (v:Matrix σ ι ℚ) {c:ℝ} (h0:0 ≤ c) :
    (r.N (fun _:σ => k) (Sum.elim (fun i => ⟨a i, c⟩) fun _:σ => ⟨c₀, 0⟩) (Matrix.fromCols v 1):ℝ) +
        r.N (fun _:σ => k) (fun i => ⟨a i, 0⟩) v ≤
      r.N (fun _:σ => k) (fun i => ⟨a i, c⟩) v+r.N (fun _:σ => k) (fun _:σ => ⟨c₀, 0⟩) 1 := by
  obtain ⟨ρ⟩ := r.hcolsMat
  have high:isUnitGtElim ρ k (fun i => ⟨a i, 0⟩) v ≤ isUnitGtElim ρ k (fun i => ⟨a i, c⟩) v :=
    atomBd ρ k (sumRangeLe ..) fun i =>
      (scalarInc _ (ρ.monotone7 (show (⟨a i, 0⟩:Tag C) ≤ ⟨a i, c⟩ from ⟨rfl, h0⟩))).trans
        (scalarBd2 ρ k (fun i => ⟨a i, c⟩) v i)
  have plain:isUnitGtElim ρ k (fun i => ⟨a i, 0⟩) v ≤ isUnitGtElim ρ k (fun _:σ => ⟨c₀, 0⟩) 1 := by
    refine atomBd ρ k (sumRangeLe ..) fun i => (scalarBd ..).trans ?_
    rw [mat133]
    simpa [MonTag.low] using spanBd2 (ι := σ) (ρ.lowBd2 (hc (a i)) 0 fun _:Unit => k)
  have meet := eNNRealToRealMonoLe_2 (le_inf high plain)
    (ne_top_of_le_ne_top (relNe11 ρ k _ v) (ρ.M.relBd3 inf_le_left _))
  rw [elim28, eNNRealToRealGt] at meet
  linarith
end APF.FlatR.KroneckerTag
end
end

/- P.M24852 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
/-- 按条件分段定义evalIffEvalIff -/
abbrev evalIffEvalIff (x:PathP BinIdx) (y:ℝ):PathP BinIdx := if y ≤ 0 then PathP.zero else x.dilate y
/-- 定义TagH -/
def TagH (I:Finset BinIdx) (x:PathP BinIdx):Prop := x.IsNonnegativeFil ∧ x.IsFilOn I
/-- 定义valBd22 -/
def valBd22 (I:Finset BinIdx) (x:PathP BinIdx):ℝ := √(PathP.entProfilePair I x x)
/-- 要求MatTag含mat95及move -/
structure MatTag (r:CardMono (PathP BinIdx) (PathP BinIdx)):Prop where
  mat95:r.LocSm2
  move: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag (PathP BinIdx)) (a:ι → Tag (PathP BinIdx))
    (m:Matrix κ ι ℚ) (g:Equiv.Perm (SampSpace BinIdx)), (∀ k, (b k).c.IsNonnegativeFil) → (∀ i, (a i).c.IsNonnegativeFil) → IsRenaming g →
    r.N (Tag.map (PathP.move g) ∘ b) (Tag.map (PathP.move g) ∘ a) m = r.N b a m
  chain: ∀ (I:Finset BinIdx) (x:Bool → PathP BinIdx), (∀ j, (x j).IsNonnegativeFil) → PathP.OnChain I (x false) (x true) →
    EuclideanInner r (fun j => evalIffEvalIff (x j)) (fun j => evalIffEvalIff (x j)) fun j j' => PathP.entProfilePair I (x j) (x j')
  add: ∀ (I I':Finset BinIdx) (x x':PathP BinIdx), TagH I x → TagH I' x' → Disjoint I I' →
    EuclideanInner r (fun j => evalIffEvalIff (![x, x', x.add x'] j)) (fun j => evalIffEvalIff (![x, x', x.add x'] j))
      !![PathP.entProfilePair I x x, 0, PathP.entProfilePair I x x;
        0, PathP.entProfilePair I' x' x', PathP.entProfilePair I' x' x';
        PathP.entProfilePair I x x, PathP.entProfilePair I' x' x', PathP.entProfilePair I x x+PathP.entProfilePair I' x' x']
/-- InjTag含C及R -/
structure InjTag (r₀:CardMono (PathP BinIdx) (PathP BinIdx)) (I:Finset BinIdx):Type 1 where
  C:Type
  R:Type
  r:CardMono C R
  pc:PathP BinIdx → C
  pr:PathP BinIdx → R
  injectiveIdentity:PathP BinIdx → ℝ → C
  sτ:PathP BinIdx → ℝ → R
  mat95:r.LocSm2
  agree: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag (PathP BinIdx)) (a:ι → Tag (PathP BinIdx))
    (m:Matrix κ ι ℚ), (∀ k, TagH I (b k).c) → (∀ i, TagH I (a i).c) →
    r.N (Tag.map pr ∘ b) (Tag.map pc ∘ a) m = r₀.N b a m
  source: ∀ x b, TagH I x → 0 < valBd22 I x →
    BelowKill r (pc PathP.zero) (fun y => pr (evalIffEvalIff x y)) (valBd22 I x) b (injectiveIdentity x b)
  target: ∀ x b, TagH I x → 0 < valBd22 I x →
    BelowKill2 r (pr PathP.zero) (fun y => pc (evalIffEvalIff x y)) (valBd22 I x) b (sτ x b)
  extendEqExp: ∀ {ι ρ:Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a:ι → C) (v:Matrix ρ ι ℚ) (c:ℝ), 0 ≤ c →
    (∀ i, a i = pc PathP.zero ∨ ∃ x b, TagH I x ∧ 0 < valBd22 I x ∧ a i = injectiveIdentity x b) →
    (r.N (fun _:ρ => ⟨pr PathP.zero, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _:ρ => ⟨pc PathP.zero, 0⟩)
        (Matrix.fromCols v 1):ℝ) =
      (Real.exp c-1)*r.N (fun _:ρ => ⟨pr PathP.zero, 0⟩) (fun i => ⟨a i, 0⟩) v+Fintype.card ρ
  evalIff20: ∀ {κ ρ:Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] (b:κ → R) (v:Matrix κ ρ ℚ) (c:ℝ), 0 ≤ c →
    (∀ k, b k = pr PathP.zero ∨ ∃ x β, TagH I x ∧ 0 < valBd22 I x ∧ b k = sτ x β) →
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _:ρ => ⟨pr PathP.zero, 0⟩) (fun _:ρ => ⟨pc PathP.zero, 0⟩)
        (Matrix.fromRows v 1):ℝ) =
      (Real.exp c-1)*r.N (fun k => ⟨b k, 0⟩) (fun _:ρ => ⟨pc PathP.zero, 0⟩) v+Fintype.card ρ
/-- MatMat含A及B -/
structure MatMat (r₀:CardMono (PathP BinIdx) (PathP BinIdx)) (I I':Finset BinIdx):Type 1 where
  A:InjTag r₀ I
  B:InjTag r₀ I'
  r:CardMono (A.C × B.C) (A.R × B.R)
  mat95:r.LocSm2
  mul: ∀ {ι κ ι' κ':Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b:κ → Tag A.R) (a:ι → Tag A.C)
    (m:Matrix κ ι ℚ) (b':κ' → Tag B.R) (a':ι' → Tag B.C) (m':Matrix κ' ι' ℚ),
    r.N (fun k:κ × κ' => (b k.1).mul (b' k.2)) (fun i:ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = A.r.N b a m*B.r.N b' a' m'
  agree: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag (PathP BinIdx × PathP BinIdx))
    (a:ι → Tag (PathP BinIdx × PathP BinIdx)) (m:Matrix κ ι ℚ), (∀ k, TagH I (b k).c.1 ∧ TagH I' (b k).c.2) →
    (∀ i, TagH I (a i).c.1 ∧ TagH I' (a i).c.2) →
    r.N (Tag.map (Prod.map A.pr B.pr) ∘ b) (Tag.map (Prod.map A.pc B.pc) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m
  evalIff25: ∀ x b u', TagH I x → 0 < valBd22 I x → r.TagMat (A.injectiveIdentity x b, u') (A.pc PathP.zero, u')
  evalIff28: ∀ x b u, TagH I' x → 0 < valBd22 I' x → r.TagMat (u, B.injectiveIdentity x b) (u, B.pc PathP.zero)
  extendEvalIff2: ∀ x b τ', TagH I x → 0 < valBd22 I x → r.TagMat2 (A.sτ x b, τ') (A.pr PathP.zero, τ')
  extendEvalIff3: ∀ x b τ, TagH I' x → 0 < valBd22 I' x → r.TagMat2 (τ, B.sτ x b) (τ, B.pr PathP.zero)
/-- 由ρ.evRange构造sub75 -/
abbrev sub75 {r:CardMono (PathP BinIdx) (PathP BinIdx)} (ρ:MonTag r) (x:PathP BinIdx) (c b:ℝ):ρ.Sub Unit :=
  ρ.evRange ⟨PathP.zero, 0⟩ (evalIffEvalIff x) c b
/-- EvalIffTag含W及F -/
structure EvalIffTag {r:CardMono (PathP BinIdx) (PathP BinIdx)} (ρ:MonTag r) where
  W:SubRead ρ.M (ρ.U ⟨PathP.zero, 0⟩ ⊔ ρ.K ⟨PathP.zero, 0⟩) (ρ.K ⟨PathP.zero, 0⟩)
  F:PathP BinIdx → W.N.F
  step: ∀ x, x.IsNonnegativeFil → ∀ b, (F x).step b = W.read Unit (sub75 ρ x 0 b)
/-- 由r.N构造evalIff22 -/
def evalIff22 (r:CardMono (PathP BinIdx) (PathP BinIdx)) {ρ κ:Type} [Fintype ρ] [Fintype κ] (s:FCS BinIdx ρ κ) (a:ℝ):ℝ :=
  r.N (fun _:ρ => ⟨PathP.zero, 0⟩) (fun i => ⟨evalIffEvalIff (s.x i) a, a*s.β i⟩) (s.v.map (↑))
end APF.FlatR
end
end
