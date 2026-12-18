import Conjectures.Goldbach.AlreadRationalRadical.LabelledMatrixSize
import Conjectures.Goldbach.AlreadRationalRadical.LocalColumnRankConditions
import Conjectures.Goldbach.AlreadRationalRadical.PrimeScaleSelection
import Conjectures.Goldbach.AlreadRationalRadical.IntegerWittEvaluation

/-! 在模素数多项式的公共零点上提升坐标，将系数支撑和秩约束纳入根基估计。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M09223 -/
section
namespace Arithmetic.RationalAbc
open E
/-- 用幂定义towerSz2 -/
def towerSz2 (a s n k:ℕ):ℕ := (2*k+2)^((4*s+14)*((2*s+3)*a*n)+10*(s+2))
/-- 用幂定义ar16 -/
def ar16 (F:ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k:ℕ):ℕ :=
  (10^4*k^8*(F ((4*s+2)*a) s n (1000*k^8)+1))^2
/-- 取depthSz为4*j-j/11-2 -/
def depthSz (j:ℕ):ℕ := 4*j-j/11-2
/-- 取depth为2^depthSz j -/
def depth (j:ℕ):ℕ := 2^depthSz j
/-- 取injOnNe为600*j -/
def injOnNe (j:ℕ):ℕ := 600*j
/-- 取mvPE为40*(depth j+1)^2 -/
def mvPE (j:ℕ):ℕ := 40*(depth j+1)^2
/-- 用积定义depthSzSz -/
def depthSzSz (j:ℕ):ℕ := 10*mvPE j*(2*depthSz j+5)
/-- 用和定义szDepth -/
def szDepth (j:ℕ):ℕ := 2*depthSzSz j+77*mvPE j
/-- 由minSize构造size -/
def size (j:ℕ):ℕ := minSize (injOnNe j) (szDepth j) (WittVan.fac5 2 (depth j) (szDepth j))
/-- 用和定义logCutoff -/
def logCutoff (B:ℕ → ℕ → ℕ → ℕ → ℕ) (j:ℕ):ℕ := B (3*injOnNe j+5) 2 (depth j+1) (size j)+2
end Arithmetic.RationalAbc
noncomputable section
namespace Arithmetic.RationalAbc
open E APF
/-- 要求有理数域中传递C条件 -/
def UnifBudget (C: ∀ (ι κ φ:Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F:ℕ → ℕ → ℕ → ℕ → ℕ):Prop :=
  ∀ (ι κ φ:Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k:ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (F a s n k) (F a s n k)
/-- 验证有理数域的UnifBudget -/
def Card2:Prop := ∀ F, UnifBudget PairwiseIsCoprime F → UnifBudget IntegerPrimeVanishingCriterion (ar16 F)
/-- 定义CardLog2 -/
def CardLog2:Prop := ∀ h t:ℕ, 1000 ≤ t →
  ChartPoly.ParTest 3 (2^h) (10*t*(2*h+5)) (5*t) (2*(10*t*(2*h+5))+77*t) (20*t/Real.log 2)
/-- 验证和满足IsFirstAdmissible -/
def DepthDepth:Prop := ∀ j:ℕ, 2 ≤ j → IsFirstAdmissible j (injOnNe j) (depth j) (depthSzSz j) (szDepth j) ∧ 1000 ≤ mvPE j ∧
  3*injOnNe j+5 ≤ size j ∧ depth j+1 ≤ size j
/-- 要求LogAbove j (logCutoff B j) -/
def CardSz:Prop := CardLog2 → DepthDepth → CardFac → PlacePlace →
  ∀ B, UnifBudget IntegerPrimeVanishingCriterion B → ∀ j, 2 ≤ j → LogAbove j (logCutoff B j)
/-- 要求size j≤2^(48*j*(depth j+1)) -/
def SzDepth:Prop := ∀ j:ℕ, 2 ≤ j → size j ≤ 2^(48*j*(depth j+1))
/-- 给出有理数域条件 -/
def NaturalInequalityAtOfLogRadicalBound:Prop := ∀ n B x:ℕ, B ≤ AbcStatement.tower 2 x → LogAbove (n+2) B →
  AbcStatement.NaturalInequalityAt (1/(n+1)) (AbcStatement.tower 3 (x+1):ℕ)
/-- 用积控制差 -/
def CoprimeLogb (A C:ℝ):Prop := ∀ a b c:ℕ, 0 < a → 0 < b → a.Coprime b → a+b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c-Real.log (AbcStatement.naturalRadical (a*b*c)) ≤
    A*Real.log c/(Real.logb 2 (Real.logb 2 (Real.logb 2 c))-C)
/-- 要求A (A+C+1:ℕ)满足CoprimeLogb -/
def AbcTower3:Prop := ∀ A C:ℕ, 0 < A → (∀ j, 2 ≤ j → ∃ B ≤ AbcStatement.tower 2 (A*j+C), LogAbove j B) →
  CoprimeLogb A (A+C+1:ℕ)
end Arithmetic.RationalAbc
end
end

/- P.M12122 -/
section
namespace ExpBd.EffIneq.RationalAbc
open Arithmetic.RationalAbc
open Arithmetic
open Real
/-- 用harmonic控制4.7282:ℝ -/
private lemma harmonicBd2:(4.7282:ℝ) ≤ (harmonic 63:ℝ) := by
  have h:(47282/10000:ℚ) ≤ harmonic 63 := by
    simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h':((47282/10000:ℚ):ℝ) ≤ (harmonic 63:ℝ) := Rat.cast_le.mpr h
  push_cast at h'
  linarith
/-- 用harmonic控制对数 -/
private lemma logLeHarmonic (m:ℕ) (hm:1 ≤ m) :
    Real.log m+0.5693 ≤ (harmonic m:ℝ) := by
  have h1 := eulerMascheroniSeq_lt_eulerMascheroniSeq' 63 m
  have h2:eulerMascheroniSeq' m = (harmonic m:ℝ)-Real.log m := by
    simp [eulerMascheroniSeq', show m ≠ 0 by omega]
  have h3:eulerMascheroniSeq 63 = (harmonic 63:ℝ)-6*Real.log 2 := by
    rw [eulerMascheroniSeq]
    have:((63:ℕ):ℝ)+1 = 2^6 := by norm_num
    rw [this, Real.log_pow]
    norm_num
  have h4 := harmonicBd2
  have h5 := Real.log_two_lt_d9
  linarith
/-- 由hy推得exp89 -/
private lemma exp89 :
    0 < Real.exp (-Real.log 2/4) ∧ Real.exp (-Real.log 2/4)^4 = 1/2 ∧
      Real.exp (-Real.log 2/4) ≤ 0.841 := by
  set y := Real.exp (-Real.log 2/4) with hy
  have hpos:0 < y := Real.exp_pos _
  have h4:y^4 = 1/2 := by
    rw [hy, ← Real.exp_nat_mul]
    have:((4:ℕ):ℝ)*(-Real.log 2/4) = -Real.log 2 := by push_cast; ring
    rw [this, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  refine ⟨hpos, h4, ?_⟩
  by_contra hlt
  replace hlt := not_le.mp hlt
  have:(0.841:ℝ)^4 < y^4 := by gcongr
  rw [h4] at this
  norm_num at this
/-- 用对数控制指数 -/
private lemma logBd72 :
    -Real.log (1-Real.exp (-Real.log 2/4)) ≤ 8/3*Real.log 2 := by
  obtain ⟨hpos, -, hle⟩ := exp89
  set y := Real.exp (-Real.log 2/4)
  have hb:(0.159:ℝ) ≤ 1-y := by linarith
  have diffExp:Real.log 0.159 ≤ Real.log (1-y) := Real.log_le_log (by norm_num) hb
  have hc:(1/256:ℝ) ≤ 0.159^3 := by norm_num
  have hl:Real.log (1/256) ≤ Real.log ((0.159:ℝ)^3) := Real.log_le_log (by norm_num) hc
  rw [Real.log_pow, one_div, Real.log_inv, show (256:ℝ) = 2^8 by norm_num, Real.log_pow] at hl
  push_cast at hl
  linarith
/-- 构造ChartPoly.ParTest所需见证 -/
theorem expLogBd:CardLog2 := by
  intro h t ht
  obtain ⟨hy0, hy4Aux, hMaxBd3⟩ := exp89
  have hX := logBd72
  set y := Real.exp (-Real.log 2/4) with hy
  set L := Real.log 2 with hL
  have hL0Aux:0.6931471803 < L := Real.log_two_gt_d9
  have hL1Aux:L < 0.6931471808 := Real.log_two_lt_d9
  have normAddLe:(1000:ℝ) ≤ t := by exact_mod_cast ht
  set T:ℝ := 20*t/L with hT
  have hAddOrderOfEqN:T*L = 20*t := by rw [hT]; field_simp
  have hT0Aux:0 < T := by positivity
  have hH:(h:ℝ)*L+0.5693 ≤ (harmonic (2^h):ℝ) := by
    have := logLeHarmonic (2^h) Nat.one_le_two_pow
    push_cast at this
    rwa [Real.log_pow] at this
  have hi:Real.exp (-((5*t:ℕ):ℝ)/T) = y := by
    rw [hy]; congr 1; push_cast; rw [hT]; field_simp; ring
  have hD:((2^h:ℕ):ℝ)*Real.exp (-((10*t*(2*h+5):ℕ):ℝ)/T) = y^10 := by
    have e1: -((10*t*(2*h+5):ℕ):ℝ)/T = ((4*h+10:ℕ):ℝ)*(-L/4) := by
      push_cast; rw [hT]; field_simp; ring
    rw [e1, Real.exp_nat_mul, ← hy, pow_add, pow_mul, hy4Aux]
    push_cast
    rw [← mul_assoc, ← mul_pow]
    norm_num
  have hTi:T/((5*t:ℕ):ℝ) = 4/L := by
    push_cast; rw [hT]; field_simp; ring
  unfold ChartPoly.ParTest ChartPoly.expLog2
  rw [← mul_assoc, hD, hi, hTi]
  set X := -Real.log (1-y)
  set MvPolynomialIsHomogeneousCondition := (harmonic (2^h):ℝ)
  have iso8: -T*Real.log (1-y) ≤ 160*t/3 := by
    have:T*X ≤ T*(8/3*L) := mul_le_mul_of_nonneg_left hX hT0Aux.le
    have e: -T*Real.log (1-y) = T*X := by ring
    rw [e]; nlinarith
  have hTsubH:20*t*h+20*t*0.5693/L ≤ T*MvPolynomialIsHomogeneousCondition := by
    have:T*((h:ℝ)*L+0.5693) ≤ T*MvPolynomialIsHomogeneousCondition := mul_le_mul_of_nonneg_left hH hT0Aux.le
    have e:T*((h:ℝ)*L+0.5693) = 20*t*h+20*t*0.5693/L := by
      rw [hT]; field_simp
    linarith
  have hLeTrans50:y^10 ≤ 0.17683 := by
    have e:y^10 = y^2/4 := by
      have:y^10 = (y^4)^2*y^2 := by ring
      rw [this, hy4Aux]; ring
    rw [e]
    have:y^2 ≤ 0.841^2 := by gcongr
    linarith
  have hPow309:0 ≤ y^10 := by positivity
  have hu:4/L ≤ 5.78 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hcu:16.42*t ≤ 20*t*0.5693/L := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hprodA:y^10*(-T*Real.log (1-y)+4/L) ≤ 0.17683*(160*t/3+5.78) := by
    apply mul_le_mul hLeTrans50 (by linarith) _ (by norm_num)
    have:0 ≤ X := by
      have:Real.log (1-y) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      simp only [X]; linarith
    have:0 < 4/L := by positivity
    nlinarith
  push_cast
  nlinarith
end ExpBd.EffIneq.RationalAbc
end

/- P.M58480 -/
section
namespace ExpBd.EffIneq.RationalAbc
open Arithmetic.RationalAbc
open Arithmetic
/-- 展开证整数运算证明depthBd2 -/
private lemma depthBd2 {j:ℕ} (hj:2 ≤ j) :
    6 ≤ depthSz j ∧ depthSz j+2 ≤ 4*j ∧ j ≤ depthSz j := by
  unfold depthSz; omega
/-- 整数运算得2*L+5≤2^(L+3) -/
private lemma addLePow55 (L:ℕ):2*L+5 ≤ 2^(L+3) := by
  have h := Nat.lt_two_pow_self (n := L)
  have h1:1 ≤ 2^L := Nat.one_le_two_pow
  rw [pow_add]; omega
/-- 用2^(3*L+16)控制和 -/
private lemma degLeDeg (L:ℕ) :
    2*(10*(40*(2^L+1)^2)*(2*L+5))+77*(40*(2^L+1)^2) ≤ 2 ^
        (3*L+16) := by
  have h1:1 ≤ 2^L := Nat.one_le_two_pow
  have hU:40*(2^L+1)^2 ≤ 2^(2*L+8) := by
    have:2^L+1 ≤ 2^(L+1) := by rw [pow_succ]; omega
    calc 40*(2^L+1)^2 ≤ 2^6*(2^(L+1))^2 := by gcongr; norm_num
      _ = 2^(2*L+8) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hA:20*(2*L+5)+77 ≤ 2^(L+8) := by
    have := addLePow55 L
    rw [pow_add] at this ⊢; omega
  calc 2*(10*(40*(2^L+1)^2)*(2*L+5))+77*(40*(2^L+1)^2)
      = 40*(2^L+1)^2*(20*(2*L+5)+77) := by ring
    _ ≤ 2^(2*L+8)*2^(L+8) := Nat.mul_le_mul hU hA
    _ = 2^(3*L+16) := by rw [← pow_add]; ring_nf
/-- 用2的幂控制WittVan.fac5 -/
private lemma facLePow15 (L N:ℕ) (hN:N ≤ 2^(3*L+16)) :
    WittVan.fac5 2 (2^L) N ≤ 2^((4*L+19)*(2*2^L+1)) := by
  unfold WittVan.fac5
  have h1:1 ≤ 2^L := Nat.one_le_two_pow
  have h2:1 ≤ 2^(3*L+16) := Nat.one_le_two_pow
  have e1:2^(3*L+17) = 2*2^(3*L+16) := by ring
  have e2:2^(L+3) = 8*2^L := by ring
  have e3A:2*2^L = 2^(L+1) := by ring
  have hN1:N+1 ≤ 2^(3*L+17) := by omega
  have ha:2*(2^L+1)+2 ≤ 2^(L+3) := by omega
  have hf:(2*2^L).factorial ≤ 2^((L+1)*(2*2^L)) := by
    calc (2*2^L).factorial ≤ (2*2^L)^(2*2^L) := Nat.factorial_le_pow _
      _ = 2^((L+1)*(2*2^L)) := by rw [pow_mul 2 (L+1), ← e3A]
  have hp:(N+1)^(2*2^L) ≤ (2^(3*L+17))^(2*2^L) := Nat.pow_le_pow_left hN1 _
  calc (2*(2^L+1)+2)*N*(2*2^L).factorial*(N+1)^(2*2^L)
      ≤ 2^(L+3)*2^(3*L+16)*2^((L+1)*(2*2^L))*(2^(3*L+17)) ^
          (2*2^L) := by
        gcongr
    _ = 2^(L+3+(3*L+16)+(L+1)*(2*2^L)+(3*L+17)*(2*2^L)) := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2^((4*L+19)*(2*2^L+1)) := Nat.pow_le_pow_right
        (by norm_num) (by ring_nf; omega)
/-- 推出size j≤2^(48*j*(depth j+1)) -/
theorem cardA:SzDepth := by
  intro j hj
  obtain ⟨h6Aux, h4, hjL⟩ := depthBd2 hj
  have hN := degLeDeg (depthSz j)
  have hs:size j = (600*j+2)^3*(2*(10*(40*(2^depthSz j+1)^2) *
      (2*depthSz j+5)) +
      77*(40*(2^depthSz j+1)^2)+1)+4*WittVan.fac5 2 (2^depthSz j)
      (2*(10*(40*(2^depthSz j+1)^2)*(2*depthSz j+5))+77 *
          (40*(2^depthSz j+1)^2))+2 :=
    rfl
  rw [hs, show depth j = 2^depthSz j from rfl]
  generalize 2*(10*(40*(2^depthSz j+1)^2)*(2*depthSz j+5)) +
    77*(40*(2^depthSz j+1)^2) = N at hN ⊢
  generalize depthSz j = L at *
  have hκ := facLePow15 L N hN
  have h1:1 ≤ 2^L := Nat.one_le_two_pow
  have hBlockTriangularEqBy:L < 2^L := Nat.lt_two_pow_self
  have e1:2^(3*L+17) = 2*2^(3*L+16) := by ring
  have e2:2^(L+10) = 1024*2^L := by ring
  have h2:1 ≤ 2^(3*L+16) := Nat.one_le_two_pow
  have hN1:N+1 ≤ 2^(3*L+17) := by omega
  have hr:600*j+2 ≤ 2^(L+10) := by omega
  have hE:6*L+47 ≤ (4*L+19)*(2*2^L+1) := by nlinarith
  have hF:(4*L+19)*(2*2^L+1)+3 ≤ 48*j*(2^L+1) := by
    generalize 2^L = d at *
    have hDifferentiableBd:6*d ≤ L*d := Nat.mul_le_mul_right d h6Aux
    have hAddEqMulLeMulRight_2:(L+2)*(d+1) ≤ 4*j*(d+1) := Nat.mul_le_mul_right (d+1) h4
    nlinarith
  have finsuppSingle_53:(600*j+2)^3*(N+1) ≤ 2^((4*L+19)*(2*2^L+1)) :=
    calc (600*j+2)^3*(N+1) ≤ (2^(L+10))^3*2^(3*L+17) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hr 3) hN1
      _ = 2^(6*L+47) := by
        have h:(L+10)*3+(3*L+17) = 6*L+47 := by ring
        rw [← pow_mul, ← pow_add, h]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hE
  have hF1Aux:1 ≤ 2^((4*L+19)*(2*2^L+1)) := Nat.one_le_two_pow
  have e3A:2^((4*L+19)*(2*2^L+1)+3) = 8*2 ^
      ((4*L+19)*(2*2^L+1)) := by ring
  calc _ ≤ 2^((4*L+19)*(2*2^L+1)+3) := by omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hF
end ExpBd.EffIneq.RationalAbc
end

/- P.M77181 -/
section
namespace ExpBd.EffIneq.RationalAbc
open Arithmetic.RationalAbc
/-- 清分母时用Real.log c控制tower -/
private lemma abcLeLog9 (n c:ℕ) (hc:4 ≤ c)
    (hx:(n:ℝ)+1 ≤ Real.logb 2 (Real.logb 2 (Real.logb 2 c))) :
    (AbcStatement.tower 2 n:ℝ) ≤ Real.log c := by
  have hc0:(0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hL1Aux:(2:ℝ) ≤ Real.logb 2 c := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hc0]
    norm_num
    exact_mod_cast hc
  have hLogbEqLogbPos:0 < Real.logb 2 (Real.logb 2 c) := Real.logb_pos one_lt_two (by linarith)
  have h2:(2:ℝ)^(((n+1:ℕ):ℝ)) ≤ Real.logb 2 (Real.logb 2 c) := by
    rw [← Real.le_logb_iff_rpow_le one_lt_two hLogbEqLogbPos]
    push_cast
    exact hx
  rw [Real.rpow_natCast] at h2
  have h3:(2:ℝ)^(((2^(n+1):ℕ):ℝ)) ≤ Real.logb 2 c := by
    rw [← Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
    push_cast
    exact h2
  rw [Real.rpow_natCast] at h3
  have hM:AbcStatement.tower 2 n = 2^2^n := by simp [AbcStatement.tower]
  have hsq:(2:ℝ)^2^(n+1) = ((2:ℝ)^2^n)^2 := by
    rw [pow_succ, pow_mul]
  have hM2:(2:ℝ) ≤ (2:ℝ)^2^n := by
    calc (2:ℝ) = 2^1 := by norm_num
      _ ≤ 2^2^n := pow_le_pow_right₀ (by norm_num) (Nat.one_le_two_pow)
  have diffExp:Real.log c = Real.log 2*Real.logb 2 c := by
    rw [← Real.log_div_log]
    field_simp
  have hl2Aux:(1/2:ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  rw [hM, diffExp]
  push_cast
  rw [hsq] at h3
  nlinarith [mul_le_mul_of_nonneg_left h3 (le_of_lt (lt_trans (by norm_num) hl2Aux))]
/-- A (A+C+1:ℕ)满足CoprimeLogb -/
theorem logLogPos:AbcTower3 := by
  intro A C hA hradAux a b c ha hb hab habc hc hx
  have hc1:(1:ℝ) < c := by exact_mod_cast (show 1 < c by omega)
  have hLogCard:0 < Real.log c := Real.log_pos hc1
  have hLogEqLogNatCastNonneg_4:0 ≤ Real.log (AbcStatement.naturalRadical (a*b*c)) := Real.log_natCast_nonneg _
  have hA':(0:ℝ) < A := by exact_mod_cast hA
  set x := Real.logb 2 (Real.logb 2 (Real.logb 2 (c:ℝ))) with hxdef
  have hd:0 < x-((A+C+1:ℕ):ℝ) := by linarith
  rw [le_div_iff₀ hd]
  set j := ⌊(x-C-1)/A⌋₊ with hJInvEqPow
  have hkeyAux:x-((A+C+1:ℕ):ℝ) < A*j := by
    have := (div_lt_iff₀ hA').1 (Nat.lt_floor_add_one ((x-C-1)/A))
    push_cast
    linarith
  rcases lt_or_ge j 2 with hj | hj
  · have hj1:(j:ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hj
    have hxA:x-((A+C+1:ℕ):ℝ) ≤ A := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hxA hLogCard.le,
      mul_le_mul_of_nonneg_right (show Real.log c-Real.log
          (AbcStatement.naturalRadical (a*b*c)) ≤ Real.log c by linarith)
        hd.le]
  · obtain ⟨B, hB, hR⟩ := hradAux j hj
    have hfl:(j:ℝ) ≤ (x-C-1)/A := Nat.floor_le
        (div_nonneg (by push_cast at hx; linarith) hA'.le)
    have hn:((A*j+C:ℕ):ℝ)+1 ≤ x := by
      have := (le_div_iff₀ hA').1 hfl
      push_cast
      linarith
    have hLog73:(B:ℝ) ≤ Real.log c :=
      le_trans (by exact_mod_cast hB) (abcLeLog9 (A*j+C) c hc hn)
    have hR' := hR a b c ha hb hab habc hLog73
    have hjposA:(0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have e:(1-1/(j:ℝ))*Real.log c*j = Real.log c*j-Real.log c := by
      field_simp
    have hDj:(Real.log c-Real.log (AbcStatement.naturalRadical (a*b*c)))*j < Real.log c := by
      nlinarith [mul_lt_mul_of_pos_right hR' hjposA]
    rcases le_or_gt (Real.log c-Real.log (AbcStatement.naturalRadical (a*b*c))) 0 with hD | hD
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hD hd.le]
    · nlinarith [mul_le_mul_of_nonneg_left hkeyAux.le hD.le, mul_le_mul_of_nonneg_left hDj.le hA'.le]
end ExpBd.EffIneq.RationalAbc
end

/- P.M86911 -/
section
namespace ExpBd.EffIneq.RationalAbc
open Arithmetic.RationalAbc
/-- 用(4:ℝ)^B控制指数 -/
private lemma exppow (B:ℕ):Real.exp B ≤ (4:ℝ)^B := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) B
/-- 用tower控制4^B -/
private lemma fourTower (B x:ℕ) (hB:B ≤ AbcStatement.tower 2 x) :
    4^B ≤ AbcStatement.tower 3 (x+1) := by
  have hB':B ≤ 2^2^x := by simpa [AbcStatement.tower] using hB
  have h1:2 ≤ 2^2^x :=
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^2^x := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have h2:2^2^(x+1) = 2^2^x*2^2^x := by rw [pow_succ, pow_mul, sq]
  have hT:2*B ≤ 2^2^(x+1) := by rw [h2]; nlinarith
  simp only [AbcStatement.tower]
  calc 4^B = 2^(2*B) := by rw [pow_mul]; norm_num
    _ ≤ 2^2^2^(x+1) := Nat.pow_le_pow_right (by norm_num) hT
/-- 由mul_assoc推得abcAbove -/
theorem abcAbove:NaturalInequalityAtOfLogRadicalBound := by
  intro n B x hB hradAux a b c ha hb hab hc
  set R:ℕ := AbcStatement.naturalRadical (a*b*c) with hR
  set K:ℕ := AbcStatement.tower 3 (x+1) with hLog4
  have hc0:(0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hR0Aux:0 < R := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hR1:(1:ℝ) ≤ R := by exact_mod_cast hR0Aux
  have hε:(0:ℝ) ≤ 1/((n:ℝ)+1) := by positivity
  have hpowA:(1:ℝ) ≤ (R:ℝ)^(1+1/((n:ℝ)+1)) :=
    Real.one_le_rpow hR1 (by linarith)
  have hK:(4:ℝ)^B ≤ (K:ℝ) := by exact_mod_cast fourTower B x hB
  have hK1:(1:ℝ) ≤ (K:ℝ) := (one_le_pow₀ (by norm_num)).trans hK
  have hc:(c:ℝ) ≤ (R:ℝ)^(1+1/((n:ℝ)+1)) ∨ (c:ℝ) ≤ K := by
    rcases lt_or_ge (Real.log c) B with hlt | hgeAux
    · right
      have h1:(c:ℝ) < Real.exp B := (Real.log_lt_iff_lt_exp hc0).1 hlt
      linarith [exppow B]
    · left
      have h := hradAux a b c ha hb hab hc hgeAux
      push_cast at h
      have hidAux:(1+1/((n:ℝ)+1))*(1-1/((n:ℝ)+2)) = 1 := by
        field_simp
        ring
      have diffExp:Real.log c ≤ (1+1/((n:ℝ)+1))*Real.log R :=
        calc Real.log c = (1+1/((n:ℝ)+1))*((1-1/((n:ℝ)+2))*Real.log c) := by
              rw [← mul_assoc, hidAux, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left h.le (by linarith)
      rw [← Real.log_le_log_iff hc0 (by positivity), Real.log_rpow (by positivity)]
      exact diffExp
  rcases hc with hc | hc
  · calc (c:ℝ) ≤ 1*(R:ℝ)^(1+1/((n:ℝ)+1)) := by rw [one_mul]; exact hc
      _ ≤ _ := by gcongr
  · calc (c:ℝ) ≤ K*1 := by rw [mul_one]; exact hc
      _ ≤ _ := by gcongr
end ExpBd.EffIneq.RationalAbc
end

/- P.M59357 -/
section
namespace ExpBd.EffIneq.RationalAbc
open Arithmetic.RationalAbc
open Arithmetic
/-- 展开证整数运算证明depthBd -/
private lemma depthBd (j:ℕ) (hj:2 ≤ j):4 ≤ depthSz j ∧ 86*j+11 ≤ 11 *
    (2*depthSz j+5) := by
  unfold depthSz
  omega
/-- 显式界中有16≤depth j -/
private lemma depthBd4 (j:ℕ) (hj:2 ≤ j):16 ≤ depth j :=
  calc 16 = 2^4 := by norm_num
    _ ≤ 2^depthSz j := Nat.pow_le_pow_right (by norm_num) (depthBd j hj).1
/-- 用size j控制积 -/
private lemma szLeSz (j:ℕ):(injOnNe j+2)^3*(szDepth j+1) ≤ size j := by
  unfold size minSize
  omega
/-- 验证和满足IsFirstAdmissible -/
theorem depthDepth:DepthDepth := by
  intro j hj
  have hL := (depthBd j hj).2
  have hm := depthBd4 j hj
  have htLeRk := szLeSz j
  have hs:289 ≤ (depth j+1)^2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsFirstAdmissible szDepth depthSzSz mvPE injOnNe
    generalize (depth j+1)^2 = s at hs ⊢
    generalize 2*depthSz j+5 = t at hL ⊢
    have key:j*(3092*s+1) ≤ 396*s*t := by nlinarith
    nlinarith [key]
  · unfold mvPE
    omega
  · have hr:3*injOnNe j+5 ≤ (injOnNe j+2)^3 := by
      generalize injOnNe j = r
      have h4:2^2 ≤ (r+2)^2 := Nat.pow_le_pow_left (by omega) 2
      calc 3*r+5 ≤ 2^2*(r+2) := by norm_num; omega
        _ ≤ (r+2)^2*(r+2) := Nat.mul_le_mul_right _ h4
        _ = (r+2)^3 := by ring
    have:(injOnNe j+2)^3 ≤ (injOnNe j+2)^3*(szDepth j+1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have hN:depth j+1 ≤ szDepth j+1 := by
      unfold szDepth mvPE
      nlinarith
    have:szDepth j+1 ≤ (injOnNe j+2)^3*(szDepth j+1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
end ExpBd.EffIneq.RationalAbc
end

/- P.M38351 -/
section
namespace ExpBd.EffIneq.RationalAbc
open Arithmetic.RationalAbc
open Arithmetic
/-- 推出LogAbove j (logCutoff B j) -/
theorem logbudget:CardSz := by
  intro logBd par cert tripleA B hB j hj
  obtain ⟨completionE, hunit, hsize, pr24⟩ := par j hj
  have hDepPos_3:1 ≤ depth j := Nat.one_le_two_pow
  have hT:(0:ℝ) < 20*(mvPE j:ℝ)/Real.log 2 := by
    have:(1000:ℝ) ≤ mvPE j := by exact_mod_cast hunit
    exact div_pos (by linarith) (Real.log_pos one_lt_two)
  have hcert:SpacePts (injOnNe j) (depth j) (depthSzSz j) (szDepth j)
      (WittVan.fac5 2 (depth j) (szDepth j)) :=
    cert _ _ _ (5*mvPE j) _ _ hT hDepPos_3 (by omega) (by unfold szDepth; omega)
      (logBd (depthSz j) (mvPE j) hunit)
  have hcalc := hB (EncodingVar (injOnNe j)) (Fin 3) (Place (injOnNe j)) (depth j+1) 2
    (3*injOnNe j+5) (size j)
    (by simp [Fintype.card_sum, Fintype.card_prod]; omega)
    (by simp)
    (by simp [Fintype.card_sum, Fintype.card_prod])
    (by omega) hsize (by omega) pr24 (by omega)
  refine tripleA j (injOnNe j) (depth j) (depthSzSz j) (szDepth j) _ (size j) _ (by omega)
    (by unfold injOnNe; omega) hDepPos_3 (by unfold szDepth; omega) completionE le_rfl
    (by unfold logCutoff; omega) hcert ?_
  exact IntegerPrimeVanishingCriterion.mono hcalc (by unfold logCutoff; omega) (by unfold logCutoff; omega)
end ExpBd.EffIneq.RationalAbc
end

/- P.M67108 -/
section
namespace Arithmetic.AbcPoly
/-- 用和定义sqrtLog -/
def sqrtLog (b:ℕ):ℕ := 2*Nat.sqrt (Nat.log 2 (6*b)+1)+3
/-- 用积定义logLog -/
def logLog (c n E:ℕ):ℕ := 4*2^(c*(Nat.log 2 n+2)*n^2*sqrtLog (c*n)^2) *
  (128*n^3*sqrtLog (c*n)^2*(c*n)^4*E^4)^(c*n)
/-- 通过L构造constConst2 -/
def constConst2 (L:ℕ → ℕ → ℕ) (c n E k:ℕ):ℕ := L n ((k+1)*logLog c n E^2)
/-- 取ar27为(2*k+2)^(4*s+12) -/
def ar27 (s k:ℕ):ℕ := (2*k+2)^(4*s+12)
/-- 用积定义towerSz3 -/
def towerSz3 (F:ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k:ℕ):ℕ :=
  (F ((2*s+3)*a) n (ar27 s k) (RationalAbc.towerSz2 a s n k)+1)*RationalAbc.towerSz2 a s n k
/-- 通过ar16构造towerSz -/
def towerSz (L:ℕ → ℕ → ℕ):ℕ → ℕ → ℕ → ℕ → ℕ := RationalAbc.ar16 (towerSz3 (constConst2 L))
end Arithmetic.AbcPoly
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.Ultralimits E
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
open APF.PPM.WCP (psIdl smDep5 smDep6 smDep4 valLtOne2 wittVec2 ev)
open APF.ResGeo (PFC)
section CMProps
variable {ι V:Type}
/-- 定义zMod41 -/
def zMod41 (w:V) (ws:List V) (T:Finset ι) (x:ℝ):sm6 (IhCases ι V) :=
  .sm45 (.atom (.t w T x)) (ws.map fun v => .atom (.t v T x))
/-- 逐分支定义maxSm -/
def maxSm (e:ℝ):IhCases ι V → IhCases ι V
  | .t z T θ => .t z T ((1-e)*θ-e)
  | .c ω γ => .c ω ((1-e)*γ+e)
/-- 逐分支定义maxSm2 -/
def maxSm2 (x:ℝ):IhCases ι V → Prop
  | .t _ _ θ => x ≤ θ
  | .c _ _ => True
/-- 定义srcStrictBd -/
def srcStrictBd (maxE:V → ℝ) (r:SmRules ι V):sm6 (IhCases ι V) := .atom (.t r.z r.T (maxE r.z))
/-- 要求PrimesRk含nonneg及triangle -/
structure PrimesRk [Fintype ι] [DecidableEq ι] (p:ℕ) [Fact p.Prime] (dep:ι → ℕ) (N e:ℝ) (k:ℕ)
    (y:V → ι → ℤ) (len:sm6 (IhCases ι V) → sm6 (IhCases ι V) → ℝ):Prop where
  nonneg: ∀ x x', 0 ≤ len x x'
  triangle: ∀ x x' x'', len x x'' ≤ len x x'+len x' x''
  inf_le: ∀ x x' x'', len x (x' ⊓ x'') ≤ len x x'+len x x''
  upper: ∀ (z w:V) (ws:List V) (T T':Finset ι) (a c:ℝ), T.Nonempty → T ⊆ T' →
    (∀ F ∈ smDep6 p dep (PFC p) 1 ((1+3*e)*N),
      (∀ v ∈ w :: ws, F ∈ smDep4 dep (PFC p) (wittVec2 p (PFC p) (y v)) (valLtOne2 T) ((c-a-2*e)*N)) →
      ev (PFC p) dep (wittVec2 p (PFC p) (y z)) F = 0) →
    len (.atom (.t z T' a)) (zMod41 w ws T c) ≤ 1/k
  lower: ∀ (z:V) (T:Finset ι) (a:ℝ) (K:sm6 (IhCases ι V)) (F:psIdl (PFC p) dep), T.Nonempty → 3*e ≤ a →
    K.ForAllA (IhCases.SrLam k) → saMvP2 K ≤ k → ev (PFC p) dep (wittVec2 p (PFC p) (y z)) F ≠ 0 →
    (∀ G ∈ smDep6 p dep (PFC p) 1 (3*e*N), ∃ h:F*G ∈ smDep5 p dep (PFC p) N,
      (⟨F*G, h⟩:smDep5 p dep (PFC p) N) ∈ ConstTuple.smSm3 p dep N y K) →
    1 ≤ len (.atom (.t z T a)) K
end CMProps
/-- 要求塔常数中积非空 -/
def DepCard (F:ℕ → ℕ → ℕ → ℕ):Prop :=
  ∀ {ι:Type} [Fintype ι] [DecidableEq ι] (dep:ι → ℕ) (n c E:ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ c → 4 ≤ E → ∃ s:UFRep, s.A ≤ F c n E ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F c n E*s.N ∧
    ∀ (p:ℕ) [Fact p.Prime] [NeZero p] (W:ResGeo.ResGG p) (ζ:BotCases W n) (σ:ℝ)
      (X:G.mat2 dep → ResGeo.MSS → ZMod (p^n)) {V:Type} (y:V → ι → ℤ) (k:ℕ), 0 < k →
      PPM.ValMvP ζ (σ^2) → ResGeo.LocU (fun ω α => X α ω) → ((k+1)*F c n E^2:ℕ) ≤ σ → σ^3 ≤ p →
      PrimesRk p dep ((1-1/E)*(s.N*σ)) (1/E) k y fun x x' => F c n E *
        RLat.rel (G.sub4 s ζ X σ y (x.map (maxSm (1/E)))) (G.sub4 s ζ X σ y (x'.map (maxSm (1/E))))
section IntermediateFieldCharZeroFgTopIff
variable (T:FinRules) (maxE:T.V → ℝ)
/-- 用和控制积 -/
def RulesSum3 (len:sm6 (IhCases T.ι T.V) → sm6 (IhCases T.ι T.V) → ℝ) (dp:T.V → T.ι → ℝ) (u η:ℝ):Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ*f.g).sum-r.γ-u)*len (srcStrictBd maxE r) (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ*f.g *
      (len (srcStrictBd maxE r) f.P+len (srcStrictBd maxE r) (.atom (.t r.z {f.ϖ} r.θ)))).sum+η
/-- 要求存在q满足有界条件 -/
def PrNeZero39 (s:UFRep) (m Q:ℕ) (J:ℝ):Prop :=
  ∀ M:ℤ, M ≠ 0 → intHt M ≤ m*J → ∃ q:ℕ, q.Prime ∧ ¬ (q:ℤ) ∣ M ∧ (q:ℝ) ≤ 2*J^10 ∧
    ∀ y e, AdmRules T Q J q y e → ∃ (p:ℕ) (_:Fact p.Prime) (_:NeZero p) (W:ResGeo.ResGG p) (ζ:BotCases W T.n)
      (σ:ℝ) (X:G.mat2 T.dep → ResGeo.MSS → ZMod (p^T.n)), ¬ (p:ℤ) ∣ q*M ∧ PPM.ValMvP ζ (σ^2) ∧
      ResGeo.LocU (fun ω α => X α ω) ∧ m ≤ σ ∧ σ^3 ≤ p ∧
      ∀ y', (∀ v, ZMODH q ((p:ℤ)^T.n) (y v) (e v) (y' v)) →
        RulesSum3 T maxE (fun x x' => RLat.rel (G.sub4 s ζ X σ y' x) (G.sub4 s ζ X σ y' x'))
          (fun v l => intHt (y v l)/J) 0 (1/m)
/-- 要求存在q满足有界条件 -/
def PrimeZMODCond2 (e:ℝ) (J₀ Q:ℕ):Prop :=
  ∀ J:ℝ, J₀ ≤ J → ∀ M:ℤ, M ≠ 0 → intHt M ≤ T.k*J → ∃ q:ℕ, q.Prime ∧ ¬ (q:ℤ) ∣ M ∧ (q:ℝ) ≤ 2*J^10 ∧
    ∀ y a, AdmRules T Q J q y a → ∃ (p:ℕ) (_:Fact p.Prime) (N:ℝ), ¬ (p:ℤ) ∣ q*M ∧ T.k < p ∧ T.k ≤ N ∧
      N^3 ≤ p ∧ ∀ y', (∀ v, ZMODH q ((p:ℤ)^T.n) (y v) (a v) (y' v)) → ∃ len,
        PrimesRk p T.dep N e T.k y' len ∧ RulesSum3 T maxE len (fun v l => intHt (y v l)/J) (2*e) (1/T.k)
/-- 定义RulesMax -/
def RulesMax (e:ℝ):Prop :=
  ∀ r ∈ T.rules, 2*e ≤ maxE r.z ∧ maxE r.z ≤ T.k ∧ 2*e ≤ r.θ ∧ (r.K T.o).ForAllA (maxSm2 (2*e))
end IntermediateFieldCharZeroFgTopIff
/-- 验证塔常数的PrNeZero39 -/
def MaxRed (L:ℕ → ℕ → ℕ):Prop := ∀ (T:FinRules) (maxE:T.V → ℝ) (s:UFRep) (m:ℕ) (J:ℝ),
  AtomRulesTh.OrderHypotheses T s m → (∀ r ∈ T.rules, 0 ≤ maxE r.z ∧ maxE r.z ≤ T.k) → L T.n m ≤ J → PrNeZero39 T maxE s m (L T.n m) J
/-- 验证塔常数的PrimeZMODCond2 -/
def Card10 (F:ℕ → ℕ → ℕ → ℕ → ℕ):Prop := ∀ (T:FinRules) (maxE:T.V → ℝ) (c E:ℕ), T.ArBd →
  (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ c → 4 ≤ E → RulesMax T maxE (1/E) →
  PrimeZMODCond2 T maxE (1/E) (F c T.n E T.k) (F c T.n E T.k)
/-- 要求Card10 (constConst2 L) -/
def AbcAt3:Prop := DepCard logLog → ∀ L, MaxRed L → Card10 (constConst2 L)
/-- 定义AbcAt -/
def AbcAt:Prop :=
  WittVan.PrIsCl WittVan.arIneq → ∀ F, Card10 F → RationalAbc.UnifBudget PairwiseIsCoprime (towerSz3 F)
/-- 用幂控制logCutoff -/
def Depth2:Prop := RationalAbc.SzDepth → ∀ (L:ℕ → ℕ → ℕ) (K j:ℕ), 2 ≤ j → 1 ≤ K →
  (∀ m, 2^(RationalAbc.depth j+1)^2 ≤ m → L (RationalAbc.depth j+1) m ≤ m^K) →
  RationalAbc.logCutoff (towerSz L) j ≤ 2^(2^28*j^2*(j+300)*(RationalAbc.depth j+1)^2*K)
end Arithmetic.AbcPoly
end
end

/- P.M12451 -/
section
namespace Arithmetic.AbcPoly
/-- 用幂定义ar7 -/
def ar7 (n m:ℕ):ℕ := ((100*m^3)^200*3^(100*n^2))^(E.WidthExpThry.max5 n*530)
end Arithmetic.AbcPoly
noncomputable section
namespace Arithmetic.AbcPoly
open E APF WidthExpThry
/-- 要求存在S满足各项条件 -/
def LogCard4:Prop := ∀ {A:AGG} (d:ArakDeg A), d.NumMap 2000 → ∀ (n:ℕ) (J t:ℝ) (𝔖:Finset ℝ), 0 < n →
  10^6*((ExpBd.max18 2000 n:ℝ)+1)^3 ≤ t → t^(max5 n*530) ≤ J → 5*(2*Real.log J+4)^n ≤ √t →
  (∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J) → 100*(n:ℝ)*𝔖.card ≤ t^3 → ∃ S:ExpBd.PrLog d n, ExpBd.CardSizes S (max5 n) J t ∧
    ExpBd.LogScale n (max5 n) (max5 n*530) S.rootAck J t ∧ S.sizes = 𝔖
/-- 要求存在t满足有界条件 -/
def LogAr:Prop := ∀ (n:ℕ) (Q J:ℝ), 0 < n → 1 ≤ Q → (Q*3^(100*n^2))^(max5 n*530) ≤ J →
  ∃ t:ℝ, Q ≤ t ∧ t^(max5 n*530) ≤ J ∧ 5*(2*Real.log J+4)^n ≤ √t
/-- 用tower控制logCutoff -/
def LamStmt:Prop := ∀ j:ℕ, 2 ≤ j → RationalAbc.logCutoff (towerSz ar7) j ≤ AbcStatement.tower 2 (12*j+65)
/-- 要求MaxLog→LogCard4 -/
def Ar94:Prop := MaxLog → LogCard4
/-- 要求LogAr→LogCard4→MaxRed ar7 -/
def Ar125:Prop := LogAr → LogCard4 → MaxRed ar7
/-- 验证塔常数的LamStmt -/
def AbcTower:Prop := RationalAbc.SzDepth → Depth2 → LamStmt
/-- 核验塔常数中的UnifBudget -/
theorem card9 (span:WittVan.PrIsCl WittVan.arIneq) (subfieldIff:DepCard logLog)
    (cardHne:AbcAt3) (loc:AbcAt) (evalNe2:RationalAbc.Card2) {L:ℕ → ℕ → ℕ} (rule:MaxRed L) :
    RationalAbc.UnifBudget IntegerPrimeVanishingCriterion (towerSz L) :=
  evalNe2 _ (loc span _ (cardHne subfieldIff L rule))
section
variable (idealMem: ∀ j, 2 ≤ j → RationalAbc.LogAbove j (RationalAbc.logCutoff (towerSz ar7) j)) (towerA:LamStmt)
include idealMem towerA
/-- 整数运算证明abcAt -/
theorem abcAt (nat:RationalAbc.NaturalInequalityAtOfLogRadicalBound) (n:ℕ):AbcStatement.NaturalInequalityAt (1/(n+1)) (AbcStatement.tower 3 (12*n+90):ℕ) :=
  nat n _ (12*(n+2)+65) (towerA _ (by omega)) (idealMem _ (by omega))
/-- 构造towerIdealMem的见证 -/
theorem towerIdealMem (h:RationalAbc.AbcTower3):RationalAbc.CoprimeLogb (12:ℕ) (78:ℕ) :=
  h 12 65 (by norm_num) fun j hj => ⟨_, towerA j hj, idealMem j hj⟩
end
end Arithmetic.AbcPoly
end
end

/- P.M77876 -/
section
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA E E.LeIffPrimes E.WidthExpThry
/-- 构造ExpBd.LogScale所需见证 -/
theorem containsMax {n:ℕ} {J t:ℝ} (hT:10^6*((ExpBd.max18 2000 n:ℝ)+1)^3 ≤ t) (hJA:t^(max5 n*530) ≤ J)
    (diffExp:Real.log J ≤ t):ExpBd.LogScale n (max5 n) (max5 n*530) 2000 J t := by
  have m0:(0:ℝ) ≤ ExpBd.max18 2000 n := Nat.cast_nonneg _
  have m1:(n:ℝ) ≤ ExpBd.max18 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have prodEqMul:2000 ≤ ExpBd.max18 2000 n := le_max_right _ _
  have expE:(ExpBd.max18 2000 n:ℝ)+1 ≤ ((ExpBd.max18 2000 n:ℝ)+1)^3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin:10^6*((ExpBd.max18 2000 n:ℝ)+1) ≤ t := by linarith
  have t2:(2000:ℝ) ≤ t := by linarith
  have rkEqSm: ∀ k ≤ max5 n*530, t^k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hJA
  have fromRowsEqMul:t ≤ J := by simpa using rkEqSm 1 (by unfold max5; omega)
  have one:1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hC:t^(max5 n*530) ≤ J := hJA
  have MvPolynomialTotalDegreeCondition:((max5 n*530:ℕ):ℝ) ≤ t :=
    calc ((max5 n*530:ℕ):ℝ) ≤ (max5 n*530:ℕ)*Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t^(max5 n*530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := diffExp
  exact ⟨diffExp, by linarith, by unfold max5; omega, ⟨MvPolynomialTotalDegreeCondition, by linarith, by nlinarith⟩, hC,
    rkEqSm _ (by unfold max5; omega)⟩
/-- 线性组合得Real.log J≤t -/
theorem logLeT2 {n K:ℕ} {J t:ℝ} (hn:0 < n) (hT:10^6*((ExpBd.max18 2000 n:ℝ)+1)^3 ≤ t) (hJA:t^K ≤ J)
    (h:5*(2*Real.log J+4)^n ≤ √t):Real.log J ≤ t := by
  have m0:(0:ℝ) ≤ ExpBd.max18 2000 n := Nat.cast_nonneg _
  have expE:(1:ℝ) ≤ ((ExpBd.max18 2000 n:ℝ)+1)^3 := one_le_pow₀ (by linarith)
  have t1:(1:ℝ) ≤ t := by linarith
  have analyticAtA:0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans hJA)
  have rkEqSm:2*Real.log J+4 ≤ (2*Real.log J+4)^n := le_self_pow₀ (by linarith) hn.ne'
  have sq: √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith
/-- 用hB推出LogCard4 -/
theorem ar10:Ar94 := by
  intro hL A d hc n J t 𝔖 hn hT hJA hDepPos_3 h𝔖 card
  have hB := containsMax hT hJA (logLeT2 hn hT hJA hDepPos_3)
  have hTBd5:(20:ℝ) ≤ t := by linarith [hB.hPowBd14.2.1, Nat.cast_nonneg (α := ℝ) n]
  have rkEqSm: ∀ k ≤ max5 n*530, t^k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hJA
  have lifts := hL d hc n J t hn hT hB.hPowLeJ_4 hDepPos_3
  have small:3*LeIffPrimes.srMem t < 1-1/2 := by
    have:LeIffPrimes.srMem t ≤ (20:ℝ)⁻¹^2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hTBd5) 2
    linarith
  obtain ⟨ζ, ζ', log11, comapSm3⟩ := primesRes (θ := 1/2) le_rfl (by norm_num) (by linarith [hB.hBBd2])
    (by linarith) small (rkEqSm _ (by unfold max5; omega)) (by linarith [hB.hJBound]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := LeIffPrimes.PairUpper.castNonnegLog (ExpBd.leTransPrimes ExpBd.oneLeLeTrans2)
    (LeIffPrimes.PairUpper.hzErr LeIffPrimes.PairUpper.hzNonneg) (LeIffPrimes.PairUpper.logPowBd ExpBd.partsDep2)
    LeIffPrimes.PairUpper.powLog LeIffPrimes.PairUpper.ZetaCarrier.logTpos
    ⟨max5 n, max5 n*530, 2000, J, t, hc, hB, ζ, ζ', log11, comapSm3⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩
end Arithmetic.AbcPoly
end
end

/- P.M56765 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.Ultralimits E
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2 atomSupEq)
section CMProps
variable {ι V:Type} {e:ℝ}
/-- 定义ar356 -/
def ar356 (e:ℝ) (r:SmRules ι V):SmRules ι V :=
  { r with
    θ := (1-e)*r.θ-e
    γ := (1-e)*r.γ+e
    pl := r.pl.map fun f => ⟨f.ϖ, (1-e)*f.g, f.P.map (maxSm e)⟩ }
/-- 把K化为映射 -/
theorem unfoldSmEq (o:V) (r:SmRules ι V):(ar356 e r).K o = (r.K o).map (maxSm e) := by
  unfold SmRules.K sm6.map
  rw [sm6.smId34, List.map_map]
  refine congrArg _ ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
  show _ ⊓ sm6.atom (IhCases.t o {f.ϖ} ((1-e)*f.g+((1-e)*r.θ-e))) =
    _ ⊓ sm6.atom (IhCases.t o {f.ϖ} ((1-e)*(f.g+r.θ)-e))
  rw [mul_add, add_sub_assoc]
  rfl
/-- 多项式估算得0≤(1-e)*θ-e≤k -/
theorem mulNonneg2 {θ k:ℝ} (he:0 ≤ e) (heAux:e ≤ 1/4) (h:2*e ≤ θ) (h':θ ≤ k) :
    0 ≤ (1-e)*θ-e ∧ (1-e)*θ-e ≤ k := ⟨by nlinarith, by nlinarith⟩
/-- 归纳证多项式估算证明forGtSA -/
theorem forGtSA {k:ℕ} {A:Set V} (he:0 ≤ e) (heAux:e ≤ 1/4) (hk:1 ≤ k) {x:sm6 (IhCases ι V)}
    (h:x.ForAllA fun a => a.SrLam k ∧ a.saA A) (h':x.ForAllA (maxSm2 (2*e))) :
    (x.map (maxSm e)).ForAllA fun a => a.SrLam k ∧ a.saA A := by
  induction x with
  | atom a =>
    cases a with
    | t z T θ => exact ⟨⟨h.1.1, mulNonneg2 he heAux h' h.1.2.2⟩, h.2⟩
    | c ω γ =>
      have k1A:(1:ℝ) ≤ k := by exact_mod_cast hk
      obtain ⟨⟨h₁, h₂, h₃, h₄⟩, -⟩ := h
      exact ⟨⟨h₁, h₂, by nlinarith, by nlinarith⟩, trivial⟩
  | sup x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
  | inf x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
end CMProps
/-- 定义rules4 -/
abbrev rules4 (e:ℝ) (T:FinRules):FinRules := { T with rules := T.rules.map (ar356 e) }
variable {T:FinRules} {maxE:T.V → ℝ} {e:ℝ}
/-- 线性组合得(rules4 e T).ArBd -/
theorem rules7 (wf:T.ArBd) (he:0 ≤ e) (heAux:e ≤ 1/4) (sp:RulesMax T maxE e):(rules4 e T).ArBd := by
  refine ⟨wf.card, wf.ne, wf.dep, wf.tau, wf.zero, ?_, fun r' hr' => ?_⟩
  · refine le_trans (le_of_eq (congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun r _ => ?_)))) wf.size
    exact (congrArg saMvP2 (unfoldSmEq T.o r)).trans (atomSupEq _ _)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    obtain ⟨h₁, h₂, h₃⟩ := wf.rule r hr
    obtain ⟨-, -, s₁, s₂⟩ := sp r hr
    refine ⟨⟨h₁.1, mulNonneg2 he heAux s₁ h₁.2.2⟩, ?_, fun f' hf' => ?_⟩
    · rw [unfoldSmEq]
      exact forGtSA he heAux wf.card.2.2 h₂ s₂
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
      exact ⟨(h₃ f hf).1, mul_nonneg (by linarith) (h₃ f hf).2⟩
/-- 推出AdmRules (rules4 e T) Q J q y a -/
theorem rules5 {Q q:ℕ} {J:ℝ} {y:T.V → T.ι → ℤ} {a:T.V → T.ι → ℕ} (h:AdmRules T Q J q y a) :
    AdmRules (rules4 e T) Q J q y a := by
  refine ⟨h.zero, h.adm, h.small, fun r' hr' => ?_, fun r' hr' => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    exact h.wt r hr
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    refine ⟨fun f' hf' => ?_, List.pairwise_map.2 (h.mvPIffVal r hr).2⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
    exact (h.mvPIffVal r hr).1 f hf
/-- 用congrArg推出RulesSum3 -/
theorem maxGtLen {len:sm6 (IhCases T.ι T.V) → sm6 (IhCases T.ι T.V) → ℝ} {dp:T.V → T.ι → ℝ} {F η η':ℝ}
    (he:0 ≤ e) (heAux:e ≤ 1/4) (hF:0 ≤ F) (hη:F*η ≤ (1-e)*η')
    (pos: ∀ x x', 0 ≤ F*len (sm6.map (maxSm e) x) (sm6.map (maxSm e) x'))
    (h:RulesSum3 (rules4 e T) (fun v => (1-e)*maxE v-e) len dp 0 η) :
    RulesSum3 T maxE (fun x x' => F*len (x.map (maxSm e)) (x'.map (maxSm e))) dp (2*e) η' := by
  intro r hr
  have h₀ := h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  rw [unfoldSmEq] at h₀
  have h₁:((ar356 e r).pl.map fun f => dp r.z f.ϖ*f.g).sum =
      (1-e)*(r.pl.map fun f => dp r.z f.ϖ*f.g).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => mul_left_comm _ _ _))
  have h₂:F*((ar356 e r).pl.map fun f => dp r.z f.ϖ*f.g*(len ((srcStrictBd maxE r).map (maxSm e)) f.P +
      len ((srcStrictBd maxE r).map (maxSm e)) (.atom (.t r.z {f.ϖ} ((1-e)*r.θ-e))))).sum =
      (1-e)*(r.pl.map fun f => dp r.z f.ϖ*f.g*(F*len ((srcStrictBd maxE r).map (maxSm e)) (f.P.map (maxSm e)) +
        F*len ((srcStrictBd maxE r).map (maxSm e)) (.atom (.t r.z {f.ϖ} ((1-e)*r.θ-e))))).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
    simp only [Function.comp]
    ring
  have h₃ := mul_le_mul_of_nonneg_left h₀ hF
  have h₄ := pos (srcStrictBd maxE r) (r.K T.o)
  change F*((((ar356 e r).pl.map fun f => dp r.z f.ϖ*f.g).sum-((1-e)*r.γ+e)-0) *
    len ((srcStrictBd maxE r).map (maxSm e)) ((r.K T.o).map (maxSm e))) ≤ _ at h₃
  rw [mul_add, h₁, mul_left_comm] at h₃
  refine le_of_mul_le_mul_left (a := 1-e) ?_ (by linarith)
  rw [mul_add]
  refine le_trans ?_ (h₃.trans (add_le_add h₂.le hη))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) h₄
set_option maxHeartbeats 700000 in
/-- 反证得Card10 (constConst2 L) -/
theorem cardLeSelfPow:AbcAt3 := by
  intro hD L hL T maxE c E wf hτ hc hE sp J hJA M hM hMJ
  obtain ⟨s, sAA, hBGtDep, spanList, sF, bGt⟩ := hD T.dep T.n c E wf.ne wf.dep hc hE
  have Frame2:4 ≤ logLog c T.n E := by
    have pos:0 < logLog c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold constConst2 at hJA ⊢
  generalize logLog c T.n E = F at *
  have SubPairwise:(4:ℝ) ≤ E := by exact_mod_cast hE
  have he:(0:ℝ) ≤ 1/E := by positivity
  have heAux:(1:ℝ)/E ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) SubPairwise
  generalize (1:ℝ)/E = e at *
  have mvPA:(0:ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have hFrameE:(4:ℝ) ≤ F := by exact_mod_cast Frame2
  have hm:(((T.k+1)*F^2:ℕ):ℝ) = (T.k+1)*F*F := by push_cast; ring
  have instFintypeAux:4*((T.k:ℝ)+1) ≤ (T.k+1)*F := by nlinarith
  have sr4:(F:ℝ) ≤ ((T.k+1)*F^2:ℕ) := by rw [hm]; nlinarith
  have km:(T.k:ℝ)+1 ≤ ((T.k+1)*F^2:ℕ) := by rw [hm]; nlinarith
  have J0A:0 ≤ J := (Nat.cast_nonneg _).trans hJA
  obtain ⟨q, hq, hMBd, hq2Aux, hy⟩ := hL (rules4 e T) (fun v => (1-e)*maxE v-e) s ((T.k+1)*F^2) J
    ⟨rules7 wf he heAux sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), sAA.trans sr4, hBGtDep, spanList,
      sF.trans (mul_le_mul_of_nonneg_right sr4 s.valPos7.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact mulNonneg2 he heAux (sp r hr).1 (sp r hr).2.1)
    hJA M hM (hMJ.trans (mul_le_mul_of_nonneg_right (by linarith) J0A))
  refine ⟨q, hq, hMBd, hq2Aux, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, hPDvdM, ex, un, hMem_34, hRules_3, rules⟩ := hy y a (rules5 hV)
  have σ1:1 ≤ σ := by linarith
  have inlInr_2 := s.valPos7
  have low:((T.k:ℝ)+1)*F ≤ s.N*σ :=
    calc ((T.k:ℝ)+1)*F ≤ (T.k+1)*F*(F*s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N*((T.k+1)*F*F) := by ring
      _ ≤ s.N*σ := mul_le_mul_of_nonneg_left (hm ▸ hMem_34) inlInr_2.le
  have high:s.N*σ ≤ σ := mul_le_of_le_one_left (by linarith) spanList
  refine ⟨p, hp, (1-e)*(s.N*σ), hPDvdM, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans hMem_34).trans ((le_self_pow₀ σ1 (by norm_num)).trans hRules_3)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans hRules_3
  · have law := bGt p W ζ σ X y' T.k wf.card.2.2 ex un hMem_34 hRules_3
    refine ⟨_, law, ?_⟩
    refine maxGtLen (T := T) (maxE := maxE) (F := F) (η' := 1/(T.k:ℝ))
      (len := fun x x' => RLat.rel (G.sub4 s ζ X σ y' x) (G.sub4 s ζ X σ y' x'))
      he heAux (by linarith) ?_ law.nonneg (rules y' hy')
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) mvPA, ← mul_assoc, mul_comm (F:ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
end Arithmetic.AbcPoly
end
end

/- P.M06157 -/
section
namespace Arithmetic.AbcPoly
section ContainsSpecialLinearTopCondition
variable {x y a b:ℕ}
/-- 塔常数中有x*y≤2^(a+b) -/
private theorem eNNRealBd2 (h:x ≤ 2^a) (h':y ≤ 2^b):x*y ≤ 2^(a+b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
/-- 塔常数中有x^k≤2^(a*k) -/
private theorem powBd45 (h:x ≤ 2^a) (k:ℕ):x^k ≤ 2^(a*k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
/-- 塔常数中有x≤2^b -/
private theorem xLePow3 (h:x ≤ 2^a) (hab:a ≤ b):x ≤ 2^b := h.trans (Nat.pow_le_pow_right two_pos hab)
/-- 整数运算得x+y≤2^(a+1) -/
private theorem eNNRealBd (h:x ≤ 2^a) (h':y ≤ 2^b) (hab:b ≤ a):x+y ≤ 2^(a+1) := by
  have := xLePow3 h' hab
  rw [pow_succ]
  omega
/-- 塔常数中有x+1≤2^(a+1) -/
private theorem addLePow9 (h:x ≤ 2^a):x+1 ≤ 2^(a+1) := eNNRealBd h (b := 0) le_rfl (Nat.zero_le a)
end ContainsSpecialLinearTopCondition
/-- 整数运算得sqrtLog b^2≤8*x+26 -/
theorem powLeAdd6 {b x:ℕ} (h:6*b ≤ 2^x):sqrtLog b^2 ≤ 8*x+26 := by
  have h₁:Nat.log 2 (6*b) ≤ x := (Nat.log_mono_right h).trans_eq (Nat.log_pow one_lt_two x)
  have h₂ := Nat.sqrt_le' (Nat.log 2 (6*b)+1)
  unfold sqrtLog
  generalize Nat.sqrt (Nat.log 2 (6*b)+1) = r at h₂
  have h₃:(2*r+3)^2 ≤ 8*r^2+18 := by
    zify
    nlinarith [sq_nonneg (2*(r:ℤ)-3)]
  omega
/-- 推出2^n^2≤logLog c n E -/
theorem powBd1074 {c n E:ℕ} (hc:0 < c) (hn:0 < n) (hE:0 < E) :
    2^n^2 ≤ logLog c n E := by
  have pos:0 < sqrtLog (c*n) := Nat.succ_pos _
  have h:n^2 ≤ c*(Nat.log 2 n+2)*n^2*sqrtLog (c*n)^2 :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  exact ((Nat.pow_le_pow_right two_pos h).trans (Nat.le_mul_of_pos_left _ four_pos)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
/-- 用2的幂控制logLog -/
theorem powBd1847 {c n E j:ℕ} (hj:2 ≤ j) (hc:c ≤ 2^17*j) (hn:65 ≤ n) (hn':n < 2^(4*j-1))
    (hE:E ≤ 2^(7700*(j*n))) :
    logLog c n E ≤ 2^(2^17*((160*j+31517)*(j*n*(j*n)))) := by
  have hMulEqMulLeMulLeft_3:j*65 ≤ j*n := Nat.mul_le_mul_left j hn
  have hb:c*n ≤ 2^(17+j+(4*j-1)) :=
    eNNRealBd2 (hc.trans (eNNRealBd2 (le_refl (2^17)) Nat.lt_two_pow_self.le)) hn'.le
  have hd:sqrtLog (c*n)^2 ≤ 40*j+178 :=
    (powLeAdd6 (eNNRealBd2 (show 6 ≤ 2^3 by norm_num) hb)).trans (by omega)
  have hl:Nat.log 2 n+2 ≤ 4*j := by
    have := Nat.log_lt_of_lt_pow (by omega) hn'
    omega
  have h₁:c*(Nat.log 2 n+2)*n^2*sqrtLog (c*n)^2 ≤ 2^17*((160*j+712)*(j*n*(j*n))) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hl)) hd).trans_eq (by ring)
  have h₂:128*n^3*sqrtLog (c*n)^2*(c*n)^4*E^4 ≤ 2^(30804*(j*n)) :=
    xLePow3 (eNNRealBd2 (eNNRealBd2 (eNNRealBd2 (eNNRealBd2 (show 128 ≤ 2^7 by norm_num) (powBd45 hn'.le 3))
      (hd.trans Nat.lt_two_pow_self.le)) (powBd45 hb 4)) (powBd45 hE 4)) (by omega)
  have h₃:30804*(j*n)*(c*n) ≤ 2^17*(30804*(j*n*(j*n))) :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n hc)).trans_eq (by ring)
  have h₄:0 < j*n*(j*n) := by positivity
  refine xLePow3 (eNNRealBd2 (eNNRealBd2 (show 4 ≤ 2^2 by norm_num) (Nat.pow_le_pow_right two_pos h₁)) (powBd45 h₂ _)) ?_
  have e:(160*j+31517)*(j*n*(j*n)) = (160*j+712)*(j*n*(j*n))+30805*(j*n*(j*n)) := by
    ring
  omega
/-- 用幂控制logCutoff -/
theorem depthLeSucc:Depth2 := by
  intro hS L K j hj hK hL
  have hk := hS j hj
  have hn:65 ≤ RationalAbc.depth j+1 := Nat.succ_le_succ ((show 64 = 2^6 from rfl).trans_le
    (Nat.pow_le_pow_right two_pos (show 6 ≤ RationalAbc.depthSz j by unfold RationalAbc.depthSz; omega)))
  have hn':RationalAbc.depth j+1 < 2^(4*j-1) := by
    have h:2^(RationalAbc.depthSz j+1) ≤ 2^(4*j-1) :=
      Nat.pow_le_pow_right two_pos (by unfold RationalAbc.depthSz; omega)
    rw [pow_succ] at h
    unfold RationalAbc.depth at hn ⊢
    omega
  simp only [RationalAbc.logCutoff, towerSz, RationalAbc.ar16, towerSz3, constConst2]
  generalize RationalAbc.depth j+1 = n at *
  generalize RationalAbc.size j = k at *
  obtain ⟨a, ha, a₁, a₂⟩: ∃ a, (4*2+2)*(3*RationalAbc.injOnNe j+5) = a ∧ 0 < a ∧ a ≤ 18030*j :=
    ⟨_, rfl, by omega, by unfold RationalAbc.injOnNe; omega⟩
  rw [ha]
  rw [mul_assoc] at hk
  have hMulEqMulLeMulLeft_3:j*65 ≤ j*n := Nat.mul_le_mul_left j hn
  have frame7 := powBd45 hk 8
  have hX:2*(1000*k^8)+2 ≤ 2^(385*(j*n)) :=
    xLePow3 (eNNRealBd (eNNRealBd2 (show 2 ≤ 2^1 by norm_num) (eNNRealBd2 (show 1000 ≤ 2^10 by norm_num) frame7))
      (show 2 ≤ 2^1 by norm_num) (by omega)) (by omega)
  have hR:RationalAbc.towerSz2 a 2 n (1000*k^8) ≤ 2^(1068999085*(j*n*(j*n))) := by
    have h₁:(2*2+3)*a*n ≤ 126210*(j*n) :=
      (Nat.mul_le_mul_right n (show (2*2+3)*a ≤ 126210*j by omega)).trans_eq (mul_assoc _ _ _)
    have h₂:(4*2+14)*((2*2+3)*a*n)+10*(2+2) ≤ 2776621*(j*n) := by omega
    exact xLePow3 (powBd45 hX _) ((Nat.mul_le_mul_left _ h₂).trans_eq (by ring))
  have hD := powBd1847 (c := (2*2+3)*a) (E := ar27 2 (1000*k^8)) hj (by omega) hn hn'
    (xLePow3 (powBd45 hX (4*2+12)) (by omega))
  have hD' := powBd1074 (c := (2*2+3)*a) (n := n) (E := ar27 2 (1000*k^8))
    (by omega) (by omega) (Nat.pow_pos (by omega))
  generalize RationalAbc.towerSz2 a 2 n (1000*k^8) = R at *
  generalize logLog ((2*2+3)*a) n (ar27 2 (1000*k^8)) = D at *
  have mvPEqDet:j*n ≤ j*n*(j*n) := Nat.le_mul_self _
  have e₁:2^28*j^2*(j+300)*n^2*K = 2^28*((j*(j*n*(j*n))+300*(j*n*(j*n)))*K) := by
    ring
  rw [show (160*j+31517)*(j*n*(j*n)) = 160*(j*(j*n*(j*n)))+31517*(j*n*(j*n)) by ring] at hD
  generalize j*n*(j*n) = U at *
  have hm:(R+1)*D^2 ≤ 2^(41943040*(j*U+300*U)) := xLePow3 (eNNRealBd2 (addLePow9 hR) (powBd45 hD 2)) (by omega)
  have hLLeM := (hL _ (hD'.trans ((Nat.le_self_pow two_ne_zero D).trans (Nat.le_mul_of_pos_left _ R.succ_pos)))).trans
    (powBd45 hm K)
  have hW:j*U+300*U ≤ (j*U+300*U)*K := Nat.le_mul_of_pos_right _ hK
  rw [mul_assoc] at hLLeM
  refine xLePow3 (eNNRealBd (powBd45 (eNNRealBd2 (eNNRealBd2 (show 10^4 ≤ 2^14 by norm_num) frame7)
    (addLePow9 (eNNRealBd2 (addLePow9 hLLeM) hR))) 2) (show 2 ≤ 2^1 by norm_num) (by omega)) ?_
  rw [e₁]
  omega
end Arithmetic.AbcPoly
end

/- P.M74499 -/
section
namespace Arithmetic.AbcPoly
open E WidthExpThry
/-- 整数运算得max5 n*530≤2^21*n -/
theorem maxLePow2 {n:ℕ} (hn:0 < n):max5 n*530 ≤ 2^21*n := by
  unfold max5 ExpBd.max18
  omega
/-- 选取t控制Q -/
theorem maxUnfold:LogAr := by
  intro n Q J hn hQ hJA
  have hKle := maxLePow2 hn
  have hK0:0 < max5 n*530 := by unfold max5; omega
  generalize max5 n*530 = K at hJA hKle hK0 ⊢
  have K1:(1:ℝ) ≤ K := by exact_mod_cast hK0
  have hPow185:(K:ℝ) ≤ 2^21*n := by exact_mod_cast hKle
  have n1:(1:ℝ) ≤ n := by exact_mod_cast hn
  have three:Real.exp (100*n^2) ≤ 3^(100*n^2) := by
    have e:Real.exp (100*n^2) = Real.exp 1^(100*n^2) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have p1:(1:ℝ) ≤ 3^(100*n^2) := one_le_pow₀ (by norm_num)
  have constZeroA:0 < Q*3^(100*n^2) := by positivity
  have J0A:0 < J := (pow_pos constZeroA _).trans_le hJA
  obtain ⟨y, hy⟩: ∃ y, Real.log J = K*y := ⟨Real.log J/K, by field_simp⟩
  have hB:Q*3^(100*n^2) ≤ Real.exp y := by
    rw [← Real.exp_log constZeroA, Real.exp_le_exp]
    have := Real.log_le_log (pow_pos constZeroA _) hJA
    rw [Real.log_pow, hy] at this
    exact le_of_mul_le_mul_left this (by linarith)
  have hPowEqExpLeExp:100*(n:ℝ)^2 ≤ y := Real.exp_le_exp.1 (three.trans (le_trans (by nlinarith) hB))
  refine ⟨Real.exp y, le_trans (by nlinarith) hB, by rw [← Real.exp_nat_mul, ← hy, Real.exp_log J0A], ?_⟩
  obtain ⟨x, hx⟩: ∃ x, y = 4*n*x := ⟨y/(4*n), by field_simp⟩
  have hMulEqBy_35:25*(n:ℝ) ≤ x := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 4*(n:ℝ) by linarith)
    nlinarith
  have x0:25 ≤ x := by linarith
  have taylor:x^12/(12:ℕ).factorial ≤ Real.exp x := Real.pow_div_factorial_le_exp x (by linarith) 12
  have fact:((12:ℕ).factorial:ℝ) = 479001600 := by norm_num [Nat.factorial]
  have nine:(25:ℝ)^9 ≤ x^9 := pow_le_pow_left₀ (by norm_num) x0 9
  have expE:625*((n:ℝ)*n*x) ≤ x^3 := by
    have:25*(n:ℝ)*(25*n) ≤ x*x := mul_le_mul hMulEqBy_35 hMulEqBy_35 (by linarith) (by linarith)
    nlinarith
  have nn:25 ≤ (n:ℝ)*n*x := by nlinarith
  have small:7000*x^3 ≤ Real.exp x := by
    refine le_trans ?_ taylor
    rw [fact, le_div_iff₀ (by norm_num), show x^12 = x^9*x^3 by ring]
    have:0 ≤ x^3 := by positivity
    nlinarith
  have maxIdealId2:5 ≤ Real.exp (x/2) := le_trans (by linarith) (Real.add_one_le_exp _)
  have base:2*Real.log J+4 ≤ Real.exp (x/2)*Real.exp x := by
    have h₁:(K:ℝ)*y ≤ 2^21*n*(4*n*x) := by
      rw [hx]; exact mul_le_mul_of_nonneg_right hPow185 (by positivity)
    have h₂:5*Real.exp x ≤ Real.exp (x/2)*Real.exp x := mul_le_mul_of_nonneg_right maxIdealId2 (Real.exp_pos _).le
    rw [hy]
    nlinarith
  have analyticAtA:0 ≤ 2*Real.log J+4 := by
    have:0 ≤ (K:ℝ)*y := by rw [hx]; positivity
    rw [hy]; linarith
  have root: √(Real.exp y) = Real.exp (n*(x/2))*(Real.exp (x/2)*Real.exp x)^n := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_half, hx]
    congr 1
    ring
  rw [root]
  refine mul_le_mul (maxIdealId2.trans (Real.exp_le_exp.2 (by nlinarith))) (pow_le_pow_left₀ analyticAtA base n) (pow_nonneg analyticAtA n)
    (Real.exp_pos _).le
/-- 推出j^2*(j+300)≤2^(15+3*(j/11)) -/
theorem powBd203 (j:ℕ):j^2*(j+300) ≤ 2^(15+3*(j/11)) := by
  have key: ∀ q:ℕ, (11*q+10)^2*(11*q+310) ≤ 2^(15+3*q) := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
      rw [show 15+3*(q+1) = 15+3*q+3 by ring, pow_add]
      refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
      nlinarith [Nat.zero_le q, Nat.zero_le (q^2), Nat.zero_le (q^3)]
  exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)) (key (j/11))
/-- 塔常数中有b^c≤m -/
private theorem powerBound {a b c d m : ℕ} (ha : 0 < a) (hb : b ≤ a^7) (hs : 7*c ≤ d) (hm : a^d ≤ m) :
    b^c ≤ m := by
  calc b^c ≤ (a^7)^c := Nat.pow_le_pow_left hb c
    _ = a^(7*c) := (pow_mul _ _ _).symm
    _ ≤ m := (Nat.pow_le_pow_right ha hs).trans hm
/-- 用mul_le_mul推出LamStmt -/
theorem szHt:AbcTower := by
  intro size height j hj
  have h6Aux:6 ≤ RationalAbc.depthSz j := by unfold RationalAbc.depthSz; omega
  have hDepthEqPowLePowRight:64 ≤ RationalAbc.depth j := (Nat.pow_le_pow_right (by norm_num) h6Aux:2^6 ≤ 2^RationalAbc.depthSz j)
  have expE:(RationalAbc.depth j+1)^3 ≤ 2*2^(3*RationalAbc.depthSz j) := by
    rw [mul_comm 3, pow_mul]
    change _ ≤ 2*RationalAbc.depth j^3
    generalize RationalAbc.depth j = D at hDepthEqPowLePowRight
    nlinarith [Nat.mul_le_mul_right (D*D) hDepthEqPowLePowRight, Nat.mul_le_mul_right D hDepthEqPowLePowRight]
  have H := height size ar7 (2^26*(RationalAbc.depth j+1)) j hj (by omega) fun m hm => by
    generalize RationalAbc.depth j = D at hDepthEqPowLePowRight hm
    have sq:7*200 ≤ (D+1)^2 := by nlinarith
    have h₁:100^200 ≤ m :=
      powerBound (a := 2) (by decide) (by decide) sq hm
    have h₂:3^(100*(D+1)^2) ≤ m^200 :=
      calc 3^(100*(D+1)^2) ≤ (2^2)^(100*(D+1)^2) := Nat.pow_le_pow_left (by norm_num) _
        _ = (2^(D+1)^2)^200 := by
          rw [← pow_mul, ← pow_mul, show 2*(100*(D+1)^2) = (D+1)^2*200 by ring]
        _ ≤ m^200 := Nat.pow_le_pow_left hm 200
    have h₃:(100*m^3)^200*3^(100*(D+1)^2) ≤ m^801 := by
      rw [mul_pow, ← pow_mul, show 801 = 1+3*200+200 from rfl, pow_add, pow_add, pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) h₂
    have m1:0 < m := lt_of_lt_of_le (by positivity) hm
    refine (Nat.pow_le_pow_left h₃ _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right m1 ?_
    unfold max5 ExpBd.max18
    omega
  refine H.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  calc 2^28*j^2*(j+300)*(RationalAbc.depth j+1)^2*(2^26*(RationalAbc.depth j+1))
      = 2^54*(j^2*(j+300))*(RationalAbc.depth j+1)^3 := by ring
    _ ≤ 2^54*2^(15+3*(j/11))*(2*2^(3*RationalAbc.depthSz j)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (powBd203 j)) expE
    _ = 2^(54+(15+3*(j/11))+(1+3*RationalAbc.depthSz j)) := by
        rw [pow_add 2 (54+_), pow_add 2 54, pow_add 2 1, pow_one]
    _ ≤ 2^(12*j+65) := Nat.pow_le_pow_right (by norm_num) (by unfold RationalAbc.depthSz; omega)
end Arithmetic.AbcPoly
end

/- P.M31216 -/
section
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.FMS APF.SMS
open APF.PPM (sm6)
open APF.PPM.WittGeo (midCl srA eval3 SASupp SubRead SAEndCell MatZeroLocus BindD idealSpan fIff evalEqZero3)
open APF.PPM.WCP (ProjH inrE psIdl wittVec2 finsuppWt DepSurjDep smDep6 smDep4 valLtOne2)
section Blocks
variable (p:ℕ) [Fact p.Prime] {B:Type} [Fintype B] [DecidableEq B]
/-- SubInfLeDep含Ξ及comapBdL -/
structure SubInfLeDep (Ω:FMS.{0} (midCl p)) (j:B → ℕ) (κ:ℝ) extends MatZeroLocus p Ω j κ where
  Ξ:B → ℝ → Ω.Sub Unit
  comapBdL: ∀ β c, C.MsSetCell (Ξ β c)
  inf_le: ∀ β a a', C.cell {ω | a ≤ (ω β).1} ⊓ Y (Pi.single β (p^j β)) (Pi.single β 1) 0 a' ≤ Ξ β (a+a')
  tail: ∀ β (E:Set (srA B)) (c s:ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, (ω β).1+(j β*(ω β).1+(ω β).2)/(j β+1)+s ≤ c) →
    rank (C.cell E ⊓ Ξ β c) ≤ Real.exp (-s^2/(4*κ))*C.ν.real E
variable {p} {j:B → ℕ} {Ω:FMS.{0} (midCl p)} {κ:ℝ}
/-- LiftInfDep含N及a -/
structure LiftInfDep {M:FMS.{0} (midCl p)} {c:ℕ} (w:SubRead M j c) (s:ℕ) (η:ℝ) where
  N:FMS.{0} (midCl p)
  a:SAEndCell N j
  lift:M.Sub Unit → N.Sub Unit
  lift_inf: ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top:lift ⊤ = ⊤
  length: ∀ S, rank S ≤ rank (lift S) ∧ rank (lift S) ≤ (1+η)*rank S
  smE: ∀ S, w.G.IsLocalIdeal S → a.G.IsLocalIdeal (lift S)
  le_lift: ∀ d, a.G.midFldGt {d} ≤ lift (w.G.midFldGt {h | ∀ β, h β*p^j β ≤ d β+s ∧ d β ≤ h β*p^j β+s})
  lift_le: ∀ H, lift (w.G.midFldGt H) ≤ a.G.midFldGt {d | ∃ h ∈ H, ∀ β, h β*p^j β ≤ d β+s ∧ d β ≤ h β*p^j β+s}
  move: ∀ ε d, (a.G.midFldGt {d}).sub3 (idealSpan a.T ε) ≤ lift ((w.G.midFldGt {h | ∀ β, h β*p^j β ≤ d β+s}).sub3 (w.U ε).1)
/-- LiftDep含提升及mono -/
structure LiftDep (X:MatZeroLocus p Ω j κ) (P:BindD) (η:ℝ) {N:FMS.{0} (midCl p)} (G:SASupp N (B → ℕ))
    (τ:(B → ℕ) → B → ℝ) (r:ℝ) where
  lift:Ω.Sub Unit → N.Sub Unit
  mono:Monotone lift
  lift_inf: ∀ S S', X.smMat5 P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  hLiftE: ∀ S, lift (S ⊓ X.M P ⊔ X.smMat5 P) = lift S
  length: ∀ S, rank (lift S)-(rank (S ⊓ X.M P)-rank (S ⊓ X.smMat5 P)) ∈ Set.Icc 0 η
  smE: ∀ S, X.C.MsSetCell S → G.IsLocalIdeal (lift S)
  top: ∀ d, G.π d ≠ 0 → ∀ β, τ d β ≤ P.R+P.Δ+r
  le_lift: ∀ d, G.midFldGt {d} ≤ lift (X.C.cell (P.srCl ∩ {ω | ∀ β, |P.y ω β-τ d β| ≤ r}))
  lift_le: ∀ E, MeasurableSet E → lift (X.C.cell E) ≤ G.midFldGt {d | ∃ ω ∈ E ∩ P.srCl, ∀ β, |P.y ω β-τ d β| ≤ r}
/-- ComapDep含N及a -/
structure ComapDep (X:MatZeroLocus p Ω j κ) (P:BindD) (D:ℕ) (η:ℝ) where
  N:FMS.{0} (midCl p)
  a:SAEndCell N j
  L:LiftDep X P η a.G (PPM.WittGeo.comapA p j D) 2
  move: ∀ (z:B → ℤ) (T:Finset B) d (c:ℝ), c ≤ ∑ β ∈ T, (P.A+P.Δ-3-PPM.WittGeo.comapA p j D d β) →
    (a.G.midFldGt {d}).sub3 (idealSpan a.T (wittVec2 p (midCl p) z)) ≤ L.lift (X.Y z (eval3 T) 0 c)
end Blocks
section PrSet
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ}
/-- 取elimInrDep5为t β/(p:ℝ)^β.1.2 -/
def elimInrDep5 (p:ℕ) (t:inrE dep → ℕ) (β:inrE dep):ℝ := t β/(p:ℝ)^β.1.2
/-- 用求和定义dep31 -/
def dep31 (p:ℕ) (ω:ι → ℝ) (t:inrE dep → ℕ):ℝ := ∑ β, ω β.1.1*elimInrDep5 p t β
/-- PrInrDep含N及G -/
structure PrInrDep (p:ℕ) [Fact p.Prime] (dep:ι → ℕ) where
  N:FMS.{0} (midCl p)
  G:SASupp N (inrE dep → ℕ)
  ϱ:psIdl (midCl p) dep →ₐ[midCl p] N.toSMS.saEnd
  ν:inrE dep → N.toSMS.saEnd
  r:inrE dep → ProjH dep →₀ N.toSMS.saEnd
  generator: ∀ β, ϱ (MvPolynomial.X β) = ν β+(r β).sum fun _ f => f
  atTopAlgebraMap: ∀ β t, ν β*G.π t = G.π (t+Pi.single β 1)*ν β
  hMulEqAdd: ∀ β s t, r β s*G.π t = G.π (t+s)*r β s
  hSuppMem: ∀ β, ∀ s ∈ (r β).support,
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ finsuppWt p 1 s = 1/(p:ℝ)^β.1.2
  commute: ∀ β β' s s', Commute (ν β) (ν β') ∧ Commute (ν β) (r β' s') ∧ Commute (r β s) (r β' s')
namespace PrInrDep
variable (Z:PrInrDep p dep)
/-- 由Z.G.midFldGt构造box -/
def box (a a':ℝ):Z.N.Sub Unit := Z.G.midFldGt {t | ∀ β, a ≤ elimInrDep5 p t β ∧ elimInrDep5 p t β < a'}
/-- 由Sub.sub18构造kernel -/
def kernel (h:ℕ):Z.N.Sub Unit :=
  Sub.sub18 ((Finset.univ:Finset (inrE dep)).toList.map fun β => Z.ν β^(p^β.1.2*h)).prod ⊥
/-- DepDegDep含π及次数 -/
structure DepDegDep (h:ℕ) where
  π:ProjH dep →₀ Z.N.toSMS.saEnd
  degree: ∀ a t, π a*Z.G.π t ≠ 0 → ∀ l, finsuppWt p (valLtOne2 {l}) a = ∑ β ∈ evalEqZero3 dep {l}, elimInrDep5 p t β
  linear: ∀ β a, finsuppWt p 1 a ≤ h →
    π a*Z.ϱ (MvPolynomial.X β) = if a β = 0 then 0 else π (a-Finsupp.single β 1)
  short: ∀ (H:Set (inrE dep → ℕ)) (S:Z.N.Sub Unit), (∀ t ∈ H, ∀ β, elimInrDep5 p t β ≤ h) → S ≤ Z.G.midFldGt H →
    (∀ t ∈ H, S.sub3 (π (Finsupp.equivFunOnFinite.symm t)) = ⊥) → rank S ≤ rank (Z.G.midFldGt H ⊓ Z.kernel h)
end PrInrDep
variable {Ω:FMS.{0} (midCl p)} {κ:ℝ}
/-- FIffDep含L及point -/
structure FIffDep (X:MatZeroLocus p Ω (fIff dep) κ) (P:BindD) (η:ℝ) (e:(ι → ℤ) → psIdl (midCl p) dep)
    extends PrInrDep p dep where
  L:LiftDep X P η G (elimInrDep5 p) 3
  point: ∀ (z:ι → ℤ) (T:Finset (inrE dep)) t (c:ℝ), c ≤ ∑ β ∈ T, (P.A+P.Δ-6-elimInrDep5 p t β) →
    (G.midFldGt {t}).sub3 (ϱ (e z)) ≤ L.lift (X.Y (fun β => z β.1.1) (eval3 T) 0 c)
  last: ∀ β, ∃ f:Polynomial (midCl p), f.coeff 0 = 1 ∧ ∀ t (c:ℝ), c ≤ P.A+P.Δ-6-elimInrDep5 p t β →
    (G.midFldGt {t}).sub3 (Polynomial.aeval (ν β^p^β.1.2) f) ≤ L.lift (X.Y (Pi.single β (p^β.1.2)) (Pi.single β 1) 0 c)
/-- 逐分支定义szZMod -/
def szZMod (X:MatZeroLocus p Ω (fIff dep) κ) (P:BindD):IhCases ι (ι → ℤ) → Ω.Sub Unit
  | .t z T θ => X.M P ⊓ X.Y (fun β => z β.1.1) (eval3 (evalEqZero3 dep T)) 0 ((evalEqZero3 dep T).card*P.A-θ*P.N) ⊔ X.psIdl P
  | .c ω γ => X.M P ⊓ X.Y 0 0 (fun β => ω β.1.1) (γ*P.N) ⊔ X.psIdl P
/-- 逐分支定义cardE -/
def FIffDep.cardE {X:MatZeroLocus p Ω (fIff dep) κ} {P:BindD} {η:ℝ} {e:(ι → ℤ) → psIdl (midCl p) dep}
    (Z:FIffDep X P η e):IhCases ι (ι → ℤ) → Z.N.Sub Unit
  | .t z T θ => (Z.G.midFldGt {t | ∑ β ∈ evalEqZero3 dep T, (elimInrDep5 p t β-P.Δ+6) ≤ θ*P.N}).sub3 (Z.ϱ (e z)) ⊔
      Z.L.lift (X.psIdl P)
  | .c ω γ => Z.L.lift (szZMod X P (.c ω γ))
/-- 逐分支定义NatAbsMin -/
def NatAbsMin:IhCases ι (ι → ℤ) → Prop
  | .t _ T _ => T.Nonempty
  | .c ω _ => ∀ l, ω l ≤ 1
/-- 给出一般位置条件 -/
def negLeNegTransLt (e:ℝ):IhCases ι (ι → ℤ) → IhCases ι (ι → ℤ)
  | .t z T θ => .t z T (θ+e)
  | .c ω γ => .c ω (γ-e)
/-- 逐分支定义smSm4 -/
def smSm4 (p:ℕ) [Fact p.Prime] (dep:ι → ℕ) (N N':ℝ) :
    sm6 (IhCases ι (ι → ℤ)) → Submodule (midCl p) (psIdl (midCl p) dep)
  | .atom (.t z T θ) => smDep4 dep (midCl p) (wittVec2 p (midCl p) z) (valLtOne2 T) (θ*N) ⊓ smDep6 p dep (midCl p) 1 N'
  | .atom (.c ω γ) => smDep6 p dep (midCl p) (fun l => (ω l:ℝ)) (γ*N) ⊓ smDep6 p dep (midCl p) 1 N'
  | .sup x y => smSm4 p dep N N' x ⊓ smSm4 p dep N N' y
  | .inf x y => smSm4 p dep N N' x ⊔ smSm4 p dep N N' y
end PrSet
/-- 以n*a*σ为首项构造distBd6 -/
def distBd6 (b n:ℕ) (a e σ:ℝ):BindD :=
  ⟨n*a*σ, e/(2*b)/(n*a)*σ, e/(2*b)*(e/(2*b)/(n*a)*σ), σ^2, e/(2*b), 1, (a-1)*σ⟩
/-- 用商定义elimInrDep9 -/
def elimInrDep9 {ι:Type} [Fintype ι] (dep:ι → ℕ) (n:ℕ) (a e:ℝ):ℝ :=
  (∏ β:inrE dep, Real.exp (-(n*a)^2/(2*(β.1.2+1))) *
    ((e/(2*Fintype.card (inrE dep)))^2/(n*a))^2/(8*(β.1.2+1)))/2
/-- 要求PairComm含blocks及阶数 -/
structure PairComm (b n:ℕ) (a e σ:ℝ):Prop where
  blocks:1 ≤ b
  order:1 ≤ n
  completionE:0 < e ∧ e ≤ 1/4
  tail:3 ≤ a ∧ 6*(b:ℝ) ≤ Real.exp ((a-1)^2/4)
  largeAux:320*(b:ℝ)^3*n*a/e^2 ≤ σ
/-- PrDep含depth及sizes -/
structure PrDep (p:ℕ) [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] (dep:ι → ℕ) (n:ℕ)
    (a e σ:ℝ) where
  depth: ∀ l, 0 < dep l ∧ dep l ≤ n
  sizes:PairComm (Fintype.card (inrE dep)) n a e σ
  prime:σ^3 ≤ p
  Ω:FMS.{0} (midCl p)
  X:SubInfLeDep p Ω (fIff dep) (σ^2)
  E:(ι → ℤ) → psIdl (midCl p) dep
  dist: ∃ π, DepSurjDep p dep (midCl p) π E
  Z:FIffDep X.toMatZeroLocus (distBd6 (Fintype.card (inrE dep)) n a e σ) (1/(4*σ)) E
/-- 要求一般位置中传递Q条件 -/
def PrDep24 (Q: ∀ (p:ℕ) [Fact p.Prime] (ι:Type) [Fintype ι] [DecidableEq ι] (dep:ι → ℕ) (n:ℕ)
    (a e σ:ℝ), PrDep p dep n a e σ → ℝ → BindD → Prop):Prop :=
  ∀ (p:ℕ) [Fact p.Prime] (ι:Type) [Fintype ι] [DecidableEq ι] (dep:ι → ℕ) (n:ℕ) (a e σ:ℝ)
    (S:PrDep p dep n a e σ), Q p ι dep n a e σ S (Fintype.card (inrE dep)) (distBd6 (Fintype.card (inrE dep)) n a e σ)
end Arithmetic.AbcPoly
end
end

/- P.M57609 -/
section
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.FMS APF.SMS
open APF.PPM (sm6)
open APF.PPM.WittGeo (midCl srA exCastSubmat SASupp SubRead MatZeroLocus BindD CardSubMemH SACell fIff evalEqZero3 saMvP2)
open APF.PPM.WCP (ProjH inrE psIdl smDep5 wittVec2 finsuppWt DepSurjDep smDep smDep6 smDep4 valLtOne2 ev)
/-- 要求存在X满足等式 -/
def PrNeZero81:Prop := ∀ (p:ℕ) [Fact p.Prime] [NeZero p] (W:ResGeo.ResGG p) (n:ℕ)
  (ζ:Ultralimits.BotCases W n) (κ:ℝ) (B:Type) [Fintype B] [DecidableEq B] (j:B → ℕ)
  (E:B × Bool → ResGeo.MSS → ZMod (p^n)) (d:CardSubMemH ζ κ j E), ∃ X:SubInfLeDep p W.M j κ, X.toMatZeroLocus = d.midMem
/-- 要求在分次算子中要求存在s -/
def Pr35:Prop := ∀ (p:ℕ) [Fact p.Prime] (B:Type) [Fintype B] [DecidableEq B] (j:B → ℕ) (c:ℕ)
  (η:ℝ), 0 < η → ∃ s:ℕ, ∀ (M:FMS.{0} (midCl p)) (w:SubRead M j c), Nonempty (LiftInfDep w s η)
/-- 验证分次算子的G.IsLocalIdeal -/
def PrCell:Prop := ∀ (p:ℕ) [Fact p.Prime] (B:Type) [Fintype B] [DecidableEq B] (j:B → ℕ)
  (Ω:FMS.{0} (midCl p)) (κ:ℝ) (X:MatZeroLocus p Ω j κ) (P:BindD) (D:ℕ) (G:SASupp (X.FlipH P) (B → ℕ)),
  (∀ H:Set (B → ℕ), G.midFldGt H = X.algIndepEqZero P (X.C.cell {ω | ∃ h ∈ H, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β})) →
  ∀ S, X.C.MsSetCell S → G.IsLocalIdeal (X.algIndepEqZero P S)
/-- 定义PrTop -/
def PrTop:Prop := ∀ (p:ℕ) [Fact p.Prime] (B:Type) [Fintype B] [DecidableEq B] (j:B → ℕ)
  (Ω:FMS.{0} (midCl p)) (κ:ℝ) (X:MatZeroLocus p Ω j κ) (P:BindD) (c:ℕ) (η:ℝ), 0 < η →
  ∀ᶠ D in atTop, SACell X D c → Nonempty (ComapDep X P D η)
/-- 要求存在π满足有界条件 -/
def PrDep33:Prop := ∀ (p:ℕ) [Fact p.Prime] (ι:Type) [Fintype ι] [DecidableEq ι] (dep:ι → ℕ),
  ∃ π e, DepSurjDep p dep (midCl p) π e ∧ ∀ (Ω:FMS.{0} (midCl p)) (κ:ℝ) (X:MatZeroLocus p Ω (fIff dep) κ) (P:BindD) (D:ℕ) (η:ℝ),
    0 ≤ P.R+P.Δ → Fintype.card (inrE dep)*(P.R+P.Δ+2) < p → ComapDep X P D η → Nonempty (FIffDep X P η e)
/-- 分次算子中Z.ϱ φ为单位 -/
def AddPderiv:Prop := ∀ (p:ℕ) [Fact p.Prime] (ι:Type) [Fintype ι] [DecidableEq ι] (dep:ι → ℕ)
  (Z:PrInrDep p dep), (∀ (a:ProjH dep) t u, Z.G.π u*Z.ϱ (MvPolynomial.monomial a 1)*Z.G.π t ≠ 0 →
    ∀ ω:ι → ℝ, dep31 p ω u = dep31 p ω t+finsuppWt p ω a) ∧
  ∀ φ, MvPolynomial.constantCoeff φ = 1 → IsUnit (Z.ϱ φ)
/-- 分次算子中Z.DepDegDep非空 -/
def PrDep32:Prop := ∀ (p:ℕ) [Fact p.Prime] (ι:Type) [Fintype ι] [DecidableEq ι] (dep:ι → ℕ)
  (Z:PrInrDep p dep) (h:ℕ), Nonempty (Z.DepDegDep h)
/-- 要求合并差与和的条件 -/
def PrSub:Prop := ∀ (p:ℕ) [Fact p.Prime] (B:Type) [Fintype B] [DecidableEq B] (j:B → ℕ)
  (Ω N:FMS.{0} (midCl p)) (κ η r:ℝ) (X:MatZeroLocus p Ω j κ) (P:BindD) (G:SASupp N (B → ℕ)) (τ:(B → ℕ) → B → ℝ)
  (L:LiftDep X P η G τ r) (S S':Ω.Sub Unit), S ≤ X.M P →
  (X.smMat5 P ≤ S → X.smMat5 P ≤ S' → S' ≤ X.M P → |RLat.rel S S'-RLat.rel (L.lift S) (L.lift S')| ≤ η ∧
    RLat.rel (L.lift (S ⊔ S')) (L.lift S ⊔ L.lift S') ≤ 2*η) ∧
  (S' ≤ S → rank (L.lift S)-rank (L.lift S') ≤ rank S-rank S'+η)
/-- 定义DistBd -/
def DistBd:Prop := ∀ (b n:ℕ) (a e σ:ℝ) (P:BindD), PairComm b n a e σ → P = distBd6 b n a e σ →
  80*b ≤ P.Δ ∧ 8*P.Δ ≤ P.N ∧ 2*b*P.Δ = e*P.N ∧ 24*P.N ≤ σ ∧ 3*σ ≤ P.A ∧ 8*b*(P.A*P.N) ≤ σ^2 ∧
    1000*b*n ≤ σ ∧ b*(P.R+P.Δ+2) < σ^3
/-- 用2/5*w/σ控制real -/
def RealDepH:Prop := ∀ (B:Type) [Fintype B] (j:B → ℕ) (σ c w:ℝ) (T:Finset B), 0 < σ → 0 ≤ w → T.Nonempty →
  (exCastSubmat j (σ^2)).real {ω | c ≤ ∑ β ∈ T, (ω β).1 ∧ ∑ β ∈ T, (ω β).1 ≤ c+w} ≤ 2/5*w/σ
/-- 要求存在v满足有界条件 -/
def DepCard5:Prop := ∀ (ι:Type) [Fintype ι] [DecidableEq ι] (dep:ι → ℕ) (n:ℕ) (a e σ:ℝ) (P:BindD),
  (∀ l, dep l ≤ n) → PairComm (Fintype.card (inrE dep)) n a e σ → P = distBd6 (Fintype.card (inrE dep)) n a e σ →
  ∃ v:ℝ, 2*elimInrDep9 dep n a e ≤ v ∧
    v ≤ (exCastSubmat (fIff dep) (σ^2)).real (P.srCl ∩ {ω | ∀ β, P.Δ+6 ≤ P.y ω β ∧ P.y ω β < 2*P.Δ}) ∧
    (∀ I:Finset (inrE dep), (exCastSubmat (fIff dep) (σ^2)).real (P.srCl ∩ {ω | ∀ β,
      P.y ω β-(if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2*P.Δ+6)}) ≤ 3*v) ∧
    (exCastSubmat (fIff dep) (σ^2)).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ 1/σ
/-- 验证分次算子的PrDep24 -/
def SmLift:Prop := PrDep24 fun p _ ι _ _ _ _ _ e _ S _ P => S.X.smMat5 P ≤ S.X.psIdl P ∧ S.X.psIdl P ≤ S.X.M P ∧
  S.Z.G.midFldGt {t | (1+e)*P.N ≤ dep31 p 1 t} ≤ S.Z.L.lift (S.X.psIdl P) ∧
  S.Z.L.lift (S.X.psIdl P) ≤ S.Z.G.midFldGt {t | (1-e)*P.N ≤ dep31 p 1 t} ∧
  ∀ (ω:ι → ℝ≥0) (γ:ℝ), (∀ l, ω l ≤ 1) → S.Z.L.lift (szZMod S.X.toMatZeroLocus P (.c ω γ)) ≤
    S.Z.G.midFldGt {t | (γ-e)*P.N ≤ dep31 p (fun l => ω l) t ∨ (1-e)*P.N ≤ dep31 p 1 t}
/-- 验证分次算子的PrDep24 -/
def CardLift:Prop := PrDep24 fun _ _ _ _ _ _ _ _ _ σ S b P => ∀ z T (θ:ℝ), T.Nonempty →
  S.Z.cardE (.t z T θ) ≤ S.Z.L.lift (szZMod S.X.toMatZeroLocus P (.t z T θ)) ∧
    RLat.rel (S.Z.L.lift (szZMod S.X.toMatZeroLocus P (.t z T θ))) (S.Z.cardE (.t z T θ)) ≤ (18/5*b+3/4)/σ
/-- 验证分次算子的PrDep24 -/
def SmAll3:Prop := PrDep24 fun _ _ ι _ _ _ _ _ _ σ S b P => ∀ K:sm6 (IhCases ι (ι → ℤ)), K.ForAllA NatAbsMin →
  (S.X.psIdl P ≤ K.eval (szZMod S.X.toMatZeroLocus P) ∧ K.eval (szZMod S.X.toMatZeroLocus P) ≤ S.X.M P) ∧
  K.eval S.Z.cardE ≤ S.Z.L.lift (K.eval (szZMod S.X.toMatZeroLocus P)) ∧
    RLat.rel (S.Z.L.lift (K.eval (szZMod S.X.toMatZeroLocus P))) (K.eval S.Z.cardE) ≤ saMvP2 K*(5*b/σ)
/-- 要求PrDep24不属于和 -/
def DepInr2:Prop := PrDep24 fun p _ _ _ _ dep _ a _ σ S _ P => ∀ (I:Finset (inrE dep)), ∀ β ∉ I,
  rank (S.Z.G.midFldGt {t | ∀ β', elimInrDep5 p t β'-(if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ+3) (2*P.Δ+3)} ⊓
           Sub.sub18 (S.Z.ν β^(p^β.1.2 * ⌈P.N⌉₊)) ⊥) ≤
    Real.exp (-(a-1)^2/4)*(exCastSubmat (fIff dep) (σ^2)).real (P.srCl ∩ {ω | ∀ β',
      P.y ω β'-(if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2*P.Δ+6)}) +
    (exCastSubmat (fIff dep) (σ^2)).real {ω | ∃ β', P.R ≤ (ω β').2}+1/(2*σ)
/-- 分次算子中差的上界 -/
def DepBox:Prop := PrDep24 fun _ _ _ _ _ dep n a e σ S b P => elimInrDep9 dep n a e-3/2*b/σ ≤
  rank (S.Z.box (P.Δ+3) (2*P.Δ+3))-rank (S.Z.box (P.Δ+3) (2*P.Δ+3) ⊓ S.Z.kernel ⌈P.N⌉₊)
/-- 验证分次算子的PrDep24 -/
def DepSm3:Prop := PrDep24 fun p _ ι _ _ dep _ _ e _ S _ P => ∀ (ρ:S.Z.DepDegDep ⌈P.N⌉₊) z
  (K:sm6 (IhCases ι (ι → ℤ))) (U:S.Z.N.Sub Unit), K.ForAllA NatAbsMin → smDep6 p dep (midCl p) 1 ((1-e)*P.N) ≤
    smSm4 p dep P.N ((1-e)*P.N) (K.map (negLeNegTransLt e) ⊓ .atom (.t z Finset.univ (2*e))) →
  U ≤ S.Z.G.midFldGt {t | dep31 p 1 t ≤ 2*e*P.N} → U.sub3 (S.Z.ϱ (S.E z)) ≤ K.eval S.Z.cardE →
  ∀ a:ProjH dep, finsuppWt p 1 a < (1-e)*P.N → U.sub3 (ρ.π a) = ⊥
/-- 要求E z属于并 -/
def PrDep34:Prop := ∀ (p:ℕ) [Fact p.Prime] (ι:Type) [Fintype ι] [DecidableEq ι] (dep:ι → ℕ) π E,
  DepSurjDep p dep (midCl p) π E → ∀ (N x:ℝ) (z:ι → ℤ) (ws:List (ι → ℤ)) (T:Finset ι), 0 < N → N ≤ p →
  (∀ F ∈ smDep6 p dep (midCl p) 1 N, (∀ w ∈ ws, F ∈ smDep4 dep (midCl p) (wittVec2 p (midCl p) w) (valLtOne2 T) x) →
    ev (midCl p) dep (wittVec2 p (midCl p) z) F = 0) →
  E z ∈ (⨆ w ∈ ws, (PPM.WCP.smDep10 p dep (midCl p) (valLtOne2 T) x).map (LinearMap.mulLeft (midCl p) (E w))) ⊔
    PPM.WCP.smDep9 p dep (midCl p) 1 N
/-- 验证分次算子的PrDep24 -/
def PrimesSub2:Prop := PrDep24 fun p _ _ _ _ dep _ _ e σ S b P => ∀ z w ws T T' (x x':ℝ), T.Nonempty → T ⊆ T' →
  (∀ F ∈ smDep6 p dep (midCl p) 1 ((1+e)*P.N), (∀ v ∈ w :: ws, F ∈ smDep4 dep (midCl p) (wittVec2 p (midCl p) v) (valLtOne2 T) (x*P.N)) →
    ev (midCl p) dep (wittVec2 p (midCl p) z) F = 0) →
  RLat.rel (szZMod S.X.toMatZeroLocus P (.t z T' x')) ((zMod41 w ws T (x+x'+e)).eval (szZMod S.X.toMatZeroLocus P)) ≤ 5*b/σ
/-- 验证分次算子的PrDep24 -/
def SpaceNhd:Prop := PrDep24 fun p _ ι _ _ dep n a e σ S b P => ∀ z T (x:ℝ) (K:sm6 (IhCases ι (ι → ℤ))),
  T.Nonempty → e ≤ x → K.ForAllA NatAbsMin → smDep6 p dep (midCl p) 1 ((1-e)*P.N) ≤
    smSm4 p dep P.N ((1-e)*P.N) (K.map (negLeNegTransLt e) ⊓ .atom (.t z Finset.univ (2*e))) →
  elimInrDep9 dep n a e-(saMvP2 K+1)*(5*b/σ) ≤
    RLat.rel (szZMod S.X.toMatZeroLocus P (.t z T x)) (K.eval (szZMod S.X.toMatZeroLocus P))
/-- 要求存在H满足归属条件 -/
def PrDep35:Prop := ∀ (p:ℕ) [Fact p.Prime] (ι:Type) [Fintype ι] [DecidableEq ι] (dep:ι → ℕ) (z:ι → ℤ)
  (F G:psIdl (midCl p) dep) (x:ℝ), ev (midCl p) dep (wittVec2 p (midCl p) z) F ≠ 0 →
  ∃ H ∈ smDep p dep (midCl p) 1 x, G-F*H ∈ smDep4 dep (midCl p) (wittVec2 p (midCl p) z) (valLtOne2 Finset.univ) x
/-- 要求F.1属于smSm4 -/
def PrDep23:Prop := ∀ (p:ℕ) [Fact p.Prime] (ι V:Type) [Fintype ι] [DecidableEq ι] (dep:ι → ℕ) (N e:ℝ)
  (y y':V → ι → ℤ) (K:sm6 (IhCases ι V)), (∀ v l, y v l ≡ y' v l [ZMOD (p:ℤ)^dep l]) →
  ∀ F ∈ ConstTuple.smSm3 p dep ((1-e)*N) y K,
    F.1 ∈ smSm4 p dep N ((1-e)*N) (((K.map (maxSm e)).map (G.ptA y')).map (negLeNegTransLt e))
/-- 定义DepCard4 -/
def DepCard4:Prop := ∀ (ι:Type) [Fintype ι] (dep:ι → ℕ) (n c E:ℕ) (a b F:ℝ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → Fintype.card ι ≤ c → 4 ≤ E → a = sqrtLog (c*n) → b = Fintype.card (inrE dep) →
  F = logLog c n E → 3 ≤ a ∧ 6*b ≤ Real.exp ((a-1)^2/4) ∧ 2 ≤ F*elimInrDep9 dep n a (1/E) ∧
    320*b^3*n*a*E^2 ≤ F
/-- 要求Pr35→PrCell→PrTop -/
def PrLift:Prop := Pr35 → PrCell → PrTop
/-- 要求DistBd→DepCard5 -/
def Lift28:Prop := DistBd → DepCard5
/-- 要求DistBd→SmLift -/
def Lift27:Prop := DistBd → SmLift
/-- 验证分次算子的CardLift -/
def Lift23:Prop := DistBd → AddPderiv → PrSub → RealDepH → SmLift → CardLift
/-- 验证分次算子的SmAll3 -/
def Lift29:Prop := DistBd → PrSub → SmLift → CardLift → SmAll3
/-- 要求DistBd→PrSub→DepInr2 -/
def Lift6:Prop := DistBd → PrSub → DepInr2
/-- 验证分次算子的DepBox -/
def Lift5:Prop := DistBd → DepCard5 → DepInr2 → DepBox
/-- 要求DistBd→SmLift→DepSm3 -/
def Ar420:Prop := DistBd → SmLift → DepSm3
/-- 验证分次算子的PrimesSub2 -/
def DepTransfer:Prop :=
  DistBd → AddPderiv → PrSub → SmLift → CardLift → SmAll3 → PrDep34 → PrimesSub2
/-- 验证分次算子的SpaceNhd -/
def Ar35:Prop := DistBd → AddPderiv → PrSub → SmLift → PrDep32 → CardLift → SmAll3 →
  DepBox → DepSm3 → SpaceNhd
/-- 要求DepCard logLog -/
def Ar53:Prop := DistBd → PrNeZero81 → PrTop → PrDep33 → PrimesSub2 →
  SpaceNhd → PrDep35 → PrDep23 → DepCard4 → DepCard logLog
/-- 分次算子中有DepCard logLog -/
theorem signScale (midMem:PrNeZero81) (subA:Pr35) (trace:PrCell) (smE:PrLift)
    (cells:PrDep33) (shift:AddPderiv) (res:PrDep32) (len:PrSub) (scale:DistBd)
    (cardBd2:RealDepH) (box:Lift28) (signE:Lift27) (opTgt:Lift23) (word:Lift29)
    (block:Lift6) (kernel:Lift5) (hValueEqZero_4:Ar420) (point:PrDep34)
    (upper:DepTransfer) (lower:Ar35) (unit:PrDep35) (maxSm:PrDep23) (bound:DepCard4)
    (glue:Ar53):DepCard logLog :=
  have hf := signE scale
  have hn := opTgt scale shift len cardBd2 hf
  have hw := word scale len hf hn
  glue scale midMem (smE subA trace) cells (upper scale shift len hf hn hw point)
    (lower scale shift len hf res hn hw (kernel scale (box scale) (block scale len)) (hValueEqZero_4 scale hf)) unit maxSm bound
end Arithmetic.AbcPoly
end
end

/- P.M10111 -/
section
open APF APF.FMS APF.SMS
open APF.PPM.WittGeo (midCl SASupp evalEqZero3)
open APF.PPM.WCP (ProjH inrE psIdl finsuppWt valLtOne2)
noncomputable section
namespace Arithmetic.AbcPoly.IsOrderedOrder
section Grading
variable {K:Type} [Field K] {M:FMS.{0} K} {κ:Type} (G:SASupp M κ)
/-- 化简得G.degMinpoly ∅=0 -/
theorem emptyEqZero:G.degMinpoly ∅ = 0 := by simp [SASupp.degMinpoly]
open Classical in
/-- 分类证核对积与分段式相等 -/
theorem mul449 (s:Set κ) (t:κ) :
    G.degMinpoly s*G.π t = if t ∈ s then G.π t else 0 := by
  rw [← G.inlEqSingleEq t, G.mulEqInter]
  split_ifs with h
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]
  · rw [Set.inter_singleton_eq_empty.2 h, emptyEqZero]
open Classical in
/-- 核对G.π t'*G.π t与t'相等 -/
theorem mul1033 (t' t:κ):G.π t'*G.π t = if t' = t then G.π t else 0 := by
  split_ifs with h
  · rw [h, G.idem]
  · exact G.suppE _ _ h
/-- 将有限和化为1 -/
theorem suppEqOne: ∑ u ∈ G.π.support, G.π u = 1 := G.total
/-- 将G.degMinpoly展开为有限和 -/
theorem sum423 (s:Finset κ):G.degMinpoly ↑s = ∑ u ∈ s, G.π u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [emptyEqZero]
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, G.unionEqAdd (by simpa using ha), G.inlEqSingleEq, ih,
      Finset.sum_insert ha]
/-- 逐项，将积展开为有限和 -/
theorem tEqSupp (x y:M.toSMS.saEnd) (t t'':κ):G.π t''*(x*y)*G.π t =
    ∑ u ∈ G.π.support, G.π t''*x*G.π u*(G.π u*y*G.π t) := by
  calc G.π t''*(x*y)*G.π t = G.π t''*(x*(∑ u ∈ G.π.support, G.π u)*y)*G.π t := by
        rw [suppEqOne, mul_one]
    _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        calc G.π t''*(x*G.π u*y)*G.π t = G.π t''*x*(G.π u*G.π u)*y*G.π t := by
              rw [G.idem]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]
/-- 改写得x*G.π t=0 -/
theorem mulEqZero39 {x:M.toSMS.saEnd} {t:κ} (h: ∀ t', G.π t'*x*G.π t = 0) :
    x*G.π t = 0 := by
  calc x*G.π t = (∑ u ∈ G.π.support, G.π u)*x*G.π t := by rw [suppEqOne, one_mul]
    _ = 0 := by rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_eq_zero fun u _ => h u
/-- 改写得x=0 -/
theorem xEqZero30 {x:M.toSMS.saEnd} (h: ∀ t t', G.π t'*x*G.π t = 0) :
    x = 0 := by
  calc x = x * ∑ u ∈ G.π.support, G.π u := by rw [suppEqOne, mul_one]
    _ = 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun u _ => mulEqZero39 G (h u)
/-- 属于(G.midFldGt s).1的判据 -/
theorem iffInterSelf {s:Set κ} {x:Unit → M.toSMS.W} :
    x ∈ (G.midFldGt s).1 ↔ ∀ i, (G.degMinpoly s).1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  have e := congrArg (fun f:M.toSMS.saEnd => f.1 (y i)) (G.mulEqInter s s)
  simpa [Set.inter_self] using e
/-- 要求f*G.π t=G.π (t+δ)*f -/
def Ar19 [Add κ] (f:M.toSMS.saEnd) (δ:κ):Prop := ∀ t, f*G.π t = G.π (t+δ)*f
/-- 核对G.degMinpoly s*f与积相等 -/
theorem mulEqAdd34 [Add κ] {f:M.toSMS.saEnd} {δ:κ} (hf:Ar19 G f δ)
    (s:Set κ):G.degMinpoly s*f = f*G.degMinpoly {t | t+δ ∈ s} := by
  classical
  calc G.degMinpoly s*f = ∑ u ∈ G.π.support, G.degMinpoly s*(f*G.π u) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, suppEqOne, mul_one]
    _ = ∑ u ∈ G.π.support, f*(if u+δ ∈ s then G.π u else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hf u, ← mul_assoc, mul449]
        split_ifs
        · exact (hf u).symm
        · simp
    _ = f*G.degMinpoly {t | t+δ ∈ s} := by
        rw [← Finset.mul_sum]; simp [SASupp.degMinpoly, Finsupp.sum]
/-- 改写得Commute f (G.degMinpoly s) -/
theorem commute30 [Add κ] {f:M.toSMS.saEnd} {δ:κ} (hf:Ar19 G f δ)
    {s:Set κ} (hs: ∀ t, t+δ ∈ s ↔ t ∈ s):Commute f (G.degMinpoly s) := by
  rw [Commute, SemiconjBy, mulEqAdd34 G hf, show {t | t+δ ∈ s} = s from Set.ext hs]
/-- 改写得Ar19 G (f*g) (δ'+δ) -/
theorem Ar19.mul [AddSemigroup κ] {f g:M.toSMS.saEnd} {δ δ':κ} (hf:Ar19 G f δ)
    (hg:Ar19 G g δ'):Ar19 G (f*g) (δ'+δ) := fun t => by
  rw [mul_assoc, hg t, ← mul_assoc, hf, mul_assoc, add_assoc]
/-- 对n归纳得Ar19 G (f^n) (n•δ) -/
theorem Ar19.pow [AddMonoid κ] {f:M.toSMS.saEnd} {δ:κ} (hf:Ar19 G f δ) (n:ℕ) :
    Ar19 G (f^n) (n • δ) := by
  induction n with
  | zero => intro t; simp
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul G hf
/-- 属于(⊥:M.Sub Unit).1的判据 -/
theorem subIff40 {x:Unit → M.toSMS.W}:x ∈ (⊥ : M.Sub Unit).1 ↔ x = 0 := by
  rw [Sub.subEqBot3, Submodule.mem_bot]
/-- 按定义得(f*g).1 w=f.1 (g.1 w) -/
theorem mul604 (f g:M.toSMS.saEnd) (w:M.toSMS.W):(f*g).1 w = f.1 (g.1 w) := rfl
end Grading
section CoeffFinsupp
variable {K:Type} [Field K] {M:FMS.{0} K} {ι:Type} {dep:ι → ℕ} (G:SASupp M (inrE dep → ℕ))
  {V:Type} [AddCommGroup V] [PartialOrder V] (wt:inrE dep → V)
/-- 用和控制c t+w -/
def CoeffFinsupp (c c':(inrE dep → ℕ) → V) (F:AddMonoidAlgebra M.toSMS.saEnd (ProjH dep))
    (w:V):Prop :=
  ∀ a t t', G.π t'*F.coeff a*G.π t ≠ 0 → c t+w ≤ Finsupp.weight wt a+c' t'
variable {G wt} {c c' c'':(inrE dep → ℕ) → V} {F F':AddMonoidAlgebra M.toSMS.saEnd (ProjH dep)}
  {w w':V}
/-- 推出CoeffFinsupp G wt c c' F w' -/
theorem CoeffFinsupp.mono [IsOrderedAddMonoid V] (h:CoeffFinsupp G wt c c' F w) (hw:w' ≤ w) :
    CoeffFinsupp G wt c c' F w' :=
  fun a t t' hNeA => (add_le_add_right hw _).trans (h a t t' hNeA)
/-- 化简得CoeffFinsupp G wt c c' 0 w -/
theorem ar154:CoeffFinsupp G wt c c' 0 w := fun a t t' hNeA => by simp at hNeA
/-- 推出CoeffFinsupp G wt c c' (F+F') w -/
theorem CoeffFinsupp.add (h:CoeffFinsupp G wt c c' F w) (h':CoeffFinsupp G wt c c' F' w) :
    CoeffFinsupp G wt c c' (F+F') w := by
  intro a t t' hNeA
  by_contra hlt
  apply hNeA
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, add_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), add_zero]
/-- 推出CoeffFinsupp G wt c c' (F-F') w -/
theorem CoeffFinsupp.midFldGt (h:CoeffFinsupp G wt c c' F w) (h':CoeffFinsupp G wt c c' F' w) :
    CoeffFinsupp G wt c c' (F-F') w := by
  intro a t t' hNeA
  by_contra hlt
  apply hNeA
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, mul_sub, sub_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), sub_zero]
/-- 对s归纳证求和保持CoeffFinsupp -/
theorem sumMem31 {κ:Type} (s:Finset κ)
    {F:κ → AddMonoidAlgebra M.toSMS.saEnd (ProjH dep)} (h: ∀ k ∈ s, CoeffFinsupp G wt c c' (F k) w) :
    CoeffFinsupp G wt c c' (∑ k ∈ s, F k) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ar154:CoeffFinsupp G wt c c' 0 w)
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k (by simp)).add (ih fun j hj => h j (by simp [hj]))
/-- 用h推出CoeffFinsupp -/
theorem amSingle8 {m:ProjH dep} {f:M.toSMS.saEnd}
    (h: ∀ t t', G.π t'*f*G.π t ≠ 0 → c t+w ≤ Finsupp.weight wt m+c' t') :
    CoeffFinsupp G wt c c' (AddMonoidAlgebra.single m f) w := by
  classical
  intro a t t' hNeA
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hNeA
  split_ifs at hNeA with ha
  · subst ha; exact h t t' hNeA
  · simp at hNeA
/-- 反证传递CoeffFinsupp条件 -/
theorem CoeffFinsupp.mul [IsOrderedAddMonoid V] (h':CoeffFinsupp G wt c' c'' F' w')
    (h:CoeffFinsupp G wt c c' F w):CoeffFinsupp G wt c c'' (F'*F) (w+w') := by
  classical
  intro a t t'' hNeA
  by_contra hlt
  apply hNeA
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => ?_
  split_ifs with ha
  · rw [tEqSupp]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_contra hu
    have h₁ := h' a₁ u t'' (left_ne_zero_of_mul hu)
    have h₂ := h a₂ t u (right_ne_zero_of_mul hu)
    apply hlt
    rw [← ha, map_add]
    calc c t+(w+w') = c t+w+w' := (add_assoc _ _ _).symm
      _ ≤ Finsupp.weight wt a₂+c' u+w' := by gcongr
      _ = Finsupp.weight wt a₂+(c' u+w') := add_assoc _ _ _
      _ ≤ Finsupp.weight wt a₂+(Finsupp.weight wt a₁+c'' t'') := by gcongr
      _ = Finsupp.weight wt a₁+Finsupp.weight wt a₂+c'' t'' := by abel
  · simp
/-- 反证得CoeffFinsupp G wt c c' 1 0 -/
theorem amOneDef (hc: ∀ t, c t ≤ c' t):CoeffFinsupp G wt c c' 1 0 := by
  rw [AddMonoidAlgebra.one_def]
  refine amSingle8 fun t t' hNeA => ?_
  rw [mul_one, mul1033] at hNeA
  split_ifs at hNeA with ht
  · subst ht; simpa using hc t'
  · exact absurd rfl hNeA
/-- 用mul推出CoeffFinsupp -/
theorem CoeffFinsupp.pow [IsOrderedAddMonoid V] (h:CoeffFinsupp G wt c c F w) (n:ℕ) :
    CoeffFinsupp G wt c c (F^n) (n • w) := by
  induction n with
  | zero => simpa using (amOneDef fun _ => le_rfl:CoeffFinsupp G wt c c 1 0)
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul h
/-- 推出a*c-b*d=(a-b)*c+b*(c-d) -/
private theorem differenceProducts {R : Type} [Ring R] (a b c d : R) :
    a*c - b*d = (a-b)*c + b*(c-d) := by noncomm_ring
/-- 用幂律，把差化为和 -/
private theorem differencePowers {R : Type} [Ring R] (a b : R) (v : ℕ) :
    a^(v+1)-b^(v+1) = a*(a^v-b^v)+(a-b)*b^v := by
  rw [pow_succ', pow_succ']
  noncomm_ring
/-- 逐项，把有限和化为和 -/
private theorem sumStep {R : Type} [Ring R] {n : ℕ} {f g : ℕ → R} (x : R)
    (h : ∀ u ∈ Finset.range n, f u = g u) :
    (∑ u ∈ Finset.range n, f u) = (∑ u ∈ Finset.range n, g u)+x-x := by
  rw [add_sub_cancel_right]
  exact Finset.sum_congr rfl h
/-- 推出(a-b)*c-d+b*c=a*c-d -/
private theorem cancelShift {R : Type} [Ring R] (a b c d : R) :
    (a-b)*c-d+b*c = a*c-d := by noncomm_ring
/-- 用ar154推出CoeffFinsupp -/
theorem CoeffFinsupp.powZeroSelf [IsOrderedAddMonoid V]
    {A B:AddMonoidAlgebra M.toSMS.saEnd (ProjH dep)} {x:V} (hA:CoeffFinsupp G wt c c A x)
    (hB:CoeffFinsupp G wt c c B x) (hAB:CoeffFinsupp G wt c c (A-B) (x+x)) (v:ℕ) :
    CoeffFinsupp G wt c c (A^v-B^v) ((v+1) • x) := by
  induction v with
  | zero => rw [pow_zero, pow_zero, sub_self]; exact ar154
  | succ v ih =>
    have e:A^(v+1)-B^(v+1) = A*(A^v-B^v)+(A-B)*B^v := by
      exact differencePowers A B v
    rw [e]
    refine ((hA.mul ih).mono (le_of_eq ?_)).add (((hAB.mul (hB.pow v))).mono (le_of_eq ?_))
    · rw [succ_nsmul _ (v+1)]
    · simp only [add_smul, one_smul, add_assoc]
/-- 分类验证CoeffFinsupp -/
theorem amSingle {f:M.toSMS.saEnd} {δ:inrE dep → ℕ} (hf:Ar19 G f δ)
    (h: ∀ t, c t+w ≤ c' (t+δ)):CoeffFinsupp G wt c c' (AddMonoidAlgebra.single 0 f) w := by
  refine amSingle8 fun t t' hNeA => ?_
  rw [mul_assoc, hf t, ← mul_assoc, mul1033] at hNeA
  split_ifs at hNeA with ht
  · subst ht; simpa using h t
  · simp at hNeA
/-- 分类验证CoeffFinsupp -/
theorem amSingle2 {s:Set (inrE dep → ℕ)} (h: ∀ t ∈ s, c t+w ≤ c' t) :
    CoeffFinsupp G wt c c' (AddMonoidAlgebra.single 0 (G.degMinpoly s)) w := by
  refine amSingle8 fun t t' hNeA => ?_
  rw [mul_assoc, mul449] at hNeA
  split_ifs at hNeA with hs
  · rw [mul1033] at hNeA
    split_ifs at hNeA with ht
    · subst ht; simpa using h _ hs
    · simp at hNeA
  · simp at hNeA
/-- 分类验证CoeffFinsupp -/
theorem amSingle3 [IsOrderedAddMonoid V] (β:inrE dep) :
    CoeffFinsupp G wt c c (AddMonoidAlgebra.single (Finsupp.single β 1) 1) (wt β) := by
  refine amSingle8 fun t t' hNeA => ?_
  rw [mul_one, mul1033] at hNeA
  split_ifs at hNeA with ht
  · subst ht
    rw [Finsupp.weight_single, one_smul, add_comm]
  · simp at hNeA
/-- 化简验证CoeffFinsupp -/
theorem addNonnegGt [IsOrderedAddMonoid V] (hw: ∀ a:ProjH dep, 0 ≤ Finsupp.weight wt a)
    (hc: ∀ t, 0 ≤ c' t) (F:AddMonoidAlgebra M.toSMS.saEnd (ProjH dep)) :
    CoeffFinsupp G wt (fun _ => 0) c' F 0 :=
  fun a _ t' _ => by simpa using add_nonneg (hw a) (hc t')
end CoeffFinsupp
section Weight
variable {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ}
  {V:Type} [AddCommGroup V] (wt:inrE dep → V)
/-- 用有限和定义ar118 -/
def ar118 (S:Finset (inrE dep)) (t:inrE dep → ℕ):V := ∑ β ∈ Sᶜ, t β • wt β
/-- 化简得ar118 wt Finset.univ t=0 -/
theorem univEqZero6 (t:inrE dep → ℕ):ar118 wt Finset.univ t = 0 := by
  simp [ar118]
/-- 将ar118值化为ar118 wt S t -/
theorem single69 {S:Finset (inrE dep)} {β:inrE dep} (hβ:β ∈ S) (n:ℕ)
    (t:inrE dep → ℕ):ar118 wt S (t+Pi.single β n) = ar118 wt S t := by
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have:γ ≠ β := fun e => (Finset.mem_compl.1 hγ) (e ▸ hβ)
  simp [this]
/-- 将ar118化为差 -/
theorem insertEqSub {S:Finset (inrE dep)} {β:inrE dep} (hβ:β ∉ S)
    (t:inrE dep → ℕ):ar118 wt (insert β S) t = ar118 wt S t-t β • wt β := by
  rw [ar118, ar118, Finset.compl_insert, Finset.sum_erase_eq_sub (Finset.mem_compl.2 hβ)]
/-- 逐项，将ar118化为和 -/
theorem addEqFinsupp {S:Finset (inrE dep)} (s:ProjH dep)
    (hs: ∀ γ ∈ s.support, γ ∉ S) (t:inrE dep → ℕ) :
    ar118 wt S (t+s) = ar118 wt S t+Finsupp.weight wt s := by
  rw [Finsupp.weight_eq_sum, ar118, ar118]
  rw [← Finset.sum_subset (Finset.subset_univ Sᶜ) fun γ _ hγ => ?_]
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ => by simp [add_smul]
  · have:γ ∉ s.support := fun h => hs γ h (by simpa using hγ)
    simp [Finsupp.notMem_support_iff.1 this]
end Weight
end Arithmetic.AbcPoly.IsOrderedOrder
end
end

/- P.M34782 -/
section
open APF APF.FMS APF.SMS
open APF.PPM.WittGeo (midCl SASupp evalEqZero3)
open APF.PPM.WCP (ProjH inrE psIdl finsuppWt valLtOne2)
noncomputable section
namespace Arithmetic.AbcPoly.IsOrderedOrder
section DepDegDep
variable {p:ℕ} [Fact p.Prime] {ι:Type} [DecidableEq ι] {dep:ι → ℕ}
  (Z:PrInrDep p dep) (h:ℕ)
/-- 定义AMCarrier -/
abbrev AMCarrier:Type := AddMonoidAlgebra Z.N.toSMS.saEnd (ProjH dep)
/-- 构造和saEnd8 -/
abbrev saEnd8:Z.N.toSMS.saEnd →+* AMCarrier Z := AddMonoidAlgebra.singleZeroRingHom
/-- 按定义求saEnd8的值 -/
theorem saEqAlg (f:Z.N.toSMS.saEnd) :
    saEnd8 Z f = AddMonoidAlgebra.single 0 f := rfl
/-- 取单点支撑的代数元 -/
def mvP350 (β:inrE dep):AMCarrier Z := AddMonoidAlgebra.single (Finsupp.single β 1) 1
/-- 用有限和定义saEnd5 -/
def saEnd5 (β:inrE dep):Z.N.toSMS.saEnd := ∑ s ∈ (Z.r β).support, Z.r β s
/-- 通过degMinpoly构造slice -/
def slice (β:inrE dep) (v:ℕ):Z.N.toSMS.saEnd := Z.G.degMinpoly {t | t β = v}
/-- 取ar178为p^β.1.2*h -/
def ar178 (p h:ℕ) (β:inrE dep):ℕ := p^β.1.2*h
/-- 用有限和定义rangeMvP -/
def rangeMvP (β:inrE dep):AMCarrier Z :=
  ∑ v ∈ Finset.range (ar178 p h β+1), (mvP350 Z β-saEnd8 Z (saEnd5 Z β))^v *
    saEnd8 Z (Z.ν β^(ar178 p h β-v)*slice Z β v)
/-- 用有限和定义rangeMvP2 -/
def rangeMvP2 (β:inrE dep):AMCarrier Z :=
  ∑ v ∈ Finset.range (ar178 p h β+1), mvP350 Z β^v *
    saEnd8 Z (Z.ν β^(ar178 p h β-v)*slice Z β v)
/-- 逐分支定义prodGt6 -/
def prodGt6 (F:inrE dep → AMCarrier Z):List (inrE dep) → AMCarrier Z
  | [] => 1
  | β :: l => prodGt6 F l*F β
/-- 将Z.ϱ化为和 -/
theorem mvPEqEnd (β:inrE dep):Z.ϱ (MvPolynomial.X β) = Z.ν β+saEnd5 Z β := by
  rw [Z.generator β, saEnd5, Finsupp.sum]
/-- 分次算子中有β.1.2<γ.1.2 -/
theorem ordBd {β:inrE dep} {s:ProjH dep} (hs:s ∈ (Z.r β).support) {γ:inrE dep}
    (hγ:γ ∈ s.support):β.1.2 < γ.1.2 :=
  ((Z.hSuppMem β s hs).1 γ hγ).2
/-- 反证得s j=0 -/
theorem valEqZero782 {β j:inrE dep} (hj:j.1.2 ≤ β.1.2) {s:ProjH dep}
    (hs:s ∈ (Z.r β).support):s j = 0 :=
  Finsupp.notMem_support_iff.1 fun hjs => absurd hj (not_le.2 (ordBd Z hs hjs))
/-- 用外延性验证Ar19 -/
theorem single27 (β:inrE dep) (n:ℕ):Ar19 Z.G (Z.ν β^n) (Pi.single β n) := by
  have e:n • (Pi.single β 1:inrE dep → ℕ) = Pi.single β n := by
    ext γ; by_cases hγ:γ = β <;> simp [hγ]
  simpa [e] using Ar19.pow Z.G (Z.atTopAlgebraMap β) n
/-- 化简验证Commute -/
theorem commuteSlice {j k:inrE dep} (hjk:j ≠ k) (n v:ℕ) :
    Commute (Z.ν k^n) (slice Z j v) :=
  commute30 Z.G (single27 Z k n) fun t => by simp [hjk]
/-- 推出Commute (Z.r k s) (slice Z j v) -/
theorem commuteSlice2 (k:inrE dep) {s:ProjH dep} {j:inrE dep} (hsj:s j = 0) (v:ℕ) :
    Commute (Z.r k s) (slice Z j v) :=
  commute30 Z.G (Z.hMulEqAdd k s) fun t => by simp [hsj]
/-- 验证分次算子的Commute -/
theorem commuteEnd4 {k j:inrE dep} (hj:j.1.2 ≤ k.1.2) (v:ℕ) :
    Commute (saEnd5 Z k) (slice Z j v) :=
  Commute.sum_left _ _ _ fun _ hs => commuteSlice2 Z k (valEqZero782 Z hj hs) v
/-- 推出Commute (saEnd5 Z k) (Z.ν j^n) -/
theorem commuteEnd3 (k j:inrE dep) (n:ℕ):Commute (saEnd5 Z k) (Z.ν j^n) :=
  Commute.sum_left _ _ _ fun s _ => ((Z.commute j k 0 s).2.1.symm).pow_right n
/-- 验证分次算子的Commute -/
theorem commuteEnd2 (k j:inrE dep):Commute (saEnd5 Z k) (saEnd5 Z j) :=
  Commute.sum_left _ _ _ fun s _ => Commute.sum_right _ _ _ fun s' _ => (Z.commute k j s s').2.2
/-- 推出Commute (mvP350 Z β) F -/
theorem commuteMvP2 (β:inrE dep) (F:AMCarrier Z):Commute (mvP350 Z β) F :=
  AddMonoidAlgebra.single_commute (fun _ => AddCommute.all _ _) (fun _ => Commute.one_left _) F
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- 用add_right推出Commute -/
theorem commuteEnd {j k:inrE dep} (hjk:j ≠ k) (hj:j.1.2 ≤ k.1.2) :
    Commute (rangeMvP Z h j) (saEnd8 Z (Z.ϱ (MvPolynomial.X k))) := by
  rw [mvPEqEnd]
  refine Commute.sum_left _ _ _ fun v _ => Commute.mul_left ?_ ((Commute.mul_left ?_ ?_).map _)
  · refine Commute.pow_left (Commute.sub_left (R := AMCarrier Z) (commuteMvP2 Z j _) (Commute.map ?_ _)) v
    exact Commute.add_right (by simpa using commuteEnd3 Z j k 1) (commuteEnd2 Z j k)
  · exact Commute.add_right ((Z.commute j k 0 0).1.pow_left _) (commuteEnd3 Z k j _).symm
  · exact Commute.add_right (by simpa using (commuteSlice Z hjk 1 v).symm)
      (commuteEnd4 Z hj v).symm
/-- 由slice推得sliceEqAdd -/
theorem sliceEqAdd (β:inrE dep) (v:ℕ) :
    slice Z β v*Z.ν β = Z.ν β*Z.G.degMinpoly {t | t β+1 = v} := by
  rw [slice, mulEqAdd34 Z.G (Z.atTopAlgebraMap β)]
  congr 2
  ext t; simp
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- 整数运算，把积化为差 -/
theorem saEqMvP (β:inrE dep) :
    rangeMvP Z h β*saEnd8 Z (Z.ϱ (MvPolynomial.X β)) = mvP350 Z β*rangeMvP Z h β -
      (mvP350 Z β-saEnd8 Z (saEnd5 Z β))^(ar178 p h β+1) *
        saEnd8 Z (slice Z β (ar178 p h β)) := by
  set A := mvP350 Z β-saEnd8 Z (saEnd5 Z β) with hA
  set T := ar178 p h β
  have hrestA:Commute (saEnd8 Z (saEnd5 Z β)) (rangeMvP Z h β) := by
    refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ((Commute.mul_right ?_ ?_).map _)
    · exact Commute.pow_right (Commute.sub_right (R := AMCarrier Z) (commuteMvP2 Z β _).symm (Commute.refl _)) v
    · exact commuteEnd3 Z β β _
    · exact commuteEnd4 Z le_rfl v
  have hnuAux:rangeMvP Z h β*saEnd8 Z (Z.ν β) =
      A*rangeMvP Z h β-A^(T+1)*saEnd8 Z (slice Z β T) := by
    simp only [rangeMvP, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0:A^0*saEnd8 Z (Z.ν β^(T-0)*slice Z β 0)*saEnd8 Z (Z.ν β) = 0 := by
      rw [mul_assoc, ← map_mul, mul_assoc, sliceEqAdd]
      simp [emptyEqZero]
    have hT:A*(A^T*saEnd8 Z (Z.ν β^(T-T)*slice Z β T)) =
        A^(T+1)*saEnd8 Z (slice Z β T) := by
      rw [Nat.sub_self, pow_zero, one_mul, ← mul_assoc, ← pow_succ']
    rw [h0, add_zero, hT]
    refine sumStep (R := AMCarrier Z) (n := T) (A^(T+1)*saEnd8 Z (slice Z β T)) fun u hu => ?_
    have e:T-(u+1)+1 = T-u := by have := Finset.mem_range.1 hu; omega
    calc A^(u+1)*saEnd8 Z (Z.ν β^(T-(u+1))*slice Z β (u+1)) *
          saEnd8 Z (Z.ν β)
        = A^(u+1)*saEnd8 Z (Z.ν β^(T-(u+1))*(slice Z β (u+1)*Z.ν β)) := by
          rw [mul_assoc, ← map_mul, mul_assoc]
      _ = A^(u+1)*saEnd8 Z (Z.ν β^(T-u)*slice Z β u) := by
          rw [sliceEqAdd, ← mul_assoc, ← pow_succ, e, slice]
          simp
      _ = A*(A^u*saEnd8 Z (Z.ν β^(T-u)*slice Z β u)) := by
          rw [pow_succ', mul_assoc]
  rw [mvPEqEnd, map_add, mul_add, hnuAux, ← hrestA.eq, hA]
  exact cancelShift (mvP350 Z β) (saEnd8 Z (saEnd5 Z β)) (rangeMvP Z h β) _
/-- 归纳，将prodGt6化为积 -/
theorem prodGtE2 (F:inrE dep → AMCarrier Z) (l₁ l₂:List (inrE dep)) :
    prodGt6 Z F (l₁ ++ l₂) = prodGt6 Z F l₂*prodGt6 Z F l₁ := by
  induction l₁ with
  | nil => simp [prodGt6]
  | cons β l ih => simp [prodGt6, ih, mul_assoc]
/-- 归纳得Commute (prodGt6 Z F l) x -/
theorem commuteProdGt (F:inrE dep → AMCarrier Z) (x:AMCarrier Z) (l:List (inrE dep))
    (hl: ∀ j ∈ l, Commute (F j) x):Commute (prodGt6 Z F l) x := by
  induction l with
  | nil => exact Commute.one_left x
  | cons β l ih => exact (ih fun j hj => hl j (by simp [hj])).mul_left (hl β (by simp))
/-- 用积定义saEnd4 -/
def saEnd4 (l:List (inrE dep)) (x:inrE dep → ℕ):Z.N.toSMS.saEnd :=
  (l.map fun β => Z.ν β^x β).prod
/-- 用和定义dep12 -/
def dep12 (l:List (inrE dep)) (x:inrE dep → ℕ):ProjH dep :=
  (l.map fun β => Finsupp.single β (x β)).sum
/-- 推出Commute (Z.ν β^m) (Z.ν γ^n) -/
theorem commute35 (β γ:inrE dep) (m n:ℕ):Commute (Z.ν β^m) (Z.ν γ^n) :=
  ((Z.commute β γ 0 0).1.pow_left m).pow_right n
/-- 对l归纳，将saEnd4化为积 -/
theorem saEnd2 (l:List (inrE dep)) (x y:inrE dep → ℕ) :
    saEnd4 Z l (x+y) = saEnd4 Z l x*saEnd4 Z l y := by
  induction l with
  | nil => simp [saEnd4]
  | cons β l ih =>
    simp only [saEnd4, List.map_cons, List.prod_cons] at ih ⊢
    have hc:Commute (Z.ν β^y β) (l.map fun γ => Z.ν γ^x γ).prod :=
      Commute.list_prod_right _ _ fun g hg => by
        obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hg
        exact commute35 Z β γ _ _
    rw [ih, Pi.add_apply, pow_add, mul_assoc, ← mul_assoc (Z.ν β^y β), hc.eq]
    simp only [mul_assoc]
/-- l₁换成l₂不改变saEnd4 -/
theorem saEndE {l₁ l₂:List (inrE dep)} (hl:l₁.Perm l₂) (x:inrE dep → ℕ) :
    saEnd4 Z l₁ x = saEnd4 Z l₂ x :=
  (hl.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun β γ =>
    commute35 Z β γ _ _))
/-- 选取δ满足Ar19 -/
theorem exSubalgEnd (l:List (inrE dep)) (x:inrE dep → ℕ) :
    ∃ δ, Ar19 Z.G (saEnd4 Z l x) δ := by
  induction l with
  | nil => exact ⟨0, fun t => by simp [saEnd4]⟩
  | cons β l ih =>
    obtain ⟨δ, hδ⟩ := ih
    exact ⟨δ+Pi.single β (x β), show Ar19 Z.G (Z.ν β^x β*saEnd4 Z l x) _ from
      (single27 Z β (x β)).mul Z.G hδ⟩
/-- 改写验证Commute -/
theorem commuteAlg {β γ:inrE dep} (hNe8:β ≠ γ) (m:ProjH dep) (k:ℕ) :
    Commute (AddMonoidAlgebra.single m (Z.ν β^k)) (rangeMvP2 Z h γ) := by
  refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ?_
  · exact ((commuteMvP2 Z γ _).symm).pow_right v
  · rw [saEqAlg]
    exact AddMonoidAlgebra.single_commute_single (AddCommute.all _ _)
      ((commute35 Z β γ _ _).mul_right (commuteSlice Z hNe8.symm k v))
/-- 分类证核对积与分段式相等 -/
theorem saEqAlg2 (β:inrE dep) (u:inrE dep → ℕ) :
    rangeMvP2 Z h β*saEnd8 Z (Z.G.π u) = if u β ≤ ar178 p h β then
      AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β^(ar178 p h β-u β)) *
        saEnd8 Z (Z.G.π u) else 0 := by
  classical
  have htermA: ∀ v, mvP350 Z β^v*saEnd8 Z (Z.ν β^(ar178 p h β-v)*slice Z β v) *
      saEnd8 Z (Z.G.π u) = if u β = v then AddMonoidAlgebra.single (Finsupp.single β (u β))
        (Z.ν β^(ar178 p h β-u β))*saEnd8 Z (Z.G.π u) else 0 := by
    intro v
    rw [mul_assoc, ← map_mul, mul_assoc, slice, mul449]
    by_cases hvAux:u β = v
    · subst hvAux
      simp only [Set.mem_ofPred_eq, ite_true, mvP350, AddMonoidAlgebra.single_pow, one_pow,
        saEqAlg, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
      simp
    · simp [hvAux]
  rw [rangeMvP2, Finset.sum_mul]
  simp only [htermA]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]
/-- 归纳证核对积与分段式相等 -/
theorem prodGtEqAlg (u:inrE dep → ℕ) (l:List (inrE dep)) (hl:l.Nodup) :
    prodGt6 Z (rangeMvP2 Z h) l*saEnd8 Z (Z.G.π u) =
      if ∀ β ∈ l, u β ≤ ar178 p h β then AddMonoidAlgebra.single (dep12 l u)
        (saEnd4 Z l fun β => ar178 p h β-u β)*saEnd8 Z (Z.G.π u) else 0 := by
  induction l with
  | nil => simp [prodGt6, dep12, saEnd4, AddMonoidAlgebra.one_def]
  | cons β l ih =>
    rw [List.nodup_cons] at hl
    rw [prodGt6, mul_assoc, saEqAlg2]
    by_cases hβ:u β ≤ ar178 p h β
    · rw [ite_eq_left hβ]
      have hc := commuteProdGt Z (rangeMvP2 Z h)
        (AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β^(ar178 p h β-u β))) l
        fun γ hγ => (commuteAlg Z h (β := β) (γ := γ)
          (fun e => hl.1 (e ▸ hγ)) _ _).symm
      rw [← mul_assoc, hc.eq, mul_assoc, ih hl.2]
      by_cases hrestA: ∀ γ ∈ l, u γ ≤ ar178 p h γ
      · have hallAux: ∀ γ ∈ β :: l, u γ ≤ ar178 p h γ := fun γ hγ => by
          rcases List.mem_cons.1 hγ with rfl | hγ
          exacts [hβ, hrestA γ hγ]
        rw [ite_eq_left hrestA, ite_eq_left hallAux, ← mul_assoc, AddMonoidAlgebra.single_mul_single]
        simp [dep12, saEnd4]
      · rw [ite_eq_right hrestA, ite_eq_right fun h' => hrestA fun γ hγ => h' γ (by simp [hγ]),
          mul_zero]
    · rw [ite_eq_right hβ, mul_zero, ite_eq_right fun h' => hβ (h' β (by simp))]
variable [Fintype ι]
/-- 用toList定义detGtBlocks -/
def detGtBlocks (dep:ι → ℕ):List (inrE dep) :=
  (Finset.univ:Finset (inrE dep)).toList.mergeSort fun a b => decide (a.1.2 ≤ b.1.2)
/-- 由prodGt6构造dep55 -/
def dep55:AMCarrier Z := prodGt6 Z (rangeMvP Z h) (detGtBlocks dep)
omit [DecidableEq ι] in
/-- 核验分次算子中的Perm -/
theorem depPerm:(detGtBlocks dep).Perm (Finset.univ:Finset (inrE dep)).toList :=
  List.mergeSort_perm _ _
omit [DecidableEq ι] in
/-- 推出(detGtBlocks dep).Nodup -/
theorem depNodup:(detGtBlocks dep).Nodup := depPerm.nodup_iff.2 (Finset.nodup_toList _)
omit [DecidableEq ι] in
/-- 推出β∈detGtBlocks dep -/
theorem depMem25 (β:inrE dep):β ∈ detGtBlocks dep :=
  depPerm.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ _))
omit [DecidableEq ι] in
/-- 用b.1.2控制Pairwise -/
theorem depGt5:(detGtBlocks dep).Pairwise fun a b => a.1.2 ≤ b.1.2 := by
  have := List.pairwise_mergeSort (le := fun a b:inrE dep => decide (a.1.2 ≤ b.1.2))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (Finset.univ:Finset (inrE dep)).toList
  unfold detGtBlocks
  simpa using this
/-- 把有限化化为Finset.univ -/
theorem depEqUniv:(detGtBlocks dep).toFinset = Finset.univ := by
  ext β; simp [depMem25]
/-- 用商定义lexA -/
def lexA (p:ℕ) (β:inrE dep):ι → ℝ := fun l => valLtOne2 {l} β.1.1/(p:ℝ)^β.1.2
omit [Fintype ι] in
/-- 反证得γ∉insert β S -/
theorem insertNotMem {β:inrE dep} {S:Finset (inrE dep)} (hS: ∀ γ ∈ S, γ.1.2 ≤ β.1.2)
    {s:ProjH dep} (hs:s ∈ (Z.r β).support): ∀ γ ∈ s.support, γ ∉ insert β S := by
  intro γ hγ hmem
  have hlt := ordBd Z hs hγ
  rcases Finset.mem_insert.1 hmem with rfl | hmem
  · exact lt_irrefl _ hlt
  · exact absurd (hS γ hmem) (not_le.2 hlt)
section slice21
variable {V:Type} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] (wt:inrE dep → V)
/-- 验证分次算子的CoeffFinsupp -/
theorem mvP394 (β:inrE dep) (S:Finset (inrE dep)) :
    CoeffFinsupp Z.G wt (ar118 wt S) (ar118 wt S) (mvP350 Z β) (wt β) :=
  amSingle3 β
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- 用hx推出CoeffFinsupp -/
theorem saEnd9 {β:inrE dep} {S:Finset (inrE dep)}
    (hS: ∀ s ∈ (Z.r β).support, ∀ γ ∈ s.support, γ ∉ S) {x:V}
    (hx: ∀ s ∈ (Z.r β).support, x ≤ Finsupp.weight wt s) :
    CoeffFinsupp Z.G wt (ar118 wt S) (ar118 wt S) (saEnd8 Z (saEnd5 Z β)) x := by
  rw [saEnd5, map_sum]
  refine sumMem31 _ fun s hs => ?_
  rw [saEqAlg]
  refine amSingle (Z.hMulEqAdd β s) fun t => ?_
  rw [addEqFinsupp wt s (hS s hs)]
  gcongr
  exact hx s hs
/-- 用amSingle推出CoeffFinsupp -/
theorem insertEnd {β:inrE dep} {S:Finset (inrE dep)} (hβ:β ∉ S) (k v:ℕ) :
    CoeffFinsupp Z.G wt (ar118 wt S) (ar118 wt (insert β S))
      (saEnd8 Z (Z.ν β^k*slice Z β v)) (-(v • wt β)) := by
  rw [map_mul]
  have h₁:CoeffFinsupp Z.G wt (ar118 wt (insert β S)) (ar118 wt (insert β S))
      (saEnd8 Z (Z.ν β^k)) 0 := by
    rw [saEqAlg]
    exact amSingle (single27 Z β k) fun t => by
      rw [single69 wt (Finset.mem_insert_self β S), add_zero]
  have h₂:CoeffFinsupp Z.G wt (ar118 wt S) (ar118 wt (insert β S))
      (saEnd8 Z (slice Z β v)) (-(v • wt β)) := by
    rw [saEqAlg, slice]
    exact amSingle2 fun t ht => by
      rw [insertEqSub wt hβ, show t β = v from ht, sub_eq_add_neg]
  exact (h₁.mul h₂).mono (le_of_eq (add_zero _).symm)
/-- 由单调性验证CoeffFinsupp -/
theorem insert2 {β:inrE dep}
    (hwt: ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) {S:Finset (inrE dep)}
    (hβ:β ∉ S) (hS: ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    CoeffFinsupp Z.G wt (ar118 wt S) (ar118 wt (insert β S)) (rangeMvP Z h β) 0 := by
  have hA := (mvP394 Z wt β (insert β S)).midFldGt
    (saEnd9 Z wt (fun s hs => insertNotMem Z hS hs) hwt)
  refine sumMem31 _ fun v _ => ((hA.pow v).mul (insertEnd Z wt hβ _ v)).mono
    (le_of_eq ?_)
  simp
/-- 由单调性验证CoeffFinsupp -/
theorem insert3 (β:inrE dep) {S:Finset (inrE dep)} (hβ:β ∉ S) :
    CoeffFinsupp Z.G wt (ar118 wt S) (ar118 wt (insert β S)) (rangeMvP2 Z h β) 0 :=
  sumMem31 _ fun v _ => (((mvP394 Z wt β (insert β S)).pow v).mul
    (insertEnd Z wt hβ _ v)).mono (le_of_eq (by simp))
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- 用midFldGt推出CoeffFinsupp -/
theorem insertA {β:inrE dep} (hpos:0 ≤ wt β)
    (hwt: ∀ s ∈ (Z.r β).support, wt β+wt β ≤ Finsupp.weight wt s) {S:Finset (inrE dep)}
    (hβ:β ∉ S) (hS: ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    CoeffFinsupp Z.G wt (ar118 wt S) (ar118 wt (insert β S))
      (rangeMvP Z h β-rangeMvP2 Z h β) (wt β) := by
  have hd := fun s hs => insertNotMem Z hS (β := β) (s := s) hs
  have hB := mvP394 Z wt β (insert β S)
  have hA := hB.midFldGt (saEnd9 Z wt hd fun s hs =>
    (le_add_of_nonneg_left hpos).trans (hwt s hs))
  have hAB:CoeffFinsupp Z.G wt (ar118 wt (insert β S)) (ar118 wt (insert β S))
      (mvP350 Z β-saEnd8 Z (saEnd5 Z β)-mvP350 Z β) (wt β+wt β) := by
    erw [sub_sub_cancel_left, ← zero_sub]
    exact ar154.midFldGt (saEnd9 Z wt hd hwt)
  erw [rangeMvP, rangeMvP2, ← Finset.sum_sub_distrib]
  refine sumMem31 _ fun v _ => ?_
  erw [← sub_mul]
  refine ((hA.powZeroSelf hB hAB v).mul (insertEnd Z wt hβ _ v)).mono (le_of_eq ?_)
  rw [add_smul, one_smul]
  abel
/-- 对l归纳传递CoeffFinsupp条件 -/
theorem toFinsetBd (F:inrE dep → AMCarrier Z)
    (hF: ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      CoeffFinsupp Z.G wt (ar118 wt S) (ar118 wt (insert β S)) (F β) 0)
    (l:List (inrE dep)): ∀ S:Finset (inrE dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      CoeffFinsupp Z.G wt (ar118 wt S) (ar118 wt (S ∪ l.toFinset)) (prodGt6 Z F l) 0 := by
  induction l with
  | nil =>
    intro S _ _ _ _
    simpa [prodGt6] using (amOneDef fun _ => le_rfl :
      CoeffFinsupp Z.G wt (ar118 wt S) (ar118 wt S) 1 0)
  | cons β l ih =>
    intro S hnd hS hSortEqMvP hlev
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hSortEqMvP
    have hl := ih (insert β S) hnd.2 (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]) hSortEqMvP.2
      (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [hSortEqMvP.1 b hb, hlev γ hγ b (List.mem_cons_of_mem _ hb)])
    have hβ := hF β S (hS β (by simp)) fun γ hγ => hlev γ hγ β (by simp)
    have e:insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    rw [e] at hl
    simpa [prodGt6] using hl.mul hβ
/-- 对l归纳传递CoeffFinsupp条件 -/
theorem toFinsetBd2 (F F₀:inrE dep → AMCarrier Z) {w₁:V}
    (hF: ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      CoeffFinsupp Z.G wt (ar118 wt S) (ar118 wt (insert β S)) (F β) 0)
    (hF₀: ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      CoeffFinsupp Z.G wt (ar118 wt S) (ar118 wt (insert β S)) (F₀ β) 0)
    (hD: ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      CoeffFinsupp Z.G wt (ar118 wt S) (ar118 wt (insert β S)) (F β-F₀ β) w₁)
    (l:List (inrE dep)): ∀ S:Finset (inrE dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      CoeffFinsupp Z.G wt (ar118 wt S) (ar118 wt (S ∪ l.toFinset))
        (prodGt6 Z F l-prodGt6 Z F₀ l) w₁ := by
  induction l with
  | nil => intro S _ _ _ _; simpa [prodGt6] using ar154
  | cons β l ih =>
    intro S hnd hS hSortEqMvP hlev
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hSortEqMvP
    have hmem: ∀ γ ∈ l, γ ∉ insert β S := fun γ hγ hmem => by
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]
    have hInsert: ∀ γ ∈ insert β S, ∀ b ∈ l, γ.1.2 ≤ b.1.2 := fun γ hγ b hb => by
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      exacts [hSortEqMvP.1 b hb, hlev γ hγ b (List.mem_cons_of_mem _ hb)]
    have hWittVecE := hS β (by simp)
    have hSlice: ∀ γ ∈ S, γ.1.2 ≤ β.1.2 := fun γ hγ => hlev γ hγ β (by simp)
    have e:insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    have h₁ := ih (insert β S) hnd.2 hmem hSortEqMvP.2 hInsert
    have h₂ := toFinsetBd Z wt F₀ hF₀ l (insert β S) hnd.2 hmem hSortEqMvP.2 hInsert
    rw [e] at h₁ h₂
    have split:prodGt6 Z F (β :: l)-prodGt6 Z F₀ (β :: l) =
        (prodGt6 Z F l-prodGt6 Z F₀ l)*F β+prodGt6 Z F₀ l*(F β-F₀ β) := by
      exact differenceProducts (prodGt6 Z F l) (prodGt6 Z F₀ l) (F β) (F₀ β)
    rw [split]
    exact ((h₁.mul (hF β S hWittVecE hSlice)).mono (le_of_eq (zero_add _).symm)).add
      ((h₂.mul (hD β S hWittVecE hSlice)).mono (le_of_eq (add_zero _).symm))
/-- 化简验证CoeffFinsupp -/
theorem univDep2
    (hwt: ∀ β, ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) :
    CoeffFinsupp Z.G wt (ar118 wt ∅) (ar118 wt Finset.univ) (dep55 Z h) 0 := by
  have := toFinsetBd Z wt (rangeMvP Z h)
    (fun β _ hβ hS => insert2 Z h wt (hwt β) hβ hS) (detGtBlocks dep) ∅ depNodup
    (by simp) depGt5 (by simp)
  rwa [Finset.empty_union, depEqUniv] at this
end slice21
end DepDegDep
end Arithmetic.AbcPoly.IsOrderedOrder
end
end

/- P.M73290 -/
section
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.FMS APF.SMS APF.PPM.WittGeo
variable {B:Type} [Fintype B] [DecidableEq B] {p:ℕ} [Fact p.Prime] {j:B → ℕ}
  {Ω:FMS.{0} (midCl p)} {κ:ℝ}
/-- 比较cell在E和F处 -/
private theorem exNeZeroLog2 (X:MatZeroLocus p Ω j κ) {E F:Set (srA B)} (hE:MeasurableSet E)
    (hF:MeasurableSet F) (h:E ⊆ F):X.C.cell E ≤ X.C.cell F :=
  X.C.cellBd hE hF (Filter.Eventually.of_forall fun _ hx => h hx)
/-- 分类估计X.algIndepEqZero的上界 -/
private theorem cellBd2 (X:MatZeroLocus p Ω j κ) (P:BindD) {E F:Set (srA B)} (hE:MeasurableSet E)
    (hF:MeasurableSet F) (h:E ∩ P.srCl ⊆ F):X.algIndepEqZero P (X.C.cell E) ≤ X.algIndepEqZero P (X.C.cell F) := by
  have hM:MeasurableSet (P.sr28:Set (srA B)) := P.msSetSr
  have hK := hM.diff P.msSetSr2
  rw [SumPoly.rkBdIff, MatZeroLocus.M, MatZeroLocus.smMat5, ← X.C.hCellE _ _ hE hM,
    ← X.C.hCellE _ _ hF hM, ← X.C.hCell2 _ _ (hF.inter hM) hK]
  refine exNeZeroLog2 X (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR:ω ∈ P.srCl
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]
omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
/-- 验证条件集满足MeasurableSet -/
private theorem msSetMem [Finite B] (P:BindD) (D:ℕ) (H:Set (B → ℕ)) :
    MeasurableSet {ω:srA B | ∃ h ∈ H, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β} := by
  have m:Measurable (MatZeroLocus.mvPEqZero (p := p) P D:srA B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β:ℤ)}))
omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
/-- 选取h实现mvPEqZero等式 -/
private theorem existsToNatMorGtP166 (P:BindD) (D:ℕ) {ω:srA B} (hω:ω ∈ P.srCl) :
    ∃ h:B → ℕ, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β := by
  have hq:(0:ℝ) ≤ (p:ℝ)^D := by positivity
  refine ⟨fun β => (MatZeroLocus.mvPEqZero (p := p) P D ω β).toNat, fun β => ?_⟩
  have hvAux := hω.1 β
  have hx := hω.2 β
  simp only [morGt] at hvAux
  have: ⌊(ω β).1*(p:ℝ)^D⌋ ≤ ⌊(P.A+P.Δ)*(p:ℝ)^D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.2, hx.1]) hq)
  simp only [MatZeroLocus.mvPEqZero]
  omega
omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
/-- 线性组合证绝对值小于一 -/
private theorem castCast2 (P:BindD) (D:ℕ) {ω:srA B} {β:B} {h:ℕ}
    (e:MatZeroLocus.mvPEqZero (p := p) P D ω β = h): |P.y ω β*(p:ℝ)^D-h| < 1 := by
  have e':((⌊(P.A+P.Δ)*(p:ℝ)^D⌋ : ℝ) - ⌊(ω β).1*(p:ℝ)^D⌋) = h := by
    simpa only [MatZeroLocus.mvPEqZero, Int.cast_sub, Int.cast_natCast] using congrArg ((↑):ℤ → ℝ) e
  rw [← e', BindD.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A+P.Δ)*(p:ℝ)^D),
    Int.lt_floor_add_one ((P.A+P.Δ)*(p:ℝ)^D), Int.floor_le ((ω β).1*(p:ℝ)^D),
    Int.lt_floor_add_one ((ω β).1*(p:ℝ)^D)]
omit [Fintype B] [DecidableEq B] in
/-- 清分母时用和控制h -/
private theorem comapBd6 (D:ℕ) {d:B → ℕ} {β:B} {h c:ℕ}
    (l:h*p^j β ≤ d β+c*p^j β) :
    (h:ℝ) ≤ PPM.WittGeo.comapA p j D d β*(p:ℝ)^D+c := by
  have hp:(0:ℝ) < p := Nat.cast_pos.2 (Fact.out:p.Prime).pos
  have e:(PPM.WittGeo.comapA p j D d β*(p:ℝ)^D+c)*(p:ℝ)^j β =
      d β+c*(p:ℝ)^j β := by
    rw [PPM.WittGeo.comapA, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l
omit [Fintype B] [DecidableEq B] in
/-- 清分母时用2控制两项之差 -/
private theorem comapOneLeCast (P:BindD) {D s:ℕ} (hs:s ≤ p^D) {ω:srA B} {β:B} {h:ℕ}
    {d:B → ℕ} (e:MatZeroLocus.mvPEqZero (p := p) P D ω β = h)
    (l:h*p^j β ≤ d β+s ∧ d β ≤ h*p^j β+s) :
    |P.y ω β-PPM.WittGeo.comapA p j D d β| ≤ 2 := by
  have hp:(1:ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out:p.Prime).pos
  have hq:(1:ℝ) ≤ (p:ℝ)^D := one_le_pow₀ hp
  have hj:(0:ℝ) < (p:ℝ)^j β := by positivity
  have hs':(s:ℝ) ≤ (p:ℝ)^D := by exact_mod_cast hs
  have low:(h:ℝ) ≤ PPM.WittGeo.comapA p j D d β*(p:ℝ)^D+s :=
    comapBd6 D (l.1.trans (Nat.add_le_add_left
      (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out:p.Prime).pos _)) _))
  have high:PPM.WittGeo.comapA p j D d β*(p:ℝ)^D ≤ h+(p:ℝ)^D := by
    have e:PPM.WittGeo.comapA p j D d β*(p:ℝ)^D*(p:ℝ)^j β = d β := by
      rw [PPM.WittGeo.comapA, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have:d β ≤ (h+p^D)*p^j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out:p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (castCast2 P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;>
    nlinarith [this.1, this.2]
namespace LiftInfDep
variable {M:FMS.{0} (midCl p)} {c s:ℕ} {w:SubRead M j c} {η:ℝ} (g:LiftInfDep w s η)
omit [Fintype B] in
/-- 改写证g.lift单调 -/
private theorem monotoneLift:Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]
omit [Fintype B] in
/-- 改写得g.lift⊥=⊥ -/
private theorem liftEqSucc:g.lift ⊥ = ⊥ :=
  CRL.aEqBot (L := g.N.Sub Unit) (((g.length ⊥).2).trans_eq (by rw [FMS.rank_bot, mul_zero]))
end LiftInfDep
/-- 线性组合证秩不超过一 -/
private theorem oneBd169 (X:MatZeroLocus p Ω j κ) (P:BindD) (S:Ω.Sub Unit):rank (X.algIndepEqZero P S) ≤ 1 := by
  have top:rank (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.hCellEqTop, ← subCardEq, X.C.hCellEqReal _ .univ, X.law, probReal_univ]
  have h₁:rank (S ⊓ X.M P) ≤ rank (⊤ : Ω.Sub Unit) := strictrank.monotone le_top
  have h₂:0 ≤ rank (S ⊓ X.smMat5 P) := ENNReal.toReal_nonneg
  rw [SumPoly.rkBdE]
  linarith
/-- 将degNeEval展开为有限和 -/
private theorem evalEqSum2 (T:Finset B) (ω:srA B):degNeEval (eval3 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [degNeEval, eval3, apply_ite ((↑):ℝ≥0 → ℝ), ite_mul]
section Module
variable {X:MatZeroLocus p Ω j κ} {P:BindD} {D c s:ℕ} {η:ℝ} {w:SubRead (X.FlipH P) j (c+1)}
  (g:LiftInfDep w s η)
  (hw: ∀ H:Set (B → ℕ),
    w.G.midFldGt H = X.algIndepEqZero P (X.C.cell {ω | ∃ h ∈ H, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β}))
omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
/-- 验证交满足MeasurableSet -/
private theorem measurableSetBoundP166 [Finite B] (d:B → ℕ) :
    MeasurableSet (P.srCl ∩ {ω:srA B | ∀ β, |P.y ω β-PPM.WittGeo.comapA p j D d β| ≤ 2}) := by
  have := Fintype.ofFinite B
  refine P.msSetSr2.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.msSr).sub_const _).abs
      measurable_const
include hw
/-- 用X.algIndepEqZero控制w.G.midFldGt -/
private theorem cellTransLe {H:Set (B → ℕ)} {F:Set (srA B)} (hF:MeasurableSet F)
    (h:{ω | ∃ h ∈ H, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β} ∩ P.srCl ⊆ F) :
    w.G.midFldGt H ≤ X.algIndepEqZero P (X.C.cell F) :=
  (hw H).trans_le (cellBd2 X P (msSetMem P D H) hF h)
/-- 用提升控制g.a.G.midFldGt -/
private theorem liftBd7 (hs:s ≤ p^D) (d:B → ℕ) :
    g.a.G.midFldGt {d} ≤
      g.lift (X.algIndepEqZero P (X.C.cell
        (P.srCl ∩ {ω | ∀ β, |P.y ω β-PPM.WittGeo.comapA p j D d β| ≤ 2}))) := by
  refine (g.le_lift d).trans (g.monotoneLift (cellTransLe hw (measurableSetBoundP166 d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => comapOneLeCast P hs (e β) (hh β)⟩
/-- 用g.a.G.midFldGt控制提升 -/
private theorem liftLeComap2 (hs:s ≤ p^D) (E:Set (srA B)) (hE:MeasurableSet E) :
    g.lift (X.algIndepEqZero P (X.C.cell E)) ≤
      g.a.G.midFldGt {d | ∃ ω ∈ E ∩ P.srCl, ∀ β, |P.y ω β-PPM.WittGeo.comapA p j D d β| ≤ 2} := by
  have cover:X.algIndepEqZero P (X.C.cell E) ≤
      w.G.midFldGt {h | ∃ ω ∈ E ∩ P.srCl, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β} := by
    rw [hw]
    refine cellBd2 X P hE (msSetMem P D _) fun ω hω => ?_
    obtain ⟨h, e⟩ := existsToNatMorGtP166 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.monotoneLift cover).trans ((g.lift_le _).trans (g.a.G.sSubLe ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => comapOneLeCast P hs (e β) (hd β)⟩
/-- 反证时用P.R+P.Δ+2控制comapA -/
private theorem comapLeAdd (hs:s ≤ p^D) (d:B → ℕ) (hd:g.a.G.π d ≠ 0) (β:B) :
    PPM.WittGeo.comapA p j D d β ≤ P.R+P.Δ+2 := by
  by_contra! hβ
  have empty:P.srCl ∩ {ω:srA B | ∀ β, |P.y ω β-PPM.WittGeo.comapA p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, opTgt⟩ => ?_
    have h₁ := (abs_le.1 (opTgt β)).1
    have h₂ := (hω.1 β).1
    simp only [BindD.y, morGt] at h₁ h₂
    linarith [(hω.2 β).2]
  have := liftBd7 g hw hs d
  rw [empty, X.C.cellEqBot, MatZeroLocus.algIndepEqZero, bot5, LiftInfDep.liftEqSucc, le_bot_iff, SASupp.midFldGt,
    SASupp.inlEqSingleEq, ComplUnion.subIff8] at this
  exact hd this
/-- 用提升控制sub3 -/
private theorem idealLeLift (u:SACell X D c) (hs:s+1 ≤ p^D) (hc:c ≤ p^D)
    (hU: ∀ ξ S, S ≤ X.M P → (X.algIndepEqZero P S).sub3 (w.U ξ).1 = X.algIndepEqZero P (S.sub3 (u.U ξ).1))
    (z:B → ℤ) (T:Finset B) (d:B → ℕ) (a:ℝ)
    (ha:a ≤ ∑ β ∈ T, (P.A+P.Δ-3-PPM.WittGeo.comapA p j D d β)) :
    (g.a.G.midFldGt {d}).sub3 (idealSpan g.a.T (PPM.WCP.wittVec2 p (midCl p) z)) ≤
      g.lift (X.algIndepEqZero P (X.Y z (eval3 T) 0 a)) := by
  have hq:(0:ℝ) < (p:ℝ)^D := pow_pos (Nat.cast_pos.2 (Fact.out:p.Prime).pos) D
  have hs':(s:ℝ)+1 ≤ (p:ℝ)^D := by exact_mod_cast hs
  have hc':(c:ℝ) ≤ (p:ℝ)^D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have:X.Y z (eval3 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [eval3], X.one7, ← X.C.hCellEqTop]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [evalEqSum2] using ha)
    rw [this, MatZeroLocus.algIndepEqZero, top6, g.lift_top]
    exact le_top
  have hM:MeasurableSet (P.sr28:Set (srA B)) := P.msSetSr
  have hL:MeasurableSet {ω:srA B | a+c/(p:ℝ)^D ≤ degNeEval (eval3 T) 0 ω} :=
    measurableSet_le measurable_const (ms4 _ _)
  have cover:w.G.midFldGt {h | ∀ β, h β*p^j β ≤ d β+s} ≤
      X.algIndepEqZero P (X.M P ⊓ X.Y 0 (eval3 T) 0 (a+c/(p:ℝ)^D)) := by
    have cut:X.M P ⊓ X.Y 0 (eval3 T) 0 (a+c/(p:ℝ)^D) =
        X.C.cell (P.sr28 ∩ {ω | a+c/(p:ℝ)^D ≤ degNeEval (eval3 T) 0 ω}) := by
      rw [X.one7]
      exact (X.C.hCellE _ _ hM hL).symm
    rw [cut]
    refine cellTransLe hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz: ∀ β, P.A+P.Δ-3-PPM.WittGeo.comapA p j D d β+1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (castCast2 P D (e β))).2
      have h₂:(h β:ℝ) ≤ PPM.WittGeo.comapA p j D d β*(p:ℝ)^D+s :=
        comapBd6 D ((hh β).trans (Nat.add_le_add_left
          (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out:p.Prime).pos _)) _))
      have h₃:P.y ω β ≤ PPM.WittGeo.comapA p j D d β+1 :=
        le_of_mul_le_mul_right (by nlinarith) hq
      simp only [BindD.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_:β ∈ T) => hz β
    have card:(1:ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small:(c:ℝ)/(p:ℝ)^D ≤ 1 := (div_le_one hq).2 hc'
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, evalEqSum2]
    linarith
  refine (g.move _ d).trans (g.monotoneLift ((ComplUnion.monotoneLLe _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (sub31 _ Unit).mono
    ((ComplUnion.monotoneLLe _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Module
/-- 构造PrTop所需见证 -/
theorem traceUpwards:PrLift := by
  intro subA trace p _ B _ _ j Ω κ X P c η hη
  obtain ⟨s, hs⟩ := subA p B j (c+1) η hη
  filter_upwards [eventually_ge_atTop (s+c+1)] with D hD u
  have pow:D ≤ p^D := (Nat.lt_pow_self (Fact.out:p.Prime).one_lt).le
  have hs1:s+1 ≤ p^D := by omega
  have hs0:s ≤ p^D := by omega
  have hc:c ≤ p^D := by omega
  obtain ⟨w, hw, hU⟩ := prLeIcc u P
  obtain ⟨g⟩ := hs _ w
  have smE := trace p B j Ω κ X P D w.G hw
  exact ⟨{
    N := g.N
    a := g.a
    L := {
      lift S := g.lift (X.algIndepEqZero P S)
      mono := g.monotoneLift.comp (sub31 (X.diffSubsetLe P) Unit).mono
      lift_inf S S' h := by
        rw [← g.lift_inf, MatZeroLocus.algIndepEqZero, leInfSubmSysEq _ ((Sub.nId _).trans_le h)]
      hLiftE S := congrArg g.lift (SumPoly.leInfLeLeftEq _ S)
      length S := by
        rw [← SumPoly.rkBdE (X.diffSubsetLe P)]
        have h₁ := g.length (X.algIndepEqZero P S)
        have h₂ := oneBd169 X P S
        have h₃:0 ≤ rank (X.algIndepEqZero P S) := ENNReal.toReal_nonneg
        constructor <;> nlinarith
      smE S hS := g.smE _ (smE S hS)
      top := comapLeAdd g hw hs0
      le_lift := liftBd7 g hw hs0
      lift_le := liftLeComap2 g hw hs0 }
    move := idealLeLift g hw u hs1 hc hU }⟩
end Arithmetic.AbcPoly
end
end

/- P.M30284 -/
section
noncomputable section
namespace Arithmetic.AbcPoly
open MvPolynomial
open APF.PPM.WittGeo (midCl)
open APF.PPM.WCP
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ}
/-- 反证得I=0 -/
private theorem iEqZero {I:ProjH dep} (h:idlEqP p (valLtOne2 Finset.univ) I ≤ 0) :
    I = 0 := by
  by_contra hI
  have hp:(0:ℝ) < p := Nat.cast_pos.2 (Fact.out:p.Prime).pos
  have hpos: ∀ v:inrE dep, 0 < valLtOne2 Finset.univ v.1.1*natBd p v := fun v => by
    simp only [valLtOne2, Finset.mem_univ, ↓reduceIte, one_mul, natBd]
    exact div_pos (pow_pos hp _) (pow_pos hp _)
  have hsum:0 < ∑ v ∈ I.support, (I v:ℝ)*(valLtOne2 Finset.univ v.1.1*natBd p v) :=
    Finset.sum_pos (fun v hvAux => mul_pos
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hvAux))) (hpos v))
      (Finsupp.support_nonempty_iff.2 hI)
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] at h
  linarith
/-- 改写证F属于smDep4 -/
private theorem fMemDep3 {z:ι → ℤ} {F:psIdl (midCl p) dep}
    (h:ev (midCl p) dep (wittVec2 p (midCl p) z) F = 0) :
    F ∈ smDep4 dep (midCl p) (wittVec2 p (midCl p) z) (valLtOne2 Finset.univ) 0 := by
  rw [depEqZero2]
  intro I hI
  rw [iEqZero hI, depEqOne, one_apply_eq_self, h]
/-- 化简证E z属于上确界 -/
theorem depMap2:PrDep34 := by
  intro p _ ι _ _ dep π E hD N x z ws T _ hNLeP hz
  set S := ⨆ w ∈ ws, (smDep10 p dep (midCl p) (valLtOne2 T) x).map (LinearMap.mulLeft (midCl p) (E w)) with hS
  suffices h:π N (E z) ∈ S.map (π N) by
    obtain ⟨s, hs, hs'⟩ := h
    have hk:E z-s ∈ smDep9 p dep (midCl p) 1 N := by
      rw [← hD.ker N hNLeP, LinearMap.mem_ker, map_sub, hs', sub_self]
    simpa using Submodule.add_mem_sup hs hk
  simp only [hS, Submodule.map_iSup, hD.real21 N hNLeP]
  set b := ⨆ w ∈ ws, natEqPoly p dep (midCl p) N (smDep4 dep (midCl p) (wittVec2 p (midCl p) w) (valLtOne2 T) x)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := b), Submodule.mem_dualAnnihilator]
  intro v hvAux
  have hw: ∀ w ∈ ws, v.1 ∈ smDep4 dep (midCl p) (wittVec2 p (midCl p) w) (valLtOne2 T) x := fun w hw => by
    have hle:natEqPoly p dep (midCl p) N (smDep4 dep (midCl p) (wittVec2 p (midCl p) w) (valLtOne2 T) x) ≤ b :=
      le_iSup₂_of_le w hw le_rfl
    have := Submodule.dualCoannihilator_anti hle hvAux
    rwa [natEqPoly, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.mem_comap] at this
  have honeA :
      E z ∈ (smDep10 p dep (midCl p) (valLtOne2 Finset.univ) 0).map (LinearMap.mulLeft (midCl p) (E z)) := by
    classical
    refine ⟨1, ?_, mul_one _⟩
    rw [SetLike.mem_coe, smDep10, ← C_1, mem_restrictSupport_iff]
    intro a ha
    simp only [support_C, one_ne_zero, ↓reduceIte, Finset.coe_singleton,
      Set.mem_singleton_iff] at ha
    subst ha
    change finsuppWt p (valLtOne2 Finset.univ) 0 ≤ 0
    rw [finsuppWt, map_zero]
  have hLamEqZero := Submodule.mem_map_of_mem (f := π N) honeA
  rw [hD.real21 N hNLeP, natEqPoly, Submodule.mem_dualAnnihilator] at hLamEqZero
  exact hLamEqZero v (fMemDep3 (hz v.1 v.2 hw))
end Arithmetic.AbcPoly
end
end
