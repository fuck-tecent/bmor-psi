import Conjectures.Goldbach.AlreadRationalRadical.LocalColumnRankConditions
import Conjectures.Goldbach.AlreadRationalRadical.PrimeScaleSelection

/-! 分析坐标重排和平移对质量的影响，用局部距离界控制累计误差。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M18426 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.SADifferentiable
open APF APF.Ultralimits RMA
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {σ:Type} [Fintype σ] [DecidableEq σ]
/-- 验证剩余界的S.PrimesCard2 -/
def AddIsOpenIsOpenAnalytic (S:PrLog d n) (Z:σ → sm63) (p m:ℝ):Prop :=
  S.PrimesCard2 m fun P => ∃ E, ZMod2 ((P:ℕ)^n) Z E p
/-- 定义primesSm2 -/
abbrev primesSm2 (A:AGG) (n:ℕ) (σ:Type) :=
  ∀ P:Nat.Primes, (σ → MSS → ZMod ((P:ℕ)^n)) → (A.res P).M.F
/-- 验证数乘满足LocU -/
def SgLoc2 (S:PrLog d n) (w:primesSm2 A n σ):Prop :=
  ∀ P ∈ S.idealNeZero, ∀ E (g:sgEquiv), LocU (fun ω α => E α ω) → g • w P E = w P fun α => moveVar g (E α)
/-- 验证剩余界的S.PrimesCard2 -/
def HasFderiv (S:PrLog d n) (Z:σ → sm63) (w:primesSm2 A n σ) (y:A.M.F) (e p m:ℝ) :
    Prop :=
  S.PrimesCard2 m fun P => ∀ E, ZMod2 ((P:ℕ)^n) Z E p → dist (A.reduceFil P y) (w P E) ≤ e
/-- 验证剩余界的HasFderiv -/
def ExpBd2 (S:PrLog d n) (Z:σ → sm63) (a:σ × Fin n → ℝ≥0) (y:A.M.F)
    (e p m:ℝ):Prop :=
  HasFderiv S Z (fun P E => S.matNeZero P E a) y e p m
/-- 用二重和定义extIff2 -/
def extIff2 (S:PrLog d n) (a b:σ × Fin n → ℝ):ℝ :=
  ∑ x, ∑ y, a x*cardEqT σ n S.κ x y*b y
/-- 定义extIffA -/
def extIffA (S:PrLog d n) (a b:σ × Fin n → ℝ≥0):ℝ :=
  √(extIff2 S (fun x => (a x:ℝ)-b x) fun x => (a x:ℝ)-b x)
/-- 用有限和定义cardAck -/
def cardAck (S:PrLog d n) (z:σ → ℝ) (a:σ × Fin n → ℝ≥0):ℝ :=
  ∑ x, (a x:ℝ)*((1+S.logScale)*((x.2:ℕ)+1)*S.κ*z x.1+S.logAck) +
    Fintype.card (σ × Fin n)*(2*S.rootAck*(S.dimCond:ℝ)^2)
end ExpBd.SADifferentiable
end
end

/- P.M13328 -/
section
namespace ExpBd.SADifferentiable
open APF APF.Ultralimits RMA
/-- 验证和满足S.NumHt3 -/
def ScalarDist:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) (y y':A.M.F), S.NumHt3 y → S.NumHt3 y' →
    S.PrimesCard2 S.rootAck2 fun P => A.scalarIm P y y' ≤ S.η ∧
      dist (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) ≤ S.dim2 ∧
      dist y y' ≤ dist (A.reduceFil P y) (A.reduceFil P y')+S.dim2 ∧
      cPair (A.reduceFil P y) (A.reduceFil P y') ≤ cPair y y'+S.dim2^2/2
/-- 验证和满足S.NumHt3 -/
theorem hyPrimes:ScalarDist := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨xEqZero, ly, hDy⟩ := hy
  obtain ⟨closeA, hHy_3, hEval51⟩ := hy'
  set B:Finset Nat.Primes := S.idealNeZero.filter fun P => S.η < A.scalarIm P y y'
  have hsum := BddDeg.scalarLePow d S.rkRkPos2 S.hOneLeDim xEqZero closeA ly hHy_3 B
  have hD0 := d.valNonneg4 (xEqZero.box closeA)
  have hη := S.hValuePos_2
  have hcard:(B.card:ℝ)*(S.η/2) ≤ ∑ P ∈ B, A.scalarIm P y y'*Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := PrimesCard2.logBd26 P.2
    nlinarith
  refine ⟨B, ?_, fun P hP logHt8 => ?_⟩
  · unfold PrLog.rootAck2
    rw [le_div_iff₀ hη]
    nlinarith
  have hc:A.scalarIm P y y' ≤ S.η := not_lt.1 fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)
  obtain ⟨h1, h2⟩ := d.distLeIm one_pos xEqZero closeA (suppMonomialIff.2 ly) (suppMonomialIff.2 hHy_3) P
  have c0 := AGG.scalarNonneg P y y'
  have hSumEqDivLeIff:0 ≤ 8*(S.dimCond:ℝ)*S.η := by positivity
  have htrAux:S.dim2^2 = 8*(S.dimCond:ℝ)*S.η := Real.sq_sqrt hSumEqDivLeIff
  have hTrMidFld:0 ≤ S.dim2 := Real.sqrt_nonneg _
  have key:8*(S.dimCond:ℝ)*A.scalarIm P y y' ≤ 8*(S.dimCond:ℝ)*S.η := by gcongr
  simp only [RMA.cPair, AGG.res3] at h2
  have d0 := dist_nonneg (x := A.reduceFil P y) (y := A.reduceFil P y')
  refine ⟨hc, Real.le_sqrt_of_sq_le (h1.trans key), ?_, ?_⟩
  · have hsq:dist y y'^2 ≤ dist (A.reduceFil P y) (A.reduceFil P y')^2+S.dim2^2 :=
      by nlinarith
    nlinarith [mul_nonneg d0 hTrMidFld]
  · simp only [RMA.cPair, AGG.res3]
    nlinarith
end ExpBd.SADifferentiable
end

/- P.M14673 -/
section
noncomputable section
namespace ExpBd.SADifferentiable
open APF APF.Ultralimits RMA
/-- 要求HasFderiv S Z w y e' p' m' -/
def SmSm2:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (w:primesSm2 A n σ) (y:A.M.F) (e p m:ℝ) (e' p' m':ℝ),
      HasFderiv S Z w y e p m → e ≤ e' → p' ≤ p → m ≤ m' → HasFderiv S Z w y e' p' m'
/-- 推出HasFderiv S Z w y e' p' m' -/
theorem expBd54:SmSm2 := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP logHt8 E hE => (h P hP logHt8 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩
/-- 剩余界中传递HasFderiv条件 -/
def SmSm3:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (w:primesSm2 A n σ) (y:A.M.F) (e p m:ℝ), HasFderiv S Z w y e p m →
      HasFderiv S Z (fun P E => (w P E).negShift) y.negShift e p m
/-- 改写传递HasFderiv条件 -/
theorem liftDistBd:SmSm3 := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  rw [ResGeo.Lift.res6]
  exact (L2F.distBd2 (show APF.totalRank ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans
    (h P hP logHt8 E hE)
/-- 要求HasFderiv S Z' w y e (p-π) m -/
def SmPrimesSm:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (w:primesSm2 A n σ) (y:A.M.F) (e p m:ℝ) (Z':σ → sm63) (π :
          ℝ),
      HasFderiv S Z w y e p m → ExpBdH Z Z' π → HasFderiv S Z' w y e (p-π) m
/-- 推出HasFderiv S Z' w y e (p-π) m -/
theorem sm33:SmPrimesSm := by
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => h P hP logHt8 E ?_⟩
  simpa using addLeAdd _ Z' Z E (p-π) π hE (sm13 Z Z' π hoff)
/-- 要求HasFderiv S Z w y' (e+e') p m -/
def Dist7:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (w:primesSm2 A n σ) (y:A.M.F) (e p m:ℝ) (y':A.M.F) (e':ℝ),
      HasFderiv S Z w y e p m → dist y' y ≤ e' → HasFderiv S Z w y' (e+e') p m
/-- 推出HasFderiv S Z w y' (e+e') p m -/
theorem distH2:Dist7 := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have hred:dist (A.reduceFil P y') (A.reduceFil P y) ≤ dist y' y := by
    simpa using (AGG.distBd3 P).dist_le_mul y' y
  linarith [dist_triangle (A.reduceFil P y') (A.reduceFil P y) (w P E), h P hP logHt8 E hE]
/-- 要求HasFderiv S Z w' y (e+e') p m -/
def Dist8:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (w:primesSm2 A n σ) (y:A.M.F) (e p m:ℝ) (w':primesSm2 A n σ) (e' :
          ℝ),
      HasFderiv S Z w y e p m →
    (∀ P ∈ S.idealNeZero, ∀ E, LocU (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') →
        HasFderiv S Z w' y (e+e') p m
/-- 推出HasFderiv S Z w' y (e+e') p m -/
theorem distH4:Dist8 := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  linarith [dist_triangle (A.reduceFil P y) (w P E) (w' P E), h P hP logHt8 E hE, hw P hP E hE.1]
/-- 验证剩余界的HasFderiv -/
def LocEquiv2:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (w:primesSm2 A n σ) (y:A.M.F) (e p m:ℝ), HasFderiv S Z w y e p m →
      SgLoc2 S w → (∀ α, Loc (Z α)) →
    S.PrimesCard2 m fun P => ∀ (g:sgEquiv) E, ZMod2 ((P:ℕ)^n) (sm91 g Z) E p →
        dist (A.reduceFil P (g • y)) (w P E) ≤ e
/-- 用h推出HasFderiv -/
theorem eHE:LocEquiv2 := by
  intro A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 g E hE => ?_⟩
  have hZImpl:sm91 g⁻¹ (sm91 g Z) = Z := funext
      fun α => ResGeo.ILeSqLe.eIdL g (Z α)
  have hEImpl:ZMod2 ((P:ℕ)^n) Z (fun α => moveVar g⁻¹ (E α)) p := by
    simpa [hZImpl] using locZMod _ (sm91 g Z) E p hE (fun α => (hL α).locA g) g⁻¹
  have hEE:(fun α => moveVar g (moveVar g⁻¹ (E α))) = E := funext fun α => by
    simpa using ResGeo.ILeSqLe.eIdL g⁻¹ (E α)
  have key := hw P hP (fun α => moveVar g⁻¹ (E α)) g hEImpl.1
  rw [hEE] at key
  have hred:A.reduceFil P (g • y) = g • A.reduceFil P y := AGG.res5 P g y
  rw [← key, hred, dist_smul]
  exact h P hP logHt8 _ hEImpl
/-- 验证sm91满足HasFderiv -/
def SgLoc3:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (w:primesSm2 A n σ) (y:A.M.F) (e p m:ℝ) (g:sgEquiv), HasFderiv S Z w y e
          p m →
      SgLoc2 S w → (∀ α, Loc (Z α)) → HasFderiv S (sm91 g Z) w (g • y) e p m
/-- 构造HasFderiv所需见证 -/
theorem expBd76:SgLoc3 := by
  intro A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h⟩ := eHE S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP logHt8 E hE => h P hP logHt8 g E hE⟩
/-- 剩余界中传递HasFderiv条件 -/
def PrimesMod:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      {τ:Type} [Fintype τ] [DecidableEq τ] (Z:σ → sm63) (Y:τ → sm63) (v :
          primesSm2 A n τ)
      (y:A.M.F) (e p m m':ℝ)
    (Φ: ∀ P:Nat.Primes, (σ → ZMod ((P:ℕ)^n)) →+ (τ → ZMod ((P:ℕ)^n))),
    HasFderiv S Y v y e p m →
    S.PrimesCard2 m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω:ZMod ((P:ℕ)^n))) = fun β => (Y β ω:ZMod ((P:ℕ)^n))) →
    HasFderiv S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m+m')
/-- 剩余界中传递HasFderiv条件 -/
theorem leRfl16:PrimesMod := by
  intro A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ h hΦ
  refine primes3 S _ _ _ _ (primesH S _ _ _ _ h hΦ) le_rfl fun P _ hP E hE => ?_
  exact hP.1 _ (pushNot5 _ Z E p Y (Φ P) hE hP.2.1 hP.2.2)
/-- 剩余界中传递HasFderiv条件 -/
def PrimesRes2:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (w:primesSm2 A n σ) (y:A.M.F) (e p m:ℝ) (f:A.M.F → A.M.F)
      (mvPolynomialPowerSeries: ∀ P:Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.idealNeZero, LipschitzWith 1 (mvPolynomialPowerSeries P)) → (∀ P ∈ S.idealNeZero, ∀ x, A.reduceFil P (f x) = mvPolynomialPowerSeries P (A.reduceFil P
        x)) →
    HasFderiv S Z w y e p m → HasFderiv S Z (fun P E => mvPolynomialPowerSeries P (w P E)) (f y) e p m
/-- 化简传递HasFderiv条件 -/
theorem distLeMul56:PrimesRes2 := by
  intro A d n S σ _ _ Z w y e p m f mvPolynomialPowerSeries hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP logHt8 E hE)
/-- 剩余界中传递HasFderiv条件 -/
def SmSm4:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (w:primesSm2 A n σ) (y:A.M.F) (e p m:ℝ) (w':primesSm2 A n σ) (y' :
          A.M.F)
      (e' m':ℝ),
    HasFderiv S Z w y e p m → HasFderiv S Z w' y' e' p m' → S.NumHt3 y → S.NumHt3 y' →
    HasFderiv S Z
        (fun P E => (APF.RMA.box (w P E) (w' P E))) (APF.RMA.box y y') (e+e'+S.dim2) p (m+m'+S.rootAck2)
/-- 线性组合传递HasFderiv条件 -/
theorem hyHyPrimes:SmSm4 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  refine primes3 S _ _ _ _ (primesH S _ _ _ _ (primesH S _ _ _ _ h h')
    (hyPrimes S y y' hy hy')) le_rfl fun P _ ⟨⟨hw, hw'⟩, ht⟩ E hE => ?_
  linarith [hw E hE, hw' E hE, ht.2.1, distBd (A.reduceFil P y) (A.reduceFil P y') (w P E) (w' P E),
    dist_triangle (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) (APF.RMA.box (w P E) (w' P E))]
/-- 要求存在P满足有界条件 -/
def MCond:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (w:primesSm2 A n σ) (y:A.M.F) (e p m:ℝ) (w':primesSm2 A n σ) (y' :
          A.M.F)
      (e' m' m'':ℝ),
    HasFderiv S Z w y e p m → HasFderiv S Z w' y' e' p m' → S.NumHt3 y → S.NumHt3 y' → AddIsOpenIsOpenAnalytic S Z p m'' →
    m+m'+m''+S.rootAck2 < S.idealNeZero.card →
    ∃ P ∈ S.idealNeZero, ∃ E, LocU
        (fun ω α => E α ω) ∧ |dist y y'-dist (w P E) (w' P E)| ≤ e+e'+S.dim2
/-- 选取P控制两项之差 -/
theorem mCond:MCond := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' hZImpl hlt
  obtain ⟨P, hP, ⟨⟨hw, hw'⟩, ⟨E, hE⟩⟩, ht⟩ := cardCast S _ _
    (primesH S _ _ _ _ (primesH S _ _ _ _ (primesH S _ _ _ _ h h') hZImpl)
      (hyPrimes S y y' hy hy')) hlt
  have hred:dist (A.reduceFil P y) (A.reduceFil P y') ≤ dist y y' := by
    simpa using (AGG.distBd3 P).dist_le_mul y y'
  refine ⟨P, hP, E, hE.1, abs_le.2 ⟨?_, ?_⟩⟩ <;>
  linarith [hw E hE, hw' E hE, ht.2.2.1,
    dist_triangle4 (w P E) (A.reduceFil P y) (A.reduceFil P y') (w' P E),
    dist_triangle4 (A.reduceFil P y) (w P E) (w' P E) (A.reduceFil P y'), dist_comm (w P E) (A.reduceFil P y),
    dist_comm (w' P E) (A.reduceFil P y')]
end ExpBd.SADifferentiable
end
end

/- P.M98738 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.SADifferentiable
open APF APF.Ultralimits RMA
section Points
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGeo.ResGG p} {n:ℕ} {ζ:BotCases W n}
  {κ κ₁:ℝ} {l:ℝ≥0} {σ:Type} [Fintype σ] [DecidableEq σ]
/-- 按定义得LocU (E β) -/
private theorem evalZMod {q:ℕ} [NeZero q] {E:σ → MSS → ZMod q}
    (h:LocU fun ω α => E α ω) (β:σ):LocU (E β) :=
  h.comp (ResGeo.cardEqSubtype (Pi.evalAddMonoidHom (fun _:σ => ZMod q) β)
    fun c => ⟨fun _ => c, rfl⟩)
/-- 以平方根项估计距离 -/
private theorem distLeSum14 (hz:SmOnePt ζ κ κ₁ l) (E E':σ → MSS → ZMod (p^n))
    (a:σ × Fin n → ℝ≥0) (hE:LocU fun ω α => E α ω) (hEImpl:LocU fun ω α => E' α ω)
    (s:Finset σ) :
    dist (ζ E fun x => if x.1 ∈ s then a x else 0) (ζ E' fun x => if x.1 ∈ s then a x else 0) ≤
      ∑ α ∈ s, 4*(l * ∑ j, a (α, j)) * √(ResGeo.H fun ω => E α ω-E' α ω) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_empty]
    let i:Empty ↪ σ := Function.Embedding.ofIsEmpty
    rw [hz.sub E i _ hE fun _ _ => rfl, hz.sub E' i _ hEImpl fun _ _ => rfl,
      Subsingleton.elim (E ∘ i) (E' ∘ i), dist_self]
  | insert β s hβ ih =>
    let i:Unit ↪ σ := ⟨fun _ => β, fun _ _ _ => rfl⟩
    have hsplit:(fun x:σ × Fin n => if x.1 ∈ insert β s then a x else 0) =
        (fun x => if x.1 = β then a x else 0)+fun x => if x.1 ∈ s then a x else 0 := by
      funext x
      by_cases h:x.1 = β <;> simp [h, hβ]
    have hsingle: ∀ F:σ → MSS → ZMod (p^n), (LocU fun ω α => F α ω) →
        ζ F (fun x => if x.1 = β then a x else 0) = ζ (F ∘ i) fun x => a (β, x.2) := fun F hF => by
      rw [hz.sub F i _ hF fun x hx => ite_eq_right_iff.2 fun h => (hx ⟨(), h.symm⟩).elim]
      congr 1
      funext x
      exact ite_eq_left rfl
    rw [hsplit, hz.add E _ _ hE, hz.add E' _ _ hEImpl, Finset.sum_insert hβ, hsingle E hE,
      hsingle E' hEImpl]
    refine (distBd _ _ _ _).trans (add_le_add ?_ ih)
    exact hz.mod (E β) (E' β) _ (evalZMod hE β) (evalZMod hEImpl β)
end Points
/-- 用积控制距离 -/
def SmPrimes7:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (P:Nat.Primes) (E E':σ → MSS → ZMod ((P:ℕ)^n)) (p p':ℝ)
      (a:σ × Fin n → ℝ≥0),
    P ∈ S.idealNeZero → ZMod2 ((P:ℕ)^n) Z E p → ZMod2 ((P:ℕ)^n) Z E' p' → p+p' ≤ 1/2 →
    dist (S.matNeZero P E a) (S.matNeZero P E' a) ≤ (∑ x, (a x:ℝ))*S.lamBinEnt3 (p+p')
/-- 逐项相加控制距离 -/
theorem hENonneg:SmPrimes7 := by
  intro A d n S σ _ _ Z P E E' p p' a hP hE hEImpl hpp
  have hp:0 ≤ p+p' :=
    (add_nonneg) (MeasureTheory.measureReal_nonneg.trans hE.2)
      (MeasureTheory.measureReal_nonneg.trans hEImpl.2)
  have diffExp:Real.log (((P:ℕ)^n:ℕ):ℝ) ≤ n*S.real18 := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.hLogBd17 P hP).2 n.cast_nonneg
  have hH (α:σ):ResGeo.H (fun ω => E α ω-E' α ω) ≤
      Real.binEntropy (p+p')+(p+p')*(n*S.real18) :=
    (hELoc2 _ Z E E' p p' hE hEImpl hpp α).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left diffExp hp))
  have h := distLeSum14 (S.lam16 P hP) E E' a hE.1 hEImpl.1 Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at h
  refine h.trans ?_
  rw [PrLog.lamBinEnt3, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [NNReal.coe_sum, show ∀ x y z:ℝ, 4*(x*y)*z = y*(4*x*z) by
    intros; ring]
  gcongr
  exact hH α
/-- 要求剩余界中传递P条件 -/
def PrimesSm2:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (P:Nat.Primes) (E:σ → MSS → ZMod ((P:ℕ)^n)) (a b:σ × Fin n → ℝ≥0),
    P ∈ S.idealNeZero → LocU (fun ω α => E α ω) →
    dist (S.matNeZero P E a) (S.matNeZero P E b) = extIffA S a b ∧ radius (S.matNeZero P E a) = extIffA S a 0 ∧
      cPair (S.matNeZero P E a) (S.matNeZero P E b) = extIff2 S (fun x => (a x:ℝ)) fun x => (b x:ℝ)
section EqIffTrueEqZero
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {σ:Type} [Fintype σ] [DecidableEq σ]
/-- 环化简，将extIff2化为和 -/
private theorem subEqAdd7 (S:PrLog d n) (u v:σ × Fin n → ℝ) :
    extIff2 S (fun x => u x-v x) (fun x => u x-v x) =
      extIff2 S u u-extIff2 S u v-extIff2 S v u+extIff2 S v v := by
  simp only [extIff2, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring
/-- 用和式控制extIff2 -/
private theorem sumBd141 (S:PrLog d n) (c:σ × Fin n → ℝ) :
    extIff2 S c c ≤ n*S.κ * ∑ α, (∑ j, |c (α, j)|)^2 := by
  have hκ := S.hValueNonneg_3
  simp only [extIff2, cardEqT, Fintype.sum_prod_type, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  calc _ ≤ |c (α, j)*((((min (j:ℕ) k:ℕ):ℝ)+1)*S.κ)*c (α, k)| := le_abs_self _
    _ = |c (α, j)| * ((((min (j:ℕ) k:ℕ):ℝ)+1)*S.κ) * |c (α, k)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hκ)]
    _ ≤ |c (α, j)| * (n*S.κ) * |c (α, k)| := by
      gcongr
      exact_mod_cast (min_le_left _ _).trans_lt j.isLt
    _ = _ := by ring
end EqIffTrueEqZero
/-- 化简证环化简传递P条件 -/
theorem matLam:PrimesSm2 := by
  intro A d n S σ _ _ P E a b hP hU
  have hip (u v:σ × Fin n → ℝ≥0):cPair (S.matNeZero P E u) (S.matNeZero P E v) =
      extIff2 S (fun x => (u x:ℝ)) fun x => (v x:ℝ) :=
    (S.lam16 P hP).gram E u v hU
  have sqrtLog_7 (u:σ × Fin n → ℝ≥0):radius (S.matNeZero P E u)^2 =
      extIff2 S (fun x => (u x:ℝ)) fun x => (u x:ℝ) := by
    rw [← hip, RMA.cPair, dist_self]
    ring
  have hdist:dist (S.matNeZero P E a) (S.matNeZero P E b)^2 =
      extIff2 S (fun x => (a x:ℝ)-b x) fun x => (a x:ℝ)-b x := by
    rw [subEqAdd7, ← hip, ← hip, ← hip, ← hip, RMA.cPair, RMA.cPair, RMA.cPair, RMA.cPair,
      dist_self, dist_self, dist_comm (S.matNeZero P E b)]
    ring
  refine ⟨?_, ?_, hip a b⟩
  · rw [extIffA, ← hdist, Real.sqrt_sq dist_nonneg]
  · simp only [extIffA, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [← sqrtLog_7]
    exact (Real.sqrt_sq dist_nonneg).symm
/-- 用积控制extIffA S a b^2 -/
def ExtIff:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (a b:σ × Fin n → ℝ≥0),
    extIffA S a b^2 ≤ n*S.κ * ∑ α, (∑ j, |(a (α, j):ℝ)-b (α, j)|)^2
/-- 用和式控制幂 -/
theorem sqMaxLe:ExtIff := by
  intro A d n S σ _ _ a b
  have := S.hValueNonneg_3
  rw [extIffA, Real.sq_sqrt']
  exact max_le (sumBd141 S _) (by positivity)
/-- 验证剩余界的SgLoc2 -/
def ExpBd10:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (a:σ × Fin n → ℝ≥0), SgLoc2 S (fun P E => S.matNeZero P E a) ∧
      SgLoc2 S fun P E => S.hResE P E a
/-- 用zMod_5推出SgLoc2 -/
theorem lamZMod:ExpBd10 := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.lam16 P hP).zMod_5 E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨_, _, hz⟩ := (S.isExact P hP).zeta
  exact hz.zMod_5 E a g hU
end ExpBd.SADifferentiable
end
end

/- P.M64786 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.SADifferentiable
open APF APF.Ultralimits RMA
section mA4
variable {A:AGG} {d:ArakDeg A} {n:ℕ} {S:PrLog d n} {σ:Type} [Fintype σ] [DecidableEq
    σ]
/-- 改写得|y.mom1|≤e -/
private theorem eBd15 {P:Nat.Primes} (hP:P ∈ S.idealNeZero)
    {E:σ → MSS → ZMod ((P:ℕ)^n)} (hU:LocU fun ω α => E α ω) {a:σ × Fin n → ℝ≥0}
    {y:A.M.F} {e:ℝ} (hd:dist (A.reduceFil P y) (S.matNeZero P E a) ≤ e): |y.mom1| ≤ e := by
  have h := L2F.subLeDist2 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.reduceFil P y)
    (S.matNeZero P E a)
  rw [AGG.resE2, (S.lam16 P hP).mean E a hU, sub_zero] at h
  exact h.trans hd
/-- 选取函数P满足LocU -/
private theorem zLeDist4 {Z:σ → sm63} {a b:σ × Fin n → ℝ≥0}
    {y y':A.M.F} {e e' p m m' m'':ℝ} (h:ExpBd2 S Z a y e p m)
    (h':ExpBd2 S Z b y' e' p m') (hy:S.NumHt3 y) (hy':S.NumHt3 y')
    (hF:AddIsOpenIsOpenAnalytic S Z p m'') (hlt:m+m'+m''+S.rootAck2 < S.idealNeZero.card) :
    ∃ P ∈ S.idealNeZero, ∃ E:σ → MSS → ZMod ((P:ℕ)^n), (LocU fun ω α => E α ω) ∧
      dist (A.reduceFil P y) (S.matNeZero P E a) ≤ e ∧ dist (A.reduceFil P y') (S.matNeZero P E b) ≤ e' ∧
      dist y y' ≤ dist (A.reduceFil P y) (A.reduceFil P y')+S.dim2 ∧
      cPair (A.reduceFil P y) (A.reduceFil P y') ≤ cPair y y'+S.dim2^2/2 := by
  have hM := primesH S _ _ _ _ (primesH S _ _ _ _ (primesH S _ _ _ _ h h') hF)
    (hyPrimes S y y' hy hy')
  obtain ⟨P, hP, ⟨⟨h₁, h₂⟩, E, hE⟩, -, -, hd, hip⟩ := cardCast S _ _ hM (by linarith)
  exact ⟨P, hP, E, hE.1, h₁ E hE, h₂ E hE, hd, hip⟩
end mA4
/-- 要求剩余界中传递ExpBd2条件 -/
def Sm64:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (a b:σ × Fin n → ℝ≥0) (y y':A.M.F) (e e' p m m':ℝ),
    ExpBd2 S Z a y e p m → ExpBd2 S Z b y' e' p m' → S.NumHt3 y → S.NumHt3 y' →
    ExpBd2 S Z (a+b) (APF.RMA.box y y') (e+e'+S.dim2) p (m+m'+S.rootAck2)
/-- 用hT推出ExpBd2 -/
theorem smCond40:Sm64 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := hyHyPrimes S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  change dist (A.reduceFil P (APF.RMA.box y y')) (S.matNeZero P E (a+b)) ≤ _
  rw [(S.lam16 P hP).add E a b hE.1]
  exact hT P hP logHt8 E hE
/-- 验证和满足ExpBd2 -/
def SmM5:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (a b:σ × Fin n → ℝ≥0) (y y':A.M.F) (e e' p m m' m'':ℝ),
    ExpBd2 S Z a y e p m → ExpBd2 S Z b y' e' p m' → S.NumHt3 y → S.NumHt3 y' →
        AddIsOpenIsOpenAnalytic S Z p m'' →
    m+m'+m''+S.rootAck2 < S.idealNeZero.card →
    |dist y y'-extIffA S a b| ≤ e+e'+S.dim2 ∧
      |cPair y y'-extIff2 S (fun x => (a x:ℝ)) fun x =>
               (b x:ℝ)| ≤ e*extIffA S b 0+e'*radius y+S.dim2^2/2
/-- 验证和满足ExpBd2 -/
theorem smMH:SmM5 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, E, hU, d₁, d₂, hd, hip⟩ := zLeDist4 h h' hy hy' hF hlt
  obtain ⟨hdist, -, transvection6⟩ := matLam S P E a b hP hU
  have hnb := (matLam S P E b a hP hU).2.1
  have hlip:dist (A.reduceFil P y) (A.reduceFil P y') ≤ dist y y' := by
    simpa using (AGG.distBd3 P).dist_le_mul y y'
  have hMat9 := AGG.matBd4 P y y'
  constructor
  · have q := dist_dist_dist_le (A.reduceFil P y) (A.reduceFil P y') (S.matNeZero P E a) (S.matNeZero P E b)
    rw [Real.dist_eq] at q
    replace q := abs_le.1 q
    rw [← hdist, abs_le]
    constructor <;> linarith [q.1, q.2]
  · have i₁ := abs_le.1 (matLeDist2 (A.reduceFil P y) (A.reduceFil P y') (S.matNeZero P E b))
    have i₂ := abs_le.1 (matLeDist2 (S.matNeZero P E b) (A.reduceFil P y) (S.matNeZero P E a))
    rw [matE (S.matNeZero P E b), matE (S.matNeZero P E b), hnb] at i₂
    rw [AGG.res3] at i₁
    have m₁:radius y*dist (A.reduceFil P y') (S.matNeZero P E b) ≤ e'*radius y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d₂ (valNN _)
    have m₂:extIffA S b 0*dist (A.reduceFil P y) (S.matNeZero P E a) ≤ e*extIffA S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d₁ (Real.sqrt_nonneg _)
    rw [← transvection6, abs_le]
    generalize S.dim2^2/2 = t at hip ⊢
    constructor <;> linarith [i₁.1, i₁.2, i₂.1, i₂.2]
/-- 定义SmM6 -/
def SmM6:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (a:σ × Fin n → ℝ≥0) (y:A.M.F) (e p m m'':ℝ),
    ExpBd2 S Z a y e p m → AddIsOpenIsOpenAnalytic S Z p m'' → m+m'' < S.idealNeZero.card →
    |radius y-extIffA S a 0| ≤ e ∧ |radius y.negShift-extIffA S a 0| ≤ e ∧ |y.mom1| ≤ e
/-- 由res3推得smM3 -/
theorem smM3:SmM6 := by
  intro A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := cardCast S _ _ (primesH S _ _ _ _ h hF) hlt
  have hd:dist (A.reduceFil P y) (S.matNeZero P E a) ≤ e := hT E hE
  have hn := (matLam S P E a a hP hE.1).2.1
  have hm:(S.matNeZero P E a).mom1 = 0 := (S.lam16 P hP).mean E a hE.1
  have hyc:A.reduceFil P y.negShift = (A.reduceFil P y).negShift := by
    rw [show y.negShift = y.shift (-y.mom1) from rfl, AGG.res9, ← AGG.resE2 P y]
    rfl
  have hXA:(S.matNeZero P E a).negShift = S.matNeZero P E a := by
    rw [show (S.matNeZero P E a).negShift = (S.matNeZero P E a).shift (-(S.matNeZero P E a).mom1) from rfl, hm,
        neg_zero]
    simp
  refine ⟨?_, ?_, eBd15 hP hE.1 hd⟩
  · rw [← AGG.res3 P y, ← hn]
    exact (abs_dist_sub_le _ _ 0).trans hd
  · rw [← AGG.res3 P y.negShift, hyc, ← hn, ← hXA]
    exact (abs_dist_sub_le _ _ 0).trans
      ((L2F.distBd2 (L := (A.res P).M.Sub Unit) (A.res P).mass _ _).trans hd)
/-- 验证和满足ExpBd2 -/
def SmM7:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (a b:σ × Fin n → ℝ≥0) (y y':A.M.F) (e e' p m m' m'':ℝ),
    ExpBd2 S Z a y e p m → ExpBd2 S Z b y' e' p m' → S.NumHt3 y → S.NumHt3 y' →
        AddIsOpenIsOpenAnalytic S Z p m'' →
    m+m'+m''+S.rootAck2 < S.idealNeZero.card →
    |cPair y.negShift y'.negShift-extIff2 S (fun x => (a x:ℝ)) fun x =>
             (b x:ℝ)| ≤ e*extIffA S b 0+e'*radius y+S.dim2^2/2+e*e'
/-- 验证和满足ExpBd2 -/
theorem smM2:SmM7 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  have hip := abs_le.1 (smMH S Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt).2
  obtain ⟨P, hP, E, hU, d₁, d₂, -⟩ := zLeDist4 h h' hy hy' hF hlt
  have hymAux := eBd15 hP hU d₁
  have hprodA := abs_le.1 <| (abs_mul y.mom1 y'.mom1).trans_le <|
    mul_le_mul hymAux (eBd15 hP hU d₂) (abs_nonneg _) ((abs_nonneg _).trans hymAux)
  rw [L2F.matE23 (show APF.totalRank (A.M.Sub Unit) = 1 from A.mass), abs_le]
  generalize S.dim2^2/2 = t at hip ⊢
  constructor <;> linarith [hip.1, hip.2, hprodA.1, hprodA.2]
end ExpBd.SADifferentiable
end
end

/- P.M91861 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.SADifferentiable
open APF APF.Ultralimits RMA
/-- 要求ExpBd2 S Z a y.negShift e p m -/
def Sm76:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (a:σ × Fin n → ℝ≥0) (y:A.M.F) (e p m:ℝ),
    ExpBd2 S Z a y e p m → ExpBd2 S Z a y.negShift e p m
/-- 推出ExpBd2 S Z a y.negShift e p m -/
theorem smCond39:Sm76 := by
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := liftDistBd S Z _ y e p m h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have hc:(S.matNeZero P E a).negShift = S.matNeZero P E a := by
    simp [L2F.negShift, (S.lam16 P hP).mean E a hE.1]
  simpa only [hc] using hq P hP logHt8 E hE
/-- 要求ExpBd2 S Z a y e p m -/
def SmRange2:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      {τ:Type} [Fintype τ] [DecidableEq τ] (i:τ ↪ σ) (Z:σ → sm63) (a:σ × Fin n → ℝ≥0)
      (y:A.M.F) (e p m:ℝ),
    ExpBd2 S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m →
        (∀ x, x.1 ∉ Set.range i → a x = 0) → ExpBd2 S Z a y e p m
/-- 改写得ExpBd2 S Z a y e p m -/
theorem dsimpLam:SmRange2 := by
  intro A d n S σ _ _ τ _ _ i Z a y e p m ⟨B, hB, hq⟩ ha
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  dsimp only
  rw [(S.lam16 P hP).sub E i a hE.1 ha]
  exact hq P hP logHt8 (E ∘ i) (zHom2 _ Z E p hE i)
/-- 要求剩余界中传递ExpBd2条件 -/
def Sm63:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (a:σ × Fin n → ℝ≥0) (y:A.M.F) (e p m:ℝ) (ξ:ℝ≥0),
    ExpBd2 S Z a y e p m → ExpBd2 S Z (ξ • a) (ξ • y) (ξ*e) p m
/-- 改写传递ExpBd2条件 -/
theorem smCond41:Sm63 := by
  intro A d n S σ _ _ Z a y e p m ξ ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  dsimp only
  rw [AGG.resE, (S.lam16 P hP).smul E ξ a hE.1, RMA.distE]
  exact mul_le_mul_of_nonneg_left (hq P hP logHt8 E hE) ξ.coe_nonneg
/-- 验证剩余界的HasFderiv -/
def Sm72:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (a:σ × Fin n → ℝ≥0) (y:A.M.F) (e p m:ℝ),
    ExpBd2 S Z a y e p m →
        HasFderiv S Z (fun P E => S.hResE P E a) y (e+S.srScale * ∑ x, (a x:ℝ)) p m
/-- 构造HasFderiv所需见证 -/
theorem smCond42:Sm72 := by
  intro A d n S σ _ _ Z a y e p m ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  calc dist (A.reduceFil P y) (S.hResE P E a)
      ≤ dist (A.reduceFil P y) (S.matNeZero P E a)+dist (S.matNeZero P E a) (S.hResE P E a) := dist_triangle
          _ _ _
    _ ≤ e+S.srScale * ∑ x, (a x:ℝ) := add_le_add (hq P hP logHt8 E hE)
        ((dist_comm _ _).le.trans (S.carrier10 P hP E a hE.1))
/-- 定义SmExp8 -/
def SmExp8:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (a:σ × Fin n → ℝ≥0) (y:A.M.F) (e p m:ℝ) (α γ:σ) (β χ:ℤ) (T :
          ℝ),
    α ≠ γ → β ≠ 0 → |(β:ℝ)| ≤ Real.exp T →
        (∀ l, subMemL (fun j => a (α, j)) l ≤ subMemL (fun j => a (γ, j)) l) →
    (ExpBd2 S Z a y e p m → ExpBd2 S (sm131 Z α γ β χ) a y e p (m+2 *
        T)) ∧
      (ExpBd2 S (sm131 Z α γ β χ) a y e p m → ExpBd2 S Z a y e p (m+2 *
          T))
/-- 由cast_abs推得hunitPrimes2 -/
theorem hunitPrimes2:SmExp8 := by
  intro A d n S σ _ _ Z a y e p m α γ β χ T hNeA hβ hT hlev
  have hunit := filterPrimes4 S β T hβ (by simpa [Int.cast_abs] using hT)
  refine ⟨fun h => primes3 S _ _ _ _ (primesH S _ _ _ _ h hunit) le_rfl ?_,
    fun h => primes3 S _ _ _ _ (primesH S _ _ _ _ h hunit) le_rfl ?_⟩
  · rintro P hP ⟨h, -, hu⟩ E' hEImpl
    obtain ⟨E, hE, rfl⟩ := hbRightInv _ Z E' p α γ β χ hNeA hu hEImpl
    dsimp only
    rw [(S.lam16 P hP).mvPDvdEval E a α γ _ _ hNeA hu hE.1 hlev]
    exact h E hE
  · rintro P hP ⟨h, -, hu⟩ E hE
    dsimp only
    rw [← (S.lam16 P hP).mvPDvdEval E a α γ _ _ hNeA hu hE.1 hlev]
    exact h _ (polyZMod _ Z E p α γ β χ hE hNeA hu)
/-- 要求剩余界中传递ExpBd2条件 -/
def SmExp14:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (a:σ × Fin n → ℝ≥0) (y:A.M.F) (e p m:ℝ) (β:σ → ℤ) (T:ℝ),
    ExpBd2 S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α:ℤ):ℝ)| ≤ Real.exp T →
    ExpBd2 S (fun α ω => β α*Z α ω) a y e p (m+2*T)
/-- 用h推出ExpBd2 -/
theorem hunitPrimes:SmExp14 := by
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have hunit := filterPrimes4 S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine primes3 S _ _ _ _ (primesH S _ _ _ _ h hunit) le_rfl ?_
  rintro P hP ⟨h, -, hu⟩ E' hEImpl
  have hu' (α:σ):IsUnit ((β α:ℤ):ZMod ((P:ℕ)^n)) :=
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom _) (Finset.dvd_prod_of_mem β
      (Finset.mem_univ α))) hu
  let u (α:σ):(ZMod ((P:ℕ)^n))ˣ := (hu' α).unit
  let Φ:(σ → ZMod ((P:ℕ)^n)) →+ (σ → ZMod ((P:ℕ)^n)) :=
    { toFun := fun v α => ((u α)⁻¹:(ZMod ((P:ℕ)^n))ˣ)*v α
      map_zero' := funext fun _ => mul_zero _
      map_add' := fun v w => by funext α; simp [mul_add] }
  have hE := pushNot5 _ (fun α ω => β α*Z α ω) E' p Z Φ hEImpl
    (fun w => ⟨fun α => u α*w α, funext fun α => (u α).inv_mul_cancel_left (w α)⟩)
    (fun ω => funext fun α => by
      simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_mul]
      rw [← (hu' α).unit_spec]
      exact (u α).inv_mul_cancel_left _)
  have hEqAux:(fun α ω => (u α:ZMod ((P:ℕ)^n))*Φ (fun α' => E' α' ω) α) = E' :=
    funext fun α => funext fun ω => (u α).mul_inv_cancel_left (E' α ω)
  dsimp only
  rw [← hEqAux, S.carrier11 P hP _ a u hE.1]
  exact h _ hE
end ExpBd.SADifferentiable
end
end

/- P.M65245 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.SADifferentiable
open APF APF.Ultralimits RMA
/-- 验证g满足A.IsFinGenerated -/
def SgMonomial2:Prop :=
  ∀ {A:AGG} (d:ArakDeg A) (y:A.M.F) (R:ℕ) (g:sgEquiv), A.IsFinGenerated y → BinFm.IntStep y R →
    A.IsFinGenerated (g • y) ∧ BinFm.IntStep (g • y) R ∧ d.D (g • y) = d.D y
/-- 构造A.IsFinGenerated所需见证 -/
theorem expBd78:SgMonomial2 := fun d _ _ g hF hI =>
  ⟨hF.valStrictBd g, TransIsLtOne.mapTopBot hI g, d.actAbsEq g hF⟩
/-- A.IsFinGenerated对积的封闭性 -/
def SuppMonomial7:Prop :=
  ∀ {A:AGG} (d:ArakDeg A) (y:A.M.F) (R k:ℕ), A.IsFinGenerated y → BinFm.IntStep y R →
    A.IsFinGenerated ((k:ℝ≥0) • y) ∧ BinFm.IntStep ((k:ℝ≥0) • y) (k*R) ∧ d.D ((k:ℝ≥0) • y) ≤ k*d.D y
/-- A.IsFinGenerated对积的封闭性 -/
theorem smulLeOfEq2:SuppMonomial7 := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.natAbsEqMul2 (k:ℝ≥0) 0 y
  rw [L2F.natAbsEqX] at h
  rw [h, NNReal.coe_natCast]
/-- 要求存在y满足有界条件 -/
def SmSizes4:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (z:σ → ℝ) (π p:ℝ) (α:σ) (j:Fin n) (ξ:ℝ≥0),
    z α ∈ S.sizes → PosLeVec (Z α) (z α) π → S.real26+π+p ≤ 1/2 →
    ∃ y, A.IsFinGenerated y ∧ BinFm.IntStep y (⌈(ξ:ℝ)*S.hEvenA⌉₊ + 1) ∧
      d.D y ≤ ξ*((1+S.logScale)*((j:ℕ)+1)*S.κ*z α+S.logAck) ∧
      ∀ P ∈ S.idealNeZero, ∀ E, ZMod2 ((P:ℕ)^n) Z E p →
        dist (A.reduceFil P y) (S.matNeZero P E (Pi.single (α, j) ξ)) ≤ ξ*(S.logScale2+S.lamBinEnt3
            (S.real26+π+p))+2
/-- 选取y控制距离 -/
theorem hZNonnegSpec:SmSizes4 := by
  intro A d n S σ _ _ Z z π p α j ξ hz hZImpl hp
  obtain ⟨g, hg⟩ := analyticLoc (Z α) (z α) π hZImpl (S.hZNonneg _ hz)
  obtain ⟨fL, lL, matrixIdentityToLieHom, hL⟩ := S.lift_spec (z α) hz j
  obtain ⟨y, xEqZero, valueEqZero_14, ny, ly⟩ := TransIsLtOne.exAlgRange d (fL.valStrictBd g) ξ
  refine ⟨y, xEqZero, ly _ (TransIsLtOne.mapTopBot lL g), ?_, fun P hP E hE => ?_⟩
  · rw [d.actAbsEq g fL] at valueEqZero_14
    exact valueEqZero_14.trans (mul_le_mul_of_nonneg_left matrixIdentityToLieHom ξ.coe_nonneg)
  have hζ := S.lam16 P hP
  obtain ⟨E₀, dist12, hErr_14⟩ := hL P hP
  have loc:Loc (ResGeo.sm60 (z α) 0) := ⟨_, ResGeo.dependsSm (z α) 0⟩
  have hoff:ExpBdH (sm91 g
      fun _:Unit => ResGeo.sm60 (z α) 0) (fun _:Unit => Z α) π := by
    simpa [ExpBdH, sm91] using hg
  have hCoeffMemBd := addLeAdd _ _ _ _ _ _ (locZMod _ _ _ _ dist12 (fun _ => loc) g) hoff
  have opTgt := hENonneg S (fun _:Unit => Z α) P (fun u => moveVar g (E₀ u))
    (E ∘ IsBigAsymptotics.only α) (S.real26+π) p (Pi.single ((), j) 1) hP hCoeffMemBd
    (zHom2 _ _ _ _ hE (IsBigAsymptotics.only α)) (by linarith)
  have hs:(∑ x, ((Pi.single ((), j) (1:ℝ≥0):Unit × Fin n → ℝ≥0) x:ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul, ← hζ.zMod_5 E₀ _ g dist12.1] at opTgt
  have hsmulA:S.matNeZero P E (Pi.single (α, j) ξ) = ξ • S.matNeZero P E (Pi.single (α, j) 1) := by
    rw [← hζ.smul E ξ _ hE.1, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hred:A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j)) =
      ξ • (A.res P).actFil g (A.reduceFil P (S.lift (z α) j)) := by
    rw [AGG.resE, AGG.res5]
  have weierstrassCurve_31:dist (A.reduceFil P y) (A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j))) ≤ 2 :=
    ((AGG.distBd3 P).dist_le_mul _ _).trans (by simpa using ny)
  have hiso:dist ((A.res P).actFil g (A.reduceFil P (S.lift (z α) j))) (g • S.matNeZero P E₀ (Pi.single ((), j)
      1))
      ≤ S.logScale2 := by
    rwa [GsGeo.arLeftMat, ((A.res P).isoAux2 g).dist_eq]
  have htermA:dist ((A.res P).actFil g (A.reduceFil P (S.lift (z α) j))) (S.matNeZero P E (Pi.single (α, j) 1))
      ≤ S.logScale2+S.lamBinEnt3 (S.real26+π+p) := by
    rw [IsBigAsymptotics.single23 hζ hE.1 (α, j) 1]
    exact (dist_triangle _ _ _).trans (add_le_add hiso opTgt)
  calc dist (A.reduceFil P y) (S.matNeZero P E (Pi.single (α, j) ξ))
      ≤ 2+ξ*(S.logScale2+S.lamBinEnt3 (S.real26+π+p)) := by
        refine (dist_triangle _ (A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j))) _).trans
          (add_le_add weierstrassCurve_31 ?_)
        rw [hred, hsmulA, RMA.distE]
        exact mul_le_mul_of_nonneg_left htermA ξ.coe_nonneg
    _ = ξ*(S.logScale2+S.lamBinEnt3 (S.real26+π+p))+2 := add_comm _ _
/-- 要求存在y满足有界条件 -/
def SmSizes3:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (z:σ → ℝ) (π p:ℝ) (a:σ × Fin n → ℝ≥0) (r:ℕ),
    (∀ α, z α ∈ S.sizes ∧ PosLeVec (Z α) (z α) π) → (∀ x, ⌈(a x:ℝ)*S.hEvenA⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n)*r ≤ S.dimCond → S.real26+π+p ≤ 1/2 →
    ∃ y, A.IsFinGenerated y ∧ BinFm.IntStep y (Fintype.card (σ × Fin n)*r) ∧
        d.D y ≤ cardAck S z a ∧
      ExpBd2 S Z a y
          ((∑ x, (a x:ℝ))*(S.logScale2+S.lamBinEnt3 (S.real26+π+p))+Fintype.card (σ ×
              Fin n) *
              (2+S.dim2)) p
        (2*cardAck S z a/S.η)
/-- 选取y满足A.IsFinGenerated -/
theorem hcardErr:SmSizes3 := by
  intro A d n S σ _ _ Z z π p a r hZImpl hr hcard hπ
  choose y xEqZero ly algMap8 ry using fun x:σ × Fin n =>
    hZNonnegSpec S Z z π p x.1 x.2 (a x) (hZImpl x.1).1 (hZImpl x.1).2 hπ
  obtain ⟨Y, err, core14, hY⟩ := BddDeg.exErrMonomial d y S.rkRkPos2 (r := r) S.hOneLeDim xEqZero
    (fun x => (ly x).lam2 (hr x)) Finset.univ (by rwa [Finset.card_univ])
  rw [Finset.card_univ] at core14
  have hD: ∑ x, d.D (y x)+Fintype.card (σ × Fin n)*(2*S.rootAck*(S.dimCond:ℝ) ^
      2) ≤
      cardAck S z a := by
    have := Finset.sum_le_sum fun x (_:x ∈ Finset.univ) => algMap8 x
    rw [cardAck]
    linarith
  obtain ⟨B, hB, hgood⟩ := filterNotLt S err (cardAck S z a) S.η
    hY.valueNonneg_13 S.hValuePos_2 fun s => by
      have := hY.height s
      rw [Finset.card_univ] at this
      linarith [d.valNonneg4 hY.fin]
  refine ⟨Y, hY.fin, core14, ?_, B, hB, fun P hP logHt8 E hE => ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero, Finset.card_univ] at h0
    linarith
  have hζ := S.lam16 P hP
  have hValueNonneg_2:S.matNeZero P E 0 = 0 := by
    simpa using hζ.smul E 0 0 hE.1
  have hred := hY.red P (fun w => S.matNeZero P E w) (fun x => Pi.single x (a x)) hValueNonneg_2
    fun u v => hζ.add E u v hE.1
  rw [Finset.univ_sum_single a, Finset.card_univ] at hred
  have htermA: ∑ x, dist (A.reduceFil P (y x)) (S.matNeZero P E (Pi.single x (a x))) ≤
      (∑ x, (a x:ℝ))*(S.logScale2+S.lamBinEnt3 (S.real26+π+p))+Fintype.card (σ × Fin n)
          * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq: √(8*(S.dimCond:ℝ)*err P) ≤ S.dim2 :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hgood P hP logHt8) (by positivity))
  calc dist (A.reduceFil P Y) (S.matNeZero P E a) ≤ _ := hred
    _ ≤ _ := add_le_add htermA (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
    _ = _ := by ring
end ExpBd.SADifferentiable
end
end

/- P.M69522 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.SADifferentiable
open APF APF.Ultralimits RMA
/-- 用指数控制(P:ℝ)的幂 -/
private lemma powLeExp28 {P:ℕ} (hP:0 < P) (n:ℕ) {l:ℝ} (h:Real.log P ≤ l) :
    (P:ℝ)^n ≤ Real.exp (n*l) := by
  rw [← Real.exp_log (Nat.cast_pos.2 hP), ← Real.exp_nat_mul]
  gcongr
/-- 定义SmExp6 -/
def SmExp6:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (z:σ → ℝ) (π:ℝ),
    LocMes4 Z z π → AddIsOpenIsOpenAnalytic S Z (π + ∑ α, 2*Real.exp (n*S.real18-z α)) 0
/-- 由powLeExp28推得oneLePos -/
theorem oneLePos:SmExp6 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hclosed4, hHasDerivAtEqDifferentiableAt_2, -⟩ := smMes
  intro A d n S σ _ _ Z z π hZImpl
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq: ∀ α:σ, 1 ≤ (fun _ => (P:ℕ)^n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  obtain ⟨E, hE⟩ := hHasDerivAtEqDifferentiableAt_2 _ Z _ hZImpl.1 (hclosed4 Z z π hZImpl _ hq)
  refine ⟨E, hE.1, hE.2.trans ?_⟩
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact powLeExp28 P.2.pos n (S.hLogBd17 P hP).2
/-- 定义SmExp9 -/
def SmExp9:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (Z:σ → sm63) (p m:ℝ) (α γ:σ) (β χ:ℤ) (T:ℝ),
    AddIsOpenIsOpenAnalytic S Z p m → α ≠ γ → β ≠ 0 → |(β:ℝ)| ≤ Real.exp T →
        AddIsOpenIsOpenAnalytic S (sm131 Z α γ β χ) p (m+2*T)
/-- 由primesH5推得leRfl26 -/
theorem leRfl26:SmExp9 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, coeUnitOfCoprime, -⟩ := smMes
  obtain ⟨-, -, -, -, -, -, -, primesH5, hAnd, -, -, -, -, hExp_11, -⟩ := maxCard
  intro A d n S σ _ _ Z p m α γ β χ T hZImpl hαγ hβ hT
  refine primesH5 S _ _ _ _ (hAnd S _ _ _ _ hZImpl (hExp_11 S β T hβ hT)) le_rfl ?_
  rintro P-⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, coeUnitOfCoprime _ Z E p α γ β χ hE hαγ hu⟩
/-- 定义SmMat23 -/
def SmMat23:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      {τ:Type} [Fintype τ] [DecidableEq τ] (Z:σ → sm63) (p m m':ℝ) (M:Matrix τ σ ℤ),
    AddIsOpenIsOpenAnalytic S Z p m →
        S.PrimesCard2 m'
        (fun P => Function.Surjective (M.map (Int.cast:ℤ → ZMod ((P:ℕ)^n))).mulVec) →
    AddIsOpenIsOpenAnalytic S (fun β ω => ∑ α, M β α*Z α ω) p (m+m')
/-- 由primesH5推得leCast -/
theorem leCast:SmMat23 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hconstA, -⟩ := smMes
  obtain ⟨-, -, -, -, -, -, -, primesH5, hAnd, -⟩ := maxCard
  intro A d n S σ _ _ τ _ _ Z p m m' M hZImpl hM
  refine primesH5 S _ _ _ _ (hAnd S _ _ _ _ hZImpl hM) le_rfl ?_
  rintro P-⟨⟨E, hE⟩, hs⟩
  let Φ := (M.map (Int.cast:ℤ → ZMod ((P:ℕ)^n))).mulVecLin.toAddMonoidHom
  refine ⟨_, hconstA _ Z E p _ Φ hE hs fun ω => ?_⟩
  funext β
  simp [Φ, Matrix.mulVec, dotProduct]
/-- 清分母时用J⁻¹控制指数 -/
private lemma expBd176 {σ:Type} [Fintype σ] {n:ℕ} {J t:ℝ} {z:σ → ℝ}
    (hJA:20 ≤ J) (diffExp:Real.log J ≤ t) (ht:11*(n:ℝ)+20 ≤ t) (hz: ∀ α, t^2 ≤ z α)
    (hcard:(Fintype.card σ:ℝ) ≤ J) :
    ∑ α, 2*Real.exp (n*(11*t)-z α) ≤ J⁻¹ := by
  have hJ0Aux:0 < J := by linarith
  have hLog9:0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have htermA (α:σ):2*Real.exp (n*(11*t)-z α) ≤ 2*(J^3)⁻¹ := by
    rw [← Real.exp_log (pow_pos hJ0Aux 3), ← Real.exp_neg]
    gcongr
    rw [Real.log_pow]
    push_cast
    nlinarith [hz α, mul_nonneg (hLog9.trans diffExp) (by linarith:(0:ℝ) ≤ t-11*n-20)]
  calc ∑ α, 2*Real.exp (n*(11*t)-z α)
      ≤ Fintype.card σ*(2*(J^3)⁻¹) := by
        have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun α _ => htermA α
        rwa [Finset.card_univ, nsmul_eq_mul] at h
    _ ≤ J*(2*(J^3)⁻¹) := by gcongr
    _ = 2/J*J⁻¹ := by field_simp
    _ ≤ J⁻¹ := mul_le_of_le_one_left (by positivity) ((div_le_one hJ0Aux).2 (by linarith))
/-- 定义SmAck2 -/
def SmAck2:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (b C:ℕ) (J t:ℝ) (Z:σ → sm63) (z:σ → ℝ) (π:ℝ),
    CardSizes S b J t → LogScale n b C S.rootAck J t → LocMes4 Z z π → (∀ α, t
        ^ 2 ≤ z α) → (Fintype.card σ:ℝ) ≤ J →
    AddIsOpenIsOpenAnalytic S Z (π+J⁻¹) 0
/-- 由real18推得hcardBd -/
theorem hcardBd:SmAck2 := by
  intro A d n S σ _ _ b C J t Z z π hS containsSpecialLinearLog hZImpl hz hcard
  have hsum := expBd176 containsSpecialLinearLog.hJBound containsSpecialLinearLog.logBd7 containsSpecialLinearLog.hPowBd14.2.1 hz hcard
  rw [← hS.real18] at hsum
  obtain ⟨B, hB, hE⟩ := oneLePos S Z z π hZImpl
  refine ⟨B, hB, fun P hP logHt8 => ?_⟩
  obtain ⟨E, hE⟩ := hE P hP logHt8
  exact ⟨E, hE.1, hE.2.trans (by linarith)⟩
end ExpBd.SADifferentiable
end
end

/- P.M87778 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.SADifferentiable
open APF APF.Ultralimits RMA
/-- 要求存在y满足有界条件 -/
def SmAck:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
      (b C:ℕ) (J t:ℝ) (Z:σ → sm63) (z:σ → ℝ) (π:ℝ) (a:σ × Fin n → ℝ≥0),
    CardSizes S b J t → LogScale n b C S.rootAck J t → (∀ α, z α ∈ S.sizes ∧ PosLeVec (Z
        α) (z α) π) →
        π ≤ J^(-1/2:ℝ) →
    ((Fintype.card σ:ℝ)*n ≤ t^7) → ∑ x, (a x:ℝ) ≤ t^3 →
    ∃ y, A.IsFinGenerated y ∧ BinFm.IntStep y ⌊t^(b+16)⌋₊ ∧ S.NumHt3 y ∧
      d.D y ≤ (1+3 / √(t)) * ∑ α,
          eNNRealLeMetric n S.κ (fun j => a (α, j))*z α+(S.lam:ℝ)^2*J/t^13 ∧
      ExpBd2 S Z a y (S.lam*(4 * ∑ x, (a x:ℝ)/t^3+(1 + ∑ x, (a x:ℝ))/t^4))
        (J^(-1/3:ℝ)) (J^5)
/-- 线性组合证J对和的封闭性 -/
private lemma powBd1493 {J:ℝ} (hJA:64 ≤ J) :
    J⁻¹^4+J^(-1/2:ℝ) ≤ J^(-1/3:ℝ) ∧ 2*J^(-1/3:ℝ) ≤ 1/2 := by
  have hJ0Aux:0 < J := by linarith
  set s := J^(-1/6:ℝ) with hs
  have hs0:0 ≤ s := Real.rpow_nonneg hJ0Aux.le _
  have hpowA (k:ℕ):s^k = J^(-1/6*(k:ℝ)) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux.le]
  have h6Aux:s^6 = J⁻¹ := by rw [hpowA]; norm_num [Real.rpow_neg_one]
  have h2:s^2 = J^(-1/3:ℝ) := by rw [hpowA]; norm_num
  have h3:s^3 = J^(-1/2:ℝ) := by rw [hpowA]; norm_num
  have hExpBd9:s ≤ 1/2 := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by norm_num) ?_
    rw [h6Aux]
    calc J⁻¹ ≤ 64⁻¹ := inv_anti₀ (by norm_num) hJA
      _ = (1/2)^6 := by norm_num
  rw [← h2, ← h3, ← h6Aux]
  have memComplSingletonIff_2:s^22 ≤ 1/2 := (pow_le_of_le_one hs0 (by linarith) (by norm_num)).trans hExpBd9
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left memComplSingletonIff_2 (pow_nonneg hs0 2),
      mul_le_mul_of_nonneg_left hExpBd9 (pow_nonneg hs0 2)]
  · nlinarith [mul_le_mul_of_nonneg_left hExpBd9 hs0]
/-- 逐项，把求和化为有限和 -/
private lemma sum832 {n:ℕ} {σ:Type} [Fintype σ] (κ:ℝ) (z:σ → ℝ) (a:σ × Fin n → ℝ≥0) :
    ∑ α, eNNRealLeMetric n κ (fun j => a (α, j))*z α =
      ∑ x:σ × Fin n, (a x:ℝ)*(((x.2:ℕ)+1)*κ*z x.1) := by
  simp only [Ultralimits.eNNRealLeMetric, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring
/-- 将cardAck写成对数平均值 -/
private lemma logScaleE {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ :
    Type}
    [Fintype σ] (z:σ → ℝ) (a:σ × Fin n → ℝ≥0) :
    cardAck S z a =
      (1+S.logScale) * ∑ α, eNNRealLeMetric n S.κ
          (fun j => a (α, j))*z α+S.logAck * ∑ x, (a x:ℝ) +
        Fintype.card (σ × Fin n)*(2*S.rootAck*(S.dimCond:ℝ)^2) := by
  simp only [cardAck, Ultralimits.eNNRealLeMetric, Finset.mul_sum, Finset.sum_mul,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring
/-- 线性组合估计t^(b+16)的下界 -/
private lemma powBd1308 {t:ℝ} {K ρ b:ℕ} (ht:20 ≤ t) (hK:(K:ℝ) ≤ t^7)
    (hρ:(ρ:ℝ) ≤ t^(b+5)):((K*(⌈t^3*ρ⌉₊ + 1):ℕ):ℝ) ≤ t^(b+16) := by
  have ht0Aux:0 ≤ t := by linarith
  have h1 := Nat.ceil_lt_add_one (by positivity:0 ≤ t^3*(ρ:ℝ))
  have h2:t^3*(ρ:ℝ) ≤ t^(b+8) :=
    (mul_le_mul_of_nonneg_left hρ (by positivity)).trans_eq (by ring)
  have h7:t^7 ≤ t^(b+15) := pow_le_pow_right₀ (by linarith) (by omega)
  push_cast
  calc (K:ℝ)*(⌈t^3*ρ⌉₊ + 1) ≤ t^7*(t^(b+8)+2) :=
        mul_le_mul hK (by linarith) (by positivity) (by positivity)
    _ = t^(b+15)+2*t^7 := by ring
    _ ≤ t^(b+16) := by
        nlinarith [show t^(b+16) = t*t^(b+15) by ring, pow_nonneg ht0Aux (b+15)]
/-- 用J^(1/4:ℝ)控制t的幂 -/
private lemma powBd1625 {t J:ℝ} {b:ℕ} (ht:1 ≤ t) (hJA:t^(10*(b+30)) ≤ J) :
    t^(b+16) ≤ J^(1/4:ℝ) := by
  have h4:(t^(b+16))^4 ≤ J := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ ht (by omega)).trans hJA
  calc t^(b+16) = ((t^(b+16))^4)^((4:ℕ):ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ J^((4:ℕ):ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
    _ = J^(1/4:ℝ) := by norm_num
/-- 用J控制(R:ℝ)平方 -/
private lemma powLeJ5 {R:ℕ} {J:ℝ} (hJA:0 ≤ J) (hR:1 ≤ R)
    (h:(R:ℝ) ≤ J^(1/4:ℝ)):(R:ℝ)^2 ≤ J := by
  have h1:(1:ℝ) ≤ R := by exact_mod_cast hR
  calc (R:ℝ)^2 ≤ (R:ℝ)^4 := pow_le_pow_right₀ h1 (by norm_num)
    _ ≤ (J^(1/4:ℝ))^4 := by gcongr
    _ = J := by rw [← Real.rpow_natCast, ← Real.rpow_mul hJA]; norm_num
/-- 清分母时用L^2*J/t^13控制和 -/
private lemma powBd1463 {t L J reprA s K c R:ℝ} (ht:20 ≤ t) (hL:t^20 ≤ L) (hJA:0 ≤ J)
    (hALeL:reprA ≤ L^2*J/t^17) (hs0:0 ≤ s) (hs:s ≤ t^3) (hK0:0 ≤ K)
    (hK:K ≤ t^7) (hc:c ≤ t^2) (hR:R^2 ≤ J) :
    reprA*s+K*(2*c*R^2) ≤ L^2*J/t^13 := by
  have ht0Aux:0 < t := by linarith
  set X := L^2/t^14 with hX
  have hRangeInc2:t^26 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    calc t^26*t^14 = (t^20)^2 := by ring
      _ ≤ L^2 := pow_le_pow_left₀ (by positivity) hL 2
  have h1:reprA*s ≤ X*J :=
    calc reprA*s ≤ L^2*J/t^17*t^3 := mul_le_mul hALeL hs hs0 (by positivity)
      _ = X*J := by rw [hX]; field_simp
  have hcR:c*R^2 ≤ t^2*J :=
    (mul_le_mul_of_nonneg_right hc (sq_nonneg R)).trans
      (mul_le_mul_of_nonneg_left hR (sq_nonneg t))
  have h2:K*(2*c*R^2) ≤ 2*t^9*J :=
    calc K*(2*c*R^2) ≤ K*(2*t^2*J) := mul_le_mul_of_nonneg_left (by linarith) hK0
      _ ≤ t^7*(2*t^2*J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2*t^9*J := by ring
  have h9Aux:2*t^9 ≤ X*(t-1) := by
    nlinarith [pow_le_pow_right₀ (by linarith:(1:ℝ) ≤ t) (by norm_num:9 ≤ 26),
      pow_nonneg ht0Aux.le 9]
  have e:L^2*J/t^13 = X*J+X*(t-1)*J := by rw [hX]; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_right h9Aux hJA]
/-- 推出(1+h)*M+L^2*J/t^13≤J^3/2 -/
private lemma padicLePow {t L J M h:ℝ} {b:ℕ} (ht:20 ≤ t) (listLog:0 ≤ h) (hh:h ≤ 1)
    (hM:M ≤ t^3*(t*(2/5*L^2)*(2*J))) (hL0Aux:0 ≤ L) (hL:L ≤ 2*t^b)
    (hJA:(t^b)^2*t^7 ≤ J) (hJBd4:400 ≤ J) :
    (1+h)*M+L^2*J/t^13 ≤ J^3/2 := by
  have ht1Aux:1 ≤ t := by linarith
  have hJ0Aux:0 ≤ J := by linarith
  have h1:(1+h)*M ≤ 2*(t^3*(t*(2/5*L^2)*(2*J))) :=
    (mul_le_mul_of_nonneg_left hM (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h2:L^2*J/t^13 ≤ L^2*J := div_le_self (by positivity) (one_le_pow₀ ht1Aux)
  have hL2:L^2 ≤ 4*(t^b)^2 := by nlinarith
  have addBd7:8000 ≤ t^3 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 3]
  have idealMembershipAddBound:1 ≤ t^4 := one_le_pow₀ ht1Aux
  have hB:0 ≤ (t^b)^2 := sq_nonneg _
  have h3:(8/5*t^4+1)*L^2 ≤ (t^b)^2*t^7 := by
    rw [show t^7 = t^4*t^3 by ring]
    nlinarith [mul_le_mul_of_nonneg_left hL2 (by positivity:(0:ℝ) ≤ 8/5*t^4+1),
      mul_le_mul_of_nonneg_left idealMembershipAddBound hB,
      mul_le_mul_of_nonneg_left addBd7 (mul_nonneg hB (by positivity:(0:ℝ) ≤ t^4))]
  have h4 := mul_le_mul_of_nonneg_right (h3.trans hJA) hJ0Aux
  have e:2*(t^3*(t*(2/5*L^2)*(2*J)))+L^2*J =
      (8/5*t^4+1)*L^2*J := by ring
  nlinarith [mul_self_nonneg J]
/-- 以乘L的积约束和 -/
private lemma numNonneg {t L s K e f tr:ℝ} (ht:20 ≤ t) (hL:t^12 ≤ L) (hs:0 ≤ s)
    (hK0:0 ≤ K) (hK:K ≤ t^7) (he:e ≤ L*(4/t^3+1/t^5)) (hf:f ≤ L/t^6)
    (htrAux:tr ≤ 3):s*(e+f)+K*(2+tr) ≤ L*(4*(s/t^3)+(1+s)/t^4) := by
  have ht0Aux:0 < t := by linarith
  have hL0Aux:0 ≤ L := (by positivity:(0:ℝ) ≤ t^12).trans hL
  have hu0:0 ≤ 1/t := by positivity
  have hu:1/t ≤ 1/20 := one_div_le_one_div_of_le (by norm_num) ht
  have h1:1/t^5+1/t^6 ≤ 1/t^4 := by
    simp only [← one_div_pow]
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith:1/t+(1/t)^2 ≤ 1)
      (pow_nonneg hu0 4)]
  have h2:5*t^7 ≤ L/t^4 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show t^12 = t*t^11 by ring, pow_nonneg ht0Aux.le 11]
  have hAnalyticAtEqFunProp:K*(2+tr) ≤ 5*t^7 := by nlinarith
  calc s*(e+f)+K*(2+tr) ≤ s*(L*(4/t^3+1/t^5)+L/t^6)+5*t^7 :=
        (add_le_add) (mul_le_mul_of_nonneg_left (add_le_add he hf) hs) hAnalyticAtEqFunProp
    _ = 4*(s/t^3)*L+s*L*(1/t^5+1/t^6)+5*t^7 := by ring
    _ ≤ 4*(s/t^3)*L+s*L*(1/t^4)+L/t^4 :=
        (add_le_add) (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (mul_nonneg hs hL0Aux))) h2
    _ = L*(4*(s/t^3)+(1+s)/t^4) := by ring
set_option maxRecDepth 4096 in
/-- 选取y满足A.IsFinGenerated -/
theorem hcardNonneg2:SmAck := by
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, htrAux, hCardEqBy⟩ := castNonneg3 S b C J t hN hB
  have subIff_4:(n:ℝ)+1 ≤ t := by linarith [hB.hPowBd14.2.1, (Nat.cast_nonneg n:(0:ℝ) ≤ n)]
  have hLog12:20 ≤ t := by linarith [hB.hPowBd14.2.1, (Nat.cast_nonneg n:(0:ℝ) ≤ n)]
  have ht1Aux:1 ≤ t := by linarith
  have hPowEqPowLePowRight_55 {k l:ℕ} (h:k ≤ l):t^k ≤ t^l := pow_le_pow_right₀ ht1Aux h
  have hJpow:t^(10*(b+30)) ≤ J := hB.hPowLeJ_3
  have hb20:20 ≤ b := hB.hBBd2
  have hJBd4:400 ≤ J := by nlinarith [(hPowEqPowLePowRight_55 (by omega:2 ≤ 10*(b+30))).trans hJpow]
  have hJ0Aux:0 < J := by linarith
  have ha0:0 ≤ ∑ x, (a x:ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hK:(Fintype.card (σ × Fin n):ℝ) ≤ t^7 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  set L:ℝ := (S.lam:ℝ) with hLdef
  have hL1Aux:t^b ≤ L := by rw [hLdef, hN.lam]; exact Nat.le_ceil _
  have hL2:L ≤ t^b+1 := by
    rw [hLdef, hN.lam]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hr (x): ⌈(a x:ℝ)*S.hEvenA⌉₊ + 1 ≤ ⌈t^3*(S.hEvenA:ℝ)⌉₊ + 1 := by
    have hax:(a x:ℝ) ≤ t^3 :=
      (Finset.single_le_sum (fun y _ => (a y).2) (Finset.mem_univ x)).trans ha
    gcongr
  have hKr := powBd1308 hLog12 hK hN.hEvenA
  have isLt6:Fintype.card (σ × Fin n)*(⌈t^3*(S.hEvenA:ℝ)⌉₊ + 1) ≤ S.dimCond := by
    rw [hN.dimCond]; exact Nat.le_floor (hKr.trans (powBd1625 ht1Aux hJpow))
  have hBy26:(S.dimCond:ℝ)^2 ≤ J := powLeJ5 hJ0Aux.le S.hOneLeDim
    (by rw [hN.dimCond]; exact Nat.floor_le (Real.rpow_nonneg hJ0Aux.le _))
  obtain ⟨hTol_4, hTol_3⟩ := powBd1493 (J := J) (by linarith)
  have hπ':max π 0 ≤ J^(-1/2:ℝ) := max_le hπ (Real.rpow_nonneg hJ0Aux.le _)
  have hq0Aux:0 ≤ S.real26+max π 0+J^(-1/3:ℝ) := by
    linarith [hN.real26.1, le_max_right π 0, Real.rpow_nonneg hJ0Aux.le (-1/3:ℝ)]
  have hq1Aux:S.real26+max π 0+J^(-1/3:ℝ) ≤ 2*J^(-1/3:ℝ) :=
      by linarith [hN.real26.2]
  obtain ⟨y, onePtD, hCard16, hD, hunit4⟩ := hcardErr S Z z (max π 0)
    (J^(-1/3:ℝ)) a _
    (fun α => ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩) hr isLt6 (by linarith)
  have hsq:3 ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hbound:cardAck S z a ≤
      (1+3 / √t) * ∑ α, eNNRealLeMetric n S.κ (fun j => a (α, j))*z α+L^2*J/t^13 := by
    rw [logScaleE, hN.logScale, add_assoc]
    gcongr
    exact powBd1463 hLog12 ((hPowEqPowLePowRight_55 hb20).trans hL1Aux) hJ0Aux.le hN.logAck.2 ha0 ha
      (Nat.cast_nonneg _) hK hN.rootAck hBy26
  have hM: ∑ α, eNNRealLeMetric n S.κ (fun j => a (α, j))*z α ≤
      t^3*(t*(2/5*L^2)*(2*J)) := by
    rw [sum832]
    calc _ ≤ ∑ x:σ × Fin n, (a x:ℝ)*(t*(2/5*L^2)*(2*J)) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (a x).2
          have hj:((x.2:ℕ):ℝ)+1 ≤ t := by
            have:((x.2:ℕ):ℝ)+1 ≤ n := by exact_mod_cast x.2.isLt
            linarith
          have hzx := hN.sizes _ (hz x.1).1
          exact mul_le_mul (mul_le_mul hj (hN.toFunToLex.2.1.trans hN.toFunToLex.2.2.2) S.hValueNonneg_3
            (by linarith)) hzx.2 ((sq_nonneg t).trans hzx.1) (by positivity)
      _ ≤ t^3*(t*(2/5*L^2)*(2*J)) := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hbound':cardAck S z a ≤ J^3/2 := by
    have hLbAux:L ≤ 2*t^b := by linarith [one_le_pow₀ (n := b) ht1Aux]
    have hJb:(t^b)^2*t^7 ≤ J := by
      rw [← pow_mul, ← pow_add]; exact (hPowEqPowLePowRight_55 (by omega)).trans hJpow
    exact hbound.trans (padicLePow hLog12 (by positivity) ((div_le_one (by linarith)).2 hsq) hM
      (by positivity) hLbAux hJb hJBd4)
  refine ⟨y, onePtD, hCard16.mono (Nat.le_floor hKr), ⟨onePtD, hCard16.mono isLt6, ?_⟩,
    hD.trans hbound, expBd54 S Z _ y _ _ _ _ _ _ hunit4 ?_ le_rfl ?_⟩
  · rw [hN.ackCondition]; linarith [pow_pos hJ0Aux 3]
  · have hPow964:J^(-7/8:ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    rw [← Finset.sum_div]
    exact numNonneg hLog12 ((hPowEqPowLePowRight_55 (by omega)).trans hL1Aux) ha0 (Nat.cast_nonneg _) hK hN.logScale2
      (hCardEqBy _ hq0Aux hq1Aux)
      (htrAux.trans (by linarith [hPow964]))
  · rw [hN.η, div_eq_mul_inv, inv_pow, inv_inv]
    nlinarith [pow_pos hJ0Aux 2]
end ExpBd.SADifferentiable
end
end

/- P.M81101 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.SADifferentiable
open APF APF.Ultralimits RMA
/-- 验证剩余界的SmExp6 -/
def DistM:Prop :=
  SmExp6 ∧ SmExp9 ∧ SmMat23 ∧ ScalarDist ∧ SmPrimes7 ∧
      PrimesSm2 ∧ ExtIff ∧ SmSizes4 ∧ SmSizes3 ∧
      ExpBd10 ∧
  SmSm2 ∧ SmSm3 ∧ LocEquiv2 ∧ SgLoc3 ∧ SmPrimesSm ∧ Dist7 ∧
      Dist8 ∧ PrimesMod ∧ SmSm4 ∧ MCond ∧
  Sm76 ∧ SmRange2 ∧ SmExp8 ∧ SmExp14 ∧
      Sm64 ∧ Sm63 ∧ SmM5 ∧ SmM6 ∧
      Sm72 ∧ PrimesRes2 ∧ SmM7 ∧ SgMonomial2 ∧ SuppMonomial7
/-- 构造SmExp6所需见证 -/
theorem leRflPrimes:DistM :=
  ⟨oneLePos, leRfl26, leCast, hyPrimes, hENonneg,
    matLam, sqMaxLe, hZNonnegSpec, hcardErr,
    lamZMod, expBd54, liftDistBd, eHE, expBd76, sm33,
    distH2, distH4, leRfl16, hyHyPrimes, mCond,
    smCond39, dsimpLam, hunitPrimes2, hunitPrimes,
    smCond40, smCond41, smMH, smM3,
    smCond42, distLeMul56, smM2, expBd78, smulLeOfEq2⟩
/-- 要求SmAck2∧SmAck -/
def ExpBd35:Prop :=
  SmAck2 ∧ SmAck
/-- 剩余界中有SmAck2∧SmAck -/
theorem expBd84:ExpBd35 :=
  ⟨hcardBd, hcardNonneg2⟩
end ExpBd.SADifferentiable
end
end

/- P.M93939 -/
section
noncomputable section
namespace ExpBd.TranslationMass
open APF APF.Ultralimits RMA ExpBd.SADifferentiable
variable {A:AGG} {σ:Type} [Fintype σ] [DecidableEq σ]
/-- SmEquiv含curToF及dExtIff -/
structure SmEquiv (Z:σ → sm63) (α γ:σ) (y:A.M.F) (ρ k:ℕ) (N:Fin k → ℤ) (H:ℕ)
    (π':ℝ) where
  translation:Fin k → sgEquiv
  hTranslationEqOne: ∀ v, N v = 0 → translation v = 1
  curToF: ∀ v, ExpBdH (sm91 (translation v) Z) (sm131 Z α γ 1 (N v)) π'
  dExtIff:AGG.SuppDeg A k
  hEq27: ∀ v, dExtIff.exIsFac v = PrimesMass.exMvIdeal (N v)
  hTranslationE: ∀ v, dExtIff.z v = translation v • y
  arrIdentityIdentity: ∀ v, dExtIff.R v = ρ
  diteEqLeftConstEq:dExtIff.H = H
  injective:Function.Injective N
  abs_le: ∀ v, |N v| ≤ H
namespace SmEquiv
variable {Z:σ → sm63} {α γ:σ} {y:A.M.F} {ρ k H:ℕ} {N:Fin k → ℤ} {π':ℝ}
variable (F:SmEquiv Z α γ y ρ k N H π')
/-- 通过rHBd构造sr68 -/
def sr68 (s:ℤ × ℤ):A.M.F := F.dExtIff.rHBd (atTopElim s)
/-- 要求剩余界中积互素 -/
def NatAbsMin (_F:SmEquiv Z α γ y ρ k N H π') (s:ℤ × ℤ):Prop :=
  IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v*s.2
/-- 用和定义rootLog -/
def rootLog (_F:SmEquiv Z α γ y ρ k N H π') {d:ArakDeg A} {n:ℕ} (S:PrLog d n) :
    ℝ :=
  k*d.D y+S.rootAck*(k*ρ:ℝ)^2*Real.log (2*H*(k*ρ))
end SmEquiv
omit [Fintype σ] in
/-- 逐点得sm131 Z α γ 1 0=Z -/
private lemma smEqZ8 (Z:σ → sm63) (α γ:σ):sm131 Z α γ 1 0 = Z := by
  funext β ω
  by_cases h:β = α
  · subst h
    simp [sm131]
  · simp [sm131, Function.update_of_ne h]
/-- 要求剩余界中SmEquiv非空 -/
def SmInj2:Prop :=
  ∀ {A:AGG} {σ:Type} [Fintype σ] [DecidableEq σ] (Z:σ → sm63) (z:σ → ℝ) (α γ:σ)
      (y:A.M.F) (ρ k H:ℕ)
    (N:Fin k → ℤ) (π:ℝ),
    LocMes4 Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.IsFinGenerated y →
        BinFm.IntStep y ρ →
    Nonempty (SmEquiv Z α γ y ρ k N H (2*π+2*H*Real.exp (z γ-z α)))
/-- 反证证SmEquiv非空 -/
theorem keyEquiv2:SmInj2 := by
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle _ hfin hint
  classical
  have key: ∀ v, ∃ g:sgEquiv, (N v = 0 → g = 1) ∧
      ExpBdH (sm91 g Z) (sm131 Z α γ 1 (N v)) (2*π+2*H*Real.exp (z γ-z
          α)) := by
    intro v
    obtain ⟨g, hg⟩ := hZAddBd Z _ z π _ hC
        (keySingletonIff Z z π hC α γ hαγ (N v))
    have eval81: |(N v:ℝ)| ≤ H := by exact_mod_cast hle v
    have hoff:ExpBdH (sm91 g Z) (sm131 Z α γ 1 (N v)) (2*π+2*H*Real.exp (z γ
        - z α)) :=
      le_trans hg (by nlinarith [mul_le_mul_of_nonneg_right eval81 (Real.exp_pos (z γ-z α)).le])
    by_cases h:N v = 0
    · refine ⟨1, fun _ => rfl, ?_⟩
      rw [h, smEqZ8]
      change eventProb (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
      simpa [eventProb] using le_trans MeasureTheory.measureReal_nonneg hoff
    · exact ⟨g, fun h' => absurd h' h, hoff⟩
  choose g hg1 hg using key
  let E:AGG.SuppDeg A k :=
    { g := fun v => matZ ℚ (PrimesMass.exMvIdeal (N v))
      det := fun v => by simp [matZ, Matrix.det_fin_two]
      pairwise_point_ne := fun v w hvw e => hvw (hinj (by simpa [matZ] using e.symm))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => TransIsLtOne.mapTopBot (A := A.toGsGeo) hint (g v)
      exIsFac := fun v => PrimesMass.exMvIdeal (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.valStrictBd (g v)
      H := H
      bound := fun v => by
        unfold maxAbs
        refine Finset.sup_le fun p _ => ?_
        have h1 := abs_le.1 (hle v)
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [PrimesMass.exMvIdeal] <;> omega }
  exact ⟨⟨g, hg1, hg, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, hinj, hle⟩⟩
/-- 要求F.dExtIff.saMvP (atTopElim s) -/
def Sm77:Prop :=
  ∀ {A:AGG} {σ:Type} [Fintype σ] [DecidableEq σ] {Z:σ → sm63} {α γ:σ} {y:A.M.F}
      {ρ k H:ℕ}
    {N:Fin k → ℤ} {π':ℝ} (F:SmEquiv Z α γ y ρ k N H π') (s:ℤ × ℤ), F.NatAbsMin s →
        F.dExtIff.saMvP (atTopElim s)
/-- 推出F.dExtIff.saMvP (atTopElim s) -/
theorem smCond14:Sm77 := by
  rintro A σ _ _ Z α γ y ρ k H N π' F s ⟨-, h2, hN⟩
  refine ⟨fun e => h2 (by simpa [atTopElim] using congrArg Prod.snd e), fun v => ?_⟩
  have hg:F.dExtIff.g v = matZ ℚ (PrimesMass.exMvIdeal (N v)) := by
    rw [F.dExtIff.cast v, F.hEq27 v]
  change F.dExtIff.degNeEval v ((s.1:ℚ), (s.2:ℚ)) ≠ 0
  rw [PrimesMass.mul160 F.dExtIff.toData hg s.1 s.2]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))
end ExpBd.TranslationMass
end
end

/- P.M94647 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.TranslationMass
open APF APF.Ultralimits RMA ExpBd.SADifferentiable
/-- 逐项，将eNNRealLeMetric化为积 -/
private theorem range191 (n:ℕ) (κ:ℝ) (a:Fin n → ℝ≥0) :
    eNNRealLeMetric n κ a = κ * ∑ l ∈ Finset.range n, (subMemL a l:ℝ) := by
  simp only [Ultralimits.eNNRealLeMetric, Ultralimits.subMemL, NNReal.coe_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have:(Finset.range n).filter (· ≤ (j:ℕ)) = Finset.range ((j:ℕ)+1) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp only [apply_ite NNReal.toReal, NNReal.coe_zero, mul_ite, mul_zero, ← Finset.sum_filter,
    this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring
/-- 要求剩余界中差的上下界 -/
def ExpBd29:Prop :=
  ∀ (n:ℕ) (κ:ℝ) (a a':Fin n → ℝ≥0), 0 ≤ κ → SubMem a a' →
    0 ≤ eNNRealLeMetric n κ a-eNNRealLeMetric n κ a' ∧ eNNRealLeMetric n κ a-eNNRealLeMetric n κ a' ≤ n*κ
/-- 逐项比较证差的上下界 -/
theorem rangeMulSub:ExpBd29 := by
  intro n κ a a' hκ hi
  simp only [range191]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg fun l _ ↦ sub_nonneg.2 (mod_cast (hi l).1)), ?_⟩
  calc κ * ∑ l ∈ Finset.range n, ((subMemL a l:ℝ)-subMemL a' l)
      ≤ κ * ∑ _l ∈ Finset.range n, (1:ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
          sub_le_iff_le_add'.2 (mod_cast (hi l).2.1)) hκ
    _ = n*κ := by simp [mul_comm]
/-- A.IsFinGenerated对和的封闭性 -/
def SmSr7:Prop :=
  ∀ {A:AGG} {σ:Type} [Fintype σ] [DecidableEq σ] {Z:σ → sm63} {α γ:σ} {y:A.M.F}
      {ρ k H:ℕ}
    {N:Fin k → ℤ} {π':ℝ} (F:SmEquiv Z α γ y ρ k N H π') {d:ArakDeg A} {n:ℕ}
        (S:PrLog d n) (s:ℤ × ℤ),
    A.IsFinGenerated y → F.NatAbsMin s → A.IsFinGenerated (F.sr68 s) ∧ BinFm.IntStep (F.sr68 s) (k*ρ) ∧
        (F.sr68 s).mom1 = k*y.mom1 ∧
      d.D (F.sr68 s) ≤ F.rootLog S+(k*ρ:ℝ)^2*ht s
/-- A.IsFinGenerated对和的封闭性 -/
theorem smMonomial:SmSr7 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have hoff := smCond14 F s hs
  have hR:F.dExtIff.sumR = k*ρ := by simp [BinFm.Data.sumR, F.arrIdentityIdentity]
  have hz: ∀ v, F.dExtIff.z v = A.actFil (F.translation v) y := F.hTranslationE
  refine ⟨AGG.imSubset F.dExtIff.toData F.dExtIff.fin (atTopElim s), hR ▸ IsCoprimeInt.oneInfty F.dExtIff hoff,
    ?_, ?_⟩
  · simp [SmEquiv.sr68, IsCoprimeInt.sum3 F.dExtIff hoff, hz, GsGeo.sgMatEq]
  · have h := S.rkRkPos2.clsA F.dExtIff s hs.1 hoff
    simp only [hz, d.actAbsEq _ hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hR, F.diteEqLeftConstEq] at h
    simp only [SmEquiv.sr68, SmEquiv.rootLog]
    push_cast at h ⊢
    linarith
/-- 用秩计算半径平方 -/
private theorem srEqRange {A:AGG} {σ:Type} [DecidableEq σ] {Z:σ → sm63} {α γ :
    σ}
    {y:A.M.F} {ρ k H:ℕ} {N:Fin k → ℤ} {π':ℝ} (F:SmEquiv Z α γ y ρ k N H π')
    (s:ℤ × ℤ) (hs:F.dExtIff.saMvP (atTopElim s)) :
    radius (F.sr68 s).negShift^2 =
      2 * ∑ e ∈ Finset.range (2*F.dExtIff.sumR), FMS.rank (F.dExtIff.sections (e+1)) -
        (2*F.dExtIff.sumR+1) * ∑ v, (F.dExtIff.z v).mom1-F.dExtIff.sumR*(F.dExtIff.sumR+1)*A.M.mass -
        (∑ v, (F.dExtIff.z v).mom1)^2 := by
  have hlg := BinFm.Data.rangeEqSum F.dExtIff.toData hs.1
  have spanUniv_33 := BinFm.Data.sum3 F.dExtIff.toData hs.1
  rw [BinFm.Data.stepVarEq F.dExtIff.toData hs] at hlg spanUniv_33
  have hm:totalRank (A.M.Sub Unit) = 1 := A.mass
  rw [L2F.pow3 hm, SmEquiv.sr68, spanUniv_33]
  linarith
/-- 将radius化为半径 -/
def SmSr6:Prop :=
  ∀ {A:AGG} {σ:Type} [Fintype σ] [DecidableEq σ] {Z:σ → sm63} {α γ:σ} {y:A.M.F}
      {ρ k H:ℕ}
    {N:Fin k → ℤ} {π':ℝ} (F:SmEquiv Z α γ y ρ k N H π') (s s':ℤ × ℤ), F.NatAbsMin s →
        F.NatAbsMin s' → radius (F.sr68 s).negShift = radius (F.sr68 s').negShift
/-- 比较radius第1个输入 -/
theorem hsSr:SmSr6 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have h₀:0 ≤ radius (F.sr68 s).negShift := dist_nonneg
  have h₀':0 ≤ radius (F.sr68 s').negShift := dist_nonneg
  rw [← pow_left_inj₀ h₀ h₀' two_ne_zero, srEqRange F s (smCond14 F s hs),
    srEqRange F s' (smCond14 F s' hs')]
end ExpBd.TranslationMass
end
end

/- P.M75062 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.TranslationMass
open APF APF.Ultralimits RMA ExpBd.SADifferentiable
/-- 在剩余界中要求存在τ₀ -/
def SmPrimes6:Prop :=
  ∀ {A:AGG} {σ:Type} [Fintype σ] [DecidableEq σ] {Z:σ → sm63} {α γ:σ} {y:A.M.F}
      {ρ k H:ℕ}
    {N:Fin k → ℤ} {π':ℝ} (F:SmEquiv Z α γ y ρ k N H π') {d:ArakDeg A} {n:ℕ}
        (S:PrLog d n),
    A.IsFinGenerated y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀:Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t:Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ*Real.log (ℓ:ℕ) ≤ F.rootLog S) ∧
      ∀ (ℓ:Nat.Primes) (u:ℕ), 0 < u →
        let m:ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).isUnitIffEval (m • (k:ℝ≥0)⁻¹ • F.sr68 (0, 1)))
            ((A.pl ℓ).isUnitIffEval (m • (k:ℝ≥0)⁻¹ • F.sr68 ((u:ℤ), 1))) ≤
          2*m + √(m^2*(8*(radius (F.sr68 (0, 1)).negShift/k)+4)+4*m*(ρ+1)*τ₀ ℓ/k)
/-- 以平方根项估计距离 -/
private theorem distLePow59 {L:Type} [CRL L] (v:GeoPlace L) (x₀ x₁ z:L2F L)
    (m:ℝ≥0) (X c:ℝ) (hVal3:radius x₀.negShift = X) (hX₁:radius x₁.negShift = X) (hz:dist z x₀ ≤ 2)
    (hb:(m:ℝ)*(X^2-2*X)-c ≤ v.b x₁ (v.isUnitIffEval (m • z))) :
    dist (v.isUnitIffEval (m • x₀)) (v.isUnitIffEval (m • x₁)) ≤ 2*m + √(m^2*(8*X+4)+2*m*c) := by
  have hX:0 ≤ X := hVal3 ▸ valNN _
  have hm:(0:ℝ) ≤ m := m.2
  have opTgt:dist (v.isUnitIffEval (m • x₀)) (v.isUnitIffEval (m • z)) ≤ 2*m := by
    refine (v.intgIdL _ _).1.trans ?_
    rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE]
    have h:dist x₀.negShift z.negShift ≤ 2 :=
      (L2F.distBd2 v.totalRank_eq_one x₀ z).trans ((dist_comm x₀ z).le.trans hz)
    nlinarith
  have e₀:dist (v.isUnitIffEval (m • x₀)) L2Pt.o = m*X := by
    rw [v.dist5, L2F.eqNeSimpEq, RMA.val3, hVal3]
  have ho:dist (v.isUnitIffEval (m • z)) L2Pt.o ≤ m*(X+2) := by
    linarith [dist_triangle (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x₀)) L2Pt.o,
      dist_comm (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x₀))]
  have limTop := (v.matEqDist (m • x₁) (m • z)).2 _ (v.intgIdL (m • z) (m • z)).2.1
  have bs:v.b (m • x₁) (v.isUnitIffEval (m • z)) = m*v.b x₁ (v.isUnitIffEval (m • z)) := by
    simpa [L2F.natAbsEqX] using v.natAbsEqMul m 0 x₁ (v.isUnitIffEval (m • z))
  rw [bs, L2F.eqNeSimpEq, RMA.val3, hX₁] at limTop
  have sq:dist (v.isUnitIffEval (m • z)) L2Pt.o^2 ≤ (m*(X+2))^2 :=
    pow_le_pow_left₀ dist_nonneg ho 2
  have key:dist (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x₁)) ≤ √(m^2*(8*X+4)+2*m*c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb hm]
  linarith [dist_triangle (v.isUnitIffEval (m • x₀)) (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x₁))]
/-- 选取函数τ₀控制0 -/
theorem kposAdm:SmPrimes6 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos:(0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have adm: ∀ u:ℤ, 0 ≤ u → F.NatAbsMin (u, 1) := fun u hu =>
    ⟨isCoprime_one_right, one_ne_zero, fun v h => by have := hN v; rw [mul_one] at h; omega⟩
  have hAdmE := smCond14 F (0, 1) (adm 0 le_rfl)
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.rkRkPos2.stepBd2 F.dExtIff (by simpa [atTopElim] using hAdmE)
  have hCardLeR:F.dExtIff.sumR = k*ρ := by simp [BinFm.Data.sumR, F.arrIdentityIdentity]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD: ∀ v, d.D (F.dExtIff.z v) = d.D y := fun v => by
      rw [F.hTranslationE]; exact d.actAbsEq _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCardLeR,
      F.diteEqLeftConstEq, SmEquiv.rootLog]
    push_cast
    ring
  dsimp only
  obtain ⟨hStepSubDistinct, rev3, -, -⟩ := smMonomial F S (0, 1) hy (adm 0 le_rfl)
  obtain ⟨z, sr8, -, totalDegreeEqElim, isIntA⟩ := TransIsLtOne.exAlgRange d hStepSubDistinct ((k:ℝ≥0)⁻¹)
  have hSuppMonomialEqBy:BinFm.IntStep z (ρ+1) := by
    have e:((((k:ℝ≥0)⁻¹:ℝ≥0):ℝ)*((k*ρ:ℕ):ℝ)) = ρ := by
      push_cast; field_simp
    have h := isIntA _ rev3
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u:ℤ) ℓ z (ρ+1) (by exact_mod_cast hu.ne')
    (by simpa [atTopElim] using smCond14 F _ (adm u u.cast_nonneg)) sr8 hSuppMonomialEqBy
  have addBd2 := BinFm.addBd2 A.mass F.dExtIff.toData hk 1 (by simp) (by simpa [atTopElim] using hAdmE) k (by simp)
    (by positivity) z (ρ+1) hSuppMonomialEqBy
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
    neg_zero, NNReal.coe_natCast] at addBd2
  have short := L2F.distBd2 (A.pl ℓ).totalRank_eq_one z ((k:ℝ≥0)⁻¹ • F.sr68 (0, 1))
  rw [L2F.eqNeSimpEq] at short
  have e₀:F.sr68 (0, 1) = F.dExtIff.rHBd (0, 1) := by
    simp only [SmEquiv.sr68, atTopElim, Int.cast_zero, Int.cast_one]
  have e₁:F.sr68 ((u:ℤ), 1) = F.dExtIff.rHBd (((u:ℤ):ℚ), 1) := by
    simp only [SmEquiv.sr68, atTopElim, Int.cast_one]
  rw [← e₀] at addBd2
  set X := radius (F.sr68 (0, 1)).negShift with hX
  have hVal3:0 ≤ X := valNN _
  clear_value X
  have hQ:X^2/k-2*X ≤
      (F.dExtIff.h A.mass).matUnder 1 z (ρ+1)-z.mom1 * ∑ v, (F.dExtIff.z v).mom1 := by
    nlinarith [addBd2, mul_le_mul_of_nonneg_right (short.trans totalDegreeEqElim) hVal3]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m:ℝ≥0 := ((padicValInt (ℓ:ℕ) ((u:ℕ):ℤ):ℕ):ℝ≥0) with hm
  have mm:(m:ℝ) = ((padicValInt (ℓ:ℕ) ((u:ℕ):ℤ):ℕ):ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb:(m:ℝ)*((X/k)^2-2*(X/k))-2*((ρ:ℝ)+1)*τ₀ ℓ/k ≤
      (A.pl ℓ).b ((k:ℝ≥0)⁻¹ • F.sr68 ((u:ℤ), 1)) ((A.pl ℓ).isUnitIffEval (m • z)) := by
    have h := (A.pl ℓ).natAbsEqMul (k:ℝ≥0)⁻¹ 0 (F.sr68 ((u:ℤ), 1)) ((A.pl ℓ).isUnitIffEval (m • z))
    rw [L2F.natAbsEqX, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e₁]
    rw [← mm] at G
    have hG := (sub_le_sub_right (mul_le_mul_of_nonneg_left hQ m.coe_nonneg)
      (2*((ρ:ℝ)+1)*τ₀ ℓ)).trans G
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le))
    field_simp
  have hZMod21:radius ((k:ℝ≥0)⁻¹ • F.sr68 (0, 1)).negShift = X/k := by
    rw [L2F.eqNeSimpEq, RMA.val3, ← hX, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX₁:radius ((k:ℝ≥0)⁻¹ • F.sr68 ((u:ℤ), 1)).negShift = X/k := by
    rw [L2F.eqNeSimpEq, RMA.val3,
      hsSr F _ _ (adm u u.cast_nonneg) (adm 0 le_rfl), ← hX,
      NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  refine (distLePow59 (A.pl ℓ) _ _ z m _ _ hZMod21 hX₁ totalDegreeEqElim hb).trans (le_of_eq ?_)
  congr 2
  ring
end ExpBd.TranslationMass
end
end

/- P.M70770 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.TranslationMass
open APF APF.Ultralimits RMA ExpBd.SADifferentiable
variable {A:AGG} {σ:Type} [DecidableEq σ] {Z:σ → sm63} {α γ:σ} {y:A.M.F}
  {ρ k H:ℕ} {N:Fin k → ℤ} {π':ℝ}
/-- 将求和化为k*d.D y -/
private theorem sumEqMul18 (d:ArakDeg A) (F:SmEquiv Z α γ y ρ k N H π') :
    ∑ v, d.D (F.dExtIff.z v) = k*d.D y := by
  have h v:d.D (F.dExtIff.z v) = d.D y := by
    have e := d.actAbsEq (F.translation v)⁻¹ (F.dExtIff.fin v)
    rw [F.hTranslationE] at e ⊢
    rw [show A.toGsGeo.actFil (F.translation v)⁻¹ (F.translation v • y) = y from
      inv_smul_smul (F.translation v) y] at e
    exact e.symm
  simp [h]
/-- 将sumR值化为k*ρ -/
private theorem mul1296 (F:SmEquiv Z α γ y ρ k N H π') :
    (F.dExtIff.sumR:ℝ) = k*ρ := by
  change ((∑ v, F.dExtIff.R v:ℕ):ℝ) = _
  simp [F.arrIdentityIdentity]
/-- 用Real.exp T控制积 -/
private theorem maxLeExp7 {s:ℤ × ℤ} {T:ℝ} (hs:s.2 ≠ 0)
    (hT:ht s+Real.log (H+1) ≤ T) :
    ((H:ℝ)+1)*max |(s.1:ℝ)| |(s.2:ℝ)| ≤ Real.exp T := by
  have hpos:(0:ℝ) < (max s.1.natAbs s.2.natAbs:ℕ) := by
    exact_mod_cast lt_max_of_lt_right (Int.natAbs_pos.2 hs)
  calc ((H:ℝ)+1)*max |(s.1:ℝ)| |(s.2:ℝ)| = Real.exp (ht s+Real.log (H+1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity), ht, Real.exp_log hpos]
        push_cast [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
        ring
    _ ≤ Real.exp T := Real.exp_le_exp.2 hT
/-- 验证和满足F.NatAbsMin -/
def SmLog:Prop :=
  ∀ {A:AGG} {σ:Type} [Fintype σ] [DecidableEq σ] {Z:σ → sm63} {α γ:σ} {y:A.M.F}
      {ρ k H:ℕ}
    {N:Fin k → ℤ} {π':ℝ} (F:SmEquiv Z α γ y ρ k N H π') {d:ArakDeg A} {n:ℕ}
        (S:PrLog d n) (s:ℤ × ℤ) (T:ℝ),
    F.NatAbsMin s → 2*H < S.natural17 → ht s+Real.log (H+1) ≤ T →
    S.PrimesCard2 (4*(k*ρ)*F.rootLog S/S.η+2*(k+1)*T) fun P =>
      ¬ ((P:ℕ):ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v:ZMod P)) ∧
      (∀ v, ((s.1-N v*s.2:ℤ):ZMod P) ≠ 0) ∧
      dist (A.reduceFil P (F.sr68 s))
          (evalE7 (K := AlgebraicClosure (ZMod P)) P (fun v => oneCl (N v:ZMod P))
        (fun v => A.reduceFil P (F.dExtIff.z v)) (oneCl ((s.1:ZMod P)/s.2))) ≤ √(4*(k*ρ)*S.η)
/-- 验证和满足F.NatAbsMin -/
theorem elimEval:SmLog := by
  rintro A σ _ _ Z α γ y ρ k H N π' F d n S s T ⟨-, hs₂, elimNode⟩ hH hT
  obtain ⟨evalA2, evalNonnegA, hEvalEvalNonneg, completionE⟩ := S.rkRkPos2.goodReduction F.dExtIff
  have hCardLeR := mul1296 F
  have hbound := maxLeExp7 hs₂ hT
  have hExpEqBy_82: |((s.2:ℤ):ℝ)| ≤ Real.exp T := by
    nlinarith [le_max_right |(s.1:ℝ)| |(s.2:ℝ)|, abs_nonneg (s.2:ℝ)]
  have hExpEqBy_33 v: |((s.1-N v*s.2:ℤ):ℝ)| ≤ Real.exp T := by
    have hN: |((N v:ℤ):ℝ)| ≤ H := by exact_mod_cast F.abs_le v
    have h₁ := le_max_left |(s.1:ℝ)| |(s.2:ℝ)|
    have h₂ := le_max_right |(s.1:ℝ)| |(s.2:ℝ)|
    push_cast
    calc |(s.1:ℝ)-N v*s.2| ≤ |(s.1:ℝ)| + |((N v:ℤ):ℝ)| * |(s.2:ℝ)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ ((H:ℝ)+1)*max |(s.1:ℝ)| |(s.2:ℝ)| := by
          nlinarith [abs_nonneg ((N v:ℤ):ℝ), abs_nonneg (s.2:ℝ)]
      _ ≤ Real.exp T := hbound
  obtain ⟨B₁, hB₁, h₁⟩ := filterNotLt S evalA2 (2*(k*ρ)*F.rootLog S) S.η evalNonnegA
    S.hValuePos_2 fun t => (hEvalEvalNonneg t).trans_eq <| by
      rw [hCardLeR, sumEqMul18, F.diteEqLeftConstEq, SmEquiv.rootLog]
  obtain ⟨B₂, hB₂, h₂⟩ := filterPrimes4 S s.2 T hs₂ (by exact_mod_cast hExpEqBy_82)
  obtain ⟨B₃, hEncardLePow, h₃⟩ := biUnionUnion S Finset.univ (2*T) _ fun v _ =>
    filterPrimes4 S (s.1-N v*s.2) T (sub_ne_zero.2 (elimNode v)) (by exact_mod_cast hExpEqBy_33 v)
  refine ⟨B₁ ∪ B₂ ∪ B₃, ?_, fun P hP hB => ?_⟩
  · rw [Finset.card_univ, Fintype.card_fin] at hEncardLePow
    have hcard:((B₁ ∪ B₂ ∪ B₃).card:ℝ) ≤ B₁.card+B₂.card+B₃.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    calc ((B₁ ∪ B₂ ∪ B₃).card:ℝ)
        ≤ 2*(2*(k*ρ)*F.rootLog S)/S.η+2*T+k*(2*T) := by linarith
      _ = _ := by ring
  simp only [Finset.mem_union, not_or] at hB
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := hB
  have hexc := h₁ P hP hP₁
  obtain ⟨hdvd, -⟩ := h₂ P hP hP₂
  have hunit:((s.2:ℤ):ZMod P) ≠ 0 := fun e =>
    hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  have hZModDistinct_11 v:((s.1-N v*s.2:ℤ):ZMod P) ≠ 0 := fun e =>
    (h₃ P hP hP₃ v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  have hinj:Function.Injective fun v => (N v:ZMod P) := by
    intro v w e
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (N v) (N w) P).1 e
    have hPow31 := (S.hLogBd17 P hP).1
    obtain ⟨a₁, a₂⟩ := abs_le.1 (F.abs_le v)
    obtain ⟨b₁, b₂⟩ := abs_le.1 (F.abs_le w)
    exact F.injective (Int.eq_of_sub_eq_zero
      (Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩))).symm
  have opTgt := PrimesMass.distRes F.dExtIff F.hEq27 P (b := 4*(k*ρ)*S.η)
    (fun E' hred hoff => ((completionE P E' hred).2 s hoff).trans <| by rw [hCardLeR]; gcongr) hinj hunit
    hZModDistinct_11
  exact ⟨hdvd, hinj, hZModDistinct_11, Real.le_sqrt_of_sq_le opTgt⟩
end ExpBd.TranslationMass
end
end

/- P.M34718 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.TranslationMass
open APF APF.Ultralimits RMA ExpBd.SADifferentiable
/-- 逐点传递LocU条件 -/
private theorem updateGt4 {p:ℕ} [Fact p.Prime] [NeZero p] {n:ℕ} {σ:Type} [Fintype σ]
    [DecidableEq σ] {E:σ → MSS → ZMod (p^n)} (hE:LocU fun ω α => E α ω) {α γ:σ}
    (hNeA:α ≠ γ) {b:ZMod (p^n)} (hb:IsUnit b) (c:ZMod (p^n)) :
    LocU fun ω δ => Function.update E α (fun ω => b*E α ω+c*E γ ω) δ ω := by
  convert hE.comp (ResGeo.cardEqSubtype (IdxDiscrete.poly8 α γ b c)
    (IdxDiscrete.surjPoly hNeA hb c)) using 1
  funext ω δ
  by_cases hδ:δ = α
  · subst hδ
    simp [IdxDiscrete.poly8]
  · simp [IdxDiscrete.poly8, hδ]
/-- 验证和满足SmOnePt -/
def PrNeZero83:Prop :=
  ∀ (p:ℕ) [Fact p.Prime] [NeZero p] (W:ResGeo.ResGG p) (n:ℕ) (ζ:BotCases W n) (κ κ₁:ℝ)
      (l:ℝ≥0)
    {σ:Type} [Fintype σ] [DecidableEq σ] (α γ:σ) (a:σ × Fin n → ℝ≥0) (k:ℕ) (e e₀ b:ℝ)
    (E:σ → MSS → ZMod (p^n)) (N:Fin k → ℤ) (s₁ s₂:ℤ) (u:Fin k → W.M.F) (x:W.M.F),
    SmOnePt ζ κ κ₁ l → Ar5 ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → LocU (fun ω α => E α ω) →
    Function.Injective (fun v => (N v:ZMod p)) → ¬ (p:ℤ) ∣ s₂ →
    (∀ v, dist (u v)
        (ζ (Function.update E α fun ω => E α ω+(N v:ZMod (p^n))*E γ ω) a) ≤ e₀) →
    dist x (evalE7 (K := AlgebraicClosure (ZMod p)) p (fun v => oneCl (N v:ZMod p)) u
        (oneCl ((s₁:ZMod p)/s₂))) ≤ b →
    let EsA := Function.update E α fun ω => (s₂:ZMod (p^n))*E α ω+(s₁:ZMod (p^n))*E γ ω
    let r := radius (ζ E a)
    let δ := k*e₀+b
    let μ := eNNRealLeMetric n κ (fun j => a (α, j))-eNNRealLeMetric n κ (fun j => a (γ, j))+e
    k*r^2-μ-δ*r ≤ cPair x (ζ EsA a) ∧ dist ((k:ℝ≥0)⁻¹ • x) (ζ EsA a) ≤ δ/k + √(2*μ/k) ∧
      radius x ≤ k*r+δ
/-- 验证和满足SmOnePt -/
theorem dsimpMod2:PrNeZero83 := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn hNeA hk hE hN hs₂ hu hx
  dsimp only
  have hZModDistinct_10:((s₂:ℤ):ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hunit:IsUnit ((s₂:ℤ):ZMod (p^n)) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => (N v:ZMod (p^n))) (s₂:ZMod (p^n)) (s₁:ZMod (p^n))
    ((s₁:ZMod p)/s₂) hE (by simpa only [PrimesMass.zMod37 hn] using hN) hunit
    (by rw [PrimesMass.zMod37 hn, PrimesMass.zMod37 hn, div_mul_cancel₀ _ hZModDistinct_10])
  simp only [PrimesMass.zMod37 hn] at bound
  have hSizeNonneg: ∀ v, LocU fun ω δ =>
      Function.update E α (fun ω => E α ω+(N v:ZMod (p^n))*E γ ω) δ ω := fun v => by
    simpa only [one_mul] using updateGt4 hE hNeA isUnit_one (N v:ZMod (p^n))
  have sqrtLog_7 := PrimesMass.sqEqNonnegEq2 hζ (updateGt4 hE hNeA hunit (s₁:ZMod (p^n))) hE a
  set z:Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω+(N v:ZMod (p^n))*E γ ω) a
  set s := oneCl ((s₁:ZMod p)/(s₂:ZMod p))
  set h := evalE7 (K := AlgebraicClosure (ZMod p)) p (fun v => oneCl (N v:ZMod p)) z s
  have hinj:Function.Injective fun v => oneCl (N v:ZMod p) :=
    PrimesMass.injGtMod.comp hN
  have hMulEqBd:radius h ≤ k*radius (ζ E a) := (distBd22 p hinj z z s).2.trans_eq <| by
    simp [z, PrimesMass.sqEqNonnegEq2 hζ (hSizeNonneg _) hE a]
  have hsum: ∑ v, dist (u v) (z v) ≤ k*e₀ :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  have valuationAlgebraMap_5:dist x h ≤ k*e₀+b := by
    linarith [(distBd22 p hinj u z s).1,
      dist_triangle x (evalE7 (K := AlgebraicClosure (ZMod p)) p (fun v => oneCl (N v:ZMod p)) u s) h]
  have hip:k*radius (ζ E a)^2-(eNNRealLeMetric n κ (fun j => a (α, j))-eNNRealLeMetric n κ (fun j => a (γ, j))+e)
      ≤ cPair h (ζ (Function.update E α fun ω =>
        (s₂:ZMod (p^n))*E α ω+(s₁:ZMod (p^n))*E γ ω) a) := by
    linarith
  have hPolyMem := PrimesMass.powLeMat10 hk hMulEqBd sqrtLog_7 hip valuationAlgebraMap_5
  refine ⟨hPolyMem.1, hPolyMem.2, ?_⟩
  have hx₀:radius x = dist x 0 := rfl
  have hh₀:radius h = dist h 0 := rfl
  linarith [dist_triangle x h 0]
end ExpBd.TranslationMass
end
end

/- P.M56624 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.TranslationMass
open APF APF.Ultralimits RMA ExpBd.SADifferentiable
/-- 要求剩余界中k对和的封闭性 -/
def Loc4:Prop :=
  ∀ {A:AGG} {σ:Type} [Fintype σ] [DecidableEq σ] {Z:σ → sm63} {α γ:σ} {y:A.M.F}
      {ρ k H:ℕ}
    {N:Fin k → ℤ} {π':ℝ} (F:SmEquiv Z α γ y ρ k N H π') {d:ArakDeg A} {n:ℕ}
        (S:PrLog d n) (s:ℤ × ℤ) (a:σ × Fin n → ℝ≥0) (e p m T:ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.IsFinGenerated y → ExpBd2 S Z a y e p m →
    SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2*k+8 ≤ S.natural17 ∧
        2*H < S.natural17 → F.NatAbsMin s →
    ht s+Real.log (H+1) ≤ T →
    let δ := k*e + √(4*(k*ρ)*S.η)
    let μ := eNNRealLeMetric n S.κ (fun j => a (α, j))-eNNRealLeMetric n S.κ (fun j => a (γ, j))+S.srScale2 k
        (∑ x, (a x:ℝ))
    let m' := m+4*(k*ρ)*F.rootLog S/S.η+2*(k+1)*T
    ExpBd2 S (sm131 Z α γ s.2 s.1) a ((k:ℝ≥0)⁻¹ • F.sr68 s) (δ/k + √(2*μ /
        k))
        (p-π') m' ∧
      ∀ m'', AddIsOpenIsOpenAnalytic S Z (p-π') m'' → m'+m'' < S.idealNeZero.card →
        k*extIffA S a 0^2-μ-δ*extIffA S a 0 ≤ radius (F.sr68 s).negShift*extIffA S a 0 ∧
            radius (F.sr68 s).negShift ≤ k*extIffA S a 0+δ
/-- 改写证b为单位 -/
private theorem isUnitVec2 (P:Nat.Primes) (n:ℕ) {b:ℤ}
    (h: ¬ ((P:ℕ):ℤ) ∣ b):IsUnit (b:ZMod ((P:ℕ)^n)) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, Nat.cast_pow]
  exact ((Nat.prime_iff_prime_int.mp P.2).coprime_iff_not_dvd.2 h).pow_left
/-- 由dsimpMod2推得algClosZMod4 -/
private theorem algClosZMod4 {A:AGG} {σ:Type} [Fintype σ] [DecidableEq σ]
    {Z:σ → sm63} {α γ:σ} {y:A.M.F} {ρ k H:ℕ} {N:Fin k → ℤ} {π':ℝ}
    (F:SmEquiv Z α γ y ρ k N H π') {d:ArakDeg A} {n:ℕ} (S:PrLog d n) (s:ℤ × ℤ)
    (a:σ × Fin n → ℝ≥0) (e p:ℝ) {P:Nat.Primes} (hP:P ∈ S.idealNeZero) (hn:0 < n) (hαγ:α ≠ γ)
    (hk:0 < k) (hAddLePmin:2*k+8 ≤ S.natural17)
    (hint:SubMem (fun j => a (α, j)) (fun j => a (γ, j)))
    (subgroupEquiv_26: ∀ (g:sgEquiv) E, ZMod2 ((P:ℕ)^n) (sm91 g Z) E p →
      dist (A.reduceFil P (g • y)) (S.matNeZero P E a) ≤ e)
    (hnd: ¬ ((P:ℕ):ℤ) ∣ s.2) (hinj:Function.Injective fun v => (N v:ZMod P))
    (hred:dist (A.reduceFil P (F.sr68 s)) (evalE7 (K := AlgebraicClosure (ZMod P)) P
      (fun v => oneCl (N v:ZMod P)) (fun v => A.reduceFil P (F.dExtIff.z v))
        (oneCl ((s.1:ZMod P)/s.2))) ≤ √(4*(k*ρ)*S.η))
    (E:σ → MSS → ZMod ((P:ℕ)^n)) (hE:ZMod2 ((P:ℕ)^n) Z E (p-π')) :
    let EsA := Function.update E α fun ω =>
      (s.2:ZMod ((P:ℕ)^n))*E α ω+(s.1:ZMod ((P:ℕ)^n))*E γ ω
    let r := radius (S.matNeZero P E a)
    let δ := k*e + √(4*(k*ρ)*S.η)
    let μ := eNNRealLeMetric n S.κ (fun j => a (α, j))-eNNRealLeMetric n S.κ (fun j => a (γ, j)) +
      S.srScale2 k (∑ x, (a x:ℝ))
    k*r^2-μ-δ*r ≤ cPair (A.reduceFil P (F.sr68 s)) (S.matNeZero P EsA a) ∧
      dist ((k:ℝ≥0)⁻¹ • A.reduceFil P (F.sr68 s)) (S.matNeZero P EsA a) ≤ δ/k + √(2*μ/k) ∧
      radius (A.reduceFil P (F.sr68 s)) ≤ k*r+δ := by
  refine dsimpMod2 (P:ℕ) (A.res P) n (S.matNeZero P) S.κ S.κ₁ S.lam α γ a k _ e _ E N s.1 s.2
    _ _ (S.lam16 P hP) (S.range3 P hP α γ a k hαγ hint hAddLePmin) hn hαγ hk hE.1 hinj hnd
    (fun v => ?_) hred
  have computable145 := polyZMod _ Z E (p-π') α γ 1 (N v) hE hαγ
      (by rw [Int.cast_one]; exact isUnit_one)
  have algMap147 := addLeAdd _ _ _ _ _ π' computable145 (sm13 _ _ _ (F.curToF v))
  rw [sub_add_cancel] at algMap147
  simpa only [Int.cast_one, one_mul, F.hTranslationE] using subgroupEquiv_26 (F.translation v) _ algMap147
/-- 改写证k对和的封闭性 -/
theorem locH:Loc4 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ hLoc _ hrep hint hk hpmAux hadm hT
    δ μ m'
  obtain ⟨hAddLePmin, hLogEqLogLeLog_2⟩ := hpmAux
  obtain ⟨B, hB, hgood⟩ := primesH S _ _ _ _
    (eHE S Z _ y e p m hrep (lamZMod S a).1 hLoc)
    (elimEval F S s T hadm hLogEqLogLeLog_2 hT)
  have hB':(B.card:ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP logHt8 E' hEImpl => ?_⟩, fun m'' hfam hcard => ?_⟩
  · obtain ⟨subgroupEquiv_26, hnd, hinj, -, hred⟩ := hgood P hP logHt8
    obtain ⟨E, hE, rfl⟩ :=
      hbRightInv _ Z E' (p-π') α γ s.2 s.1 hαγ (isUnitVec2 P n
          hnd) hEImpl
    rw [AGG.resE]
    exact (algClosZMod4 F S s a e p hP hn hαγ hk hAddLePmin hint subgroupEquiv_26 hnd hinj hred E hE).2.1
  · obtain ⟨P, hP, ⟨subgroupEquiv_26, hnd, hinj, -, hred⟩, E, hE⟩ :=
      cardCast S _ _ (primesH S _ _ _ _ ⟨B, hB', hgood⟩ hfam) hcard
    obtain ⟨hlowAux, -, hupAux⟩ :=
      algClosZMod4 F S s a e p hP hn hαγ hk hAddLePmin hint subgroupEquiv_26 hnd hinj hred E hE
    have smSpan53 := (polyZMod _ Z E (p-π') α γ s.2 s.1 hE hαγ
      (isUnitVec2 P n hnd)).1
    generalize Function.update E α (fun ω => (s.2:ZMod ((P:ℕ)^n))*E α ω +
      (s.1:ZMod ((P:ℕ)^n))*E γ ω) = EsA at hlowAux smSpan53
    rw [(matLam S P E a a hP hE.1).2.1] at hlowAux hupAux
    refine ⟨hlowAux.trans ?_, (L2F.rBd2 (L := A.M.Sub Unit) A.mass _).trans
      ((AGG.res3 P _).symm.trans_le hupAux)⟩
    rw [← (matLam S P EsA a a hP smSpan53).2.1, ← AGG.res3 P, ResGeo.Lift.res6]
    have hip := L2F.matE23 (L := (A.res P).M.Sub Unit) (A.res P).mass
      (A.reduceFil P (F.sr68 s)) (S.matNeZero P EsA a)
    rw [(S.lam16 P hP).mean _ a smSpan53, mul_zero, sub_zero] at hip
    rw [← hip]
    exact (le_abs_self _).trans ((matLeMul _ _).trans
      (mul_le_mul_of_nonneg_left
        (L2F.rBd2 (L := (A.res P).M.Sub Unit) (A.res P).mass _) (valNN _)))
end ExpBd.TranslationMass
end
end

/- P.M02979 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.TranslationMass
open APF APF.Ultralimits RMA ExpBd.SADifferentiable
/-- 验证幂满足F.rootLog -/
def Sm68:Prop :=
  ∀ {A:AGG} {σ:Type} [Fintype σ] [DecidableEq σ] {Z:σ → sm63} {α γ:σ} {y:A.M.F}
      {ρ k H:ℕ}
    {N:Fin k → ℤ} {π':ℝ} (F:SmEquiv Z α γ y ρ k N H π') {d:ArakDeg A} {n:ℕ}
        (S:PrLog d n) (b C:ℕ) (J t:ℝ) (a:σ × Fin n → ℝ≥0) (e p m:ℝ) (s:ℤ × ℤ),
    CardSizes S b J t → LogScale n b C S.rootAck J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ))
        → A.IsFinGenerated y →
        ExpBd2 S Z a y e p m →
    ∑ x, (a x:ℝ) ≤ t^3 → SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k:ℝ) ≤ t^9 → (H:ℝ) ≤ t^10 → (ρ:ℝ) ≤ t^(b+16) →
    d.D y ≤ J^(5/4:ℝ) → F.NatAbsMin s → ht s ≤ J^(3/2:ℝ) →
    F.rootLog S ≤ J^(3/2:ℝ) ∧ d.D (F.sr68 s) ≤ J^2 ∧
        ((k*ρ:ℕ):ℝ) ≤ J^(1/10:ℝ) ∧
      ExpBd2 S (sm131 Z α γ s.2 s.1) a ((k:ℝ≥0)⁻¹ • F.sr68 s) (e+1+S.lam *
          √(n/k))
          (p-π') (m+J^5)
/-- 核对J^((j:ℝ)/20)与幂相等 -/
private lemma pow110 {J:ℝ} (hJA:0 ≤ J) (j:ℕ) :
    J^((j:ℝ)/20) = (J^(1/20:ℝ))^j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hJA]
  ring_nf
/-- 由单调性得k*D+c*P^2*L≤u^30 -/
private lemma disjointUnionBd {k D c P L u:ℝ} (hu:20 ≤ u) (hk0Aux:0 ≤ k) (hk:k ≤ u)
    (hD:D ≤ u^25) (hc:c ≤ u) (hP0:0 ≤ P) (hP:P ≤ u^2) (hL0Aux:0 ≤ L)
    (hL:L ≤ 2*u*u^2):k*D+c*P^2*L ≤ u^30 := by
  have h1:k*D ≤ u^26 := calc
    k*D ≤ k*u^25 := by gcongr
    _ ≤ u*u^25 := by gcongr
    _ = u^26 := by ring
  have h2:c*P^2*L ≤ 2*u^8 := calc
    c*P^2*L ≤ u*(u^2)^2*(2*u*u^2) := by gcongr
    _ = 2*u^8 := by ring
  have h3:3*u^29 ≤ u^30 := by rw [pow_succ' u 29]; gcongr; linarith
  have h4:u^26 ≤ u^29 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5:u^8 ≤ u^29 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith
/-- 由单调性得T+P^2*h≤u^40 -/
private lemma underEqLog {T P h u:ℝ} (hu:20 ≤ u) (hT:T ≤ u^30) (hP0:0 ≤ P)
    (hP:P ≤ u^2) (hh:h ≤ u^30):T+P^2*h ≤ u^40 := by
  have h1:P^2*h ≤ u^34 := calc
    P^2*h ≤ P^2*u^30 := by gcongr
    _ ≤ (u^2)^2*u^30 := by gcongr
    _ = u^34 := by ring
  have h2:2*u^39 ≤ u^40 := by rw [pow_succ' u 39]; gcongr; linarith
  have h3:u^30 ≤ u^39 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4:u^34 ≤ u^39 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith
/-- 用u^100控制和 -/
private lemma addBd132 {k P T η u:ℝ} (hu:20 ≤ u) (hk:k ≤ u) (hP0:0 ≤ P)
    (hP:P ≤ u^2) (hT:T ≤ u^30) (hη:η = (u^40)⁻¹) :
    4*P*T/η+2*(k+1)*(2*u^30) ≤ u^100 := by
  have hu0:0 ≤ u := by linarith
  have h1:4*P*T/η ≤ 4*u^72 := by
    rw [hη, div_inv_eq_mul]
    calc 4*P*T*u^40 ≤ 4*P*u^30*u^40 := by gcongr
      _ ≤ 4*u^2*u^30*u^40 := by gcongr
      _ = 4*u^72 := by ring
  have h2:2*(k+1)*(2*u^30) ≤ 8*u^31 := calc
    2*(k+1)*(2*u^30) ≤ (4*u)*(2*u^30) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 8*u^31 := by ring
  have h3:12*u^99 ≤ u^100 := by rw [pow_succ' u 99]; gcongr; linarith
  have h4:u^72 ≤ u^99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5:u^31 ≤ u^99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith
/-- 用e+1+lam*√(n/k)控制和 -/
private lemma numNonneg {k e r μ lam n:ℝ} (hk:1 ≤ k) (hr:r ≤ 1) (hlam:0 ≤ lam)
    (hμ:2*μ ≤ lam^2*n):(k*e + √r)/k + √(2*μ/k) ≤ e+1+lam * √(n/k) := by
  have hk0Aux:0 < k := by linarith
  have h1:(k*e + √r)/k ≤ e+1 := by
    rw [div_le_iff₀ hk0Aux]
    nlinarith [Real.sqrt_le_one.mpr hr]
  have h2: √(2*μ/k) ≤ lam * √(n/k) := calc
    √(2*μ/k) ≤ √(lam^2*(n/k)) := by rw [← mul_div_assoc]; gcongr
    _ = lam * √(n/k) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hlam]
  linarith
set_option maxRecDepth 4096 in
/-- 验证幂满足F.rootLog -/
theorem castNonneg5:Sm68 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ
    hD hs htsAux
  obtain ⟨hk0Aux, zeroLeCardDistinct⟩ := hk
  have hJ0Aux:(0:ℝ) ≤ J := by linarith [hB.hJBound]
  have hLog12:(20:ℝ) ≤ t := by linarith [hB.hPowBd14.2.1, (n.cast_nonneg:(0:ℝ) ≤ n)]
  have ht1Aux:(1:ℝ) ≤ t := by linarith
  set u:ℝ := J^(1/20:ℝ)
  have hu0:0 ≤ u := Real.rpow_nonneg hJ0Aux _
  have hpowA (j:ℕ):J^((j:ℝ)/20) = u^j := pow110 hJ0Aux j
  have formallyUnramified5:J = u^20 := by rw [← hpowA]; norm_num
  have hbig:(t^(b+30))^10 ≤ (u^2)^10 := by
    rw [← pow_mul, ← pow_mul, mul_comm, ← formallyUnramified5]; exact hB.hPowLeJ_3
  have htbAux:t^(b+30) ≤ u^2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hbig
  have htu:t^25 ≤ u := by
    refine (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num:(20:ℕ) ≠ 0)).mp ?_
    calc (t^25)^20 ≤ (t^(b+30))^10 := by
          rw [← pow_mul, ←
              pow_mul]; exact pow_le_pow_right₀ ht1Aux (by linarith [hB.hBBd2])
      _ ≤ (u^2)^10 := hbig
      _ = u^20 := by ring
  have httAux (j:ℕ) (hj:j ≤ 25):t^j ≤ u := (pow_le_pow_right₀ ht1Aux hj).trans htu
  have hLeSelf:(20:ℝ) ≤ u := by linarith [httAux 1 le_add_self, pow_one t]
  have hJA:u ≤ J := by rw [formallyUnramified5]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hku:(k:ℝ) ≤ u := zeroLeCardDistinct.trans (httAux 9 (by norm_num))
  have valuationAeval:(H:ℝ) ≤ u := hH.trans (httAux 10 (by norm_num))
  have sqrt22:(k:ℝ)*ρ ≤ u^2 := calc
    (k:ℝ)*ρ ≤ t^9*t^(b+16) := by gcongr
    _ ≤ t^(b+30) := by rw [← pow_add]; exact pow_le_pow_right₀ ht1Aux (by omega)
    _ ≤ u^2 := htbAux
  have h32:J^(3/2:ℝ) = u^30 := by rw [← hpowA]; norm_num
  have hts':ht s ≤ u^30 := h32 ▸ htsAux
  have coeff52:F.rootLog S ≤ u^30 := by
    refine disjointUnionBd hLeSelf (by positivity) hku ?_ (hN.rootAck.trans (httAux 2 (by norm_num)))
      (by positivity) sqrt22 (by exact_mod_cast Real.log_natCast_nonneg (2*H*(k*ρ))) ?_
    · exact hD.trans (by rw [← hpowA]; norm_num)
    · exact (Real.log_le_self (by positivity)).trans (by gcongr)
  refine ⟨h32 ▸ coeff52, ?_, ?_, ?_⟩
  ·
    rw [show J^2 = u^40 by rw [formallyUnramified5]; ring]
    exact (smMonomial F S s hy hs).2.2.2.trans (underEqLog hLeSelf coeff52 (by positivity) sqrt22 hts')
  · rw [show J^(1/10:ℝ) = u^2 by rw [← hpowA]; norm_num]
    exact_mod_cast sqrt22
  have hPow31:u^200 ≤ S.natural17 :=
      by rw [show u^200 = J^10 by rw [formallyUnramified5]; ring]; exact hN.natural17
  have hPowEqCalc:20*u ≤ u^200 := calc
    20*u ≤ u*u := by gcongr
    _ = u^2 := (sq u).symm
    _ ≤ u^200 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hp:2*k+8 ≤ S.natural17 ∧ 2*H < S.natural17 := by
    constructor
    · exact_mod_cast (show ((2*k+8:ℕ):ℝ) ≤ S.natural17 by push_cast; linarith)
    · exact_mod_cast (show ((2*H:ℕ):ℝ) < S.natural17 by push_cast; linarith)
  have hT:ht s+Real.log (H+1) ≤ 2*u^30 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < H+1 by positivity)
    have:u ≤ u^30 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hη:S.η = (u^40)⁻¹ := by rw [hN.η, formallyUnramified5, inv_pow, ← pow_mul]
  refine expBd54 S _ _ _ _ _ _ _ _ _
    (locH F S s a e p m _ hn hαγ hL hy hR hI hk0Aux hp hs hT).1 ?_ le_rfl ?_
  ·
    refine numNonneg (Nat.one_le_cast.mpr hk0Aux) ?_ S.lam.coe_nonneg ?_
    · rw [hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have:4*u^2 ≤ u^3 := by rw [pow_succ' u 2]; gcongr; linarith
      have:u^3 ≤ u^40 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    · have hcb := (hN.srScale2 k _ (hku.trans hJA) (by positivity)
        (ha.trans ((httAux 3 (by norm_num)).trans hJA))).2
      have hENNRealGt := (rangeMulSub n S.κ _ _ S.hValueNonneg_3 hI).2
      obtain ⟨-, hκκ', -, hκ'⟩ := hN.toFunToLex
      have hn0Aux:(0:ℝ) ≤ n := n.cast_nonneg
      have:(n:ℝ)*(S.lam:ℝ)^2/(2*t^2) ≤ n*(S.lam:ℝ)^2/800 := by
        gcongr; nlinarith
      have:(n:ℝ)*S.κ ≤ n*(2/5*(S.lam:ℝ)^2) := by gcongr; linarith
      linarith [mul_nonneg hn0Aux (sq_nonneg (S.lam:ℝ))]
  ·
    rw [show J^5 = u^100 by rw [formallyUnramified5]; ring]
    linarith [addBd132 hLeSelf hku (by positivity) sqrt22 coeff52 hη]
end ExpBd.TranslationMass
end
end

/- P.M36788 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.TranslationMass
open APF APF.Ultralimits RMA ExpBd.SADifferentiable
/-- 验证剩余界的PrNeZero83 -/
def SmLoc:Prop :=
  PrNeZero83 ∧ SmLog ∧ SmInj2 ∧ Sm77 ∧ SmSr7 ∧
    SmSr6 ∧ Loc4 ∧ SmPrimes6 ∧ ExpBd29
/-- 构造PrNeZero83所需见证 -/
theorem dsimpMod3:SmLoc :=
  ⟨dsimpMod2, elimEval, keyEquiv2, smCond14, smMonomial,
    hsSr, locH, kposAdm, rangeMulSub⟩
/-- 验证剩余界的Sm68 -/
def Sm52:Prop :=
  Sm68
/-- 验证剩余界的Sm68 -/
theorem castNonneg:Sm52 :=
  castNonneg5
end ExpBd.TranslationMass
end
end

/- P.M38825 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.DependsRenaming
open APF APF.Ultralimits RMA
variable {A:AGG} {d:ArakDeg A} {n:ℕ}
/-- 在重标号中要求存在有限集 -/
def DisjointRenaming2 (I:Finset MAI) (g:sgEquiv):Prop := ∃ K:Finset MAI, Disjoint I K ∧ Renaming g.1 K
/-- 验证重标号的S.PrimesCard2 -/
def SmRes (S:PrLog d n) (I:Finset MAI) (y:A.M.F) (e m:ℝ):Prop :=
  S.PrimesCard2 m fun P => ∃ (Γ:Type) (E:MSS → Γ) (w:(A.res P).M.F), Indep E (ResGeo.smSz I) ∧
    (∀ h:sgEquiv, moveVar h E = E → h • w = w) ∧ dist (A.reduceFil P y) w ≤ e
/-- 验证重标号的S.PrimesCard2 -/
def NatDeg2 (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ] (F:σ → sm63) (y :
    A.M.F)
    (e p m:ℝ):Prop :=
  S.PrimesCard2 m fun P => ∀ E:σ → MSS → ZMod ((P:ℕ)^n), ZMod2 ((P:ℕ)^n) F E p →
    ∃ w:(A.res P).M.F, (∀ h:sgEquiv, (∀ α, moveVar h (E α) = E α) → h • w = w) ∧ dist (A.reduceFil P y) w ≤ e
/-- 验证重标号的S.PrimesCard2 -/
def SmMod30 (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ] (I:Finset MAI)
    (F:σ → sm63) (g:sgEquiv) (p m:ℝ):Prop :=
  S.PrimesCard2 m fun P => ∃ E:σ → MSS → ZMod ((P:ℕ)^n), ZMod2 ((P:ℕ)^n) F E p ∧
    Indep (fun ω α => moveVar g⁻¹ (E α) ω) (ResGeo.smSz I)
/-- 要求NumRed含box及inv -/
structure NumRed (S:PrLog d n) (I:Finset MAI) (Φ:A.M.F → ℝ) (a a' μ:ℝ):Prop where
  box: ∀ y z:A.M.F, S.NumHt3 y → S.NumHt3 z → Φ y+Φ z-μ ≤ Φ (APF.RMA.box y z)
  inv: ∀ (g:sgEquiv) (y:A.M.F), DisjointRenaming2 I g → S.NumHt3 y → Φ y-a'*radius y.negShift ≤ Φ (g • y)
  le: ∀ y:A.M.F, S.NumHt3 y → Φ y ≤ a*radius y.negShift
/-- 验证moveVar满足Indep -/
def SmEquiv12:Prop :=
  ∀ {Γ:Type} (E:MSS → Γ) (I K K':Finset MAI) (g:sgEquiv), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K:Finset MAI):Set MAI) → ResGeo.EquivPermH g K K' →
      Indep E (ResGeo.smSz I) →
    Indep (moveVar g E) E ∧ Indep (ResGeo.pairV (moveVar g E) E) (ResGeo.smSz I)
/-- 要求dist w (g•w)=dist w (g'•w) -/
def MetAct2:Prop :=
  ∀ {X:Type} [MetricSpace X] [MulAction sgEquiv X] [IsIsometricSMul sgEquiv X] {Γ:Type} (E:MSS → Γ)
    (w:X) (g g':sgEquiv), (∀ h:sgEquiv, moveVar h E = E → h • w = w) → Indep (moveVar g E) E →
    Indep (moveVar g' E) E → dist w (g • w) = dist w (g' • w)
/-- 在重标号中要求存在有限集 -/
def SgDisjoint2:Prop :=
  ∀ {A:AGG} (y:A.M.F), A.IsFinGenerated y → ∀ N:Finset MAI, ∃ (g:sgEquiv)
    (N':Finset MAI), Disjoint N N' ∧ dist y (g • y)^2 = 2*radius y.negShift^2 ∧
    ∀ {Γ:Type} (E:MSS → Γ), DependsOn E (N:Set MAI) → DependsOn (moveVar g E) (N':Set MAI)
/-- 在重标号中要求存在有限集 -/
def RootCard:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) (I:Finset MAI) (y:A.M.F) (e m:ℝ),
    S.NumHt3 y → SmRes S I y e m → 0 ≤ e → m+2*S.rootAck2 < S.idealNeZero.card →
    ∃ g:sgEquiv, DisjointRenaming2 I g ∧ radius (APF.RMA.box y (g • y)).negShift ≤ Real.sqrt 2*radius y.negShift+(4*e +
        S.dim2) ∧
      SmRes S I (APF.RMA.box y (g • y)) (2*e+S.dim2) (m+S.rootAck2)
/-- 用和控制Φ y -/
def SumH:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) (I:Finset MAI) (Φ:A.M.F → ℝ) (a a'
      μ:ℝ),
    NumRed S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.rootAck2 → ∀ (j:ℕ) (y:A.M.F) (ρ :
        ℕ)
      (D e m:ℝ), A.IsFinGenerated y → BinFm.IntStep y ρ → d.D y ≤ D → 2^j*ρ ≤ S.dimCond →
      2^j*(D+2*S.rootAck*(S.dimCond:ℝ)^2) ≤ S.ackCondition → SmRes S I y
          e m → 0 ≤ e →
      m+2*j*S.rootAck2 < S.idealNeZero.card →
      Φ y ≤ (a/Real.sqrt 2^j+2*a')*radius y.negShift+4*j*(a+2*a')*(e +
          S.dim2)+μ
/-- 要求SmRes S I y e' m' -/
def ExpBd28:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) (I:Finset MAI) (y:A.M.F) (e m e' m'
      : ℝ),
    SmRes S I y e m → e ≤ e' → m ≤ m' → SmRes S I y e' m'
/-- 要求存在E满足各项条件 -/
def NeZeroSm13:Prop :=
  ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (q:ℕ) [NeZero q] (V:σ → sm63) (I I':Finset
      MAI)
    (E₀:σ → MSS → ZMod q) (p:ℝ), (∀ α, DependsOn (V α) (I':Set MAI)) → Disjoint I I' →
    ZMod2 q V E₀ p →
      ∃ E:σ → MSS → ZMod q, ZMod2 q V E p ∧ Indep (fun ω α => E α ω) (ResGeo.smSz I)
/-- 要求SmRes S I (g⁻¹•y) e (m+m') -/
def SgEquiv4:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
    (I:Finset MAI) (F:σ → sm63) (g:sgEquiv) (y:A.M.F) (e p m m':ℝ), NatDeg2 S F y e p m
        →
    SmMod30 S I F g p m' → SmRes S I (g⁻¹ • y) e (m+m')
/-- 要求NatDeg2 S F y e p (m+m') -/
def PrimesPrimes:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
    {τ:Type} [Fintype τ] [DecidableEq τ] (F:σ → sm63) (Z:τ → sm63) (w :
        SADifferentiable.primesSm2 A n τ) (y:A.M.F)
      (e p m m':ℝ) (Φ: ∀ P:Nat.Primes, (σ → ZMod ((P:ℕ)^n)) →+ (τ → ZMod ((P:ℕ)^n))),
    SADifferentiable.HasFderiv S Z w y e p m → SADifferentiable.SgLoc2 S w → S.PrimesCard2 m'
        (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω:ZMod ((P:ℕ)^n))) = fun β => (Z β ω:ZMod ((P:ℕ)^n))) →
    NatDeg2 S F y e p (m+m')
/-- 验证APF.RMA.box满足NatDeg2 -/
def RootAck2:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
    (F:σ → sm63) (y y':A.M.F) (e e' p m m':ℝ), NatDeg2 S F y e p m → NatDeg2 S F y' e' p
        m' →
    S.NumHt3 y → S.NumHt3 y' → NatDeg2 S F (APF.RMA.box y y') (e+e'+S.dim2) p (m+m' +
        S.rootAck2)
/-- 要求NatDeg2 S F (ξ•y) (ξ*e) p m -/
def Sm26:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
    (F:σ → sm63) (y:A.M.F) (e p m:ℝ) (ξ:ℝ≥0), NatDeg2 S F y e p m →
    NatDeg2 S F (ξ • y) (ξ*e) p m
/-- 要求NatDeg2 S F y' (e+e') p m -/
def SmDist:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
    (F:σ → sm63) (y y':A.M.F) (e e' p m:ℝ), NatDeg2 S F y e p m → dist y' y ≤ e' →
    NatDeg2 S F y' (e+e') p m
/-- 要求NatDeg2 S F y e' p' m' -/
def Sm24:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
    (F:σ → sm63) (y:A.M.F) (e p m e' p' m':ℝ), NatDeg2 S F y e p m → e ≤ e' → p' ≤ p → m
        ≤ m' →
    NatDeg2 S F y e' p' m'
/-- 要求重标号中传递NatDeg2条件 -/
def SmWith:Prop :=
  ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) {σ:Type} [Fintype σ] [DecidableEq σ]
    (F:σ → sm63) (y:A.M.F) (e p m:ℝ) (φ:ℝ → ℝ) (hφ:APF.L2F.PrimesPmin φ), LipschitzWith 1
        φ →
    NatDeg2 S F y e p m → NatDeg2 S F (APF.L2F.comp φ hφ y) e p m
/-- 验证重标号的SmEquiv12 -/
def Sm44:Prop :=
  SmEquiv12 ∧ MetAct2 ∧ SgDisjoint2 ∧ RootCard ∧ SumH ∧ ExpBd28 ∧
    NeZeroSm13 ∧ SgEquiv4 ∧ PrimesPrimes ∧ RootAck2 ∧ Sm26 ∧ SmDist ∧
    Sm24 ∧ SmWith
end ExpBd.DependsRenaming
end
end

/- P.M71624 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.DependsRenaming
open APF APF.Ultralimits RMA
/-- 逐点证mapRank与comp换序 -/
private theorem pushNegEq {L L':Type*} [CRL L] [CRL L'] (f:L →o L') (hvAux) (ht:f ⊤ = ⊤)
    {φ:ℝ → ℝ} (h:L2F.PrimesPmin φ) (hc:Continuous φ) (x:L2F L) :
    L2F.mapRank f hvAux ht (L2F.comp φ h x) = L2F.comp φ h (L2F.mapRank f hvAux ht x) := by
  apply L2F.ext
  funext a
  rw [L2F.stepE2]
  by_cases h1: ∀ b, a ≤ φ b
  · rw [L2F.IntAemeasurable.stepEqTop4 h _ h1, L2F.IntAemeasurable.stepEqTop4 h _ h1, ht]
  by_cases h2: ∀ b, φ b < a
  · rw [L2F.IntAemeasurable.stepEqBot4 h _ h2,
      L2F.IntAemeasurable.stepEqBot4 h _ h2, L2F.bot2 f hvAux]
  push Not at h1 h2
  obtain ⟨b₀, hb₀⟩ := h1
  have hbdd:BddBelow {b | a ≤ φ b} := ⟨b₀, fun b hb =>
    le_of_not_gt fun hlt => (hb.trans (h.mono hlt.le)).not_gt hb₀⟩
  have hmem:a ≤ φ (sInf {b | a ≤ φ b}) :=
    (isClosed_le continuous_const hc).csInf_mem h2 hbdd
  have hiff: ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [L2F.IntAemeasurable.step21 h _ hiff, L2F.IntAemeasurable.step21 h _ hiff]
  rfl
/-- 逐点得NatDeg2 S F y e p (m+m') -/
theorem hBCard3 (hV:SmDisjoint):PrimesPrimes := by
  intro A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP logHt8 E hE => ?_⟩
  · calc ((B ∪ B').card:ℝ) ≤ B.card+B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m+m' := add_le_add hB hB'
  rw [Finset.mem_union, not_or] at logHt8
  obtain ⟨hs, hc⟩ := hM P hP logHt8.2
  have hEImpl := hH _ F E p Z (Φ P) hE hs hc
  refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP logHt8.1 _ hEImpl⟩
  rw [hw P hP _ g hEImpl.1]
  congr 1
  funext β ω
  exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)
/-- 用congrArg₂推出NatDeg2 -/
theorem hyHB3 (hR:SADifferentiable.DistM):RootAck2 := by
  intro A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP logHt8 E hE => ?_⟩
  · calc ((B ∪ B' ∪ C).card:ℝ) ≤ B.card+B'.card+C.card := by
          exact_mod_cast (Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ m+m'+S.rootAck2 := by gcongr
  simp only [Finset.mem_union, not_or] at logHt8
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := logHt8
  obtain ⟨u, hu, d₁⟩ := hw P hP hP₁ E hE
  obtain ⟨u', hu', d₂⟩ := hw' P hP hP₂ E hE
  refine ⟨(APF.RMA.box u u'), fun g hg => ?_, ?_⟩
  · change (A.res P).actFil g (APF.RMA.box u u') = (APF.RMA.box u u')
    rw [GsGeo.sgAbsEq2]
    exact congrArg₂ APF.RMA.box (hu g hg) (hu' g hg)
  · have t := (hc P hP hP₃).2.1
    have powInj := APF.RMA.distBd (A.reduceFil P y) (A.reduceFil P y') u u'
    have triA := dist_triangle (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) (APF.RMA.box u u')
    linarith
/-- 推出NatDeg2 S F (ξ•y) (ξ*e) p m -/
theorem sm35:Sm26 := by
  intro A d n S σ _ _ F y e p m ξ ⟨B, hB, hw⟩
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  obtain ⟨u, hu, hd⟩ := hw P hP logHt8 E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · change (A.res P).actFil g (ξ • u) = ξ • u
    rw [GsGeo.sgAbsEq]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [AGG.resE, APF.RMA.distE]
    exact mul_le_mul_of_nonneg_left hd ξ.coe_nonneg
/-- 化简得NatDeg2 S F y' (e+e') p m -/
theorem huBd:SmDist := by
  intro A d n S σ _ _ F y y' e e' p m ⟨B, hB, hw⟩ hd
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hw P hP logHt8 E hE
  refine ⟨u, hu, ?_⟩
  have evalBd:dist (A.reduceFil P y') (A.reduceFil P y) ≤ dist y' y := by
    simpa using (APF.AGG.distBd3 (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.reduceFil P y') (A.reduceFil P y) u]
/-- 由单调性传递NatDeg2条件 -/
theorem resAct2:SmWith := by
  intro A d n S σ _ _ F y e p m φ hφ hL ⟨B, hB, hw⟩
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  obtain ⟨u, hu, hd⟩ := hw P hP logHt8 E hE
  refine ⟨L2F.comp φ hφ u, fun g hg => ?_, ?_⟩
  · exact (pushNegEq ⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩
      ((A.res P).rank_act g Unit) (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous
      u).trans (congrArg (L2F.comp φ hφ) (hu g hg))
  · have hred:A.reduceFil P (L2F.comp φ hφ y) = L2F.comp φ hφ (A.reduceFil P y) :=
      pushNegEq (A.red P (ι := Unit)) (A.rank_red P) (A.redEqTop2 P) hφ hL.continuous y
    rw [hred]
    simpa using ((L2F.lipschitzWith4 hφ hL).dist_le_mul _ _).trans (by simpa using hd)
end ExpBd.DependsRenaming
end
end

/- P.M94023 -/
section
noncomputable section
namespace ExpBd.DependsRenaming
open APF APF.ResGeo
/-- 按条件分段定义sm654 -/
private def sm654 (I:Finset MAI) (t:(n:I) → Fin (CoordAlph.size (n:MAI))) (ω:MSS) :
    MSS :=
  fun n => if h:n ∈ I then t ⟨n, h⟩ else ω n
/-- 逐点得sm654 I t ω=ω -/
private theorem sm273 {I:Finset MAI} {t:(n:I) → Fin (CoordAlph.size (n:MAI))}
    {ω:MSS} (h:smSz I ω = t):sm654 I t ω = ω := by
  subst h
  funext n
  unfold sm654
  split_ifs <;> rfl
/-- 用e推出DependsOn -/
private theorem dependsGtSm {Γ:Type} {E:MSS → Γ} {I K:Finset MAI}
    (hE:DependsOn E ((I ∪ K:Finset MAI):Set MAI))
    (t:(n:I) → Fin (CoordAlph.size (n:MAI))) :
    DependsOn (fun ω => E (sm654 I t ω)) (K:Set MAI) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold sm654
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)
/-- 重标号中eventProb为正 -/
private theorem smSzPos2 (I:Finset MAI) (t:(n:I) → Fin (CoordAlph.size (n:MAI))) :
    0 < eventProb (fun ω => smSz I ω = t) :=
  ExpDep.valPos22 ((ExpDep.locSmSz I).comp (· = t)) (ω := extendZero I t)
    (ExpDep.smSzEqX I t)
/-- 用propextSmEq推出Indep -/
theorem disjointRight2:SmEquiv12 := by
  intro Γ E I K K' g hDisjointEqDisjointUnionRight hKInclusion hDepPos_3 hex hind
  classical
  have hIK:Disjoint I K := hDisjointEqDisjointUnionRight.mono_right Finset.subset_union_left
  have hgIAux:moveVar g (smSz I) = smSz I :=
    Renaming.zId2 (EquivPermH.renaming hex).1 hDisjointEqDisjointUnionRight.symm (ExpDep.dependsSz I)
  have hB: ∀ (b:Γ) (t:(n:I) → Fin (CoordAlph.size (n:MAI))),
      DependsOn (fun ω => E (sm654 I t ω) = b) (K:Set MAI) := fun b t =>
    ExpDep.dependsOn3 (dependsGtSm hDepPos_3 t)
      (ExpDep.dependsGt _ (· = b))
  have hgB: ∀ (a:Γ) (t:(n:I) → Fin (CoordAlph.size (n:MAI))),
      DependsOn (moveVar g fun ω => E (sm654 I t ω) = a) (K':Set MAI) := fun a t => by
    simpa using EquivPermH.dependsOn4 hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (sm654 I t ω) = a) (by simpa using hB a t)
  have hT: ∀ t:(n:I) → Fin (CoordAlph.size (n:MAI)),
      DependsOn (fun ω => smSz I ω = t) (I:Set MAI) := fun t =>
    ExpDep.dependsOn3 (ExpDep.dependsSz I)
      (ExpDep.dependsGt _ (· = t))
  have pB: ∀ (b:Γ) (t:(n:I) → Fin (CoordAlph.size (n:MAI))),
      eventProb (fun ω => E (sm654 I t ω) = b) = eventProb (fun ω => E ω = b) := fun b t => by
    have h:eventProb (fun ω => E ω = b ∧ smSz I ω = t) =
        eventProb (fun ω => smSz I ω = t)*eventProb (fun ω => E (sm654 I t ω) = b) := by
      rw [← ExpDep.mul115 (hT t) (hB b t) hIK]
      exact ExpDep.propextSmEq fun ω =>
        ⟨fun ⟨e, x⟩ => ⟨x, by rwa [sm273 x]⟩,
          fun ⟨x, e⟩ => ⟨by rwa [sm273 x] at e, x⟩⟩
    exact mul_left_cancel₀ (smSzPos2 I t).ne'
      (h.symm.trans ((hind.2.2 b t).trans (mul_comm _ _)))
  have triple: ∀ (a b:Γ) (t:(n:I) → Fin (CoordAlph.size (n:MAI))),
      eventProb (fun ω => smSz I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) =
        eventProb (fun ω => smSz I ω = t)*(eventProb (fun ω => E ω = a)*eventProb (fun ω => E ω = b)) :=
      fun a b t => by
    have hKK':DependsOn (fun ω => E (sm654 I t ω) = b ∧
        moveVar g (fun ω => E (sm654 I t ω) = a) ω) ((K ∪ K':Finset MAI):Set MAI) :=
      fun ω ω' e =>
        congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
          (hgB a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have mvP404:eventProb (fun ω => smSz I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) =
        eventProb (fun ω => smSz I ω = t ∧
          (E (sm654 I t ω) = b ∧ moveVar g (fun ω => E (sm654 I t ω) = a) ω)) := by
      refine ExpDep.propextSmEq fun ω => and_congr_right fun x => ?_
      have x':smSz I (g.1.symm ω) = t := (congrFun hgIAux ω).trans x
      have hg:(moveVar g E ω = a) ↔ moveVar g (fun ω => E (sm654 I t ω) = a) ω := by
        change E (g.1.symm ω) = a ↔ E (sm654 I t (g.1.symm ω)) = a
        rw [sm273 x']
      rw [hg, sm273 x, and_comm]
    rw [mvP404, ExpDep.mul115 (hT t) hKK' hDisjointEqDisjointUnionRight,
      ExpDep.mul115 (hB b t) (hgB a t) hKInclusion.symm,
      locE2 g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (eventProb fun ω => E ω = b)]
  have valLtOne7: ∀ a b:Γ, eventProb (fun ω => moveVar g E ω = a ∧ E ω = b) =
      eventProb (fun ω => E ω = a)*eventProb (fun ω => E ω = b) := fun a b => by
    have hLoc:Loc (fun ω => moveVar g E ω = a ∧ E ω = b) :=
      ((hind.1.locA g).evalEqZero hind.1).comp fun x => x.1 = a ∧ x.2 = b
    rw [← ExpDep.sum27 (ExpDep.locSmSz I) hLoc (s := Finset.univ)
        fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      ExpDep.iccEqW (ExpDep.locSmSz I) fun _ => Finset.mem_univ _, one_mul]
  have law: ∀ a:Γ, eventProb (fun ω => moveVar g E ω = a) = eventProb (fun ω => E ω = a) := fun a =>
    locE2 g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.locA g, hind.1, fun a b => by rw [valLtOne7, law]⟩,
    (hind.1.locA g).evalEqZero hind.1, ExpDep.locSmSz I, fun ⟨a, b⟩ t => ?_⟩
  have pair27:eventProb (fun ω => pairV (moveVar g E) E ω = (a, b) ∧ smSz I ω = t) =
      eventProb (fun ω => smSz I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) :=
    ExpDep.propextSmEq fun ω => by rw [Prod.ext_iff, and_comm]
  have hAdjoinEqBy_4:eventProb (fun ω => pairV (moveVar g E) E ω = (a, b)) =
      eventProb (fun ω => moveVar g E ω = a ∧ E ω = b) :=
    ExpDep.propextSmEq fun ω => Prod.ext_iff
  rw [pair27, hAdjoinEqBy_4, triple, valLtOne7, mul_comm]
/-- g•w换成g'•w不改变距离 -/
theorem lawLoc:MetAct2 := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have law:SameLaw (moveVar g E) (moveVar g' E) := fun c =>
    (ExpDep.locA6 h1.2.1 g c).trans (ExpDep.locA6 h1.2.1 g' c).symm
  obtain ⟨γ, hγ, hSplittingField_2⟩ := ExpDep.residualEqLog (h1.1.evalEqZero h1.2.1) (h2.1.evalEqZero h2.2.1)
    (ExpDep.extIffHE h1 h2 law fun _ => rfl)
  have hk:moveVar (g'⁻¹*γ*g) E = E := by
    funext ω
    change E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine (congrFun hγ (g'.1 ω)).trans ?_
    change E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have hCardLeG_3:γ • g • w = g' • w := by
    simpa [mul_smul] using congrArg (g' • ·) (hfix _ hk)
  rw [← dist_smul γ w (g • w), hfix γ hSplittingField_2, hCardLeG_3]
end ExpBd.DependsRenaming
end
end

/- P.M96652 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.DependsRenaming
open APF APF.Ultralimits RMA
section GsGeo
variable {K:Type} [Field K]
/-- 验证重标号的SMS.GeneratedBy -/
private def SMSH (A:GsGeo K) (I:Finset MAI) {ι:Type} [Fintype ι]
    (S:A.M.Sub ι):Prop :=
  SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) ι S
/-- 由单调性得SMSH A J S -/
private theorem SMSH.mono {A:GsGeo K} {I J:Finset MAI} {ι:Type} [Fintype ι]
    {S:A.M.Sub ι} (h:SMSH A I S) (le:I ⊆ J):SMSH A J S :=
  SMS.GeneratedBy.mono (𝒰 := stepSubspsOn PathP.FSF A.F I) (𝒱 := stepSubspsOn PathP.FSF A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.elimFin le, e⟩) h
/-- 对h归纳得∃I,SMSH A I S -/
private theorem SubBotBotCases.exBothSub {A:GsGeo K} {ι:Type} [Fintype ι] {S:A.M.Sub ι}
    (h:A.StepGen S): ∃ I, SMSH A I S := by
  have both: ∀ {ι:Type} [Fintype ι] {S T:A.M.Sub ι}, (∃ I, SMSH A I S) →
      (∃ I, SMSH A I T) → ∃ I, SMSH A I S ∧ SMSH A I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a
/-- 选取g满足Disjoint -/
private theorem disjointEqBd (A:GsGeo K) (prod:IndepMultiply PathP.FSF A.F) {y:A.M.F}
    (fin:(Set.range y.step).Finite) (unifEqRoot: ∀ a, A.StepGen (y.step a)) (mean:y.mom1 = 0)
    (N:Finset MAI) :
    ∃ (g:renamingGroup MAI) (I I':Finset MAI), N ⊆ I ∧ Disjoint I I' ∧ (coordPart I).move g.1 = coordPart I' ∧
      dist y (A.actFil g y)^2 = 2*radius y^2 := by
  choose! J hJA using fun (S:A.M.Sub Unit) (hS:A.StepGen S) => SubBotBotCases.exBothSub hS
  set I := fin.toFinset.biUnion J ∪ N
  obtain ⟨I', g, hd, -, hSetoid_3, hSdiffSubset⟩ := KerEqFin.disjointEqMove I
  have on: ∀ a, SMSH A I (y.step a) := fun a =>
    (hJA _ (unifEqRoot a)).mono ((Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩)).trans
      Finset.subset_union_left)
  have hcovA: ∀ a, SMSH A I' ((A.actFil g y).step a) := fun a =>
    (A.act.hom g).matNeAbs (𝒰 := stepSubspsOn PathP.FSF A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move hSetoid_3 hSdiffSubset, e ▸ A.act_step_eq_step_move g x b hx⟩) (on a)
  have zero: ∀ I a, SMSH A I ((0:A.M.F).step a) := fun I a => by
    rw [L2F.stepEqBot]
    split_ifs
    exacts [SMS.GeneratedBy.top _, SMS.GeneratedBy.bot _]
  have signE := FMS.Indep.dist29 (prod.pEqZero hd) (SMS.smsGt _) (SMS.smsGt _) A.mass
    on (zero _) (zero _) hcovA (mean.trans L2F.valEqZero6.symm)
  rw [boxEqTop, xIdL, dist_comm 0, ← RMA.radius, ← RMA.radius, ← matEqPow (A.actFil g y), A.mat34,
    matEqPow] at signE
  exact ⟨g, I, I', Finset.subset_union_right, hd, hSetoid_3, signE.trans (two_mul _).symm⟩
end GsGeo
/-- 用hE推出DependsOn -/
private theorem dependsOn5 {Γ:Type} {g:sgEquiv} {I I' N:Finset MAI} (hN:N ⊆ I)
    (mv:(coordPart I).move g.1 = coordPart I') (E:MSS → Γ) (hE:DependsOn E (N:Set MAI)) :
    DependsOn (moveVar g E) (I':Set MAI) := by
  intro ω ω' e
  have h:(coordPart I') ω ω' := ElimH.valBdIff.2 fun n hn => e n hn
  rw [← mv] at h
  exact hE fun n hn => ElimH.valBdIff.1 (ElimH.elimInrIff.1 h) n (hN hn)
/-- 选取g满足DependsOn -/
theorem subMass2:SgDisjoint2 := by
  intro A y hy N
  have hm:APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have fin:(Set.range y.negShift.step).Finite :=
    hy.1.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - -y.mom1, rfl⟩)
  obtain ⟨g, I, I', hN, hd, mv, signE⟩ := disjointEqBd A.toGsGeo A.prod fin
    (fun a => hy.2 (a - -y.mom1)) (L2F.valEqZero13 hm y) N
  refine ⟨g, I', hd.mono_left hN, ?_, dependsOn5 hN mv⟩
  have psiLeEq:(A.actFil g y).negShift = A.actFil g y.negShift := by
    change (A.actFil g y).shift (-(A.actFil g y).mom1) = A.actFil g (y.shift (-y.mom1))
    rw [A.toGsGeo.sgMatEq, A.toGsGeo.natAbs3]
  change dist y (A.actFil g y)^2 = 2*radius y.negShift^2
  rw [L2F.distE12 hm, psiLeEq, A.toGsGeo.sgMatEq, sub_self, zero_pow two_ne_zero,
    (add_zero)]
  exact signE
end ExpBd.DependsRenaming
end
end

/- P.M72925 -/
section
namespace ExpBd.DepSmall
/-- 多项式估算证商的上下界 -/
theorem arNonneg3 (T:Arithmetic.FinRules) (Q:ℕ) (J:ℝ) (q:ℕ)
    (y:T.V → T.ι → ℤ) (e:T.V → T.ι → ℕ) (hT:T.ArBd) (hJA:0 < J)
    (hV:Arithmetic.E.AdmRules T Q J q y e) (r:Arithmetic.SmRules T.ι T.V) (hr:r ∈ T.rules)
    (f:Arithmetic.MatAct T.ι T.V) (hf:f ∈ r.pl) :
    0 ≤ Arithmetic.intHt (y r.z f.ϖ)/J ∧ Arithmetic.intHt (y r.z f.ϖ)/J ≤ 1 := by
  have hlpAux:0 ≤ Arithmetic.intHt (y r.z f.ϖ) := Real.log_nonneg (le_max_left _ _)
  have hOverBd := ((hV.mvPIffVal r hr).1 f hf).2.2
  have hτ := (hT.tau f.ϖ).2
  have hk:(0:ℝ) ≤ 1/T.k := by positivity
  refine ⟨div_nonneg hlpAux hJA.le, (div_le_one hJA).2 ?_⟩
  nlinarith
end ExpBd.DepSmall
end

/- P.M75696 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF RMA
namespace PrNeZero55
variable {X:Type*} [MetricSpace X] [RMA X] [CAT0 X]
/-- 环化简，把积化为和 -/
theorem dist120 (x y:X) :
    4*dist ((1/2:ℝ≥0) • y) x^2 = 2*radius x^2-radius y^2+2*dist y x^2 := by
  have hc:((1/2:ℝ≥0):ℝ) = 1/2 := by norm_num
  rw [intIoi, val3, mat4, hc, cPair]
  ring
/-- 用和控制距离 -/
theorem distLePow52 (x y:X) (e c:ℝ) (hd:dist y x ≤ e) (hc:0 < c) (hx:c/2+e ≤ radius x) :
    dist ((1/2:ℝ≥0) • y) x ≤ radius x-radius y/2+e^2/c := by
  have h4 := dist120 x y
  have hr:radius y ≤ radius x+dist y x := by
    have := dist_triangle y x 0
    unfold radius
    linarith
  have hd0Aux:0 ≤ dist y x := dist_nonneg
  have hD0:0 ≤ dist ((1/2:ℝ≥0) • y) x := dist_nonneg
  have hq:e^2/c*c = e^2 := div_mul_cancel₀ _ hc.ne'
  have hq0Aux:0 ≤ e^2/c := div_nonneg (sq_nonneg e) hc.le
  have hA:c/2 ≤ 2*radius x-radius y := by linarith
  have hdd:dist y x^2 ≤ e^2 := pow_le_pow_left₀ hd0Aux hd 2
  have hsq:4*dist ((1/2:ℝ≥0) • y) x^2 ≤ 4*(radius x-radius y/2+e^2/c)^2 := by
    have key:2*e^2 ≤ 4*((2*radius x-radius y)*(e^2/c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA hq0Aux]
    nlinarith [sq_nonneg (radius x-radius y), sq_nonneg (e^2/c)]
  nlinarith
end PrNeZero55
/-- 用差控制radius y/2-e^2/c -/
theorem distA4:PrNeZero55 := fun x y e c hd hc hx => by
  have := PrNeZero55.distLePow52 x y e c hd hc hx
  linarith
end Arithmetic.E.WidthExpThry
end
end
