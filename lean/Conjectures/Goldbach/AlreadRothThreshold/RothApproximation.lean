import Conjectures.Goldbach.AlreadRothThreshold.RationalRadicalInequality

/-! 将近似条件转写为消失问题，估计齐次形式的次数。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M10391 -/
section
section
namespace Arithmetic.Roth
/-- 取arRoth13为32*n*d^2*(t+1) -/
def arRoth13 (n d t: ℕ): ℕ := 32 * n * d^2 * (t + 1)
/-- 用积定义arRoth12 -/
def arRoth12 (n d t: ℕ): ℕ := (d - 1) * (n + 2) * (arRoth13 n d t + 1)
/-- 取arRoth10为(J₀+Q+1)*(k+1)^2 -/
def arRoth10 (J₀ Q k: ℕ): ℕ := (J₀ + Q + 1) * (k + 1)^2
/-- 取arRoth20为(C+1)*(d+2)^2 -/
def arRoth20 (C d: ℕ): ℕ := (C + 1) * (d + 2)^2
/-- 用和定义log29 -/
def log29 (d t: ℕ): ℕ := 12 * (Nat.log 2 d + 1) * (t + 1)^2 + 2
/-- 取arRoth9为12*t+11 -/
def arRoth9 (t: ℕ): ℕ := 12 * t + 11
/-- 用积定义logA40 -/
def logA40 (C: ℕ → ℕ → ℕ → ℕ) (d t: ℕ): ℕ := (d + 4) * (C (log29 d t) d (arRoth9 t) + 8 * (d + 2) * (t + 1))
end Arithmetic.Roth
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 逐分支定义mvP170 -/
def mvP170: ℕ → Fin 2 → MvPolynomial (Fin 3) ℤ
  | 0 => ![X 1, 1]
  | _ + 1 => ![X 0, X 1]
/-- 逐分支定义arRoth34 -/
def arRoth34 (K g: ℕ): ℕ → Fin 2 → ℕ
  | 0 => ![K, 0]
  | _ + 1 => ![g, g]
/-- 逐分支定义arRoth18 -/
def arRoth18 (γ₀ γ₁: ℝ): ℕ → ℝ
  | 0 => γ₀
  | _ + 1 => γ₁
/-- 要求存在P满足不等条件 -/
def NullSF4 (p: ℕ) [Fact p.Prime] (n k K h: ℕ) (F: MvPolynomial (Fin 2) ℤ) (x y: ℤ) (τ: Fin 3 → ℝ)
    (γ₀ γ₁: ℝ): Prop :=
  ∃ P ∈ null p (ResGeo.PFC p) n k (fun j => aeval (aevalId p (fun _: Fin 3 => n) (ResGeo.PFC p)) (mvPAux116 F j)) τ
      (arRoth18 γ₀ γ₁)
      (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvP170 j f))^arRoth34 K (3 * h) j f) 2,
    ev (ResGeo.PFC p) (fun _: Fin 3 => n) (wittVec2 p (ResGeo.PFC p) (matA65 F x y)) P ≠ 0
/-- 要求存在D满足有界条件 -/
def MvPLog (n d k K h e t₀: ℕ) (κ: ℝ): Prop :=
  ∀ F: MvPolynomial (Fin 2) ℤ, IsHomSquarefree d F → optionLeftEqEval2 F 1 0 ≠ 0 →
  ∃ D: ℤ, D ≠ 0 ∧ intHt D ≤ k * (1 + Real.log (IsOpenIsConnected F)) ∧
  ∀ x y: ℤ, 0 < x → 0 < y → IsCoprime x y → optionLeftEqEval2 F x y ≠ 0 →
  ∀ (p: ℕ) (_: Fact p.Prime), k < p → ¬ (p: ℤ) ∣ x * y * D →
  ∀ (lam s: ℝ) (τ: Fin 3 → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 →
    τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
    NullSF4 p n k K h F x y τ (lam * ((1 + s) * (K + e) - κ * ((t₀: ℝ) - 1))) (lam * (4 * h * (1 + s)))
/-- 定义ArRoth8 -/
def ArRoth8 (n d k K h e t₀: ℕ) (κ: ℝ): Prop :=
  1 ≤ t₀ ∧ 1 ≤ h ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧ 0 ≤ κ ∧
    κ * ((t₀: ℝ) - 1) ≤ K + e + 1 ∧ (e: ℝ) + 1 + 4 * ((d: ℝ) + 2) / k ≤ κ * ((t₀: ℝ) - 1)
/-- 验证二元型值的DerLam2 -/
def AdmMvP (adm: ℕ → ℕ → ℝ → Prop) (C: ℕ → ℕ → ℕ → ℕ): Prop :=
  ∀ n d t: ℕ, 2 ≤ n → 3 ≤ d → ∀ κ: ℝ, adm n d κ → 1 / ((t: ℝ) + 1) ≤ d - κ →
    ∀ F: MvPolynomial (Fin 2) ℤ, IsHomSquarefree d F → DerLam2 d κ (1 / ((t: ℝ) + 1)) (C n d t) F
/-- 用对数控制积 -/
def IsCoprimeLog3 (d: ℕ) (κ C: ℝ) (F: MvPolynomial (Fin 2) ℤ): Prop :=
  ∀ x y: ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x → optionLeftEqEval2 F x y ≠ 0 →
    C * (1 + Real.log (IsOpenIsConnected F)) ≤ Real.log (min x y: ℝ) →
    ((d: ℝ) - κ) * Real.log (min x y: ℝ) < Real.log |(optionLeftEqEval2 F x y: ℝ)|
/-- 验证二元型值的IsCoprimeLog3 -/
def MvP10: Prop :=
  ∀ (n d k K h e t₀ J₀ Q: ℕ) (κ: ℝ), 3 ≤ d → ArRoth8 n d k K h e t₀ κ → MvPLog n d k K h e t₀ κ →
    IntegerPrimeVanishingCriterion (Fin 3) Unit (Fin 2) n 2 k J₀ Q →
    ∀ F: MvPolynomial (Fin 2) ℤ, IsHomSquarefree d F → optionLeftEqEval2 F 1 0 ≠ 0 → IsCoprimeLog3 d κ (arRoth10 J₀ Q k) F
/-- 要求DerLam2 d κ 0 (arRoth20 C d) F -/
def MvP9: Prop :=
  ∀ (d C: ℕ) (κ: ℝ), 3 ≤ d →
    (∀ F: MvPolynomial (Fin 2) ℤ, IsHomSquarefree d F → optionLeftEqEval2 F 1 0 ≠ 0 → IsCoprimeLog3 d κ C F) →
    ∀ F: MvPolynomial (Fin 2) ℤ, IsHomSquarefree d F → DerLam2 d κ 0 (arRoth20 C d) F
/-- 要求RothThresholds (logA40 C) -/
def Log13: Prop := ∀ C: ℕ → ℕ → ℕ → ℕ, BinFmBd C → RothThresholds (logA40 C)
end Arithmetic.Roth
end
end
end

/- P.M74725 -/
section
section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth
/-- 取expTheorem为(N+S+4)^(2*S+2) -/
def expTheorem (S N: ℕ): ℕ := (N + S + 4)^(2 * S + 2)
/-- 用和定义arRoth53 -/
def arRoth53 (n d t: ℕ): ℕ := expTheorem (2 * (n - 1)) (arRoth13 n d t) + arRoth12 n d t + 4 * n
/-- 用和定义arRoth30 -/
def arRoth30 (n d t: ℕ): ℕ := 6 * arRoth53 n d t + arRoth13 n d t + 8 * (d + 2)
/-- 要求存在K满足各项条件 -/
def AdmH (k: ℕ → ℕ → ℕ → ℕ) (adm: ℕ → ℕ → ℝ → Prop): Prop :=
  ∀ n d t: ℕ, 2 ≤ n → 3 ≤ d → ∀ κ: ℝ, adm n d κ → 1 / ((t: ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀: ℕ, ArRoth8 n d (k n d t) K h e t₀ (κ + 1 / ((t: ℝ) + 1)) ∧
      MvPLog n d (k n d t) K h e t₀ (κ + 1 / ((t: ℝ) + 1))
end ExpBd.RothTheorem
end
end

/- P.M75506 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 取arRoth2为n -/
abbrev arRoth2 (n: ℕ): Fin 2 → ℕ := fun _ => n
/-- 用和定义wittSF -/
def wittSF (p: ℕ) [Fact p.Prime] (n: ℕ) (α β: WittVector p (ResGeo.PFC p)) :
    WittVector p (psIdl (ResGeo.PFC p) (arRoth2 n)) :=
  WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (arRoth2 n))) α * aevalId p (arRoth2 n)
      (ResGeo.PFC p) 0 +
    WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (arRoth2 n))) β * aevalId p (arRoth2 n)
        (ResGeo.PFC p) 1
/-- 指定变量的代数求值 -/
def wittSF2 (p: ℕ) [Fact p.Prime] (n: ℕ) (F: MvPolynomial (Fin 2) ℤ): WittVector p
    (psIdl (ResGeo.PFC p) (arRoth2 n)) :=
  aeval (aevalId p (arRoth2 n) (ResGeo.PFC p)) F
/-- 取生成理想 -/
def idealDep2 {ι: Type} (p: ℕ) [Fact p.Prime] (K: Type) [Field K] (dep: ι → ℕ) (n: ℕ)
    (f: WittVector p (psIdl K dep)) (t: ℝ): Ideal (psIdl K dep) :=
  Ideal.span
      ((smDep3 p (fun _: Unit => n) K 1 t).map
      (ev K (fun _: Unit => n) (fun _ => f)).toLinearMap: Set (psIdl K dep))
/-- 用重标号定义sf48 -/
def sf48 (p: ℕ) [Fact p.Prime] (n: ℕ): psIdl (ResGeo.PFC p)
    (arRoth2 n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p) (fun _: Fin 3 => n) :=
  rename fun v => (⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩: inrE (fun _: Fin 3 => n))
/-- 指定变量的代数求值 -/
def mvPAux33 (p: ℕ) [Fact p.Prime] (n: ℕ) (F: MvPolynomial (Fin 2) ℤ) :
    Pt p Unit (psIdl (ResGeo.PFC p) fun _: Fin 3 => n) :=
  fun j => aeval (aevalId p (fun _: Fin 3 => n) (ResGeo.PFC p)) (mvPAux116 F j)
/-- 要求存在D满足有界条件 -/
def MvPAr3: Prop :=
  ∀ (d: ℕ) (F: MvPolynomial (Fin 2) ℤ), 1 ≤ d → IsHomSquarefree d F → optionLeftEqEval2 F 1 0 ≠ 0 →
    ∃ D: ℤ, D ≠ 0 ∧ Arithmetic.intHt D ≤ (2 * d)^3 * (1 + Real.log (IsOpenIsConnected F)) ∧ ∀ (p: ℕ) [Fact p.Prime], ¬
        (p: ℤ) ∣ D →
      ¬ (p: ℤ) ∣ optionLeftEqEval2 F 1 0 ∧ Squarefree (MvPolynomial.map (Int.castRingHom (ResGeo.PFC p)) F)
/-- 要求存在α满足各项条件 -/
def PrMvP52: Prop :=
  ∀ (p: ℕ) [Fact p.Prime] (n d: ℕ) (F: MvPolynomial (Fin 2) ℤ), 1 ≤ d → F.IsHomogeneous d →
    ¬ (p: ℤ) ∣ optionLeftEqEval2 F 1 0 → Squarefree (MvPolynomial.map (Int.castRingHom (ResGeo.PFC p)) F) →
    ∃ α β: Fin d → WittVector p (ResGeo.PFC p),
        (∀ j < n, (wittSF2 p n F).coeff j = (∏ i, wittSF p n (α i) (β i)).coeff j) ∧
      (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j →
          (α i * β j - α j * β i).coeff 0 ≠ 0
/-- 要求存在Q满足各项条件 -/
def PrVec36 (n d e ν: ℕ): Prop :=
  ∀ (p: ℕ) [Fact p.Prime] (α β: Fin d → WittVector p (ResGeo.PFC p)),
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
    ∃ Q: psIdl (ResGeo.PFC p) (arRoth2 n), Q ≠ 0 ∧ Q ∈ smDep2 p (arRoth2 n) (ResGeo.PFC p) 1 e ∧
      ∀ i, Q ∈ idealDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF p n (α i) (β i)) ν
/-- 要求PrVec36 n d e ν -/
def Lam27: Prop :=
  ∀ (n d e ν: ℕ) (lam: ℝ), 1 ≤ n → 0 < e → 0 ≤ lam →
    (d: ℝ) * ((e: ℝ) + lam * ν + 2 * (2 + lam))^(2 * n) < (1 + lam)^n * (e: ℝ)^(2 * n) →
        PrVec36 n d e ν
/-- 要求积属于idealDep2 -/
def PrVec32: Prop :=
  ∀ (p: ℕ) [Fact p.Prime] (n d t: ℕ) (α β: Fin d → WittVector p (ResGeo.PFC p))
    (Q: psIdl (ResGeo.PFC p) (arRoth2 n)) (E: ℝ), 1 ≤ n → 1 ≤ d →
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
        (∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0) →
    Q ∈ smDep2 p (arRoth2 n) (ResGeo.PFC p) 1 E →
    (∀ i, Q ∈ idealDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF p n (α i) (β i)) t) →
    grpOver p (arRoth2 n) (ResGeo.PFC p) (X 1)^((d - 1) * (n + 2) * (t + 1)) * Q ∈
      idealDep2 p (ResGeo.PFC p) (arRoth2 n) n (∏ i, wittSF p n (α i) (β i)) t
/-- 要求D属于idealDep2 -/
def PrVec31: Prop :=
  ∀ (p: ℕ) [Fact p.Prime] (n: ℕ) (α β: WittVector p (ResGeo.PFC p))
      (Q: psIdl (ResGeo.PFC p) (arRoth2 n))
    (ν c: ℝ) (I: ProjH (arRoth2 n)), Q ∈ idealDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF p n α β) ν →
        idlEqP p 1 I ≤ c →
    D p (ResGeo.PFC p) I Q ∈ idealDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF p n α β) (ν - c)
/-- 要求存在h满足有界条件 -/
def PrP115: Prop :=
  ∀ (n N₁: ℕ) (p: ℕ) [Fact p.Prime], 1 ≤ n → expTheorem (2 * (n - 1)) N₁ < p →
    ∀ (K: Type) [Field K] [CharP K p] (Q: psIdl K (arRoth2 n)) (γ: ℝ), Q ≠ 0 →
        Q ∈ smDep2 p (arRoth2 n) K 1 γ → γ ≤ N₁ →
      ∃ (h: MvPolynomial (Fin 2) K) (δ: ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
        δ ≤ expTheorem (2 * (n - 1)) N₁ ∧ grpOver p (arRoth2 n) K h ∈ idealDep p (4 * n - 1) Q
/-- 定义MvPIsHom54 -/
def MvPIsHom54: Prop :=
  ∀ (K: Type) [Field K] (h: MvPolynomial (Fin 2) K) (δ H: ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ H →
    (∃ a b: MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1)^(2 * H) = a * (X 1^(H - δ) * h) + b * X 1^(3 * H)) ∧
    (∃ a b: MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1)^(2 * H) = a * (X 1^(H - δ) * h) + b * X 0^(3 * H))
/-- 要求存在P满足归属条件 -/
def PrMvP36: Prop :=
  ∀ (p: ℕ) [Fact p.Prime] (n d k t: ℕ) (F: MvPolynomial (Fin 2) ℤ)
      (A: psIdl (ResGeo.PFC p) (arRoth2 n))
    (E κ lam s: ℝ) (τ: Fin 3 → ℝ), 1 ≤ n → F.IsHomogeneous d → A ∈ smDep2 p (arRoth2 n)
        (ResGeo.PFC p) 1 E →
    E ≤ k → A ∈ idealDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF2 p n F) t → 0 ≤ κ → 0 ≤ lam → 0 ≤ s →
    0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 → τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤
        (d * (1 + s) - κ) * lam →
    ∃ P ∈ smDep p (fun _: Fin 3 => n) (ResGeo.PFC p) 1 k ⊓
        smDep p (fun _: Fin 3 => n) (ResGeo.PFC p) τ (lam * ((1 + s) * E - κ * ((t: ℝ) - 1))),
      sf48 p n A - P ∈ sm15 p (ResGeo.PFC p) n k (mvPAux33 p n F) * smDep p
          (fun _: Fin 3 => n) (ResGeo.PFC p) 1 E
/-- 要求多项式法中ev非零 -/
def PrMvP55: Prop :=
  ∀ (p: ℕ) [Fact p.Prime] (n H: ℕ) (F: MvPolynomial (Fin 2) ℤ) (x y: ℤ), 1 ≤ n → ¬
      (p: ℤ) ∣ x * y →
    ev (ResGeo.PFC p) (fun _: Fin 3 => n) (wittVec2 p (ResGeo.PFC p) (matA65 F x y))
      (grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p) (X 0 * X 1)^(2 * H)) ≠ 0
/-- 定义ExpTheorem -/
def ExpTheorem (n d k K h e t₀ ν: ℕ): Prop :=
  1 ≤ n ∧ t₀ + 4 * n ≤ ν + 1 ∧ (d - 1) * (n + 2) * (t₀ + 1) ≤ K ∧
    expTheorem (2 * (n - 1)) e + K + 4 * n ≤ h ∧
    5 * h + e ≤ k ∧ (2 * d)^3 ≤ k
/-- 要求存在K满足有界条件 -/
def Lam25: Prop :=
  ∀ n d t: ℕ, 2 ≤ n → 3 ≤ d → ∀ κ: ℝ, IsRothAdmissible n d κ → 1 / ((t: ℝ) + 1) ≤ d - κ →
    ∃ (K h e t₀ ν: ℕ) (lam: ℝ), ArRoth8 n d (arRoth30 n d t) K h e t₀ (κ + 1 / ((t: ℝ) + 1)) ∧
      ExpTheorem n d (arRoth30 n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d: ℝ) * ((e: ℝ) + lam * ν + 2 * (2 + lam))^(2 * n) < (1 + lam)^n * (e: ℝ)^(2 * n)
/-- 要求MvPLog n d k K h e t₀ κ -/
def ExpTheorem2: Prop :=
  MvPAr3 → PrMvP52 → PrVec32 → PrVec31 →
      PrP115 → MvPIsHom54 → PrMvP36 → PrMvP55 →
    ∀ (n d k K h e t₀ ν: ℕ) (κ: ℝ), 3 ≤ d → 0 ≤ κ → ExpTheorem n d k K h e t₀ ν →
        PrVec36 n d e ν →
      MvPLog n d k K h e t₀ κ
/-- 推出AdmH arRoth30 IsRothAdmissible -/
theorem admH3 (hP: Lam25) (h5 :
    Lam27)
    (hA: ExpTheorem2) (h1: MvPAr3) (h2: PrMvP52)
    (h4: PrVec32) (h6Aux: PrVec31) (h7: PrP115)
        (h8Aux: MvPIsHom54) (h9Aux: PrMvP36) (h10Aux: PrMvP55) :
    AdmH arRoth30 IsRothAdmissible := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 h6Aux h7 h8Aux h9Aux h10Aux n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν lam hA'.1 he hl hc)⟩
end ExpBd.RothTheorem
end
end
end

/- P.M46983 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 推出P∈smDep p dep K ω γ' -/
private theorem strictWeightMemDep {ι: Type} {p: ℕ} [Fact p.Prime] {K: Type} [Field K]
    {dep: ι → ℕ} {ω: ι → ℝ}
    {γ γ': ℝ} {P: psIdl K dep} (hP: P ∈ smDep2 p dep K ω γ) (h: γ ≤ γ'): P ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp2.1 hP a ha).le.trans h
/-- 推出P∈smDep p dep K ω γ' -/
private theorem qMemDep3 {ι: Type} {p: ℕ} [Fact p.Prime] {K: Type} [Field K] {dep: ι → ℕ}
    {ω: ι → ℝ}
    {γ γ': ℝ} {P: psIdl K dep} (hP: P ∈ smDep p dep K ω γ) (h: γ ≤ γ'): P ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hP a ha).trans h
/-- 组合inrE数据得到elimInr52 -/
private def elimInr52 (n: ℕ) (v: inrE (arRoth2 n)): inrE (fun _: Fin 3 => n) :=
    ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩
/-- 由同余性证elimInr52 n为单射 -/
private theorem injInr7 (n: ℕ): Function.Injective (elimInr52 n) := by
  rintro ⟨⟨i, j⟩, hvAux⟩ ⟨⟨i', j'⟩, hw⟩ h
  have h1: (Fin.castSucc i, j) = (Fin.castSucc i', j') := congrArg Subtype.val h
  have hi: i = i' := Fin.castSucc_injective _ (congrArg Prod.fst h1)
  have hj: j = j' := congrArg Prod.snd h1
  subst hi hj
  rfl
/-- 化简证sf48 p n P属于smDep -/
private theorem smDepMem28 {p: ℕ} [Fact p.Prime] {n: ℕ} {γ: ℝ}
    {P: psIdl (ResGeo.PFC p) (arRoth2 n)}
    (hP: P ∈ smDep p (arRoth2 n) (ResGeo.PFC p) 1 γ) :
    sf48 p n P ∈ smDep p (fun _: Fin 3 => n) (ResGeo.PFC p) 1 γ := by
  refine depIffSupp.2 fun a ha => ?_
  have hs: (sf48 p n P).support = Finset.image
      (Finsupp.mapDomain (elimInr52 n)) P.support :=
    support_rename_of_injective (injInr7 n)
  rw [hs] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  have hdegAux: idlEqP p (1: Fin 3 → ℝ) (Finsupp.mapDomain (elimInr52 n) b) = idlEqP p (1: Fin 2 → ℝ) b := by
    simp only [idlEqP, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index
        (h := fun (i: inrE (fun _: Fin 3 => n)) (c: ℕ) => c • ((1: Fin 3 → ℝ) i.1.1 * natBd p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    rfl
  rw [hdegAux]
  exact depIffSupp.1 hP b hb
/-- 将grpOver化为幂 -/
private theorem depE4 {ι: Type} {p: ℕ} [Fact p.Prime] {K: Type} [Field K] {dep: ι → ℕ}
    (l: ι)
    (hl: 0 < dep l): grpOver p dep K (X l) = X (⟨(l, 0), hl⟩: inrE dep)^p^(dep l - 1) := by
  rw [grpOver, aeval_X]
  exact congrArg (· ^ p^(dep l - 1))
      (FinsuppWt.aevalIdEqZero (p := p) (A := K) (⟨(l, 0), hl⟩: inrE dep))
/-- 把sf48化为grpOver -/
private theorem grpOver44 {p: ℕ} [Fact p.Prime] {n: ℕ} (hn: 1 ≤ n)
    (g: MvPolynomial (Fin 2) (ResGeo.PFC p)) :
    sf48 p n (grpOver p (arRoth2 n) (ResGeo.PFC p) g) =
      grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p) (rename Fin.castSucc g) := by
  have hn0Aux: 0 < n := hn
  have h: (sf48 p n).comp (grpOver p (arRoth2 n) (ResGeo.PFC p)) =
      (grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p)).comp (rename Fin.castSucc) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, depE4 i hn0Aux, depE4
        (Fin.castSucc i) hn0Aux]
    exact (map_pow (sf48 p n) _ _).trans
        (congrArg (· ^ p^(n - 1)) (rename_X (elimInr52 n) _))
  exact DFunLike.congr_fun h g
/-- 将idlEqP化为积 -/
private theorem finsuppEqMul {ι: Type} {p: ℕ} {dep: ι → ℕ} (ω: ι → ℝ) (v: inrE dep) (m: ℕ) :
    idlEqP p ω (Finsupp.single v m) = m * (ω v.1.1 * natBd p v) := by
  rw [idlEqP, Finsupp.weight_apply,
    Finsupp.sum_single_index (h := fun (i: inrE dep) (c: ℕ) => c • (ω i.1.1 * natBd p i))
        (zero_smul _ _), nsmul_eq_mul]
/-- 清分母证grpOver属于smDep2 -/
private theorem grpDep18 {p: ℕ} [Fact p.Prime] {n: ℕ} (hn: 1 ≤ n) (ω: Fin 3 → ℝ)
    (l: Fin 3) :
    grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p) (X l) ∈ smDep2 p (fun _: Fin 3 => n)
            (ResGeo.PFC p) ω (ω l) := by
  have hn0Aux: 0 < n := hn
  have hb: grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p) (X l) =
      monomial (Finsupp.single (⟨(l, 0), hn0Aux⟩: inrE (fun _: Fin 3 => n)) (p^(n - 1))) 1 := by
    rw [depE4 l hn0Aux]
    exact X_pow_eq_monomial
  refine depIffSupp2.2 fun a ha => ?_
  rw [hb] at ha
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  refine (finsuppEqMul ω _ _).trans ?_
  have hp: (p: ℝ) ≠ 0 := by exact_mod_cast (Fact.out: p.Prime).ne_zero
  have hpn: (p: ℝ)^n = (p: ℝ)^(n - 1) * p := by
    rw [← pow_succ]
    congr 1
    omega
  show ((p^(n - 1): ℕ): ℝ) * (ω l * ((p: ℝ)^(0 + 1) / (p: ℝ)^n)) = ω l
  rw [Nat.cast_pow, zero_add, pow_one, hpn]
  field_simp
/-- 整数运算证grpOver属于smDep -/
private theorem grpDep19 {p: ℕ} [Fact p.Prime] {n: ℕ}
    (hn: 1 ≤ n) {g: MvPolynomial (Fin 2) (ResGeo.PFC p)}
    {m: ℕ} (hg: g.totalDegree ≤ m): grpOver p (arRoth2 n) (ResGeo.PFC p) g ∈ smDep p (arRoth2 n)
        (ResGeo.PFC p) 1 m := by
  rw [← sum_homogeneousComponent g, map_sum]
  refine Submodule.sum_mem _ fun i hi => strictWeightMemDep
    (grpDep (fun _ => hn) (homogeneousComponent_isHomogeneous i g)) ?_
  have := Finset.mem_range.1 hi
  exact_mod_cast (by omega: i ≤ m)
/-- 导数理想中有M*N≤P*Q -/
private theorem mulBd98 {R A: Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {M N P Q: Submodule R A}
    (h₁: M ≤ P) (h₂: N ≤ Q): M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)
/-- 改写证N*c属于积 -/
private theorem mulMemDep6 {p: ℕ} [Fact p.Prime] {K: Type} [Field K] {n: ℕ}
    {M: Submodule K (psIdl K fun _: Fin 3 => n)} {a b: ℝ} {N c: psIdl K fun _: Fin 3 => n}
    (hN: N ∈ M * smDep p (fun _: Fin 3 => n) K 1 a) (hc: c ∈ smDep p (fun _: Fin 3 => n) K 1 b) :
    N * c ∈ M * smDep p (fun _: Fin 3 => n) K 1 (a + b) := by
  have h: M * smDep p (fun _: Fin 3 => n) K 1 a * smDep p (fun _: Fin 3 => n) K 1 b ≤
      M * smDep p (fun _: Fin 3 => n) K 1 (a + b) := by
    rw [mul_assoc]
    exact mulBd98 le_rfl (Submodule.mul_le.2 fun x hx y hy => mulDep hx hy)
  exact h (Submodule.mul_mem_mul hN hc)
/-- 转换数域，比较sm15在k和k'处 -/
private theorem smBd19 {p: ℕ} [Fact p.Prime] {K: Type} [Field K] {n k k': ℕ}
    (r: Pt p Unit (psIdl K fun _: Fin 3 => n)) (h: k ≤ k'): sm15 p K n k r ≤ sm15 p K n k' r := by
  refine Submodule.map_mono (inf_le_inf_left _ fun x hx => qMemDep3 hx ?_)
  exact_mod_cast h
/-- 对hspanA归纳证幂属于null -/
theorem grpNull (hB: MvPIsHom54) {p: ℕ} [Fact p.Prime] {n k K e H δ: ℕ}
    {c lam s γ₀: ℝ}
    {F: MvPolynomial (Fin 2) ℤ} {Q: psIdl (ResGeo.PFC p) (arRoth2 n)}
        {f: MvPolynomial (Fin 2) (ResGeo.PFC p)}
    {τ: Fin 3 → ℝ} (hn: 1 ≤ n) (rEqZero: f ≠ 0) (hf: f.IsHomogeneous δ) (hδ: δ + K ≤ H)
        (hk: 5 * H + e ≤ k)
    (hQ: Q ∈ smDep2 p (arRoth2 n) (ResGeo.PFC p) 1 e)
        (valSr116: grpOver p (arRoth2 n) (ResGeo.PFC p) f ∈ idealDep p c Q)
    (h0: ∀ I: ProjH (arRoth2 n), idlEqP p 1 I ≤ c →
      ∃ P ∈ null p (ResGeo.PFC p) n k (mvPAux33 p n F) τ (arRoth18 γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvP170 j f))^arRoth34 K
          (3 * H) j f) 1,
        sf48 p n
            (grpOver p (arRoth2 n) (ResGeo.PFC p) (X 1)^K * D p (ResGeo.PFC p) I Q) - P ∈
          sm15 p (ResGeo.PFC p) n (K + e) (mvPAux33 p n F) * smDep p (fun _: Fin 3 => n)
              (ResGeo.PFC p) 1 (K + e))
    (inl57: τ 0 ≤ (1 + s) * lam) (hτ1: τ 1 ≤ (1 + s) * lam) :
    grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p) (X 0 * X 1)^(2 * H) ∈
      null p (ResGeo.PFC p) n k (mvPAux33 p n F) τ (arRoth18 γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvP170 j f))^arRoth34 K
          (3 * H) j f) 2 := by
  have hValueEqZero_15: (5 * H + e: ℝ) ≤ k := by exact_mod_cast hk
  have hH: (0: ℝ) ≤ H := Nat.cast_nonneg H
  have he: (0: ℝ) ≤ e := Nat.cast_nonneg e
  have hEqAux: ∀ ω: Fin 3 → ℝ, grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p) (X 0 * X 1)^(2 * H) ∈
      smDep2 p (fun _: Fin 3 => n) (ResGeo.PFC p) ω (((2 * H: ℕ): ℝ) * (ω 0 + ω 1)) := fun ω => by
    rw [map_mul]
    exact powDep2 (mulDep3 (grpDep18 hn ω 0) (grpDep18 hn ω 1)) _
  have core: ∀ a: MvPolynomial (Fin 2) (ResGeo.PFC p), a.totalDegree ≤ 4 * H →
      sf48 p n (grpOver p (arRoth2 n) (ResGeo.PFC p) (a * (X 1^(H - δ) * f))) ∈
        (sm15 p (ResGeo.PFC p) n k (mvPAux33 p n F) ⊔
          null p (ResGeo.PFC p) n k (mvPAux33 p n F) τ (arRoth18 γ₀ (lam * (4 * H * (1 + s))))
              (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvP170 j f))^arRoth34
              K (3 * H) j f) 1) *
          smDep p (fun _: Fin 3 => n) (ResGeo.PFC p) 1 k := by
    intro a ha
    have hfe: grpOver p (arRoth2 n) (ResGeo.PFC p) f ∈ smDep2 p (arRoth2 n) (ResGeo.PFC p) 1 δ :=
      grpDep (fun _ => hn) hf
    have hspanA := rMemSm hQ hfe valSr116
    set c₀ := grpOver p (arRoth2 n) (ResGeo.PFC p) (X 1^(H - δ) * a) with hc₀
    have heq: grpOver p (arRoth2 n) (ResGeo.PFC p) (a * (X 1^(H - δ) * f)) = c₀ * grpOver p (arRoth2 n)
        (ResGeo.PFC p) f := by
      rw [hc₀, ← map_mul]
      congr 1
      ring
    rw [heq]
    generalize grpOver p (arRoth2 n) (ResGeo.PFC p) f = B at hspanA ⊢
    induction hspanA using Submodule.span_induction with
    | zero => rw [mul_zero c₀, map_zero (sf48 p n)]; exact Submodule.zero_mem _
    | add x y _ _ hx hy
        => rw [mul_add c₀ x y, map_add (sf48 p n)]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx
        => rw [mul_smul_comm r c₀ x, map_smul
        (sf48 p n)]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨I, hI, A, hA, rfl⟩ := hx
      obtain ⟨P, hP, hR⟩ := h0 I hI
      set C := sf48 p n (grpOver p (arRoth2 n) (ResGeo.PFC p) (X 1^(H - δ - K) * a) * A)
          with hC
      have hpowA: (X 1: MvPolynomial (Fin 2) (ResGeo.PFC p))^(H - δ) = X 1^K * X 1 ^
          (H - δ - K) := by
        rw [← pow_add]
        congr 1
        omega
      have hsplit: sf48 p n (c₀ * (D p (ResGeo.PFC p) I Q * A)) =
          sf48 p n (grpOver p (arRoth2 n) (ResGeo.PFC p) (X 1)^K * D p (ResGeo.PFC p) I Q)
              * C := by
        rw [hC, ← map_mul (sf48 p n), hc₀, hpowA]
        refine congrArg (sf48 p n) ?_
        simp only [map_mul, map_pow]
        ring
      have connectedIn2: C ∈ smDep p (fun _: Fin 3 => n) (ResGeo.PFC p) 1 ((5 * H - K: ℕ): ℝ) := by
        refine smDepMem28
            (qMemDep3 (mulDep (grpDep19 hn (m := H - δ - K + 4 * H) ?_) hA) ?_)
        · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ha)
        · rw [← Nat.cast_add]
          exact Nat.cast_le.2 (by omega)
      rw [hsplit, ← sub_add_cancel
          (sf48 p n
          (grpOver p (arRoth2 n) (ResGeo.PFC p) (X 1)^K * D p (ResGeo.PFC p) I Q)) P, add_mul _ P C]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := mulMemDep6 hR connectedIn2
        have h2: sm15 p (ResGeo.PFC p) n (K + e) (mvPAux33 p n F) * smDep p
            (fun _: Fin 3 => n) (ResGeo.PFC p) 1
            ((K: ℝ) + e + ((5 * H - K: ℕ): ℝ)) ≤
            sm15 p (ResGeo.PFC p) n k (mvPAux33 p n F) * smDep p (fun _: Fin 3 => n)
                (ResGeo.PFC p) 1 k :=
          mulBd98 (smBd19 _ (by omega)) fun x hx => qMemDep3 hx (by
            have: K + e + (5 * H - K) ≤ k := by omega
            exact_mod_cast this)
        exact mulBd98 le_sup_left le_rfl (h2 h1)
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_right hP) (qMemDep3 connectedIn2 ?_)
        have: 5 * H - K ≤ k := by omega
        exact_mod_cast this
  obtain ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩ := hB (ResGeo.PFC p) f δ H rEqZero hf
      (by omega)
  have place: ∀ (w: Fin 2) (a b: MvPolynomial (Fin 2) (ResGeo.PFC p)), a.totalDegree ≤ 4 * H →
      b.totalDegree ≤ 4 * H → (X 0 * X 1)^(2 * H) = a * (X 1^(H - δ) * f) + b * X w^(3 * H) →
      grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p) (X 0 * X 1)^(2 * H) ∈
        (Submodule.span
            (ResGeo.PFC p)
            {grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p) (X (Fin.castSucc w))^(3 * H)} ⊔
          sm15 p (ResGeo.PFC p) n k (mvPAux33 p n F) ⊔
          null p (ResGeo.PFC p) n k (mvPAux33 p n F) τ (arRoth18 γ₀ (lam * (4 * H * (1 + s))))
              (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvP170 j f))^arRoth34
              K (3 * H) j f) 1) *
          smDep p (fun _: Fin 3 => n) (ResGeo.PFC p) 1 k := by
    intro w a b ha hb hw
    have hE: grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p) (X 0 * X 1)^(2 * H) =
        sf48 p n (grpOver p (arRoth2 n) (ResGeo.PFC p) (a * (X 1^(H - δ) * f))) +
          grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p) (X (Fin.castSucc w))^(3 * H) *
            sf48 p n (grpOver p (arRoth2 n) (ResGeo.PFC p) b) := by
      have e1: grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p) (X 0 * X 1)^(2 * H) =
          sf48 p n (grpOver p (arRoth2 n) (ResGeo.PFC p) ((X 0 * X 1)^(2 * H))) := by
        rw [grpOver44 hn]
        simp
      have e2: sf48 p n (grpOver p (arRoth2 n) (ResGeo.PFC p) (X w^(3 * H))) =
          grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p) (X (Fin.castSucc w))^(3 * H) := by
        rw [grpOver44 hn]
        simp
      rw [e1, hw, map_add, map_add, map_mul (grpOver p (arRoth2 n) (ResGeo.PFC p)) b, map_mul
          (sf48 p n), e2]
      ring
    rw [hE]
    refine Submodule.add_mem _
        (mulBd98 (sup_le_sup_right le_sup_right _) le_rfl (core a ha)) ?_
    refine Submodule.mul_mem_mul
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (smDepMem28 (qMemDep3 (grpDep19 hn hb) ?_))
    have: 4 * H ≤ k := by omega
    exact_mod_cast this
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩)
  · refine strictWeightMemDep (hEqAux 1) ?_
    simp only [Pi.one_apply]
    push_cast
    nlinarith
  · refine strictWeightMemDep (hEqAux τ) ?_
    show ((2 * H: ℕ): ℝ) * (τ 0 + τ 1) ≤ lam * (4 * H * (1 + s))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add inl57 hτ1) (by positivity: (0: ℝ) ≤ 2 * H)]
  · refine (Submodule.mem_iInf _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · have h := place 0 a' b' ha' hb' hab'
      have hU: grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p)
          (MvPolynomial.map (Int.castRingHom _) (mvP170 1 0)) ^
          arRoth34 K (3 * H) 1 0 = grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p) (X (Fin.castSucc 0)) ^
              (3 * H) := by
        show grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p)
            (MvPolynomial.map (Int.castRingHom _) (X 0))^(3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have h := place 1 a b ha hb hab
      have hU: grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p)
          (MvPolynomial.map (Int.castRingHom _) (mvP170 1 1)) ^
          arRoth34 K (3 * H) 1 1 = grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p) (X (Fin.castSucc 1)) ^
              (3 * H) := by
        show grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p)
            (MvPolynomial.map (Int.castRingHom _) (X 1))^(3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
end ExpBd.RothTheorem
end
end
end

/- P.M27913 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 化简证f换成g不改变idealDep2 -/
private theorem dep80 {ι: Type} {p: ℕ} [Fact p.Prime] {K: Type} [Field K]
    {dep: ι → ℕ}
    {n: ℕ} {f g: WittVector p (psIdl K dep)} (h: ∀ j < n, f.coeff j = g.coeff j) (t: ℝ) :
    idealDep2 p K dep n f t = idealDep2 p K dep n g t := by
  have he: ev K (fun _: Unit => n) (fun _ => f) = ev K (fun _: Unit => n) (fun _ => g) :=
    MvPolynomial.algHom_ext fun v => by
      simp only [ev, aeval_X]
      exact h v.1.2 v.2
  rw [idealDep2, idealDep2, he]
/-- 推出Q∈smDep p dep K ω γ' -/
private theorem smallerWeightMemDep {ι: Type} {p: ℕ} [Fact p.Prime] {K: Type} [Field K] {dep: ι → ℕ}
    {ω: ι → ℝ} {γ γ': ℝ} (h: γ ≤ γ') {Q: psIdl K dep}
        (hQ: Q ∈ smDep p dep K ω γ): Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 转换数域，比较sm15在k和k'处 -/
private theorem smBd19Roth {ι κ: Type} {p: ℕ} [Fact p.Prime] {K: Type} [Field K] {n k k': ℕ}
    (r: Pt p κ (psIdl K fun _: ι => n)) (h: k ≤ k'): sm15 p K n k r ≤ sm15 p K n k' r := by
  have hk: (k: ℝ) ≤ k' := by exact_mod_cast h
  exact Submodule.map_mono (inf_le_inf_left _ fun x hx => smallerWeightMemDep hk hx)
/-- 导数理想中有M*N≤M'*N' -/
private theorem mulBd86 {ι: Type} {K: Type} [Field K] {dep: ι → ℕ}
    {M N M' N': Submodule K (psIdl K dep)}
    (hM: M ≤ M') (hN: N ≤ N'): M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ hm _ hx => Submodule.mul_mem_mul (hM hm) (hN hx)
/-- 将sf48化为幂 -/
private theorem grpOver32 {p: ℕ} [Fact p.Prime] {n: ℕ} (K: ℕ) :
    sf48 p n (grpOver p (arRoth2 n) (ResGeo.PFC p) (X 1)^K) =
      grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p) (X 1)^K := by
  have hu: sf48 p n ((aevalId p (arRoth2 n) (ResGeo.PFC p) 1).coeff 0) =
      (aevalId p (fun _: Fin 3 => n) (ResGeo.PFC p) 1).coeff 0 := by
    have := congrArg (fun w => WittVector.coeff w 0)
      (SigDep.wittEqEval (p := p) (K := ResGeo.PFC p) (φ := Fin.castSucc)
        (dep := fun _: Fin 3 => n) (natural37 := arRoth2 n) (fun _ => rfl) 1)
    simp only [WittVector.map_coeff] at this
    exact this
  rw [map_pow, grpOver, grpOver, aeval_X, aeval_X, map_pow, hu]
/-- 选取P满足归属条件 -/
theorem grpSm5 (hS: PrMvP36) (h6Aux: PrVec32)
    (h5: PrVec31) {p: ℕ} [Fact p.Prime]
    {n d k K g e t₀ ν: ℕ} {κ lam s γ₁: ℝ} {F: MvPolynomial (Fin 2) ℤ}
    {α β: Fin d → WittVector p (ResGeo.PFC p)} {Q: psIdl (ResGeo.PFC p) (arRoth2 n)} {τ: Fin 3 → ℝ}
    (hn: 1 ≤ n) (hd: 1 ≤ d) (hF: F.IsHomogeneous d)
    (dep134: ∀ j < n, (wittSF2 p n F).coeff j = (∏ i, wittSF p n (α i) (β i)).coeff j)
    (hprim: ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind: ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ: Q ∈ smDep2 p (arRoth2 n) (ResGeo.PFC p) 1 e)
    (hQMemSF: ∀ i, Q ∈ idealDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF p n (α i) (β i)) ν)
    (hK: (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk: K + e ≤ k) (hκ: 0 ≤ κ) (hlam: 0 ≤ lam)
        (hs: 0 ≤ s)
    (inl57: 0 ≤ τ 0) (hAddBd31: τ 0 ≤ (1 + s) * lam) (hτ1: 0 ≤ τ 1) (hAddBd30: τ 1 ≤ (1 + s) * lam)
    (hτ2: 0 ≤ τ 2) (hAddBd34: τ 2 ≤ (d * (1 + s) - κ) * lam)
    (I: ProjH (arRoth2 n)) (hI: (t₀: ℝ) + idlEqP p 1 I ≤ ν) :
    ∃ P ∈ null p (ResGeo.PFC p) n k (mvPAux33 p n F) τ
        (arRoth18 (lam * ((1 + s) * (K + e) - κ * ((t₀: ℝ) - 1))) γ₁)
            (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvP170 j f))^arRoth34 K
            g j f) 1,
      sf48 p n
          (grpOver p (arRoth2 n) (ResGeo.PFC p) (X 1)^K * D p (ResGeo.PFC p) I Q) - P ∈
        sm15 p (ResGeo.PFC p) n (K + e) (mvPAux33 p n F) * smDep p (fun _: Fin 3 => n)
            (ResGeo.PFC p) 1 (K + e) := by
  have h0: ∀ l, 1 ≤ arRoth2 n l := fun _ => hn
  have hDegOfE: 0 ≤ idlEqP p 1 I := degNonneg (fun _ => zero_le_one) I
  have hk': (K: ℝ) + e ≤ k := by exact_mod_cast hk
  have hK0: (0: ℝ) ≤ K := Nat.cast_nonneg K
  have hDl: ∀ i, D p (ResGeo.PFC p) I Q ∈
      idealDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF p n (α i) (β i)) (t₀: ℝ) := by
    intro i
    have := h5 p n (α i) (β i) Q ν ((ν: ℝ) - t₀) I (hQMemSF i) (by linarith)
    rwa [sub_sub_cancel] at this
  have hDe: D p (ResGeo.PFC p) I Q ∈ smDep2 p (arRoth2 n) (ResGeo.PFC p) 1 ((e: ℝ) - idlEqP p 1 I) :=
    depMem10 I hQ
  have hA: grpOver p (arRoth2 n) (ResGeo.PFC p) (X 1)^K * D p (ResGeo.PFC p) I Q ∈
      idealDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF2 p n F) (t₀: ℝ) := by
    rw [dep80 dep134]
    have hMulLeOne_2 := h6Aux p n d t₀ α β (D p (ResGeo.PFC p) I Q)
        ((e: ℝ) - idlEqP p 1 I) hn hd hprim hind hDe hDl
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ hMulLeOne_2
  have hIsInt: grpOver p (arRoth2 n) (ResGeo.PFC p) (X 1)^K ∈ smDep2 p (arRoth2 n) (ResGeo.PFC p) 1
      (K: ℝ) := by
    rw [← map_pow]
    exact grpDep h0 (isHomogeneous_X_pow _ _)
  have hMatNonneg := mulDep3 hIsInt hDe
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ F _ _ κ lam s τ hn hF hMatNonneg
      (by push_cast; linarith) hA hκ hlam hs
    inl57 hAddBd31 hτ1 hAddBd30 hτ2 hAddBd34
  rw [Nat.cast_add] at hP
  have hEle: (K: ℝ) + ((e: ℝ) - idlEqP p 1 I) ≤ (K: ℝ) + e := by linarith
  refine ⟨P, ?_, mulBd86 le_rfl (fun x hx => smallerWeightMemDep hEle hx) hR⟩
  have cone46: P ∈ smDep p (fun _: Fin 3 => n) (ResGeo.PFC p) 1 (k: ℝ) :=
    smallerWeightMemDep hk' (Submodule.mem_inf.1 hP).1
  have hE: (1 + s) * ((K: ℝ) + ((e: ℝ) - idlEqP p 1 I)) ≤ (1 + s) * ((K: ℝ) + e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hPDep: P ∈ smDep p (fun _: Fin 3 => n) (ResGeo.PFC p) τ
      (lam * ((1 + s) * ((K: ℝ) + e) - κ * ((t₀: ℝ) - 1))) :=
    smallerWeightMemDep (mul_le_mul_of_nonneg_left (by linarith) hlam) (Submodule.mem_inf.1 hP).2
  have frameA9: sf48 p n (D p (ResGeo.PFC p) I Q) ∈ smDep p (fun _: Fin 3 => n)
      (ResGeo.PFC p) 1 (k: ℝ) :=
    SigDep.renameSmDep (φ := Fin.castSucc) (fun _ => rfl)
      (smallerWeightMemDep (by linarith) (depIffSupp.2 fun a ha => (depIffSupp2.1 hDe a ha).le))
  have hcases: ∀ (M: Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _: Fin 3 => n))
      (u: psIdl (ResGeo.PFC p) fun _: Fin 3 => n),
      (u = grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p) (X 1)^K ∨ u = 1) →
      P ∈ (Submodule.span (ResGeo.PFC p) {u} ⊔ sm15 p (ResGeo.PFC p) n k
          (mvPAux33 p n F) ⊔ M) *
        smDep p (fun _: Fin 3 => n) (ResGeo.PFC p) 1 (k: ℝ) := by
    intro M u hu
    rcases hu with rfl | rfl
    · have h1: sf48 p n
        (grpOver p (arRoth2 n) (ResGeo.PFC p) (X 1)^K * D p (ResGeo.PFC p) I Q) ∈
          (Submodule.span (ResGeo.PFC p) {grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p) (X 1)^K} ⊔
            sm15 p (ResGeo.PFC p) n k (mvPAux33 p n F) ⊔ M) * smDep p (fun _: Fin 3 => n)
                (ResGeo.PFC p) 1 (k: ℝ) := by
        rw [map_mul, grpOver32]
        exact mulBd86 (le_sup_left.trans le_sup_left) le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) frameA9)
      have h2: sf48 p n
          (grpOver p (arRoth2 n) (ResGeo.PFC p) (X 1)^K * D p (ResGeo.PFC p) I Q) - P ∈
          (Submodule.span (ResGeo.PFC p) {grpOver p (fun _: Fin 3 => n) (ResGeo.PFC p) (X 1)^K} ⊔
            sm15 p (ResGeo.PFC p) n k (mvPAux33 p n F) ⊔ M) * smDep p (fun _: Fin 3 => n)
                (ResGeo.PFC p) 1 (k: ℝ) :=
        mulBd86
            ((smBd19Roth (mvPAux33 p n F) hk).trans (le_sup_right.trans le_sup_left))
          (fun x hx => smallerWeightMemDep (hEle.trans hk') hx) hR
      have h3 := sub_mem h1 h2
      rwa [sub_sub_cancel] at h3
    · have := Submodule.mul_mem_mul
        (Submodule.mem_span_singleton_self (1: psIdl (ResGeo.PFC p) fun _: Fin 3 => n)) cone46
      rw [one_mul] at this
      exact mulBd86 (le_sup_left.trans le_sup_left) le_rfl this
  simp only [null]
  refine Submodule.mem_sup_right
      (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨cone46, hPDep⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩)
  refine hcases _ _ ?_
  fin_cases f <;> simp [mvP170, arRoth34]
end ExpBd.RothTheorem
end
end
end

/- P.M10971 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 化简证转换数域证对数非负 -/
theorem logNonneg35 (F: MvPolynomial (Fin 2) ℤ): 0 ≤ Real.log (IsOpenIsConnected F) := by
  rcases F.support.eq_empty_or_nonempty with h | ⟨m, hm⟩
  · simp [IsOpenIsConnected, h]
  · refine Real.log_nonneg ?_
    have hc: (1: ℝ) ≤ |(F.coeff m: ℝ)| := by
      have := mem_support_iff.1 hm
      exact_mod_cast Int.one_le_abs this
    exact hc.trans
        (Finset.single_le_sum (f := fun m => |(F.coeff m: ℝ)|) (fun _ _ => abs_nonneg _) hm)
/-- 线性组合得MvPLog n d k K h e t₀ κ -/
theorem unfoldLeMu: ExpTheorem2 := by
  unfold ExpTheorem2
  intro hBad splittingFld h6Aux ofSymmApply natural54 hprim4 hRoot3 hNV n d k K h e t₀ ν κ hd hκ hA bdAux
  obtain ⟨hn, ht₀, hMidNonneg, hh, hMulEqMulLeMul, hk3⟩ := hA
  intro F hF ha
  obtain ⟨D, hD0, hHprim, hAdjMem⟩ := hBad d F (by omega) hF ha
  refine ⟨D, hD0, ?_, ?_⟩
  · refine hHprim.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [logNonneg35 F]))
    exact_mod_cast hk3
  intro x y hx hy hxy hF0 p hp hkp hpD lam s τ hlam hs inl57 hAddBd31 hτ1 hAddBd30 hτ2 hAddBd34
  have hDvdDvdRight: ¬ (p: ℤ) ∣ D := fun h' => hpD (dvd_mul_of_dvd_right h' _)
  have hpxy: ¬ (p: ℤ) ∣ x * y := fun h' => hpD (dvd_mul_of_dvd_left h' _)
  obtain ⟨ha0, hsq⟩ := hAdjMem p hDvdDvdRight
  obtain ⟨α, β, dep134, hprim, hind⟩ := splittingFld p n d F (by omega) hF.1 ha0 hsq
  obtain ⟨Q, hAevalGtElim, hQ, hQMemSF⟩ := bdAux p α β hprim
  obtain ⟨f, δ, rEqZero, hfh, hδ, hSubfldArithRoth⟩ := natural54 n e p hn (by omega) (ResGeo.PFC p) Q e hAevalGtElim hQ le_rfl
  refine ⟨grpOver p _ _ (X 0 * X 1)^(2 * h), ?_, hNV p n h F x y hn hpxy⟩
  refine grpNull hprim4 hn rEqZero hfh (by omega) hMulEqMulLeMul hQ hSubfldArithRoth (fun I hI => ?_) hAddBd31 hAddBd30
  refine grpSm5 hRoot3 h6Aux ofSymmApply hn (by omega) hF.1 dep134 hprim hind hQ hQMemSF hMidNonneg
      (by omega) hκ hlam hs
    inl57 hAddBd31 hτ1 hAddBd30 hτ2 hAddBd34 I ?_
  have h4: (t₀: ℝ) + 4 * n ≤ ν + 1 := by exact_mod_cast ht₀
  linarith
end ExpBd.RothTheorem
end
end
end

/- P.M02176 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth
/-- 展开证整数运算证n对积的封闭性 -/
theorem nLeAdd2 (n d t: ℕ): n ≤ arRoth30 n d t ∧ 3 ≤ arRoth30 n d t ∧ 4 * (d + 2) ≤ arRoth30 n d
    t := by
  unfold arRoth30 arRoth53
  generalize expTheorem (2 * (n - 1)) (arRoth13 n d t) = a
  generalize arRoth12 n d t = b
  generalize arRoth13 n d t = c
  omega
/-- 改写证环化简得DerLam2 d κ β C F -/
theorem arRoth93 {d: ℕ} {κ β C: ℝ} {F: MvPolynomial (Fin 2) ℤ}
    (h: DerLam2 d (κ + β) 0 C F) :
    DerLam2 d κ β C F := by
  intro x y hxy hm hH
  have e: (d: ℝ) - κ - β = d - (κ + β) - 0 := by ring
  rw [e]
  exact h x y hxy hm hH
/-- 用arRoth93推出AdmMvP -/
theorem binVan {adm: ℕ → ℕ → ℝ → Prop} {J₀ Q: ℕ → ℕ → ℕ}
    (hC: ∀ n d t: ℕ, 2 ≤ n → 3 ≤ d →
      IntegerPrimeVanishingCriterion (Fin 3) Unit (Fin 2) n 2 (arRoth30 n d t) (J₀ n (arRoth30 n d t)) (Q n (arRoth30 n d t)))
    (hP: AdmH arRoth30 adm) (hL: MvP10) (hS: MvP9) :
    AdmMvP adm fun n d t => arRoth20
        (arRoth10 (J₀ n (arRoth30 n d t)) (Q n (arRoth30 n d t)) (arRoth30 n d t)) d := by
  intro n d t hn hd κ hκ hβ F hF
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact arRoth93 (hS d _ _ hd
    (fun F' hF' ha => hL n d _ K h e t₀ _ _ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF)
end ExpBd.RothTheorem
end
end
end

/- P.M16800 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth MvPolynomial
/-- 用2*d*(1+Real.log L)控制对数 -/
theorem logBd509 {d: ℕ} (hd: 1 ≤ d) {L: ℝ} (hL: 1 ≤ L) :
    Real.log ((d: ℝ) * L * (L + 1)^d) ≤ 2 * d * (1 + Real.log L) := by
  have hDPos: (0: ℝ) < d := by exact_mod_cast hd
  have hd1Aux: (1: ℝ) ≤ d := by exact_mod_cast hd
  have hAbsPos: 0 < L := by linarith
  have hIdealEqPosOfNeZero: 0 < L + 1 := by linarith
  have hLog11: 0 ≤ Real.log L := Real.log_nonneg hL
  have hLogEqBy: Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos hDPos
  have hLog3: Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos: (0: ℝ) < 2)
    linarith
  have hLogLePow_15: Real.log (L + 1) ≤ 1 + Real.log L := by
    have h2: L + 1 ≤ 2 * L := by linarith
    have := Real.log_le_log hIdealEqPosOfNeZero h2
    rw [Real.log_mul two_ne_zero hAbsPos.ne'] at this
    linarith
  rw [Real.log_mul (mul_pos hDPos hAbsPos).ne' (pow_ne_zero _ hIdealEqPosOfNeZero.ne'),
    Real.log_mul hDPos.ne' hAbsPos.ne', Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_left hLogLePow_15 hDPos.le, mul_le_mul_of_nonneg_right hd1Aux hLog11]
/-- 选取x控制0 -/
theorem isCoprimeE2 (x: ℤ) {y: ℤ} (hy: 0 < y) :
    ∃ x' y': ℤ, 0 < y' ∧ y' ≤ y ∧ IsCoprime x' y' ∧ (x: ℝ) / y = x' / y' := by
  obtain ⟨g, x', y', hg0, hcoAux, hx, hy'⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right x
      hy.ne')
  have hg: (0: ℤ) < g := by exact_mod_cast hg0
  have hValNe: 0 < y' := by
    by_contra h
    push Not at h
    nlinarith
  refine ⟨x', y', hValNe, ?_, Int.isCoprime_iff_gcd_eq_one.mpr hcoAux, ?_⟩
  · nlinarith
  · have hMulBd24: (g: ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hyR: (y': ℝ) ≠ 0 := by     exact_mod_cast hValNe.ne'
    rw [hx, hy']
    push_cast
    field_simp
/-- 改写得y^e≤B -/
theorem powLeB6 {y e B: ℝ} (hy: 0 < y) (hB: 0 < B) (h: Real.log y * e ≤ Real.log B) :
    y^e ≤ B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_le_exp.mpr h
/-- 改写得y^e<B -/
theorem powLtB {y e B: ℝ} (hy: 0 < y) (hB: 0 < B) (h: Real.log y * e < Real.log B) :
    y^e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h
/-- 构造RothAt所需见证 -/
theorem rothapproximations {d t: ℕ} (hd: 2 ≤ d) {C: ℝ} (hC: 0 ≤ C)
    (hred: 3 ≤ d → ∀ f: Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
      ∀ α: ℝ, Polynomial.aeval α f = 0 → ∀ x y: ℤ, 0 < y → IsCoprime x y → |α - x / y| ≤ 1 →
        C * (1 + Real.log (coeffNorm f)) ≤ Real.log y →
        (y: ℝ)^(-(2 + 11 / (12 * ((t: ℝ) + 1)))) / ((d: ℝ) * coeffNorm f * (coeffNorm f + 1)^d) < |α - x /
            y|) :
    RothAt d (1 / ((t: ℝ) + 1)) (((d: ℝ) + 4) * (C + 8 * ((d: ℝ) + 2) * ((t: ℝ) + 1))) := by
  intro f hfd hirr α hα x y hy diffExp
  have hYLeP: (0: ℝ) < y := by exact_mod_cast hy
  have hy1: (1: ℝ) ≤ y := by exact_mod_cast hy
  have hF0: optionLeftEqEval2 (OneLeAbsAbs.mvP191 d f) x y ≠ 0 :=
      OneLeAbsAbs.mvPNeZero10 hfd hd hirr x y hy.ne'
  have hL1Aux: 1 ≤ coeffNorm f := by
    rw [← OneLeAbsAbs.mvPEqNorm d f]
    apply OneLeAbsAbs.oneBd28
    intro h
    apply hF0
    rw [h]
    simp [optionLeftEqEval2]
  have hLog11: 0 ≤ Real.log (coeffNorm f) := Real.log_nonneg hL1Aux
  have hdR: (2: ℝ) ≤ d := by exact_mod_cast hd
  set smAux19 := 1 + Real.log (coeffNorm f) with lam78
  have hSm112: 1 ≤ smAux19 := by linarith
  set T: ℝ := (t: ℝ) + 1 with hT
  have cofNorm: 1 ≤ T := by
    have: (0: ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  set e: ℝ := 1 / T with he
  have he0: 0 < e := by positivity
  have hEBound: e * T = 1 := by
    rw [he]
    field_simp
  have ext5: 0 ≤ C * smAux19 := mul_nonneg hC (by linarith)
  have hbig: 8 * ((d: ℝ) + 4) * ((d: ℝ) + 2) * T * smAux19 ≤ Real.log y := by
    linarith [mul_nonneg (by linarith: (0: ℝ) ≤ (d: ℝ) + 4) ext5]
  have hValueNonneg_46: 8 * ((d: ℝ) + 4) * ((d: ℝ) + 2) * smAux19 ≤ e * Real.log y := by
    have := mul_le_mul_of_nonneg_left hbig he0.le
    calc 8 * ((d: ℝ) + 4) * ((d: ℝ) + 2) * smAux19
        = e * (8 * ((d: ℝ) + 4) * ((d: ℝ) + 2) * T * smAux19) := by
          rw [show e * (8 * ((d: ℝ) + 4) * ((d: ℝ) + 2) * T * smAux19) =
            8 * ((d: ℝ) + 4) * ((d: ℝ) + 2) * smAux19 * (e * T) by ring, hEBound, mul_one]
      _ ≤ e * Real.log y := this
  have hLogEqBy_9: 0 ≤ Real.log y := Real.log_nonneg hy1
  by_cases h1: 1 < |α - x / y|
  · exact lt_of_le_of_lt (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)) h1
  push Not at h1
  have hCofEqPos: 0 < (d: ℝ) * coeffNorm f * (coeffNorm f + 1)^d := by
    have: (0: ℝ) < coeffNorm f + 1 := by linarith
    have: (0: ℝ) < coeffNorm f := by linarith
    have: (0: ℝ) < d := by linarith
    positivity
  have real80: Real.log ((d: ℝ) * coeffNorm f * (coeffNorm f + 1)^d) ≤ 2 * d * smAux19 :=
    logBd509 (by omega) hL1Aux
  obtain ⟨x', y', hValNe, hHy_8, hcoAux, heq⟩ := isCoprimeE2 x hy
  have hAdm_4: (0: ℝ) < y' := by exact_mod_cast hValNe
  have hAdm_6: (1: ℝ) ≤ y' := by exact_mod_cast hValNe
  have hLogEqLogLeLog_56: Real.log y' ≤ Real.log y := Real.log_le_log hAdm_4 (by exact_mod_cast hHy_8)
  have hLogEqLogNonneg_103: 0 ≤ Real.log y' := Real.log_nonneg hAdm_6
  rw [heq] at h1 ⊢
  by_cases hcaseA: 3 ≤ d ∧ C * smAux19 ≤ Real.log y'
  · have hR := hred hcaseA.1 f hfd hirr α hα x' y' hValNe hcoAux h1 hcaseA.2
    refine lt_of_le_of_lt ?_ hR
    have hToRealEqENNReal_2: 0 < (y': ℝ)^(-(2 + 11 / (12 * T))) / ((d: ℝ) * coeffNorm f * (coeffNorm f + 1)^d) := by
      positivity
    apply powLeB6 hYLeP hToRealEqENNReal_2
    rw [Real.log_div (Real.rpow_pos_of_pos hAdm_4 _).ne' hCofEqPos.ne', Real.log_rpow hAdm_4]
    have h11Aux: 11 / (12 * T) = 11 / 12 * e := by
      rw [he]
      field_simp
    rw [h11Aux]
    have hK': Real.log ((d: ℝ) * coeffNorm f * (coeffNorm f + 1)^d) ≤ e * Real.log y / 12 := by
      linarith [mul_nonneg (by positivity: (0: ℝ) ≤ (d: ℝ)^2 + 3 * d + 8) (by linarith: (0 :
          ℝ) ≤ smAux19)]
    linarith [mul_le_mul_of_nonneg_left hLogEqLogLeLog_56 (by positivity: (0: ℝ) ≤ 2 + 11 / 12 * e)]
  · have hL := cofLeSub hfd hd hirr hα hValNe h1
    refine lt_of_lt_of_le ?_ hL
    have hToRealEqENNReal_2: 0 < 1 / ((d: ℝ) * coeffNorm f * (coeffNorm f + 1)^d * (y': ℝ)^d) := by positivity
    apply powLtB hYLeP hToRealEqENNReal_2
    rw [one_div, Real.log_inv, Real.log_mul hCofEqPos.ne' (pow_pos hAdm_4 d).ne', Real.log_pow]
    by_cases hD3EqAdd: 3 ≤ d
    · have hlt: Real.log y' < C * smAux19 := by
        by_contra hc
        exact hcaseA ⟨hD3EqAdd, not_lt.mp hc⟩
      have hd0Aux: (0: ℝ) < d := by linarith
      have hA: (d: ℝ) * Real.log y' < d * (C * smAux19) := mul_lt_mul_of_pos_left hlt hd0Aux
      have hB: (d: ℝ) * (C * smAux19) + 2 * d * smAux19 ≤ 2 * Real.log y := by
        have hP: 0 ≤ 16 * ((d: ℝ) + 4) * ((d: ℝ) + 2) * T - 2 * d := by
          have exp148: 16 * ((d: ℝ) + 4) * ((d: ℝ) + 2) * 1 ≤ 16 * ((d: ℝ) + 4) * ((d: ℝ) + 2) * T
              :=
            mul_le_mul_of_nonneg_left cofNorm (by positivity)
          linarith [mul_nonneg (by positivity: (0: ℝ) ≤ 14) (sq_nonneg (d: ℝ))]
        linarith [mul_nonneg (by linarith: (0: ℝ) ≤ (d: ℝ) + 8) ext5,
          mul_nonneg hP (by linarith: (0: ℝ) ≤ smAux19)]
      have hLogEqMulNonneg_30: 0 ≤ e * Real.log y := mul_nonneg he0.le hLogEqBy_9
      linarith
    · have hd2Aux: d = 2 := by omega
      subst hd2Aux
      have hA: (((2: ℕ): ℝ))   * Real.log y' ≤ 2 * Real.log y := by
        push_cast
        linarith
      push_cast at hValueNonneg_46 real80 hA ⊢
      linarith
/-- 清分母时用两项之差控制商 -/
theorem approximationBd {adm: ℕ → ℕ → ℝ → Prop} {C: ℕ → ℕ → ℕ → ℕ} (hC: AdmMvP adm C)
    {d t: ℕ} (hK: adm (log29 d t) d (2 + 5 / (6 * ((t: ℝ) + 1))))
    (hd: 3 ≤ d) {f: Polynomial ℤ} (hfd: f.natDegree = d) (hirr: Irreducible (f.map
        (Int.castRingHom ℚ)))
    {α: ℝ} (hα: Polynomial.aeval α f = 0) {x y: ℤ} (hy: 0 < y) (hxy: IsCoprime x y) (h1: |α -
        x / y| ≤ 1)
    (hY: (C (log29 d t) d (arRoth9 t): ℝ) * (1 + Real.log (coeffNorm f)) ≤ Real.log y) :
    (y: ℝ)^(-(2 + 11 / (12 * ((t: ℝ) + 1)))) / ((d: ℝ) * coeffNorm f * (coeffNorm f + 1)^d) < |α - x / y|
        := by
  have hYLeP: (0: ℝ) < y := by exact_mod_cast hy
  have ht1Aux: (1: ℝ) ≤ (t: ℝ) + 1 := by
    have: (0: ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hD3EqAdd: (3: ℝ) ≤ d := by exact_mod_cast hd
  have hDer6: 1 / (((arRoth9 t: ℕ): ℝ) + 1) = 1 / (12 * ((t: ℝ) + 1)) := by
    rw [show ((arRoth9 t: ℕ): ℝ) + 1 = 12 * ((t: ℝ) + 1) by unfold arRoth9; push_cast; ring]
  have hLogEqBy_128: 1 / (12 * ((t: ℝ) + 1)) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hAdd366: 5 / (6 * ((t: ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hkbAux: 1 / (((arRoth9 t: ℕ): ℝ) + 1) ≤ (d: ℝ) - (2 + 5 / (6 * ((t: ℝ) + 1))) := by
    rw [hDer6]
    linarith
  have hsum: (2 + 5 / (6 * ((t: ℝ) + 1))) + 1 / (((arRoth9 t: ℕ): ℝ) + 1) =
      2 + 11 / (12 * ((t: ℝ) + 1)) := by
    rw [hDer6]
    field_simp
    ring
  have hn: 2 ≤ log29 d t := by
    unfold log29
    omega
  have hF0: optionLeftEqEval2 (OneLeAbsAbs.mvP191 d f) x y ≠ 0 :=
      OneLeAbsAbs.mvPNeZero10 hfd (by omega) hirr x y
      hy.ne'
  have hL1Aux: 1 ≤ coeffNorm f := by
    rw [← OneLeAbsAbs.mvPEqNorm d f]
    apply OneLeAbsAbs.oneBd28
    intro h
    apply hF0
    rw [h]
    simp [optionLeftEqEval2]
  have hM: (y: ℝ) ≤ max14 x y := by
    unfold max14
    rw [abs_of_pos hYLeP]
    exact le_max_right _ _
  have hMp: 0 < max14 x y := lt_of_lt_of_le hYLeP hM
  have hcondA: (C (log29 d t) d (arRoth9 t): ℝ) * (1 + Real.log (IsOpenIsConnected (OneLeAbsAbs.mvP191
      d f))) ≤
      Real.log (max14 x y) := by
    rw [OneLeAbsAbs.mvPEqNorm]
    exact hY.trans (Real.log_le_log hYLeP hM)
  have hlowAux := hC (log29 d t) d (arRoth9 t) hn hd _ hK hkbAux (OneLeAbsAbs.mvP191 d f)
    ⟨OneLeAbsAbs.mvPIsHom12 hfd.le,
        OneLeAbsAbs.squarefreeMvP hfd hirr⟩ x y hxy hF0 hcondA
  set E: ℝ := (d: ℝ) - (2 + 5 / (6 * ((t: ℝ) + 1))) - 1 / (((arRoth9 t: ℕ): ℝ) + 1) with hBall2
  have hE0: 0 ≤ E := by
    rw [hBall2]
    linarith
  have hFNotMemP: (0: ℝ) < |((optionLeftEqEval2 (OneLeAbsAbs.mvP191 d f) x y: ℤ): ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hF0
  have conj2: max14 x y^E < |((optionLeftEqEval2 (OneLeAbsAbs.mvP191 d f) x y: ℤ): ℝ)| := by
    rw [Real.rpow_def_of_pos hMp, ← Real.exp_log hFNotMemP]
    apply Real.exp_lt_exp.mpr
    linarith [hlowAux]
  have nonnegativeGt: (y: ℝ)^E < |((optionLeftEqEval2 (OneLeAbsAbs.mvP191 d f) x y: ℤ): ℝ)| :=
    lt_of_le_of_lt (Real.rpow_le_rpow hYLeP.le hM hE0) conj2
  have hupAux := mvPNorm hfd (by omega) hirr hα hy h1
  have hsplit: (y: ℝ)^E = (y: ℝ)^d * (y: ℝ)^(-(2 + 11 / (12 * ((t: ℝ) + 1)))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hYLeP, ← hsum, hBall2]
    congr 1
    ring
  have hDPos: (0: ℝ) < d := by linarith
  have hCofEqPos: 0 < (d: ℝ) * coeffNorm f * (coeffNorm f + 1)^d := by
    have: (0: ℝ) < coeffNorm f + 1 := by linarith
    have: (0: ℝ) < coeffNorm f := by linarith
    positivity
  rw [div_lt_iff₀ hCofEqPos]
  have hmainA: (y: ℝ)^d * (y: ℝ)^(-(2 + 11 / (12 * ((t: ℝ) + 1)))) <
      (y: ℝ)^d * (d * coeffNorm f * (coeffNorm f + 1)^d * |α - x / y|) := by
    rw [← hsplit]
    exact lt_of_lt_of_le nonnegativeGt hupAux
  have := lt_of_mul_lt_mul_left hmainA (pow_nonneg hYLeP.le d)
  linarith
/-- 用div_nonneg推出IsRothAdmissible -/
theorem log124 {d: ℕ} (_hd: 1 ≤ d) (t: ℕ): IsRothAdmissible (log29 d t) d (2 + 5 / (6 * ((t: ℝ) +
    1))) := by
  unfold IsRothAdmissible
  have cofNorm: (1: ℝ) ≤ (t: ℝ) + 1 := by
    have: (0: ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hT0Aux: (t: ℝ) + 1 ≠ 0 := by linarith
  have hValueNonneg: 0 < 5 / (6 * ((t: ℝ) + 1)) := by positivity
  have hAdd60: 5 / (6 * ((t: ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩: ∃ δ: ℝ, δ = 5 / (6 * ((t: ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at hValueNonneg hAdd60 ⊢
  have hValueNonneg_22: (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩: ∃ x: ℝ, x = δ^2 / (2 + δ)^2 := ⟨_, rfl⟩
  have hx0: 0 ≤ x := by
    rw [hx]
    positivity
  have hq: 4 * (2 + δ - 1) = (2 + δ)^2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have hq0Aux: 0 ≤ 1 - x := by
    have h1x: 1 - x = 4 * (2 + δ - 1) / (2 + δ)^2 := by
      rw [hq]
      field_simp
    rw [h1x]
    exact div_nonneg (by linarith) (by positivity)
  have hmxAux: 1 ≤ 12 * ((t: ℝ) + 1)^2 * x := by
    have memComplSingletonIff_5: 12 * ((t: ℝ) + 1)^2 * x = 25 / (3 * (2 + δ)^2) := by
      rw [hx, hδ]
      field_simp
      ring
    rw [memComplSingletonIff_5, le_div_iff₀ (by positivity)]
    nlinarith
  have hexpAux: 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have he2Aux: Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1: ℝ)])
  have hMultiplicityEqBy: ((12 * (t + 1)^2: ℕ): ℝ) = 12 * ((t: ℝ) + 1)^2 := by
    push_cast
    ring
  have hpmAux: (1 - x)^(12 * (t + 1)^2) ≤ 1 / 2 :=
    calc (1 - x)^(12 * (t + 1)^2) ≤ Real.exp (-x)^(12 * (t + 1)^2) :=
          pow_le_pow_left₀ hq0Aux hexpAux _
      _ = Real.exp (((12 * (t + 1)^2: ℕ): ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [hMultiplicityEqBy]; linarith)
      _ ≤ 1 / 2 := he2Aux
  have hdk: (d: ℝ) < 2^(Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num: 1 < 2) d
  have hn: log29 d t = 12 * (t + 1)^2 * (Nat.log 2 d + 1) + 2 := by
    unfold log29
    ring
  have hpn: (1 - x)^log29 d t ≤ (1 / 2)^(Nat.log 2 d + 1) :=
    calc (1 - x)^log29 d t ≤ (1 - x)^(12 * (t + 1)^2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one hq0Aux (by linarith) (by omega)
      _ = ((1 - x)^(12 * (t + 1)^2))^(Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2)^(Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg hq0Aux _) hpmAux _
  have hd1Aux: (d: ℝ) * (1 - x)^log29 d t ≤ 1 :=
    calc (d: ℝ) * (1 - x)^log29 d t ≤ d * (1 / 2)^(Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2^(Nat.log 2 d + 1) * (1 / 2)^(Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d: ℝ) * (((2 + δ)^2)^log29 d t * (1 - x)^log29 d t)
      = ((2 + δ)^2)^log29 d t * ((d: ℝ) * (1 - x)^log29 d t) := by ring
    _ ≤ ((2 + δ)^2)^log29 d t * 1 := mul_le_mul_of_nonneg_left hd1Aux (by positivity)
    _ = ((2 + δ)^2)^log29 d t := mul_one _
/-- 整数运算得RothThresholds (logA40 C) -/
theorem rothBd: Log13 := by
  intro C hC d t hd
  have h := rothapproximations (t := t) hd (C := (C (log29 d t) d (arRoth9 t): ℝ)) (Nat.cast_nonneg
      _)
    (fun hD3EqAdd _ hfd hirr _ hα _ _ hy hxy h1 hY =>
      approximationBd (adm := IsRothAdmissible) hC (log124 (by omega) t) hD3EqAdd hfd hirr hα hy hxy h1 hY)
  unfold logA40
  push_cast
  exact h
end ExpBd.RothTheorem
end
end
end

/- P.M79108 -/
section
section
noncomputable section
namespace ExpBd.OneLeAbsAbs
open Arithmetic Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
namespace Liouville
/-- 用和控制Arithmetic.intHt -/
theorem mulLeAdd14 (u v: ℤ): Arithmetic.intHt (u * v) ≤ Arithmetic.intHt u + Arithmetic.intHt v := by
  unfold Arithmetic.intHt
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  have h1: (1: ℝ) ≤ max 1 |(u: ℝ)| := le_max_left _ _
  have h2: (1: ℝ) ≤ max 1 |(v: ℝ)| := le_max_left _ _
  have h3: |(u: ℝ)| ≤ max 1 |(u: ℝ)| := le_max_right _ _
  have h4: |(v: ℝ)| ≤ max 1 |(v: ℝ)| := le_max_right _ _
  apply max_le
  · nlinarith
  · exact mul_le_mul h3 h4 (abs_nonneg _) (by linarith)
/-- 将Arithmetic.intHt化为对数 -/
theorem log9 {c: ℤ} (h: c ≠ 0): Arithmetic.intHt c = Real.log |(c: ℝ)| := by
  unfold Arithmetic.intHt
  rw [max_eq_right]
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h
/-- 转换数域得Arithmetic.intHt c=0 -/
theorem valEqZero125 {c: ℤ} (h: |c| ≤ 1): Arithmetic.intHt c = 0 := by
  unfold Arithmetic.intHt
  rw [max_eq_left (by rw [← Int.cast_abs]; exact_mod_cast h), Real.log_one]
/-- 推出Arithmetic.intHt c≤Real.log R -/
theorem logBd153 {c: ℤ} {R: ℝ} (h1: 1 ≤ R)
    (h: |(c: ℝ)| ≤ R): Arithmetic.intHt c ≤ Real.log R :=
  Real.log_le_log (by positivity) (max_le h1 h)
/-- 推出0≤IsOpenIsConnected Φ -/
theorem valNonneg156 (Φ: MvPolynomial (Fin 2) ℤ): 0 ≤ IsOpenIsConnected Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _
/-- 反证估计绝对值的上界 -/
theorem coeffBd2 (Φ: MvPolynomial (Fin 2) ℤ)
    (d: Fin 2 →₀ ℕ): |(Φ.coeff d: ℝ)| ≤ IsOpenIsConnected Φ := by
  by_cases hd: d ∈ Φ.support
  · exact Finset.single_le_sum (f := fun m => |(Φ.coeff m: ℝ)|) (fun _ _ => abs_nonneg _) hd
  · have h0: Φ.coeff d = 0 := by
      by_contra h
      exact hd (MvPolynomial.mem_support_iff.2 h)
    rw [h0, Int.cast_zero, abs_zero]
    exact valNonneg156 Φ
/-- 反证估计绝对值的上界 -/
theorem renameSucc (Φ: MvPolynomial (Fin 2) ℤ) (d: Fin 3 →₀ ℕ) :
    |((rename (Fin.castSucc: Fin 2 → Fin 3) Φ).coeff d: ℝ)| ≤ IsOpenIsConnected Φ := by
  by_cases h: ∃ u: Fin 2 →₀ ℕ, u.mapDomain Fin.castSucc = d
  · obtain ⟨u, rfl⟩ := h
    rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 2)]
    exact coeffBd2 Φ u
  · push Not at h
    rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu => absurd hu (h u)), Int.cast_zero,
        abs_zero]
    exact valNonneg156 Φ
/-- 反证证系数为零 -/
theorem coeffEqZero53 (Φ: MvPolynomial (Fin 2) ℤ) :
    (rename (Fin.castSucc: Fin 2 → Fin 3) Φ).coeff (Finsupp.single 2 1) = 0 := by
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  have h2: (2: Fin 3) ∉ Set.range (Fin.castSucc: Fin 2 → Fin 3) := by
    rintro ⟨j, hj⟩
    fin_cases j <;> exact absurd hj (by decide)
  have := congrArg (fun f: Fin 3 →₀ ℕ => f 2) hu
  simp only [Finsupp.mapDomain_of_notMem_range _ _ h2, Finsupp.single_eq_same] at this
  exact absurd this (by decide)
/-- 分类估计绝对值的上界 -/
theorem mvPCoeff3 (Φ: MvPolynomial (Fin 2) ℤ) (hL: 1 ≤ IsOpenIsConnected Φ) (d: Fin 3 →₀ ℕ)
    (j: Unit) :
    |((mvPAux116 Φ j).coeff d: ℝ)| ≤ IsOpenIsConnected Φ := by
  simp only [mvPAux116, MvPolynomial.coeff_sub, MvPolynomial.coeff_X]
  split_ifs with h
  · subst h
    rw [coeffEqZero53, sub_zero, Int.cast_one, abs_one]
    exact hL
  · rw [zero_sub, Int.cast_neg, abs_neg]
    exact renameSucc Φ d
end Liouville
end ExpBd.OneLeAbsAbs
end
end
end

/- P.M02479 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth MvPolynomial
/-- 改写得CharZeroH k Q J (mvPAux116 F j) -/
theorem mvP591 {d k Q: ℕ} {J: ℝ} {F: MvPolynomial (Fin 2) ℤ} (hF :
    F.IsHomogeneous d)
    (hdk: d ≤ k) (hk: 1 ≤ k) (hL: 1 ≤ IsOpenIsConnected F) (hQ: (Q: ℝ) * Real.log (IsOpenIsConnected F) ≤ J) (j: Unit) :
    CharZeroH k Q J (mvPAux116 F j) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
      exact hk
    · exact (totalDegree_rename_le _ _).trans (hF.totalDegree_le.trans hdk)
  · have h1 := OneLeAbsAbs.Liouville.logBd153 hL
      (OneLeAbsAbs.Liouville.mvPCoeff3 F hL a j)
    have h2: (Q: ℝ) * intHt ((mvPAux116 F j).coeff a) ≤ Q * Real.log (IsOpenIsConnected F) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith
/-- 逐点证求值为零 -/
theorem evalEqZero105 (F: MvPolynomial (Fin 2) ℤ) (x y: ℤ) (j: Unit): eval (matA65 F x y) (mvPAux116 F j)
    = 0 := by
  simp only [mvPAux116, map_sub, eval_X, eval_rename]
  have hzcAux: (matA65 F x y ∘ Fin.castSucc: Fin 2 → ℤ) = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [hzcAux]
  exact sub_self _
/-- 分类得CharZeroH k Q J (mvP170 j f) -/
theorem mvP524 {k Q: ℕ} {J: ℝ} (hk: 1 ≤ k) (hJA: 0 ≤ J) (j: ℕ) (f: Fin 2) :
    CharZeroH k Q J (mvP170 j f) := by
  have key: ∀ P: MvPolynomial (Fin 3) ℤ, P.totalDegree ≤ 1 → (∀ a, |P.coeff a| ≤ 1) → CharZeroH k Q J P
      :=
    fun P hP hc => ⟨hP.trans hk, fun a => by
      rw [OneLeAbsAbs.Liouville.valEqZero125 (hc a), mul_zero]
      exact hJA⟩
  have hX: ∀ i: Fin 3, CharZeroH k Q J (X i) := fun i =>
    key _ (totalDegree_X i).le fun a => by
      rw [coeff_X]
      split_ifs <;> simp
  have h1: CharZeroH k Q J (1: MvPolynomial (Fin 3) ℤ) :=
    key _ (by rw [totalDegree_one]; omega) fun a => by
      rw [coeff_one]
      split_ifs <;> simp
  rcases j with _ | j <;> fin_cases f
  · exact hX 1
  · exact h1
  · exact hX 0
  · exact hX 1
/-- 分类，把求值化为向量 -/
theorem eval219 (F: MvPolynomial (Fin 2) ℤ) (x y: ℤ) (f: Fin 2) :
    eval (matA65 F x y) (mvP170 0 f) = ![y, 1] f := by
  fin_cases f <;> simp [mvP170, matA65]
/-- 分类，把求值化为向量 -/
theorem eval217 (F: MvPolynomial (Fin 2) ℤ) (x y: ℤ) (j: ℕ) (f: Fin 2) :
    eval (matA65 F x y) (mvP170 (j + 1) f) = ![x, y] f := by
  fin_cases f <;> simp [mvP170, matA65]
end ExpBd.RothTheorem
end
end
end

/- P.M71398 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth MvPolynomial
/-- 清分母合并积与和的条件 -/
theorem lamNonneg10 {n d k K h e t₀: ℕ} {κ log23 ly J lam s: ℝ} (hG: ArRoth8 n d k K
    h e t₀ κ) (hlH: 0 < log23)
    (hLogBd51: log23 ≤ ly) (hJA: J = 4 * ((d: ℝ) + 2) * log23) (hlam: lam = log23 / J) (hs: s = 1 / ((K: ℝ) +
        e)) :
    0 ≤ lam * ((1 + s) * (K + e) - κ * ((t₀: ℝ) - 1)) ∧
      lam * ((1 + s) * (K + e) - κ * ((t₀: ℝ) - 1)) + 1 / k ≤ K * (ly / J) := by
  obtain ⟨-, -, hzeroZMOD, -, -, -, -, -, -, hupAux, hlowAux⟩ := hG
  have hD: (0: ℝ) < (d: ℝ) + 2 := by positivity
  have hAddEqHzeroZMOD: (4: ℝ) ≤ (K: ℝ) + e := by exact_mod_cast hzeroZMOD
  have hIdealEqBy: 0 < J := by rw [hJA]; positivity
  have hLamEqLeMulOfOneLeRight: lam = 1 / (4 * ((d: ℝ) + 2)) := by
    rw [hlam, hJA]; field_simp
  have hLamNonneg_2: 0 ≤ lam := by rw [hLamEqLeMulOfOneLeRight]; positivity
  have hsK: (1 + s) * ((K: ℝ) + e) = K + e + 1 := by
    rw [hs]; field_simp
  rw [hsK]
  refine ⟨mul_nonneg hLamNonneg_2 (by linarith), ?_⟩
  have h1: (K: ℝ) * lam ≤ K * (ly / J) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
    rw [hlam]; exact div_le_div_of_nonneg_right hLogBd51 hIdealEqBy.le
  have h2: 1 / (k: ℝ) ≤ lam * (κ * ((t₀: ℝ) - 1) - e - 1) := by
    have h3: 4 * ((d: ℝ) + 2) / k ≤ κ * ((t₀: ℝ) - 1) - e - 1 := by linarith
    calc 1 / (k: ℝ) = 1 / (4 * ((d: ℝ) + 2)) * (4 * ((d: ℝ) + 2) / k) := by
          field_simp
      _ ≤ _ := by rw [hLamEqLeMulOfOneLeRight]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h4: lam * ((K: ℝ) + e + 1 - κ * ((t₀: ℝ) - 1)) =
      K * lam - lam * (κ * ((t₀: ℝ) - 1) - e - 1) := by ring
  rw [h4]
  linarith
/-- 清分母合并积与和的条件 -/
theorem lamNonneg8 {n d k K h e t₀: ℕ} {κ log23 lx ly J lam s: ℝ} (hG: ArRoth8 n d k
    K h e t₀ κ) (hlH: 0 < log23)
    (hLogLeLx: log23 ≤ lx) (hLogBd51: log23 ≤ ly) (hJA: J = 4 * ((d: ℝ) + 2) * log23) (hlam: lam = log23 / J)
    (hs: s = 1 / ((K: ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧ lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h: ℕ) * (lx / J) + (3 * h
        : ℕ) * (ly / J) := by
  obtain ⟨-, hh, hzeroZMOD, -, -, -, -, hdk, -, -, -⟩ := hG
  have hD: (0: ℝ) < (d: ℝ) + 2 := by positivity
  have hAddEqHzeroZMOD: (4: ℝ) ≤ (K: ℝ) + e := by exact_mod_cast hzeroZMOD
  have hh': (1: ℝ) ≤ h := by exact_mod_cast hh
  have hAdd47: 4 * ((d: ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hIdealEqBy: 0 < J := by rw [hJA]; positivity
  have hLamEqLeMulOfOneLeRight: lam = 1 / (4 * ((d: ℝ) + 2)) := by
    rw [hlam, hJA]; field_simp
  have hLamNonneg_2: 0 ≤ lam := by rw [hLamEqLeMulOfOneLeRight]; positivity
  have hs0: 0 ≤ s := by rw [hs]; positivity
  have hSBd4: s ≤ 1 / 4 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) hAddEqHzeroZMOD
  refine ⟨mul_nonneg hLamNonneg_2 (by positivity), ?_⟩
  have hx: lam ≤ lx / J := by rw [hlam]; exact div_le_div_of_nonneg_right hLogLeLx hIdealEqBy.le
  have hy: lam ≤ ly / J := by rw [hlam]; exact div_le_div_of_nonneg_right hLogBd51 hIdealEqBy.le
  have hx3: (3 * h: ℕ) * lam ≤ (3 * h: ℕ) * (lx / J) := mul_le_mul_of_nonneg_left hx
      (Nat.cast_nonneg _)
  have hy3Aux: (3 * h: ℕ) * lam ≤ (3 * h: ℕ) * (ly / J) := mul_le_mul_of_nonneg_left hy
      (Nat.cast_nonneg _)
  have hslAux: (lam * 4 * h) * s ≤ (lam * 4 * h) * (1 / 4) :=
    mul_le_mul_of_nonneg_left hSBd4 (by positivity)
  have hk: 1 / (k: ℝ) ≤ h * lam := by
    calc 1 / (k: ℝ) ≤ 1 / (4 * ((d: ℝ) + 2)) := one_div_le_one_div_of_le (by positivity) hAdd47
      _ = 1 * lam := by rw [hLamEqLeMulOfOneLeRight, one_mul]
      _ ≤ h * lam := mul_le_mul_of_nonneg_right hh' hLamNonneg_2
  push_cast at hx3 hy3Aux ⊢
  have h5: lam * (4 * h * (1 + s)) = 4 * h * lam + (lam * 4 * h) * s := by ring
  rw [h5]
  linarith
end ExpBd.RothTheorem
end
end
end

/- P.M07083 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth APF APF.PPM.WCP MvPolynomial Liouville
/-- 构造IsCoprimeLog3所需见证 -/
theorem pushNegHG: MvP10 := by
  intro n d k K h e t₀ J₀ Q κ _ hG hN hC F hF hValueNeZero_50 x y hx hy hxy hxH fractAux hm hT
  by_contra hcon
  push Not at hcon
  have hG' := hG
  obtain ⟨_, hh, hzeroZMOD, _, _, hhk, hHzeroZMODHG, hdk, hκ, _, _⟩ := hG'
  have hk1Aux: 1 ≤ k := by omega
  have hAdd47: d ≤ k := by omega
  have hValueEqZero_15: 4 * ((d: ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hd0Aux: (0: ℝ) ≤ d := Nat.cast_nonneg _
  have hk0Aux: (0: ℝ) < k := by linarith
  have hAdd104: ((K: ℝ) + e) ≤ k := by exact_mod_cast hHzeroZMODHG
  have hAddEqHzeroZMOD_2: (4: ℝ) ≤ (K: ℝ) + e := by exact_mod_cast hzeroZMOD
  have hF0: F ≠ 0 := by
    rintro rfl
    exact hValueNeZero_50 (by simp [optionLeftEqEval2])
  have hL1Aux: 1 ≤ IsOpenIsConnected F := OneLeAbsAbs.oneBd28 hF0
  have hLogEqLogNonneg_59: 0 ≤ Real.log (IsOpenIsConnected F) := Real.log_nonneg hL1Aux
  obtain ⟨H, differentiableOnBall_4⟩: ∃ H: ℝ, H = min (x: ℝ) (y: ℝ) := ⟨_, rfl⟩
  rw [← differentiableOnBall_4] at hT hcon
  have hx1: (1: ℝ) ≤ x := by exact_mod_cast hx
  have hy1: (1: ℝ) ≤ y := by exact_mod_cast hy
  have hEvalId5: H ≤ x := differentiableOnBall_4 ▸ min_le_left _ _
  have polynomialEval_20: H ≤ y := differentiableOnBall_4 ▸ min_le_right _ _
  have exp149: 1 ≤ H := differentiableOnBall_4 ▸ le_min hx1 hy1
  have hH0: 0 < H := by linarith
  have hAddEqBy_78: (x: ℝ) ≤ ((d: ℝ) + 2) * H := by
    have h1: (x: ℝ) ≤ ((d: ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x: ℝ) (y: ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [differentiableOnBall_4, h2]
      nlinarith
    · rw [differentiableOnBall_4, h2]
      exact h1
  have hAddEqBy_9: (y: ℝ) ≤ ((d: ℝ) + 2) * H := by
    have h1: (y: ℝ) ≤ ((d: ℝ) + 2) * x := by exact_mod_cast fractAux
    rcases min_cases (x: ℝ) (y: ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [differentiableOnBall_4, h2]
      exact h1
    · rw [differentiableOnBall_4, h2]
      nlinarith
  obtain ⟨log23, hLogA9⟩: ∃ log23: ℝ, log23 = Real.log H := ⟨_, rfl⟩
  rw [← hLogA9] at hT hcon
  unfold arRoth10 at hT
  push_cast at hT
  have hA1: (1: ℝ) ≤ 1 + Real.log (IsOpenIsConnected F) := by linarith
  have hRkEqBy2: ((k: ℝ) + 1)^2 ≤ ((J₀: ℝ) + Q + 1) * ((k: ℝ) + 1)^2 := by
    have: (1: ℝ) ≤ (J₀: ℝ) + Q + 1 := by
      have h1: (0: ℝ) ≤ J₀ := Nat.cast_nonneg _
      have h2: (0: ℝ) ≤ Q := Nat.cast_nonneg _
      linarith
    exact le_mul_of_one_le_left (sq_nonneg _) this
  have hMulEqMulLeMulOfNonnegRight: (J₀: ℝ) + Q + 1 ≤ ((J₀: ℝ) + Q + 1) * ((k: ℝ) + 1)^2 := by
    have: (1: ℝ) ≤ ((k: ℝ) + 1)^2 := one_le_pow₀ (by linarith)
    exact le_mul_of_one_le_right (by positivity) this
  have hC0Aux: (0: ℝ) ≤ ((J₀: ℝ) + Q + 1) * ((k: ℝ) + 1)^2 := by positivity
  have hCA: ((J₀: ℝ) + Q + 1) * ((k: ℝ) + 1)^2 ≤ log23 := by
    have := mul_le_mul_of_nonneg_left hA1 hC0Aux
    linarith
  have hJ₀: (J₀: ℝ) ≤ log23 := by
    have: (0: ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have hQl: (Q: ℝ) * Real.log (IsOpenIsConnected F) ≤ log23 := by
    have h1: (Q: ℝ) * Real.log (IsOpenIsConnected F) ≤ ((J₀: ℝ) + Q + 1) * (1 + Real.log (IsOpenIsConnected F)) := by
      have h0: (0: ℝ) ≤ ((J₀: ℝ) + 1) * (1 + Real.log (IsOpenIsConnected F)) :=
        mul_nonneg (by positivity) (by linarith)
      have hq: (0: ℝ) ≤ Q := Nat.cast_nonneg _
      have e: ((J₀: ℝ) + Q + 1) * (1 + Real.log (IsOpenIsConnected F)) =
          Q * Real.log (IsOpenIsConnected F) + (((J₀: ℝ) + 1) * (1 + Real.log (IsOpenIsConnected F)) + Q) := by ring
      rw [e]
      linarith
    have h2: ((J₀: ℝ) + Q + 1) * (1 + Real.log (IsOpenIsConnected F)) ≤
        ((J₀: ℝ) + Q + 1) * ((k: ℝ) + 1)^2 * (1 + Real.log (IsOpenIsConnected F)) :=
      mul_le_mul_of_nonneg_right hMulEqMulLeMulOfNonnegRight (by linarith)
    linarith
  have hKBd: (k: ℝ) * (1 + Real.log (IsOpenIsConnected F)) ≤ log23 := by
    have h1: (k: ℝ) ≤ ((J₀: ℝ) + Q + 1) * ((k: ℝ) + 1)^2 := by linarith [sq_nonneg (k: ℝ)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith: (0: ℝ) ≤ 1 + Real.log (IsOpenIsConnected F))
    linarith
  have hkkAux: (k: ℝ) * k ≤ log23 := by linarith
  have hLog170: 1 ≤ log23 := by
    have: (0: ℝ) ≤ J₀ := Nat.cast_nonneg _
    have: (0: ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have hLogEqLogNonneg_48: 0 < log23 := by linarith
  have hdl: (d: ℝ) + 1 ≤ ((d: ℝ) + 1) * log23 := le_mul_of_one_le_right (by linarith) hLog170
  have hMulEqMulNonneg_93: 0 ≤ (d: ℝ) * log23 := mul_nonneg hd0Aux hLogEqLogNonneg_48.le
  have hLamEqMulNonneg_2: 0 ≤ κ * log23 := mul_nonneg hκ hLogEqLogNonneg_48.le
  have hLdNonneg: Real.log ((d: ℝ) + 2) ≤ (d: ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity: (0: ℝ) < (d: ℝ) + 2)
    linarith
  have hLogEqBy_5: ∀ v: ℤ, 1 ≤ (v: ℝ) → (v: ℝ) ≤ ((d: ℝ) + 2) * H → intHt v ≤ Real.log ((d: ℝ) + 2) +
      log23 := by
    intro v hv1 hvH
    have hv0Aux: (0: ℝ) < v := by linarith
    have hvne: v ≠ 0 := by exact_mod_cast hv0Aux.ne'
    have hd2Aux: ((d: ℝ) + 2) ≠ 0 := by positivity
    rw [OneLeAbsAbs.Liouville.log9 hvne, abs_of_pos hv0Aux, hLogA9, ← Real.log_mul hd2Aux
        hH0.ne']
    exact Real.log_le_log hv0Aux hvH
  have hLogEqBy_156: ∀ v: ℤ, H ≤ (v: ℝ) → log23 ≤ intHt v := by
    intro v hvAux
    have hv0Aux: (0: ℝ) < v := by linarith
    have hvne: v ≠ 0 := by exact_mod_cast hv0Aux.ne'
    rw [OneLeAbsAbs.Liouville.log9 hvne, abs_of_pos hv0Aux, hLogA9]
    exact Real.log_le_log hH0 hvAux
  have hLogLeLx := hLogEqBy_5 x hx1 hAddEqBy_78
  have hLogBd51 := hLogEqBy_5 y hy1 hAddEqBy_9
  have hLhsE := hLogEqBy_156 x hEvalId5
  have hLiouville := hLogEqBy_156 y polynomialEval_20
  have hLogEqBy_269: ((K: ℝ) + e) * Real.log ((d: ℝ) + 2) ≤ log23 := by
    have h1: Real.log ((d: ℝ) + 2) ≤ k := by linarith
    have h2: 0 ≤ Real.log ((d: ℝ) + 2) := Real.log_nonneg (by linarith)
    have h3: ((K: ℝ) + e) * Real.log ((d: ℝ) + 2) ≤ k * Real.log ((d: ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hAdd104 h2
    have h4: (k: ℝ) * Real.log ((d: ℝ) + 2) ≤ k * k := mul_le_mul_of_nonneg_left h1 hk0Aux.le
    linarith
  have hlm: intHt (optionLeftEqEval2 F x y) = Real.log |(optionLeftEqEval2 F x y: ℝ)| :=
      OneLeAbsAbs.Liouville.log9 hm
  have hLmNonneg: 0 ≤ intHt (optionLeftEqEval2 F x y) := Real.log_nonneg (le_max_left _ _)
  rw [← hlm] at hcon
  obtain ⟨J, hJdAux⟩: ∃ J: ℝ, J = 4 * ((d: ℝ) + 2) * log23 := ⟨_, rfl⟩
  have hJ0Aux: 0 < J := by
    rw [hJdAux]
    have: (0: ℝ) < 4 * ((d: ℝ) + 2) := by positivity
    exact mul_pos this hLogEqLogNonneg_48
  have ext18: J / 4 = ((d: ℝ) + 2) * log23 := by rw [hJdAux]; ring
  have hLogEqBy_186: log23 ≤ J := by rw [hJdAux]; linarith
  obtain ⟨lam, hLam17⟩: ∃ lam: ℝ, lam = log23 / J := ⟨_, rfl⟩
  obtain ⟨s, hsdAux⟩: ∃ s: ℝ, s = 1 / ((K: ℝ) + e) := ⟨_, rfl⟩
  have hs0: 0 ≤ s := by rw [hsdAux]; positivity
  have hLamNonneg_2: 0 ≤ lam := by
    rw [hLam17]
    exact div_nonneg hLogEqLogNonneg_48.le hJ0Aux.le
  obtain ⟨τ, val91⟩: ∃ τ: Fin 3 → ℝ, τ = fun l => intHt (matA65 F x y l) / J := ⟨_, rfl⟩
  have hMulEqDivMulCancel: ∀ l, τ l * J = intHt (matA65 F x y l) := fun l => by rw [val91, div_mul_cancel₀ _ hJ0Aux.ne']
  have inl57: ∀ l, 0 ≤ τ l := fun l => by
    rw [val91]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) hJ0Aux.le
  have hz0Aux: matA65 F x y 0 = x := rfl
  have hz1Aux: matA65 F x y 1 = y := rfl
  have hz2: matA65 F x y 2 = optionLeftEqEval2 F x y := rfl
  have hzJ: ∀ l, intHt (matA65 F x y l) ≤ J / 4 := by
    intro l
    rw [ext18]
    fin_cases l
    · show intHt x ≤ _
      linarith
    · show intHt y ≤ _
      linarith
    · show intHt (optionLeftEqEval2 F x y) ≤ _
      linarith
  have hdivAux: ∀ a c: ℝ, a ≤ c * log23 → a / J ≤ c * lam := fun a c h => by
    rw [hLam17, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hJ0Aux.le
  have hslAux: Real.log ((d: ℝ) + 2) ≤ s * log23 := by
    rw [hsdAux, one_div, inv_mul_eq_div, le_div_iff₀ (show (0: ℝ) < (K: ℝ) + e by linarith)]
    linarith
  obtain ⟨D, hD0, hDl, transcendentalZMod⟩ := hN F hF hValueNeZero_50
  have hM0Aux: x * y * D ≠ 0 := mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hD0
  have lam80: intHt (x * y * D) ≤ k * J := by
    have h1 := OneLeAbsAbs.Liouville.mulLeAdd14 (x * y) D
    have h2 := OneLeAbsAbs.Liouville.mulLeAdd14 x y
    have hLiouville_2: (1: ℝ) ≤ k := by exact_mod_cast hk1Aux
    have h3: J ≤ (k: ℝ) * J := le_mul_of_one_le_left hJ0Aux.le hLiouville_2
    linarith
  have hLe_54: ∀ l, τ l = intHt (matA65 F x y l) / J := fun l => by rw [val91]
  obtain ⟨p, hp, hPDvdM, hkp, hvan⟩ := hC J (matA65 F x y) (mvPAux116 F) mvP170 (arRoth34 K (3 * h)) τ
    (arRoth18 (lam * ((1 + s) * (K + e) - κ * ((t₀: ℝ) - 1))) (lam * (4 * h * (1 + s)))) (x * y * D)
    (by linarith)
    (fun l => ⟨(hMulEqDivMulCancel l).ge, le_of_mul_le_mul_right (by rw [hMulEqDivMulCancel l]; linarith [hzJ l]) hJ0Aux⟩)
    (fun i => ⟨mvP591 hF.1 hAdd47 hk1Aux hL1Aux (hQl.trans hLogEqBy_186) i, evalEqZero105 F x y
        i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · obtain ⟨hValueNonneg_24, hLamNonneg_3⟩ := lamNonneg10 hG hLogEqLogNonneg_48 hLiouville hJdAux hLam17 hsdAux
        refine ⟨fun f => ⟨mvP524 hk1Aux hJ0Aux.le 0 f, ?_, ?_, ?_⟩, ?_, hValueNonneg_24, ?_⟩
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · rw [eval219]
          fin_cases f
          · exact hy
          · exact one_pos
        · rw [eval219]
          fin_cases f
          · exact hzJ 1
          · show intHt 1 ≤ J / 4
            rw [OneLeAbsAbs.Liouville.valEqZero125 (by norm_num)]
            positivity
        · intro f f' hff
          rw [eval219, eval219]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact isCoprime_one_right |
              exact isCoprime_one_left
        · rw [Fin.sum_univ_two, eval219, eval219]
          show _ ≤ ((K: ℕ): ℝ) * (intHt y / J) + ((0: ℕ): ℝ) * (intHt 1 / J)
          rw [Nat.cast_zero, zero_mul, add_zero]
          exact hLamNonneg_3
      · obtain ⟨hSubMemIdeal_2, hLamNonneg_4⟩ := lamNonneg8 hG hLogEqLogNonneg_48 hLhsE hLiouville hJdAux hLam17 hsdAux
        refine ⟨fun f => ⟨mvP524 hk1Aux hJ0Aux.le (0 + 1) f, ?_, ?_, ?_⟩, ?_, hSubMemIdeal_2, ?_⟩
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · rw [eval217]
          fin_cases f
          · exact hx
          · exact hy
        · rw [eval217]
          fin_cases f
          · exact hzJ 0
          · exact hzJ 1
        · intro f f' hff
          rw [eval217, eval217]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact hxy | exact hxy.symm
        · rw [Fin.sum_univ_two, eval217, eval217]
          exact hLamNonneg_4
      · omega)
    hM0Aux lam80
  have hInlEqBy: τ 0 ≤ (1 + s) * lam := by
    rw [hLe_54 0]
    exact hdivAux _ _ (by rw [hz0Aux]; linarith)
  have hY3: τ 1 ≤ (1 + s) * lam := by
    rw [hLe_54 1]
    exact hdivAux _ _ (by rw [hz1Aux]; linarith)
  have hInr2: τ 2 ≤ ((d: ℝ) * (1 + s) - κ) * lam := by
    rw [hLe_54 2]
    refine hdivAux _ _ ?_
    rw [hz2]
    have := mul_nonneg (mul_nonneg hd0Aux hs0) hLogEqLogNonneg_48.le
    linarith
  obtain ⟨P, hP, hPNeBot⟩ := transcendentalZMod x y hx hy hxy hm p hp hkp hPDvdM lam s τ hLamNonneg_2 hs0 (inl57 0) hInlEqBy (inl57 1)
      hY3 (inl57 2) hInr2
  exact hPNeBot (hvan P hP)
end ExpBd.RothTheorem
end
end
end
/- P.M09481 -/
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
section degrees
variable {p: ℕ} [Fact p.Prime] {ι ι': Type} {dep: ι → ℕ} {natural37: ι' → ℕ} {K: Type} [CommRing K]
omit [Fact p.Prime] in
/-- 将idlEqP p ω a展开为有限和 -/
theorem supp58 (ω: ι → ℝ) (a: ProjH dep) :
    idlEqP p ω a = ∑ v ∈ a.support, (a v: ℝ) * (ω v.1.1 * natBd p v) := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
omit [Fact p.Prime] in
/-- 环化简，将idlEqP化为积 -/
theorem mul840 (c: ℝ) (ω: ι → ℝ) (a: ProjH dep) :
    idlEqP p (fun l => c * ω l) a = c * idlEqP p ω a := by
  rw [supp58, supp58, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring
omit [Fact (Nat.Prime p)] in
/-- 反证证C x:psIdl K dep属于smDep2 -/
theorem depDep12 (ω: ι → ℝ) (x: K): (C x: psIdl K dep) ∈ smDep2 p dep K ω 0 := by
  classical
  refine depIffSupp2.2 fun b hb => ?_
  rw [mem_support_iff, coeff_C] at hb
  split_ifs at hb with h
  · subst h
    simp [idlEqP]
  · exact absurd rfl hb
omit [Fact (Nat.Prime p)] in
/-- 改写证单项式属于smDep2 -/
theorem monomialDep3 (ω: ι → ℝ) (a: ProjH dep) (x: K) :
    (monomial a x: psIdl K dep) ∈ smDep2 p dep K ω (idlEqP p ω a) :=
  depIffSupp2.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
omit [Fact (Nat.Prime p)] in
/-- 改写得Q∈smDep3 p dep K ω γ' -/
theorem qDep15 {ω: ι → ℝ} {γ γ': ℝ} {Q: psIdl K dep} (hQ: Q ∈ smDep2 p dep K ω γ)
    (h: γ' ≤ γ) :
    Q ∈ smDep3 p dep K ω γ' :=
  depIffSupp3.2 fun b hb => by rw [depIffSupp2.1 hQ b hb]; exact h
omit [Fact (Nat.Prime p)] in
/-- 改写得Q∈smDep p dep K ω γ' -/
theorem pDep {ω: ι → ℝ} {γ γ': ℝ} {Q: psIdl K dep} (hQ: Q ∈ smDep2 p dep K ω γ)
    (h: γ ≤ γ') :
    Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun b hb => by rw [depIffSupp2.1 hQ b hb]; exact h
omit [Fact (Nat.Prime p)] in
/-- 推出Q∈smDep p dep K ω γ' -/
theorem qMemDep {ω: ι → ℝ} {γ γ': ℝ} {Q: psIdl K dep} (hQ: Q ∈ smDep p dep K ω γ) (h: γ ≤ γ') :
    Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun b hb => (depIffSupp.1 hQ b hb).trans h
/-- 推出Q∈smDep p dep K ω' γ -/
theorem qDep17 {ω ω': ι → ℝ} {γ: ℝ} {Q: psIdl K dep} (hω: ∀ l, ω' l ≤ ω l)
    (hQ: Q ∈ smDep p dep K ω γ): Q ∈ smDep p dep K ω' γ :=
  depIffSupp.2 fun b hb => (suppLeSumLe hω b).trans (depIffSupp.1 hQ b hb)
omit [Fact (Nat.Prime p)] in
/-- 改写证连乘属于和式 -/
theorem prodMemDep5 {β: Type} (s: Finset β) (f: β → psIdl K dep) (g: β → ℝ) {ω: ι → ℝ}
    (h: ∀ b ∈ s, f b ∈ smDep2 p dep K ω (g b)): ∏ b ∈ s, f b ∈ smDep2 p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact depDep12 ω 1
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact mulDep3 (h b (Finset.mem_insert_self b s))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))
omit [Fact (Nat.Prime p)] in
/-- 改写证连乘属于和式 -/
theorem prodMemDep {β: Type} (s: Finset β) (f: β → psIdl K dep) (g: β → ℝ) {ω: ι → ℝ}
    (h: ∀ b ∈ s, f b ∈ smDep p dep K ω (g b)): ∏ b ∈ s, f b ∈ smDep p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact pDep (depDep12 ω 1) le_rfl
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact mulDep (h b (Finset.mem_insert_self b s))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))
omit [Fact (Nat.Prime p)] in
/-- 改写证代数求值属于smDep2 -/
theorem evalDep4 (φ: inrE dep → psIdl K natural37) (c: ι → ℝ) {ω: ι' → ℝ}
    (hφ: ∀ v, φ v ∈ smDep2 p natural37 K ω (c v.1.1 * natBd p v)) (a: ProjH dep) (x: K) :
    aeval φ (monomial a x) ∈ smDep2 p natural37 K ω (idlEqP p c a) := by
  rw [aeval_monomial, supp58, Finsupp.prod, algebraMap_eq]
  have h := mulDep3 (depDep12 (p := p) ω x) (prodMemDep5 a.support (fun v => φ v^a v)
    (fun v => (a v: ℝ) * (c v.1.1 * natBd p v)) fun v _ => powDep2 (hφ v) (a v))
  rwa [zero_add] at h
omit [Fact (Nat.Prime p)] in
/-- 改写证代数求值属于smDep -/
theorem evalMemSmDep (φ: inrE dep → psIdl K natural37) (c: ι → ℝ) {ω: ι' → ℝ}
    (hφ: ∀ v, φ v ∈ smDep p natural37 K ω (c v.1.1 * natBd p v)) (a: ProjH dep) (x: K) :
    aeval φ (monomial a x) ∈ smDep p natural37 K ω (idlEqP p c a) := by
  rw [aeval_monomial, supp58, Finsupp.prod, algebraMap_eq]
  have h := mulDep (pDep (depDep12 (p := p) ω x) le_rfl) (prodMemDep a.support
    (fun v => φ v^a v) (fun v => (a v: ℝ) * (c v.1.1 * natBd p v)) fun v _ => powDep (hφ v) (a v))
  rwa [zero_add] at h
omit [Fact (Nat.Prime p)] in
/-- 改写证aeval φ Q属于smDep2 -/
theorem evalDep9 (φ: inrE dep → psIdl K natural37) (c: ι → ℝ) {ω: ι' → ℝ}
    (hφ: ∀ v, φ v ∈ smDep2 p natural37 K ω (c v.1.1 * natBd p v)) {Q: psIdl K dep} {γ: ℝ}
        (hQ: Q ∈ smDep2 p dep K c γ) :
    aeval φ Q ∈ smDep2 p natural37 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← depIffSupp2.1 hQ a ha]
  exact evalDep4 φ c hφ a _
omit [Fact (Nat.Prime p)] in
/-- 改写证aeval φ Q属于smDep3 -/
theorem evalDep3 (φ: inrE dep → psIdl K natural37) (c: ι → ℝ) {ω: ι' → ℝ}
    (hφ: ∀ v, φ v ∈ smDep2 p natural37 K ω (c v.1.1 * natBd p v)) {Q: psIdl K dep} {γ: ℝ}
        (hQ: Q ∈ smDep3 p dep K c γ) :
    aeval φ Q ∈ smDep3 p natural37 K ω γ := by
  rw [Q.as_sum, map_sum]
  exact Submodule.sum_mem _ fun a ha =>
    qDep15 (evalDep4 φ c hφ a _) (depIffSupp3.1 hQ a ha)
omit [Fact p.Prime] in
/-- 逐点证重标号属于smDep2 -/
theorem renameSmDep2 {κ: Type} {natural82: κ → ℕ} {φ: κ → ι}
    (h: ∀ k, natural82 k = dep (φ k)) {ω: ι → ℝ}
    {c: κ → ℝ} (hω: ∀ k, ω (φ k) = c k) {γ: ℝ} {Q: psIdl K natural82} (hQ: Q ∈ smDep2 p natural82 K c γ) :
    rename (SigDep.elimInrDep2 φ h) Q ∈ smDep2 p dep K ω γ := by
  classical
  have hc: (fun k => ω (φ k)) = c := funext hω
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show idlEqP p ω _ = γ
  rw [SigDep.finsupp5, hc]
  exact hQ (mem_support_iff.2 hb)
omit [Fact (Nat.Prime p)] in
/-- 反证得Q=0 -/
theorem qEqZero12 {ω: ι → ℝ} {γ: ℝ} {Q: psIdl K dep} (hQ: Q ∈ smDep2 p dep K ω γ)
    (hNeA: ∀ b ∈ Q.support, idlEqP p ω b ≠ γ): Q = 0 := by
  by_contra h0
  obtain ⟨b, hb⟩ := (MvPolynomial.ne_zero_iff).1 h0
  exact hNeA b (mem_support_iff.2 hb) (depIffSupp2.1 hQ b (mem_support_iff.2 hb))
/-- 证明aeval保持乘法 -/
theorem eval277 {σ: Type} (φ₁ φ₂: σ → psIdl K natural37) (a: σ →₀ ℕ) (x: K) :
    aeval (fun v => φ₁ v * φ₂ v) (monomial a x) = aeval φ₁ (monomial a (1: K)) * aeval φ₂
        (monomial a x) := by
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_one, one_mul]
  ring
end degrees
section surjectiveEqCoeff
variable {p: ℕ} [Fact p.Prime]
/-- 用外延性得(z-x).coeff j=(z-y).coeff j -/
theorem coeff307 {R: Type} [CommRing R] {n: ℕ} (z x y: WittVector p R)
    (h: ∀ i < n, x.coeff i = y.coeff i) {j: ℕ} (hj: j < n): (z - x).coeff j =
        (z - y).coeff j := by
  have ht: WittVector.truncate n x = WittVector.truncate n y := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]
  have h2: WittVector.truncate n (z - x) = WittVector.truncate n (z - y) := by
    rw [map_sub, map_sub, ht]
  have h3 := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h2
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h3
/-- 映射与代数求值换序 -/
theorem wittVecEqEval7 {σ R S: Type} [CommRing R] [CommRing S] (g: R →+* S)
    (x: σ → WittVector p R)
    (G: MvPolynomial σ ℤ): WittVector.map g (aeval x G) = aeval
        (fun i => WittVector.map g (x i)) G := by
  exact AlgHom.congr_fun (MvPolynomial.comp_aeval (f := x) (WittVector.map g).toIntAlgHom) G
/-- 验证mvPGt39 -/
theorem mvPGt39 (e: ℕ) :
    (X 0 - X 1: MvPolynomial (Fin 2) ℤ).IsWeightedHomogeneous (fun _ => e) e := by
  have h0 := isWeightedHomogeneous_X ℤ (fun _: Fin 2 => e) 0
  have h1 := isWeightedHomogeneous_X ℤ (fun _: Fin 2 => e) 1
  have h: (X 0 - X 1: MvPolynomial (Fin 2) ℤ) ∈ weightedHomogeneousSubmodule ℤ
      (fun _: Fin 2 => e) e :=
    Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h0)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 h
end surjectiveEqCoeff
/-- 取expTheorem4为n -/
abbrev expTheorem4 (n: ℕ): Option (Fin 3) → ℕ := fun _ => n
/-- 取elim98为o.elim c ω -/
def elim98 (ω: Fin 3 → ℝ) (c: ℝ): Option (Fin 3) → ℝ := fun o => o.elim c ω
/-- 按条件分段定义expTheorem5 -/
def expTheorem5 (a b: ℝ): Fin 3 → ℝ := fun l => if l = 2 then b else a
/-- 用积定义expTheorem2 -/
def expTheorem2 (p n: ℕ) (a: ProjH (expTheorem4 n)) (o: Option (Fin 3)): ℝ := (domDeg p a o: ℝ) * p / (p :
    ℝ)^n
/-- 推出0≤expTheorem2 p n a o -/
theorem valNonneg227 (p n: ℕ) (a: ProjH (expTheorem4 n)) (o: Option (Fin
    3)): 0 ≤ expTheorem2 p n a o :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)
/-- 环化简，将idlEqP化为和 -/
theorem elimEqAdd7 {p: ℕ} [Fact p.Prime] {n: ℕ} (ω: Fin 3 → ℝ) (c: ℝ) (a: ProjH (expTheorem4
    n)) :
    idlEqP p (elim98 ω c) a = ω 0 * expTheorem2 p n a (some 0) + ω 1 * expTheorem2 p n a (some
            1) + ω 2 * expTheorem2 p n a
            (some 2) +
      c * expTheorem2 p n a none := by
  rw [depE, Fintype.sum_option, Fin.sum_univ_three]
  simp only [elim98, Option.elim_none, Option.elim_some, expTheorem2]
  ring
/-- 推出expTheorem5 a b 0=a -/
theorem aE82 (a b: ℝ): expTheorem5 a b 0 = a := ite_eq_right (by decide)
/-- 推出expTheorem5 a b 1=a -/
theorem aE86 (a b: ℝ): expTheorem5 a b 1 = a := ite_eq_right (by decide)
/-- 按定义得expTheorem5 a b 2=b -/
theorem bE24 (a b: ℝ): expTheorem5 a b 2 = b := ite_eq_left rfl
/-- 分情形得0≤elim98 ω c o -/
theorem elimNonneg {ω: Fin 3 → ℝ} {c: ℝ} (hω: ∀ l, 0 ≤ ω l) (hc: 0 ≤ c) (o: Option
    (Fin 3)) :
    0 ≤ elim98 ω c o := by
  cases o
  · exact hc
  · exact hω _
/-- 分类得0≤expTheorem5 a b l -/
theorem valNonneg228 {a b: ℝ} (ha: 0 ≤ a) (hb: 0 ≤ b) (l: Fin
    3): 0 ≤ expTheorem5 a b l := by
  unfold expTheorem5
  split_ifs
  · exact hb
  · exact ha
section relation
variable (p: ℕ) [Fact p.Prime] (n: ℕ) (F: MvPolynomial (Fin 2) ℤ)
/-- 用重标号定义sf89 -/
def sf89: psIdl (ResGeo.PFC p) (arRoth2 n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p) (expTheorem4
    n) :=
  rename (SigDep.elimInrDep2 (dep := expTheorem4 n) (natural37 := arRoth2 n)
      (fun i => some (Fin.castSucc i)) fun _ => rfl)
/-- 用重标号定义sf116 -/
def sf116: psIdl (ResGeo.PFC p) (fun _: Fin 2 => n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC
    p)
    (expTheorem4 n) :=
  rename (SigDep.elimInrDep2 (dep := expTheorem4 n) (natural37 := fun _: Fin 2 => n)
    (fun i => if i = 0 then some 2 else none) fun _ => rfl)
/-- 用差定义wittSF14 -/
def wittSF14: WittVector p (psIdl (ResGeo.PFC p) (fun _: Fin 2 => n)) :=
  aevalId p (fun _: Fin 2 => n) (ResGeo.PFC p) 0 - aevalId p (fun _: Fin 2 => n) (ResGeo.PFC p) 1
/-- 用差定义wittSF10 -/
def wittSF10: WittVector p (psIdl (ResGeo.PFC p) (expTheorem4 n)) :=
  aevalId p (expTheorem4 n) (ResGeo.PFC p) (some 2) - aevalId p (expTheorem4 n) (ResGeo.PFC p) none
/-- 用映射定义wittSF15 -/
def wittSF15: WittVector p (psIdl (ResGeo.PFC p) fun _: Fin 3 => n) :=
  WittVector.map (sf48 p n).toRingHom (wittSF2 p n F)
/-- 由v.1.1.elim构造sf101 -/
def sf101 (v: inrE (expTheorem4 n)): psIdl (ResGeo.PFC p) fun _: Unit => n :=
  v.1.1.elim (X ⟨((), v.1.2), v.2⟩) fun _ => 1
/-- 由v.1.1.elim构造elimInr36 -/
def elimInr36 (v: inrE (expTheorem4 n)): psIdl (ResGeo.PFC p) fun _: Fin 3 => n :=
  v.1.1.elim 1 fun l => X ⟨(l, v.1.2), v.2⟩
/-- 用积定义sf94 -/
def sf94 (v: inrE (expTheorem4 n)): psIdl (ResGeo.PFC p) fun _: Fin 3 => n :=
  ev (ResGeo.PFC p) (fun _: Unit => n) (mvPAux33 p n F) (sf101 p n v) * elimInr36 p n v
/-- 取sf104为aeval (sf94 p n F) -/
def sf104: psIdl (ResGeo.PFC p) (expTheorem4 n) →ₐ[ResGeo.PFC p] psIdl
    (ResGeo.PFC p) fun _: Fin 3 => n :=
  aeval (sf94 p n F)
/-- 指定变量的代数求值 -/
def sf110: psIdl (ResGeo.PFC p) (fun _: Fin 2 => n) →ₐ[ResGeo.PFC p] psIdl
    (ResGeo.PFC p) fun _: Fin 3 => n :=
  aeval fun v => if v.1.1 = 0 then X ⟨(2, v.1.2), v.2⟩ else (wittSF15 p n F).coeff v.1.2
/-- 把sf94化为系数 -/
theorem sfEqMvP4 (j: ℕ) (hj: j < n): sf94 p n F ⟨(none, j), hj⟩ =
    (mvPAux33 p n F ()).coeff j := by
  show ev _ _ _ (X _) * 1 = _
  rw [mul_one]
  exact aeval_X _ _
/-- 改写求sf94的值 -/
theorem sf22 (l: Fin 3) (j: ℕ) (hj: j < n): sf94 p n F ⟨(some l, j),
    hj⟩ = X
    ⟨(l, j), hj⟩ := by
  show ev _ _ _ 1 * X _ = _
  rw [map_one, one_mul]
/-- 核对sf48 p n (X v)与X相等 -/
theorem castSucc11 (v: inrE (arRoth2 n)) :
    sf48 p n (X v) =
        (X ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩: psIdl (ResGeo.PFC p) fun _: Fin 3 => n) :=
  rename_X _ _
/-- 推出sf104 p n F (sf89 p n q)=sf48 p n q -/
theorem sfId20 (q: psIdl (ResGeo.PFC p) (arRoth2 n)): sf104 p n F
    (sf89 p n q) = sf48 p n q := by
  have h: (sf104 p n F).comp (sf89 p n) = sf48 p n := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, sf89, rename_X, sf104, aeval_X, castSucc11]
    exact sf22 p n F (Fin.castSucc v.1.1) v.1.2 v.2
  exact AlgHom.congr_fun h q
/-- 按定义，把维特映射化为aevalId -/
theorem wittEqEval12 (i: Fin 2) :
    WittVector.map (sf48 p n).toRingHom (aevalId p (arRoth2 n) (ResGeo.PFC p) i) =
      aevalId p (fun _: Fin 3 => n) (ResGeo.PFC p) (Fin.castSucc i) :=
  SigDep.wittEqEval (dep := fun _: Fin 3 => n) (natural37 := arRoth2 n) (φ := Fin.castSucc)
      (fun _ => rfl) i
/-- 按定义，将mvPAux33化为差 -/
theorem mvPEqEval7: mvPAux33 p n F () = aevalId p (fun _: Fin 3 => n)
    (ResGeo.PFC p) 2 - wittSF15 p n F := by
  simp only
      [mvPAux33, mvPAux116, wittSF15, wittSF2, wittVecEqEval7, wittEqEval12, map_sub,
      aeval_X, aeval_rename]; rfl
/-- 分类，把sf104化为系数 -/
theorem sfEqCoeff2 {j: ℕ} (hj: j < n) :
    sf104 p n F ((wittSF10 p n).coeff j) = (wittSF15 p n F).coeff j := by
  have hm: WittVector.map (sf104 p n F).toRingHom (aevalId p (expTheorem4 n) (ResGeo.PFC p) (some
      2)) =
      aevalId p (fun _: Fin 3 => n) (ResGeo.PFC p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, aevalId, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X (sf94 p n F) _).trans (sf22 p n F 2 i hi)
    · exact map_zero _
  have hg: ∀ i < n,
      (WittVector.map (sf104 p n F).toRingHom (aevalId p (expTheorem4 n) (ResGeo.PFC p)
          none)).coeff i =
      (mvPAux33 p n F ()).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, aevalId, dite_eq_left hi]
    exact (aeval_X (sf94 p n F) _).trans (sfEqMvP4 p n F i hi)
  calc sf104 p n F ((wittSF10 p n).coeff j)
      = (WittVector.map (sf104 p n F).toRingHom (wittSF10 p n)).coeff j :=
        (WittVector.map_coeff (sf104 p n F).toRingHom (wittSF10 p n) j).symm
    _ = (aevalId p (fun _: Fin 3 => n) (ResGeo.PFC p) 2 -
          WittVector.map (sf104 p n F).toRingHom (aevalId p (expTheorem4 n) (ResGeo.PFC p) none)).coeff
              j := by
        rw [wittSF10, map_sub, hm]
    _ = (aevalId p (fun _: Fin 3 => n) (ResGeo.PFC p) 2 - mvPAux33 p n F ()).coeff j :=
        coeff307 _ _ _ hg hj
    _ = (wittSF15 p n F).coeff j := by rw [mvPEqEval7, sub_sub_cancel]
variable {p n F}
/-- 逐系数证系数属于smDep2 -/
theorem mvPMemDep4 (hW: PrMvP17) {d: ℕ} (hF: F.IsHomogeneous d) {j: ℕ} (hj: j < n) :
    (mvPAux33 p n F ()).coeff j ∈
      smDep2 p (fun _: Fin 3 => n) (ResGeo.PFC p) (expTheorem5 1 d)
              ((d: ℝ) * (p: ℝ)^(j + 1) / (p: ℝ)^n) := by
  have hD := hW p (Fin 2) (fun _ => d) n d j (X 0 - X 1) (mvPGt39 d) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have h0: WittVector.map (sf110 p n F).toRingHom (aevalId p (fun _: Fin 2 => n) (ResGeo.PFC p)
      0) =
      aevalId p (fun _: Fin 3 => n) (ResGeo.PFC p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, aevalId, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X _ _).trans (ite_eq_left rfl)
    · exact map_zero _
  have h1: ∀ i < n,
      (WittVector.map (sf110 p n F).toRingHom
      (aevalId p (fun _: Fin 2 => n) (ResGeo.PFC p) 1)).coeff i =
      (wittSF15 p n F).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, aevalId, dite_eq_left hi]
    exact (aeval_X _ _).trans (ite_eq_right (by simp))
  have hr: (mvPAux33 p n F ()).coeff j = sf110 p n F
      ((aevalId p (fun _: Fin 2 => n) (ResGeo.PFC p) 0 -
      aevalId p (fun _: Fin 2 => n) (ResGeo.PFC p) 1).coeff j) := by
    calc (mvPAux33 p n F ()).coeff j
        = (aevalId p (fun _: Fin 3 => n) (ResGeo.PFC p) 2 - wittSF15 p n F).coeff j :=
            by rw [mvPEqEval7]
      _ = (aevalId p (fun _: Fin 3 => n) (ResGeo.PFC p) 2 -
            WittVector.map (sf110 p n F).toRingHom
                (aevalId p (fun _: Fin 2 => n) (ResGeo.PFC p) 1)).coeff j :=
          (coeff307 _ _ _ h1 hj).symm
      _ = (WittVector.map (sf110 p n F).toRingHom (aevalId p (fun _: Fin 2 => n) (ResGeo.PFC p) 0 -
            aevalId p (fun _: Fin 2 => n) (ResGeo.PFC p) 1)).coeff j := by rw [map_sub, h0]
      _ = _ := WittVector.map_coeff _ _ _
  rw [hr, sf110]
  refine evalDep9 _ (fun _ => (d: ℝ)) ?_ hD
  rintro ⟨⟨l, i⟩, hi⟩
  by_cases hl: l = 0
  · subst hl
    have h := SigDep.depDep2 (p := p) (K := ResGeo.PFC p) (dep := fun _: Fin 3 => n)
        (ω := expTheorem5 1 d)
      ⟨(2, i), hi⟩ 1
    rw [pow_one, Nat.cast_one, one_mul, bE24] at h
    show (if (0: Fin 2) = 0 then _ else _) ∈ _
    rw [ite_eq_left rfl]
    exact h
  · have hf := hW p (Fin 2) 1 n d i F hF hi
    have hw: ∀ k: Fin 2, expTheorem5 1 d (Fin.castSucc k) = (((1: Fin 2 → ℕ) k: ℕ): ℝ) := by
      intro k
      fin_cases k <;> simp [expTheorem5, Fin.ext_iff]
    have he := renameSmDep2 (p := p) (K := ResGeo.PFC p) (dep := fun _: Fin 3 => n)
        (natural82 := arRoth2 n)
      (φ := Fin.castSucc) (ω := expTheorem5 1 d) (fun _ => rfl) hw hf
    rw [mul_div_assoc] at he
    show (if l = 0 then _ else _) ∈ _
    rw [ite_eq_right hl, wittSF15, WittVector.map_coeff]
    exact he
/-- 分类证系数属于smDep2 -/
theorem coeffDep14 (hW: PrMvP17) (e: ℕ) {w: Option (Fin 3) → ℝ} (hm: w (some 2) = e)
    (hg: w none = e) {j: ℕ} (hj: j < n) :
    (wittSF10 p n).coeff j ∈ smDep2 p (expTheorem4 n) (ResGeo.PFC p) w
        ((e: ℝ) * (p: ℝ)^(j + 1) / (p: ℝ)^n) := by
  have hD := hW p (Fin 2) (fun _ => e) n e j (X 0 - X 1) (mvPGt39 e) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have hw: ∀ k: Fin 2, w (if k = 0 then some 2 else none) = (e: ℝ) := by
    intro k
    by_cases hk: k = 0
    · rw [ite_eq_left hk, hm]
    · rw [ite_eq_right hk, hg]
  have hmapAux: WittVector.map (sf116 p n).toRingHom (wittSF14 p n) = wittSF10 p n := by
    rw [wittSF14, map_sub, sf116, SigDep.wittEqEval,
        SigDep.wittEqEval]; rfl
  rw [← hmapAux, WittVector.map_coeff]
  exact renameSmDep2 (p := p) (K := ResGeo.PFC p) (dep := expTheorem4 n) (natural82 := fun _: Fin 2 =>
      n)
    (φ := fun i: Fin 2 => if i = 0 then some 2 else none) (ω := w) (c := fun _ => (e: ℝ))
        (fun _ => rfl) hw hD
end relation
end ExpBd.RothTheorem
end
end

/- P.M18118 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic
open APF APF.PPM.WCP MvPolynomial
section lift
variable {p: ℕ} [Fact p.Prime] {n: ℕ} {F: MvPolynomial (Fin 2) ℤ}
/-- 选取E₀实现sf104等式 -/
theorem sfId35 (hW: PrMvP17) {A: psIdl (ResGeo.PFC p) (arRoth2 n)} {t: ℝ}
    (hA: A ∈ idealDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF2 p n F) t) :
    ∃ E₀ ∈ smDep3 p (expTheorem4 n) (ResGeo.PFC p) (elim98 (expTheorem5 0 1) 1) t,
        sf104 p n F E₀ = sf48 p n A := by
  have htRank: (sf104 p n F).comp (ev (ResGeo.PFC p) (fun _: Unit => n) fun _ => wittSF10 p n) =
      (sf48 p n).comp
          (ev (ResGeo.PFC p) (fun _: Unit => n) fun _ => wittSF2 p n F) := by
    refine MvPolynomial.algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ev, ev, aeval_X, aeval_X]
    exact (sfEqCoeff2 p n F u.2).trans (WittVector.map_coeff _ _ _)
  have hφ: ∀ u: inrE fun _: Unit => n, (wittSF10 p n).coeff u.1.2 ∈
      smDep2 p (expTheorem4 n) (ResGeo.PFC p) (elim98 (expTheorem5 0 1) 1)
              ((1: Unit → ℝ) u.1.1 * natBd p u) := by
    intro u
    have h := coeffDep14 (p := p) (n := n) hW 1 (w := elim98 (expTheorem5 0 1) 1)
        (by simp [elim98, expTheorem5])
      (by simp [elim98]) u.2
    rw [Nat.cast_one, one_mul] at h
    show _ ∈ smDep2 _ _ _ _ (1 * ((p: ℝ)^(u.1.2 + 1) / (p: ℝ)^n))
    rw [one_mul]
    exact h
  have hA': A ∈ Submodule.span (psIdl (ResGeo.PFC p) (arRoth2 n))
      ((smDep3 p (fun _: Unit => n) (ResGeo.PFC p) 1 t).map
        (ev (ResGeo.PFC p) (fun _: Unit => n) fun _ => wittSF2 p n F).toLinearMap: Set _) := hA
  clear hA
  induction hA' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 (SetLike.mem_coe.1 hx)
    exact ⟨ev (ResGeo.PFC p) (fun _: Unit => n) (fun _ => wittSF10 p n) q,
      evalDep3 (fun u => (wittSF10 p n).coeff u.1.2) 1 hφ hq, AlgHom.congr_fun htRank q⟩
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    obtain ⟨E₂, h₂, e₂⟩ := hy
    exact ⟨E₁ + E₂, add_mem h₁ h₂, by rw [map_add, map_add, e₁, e₂]⟩
  | smul a x _ hx =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    have h₀: sf89 p n a ∈ smDep3 p (expTheorem4 n) (ResGeo.PFC p) (elim98
        (expTheorem5 0 1) 1) 0 :=
      depIffSupp3.2 fun b _ => degNonneg (elimNonneg (valNonneg228 le_rfl zero_le_one)
          zero_le_one) b
    have h₂ := mulDep4 h₀ h₁
    rw [zero_add] at h₂
    exact ⟨sf89 p n a * E₁, h₂, by rw [map_mul, e₁, sfId20,
        smul_eq_mul, map_mul]⟩
/-- 选取E₁满足E₁ -/
theorem smDepId4 (hW: PrMvP17) {d: ℕ} (hF: F.IsHomogeneous d)
    {A: psIdl (ResGeo.PFC p) (arRoth2 n)} {E t: ℝ} (hMulLeExp_5: A ∈ smDep2 p (arRoth2 n) (ResGeo.PFC p) 1 E)
    (hA: A ∈ idealDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF2 p n F) t) :
    ∃ E₁, E₁ ∈ smDep2 p (expTheorem4 n) (ResGeo.PFC p) (elim98 (expTheorem5 1 d) d) E ∧
      E₁ ∈ smDep3 p (expTheorem4 n) (ResGeo.PFC p) (elim98 (expTheorem5 0 1) 1) t ∧
          sf104 p n F E₁ = sf48 p n A := by
  classical
  obtain ⟨E₀, dist12, hψ⟩ := sfId35 hW hA
  have hvar: ∀ v, sf94 p n F v ∈ smDep2 p (fun _: Fin 3 => n) (ResGeo.PFC p) (expTheorem5
      1 d)
      (elim98 (expTheorem5 1 d) d v.1.1 * natBd p v) := by
    rintro ⟨⟨_ | l, j⟩, hj⟩
    · rw [sfEqMvP4]
      have h := mvPMemDep4 (p := p) hW hF hj
      rw [mul_div_assoc] at h
      exact h
    · rw [sf22]
      have h := SigDep.depDep2 (p := p) (K := ResGeo.PFC p) (ω := expTheorem5 1 d)
        (dep := fun _: Fin 3 => n) ⟨(l, j), hj⟩ 1
      rw [pow_one, Nat.cast_one, one_mul] at h
      exact h
  have htermA: ∀ (a: ProjH (expTheorem4 n)) (x: ResGeo.PFC p), sf104 p n F (monomial a x) ∈
      smDep2 p (fun _: Fin 3 => n) (ResGeo.PFC p) (expTheorem5 1 d)
              (idlEqP p (elim98 (expTheorem5 1 d) d) a) :=
    fun a x => evalDep4 _ _ hvar a x
  obtain ⟨S₁, hS₁⟩: ∃ S₁, S₁ = ∑ a ∈ E₀.support.filter
      (fun a => idlEqP p (elim98 (expTheorem5 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩: ∃ S₂, S₂ = ∑ a ∈ E₀.support.filter
      (fun a => ¬ idlEqP p (elim98 (expTheorem5 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  have hsum: sf104 p n F S₁ + sf104 p n F S₂ = sf48 p n A := by
    rw [← map_add, hS₁, hS₂, Finset.sum_filter_add_sum_filter_not, ← E₀.as_sum, hψ]
  have h1: sf104 p n F S₁ ∈ smDep2 p (fun _: Fin 3 => n) (ResGeo.PFC p) (expTheorem5 1 d) E := by
    rw [hS₁, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd: idlEqP p (elim98 (expTheorem5 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact htermA a _
  have h2: ∀ b ∈ (sf104 p n F S₂).support, idlEqP p (expTheorem5 1 d) b ≠ E := by
    have hmem: sf104 p n F S₂ ∈ restrictSupport
        (ResGeo.PFC p) {b | idlEqP p (expTheorem5 1 d) b ≠ E} := by
      rw [hS₂, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hd: ¬ idlEqP p (elim98 (expTheorem5 1 d) d) a = E := (Finset.mem_filter.1 ha).2
      refine (mem_restrictSupport_iff _).2 fun b hb => ?_
      show idlEqP p (expTheorem5 1 d) b ≠ E
      rw [depIffSupp2.1 (htermA a _) b hb]
      exact hd
    exact fun b hb => (mem_restrictSupport_iff _).1 hmem (Finset.mem_coe.2 hb)
  have hembAux: sf48 p n A ∈ smDep2 p (fun _: Fin 3 => n) (ResGeo.PFC p)
      (expTheorem5 1 d) E :=
    renameSmDep2 (p := p) (K := ResGeo.PFC p) (dep := fun _: Fin 3 => n) (natural82 := arRoth2 n)
      (φ := Fin.castSucc) (ω := expTheorem5 1 d) (c := 1) (fun _ => rfl)
      (fun k => by fin_cases k <;> simp [expTheorem5, Fin.ext_iff]) hMulLeExp_5
  have h3: sf104 p n F S₂ = sf48 p n A - sf104 p n F S₁ := by
    rw [← hsum, add_sub_cancel_left]
  have h4: sf104 p n F S₂ = 0 :=
    qEqZero12 (h3 ▸ Submodule.sub_mem _ hembAux h1) h2
  refine ⟨S₁, ?_, ?_, ?_⟩
  · rw [hS₁]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd: idlEqP p (elim98 (expTheorem5 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact monomialDep3 _ a _
  · rw [hS₁]
    exact Submodule.sum_mem _ fun a ha =>
      qDep15 (monomialDep3 _ a _) (depIffSupp3.1 dist12 a (Finset.mem_filter.1 ha).1)
  · rw [← hsum, h4, add_zero]
/-- 化简证sf104属于积 -/
theorem sfMemSm7 {k: ℕ} {E: ℝ} (a: ProjH (expTheorem4 n)) (x: ResGeo.PFC p)
    (h1: 1 ≤ idlEqP p (elim98 0 1) a) (hk: idlEqP p (elim98 0 1) a ≤ k) (hE: idlEqP p
        (elim98 1 0) a ≤ E) :
    sf104 p n F (monomial a x) ∈
      sm15 p (ResGeo.PFC p) n k (mvPAux33 p n F) * smDep p (fun _: Fin 3 => n)
          (ResGeo.PFC p) 1 E := by
  have hrel: sf94 p n F =
      fun v => ev (ResGeo.PFC p) (fun _: Unit => n) (mvPAux33 p n F) (sf101 p n v)
          * elimInr36 p n v := rfl
  rw [sf104, hrel, eval277]
  refine Submodule.mul_mem_mul ?_ ?_
  · have hg: aeval
      (fun v => ev (ResGeo.PFC p) (fun _: Unit => n) (mvPAux33 p n F) (sf101 p n v))
        (monomial a (1: ResGeo.PFC p)) =
          ev (ResGeo.PFC p) (fun _: Unit => n) (mvPAux33 p n F)
              (aeval (sf101 p n) (monomial a (1: ResGeo.PFC p))) :=
      by simp only [aeval_monomial, Finsupp.prod, map_one, one_mul, map_prod, map_pow]
    have hφ: ∀ v, sf101 p n v ∈ smDep2 p (fun _: Unit => n) (ResGeo.PFC p) 1
        (elim98 0 1 v.1.1 * natBd p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · have h := SigDep.depDep2 (p := p) (K := ResGeo.PFC p) (dep := fun _: Unit => n)
          (ω := (1: Unit → ℝ))
          ⟨((), j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
      · show (1: psIdl _ _) ∈ smDep2 _ _ _ _ (0 * natBd p _)
        rw [zero_mul, ← C_1]
        exact depDep12 _ 1
    have hq := evalDep4 (sf101 p n) (elim98 0 1) hφ a (1: ResGeo.PFC p)
    have hmem: ev (ResGeo.PFC p) (fun _: Unit => n) (mvPAux33 p n F)
        (aeval (sf101 p n) (monomial a (1: ResGeo.PFC p))) ∈
        sm15 p (ResGeo.PFC p) n k (mvPAux33 p n F) :=
      Submodule.mem_map_of_mem
          (f := (ev (ResGeo.PFC p) (fun _: Unit => n) (mvPAux33 p n F)).toLinearMap)
        (Submodule.mem_inf.2 ⟨qDep15 hq h1, pDep hq hk⟩)
    convert hmem using 1
  · have hx: ∀ v, elimInr36 p n v ∈ smDep2 p (fun _: Fin 3 => n) (ResGeo.PFC p) 1
      (elim98 1 0 v.1.1 * natBd p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · show (1: psIdl _ _) ∈ smDep2 _ _ _ _ (0 * natBd p _)
        rw [zero_mul, ← C_1]
        exact depDep12 _ 1
      · have h := SigDep.depDep2 (p := p) (K := ResGeo.PFC p) (dep := fun _: Fin 3 => n)
          (ω := (1: Fin 3 → ℝ))
          ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
    exact pDep (evalDep4 _ _ hx a x) hE
end lift
/-- 选取P满足归属条件 -/
theorem lamH0 (hW: PrMvP17): PrMvP36 := by
  intro p _ n d k t F A E κ lam s τ hn hF hA natural42 isInt181 hκ hlam hs h0 h0Aux h1 h1Aux h2 h2'
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hLamEqMulNonneg_2: κ * lam = 0 := by
      have h := h2.trans h2'
      push_cast at h
      nlinarith [mul_nonneg hκ hlam]
    refine ⟨sf48 p n A, Submodule.mem_inf.2 ⟨?_, ?_⟩, by rw [sub_self]; exact zero_mem _⟩
    · exact pDep
        (renameSmDep2 (p := p) (K := ResGeo.PFC p) (dep := fun _: Fin 3 => n)
        (natural82 := arRoth2 n) (φ := Fin.castSucc) (ω := 1) (c := 1) (fun _ => rfl) (fun _ => rfl) hA) natural42
    · have inl60: ∀ l: Fin 2, τ (Fin.castSucc l) ≤ (1 + s) * lam * (1: Fin 2 → ℝ) l := by
        intro l
        fin_cases l
        · simpa using h0Aux
        · simpa using h1Aux
      have hτ: A ∈ smDep p (arRoth2 n) (ResGeo.PFC p) (fun l => τ (Fin.castSucc l))
          ((1 + s) * lam * E) :=
        depIffSupp.2 fun b hb => (suppLeSumLe inl60 b).trans_eq
            (by rw [mul840, depIffSupp2.1 hA b hb])
      have hr := SigDep.renameSmDep (p := p) (K := ResGeo.PFC p) (dep := fun _: Fin 3 => n)
        (natural37 := arRoth2 n) (φ := Fin.castSucc) (fun _ => rfl) hτ
      refine qMemDep hr (le_of_eq ?_)
      have e: lam * ((1 + s) * E - κ * ((t: ℝ) - 1)) = (1 + s) * lam * E - κ * lam *
          ((t: ℝ) - 1) := by ring
      rw [e, hLamEqMulNonneg_2]
      ring
  · have hd1Aux: (1: ℝ) ≤ d := by exact_mod_cast hd
    have hLamEqMulNonneg_2: 0 ≤ κ * lam := mul_nonneg hκ hlam
    obtain ⟨E₁, hCoeffMemBd, hCastSucc_8, hψ⟩ := smDepId4 hW hF hA isInt181
    obtain ⟨L, hL⟩: ∃ L, L = ∑ a ∈ E₁.support.filter (fun a => idlEqP p (elim98 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩: ∃ H, H = ∑ a ∈ E₁.support.filter (fun a => ¬ idlEqP p (elim98 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    have hsplit: E₁ = L + H := by
      rw [hL, hH, Finset.sum_filter_add_sum_filter_not]
      exact E₁.as_sum
    have hT: ∀ a ∈ E₁.support, expTheorem2 p n a (some 0) + expTheorem2 p n a (some
        1) + d * expTheorem2 p n a (some 2) +
        d * expTheorem2 p n a none = E ∧ (t: ℝ) ≤ expTheorem2 p n a (some 2) + expTheorem2 p n a none := by
      intro a ha
      have e1 := elimEqAdd7 (p := p) (n := n) (expTheorem5 1 d) d a
      have e2 := elimEqAdd7 (p := p) (n := n) (expTheorem5 0 1) 1 a
      rw [aE82, aE86, bE24, depIffSupp2.1 hCoeffMemBd a ha] at e1
      rw [aE82, aE86, bE24] at e2
      have ht := depIffSupp3.1 hCastSucc_8 a ha
      rw [e2] at ht
      constructor <;> linarith
    have hg: ∀ a, idlEqP p (elim98 0
        1) a = expTheorem2 p n a none := fun a => by rw [elimEqAdd7]; simp
    have hxyz: ∀ a, idlEqP p (elim98 1 0) a = expTheorem2 p n a (some 0) + expTheorem2 p n a (some
        1) + expTheorem2 p n a
        (some 2) :=
      fun a => by rw [elimEqAdd7]; simp
    have honeA: ∀ a, idlEqP p (elim98 1 d) a =
        expTheorem2 p n a (some 0) + expTheorem2 p n a (some 1) + expTheorem2 p n a (some
            2) + d * expTheorem2 p n a none :=
      fun a => by rw [elimEqAdd7]; simp
    have hVarsEqBy: ∀ v, sf94 p n F v ∈ smDep p (fun _: Fin 3 => n) (ResGeo.PFC p) 1
        (elim98 1 d v.1.1 * natBd p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [sfEqMvP4]
        have h := mvPMemDep4 (p := p) hW hF hj
        rw [mul_div_assoc] at h
        refine qDep17 (fun l => ?_) (pDep h le_rfl)
        unfold expTheorem5
        split_ifs
        · simpa using hd1Aux
        · simp
      · rw [sf22]
        have h := SigDep.depDep2 (p := p) (K := ResGeo.PFC p) (ω := (1: Fin 3 → ℝ))
          (dep := fun _: Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact pDep h le_rfl
    have hSubfldMemSubmDep: ∀ v, sf94 p n F v ∈ smDep p (fun _: Fin 3 => n) (ResGeo.PFC p) τ
        (elim98 τ (d * (1 + s) * lam) v.1.1 * natBd p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [sfEqMvP4]
        have h := mvPMemDep4 (p := p) hW hF hj
        have hs': (mvPAux33 p n F ()).coeff j ∈ smDep p (fun _: Fin 3 => n) (ResGeo.PFC p)
            (fun l => (1 + s) * lam * expTheorem5 1 d l)
                ((1 + s) * lam * ((d: ℝ) * (p: ℝ)^(j + 1) / (p: ℝ)^n)) :=
          depIffSupp.2 fun b hb => by rw [mul840, depIffSupp2.1 h b hb]
        have hInrEqLog: ∀ l, τ l ≤ (1 + s) * lam * expTheorem5 1 d l := by
          intro l
          unfold expTheorem5
          split_ifs with hl
          · subst hl
            nlinarith
          · fin_cases l
            · simpa using h0Aux
            · simpa using h1Aux
            · exact absurd rfl hl
        refine qMemDep (qDep17 hInrEqLog hs') (le_of_eq ?_)
        show _ = d * (1 + s) * lam * ((p: ℝ)^(j + 1) / (p: ℝ)^n)
        ring
      · rw [sf22]
        have h := SigDep.depDep2 (p := p) (K := ResGeo.PFC p) (ω := τ)
          (dep := fun _: Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact pDep h le_rfl
    refine ⟨sf104 p n F L, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hEImpl := (hT a (Finset.mem_filter.1 ha).1).1
      refine qMemDep (evalMemSmDep _ _ hVarsEqBy a _) ?_
      rw [honeA]
      nlinarith [valNonneg227 p n a (some 0), valNonneg227 p n a (some 1), valNonneg227 p
          n a (some 2),
        valNonneg227 p n a none, mul_nonneg (sub_nonneg.2 hd1Aux) (valNonneg227 p n a (some 2))]
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨ha1Aux, ha2Aux⟩ := Finset.mem_filter.1 ha
      obtain ⟨hEImpl, ht'⟩ := hT a ha1Aux
      have coefficientNormMvPolynomial: expTheorem2 p n a none < 1 := by rw [← hg]; exact ha2Aux
      have hT0Aux := valNonneg227 p n a (some 0)
      have cofNorm := valNonneg227 p n a (some 1)
      have hT2Aux := valNonneg227 p n a (some 2)
      have hEquiv5 := valNonneg227 p n a none
      refine qMemDep (evalMemSmDep _ _ hSubfldMemSubmDep a _) ?_
      rw [elimEqAdd7, ← hEImpl]
      nlinarith [mul_le_mul_of_nonneg_right h0Aux hT0Aux, mul_le_mul_of_nonneg_right h1Aux cofNorm,
        mul_le_mul_of_nonneg_right h2' hT2Aux,
        mul_le_mul_of_nonneg_left (show (t: ℝ) - 1 ≤ expTheorem2 p n a (some 2) by linarith) hLamEqMulNonneg_2]
    · have e: sf48 p n A - sf104 p n F L = sf104 p n F H := by
        rw [← hψ, hsplit, map_add, add_sub_cancel_left]
      rw [e, hH, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨ha1Aux, ha2Aux⟩ := Finset.mem_filter.1 ha
      obtain ⟨hEImpl, _⟩ := hT a ha1Aux
      have coefficientNormMvPolynomial: 1 ≤ expTheorem2 p n a none := by rw [← hg]; exact not_lt.1 ha2Aux
      have hT0Aux := valNonneg227 p n a (some 0)
      have cofNorm := valNonneg227 p n a (some 1)
      have hT2Aux := valNonneg227 p n a (some 2)
      have hMulEqMulNonneg_98: 0 ≤ (d: ℝ) * expTheorem2 p n a (some 2) := mul_nonneg (by positivity) hT2Aux
      have hMulEqLeMulOfOneLeLeft_19: expTheorem2 p n a none ≤ d * expTheorem2 p n a none := le_mul_of_one_le_left (by
          linarith) hd1Aux
      have hMulBd62: expTheorem2 p n a (some 2) ≤ d * expTheorem2 p n a (some
          2) := le_mul_of_one_le_left hT2Aux hd1Aux
      exact sfMemSm7 a _ (by rw [hg]; exact coefficientNormMvPolynomial) (by rw [hg]; linarith)
        (by rw [hxyz]; linarith)
end ExpBd.RothTheorem
end
end
end

/- P.M87120 -/
section
section
namespace ExpBd.RothTheorem
/-- 选取P满足归属条件 -/
theorem expTheorem3: PrMvP36 := lamH0 smSuppIff
end ExpBd.RothTheorem
end
end

/- P.M49390 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 按条件分段定义arRoth32 -/
def arRoth32: Fin 2 → ℝ := fun l => if l = 0 then 1 else 0
/-- 用条件集定义arRoth36 -/
def arRoth36 (p n: ℕ) (e: ℝ): Set (ProjH (arRoth2 n)) := {a | idlEqP p 1 a = e}
/-- 用条件集定义arRoth74 -/
def arRoth74 (p n: ℕ) (e ν: ℝ): Set (ProjH (arRoth2 n)) := {a | idlEqP p 1 a = e ∧ idlEqP p arRoth32 a < ν}
/-- 要求存在σ满足各项条件 -/
def PrVec22: Prop :=
  ∀ (p: ℕ) [Fact p.Prime] (n: ℕ) (α β: WittVector p (ResGeo.PFC p)),
      (α.coeff 0 ≠ 0 ∨ β.coeff 0 ≠ 0) →
    ∃ σ: psIdl (ResGeo.PFC p) (arRoth2 n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p) (arRoth2 n),
        Function.Injective σ ∧
      (∀ (γ: ℝ) (Q: psIdl (ResGeo.PFC p) (arRoth2 n)), Q ∈ smDep2 p (arRoth2 n) (ResGeo.PFC p) 1 γ →
        σ Q ∈ smDep2 p (arRoth2 n) (ResGeo.PFC p) 1 γ) ∧
      ∀ (t: ℝ) (Q: psIdl (ResGeo.PFC p) (arRoth2 n)),
        Q ∈ idealDep2 p (ResGeo.PFC p) (arRoth2 n) n (aevalId p (arRoth2 n) (ResGeo.PFC p) 0) t →
        σ Q ∈ idealDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF p n α β) t
end ExpBd.RothTheorem
end
end
end

/- P.M06143 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open APF APF.PPM.WCP MvPolynomial
section Grading
variable (p: ℕ) [Fact p.Prime] (n: ℕ)
omit [Fact p.Prime] in
/-- 取arRoth91为(p:ℤ)^v.1.2 -/
def arRoth91 (v: inrE (arRoth2 n)): ℤ := (p: ℤ)^v.1.2
/-- 由N和one构造sf93 -/
def sf93: WVD.MulSubgroups (psIdl (ResGeo.PFC p) (arRoth2 n)) where
  F N := (weightedHomogeneousSubmodule (ResGeo.PFC p) (arRoth91 p n) N).toAddSubgroup
  one := show IsWeightedHomogeneous (arRoth91 p n) (1: psIdl (ResGeo.PFC p) (arRoth2 n)) 0 from
    isWeightedHomogeneous_one _ _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from
      IsWeightedHomogeneous.mul ha hb
/-- 按定义证属于F的判据 -/
theorem sfIffIsHom {P: psIdl (ResGeo.PFC p) (arRoth2 n)} {N: ℤ} :
    P ∈ (sf93 p n).F N ↔ IsWeightedHomogeneous (arRoth91 p n) P N := Iff.rfl
omit [Fact p.Prime] in
/-- 环化简，将idlEqP化为积 -/
theorem finsupp91 (a: ProjH (arRoth2 n)) :
    idlEqP p 1 a = (Finsupp.weight (arRoth91 p n) a: ℝ) * ((p: ℝ) / (p: ℝ)^n) := by
  rw [idlEqP, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Int.cast_sum,
      Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only
      [natBd, arRoth91, Pi.one_apply, one_mul, nsmul_eq_mul, Int.cast_mul,
      Int.cast_pow,
    Int.cast_natCast, arRoth2]
  ring
/-- 改写证P属于smDep2 -/
theorem pDep8 {P: psIdl (ResGeo.PFC p) (arRoth2 n)} {N: ℤ}
    (hP: P ∈ (sf93 p n).F N) :
    P ∈ smDep2 p (arRoth2 n) (ResGeo.PFC p) 1 ((N: ℝ) * ((p: ℝ) / (p: ℝ)^n)) := by
  show P ∈ restrictSupport (ResGeo.PFC p) {a | idlEqP p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  show idlEqP p 1 a = _
  rw [finsupp91, (sfIffIsHom p n).1 hP (mem_support_iff.1 ha)]
/-- 改写证代数映射属于F -/
theorem algSF (c: ResGeo.PFC p) :
    algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (arRoth2 n)) c ∈ (sf93 p n).F 0 := by
  rw [sfIffIsHom, MvPolynomial.algebraMap_eq]
  exact isWeightedHomogeneous_C _ _
/-- 用dite_eq_left推出WVD.AnalyticAtH -/
theorem sfEval2 (l: Fin 2) (m: ℕ) :
    WVD.AnalyticAtH (sf93 p n) 1 m (aevalId p (arRoth2 n) (ResGeo.PFC p) l) := fun j _ => by
  by_cases h: j < n
  · have e: (aevalId p (arRoth2 n) (ResGeo.PFC p) l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [aevalId, WittVector.coeff_mk]; exact dite_eq_left h
    rw [e, one_mul]
    exact (sfIffIsHom p n).2 (isWeightedHomogeneous_X _ _ _)
  · have e: (aevalId p (arRoth2 n) (ResGeo.PFC p) l).coeff j = 0 := by
      simp only [aevalId, WittVector.coeff_mk]; exact dite_eq_right h
    rw [e]; exact zero_mem _
end Grading
section Substitution
variable (p: ℕ) [Fact p.Prime] (n: ℕ)
/-- 指定变量的代数求值 -/
def sf87 (B: Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p))) :
    psIdl (ResGeo.PFC p) (arRoth2 n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p) (arRoth2 n) :=
  aeval fun v => (WVD.arActA B (aevalId p (arRoth2 n) (ResGeo.PFC p)) v.1.1).coeff v.1.2
variable {p n}
/-- 把sf87化为系数 -/
theorem sfEqAct (B: Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p)))
    (v: inrE (arRoth2 n)) :
    sf87 p n B (X v) = (WVD.arActA B (aevalId p (arRoth2 n) (ResGeo.PFC p)) v.1.1).coeff v.1.2 := by
  rw [sf87, aeval_X]
/-- 将系数写作X值 -/
theorem evalEqInr2 (l: Fin 2) {j: ℕ} (h: j < n) :
    (aevalId p (arRoth2 n) (ResGeo.PFC p) l).coeff j = X ⟨(l, j), h⟩ := by
  simp only [aevalId, WittVector.coeff_mk]; exact dite_eq_left h
/-- 用外延性，把comp化为sf87 -/
theorem sf27 (B C: Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p))) :
    (sf87 p n B).comp (sf87 p n C) = sf87 p n (C * B) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, sfEqAct, sfEqAct, ← WVD.arAct4]
  have hmapAux: sf87 p n B ((WVD.arActA C (aevalId p (arRoth2 n) (ResGeo.PFC p)) v.1.1).coeff v.1.2) =
      (WittVector.map
          (sf87 p n B: psIdl (ResGeo.PFC p) (arRoth2 n) →+* psIdl (ResGeo.PFC p) (arRoth2 n))
        (WVD.arActA C (aevalId p (arRoth2 n) (ResGeo.PFC p)) v.1.1)).coeff v.1.2 := by
    rw [WittVector.map_coeff]; rfl
  rw [hmapAux, WVD.wittEqAct]
  have ht: ∀ i, WittVector.truncate n
      (WittVector.map
          (sf87 p n B: psIdl (ResGeo.PFC p) (arRoth2 n) →+* psIdl (ResGeo.PFC p) (arRoth2 n))
        (aevalId p (arRoth2 n) (ResGeo.PFC p) i)) =
      WittVector.truncate n (WVD.arActA B (aevalId p (arRoth2 n) (ResGeo.PFC p)) i) := fun i => by
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
        evalEqInr2 i j.2]
    exact sfEqAct B _
  have h := congrArg (TruncatedWittVector.coeff (⟨v.1.2, v.2⟩: Fin n))
      (WVD.wittVecE7 C ht v.1.1)
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h
/-- 按定义，把sf87化为AlgHom.id -/
theorem sfEqHom: sf87 p n (1: Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p))) =
    AlgHom.id (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (arRoth2 n)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [sfEqAct, WVD.arEqEval, AlgHom.id_apply, evalEqInr2 v.1.1 v.2]
  rfl
/-- 化简证sf87 p n B为单射 -/
theorem injSF3 {B: Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p))}
    (hB: IsUnit B.det) :
    Function.Injective (sf87 p n B) := by
  have h: (sf87 p n B⁻¹).comp (sf87 p n B) =
      AlgHom.id (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (arRoth2 n)) := by
    rw [sf27, Matrix.mul_nonsing_inv _ hB, sfEqHom]
  exact Function.LeftInverse.injective (g := sf87 p n B⁻¹) fun Q => by
    simpa using DFunLike.congr_fun h Q
/-- 改写证系数属于F -/
theorem arSF (B: Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p)))
    (v: inrE (arRoth2 n)) :
    (WVD.arActA B (aevalId p (arRoth2 n) (ResGeo.PFC p)) v.1.1).coeff v.1.2 ∈
      (sf93 p n).F (arRoth91 p n v) := by
  have h := WVD.AnalyticAtH.arActA (algSF p n) B
    (fun i => sfEval2 p n i v.1.2) v.1.1 v.1.2 le_rfl
  rw [one_mul] at h
  exact h
/-- 改写证arRoth91加权齐次 -/
theorem isWtSF
    (B: Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p)))
    (a: ProjH (arRoth2 n)) (c: ResGeo.PFC p) :
    IsWeightedHomogeneous (arRoth91 p n) (sf87 p n B (monomial a c))
      (Finsupp.weight (arRoth91 p n) a) := by
  have hprodA := IsWeightedHomogeneous.prod a.support
    (fun v => (WVD.arActA B (aevalId p (arRoth2 n) (ResGeo.PFC p)) v.1.1).coeff v.1.2^a v)
    (fun v => a v • arRoth91 p n v)
    fun v _ => ((sfIffIsHom p n).1 (arSF B v)).pow (a v)
  have h := (isWeightedHomogeneous_C (arRoth91 p n) c).mul hprodA
  rw [zero_add] at h
  rw [sf87, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.weight_apply]
  exact h
/-- 改写证sf87 p n B Q属于smDep2 -/
theorem sfDep17 (B: Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p))) {γ: ℝ}
    {Q: psIdl (ResGeo.PFC p) (arRoth2 n)} (hQ: Q ∈ smDep2 p (arRoth2 n) (ResGeo.PFC p) 1 γ) :
    sf87 p n B Q ∈ smDep2 p (arRoth2 n) (ResGeo.PFC p) 1 γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hdegAux: idlEqP p 1 a = γ := ((mem_restrictSupport_iff _).1 hQ) ha
  have h := pDep8 p n
    ((sfIffIsHom p n).2 (isWtSF B a (Q.coeff a)))
  rwa [← finsupp91, hdegAux] at h
/-- 把comp化为ev -/
theorem sf24 (B: Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p))) :
    (sf87 p n B).comp
        (ev (ResGeo.PFC p) (fun _: Unit => n) (fun _ => aevalId p (arRoth2 n) (ResGeo.PFC p) 0)) =
      ev (ResGeo.PFC p) (fun _: Unit => n)
          (fun _ => WVD.arActA B (aevalId p (arRoth2 n) (ResGeo.PFC p)) 0) := by
  refine MvPolynomial.algHom_ext fun w => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  rw [evalEqInr2 0 w.2]
  exact sfEqAct B _
/-- 把WVD.arActA化为wittSF -/
theorem arAct128 (B: Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p))) :
    WVD.arActA B (aevalId p (arRoth2 n) (ResGeo.PFC p)) 0 = wittSF p n (B 0 0) (B 0 1) := by
  simp only [WVD.arActA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, WVD.coeffEqSupp, wittSF]
/-- 化简证sf87 p n B Q属于idealDep2 -/
theorem sfIdealDep (B: Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p))) {t: ℝ}
    {Q: psIdl (ResGeo.PFC p) (arRoth2 n)}
    (hQ: Q ∈ idealDep2 p (ResGeo.PFC p) (arRoth2 n) n (aevalId p (arRoth2 n) (ResGeo.PFC p) 0) t) :
    sf87 p n B Q ∈ idealDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF p n (B 0 0) (B 0 1)) t := by
  have hle: idealDep2 p (ResGeo.PFC p) (arRoth2 n) n (aevalId p (arRoth2 n) (ResGeo.PFC p) 0) t ≤
      (idealDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF p n (B 0 0) (B 0 1)) t).comap
          (sf87 p n B) := by
    refine Ideal.span_le.2 fun g hg => ?_
    obtain ⟨P, hP, rfl⟩ := hg
    rw [SetLike.mem_coe, Ideal.mem_comap]
    refine Ideal.subset_span (Submodule.mem_map.2 ⟨P, hP, ?_⟩)
    have e := DFunLike.congr_fun (sf24 (n := n) B) P
    rw [AlgHom.comp_apply, arAct128] at e
    simpa using e.symm
  exact hle hQ
end Substitution
/-- 选取σ满足各项条件 -/
theorem matVec8: PrVec22 := by
  intro p _ n α β h
  obtain ⟨B, hB, h0, h1⟩: ∃ B: Matrix (Fin 2) (Fin 2) (WittVector p (ResGeo.PFC p)),
      IsUnit B.det ∧ B 0 0 = α ∧ B 0 1 = β := by
    rcases h with hα | hβ
    · refine ⟨!![α, β; 0, 1], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
      exact WittVector.isUnit_of_coeff_zero_ne_zero α hα
    · refine ⟨!![α, β; 1, 0], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_zero, mul_one, zero_sub]
      exact (WittVector.isUnit_of_coeff_zero_ne_zero β hβ).neg
  subst h0 h1
  exact ⟨sf87 p n B, injSF3 hB, fun γ Q hQ => sfDep17 B hQ,
    fun t Q hQ => sfIdealDep B hQ⟩
end ExpBd.RothTheorem
end
end
end

