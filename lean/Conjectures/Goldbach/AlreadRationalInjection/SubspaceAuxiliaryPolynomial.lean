import Conjectures.Goldbach.AlreadRationalInjection.IdealNormBounds
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants

/-!
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
从 Arithmetic/project-03/src 移植到 4.36.0，沿用可读版命名及已验证的基础结构。
每节编号给出原路径。重组依赖、更改名称与局部实例、展开记号并补充中文说明。
通过多项式的构造和消失阶估计得到子空间界。
-/

/- P.M89109 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open MvPolynomial
/-- 由Fin构造InrCarrier。 -/
abbrev InrCarrier (N q d : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ (Fin q × Fin N) ⊕
    (Fin q × Fin N × Fin (N - 1)) ⊕ Fin q ⊕ Fin 8
namespace InrCarrier
variable {N q d : ℕ}
/-- 取y为.inl (b, i)。 -/
abbrev y (b : Fin (N - 1)) (i : Fin N) : InrCarrier N q d := .inl (b, i)
/-- 取epImpl为.inr (.inl ρ)。 -/
abbrev epImpl (ρ : Fin d) : InrCarrier N q d := .inr (.inl ρ)
/-- 取n为.inr (.inr (.inl (ρ, i, b)))。 -/
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : InrCarrier N q d := .inr (.inr (.inl (ρ, i, b)))
/-- 取n'为.inr (.inr (.inr (.inl ρ)))。 -/
abbrev n' (ρ : Fin d) : InrCarrier N q d := .inr (.inr (.inr (.inl ρ)))
/-- 由inr构造u。 -/
abbrev u (f : Fin q) (i : Fin N) : InrCarrier N q d := .inr (.inr (.inr (.inr (.inl (f, i)))))
/-- 由inr构造y'。 -/
abbrev y' (f : Fin q) (i : Fin N) (b : Fin (N - 1)) : InrCarrier N q d := .inr (.inr (.inr (.inr (.inr (.inl (f, i, b))))))
/-- 由inr构造A。 -/
abbrev A (f : Fin q) : InrCarrier N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inl f))))))
/-- 由inr构造ackMem。 -/
abbrev ackMem (k : Fin 8) : InrCarrier N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
/-- 取polyMvP为ackMem 0。 -/
abbrev polyMvP : InrCarrier N q d := ackMem 0
/-- 取maxLeRange为ackMem 1。 -/
abbrev maxLeRange : InrCarrier N q d := ackMem 1
/-- 取exMatTr为ackMem 2。 -/
abbrev exMatTr : InrCarrier N q d := ackMem 2
/-- 取a为ackMem 3。 -/
abbrev a : InrCarrier N q d := ackMem 3
/-- 取comapE为ackMem 4。 -/
abbrev comapE : InrCarrier N q d := ackMem 4
/-- 取g为ackMem 5。 -/
abbrev g : InrCarrier N q d := ackMem 5
/-- 取submodAux_50为ackMem 6。 -/
abbrev submodAux_50 : InrCarrier N q d := ackMem 6
/-- 取tendstoAtTop为ackMem 7。 -/
abbrev tendstoAtTop : InrCarrier N q d := ackMem 7
end InrCarrier
/-- 由Fin构造InrCarrierCarrier_3。 -/
abbrev InrCarrierCarrier_3 (N q d : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (Fin q × Fin N × Fin (N - 1)) ⊕ Fin 4
/-- 按条件分段定义inrCarrier。 -/
def inrCarrier {N : ℕ} (j : Fin N) (i : Fin (N - 1)) : Fin N :=
  ⟨if i.1 < j.1 then i.1 else i.1 + 1, by have := i.2; have := j.2; split_ifs <;> omega⟩
section
variable (R : Type) [CommRing R] {N q d : ℕ}
/-- 以求和定义mvP107。 -/
def mvP107 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (InrCarrier N q d) R :=
  ∑ j : Fin N, C (B f i j) * X (InrCarrier.y b j)
/-- 逐点定义mvPolyAux_141。 -/
def mvPolyAux_141 (j : Fin N) : MvPolynomial (InrCarrier N q d) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (InrCarrier.y b (inrCarrier j i)) : MvPolynomial (InrCarrier N q d) R))
/-- 以乘积定义mvP57。 -/
def mvP57 (f : Fin q) : MvPolynomial (InrCarrier N q d) R :=
  ∏ f' ∈ Finset.univ.erase f, ∏ i : Fin N, X (InrCarrier.u f' i)
/-- 定义mvPolyAux_194的取值规则。 -/
def mvPolyAux_194 (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (e G r : ℕ) : InrCarrierCarrier_3 N q d → MvPolynomial (InrCarrier N q d) R
  | .inl (ρ, i, b) => X (InrCarrier.n ρ i b) - X (InrCarrier.epImpl ρ) * mvP107 R B (finIdx15 ρ) i b
  | .inr (.inl ρ) => X (InrCarrier.n' ρ) - X (InrCarrier.epImpl ρ) * X InrCarrier.polyMvP
  | .inr (.inr (.inl k)) =>
    ![X InrCarrier.maxLeRange - (∑ ρ : Fin d, X (InrCarrier.epImpl ρ)) ^ e * X InrCarrier.polyMvP,
      X InrCarrier.exMatTr - X InrCarrier.maxLeRange * ∏ f : Fin q, ∏ i : Fin N, X (InrCarrier.u f i) ^ G] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * mvP107 R B f i b - X (InrCarrier.u f i) ^ r * X (InrCarrier.y' f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (InrCarrier.A f) * mvP57 R f) - C (M : R),
      C (M₀ : R) * mvPolyAux_141 R j₁ - X InrCarrier.g * X InrCarrier.a,
      C (M₀ : R) * (mvPolyAux_141 R j₂ + C (jjImpl : R) * mvPolyAux_141 R j₁) - X InrCarrier.g * X InrCarrier.comapE,
      X InrCarrier.submodAux_50 * X InrCarrier.a + X InrCarrier.tendstoAtTop * X InrCarrier.comapE - C (M₀ : R)] k
end
/-- 定义comapEq_10的取值规则。 -/
def comapEq_10 {N q d : ℕ} : ℕ → InrCarrier N q d
  | 0 => InrCarrier.exMatTr
  | _ + 1 => InrCarrier.comapE
end Arithmetic.Roth.Subspace
end
end

/- P.M91156 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open MvPolynomial
/-- 由Fin构造InrCarrier_2。 -/
abbrev InrCarrier_2 (N q r₁ : ℕ) : Type := Fin q × (Fin N → Fin (r₁ + 1))
/-- 由Fin构造InrCarrierCarrier。 -/
abbrev InrCarrierCarrier (N q d r₁ : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ InrCarrier_2 N q r₁ ⊕
    (InrCarrier_2 N q r₁ × Fin N × Fin (N - 1)) ⊕ InrCarrier_2 N q r₁ ⊕ Fin 8
namespace InrCarrierCarrier
variable {N q d r₁ : ℕ}
/-- 取y为.inl (b, i)。 -/
abbrev y (b : Fin (N - 1)) (i : Fin N) : InrCarrierCarrier N q d r₁ := .inl (b, i)
/-- 取epImpl为.inr (.inl ρ)。 -/
abbrev epImpl (ρ : Fin d) : InrCarrierCarrier N q d r₁ := .inr (.inl ρ)
/-- 取n为.inr (.inr (.inl (ρ, i, b)))。 -/
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : InrCarrierCarrier N q d r₁ := .inr (.inr (.inl (ρ, i, b)))
/-- 取n'为.inr (.inr (.inr (.inl ρ)))。 -/
abbrev n' (ρ : Fin d) : InrCarrierCarrier N q d r₁ := .inr (.inr (.inr (.inl ρ)))
/-- 由inr构造u。 -/
abbrev u (g : InrCarrier_2 N q r₁) : InrCarrierCarrier N q d r₁ := .inr (.inr (.inr (.inr (.inl g))))
/-- 由inr构造y'。 -/
abbrev y' (g : InrCarrier_2 N q r₁) (i : Fin N) (b : Fin (N - 1)) : InrCarrierCarrier N q d r₁ :=
  .inr (.inr (.inr (.inr (.inr (.inl (g, i, b))))))
/-- 由inr构造A。 -/
abbrev A (g : InrCarrier_2 N q r₁) : InrCarrierCarrier N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inl g))))))
/-- 由inr构造ackMem。 -/
abbrev ackMem (k : Fin 8) : InrCarrierCarrier N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
/-- 取polyMvP为ackMem 0。 -/
abbrev polyMvP : InrCarrierCarrier N q d r₁ := ackMem 0
/-- 取maxLeRange为ackMem 1。 -/
abbrev maxLeRange : InrCarrierCarrier N q d r₁ := ackMem 1
/-- 取exMatTr为ackMem 2。 -/
abbrev exMatTr : InrCarrierCarrier N q d r₁ := ackMem 2
/-- 取a为ackMem 3。 -/
abbrev a : InrCarrierCarrier N q d r₁ := ackMem 3
/-- 取comapE为ackMem 4。 -/
abbrev comapE : InrCarrierCarrier N q d r₁ := ackMem 4
/-- 取g为ackMem 5。 -/
abbrev g : InrCarrierCarrier N q d r₁ := ackMem 5
/-- 取submodAux_50为ackMem 6。 -/
abbrev submodAux_50 : InrCarrierCarrier N q d r₁ := ackMem 6
/-- 取tendstoAtTop为ackMem 7。 -/
abbrev tendstoAtTop : InrCarrierCarrier N q d r₁ := ackMem 7
end InrCarrierCarrier
/-- 由Fin构造InrCarrierCarrier_2。 -/
abbrev InrCarrierCarrier_2 (N q d r₁ : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (InrCarrier_2 N q r₁ × Fin N × Fin (N - 1)) ⊕ Fin 4
section
variable (R : Type) [CommRing R] {N q d r₁ : ℕ}
/-- 以求和定义mvPolyAux_111。 -/
def mvPolyAux_111 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (InrCarrierCarrier N q d r₁) R :=
  ∑ j : Fin N, C (B f i j) * X (InrCarrierCarrier.y b j)
/-- 逐点定义mvPolyAux_134。 -/
def mvPolyAux_134 (j : Fin N) : MvPolynomial (InrCarrierCarrier N q d r₁) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) =>
    (X (InrCarrierCarrier.y b (inrCarrier j i)) : MvPolynomial (InrCarrierCarrier N q d r₁) R))
/-- 以乘积定义mvPolyAux_131。 -/
def mvPolyAux_131 (G : InrCarrier_2 N q r₁ → ℕ) (g : InrCarrier_2 N q r₁) : MvPolynomial (InrCarrierCarrier N q d r₁) R :=
  ∏ g' ∈ Finset.univ.erase g, X (InrCarrierCarrier.u g') ^ G g'
/-- 定义mvPolyAux_65的取值规则。 -/
def mvPolyAux_65 (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (e : ℕ) (G : InrCarrier_2 N q r₁ → ℕ) (subgroupAux_8 : ℕ) : InrCarrierCarrier_2 N q d r₁ → MvPolynomial (InrCarrierCarrier N q d r₁) R
  | .inl (ρ, i, b) => X (InrCarrierCarrier.n ρ i b) - X (InrCarrierCarrier.epImpl ρ) * mvPolyAux_111 R B (finIdx15 ρ) i b
  | .inr (.inl ρ) => X (InrCarrierCarrier.n' ρ) - X (InrCarrierCarrier.epImpl ρ) * X InrCarrierCarrier.polyMvP
  | .inr (.inr (.inl k)) =>
    ![X InrCarrierCarrier.maxLeRange - (∑ ρ : Fin d, X (InrCarrierCarrier.epImpl ρ)) ^ e * X InrCarrierCarrier.polyMvP,
      X InrCarrierCarrier.exMatTr - X InrCarrierCarrier.maxLeRange * ∏ g : InrCarrier_2 N q r₁, X (InrCarrierCarrier.u g) ^ G g] k
  | .inr (.inr (.inr (.inl (g, i, b)))) =>
    C (M : R) ^ r₁ * mvPolyAux_111 R B g.1 i b - X (InrCarrierCarrier.u g) ^ (g.2 i : ℕ) * X (InrCarrierCarrier.y' g i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ g : InrCarrier_2 N q r₁, X (InrCarrierCarrier.A g) * mvPolyAux_131 R G g) - C (M : R) ^ subgroupAux_8,
      C (M₀ : R) * mvPolyAux_134 R j₁ - X InrCarrierCarrier.g * X InrCarrierCarrier.a,
      C (M₀ : R) * (mvPolyAux_134 R j₂ + C (jjImpl : R) * mvPolyAux_134 R j₁) - X InrCarrierCarrier.g * X InrCarrierCarrier.comapE,
      X InrCarrierCarrier.submodAux_50 * X InrCarrierCarrier.a + X InrCarrierCarrier.tendstoAtTop * X InrCarrierCarrier.comapE - C (M₀ : R)] k
end
/-- 定义comapEq_9的取值规则。 -/
def comapEq_9 {N q d r₁ : ℕ} : ℕ → InrCarrierCarrier N q d r₁
  | 0 => InrCarrierCarrier.exMatTr
  | _ + 1 => InrCarrierCarrier.comapE
end Arithmetic.Roth.Subspace
end
end

/- P.M62272 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial
section Witt
variable (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S]
/-- 以求和定义wittVector_17。 -/
def wittVector_17 (n : ℕ) (y : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range n, WittVector.teichmuller p (y.coeff 0) ^ (n - 1 - i) *
    (-(y - WittVector.teichmuller p (y.coeff 0))) ^ i
/-- 以求和定义wittVector_57。 -/
def wittVector_57 (r m : ℕ) (u : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range (m + 1), (r.choose i : WittVector p S) * WittVector.teichmuller p (u.coeff 0) ^ (m - i) *
    (u - WittVector.teichmuller p (u.coeff 0)) ^ i
end Witt
/-- 要求系数恒等式。 -/
def PrimeCharPCond_113 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p S), ∀ j < n,
    (y * wittVector_17 p n y).coeff j = (WittVector.teichmuller p (y.coeff 0) ^ n).coeff j
/-- 要求属于smDep2。 -/
def PrimeCharPCond_205 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) (m n : ℕ) (l : ι), ∀ j ≤ m,
    (wittVector_17 p n (aevalId p (fun _ : ι => m + 1) K l)).coeff j ∈
      smDep2 p (fun _ : ι => m + 1) K 1 ((n - 1 : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1))
/-- 要求系数恒等式。 -/
def PrimeCharPCond_101 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (r m : ℕ), m ≤ r → ∀ (u : WittVector p S),
    ∀ j ≤ m, (u ^ r).coeff j = (WittVector.teichmuller p (u.coeff 0) ^ (r - m) * wittVector_57 p r m u).coeff j
section Bin
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}
/-- 以求和定义wittVectorAevalEq_4。 -/
def wittVectorAevalEq_4 (m N : ℕ) (y : Fin (N - 1) → Fin N → ι) (a : Fin (N - 1) → WittVector p K) :
    Pt p (Fin N) (psIdl K fun _ : ι => m + 1) :=
  fun i => ∑ b, WittVector.map (C : K →+* psIdl K fun _ : ι => m + 1) (a b) * aevalId p (fun _ : ι => m + 1) K (y b i)
/-- 逐点定义mvPolyAux_38。 -/
def mvPolyAux_38 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : MvPolynomial ι K :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (y b (inrCarrier j i)) : MvPolynomial ι K))
end Bin
/-- 用幂运算定义kappa2。 -/
def kappa2 (m DsImpl : ℕ) : ℕ := (2 * DsImpl + 2) ^ 4 ^ m + (m + 1) * DsImpl
/-- 由kappa2构造arithmeticRoth_69。 -/
def arithmeticRoth_69 (N m DsImpl : ℕ) : ℕ := 4 * N * (m + 1) * (kappa2 m DsImpl + DsImpl + 1)
/-- 要求所需的h存在。 -/
def PrimeCharPCond_95 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (N m DsImpl : ℕ) (y : Fin (N - 1) → Fin N → ι), 2 ≤ N →
    Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2) → kappa2 m DsImpl < p →
  ∀ (P₀ : psIdl K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 → P₀ ∈ smDep2 p (fun _ : Fin N => m + 1) K 1 γ → γ ≤ DsImpl →
  ∀ (nonUnitalSubalgebra : Submodule K (psIdl K fun _ : ι => m + 1)),
    (∀ (a : Fin (N - 1) → WittVector p K) (I : ProjH fun _ : Fin N => m + 1), idlEqP p 1 I ≤ 4 * m →
      ev K (fun _ : Fin N => m + 1) (wittVectorAevalEq_4 p K m N y a) (D p K I P₀) ∈ nonUnitalSubalgebra) →
  ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ kappa2 m DsImpl ∧
      grpOver p (fun _ : ι => m + 1) K (aeval ![mvPolyAux_38 K y j₁, mvPolyAux_38 K y j₂] h) ∈
        nonUnitalSubalgebra * smDep p (fun _ : ι => m + 1) K 1 (arithmeticRoth_69 N m DsImpl)
end Arithmetic.Roth.Subspace
end
end

/- P.M90737 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
/-- 取kappa4为24 * N * (N + 1) * (t + 1)。 -/
def kappa4 (N t : ℕ) : ℕ := 24 * N * (N + 1) * (t + 1)
/-- 取kappa5为kappa4 N t ^ 2。 -/
def kappa5 (N t : ℕ) : ℕ := kappa4 N t ^ 2
/-- 由Nat.log构造kappa6。 -/
def kappa6 (N q : ℕ) : ℕ := Nat.log 2 (8 * (q + 1) * N) + 1
/-- 由kappa6构造kappa7。 -/
def kappa7 (N q : ℕ) : ℕ := N + (kappa6 N q + 1) * N + kappa6 N q
/-- 由kappa6构造kappa8。 -/
def kappa8 (N q : ℕ) : ℕ := kappa6 N q + 2 * kappa7 N q + 4
/-- 取kappa9为16 * N * kappa8 N q * (t + 1)。 -/
def kappa9 (N q t : ℕ) : ℕ := 16 * N * kappa8 N q * (t + 1)
/-- 用幂运算定义kappa10。 -/
def kappa10 (N q t : ℕ) : ℕ := 4 ^ ((kappa9 N q t + 3 + kappa6 N q + 1) / 2) - 1
/-- 用幂运算定义kappa11。 -/
def kappa11 (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) + 1
/-- 由kappa10构造kappa12。 -/
def kappa12 (N q d t : ℕ) : ℕ := (4 * kappa10 N q t + 1) * (kappa10 N q t + 1) * (kappa5 N t + 1) + 8 * kappa11 N q d t + 5
/-- 由kappa10构造kappa13。 -/
def kappa13 (N q d t : ℕ) : ℕ := d * ((kappa10 N q t + 1) * N * (kappa9 N q t + kappa8 N q) + 1)
/-- 由kappa9构造kappa14。 -/
def kappa14 (N q d t : ℕ) : ℕ := N * (kappa9 N q t + kappa8 N q) * kappa12 N q d t
/-- 以求和定义arithmeticRoth_7。 -/
def arithmeticRoth_7 (N q t : ℕ) (g : InrCarrier_2 N q (kappa5 N t)) : ℕ :=
  kappa9 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - kappa8 N q
/-- 取kappa15为kappa9 N q t * N * kappa5 N t。 -/
def kappa15 (N q t : ℕ) : ℕ := kappa9 N q t * N * kappa5 N t
/-- 由kappa2构造kappa16。 -/
def kappa16 (N q d t : ℕ) : ℕ := kappa2 (kappa10 N q t) (kappa14 N q d t)
/-- 由kappa12构造kappa17。 -/
def kappa17 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) + kappa12 N q d t +
    2 * kappa16 N q d t * N)
/-- 定义kappa18的取值规则。 -/
def kappa18 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * kappa16 N q d t
  | j + 2 => kappa18 N q d t u (j + 1) + kappa16 N q d t +
      (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u)
/-- 由kappa18构造kappa19。 -/
def kappa19 (N q d t u j : ℕ) : ℕ := 4 * (kappa18 N q d t u (j - 1) + kappa16 N q d t) + 2 + kappa17 N q d t u
/-- 定义arithmeticRoth_6的取值规则。 -/
def arithmeticRoth_6 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => kappa12 N q d t
  | j + 1 => kappa19 N q d t u (j + 2)
/-- 取kappa20为q * (kappa5 N t + 1) ^ N。 -/
def kappa20 (N q t : ℕ) : ℕ := q * (kappa5 N t + 1) ^ N
/-- 由kappa11构造kappa21。 -/
def kappa21 (N q d t : ℕ) : ℕ :=
  4 * kappa11 N q d t * kappa13 N q d t + 4 * kappa11 N q d t + kappa15 N q t * kappa20 N q t * (8 * d * N + 8) + 4 * N + 4
/-- 用幂运算定义kappa22。 -/
def kappa22 (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + kappa10 N q t + kappa5 N t + kappa11 N q d t + kappa12 N q d t + kappa13 N q d t + kappa15 N q t +
    kappa14 N q d t + kappa16 N q d t + kappa17 N q d t u + kappa18 N q d t u (d + 1) + kappa19 N q d t u (d + 1) +
    kappa21 N q d t + kappa20 N q t + 10) ^ 8
/-- 定义inlInr_10的取值规则。 -/
def inlInr_10 (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : InrCarrierCarrier N q d (kappa5 N t) → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * kappa11 N q d t + c ρ i + 1 / (2 * kappa13 N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * kappa11 N q d t - (kappa9 N q t * ∑ i, c ρ i + N * kappa8 N q) + 1 / (2 * kappa13 N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * kappa11 N q d t : ℝ), (2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t,
      kappa21 N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, kappa21 N q d t, kappa21 N q d t] : Fin 8 → ℝ) k
  | _ => kappa21 N q d t
/-- 定义arithmeticRoth_5的取值规则。 -/
def arithmeticRoth_5 (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * kappa11 N q d t * kappa13 N q d t + kappa11 N q d t + 1) * kappa12 N q d t
  | j + 1 => d * (kappa12 N q d t * ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t) +
      kappa16 N q d t * N) + (1 + 1 / (4 * d)) * h' * kappa18 N q d t u (j + 2)
end Arithmetic.Roth.Subspace
end
end

/- P.M97376 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
/-- 改写后证明属于Finset.range。 -/
theorem rangeEqPow_6 {R : Type*} [CommRing R] (y t : R) (n : ℕ) :
    y * ∑ i ∈ Finset.range n, t ^ (n - 1 - i) * (-(y - t)) ^ i = t ^ n - (-(y - t)) ^ n := by
  have h := geom_sum₂_mul (-(y - t)) t n
  rw [Finset.sum_congr rfl (fun i _ => mul_comm (t ^ (n - 1 - i)) ((-(y - t)) ^ i))]
  linear_combination (-1 : R) * h
section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
/-- 改写后证明系数为零。 -/
theorem wittVectorEqZero_4 (y : WittVector p S) :
    (y - WittVector.teichmuller p (y.coeff 0)).coeff 0 = 0 := by
  change WittVector.constantCoeff (y - WittVector.teichmuller p (y.coeff 0)) = 0
  rw [map_sub]
  change y.coeff 0 - (WittVector.teichmuller p (y.coeff 0)).coeff 0 = 0
  rw [WittVector.teichmuller_coeff_zero, sub_self]
/-- 改写后证明系数为零。 -/
theorem coeffEqZero_55 {x : WittVector p S} (hx : x.coeff 0 = 0) : (-x).coeff 0 = 0 := by
  change WittVector.constantCoeff (-x) = 0
  rw [map_neg]
  change -(x.coeff 0) = 0
  rw [hx, neg_zero]
/-- 用外延性验证所需的w存在。 -/
theorem vEqWittVector {v : WittVector p S} (hvAux : v.coeff 0 = 0) :
    ∃ w : WittVector p S, v = WittVector.verschiebung w := by
  refine ⟨WittVector.mk p (fun i => v.coeff (i + 1)), ?_⟩
  ext i
  cases i with
  | zero => rw [hvAux, WittVector.verschiebung_coeff_zero]
  | succ i => rw [WittVector.verschiebung_coeff_succ]
/-- 用归纳法证明所需的z存在。 -/
theorem powEqWittVector [CharP S p] {v : WittVector p S} (hvAux : v.coeff 0 = 0)
    (k : ℕ) : ∃ z : WittVector p S, v ^ k = WittVector.verschiebung^[k] z := by
  obtain ⟨w, rfl⟩ := vEqWittVector hvAux
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨WittVector.frobenius^[1] z * WittVector.frobenius^[k] w, ?_⟩
    rw [pow_succ, hz, ← WittVector.iterate_verschiebung_mul z w k 1]
    rfl
/-- 改写后证明系数为零。 -/
theorem coeffEqZero_27 [CharP S p] {v : WittVector p S} (hvAux : v.coeff 0 = 0)
    {k j : ℕ} (hj : j < k) : (v ^ k).coeff j = 0 := by
  obtain ⟨z, hz⟩ := powEqWittVector hvAux k
  rw [hz]
  exact WittVector.iterate_verschiebung_coeff_eq_zero z hj
/-- 改写后证明系数恒等式。 -/
theorem coeffEq_148 (a b : WittVector p S) (n : ℕ) (hb : ∀ i < n, b.coeff i = 0)
    {j : ℕ} (hj : j < n) : (a - b).coeff j = a.coeff j := by
  have hb' : WittVector.truncate n b = 0 := (RingHom.mem_ker).mp ((WittVector.mem_ker_truncate n b).mpr hb)
  have h1 : WittVector.truncate n (a - b) = WittVector.truncate n a := by rw [map_sub, hb', sub_zero]
  have h2 := congrArg (fun z : TruncatedWittVector p n S => z.coeff ⟨j, hj⟩) h1
  simpa only [WittVector.coeff_truncate] using h2
end Witt
/-- 改写后证明PrimeCharPCond_113。 -/
theorem wittVectorTeichmuller_3 : PrimeCharPCond_113 := by
  intro p _ S _ _ n y j hj
  have hvAux : (-(y - WittVector.teichmuller p (y.coeff 0))).coeff 0 = 0 :=
    coeffEqZero_55 (wittVectorEqZero_4 y)
  rw [wittVector_17, rangeEqPow_6]
  exact coeffEq_148 _ _ n (fun i hi => coeffEqZero_27 hvAux hi) hj
end Arithmetic.Roth.Subspace
end
end

/- P.M35745 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial
section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}
/-- 逐点定义wittVector_44。 -/
def wittVector_44 {N : ℕ} (m : ℕ) (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : WittVector p (psIdl K fun _ : ι => m + 1) :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => aevalId p (fun _ : ι => m + 1) K (y b (inrCarrier j i)))
/-- 以求和定义mvPolyAux_229。 -/
def mvPolyAux_229 (σ : Type) (m N : ℕ) (y : Fin (N - 1) → Fin N → ι)
    (a : Fin (N - 1) → WittVector p (MvPolynomial σ (psIdl K fun _ : ι => m + 1))) :
    Pt p (Fin N) (MvPolynomial σ (psIdl K fun _ : ι => m + 1)) :=
  fun i => ∑ b, a b * WittVector.map (C : psIdl K (fun _ : ι => m + 1) →+* _) (aevalId p (fun _ : ι => m + 1) K (y b i))
end Defs
section Two
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)
/-- 组合各分量定义elimInr_15。 -/
def elimInr_15 (v : inrE fun _ : Fin 2 => m + 1) : inrE fun _ : Fin N => m + 1 :=
  ⟨(![j₁, j₂] v.1.1, v.1.2), v.2⟩
variable (p : ℕ)
/-- 按条件分段定义arithmeticRoth_39。 -/
def arithmeticRoth_39 (v : inrE fun _ : Fin N => m + 1) : ℕ := if v.1.1 = j₁ ∨ v.1.1 = j₂ then 0 else p ^ v.1.2
/-- 由Finsupp.weight构造heightOneSpectrumVal_6。 -/
def heightOneSpectrumVal_6 (a : ProjH fun _ : Fin N => m + 1) : ℕ := Finsupp.weight (arithmeticRoth_39 m j₁ j₂ p) a
variable (K : Type) [Field K]
/-- 按条件分段定义mvPolyElimInr_4。 -/
def mvPolyElimInr_4 :
    psIdl K (fun _ : Fin N => m + 1) →ₐ[K] MvPolynomial (inrE fun _ : Fin N => m + 1) (psIdl K fun _ : Fin 2 => m + 1) :=
  aeval fun v => if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩) else if v.1.1 = j₂ then C (X ⟨(1, v.1.2), v.2⟩) else X v
/-- 由mvPolyElimInr_4构造coeffTwo。 -/
def coeffTwo (b : ProjH fun _ : Fin N => m + 1) (P : psIdl K fun _ : Fin N => m + 1) : psIdl K fun _ : Fin 2 => m + 1 :=
  (mvPolyElimInr_4 m j₁ j₂ K P).coeff b
end Two
/-- 要求属于nonUnitalSubalgebra。 -/
def PrimeInfiniteCond_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (N m : ℕ)
    (y : Fin (N - 1) → Fin N → ι) (Q : psIdl K fun _ : Fin N => m + 1) (γ : ℝ) (nonUnitalSubalgebra : Submodule K (psIdl K fun _ : ι => m + 1)),
    Q ∈ smDep p (fun _ : Fin N => m + 1) K 1 γ →
    (∀ a : Fin (N - 1) → WittVector p K, ev K (fun _ : Fin N => m + 1) (wittVectorAevalEq_4 p K m N y a) Q ∈ nonUnitalSubalgebra) →
  ∀ (σ : Type) (c : ℕ) (a : Fin (N - 1) → WittVector p (MvPolynomial σ (psIdl K fun _ : ι => m + 1))),
    (∀ b, ∀ j ≤ m, ∀ β, ((a b).coeff j).coeff β ∈
      (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * (p : ℤ) ^ j)) →
  ∀ β, (ev K (fun _ : Fin N => m + 1) (mvPolyAux_229 p K σ m N y a) Q).coeff β ∈
    nonUnitalSubalgebra * smDep p (fun _ : ι => m + 1) K 1 (c * γ)
/-- 要求WVD.AnalyticAtH等条件同时成立。 -/
def PrimeCharPCond_119 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (N m : ℕ)
    (y : Fin (N - 1) → Fin N → ι), 2 ≤ N → Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2) →
    (∀ l, WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (aevalId p (fun _ : ι => m + 1) K l)) ∧
    (∀ j, WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m (wittVector_44 p K m y j)) ∧
    (∀ j, grpOver p (fun _ : ι => m + 1) K (mvPolyAux_38 K y j) = ((wittVector_44 p K m y j).coeff 0) ^ p ^ m) ∧
    ∀ j₁ j : Fin N, j ≠ j₁ → ∃ c : Fin (N - 1) → WittVector p (psIdl K fun _ : ι => m + 1),
      (∀ b, WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m (c b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * aevalId p (fun _ : ι => m + 1) K (y b i) = if i = j then wittVector_44 p K m y j₁ else 0) ∧
      (∑ b, c b * aevalId p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 = -(wittVector_44 p K m y j).coeff 0
/-- 要求系数恒等式。 -/
def PrimeSupportCond_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (N m : ℕ) (j₁ j₂ : Fin N),
    j₁ ≠ j₂ → ∀ (P : psIdl K fun _ : Fin N => m + 1) (b : ProjH fun _ : Fin N => m + 1),
    (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
    (∀ a ∈ P.support, heightOneSpectrumVal_6 m j₁ j₂ p b ≤ heightOneSpectrumVal_6 m j₁ j₂ p a) →
  ∀ (u : Fin 2 → WittVector p S) (t : S) (z : Pt p (Fin N) (MvPolynomial (inrE fun _ : Fin N => m + 1) S)),
    WittVector.map constantCoeff (z j₁) = u 0 → z j₂ = WittVector.map C (u 1) →
    (∀ v : inrE (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) →
  ∀ I : ProjH fun _ : Fin 2 => m + 1,
    (ev K (fun _ : Fin N => m + 1) z (D p K (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I) P)).coeff b =
      t ^ ((m + 1) * heightOneSpectrumVal_6 m j₁ j₂ p b) * ev K (fun _ : Fin 2 => m + 1) u (D p K I (coeffTwo m j₁ j₂ K b P))
/-- 要求ProjH等条件同时成立。 -/
def PrimeSupportCond_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (j₁ j₂ : Fin N), j₁ ≠ j₂ →
  ∀ P : psIdl K fun _ : Fin N => m + 1,
    (∀ (b : ProjH fun _ : Fin N => m + 1) (γ : ℝ), (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
      P ∈ smDep2 p (fun _ : Fin N => m + 1) K 1 γ →
      coeffTwo m j₁ j₂ K b P ∈
        smDep2 p (fun _ : Fin 2 => m + 1) K 1 (γ - (heightOneSpectrumVal_6 m j₁ j₂ p b : ℝ) * p / (p : ℝ) ^ (m + 1))) ∧
    (P ≠ 0 → ∃ b : ProjH fun _ : Fin N => m + 1, (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ∧
      (∀ a ∈ P.support, heightOneSpectrumVal_6 m j₁ j₂ p b ≤ heightOneSpectrumVal_6 m j₁ j₂ p a) ∧ coeffTwo m j₁ j₂ K b P ≠ 0)
end Arithmetic.Roth.Subspace
end
end

/- P.M53051 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
/-- 取logAux_105为8 * N * (t + 1) + 1。 -/
def logAux_105 (N t : ℕ) : ℕ := 8 * N * (t + 1) + 1
/-- 取logAux_100为2 * (Nat.log 2 (q * N) + 4)。 -/
def logAux_100 (N q : ℕ) : ℕ := 2 * (Nat.log 2 (q * N) + 4)
/-- 用幂运算定义log21。 -/
def log21 (N q t : ℕ) : ℕ := logAux_105 N t ^ 2 * logAux_100 N q - 1
/-- 用幂运算定义log23。 -/
def log23 (N q t : ℕ) : ℕ := logAux_105 N t ^ 2 * logAux_100 N q - logAux_105 N t * logAux_100 N q - 1
/-- 由logAux_105构造logAux_112。 -/
def logAux_112 (N q t : ℕ) : ℕ := 3 * logAux_105 N t * logAux_100 N q + 1
/-- 用幂运算定义logAux_94。 -/
def logAux_94 (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (log23 N q t + logAux_112 N q t) + 1
/-- 由log21构造log18。 -/
def log18 (N q d t : ℕ) : ℕ := 4 * log21 N q t + 8 * logAux_94 N q d t + 5
/-- 用幂运算定义log5。 -/
def log5 (N q d t : ℕ) : ℕ := d * (N * (log23 N q t + logAux_112 N q t) ^ 2 + 1)
/-- 由log23构造logAux_95。 -/
def logAux_95 (N q d t : ℕ) : ℕ := N * (log23 N q t + logAux_112 N q t) * log18 N q d t
/-- 取mvPolySupport为16 * N * log21 N q t * (t + 1)。 -/
def mvPolySupport (N q t : ℕ) : ℕ := 16 * N * log21 N q t * (t + 1)
/-- 由mvPolySupport构造toFunInvFun_3。 -/
def toFunInvFun_3 (N q t : ℕ) : ℕ := (mvPolySupport N q t - log21 N q t) * log23 N q t
/-- 用幂运算定义logAux_53。 -/
def logAux_53 (N q d t : ℕ) : ℕ := (2 * logAux_95 N q d t) ^ 4 ^ log21 N q t + (log21 N q t + 1) * logAux_95 N q d t
/-- 由log18构造logAux_70。 -/
def logAux_70 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * log18 N q d t * (2 * logAux_94 N q d t * log5 N q d t + 2 * logAux_94 N q d t) + log18 N q d t +
    2 * logAux_53 N q d t * N)
/-- 定义logAux_71的取值规则。 -/
def logAux_71 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * logAux_53 N q d t
  | j + 2 => logAux_71 N q d t u (j + 1) + logAux_53 N q d t +
      (d - 1) * (4 * (logAux_71 N q d t u (j + 1) + logAux_53 N q d t) + 2 + logAux_70 N q d t u)
/-- 由logAux_71构造logAux_75。 -/
def logAux_75 (N q d t u j : ℕ) : ℕ := 4 * (logAux_71 N q d t u (j - 1) + logAux_53 N q d t) + 2 + logAux_70 N q d t u
/-- 定义logAux_49的取值规则。 -/
def logAux_49 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => log18 N q d t
  | j + 1 => logAux_75 N q d t u (j + 2)
/-- 由logAux_94构造logAux_120。 -/
def logAux_120 (N q d t : ℕ) : ℕ :=
  4 * logAux_94 N q d t * log5 N q d t + toFunInvFun_3 N q t * q * N + 4 * logAux_94 N q d t + 4 * N + 4
/-- 用幂运算定义trEqMul。 -/
def trEqMul (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + log21 N q t + mvPolySupport N q t + logAux_94 N q d t + log18 N q d t + log5 N q d t + toFunInvFun_3 N q t + logAux_95 N q d t +
    logAux_53 N q d t + logAux_70 N q d t u + logAux_71 N q d t u (d + 1) + logAux_75 N q d t u (d + 1) + logAux_120 N q d t + 10) ^ 8
/-- 定义inlInr_65的取值规则。 -/
def inlInr_65 (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : InrCarrier N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * logAux_94 N q d t + 1 / (2 * log5 N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * logAux_94 N q d t + c ρ i + 1 / (2 * log5 N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * logAux_94 N q d t - (log23 N q t * ∑ i, c ρ i + N * logAux_112 N q t) + 1 / (2 * log5 N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * logAux_94 N q d t : ℝ), (2 * logAux_94 N q d t + 1 / (2 * log5 N q d t)) * log5 N q d t + 2 * logAux_94 N q d t, logAux_120 N q d t,
      (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, logAux_120 N q d t, logAux_120 N q d t] : Fin 8 → ℝ) k
  | _ => logAux_120 N q d t
/-- 定义logAux_89的取值规则。 -/
def logAux_89 (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * logAux_94 N q d t * log5 N q d t + logAux_94 N q d t + 1) * log18 N q d t
  | j + 1 => d * (log18 N q d t * ((2 * logAux_94 N q d t + 1 / (2 * log5 N q d t)) * log5 N q d t + 2 * logAux_94 N q d t) +
      logAux_53 N q d t * N) + (1 + 1 / (4 * d)) * h' * logAux_71 N q d t u (j + 2)
end Arithmetic.Roth.Subspace
end
end

/- P.M95407 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF.PPM.WCP MvPolynomial
/-- 逐点定义ArithRothCarrier_5。 -/
abbrev ArithRothCarrier_5 (K : Type) [Field K] (m N : ℕ) : Type := psIdl K fun _ : Fin (N + 1) => m + 1
/-- 逐点定义ArithRothCarrier_4。 -/
abbrev ArithRothCarrier_4 (K : Type) [Field K] (m N : ℕ) : Type := psIdl (ArithRothCarrier_5 K m N) fun _ : Fin N => m + 1
/-- 取mvPolyIcc为⟨(0, 0), Nat.succ_pos m⟩。 -/
def mvPolyIcc (m N : ℕ) : inrE fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩
/-- 逐点定义finsuppWeight_23。 -/
def finsuppWeight_23 (p : ℕ) {ι : Type} {dep : ι → ℕ} (J : ProjH dep) : ℕ :=
  Finsupp.weight (fun v : inrE dep => p ^ v.1.2) J
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 用归纳法证明finsuppWeight_23恒等式。 -/
theorem finsuppWeightEqPow_3 {ι : Type} {m : ℕ} (a : ProjH fun _ : ι => m + 1) :
    (finsuppWeight_23 p a : ℝ) = idlEqP p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [finsuppWeight_23, idlEqP]
  | add a b ha hb =>
    have h1 : finsuppWeight_23 p (a + b) = finsuppWeight_23 p a + finsuppWeight_23 p b := map_add _ _ _
    have h2 : idlEqP p 1 (a + b) = idlEqP p 1 a + idlEqP p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [finsuppWeight_23, idlEqP, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul, natBd]
    push_cast
    field_simp
    ring
/-- 用归纳法证明乘积恒等式。 -/
theorem depEqFinsuppWeight {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (c : B) (J : ProjH dep) :
    ev K dep (fun l => WittVector.teichmuller p (C c : psIdl B dep) * aevalId p dep B l) (monomial J 1) =
      C (c ^ finsuppWeight_23 p J) * monomial J 1 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [finsuppWeight_23]
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : psIdl K dep) = monomial a 1 * monomial b 1 := by rw [monomial_mul, one_mul]
    have h : (monomial (a + b) 1 : psIdl B dep) = monomial a 1 * monomial b 1 := by rw [monomial_mul, one_mul]
    have hw : finsuppWeight_23 p (a + b) = finsuppWeight_23 p a + finsuppWeight_23 p b := map_add _ _ _
    rw [hK, h, map_mul, ha, hb, hw, pow_add, map_mul]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial]
    simp only [map_pow, depEqCoeff]
    rw [WVD.wittEqCoeff, DepVec.aevalIdEqZero]
    simp only [finsuppWeight_23, Finsupp.weight_single, smul_eq_mul, map_pow]
    ring
/-- 用外延性验证和式恒等式。 -/
theorem wittVectorEq_39 {N m : ℕ} {S : Type} [CommRing S] [Algebra K S]
    (srMvP2 : Matrix (Fin N) (Fin N) (WittVector p K)) (x : Pt p (Fin N) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (Pt.map (ev K (fun _ : Fin N => m + 1) x : (psIdl K fun _ : Fin N => m + 1) →+* S)
          (wittVectorAevalEq p K m N srMvP2) i) =
      WittVector.truncate (m + 1) (∑ j, WittVector.map (algebraMap K S) (srMvP2 i j) * x j) := by
  have hC : ∀ c : WittVector p K,
      WittVector.map (ev K (fun _ : Fin N => m + 1) x : (psIdl K fun _ : Fin N => m + 1) →+* S)
        (WittVector.map (C : K →+* psIdl K fun _ : Fin N => m + 1) c) = WittVector.map (algebraMap K S) c := by
    intro c
    ext n
    simp only [WittVector.map_coeff, RingHom.coe_coe]
    exact (ev K (fun _ : Fin N => m + 1) x).commutes _
  simp only [Pt.map, wittVectorAevalEq, map_sum, map_mul, hC]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact wittVecE2 (K := K) (dep := fun _ : Fin N => m + 1) x j
/-- 化简后证明和式恒等式。 -/
theorem wittVectorEq_86 {N m : ℕ} {S : Type} [CommRing S] [Algebra K S] (e : Fin N → ℕ)
    (W : Pt p (Fin (N + 1)) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (Pt.map (ev K (fun _ : Fin (N + 1) => m + 1) W : (psIdl K fun _ : Fin (N + 1) => m + 1) →+* S)
          (aevalEqSucc p K m N e) i) =
      WittVector.truncate (m + 1) (W 0 ^ e i * W i.succ) := by
  simp only [Pt.map, aevalEqSucc, map_mul, map_pow]
  congr 1
  · exact congrArg (· ^ e i) (wittVecE2 (K := K) (dep := fun _ : Fin (N + 1) => m + 1) W 0)
  · exact wittVecE2 (K := K) (dep := fun _ : Fin (N + 1) => m + 1) W i.succ
end
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
/-- 由多项式不等式推出PrimeCharPCond_103。 -/
theorem powPosOut_2 : PrimeCharPCond_103 := by
  intro p _ K _ _ N r₁ m c srMvP2 e P σ hdetAux he hQ I hI
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  set R := (m + 1) * r₁ with hR
  set k := ⌈σ * (p : ℝ) ^ m⌉₊
  set t : ArithRothCarrier_5 K m N := X (mvPolyIcc m N) with ht
  set Q : ArithRothCarrier_5 K m N := ev K _ (aevalEqSucc p K m N e) (ev K _ (wittVectorAevalEq p K m N srMvP2) P) with hQEqAdd
  have hQa : Q ∈ Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (mvPolyIcc m N) k}) := by
    rw [mem_ideal_span_monomial_image]
    rw [submodAux_130, mem_restrictSupport_iff] at hQ
    intro a ha
    refine ⟨_, rfl, Finsupp.single_le_iff.2 (Nat.ceil_le.2 ?_)⟩
    have h := hQ (Finset.mem_coe.2 ha)
    exact (le_div_iff₀ hp).1 h
  set ι₀ : ArithRothCarrier_5 K m N →ₐ[K] ArithRothCarrier_4 K m N := IsScalarTower.toAlgHom K _ _
  have hTruncate : ∀ b, ι₀ b = C b := fun b => rfl
  set sub14 : WittVector p (ArithRothCarrier_4 K m N) :=
    WittVector.map (ι₀ : ArithRothCarrier_5 K m N →+* ArithRothCarrier_4 K m N) (aevalId p (fun _ : Fin (N + 1) => m + 1) K 0) with algebraMapRatFunc_6
  set normBoundAux : Fin N → WittVector p (ArithRothCarrier_4 K m N) := fun j =>
    WittVector.map (ι₀ : ArithRothCarrier_5 K m N →+* ArithRothCarrier_4 K m N) (aevalId p (fun _ : Fin (N + 1) => m + 1) K j.succ)
  set τ : WittVector p (ArithRothCarrier_4 K m N) := WittVector.teichmuller p (ι₀ t) with hτ
  set sgEquiv3 : Matrix (Fin N) (Fin N) (WittVector p (ArithRothCarrier_4 K m N)) :=
    srMvP2.map (WittVector.map (algebraMap K (ArithRothCarrier_4 K m N)))
  set ε : Pt p (Fin N) (ArithRothCarrier_4 K m N) := aevalId p (fun _ : Fin N => m + 1) (ArithRothCarrier_5 K m N)
  set ε' : Fin N → WittVector p (ArithRothCarrier_4 K m N) := Matrix.mulVec sgEquiv3⁻¹ ε with hε'
  set Y : Fin N → WittVector p (ArithRothCarrier_4 K m N) := fun j =>
    normBoundAux j + τ ^ ((m + 1) * (r₁ - e j)) * wittVector_17 p (m + 1) sub14 ^ e j * ε' j with hY
  set W : Pt p (Fin (N + 1)) (ArithRothCarrier_4 K m N) := Fin.cons sub14 Y
  set η : Pt p (Fin N) (ArithRothCarrier_4 K m N) := fun l =>
    WittVector.teichmuller p (C (t ^ R) : ArithRothCarrier_4 K m N) * aevalId p (fun _ : Fin N => m + 1) (ArithRothCarrier_5 K m N) l with hη
  set hEMembership_4 : Pt p (Fin N) (ArithRothCarrier_4 K m N) :=
    Pt.map (ev K (fun _ : Fin N => m + 1) (Pt.map (ι₀ : ArithRothCarrier_5 K m N →+* ArithRothCarrier_4 K m N) (aevalEqSucc p K m N e)) :
      (psIdl K fun _ : Fin N => m + 1) →+* ArithRothCarrier_4 K m N) (wittVectorAevalEq p K m N srMvP2) with hEEq_2
  have hCoeffEq_33 : sub14.coeff 0 = ι₀ t := by
    rw [algebraMapRatFunc_6, WittVector.map_coeff, ht]
    exact congrArg _ (DepVec.aevalIdEqZero (p := p) (K := K) (mvPolyIcc m N))
  have hstar : WittVector.truncate (m + 1) sub14 * WittVector.truncate (m + 1) (wittVector_17 p (m + 1) sub14) =
      WittVector.truncate (m + 1) τ ^ (m + 1) := by
    rw [← map_mul, ← map_pow, DepVec.wittIffCoeff]
    intro j hj
    rw [wittVectorTeichmuller_3 p _ (m + 1) sub14 j hj, hCoeffEq_33, hτ]
  have hunit : IsUnit sgEquiv3.det := by
    have h : sgEquiv3.det = WittVector.map (algebraMap K (ArithRothCarrier_4 K m N)) srMvP2.det := (RingHom.map_det _ srMvP2).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ hdetAux).map _
  have hinv : ∀ i, ∑ j, sgEquiv3 i j * ε' j = ε i := by
    intro i
    have h : Matrix.mulVec sgEquiv3 ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have htermA : ∀ j, WittVector.truncate (m + 1) (sub14 ^ e j * Y j) =
      WittVector.truncate (m + 1) (sub14 ^ e j * normBoundAux j) +
        WittVector.truncate (m + 1) (τ ^ R) * WittVector.truncate (m + 1) (ε' j) := by
    intro j
    have hHasFDerivAtEq : R = (m + 1) * e j + (m + 1) * (r₁ - e j) := by
      rw [hR, ← mul_add, Nat.add_sub_cancel' (he j)]
    have hWittVectorEq_8 : WittVector.truncate (m + 1) τ ^ R =
        (WittVector.truncate (m + 1) sub14 * WittVector.truncate (m + 1) (wittVector_17 p (m + 1) sub14)) ^ e j *
          WittVector.truncate (m + 1) τ ^ ((m + 1) * (r₁ - e j)) := by
      rw [hstar, ← pow_mul, ← pow_add, ← hHasFDerivAtEq]
    simp only [hY, mul_add, map_add, map_mul, map_pow]
    rw [hWittVectorEq_8]
    ring
  have hWittVectorEq_8 : WittVector.teichmuller p (C (t ^ R) : ArithRothCarrier_4 K m N) = τ ^ R := by
    have h : (C (t ^ R) : ArithRothCarrier_4 K m N) = ι₀ t ^ R := by rw [hTruncate, map_pow]
    rw [h, map_pow]
  have hptAux : ∀ i, WittVector.truncate (m + 1)
      (Pt.map (ev K (fun _ : Fin N => m + 1)
        (Pt.map (ev K (fun _ : Fin (N + 1) => m + 1) W : ArithRothCarrier_5 K m N →+* ArithRothCarrier_4 K m N) (aevalEqSucc p K m N e)) :
          (psIdl K fun _ : Fin N => m + 1) →+* ArithRothCarrier_4 K m N) (wittVectorAevalEq p K m N srMvP2) i) =
      WittVector.truncate (m + 1) ((hEMembership_4 + η) i) := by
    intro i
    have hz : WittVector.truncate (m + 1) (hEMembership_4 i) =
        ∑ j, WittVector.truncate (m + 1) (sgEquiv3 i j) * WittVector.truncate (m + 1) (sub14 ^ e j * normBoundAux j) := by
      rw [hEEq_2, wittVectorEq_39, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      congr 1
      simp only [Pt.map, aevalEqSucc, map_mul, map_pow]
      rfl
    have existsCongr : η i = τ ^ R * ε i := by rw [hη, hWittVectorEq_8]
    calc _ = ∑ j, WittVector.truncate (m + 1) (sgEquiv3 i j) * WittVector.truncate (m + 1) (sub14 ^ e j * Y j) := by
          rw [wittVectorEq_39, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, wittVectorEq_86]
          rfl
      _ = ∑ j, (WittVector.truncate (m + 1) (sgEquiv3 i j) * WittVector.truncate (m + 1) (sub14 ^ e j * normBoundAux j) +
            WittVector.truncate (m + 1) (τ ^ R) *
              (WittVector.truncate (m + 1) (sgEquiv3 i j) * WittVector.truncate (m + 1) (ε' j))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [htermA j]
          ring
      _ = WittVector.truncate (m + 1) ((hEMembership_4 + η) i) := by
          rw [Pi.add_apply, map_add, hz, existsCongr, map_mul, ← hinv i, map_sum, Finset.sum_add_distrib, Finset.mul_sum]
          simp only [map_mul]
  have hG : ev K (fun _ : Fin (N + 1) => m + 1) W Q = ev K (fun _ : Fin N => m + 1) (hEMembership_4 + η) P := by
    rw [hQEqAdd, sfE, sfE]
    exact DFunLike.congr_fun (evalId5L hptAux) P
  have hgen : ev K (fun _ : Fin (N + 1) => m + 1) W (monomial (Finsupp.single (mvPolyIcc m N) k) 1) =
      C (monomial (Finsupp.single (mvPolyIcc m N) k) 1) := by
    rw [← X_pow_eq_monomial, map_pow, map_pow, depEqCoeff]
    congr 1
  have hMvPolyEq_27 : ev K (fun _ : Fin N => m + 1) (hEMembership_4 + η) P ∈
      Ideal.map (C : ArithRothCarrier_5 K m N →+* ArithRothCarrier_4 K m N)
        (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (mvPolyIcc m N) k})) := by
    have hWLePow : ev K (fun _ : Fin (N + 1) => m + 1) W Q ∈
        Ideal.map (C : ArithRothCarrier_5 K m N →+* ArithRothCarrier_4 K m N)
          (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (mvPolyIcc m N) k})) := by
      have hQs : Q ∈ Ideal.span {(monomial (Finsupp.single (mvPolyIcc m N) k) 1 : ArithRothCarrier_5 K m N)} := by
        rw [← Set.image_singleton (f := fun s => monomial s (1 : K))]
        exact hQa
      obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 hQs
      rw [show Q = f * monomial (Finsupp.single (mvPolyIcc m N) k) 1 from hf.symm, map_mul, hgen]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl, rfl⟩))
    exact hG ▸ hWLePow
  have hAddEq_167 : ∀ J, ev K (fun _ : Fin N => m + 1) hEMembership_4 (D p K J P) =
      ι₀ (ev K _ (aevalEqSucc p K m N e) (ev K _ (wittVectorAevalEq p K m N srMvP2) (D p K J P))) := by
    intro J
    rw [sfE ι₀ (aevalEqSucc p K m N e), sfE]
  have hMonomEq_2 : ∀ J, ev K (fun _ : Fin N => m + 1) hEMembership_4 (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (aevalEqSucc p K m N e) (ev K _ (wittVectorAevalEq p K m N srMvP2) (D p K J P)) *
        (t ^ R) ^ finsuppWeight_23 p J) := by
    intro J
    rw [hAddEq_167, hη, depEqFinsuppWeight, hTruncate, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]
  have hcoefA : (ev K (fun _ : Fin N => m + 1) (hEMembership_4 + η) P).coeff I =
      ev K _ (aevalEqSucc p K m N e) (ev K _ (wittVectorAevalEq p K m N srMvP2) (D p K I P)) * (t ^ R) ^ finsuppWeight_23 p I := by
    rw [eval10 hEMembership_4 η P (Finset.subset_insert I _), coeff_sum]
    simp only [hMonomEq_2, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, if_true]
  have hMvPolyEq_15 := MvPolynomial.mem_map_C_iff.1 hMvPolyEq_27 I
  rw [hcoefA, mem_ideal_span_monomial_image] at hMvPolyEq_15
  rw [submodAux_130, mem_restrictSupport_iff]
  intro a ha
  have hmem : a + Finsupp.single (mvPolyIcc m N) (R * finsuppWeight_23 p I) ∈
      (ev K _ (aevalEqSucc p K m N e) (ev K _ (wittVectorAevalEq p K m N srMvP2) (D p K I P)) *
        (t ^ R) ^ finsuppWeight_23 p I).support := by
    rw [mem_support_iff, ← pow_mul, ht, X_pow_eq_monomial, coeff_mul_monomial, mul_one]
    exact mem_support_iff.1 ha
  obtain ⟨s, hs, hle⟩ := hMvPolyEq_15 _ hmem
  rw [Set.mem_singleton_iff] at hs
  subst hs
  have hk' : k ≤ a (mvPolyIcc m N) + R * finsuppWeight_23 p I := by
    simpa using Finsupp.single_le_iff.1 hle
  have h1 : σ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have h2 : (k : ℝ) ≤ a (mvPolyIcc m N) + ((m : ℝ) + 1) * r₁ * (idlEqP p 1 I * (p : ℝ) ^ m) := by
    have h := (Nat.cast_le (α := ℝ)).2 hk'
    rw [Nat.cast_add, Nat.cast_mul, finsuppWeightEqPow_3, hR] at h
    push_cast at h
    linarith
  have hdegAux : ((m : ℝ) + 1) * r₁ * idlEqP p 1 I ≤ (m + 1) * (r₁ + 1) * c := by
    have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * r₁ := by positivity
    calc ((m : ℝ) + 1) * r₁ * idlEqP p 1 I ≤ ((m : ℝ) + 1) * r₁ * c := mul_le_mul_of_nonneg_left hI h0
      _ ≤ _ := by nlinarith
  change _ ≤ (a (mvPolyIcc m N) : ℝ) / (p : ℝ) ^ m
  rw [le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right hdegAux hp.le]
end Arithmetic.Roth.Subspace
end
end

/- P.M29093 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic
/-- 以乘积定义submodSubfield_41。 -/
def submodSubfield_41 (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (m k : ℕ) (ρ : InrCarrierCarrier_3 N q d → MvPolynomial (InrCarrier N q d) R)
    (τ : InrCarrier N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : InrCarrier N q d × Fin d => m) :=
  null (ι := InrCarrier N q d × Fin d) (κ := InrCarrierCarrier_3 N q d × Fin d) (φ := Unit) p (ResGeo.PFC p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => aevalId p (fun _ : InrCarrier N q d × Fin d => m) (ResGeo.PFC p) (l, x.2)) (ρ x.1)) (fun x => τ x.1) γ
    (fun j _ => (∏ i, grpOver p _ _ (X (comapEq_10 j, i))) ^ g j)
/-- 要求所需的ex存在。 -/
def PrimeWittVectorCond_41 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], trEqMul N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N),
    jjImpl ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    grpOver p _ (ResGeo.PFC p)
            (∏ i, X (InrCarrier.maxLeRange, i) ^ log18 N q d t * X (InrCarrier.g, i) ^ logAux_53 N q d t * X (InrCarrier.comapE, i) ^ ex i) ∈
      submodSubfield_41 p N q d σ (log21 N q t + 1) (trEqMul N q d t u)
        (mvPolyAux_194 R B finIdx15 M M₀ jjImpl j₁ j₂ (log5 N q d t) (toFunInvFun_3 N q t) (mvPolySupport N q t)) (inlInr_65 N q d t c h') (logAux_89 N q d t u h')
        (logAux_49 N q d t u) (d + 1)
section Field
variable {F : Type} [Field F] [NumberField F]
/-- 以乘积定义normComapEq_2。 -/
def normComapEq_2 {N q d : ℕ} (z : InrCarrier N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z InrCarrier.maxLeRange) * Algebra.norm ℤ (z InrCarrier.g) * Algebra.norm ℤ (z InrCarrier.comapE) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det
/-- 汇集rel、coeff等数据。 -/
structure MatrixRelEvalFinitePlaceData (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ)
    (jjImpl : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : InrCarrier N q d → 𝓞 F) : Prop where
  rel : ∀ x, eval z (mvPolyAux_194 (𝓞 F) B finIdx15 M M₀ jjImpl j₁ j₂ (log5 N q d t) (toFunInvFun_3 N q t) (mvPolySupport N q t) x) = 0
  coeff : ∀ x a, modularCard.varLocalHeight ((mvPolyAux_194 (𝓞 F) B finIdx15 M M₀ jjImpl j₁ j₂ (log5 N q d t) (toFunInvFun_3 N q t) (mvPolySupport N q t) x).coeff a) ≤ o
  size : ∀ l, modularCard.varLocalHeight (z l) ≤ inlInr_65 N q d t c h' l * J
  weight : ∀ l, inlInr_65 N q d t c h' l ≤ trEqMul N q d t u
  cbA : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  valuationNeZeroIffLe : jjImpl ≤ d
  valueNeZero_11 : j₁ ≠ j₂
  mvPIffVal : ∀ j ≤ d, intHt (Algebra.norm ℤ (z (comapEq_10 j))) ≤ (trEqMul N q d t u : ℝ) * J ∧ 0 ≤ logAux_89 N q d t u h' j ∧
    logAux_89 N q d t u h' j + 1 / (trEqMul N q d t u : ℝ) ≤ logAux_49 N q d t u j * (intHt (Algebra.norm ℤ (z (comapEq_10 j))) / J)
  ne : normComapEq_2 z B M M₀ ≠ 0
  small : intHt (normComapEq_2 z B M M₀) ≤ (trEqMul N q d t u : ℝ) * J
end Field
/-- 要求所需的z存在。 -/
def NumFieldFinrankCond_298 (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (infinitePlaceAux_42 : InfinitePlace F → Fin q) (submoduleZMod_2 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (arithmeticRoth_3 B (infinitePlaceAux_42 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (arithmeticRoth_3 B (submoduleZMod_2 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J -
        ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * logDiscr_6 T B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) + 1) < affHt ξ →
    ∃ (z : InrCarrier N q d → 𝓞 F) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), MatrixRelEvalFinitePlaceData N q d t u B finIdx15 M M₀ jjImpl j₁ j₂ c' h' ((cF N q d t u : ℝ) * logDiscr_6 T B) J z
/-- 要求基数的上界。 -/
def CardMatrixCond_3 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (InrCarrier N q d) ≤ trEqMul N q d t u ∧ Fintype.card (InrCarrierCarrier_3 N q d) ≤ trEqMul N q d t u ∧
    d + 1 ≤ trEqMul N q d t u ∧ log21 N q t + 1 ≤ trEqMul N q d t u ∧ (∀ j ≤ d, logAux_49 N q d t u j ≤ trEqMul N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ)
      (j₁ j₂ : Fin N) (x : InrCarrierCarrier_3 N q d),
      (mvPolyAux_194 R B finIdx15 M M₀ jjImpl j₁ j₂ (log5 N q d t) (toFunInvFun_3 N q t) (mvPolySupport N q t) x).totalDegree ≤ trEqMul N q d t u
/-- 要求对数非负。 -/
def NumFieldFinitePlaceCond_58 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q N : ℕ) (T : Finset (FinitePlace F))
    (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)),
    0 ≤ Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ logDiscr_6 T B
end Arithmetic.Roth.Subspace
end
end

/- P.M01296 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial
section Filtration
variable {σ S : Type} [CommRing S]
/-- 逐点定义mvPolyAux_29。 -/
private def mvPolyAux_29 (Φ : WVD.MulSubgroups S) : WVD.MulSubgroups (MvPolynomial σ S) where
  F x :=
    { carrier := {f | ∀ β, f.coeff β ∈ Φ.F x}
      zero_mem' := fun β => by rw [MvPolynomial.coeff_zero]; exact zero_mem _, add_mem' := fun hf hg β => by rw [MvPolynomial.coeff_add]; exact add_mem (hf β) (hg β)
      neg_mem' := fun hf β => by rw [coeff_neg]; exact neg_mem (hf β) }
  one := fun β => by
    classical
    rw [coeff_one]
    split_ifs
    exacts [Φ.one, zero_mem _]
  mul := fun hf hg β => by
    classical
    rw [coeff_mul]
    exact sum_mem fun x _ => Φ.mul (hf _) (hg _)
/-- 由hf推出Monotone。 -/
private theorem monotoneMvPoly_2 {Φ : WVD.MulSubgroups S} (hm : Monotone Φ.F) : Monotone (mvPolyAux_29 (σ := σ) Φ).F :=
  fun _ _ h _ hf β => hm h (hf β)
/-- 改写后证明WVD.AnalyticAtH。 -/
private theorem mvPolyWittVector_9 {p : ℕ} [Fact p.Prime] {Φ : WVD.MulSubgroups S} {γ : ℤ} {m : ℕ} {a : WittVector p S}
    (ha : WVD.AnalyticAtH Φ γ m a) : WVD.AnalyticAtH (mvPolyAux_29 (σ := σ) Φ) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) :=
  fun j hj β => by
    classical
    rw [WittVector.map_coeff, coeff_C]
    split_ifs
    exacts [ha j hj, zero_mem _]
end Filtration
section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 改写后证明idlEqP恒等式。 -/
private theorem finsuppEq_60 {N m : ℕ} (j₁ j₂ : Fin N) (I : ProjH fun _ : Fin 2 => m + 1) :
    idlEqP p 1 (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I) = idlEqP p 1 I := by
  unfold idlEqP
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  rfl
/-- 由hQ推出smDep的上界。 -/
private theorem depBound_9 {ι : Type} {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤ γ') : smDep p dep K 1 γ ≤ smDep p dep K 1 γ' :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 由2推出乘积的上界。 -/
private theorem depBound_7 {ι : Type} {dep : ι → ℕ} (γ γ' : ℝ) :
    smDep p dep K 1 γ * smDep p dep K 1 γ' ≤ smDep p dep K 1 (γ + γ') :=
  Submodule.mul_le.2 fun _ ha _ hb => mulDep ha hb
/-- 改写后证明aeval。 -/
private theorem aevalIsHomog_3 {σ τ : Type} {h : MvPolynomial σ K} {δ : ℕ} (hh : h.IsHomogeneous δ)
    (g : σ → MvPolynomial τ K) (hg : ∀ i, (g i).IsHomogeneous 1) : (aeval g h).IsHomogeneous δ := by
  rw [h.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  have hdegAux : ∑ i ∈ d.support, 1 * d i = δ := by
    have := hh (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  have h1 := (isHomogeneous_C (σ := τ) (h.coeff d)).mul
    (IsHomogeneous.prod d.support (fun i => g i ^ d i) (fun i => 1 * d i) fun i _ => (hg i).pow (d i))
  rw [zero_add, hdegAux] at h1
  simpa [algebraMap_eq] using h1
end Lemmas
section wittVector_134
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 逐点验证和式恒等式。 -/
private theorem grpOverEqAeval {ι S : Type} [CommRing S] [Algebra K S] {m : ℕ} (u : Pt p ι S) (h : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) u (grpOver p (fun _ : ι => m + 1) K h) = aeval (fun l => (u l).coeff 0 ^ p ^ m) h := by
  rw [grpOver, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f h) (funext fun l => ?_)
  have e : (aevalId p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : inrE fun _ : ι => m + 1) := by
    simp [aevalId]
    rfl
  rw [map_pow, e, Nat.add_sub_cancel]
  exact congrArg (· ^ p ^ m) (depEqCoeff (K := K) u _)
/-- 用外延性验证系数恒等式。 -/
private theorem coeffEq_180 {R : Type} [CommRing R] {n : ℕ} {a b : WittVector p R} (c : WittVector p R)
    (h : ∀ j < n, a.coeff j = b.coeff j) {k : ℕ} (hk : k < n) : (a * c).coeff k = (b * c).coeff k := by
  have ht : WittVector.truncate n a = WittVector.truncate n b := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2
  have h2 : WittVector.truncate n (a * c) = WittVector.truncate n (b * c) := by rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun x => TruncatedWittVector.coeff (⟨k, hk⟩ : Fin n) x) h2
  simpa only [WittVector.coeff_truncate] using h3
end wittVector_134
/-- 要求所需的κ存在。 -/
def PrimeCharPCond_104 : Prop :=
  ∀ S N₁ : ℕ, ∃ κ : ℕ, κ + 1 ≤ (N₁ + 1) ^ 2 ^ S ∧ ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : psIdl K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ smDep2 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ grpOver p dep K h ∈ idealDep p (2 * S) Q
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
/-- 逐点验证PrimeCharPCond_95。 -/
theorem monotoneDep_4 (hNormLeMul : PrimeCharPCond_104) (hC : PrimeInfiniteCond_6) (hR : PrimeCharPCond_119) (hE : PrimeSupportCond_5) (hI : PrimeSupportCond_4) : PrimeCharPCond_95 := by
  intro p _ K _ _ _ ι _ _ N m DsImpl y hN hy hp P₀ γ hP0 hPMemSubmodDep_2 hγ nonUnitalSubalgebra hNN j₁ j₂ hj
  have hPolyEq_12 : Monotone (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F := SigDep.monotoneDep
  obtain ⟨huni, hWittVector_26, hEq34, mulLeAdd⟩ := hR p K ι N m y hN hy
  choose! c hCEq_3 wittVector_130 hc0 using fun j (h : j ≠ j₁) => mulLeAdd j₁ j h
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set ξ := wittVector_44 p K m y j₁ with hξ
  set t := ξ.coeff 0 with ht
  set elimAlgebraMap_8 := wittVector_17 p (m + 1) ξ with hAlgOfSizeGt
  let s : Fin N → WittVector p (MvPolynomial (inrE fun _ : Fin N => m + 1) (psIdl K fun _ : ι => m + 1)) :=
    aevalId p (fun _ : Fin N => m + 1) (psIdl K fun _ : ι => m + 1)
  let univFilter_72 := Finset.univ.filter fun j : Fin N => j ≠ j₁ ∧ j ≠ j₂
  let max6 : WittVector p (psIdl K fun _ : ι => m + 1) →+*
      WittVector p (MvPolynomial (inrE fun _ : Fin N => m + 1) (psIdl K fun _ : ι => m + 1)) := WittVector.map C
  let a : Fin (N - 1) → WittVector p (MvPolynomial (inrE fun _ : Fin N => m + 1) (psIdl K fun _ : ι => m + 1)) :=
    fun b => max6 (c j₂ b) + ∑ j ∈ univFilter_72, max6 elimAlgebraMap_8 * s j * max6 (c j b)
  let z := mvPolyAux_229 p K (inrE fun _ : Fin N => m + 1) m N y a
  have hz : ∀ i, z i = max6 (∑ b, c j₂ b * aevalId p (fun _ : ι => m + 1) K (y b i)) +
      ∑ j ∈ univFilter_72, max6 elimAlgebraMap_8 * s j * max6 (∑ b, c j b * aevalId p (fun _ : ι => m + 1) K (y b i)) := by
    intro i
    simp only [z, mvPolyAux_229, a, max6, map_sum, map_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  have hJNeMemFilter : ∀ j ∈ univFilter_72, j ≠ j₁ ∧ j ≠ j₂ := fun j hj => (Finset.mem_filter.1 hj).2
  have hMaxEq_36 : z j₂ = max6 ξ := by
    rw [hz, wittVector_130 j₂ hj.symm j₂ hj.symm, if_pos rfl, Finset.sum_eq_zero fun j hFormallyUnramified => ?_, add_zero]
    rw [wittVector_130 j (hJNeMemFilter j hFormallyUnramified).1 j₂ hj.symm, if_neg (Ne.symm (hJNeMemFilter j hFormallyUnramified).2), map_zero, mul_zero]
  have hzo : ∀ i, i ≠ j₁ → i ≠ j₂ → z i = max6 (ξ * elimAlgebraMap_8) * s i := by
    intro i hi1 hi2Aux
    rw [hz, wittVector_130 j₂ hj.symm i hi1, if_neg hi2Aux, map_zero, zero_add, Finset.sum_eq_single i]
    · rw [wittVector_130 i hi1 i hi1, if_pos rfl, map_mul]
      ring
    · intro j hFormallyUnramified hji
      rw [wittVector_130 j (hJNeMemFilter j hFormallyUnramified).1 i hi1, if_neg (Ne.symm hji), map_zero, mul_zero]
    · intro wittVector_120
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1, hi2Aux⟩) wittVector_120
  have hs : ∀ v : inrE (fun _ : Fin N => m + 1), (s v.1.1).coeff v.1.2 = X v := by
    intro v
    simp only [s, aevalId, WittVector.coeff_mk, dif_pos v.2] <;> rfl
  have hzcImpl : ∀ v : inrE (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v := by
    intro v h1 h2
    rw [hzo _ h1 h2]
    simp only [max6]
    rw [coeffEq_180 (b := WittVector.map C (WittVector.teichmuller p t ^ (m + 1))) _ (fun j hj => ?_) v.2]
    · rw [map_pow, WittVector.map_teichmuller, ← map_pow (WittVector.teichmuller p), WVD.wittEqCoeff, hs,
        ← map_pow, ← map_pow, ← pow_mul]
    · rw [WittVector.map_coeff, WittVector.map_coeff]
      exact congrArg C (wittVectorTeichmuller_3 p _ (m + 1) ξ j hj)
  have hmC : ∀ x, WittVector.map constantCoeff (max6 x) = x := by
    intro x
    ext n
    simp [max6, WittVector.map_coeff]
  have hs0 : ∀ j, WittVector.map constantCoeff (s j) = 0 := by
    intro j
    refine WittVector.ext fun n => ?_
    simp only [s, aevalId, WittVector.map_coeff, WittVector.coeff_mk, WittVector.zero_coeff]
    split_ifs
    · exact constantCoeff_X (R := psIdl K fun _ : ι => m + 1) _
    · exact map_zero _
  have hWittVectorEqAevalEq : WittVector.map constantCoeff (z j₁) = ∑ b, c j₂ b * aevalId p (fun _ : ι => m + 1) K (y b j₁) := by
    rw [hz, map_add, hmC, map_sum]
    simp only [map_mul, hmC, hs0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hMulNeMulNeZero_3 := hWittVector_26 j₁
  have ht0Aux : t ∈ (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((N - 1 : ℕ) : ℤ) := by
    simpa using hMulNeMulNeZero_3 0 (Nat.zero_le _)
  have hDepEqBy_3 : WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((m : ℤ) * ((N - 1 : ℕ) : ℤ)) m elimAlgebraMap_8 := by
    rw [hAlgOfSizeGt, wittVector_17]
    refine WVD.AnalyticAtH.mprA fun i hi => ?_
    have hi' : i < m + 1 := Finset.mem_range.1 hi
    have h1 := (WVD.AnalyticAtH.lamVec (p := p) (m := m) ht0Aux).pow (m + 1 - 1 - i)
    have hsub : WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (ξ - WittVector.teichmuller p t) := by
      rw [sub_eq_add_neg]
      exact hMulNeMulNeZero_3.add (WVD.AnalyticAtH.lamVec ht0Aux).exAlgClos
    have h2 := hsub.exAlgClos.pow i
    have e : (m + 1 - 1 - i : ℕ) + i = m := by omega
    exact (h1.mul h2).ofeqA (by rw [← add_mul, ← Nat.cast_add, e])
  have hsIImpl : ∀ j, WVD.AnalyticAtH (mvPolyAux_29 (σ := inrE fun _ : Fin N => m + 1)
      (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) 0 m (s j) := by
    have hX1 : ∀ (v : inrE fun _ : Fin N => m + 1) (β : ProjH fun _ : Fin N => m + 1),
        (X v : MvPolynomial (inrE fun _ : Fin N => m + 1) (psIdl K fun _ : ι => m + 1)).coeff β ∈
          (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F 0 := by
      classical
      intro v β
      rw [coeff_X']
      split_ifs
      · exact (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
      · exact zero_mem _
    intro j k _
    show ∀ β, _
    intro β
    simp only [s, aevalId, WittVector.coeff_mk]
    split_ifs with hk
    · simpa using hX1 ⟨(j, k), hk⟩ β
    · simp
  have haI : ∀ b, WVD.AnalyticAtH (mvPolyAux_29 (σ := inrE fun _ : Fin N => m + 1)
      (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) (((m + 1) * (N - 1) : ℕ) : ℤ) m (a b) := by
    intro b
    have hm' := monotoneMvPoly_2 (σ := inrE fun _ : Fin N => m + 1) hPolyEq_12
    refine WVD.AnalyticAtH.add ?_ (WVD.AnalyticAtH.mprA fun j hFormallyUnramified => ?_)
    · have h0 : (0 : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := by positivity
      have h1 : (0 : ℤ) ≤ (m : ℤ) := by positivity
      exact (mvPolyWittVector_9 (hCEq_3 j₂ hj.symm b)).mono hm' (by push_cast; nlinarith)
    · exact (((mvPolyWittVector_9 hDepEqBy_3).mul (hsIImpl j)).mul (mvPolyWittVector_9 (hCEq_3 j (hJNeMemFilter j hFormallyUnramified).1 b))).ofeqA (by push_cast; ring)
  obtain ⟨hByEq_12, hex⟩ := hI p K N m j₁ j₂ hj P₀
  obtain ⟨b₀, hWittVector_31, hWittVector_30, hPb⟩ := hex hP0
  set w := heightOneSpectrumVal_6 m j₁ j₂ p b₀ with hw
  set PbImpl := coeffTwo m j₁ j₂ K b₀ P₀ with coeffTwo_2
  let u : Fin 2 → WittVector p (psIdl K fun _ : ι => m + 1) := ![∑ b, c j₂ b * aevalId p (fun _ : ι => m + 1) K (y b j₁), ξ]
  have hK1 : ∀ I₂ : ProjH fun _ : Fin 2 => m + 1, idlEqP p 1 I₂ ≤ 4 * m →
      t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (D p K I₂ PbImpl) ∈
        nonUnitalSubalgebra * smDep p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ) := by
    intro I₂ hI₂
    have key := hE p K (psIdl K fun _ : ι => m + 1) N m j₁ j₂ hj P₀ b₀ hWittVector_31 hWittVector_30 u t z (by simpa [u] using hWittVectorEqAevalEq)
      (by simpa [u, max6] using hMaxEq_36) hzcImpl I₂
    rw [← hw, ← coeffTwo_2] at key
    rw [← key]
    refine hC p K ι N m y _ γ nonUnitalSubalgebra ?_ ?_ (inrE fun _ : Fin N => m + 1) ((m + 1) * (N - 1)) a
      (fun b j hj β => haI b j hj β) b₀
    · have h1 := depMem10 (ω := 1) (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I₂) hPMemSubmodDep_2
      refine depIffSupp.2 fun a' ha' => ?_
      rw [depIffSupp2.1 h1 a' ha']
      have := degNonneg (p := p) (ω := (1 : Fin N → ℝ)) (fun _ => zero_le_one) (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I₂)
      linarith
    · intro a'
      exact hNN a' _ (by rw [finsuppEq_60]; exact hI₂)
  have hγ' := hByEq_12 b₀ γ hWittVector_31 hPMemSubmodDep_2
  rw [← hw, ← coeffTwo_2] at hγ'
  have hValueEqZero_17 : (0 : ℝ) < p := by exact_mod_cast hp0
  have hpne : (p : ℝ) ≠ 0 := hValueEqZero_17.ne'
  have hAddEqBy_3 : 0 ≤ γ - (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by
    obtain ⟨a', ha'⟩ := MvPolynomial.support_nonempty.2 hPb
    rw [← depIffSupp2.1 hγ' a' ha']
    exact degNonneg (fun _ => zero_le_one) a'
  have hw0 : (0 : ℝ) ≤ (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by positivity
  obtain ⟨κ, hk1Aux, hκ⟩ := hNormLeMul (2 * m) DsImpl
  have hk2Aux : (DsImpl + 1) ^ 2 ^ (2 * m) ≤ (2 * DsImpl + 2) ^ 4 ^ m := by
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
    exact Nat.pow_le_pow_left (by omega) _
  have hkp : κ < p := by unfold kappa2 at hp; omega
  obtain ⟨h₀, δ₀, hh₀, hWittVector_28, hδ₀, hWittVector_29⟩ := hκ p hkp K (Fin 2) (fun _ => m + 1) PbImpl _
    (fun _ => Nat.le_add_left 1 m) (by simp) hPb hγ' (by linarith)
  have hgr := rMemSm hγ' (grpDep (fun _ => Nat.le_add_left 1 m) hWittVector_28) hWittVector_29
  have hu : ∀ l, WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N : ℕ) : ℤ) m (u l) := by
    intro l
    fin_cases l
    · show WVD.AnalyticAtH _ ((N : ℕ) : ℤ) m (∑ b, c j₂ b * aevalId p (fun _ : ι => m + 1) K (y b j₁))
      exact WVD.AnalyticAtH.mprA fun b _ => ((hCEq_3 j₂ hj.symm b).mul (huni _)).ofeqA
        (show ((N - 1 : ℕ) : ℤ) + 1 = ((N : ℕ) : ℤ) by omega)
    · show WVD.AnalyticAtH _ ((N : ℕ) : ℤ) m ξ
      exact hMulNeMulNeZero_3.mono hPolyEq_12 (show ((N - 1 : ℕ) : ℤ) ≤ ((N : ℕ) : ℤ) by omega)
  have hmainA : t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (grpOver p (fun _ : Fin 2 => m + 1) K h₀) ∈
      nonUnitalSubalgebra * smDep p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀) := by
    have hsub : Submodule.span K {x | ∃ I : ProjH fun _ : Fin 2 => m + 1, idlEqP p 1 I ≤ 2 * ((2 * m : ℕ) : ℝ) ∧
        ∃ A ∈ smDep p (fun _ : Fin 2 => m + 1) K 1 δ₀, x = D p K I PbImpl * A} ≤
        Submodule.comap ((LinearMap.mulLeft K (t ^ ((m + 1) * w))).comp (ev K (fun _ : Fin 2 => m + 1) u).toLinearMap)
          (nonUnitalSubalgebra * smDep p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I₂, hI₂, A, hA, rfl⟩
      show t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (D p K I₂ PbImpl * A) ∈
        nonUnitalSubalgebra * smDep p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)
      rw [map_mul, ← mul_assoc]
      have h1 := hK1 I₂ (by push_cast at hI₂ ⊢; linarith)
      have h2 : ev K (fun _ : Fin 2 => m + 1) u A ∈ smDep p (fun _ : ι => m + 1) K 1 ((N : ℕ) * (δ₀ : ℝ)) :=
        SigDep.depMemDep (fun _ => le_rfl) hu hA
      have h3 := Submodule.mul_mem_mul h1 h2
      rw [mul_assoc] at h3
      exact (Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (depBound_7 _ _ hb)) h3
    exact hsub hgr
  have htRank : ev K (fun _ : Fin 2 => m + 1) u (grpOver p (fun _ : Fin 2 => m + 1) K h₀) =
      aeval ![-grpOver p (fun _ : ι => m + 1) K (mvPolyAux_38 K y j₂), grpOver p (fun _ : ι => m + 1) K (mvPolyAux_38 K y j₁)] h₀ := by
    rw [grpOverEqAeval]
    refine congrArg (fun f => aeval f h₀) (funext fun l => ?_)
    fin_cases l
    · show (∑ b, c j₂ b * aevalId p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 ^ p ^ m =
        -grpOver p (fun _ : ι => m + 1) K (mvPolyAux_38 K y j₂)
      rw [hc0 j₂ hj.symm, hEq34 j₂, neg_pow, neg_one_pow_char_pow, neg_one_mul]
    · show ξ.coeff 0 ^ p ^ m = grpOver p (fun _ : ι => m + 1) K (mvPolyAux_38 K y j₁)
      rw [hEq34 j₁]
  have hP : 0 < p ^ m := pow_pos hp0 m
  have hdm := Nat.div_add_mod ((m + 1) * w + p ^ m - 1) (p ^ m)
  have hmodAux := Nat.mod_lt ((m + 1) * w + p ^ m - 1) hP
  set E := ((m + 1) * w + p ^ m - 1) / p ^ m with detFinThree_13
  have hDerivativeEqPos : w ≤ DsImpl * p ^ m := by
    have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hValueEqZero_17 m
    have e : (w : ℝ) * p / (p : ℝ) ^ (m + 1) = w / (p : ℝ) ^ m := by
      rw [pow_succ]
      field_simp
    have h1 : (w : ℝ) / (p : ℝ) ^ m ≤ DsImpl := by linarith
    rw [div_le_iff₀ hpmAux] at h1
    exact_mod_cast h1
  have hPowEqMulLeMulLeft_2 : (m + 1) * w ≤ (m + 1) * (DsImpl * p ^ m) := Nat.mul_le_mul_left _ hDerivativeEqPos
  have hE1 : (m + 1) * w ≤ p ^ m * E ∧ p ^ m * E - (m + 1) * w < p ^ m ∧ E ≤ (m + 1) * DsImpl := by
    have e : p ^ m * ((m + 1) * DsImpl + 1) = (m + 1) * (DsImpl * p ^ m) + p ^ m := by ring
    have h3 : p ^ m * E < p ^ m * ((m + 1) * DsImpl + 1) := by
      rw [e]
      generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm hmodAux
      generalize p ^ m * E = MulIdentityMvPolynomialCondition at hdm ⊢
      generalize (m + 1) * (DsImpl * p ^ m) = Y at hPowEqMulLeMulLeft_2 ⊢
      generalize (m + 1) * w = X at hdm hPowEqMulLeMulLeft_2
      generalize p ^ m = P at hdm hmodAux hP ⊢
      omega
    refine ⟨?_, ?_, Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h3)⟩
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm hmodAux
      generalize p ^ m * E = MulIdentityMvPolynomialCondition at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm hmodAux hP ⊢
      omega
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm hmodAux
      generalize p ^ m * E = MulIdentityMvPolynomialCondition at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm hmodAux hP ⊢
      omega
  obtain ⟨hE1, hE2Aux, hMap_3⟩ := hE1
  refine ⟨X 0 ^ E * aeval ![-X 1, X 0] h₀, E + δ₀, ?_, ?_, ?_, ?_⟩
  · have hinv : aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0] (aeval ![(-X 1 : MvPolynomial (Fin 2) K), X 0] h₀) = h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      have e : (fun i : Fin 2 => aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0]
          (![(-X 1 : MvPolynomial (Fin 2) K), X 0] i)) = (X : Fin 2 → MvPolynomial (Fin 2) K) := by
        funext i
        fin_cases i <;> simp
      rw [e, aeval_X_left_apply]
    refine mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) fun h0 => hh₀ ?_
    rw [← hinv, h0, map_zero]
  · refine (isHomogeneous_X_pow (0 : Fin 2) E).mul (aevalIsHomog_3 hWittVector_28 _ fun i => ?_)
    fin_cases i
    · simpa using (isHomogeneous_X K (1 : Fin 2)).neg
    · simpa using isHomogeneous_X K (0 : Fin 2)
  · unfold kappa2
    generalize (2 * DsImpl + 2) ^ 4 ^ m = B at hk2Aux ⊢
    generalize (DsImpl + 1) ^ 2 ^ (2 * m) = B' at hk1Aux hk2Aux
    generalize (m + 1) * DsImpl = matrixAux_3 at hMap_3 ⊢
    omega
  · have e3A : ∀ H : MvPolynomial (Fin 2) K, grpOver p (fun _ : ι => m + 1) K (aeval ![mvPolyAux_38 K y j₁, mvPolyAux_38 K y j₂] H) =
        aeval ![grpOver p (fun _ : ι => m + 1) K (mvPolyAux_38 K y j₁), grpOver p (fun _ : ι => m + 1) K (mvPolyAux_38 K y j₂)] H := by
      intro H
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f H) (funext fun i => ?_)
      fin_cases i <;> simp
    have e4 : aeval ![grpOver p (fun _ : ι => m + 1) K (mvPolyAux_38 K y j₁), grpOver p (fun _ : ι => m + 1) K (mvPolyAux_38 K y j₂)]
        (aeval ![(-X 1 : MvPolynomial (Fin 2) K), X 0] h₀) =
        aeval ![-grpOver p (fun _ : ι => m + 1) K (mvPolyAux_38 K y j₂), grpOver p (fun _ : ι => m + 1) K (mvPolyAux_38 K y j₁)] h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f h₀) (funext fun i => ?_)
      fin_cases i <;> simp
    rw [e3A, map_mul, map_pow, aeval_X, e4, ← htRank]
    simp only [Matrix.cons_val_zero]
    rw [hEq34 j₁, ← hξ, ← ht, ← pow_mul, ← Nat.sub_add_cancel hE1, pow_add, mul_assoc]
    set r := p ^ m * E - (m + 1) * w with hr
    have htrAux : t ^ r ∈ smDep p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1))) := by
      have h1 := SigDep.qDep4 (fun _ => le_rfl) ht0Aux
      rw [SigDep.univEqOne, Int.cast_natCast] at h1
      exact powDep h1 _
    have hdegAux : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) * δ₀ +
        (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ (arithmeticRoth_69 N m DsImpl : ℝ) := by
      have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hValueEqZero_17 m
      have hrrAux : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ ((N - 1 : ℕ) : ℝ) := by
        have e : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) = ((N - 1 : ℕ) : ℝ) * (r / (p : ℝ) ^ m) := by
          rw [pow_succ]
          field_simp
        have h5 : (r : ℝ) / (p : ℝ) ^ m ≤ 1 := by
          rw [div_le_one hpmAux]
          exact_mod_cast hE2Aux.le
        rw [e]
        exact mul_le_of_le_one_right (by positivity) h5
      have transcendentalZMod : (m + 1) * (N - 1) * DsImpl + N * kappa2 m DsImpl + (N - 1) ≤ arithmeticRoth_69 N m DsImpl := by
        unfold arithmeticRoth_69
        have h2 : (m + 1) * (N - 1) ≤ 4 * N * (m + 1) := by
          have := Nat.sub_le N 1
          nlinarith
        have h3 : N ≤ 4 * N * (m + 1) := by nlinarith
        have h6Aux : (m + 1) * (N - 1) * DsImpl ≤ 4 * N * (m + 1) * DsImpl := Nat.mul_le_mul_right _ h2
        have h7 : N * kappa2 m DsImpl ≤ 4 * N * (m + 1) * kappa2 m DsImpl := Nat.mul_le_mul_right _ h3
        have h8Aux : N - 1 ≤ 4 * N * (m + 1) := (Nat.sub_le N 1).trans h3
        have e : 4 * N * (m + 1) * (kappa2 m DsImpl + DsImpl + 1) =
            4 * N * (m + 1) * kappa2 m DsImpl + 4 * N * (m + 1) * DsImpl + 4 * N * (m + 1) := by ring
        rw [e]
        linarith
      have hAddEqBy_61 : ((((m + 1) * (N - 1) * DsImpl + N * kappa2 m DsImpl + (N - 1) : ℕ)) : ℝ) ≤ arithmeticRoth_69 N m DsImpl := by
        exact_mod_cast transcendentalZMod
      have hcomapAux_2 : (δ₀ : ℝ) ≤ kappa2 m DsImpl := by
        have : δ₀ ≤ kappa2 m DsImpl := by unfold kappa2; linarith
        exact_mod_cast this
      have hSBd12 : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ ≤ (((m + 1) * (N - 1) : ℕ) : ℝ) * DsImpl :=
        mul_le_mul_of_nonneg_left hγ (by positivity)
      have hNatDegreeBound_2 : (N : ℝ) * δ₀ ≤ N * kappa2 m DsImpl := mul_le_mul_of_nonneg_left hcomapAux_2 (by positivity)
      push_cast at hAddEqBy_61 hSBd12 ⊢
      linarith
    have hle : nonUnitalSubalgebra * (smDep p (fun _ : ι => m + 1) K 1 ((((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) * δ₀) *
        smDep p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)))) ≤
        nonUnitalSubalgebra * smDep p (fun _ : ι => m + 1) K 1 (arithmeticRoth_69 N m DsImpl : ℝ) :=
      Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (((depBound_7 _ _).trans (depBound_9 hdegAux)) hb)
    have h4 := Submodule.mul_mem_mul hmainA htrAux
    rw [mul_assoc] at h4
    rw [show t ^ r * (t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (grpOver p (fun _ : Fin 2 => m + 1) K h₀)) =
      t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (grpOver p (fun _ : Fin 2 => m + 1) K h₀) * t ^ r from
      mul_comm _ _]
    exact hle h4
end Arithmetic.Roth.Subspace
end
end

/- P.M57195 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial
section Split
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)
/-- 逐点定义filterAux_38。 -/
private def filterAux_38 (α : ProjH fun _ : Fin N => m + 1) : ProjH fun _ : Fin N => m + 1 :=
  α.filter fun v => ¬(v.1.1 = j₁ ∨ v.1.1 = j₂)
/-- 逐点定义该量。 -/
private def finsuppEquivFunOnFinite_16 (α : ProjH fun _ : Fin N => m + 1) : ProjH fun _ : Fin 2 => m + 1 :=
  Finsupp.equivFunOnFinite.symm fun w => α (elimInr_15 m j₁ j₂ w)
variable {m j₁ j₂}
/-- 由定义得j₁恒等式。 -/
private theorem elimInrEq_7 (α : ProjH fun _ : Fin N => m + 1) (w : inrE fun _ : Fin 2 => m + 1) :
    finsuppEquivFunOnFinite_16 m j₁ j₂ α w = α (elimInr_15 m j₁ j₂ w) := rfl
/-- 用外延性验证和式恒等式。 -/
private theorem addEq_531 (α β : ProjH fun _ : Fin N => m + 1) :
    finsuppEquivFunOnFinite_16 m j₁ j₂ (α + β) = finsuppEquivFunOnFinite_16 m j₁ j₂ α + finsuppEquivFunOnFinite_16 m j₁ j₂ β := by
  ext w
  simp only [elimInrEq_7, Finsupp.coe_add, Pi.add_apply]
/-- 用外延性验证和式为零。 -/
private theorem addEqZero_15 : finsuppEquivFunOnFinite_16 m j₁ j₂ (0 : ProjH fun _ : Fin N => m + 1) = 0 := by
  ext w
  simp only [elimInrEq_7, Finsupp.coe_zero, Pi.zero_apply]
/-- 由filterAux_38推出和式恒等式。 -/
private theorem filterEq_31 (α β : ProjH fun _ : Fin N => m + 1) :
    filterAux_38 m j₁ j₂ (α + β) = filterAux_38 m j₁ j₂ α + filterAux_38 m j₁ j₂ β := by
  unfold filterAux_38
  exact Finsupp.filter_add
/-- 由filterAux_38推出和式为零。 -/
private theorem filterEqZero_3 : filterAux_38 m j₁ j₂ (0 : ProjH fun _ : Fin N => m + 1) = 0 := by
  unfold filterAux_38
  exact Finsupp.filter_zero _
/-- 用外延性验证elimInr_15恒等式。 -/
private theorem elimInrEqV (v : inrE fun _ : Fin N => m + 1) (h : v.1.1 = j₁) :
    elimInr_15 m j₁ j₂ ⟨(0, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [elimInr_15, h]) rfl)
/-- 用外延性验证elimInr_15恒等式。 -/
private theorem elimInrEqV_3 (v : inrE fun _ : Fin N => m + 1) (h : v.1.1 = j₂) :
    elimInr_15 m j₁ j₂ ⟨(1, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [elimInr_15, h]) rfl)
/-- 化简后证明elimInr_15恒等式。 -/
private theorem elimInrEq_12 (w : inrE fun _ : Fin 2 => m + 1) :
    (elimInr_15 m j₁ j₂ w).1.1 = j₁ ∨ (elimInr_15 m j₁ j₂ w).1.1 = j₂ := by
  obtain ⟨⟨i, l⟩, hl⟩ := w
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
  · left; simp [elimInr_15]
  · right; simp [elimInr_15]
/-- 化简后证明Function.Injective。 -/
private theorem twoColumnEmbeddingInjective (h12 : j₁ ≠ j₂) : Function.Injective (elimInr_15 m j₁ j₂) := by
  rintro ⟨⟨i, l⟩, hl⟩ ⟨⟨i', l'⟩, hl'⟩ h
  have h1 : ![j₁, j₂] i = ![j₁, j₂] i' := congrArg (fun v => v.1.1) h
  have h2 : l = l' := congrArg (fun v => v.1.2) h
  subst h2
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i <;>
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i' <;>
  first
  | rfl
  | exact absurd (by simpa using h1) h12
  | exact absurd (by simpa using h1.symm) h12
/-- 分情形证明j₁恒等式。 -/
private theorem finsuppEq_64 (h12 : j₁ ≠ j₂) (v : inrE fun _ : Fin N => m + 1) (h : v.1.1 = j₁) (k : ℕ) :
    finsuppEquivFunOnFinite_16 m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(0, v.1.2), v.2⟩ k := by
  ext w
  rw [elimInrEq_7]
  by_cases hw : w = ⟨(0, v.1.2), v.2⟩
  · subst hw
    rw [elimInrEqV v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have hNeA : elimInr_15 m j₁ j₂ w ≠ v := fun e =>
      hw (twoColumnEmbeddingInjective h12 (e.trans (elimInrEqV v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm hNeA)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm
/-- 分情形证明j₁恒等式。 -/
private theorem finsuppEq_59 (h12 : j₁ ≠ j₂) (v : inrE fun _ : Fin N => m + 1) (h : v.1.1 = j₂) (k : ℕ) :
    finsuppEquivFunOnFinite_16 m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(1, v.1.2), v.2⟩ k := by
  ext w
  rw [elimInrEq_7]
  by_cases hw : w = ⟨(1, v.1.2), v.2⟩
  · subst hw
    rw [elimInrEqV_3 v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have hNeA : elimInr_15 m j₁ j₂ w ≠ v := fun e =>
      hw (twoColumnEmbeddingInjective h12 (e.trans (elimInrEqV_3 v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm hNeA)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm
/-- 用外延性验证j₁为零。 -/
private theorem finsuppEqZero_3 (v : inrE fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1 = j₂)) (k : ℕ) :
    finsuppEquivFunOnFinite_16 m j₁ j₂ (Finsupp.single v k) = 0 := by
  ext w
  have hNeA : elimInr_15 m j₁ j₂ w ≠ v := fun e => h (by rw [← e]; exact elimInrEq_12 w)
  simp [elimInrEq_7, Finsupp.single_apply, hNeA, Ne.symm hNeA]
/-- 由filterAux_38推出filterAux_38为零。 -/
private theorem filterEqZero_5 (v : inrE fun _ : Fin N => m + 1) (h : v.1.1 = j₁ ∨ v.1.1 = j₂) (k : ℕ) :
    filterAux_38 m j₁ j₂ (Finsupp.single v k) = 0 := by
  unfold filterAux_38
  exact Finsupp.filter_single_of_neg _ (not_not.mpr h)
/-- 由filterAux_38推出filterAux_38恒等式。 -/
private theorem filterEqFinsupp (v : inrE fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1 = j₂)) (k : ℕ) :
    filterAux_38 m j₁ j₂ (Finsupp.single v k) = Finsupp.single v k := by
  unfold filterAux_38
  exact Finsupp.filter_single_of_pos _ h
/-- 分情形证明两项恒等式。 -/
private theorem elimInrDFunLikeEq (h12 : j₁ ≠ j₂) {α β : ProjH fun _ : Fin N => m + 1}
    (hi : finsuppEquivFunOnFinite_16 m j₁ j₂ α = finsuppEquivFunOnFinite_16 m j₁ j₂ β) (ho : filterAux_38 m j₁ j₂ α = filterAux_38 m j₁ j₂ β) :
    α = β := by
  ext v
  by_cases h1 : v.1.1 = j₁
  · have e : α (elimInr_15 m j₁ j₂ ⟨(0, v.1.2), v.2⟩) = β (elimInr_15 m j₁ j₂ ⟨(0, v.1.2), v.2⟩) :=
      DFunLike.congr_fun hi ⟨(0, v.1.2), v.2⟩
    rwa [elimInrEqV v h1] at e
  · by_cases h2 : v.1.1 = j₂
    · have e : α (elimInr_15 m j₁ j₂ ⟨(1, v.1.2), v.2⟩) = β (elimInr_15 m j₁ j₂ ⟨(1, v.1.2), v.2⟩) :=
        DFunLike.congr_fun hi ⟨(1, v.1.2), v.2⟩
      rwa [elimInrEqV_3 v h2] at e
    · have e := DFunLike.congr_fun ho v
      simpa [filterAux_38, Finsupp.filter_apply, h1, h2] using e
end Split
/-- 改写后证明monomial为一。 -/
private theorem monomialEqOne_2 {σ R : Type*} [CommSemiring R] : (monomial (0 : σ →₀ ℕ) (1 : R)) = 1 := by
  rw [← C_apply, C_1]
/-- 改写后证明和式恒等式。 -/
private theorem monomialEq_32 {σ R : Type*} [CommSemiring R] (s s' : σ →₀ ℕ) :
    (monomial (s + s') (1 : R)) = monomial s 1 * monomial s' 1 := by
  rw [monomial_mul, mul_one]
section MvPolynomialAlgebraicIndependent
variable {N m : ℕ} {j₁ j₂ : Fin N} {K : Type} [Field K]
/-- 化简后证明mvPolyElimInr_4恒等式。 -/
private theorem aevalXEq (v : inrE fun _ : Fin N => m + 1) :
    mvPolyElimInr_4 m j₁ j₂ K (X v) = if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩)
      else if v.1.1 = j₂ then C (X ⟨(1, v.1.2), v.2⟩) else X v := by
  simp only [mvPolyElimInr_4, aeval_X]
/-- 分情形证明mvPolyElimInr_4恒等式。 -/
private theorem monomialEq_11 (h12 : j₁ ≠ j₂) (v : inrE fun _ : Fin N => m + 1) (k : ℕ) :
    mvPolyElimInr_4 m j₁ j₂ K (monomial (Finsupp.single v k) 1) =
      C (monomial (finsuppEquivFunOnFinite_16 m j₁ j₂ (Finsupp.single v k)) 1) *
        monomial (filterAux_38 m j₁ j₂ (Finsupp.single v k)) 1 := by
  rw [← X_pow_eq_monomial, map_pow, aevalXEq]
  by_cases h1 : v.1.1 = j₁
  · rw [if_pos h1, finsuppEq_64 h12 v h1, filterEqZero_5 v (Or.inl h1),
      monomialEqOne_2, mul_one, ← map_pow]
    exact congrArg C X_pow_eq_monomial
  · rw [if_neg h1]
    by_cases h2 : v.1.1 = j₂
    · rw [if_pos h2, finsuppEq_59 h12 v h2, filterEqZero_5 v (Or.inr h2),
        monomialEqOne_2, mul_one, ← map_pow]
      exact congrArg C X_pow_eq_monomial
    · rw [if_neg h2, finsuppEqZero_3 v (not_or.mpr ⟨h1, h2⟩), filterEqFinsupp v (not_or.mpr ⟨h1, h2⟩),
        monomialEqOne_2, map_one, one_mul, X_pow_eq_monomial]
/-- 用归纳法证明mvPolyElimInr_4恒等式。 -/
private theorem monomialEq_22 (h12 : j₁ ≠ j₂) (α : ProjH fun _ : Fin N => m + 1) :
    mvPolyElimInr_4 m j₁ j₂ K (monomial α 1) =
      C (monomial (finsuppEquivFunOnFinite_16 m j₁ j₂ α) 1) * monomial (filterAux_38 m j₁ j₂ α) 1 := by
  induction α using Finsupp.induction_linear with
  | zero => simp only [addEqZero_15, filterEqZero_3, monomialEqOne_2, map_one, mul_one]
  | add α β hα hβ =>
    simp only [addEq_531, filterEq_31, monomialEq_32, map_mul, hα, hβ]
    ring
  | single v k => exact monomialEq_11 h12 v k
/-- 改写后证明mvPolyElimInr_4恒等式。 -/
private theorem monomialEq_36 (h12 : j₁ ≠ j₂) (α : ProjH fun _ : Fin N => m + 1) (c : K) :
    mvPolyElimInr_4 m j₁ j₂ K (monomial α c) =
      C (monomial (finsuppEquivFunOnFinite_16 m j₁ j₂ α) c) * monomial (filterAux_38 m j₁ j₂ α) 1 := by
  have e : (monomial α c : psIdl K fun _ : Fin N => m + 1) = C c * monomial α 1 := by
    rw [C_mul_monomial, mul_one]
  have hC : mvPolyElimInr_4 m j₁ j₂ K (C c) = C (C c) := by
    simp only [mvPolyElimInr_4, aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [e, map_mul, hC, monomialEq_22 h12, ← mul_assoc, ← C_mul]
  congr 2
  rw [C_mul_monomial, mul_one]
/-- 改写后证明系数恒等式。 -/
private theorem coeffTwoEqSupport (h12 : j₁ ≠ j₂) (b : ProjH fun _ : Fin N => m + 1) (P : psIdl K fun _ : Fin N => m + 1) :
    coeffTwo m j₁ j₂ K b P = ∑ α ∈ P.support,
      if filterAux_38 m j₁ j₂ α = b then monomial (finsuppEquivFunOnFinite_16 m j₁ j₂ α) (P.coeff α) else 0 := by
  unfold coeffTwo
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [monomialEq_36 h12, coeff_C_mul, coeff_monomial]
  split_ifs <;> simp_all
end MvPolynomialAlgebraicIndependent
section Weights
variable {N m : ℕ} {j₁ j₂ : Fin N} {p : ℕ}
/-- 化简后证明idlEqP恒等式。 -/
private theorem finsuppEqPow_9 (w : inrE fun _ : Fin 2 => m + 1) (k : ℕ) :
    idlEqP p (1 : Fin 2 → ℝ) (Finsupp.single w k) = k * ((p : ℝ) ^ (w.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
  simp [idlEqP, natBd, Finsupp.weight_single]
/-- 用归纳法证明idlEqP恒等式。 -/
private theorem finsuppInductionLinearEq (h12 : j₁ ≠ j₂) (α : ProjH fun _ : Fin N => m + 1) :
    idlEqP p (1 : Fin N → ℝ) α = idlEqP p (1 : Fin 2 → ℝ) (finsuppEquivFunOnFinite_16 m j₁ j₂ α) +
      (heightOneSpectrumVal_6 m j₁ j₂ p α : ℝ) * p / (p : ℝ) ^ (m + 1) := by
  induction α using Finsupp.induction_linear with
  | zero => simp [idlEqP, heightOneSpectrumVal_6, addEqZero_15]
  | add α β hα hβ =>
    simp only [idlEqP, heightOneSpectrumVal_6, addEq_531, map_add, Nat.cast_add] at hα hβ ⊢
    rw [hα, hβ]
    ring
  | single v k =>
    by_cases h1 : v.1.1 = j₁
    · have hi : idlEqP p (1 : Fin 2 → ℝ) (finsuppEquivFunOnFinite_16 m j₁ j₂ (Finsupp.single v k)) =
          k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
        rw [finsuppEq_64 h12 v h1]
        exact finsuppEqPow_9 _ k
      rw [hi]
      simp [idlEqP, heightOneSpectrumVal_6, arithmeticRoth_39, natBd, Finsupp.weight_single, h1] <;> ring
    · by_cases h2 : v.1.1 = j₂
      · have hi : idlEqP p (1 : Fin 2 → ℝ) (finsuppEquivFunOnFinite_16 m j₁ j₂ (Finsupp.single v k)) =
            k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
          rw [finsuppEq_59 h12 v h2]
          exact finsuppEqPow_9 _ k
        rw [hi]
        simp [idlEqP, heightOneSpectrumVal_6, arithmeticRoth_39, natBd, Finsupp.weight_single, h2] <;> ring
      · rw [finsuppEqZero_3 v (not_or.mpr ⟨h1, h2⟩)]
        simp [idlEqP, heightOneSpectrumVal_6, arithmeticRoth_39, natBd, Finsupp.weight_single, h1, h2] <;> ring
/-- 用归纳法证明j₁恒等式。 -/
private theorem filterEq_24 (α : ProjH fun _ : Fin N => m + 1) :
    heightOneSpectrumVal_6 m j₁ j₂ p (filterAux_38 m j₁ j₂ α) = heightOneSpectrumVal_6 m j₁ j₂ p α := by
  induction α using Finsupp.induction_linear with
  | zero => rw [filterEqZero_3]
  | add α β hα hβ =>
    simp only [heightOneSpectrumVal_6, filterEq_31, map_add] at hα hβ ⊢
    rw [hα, hβ]
  | single v k =>
    by_cases h : v.1.1 = j₁ ∨ v.1.1 = j₂
    · rw [filterEqZero_5 v h]
      simp [heightOneSpectrumVal_6, arithmeticRoth_39, Finsupp.weight_single, h]
    · rw [filterEqFinsupp v h]
end Weights
/-- 由线性关系推出PrimeSupportCond_4。 -/
theorem sumMemUnfold : PrimeSupportCond_4 := by
  intro p _ K _ N m j₁ j₂ h12 P
  refine ⟨fun b γ _ hP => ?_, fun hP0 => ?_⟩
  · rw [coeffTwoEqSupport h12]
    refine sum_mem fun α hα => ?_
    split_ifs with hb
    · unfold smDep2
      rw [monomial_mem_restrictSupport]
      left
      have hdegAux : idlEqP p (1 : Fin N → ℝ) α = γ := by
        unfold smDep2 at hP
        rw [mem_restrictSupport_iff] at hP
        exact hP hα
      rw [finsuppInductionLinearEq h12 α, ← filterEq_24, hb] at hdegAux
      show idlEqP p (1 : Fin 2 → ℝ) (finsuppEquivFunOnFinite_16 m j₁ j₂ α) = _
      linarith
    · exact zero_mem _
  · obtain ⟨d, hd⟩ := ne_zero_iff.mp hP0
    obtain ⟨α₀, hα₀, hminAux⟩ := P.support.exists_min_image (heightOneSpectrumVal_6 m j₁ j₂ p) ⟨d, mem_support_iff.mpr hd⟩
    refine ⟨filterAux_38 m j₁ j₂ α₀, fun v hvAux => ?_, fun a ha => ?_, fun h0 => ?_⟩
    · unfold filterAux_38 at hvAux
      rw [Finsupp.support_filter, Finset.mem_filter] at hvAux
      exact not_or.mp hvAux.2
    · rw [filterEq_24]
      exact hminAux a ha
    · have e := congrArg (fun q : psIdl K fun _ : Fin 2 => m + 1 => q.coeff (finsuppEquivFunOnFinite_16 m j₁ j₂ α₀)) h0
      rw [coeffTwoEqSupport h12, coeff_sum, Finset.sum_eq_single α₀, if_pos rfl, coeff_monomial, if_pos rfl] at e
      · exact mem_support_iff.mp hα₀ e
      · intro α _ hNeA
        split_ifs with hb
        · rw [coeff_monomial, if_neg]
          intro hi
          exact hNeA (elimInrDFunLikeEq h12 hi hb)
        · rfl
      · intro h
        exact absurd hα₀ h
end Arithmetic.Roth.Subspace
end
end
