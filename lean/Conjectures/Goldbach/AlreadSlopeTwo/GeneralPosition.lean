import Conjectures.Goldbach.AlreadSlopeTwo.GaussianLimits

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 在一般位置的维特点上比较格运算前后的秩，控制提升产生的核。 分解理想的绝对范数，比较有限素位的对数和与无穷位的大小。 把维特向量的各分量作为多项式变量，记录截断深度与权。 -/

section -- P.M41727
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
namespace sm6
variable {α β γ : Type}
section ihA4
variable {L : Type*} [Lattice L] (f : α → L)
/-- 用归纳法证明 x.eval f ∈ S。 -/ theorem ForAllA.evalBd2 {S : Set L} (hs : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) (hi : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) {x : sm6 α}
    (hx : x.ForAllA fun a => f a ∈ S) : x.eval f ∈ S := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact hs _ (ih hx.1) _ (ih' hx.2)
  | inf x y ih ih' => exact hi _ (ih hx.1) _ (ih' hx.2)
/-- 求出 (sm118 x₀ l).accCard g 的等价表达式。 -/ theorem submodEq_52 (g : α → sm6 β) (x₀ : sm6 α) (l : List (sm6 α)) :
    (sm118 x₀ l).accCard g = sm118 (x₀.accCard g) (l.map (accCard g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (inf _) ih
end ihA4
end sm6
/-- 以 Option (Fin 6 × Fin n) 定义此量。 -/ abbrev InrD (n : ℕ) := Option (Fin 6 × Fin n)
/-- 用InrD定义 submatId。 -/ def InrD.submatId {n : ℕ} : InrD n → Fin 7
  | none => 6
  | some q => q.1.castSucc
/-- 用InrD定义 matDep。 -/ def InrD.matDep {n : ℕ} : InrD n → ℕ
  | none => 0
  | some q => q.2
/-- 以 InrD n × Bool 定义此量。 -/ abbrev mat2 (n : ℕ) := InrD n × Bool
/-- 以 mat2 n × Fin n → ℝ≥0 定义此量。 -/ abbrev sm3 (n : ℕ) := mat2 n × Fin n → ℝ≥0
/-- 用mat2定义 rkE。 -/ def rkE {A M : Type} [SMul A M] [Add M] {n : ℕ} (y : Pt A) (E : mat2 n → M) : mat2 n → M
  | (β, false) => E (β, false) + y β.submatId • E (β, true)
  | (β, true) => E (β, true)
/-- 根据条件分段定义 wt。 -/ def wt {n : ℕ} (s t : InrD n → ℝ≥0) : sm3 n := fun q =>
  if (q.2 : ℕ) = q.1.1.matDep then (if q.1.2 then t q.1.1 else s q.1.1) else 0
/-- 给出 sgEval 的逐点定义。 -/ def sgEval (n : ℕ) (T : Finset (Fin 7)) : ℕ := (Finset.univ.filter fun β : InrD n => β.submatId ∈ T).card
/-- 将 y、s 等组织成一组数据。 -/ structure DepTight (V : Type) (n : ℕ) where
  y : V
  s : InrD n → ℝ≥0
  t : InrD n → ℝ≥0
  β : ℝ
/-- 以 ⟨f x.y, x.s, x.t, x.β⟩ 定义此量。 -/ def DepTight.map {V V' : Type} {n : ℕ} (f : V → V') (x : DepTight V n) : DepTight V' n := ⟨f x.y, x.s, x.t, x.β⟩
/-- 引入条件 x.s ≠ 0 ∨ x.t ≠ 0。 -/ def DepTight.ElimInr2 {V : Type} {n : ℕ} (x : DepTight V n) : Prop := x.s ≠ 0 ∨ x.t ≠ 0
/-- 用积定义 prodGt2。 -/ def prodGt2 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} (ζ : Ultralimits.BotCases W n)
    (E : mat2 n → Ultralimits.MSS → ZMod (p ^ n)) (σ : ℝ) (x : DepTight (Pt (ZMod (p ^ n))) n) : W.M.Sub Unit := (ζ (rkE x.y E) (wt x.s x.t)).step (x.β * σ)
/-- 规定 IhCases 的组成与条件。 -/ inductive IhCases (V : Type)
  | t (z : V) (T : Finset (Fin 7)) (θ : ℝ)
  | c (ω : Fin 7 → ℝ≥0) (γ : ℝ)
/-- 用IhCases定义 map。 -/ def IhCases.map {V V' : Type} (f : V → V') : IhCases V → IhCases V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ
/-- 用IhCases定义 SrLam。 -/ def IhCases.SrLam {V : Type} : IhCases V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ
namespace UFRep
variable (s : UFRep) (n : ℕ) {V : Type} [Zero V]
/-- 以 ⟨0, Pi.single β 1, Pi.single β 1, α⟩ 定义此量。 -/ def intE (β : InrD n) (α : ℝ) : DepTight V n := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
/-- 给出 evRange 的逐点定义。 -/ def evRange (ω : Fin 7 → ℝ≥0) (γ : ℝ) : DepTight V n := ⟨0, 0, fun β => ω β.submatId, γ * s.N⟩
/-- 根据条件分段定义 opTgt。 -/ def opTgt (z : V) (T : Finset (Fin 7)) (θ : ℝ) : DepTight V n :=
  ⟨z, fun β => if β.submatId ∈ T then 1 else 0, 0, sgEval n T * s.A - θ * s.N⟩
/-- 给出 M 的逐点定义。 -/ def M : sm6 (DepTight V n) :=
  .sm118 (.atom (intE n none s.A)) ((Finset.univ : Finset (InrD n)).toList.map fun β =>
    .atom (intE n β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩)
/-- 给出 psIdl 的逐点定义。 -/ def psIdl : sm6 (DepTight V n) :=
  s.M n ⊓ .sm45 (.atom (s.evRange n 1 1)) ((Finset.univ : Finset (InrD n)).toList.map fun β =>
    .atom (intE n β (s.A + s.ε * s.N)))
/-- 用IhCases定义 S。 -/ def S : IhCases V → sm6 (DepTight V n)
  | .t z T θ => (s.M n ⊓ .atom (s.opTgt n z T θ)) ⊔ s.psIdl n
  | .c ω γ => (s.M n ⊓ .atom (s.evRange n ω γ)) ⊔ s.psIdl n
end UFRep
end APF.PPM
end
end

section -- P.M57832
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits
/-- 用模整数环定义 primeSubmod。 -/ abbrev primeSubmod := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ℝ →
  sm6 (IhCases (Pt (ZMod (p ^ n)))) → sm6 (IhCases (Pt (ZMod (p ^ n)))) → ℝ
/-- 用p定义 mat7。 -/ abbrev mat7 := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ), BotCases W n → ℝ → Prop
/-- 以 {0, 1, 4, 5, 6} 定义此量。 -/ def ackMem : Finset (Fin 7) := {0, 1, 4, 5, 6}
/-- 用和定义 univToList_2。 -/ def univToList_2 {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → A) : Pt A :=
  ![z 0, z 1, z 0, z 1, 0, 0, ![z 0, z 1, z 0 + z 1] v]
/-- 给出 normLePow 的逐点定义。 -/ def normLePow (d B : ℕ) : List (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d → Fin (B + 1))).toList.map fun z i => ((z i : ℕ) : ℤ)
/-- 给出 up 的逐点定义。 -/ def up (A : Type) [IntCast A] (x : sm6 (IhCases (Pt ℤ))) : sm6 (IhCases (Pt A)) :=
  x.map (IhCases.map fun z l => (z l : A))
/-- 将 n、r₀ 等组织成一组数据。 -/ structure FrameElim where
  n : ℕ
  r₀ : ℕ
  B : ℕ
  θ : ℝ
  g : ℕ → ℝ
  hZeroGe : ℝ≥0
  signType3 : ℝ≥0
  γ₁ : ℝ
  g₂ : ℝ
  γ₂ : ℝ
  primrecGtUnpair2 : ℝ
namespace FrameElim
variable (c : FrameElim)
/-- 以 ![0, 0, 0, 0, 1, 1, 1] 定义此量。 -/ def expEq_19 : Fin 7 → ℝ≥0 := ![0, 0, 0, 0, 1, 1, 1]
/-- 用c.hZeroGe定义 w₁。 -/ def w₁ : Fin 7 → ℝ≥0 := ![c.hZeroGe, c.signType3, 0, 0, 0, 0, 0]
/-- 用c.hZeroGe定义 w₂。 -/ def w₂ : Fin 7 → ℝ≥0 := ![c.hZeroGe, c.signType3, c.hZeroGe, c.signType3, 0, 0, 0]
/-- 以 .atom (.c expEq_19 c.θ) 定义此量。 -/ def h {V : Type} : sm6 (IhCases V) := .atom (.c expEq_19 c.θ)
/-- 以 .atom (.t 0 {6} γ) 定义此量。 -/ def o (γ : ℝ) : sm6 (IhCases (Pt ℤ)) := .atom (.t 0 {6} γ)
/-- 给出 a 的逐点定义。 -/ def a (v : Fin 3) (e : ℕ) : sm6 (IhCases (Pt ℤ)) :=
  .sm45 (.atom (.t (sig v e 0) ackMem (5 * c.θ))) ((normLePow 3 c.B).map fun z => .atom (.t (sig v e z) ackMem (5 * c.θ)))
/-- 给出 d 的逐点定义。 -/ def d (v : Fin 3) : sm6 (IhCases (Pt ℤ)) :=
  .sm45 (.atom (.t (univToList_2 v 0) Finset.univ (3 * c.θ)))
    ((normLePow 2 c.B).map fun z => .atom (.t (univToList_2 v z) Finset.univ (3 * c.θ)))
open Classical in
/-- 给出 types 的逐点定义。 -/ def types : Finset (Fin 3 × ℕ) := (Finset.univ ×ˢ Finset.Icc 1 (c.r₀ ^ 2)).filter fun q => 0 < c.g q.2
/-- 给出 k₁ 的逐点定义。 -/ def k₁ : sm6 (IhCases (Pt ℤ)) :=
  .sm45 (c.h ⊔ .atom (.c c.w₁ c.γ₁)) (c.types.toList.map fun q => c.a q.1 q.2 ⊓ o (c.g q.2 + 4 * c.θ))
/-- 给出 k₂ 的逐点定义。 -/ def k₂ : sm6 (IhCases (Pt ℤ)) :=
  .sm45 (c.h ⊔ .atom (.c c.w₂ c.γ₂)) ([1, 2].map fun v => c.k₁ ⊓ c.d v ⊓ o (c.g₂ + 2 * c.θ))
/-- 将 free、zMod_182 等组织成一组数据。 -/ structure DualDualConeCondFreeRingData (D : primeSubmod) (p : ℕ) [Fact p.Prime] (N : ℝ) : Prop where
  free : ∀ (z z' : Pt (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, z l = z' l) → 0 ≤ θ' →
    D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T θ')) = 0
  zMod_182 : ∀ (z z' : Pt (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) →
    0 ≤ θ' → D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T (θ' + c.θ)) ⊔ c.h) = 0
  hAtomEqZero : ∀ q ∈ c.types, ∀ z, D p c.n N (.atom (.t (sig q.1 q.2 z) ackMem (4 * c.θ))) (up _ (c.a q.1 q.2)) = 0
  hAtomEqZero_2 : ∀ v z, D p c.n N (.atom (.t (univToList_2 v z) Finset.univ (2 * c.θ))) (up _ (c.d v)) = 0
  zModIsUnit_2 : ∀ x y : ZMod (p ^ c.n), IsUnit y → IsUnit (x + y) →
    c.primrecGtUnpair2 ≤ D p c.n N (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ c.θ)) (up _ c.k₂)
end FrameElim
/-- 要求存在满足乘方条件的 C。 -/ def SignTypeCond_3 (D : primeSubmod) : Prop :=
  ∃ C : ℝ, ∀ (r₀ : ℕ) (L : ℝ) (hZeroGe signType3 : ℝ≥0), 1 ≤ r₀ → hZeroGe ≤ 3 / 5 → 1 / 2 ≤ signType3 → signType3 ≤ 3 / 5 →
    ∃ (c : FrameElim) (T Λ N₀ P₀ : ℝ), c.r₀ = r₀ ∧ c.hZeroGe = hZeroGe ∧ c.signType3 = signType3 ∧ 0 < c.n ∧ 0 < T ∧ L ≤ Λ ∧ 0 < c.θ ∧ 0 < c.primrecGtUnpair2 ∧
      (∀ e : ℕ, 1 ≤ e → e ≤ r₀ ^ 2 → T * ((e - 1) * Λ - C * e) ≤ c.g e) ∧ 0 ≤ c.γ₁ ∧ c.γ₁ ≤ T * ((hZeroGe + signType3) * Λ + C) ∧ 0 ≤ c.γ₂ ∧ c.γ₂ < c.g₂ ∧
      ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), P₀ ≤ p → N₀ ≤ N → N ^ 3 ≤ p → c.DualDualConeCondFreeRingData D p N
/-- 用存在条件刻画与模整数环有关的性质。 -/ def SubmodForAllDataCond_2 (X : mat7) (D : primeSubmod) : Prop :=
  ∀ (n : ℕ) {V : Type} (𝒲 : List (sm6 (IhCases V) × sm6 (IhCases V))) (η : ℝ), 0 < n → (∀ q ∈ 𝒲, q.1.ForAllA IhCases.SrLam ∧ q.2.ForAllA IhCases.SrLam) → 0 < η →
    ∃ (s : UFRep) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (σ : ℝ)
      (E : mat2 n → MSS → ZMod (p ^ n)) (y : V → Pt (ZMod (p ^ n))), X p W n ζ (σ ^ 2) → LocU (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      let val := fun x : sm6 (DepTight (Pt (ZMod (p ^ n))) n) => x.eval (prodGt2 ζ E σ)
      let primesAux_25 := RLat.rel (val (s.M n)) (val (s.psIdl n))
      v₀ ≤ primesAux_25 ∧ ∀ q ∈ 𝒲,
        |RLat.rel (val ((q.1.map (IhCases.map y)).accCard (s.S n))) (val ((q.2.map (IhCases.map y)).accCard (s.S n))) -
          primesAux_25 * D p n (s.N * σ) (q.1.map (IhCases.map y)) (q.2.map (IhCases.map y))| ≤ η * primesAux_25
/-- 要求 R.FilterExp2 (x l) 等条件。 -/ def IntLog (R : UFTopUnif) (τ : Fin 7 → ℝ≥0) (x : Pt unifOnA) : Prop :=
  ∀ l, R.FilterExp2 (x l) ∧ R.logLeRk2 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l
/-- 以 fun l => (x l i : ZMod m) 定义此量。 -/ def rkBd (i m : ℕ) (x : Pt unifOnA) : Pt (ZMod m) := fun l => (x l i : ZMod m)
/-- 将 𝔏、val 等组织成一组数据。 -/ structure PadicFrobenius (X : mat7) (R : UFTopUnif) (τ : Fin 7 → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : CRL 𝔏]
  val : DepTight (Pt unifOnA) R.n → 𝔏
  Tight : Pt unifOnA → Set 𝔏
  ixA : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, IntLog R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : InrD R.n → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  valuationPrimesMembership : ∀ x : DepTight (Pt unifOnA) R.n, IntLog R τ x.y → x.ElimInr2 → val x ∈ Tight x.y
  hTightMembership_2 : ∀ z, IntLog R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  hTightMembership : ∀ z, IntLog R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  valuationPrimesEq : ∀ y : Pt ℤ, Tight (fun l => (y l : unifOnA)) = Tight 0
  finBd2 : ∀ u g S S', (valSr.fin u).SrLam R → 0 ≤ g → ixA u g S S' ≤ (valSr.fin u).depth R * g * RLat.rel S S'
  addBd25 : ∀ u g S S' S'', (valSr.fin u).SrLam R → 0 ≤ g → ixA u g S S'' ≤ ixA u g S S' + ixA u g S' S''
  valLeAdd2 : ∀ u g z S', (valSr.fin u).SrLam R → 0 ≤ g → IntLog R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z, ixA u g (S₁ ⊔ S₂) S' ≤ ixA u g S₁ S' + ixA u g S₂ S'
  valLeAdd : ∀ u g z S, (valSr.fin u).SrLam R → 0 ≤ g → IntLog R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z, ixA u g S (S₁ ⊓ S₂) ≤ ixA u g S S₁ + ixA u g S S₂
  con : ∀ u g z s β, (valSr.fin u).SrLam R → 0 < (valSr.fin u).depth R → 2 * (valSr.fin u).depth R < τ 6 → 0 ≤ g → IntLog R τ z →
    z 6 = coeffEqSupp u → (∀ b, s b = if InrD.submatId b = 6 then 1 else 0) → ixA u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  finLeSum : ∀ {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) z (ω : Fin 7 → ℝ≥0) (γ : ℝ) S K,
    (∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) → Pairwise (fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f'))) →
    IntLog R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z → K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω β.submatId, 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω β.submatId, γ⟩ ≤ K →
    (∑ f, (valSr.fin (u f)).depth R * g f - γ) * RLat.rel S K ≤ ∑ f, ixA (u f) (g f) S K
  W : ∀ P : Nat.Primes, ResGeo.ResGG P
  ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, mat2 R.n → MSS → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.filterPrimes, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ LocU fun ω α => E p α ω
  facBd : Tendsto σ R.filterPrimes atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.filterPrimes, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : sm6 (DepTight (Pt unifOnA) R.n), x.ForAllA (fun a => IntLog R τ a.y ∧ a.ElimInr2) → x'.ForAllA (fun a => IntLog R τ a.y ∧ a.ElimInr2) →
    Tendsto (fun p : ℕ × Nat.Primes => RLat.rel ((x.map (DepTight.map (rkBd p.1 _))).eval (prodGt2 (ζ p) (E p) (σ p)))
      ((x'.map (DepTight.map (rkBd p.1 _))).eval (prodGt2 (ζ p) (E p) (σ p)))) R.filterPrimes (𝓝 (RLat.rel (x.eval val) (x'.eval val)))
/-- 以 T 定义此量。 -/ private abbrev fieldProjectionType57832 {T : Sort*} (_ : T) := T
/-- 为类型推断提供 fieldProjectionType57832 实例。 -/ instance fieldProjection57832Aux1Part0 : fieldProjectionType57832 @PadicFrobenius.rk := @PadicFrobenius.rk
/-- 要求 (PadicFrobenius X R τ) 的非空性。 -/ def TightCond (X : mat7) : Prop :=
  ∀ (R : UFTopUnif) (τ : Fin 7 → ℝ≥0), 0 < R.n → (∀ l, 0 < τ l ∧ τ l < 2 ∧ ∃ q : ℚ, (τ l : ℝ) = q) → Nonempty (PadicFrobenius X R τ)
end APF.PPM
end
end

section -- P.M61107
namespace APF.PPM
/-- 以 fun _ _ _ _ _ ζ κ => ValMvP ζ κ 定义此量。 -/ def matrixAux_219 : mat7 := fun _ _ _ _ _ ζ κ => ValMvP ζ κ
end APF.PPM
end

section -- P.M66472
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
open RMA APF.ResGeo
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
/-- 用InrD定义 elimInr_62。 -/ private def elimInr_62 (n : ℕ) : InrD n → PPM.WCP.inrE (PPM.WCP.depAux_17 n)
  | none => PPM.WCP.elimInr_5 n
  | some q => PPM.WCP.elimInr_10 q
/-- 求出 (elimInr_62 n β).1 的等价表达式。 -/ private theorem elimInrEqSubmatrixEq (β : InrD n) : (elimInr_62 n β).1 = (β.submatId, β.matDep) := by cases β <;> rfl
/-- 用归纳法证明 (elimInr_62 n) 的双射性。 -/ private theorem bijectiveElimInr (n : ℕ) : Function.Bijective (elimInr_62 n) := by
  constructor
  · intro β β' h
    have h' : (β.submatId, β.matDep) = (β'.submatId, β'.matDep) := by rw [← elimInrEqSubmatrixEq, ← elimInrEqSubmatrixEq, h]
    obtain ⟨hl, hj⟩ := Prod.mk.inj h'
    rcases β with _ | ⟨l, j⟩ <;> rcases β' with _ | ⟨l', j'⟩
    · rfl
    · exact absurd hl.symm (Fin.castSucc_lt_last l').ne
    · exact absurd hl (Fin.castSucc_lt_last l).ne
    · exact congrArg some (Prod.ext (Fin.castSucc_injective _ hl) (Fin.ext hj))
  · rintro ⟨⟨l, j⟩, hj⟩
    induction l using Fin.lastCases with
    | last =>
      have : j = 0 := by simpa [PPM.WCP.depAux_17] using hj
      subst this
      exact ⟨none, rfl⟩
    | cast l =>
      have hl : l.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last l).ne
      exact ⟨some (l, ⟨j, by simpa [PPM.WCP.depAux_17, hl] using hj⟩), rfl⟩
/-- 选取 e 使 (e β).submatId = β.1.1。 -/
theorem isLeftIff (n : ℕ) : ∃ e : PPM.WCP.inrE (PPM.WCP.depAux_17 n) ≃ InrD n, ∀ β, (e β).submatId = β.1.1 ∧ (e β).matDep = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (bijectiveElimInr n)).symm, fun β => ?_⟩
  obtain ⟨β, rfl⟩ := (bijectiveElimInr n).2 β
  rw [Equiv.ofBijective_symm_apply_apply, elimInrEqSubmatrixEq]
  exact ⟨rfl, rfl⟩
/-- 以 (isLeftIff n).choose 定义此量。 -/ def comapMap2 (n : ℕ) : PPM.WCP.inrE (PPM.WCP.depAux_17 n) ≃ InrD n := (isLeftIff n).choose
/-- 证明 (comapMap2 n β).submatId = β.1.1。 -/
theorem eqvAux_18 (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) : (comapMap2 n β).submatId = β.1.1 := ((isLeftIff n).choose_spec β).1
/-- 证明 (comapMap2 n β).matDep = β.1.2。 -/
theorem matrixDepEq_5 (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) : (comapMap2 n β).matDep = β.1.2 := ((isLeftIff n).choose_spec β).2
/-- 以 fun q => E (comapMap2 n q.1, q.2) 定义此量。 -/
def elimInrSubmod (E : mat2 n → MSS → ZMod (p ^ n)) : PPM.WCP.inrE (PPM.WCP.depAux_17 n) × Bool → MSS → ZMod (p ^ n) := fun q => E (comapMap2 n q.1, q.2)
/-- 用comapMap2定义 elimInrMatrix。 -/
private def elimInrMatrix (n : ℕ) : PPM.WCP.inrE (PPM.WCP.depAux_17 n) × Bool ≃ mat2 n := (comapMap2 n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
/-- 证明 LocU fun ω α => E (i α) ω。 -/ private theorem arrowCongrEquivGt {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (i : τ ≃ σ)
    {E : σ → MSS → ZMod (p ^ n)} (h : LocU fun ω α => E α ω) : LocU fun ω α => E (i α) ω := h.comp (uniqueSymmApply (i.symm.arrowCongr (Equiv.refl _)))
omit [Fact p.Prime] in
/-- 证明 LocU fun ω α => elimInrSubmod E α ω。 -/
theorem elimInrFIffGt {E : mat2 n → MSS → ZMod (p ^ n)} (h : LocU fun ω α => E α ω) : LocU fun ω α => elimInrSubmod E α ω := arrowCongrEquivGt (elimInrMatrix n) h
/-- 分情况证明 fIff _ β < n。 -/ theorem fIffLtN (hn : 0 < n) (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) : fIff _ β < n := by
  refine β.2.trans_le ?_
  unfold PPM.WCP.depAux_17
  split_ifs
  exacts [hn, le_rfl]
/-- 选取 β 使 β.1.1 = l。 -/ theorem subLeRexp (hn : 0 < n) (l : Fin 7) : ∃ β : PPM.WCP.inrE (PPM.WCP.depAux_17 n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  unfold PPM.WCP.depAux_17
  split_ifs
  exacts [one_pos, hn]
/-- 证明关于evalEqZero3的断言。 -/ theorem memFilterMemUniv (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) : (evalEqZero3 (PPM.WCP.depAux_17 n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := subLeRexp hn l
  exact ⟨β, Finset.mem_filter.2 ⟨Finset.mem_univ β, hl⟩⟩
/-- 求出 sgEval n T 的等价表达式。 -/ private theorem depE3 (T : Finset (Fin 7)) : sgEval n T = (evalEqZero3 (PPM.WCP.depAux_17 n) T).card :=
  (Finset.card_equiv (comapMap2 n) fun β => by simp [evalEqZero3, eqvAux_18]).symm
section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CRL L] (C : MsSpaceCell Ω L) {F : B → Set Ω}
/-- 用归纳法证明C.cell的归属条件。 -/ private theorem cellEqInf (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.hCellEqTop
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.hCellE _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih, Finset.inf_insert]
/-- 用归纳法证明C.cell的归属条件。 -/ private theorem cellEqSup (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cellEqBot
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.hCell2 _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih, Finset.sup_insert]
variable [Fintype B]
/-- 利用外延性证明S的等价条件。 -/ private theorem cellIff5 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cellEqInf C hF]
  simp
/-- 利用外延性证明C.cell的等价条件。 -/ private theorem cellIff4 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cellEqSup C hF]
  simp
end Finite
section SubgroupCoreConditionCondition
variable (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) (ω : srA (PPM.WCP.inrE (PPM.WCP.depAux_17 n)))
/-- 利用外延性证明左端表达式等于 Pi.single β 1。 -/ private theorem singleEq_101 : (Pi.single (comapMap2 n β) 1 : InrD n → ℝ≥0) ∘ comapMap2 n = Pi.single β 1 := by
  ext β'
  simp [Pi.single_apply]
/-- 化简后得到左端表达式等于 morGt ω β。 -/ private theorem single37 : degNeEval (Pi.single β 1) (Pi.single β 1) ω = morGt ω β := by
  simp [degNeEval, morGt, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]
/-- 化简后得到 degNeEval 0 (Pi.single β 1) ω = (ω β).2。 -/ private theorem single35 : degNeEval 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [degNeEval, Pi.single_apply, apply_ite NNReal.toReal]
/-- 化简后得到 degNeEval 0 1 ω = ∑ β, (ω β).2。 -/ private theorem mvPolyEqSum_4 : degNeEval 0 1 ω = ∑ β, (ω β).2 := by
  simp [degNeEval]
end SubgroupCoreConditionCondition
variable {E : mat2 n → MSS → ZMod (p ^ n)} (d : CardSubMemH ζ κ (fIff (PPM.WCP.depAux_17 n)) (elimInrSubmod E)) (σ : ℝ)
omit [Fact p.Prime] in
/-- 求出 rkE y E ∘ elimInrMatrix n 的等价表达式。 -/ private theorem finrankEqEq_16 (y : Pt (ZMod (p ^ n))) (E : mat2 n → MSS → ZMod (p ^ n)) :
    rkE y E ∘ elimInrMatrix n = smZMod57 (fun β => ((y β.1.1).val : ℤ)) (elimInrSubmod E) := by
  funext ⟨β, b⟩
  cases b
  · simp [elimInrMatrix, rkE, smZMod57, elimInrSubmod, eqvAux_18]
  · rfl
include d in
/-- 求出 prodGt2 ζ E σ x 的等价表达式。 -/ theorem mul166 (x : DepTight (Pt (ZMod (p ^ n))) n) : prodGt2 ζ E σ x =
    d.midMem.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ comapMap2 n) (x.t ∘ comapMap2 n) (x.β * σ) := by
  obtain ⟨κ₁, l, hζ⟩ := d.ex.zeta
  have valE2 : LocU fun ω α => rkE x.y E α ω := by
    have h := arrowCongrEquivGt (elimInrMatrix n).symm (d.smModGt8 fun β => ((x.y β.1.1).val : ℤ))
    simpa only [← finrankEqEq_16, Function.comp_apply, Equiv.apply_symm_apply] using h
  have sub := hζ.sub (rkE x.y E) (elimInrMatrix n).toEmbedding (wt x.s x.t) valE2
    fun q hq => absurd ((elimInrMatrix n).surjective q.1) hq
  have weights : (fun q : (PPM.WCP.inrE (PPM.WCP.depAux_17 n) × Bool) × Fin n => wt x.s x.t (elimInrMatrix n q.1, q.2)) =
      smZMod56 n (fIff _) (x.s ∘ comapMap2 n) (x.t ∘ comapMap2 n) := by
    funext q
    simp [wt, smZMod56, elimInrMatrix, matrixDepEq_5]
  rw [Equiv.coe_toEmbedding, finrankEqEq_16, weights] at sub
  exact congrArg (fun y : W.M.F => y.step (x.β * σ)) sub
/-- 求出 prodGt2 ζ E σ ⟨0, s, t, c⟩ 的等价表达式。 -/ private theorem cell3 (s t : InrD n → ℝ≥0) (c : ℝ) :
    prodGt2 ζ E σ ⟨0, s, t, c⟩ = d.midMem.C.cell {ω | c * σ ≤ degNeEval (s ∘ comapMap2 n) (t ∘ comapMap2 n) ω} := by
  rw [mul166 d, ← d.midMem.one7]
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  rfl
/-- 化简后得到积的比较关系。 -/ private theorem intEqCell (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) (α : ℝ) :
    prodGt2 ζ E σ (UFRep.intE n (comapMap2 n β) α) = d.midMem.C.cell {ω | α * σ ≤ morGt ω β} := by
  simp only [UFRep.intE, cell3 d, singleEq_101, single37]
/-- 化简后得到左端表达式等于 d.midMem.C.cell {ω | 0 ≤ (ω β).2}。 -/ private theorem singleEqCell (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) :
    prodGt2 ζ E σ ⟨0, 0, Pi.single (comapMap2 n β) 1, 0⟩ = d.midMem.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [cell3 d, singleEq_101, Pi.zero_comp, single35, zero_mul]
/-- 证明 {ω : srA _ | a ≤ morGt ω β} 的集合的可测性。 -/
private theorem msSetBd3 (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) (a : ℝ) : MeasurableSet {ω : srA _ | a ≤ morGt ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp msMorGt)
/-- 证明 {ω : srA _ | 0 ≤ (ω β).2} 的集合的可测性。 -/ private theorem msSetBd4 (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) : MeasurableSet {ω : srA _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
variable {σ} {s : UFRep} {P : BindD} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
include hA in
/-- 求出 (s.M n).eval (prodGt2 ζ E σ) 的等价表达式。 -/ theorem dep25 : (s.M n).eval (prodGt2 ζ E σ) = d.midMem.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := cellIff5 d.midMem.C (S := S) fun β => (msSetBd3 (n := n) β P.A).inter (msSetBd4 β)
  simp only [d.midMem.C.hCellE _ _ (msSetBd3 _ _) (msSetBd4 _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  simp only [UFRep.M, sm6.smIffEval2, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const,
    sm6.eval20, sm6.atomE, le_inf_iff, (comapMap2 n).forall_congr_right.symm, intEqCell d, singleEqCell d, hA]
  refine and_iff_right_of_imp fun h => ?_
  rw [← (comapMap2 n).apply_symm_apply none, intEqCell d]
  exact (h _).1
include hA hN hΔ
/-- 求出 (s.psIdl n).eval (prodGt2 ζ E σ) 的等价表达式。 -/ theorem dep24 : (s.psIdl n).eval (prodGt2 ζ E σ) = d.midMem.psIdl P := by
  have hMsSetEqBy : MeasurableSet {ω : srA (PPM.WCP.inrE (PPM.WCP.depAux_17 n)) | ∃ β, P.A + P.Δ ≤ morGt ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => msSetBd3 β _
  have hMsSet3 : MeasurableSet {ω : srA (PPM.WCP.inrE (PPM.WCP.depAux_17 n)) | P.N ≤ ∑ β, (ω β).2} := measurableSet_le measurable_const (by fun_prop)
  have cut : prodGt2 ζ E σ (s.evRange n 1 1) = d.midMem.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [UFRep.evRange, cell3 d, ← mvPolyEqSum_4, one_mul, hN]
    rfl
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [UFRep.psIdl, sm6.eval20, dep25 d hA, MatZeroLocus.psIdl, BindD.sr50, d.midMem.C.hCellE _ _ P.msSetSr (hMsSetEqBy.union hMsSet3),
    d.midMem.C.hCell2 _ _ hMsSetEqBy hMsSet3]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (cellIff4 d.midMem.C fun β => msSetBd3 (n := n) β (P.A + P.Δ)).symm)
  simp only [sm6.smIffEval, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, sm6.atomE,
    (comapMap2 n).forall_congr_right.symm, intEqCell d, cut, scale]
/-- 求出 (s.S n (.t z T θ)).eval (prodGt2 ζ E σ) 的等价表达式。 -/
theorem depE7 (z : Pt (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) : (s.S n (.t z T θ)).eval (prodGt2 ζ E σ) =
    d.midMem.M P ⊓ d.midMem.Y (fun β => ((z β.1.1).val : ℤ)) (eval3 (evalEqZero3 _ T)) 0
      ((evalEqZero3 (PPM.WCP.depAux_17 n) T).card * P.A - θ * P.N) ⊔ d.midMem.psIdl P := by
  have weight : (fun β : InrD n => if β.submatId ∈ T then (1 : ℝ≥0) else 0) ∘ comapMap2 n = eval3 (evalEqZero3 _ T) := by
    funext β
    simp [eval3, evalEqZero3, eqvAux_18]
  have scale : (sgEval n T * s.A - θ * s.N) * σ = (evalEqZero3 (PPM.WCP.depAux_17 n) T).card * P.A - θ * P.N := by
    rw [depE3, hA, hN]; ring
  simp only [UFRep.S, sm6.eval23, sm6.eval20, sm6.atomE, dep25 d hA, dep24 d hA hN hΔ, mul166 d, UFRep.opTgt, weight, scale, Pi.zero_comp]
/-- 求出 (s.S n (.c ω γ)).eval (prodGt2 ζ E σ) 的等价表达式。 -/ theorem valMap (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (prodGt2 ζ E σ) =
    d.midMem.M P ⊓ d.midMem.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.midMem.psIdl P := by
  have weight : (fun β : InrD n => ω β.submatId) ∘ comapMap2 n = fun β => ω β.1.1 := funext fun β => congrArg ω (eqvAux_18 β)
  simp only [UFRep.S, sm6.eval23, sm6.eval20, sm6.atomE, dep25 d hA, dep24 d hA hN hΔ, UFRep.evRange, cell3 d, d.midMem.one7, weight, Pi.zero_comp, hN, mul_assoc]
end APF.PPM.WittGeo
end
end

section -- P.M01690
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
variable {p K m} {r : ℕ} {l T T' s s' δ δ' : ℝ} {P P' : psIdl K (depA 2 (m + 1))}
omit [Fact p.Prime] in
/-- 证明支撑的等价条件。 -/ private theorem smIffSupp {Q : psIdl K (depA 3 (m + 1))} :
    Q ∈ sm101 p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := Iff.rfl
omit [Fact p.Prime] in
/-- 逐步推得 Q ∈ sm101 p K m s'。 -/ private theorem qMemSm {Q : psIdl K (depA 3 (m + 1))} (h : Q ∈ sm101 p K m s) (hs : s' ≤ s) :
    Q ∈ sm101 p K m s' := smIffSupp.2 fun a ha => hs.trans (smIffSupp.1 h a ha)
omit [Fact p.Prime] in
/-- 逐步推得 Q ∈ sm101 p K m s。 -/ private theorem qMemSubmod_3 (Q : psIdl K (depA 3 (m + 1))) (hs : s ≤ 0) : Q ∈ sm101 p K m s :=
  smIffSupp.2 fun _ _ => hs.trans (by positivity)
omit [Fact p.Prime] in
/-- 改写后证明 Q * R ∈ sm101 p K m (s + s')。 -/ private theorem mulMemSubmod_9 {Q R : psIdl K (depA 3 (m + 1))} (h : Q ∈ sm101 p K m s) (h' : R ∈ sm101 p K m s') :
    Q * R ∈ sm101 p K m (s + s') := by
  refine smIffSupp.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := suppEqAdd ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (smIffSupp.1 h b hb) (smIffSupp.1 h' c hc)
omit [Fact p.Prime] in
/-- 逐步推得 Q ∈ smDep p dep K ω γ'。 -/ private theorem depBound {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : psIdl K dep}
    (h : Q ∈ smDep p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ smDep p dep K ω γ' := depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hγ
omit [Fact p.Prime] in
/-- 化简后得到 (1 : psIdl K dep) ∈ smDep p dep K ω 0。 -/
private theorem depMembership_2 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  simpa using powDep (p := p) (ω := ω) (γ := 0) (Q := (0 : psIdl K dep)) (zero_mem _) 0
/-- 证明 idlEqP p 1 a 非负。 -/ private theorem valNonneg32 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) : 0 ≤ idlEqP p 1 a :=
  degNonneg (fun _ => zero_le_one) a
/-- 用线性估计证明 P ∈ sm122 p K m v e g'。 -/ private theorem pMemSubmod_8 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ sm122 p K m v e g) (hg : g' ≤ g) :
    P ∈ sm122 p K m v e g' := smIffSig.2 fun I => qMemSm (smIffSig.1 h I) (by linarith)
/-- 用线性估计证明 P ∈ sm122 p K m v e 0。 -/ private theorem pMemSubmod_6 (v : Fin 3) (e : ℕ) (P : psIdl K (depA 2 (m + 1))) : P ∈ sm122 p K m v e 0 := by
  refine smIffSig.2 fun I => qMemSubmod_3 _ ?_
  have : 0 ≤ ((e : ℝ) + m + 1) * idlEqP p 1 I := mul_nonneg (by positivity) (valNonneg32 I)
  linarith
/-- 改写后证明 P * P' ∈ sm122 p K m v e (g + g')。 -/
theorem mulMemSubmod_18 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ sm122 p K m v e g) (h' : P' ∈ sm122 p K m v e g') : P * P' ∈ sm122 p K m v e (g + g') := by
  refine smIffSig.2 fun I => ?_
  rw [mulEqHasAntidiagonal, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  have hI : idlEqP p 1 I = idlEqP p 1 q.1 + idlEqP p 1 q.2 := by
    rw [← mLeAdd, Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  rw [map_mul]
  refine qMemSm (mulMemSubmod_9 (smIffSig.1 h q.1) (smIffSig.1 h' q.2)) (le_of_eq ?_)
  rw [hI]; ring
/-- 改写后证明左端元素属于 sm14 p K m r l 0 s。 -/ theorem addMemSubmod_7 : (1 : psIdl K (depA 2 (m + 1))) ∈ sm14 p K m r l 0 s := by
  refine pMemSm.2 ⟨fun i => ?_, fun v e _ _ => ?_⟩
  · rw [zero_mul]; exact depMembership_2
  · rw [zero_mul]; exact pMemSubmod_6 v e 1
/-- 改写后证明 P * P' ∈ sm14 p K m r l (T + T') s。 -/
theorem mulMemSubmod_24 (h : P ∈ sm14 p K m r l T s) (h' : P' ∈ sm14 p K m r l T' s) : P * P' ∈ sm14 p K m r l (T + T') s := by
  obtain ⟨hd, hvAux⟩ := pMemSm.1 h
  obtain ⟨hd', hv'⟩ := pMemSm.1 h'
  refine pMemSm.2 ⟨fun i => ?_, fun v e he torsionPoints_2 => ?_⟩
  · rw [add_mul]; exact mulDep (hd i) (hd' i)
  · rw [add_mul]; exact mulMemSubmod_18 (hvAux v e he torsionPoints_2) (hv' v e he torsionPoints_2)
/-- 分情况证明 D p K I P ∈ sm14 p K m r l T (s + 1)。 -/
theorem submodMembership_23 (h : P ∈ sm14 p K m r l T s) {I : ProjH (depA 2 (m + 1))} (hI : 2 * (m + 1) * idlEqP p 1 I ≤ T) :
    D p K I P ∈ sm14 p K m r l T (s + 1) := by
  obtain ⟨hd, hvAux⟩ := pMemSm.1 h
  have hI0 : 0 ≤ idlEqP p 1 I := valNonneg32 I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  refine pMemSm.2 ⟨fun i => depBound (depMem I (hd i)) ?_, fun v e he torsionPoints_2 => pMemSubmod_8 (smMem31 (hvAux v e he torsionPoints_2) I) ?_⟩
  · have : 0 ≤ idlEqP p (valLtOne2 {i}) I := degNonneg (fun l => by unfold valLtOne2; split_ifs <;> norm_num) I
    linarith
  · have heAux : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2     * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) *     idlEqP p 1 I ≤ 2 * (m + 1) * e * idlEqP p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * idlEqP p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    linarith
/-- 给出 sm14 p K m r l T' s 的上界。 -/ theorem submodBound_33 (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    sm14 p K m r l T' s ≤ sm14 p K m r l T (s + 1) := by
  intro P h
  obtain ⟨hdegAux, hvAux⟩ := pMemSm.1 h
  refine pMemSm.2 ⟨fun i => depBound (hdegAux i) ?_, fun v e he torsionPoints_2 => pMemSubmod_8 (hvAux v e he torsionPoints_2) ?_⟩
  · have : T' * (l + s) ≤ T * (l + s) := mul_le_mul_of_nonneg_right hT (by linarith)
    linarith
  · have heAux : (1 : ℝ) ≤ e := by exact_mod_cast he
    have h1 : (T - T') * l * (e -     1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right hd (by linarith)
    have h2 : 0 ≤ (T - T') * s * e    := mul_nonneg (mul_nonneg (by linarith) hs) (by linarith)
    linarith
/-- 给出 sm14 p K m r l T s 的上界。 -/ theorem submodLeAdd : sm14 p K m r l T s ≤ smDep p _ K 1 (2 * (T * (l + s))) := by
  intro P h
  obtain ⟨hd, -⟩ := pMemSm.1 h
  refine depIffSupp.2 fun a ha => ?_
  have hsum : idlEqP p 1 a = idlEqP p (valLtOne2 {0}) a + idlEqP p (valLtOne2 {1}) a := by
    simp [depE, valLtOne2, Fin.sum_univ_two]
  have h0 := depIffSupp.1 (hd 0) a ha
  have h1 := depIffSupp.1 (hd 1) a ha
  linarith
variable (p m) in
/-- 根据条件分段定义 depAux_41。 -/ private def depAux_41 (v : inrE (depA 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2
omit [Fact p.Prime] in
/-- 分情况证明和的等式。 -/ private theorem univGt (σ : ℤ) (t : Fin 3) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) (if t = 1 then 0 else σ) m (aevalId p (depA 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < depA 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : inrE (depA 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (aevalId p (depA 3 (m + 1)) K t).coeff j = X w := by
    rw [aevalId, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * depAux_41 p m w := by
    by_cases ht : t = 1 <;> simp [depAux_41, w, ht]
  rw [hc, hw]
  exact WVD.mvPMem2 (R := K) (fun v => σ * depAux_41 p m v) w
/-- 改写后证明积的等式。 -/ private theorem univSig (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) σ m (sigA p K m v e i) := by
  have h0 := univGt (p := p) (K := K) (m := m) σ 0
  have h1 := univGt (p := p) (K := K) (m := m) σ 1
  have h2 := univGt (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hl := ((h1.pow e).mul h2).ofeqA (δ := σ) (by ring)
  have hsub := hl.add h0.exAlgClos
  rw [← sub_eq_add_neg] at hsub
  fin_cases v <;> fin_cases i
  exacts [hl, h0, h0, hl, hsub, h0]
/-- 求出 Finsupp.weight (depAux_41 p m) b 的等价表达式。 -/ private theorem finsuppEqSum_12 {v : Fin 3} {e : ℕ} {a : ProjH (depA 2 (m + 1))} {c : K}
    {b : ProjH (depA 3 (m + 1))} (hb : b ∈ (ev K _ (sigA p K m v e) (monomial a c)).support) : Finsupp.weight (depAux_41 p m) b = ∑ i, (domDeg p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (depAux_41 p m) b ≤ σ * ∑ i, (domDeg p a i : ℤ) := by
    intro σ
    have htRank : ev K _ (sigA p K m v e) (monomial a c) ∈ (WVD.mvP14 K fun v => σ * depAux_41 p m v).F (σ * ∑ i, (domDeg p a i : ℤ)) := by
      refine depMem7 (K := K) (dep := depA 2 (m + 1)) (WVD.mvP14 K fun v => σ * depAux_41 p m v) (WVD.monotoneMvP _)
        (fun c => ?_) (z := sigA p K m v e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WVD.mvPMem _ c
      · exact univSig σ v e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WVD.mvPIffSupp.1 htRank b hb
    have hσ : Finsupp.weight (fun v => σ * depAux_41 p m v) b = σ * Finsupp.weight (depAux_41 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith
/-- 构造满足乘方条件的 a。 -/ private theorem finsuppEq_32 {v : Fin 3} {e : ℕ} {I : ProjH (depA 2 (m + 1))} {b : ProjH (depA 3 (m + 1))}
    (hb : b ∈ (ev K _ (sigA p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, idlEqP p 1 a = (Finsupp.weight (depAux_41 p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + idlEqP p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, htwAux⟩ := add12 ha'
  refine ⟨a, ha, ?_⟩
  rw [finsuppEqSum_12 hb']
  simp only [depE, htwAux, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring
/-- 改写后证明 P ∈ sm122 p K m v e g。 -/ private theorem pMemSubmod_5 {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ sm122 p K m v e g)
    (hP : ∀ a ∈ P.support, idlEqP p 1 a = γ) (hP' : ∀ a ∈ P'.support, idlEqP p 1 a ≠ γ) : P ∈ sm122 p K m v e g := by
  refine smIffSig.2 fun I => smIffSupp.2 fun b hb => smIffSupp.1 (smIffSig.1 h I) b ?_
  have hb' : b ∉ (ev K _ (sigA p K m v e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := finsuppEq_32 hb
    obtain ⟨a', ha', hd'⟩ := finsuppEq_32 hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb
/-- 改写后证明与P₁有关的存在性结论。 -/ theorem submodDistinct (h : P ∈ sm14 p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ sm14 p K m r l T s ∧ P₁ ∈ smDep2 p _ K 1 γ := by
  classical
  obtain ⟨hd, hvAux⟩ := pMemSm.1 h
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * natBd p v) (idlEqP p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if idlEqP p 1 a = idlEqP p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, idlEqP p 1 a = idlEqP p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have hrestA : ∀ a ∈ (P - P₁).support, idlEqP p 1 a ≠ idlEqP p 1 a₀ := fun a ha hdegAux => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hdegAux, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, idlEqP p 1 a₀, fun hz => ?_, pMemSm.2 ⟨fun i => ?_, fun v e he torsionPoints_2 => ?_⟩, depIffSupp2.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  · exact depIffSupp.2 fun a ha => depIffSupp.1 (hd i) a (hsupp a ha).2
  · refine pMemSubmod_5 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hrestA
    rw [add_sub_cancel]
    exact hvAux v e he torsionPoints_2
/-- 改写后证明左端元素属于 sm123 p K m r l (T + T') s (δ + δ')。 -/ theorem mulMemSubmod_25 (h : P ∈ sm123 p K m r l T s δ) (h' : P' ∈ sm123 p K m r l T' s δ') :
    P * P' ∈ sm123 p K m r l (T + T') s (δ + δ') := by
  have hmul : sm123 p K m r l T s δ * sm123 p K m r l T' s δ' ≤ sm123 p K m r l (T + T') s (δ + δ') := by
    rw [sm123, sm123, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨Q, hQ, A, hA, rfl⟩, _, ⟨Q', hQ', A', hA', rfl⟩, rfl⟩
    exact ⟨Q * Q', mulMemSubmod_24 hQ hQ', A * A', mulDep hA hA', by ring⟩
  exact hmul (Submodule.mul_mem_mul h h')
/-- 用归纳法证明 P ^ k ∈ sm123 p K m r l (k * T) s (k * δ)。 -/
theorem powMemSubmod_8 (h : P ∈ sm123 p K m r l T s δ) (k : ℕ) : P ^ k ∈ sm123 p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, addMemSubmod_7, 1, depMembership_2, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact mulMemSubmod_25 ih h
/-- 给出 sm123 p K m r l T s δ 的上界。 -/ theorem submodBound_40 (h : sm14 p K m r l T s ≤ sm14 p K m r l T' s') (hδ : δ ≤ δ') :
    sm123 p K m r l T s δ ≤ sm123 p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨Q, hQ, A, hA, rfl⟩
  exact ⟨Q, h hQ, A, depBound hA hδ, rfl⟩
end APF.PPM.WCP
end
end

section -- P.M34780
noncomputable section
namespace APF.PPM.WCP.XNeZeroWt
open MvPolynomial
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}
variable (K m) in
/-- 根据条件分段定义 totalDegreeEqAeval_2。 -/ def totalDegreeEqAeval_2 : psIdl K (depA 3 (m + 1)) →ₐ[K] (psIdl K (depA 3 (m + 1)))[X] :=
  aeval fun v => if v = succPos m then Polynomial.X else Polynomial.C (X v)
/-- 用归纳法证明总次数的等式。 -/ theorem evalEqQ (Q : psIdl K (depA 3 (m + 1))) : (totalDegreeEqAeval_2 K m Q).eval (X (succPos m)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [totalDegreeEqAeval_2]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, totalDegreeEqAeval_2, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]
/-- 用反证法证明 M ≤ a (succPos m)。 -/ theorem mLeSuccPos_2 {Q : psIdl K (depA 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ totalDegreeEqAeval_2 K m Q)
    {a : ProjH (depA 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (succPos m) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (succPos m) ^ M * R.eval (X (succPos m)) := by
    rw [← evalEqQ Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (succPos m) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle
variable (K m) in
/-- 用和定义 BindD。 -/ abbrev BindD : Type := FractionRing (psIdl K (depA 3 (m + 1)))
variable (K m) in
/-- 用多项式定义 polynomialMapAlgHom。 -/ def polynomialMapAlgHom : psIdl K (depA 3 (m + 1)) →ₐ[K] (BindD K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (psIdl K (depA 3 (m + 1))) (BindD K m))).comp (totalDegreeEqAeval_2 K m)
/-- 求出 polynomialMapAlgHom K m Q 的等价表达式。 -/
theorem algebraMapEq_224 (Q : psIdl K (depA 3 (m + 1))) : polynomialMapAlgHom K m Q = (totalDegreeEqAeval_2 K m Q).map (algebraMap _ (BindD K m)) := rfl
/-- 改写后证明 M ≤ a (succPos m)。 -/ theorem mLeSuccPos {Q : psIdl K (depA 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ polynomialMapAlgHom K m Q)
    {a : ProjH (depA 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (succPos m) := by
  refine mLeSuccPos_2 ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (BindD K m)) (IsFractionRing.injective _ _) (Polynomial.monic_X_pow M), Polynomial.map_pow, Polynomial.map_X]
  exact h
/-- 改写后证明左端表达式等于 φ (X ⟨(l, 0), Nat.succ_pos m⟩)。 -/ theorem aevalEqEqSuccPos_3 {S : Type} [CommRing S] (φ : psIdl K (depA 3 (m + 1)) →+* S) (l : Fin 3) :
    (Pt.map φ (aevalId p (depA 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  rw [Pt.map, WittVector.map_coeff, aevalId, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]
/-- 求出 polynomialMapAlgHom K m (X (succPos m)) 的等价表达式。 -/ theorem succPosEqPoly : polynomialMapAlgHom K m (X (succPos m)) = Polynomial.X := by
  rw [algebraMapEq_224, totalDegreeEqAeval_2, aeval_X, ite_eq_left rfl, Polynomial.map_X]
/-- 改写后证明 (polynomialMapAlgHom K m (X v)).eval 0 非零。 -/
theorem evalNeZero_16 {v : inrE (depA 3 (m + 1))} (hvAux : v ≠ succPos m) : (polynomialMapAlgHom K m (X v)).eval 0 ≠ 0 := by
  rw [algebraMapEq_224, totalDegreeEqAeval_2, aeval_X, ite_eq_right hvAux, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)
/-- 以 a (succPos m) 为上界。 -/ theorem addLeSuccPos [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : psIdl K (depA 2 (m + 1))}
    (hP : WVD.elim2 (mat227 (WittVector p K)) m μ₁ μ₂ T (rename (fun v : inrE (depA 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : ProjH (depA 2 (m + 1))) {a : ProjH (depA 3 (m + 1))}
    (ha : a ∈ (ev K _ (sigA p K m v e) (D p K I Q)).support) : μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (succPos m) := by
  have : Infinite (BindD K m) := Infinite.of_injective _ (algebraMap K (BindD K m)).injective
  refine mLeSuccPos ?_ ha
  have hNeA : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : inrE (depA 3 (m + 1))) ≠ succPos m :=
    fun l hl h => hl (congrArg (fun w : inrE (depA 3 (m + 1)) => w.1.1) h)
  rw [sfE, sigEqAct]
  refine polynomialDvdArithAction hP v (matEqOne39 _ v) he ?_ ?_ ?_ I
  · rw [aevalEqEqSuccPos_3]; exact succPosEqPoly
  · rw [aevalEqEqSuccPos_3]; exact evalNeZero_16 (hNeA 2 (by decide))
  · rw [aevalEqEqSuccPos_3]; exact evalNeZero_16 (hNeA 0 (by decide))
/-- 求出 idlEqP p (valLtOne2 {i}) a 的等价表达式。 -/ theorem finsuppEq_14 {d : ℕ} (i : Fin d) (a : ProjH (depA d (m + 1))) :
    idlEqP p (valLtOne2 {i}) a = (Finsupp.weight (WVD.wittVector_8 p i) (a.mapDomain fun v : inrE (depA d (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [idlEqP, natBd, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v.1.1 = i
  · simp only [valLtOne2, WVD.wittVector_8, h, Finset.mem_singleton, ite_true, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, pow_succ]
    field_simp
  · simp [valLtOne2, WVD.wittVector_8, h]
end APF.PPM.WCP.XNeZeroWt
end
end

section -- P.M16865
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
/-- 逐步推得与和有关的存在性结论。 -/ theorem existsPrimeCharP : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r T : ℕ), r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ sm14 p K m r l T s₀ := by
  obtain ⟨c, hc⟩ := WVD.existsPrimeCharP 2 3
  refine ⟨c + 2, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ K _ _ _ r T hr hT => ?_⟩
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (XNeZeroWt.mat227 (WittVector p K))
  obtain ⟨Q, rfl⟩ := XNeZeroWt.elimInrIffLab hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hT0Aux : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), pMemSm.2 ⟨fun i => depIffSupp.2 fun a ha => ?_, ?_⟩⟩
  ·
    have hupAux := hP.up 0 i
    rw [show XNeZeroWt.mat227 (WittVector p K) 0 = 1 from rfl, WVD.arEqEval, WVD.depEqQ] at hupAux
    have hinj : Function.Injective fun v : inrE (depA 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hupAux _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [XNeZeroWt.finsuppEq_14, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  ·
    intro v e he torsionPoints_2
    refine smIffSig.2 fun I a ha => ?_
    have h := XNeZeroWt.addLeSuccPos hP v (Nat.not_dvd_of_pos_of_lt he (torsionPoints_2.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) := mul_nonneg hT0Aux (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [XNeZeroWt.sum14, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith
end APF.PPM.WCP
end
end

section -- P.M52671
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {L L' : Type} [CRL L] [CRL L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type} {s : α → L} {b : α → L'}
/-- 选取 a 使 q a。 -/ private theorem submodForAllData {q : α → Prop} {x : sm6 α} (hx : x.ForAllA q) : ∃ a, q a := by
  induction x with
  | atom a => exact ⟨a, hx⟩
  | sup x y ih _ => exact ih hx.1
  | inf x y ih _ => exact ih hx.1
/-- 给出 RLat.rkDist (a ⊔ b) (a' ⊔ b') 的上界。 -/
private theorem addBound_200 (a a' b b' : L) : RLat.rkDist (a ⊔ b) (a' ⊔ b') ≤ RLat.rkDist a a' + RLat.rkDist b b' := by
  have h := RLat.relLeAddLe2 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [RLat.relBd4 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), RLat.relLeAddLe2 a a' b]
/-- 给出 RLat.rkDist (a ⊓ b) (a' ⊓ b') 的上界。 -/
private theorem addBound_156 (a a' b b' : L) : RLat.rkDist (a ⊓ b) (a' ⊓ b') ≤ RLat.rkDist a a' + RLat.rkDist b b' := by
  have h := RLat.relLeAddLe b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [RLat.relBd4 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), RLat.relLeAddLe a a' b]
/-- 给出 |RLat.rel a b - RLat.rel a' b'| 的上界。 -/ private theorem relLeAdd2 (a a' b b' : L) :
    |RLat.rel a b - RLat.rel a' b'| ≤ RLat.rkDist a a' + RLat.rkDist b b' := by
  rw [RLat.rel2, RLat.rel2, abs_le]
  constructor <;> linarith [RLat.relBd2 a a' b, RLat.relBd2 a' b' b, RLat.relBd2 a' a b',
    RLat.relBd2 a b b', RLat.relNonneg a a', RLat.relNonneg a' a, RLat.relNonneg b b', RLat.relNonneg b' b]
/-- 给出 RLat.rkDist (f (S ⊔ S')) (f S ⊔ f S') 的上界。 -/ private theorem mulBoundAux_213 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L} (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) : RLat.rkDist (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  have hO : O ≤ S ⊔ S' := h.1.trans le_sup_left
  have mono : ∀ T, T ≤ S ⊔ S' → f T ≤ f (S ⊔ S') := fun T hT => by
    rw [← inf_eq_left, ← inf T _ hO, inf_eq_left.2 hT]
  have e₁ := abs_le.1 (len _ hO (sup_le h.2 h'.2))
  have e₂ := abs_le.1 (len _ (le_inf h.1 h'.1) (inf_le_left.trans h.2))
  have e₃ := abs_le.1 (len _ h.1 h.2)
  have e₄ := abs_le.1 (len _ h'.1 h'.2)
  rw [inf S S' h'.1] at e₂
  rw [RLat.supInfCommEq, RLat.subE3 (sup_le (mono S le_sup_left) (mono S' le_sup_right))]
  linarith [RLat.val_sup_add_val_inf S S', RLat.val_sup_add_val_inf (f S) (f S')]
/-- 用归纳法证明积的比较关系。 -/ theorem evalLeMul_4 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : sm6 α}
    (hx : x.ForAllA fun a => (O ≤ s a ∧ s a ≤ M) ∧ RLat.rkDist (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧ RLat.rkDist (f (x.eval s)) (x.eval b) ≤ (5 * saMvP2 x - 4) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := submodForAllData hx
    exact (RLat.valNonneg8 ..).trans ha
  induction x with
  | atom a => exact ⟨hx.1, hx.2.trans_eq (by simp only [saMvP2]; push_cast; ring)⟩
  | sup x y ih ih' =>
    obtain ⟨valuationBound, derivationRatFunc_2⟩ := ih hx.1
    obtain ⟨my, valueEqZero_14⟩ := ih' hx.2
    refine ⟨⟨valuationBound.1.trans le_sup_left, sup_le valuationBound.2 my.2⟩, ?_⟩
    have h₁ := mulBoundAux_213 inf len valuationBound my
    have h₂ := addBound_200 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have h₃ := RLat.relBd4 (f (x.eval s ⊔ y.eval s)) (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)
    simp only [sm6.eval, saMvP2]
    push_cast
    linarith
  | inf x y ih ih' =>
    obtain ⟨valuationBound, derivationRatFunc_2⟩ := ih hx.1
    obtain ⟨my, valueEqZero_14⟩ := ih' hx.2
    refine ⟨⟨le_inf valuationBound.1 my.1, inf_le_left.trans valuationBound.2⟩, ?_⟩
    have h₂ := addBound_156 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    simp only [sm6.eval, saMvP2, inf _ _ my.1]
    push_cast
    linarith
/-- 以 5 * (saMvP2 x + saMvP2 y) * e 为上界。 -/ theorem relEval (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : sm6 α}
    (hx : x.ForAllA fun a => (O ≤ s a ∧ s a ≤ M) ∧ RLat.rkDist (f (s a)) (b a) ≤ e)
    (hy : y.ForAllA fun a => (O ≤ s a ∧ s a ≤ M) ∧ RLat.rkDist (f (s a)) (b a) ≤ e) :
    |RLat.rel (x.eval s) (y.eval s) - RLat.rel (x.eval b) (y.eval b)| ≤ 5 * (saMvP2 x + saMvP2 y) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := submodForAllData hx
    exact (RLat.valNonneg8 ..).trans ha
  obtain ⟨valuationBound, derivationRatFunc_2⟩ := evalLeMul_4 inf len hx
  obtain ⟨my, valueEqZero_14⟩ := evalLeMul_4 inf len hy
  have e₁ := abs_le.1 (len _ valuationBound.1 valuationBound.2)
  have e₂ := abs_le.1 (len _ (le_inf valuationBound.1 my.1) (inf_le_left.trans valuationBound.2))
  have e₃ := abs_le.1 (relLeAdd2 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  rw [inf _ _ my.1] at e₂
  simp only [RLat.rel] at e₃ ⊢
  rw [abs_le]
  constructor <;> linarith
end APF.PPM.WittGeo
end
end

section -- P.M71008
noncomputable section
namespace APF.PPM
/-- 给出 evalNeZero_5 的逐点定义。 -/ def evalNeZero_5 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {n : ℕ} (z : Pt (ZMod (p ^ n))) : WCP.Pt p (Fin 7) K :=
  WCP.wittVec2 p K fun l => ((z l).val : ℤ)
/-- 用IhCases定义 submodSubfield_11。 -/ def submodSubfield_11 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (N : ℝ) :
    IhCases (Pt (ZMod (p ^ n))) → Submodule K (WCP.DualCarrier p (WCP.depAux_17 n) K N)
  | .t z T θ => WCP.natEqPoly p (WCP.depAux_17 n) K N (WCP.smDep4 (WCP.depAux_17 n) K (evalNeZero_5 p K z) (WCP.valLtOne2 T) (θ * N))
  | .c ω γ => WCP.natEqPoly p (WCP.depAux_17 n) K N (WCP.smDep6 p (WCP.depAux_17 n) K (fun l => (ω l : ℝ)) (γ * N))
/-- 用维数定义 relativeFinrank。 -/ def relativeFinrank {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ :=
  (Module.finrank K ↥(A ⊔ B) : ℝ) - Module.finrank K B
/-- 给出 primeSubmod_2 的逐点定义。 -/ def primeSubmod_2 : primeSubmod := fun p _ n N x y =>
  relativeFinrank (x.eval (submodSubfield_11 p (ResGeo.PFC p) n N)) (y.eval (submodSubfield_11 p (ResGeo.PFC p) n N)) /
    Module.finrank (ResGeo.PFC p) (WCP.DualCarrier p (WCP.depAux_17 n) (ResGeo.PFC p) N)
end APF.PPM
end
end

section -- P.M61225
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 用存在条件刻画与商有关的性质。 -/ def SrCan.Pair (S : SrCan dep) (Z : S.Ω.Sub Unit) (b : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) : Prop :=
  (∃ z T θ, (evalEqZero3 dep T).Nonempty ∧ Z = S.subAux_73 z T θ ∧ b = S.submodDep_11 z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : WCP.inrE dep, 1 / 2 ≤ ω β.1.1) ∧ Z = S.subAux_74 ω γ ∧ b = S.submodDep_12 ω γ
/-- 用归纳法证明 (x.eval fun a => g (b a)) = g (x.eval b)。 -/
private theorem evalEq_200 {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'} (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b)
    (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L) (x : sm6 α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [sm6.eval, ih, ih', sup]
  | inf x y ih ih' => simp only [sm6.eval, ih, ih', inf]
namespace SrCan
variable (S : SrCan dep) (t : WCP.inrE dep → ℕ) (b b' : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))
/-- 求出 S.subDep t (b ⊔ b') 的等价表达式。 -/ private theorem subDepEq_6 : S.subDep t (b ⊔ b') = S.subDep t b ⊔ S.subDep t b' := by
  rw [subDep, Submodule.map_sup, singleEqEq_5, subDep, subDep]
/-- 求出 S.subDep t (b ⊓ b') 的等价表达式。 -/ private theorem subDepEq_7 : S.subDep t (b ⊓ b') = S.subDep t b ⊓ S.subDep t b' := by
  rw [subDep, Submodule.map_inf _ S.h.bas.equivFun.injective, singleEqEq_3, subDep, subDep]
/-- 求出 rank (S.subDep t b) 的等价表达式。 -/ private theorem finrankEq_7 : rank (S.subDep t b) = Module.finrank (midCl S.p) b * rank (S.oneLeVal t) := by
  rw [subDep, singleEqRk, LinearEquiv.finrank_map_eq]
/-- 证明左端表达式等于 Fintype.card (toLexA S.p dep S.P.N)。 -/ private theorem rkEqDep2 :
    Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N) = Fintype.card (toLexA S.p dep S.P.N) := Module.finrank_eq_card_basis S.h.bas
/-- 化简后得到 Fintype.card (toLexA S.p dep S.P.N) 为正。 -/ private theorem cardPos : 0 < Fintype.card (toLexA S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [WCP.finsuppWt] using S.valPos7⟩⟩
/-- 用线性估计证明 0 ≤ relativeFinrank b b' 等条件。 -/
private theorem cardNonneg_6 : 0 ≤ relativeFinrank b b' ∧ relativeFinrank b b' ≤ Fintype.card (toLexA S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (midCl S.p) b' : ℝ) ≤ Module.finrank (midCl S.p) ↥(b ⊔ b') := Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (midCl S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (toLexA S.p dep S.P.N) := Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq S.rkEqDep2)
  rw [relativeFinrank]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (midCl S.p) b')]
/-- 以 e 为上界。 -/ private theorem analyticAtFinrank {e : ℝ} (total : |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ e) :
    |relativeFinrank b b' * rank (S.oneLeVal t) -
      S.X.analyticAtA S.P * (relativeFinrank b b' / Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (toLexA S.p dep S.P.N) := Nat.cast_pos.2 S.cardPos
  obtain ⟨low, high⟩ := S.cardNonneg_6 b b'
  have factor : relativeFinrank b b' * rank (S.oneLeVal t) - S.X.analyticAtA S.P * (relativeFinrank b b' / Fintype.card (toLexA S.p dep S.P.N)) =
      relativeFinrank b b' / Fintype.card (toLexA S.p dep S.P.N) * (Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P) := by
    field_simp
  rw [S.rkEqDep2, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
end SrCan
/-- 改写后证明秩的等式。 -/ theorem SrCan.relEqEval (S : SrCan dep) (t : WCP.inrE dep → ℕ) {α : Type}
    (b : α → Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) (x y : sm6 α) :
    RLat.rel (x.eval fun a => S.subDep t (b a)) (y.eval fun a => S.subDep t (b a)) = relativeFinrank (x.eval b) (y.eval b) * rank (S.oneLeVal t) := by
  rw [evalEq_200 (S.subDepEq_6 t) (S.subDepEq_7 t), evalEq_200 (S.subDepEq_6 t) (S.subDepEq_7 t), RLat.relEqSub2, ← S.subDepEq_6,
    subCardEq, subCardEq, S.finrankEq_7, S.finrankEq_7, relativeFinrank, sub_mul]
/-- 逐步推得 DepCond_6 dep fun S C => Q S C 等条件。 -/ private theorem DepCond_6.depGt {Q Q' : SrCan dep → ℝ → Prop} (h : DepCond_6 dep Q) (h' : DepCond_6 dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') : DepCond_6 dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := h
  obtain ⟨C', hDep_13, -, hε', h'⟩ := h'
  exact ⟨max C C', min ε₀ hDep_13, le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left ..) (h S (hS.trans (min_le_left ..))), mono' S _ _ (le_max_right ..) (h' S (hS.trans (min_le_right ..)))⟩⟩
/-- 给出 C * S.P.ε * S.X.analyticAtA S.P 的上界。 -/ private theorem SrCan.analyticAtBound (S : SrCan dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.analyticAtA S.P ≤ C' * S.P.ε * S.X.analyticAtA S.P := by
  gcongr
  exacts [S.analyticAtPos.le, S.ok.ε_pos.le]
/-- 逐步推得积的比较关系。 -/ private theorem subDepLeMax (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.psIdl S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧ RLat.rkDist (S.existsAlgIndepOnInjective t Z) (S.subDep t b) ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := (depLeAnalyticAt dep C₀).depGt (elimInrGe dep C₀)
    (fun S _ _ le h t ht z T θ hT => (h t ht z T θ hT).trans (S.analyticAtBound le))
    (fun S _ _ le h t ht ω γ h₁ h₂ => (h t ht ω γ h₁ h₂).trans (S.analyticAtBound le))
  refine ⟨C, ε₀, hC, hε, fun S hS t ht Z b pair => ?_⟩
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.leSupRightSupLeLe z T θ, (h S hS).1 t ht z T θ hT⟩
  · exact ⟨S.leSupRightSupLeLe_2 ω γ, (h S hS).2 t ht ω γ h₁ h₂⟩
/-- 逐步推得维数的比较关系。 -/ theorem forAllDataGtPair (dep : ι → ℕ) : DepCond_6 dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : sm6 α),
    (x.ForAllA fun a => S.Pair (Z a) (b a)) → (y.ForAllA fun a => S.Pair (Z a) (b a)) →
    |RLat.rel (x.eval Z) (y.eval Z) - S.X.analyticAtA S.P * (relativeFinrank (x.eval b) (y.eval b) /
      Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))| ≤ C * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := appE2 dep
  obtain ⟨C, ε₁, hC, hε₁, h⟩ := (((subDepLeMax dep C₀).depGt (zBound dep C₀)
    (fun S _ _ le h t ht Z b pair => ⟨(h t ht Z b pair).1, (h t ht Z b pair).2.trans (S.analyticAtBound le)⟩)
    fun S _ _ le h t ht Z h₁ h₂ => (h t ht Z h₁ h₂).trans (S.analyticAtBound le)).depGt (disjointUnionA dep C₀)
    (fun S _ _ le h => ⟨fun t ht Z b pair => ⟨(h.1 t ht Z b pair).1, (h.1 t ht Z b pair).2.trans (S.analyticAtBound le)⟩,
      fun t ht Z h₁ h₂ => (h.2 t ht Z h₁ h₂).trans (S.analyticAtBound le)⟩)
    fun S _ _ le h t ht => (h t ht).trans (S.analyticAtBound le))
  refine ⟨6 * C, min ε₀ ε₁, by positivity, lt_min hε₀ hε₁, fun S hS α Z b x y hx hy => ?_⟩
  obtain ⟨t, ht⟩ := gen S (hS.trans (min_le_left ..))
  obtain ⟨⟨encodeBd, addBd58⟩, mass⟩ := h S (hS.trans (min_le_right ..))
  have unifEqRoot := relEval (f := S.existsAlgIndepOnInjective t) (b := fun a => S.subDep t (b a)) (fun Z _ => S.liftInfMatrixDepEq t Z) (addBd58 t ht)
    (hx.mono fun a => encodeBd t ht _ _) (hy.mono fun a => encodeBd t ht _ _)
  have finrankDim_2 := S.analyticAtFinrank t (x.eval b) (y.eval b) (mass t ht)
  have err : 0 ≤ C * S.P.ε * S.X.analyticAtA S.P := (abs_nonneg _).trans finrankDim_2
  have size : (1 : ℝ) ≤ saMvP2 x + saMvP2 y := by exact_mod_cast (oneBd17 x).trans (Nat.le_add_right ..)
  rw [S.relEqEval] at unifEqRoot
  calc _ ≤ _ := abs_sub_le _ (relativeFinrank (x.eval b) (y.eval b) * rank (S.oneLeVal t)) _
    _ ≤ 5 * (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) + (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) :=
      (add_le_add) unifEqRoot (finrankDim_2.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring
end APF.PPM.WittGeo
end
end

section -- P.M21260
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open WittGeo
/-- 证明 (x.map f).ForAllA q。 -/ private theorem mulVecLinAux_3 {α β : Type} {q : β → Prop} {f : α → β} {x : sm6 α} (h : x.ForAllA fun a => q (f a)) :
    (x.map f).ForAllA q := sm6.ForAllA.accCard (q := fun a => q (f a)) (q' := q) (g := fun a => .atom (f a)) (fun _ ha => ha) h
/-- 证明 (a.map f).SrLam。 -/ private theorem mulPosIffOfPosLeft {V V' : Type} (f : V → V') {a : IhCases V} (h : a.SrLam) : (a.map f).SrLam := by
  cases a <;> exact h
/-- 构造满足乘方条件的 σ₁。 -/ private theorem largeAux {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith
section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {σ : ℝ}
  {E : mat2 n → ResGeo.MSS → ZMod (p ^ n)} (d : CardSubMemH ζ (σ ^ 2) (fIff (PPM.WCP.depAux_17 n)) (elimInrSubmod E)) {P : BindD}
/-- 用线性估计证明与D有关的存在性结论。 -/ private theorem equivFinE (ok : P.SrLam (fIff (PPM.WCP.depAux_17 n)) (σ ^ 2)) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : distLeAdd d.midMem P D), Nonempty (WittDualLift p (dep := PPM.WCP.depAux_17 n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exAtTop hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (atTopAux_4 d.midMem ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.facBd)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.variableChangeEq ▸ hΔ)
  exact ⟨D, m, depSurj (dep := PPM.WCP.depAux_17 n) m.a.rep (fun I β => m.evRange hCutEqMin I β) (by linarith [ok.hMulBound_2])⟩
variable (ok : P.SrLam (fIff (PPM.WCP.depAux_17 n)) (σ ^ 2)) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.midMem P D}
  (h : WittDualLift p (dep := PPM.WCP.depAux_17 n) m.a.T D P.N)
/-- 用乘方定义 mulPosIffOfPosLeft_2。 -/ abbrev WittGeo.mulPosIffOfPosLeft_2 : SrCan (PPM.WCP.depAux_17 n) := ⟨p, W.M, σ ^ 2, d.midMem, P, ok, D, m, hCutEqMin, h⟩
/-- 证明关于子域的断言。 -/ private theorem evalEqZero (hn : 0 < n) {s : UFRep} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
    (a : IhCases (Pt (ZMod (p ^ n)))) (ha : a.SrLam) :
    (mulPosIffOfPosLeft_2 d ok hCutEqMin h).Pair ((s.S n a).eval (prodGt2 ζ E σ)) (submodSubfield_11 p (ResGeo.PFC p) n P.N a) := by
  cases a with
  | t z T θ => exact .inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, memFilterMemUniv hn ha.1, depE7 d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    obtain ⟨β, rfl⟩ := subLeRexp hn l
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨β, hl⟩, valMap d hA hN hΔ ω γ, rfl⟩
end Prime
/-- 逐步推得关于SubmodForAllDataCond_2的断言。 -/ theorem sumMemMap : SubmodForAllDataCond_2 matrixAux_219 primeSubmod_2 := by
  intro n V 𝒲 η hn hok hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := forAllDataGtPair (WCP.depAux_17 n)
  set k : ℝ := (𝒲.map fun q => ((saMvP2 q.1 : ℝ) + saMvP2 q.2)).sum with hk
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((saMvP2 q.1 : ℝ) + saMvP2 q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have hAddLeB : ∀ q ∈ 𝒲, ((saMvP2 q.1 : ℝ) + saMvP2 q.2) ≤ k := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ k := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (WCP.inrE (WCP.depAux_17 n)) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * k + 1))) with hε
  have εpos : 0 < ε := by positivity
  have comapAlgebraMap_12 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hMulEqBy_88 : C * k * ε ≤ η := by
    have : ε ≤ η / (C * k + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, hvAux, par⟩ := volumeEq (fIff (WCP.depAux_17 n)) εpos comapAlgebraMap_12
  obtain ⟨σ₁, hPowEq_12⟩ := largeAux (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex valE2 hσ hp val primesAux_25
  obtain ⟨P, InrGtCond, EmptyCarrier, subringAux_36, hEmptyCarrierSubring, ok, intE⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := hPowEq_12 σ ((le_max_right _ _).trans hσ)
  have hMulEq_53 : P.Δ = ε * P.N := hEmptyCarrierSubring ▸ ok.variableChangeEq
  have hCutEqMin : P.R + P.Δ + 3 ≤ p := by
    rw [subringAux_36, hMulEq_53, EmptyCarrier, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  obtain ⟨fromBlocksE⟩ := ValMvP.blocks ex (fIff (PPM.WCP.depAux_17 n)) (elimInrSubmod E) (fIffLtN hn) (elimInrFIffGt valE2)
  let d : CardSubMemH ζ (σ ^ 2) (fIff (PPM.WCP.depAux_17 n)) (elimInrSubmod E) := ⟨ex, fIffLtN hn, elimInrFIffGt valE2, fromBlocksE⟩
  obtain ⟨D, m, ⟨h⟩⟩ := equivFinE d ok hCutEqMin hp2
  let S := mulPosIffOfPosLeft_2 d ok hCutEqMin h
  have analyticAtA : primesAux_25 = S.X.analyticAtA S.P := congrArg₂ RLat.rel (dep25 d InrGtCond) (dep24 d InrGtCond EmptyCarrier hMulEq_53)
  have pair := evalEqZero d ok hCutEqMin h hn (s := ⟨A, ε, hA, εpos⟩) InrGtCond EmptyCarrier hMulEq_53
  refine ⟨?_, fun q hq => ?_⟩
  · have opTgt := (abs_le.1 S.analyticAtLeCard).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEmptyCarrierSubring]; nlinarith
    have pos : 0 ≤ P.r * volume.real (coeffCond (PPM.WCP.inrE (PPM.WCP.depAux_17 n)) P.N) := hvAux.le.trans intE
    rw [analyticAtA]
    change -(10 * b * P.ε * (P.r * volume.real (coeffCond _ P.N))) ≤ S.X.analyticAtA S.P - P.r * volume.real (coeffCond _ P.N) at opTgt
    nlinarith
  · have key := H S (hEmptyCarrierSubring.le.trans (min_le_left _ _)) _ (fun a => (UFRep.S ⟨A, ε, hA, εpos⟩ n a).eval (prodGt2 ζ E σ))
      (submodSubfield_11 p (ResGeo.PFC p) n P.N) (q.1.map (IhCases.map y)) (q.2.map (IhCases.map y))
      (mulVecLinAux_3 ((hok q hq).1.mono fun a ha => pair _ (mulPosIffOfPosLeft y ha)))
      (mulVecLinAux_3 ((hok q hq).2.mono fun a ha => pair _ (mulPosIffOfPosLeft y ha)))
    have hPosEq_4 : UFRep.N ⟨A, ε, hA, εpos⟩ * σ = P.N := EmptyCarrier.symm
    simp only [val, sm6.evalId8]
    rw [hPosEq_4, analyticAtA]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    rw [atomSupEq, atomSupEq]
    change C * _ * P.ε ≤ η
    rw [hEmptyCarrierSubring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAddLeB q hq) hC) εpos.le).trans hMulEqBy_88
end APF.PPM
end
end

section -- P.M56484
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
namespace IhCases
variable {ι V : Type}
end IhCases
section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
/-- 用IhCases定义 submodSubfield_11。 -/ def submodSubfield_11 : IhCases ι V → Submodule (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)
  | .t z T θ => natEqPoly p dep _ N (smDep4 dep _ (wittVec2 p _ (y z)) (valLtOne2 T) (θ * N))
  | .c ω γ => natEqPoly p dep _ N (smDep6 p dep _ (fun l => (ω l : ℝ)) (γ * N))
/-- 用维数定义 comapA。 -/ def comapA (x x' : sm6 (IhCases ι V)) : ℝ :=
  relativeFinrank (x.eval (submodSubfield_11 p dep N y)) (x'.eval (submodSubfield_11 p dep N y)) / Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)
end
namespace FinRules
variable (T : FinRules)
/-- 规定商所需满足的全称条件。 -/ def RulesSumCond_2 (p : ℕ) [Fact p.Prime] (N : ℝ) (y : T.V → T.ι → ℤ) (dp : T.V → T.ι → ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * comapA p T.dep N y r.S (r.K T.o) ≤ (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (comapA p T.dep N y r.S f.P + comapA p T.dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k
/-- 将 zero、adm 等组织成一组数据。 -/ structure Val (Q : ℕ) (J : ℝ) (y : T.V → T.ι → ℤ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, intHt (y v l) ≤ (T.τ l - 1 / T.k) * J
  small : ∀ v ∈ T.small, ∀ l, Q * intHt (y v l) ≤ J
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  mvPIffVal : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ J / T.k ≤ intHt (y r.z f.ϖ) ∧ 2 * intHt (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
/-- 要求存在 p 使 ¬ (p : ℤ) ∣ M。 -/ def ValConj (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ y, T.Val Q J y → ∀ M : ℤ, M ≠ 0 → intHt M ≤ T.k * J → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      T.RulesSumCond_2 p N y fun v l => intHt (y v l) / J
end FinRules
/-- 要求存在 J₀、Q 使 T.ValConj J₀ Q。 -/ def ComputableMonotoneCond : Prop := ∀ T : FinRules, T.ArBd → ∃ J₀ Q : ℕ, T.ValConj J₀ Q
/-- 要求 ℕ, Computable F 等条件。 -/ def ComputableMonotoneCond_4 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ ∀ T : FinRules, T.ArBd → T.ValConj (F T.k) (F T.k)
open NumberField in
/-- 用存在条件刻画与判别式有关的性质。 -/ def NumFieldFinrankCond_11 (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ intHt (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (intHt (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → intHt M ≤ k * J → ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) ∧ ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResGeo.PFC p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2)) 
          (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s, ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0
end Arithmetic
end
end

section -- P.M38138
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep)
section tightA
variable {ι : Type} (dep : ι → ℕ)
variable {dep}
/-- 引入条件 x.s ≠ 0 ∨ x.t ≠ 0。 -/ def DepTight.ElimInr2 {V : Type} (x : DepTight dep V) : Prop := x.s ≠ 0 ∨ x.t ≠ 0
namespace UFRep
variable (dep) (s : UFRep) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]
end UFRep
end tightA
section PairUpper
variable {ι : Type}
/-- 要求 R.FilterExp2 (x l) 等条件。 -/ def NatAbsMin (R : UFTopUnif) (τ : ι → ℝ≥0) (x : ι → unifOnA) : Prop :=
  ∀ l, R.FilterExp2 (x l) ∧ R.logLeRk2 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l
/-- 要求 R.FilterExp2 (x l) 等条件。 -/ def LogMaxCond (R : UFTopUnif) (x : ι → unifOnA) : Prop :=
  ∀ l, R.FilterExp2 (x l) ∧ R.logLeRk2 (fun i => Real.log (max 1 |(x l i : ℝ)|)) = 0
/-- 以 fun l => (x l i : ZMod m) 定义此量。 -/ def residueFieldValSubring (i m : ℕ) (x : ι → unifOnA) : ι → ZMod m := fun l => (x l i : ZMod m)
variable [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
/-- 将 𝔏、val 等组织成一组数据。 -/ structure MatrixDepTightData (X : mat7) (R : UFTopUnif) (τ : ι → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : CRL 𝔏]
  val : DepTight dep (ι → unifOnA) → 𝔏
  Tight : (ι → unifOnA) → Set 𝔏
  ixA : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, NatAbsMin R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : InrD dep → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  valuationPrimesMembership : ∀ x : DepTight dep (ι → unifOnA), NatAbsMin R τ x.y → x.ElimInr2 → val x ∈ Tight x.y
  valuationPrimesMembership_2 : ∀ x : DepTight dep (ι → unifOnA), LogMaxCond R x.y → x.ElimInr2 → val x ∈ Tight 0
  hTightMembership_2 : ∀ z, NatAbsMin R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  hTightMembership : ∀ z, NatAbsMin R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  finBd2 : ∀ u g S S', (valSr.fin u).SrLam R → 0 ≤ g → ixA u g S S' ≤ (valSr.fin u).depth R * g * RLat.rel S S'
  addBd25 : ∀ u g S S' S'', (valSr.fin u).SrLam R → 0 ≤ g → ixA u g S S'' ≤ ixA u g S S' + ixA u g S' S''
  valLeAdd2 : ∀ u g z S', (valSr.fin u).SrLam R → 0 ≤ g → NatAbsMin R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z, ixA u g (S₁ ⊔ S₂) S' ≤ ixA u g S₁ S' + ixA u g S₂ S'
  valLeAdd : ∀ u g z S, (valSr.fin u).SrLam R → 0 ≤ g → NatAbsMin R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z, ixA u g S (S₁ ⊓ S₂) ≤ ixA u g S S₁ + ixA u g S S₂
  con : ∀ u g z s β (l : ι), dep l = 1 → (valSr.fin u).SrLam R → 0 < (valSr.fin u).depth R → 2 * (valSr.fin u).depth R < τ l →
    0 ≤ g → NatAbsMin R τ z → z l = coeffEqSupp u → (∀ b, s b = if InrD.submatId b = l then 1 else 0) → ixA u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  finLeSum : ∀ {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) z (ω : ι → ℝ≥0) (γ : ℝ) S K,
    (∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) → Pairwise (fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f'))) →
    NatAbsMin R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z → K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω (InrD.submatId β), 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω (InrD.submatId β), γ⟩ ≤ K →
    (∑ f, (valSr.fin (u f)).depth R * g f - γ) * RLat.rel S K ≤ ∑ f, ixA (u f) (g f) S K
  W : ∀ P : Nat.Primes, ResGeo.ResGG P
  ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, mat2 dep → ResGeo.MSS → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.filterPrimes, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ ResGeo.LocU fun ω α => E p α ω
  facBd : Tendsto σ R.filterPrimes atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.filterPrimes, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : sm6 (DepTight dep (ι → unifOnA)), x.ForAllA (fun a => NatAbsMin R τ a.y ∧ a.ElimInr2) → x'.ForAllA (fun a => NatAbsMin R τ a.y ∧ a.ElimInr2) →
    Tendsto (fun p : ℕ × Nat.Primes => RLat.rel ((x.map (DepTight.map (residueFieldValSubring p.1 _))).eval (prodGt2 (ζ p) (E p) (σ p)))
      ((x'.map (DepTight.map (residueFieldValSubring p.1 _))).eval (prodGt2 (ζ p) (E p) (σ p)))) R.filterPrimes
      (𝓝 (RLat.rel (x.eval val) (x'.eval val)))
/-- 以 T 定义此量。 -/ private abbrev fieldProjectionType38138 {T : Sort*} (_ : T) := T
/-- 为类型推断提供 fieldProjectionType38138 实例。 -/ instance fieldProjection38138Aux1Part0 : fieldProjectionType38138 @MatrixDepTightData.rk := @MatrixDepTightData.rk
variable {dep}
/-- 给出 eval 的逐点定义。 -/
def MatrixDepTightData.eval {X : mat7} {R : UFTopUnif} {τ : ι → ℝ≥0} (W : MatrixDepTightData dep X R τ) (s : UFRep) {V : Type} (Y : V → ι → unifOnA)
    (x : sm6 (IhCases ι V)) : W.𝔏 := (x.accCard fun a => UFRep.S dep s (ptA Y a)).eval W.val
end PairUpper
section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}
/-- 用模整数环定义 relDep。 -/ def relDep (s : UFRep) (ζ : Ultralimits.BotCases W n) (E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)) (σ : ℝ) : ℝ :=
  RLat.rel ((UFRep.M dep s (V := ι → ZMod (p ^ n))).eval (prodGt2 ζ E σ)) ((UFRep.psIdl dep s (V := ι → ZMod (p ^ n))).eval (prodGt2 ζ E σ))
end Mod
end Arithmetic.G
end
end

section -- P.M29992
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
/-- 构造满足乘方条件的 s₀。 -/ theorem hNeIsHomog : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r : ℕ), r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      grpOver p _ K h ∈ sm123 p K m r l (8 * (m + 1) ^ 2 : ℕ) s₀ δ := by
  obtain ⟨s₀, hs⟩ := existsPrimeCharP
  refine ⟨s₀ + 1, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hs l
  obtain ⟨κ, hκ⟩ := mvPolyNeIsHomog_2 (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s₀)))
  refine ⟨m, κ, fun p _ K _ _ _ r hr hp => ?_⟩
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := submodDistinct hP hP0
  have hExpLeN : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s₀)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := depIffSupp.1 (submodLeAdd h1) a ha
    rw [depIffSupp2.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, listHeightLog, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (depA 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ hExpLeN
  refine ⟨h, δ, listHeightLog, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (rMemSm hγ (grpDep (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := submodMembership_23 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this
end APF.PPM.WCP
end
end

section -- P.M95527
open scoped BigOperators
noncomputable section
namespace Arithmetic.modularCard
open APF APF.PPM.WCP MvPolynomial NumberField
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
/-- 用乘方定义 LtA。 -/ abbrev LtA (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)
namespace LtA
variable {r : ℕ}
/-- 以 .inl 0 定义此量。 -/ abbrev coeffGt : LtA r := .inl 0
/-- 以 .inl 1 定义此量。 -/ abbrev equivPerm_2 : LtA r := .inl 1
/-- 以 .inl 2 定义此量。 -/ abbrev aevalEqCoeff : LtA r := .inl 2
/-- 以 .inl 3 定义此量。 -/ abbrev b0A : LtA r := .inl 3
/-- 以 .inl 4 定义此量。 -/ abbrev a : LtA r := .inl 4
/-- 以 .inl 5 定义此量。 -/ abbrev b : LtA r := .inl 5
/-- 以 .inl 6 定义此量。 -/ abbrev c : LtA r := .inl 6
/-- 以 .inl 7 定义此量。 -/ abbrev m : LtA r := .inl 7
/-- 以 .inl 8 定义此量。 -/ abbrev s : LtA r := .inl 8
/-- 以 .inl 9 定义此量。 -/ abbrev t : LtA r := .inl 9
/-- 以 .inl 10 定义此量。 -/ abbrev maxLeRange : LtA r := .inl 10
/-- 以 .inr (.inl i) 定义此量。 -/ abbrev q (i : Fin 3) : LtA r := .inr (.inl i)
/-- 以 .inr (.inr (v, j)) 定义此量。 -/ abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : LtA r := .inr (.inr (v, j))
end LtA
/-- 以 ∏ j, X (LtA.u v j) ^ ex r j 定义此量。 -/ def rkEqSm (r : ℕ) (v : Fin 3) : MvPolynomial (LtA r) ℤ := ∏ j, X (LtA.u v j) ^ ex r j
/-- 用连乘积定义 mvP4。 -/ def mvP4 (r : ℕ) : MvPolynomial (LtA r) ℤ := ∏ v, ∏ j, X (LtA.u v j) ^ (ex r j - 1)
/-- 用乘方定义 rel。 -/ def rel (r : ℕ) : Fin 7 → MvPolynomial (LtA r) ℤ :=
  ![X LtA.aevalEqCoeff - rkEqSm r 0 * (rkEqSm r 2 * X (LtA.q 1) + X LtA.equivPerm_2 ^ r * rkEqSm r 1 * X (LtA.q 2)),
    X LtA.b0A - rkEqSm r 1 * (rkEqSm r 2 * X (LtA.q 0) - X LtA.coeffGt ^ r * rkEqSm r 0 * X (LtA.q 2)), X LtA.a - X LtA.coeffGt ^ r * X LtA.aevalEqCoeff,
    X LtA.b - X LtA.equivPerm_2 ^ r * X LtA.b0A, X LtA.c - (X LtA.a + X LtA.b), X LtA.m - (X LtA.s * X LtA.b + X LtA.t * X LtA.a), X LtA.maxLeRange - mvP4 r]
/-- 用ℕ定义 mvPIffVal。 -/ def mvPIffVal (r : ℕ) : ℕ → LtA r
  | 0 => LtA.maxLeRange
  | _ + 1 => LtA.c
/-- 以 8 * (m + 1) ^ 2 定义此量。 -/ def sm26 (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
/-- 以 (8 * d) ^ j * (κ + 1) 定义此量。 -/ def sgEquiv (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
/-- 用ℕ定义 germFilter。 -/ def germFilter (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => sm26 m * (l - (2 * s + 1))
  | j + 1 => sgEquiv d κ (j + 1)
/-- 用ℕ定义 gam。 -/ def gam (d r s l m κ : ℕ) (τ : LtA r → ℝ) : ℕ → ℝ
  | 0 => d * sm26 m * ((τ LtA.aevalEqCoeff + τ LtA.b0A) * (l + s) + (τ LtA.coeffGt + τ LtA.equivPerm_2) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ LtA.a) (max (τ LtA.b) (τ LtA.c)) +
      ((d - 1) * τ LtA.c + τ LtA.m) * ∑ i ∈ Finset.range (j + 1), (sgEquiv d κ (i + 1) : ℝ)
/-- 用乘方定义 powEqMul。 -/ def powEqMul (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (sm26 m * (l + s + 1) + sgEquiv d κ (d + 1))
/-- 给出 submodAux_180 的逐点定义。 -/ def submodAux_180 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ) (τ : LtA r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (psIdl K fun _ : LtA r × Fin d => m + 1) := null (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => aevalId p (fun _ : LtA r × Fin d => m + 1) K (y, x.2)) (rel r x.1)) (fun x => τ x.1) γ
    fun j _ => (∏ i, grpOver p _ K (X (mvPIffVal r j, i))) ^ g j
/-- 用存在条件刻画与连乘积有关的性质。 -/ def CardPrimeCond : Prop :=
  ∀ s l m κ d r k : ℕ, IsDomIsUnit s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → powEqMul d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : LtA r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      grpOver p _ (ResGeo.PFC p) (∏ i, X (LtA.c, i) ^ e i * X (LtA.m, i) ^ e' i) ∈
        submodAux_180 p (ResGeo.PFC p) d r m k τ (gam d r s l m κ τ) (germFilter d s l m κ) (d + 1)
section Field
variable {F : Type} [Field F] [NumberField F]
/-- 以 Real.log (max 1 (house (x : F))) 定义此量。 -/ def varLocalHeight (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
/-- 以 1 + Real.log |(discr F : ℝ)| 定义此量。 -/ def logDiscr (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|
/-- 将 rel、ne 等组织成一组数据。 -/ structure RelAevalAllRelData (d r : ℕ) (δ h o : ℝ) (z : LtA r → 𝓞 F) : Prop where
  rel : ∀ i, aeval z (rel r i) = 0
  ne : z LtA.c ≠ 0 ∧ z LtA.m ≠ 0
  all : ∀ x, varLocalHeight (z x) ≤ 10 * d * h
  facBd : ∀ x ∈ ({LtA.aevalEqCoeff, LtA.b0A, LtA.a, LtA.b, LtA.c} : Set (LtA r)), varLocalHeight (z x) ≤ h + o
  unit : varLocalHeight (z LtA.coeffGt) ≤ h / r + o ∧ varLocalHeight (z LtA.equivPerm_2) ≤ h / r + o
  small : varLocalHeight (z LtA.m) ≤ o
  notBallCountable : d * (h - o) ≤ intHt (Algebra.norm ℤ (z LtA.c))
  lo : d * (varLocalHeight (z LtA.aevalEqCoeff) + varLocalHeight (z LtA.b0A) + h * (δ - 6 / r) - o) ≤ intHt (Algebra.norm ℤ (z LtA.maxLeRange))
  hi : intHt (Algebra.norm ℤ (z LtA.maxLeRange)) ≤ 10 * d * h
end Field
/-- 要求存在 h 使 AbcStatement.ht x ≤ h。 -/ def NumFieldLmulCharpolyCond (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), Module.finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 → AbcStatement.logarithmicRadical x ≤ (1 - δ) * AbcStatement.ht x → cF d r * logDiscr F ≤ AbcStatement.ht x →
      ∃ (h : ℝ) (z : LtA r → 𝓞 F), AbcStatement.ht x ≤ h ∧ RelAevalAllRelData d r (δ / 2 ^ (d + 2)) h (cF d r * logDiscr F) z
/-- 以 22 * (t + 2) * 2 ^ (d + 2) 定义此量。 -/ def lamEqMatrix (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
/-- 以 40 * (s + 1) * (t + 2) * 2 ^ (d + 2) 定义此量。 -/ def lamE (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
/-- 用矩阵定义 matrixAux_63。 -/ def matrixAux_63 (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := lamEqMatrix d t * cF d (lamEqMatrix d t) + J₀ + Q + 1
/-- 规定矩阵所需满足的全称条件。 -/ def MaxCandidateOrderCond : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), NumFieldLmulCharpolyCond cF → CardPrimeCond → ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d → IsDomIsUnit s (lamE s d t) m κ →
    NumFieldFinrankCond_11 d (LtA (lamEqMatrix d t)) (Fin 7) (m + 1) (d + 1) (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ) J₀ Q →
    AbcStatement.RelativeAt d (1 / (t + 1)) (matrixAux_63 cF d t J₀ Q)
end Arithmetic.modularCard
end
end

section -- P.M33352
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
/-- 以 fun _ => m + 1 定义此量。 -/ abbrev arithmeticAux_2 (r m : ℕ) : LtA r → ℕ := fun _ => m + 1
/-- 以 fun _ => m + 1 定义此量。 -/ abbrev arithmeticAux_59 (d r m : ℕ) : LtA r × Fin d → ℕ := fun _ => m + 1
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)
/-- 给出 aevalAevalEq 的逐点定义。 -/ def aevalAevalEq : Pt p (Fin 7) (psIdl K (arithmeticAux_2 r m)) := fun j => aeval (aevalId p (arithmeticAux_2 r m) K) (rel r j)
/-- 给出 aevalAevalEq_8 的逐点定义。 -/ def aevalAevalEq_8 : Pt p (Fin 7 × Fin d) (psIdl K (arithmeticAux_59 d r m)) :=
  fun x => aeval (fun y => aevalId p (arithmeticAux_59 d r m) K (y, x.2)) (rel r x.1)
/-- 用和定义 submodAux_76。 -/ def submodAux_76 (k : ℕ) : Submodule K (psIdl K (arithmeticAux_2 r m)) := sm15 p K (m + 1) k (aevalAevalEq p K r m)
/-- 用和定义 submodAux_128。 -/ def submodAux_128 (k : ℕ) : Submodule K (psIdl K (arithmeticAux_59 d r m)) := sm15 p K (m + 1) k (aevalAevalEq_8 p K d r m)
/-- 给出 boxAux_3 的逐点定义。 -/ def boxAux_3 (i : Fin d) : psIdl K (arithmeticAux_2 r m) →ₐ[K] psIdl K (arithmeticAux_59 d r m) :=
  ev (p := p) K (arithmeticAux_2 r m) (fun y => aevalId p (arithmeticAux_59 d r m) K (y, i))
/-- 用乘方定义 aevalEqCoeffGt。 -/ def aevalEqCoeffGt : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m)) :=
  ![aevalId p (arithmeticAux_2 r m) K LtA.coeffGt ^ r * aevalId p (arithmeticAux_2 r m) K LtA.aevalEqCoeff, aevalId p (arithmeticAux_2 r m) K LtA.equivPerm_2 ^ r * aevalId p (arithmeticAux_2 r m) K LtA.b0A]
/-- 用grpOver定义 grpOver_2。 -/ def grpOver_2 (y : LtA r) : psIdl K (arithmeticAux_2 r m) := grpOver p (arithmeticAux_2 r m) K (X y)
end
section
variable (K : Type) [Field K] (d r : ℕ)
/-- 用代入值定义 mvPolyAux_63。 -/ def mvPolyAux_63 (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (LtA r × Fin d) K :=
  aeval ![X (LtA.a, i), X (LtA.c, i) - X (LtA.a, i)] h
/-- 以 sgEquiv d κ ((i : ℕ) + 1) 定义此量。 -/ def subgroupEquivMvPoly (κ : ℕ) (i : Fin d) : ℕ := sgEquiv d κ ((i : ℕ) + 1)
/-- 用连乘积定义 mvPolyAux_82。 -/ def mvPolyAux_82 (κ δ : ℕ) (i : Fin d) : MvPolynomial (LtA r × Fin d) K :=
  X (LtA.c, i) ^ δ * X (LtA.m, i) ^ subgroupEquivMvPoly d κ i * (∏ i' ∈ Finset.univ.erase i, X (LtA.c, i')) ^ subgroupEquivMvPoly d κ i
/-- 给出 mvPolyAux_43 的逐点定义。 -/ def mvPolyAux_43 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (LtA r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), mvPolyAux_63 K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), mvPolyAux_82 K d r κ δ i
/-- 给出 mvPolyAux_297 的逐点定义。 -/ def mvPolyAux_297 (j : Fin 7) (i : Fin d) : MvPolynomial (LtA r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (rel r j))
end
/-- 以 sm26 m * ((r - 1) * l - s * r) 定义此量。 -/ def submodUniv_2 (r s l m : ℕ) : ℕ := sm26 m * ((r - 1) * l - s * r)
/-- 用乘方定义 submodUniv_3。 -/ def submodUniv_3 (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * sm26 m * (l + s))
/-- 用和式定义 univErase_4。 -/ def univErase_4 (d κ δ : ℕ) (i : Fin d) : ℕ := δ + ∑ i' ∈ Finset.univ.erase i, subgroupEquivMvPoly d κ i'
/-- 以 subgroupEquivMvPoly d κ i 定义此量。 -/ def arithmeticAux_115 (d κ : ℕ) (i : Fin d) : ℕ := subgroupEquivMvPoly d κ i
end Arithmetic.A
end
end

section -- P.M23309
noncomputable section
namespace Arithmetic
open modularCard
/-- 证明 T.ValConj J₁ Q₁。 -/ theorem FinRules.ValConj.mono {T : FinRules} {J₀ Q J₁ Q₁ : ℕ} (h : T.ValConj J₀ Q) (hJA : J₀ ≤ J₁) (hQ : Q ≤ Q₁) :
    T.ValConj J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 hJA) hJ') y ⟨hy.zero, hy.adm, fun v hvAux l => le_trans ?_ (hy.small v hvAux l), hy.wt, hy.mvPIffVal⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))
/-- 用存在条件刻画与有限类型的基数有关的性质。 -/ def CardConstantSizeCCond (constantSizeC : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List FinRules, (∀ T ∈ 𝒯, T.ArBd ∧ T.k ≤ constantSizeC k) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.ValConj J₀ Q) → IntegerPrimeVanishingCriterion ι κ φ n s k ((J₀ + Q + 1) * constantSizeC k) ((Q + 1) * constantSizeC k)
/-- 要求 (∀ k, k ^ 2 ≤ blockSize k) 等条件。 -/ def BlockSizeCardCond (blockSize : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ blockSize k) ∧ ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → IntegerPrimeVanishingCriterion (ι × Fin d) (κ × Fin d) Unit n s (blockSize k) J₀ Q →
    NumFieldFinrankCond_11 d ι κ n s k J₀ ((Q + 1) * blockSize k)
/-- 用存在条件刻画与ℕ有关的性质。 -/
def ComputableCond_25 : Prop := ∃ (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ), Computable memSupportIffCoeffSum ∧ Computable kf ∧ ∀ l, IsDomIsUnit s l (memSupportIffCoeffSum l) (kf l)
/-- 选取 s 使 IsDomIsUnit s l m κ。 -/ theorem existsArith : ∃ s : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, IsDomIsUnit s l m κ :=
  APF.PPM.WCP.hNeIsHomog
/-- 用多项式估计证明有限类型的基数的比较关系。 -/ theorem cardLeAdd_4 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (LtA r) ≤ powEqMul d r s l m κ ∧ 7 ≤ powEqMul d r s l m κ ∧ d + 1 ≤ powEqMul d r s l m κ ∧ m + 1 ≤ powEqMul d r s l m κ := by
  have h1 : m + 1 ≤ sm26 m * (l + s + 1) + sgEquiv d κ (d + 1) := by
    have : m + 1 ≤ sm26 m := by unfold sm26; nlinarith
    nlinarith [Nat.zero_le (sgEquiv d κ (d + 1)), Nat.zero_le (sm26 m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (LtA r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = sm26 m * (l + s + 1) + sgEquiv d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [powEqMul, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have h6Aux : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have h8Aux : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have h9Aux : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
/-- 用多项式估计证明 2 ≤ lamEqMatrix d t。 -/ theorem unfoldLe (d t : ℕ) : 2 ≤ lamEqMatrix d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold lamEqMatrix
  nlinarith
/-- 构造满足矩阵条件的 𝒯。 -/
theorem existsConstantSizeCBlockSize {constantSizeC blockSize : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hC : CardConstantSizeCCond constantSizeC) (hO : BlockSizeCardCond blockSize) (hF : NumFieldLmulCharpolyCond cF)
    (hA : CardPrimeCond) (hG : MaxCandidateOrderCond) {s m κ d t : ℕ} (hd : 1 ≤ d) (hc : IsDomIsUnit s (lamE s d t) m κ) :
    ∃ 𝒯 : List FinRules, (∀ T ∈ 𝒯, T.ArBd ∧ T.k ≤ constantSizeC (blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ))) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.ValConj J₀ Q) → AbcStatement.RelativeAt d (1 / (t + 1)) (matrixAux_63 cF d t
        ((J₀ + Q + 1) * constantSizeC (blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ)))
        (((Q + 1) * constantSizeC (blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ)) + 1) * blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ))) := by
  obtain ⟨k, hk⟩ : ∃ k, k = powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ := ⟨_, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := cardLeAdd_4 s (lamE s d t) m κ hd (unfoldLe d t)
  rw [← hk] at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have hkkImpl : k ≤ blockSize k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (LtA (lamEqMatrix d t) × Fin d) (Fin 7 × Fin d) Unit (m + 1) (d + 1) (blockSize k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos m) (h4.trans hkkImpl) (h3.trans hkkImpl)
  refine ⟨𝒯, hT, fun J₀ Q hH => hG cF hF hA s m κ d t _ _ hd hc ?_⟩
  rw [← hk]
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos m) h4 h3 (h J₀ Q hH)
/-- 证明 AbcStatement.logarithmicRadical x 非负。 -/ theorem abcStatementNonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.logarithmicRadical x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
/-- 证明 AbcStatement.RelativeAt 0 ε A。 -/ theorem mvPEqZero2 (ε A : ℝ) : AbcStatement.RelativeAt 0 ε A := fun F _ _ h => absurd h Module.finrank_pos.ne'
/-- 用线性估计证明 AbcStatement.RelativeAt d ε' A。 -/
theorem abcStatementRelativeInequalityAt_2 {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : AbcStatement.RelativeAt d ε A) : AbcStatement.RelativeAt d ε' A := by
  intro F _ _ hF x h0 h1
  have h2 := h F hF x h0 h1
  have h3 := mul_le_mul_of_nonneg_right hε (abcStatementNonneg x)
  linarith
/-- 选取 J₀、Q 使 T.ValConj J₀ Q。 -/
theorem existsNilCons (hM : ComputableMonotoneCond) (𝒯 : List FinRules) (h : ∀ T ∈ 𝒯, T.ArBd) : ∃ J₀ Q, ∀ T ∈ 𝒯, T.ValConj J₀ Q := by
  induction 𝒯 with
  | nil => exact ⟨0, 0, by simp⟩
  | cons T l ih =>
    obtain ⟨J, Q, hl⟩ := ih fun T hT => h T (List.mem_cons_of_mem _ hT)
    obtain ⟨J', Q', hT⟩ := hM T (h T List.mem_cons_self)
    refine ⟨max J J', max Q Q', List.forall_mem_cons.2 ⟨hT.mono (le_max_right _ _) (le_max_right _ _), fun T' hT' => ?_⟩⟩
    exact (hl T' hT').mono (le_max_left _ _) (le_max_left _ _)
/-- 由 ε 推出 AbcStatement.Uniform。 -/
theorem abcStatementUniform {constantSizeC blockSize : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hM : ComputableMonotoneCond) (hC : CardConstantSizeCCond constantSizeC) (hO : BlockSizeCardCond blockSize)
    (hF : NumFieldLmulCharpolyCond cF) (hA : CardPrimeCond) (hG : MaxCandidateOrderCond) : AbcStatement.Uniform := by
  intro ε hε d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, mvPEqZero2 _ _⟩
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  obtain ⟨s, hs⟩ := existsArith
  obtain ⟨m, κ, hc⟩ := hs (lamE s d t)
  obtain ⟨𝒯, hT, h⟩ := existsConstantSizeCBlockSize hC hO hF hA hG hd hc
  obtain ⟨J₀, Q, hH⟩ := existsNilCons hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, abcStatementRelativeInequalityAt_2 ht.le (h J₀ Q hH)⟩
end Arithmetic
end
end

section -- P.M11848
noncomputable section
namespace Arithmetic.modularCard
open MvPolynomial NumberField
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex mulMemBall)
section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}
/-- 要求 (∃ s, f = monomial s 1) 等条件。 -/ def MonomTotalDegreeCond (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
/-- 要求 f.totalDegree ≤ n 等条件。 -/ def Bd (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c
/-- 化简后得到关于多元多项式的断言。 -/ theorem mvPolyAux_596 (x : σ) : MonomTotalDegreeCond (X x : MvPolynomial σ ℤ) 1 := ⟨⟨_, rfl⟩, by simp⟩
/-- 化简后得到关于多元多项式的断言。 -/ theorem mvPolyAux_621 : MonomTotalDegreeCond (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
/-- 逐步推得 MonomTotalDegreeCond f n'。 -/
theorem MonomTotalDegreeCond.mono (hf : MonomTotalDegreeCond f n) (h : n ≤ n') : MonomTotalDegreeCond f n' := ⟨hf.1, hf.2.trans h⟩
/-- 逐步推得 MonomTotalDegreeCond (f * g) (n + n')。 -/
theorem MonomTotalDegreeCond.mul (hf : MonomTotalDegreeCond f n) (hg : MonomTotalDegreeCond g n') : MonomTotalDegreeCond (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
/-- 用归纳法证明 MonomTotalDegreeCond (f ^ e) (e * n)。 -/
theorem MonomTotalDegreeCond.pow (hf : MonomTotalDegreeCond f n) (e : ℕ) : MonomTotalDegreeCond (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact mvPolyAux_621
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
/-- 用归纳法证明基数的归属条件。 -/ theorem prodMemCard_4 {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ t, MonomTotalDegreeCond (F i) n) :
    MonomTotalDegreeCond (∏ i ∈ t, F i) (t.card * n) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact mvPolyAux_621
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 分情况证明 Bd f n' 1。 -/ theorem MonomTotalDegreeCond.valLePow (hf : MonomTotalDegreeCond f n) (h : n ≤ n') : Bd f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
/-- 逐步推得 Bd (f - g) n (c + c')。 -/ theorem Bd.midFldGt (hf : Bd f n c) (hg : Bd g n c') : Bd (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
/-- 逐步推得 Bd f n c'。 -/ theorem Bd.mono (hf : Bd f n c) (h : c ≤ c') : Bd f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly
/-- 改写后证明关于乘方的断言。 -/ theorem univMvPoly {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) : MonomTotalDegreeCond (rkEqSm r v) ((r ^ 2 + 1) * r ^ 2) := by
  have := prodMemCard_4 (n := r ^ 2) Finset.univ (F := fun j => (X (LtA.u v j) : MvPolynomial (LtA r) ℤ) ^ ex r j)
    fun j _ => ((mvPolyAux_596 _).pow _).mono (by rw [mul_one]; exact (mulMemBall hr j).2)
  rwa [Finset.card_univ, Fintype.card_fin] at this
/-- 逐步推得关于乘方的断言。 -/ theorem mvPolyAux_919 {r : ℕ} (hr : 1 ≤ r) : MonomTotalDegreeCond (mvP4 r) (3 * ((r ^ 2 + 1) * r ^ 2)) := by
  have := prodMemCard_4 (n := (r ^ 2 + 1) * r ^ 2) Finset.univ
    (F := fun v : Fin 3 => ∏ j, (X (LtA.u v j) : MvPolynomial (LtA r) ℤ) ^ (ex r j - 1)) fun v _ => by
      have := prodMemCard_4 (n := r ^ 2) Finset.univ
        (F := fun j => (X (LtA.u v j) : MvPolynomial (LtA r) ℤ) ^ (ex r j - 1))
        fun j _ => ((mvPolyAux_596 _).pow _).mono (by rw [mul_one]; exact (Nat.sub_le _ _).trans (mulMemBall hr j).2)
      rwa [Finset.card_univ, Fintype.card_fin] at this
  rwa [Finset.card_univ, Fintype.card_fin] at this
/-- 用多项式估计证明 Bd (rel r i) (6 * r ^ 4) 3。 -/ theorem relAux_5 {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) : Bd (rel r i) (6 * r ^ 4) 3 := by
  have hr1 : 1 ≤ r := by omega
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by nlinarith
  have hP : (r ^ 2 + 1) * r ^ 2 = r ^ 4 + r ^ 2 := by ring
  have rkEqSm := fun v => hP ▸ univMvPoly hr1 v
  have genEq := hP ▸ mvPolyAux_919 hr1
  have x := fun y : LtA r => mvPolyAux_596 y
  have sm41 := fun y : LtA r => (x y).valLePow (n' := 6 * r ^ 4) (by omega)
  fin_cases i
  · have := ((sm41 LtA.aevalEqCoeff).midFldGt (((rkEqSm 0).mul ((rkEqSm 2).mul (x (LtA.q 1)))).valLePow (by omega))).midFldGt
      (((rkEqSm 0).mul ((((x LtA.equivPerm_2).pow r).mul (rkEqSm 1)).mul (x (LtA.q 2)))).valLePow (by omega))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.zero_eta, Matrix.cons_val_zero]
    ring
  · have := (sm41 LtA.b0A).midFldGt ((((rkEqSm 1).mul ((rkEqSm 2).mul (x (LtA.q 0)))).valLePow (n' := 6 * r ^ 4) (by omega)).midFldGt
      (((rkEqSm 1).mul ((((x LtA.coeffGt).pow r).mul (rkEqSm 0)).mul (x (LtA.q 2)))).valLePow (by omega)))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · exact ((sm41 LtA.a).midFldGt ((((x LtA.coeffGt).pow r).mul (x LtA.aevalEqCoeff)).valLePow (by omega))).mono (by norm_num)
  · exact ((sm41 LtA.b).midFldGt ((((x LtA.equivPerm_2).pow r).mul (x LtA.b0A)).valLePow (by omega))).mono (by norm_num)
  · have := ((sm41 LtA.c).midFldGt (sm41 LtA.a)).midFldGt (sm41 LtA.b)
    rw [sub_sub] at this
    exact this
  · have := ((sm41 LtA.m).midFldGt (((x LtA.s).mul (x LtA.b)).valLePow (by omega))).midFldGt (((x LtA.t).mul (x LtA.a)).valLePow (by omega))
    rw [sub_sub] at this
    exact this
  · exact ((sm41 LtA.maxLeRange).midFldGt (genEq.valLePow (by omega))).mono (by norm_num)
section Field
variable {F : Type} [Field F] [NumberField F]
/-- 证明 varLocalHeight x 非负。 -/ theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x := Real.log_nonneg (le_max_left _ _)
/-- 用线性估计证明 1 ≤ logDiscr F。 -/ theorem oneBound_5 (F : Type) [Field F] [NumberField F] : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr
  linarith
/-- 改写后证明 intHt (x * y) ≤ intHt x + intHt y。 -/ theorem arithmeticBound (x y : ℤ) : intHt (x * y) ≤ intHt x + intHt y := by
  unfold intHt
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)
/-- 给出 |((Algebra.norm ℤ x : ℤ) : ℝ)| 的上界。 -/ theorem normLeHouse_2 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom
/-- 给出 intHt (Algebra.norm ℤ x) 的上界。 -/ theorem normLeFinrank (x : 𝓞 F) : intHt (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * varLocalHeight x := by
  unfold intHt varLocalHeight
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ((normLeHouse_2 x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
/-- 用线性估计证明 varLocalHeight (c : 𝓞 F) ≤ 2。 -/ theorem logHeightEqLog_2 {c : ℤ} (hc : |c| ≤ 3) : varLocalHeight (c : 𝓞 F) ≤ 2 := by
  have h1 : house (((c : 𝓞 F)) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : (canonicalEmbedding F (((c : 𝓞 F)) : F)) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house (((c : 𝓞 F)) : F)) by positivity)
  have h3 : max 1 (house (((c : 𝓞 F)) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold varLocalHeight
  linarith
end Field
end Arithmetic.modularCard
end
end

section -- P.M35199
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
/-- 以 2 ^ 2 ^ 2 ^ (k + 4) 定义此量。 -/ def constantSizeC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)
end Arithmetic.ConstTuple
end
end

section -- P.M49103
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
section valEqZero23
/-- 以 1 / (12 * (k : ℝ) ^ 2) 定义此量。 -/ def eCImpl (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)
/-- 以 (k : ℝ) ^ 2 + k 定义此量。 -/ def mvPolyGt (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k
/-- 根据条件分段定义 mvPolyBound。 -/ def mvPolyBound (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * mvPolyGt k) * (eCImpl k / (k : ℝ) ^ 2) ^ (s - j)
/-- 用乘方定义 intermediateFieldAux_2。 -/ def intermediateFieldAux_2 (k s : ℕ) : ℝ := mvPolyBound k s 1 * eCImpl k / (20 * (k : ℝ) ^ 2)
/-- 用和定义 intermediateFieldIoc。 -/ def intermediateFieldIoc (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * intermediateFieldAux_2 k s
/-- 用和式定义 intermediateFieldIoc_2。 -/
def intermediateFieldIoc_2 (k s j : ℕ) : ℝ := intermediateFieldAux_2 k s + mvPolyGt k * ∑ i ∈ Finset.Ioc j s, mvPolyBound k s i
/-- 以 ⌊mvPolyBound k s j * N⌋₊ 定义此量。 -/ def max6 (k s j : ℕ) (N : ℝ) : ℕ := ⌊mvPolyBound k s j * N⌋₊
/-- 用积定义 maxAux_7。 -/
def maxAux_7 (k s j G : ℕ) : ℝ := G * (mvPolyBound k s j - 2 * mvPolyBound k s (j - 1) - 4 * intermediateFieldAux_2 k s) - 4 * intermediateFieldAux_2 k s
/-- 以 max 0 (maxAux_7 k s j G) 定义此量。 -/ def maxIntermediateField (k s j G : ℕ) : ℝ := max 0 (maxAux_7 k s j G)
/-- 用和定义 intermediateFieldAux_14。 -/
def intermediateFieldAux_14 (k s j : ℕ) (γ' : ℝ) : ℝ := mvPolyBound k s j * γ' + intermediateFieldIoc k s j + intermediateFieldAux_2 k s
/-- 用商定义 intermediateFieldAux_7。 -/ def intermediateFieldAux_7 (k s : ℕ) : ℕ := ⌈(k : ℝ) / intermediateFieldAux_2 k s⌉₊
/-- 用arTuple2定义 gBA。 -/ def gBA (d n k s : ℕ) : ℕ := arTuple2 d n (intermediateFieldAux_7 k s)
/-- 用乘方定义 arTuple。 -/ def arTuple (k s j : ℕ) : ℝ := ((k : ℝ) ^ 2 / (3 * eCImpl k) + 2) ^ (j + 1) / (mvPolyBound k s 1 * eCImpl k)
end valEqZero23
/-- 以 gBA (Fintype.card ι) n k s 定义此量。 -/ def trEnd (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := gBA (Fintype.card ι) n k s
/-- 用ι定义 sgA。 -/ abbrev sgA (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit
/-- 为类型推断提供 DecidableEq 实例。 -/ noncomputable instance (priority := high) decAux_2 (ι κ φ : Type) (s : ℕ) : DecidableEq (sgA ι κ φ s) := Classical.decEq _
/-- 用和定义 elim6。 -/ abbrev elim6 (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))
/-- 用和定义 CardZModCond。 -/ abbrev CardZModCond (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (constantSizeC k)) × (Fin s → Fin (k * k * constantSizeC k + 1)) × (Fin s → φ → Fin (k + 1)) × (Fin s → φ → Bool)
section subgroupElim_2
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
/-- 用sgA定义 subgroupAux_11。 -/ def subgroupAux_11 : sgA ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n
variable {ι κ φ s k}
/-- 用商定义 maxSubgroup。 -/ def maxSubgroup (x : CardZModCond ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (constantSizeC k : ℝ≥0)
/-- 用sgA定义 subgroupAux_14。 -/ def subgroupAux_14 (x : CardZModCond ι φ s k) : sgA ι κ φ s → ℝ≥0
  | .inl l => maxSubgroup x l
  | .inr (.inr (.inr (.inl (_, l)))) => maxSubgroup x l
  | _ => 1
/-- 用商定义 subEvalEq。 -/ def subEvalEq (x : CardZModCond ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (constantSizeC k : ℝ)
variable (κ)
open Classical in
/-- 给出 subgroupAux_10 的逐点定义。 -/ def subgroupAux_10 (i : Fin s) : Finset (sgA ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True
open Classical in
/-- 给出 subgroupAux_29 的逐点定义。 -/ def subgroupAux_29 : Finset (sgA ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False
variable {κ}
variable (κ)
/-- 用atom定义 submodSubgroup_2。 -/
def submodSubgroup_2 (i : Fin s) : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) := .atom (.t (.inr (.inl i)) (subgroupAux_10 κ i) (intermediateFieldAux_2 k s))
open Classical in
/-- 给出 singleLe 的逐点定义。 -/ def singleLe (i : Fin s) : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) :=
  .sm45 (.atom (.t (.inr (.inr (i, fun _ => 0))) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s)))
    ((Finset.univ : Finset (ι → Fin (trEnd ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, g))) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s)))
/-- 用atom定义 natAddZeta。 -/
def natAddZeta : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) := .atom (.t (.inl ()) (subgroupAux_29 κ) (intermediateFieldAux_2 k s))
open Classical in
/-- 根据条件分段定义 subgroupAux_25。 -/
def subgroupAux_25 (x : CardZModCond ι φ s k) (i : Fin s) : sgA ι κ φ s → ℝ≥0 := fun l => if l ∈ subgroupAux_10 κ i then subgroupAux_14 x l else 0
open Classical in
/-- 给出 subgroupElim_4 的逐点定义。 -/ def subgroupElim_4 (x : CardZModCond ι φ s k) (i : Fin s) (Pre : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) :
    SmRules (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)) where
  z := .inr (.inl i)
  T := subgroupAux_10 κ i
  θ := intermediateFieldAux_2 k s
  ω := subgroupAux_25 κ x i
  γ := intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := maxIntermediateField k s (i + 1) (x.2.2.1 i f), P := Pre ⊓ singleLe κ n i ⊓ natAddZeta κ n }
/-- 用ℕ定义 subgroupElim_3。 -/ def subgroupElim_3 (x : CardZModCond ι φ s k) : ℕ → sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))
  | 0 => natAddZeta κ n
  | j + 1 => if h : j < s then subgroupElim_3 x j ⊓ (subgroupElim_4 κ n x ⟨j, h⟩ (subgroupElim_3 x j)).K (.inl ()) else subgroupElim_3 x j
/-- 用subgroupElim_4定义 sgElim。 -/ def sgElim (x : CardZModCond ι φ s k) (i : Fin s) : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) :=
  (subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).K (.inl ())
variable (ι φ s k)
open Classical in
/-- 给出 subgroupElim_2 的逐点定义。 -/ def subgroupElim_2 (x : CardZModCond ι φ s k) : FinRules where
  ι := sgA ι κ φ s
  V := elim6 ι s (trEnd ι n s k)
  fin := inferInstance
  dec := decAux_2 ι κ φ s
  k := constantSizeC k
  n := n
  dep := subgroupAux_11 ι κ φ n s
  τ := subgroupAux_14 x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)
open Classical in
/-- 用Finset.univ定义 univToList_3。 -/ def univToList_3 : List FinRules := (Finset.univ : Finset (CardZModCond ι φ s k)).toList.map (subgroupElim_2 ι κ φ n s k)
end subgroupElim_2
section valBd9
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
/-- 用elim6定义 eisensteinSeriesUpperHalfPlane。 -/ def eisensteinSeriesUpperHalfPlane (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => eval z (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => (g m : ℤ)
    | .inr (.inl c) => eval (fun m => (g m : ℤ)) (ρ c)
    | .inr (.inr (.inl (j, f))) => eval (fun m => (g m : ℤ)) (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then (g m : ℤ) else 0
    | .inr (.inr (.inr (.inr _))) => 0
/-- 以 ⟨(.inl v.1.1, v.1.2), v.2⟩ 定义此量。 -/ def elimInrSubgroup (n : ℕ) (v : inrE (fun _ : ι => n)) : inrE (subgroupAux_11 ι κ φ n s) := ⟨(.inl v.1.1, v.1.2), v.2⟩
/-- 用rename定义 supId。 -/
def supId (p : ℕ) [Fact p.Prime] (n : ℕ) : psIdl (ResGeo.PFC p) (fun _ : ι => n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s) :=
  rename (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n)
end valBd9
end Arithmetic.ConstTuple
end
end

section -- P.M44652
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 以 1 + Real.log |(discr F : ℝ)| 定义此量。 -/ def logDiscr_7 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|
/-- 以 16 * (d + 1) ^ 3 定义此量。 -/ def primitiveElementConstant (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
/-- 以 16 * (d + 2) ^ 5 定义此量。 -/ def normFormConstant (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
/-- 以 128 * (k + 2) ^ 2 * (d + 2) ^ 5 定义此量。 -/ def kappa1 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
/-- 用乘方定义 blockSize。 -/ def blockSize (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k)
/-- 以 1 / (20 * (k : ℝ) ^ 2) 定义此量。 -/ def arithmeticAux_66 (k : ℕ) : ℝ := 1 / (20 * (k : ℝ) ^ 2)
/-- 用线性估计证明 1 ≤ logDiscr_7 F。 -/ theorem oneLeLogDiscr (F : Type) [Field F] [NumberField F] : 1 ≤ logDiscr_7 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr_7
  linarith
/-- 证明 blockSize k 为正。 -/ theorem blockSizePos (k : ℕ) : 0 < blockSize k := by
  unfold blockSize primitiveElementConstant
  positivity
/-- 逐步推得 k ^ 2 ≤ blockSize k。 -/ theorem powLeBlockSize (k : ℕ) : k ^ 2 ≤ blockSize k := by
  unfold blockSize
  have h1 : k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
  have h2 : 1 ≤ kappa1 k k + normFormConstant k + primitiveElementConstant k := by
    have : 0 < primitiveElementConstant k := by unfold primitiveElementConstant; positivity
    omega
  calc k ^ 2 ≤ (k + 1) ^ 2 * 1 := by rw [mul_one]; exact h1
    _ ≤ 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k) := Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num)) h2
/-- 将 rank、monic 等组织成一组数据。 -/ structure NumFieldPolyRankNullData (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) : Prop where
  rank : Module.finrank ℚ F = d
  monic : f.Monic
  hNatDegreeEqD : f.natDegree = d
  root : Polynomial.aeval θ f = 0
  indep : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))
  norm2 : ∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ
  ne : Δ ≠ 0
  hPrimitiveElementConstantBound : intHt Δ ≤ primitiveElementConstant d * logDiscr_7 F
  hCoeffLePrimitiveElementConstant : ∀ i, intHt (f.coeff i) ≤ primitiveElementConstant d * logDiscr_7 F
  hθ : Real.log (max 1 (house (θ : F))) ≤ primitiveElementConstant d * logDiscr_7 F
  coord : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)
  hLogBound_22 : ∀ x a, intHt (co x a) ≤ Real.log (max 1 (house (x : F))) + primitiveElementConstant d * logDiscr_7 F
/-- 给出 evalNe2 的逐点定义。 -/ def evalNe2 {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))
/-- 根据条件分段定义 mvPolyAux_367。 -/ def mvPolyAux_367 {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (z : ι → 𝓞 F) (u : ℕ → ι) (j : ℕ) : MvPolynomial (ι × Fin d) ℤ :=
  C (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) * rename (fun a => (u j, a)) Nf
/-- 规定多元多项式所需满足的全称条件。 -/ def NullSubfieldCond_2 (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] (n s k' : ℕ) (ρ' : κ → MvPolynomial ι ℤ)
    (τ' : ι → ℝ) (γ' : ℕ → ℝ) (u' : ℕ → MvPolynomial ι ℤ) (g : ℕ → ℕ) (z' : ι → ℤ) : Prop :=
  ∀ G ∈ null (φ := Unit) p (ResGeo.PFC p) n k' (fun i => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ' i)) τ' γ'
      (fun j _ => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u' j)) ^ g j) s, ev (ResGeo.PFC p) (fun _ : ι => n) (wittVec2 p (ResGeo.PFC p) z') G = 0
/-- 规定维特向量所需满足的全称条件。 -/ def NullSubfieldCond_5 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (n s k : ℕ) (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop := ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResGeo.PFC p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s, ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0
end Arithmetic
end
end

section -- P.M38318
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
/-- 规定多元多项式所需满足的全称条件。 -/ def C2Impl : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], arTuple2 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : psIdl K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ smDep p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arTuple2 d n M) → Q ∈ smDep4 dep K (wittVec2 p K fun l => eval ω (Ξ l)) (valLtOne2 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ smDep4 dep K (wittVec2 p K fun l => eval z (Ξ l)) (valLtOne2 T) θ'
/-- 规定乘方所需满足的全称条件。 -/ def MatrixIntermediateFieldCond_3 : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → arTuple4 l M ≤ arTuple4 l' M') ∧
  ∀ l M, arTuple4 l M ≤ (8 * M + 8) ^ (3 ^ l)
end Arithmetic.ConstTuple
end
end

section -- P.M35376
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
/-- 规定乘方所需满足的全称条件。 -/ def PrimeDepCond_5 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' → smDep4 dep (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) y) (valLtOne2 T) θ ≤
    smDep4 dep (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) y') (valLtOne2 T') θ
end Arithmetic.ConstTuple
end
end
