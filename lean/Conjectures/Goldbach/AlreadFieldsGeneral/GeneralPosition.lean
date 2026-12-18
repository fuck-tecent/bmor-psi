import Conjectures.Goldbach.AlreadFieldsGeneral.ScaleRegimes
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M41727 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
namespace sm6
variable {α β γ : Type}
section ihAux_4
variable {L : Type*} [Lattice L] (f : α → L)
/-- 用归纳法证明属于给定集合。 -/
theorem ForAllA.evalBd2 {S : Set L} (hs : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) (hi : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) {x : sm6 α}
    (hx : x.ForAllA fun a => f a ∈ S) : x.eval f ∈ S := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact hs _ (ih hx.1) _ (ih' hx.2)
  | inf x y ih ih' => exact hi _ (ih hx.1) _ (ih' hx.2)
/-- 用归纳法证明sm118恒等式。 -/
theorem submEq_52 (g : α → sm6 β) (x₀ : sm6 α) (l : List (sm6 α)) :
    (sm118 x₀ l).accCard g = sm118 (x₀.accCard g) (l.map (accCard g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (inf _) ih
end ihAux_4
end sm6
/-- 取InrD为Option (Fin 6 × Fin n)。 -/
abbrev InrD (n : ℕ) := Option (Fin 6 × Fin n)
/-- 定义submatId的取值规则。 -/
def InrD.submatId {n : ℕ} : InrD n → Fin 7
  | none => 6
  | some q => q.1.castSucc
/-- 定义matDep的取值规则。 -/
def InrD.matDep {n : ℕ} : InrD n → ℕ
  | none => 0
  | some q => q.2
/-- 取mat2为InrD n × Bool。 -/
abbrev mat2 (n : ℕ) := InrD n × Bool
/-- 取sm3为mat2 n × Fin n → ℝ≥0。 -/
abbrev sm3 (n : ℕ) := mat2 n × Fin n → ℝ≥0
/-- 定义column的取值规则。 -/
def column {A M : Type} [SMul A M] [Add M] {n : ℕ} (y : Pt A) (E : mat2 n → M) : mat2 n → M
  | (β, false) => E (β, false) + y β.submatId • E (β, true)
  | (β, true) => E (β, true)
/-- 按条件分段定义wt。 -/
def wt {n : ℕ} (s t : InrD n → ℝ≥0) : sm3 n := fun q =>
  if (q.2 : ℕ) = q.1.1.matDep then (if q.1.2 then t q.1.1 else s q.1.1) else 0
/-- 逐点定义o097893。 -/
def o097893 (n : ℕ) (T : Finset (Fin 7)) : ℕ := (Finset.univ.filter fun β : InrD n => β.submatId ∈ T).card
/-- 汇集y、s等数据。 -/
structure DepTight (V : Type) (n : ℕ) where
  y : V
  s : InrD n → ℝ≥0
  t : InrD n → ℝ≥0
  β : ℝ
/-- 取map为⟨f x.y, x.s, x.t, x.β⟩。 -/
def DepTight.map {V V' : Type} {n : ℕ} (f : V → V') (x : DepTight V n) : DepTight V' n := ⟨f x.y, x.s, x.t, x.β⟩
/-- 要求x.s不等。 -/
def DepTight.ElimInr2 {V : Type} {n : ℕ} (x : DepTight V n) : Prop := x.s ≠ 0 ∨ x.t ≠ 0
/-- 由column构造prodGt2。 -/
def prodGt2 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} (ζ : Ultralimits.BotCases W n)
    (E : mat2 n → Ultralimits.MSS → ZMod (p ^ n)) (σ : ℝ) (x : DepTight (Pt (ZMod (p ^ n))) n) : W.M.Sub Unit :=
  (ζ (column x.y E) (wt x.s x.t)).step (x.β * σ)
/-- 记录IhCases的组成与约束。 -/
inductive IhCases (V : Type)
  | t (z : V) (T : Finset (Fin 7)) (θ : ℝ)
  | c (ω : Fin 7 → ℝ≥0) (γ : ℝ)
/-- 定义map的取值规则。 -/
def IhCases.map {V V' : Type} (f : V → V') : IhCases V → IhCases V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ
/-- 定义SrLam的取值规则。 -/
def IhCases.SrLam {V : Type} : IhCases V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ
namespace UFRep
variable (s : UFRep) (n : ℕ) {V : Type} [Zero V]
/-- 组合各分量定义intE。 -/
def intE (β : InrD n) (α : ℝ) : DepTight V n := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
/-- 逐点定义evRange。 -/
def evRange (ω : Fin 7 → ℝ≥0) (γ : ℝ) : DepTight V n := ⟨0, 0, fun β => ω β.submatId, γ * s.N⟩
/-- 按条件分段定义opTgt。 -/
def opTgt (z : V) (T : Finset (Fin 7)) (θ : ℝ) : DepTight V n :=
  ⟨z, fun β => if β.submatId ∈ T then 1 else 0, 0, o097893 n T * s.A - θ * s.N⟩
/-- 逐点定义M。 -/
def M : sm6 (DepTight V n) :=
  .sm118 (.atom (intE n none s.A)) ((Finset.univ : Finset (InrD n)).toList.map fun β =>
    .atom (intE n β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩)
/-- 逐点定义psIdl。 -/
def psIdl : sm6 (DepTight V n) :=
  s.M n ⊓ .sm45 (.atom (s.evRange n 1 1)) ((Finset.univ : Finset (InrD n)).toList.map fun β =>
    .atom (intE n β (s.A + s.ε * s.N)))
/-- 定义S的取值规则。 -/
def S : IhCases V → sm6 (DepTight V n)
  | .t z T θ => (s.M n ⊓ .atom (s.opTgt n z T θ)) ⊔ s.psIdl n
  | .c ω γ => (s.M n ⊓ .atom (s.evRange n ω γ)) ⊔ s.psIdl n
end UFRep
end APF.PPM
end
end

/- P.M57832 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits
/-- 用幂运算定义primeSubm。 -/
abbrev primeSubm := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ℝ →
  sm6 (IhCases (Pt (ZMod (p ^ n)))) → sm6 (IhCases (Pt (ZMod (p ^ n)))) → ℝ
/-- 由Fact构造mat7。 -/
abbrev mat7 := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ), BotCases W n → ℝ → Prop
/-- 取ackMem为{0, 1, 4, 5, 6}。 -/
def ackMem : Finset (Fin 7) := {0, 1, 4, 5, 6}
/-- 定义univToList_2的取值规则。 -/
def univToList_2 {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → A) : Pt A :=
  ![z 0, z 1, z 0, z 1, 0, 0, ![z 0, z 1, z 0 + z 1] v]
/-- 逐点定义normLePow。 -/
def normLePow (d B : ℕ) : List (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d → Fin (B + 1))).toList.map fun z i => ((z i : ℕ) : ℤ)
/-- 逐点定义up。 -/
def up (A : Type) [IntCast A] (x : sm6 (IhCases (Pt ℤ))) : sm6 (IhCases (Pt A)) :=
  x.map (IhCases.map fun z l => (z l : A))
/-- 汇集n、r₀等数据。 -/
structure FrameElim where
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
/-- 取expEq_19为![0, 0, 0, 0, 1, 1, 1]。 -/
def expEq_19 : Fin 7 → ℝ≥0 := ![0, 0, 0, 0, 1, 1, 1]
/-- 由c.hZeroGe构造w₁。 -/
def w₁ : Fin 7 → ℝ≥0 := ![c.hZeroGe, c.signType3, 0, 0, 0, 0, 0]
/-- 由c.hZeroGe构造w₂。 -/
def w₂ : Fin 7 → ℝ≥0 := ![c.hZeroGe, c.signType3, c.hZeroGe, c.signType3, 0, 0, 0]
/-- 取h为.atom (.c expEq_19 c.θ)。 -/
def h {V : Type} : sm6 (IhCases V) := .atom (.c expEq_19 c.θ)
/-- 取o为.atom (.t 0 {6} γ)。 -/
def o (γ : ℝ) : sm6 (IhCases (Pt ℤ)) := .atom (.t 0 {6} γ)
/-- 逐点定义a。 -/
def a (v : Fin 3) (e : ℕ) : sm6 (IhCases (Pt ℤ)) :=
  .sm45 (.atom (.t (sig v e 0) ackMem (5 * c.θ))) ((normLePow 3 c.B).map fun z => .atom (.t (sig v e z) ackMem (5 * c.θ)))
/-- 逐点定义d。 -/
def d (v : Fin 3) : sm6 (IhCases (Pt ℤ)) :=
  .sm45 (.atom (.t (univToList_2 v 0) Finset.univ (3 * c.θ)))
    ((normLePow 2 c.B).map fun z => .atom (.t (univToList_2 v z) Finset.univ (3 * c.θ)))
open Classical in
/-- 逐点定义types。 -/
def types : Finset (Fin 3 × ℕ) := (Finset.univ ×ˢ Finset.Icc 1 (c.r₀ ^ 2)).filter fun q => 0 < c.g q.2
/-- 逐点定义k₁。 -/
def k₁ : sm6 (IhCases (Pt ℤ)) :=
  .sm45 (c.h ⊔ .atom (.c c.w₁ c.γ₁)) (c.types.toList.map fun q => c.a q.1 q.2 ⊓ o (c.g q.2 + 4 * c.θ))
/-- 逐点定义k₂。 -/
def k₂ : sm6 (IhCases (Pt ℤ)) :=
  .sm45 (c.h ⊔ .atom (.c c.w₂ c.γ₂)) ([1, 2].map fun v => c.k₁ ⊓ c.d v ⊓ o (c.g₂ + 2 * c.θ))
/-- 汇集free、zMod_182等数据。 -/
structure DualDualConeCondFreeRingData (D : primeSubm) (p : ℕ) [Fact p.Prime] (N : ℝ) : Prop where
  free : ∀ (z z' : Pt (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, z l = z' l) → 0 ≤ θ' →
    D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T θ')) = 0
  zMod_182 : ∀ (z z' : Pt (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) →
    0 ≤ θ' → D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T (θ' + c.θ)) ⊔ c.h) = 0
  hAtomEqZero : ∀ q ∈ c.types, ∀ z, D p c.n N (.atom (.t (sig q.1 q.2 z) ackMem (4 * c.θ))) (up _ (c.a q.1 q.2)) = 0
  hAtomEqZero_2 : ∀ v z, D p c.n N (.atom (.t (univToList_2 v z) Finset.univ (2 * c.θ))) (up _ (c.d v)) = 0
  zModIsUnit_2 : ∀ x y : ZMod (p ^ c.n), IsUnit y → IsUnit (x + y) →
    c.primrecGtUnpair2 ≤ D p c.n N (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ c.θ)) (up _ c.k₂)
end FrameElim
/-- 要求所需的C存在。 -/
def SignTypeCond_3 (D : primeSubm) : Prop :=
  ∃ C : ℝ, ∀ (r₀ : ℕ) (L : ℝ) (hZeroGe signType3 : ℝ≥0), 1 ≤ r₀ → hZeroGe ≤ 3 / 5 → 1 / 2 ≤ signType3 → signType3 ≤ 3 / 5 →
    ∃ (c : FrameElim) (T Λ N₀ P₀ : ℝ), c.r₀ = r₀ ∧ c.hZeroGe = hZeroGe ∧ c.signType3 = signType3 ∧ 0 < c.n ∧ 0 < T ∧ L ≤ Λ ∧ 0 < c.θ ∧ 0 < c.primrecGtUnpair2 ∧
      (∀ e : ℕ, 1 ≤ e → e ≤ r₀ ^ 2 → T * ((e - 1) * Λ - C * e) ≤ c.g e) ∧
      0 ≤ c.γ₁ ∧ c.γ₁ ≤ T * ((hZeroGe + signType3) * Λ + C) ∧ 0 ≤ c.γ₂ ∧ c.γ₂ < c.g₂ ∧
      ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), P₀ ≤ p → N₀ ≤ N → N ^ 3 ≤ p → c.DualDualConeCondFreeRingData D p N
/-- 要求所需的s存在。 -/
def SubmForAllDataCond_2 (X : mat7) (D : primeSubm) : Prop :=
  ∀ (n : ℕ) {V : Type} (𝒲 : List (sm6 (IhCases V) × sm6 (IhCases V))) (η : ℝ), 0 < n →
    (∀ q ∈ 𝒲, q.1.ForAllA IhCases.SrLam ∧ q.2.ForAllA IhCases.SrLam) → 0 < η →
    ∃ (s : UFRep) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (σ : ℝ)
      (E : mat2 n → MSS → ZMod (p ^ n)) (y : V → Pt (ZMod (p ^ n))),
      X p W n ζ (σ ^ 2) → LocU (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      let val := fun x : sm6 (DepTight (Pt (ZMod (p ^ n))) n) => x.eval (prodGt2 ζ E σ)
      let primesAux_25 := RLat.rel (val (s.M n)) (val (s.psIdl n))
      v₀ ≤ primesAux_25 ∧ ∀ q ∈ 𝒲,
        |RLat.rel (val ((q.1.map (IhCases.map y)).accCard (s.S n))) (val ((q.2.map (IhCases.map y)).accCard (s.S n))) -
          primesAux_25 * D p n (s.N * σ) (q.1.map (IhCases.map y)) (q.2.map (IhCases.map y))| ≤ η * primesAux_25
/-- 要求R.FilterExp2等条件同时成立。 -/
def IntLog (R : UFTopUnif) (τ : Fin 7 → ℝ≥0) (x : Pt unifOnA) : Prop :=
  ∀ l, R.FilterExp2 (x l) ∧ R.logLeRk2 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l
/-- 逐点定义rkBd。 -/
def rkBd (i m : ℕ) (x : Pt unifOnA) : Pt (ZMod m) := fun l => (x l i : ZMod m)
/-- 汇集𝔏、val等数据。 -/
structure TightFamily (X : mat7) (R : UFTopUnif) (τ : Fin 7 → ℝ≥0) : Type 1 where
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
  valLeAdd2 : ∀ u g z S', (valSr.fin u).SrLam R → 0 ≤ g → IntLog R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ixA u g (S₁ ⊔ S₂) S' ≤ ixA u g S₁ S' + ixA u g S₂ S'
  valLeAdd : ∀ u g z S, (valSr.fin u).SrLam R → 0 ≤ g → IntLog R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ixA u g S (S₁ ⊓ S₂) ≤ ixA u g S S₁ + ixA u g S S₂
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
  exists_ne_zero_ne_one : Tendsto σ R.filterPrimes atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.filterPrimes, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : sm6 (DepTight (Pt unifOnA) R.n), x.ForAllA (fun a => IntLog R τ a.y ∧ a.ElimInr2) →
    x'.ForAllA (fun a => IntLog R τ a.y ∧ a.ElimInr2) →
    Tendsto (fun p : ℕ × Nat.Primes => RLat.rel ((x.map (DepTight.map (rkBd p.1 _))).eval (prodGt2 (ζ p) (E p) (σ p)))
      ((x'.map (DepTight.map (rkBd p.1 _))).eval (prodGt2 (ζ p) (E p) (σ p)))) R.filterPrimes (𝓝 (RLat.rel (x.eval val) (x'.eval val)))
/-- 给出CRL的实例。 -/
instance {X : mat7} {R : UFTopUnif} {τ : Fin 7 → ℝ≥0} (W : TightFamily X R τ) : CRL W.𝔏 := W.rk
/-- 要求Nonempty。 -/
def TightCond (X : mat7) : Prop :=
  ∀ (R : UFTopUnif) (τ : Fin 7 → ℝ≥0), 0 < R.n → (∀ l, 0 < τ l ∧ τ l < 2 ∧ ∃ q : ℚ, (τ l : ℝ) = q) → Nonempty (TightFamily X R τ)
end APF.PPM
end
end

/- P.M61107 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
namespace APF.PPM
/-- 逐点定义matrixAux_219。 -/
def matrixAux_219 : mat7 := fun _ _ _ _ _ ζ κ => ValMvP ζ κ
end APF.PPM
end

/- P.M01690 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
variable {p K m} {r : ℕ} {l T T' s s' δ δ' : ℝ} {P P' : psIdl K (depA 2 (m + 1))}
omit [Fact p.Prime] in
/-- 由定义得属于sm101。 -/
private theorem smIffSupp {Q : psIdl K (depA 3 (m + 1))} :
    Q ∈ sm101 p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := Iff.rfl
omit [Fact p.Prime] in
/-- 由smIffSupp.2推出属于sm101。 -/
private theorem qMemSm {Q : psIdl K (depA 3 (m + 1))} (h : Q ∈ sm101 p K m s) (hs : s' ≤ s) :
    Q ∈ sm101 p K m s' :=
  smIffSupp.2 fun a ha => hs.trans (smIffSupp.1 h a ha)
omit [Fact p.Prime] in
/-- 由smIffSupp.2推出属于sm101。 -/
private theorem qMemSubm_3 (Q : psIdl K (depA 3 (m + 1))) (hs : s ≤ 0) : Q ∈ sm101 p K m s :=
  smIffSupp.2 fun _ _ => hs.trans (by positivity)
omit [Fact p.Prime] in
/-- 改写后证明属于sm101。 -/
private theorem mulMemSubm_9 {Q R : psIdl K (depA 3 (m + 1))} (h : Q ∈ sm101 p K m s) (h' : R ∈ sm101 p K m s') :
    Q * R ∈ sm101 p K m (s + s') := by
  refine smIffSupp.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := suppEqAdd ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (smIffSupp.1 h b hb) (smIffSupp.1 h' c hc)
/-- 由depIffSupp.2推出属于smDep。 -/
private theorem depBound {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : psIdl K dep}
    (h : Q ∈ smDep p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hγ
/-- 化简后证明属于smDep。 -/
private theorem depMembership_2 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  simpa using powDep (p := p) (ω := ω) (γ := 0) (Q := (0 : psIdl K dep)) (zero_mem _) 0
/-- 由degNonneg推出idlEqP非负。 -/
private theorem valNonneg32 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) : 0 ≤ idlEqP p 1 a :=
  degNonneg (fun _ => zero_le_one) a
/-- 由线性关系推出属于sm122。 -/
private theorem pMemSubm_8 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ sm122 p K m v e g) (hg : g' ≤ g) :
    P ∈ sm122 p K m v e g' :=
  smIffSig.2 fun I => qMemSm (smIffSig.1 h I) (by linarith)
/-- 由线性关系推出属于sm122。 -/
private theorem pMemSubm_6 (v : Fin 3) (e : ℕ) (P : psIdl K (depA 2 (m + 1))) : P ∈ sm122 p K m v e 0 := by
  refine smIffSig.2 fun I => qMemSubm_3 _ ?_
  have : 0 ≤ ((e : ℝ) + m + 1) * idlEqP p 1 I := mul_nonneg (by positivity) (valNonneg32 I)
  linarith
/-- 整理多项式得属于sm122。 -/
theorem mulMemSubm_18 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ sm122 p K m v e g) (h' : P' ∈ sm122 p K m v e g') :
    P * P' ∈ sm122 p K m v e (g + g') := by
  refine smIffSig.2 fun I => ?_
  rw [mulEqHasAntidiagonal, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  have hI : idlEqP p 1 I = idlEqP p 1 q.1 + idlEqP p 1 q.2 := by
    rw [← mLeAdd, Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  rw [map_mul]
  refine qMemSm (mulMemSubm_9 (smIffSig.1 h q.1) (smIffSig.1 h' q.2)) (le_of_eq ?_)
  rw [hI]; ring
/-- 改写后证明属于sm14。 -/
theorem addMemSubm_7 : (1 : psIdl K (depA 2 (m + 1))) ∈ sm14 p K m r l 0 s := by
  refine pMemSm.2 ⟨fun i => ?_, fun v e _ _ => ?_⟩
  · rw [zero_mul]; exact depMembership_2
  · rw [zero_mul]; exact pMemSubm_6 v e 1
/-- 改写后证明属于sm14。 -/
theorem mulMemSubm_24 (h : P ∈ sm14 p K m r l T s) (h' : P' ∈ sm14 p K m r l T' s) : P * P' ∈ sm14 p K m r l (T + T') s := by
  obtain ⟨hd, hvAux⟩ := pMemSm.1 h
  obtain ⟨hd', hv'⟩ := pMemSm.1 h'
  refine pMemSm.2 ⟨fun i => ?_, fun v e he torsionPoints_2 => ?_⟩
  · rw [add_mul]; exact mulDep (hd i) (hd' i)
  · rw [add_mul]; exact mulMemSubm_18 (hvAux v e he torsionPoints_2) (hv' v e he torsionPoints_2)
/-- 由多项式不等式推出属于sm14。 -/
theorem submMembership_23 (h : P ∈ sm14 p K m r l T s) {I : ProjH (depA 2 (m + 1))} (hI : 2 * (m + 1) * idlEqP p 1 I ≤ T) :
    D p K I P ∈ sm14 p K m r l T (s + 1) := by
  obtain ⟨hd, hvAux⟩ := pMemSm.1 h
  have hI0 : 0 ≤ idlEqP p 1 I := valNonneg32 I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  refine pMemSm.2 ⟨fun i => depBound (depMem I (hd i)) ?_, fun v e he torsionPoints_2 => pMemSubm_8 (smMem31 (hvAux v e he torsionPoints_2) I) ?_⟩
  · have : 0 ≤ idlEqP p (valLtOne2 {i}) I := degNonneg (fun l => by unfold valLtOne2; split_ifs <;> norm_num) I
    linarith
  · have heAux : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2     * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) *     idlEqP p 1 I ≤ 2 * (m + 1) * e * idlEqP p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * idlEqP p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    linarith
/-- 由线性关系推出sm14的上界。 -/
theorem submBound_33 (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    sm14 p K m r l T' s ≤ sm14 p K m r l T (s + 1) := by
  intro P h
  obtain ⟨hdegAux, hvAux⟩ := pMemSm.1 h
  refine pMemSm.2 ⟨fun i => depBound (hdegAux i) ?_, fun v e he torsionPoints_2 => pMemSubm_8 (hvAux v e he torsionPoints_2) ?_⟩
  · have : T' * (l + s) ≤ T * (l + s) := mul_le_mul_of_nonneg_right hT (by linarith)
    linarith
  · have heAux : (1 : ℝ) ≤ e := by exact_mod_cast he
    have h1 : (T - T') * l * (e -     1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right hd (by linarith)
    have h2 : 0 ≤ (T - T') * s * e    := mul_nonneg (mul_nonneg (by linarith) hs) (by linarith)
    linarith
/-- 由线性关系推出sm14的上界。 -/
theorem submLeAdd : sm14 p K m r l T s ≤ smDep p _ K 1 (2 * (T * (l + s))) := by
  intro P h
  obtain ⟨hd, -⟩ := pMemSm.1 h
  refine depIffSupp.2 fun a ha => ?_
  have hsum : idlEqP p 1 a = idlEqP p (valLtOne2 {0}) a + idlEqP p (valLtOne2 {1}) a := by
    simp [depE, valLtOne2, Fin.sum_univ_two]
  have h0 := depIffSupp.1 (hd 0) a ha
  have h1 := depIffSupp.1 (hd 1) a ha
  linarith
variable (p m) in
/-- 按条件分段定义depAux_41。 -/
private def depAux_41 (v : inrE (depA 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2
omit [Fact p.Prime] in
/-- 分情形证明WVD.AnalyticAtH。 -/
private theorem univGt (σ : ℤ) (t : Fin 3) :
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
/-- 整理多项式得WVD.AnalyticAtH。 -/
private theorem univSig (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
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
/-- 由线性关系推出Finsupp.weight恒等式。 -/
private theorem finsuppEqSum_12 {v : Fin 3} {e : ℕ} {a : ProjH (depA 2 (m + 1))} {c : K}
    {b : ProjH (depA 3 (m + 1))} (hb : b ∈ (ev K _ (sigA p K m v e) (monomial a c)).support) :
    Finsupp.weight (depAux_41 p m) b = ∑ i, (domDeg p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (depAux_41 p m) b ≤ σ * ∑ i, (domDeg p a i : ℤ) := by
    intro σ
    have htRank : ev K _ (sigA p K m v e) (monomial a c) ∈
        (WVD.mvP14 K fun v => σ * depAux_41 p m v).F (σ * ∑ i, (domDeg p a i : ℤ)) := by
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
/-- 整理多项式得所需的a存在。 -/
private theorem finsuppEq_32 {v : Fin 3} {e : ℕ} {I : ProjH (depA 2 (m + 1))} {b : ProjH (depA 3 (m + 1))}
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
/-- 改写后证明属于sm122。 -/
private theorem pMemSubm_5 {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ sm122 p K m v e g)
    (hP : ∀ a ∈ P.support, idlEqP p 1 a = γ) (hP' : ∀ a ∈ P'.support, idlEqP p 1 a ≠ γ) : P ∈ sm122 p K m v e g := by
  refine smIffSig.2 fun I => smIffSupp.2 fun b hb => smIffSupp.1 (smIffSig.1 h I) b ?_
  have hb' : b ∉ (ev K _ (sigA p K m v e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := finsuppEq_32 hb
    obtain ⟨a', ha', hd'⟩ := finsuppEq_32 hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb
/-- 改写后证明所需的P₁存在。 -/
theorem submDistinct (h : P ∈ sm14 p K m r l T s) (h0 : P ≠ 0) :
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
  refine ⟨P₁, idlEqP p 1 a₀, fun hz => ?_, pMemSm.2 ⟨fun i => ?_, fun v e he torsionPoints_2 => ?_⟩,
    depIffSupp2.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  · exact depIffSupp.2 fun a ha => depIffSupp.1 (hd i) a (hsupp a ha).2
  · refine pMemSubm_5 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hrestA
    rw [add_sub_cancel]
    exact hvAux v e he torsionPoints_2
/-- 整理多项式得属于sm123。 -/
theorem mulMemSubm_25 (h : P ∈ sm123 p K m r l T s δ) (h' : P' ∈ sm123 p K m r l T' s δ') :
    P * P' ∈ sm123 p K m r l (T + T') s (δ + δ') := by
  have hmul : sm123 p K m r l T s δ * sm123 p K m r l T' s δ' ≤ sm123 p K m r l (T + T') s (δ + δ') := by
    rw [sm123, sm123, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨Q, hQ, A, hA, rfl⟩, _, ⟨Q', hQ', A', hA', rfl⟩, rfl⟩
    exact ⟨Q * Q', mulMemSubm_24 hQ hQ', A * A', mulDep hA hA', by ring⟩
  exact hmul (Submodule.mul_mem_mul h h')
/-- 用归纳法证明属于sm123。 -/
theorem powMemSubm_8 (h : P ∈ sm123 p K m r l T s δ) (k : ℕ) : P ^ k ∈ sm123 p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, addMemSubm_7, 1, depMembership_2, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact mulMemSubm_25 ih h
/-- 由定义得sm123的上界。 -/
theorem submBound_40 (h : sm14 p K m r l T s ≤ sm14 p K m r l T' s') (hδ : δ ≤ δ') :
    sm123 p K m r l T s δ ≤ sm123 p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨Q, hQ, A, hA, rfl⟩
  exact ⟨Q, h hQ, A, depBound hA hδ, rfl⟩
end APF.PPM.WCP
end
end

/- P.M34780 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
noncomputable section
namespace APF.PPM.WCP.XNeZeroWt
open MvPolynomial
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}
variable (K m) in
/-- 按条件分段定义totalDegreeEqAeval_2。 -/
def totalDegreeEqAeval_2 : psIdl K (depA 3 (m + 1)) →ₐ[K] (psIdl K (depA 3 (m + 1)))[X] :=
  aeval fun v => if v = succPos m then Polynomial.X else Polynomial.C (X v)
/-- 用归纳法证明求值恒等式。 -/
theorem evalEqQ (Q : psIdl K (depA 3 (m + 1))) : (totalDegreeEqAeval_2 K m Q).eval (X (succPos m)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [totalDegreeEqAeval_2]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, totalDegreeEqAeval_2, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]
/-- 用反证法证明succPos的上界。 -/
theorem mLeSuccPos_2 {Q : psIdl K (depA 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ totalDegreeEqAeval_2 K m Q)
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
/-- 由FractionRing构造BindD。 -/
abbrev BindD : Type := FractionRing (psIdl K (depA 3 (m + 1)))
variable (K m) in
/-- 由Polynomial.mapAlgHom构造polynomialMapAlgHom。 -/
def polynomialMapAlgHom : psIdl K (depA 3 (m + 1)) →ₐ[K] (BindD K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (psIdl K (depA 3 (m + 1))) (BindD K m))).comp (totalDegreeEqAeval_2 K m)
/-- 由定义得polynomialMapAlgHom恒等式。 -/
theorem algebraMapEq_224 (Q : psIdl K (depA 3 (m + 1))) : polynomialMapAlgHom K m Q = (totalDegreeEqAeval_2 K m Q).map (algebraMap _ (BindD K m)) := rfl
/-- 改写后证明succPos的上界。 -/
theorem mLeSuccPos {Q : psIdl K (depA 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ polynomialMapAlgHom K m Q)
    {a : ProjH (depA 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (succPos m) := by
  refine mLeSuccPos_2 ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (BindD K m)) (IsFractionRing.injective _ _) (Polynomial.monic_X_pow M),
    Polynomial.map_pow, Polynomial.map_X]
  exact h
/-- 改写后证明系数恒等式。 -/
theorem aevalEqEqSuccPos_3 {S : Type} [CommRing S] (φ : psIdl K (depA 3 (m + 1)) →+* S) (l : Fin 3) :
    (Pt.map φ (aevalId p (depA 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  rw [Pt.map, WittVector.map_coeff, aevalId, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]
/-- 改写后证明polynomialMapAlgHom恒等式。 -/
theorem succPosEqPoly : polynomialMapAlgHom K m (X (succPos m)) = Polynomial.X := by
  rw [algebraMapEq_224, totalDegreeEqAeval_2, aeval_X, ite_eq_left rfl, Polynomial.map_X]
/-- 改写后证明求值非零。 -/
theorem evalNeZero_16 {v : inrE (depA 3 (m + 1))} (hvAux : v ≠ succPos m) : (polynomialMapAlgHom K m (X v)).eval 0 ≠ 0 := by
  rw [algebraMapEq_224, totalDegreeEqAeval_2, aeval_X, ite_eq_right hvAux, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)
/-- 改写后证明乘积的上界。 -/
theorem addLeSuccPos [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : psIdl K (depA 2 (m + 1))}
    (hP : WVD.elim2 (mat227 (WittVector p K)) m μ₁ μ₂ T (rename (fun v : inrE (depA 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : ProjH (depA 2 (m + 1))) {a : ProjH (depA 3 (m + 1))}
    (ha : a ∈ (ev K _ (sigA p K m v e) (D p K I Q)).support) :
    μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (succPos m) := by
  have : Infinite (BindD K m) := Infinite.of_injective _ (algebraMap K (BindD K m)).injective
  refine mLeSuccPos ?_ ha
  have hNeA : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : inrE (depA 3 (m + 1))) ≠ succPos m :=
    fun l hl h => hl (congrArg (fun w : inrE (depA 3 (m + 1)) => w.1.1) h)
  rw [sfE, sigEqAct]
  refine polynomialDvdArithAction hP v (matEqOne39 _ v) he ?_ ?_ ?_ I
  · rw [aevalEqEqSuccPos_3]; exact succPosEqPoly
  · rw [aevalEqEqSuccPos_3]; exact evalNeZero_16 (hNeA 2 (by decide))
  · rw [aevalEqEqSuccPos_3]; exact evalNeZero_16 (hNeA 0 (by decide))
/-- 分情形证明idlEqP恒等式。 -/
theorem finsuppEq_14 {d : ℕ} (i : Fin d) (a : ProjH (depA d (m + 1))) :
    idlEqP p (valLtOne2 {i}) a =
      (Finsupp.weight (WVD.wittVector_8 p i) (a.mapDomain fun v : inrE (depA d (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [idlEqP, natBd, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v.1.1 = i
  · simp only [valLtOne2, WVD.wittVector_8, h, Finset.mem_singleton, ite_true, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, pow_succ]
    field_simp
  · simp [valLtOne2, WVD.wittVector_8, h]
end APF.PPM.WCP.XNeZeroWt
end
end

/- P.M16865 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
/-- 由多项式不等式推出所需的s₀存在。 -/
theorem existsPrimeCharP : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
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
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hT0Aux (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    rw [Set.mem_ofPred_eq, XNeZeroWt.sum14, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith
end APF.PPM.WCP
end
end

/- P.M52671 -/
/- 把消失阶和次数界编码成格运算规则。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {L L' : Type} [CRL L] [CRL L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type} {s : α → L} {b : α → L'}
/-- 用归纳法证明所需的a存在。 -/
private theorem submForAllData {q : α → Prop} {x : sm6 α} (hx : x.ForAllA q) : ∃ a, q a := by
  induction x with
  | atom a => exact ⟨a, hx⟩
  | sup x y ih _ => exact ih hx.1
  | inf x y ih _ => exact ih hx.1
/-- 由线性关系推出并的上界。 -/
private theorem addBound_200 (a a' b b' : L) : RLat.rkDist (a ⊔ b) (a' ⊔ b') ≤ RLat.rkDist a a' + RLat.rkDist b b' := by
  have h := RLat.relLeAddLe2 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [RLat.relBd4 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), RLat.relLeAddLe2 a a' b]
/-- 由线性关系推出交的上界。 -/
private theorem addBound_156 (a a' b b' : L) : RLat.rkDist (a ⊓ b) (a' ⊓ b') ≤ RLat.rkDist a a' + RLat.rkDist b b' := by
  have h := RLat.relLeAddLe b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [RLat.relBd4 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), RLat.relLeAddLe a a' b]
/-- 由线性关系推出差的上界。 -/
private theorem relLeAdd2 (a a' b b' : L) :
    |RLat.rel a b - RLat.rel a' b'| ≤ RLat.rkDist a a' + RLat.rkDist b b' := by
  rw [RLat.rel2, RLat.rel2, abs_le]
  constructor <;> linarith [RLat.relBd2 a a' b, RLat.relBd2 a' b' b, RLat.relBd2 a' a b',
    RLat.relBd2 a b b', RLat.relNonneg a a', RLat.relNonneg a' a, RLat.relNonneg b b',
    RLat.relNonneg b' b]
/-- 由线性关系推出并的上界。 -/
private theorem mulBoundAux_213 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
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
/-- 用归纳法证明x.eval等条件同时成立。 -/
theorem evalLeMul_4 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : sm6 α}
    (hx : x.ForAllA fun a => (O ≤ s a ∧ s a ≤ M) ∧ RLat.rkDist (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧ RLat.rkDist (f (x.eval s)) (x.eval b) ≤ (5 * saMvP2 x - 4) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := submForAllData hx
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
/-- 由线性关系推出求值的上界。 -/
theorem relEval (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : sm6 α}
    (hx : x.ForAllA fun a => (O ≤ s a ∧ s a ≤ M) ∧ RLat.rkDist (f (s a)) (b a) ≤ e)
    (hy : y.ForAllA fun a => (O ≤ s a ∧ s a ≤ M) ∧ RLat.rkDist (f (s a)) (b a) ≤ e) :
    |RLat.rel (x.eval s) (y.eval s) - RLat.rel (x.eval b) (y.eval b)| ≤ 5 * (saMvP2 x + saMvP2 y) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := submForAllData hx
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

/- P.M71008 -/
/- 把消失阶和次数界编码成格运算规则。 -/
section
noncomputable section
namespace APF.PPM
/-- 逐点定义evalNeZero_5。 -/
def evalNeZero_5 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {n : ℕ} (z : Pt (ZMod (p ^ n))) : WCP.Pt p (Fin 7) K :=
  WCP.wittVec2 p K fun l => ((z l).val : ℤ)
/-- 定义submSubfield_11的取值规则。 -/
def submSubfield_11 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (N : ℝ) :
    IhCases (Pt (ZMod (p ^ n))) → Submodule K (WCP.DualCarrier p (WCP.depAux_17 n) K N)
  | .t z T θ => WCP.natEqPoly p (WCP.depAux_17 n) K N (WCP.smDep4 (WCP.depAux_17 n) K (evalNeZero_5 p K z) (WCP.valLtOne2 T) (θ * N))
  | .c ω γ => WCP.natEqPoly p (WCP.depAux_17 n) K N (WCP.smDep6 p (WCP.depAux_17 n) K (fun l => (ω l : ℝ)) (γ * N))
/-- 由Module.finrank构造finrankAux。 -/
def finrankAux {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ :=
  (Module.finrank K ↥(A ⊔ B) : ℝ) - Module.finrank K B
/-- 逐点定义primeSubm_2。 -/
def primeSubm_2 : primeSubm := fun p _ n N x y =>
  finrankAux (x.eval (submSubfield_11 p (ResGeo.PFC p) n N)) (y.eval (submSubfield_11 p (ResGeo.PFC p) n N)) /
    Module.finrank (ResGeo.PFC p) (WCP.DualCarrier p (WCP.depAux_17 n) (ResGeo.PFC p) N)
end APF.PPM
end
end

/- P.M56484 -/
/- 组织辅助多项式所需的消失与高度条件。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 finrankAux)
namespace IhCases
variable {ι V : Type}
end IhCases
section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
/-- 定义submSubfield_11的取值规则。 -/
def submSubfield_11 : IhCases ι V → Submodule (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)
  | .t z T θ => natEqPoly p dep _ N (smDep4 dep _ (wittVec2 p _ (y z)) (valLtOne2 T) (θ * N))
  | .c ω γ => natEqPoly p dep _ N (smDep6 p dep _ (fun l => (ω l : ℝ)) (γ * N))
/-- 由比值定义comapA。 -/
def comapA (x x' : sm6 (IhCases ι V)) : ℝ :=
  finrankAux (x.eval (submSubfield_11 p dep N y)) (x'.eval (submSubfield_11 p dep N y)) / Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)
end
namespace FinRules
variable (T : FinRules)
/-- 要求乘积的上界。 -/
def RulesSumCond_2 (p : ℕ) [Fact p.Prime] (N : ℝ) (y : T.V → T.ι → ℤ) (dp : T.V → T.ι → ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * comapA p T.dep N y r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (comapA p T.dep N y r.S f.P + comapA p T.dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k
/-- 汇集zero、adm等数据。 -/
structure Val (Q : ℕ) (J : ℝ) (y : T.V → T.ι → ℤ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, intHt (y v l) ≤ (T.τ l - 1 / T.k) * J
  small : ∀ v ∈ T.small, ∀ l, Q * intHt (y v l) ≤ J
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  mvPIffVal : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ J / T.k ≤ intHt (y r.z f.ϖ) ∧
          2 * intHt (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
/-- 要求所需的p存在。 -/
def ValConj (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ y, T.Val Q J y → ∀ M : ℤ, M ≠ 0 → intHt M ≤ T.k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      T.RulesSumCond_2 p N y fun v l => intHt (y v l) / J
end FinRules
/-- 要求所需的J₀存在。 -/
def ComputableMonotoneCond : Prop := ∀ T : FinRules, T.ArBd → ∃ J₀ Q : ℕ, T.ValConj J₀ Q
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)
end
open NumberField in
/-- 要求所需的p存在。 -/
def NumberFieldFinrankCond_11 (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ intHt (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (intHt (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → intHt M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResGeo.PFC p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2)) 
          (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
        ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0
end Arithmetic
end
end
end

/- P.M38138 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep)
section tightAux
variable {ι : Type} (dep : ι → ℕ)
variable {dep}
/-- 要求x.s不等。 -/
def DepTight.ElimInr2 {V : Type} (x : DepTight dep V) : Prop := x.s ≠ 0 ∨ x.t ≠ 0
namespace UFRep
variable (dep) (s : UFRep) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]
end UFRep
end tightAux
section PairUpper
variable {ι : Type}
/-- 要求R.FilterExp2等条件同时成立。 -/
def NatAbsMin (R : UFTopUnif) (τ : ι → ℝ≥0) (x : ι → unifOnA) : Prop :=
  ∀ l, R.FilterExp2 (x l) ∧ R.logLeRk2 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l
/-- 要求R.FilterExp2等条件同时成立。 -/
def LogMaxCond (R : UFTopUnif) (x : ι → unifOnA) : Prop :=
  ∀ l, R.FilterExp2 (x l) ∧ R.logLeRk2 (fun i => Real.log (max 1 |(x l i : ℝ)|)) = 0
/-- 逐点定义residueFieldValRing。 -/
def residueFieldValRing (i m : ℕ) (x : ι → unifOnA) : ι → ZMod m := fun l => (x l i : ZMod m)
variable [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
/-- 汇集𝔏、val等数据。 -/
structure TightEvaluation (X : mat7) (R : UFTopUnif) (τ : ι → ℝ≥0) : Type 1 where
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
  finBd2 : ∀ u g S S', (valSr.fin u).SrLam R → 0 ≤ g → ixA u g S S' ≤
      (valSr.fin u).depth R * g * RLat.rel S S'
  addBd25 : ∀ u g S S' S'', (valSr.fin u).SrLam R → 0 ≤ g → ixA u g S S'' ≤ ixA u g S S' + ixA u g S' S''
  valLeAdd2 : ∀ u g z S', (valSr.fin u).SrLam R → 0 ≤ g → NatAbsMin R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ixA u g (S₁ ⊔ S₂) S' ≤ ixA u g S₁ S' + ixA u g S₂ S'
  valLeAdd : ∀ u g z S, (valSr.fin u).SrLam R → 0 ≤ g → NatAbsMin R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ixA u g S (S₁ ⊓ S₂) ≤ ixA u g S S₁ + ixA u g S S₂
  con : ∀ u g z s β (l : ι), dep l = 1 → (valSr.fin u).SrLam R → 0 < (valSr.fin u).depth R →
      2 * (valSr.fin u).depth R < τ l →
    0 ≤ g → NatAbsMin R τ z → z l = coeffEqSupp u → (∀ b, s b = if InrD.submatId b = l then 1 else 0) →
    ixA u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  finLeSum : ∀ {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) z (ω : ι → ℝ≥0)
      (γ : ℝ) S K,
    (∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) →
        Pairwise (fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f'))) →
    NatAbsMin R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z →
        K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω (InrD.submatId β), 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω (InrD.submatId β), γ⟩ ≤ K →
    (∑ f, (valSr.fin (u f)).depth R * g f - γ) * RLat.rel S K ≤ ∑ f, ixA (u f) (g f) S K
  W : ∀ P : Nat.Primes, ResGeo.ResGG P
  ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, mat2 dep → ResGeo.MSS → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.filterPrimes, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ ResGeo.LocU fun ω α => E p α ω
  exists_ne_zero_ne_one : Tendsto σ R.filterPrimes atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.filterPrimes, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : sm6 (DepTight dep (ι → unifOnA)), x.ForAllA (fun a => NatAbsMin R τ a.y ∧ a.ElimInr2) →
    x'.ForAllA (fun a => NatAbsMin R τ a.y ∧ a.ElimInr2) →
    Tendsto (fun p : ℕ × Nat.Primes => RLat.rel
        ((x.map (DepTight.map (residueFieldValRing p.1 _))).eval (prodGt2 (ζ p) (E p) (σ p)))
      ((x'.map (DepTight.map (residueFieldValRing p.1 _))).eval (prodGt2 (ζ p) (E p) (σ p)))) R.filterPrimes
      (𝓝 (RLat.rel (x.eval val) (x'.eval val)))
/-- 给出CRL的实例。 -/
instance {dep : ι → ℕ} {X : mat7} {R : UFTopUnif} {τ : ι → ℝ≥0} (W : TightEvaluation dep X R τ) : CRL W.𝔏 := W.rk
variable {dep}
/-- 逐点定义eval。 -/
def TightEvaluation.eval {X : mat7} {R : UFTopUnif} {τ : ι → ℝ≥0} (W : TightEvaluation dep X R τ) (s : UFRep)
    {V : Type} (Y : V → ι → unifOnA)
    (x : sm6 (IhCases ι V)) : W.𝔏 :=
  (x.accCard fun a => UFRep.S dep s (ptA Y a)).eval W.val
end PairUpper
section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ResGeo.ResGG p} {n : ℕ}
/-- 用幂运算定义relDep。 -/
def relDep (s : UFRep) (ζ : Ultralimits.BotCases W n) (E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)) (σ : ℝ) : ℝ :=
  RLat.rel ((UFRep.M dep s (V := ι → ZMod (p ^ n))).eval (prodGt2 ζ E σ))
      ((UFRep.psIdl dep s (V := ι → ZMod (p ^ n))).eval (prodGt2 ζ E σ))
end Mod
end Arithmetic.G
end
end

/- P.M29992 -/
/- 研究高度估计所需的辅助条件。 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
/-- 由多项式不等式推出所需的s₀存在。 -/
theorem hNeHomog : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r : ℕ), r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      grpOver p _ K h ∈ sm123 p K m r l (8 * (m + 1) ^ 2 : ℕ) s₀ δ := by
  obtain ⟨s₀, hs⟩ := existsPrimeCharP
  refine ⟨s₀ + 1, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hs l
  obtain ⟨κ, hκ⟩ := mvPolyNeHomog_2 (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s₀)))
  refine ⟨m, κ, fun p _ K _ _ _ r hr hp => ?_⟩
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := submDistinct hP hP0
  have hExpLeN : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s₀)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := depIffSupp.1 (submLeAdd h1) a ha
    rw [depIffSupp2.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, listHeightLog, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (depA 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ hExpLeN
  refine ⟨h, δ, listHeightLog, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (rMemSm hγ (grpDep (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := submMembership_23 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this
end APF.PPM.WCP
end
end

/- P.M95527 -/
/- 组织辅助多项式所需的消失与高度条件。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.modularCard
open APF APF.PPM.WCP MvPolynomial NumberField
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex)
/-- 用幂运算定义LtA。 -/
abbrev LtA (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)
namespace LtA
variable {r : ℕ}
/-- 取coeffGt为.inl 0。 -/
abbrev coeffGt : LtA r := .inl 0
/-- 取equivPerm_2为.inl 1。 -/
abbrev equivPerm_2 : LtA r := .inl 1
/-- 取aevalEqCoeff为.inl 2。 -/
abbrev aevalEqCoeff : LtA r := .inl 2
/-- 取b0A为.inl 3。 -/
abbrev b0A : LtA r := .inl 3
/-- 取a为.inl 4。 -/
abbrev a : LtA r := .inl 4
/-- 取b为.inl 5。 -/
abbrev b : LtA r := .inl 5
/-- 取c为.inl 6。 -/
abbrev c : LtA r := .inl 6
/-- 取m为.inl 7。 -/
abbrev m : LtA r := .inl 7
/-- 取s为.inl 8。 -/
abbrev s : LtA r := .inl 8
/-- 取t为.inl 9。 -/
abbrev t : LtA r := .inl 9
/-- 取maxLeRange为.inl 10。 -/
abbrev maxLeRange : LtA r := .inl 10
/-- 取q为.inr (.inl i)。 -/
abbrev q (i : Fin 3) : LtA r := .inr (.inl i)
/-- 取u为.inr (.inr (v, j))。 -/
abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : LtA r := .inr (.inr (v, j))
end LtA
/-- 取rkEqSm为∏ j, X (LtA.u v j) ^ ex r j。 -/
def rkEqSm (r : ℕ) (v : Fin 3) : MvPolynomial (LtA r) ℤ := ∏ j, X (LtA.u v j) ^ ex r j
/-- 以乘积定义mvP4。 -/
def mvP4 (r : ℕ) : MvPolynomial (LtA r) ℤ := ∏ v, ∏ j, X (LtA.u v j) ^ (ex r j - 1)
/-- 用幂运算定义rel。 -/
def rel (r : ℕ) : Fin 7 → MvPolynomial (LtA r) ℤ :=
  ![X LtA.aevalEqCoeff - rkEqSm r 0 * (rkEqSm r 2 * X (LtA.q 1) + X LtA.equivPerm_2 ^ r * rkEqSm r 1 * X (LtA.q 2)),
    X LtA.b0A - rkEqSm r 1 * (rkEqSm r 2 * X (LtA.q 0) - X LtA.coeffGt ^ r * rkEqSm r 0 * X (LtA.q 2)),
    X LtA.a - X LtA.coeffGt ^ r * X LtA.aevalEqCoeff,
    X LtA.b - X LtA.equivPerm_2 ^ r * X LtA.b0A,
    X LtA.c - (X LtA.a + X LtA.b),
    X LtA.m - (X LtA.s * X LtA.b + X LtA.t * X LtA.a),
    X LtA.maxLeRange - mvP4 r]
/-- 定义mvPIffVal的取值规则。 -/
def mvPIffVal (r : ℕ) : ℕ → LtA r
  | 0 => LtA.maxLeRange
  | _ + 1 => LtA.c
/-- 取submAux_26为8 * (m + 1) ^ 2。 -/
def submAux_26 (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
/-- 取renamingGroup为(8 * d) ^ j * (κ + 1)。 -/
def renamingGroup (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
/-- 定义germFilter的取值规则。 -/
def germFilter (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => submAux_26 m * (l - (2 * s + 1))
  | j + 1 => renamingGroup d κ (j + 1)
/-- 定义gam的取值规则。 -/
def gam (d r s l m κ : ℕ) (τ : LtA r → ℝ) : ℕ → ℝ
  | 0 => d * submAux_26 m * ((τ LtA.aevalEqCoeff + τ LtA.b0A) * (l + s) + (τ LtA.coeffGt + τ LtA.equivPerm_2) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ LtA.a) (max (τ LtA.b) (τ LtA.c)) +
      ((d - 1) * τ LtA.c + τ LtA.m) * ∑ i ∈ Finset.range (j + 1), (renamingGroup d κ (i + 1) : ℝ)
/-- 用幂运算定义powEqMul。 -/
def powEqMul (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (submAux_26 m * (l + s + 1) + renamingGroup d κ (d + 1))
/-- 以乘积定义submAux_180。 -/
def submAux_180 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ) (τ : LtA r → ℝ) (γ : ℕ → ℝ)
    (g : ℕ → ℕ) :
    ℕ → Submodule K (psIdl K fun _ : LtA r × Fin d => m + 1) :=
  null (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => aevalId p (fun _ : LtA r × Fin d => m + 1) K (y, x.2)) (rel r x.1))
        (fun x => τ x.1) γ
    fun j _ => (∏ i, grpOver p _ K (X (mvPIffVal r j, i))) ^ g j
/-- 要求所需的e存在。 -/
def CardPrimeCond : Prop :=
  ∀ s l m κ d r k : ℕ, IsDomIsUnit s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → powEqMul d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : LtA r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      grpOver p _ (ResGeo.PFC p) (∏ i, X (LtA.c, i) ^ e i * X (LtA.m, i) ^ e' i) ∈
        submAux_180 p (ResGeo.PFC p) d r m k τ (gam d r s l m κ τ) (germFilter d s l m κ) (d + 1)
section Field
variable {F : Type} [Field F] [NumberField F]
/-- 取对数定义localHeight。 -/
def localHeight (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
/-- 取logDiscr为1 + Real.log |(discr F : ℝ)|。 -/
def logDiscr (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|
/-- 汇集rel、ne等数据。 -/
structure RelAevalAllRelData (d r : ℕ) (δ h o : ℝ) (z : LtA r → 𝓞 F) : Prop where
  rel : ∀ i, aeval z (rel r i) = 0
  ne : z LtA.c ≠ 0 ∧ z LtA.m ≠ 0
  all : ∀ x, localHeight (z x) ≤ 10 * d * h
  exists_ne_zero_ne_one : ∀ x ∈ ({LtA.aevalEqCoeff, LtA.b0A, LtA.a, LtA.b, LtA.c} : Set (LtA r)), localHeight (z x) ≤ h + o
  unit : localHeight (z LtA.coeffGt) ≤ h / r + o ∧ localHeight (z LtA.equivPerm_2) ≤ h / r + o
  small : localHeight (z LtA.m) ≤ o
  notBallCountable : d * (h - o) ≤ intHt (Algebra.norm ℤ (z LtA.c))
  lo : d * (localHeight (z LtA.aevalEqCoeff) + localHeight (z LtA.b0A) + h * (δ - 6 / r) - o) ≤ intHt (Algebra.norm ℤ (z LtA.maxLeRange))
  hi : intHt (Algebra.norm ℤ (z LtA.maxLeRange)) ≤ 10 * d * h
end Field
/-- 要求所需的h存在。 -/
def NumberFieldLmulCharpolyCond (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), Module.finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 → AbcStatement.logarithmicRadical x ≤ (1 - δ) * AbcStatement.ht x →
      cF d r * logDiscr F ≤ AbcStatement.ht x →
      ∃ (h : ℝ) (z : LtA r → 𝓞 F), AbcStatement.ht x ≤ h ∧ RelAevalAllRelData d r (δ / 2 ^ (d + 2)) h (cF d r * logDiscr F) z
/-- 取lamEqMatrix为22 * (t + 2) * 2 ^ (d + 2)。 -/
def lamEqMatrix (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
/-- 用幂运算定义lamE。 -/
def lamE (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
/-- 由lamEqMatrix构造matrixAux_63。 -/
def matrixAux_63 (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := lamEqMatrix d t * cF d (lamEqMatrix d t) + J₀ + Q + 1
/-- 要求RelativeInequalityAt。 -/
def MaxCandidateOrderCond : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), NumberFieldLmulCharpolyCond cF → CardPrimeCond → ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d →
      IsDomIsUnit s (lamE s d t) m κ →
    NumberFieldFinrankCond_11 d (LtA (lamEqMatrix d t)) (Fin 7) (m + 1) (d + 1) (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ) J₀ Q →
    AbcStatement.RelativeInequalityAt d (1 / (t + 1)) (matrixAux_63 cF d t J₀ Q)
end Arithmetic.modularCard
end
end
end

/- P.M33352 -/
/- 组织辅助多项式所需的消失与高度条件。 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
/-- 逐点定义arithAux_2。 -/
abbrev arithAux_2 (r m : ℕ) : LtA r → ℕ := fun _ => m + 1
end Arithmetic.A
end
end

/- P.M66472 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
open RMA APF.ResGeo
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
/-- 定义elimInr_62的取值规则。 -/
private def elimInr_62 (n : ℕ) : InrD n → PPM.WCP.inrE (PPM.WCP.depAux_17 n)
  | none => PPM.WCP.elimInr_5 n
  | some q => PPM.WCP.elimInr_10 q
/-- 由定义得elimInr_62恒等式。 -/
private theorem elimInrEqSubmatrixEq (β : InrD n) : (elimInr_62 n β).1 = (β.submatId, β.matDep) := by cases β <;> rfl
/-- 用归纳法证明Function.Bijective。 -/
private theorem bijectiveElimInr (n : ℕ) : Function.Bijective (elimInr_62 n) := by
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
/-- 改写后证明所需的e存在。 -/
theorem isLeftIff (n : ℕ) : ∃ e : PPM.WCP.inrE (PPM.WCP.depAux_17 n) ≃ InrD n, ∀ β, (e β).submatId = β.1.1 ∧ (e β).matDep = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (bijectiveElimInr n)).symm, fun β => ?_⟩
  obtain ⟨β, rfl⟩ := (bijectiveElimInr n).2 β
  rw [Equiv.ofBijective_symm_apply_apply, elimInrEqSubmatrixEq]
  exact ⟨rfl, rfl⟩
/-- 取comapMap2为(isLeftIff n).choose。 -/
def comapMap2 (n : ℕ) : PPM.WCP.inrE (PPM.WCP.depAux_17 n) ≃ InrD n := (isLeftIff n).choose
/-- 由isLeftIff推出comapMap2恒等式。 -/
theorem eqvAux_18 (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) : (comapMap2 n β).submatId = β.1.1 := ((isLeftIff n).choose_spec β).1
/-- 由isLeftIff推出comapMap2恒等式。 -/
theorem matrixDepEq_5 (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) : (comapMap2 n β).matDep = β.1.2 := ((isLeftIff n).choose_spec β).2
/-- 逐点定义elimInrSubm。 -/
def elimInrSubm (E : mat2 n → MSS → ZMod (p ^ n)) : PPM.WCP.inrE (PPM.WCP.depAux_17 n) × Bool → MSS → ZMod (p ^ n) :=
  fun q => E (comapMap2 n q.1, q.2)
/-- 由comapMap2构造elimInrMatrix。 -/
private def elimInrMatrix (n : ℕ) : PPM.WCP.inrE (PPM.WCP.depAux_17 n) × Bool ≃ mat2 n := (comapMap2 n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
/-- 由h.comp推出LocU。 -/
private theorem arrowCongrEquivGt {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (i : τ ≃ σ)
    {E : σ → MSS → ZMod (p ^ n)} (h : LocU fun ω α => E α ω) : LocU fun ω α => E (i α) ω :=
  h.comp (uniqueSymmApply (i.symm.arrowCongr (Equiv.refl _)))
/-- 由elimInrMatrix推出LocU。 -/
theorem elimInrFIffGt {E : mat2 n → MSS → ZMod (p ^ n)} (h : LocU fun ω α => E α ω) : LocU fun ω α => elimInrSubm E α ω :=
  arrowCongrEquivGt (elimInrMatrix n) h
/-- 由β.2.trans_le推出fIff的上界。 -/
theorem fIffLtN (hn : 0 < n) (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) : fIff _ β < n := by
  refine β.2.trans_le ?_
  unfold PPM.WCP.depAux_17
  split_ifs
  exacts [hn, le_rfl]
/-- 由定义得所需的β存在。 -/
theorem subLeRexp (hn : 0 < n) (l : Fin 7) : ∃ β : PPM.WCP.inrE (PPM.WCP.depAux_17 n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  unfold PPM.WCP.depAux_17
  split_ifs
  exacts [one_pos, hn]
/-- 由定义得evalEqZero3。 -/
theorem memFilterMemUniv (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) : (evalEqZero3 (PPM.WCP.depAux_17 n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := subLeRexp hn l
  exact ⟨β, Finset.mem_filter.2 ⟨Finset.mem_univ β, hl⟩⟩
/-- 化简后证明o097893恒等式。 -/
private theorem depE3 (T : Finset (Fin 7)) : o097893 n T = (evalEqZero3 (PPM.WCP.depAux_17 n) T).card :=
  (Finset.card_equiv (comapMap2 n) fun β => by simp [evalEqZero3, eqvAux_18]).symm
section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CRL L] (C : MsSpaceCell Ω L) {F : B → Set Ω}
/-- 用归纳法证明C.cell恒等式。 -/
private theorem cellEqInf (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.hCellEqTop
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.hCellE _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]
/-- 用归纳法证明C.cell恒等式。 -/
private theorem cellEqSup (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cellEqBot
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.hCell2 _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]
variable [Fintype B]
/-- 用外延性验证C.cell的上界。 -/
private theorem cellIff5 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cellEqInf C hF]
  simp
/-- 用外延性验证C.cell的上界。 -/
private theorem cellIff4 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cellEqSup C hF]
  simp
end Finite
section SubgroupCoreCondCond
variable (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) (ω : srA (PPM.WCP.inrE (PPM.WCP.depAux_17 n)))
/-- 用外延性验证Pi.single恒等式。 -/
private theorem singleEq_101 : (Pi.single (comapMap2 n β) 1 : InrD n → ℝ≥0) ∘ comapMap2 n = Pi.single β 1 := by
  ext β'
  simp [Pi.single_apply]
/-- 化简后证明degNeEval恒等式。 -/
private theorem single37 : degNeEval (Pi.single β 1) (Pi.single β 1) ω = morGt ω β := by
  simp [degNeEval, morGt, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]
/-- 化简后证明degNeEval恒等式。 -/
private theorem single35 : degNeEval 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [degNeEval, Pi.single_apply, apply_ite NNReal.toReal]
/-- 化简后证明degNeEval恒等式。 -/
private theorem mvPolyEqSum_4 : degNeEval 0 1 ω = ∑ β, (ω β).2 := by
  simp [degNeEval]
end SubgroupCoreCondCond
variable {E : mat2 n → MSS → ZMod (p ^ n)} (d : CardSubMemH ζ κ (fIff (PPM.WCP.depAux_17 n)) (elimInrSubm E)) (σ : ℝ)
omit [Fact p.Prime] in
/-- 逐点验证column恒等式。 -/
private theorem finrankEqEq_16 (y : Pt (ZMod (p ^ n))) (E : mat2 n → MSS → ZMod (p ^ n)) :
    column y E ∘ elimInrMatrix n = smZMod57 (fun β => ((y β.1.1).val : ℤ)) (elimInrSubm E) := by
  funext ⟨β, b⟩
  cases b
  · simp [elimInrMatrix, column, smZMod57, elimInrSubm, eqvAux_18]
  · rfl
include d in
/-- 逐点验证prodGt2恒等式。 -/
theorem mul166 (x : DepTight (Pt (ZMod (p ^ n))) n) : prodGt2 ζ E σ x =
    d.midMem.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ comapMap2 n) (x.t ∘ comapMap2 n) (x.β * σ) := by
  obtain ⟨κ₁, l, hζ⟩ := d.ex.zeta
  have valE2 : LocU fun ω α => column x.y E α ω := by
    have h := arrowCongrEquivGt (elimInrMatrix n).symm (d.smModGt8 fun β => ((x.y β.1.1).val : ℤ))
    simpa only [← finrankEqEq_16, Function.comp_apply, Equiv.apply_symm_apply] using h
  have sub := hζ.sub (column x.y E) (elimInrMatrix n).toEmbedding (wt x.s x.t) valE2
    fun q hq => absurd ((elimInrMatrix n).surjective q.1) hq
  have weights : (fun q : (PPM.WCP.inrE (PPM.WCP.depAux_17 n) × Bool) × Fin n => wt x.s x.t (elimInrMatrix n q.1, q.2)) =
      smZMod56 n (fIff _) (x.s ∘ comapMap2 n) (x.t ∘ comapMap2 n) := by
    funext q
    simp [wt, smZMod56, elimInrMatrix, matrixDepEq_5]
  rw [Equiv.coe_toEmbedding, finrankEqEq_16, weights] at sub
  exact congrArg (fun y : W.M.F => y.step (x.β * σ)) sub
/-- 改写后证明prodGt2恒等式。 -/
private theorem cell3 (s t : InrD n → ℝ≥0) (c : ℝ) :
    prodGt2 ζ E σ ⟨0, s, t, c⟩ = d.midMem.C.cell {ω | c * σ ≤ degNeEval (s ∘ comapMap2 n) (t ∘ comapMap2 n) ω} := by
  rw [mul166 d, ← d.midMem.one7]
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  rfl
/-- 化简后证明prodGt2恒等式。 -/
private theorem intEqCell (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) (α : ℝ) :
    prodGt2 ζ E σ (UFRep.intE n (comapMap2 n β) α) = d.midMem.C.cell {ω | α * σ ≤ morGt ω β} := by
  simp only [UFRep.intE, cell3 d, singleEq_101, single37]
/-- 化简后证明prodGt2恒等式。 -/
private theorem singleEqCell (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) :
    prodGt2 ζ E σ ⟨0, 0, Pi.single (comapMap2 n β) 1, 0⟩ = d.midMem.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [cell3 d, singleEq_101, Pi.zero_comp, single35, zero_mul]
/-- 由comp推出MeasurableSet。 -/
private theorem msSetBd3 (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) (a : ℝ) : MeasurableSet {ω : srA _ | a ≤ morGt ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp msMorGt)
/-- 由fun_prop推出MeasurableSet。 -/
private theorem msSetBd4 (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) : MeasurableSet {ω : srA _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
variable {σ} {s : UFRep} {P : BindD} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
include hA in
/-- 改写后证明求值恒等式。 -/
theorem dep25 : (s.M n).eval (prodGt2 ζ E σ) = d.midMem.M P := by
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
/-- 整理多项式得求值恒等式。 -/
theorem dep24 : (s.psIdl n).eval (prodGt2 ζ E σ) = d.midMem.psIdl P := by
  have hMsSetEqBy : MeasurableSet {ω : srA (PPM.WCP.inrE (PPM.WCP.depAux_17 n)) | ∃ β, P.A + P.Δ ≤ morGt ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => msSetBd3 β _
  have hMsSet3 : MeasurableSet {ω : srA (PPM.WCP.inrE (PPM.WCP.depAux_17 n)) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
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
/-- 逐点验证求值恒等式。 -/
theorem depE7 (z : Pt (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) : (s.S n (.t z T θ)).eval (prodGt2 ζ E σ) =
    d.midMem.M P ⊓ d.midMem.Y (fun β => ((z β.1.1).val : ℤ)) (eval3 (evalEqZero3 _ T)) 0
      ((evalEqZero3 (PPM.WCP.depAux_17 n) T).card * P.A - θ * P.N) ⊔ d.midMem.psIdl P := by
  have weight : (fun β : InrD n => if β.submatId ∈ T then (1 : ℝ≥0) else 0) ∘ comapMap2 n = eval3 (evalEqZero3 _ T) := by
    funext β
    simp [eval3, evalEqZero3, eqvAux_18]
  have scale : (o097893 n T * s.A - θ * s.N) * σ = (evalEqZero3 (PPM.WCP.depAux_17 n) T).card * P.A - θ * P.N := by
    rw [depE3, hA, hN]; ring
  simp only [UFRep.S, sm6.eval23, sm6.eval20, sm6.atomE, dep25 d hA, dep24 d hA hN hΔ, mul166 d, UFRep.opTgt,
    weight, scale, Pi.zero_comp]
/-- 逐点验证求值恒等式。 -/
theorem valMap (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (prodGt2 ζ E σ) =
    d.midMem.M P ⊓ d.midMem.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.midMem.psIdl P := by
  have weight : (fun β : InrD n => ω β.submatId) ∘ comapMap2 n = fun β => ω β.1.1 := funext fun β => congrArg ω (eqvAux_18 β)
  simp only [UFRep.S, sm6.eval23, sm6.eval20, sm6.atomE, dep25 d hA, dep24 d hA hN hΔ, UFRep.evRange, cell3 d,
    d.midMem.one7, weight, Pi.zero_comp, hN, mul_assoc]
end APF.PPM.WittGeo
end
end

/- P.M61225 -/
/- 把消失阶和次数界编码成格运算规则。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 要求evalEqZero3等条件至少一项成立。 -/
def ResidueParameter.Pair (S : ResidueParameter dep) (Z : S.Ω.Sub Unit) (b : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) : Prop :=
  (∃ z T θ, (evalEqZero3 dep T).Nonempty ∧ Z = S.subAux_73 z T θ ∧ b = S.submDep_11 z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : WCP.inrE dep, 1 / 2 ≤ ω β.1.1) ∧ Z = S.subAux_74 ω γ ∧ b = S.submDep_12 ω γ
/-- 用归纳法证明求值恒等式。 -/
private theorem evalEq_200 {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'} (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b)
    (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L) (x : sm6 α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [sm6.eval, ih, ih', sup]
  | inf x y ih ih' => simp only [sm6.eval, ih, ih', inf]
namespace ResidueParameter
variable (S : ResidueParameter dep) (t : WCP.inrE dep → ℕ) (b b' : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))
/-- 改写后证明并恒等式。 -/
private theorem subDepEq_6 : S.subDep t (b ⊔ b') = S.subDep t b ⊔ S.subDep t b' := by
  rw [subDep, Submodule.map_sup, singleEqEq_5, subDep, subDep]
/-- 改写后证明交恒等式。 -/
private theorem subDepEq_7 : S.subDep t (b ⊓ b') = S.subDep t b ⊓ S.subDep t b' := by
  rw [subDep, Submodule.map_inf _ S.h.bas.equivFun.injective, singleEqEq_3, subDep, subDep]
/-- 改写后证明秩恒等式。 -/
private theorem finrankEq_7 : rank (S.subDep t b) = Module.finrank (midCl S.p) b * rank (S.oneLeVal t) := by
  rw [subDep, singleEqRk, LinearEquiv.finrank_map_eq]
/-- 由S.h.bas推出维数恒等式。 -/
private theorem rkEqDep2 :
    Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N) = Fintype.card (toLexA S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
/-- 化简后证明基数为正。 -/
private theorem cardPos : 0 < Fintype.card (toLexA S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [WCP.finsuppWt] using S.valPos7⟩⟩
/-- 由线性关系推出基数非负。 -/
private theorem cardNonneg_6 : 0 ≤ finrankAux b b' ∧ finrankAux b b' ≤ Fintype.card (toLexA S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (midCl S.p) b' : ℝ) ≤ Module.finrank (midCl S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (midCl S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (toLexA S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq S.rkEqDep2)
  rw [finrankAux]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (midCl S.p) b')]
/-- 清分母后证明维数的上界。 -/
private theorem analyticAtFinrank {e : ℝ} (total : |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ e) :
    |finrankAux b b' * rank (S.oneLeVal t) -
      S.X.analyticAtA S.P * (finrankAux b b' / Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (toLexA S.p dep S.P.N) := Nat.cast_pos.2 S.cardPos
  obtain ⟨low, high⟩ := S.cardNonneg_6 b b'
  have factor : finrankAux b b' * rank (S.oneLeVal t) - S.X.analyticAtA S.P * (finrankAux b b' / Fintype.card (toLexA S.p dep S.P.N)) =
      finrankAux b b' / Fintype.card (toLexA S.p dep S.P.N) *
        (Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P) := by
    field_simp
  rw [S.rkEqDep2, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
end ResidueParameter
/-- 改写后证明求值恒等式。 -/
theorem ResidueParameter.relEqEval (S : ResidueParameter dep) (t : WCP.inrE dep → ℕ) {α : Type}
    (b : α → Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) (x y : sm6 α) :
    RLat.rel (x.eval fun a => S.subDep t (b a)) (y.eval fun a => S.subDep t (b a)) =
      finrankAux (x.eval b) (y.eval b) * rank (S.oneLeVal t) := by
  rw [evalEq_200 (S.subDepEq_6 t) (S.subDepEq_7 t), evalEq_200 (S.subDepEq_6 t) (S.subDepEq_7 t), RLat.relEqSub2, ← S.subDepEq_6,
    subCardEq, subCardEq, S.finrankEq_7, S.finrankEq_7, finrankAux, sub_mul]
/-- 由ε₀推出DepCond_6等条件同时成立。 -/
private theorem DepCond_6.depGt {Q Q' : ResidueParameter dep → ℝ → Prop} (h : DepCond_6 dep Q) (h' : DepCond_6 dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    DepCond_6 dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := h
  obtain ⟨C', hDep_13, -, hε', h'⟩ := h'
  exact ⟨max C C', min ε₀ hDep_13, le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left ..) (h S (hS.trans (min_le_left ..))),
      mono' S _ _ (le_max_right ..) (h' S (hS.trans (min_le_right ..)))⟩⟩
/-- 借助单调性证明乘积的上界。 -/
private theorem ResidueParameter.analyticAtBound (S : ResidueParameter dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.analyticAtA S.P ≤ C' * S.P.ε * S.X.analyticAtA S.P := by
  gcongr
  exacts [S.analyticAtPos.le, S.ok.ε_pos.le]
/-- 由定义得S.X.psIdl等条件同时成立。 -/
private theorem subDepLeMax (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.psIdl S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧ RLat.rkDist (S.existsAlgebraicIndepOnInjective t Z) (S.subDep t b) ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := (depLeAnalyticAt dep C₀).depGt (elimInrGe dep C₀)
    (fun S _ _ le h t ht z T θ hT => (h t ht z T θ hT).trans (S.analyticAtBound le))
    (fun S _ _ le h t ht ω γ h₁ h₂ => (h t ht ω γ h₁ h₂).trans (S.analyticAtBound le))
  refine ⟨C, ε₀, hC, hε, fun S hS t ht Z b pair => ?_⟩
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.leSupRightSupLeLe z T θ, (h S hS).1 t ht z T θ hT⟩
  · exact ⟨S.leSupRightSupLeLe_2 ω γ, (h S hS).2 t ht ω γ h₁ h₂⟩
/-- 整理多项式得维数的上界。 -/
theorem forAllDataGtPair (dep : ι → ℕ) : DepCond_6 dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : sm6 α),
    (x.ForAllA fun a => S.Pair (Z a) (b a)) → (y.ForAllA fun a => S.Pair (Z a) (b a)) →
    |RLat.rel (x.eval Z) (y.eval Z) - S.X.analyticAtA S.P * (finrankAux (x.eval b) (y.eval b) /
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
  have unifEqRoot := relEval (f := S.existsAlgebraicIndepOnInjective t) (b := fun a => S.subDep t (b a)) (fun Z _ => S.liftInfMatrixDepEq t Z) (addBd58 t ht)
    (hx.mono fun a => encodeBd t ht _ _) (hy.mono fun a => encodeBd t ht _ _)
  have finrankDim_2 := S.analyticAtFinrank t (x.eval b) (y.eval b) (mass t ht)
  have err : 0 ≤ C * S.P.ε * S.X.analyticAtA S.P := (abs_nonneg _).trans finrankDim_2
  have size : (1 : ℝ) ≤ saMvP2 x + saMvP2 y := by exact_mod_cast (oneBd17 x).trans (Nat.le_add_right ..)
  rw [S.relEqEval] at unifEqRoot
  calc _ ≤ _ := abs_sub_le _ (finrankAux (x.eval b) (y.eval b) * rank (S.oneLeVal t)) _
    _ ≤ 5 * (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) + (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) :=
      (add_le_add) unifEqRoot (finrankDim_2.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring
end APF.PPM.WittGeo
end
end

/- P.M23309 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
section
noncomputable section
namespace Arithmetic
open modularCard
/-- 要求blockSizeCore等条件同时成立。 -/
def BlockSizeCardCond (blockSizeCore : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ blockSizeCore k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k →
      Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → IntegerPrimeVanishingCriterion (ι × Fin d) (κ × Fin d) Unit n s (blockSizeCore k) J₀ Q →
    NumberFieldFinrankCond_11 d ι κ n s k J₀ ((Q + 1) * blockSizeCore k)
/-- 由多项式不等式推出基数的上界。 -/
theorem cardLeAdd_4 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (LtA r) ≤ powEqMul d r s l m κ ∧ 7 ≤ powEqMul d r s l m κ ∧ d + 1 ≤ powEqMul d r s l m κ ∧ m + 1 ≤
        powEqMul d r s l m κ := by
  have h1 : m + 1 ≤ submAux_26 m * (l + s + 1) + renamingGroup d κ (d + 1) := by
    have : m + 1 ≤ submAux_26 m := by unfold submAux_26; nlinarith
    nlinarith [Nat.zero_le (renamingGroup d κ (d + 1)), Nat.zero_le (submAux_26 m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (LtA r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = submAux_26 m * (l + s + 1) + renamingGroup d κ (d + 1) := ⟨_, rfl⟩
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
/-- 由多项式不等式推出lamEqMatrix的上界。 -/
theorem unfoldLe (d t : ℕ) : 2 ≤ lamEqMatrix d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold lamEqMatrix
  nlinarith
/-- 由div_nonneg推出logarithmicRadical非负。 -/
theorem abcStatementNonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.logarithmicRadical x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)
/-- 由absurd推出RelativeInequalityAt。 -/
theorem mvPEqZero2 (ε A : ℝ) : AbcStatement.RelativeInequalityAt 0 ε A := fun F _ _ h => absurd h Module.finrank_pos.ne'
end Arithmetic
end
end
end

/- P.M11848 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
section
noncomputable section
namespace Arithmetic.modularCard
open MvPolynomial NumberField
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex mulMemBall)
section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}
/-- 要求monomial等条件同时成立。 -/
def MonomialTotalDegreeCond (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
/-- 要求f.totalDegree的上界。 -/
def Bd (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c
/-- 化简后证明MvPolynomial。 -/
theorem mvPolyAux_621 : MonomialTotalDegreeCond (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
/-- 由hf.1推出n'。 -/
theorem MonomialTotalDegreeCond.mono (hf : MonomialTotalDegreeCond f n) (h : n ≤ n') : MonomialTotalDegreeCond f n' := ⟨hf.1, hf.2.trans h⟩
/-- 改写后证明n'。 -/
theorem MonomialTotalDegreeCond.mul (hf : MonomialTotalDegreeCond f n) (hg : MonomialTotalDegreeCond g n') : MonomialTotalDegreeCond (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
/-- 用归纳法证明该结论。 -/
theorem MonomialTotalDegreeCond.pow (hf : MonomialTotalDegreeCond f n) (e : ℕ) : MonomialTotalDegreeCond (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact mvPolyAux_621
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
/-- 改写后证明Bd。 -/
theorem MonomialTotalDegreeCond.valLePow (hf : MonomialTotalDegreeCond f n) (h : n ≤ n') : Bd f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
/-- 改写后证明Bd。 -/
theorem Bd.midFldGt (hf : Bd f n c) (hg : Bd g n c') : Bd (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
/-- 由hf.1推出Bd。 -/
theorem Bd.mono (hf : Bd f n c) (h : c ≤ c') : Bd f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly
section Field
variable {F : Type} [Field F] [NumberField F]
/-- 由Real.log_nonneg推出localHeight非负。 -/
theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ localHeight x := Real.log_nonneg (le_max_left _ _)
/-- 由Real.log_nonneg推出intHt非负。 -/
theorem valueNonneg_15 (x : ℤ) : 0 ≤ intHt x := Real.log_nonneg (le_max_left _ _)
/-- 借助单调性证明Algebra.norm的上界。 -/
theorem normLeHouse_2 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤
    house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom
/-- 改写后证明intHt的上界。 -/
theorem normLeFinrank (x : 𝓞 F) : intHt (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * localHeight x := by
  unfold intHt localHeight
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
      (max_le (one_le_pow₀ (le_max_left _ _)) ((normLeHouse_2 x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
end Field
end Arithmetic.modularCard
end
end
end

/- P.M84051 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {k : ℕ} (hM : M.mass = 1)
/-- 由BinFm.toZeroMat推出乘积不等。 -/
private theorem pairwiseNeFin {a b : OnePoint K} (h : a ≠ b) :
    BinFm.toZeroMat a 0 0 * BinFm.toZeroMat b 0 1 ≠ BinFm.toZeroMat a 0 1 * BinFm.toZeroMat b 0 0 := by
  cases a <;> cases b <;> simp_all [BinFm.toZeroMat, eq_comm]
/-- 由BinFm.toZeroMat构造dAux。 -/
private def dAux {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, BinFm.IntStep (z v) (ρ v)) : BinFm.Data M k where
  g v := BinFm.toZeroMat (N v)
  det v := by rw [BinFm.matEqOne2]; exact one_ne_zero
  pairwise_point_ne _ _ h := pairwiseNeFin (hN.ne h)
  z := z
  R := ρ
  int := hz
/-- 由定义得所需的D存在。 -/
theorem equivFinE {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, BinFm.IntStep (z v) (ρ v)) : ∃ D : BinFm.Data M k, (∀ v, D.g v = BinFm.toZeroMat (N v)) ∧ D.z = z ∧ D.R = ρ :=
  ⟨dAux hN hz, fun _ => rfl, rfl, rfl⟩
/-- 由suppMonomialEq推出suppMonomialD3恒等式。 -/
private theorem dId3 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, BinFm.IntStep (z v) (ρ v)) {s : K × K} (hs : s ≠ 0) : suppMonomialD3 hM N z s = (dAux hN hz).saturatedFil.fiber s :=
  suppMonomialEq hM (dAux hN hz) N (fun _ => ⟨1, (one_smul _ _).symm⟩) hs
/-- 化简后证明D.saturatedFil.fiber为零。 -/
private theorem valueEqZero_123 (D : BinFm.Data M k) (hz : ∀ v, D.z v = 0) {s : K × K} (hs : s ≠ 0) : D.saturatedFil.fiber s = 0 := by
  let D₀ : BinFm.Data M 0 := ⟨Fin.elim0, (·.elim0), (·.elim0), Fin.elim0, Fin.elim0, (·.elim0)⟩
  have drop := BinFm.natAbs4 D₀ D Function.Embedding.ofIsEmpty 0 (·.elim0) (·.elim0) (fun v _ => hz v) s 1 one_ne_zero
  simpa [BinFm.valEqZero127 D₀ s hs, L2F.natAbsEqX] using drop
/-- 改写后证明距离的上界。 -/
theorem distBound_75 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z z' : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, BinFm.IntStep (z v) ρ) (hz' : ∀ v, ∃ ρ, BinFm.IntStep (z' v) ρ) {s : K × K} (hs : s ≠ 0) :
    dist (suppMonomialD3 hM N z s) (suppMonomialD3 hM N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ RMA.radius (suppMonomialD3 hM N z s) ≤ ∑ v, RMA.radius (z v) := by
  choose ρ hz using hz
  choose ρ' hz' using hz'
  rw [dId3 hM hN hz hs, dId3 hM hN hz' hs]
  refine ⟨BinFm.distBd11 (dAux hN hz) (dAux hN hz') rfl s hs, ?_⟩
  have := BinFm.distBd11 (dAux hN hz) (dAux hN fun _ => BinFm.IntStep.aevalIff) rfl s hs
  rwa [valueEqZero_123 (dAux hN fun _ => BinFm.IntStep.aevalIff) (fun _ => rfl) hs] at this
/-- 改写后证明RMA.radius恒等式。 -/
theorem dataEqHsEq {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, BinFm.IntStep (z v) ρ) {s s' : K × K} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    RMA.radius (suppMonomialD3 hM N z s) = RMA.radius (suppMonomialD3 hM N z s') := by
  choose ρ hz using hz
  rw [dId3 hM hN hz hs, dId3 hM hN hz hs', ← sq_eq_sq₀ (valNN _) (valNN _),
    L2F.powEqInt, L2F.powEqInt, BinFm.SaturatedFil.stepHpEq _ hs hs']
/-- 由fin_cases推出Function.Injective。 -/
theorem injectiveOnePoint : Function.Injective (onePt2 K) := fun v w h => by
  fin_cases v <;> fin_cases w <;> simp_all [onePt2]
/-- 化简后证明BinFm.IntStep。 -/
theorem supportMonomialMatrix (ρ : ℕ) (x : M.F) : BinFm.IntStep (mat12 ρ x) ρ := by
  refine .lowLeRfl (fun a => ?_) (L2F.lowEqLeft _ ρ)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -ρ ↔ a ≤ -ρ := by exact_mod_cast Int.ceil_le (z := -ρ)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ ρ ↔ a ≤ ρ := by exact_mod_cast Int.ceil_le (z := ρ)
  simp only [mat12, L2F.stepE, NNReal.coe_natCast, low, high, L2F.inlEqStep, sub_zero, div_one, Int.ceil_intCast]
open Classical in
/-- 用外延性验证Finset.univ.image恒等式。 -/
private theorem univEq_27 (N : Fin 3 → OnePoint K) : Finset.univ.image N = {N 0, N 1, N 2} := by
  ext v
  simp [Fin.exists_fin_succ, eq_comm]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include hM
/-- 由sqEqNonnegEq推出RMA.radius恒等式。 -/
theorem evalEqEq_10 {N : Fin k → OnePoint K} (hN : Function.Injective N) (z : Fin k → M.F) (s s' : OnePoint K) :
    RMA.radius (evalE7 p N z s) = RMA.radius (evalE7 p N z s') := ResGeo.sqEqNonnegEq p _ _ s s'
/-- 改写后证明该结论。 -/
theorem evalEqOnePoint (x y z : M.F) : let h := evalE7 p (onePt2 K) ![x, y, z] (0 : K)
    RMA.radius h ^ 2 ≤ RMA.cPair x h + RMA.cPair ((APF.RMA.box (y) (z))) h := by
  have inj := injectiveOnePoint (K := K)
  have main := powLeMat8 p hM (onePt2 K 0) (onePt2 K 1) (onePt2 K 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (Function.extend (onePt2 K) ![x, y, z] 0)
  simp only [inj.extend_apply] at main
  rw [evalE7, univEq_27]
  exact main
omit hM in
/-- 改写后证明evalE7恒等式。 -/
theorem evalEqEq_7 (W : GsGeo K) (g : sgEquiv) {N : Fin k → OnePoint K} (hN : Function.Injective N)
    (z : Fin k → W.M.F) (s : OnePoint K) : g • evalE7 p N z s = evalE7 p N (fun v => g • z v) s := by
  classical
  refine (ResGeo.appRange p _ _ s (W.act.hom g) (W.rank_act g Unit)).symm.trans (ResGeo.rangeOnePtEq p _ _ _ s fun v hvAux => ?_)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hvAux
  rw [hN.extend_apply, hN.extend_apply]
  rfl
omit hM [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (W : GsGeo K) {Γ Δ : Type}
/-- 改写后证明幂恒等式。 -/
theorem labEqPow (l : ℝ≥0) {Z : MSS → Γ} (h : Loc Z) : RMA.radius (lab W l Z) ^ 2 = l ^ 2 * ResGeo.H Z := by
  rw [← ResGeo.radiusentropy (W := W) h, ← mul_pow, ← val3]
  rfl
/-- 改写后证明RMA.cPair恒等式。 -/
theorem matrixEqMul_26 (l l' : ℝ≥0) {Z : MSS → Γ} {Z' : MSS → Δ} (h : Loc Z) (h' : ResGeo.DetBy Z' Z) :
    RMA.cPair (lab W l Z) (lab W l' Z') = l * l' * ResGeo.H Z' := by
  rw [← ResGeo.coneDetermined (W := W) h h', ← mat9]
  rfl
/-- 由RMA.distE推出距离的上界。 -/
theorem distBd73 (l : ℝ≥0) {Z : MSS → Γ} {Z' : MSS → Δ} (h : Loc Z) (h' : Loc Z') : dist (lab W l Z) (lab W l Z') ≤
    l * (√(ResGeo.H (ResGeo.pairV Z Z') - ResGeo.H Z') + √(ResGeo.H (ResGeo.pairV Z Z') - ResGeo.H Z)) :=
  (RMA.distE l _ _).trans_le (mul_le_mul_of_nonneg_left (ResGeo.distadd h h') l.coe_nonneg)
/-- 由W.sgAbsEq推出lab恒等式。 -/
theorem labEqZ (g : sgEquiv) (l : ℝ≥0) {Z : MSS → Γ} (h : Loc Z) : g • lab W l Z = lab W l (moveVar g Z) :=
  (W.sgAbsEq g l _).trans (congrArg (l • ·) (ResGeo.locE g h))
/-- 用外延性验证lab恒等式。 -/
private theorem labEqGaussianReal (l : ℝ≥0) {Z : MSS → Γ} (h : Loc Z) :
    (lab W l Z).rankMes = (ProbabilityTheory.gaussianReal 0 1).map fun z => l * √(ResGeo.H Z) * z := by
  have law : (W.F (PathP.F (Setoid.ker Z))).rankMes = _ := ResGeo.rankgs h
  rw [lab, L2F.mul105, law, ProbabilityTheory.gaussianReal_map_const_mul,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_zero]
  congr 1
  ext
  simp [mul_pow, Real.sq_sqrt (ResGeo.valNonneg20 Z), ResGeo.valNonneg20 Z]
/-- 由线性关系推出距离的上界。 -/
theorem distLePow_11 (l : ℝ≥0) {Z : MSS → Γ} (h : Loc Z) {ρ : ℕ} (hρ : 0 < ρ) :
    dist (lab W l Z) (mat12 ρ (lab W l Z)) ≤ 2 + 2 * (l ^ 2 * ResGeo.H Z) / ρ := by
  have tail := GaussianRealMgf.distBound_41 (labEqGaussianReal W l h) (ρ := ρ) (Nat.cast_pos.2 hρ)
  have round := L2F.distLeMul (θ := 0) one_pos (lab W l Z)
  have clip := (L2F.lipschitzGtLam (ρ : ℝ≥0)).dist_le_mul (lab W l Z) ((lab W l Z).discretize 1 0 one_pos)
  rw [mul_pow, Real.sq_sqrt (ResGeo.valNonneg20 Z), NNReal.coe_natCast] at tail
  rw [show APF.totalRank (W.M.Sub Unit) = 1 from W.mass, Real.sqrt_one] at round
  rw [NNReal.coe_one, one_mul] at clip
  exact (dist_triangle _ ((lab W l Z).truncate ρ) _).trans ((add_le_add tail (clip.trans round)).trans (by linarith))
end APF.Ultralimits
end
end

/- P.M56830 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由Nat.Primes构造TorH。 -/
abbrev TorH := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
/-- 要求距离恒等式。 -/
def SuccH (w w' : S.TorH) : Prop := (fun p => dist (w p) (w' p)) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ)
variable {S} {x z : S.X} {w w' w'' : S.TorH}
/-- 由tendstoGtLam_2推出Tendsto。 -/
private theorem tendstoGtLam_33 : Tendsto (fun p => (S.lam p.1 : ℝ)) R.filterPrimes atTop := (TransIsLtOne.tendstoGtLam_2 S).comp R.tendstoFilterPrimes
/-- 由2推出R.filterPrimes恒等式。 -/
private theorem filterPrimesEq_3 (c : ℝ) : (fun _ => c) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp tendstoGtLam_33))
/-- 由trans_isLittleO推出S.SuccH。 -/
private theorem tendstoGtDist_6 {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.filterPrimes, dist (w p) (w' p) ≤ e p) : S.SuccH w w' :=
  IsBigO.trans_isLittleO (.of_bound' (h.mono fun _ hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
/-- 改写后证明Tendsto。 -/
private theorem tendstoGtLam_25 {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ} (he : e =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.filterPrimes (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.filterPrimes (𝓝 c) := by
  refine ha.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) he.tendsto_div_nhds_zero)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h p) (Nat.cast_nonneg _)
/-- 由congr_left推出S.SuccH。 -/
theorem SuccH.symm (h : S.SuccH w w') : S.SuccH w' w := IsLittleO.congr_left h fun _ => dist_comm _ _
/-- 由tendstoGtDist_6推出S.SuccH。 -/
theorem SuccH.trans (h : S.SuccH w w') (h' : S.SuccH w' w'') : S.SuccH w w'' :=
  tendstoGtDist_6 (IsLittleO.add h h') (.of_forall fun _ => dist_triangle _ _ _)
/-- 由tendstoGtDist_6推出S.SuccH。 -/
theorem isLittleOZeroMono (h : ∀ᶠ p in R.filterPrimes, w p = w' p) : S.SuccH w w' :=
  tendstoGtDist_6 (isLittleO_zero _ _) (h.mono fun _ hp => (dist_eq_zero.2 hp).le)
/-- 由定义得S.KillingSm。 -/
theorem resGt {y} (h : S.RepresentsFn y x.1) : S.KillingSm x fun p => S.A.reduceFil p.2 (y p.1) :=
  ⟨y, h, isLittleOZeroMono (.of_forall fun _ => rfl)⟩
/-- 化简后证明S.SuccH。 -/
private theorem KillingSm.resGt_4 {y} (h : S.KillingSm x w) (hy : S.RepresentsFn y x.1) : S.SuccH (fun p => S.A.reduceFil p.2 (y p.1)) w := by
  obtain ⟨y', hy', e⟩ := h
  have close := TransIsLtOne.fEqFilter S (dist_self x.1 ▸ RepresentsFn.tendstoGtDist hy hy')
  refine SuccH.trans (tendstoGtDist_6 (close.comp_tendsto R.tendstoFilterPrimes) (.of_forall fun p => ?_)) e
  simpa using (AGG.distBd3 p.2).dist_le_mul (y p.1) (y' p.1)
/-- 由h.resGt_4推出S.SuccH。 -/
theorem KillingSm.opTgt (h : S.KillingSm x w) (h' : S.KillingSm x w') : S.SuccH w w' :=
  (h.resGt_4 (S.inlCondRep x)).symm.trans (h'.resGt_4 (S.inlCondRep x))
/-- 由h.imp推出S.KillingSm。 -/
theorem KillingSm.congr (h : S.KillingSm x w) (e : S.SuccH w w') : S.KillingSm x w' :=
  h.imp fun _ hy => ⟨hy.1, SuccH.trans hy.2 e⟩
/-- 由线性关系推出属于S.A.scalarIm。 -/
private theorem rangeLeDet {y y' : S.A.M.F} {ρ : ℕ} (xEqZero : S.A.IsFinGenerated y) (closeA : S.A.IsFinGenerated y') (hy : BinFm.IntStep y ρ)
    (hy' : BinFm.IntStep y' ρ) (hρ : 1 ≤ ρ) (s : Finset Nat.Primes) :
    ∑ P ∈ s, S.A.scalarIm P y y' * Real.log P ≤ S.d.D y + S.d.D y' + 2 * S.c₀ * (ρ : ℝ) ^ 2 := by
  have one : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have cellA := suppMonomialIff.2 hy
  have hHyEq_7 := suppMonomialIff.2 hy'
  have box := S.hA.box y y' 1 ρ one_pos one xEqZero closeA cellA hHyEq_7
  have part := (S.d.summGtLog2 one_pos xEqZero closeA cellA hHyEq_7).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (AGG.scalarNonneg ℓ y y')
  have log : Real.log (2 * ρ) ≤ 2 * ρ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have powLeAdd := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (by linarith : (0 : ℝ) ≤ ρ))
  simp only [ArakDeg.primesLog, div_one] at box
  simp only [mul_comm _ (Real.log _)]
  linarith [S.d.valNonneg4 (xEqZero.box closeA)]
/-- 清分母后证明S.A.scalarIm的上界。 -/
theorem scalarColumnImageLeDist {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ S.A.IsFinGenerated (y' i) ∧ BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.filterPrimes, S.A.scalarIm p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.reduceFil p.2 ((APF.RMA.box (y p.1) (y' p.1)))) ((APF.RMA.box (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (y' p.1)))) ≤ 1 := by
  have top := R.hJA.mono_left R.hU
  have small := R.powBoundAux_58 (fun i P => S.A.scalarIm P (y i) (y' i))
    (.of_forall fun i P => AGG.scalarNonneg P _ _) (by
      filter_upwards [h, top.eventually_ge_atTop 1, top.eventually_ge_atTop (2 + 2 * S.c₀)]
        with i ⟨xEqZero, closeA, hy, hy', one, range, hD, hD'⟩ h₁ h₂ s
      have sq : (ρ i : ℝ) ^ 2 ≤ R.J i ^ 3 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) range 2).trans (pow_le_pow_right₀ h₁ (by norm_num))
      calc _ ≤ _ := rangeLeDet xEqZero closeA hy hy' one s
        _ ≤ (2 + 2 * S.c₀) * R.J i ^ 3 := by linarith [mul_le_mul_of_nonneg_left sq S.hA.nonneg]
        _ ≤ R.J i * R.J i ^ 3 := by gcongr
        _ = R.J i ^ 4 := by ring)
  filter_upwards [small, R.tendstoFilterPrimes.eventually h, R.tendstoFilterPrimes.eventually (top.eventually_ge_atTop 8)]
    with p hp ⟨xEqZero, closeA, hy, hy', _, range, _⟩ exists_ne_zero_ne_one
  refine ⟨hp, (sq_le_one_iff₀ dist_nonneg).1 ?_⟩
  calc _ ≤ _ := (S.d.distLeIm one_pos xEqZero closeA (suppMonomialIff.2 hy) (suppMonomialIff.2 hy') p.2).1
    _ ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
      gcongr
      exact AGG.scalarNonneg _ _ _
    _ = 1 := by field_simp
/-- 由线性关系推出R.J的上界。 -/
private theorem filterAux_37 {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have top := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp (R.hJA.mono_left R.hU)
  filter_upwards [hC, top.eventually_ge_atTop C, TransIsLtOne.oneBound_6 R] with i hi exists_ne_zero_ne_one one
  have pos : 0 ≤ R.J i ^ (1 / 10 : ℝ) := by positivity
  calc f i ≤ C * R.J i ^ (1 / 10 : ℝ) := (le_abs_self _).trans (Real.norm_of_nonneg pos ▸ hi)
    _ ≤ R.J i ^ (1 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right exists_ne_zero_ne_one pos
    _ ≤ R.J i ^ (1 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
    _ = R.J i := Real.rpow_one _
/-- 借助单调性证明S.d.D的上界。 -/
private theorem IntLog.exceptionalLeHt {y} (h : S.IntLog y) : ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, filterAux_37 (TransIsLtOne.lamEqFilter S), filterAux_37 ((TransIsLtOne.lamEqFilter S).const_mul_left C),
    TransIsLtOne.oneBound_6 R] with i hi h₁ h₂ one
  calc S.d.D (y i) ≤ C * S.lam i * (S.lam i * R.J i) := by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i)] at hi
        exact (le_abs_self _).trans (hi.trans_eq (by ring))
    _ ≤ R.J i * (R.J i * R.J i) := mul_le_mul h₂ (by gcongr) (by positivity) (by positivity)
    _ = R.J i ^ 3 := by ring
/-- 由整数约束推出所需的ρ存在。 -/
private theorem IntLog.filterLePow {y y'} (h : S.IntLog y) (h' : S.IntLog y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ S.A.IsFinGenerated (y' i) ∧ BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, lab, hρ⟩ := h.range
  obtain ⟨ρ', lab', hLamBd4⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [filterAux_37 ((hρ.add hLamBd4).add (TransIsLtOne.filterEq_5 R 1)), h.exceptionalLeHt, h'.exceptionalLeHt] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (lab i).mono (by omega), (lab' i).mono (by omega), by omega, by exact_mod_cast hi,
    hD, hD'⟩
/-- 由hy推出S.KillingSm。 -/
theorem KillingSm.box (h : S.KillingSm x w) (h' : S.KillingSm z w') : S.KillingSm ((APF.Ultralimits.MetricCone.box (x) (z))) fun p => (APF.RMA.box (w p) (w' p)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  obtain ⟨ρ, hρ⟩ := IntLog.filterLePow hy.1 hy'.1
  refine ⟨_, (RepresentsFn.box hy hy').1, tendstoGtDist_6 ((filterPrimesEq_3 1).add (e.add e')) ?_⟩
  exact (scalarColumnImageLeDist hρ).mono fun p hp => (dist_triangle _ _ _).trans (add_le_add hp.2 (distBd _ _ _ _))
/-- 改写后证明S.KillingSm。 -/
theorem KillingSm.smul (h : S.KillingSm x w) (t : ℝ≥0) : S.KillingSm (t • x) fun p => t • w p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', -, close, -⟩ := RepresentsFn.smul hy t
  refine ⟨y', hy', tendstoGtDist_6 ((filterPrimesEq_3 2).add (e.const_mul_left t)) (.of_forall fun p => ?_)⟩
  have short := (AGG.distBd3 p.2).dist_le_mul (y' p.1) (t • y p.1)
  rw [NNReal.coe_one, one_mul, AGG.resE] at short
  exact (dist_triangle _ _ _).trans (add_le_add (short.trans (close p.1)) (RMA.distE t _ _).le)
/-- 改写后证明S.KillingSm。 -/
theorem KillingSm.valStrictBd (h : S.KillingSm x w) (g : ProjVarsAux) : S.KillingSm (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, e⟩ := h
  refine ⟨_, (RepresentsFn.valStrictBd hy g).1, e.congr_left fun p => ?_⟩
  rw [GsGeo.arLeftMat, AGG.res5]
  exact (((S.A.res p.2).isoAux2 (g p.1)).dist_eq _ _).symm
/-- 由resGt推出S.KillingSm。 -/
theorem polynomialEqEqZero : S.KillingSm 0 fun _ => 0 :=
  (resGt (x := 0) repEqZero_2).congr (isLittleOZeroMono (.of_forall fun p =>
    iffEqZeroDist.1 ((AGG.res3 p.2 0).trans valEqZero8)))
/-- 清分母后证明Tendsto。 -/
private theorem RepresentsFn.tendstoGtMatrix_30 {y y'} (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' z.1) : Tendsto (fun p =>
    RMA.cPair (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (y' p.1)) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (cPair x z)) := by
  obtain ⟨ρ, hρ⟩ := IntLog.filterLePow h.1 h'.1
  have low := (RepresentsFn.tendstoGtLim h h').comp R.tendstoFilterPrimes
  have top := (tendsto_pow_atTop two_ne_zero).comp (tendstoGtLam_33 (S := S))
  have high := low.add (tendsto_const_nhds (x := 4).div_atTop top)
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    (.of_forall fun p => div_le_div_of_nonneg_right (AGG.matBd4 p.2 _ _) (sq_nonneg _)) ?_
  filter_upwards [scalarColumnImageLeDist hρ, R.tendstoFilterPrimes.eventually hρ, R.tendstoFilterPrimes.eventually (TransIsLtOne.oneBound_6 R)]
    with p hp ⟨xEqZero, closeA, hy, hy', _, range, _⟩ one
  have gp := (S.d.distLeIm one_pos xEqZero closeA (suppMonomialIff.2 hy) (suppMonomialIff.2 hy') p.2).2
  have small : ρ p.1 * S.A.scalarIm p.2 (y p.1) (y' p.1) ≤ 1 :=
    calc _ ≤ R.J p.1 ^ 2 * (1 / R.J p.1 ^ 2) :=
          mul_le_mul (range.trans (le_self_pow₀ one two_ne_zero)) hp.1 (AGG.scalarNonneg _ _ _) (sq_nonneg _)
      _ = 1 := by field_simp
  simp only [Function.comp_apply, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
/-- 改写后证明Tendsto。 -/
private theorem RepresentsFn.tendstoGtRes_3 {y} (h : S.RepresentsFn y x.1) :
    Tendsto (fun p => RMA.radius (S.A.reduceFil p.2 (y p.1)) / S.lam p.1) R.filterPrimes (𝓝 (radius x)) :=
  ((RepresentsFn.tendstoGtLam h).1.comp R.tendstoFilterPrimes).congr fun p => by rw [AGG.res3]; rfl
/-- 整理多项式得Tendsto。 -/
private theorem RepresentsFn.tendstoGtDist_14 {y y'} (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' z.1) : Tendsto (fun p =>
    dist (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (y' p.1)) / S.lam p.1) R.filterPrimes (𝓝 (dist x z)) := by
  have sq := (((h.tendstoGtRes_3.pow 2).add (h'.tendstoGtRes_3.pow 2)).sub
    ((h.tendstoGtMatrix_30 h').const_mul 2)).sqrt
  rw [MetricCone.powEqRk, MetricCone.powEqRk, ← MetricCone.distsub, Real.sqrt_sq dist_nonneg] at sq
  refine sq.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg _)), div_pow (dist _ _), intIoi]
  congr 1
  ring
/-- 由hy推出Tendsto。 -/
theorem KillingSm.tendstoGtDist (h : S.KillingSm x w) (h' : S.KillingSm z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.filterPrimes (𝓝 (dist x z)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  exact tendstoGtLam_25 (e.add e') (fun p => dist_dist_dist_le _ _ _ _) (RepresentsFn.tendstoGtDist_14 hy hy')
/-- 由h.tendstoGtDist推出Tendsto。 -/
theorem KillingSm.tendstoGtLam (h : S.KillingSm x w) : Tendsto (fun p => RMA.radius (w p) / S.lam p.1) R.filterPrimes (𝓝 (radius x)) :=
  h.tendstoGtDist polynomialEqEqZero
/-- 整理多项式得Tendsto。 -/
theorem KillingSm.tendstoGtLim (h : S.KillingSm x w) (h' : S.KillingSm z w') :
    Tendsto (fun p => RMA.cPair (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (cPair x z)) := by
  rw [MetricCone.lowE]
  refine ((((h.tendstoGtLam.pow 2).add (h'.tendstoGtLam.pow 2)).sub ((h.tendstoGtDist h').pow 2)).div_const 2).congr
    fun p => ?_
  rw [RMA.cPair]
  ring
/-- 化简后证明两项恒等式。 -/
theorem KillingSm.isomorphicA (h : S.KillingSm x w) (h' : S.KillingSm z w) : x = z :=
  dist_eq_zero.1 (tendsto_nhds_unique (h.tendstoGtDist h') (by simp))
end IndepH
end APF.Ultralimits
end
end

/- P.M94976 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.IsBigAsymptotics
open RMA
variable {R : UFTopUnif} {S : IndepH R} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 由trans_isLittleO推出S.SuccH。 -/
theorem mat149 {w₁ w₂ v₁ v₂ : S.TorH} (h : S.SuccH w₁ w₂) (h' : S.SuccH v₁ v₂) :
    S.SuccH (fun p => (APF.RMA.box (w₁ p) (v₁ p))) fun p => (APF.RMA.box (w₂ p) (v₂ p)) :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ =>
    (Real.norm_of_nonneg dist_nonneg).trans_le ((RMA.distBd _ _ _ _).trans (le_abs_self _)))) (h.add h')
/-- 整理多项式得S.SuccH。 -/
theorem rootFilterPrimesGt {Z : Unit → smVarieties} {E E'} (h : R.FilterPrimesPrimes Z E) (h' : R.FilterPrimesPrimes Z E') (a) :
    S.SuccH (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have root : (fun p => √(ResGeo.H fun ω => E p () ω - E' p () ω)) =o[R.filterPrimes] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (by simpa using (tendstoGtFilterPrimes h h').sqrt)
  have bound := ((isBigO_refl (fun p : ℕ × Nat.Primes => (S.lam p.1 : ℝ)) R.filterPrimes).const_mul_left
    (4 * ∑ j, a ((), j) : ℝ≥0)).mul_isLittleO root
  refine IsBigO.trans_isLittleO (.of_bound' ?_) (by simpa only [mul_one] using bound)
  filter_upwards [S.lam3, h.1, h'.1] with p hζ hE hEImpl
  refine (Real.norm_of_nonneg dist_nonneg).trans_le (le_trans ?_ (le_abs_self _))
  refine (hζ.mod _ _ a (singleSumEqSingleGt hE) (singleSumEqSingleGt hEImpl)).trans_eq ?_
  push_cast
  ring
variable {E : ∀ p : ℕ × Nat.Primes, σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)}
/-- 整理多项式得Tendsto。 -/
theorem tendstoGtMatrix_12 (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) (a b) :
    Tendsto (fun p => RMA.cPair (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n S.κ x y * b y)) := by
  have factor : ∀ κ : ℝ, ∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n 1 x y * b y) * κ := fun κ => by
    simp only [Finset.sum_mul, ofApplyEqRange σ R.n κ]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [factor]
  refine ((S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul _).congr' ?_
  filter_upwards [S.lam3, hE] with p hζ hp
  rw [hζ.gram _ a b hp, factor (S.mvPolynomialIff p.1), mul_div_assoc, Function.comp_apply]
/-- 由eventually推出S.lam的上界。 -/
theorem lamStrictBd : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 :=
  (R.tendstoFilterPrimes.eventually (TransIsLtOne.lamBound_3 S)).mono fun _ h => one_pos.trans_le h
/-- 沿滤子验证所需的c存在。 -/
theorem filterPrimesLeLam (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.filterPrimes, RMA.radius (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  refine ⟨√(∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n S.κ x y * a y + 1), ?_⟩
  filter_upwards [(tendstoGtMatrix_12 hE a a).eventually_le_const (lt_add_one _), lamStrictBd (S := S)] with p hp pos
  rw [RMA.matEqPow, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)
/-- 由线性关系推出所需的x存在。 -/
theorem filterE2 {y : ℕ → S.A.M.F} (adm : S.IntLog y) (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) {a}
    (opTgt : S.SuccH (fun p => S.A.reduceFil p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X, S.RepresentsFn y x.1 := by
  obtain ⟨c, hc⟩ := filterPrimesLeLam (S := S) hE a
  obtain ⟨x, rep⟩ := adm.idealBd2 ⟨1 + c, by
    filter_upwards [primeLtOne (hc.and (opTgt.def one_pos))] with i ⟨P, h₁, h₂⟩
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
    rw [← AGG.res3 P, add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h₂ h₁)⟩
  refine ⟨⟨x, rep.powDvdIdeal fun ε hε => ?_⟩, rep⟩
  obtain ⟨A, hA⟩ := exists_nat_gt (2 * c ^ 2 / (ε / 3))
  have pos : (0 : ℝ) < A := lt_of_le_of_lt (by positivity) hA
  have small : 2 * c ^ 2 / A ≤ ε / 3 := by
    rw [div_lt_iff₀ (by positivity)] at hA
    rw [div_le_iff₀ pos]
    linarith
  refine ⟨A, ?_⟩
  filter_upwards [primeLtOne ((S.lam3.and hE).and
    ((hc.and (opTgt.def (show 0 < ε / 3 by positivity))).and (lamStrictBd (S := S))))] with i ⟨P, ⟨hζ, hu⟩, ⟨h₁, h₂⟩, h₃⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
  have tail := distLePow_20 hζ hu a (A := A) (t := S.lam i) (by exact_mod_cast pos) (by exact_mod_cast h₃) h₁
  have move := distBound_109 (S.A.reduceFil P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)
  rw [L2F.dist58 (show (S.A.reduceFil P (y i)).rankMes = (y i).rankMes from L2F.stepIdEq _ _ _ _)] at move
  have := mul_le_mul_of_nonneg_right small h₃.le
  push_cast at tail
  linarith
end APF.Ultralimits.IsBigAsymptotics
end
end

/- P.M42804 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA IsBigAsymptotics
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
variable {σ τ : Type} [Fintype σ] [Fintype τ]
set_option maxHeartbeats 600000 in
/-- 用归纳法证明S.SuccH。 -/
theorem bothLamGt [DecidableEq σ] {Z : σ → smVarieties} {E E'} (h : R.FilterPrimesPrimes Z E) (h' : R.FilterPrimesPrimes Z E') (a) :
    S.SuccH (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have both := S.lam3.and (h.1.and h'.1)
  induction a using Pi.single_induction with
  | zero =>
    exact isLittleOZeroMono (both.mono fun p hp => (valEqZero87 hp.1 hp.2.1).trans (valEqZero87 hp.1 hp.2.2).symm)
  | add a b ha hb =>
    exact ((isLittleOZeroMono (both.mono fun p hp => hp.1.add _ a b hp.2.1)).trans (mat149 ha hb)).trans
      (isLittleOZeroMono (both.mono fun p hp => (hp.1.add _ a b hp.2.2).symm))
  | single q t =>
    exact ((isLittleOZeroMono (both.mono fun p hp => single23 hp.1 hp.2.1 q t)).trans
      (rootFilterPrimesGt (h.comp (only q.1)) (h'.comp (only q.1)) _)).trans
      (isLittleOZeroMono (both.mono fun p hp => (single23 hp.1 hp.2.2 q t).symm))
/-- 由h.valStrictBd推出S.KillingSm。 -/
private theorem polynomialEqEqRes [DecidableEq σ] {Z : σ → smVarieties} {E} (hE : R.FilterPrimesPrimes Z E) {x : S.X} {a}
    (h : S.KillingSm x fun p => S.ζ p (E p) a) (g : ProjVarsAux) :
    S.KillingSm (g • x) fun p => S.ζ p (fun α => moveVar (g p.1) (E p α)) a :=
  (h.valStrictBd g).congr (isLittleOZeroMono ((S.lam3.and hE.1).mono fun p hp => hp.1.zMod_5 _ a (g p.1) hp.2))
/-- 由E₀推出所需的x存在。 -/
theorem singleGt_2 {Z : smVarieties} {z} (h : R.MesUnif Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.logLeRk2 z ∧
    ∀ E, R.FilterPrimesPrimes (fun _ : Unit => Z) E → S.KillingSm x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, height, hat, opTgt⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, rep⟩ := filterE2 adm hat.1 opTgt
  obtain ⟨g, hg⟩ := UFTopUnif.existsProjectiveVarietiesReal hL.1 h.1 (UFTopUnif.LocMeasureCond_2.monoNonneg hL h)
  refine ⟨g • x, (S.antisymmInvSmulSmulEq g x).trans_le ((S.csInfLeInlCondLe rep).trans height), fun E hE => ?_⟩
  exact (S.polynomialEqEqRes hat ⟨y, rep, opTgt⟩ g).congr (S.bothLamGt ((hat.smul hL.1 g).fEqIsBigO hg) hE _)
/-- 用归纳法证明所需的x存在。 -/
private theorem overEq [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.MesUnif (Z α) (z α)) {E} (hE : R.FilterPrimesPrimes Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.logLeRk2 (z q.1)) ∧ S.KillingSm x fun p => S.ζ p (E p) a := by
  have both := S.lam3.and hE.1
  induction a using Pi.single_induction with
  | zero =>
    refine ⟨0, ?_, polynomialEqEqZero.congr (isLittleOZeroMono (both.mono fun p hp => (valEqZero87 hp.1 hp.2).symm))⟩
    simpa using (S.natAbsEqMul2 0 0).le
  | add a b ha hb =>
    obtain ⟨x, hx, submatAux⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨(APF.Ultralimits.MetricCone.box (x) (y)), (S.addBound_47 x y).trans ((add_le_add hx hy).trans_eq ?_),
      (submatAux.box ry).congr (isLittleOZeroMono (both.mono fun p hp => (hp.1.add _ a b hp.2).symm))⟩
    simp only [Pi.add_apply, NNReal.coe_add, add_mul (a _ : ℝ), Finset.sum_add_distrib]
  | single q t =>
    obtain ⟨x, hx, submatAux⟩ := S.singleGt_2 (h q.1) q.2
    refine ⟨t • x, ?_, ((submatAux _ (hE.comp (only q.1))).smul t).congr (isLittleOZeroMono (both.mono fun p hp => ?_))⟩
    · rw [S.natAbsEqMul2, Finset.sum_eq_single q (fun r _ hr => by simp [hr]) (by simp), Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.coe_nonneg
    · rw [← single23 hp.1 hp.2 q 1, ← hp.1.smul _ t _ hp.2, ← Pi.single_smul, smul_eq_mul, mul_one]
omit [Fintype σ] in
/-- 由choose_spec.1推出Loc。 -/
private theorem locAux_43 {Z : σ → smVarieties} (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).choose_spec.1 () i
/-- 由hx推出S.KillingSm。 -/
theorem overEqUnfoldGt [DecidableEq σ] {Z : σ → smVarieties} (h : ∀ α, ∃ z, R.MesUnif (Z α) z) {E} (hE : R.FilterPrimesPrimes Z E) (a) :
    S.KillingSm (S.K Z a) fun p => S.ζ p (E p) a := by
  obtain ⟨x, -, hx⟩ := S.overEq (fun α => (h α).choose_spec) hE a
  unfold K
  split_ifs with good
  · obtain ⟨E', hEImpl, red⟩ := good.2.choose_spec
    exact red.congr (S.bothLamGt (subsingletonElimAux_3 _ _ hEImpl) hE a)
  · exact absurd ⟨locAux_43 h, x, E, subsingletonElimAux_3 _ _ hE, hx⟩ good
/-- 由dite_eq_right推出S.K为零。 -/
private theorem aEqZero_7 {Z : σ → smVarieties} (hi : ¬ R.MeasureUniformOnCond_2 Z) (a) : S.K Z a = 0 :=
  dite_eq_right fun ⟨l, _, _, hE, _⟩ => hi (@UFTopUnif.FilterPrimesPrimes.primesIffFEq _ _ _ (_) _ _ hE l)
/-- 由定义得所需的c存在。 -/
theorem combEq_2 [DecidableEq σ] (Z : σ → smVarieties) (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (hi : R.MeasureUniformOnCond_2 Z) :
    ∃ c : CombAddEqMatrixCombData S.X (σ × Fin R.n) (cardEqT σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
  have both := S.lam3.and hE.1
  have red := S.overEqUnfoldGt h hE
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · exact ((red _).congr (isLittleOZeroMono (both.mono fun p hp => hp.1.add _ a b hp.2))).isomorphicA
      ((red a).box (red b))
  · exact ((red _).congr (isLittleOZeroMono (both.mono fun p hp => hp.1.smul _ t a hp.2))).isomorphicA ((red a).smul t)
  · exact tendsto_nhds_unique ((red a).tendstoGtLim (red b)) (tendstoGtMatrix_12 hE.1 a b)
/-- 由hE推出S.K恒等式。 -/
theorem locLamGt (Z : σ → smVarieties) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.MesUnif (Z α) z)
    (hi : R.MeasureUniformOnCond_2 Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
  exact ((S.overEqUnfoldGt h hE a).congr (isLittleOZeroMono ((S.lam3.and hE.1).mono fun p hp =>
    hp.1.sub _ e a hp.2 ha))).isomorphicA (S.overEqUnfoldGt (fun β => h (e β)) (hE.comp e) _)
/-- 分情形证明S.K恒等式。 -/
theorem impSmulGt (Z : σ → smVarieties) (g : ProjVarsAux) (a) (h : ∀ α, ∃ z, R.MesUnif (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have h' : ∀ α, ∃ z, R.MesUnif (g • Z α) z := fun α => (h α).imp fun z hz => UFTopUnif.LocMeasureCond_2.smul hz g
  by_cases hi : R.MeasureUniformOnCond_2 Z
  · obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
    exact (S.polynomialEqEqRes hE (S.overEqUnfoldGt h hE a) g).isomorphicA (S.overEqUnfoldGt h' (hE.smul (locAux_43 h) g) a)
  · rw [S.aEqZero_7 hi, S.aEqZero_7 fun hi' => hi
      (hi'.monoValueNonneg_2 (locAux_43 h') (locAux_43 h) (UFTopUnif.zeroGtCongrGt (locAux_43 h) g))]
    have zero : S.filterAux_13 g 0 = 0 := by simpa only [RMA.zero_smul'] using S.filterEq_7 g 0 0
    exact Subtype.ext zero
/-- 分情形证明S.K恒等式。 -/
theorem impLocEq (Z Z' : σ → smVarieties) (a) (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.RealCond_2 (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  have h' : ∀ α, ∃ z, R.MesUnif (Z' α) z := fun α => (h α).imp fun z hz =>
    UFTopUnif.LocMeasureCond_2.monoValueNonneg_2 hz (fun _ => l α) (UFTopUnif.monoValueNonneg_3 hz.1 (fun _ => l α) fun _ => e α)
  by_cases hi : R.MeasureUniformOnCond_2 Z
  · obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
    exact (S.overEqUnfoldGt h hE a).isomorphicA (S.overEqUnfoldGt h' (hE.fEqIsBigO e) a)
  · rw [S.aEqZero_7 hi, S.aEqZero_7 fun hi' => hi
      (hi'.monoValueNonneg_2 l (locAux_43 h) (UFTopUnif.monoValueNonneg_3 (locAux_43 h) l e).symm)]
/-- 分情形证明和式恒等式。 -/
theorem updateEq_2 [DecidableEq σ] (Z : σ → smVarieties) (α γ : σ) (β χ : unifOnA) (a) (hNeA : α ≠ γ)
    (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (hi : R.MeasureUniformOnCond_2 Z) (hβ : R.FilterExp2 β) (bothAux_3 : R.FilterExp2 χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.MesUnif (β • Z α + χ • Z γ) z)
    (hl : ∀ l, subMemL (fun j => a (α, j)) l ≤ subMemL (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
  have h' : ∀ δ, ∃ z, R.MesUnif (Function.update Z α (β • Z α + χ • Z γ) δ) z := fun δ => by
    by_cases hδ : δ = α
    · rwa [hδ, Function.update_self]
    · rw [Function.update_of_ne hδ]
      exact h δ
  refine ((S.overEqUnfoldGt h' (hE.mvPDvdEval hNeA hβ h0) a).congr (isLittleOZeroMono ?_)).isomorphicA (S.overEqUnfoldGt h hE a)
  filter_upwards [S.lam3, hE.1, IdxDiscrete.filterPrimesIsUnit hβ h0] with p hζ hu unit using hζ.mvPDvdEval _ a α γ _ _ hNeA unit hu hl
/-- 改写后证明S.D的上界。 -/
theorem mulBoundAux_50 (Z : smVarieties) (z) (a : Fin R.n → ℝ≥0) (h : R.MesUnif Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ eNNRealLeMetric R.n S.κ a * R.logLeRk2 z := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow h.1 (UFTopUnif.LocMeasureCond_2.cardCompTendsto h)
  obtain ⟨x, hx, red⟩ := S.overEq (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.overEqUnfoldGt (fun _ => ⟨z, h⟩) hE _).isomorphicA red]
  refine hx.trans_eq ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, eNNRealLeMetric, Finset.sum_mul, mul_assoc]
end IndepH
end APF.Ultralimits
end
end
