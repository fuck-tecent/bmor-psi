import Mathlib
import Conjectures.ArxivProblems.MagicStateRank.StabilizerCore

/-!
# Binary Symplectic Algebra and Local Clifford Transformations

Defines Weyl–Heisenberg Pauli operators `pauliAct`, the projective stabilizer
submodule `stabSubmodule`, and elementary local Clifford transformations
(`hadamard`, `phaseS`, `cnot`, `cz`, `swapCoord`) represented explicitly by
invertible complex kernels together with their induced binary symplectic
automorphisms. Proves the three normal-form lemmas needed for the tripartite
stabilizer price bound:
1. `exists_cliff_to_Z0`: move any nonzero vector to `Z₀`.
2. `exists_cliff_to_ZX0`: move any hyperbolic pair to `(Z₀, X₀)`.
3. `exists_cliff_lagrangian_to_pureZ`: move any Lagrangian subspace to pure-`Z`.
-/

noncomputable section

namespace MagicStateRank

open scoped BigOperators

/-- Binary phase space `(u, v)` on register `α`, representing `X^u Z^v`. -/
abbrev PhaseSpace (α : Type) := (α → ZMod 2) × (α → ZMod 2)

/-- Dot product over `ZMod 2`. -/
def bitDot {α : Type} [Fintype α] (u v : α → ZMod 2) : ZMod 2 :=
  ∑ i : α, u i * v i

/-- Standard binary symplectic form `ω((u₁,v₁), (u₂,v₂)) = u₁·v₂ + v₁·u₂`. -/
def sympForm {α : Type} [Fintype α] (p q : PhaseSpace α) : ZMod 2 :=
  bitDot p.1 q.2 + bitDot p.2 q.1

lemma bitDot_comm {α : Type} [Fintype α] (u v : α → ZMod 2) : bitDot u v = bitDot v u := by
  simp only [bitDot]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma bitDot_add_left {α : Type} [Fintype α] (u₁ u₂ v : α → ZMod 2) :
    bitDot (u₁ + u₂) v = bitDot u₁ v + bitDot u₂ v := by
  simp only [bitDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma bitDot_add_right {α : Type} [Fintype α] (u v₁ v₂ : α → ZMod 2) :
    bitDot u (v₁ + v₂) = bitDot u v₁ + bitDot u v₂ := by
  simp only [bitDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma bitDot_zero_left {α : Type} [Fintype α] (v : α → ZMod 2) : bitDot 0 v = 0 := by
  simp [bitDot]

lemma bitDot_zero_right {α : Type} [Fintype α] (u : α → ZMod 2) : bitDot u 0 = 0 := by
  simp [bitDot]

lemma bitDot_single_left {α : Type} [Fintype α] [DecidableEq α] (j : α) (v : α → ZMod 2) :
    bitDot (Pi.single j 1) v = v j := by
  simp [bitDot, Pi.single_apply]

lemma bitDot_single_right {α : Type} [Fintype α] [DecidableEq α] (u : α → ZMod 2) (j : α) :
    bitDot u (Pi.single j 1) = u j := by
  rw [bitDot_comm, bitDot_single_left]

lemma sympForm_symm {α : Type} [Fintype α] (p q : PhaseSpace α) :
    sympForm p q = sympForm q p := by
  simp only [sympForm, bitDot_comm p.1 q.2, bitDot_comm p.2 q.1, add_comm]

lemma sympForm_self {α : Type} [Fintype α] (p : PhaseSpace α) : sympForm p p = 0 := by
  simp only [sympForm, bitDot_comm p.2 p.1, zmod2_add_self]

lemma sympForm_add_left {α : Type} [Fintype α] (p₁ p₂ q : PhaseSpace α) :
    sympForm (p₁ + p₂) q = sympForm p₁ q + sympForm p₂ q := by
  simp only [sympForm, Prod.fst_add, Prod.snd_add, bitDot_add_left]
  ring

lemma sympForm_add_right {α : Type} [Fintype α] (p q₁ q₂ : PhaseSpace α) :
    sympForm p (q₁ + q₂) = sympForm p q₁ + sympForm p q₂ := by
  rw [sympForm_symm, sympForm_add_left, sympForm_symm q₁, sympForm_symm q₂]

/-- Nondegeneracy of `sympForm` as a linear isomorphism `PhaseSpace α → Dual`. -/
def sympDual {α : Type} [Fintype α] :
    PhaseSpace α →ₗ[ZMod 2] (PhaseSpace α →ₗ[ZMod 2] ZMod 2) where
  toFun p :=
    { toFun := fun q => sympForm p q
      map_add' := fun q₁ q₂ => sympForm_add_right p q₁ q₂
      map_smul' := fun r q => by
        rcases zmod2_eq_zero_or_one r with rfl | rfl
        · simp [sympForm, bitDot]
        · simp }
  map_add' p₁ p₂ := LinearMap.ext fun q => sympForm_add_left p₁ p₂ q
  map_smul' r p := LinearMap.ext fun q => by
    rcases zmod2_eq_zero_or_one r with rfl | rfl
    · simp [sympForm, bitDot]
    · simp

lemma sympDual_injective {α : Type} [Fintype α] : Function.Injective (sympDual (α := α)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext j
  · have h := congrFun (congrArg DFunLike.coe hp) (0, Pi.single j 1)
    simpa [sympDual, sympForm, bitDot_zero_right, bitDot_single_right] using h
  · have h := congrFun (congrArg DFunLike.coe hp) (Pi.single j 1, 0)
    simpa [sympDual, sympForm, bitDot_zero_right, bitDot_single_right] using h

/-- Symplectic orthogonal complement of a subspace `L ≤ PhaseSpace α`. -/
def sympOrth {α : Type} [Fintype α] (L : Submodule (ZMod 2) (PhaseSpace α)) :
    Submodule (ZMod 2) (PhaseSpace α) :=
  Submodule.mk
    (AddSubmonoid.mk
      (AddSubsemigroup.mk {p | ∀ q ∈ L, sympForm p q = 0}
        (fun {p₁ p₂} h₁ h₂ q hq => by rw [sympForm_add_left, h₁ q hq, h₂ q hq, add_zero]))
      (fun q _ => by simp [sympForm, bitDot]))
    (fun r {p} hp q hq => by
      rcases zmod2_eq_zero_or_one r with rfl | rfl
      · simp [sympForm, bitDot]
      · simpa using hp q hq)

/-- Dimension formula: `finrank L + finrank (sympOrth L) = 2 * card α`. -/
lemma finrank_add_finrank_sympOrth {α : Type} [Fintype α]
    (L : Submodule (ZMod 2) (PhaseSpace α)) :
    Module.finrank (ZMod 2) L + Module.finrank (ZMod 2) (sympOrth L) = 2 * Fintype.card α := by
  let rest : PhaseSpace α →ₗ[ZMod 2] (L →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun p => (sympDual p).comp L.subtype
      map_add' := fun p₁ p₂ => by ext q; exact sympForm_add_left p₁ p₂ q.1
      map_smul' := fun r p => by
        ext q
        rcases zmod2_eq_zero_or_one r with rfl | rfl
        · simp [sympDual, sympForm, bitDot]
        · simp }
  have hker : LinearMap.ker rest = sympOrth L := by
    ext p
    simp only [LinearMap.mem_ker, sympOrth, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, LinearMap.ext_iff, LinearMap.zero_apply]
    constructor
    · intro h q hq; exact h ⟨q, hq⟩
    · intro h q; exact h q.1 q.2
  have hsurj : Function.Surjective rest := by
    classical
    intro φ
    obtain ⟨K, hK⟩ := Submodule.exists_isCompl L
    let ψ : PhaseSpace α →ₗ[ZMod 2] ZMod 2 := φ.comp (Submodule.projectionOnto L K hK)
    refine ⟨(fun i => ψ (0, Pi.single i 1), fun i => ψ (Pi.single i 1, 0)), ?_⟩
    ext q
    change sympForm (fun i => ψ (0, Pi.single i 1), fun i => ψ (Pi.single i 1, 0)) q.1 = φ q
    have hq_exp : q.1 =
        (∑ i : α, q.1.1 i • ((Pi.single i (1 : ZMod 2), (0 : α → ZMod 2)) : PhaseSpace α)) +
        (∑ i : α, q.1.2 i • (((0 : α → ZMod 2), Pi.single i (1 : ZMod 2)) : PhaseSpace α)) := by
      ext k
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    have hψq : ψ q.1 =
        sympForm (fun i => ψ (0, Pi.single i 1), fun i => ψ (Pi.single i 1, 0)) q.1 := by
      conv_lhs => rw [hq_exp]
      rw [map_add, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul, sympForm, bitDot]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [← hψq]
    change φ (Submodule.projectionOnto L K hK q.1) = φ q
    rw [Submodule.projectionOnto_apply_left hK q]
  have hrk := LinearMap.finrank_range_add_finrank_ker rest
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Subspace.dual_finrank_eq] at hrk
  have hdim : Module.finrank (ZMod 2) (PhaseSpace α) = 2 * Fintype.card α := by
    rw [Module.finrank_prod, Module.finrank_pi, two_mul]
  omega

/-- A subspace `L ≤ PhaseSpace α` is isotropic if `L ≤ sympOrth L`. -/
def IsIsotropic {α : Type} [Fintype α] (L : Submodule (ZMod 2) (PhaseSpace α)) : Prop :=
  ∀ p ∈ L, ∀ q ∈ L, sympForm p q = 0

lemma finrank_le_of_isIsotropic {α : Type} [Fintype α]
    {L : Submodule (ZMod 2) (PhaseSpace α)} (hL : IsIsotropic L) :
    Module.finrank (ZMod 2) L ≤ Fintype.card α := by
  have hle : L ≤ sympOrth L := fun p hp q hq => hL p hp q hq
  have hdim := Submodule.finrank_mono hle
  have hsum := finrank_add_finrank_sympOrth L
  omega

lemma sympOrth_eq_of_lagrangian {α : Type} [Fintype α]
    {L : Submodule (ZMod 2) (PhaseSpace α)} (hL : IsIsotropic L)
    (hrk : Module.finrank (ZMod 2) L = Fintype.card α) :
    sympOrth L = L := by
  have hle : L ≤ sympOrth L := fun p hp q hq => hL p hp q hq
  have hsum := finrank_add_finrank_sympOrth L
  have heq : Module.finrank (ZMod 2) L = Module.finrank (ZMod 2) (sympOrth L) := by omega
  exact (Submodule.eq_of_le_of_finrank_eq hle heq).symm

/-! ## Weyl–Heisenberg Pauli action and projective stabilizer submodule -/

/-- Phase-free Weyl–Heisenberg Pauli action `(P_{u,v} f)(x) = (-1)^(v·x) f(x + u)`. -/
def pauliAct {α : Type} [Fintype α] (p : PhaseSpace α)
    (f : (α → ZMod 2) → ℂ) : (α → ZMod 2) → ℂ :=
  fun x => (-1 : ℂ) ^ (bitDot p.2 x).val * f (x + p.1)

lemma pauliAct_zero {α : Type} [Fintype α] (f : (α → ZMod 2) → ℂ) :
    pauliAct (0 : PhaseSpace α) f = f := by
  funext x
  simp [pauliAct, bitDot_zero_left]

lemma pauliAct_comp {α : Type} [Fintype α] (p q : PhaseSpace α) (f : (α → ZMod 2) → ℂ) :
    pauliAct p (pauliAct q f) =
      fun x => (-1 : ℂ) ^ (bitDot q.2 p.1).val * pauliAct (p + q) f x := by
  funext x
  simp only [pauliAct, Prod.fst_add, Prod.snd_add, bitDot_add_left, bitDot_add_right,
    neg_one_pow_zmod2_add, add_assoc]
  ring

lemma pauliAct_comm {α : Type} [Fintype α] (p q : PhaseSpace α) (f : (α → ZMod 2) → ℂ) :
    pauliAct p (pauliAct q f) =
      fun x => (-1 : ℂ) ^ (sympForm p q).val * pauliAct q (pauliAct p f) x := by
  funext x
  rw [pauliAct_comp p q f, pauliAct_comp q p f, add_comm q p]
  simp only [sympForm, bitDot_comm p.1 q.2, bitDot_comm p.2 q.1, neg_one_pow_zmod2_add]
  have hsq : (-1 : ℂ) ^ (bitDot p.2 q.1).val * (-1 : ℂ) ^ (bitDot p.2 q.1).val = 1 := by
    rw [← neg_one_pow_zmod2_add, zmod2_add_self]; simp
  calc
    (-1 : ℂ) ^ (bitDot q.2 p.1).val * pauliAct (p + q) f x
        = (-1 : ℂ) ^ (bitDot q.2 p.1).val *
            ((-1 : ℂ) ^ (bitDot p.2 q.1).val * (-1 : ℂ) ^ (bitDot p.2 q.1).val) *
            pauliAct (p + q) f x := by rw [hsq, mul_one]
    _ = ((-1 : ℂ) ^ (bitDot q.2 p.1).val * (-1 : ℂ) ^ (bitDot p.2 q.1).val) *
            ((-1 : ℂ) ^ (bitDot p.2 q.1).val * pauliAct (p + q) f x) := by ring
    _ = ((-1 : ℂ) ^ (bitDot q.2 p.1).val * (-1 : ℂ) ^ (bitDot q.1 p.2).val) *
            ((-1 : ℂ) ^ (bitDot q.1 p.2).val * pauliAct (p + q) f x) := by
              rw [bitDot_comm p.2 q.1]

lemma pauliAct_smul {α : Type} [Fintype α] (p : PhaseSpace α) (c : ℂ)
    (f : (α → ZMod 2) → ℂ) :
    pauliAct p (fun x => c * f x) = fun x => c * pauliAct p f x := by
  funext x; simp only [pauliAct]; ring

/-- Projective stabilizer submodule `S(f) = { p | ∃ λ ≠ 0, pauliAct p f = λ • f }`. -/
def stabSubmodule {α : Type} [Fintype α] (f : (α → ZMod 2) → ℂ) :
    Submodule (ZMod 2) (PhaseSpace α) :=
  Submodule.mk
    (AddSubmonoid.mk
      (AddSubsemigroup.mk {p | ∃ c : ℂ, c ≠ 0 ∧ pauliAct p f = fun x => c * f x}
        (fun {p q} hp hq => by
          rcases hp with ⟨c₁, hc₁, h₁⟩
          rcases hq with ⟨c₂, hc₂, h₂⟩
          refine ⟨(-1 : ℂ) ^ (bitDot q.2 p.1).val * c₁ * c₂, ?_, ?_⟩
          · have hsign : (-1 : ℂ) ^ (bitDot q.2 p.1).val ≠ 0 := pow_ne_zero _ (by norm_num)
            exact mul_ne_zero (mul_ne_zero hsign hc₁) hc₂
          · funext x
            have hcomp := congrFun (pauliAct_comp p q f) x
            rw [h₂, pauliAct_smul, h₁] at hcomp
            have hsq : (-1 : ℂ) ^ (bitDot q.2 p.1).val * (-1 : ℂ) ^ (bitDot q.2 p.1).val = 1 := by
              rw [← neg_one_pow_zmod2_add, zmod2_add_self]; simp
            calc
              pauliAct (p + q) f x = 1 * pauliAct (p + q) f x := by ring
              _ = (-1 : ℂ) ^ (bitDot q.2 p.1).val *
                    ((-1 : ℂ) ^ (bitDot q.2 p.1).val * pauliAct (p + q) f x) := by
                      rw [← mul_assoc, hsq, one_mul]
              _ = (-1 : ℂ) ^ (bitDot q.2 p.1).val * (c₂ * (c₁ * f x)) := by rw [← hcomp]
              _ = (-1 : ℂ) ^ (bitDot q.2 p.1).val * c₁ * c₂ * f x := by ring))
      ⟨1, one_ne_zero, by rw [pauliAct_zero]; funext x; simp⟩)
    (fun r {p} hp => by
      rcases zmod2_eq_zero_or_one r with rfl | rfl
      · simp only [zero_smul]
        exact ⟨1, one_ne_zero, by rw [pauliAct_zero]; funext x; simp⟩
      · simpa using hp)

lemma stabSubmodule_isIsotropic {α : Type} [Fintype α]
    {f : (α → ZMod 2) → ℂ} (hf : f ≠ 0) :
    IsIsotropic (stabSubmodule f) := by
  intro p hp q hq
  rcases hp with ⟨c₁, hc₁, h₁⟩
  rcases hq with ⟨c₂, hc₂, h₂⟩
  have hex : ∃ x, f x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf (funext hall)
  rcases hex with ⟨x, hx⟩
  have hcomm := congrFun (pauliAct_comm p q f) x
  rw [h₂, pauliAct_smul, h₁, pauliAct_smul, h₂] at hcomm
  have heq : c₂ * (c₁ * f x) = (-1 : ℂ) ^ (sympForm p q).val * (c₁ * (c₂ * f x)) := hcomm
  have hne : c₁ * c₂ * f x ≠ 0 := mul_ne_zero (mul_ne_zero hc₁ hc₂) hx
  have hsign : (-1 : ℂ) ^ (sympForm p q).val = 1 := by
    apply mul_right_cancel₀ hne
    calc
      (-1 : ℂ) ^ (sympForm p q).val * (c₁ * c₂ * f x)
          = (-1 : ℂ) ^ (sympForm p q).val * (c₁ * (c₂ * f x)) := by ring
      _ = c₂ * (c₁ * f x) := heq.symm
      _ = 1 * (c₁ * c₂ * f x) := by ring
  rcases zmod2_eq_zero_or_one (sympForm p q) with h0 | h1
  · exact h0
  · rw [h1, ZMod.val_one, pow_one] at hsign
    norm_num at hsign

/-- Every nonzero `IsStabOn` state has a Lagrangian projective stabilizer submodule. -/
theorem stabSubmodule_finrank_of_isStabOn {α : Type} [Fintype α]
    {f : (α → ZMod 2) → ℂ} (hf0 : f ≠ 0) (hf : IsStabOn f) :
    Module.finrank (ZMod 2) (stabSubmodule f) = Fintype.card α := by
  rcases hf with ⟨c, U, t, l, q, rfl⟩
  have hc : c ≠ 0 := by
    intro hc0; apply hf0; funext x; simp [hc0]
  -- Define linear map `vMap : U → (α → ZMod 2)` encoding the Z-shift from translating by `u ∈ U`.
  let vMap : (α → ZMod 2) →ₗ[ZMod 2] (α → ZMod 2) :=
    { toFun := fun u k => bitDot l u * l k + ∑ i, (q i k + q k i) * u i
      map_add' := fun u₁ u₂ => by
        funext k
        simp only [Pi.add_apply, bitDot_add_right, add_mul, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun r u => by
        funext k
        rcases zmod2_eq_zero_or_one r with rfl | rfl
        · simp [bitDot]
        · simp }
  -- Orthogonal complement `U⊥` under `bitDot`.
  let Uorth : Submodule (ZMod 2) (α → ZMod 2) :=
    Submodule.mk
      (AddSubmonoid.mk
        (AddSubsemigroup.mk {w | ∀ u ∈ U, bitDot w u = 0}
          (fun {w₁ w₂} h₁ h₂ u hu => by rw [bitDot_add_left, h₁ u hu, h₂ u hu, add_zero]))
        (fun u _ => bitDot_zero_left u))
      (fun r {w} hw u hu => by
        rcases zmod2_eq_zero_or_one r with rfl | rfl
        · simp [bitDot]
        · simpa using hw u hu)
  -- Show `(u, vMap u) ∈ stabSubmodule` for every `u ∈ U`.
  have hU_mem : ∀ u ∈ U, (u, vMap u) ∈ stabSubmodule (fun x => c * stabEvalOn U t l q x) := by
    intro u hu
    let lam : ℂ := Complex.I ^ (bitDot l u).val * (-1 : ℂ) ^ (∑ i, ∑ k, q i k * u i * u k).val
    refine ⟨lam, mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ (by norm_num)), ?_⟩
    funext x
    simp only [pauliAct, stabEvalOn]
    have hmem_iff : (x + u - t ∈ U) ↔ (x - t ∈ U) := by
      constructor
      · intro h
        have : x - t = (x + u - t) - u := by abel
        rw [this]; exact U.sub_mem h hu
      · intro h
        have : x + u - t = (x - t) + u := by abel
        rw [this]; exact U.add_mem h hu
    by_cases hmem : x - t ∈ U
    · simp only [hmem, hmem_iff.mpr hmem, ↓reduceIte]
      have hlin : (∑ i, l i * (x + u) i) = bitDot l x + bitDot l u := by
        simp only [bitDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      have hquad : (∑ i, ∑ k, q i k * (x + u) i * (x + u) k) =
          (∑ i, ∑ k, q i k * x i * x k) + (∑ i, ∑ k, q i k * u i * u k) +
          ∑ k, (∑ i, (q i k + q k i) * u i) * x k := by
        have hexp : (∑ i, ∑ k, q i k * (x + u) i * (x + u) k) =
            (∑ i, ∑ k, q i k * x i * x k) + (∑ i, ∑ k, q i k * u i * u k) +
            (∑ i, ∑ k, q i k * u i * x k) + (∑ i, ∑ k, q i k * x i * u k) := by
          simp only [Pi.add_apply]
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
        rw [hexp, add_assoc]
        congr 1
        have hswap : (∑ i, ∑ k, q i k * x i * u k) = ∑ i, ∑ k, q k i * u i * x k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
        rw [hswap, ← Finset.sum_add_distrib]
        conv_lhs =>
          arg 2; ext i
          rw [← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hdot : bitDot (vMap u) x =
          bitDot l u * bitDot l x + ∑ k, (∑ i, (q i k + q k i) * u i) * x k := by
        simp only [bitDot, vMap, LinearMap.coe_mk, AddHom.coe_mk, add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hbit : (∑ i, l i * x i) = bitDot l x := rfl
      rw [hlin, hquad, hdot, hbit, I_pow_zmod2_add, neg_one_pow_zmod2_add,
        neg_one_pow_zmod2_add, neg_one_pow_zmod2_add]
      set a := bitDot l x
      set b := bitDot l u
      set s := ∑ k, (∑ i, (q i k + q k i) * u i) * x k
      have hba : b * a = a * b := mul_comm b a
      have hsq1 : (-1 : ℂ) ^ (a * b).val * (-1 : ℂ) ^ (a * b).val = 1 := by
        rw [← neg_one_pow_zmod2_add, zmod2_add_self]; simp
      have hsq2 : (-1 : ℂ) ^ s.val * (-1 : ℂ) ^ s.val = 1 := by
        rw [← neg_one_pow_zmod2_add, zmod2_add_self]; simp
      rw [hba]
      calc
        (-1 : ℂ) ^ (a * b).val * (-1 : ℂ) ^ s.val *
            (c * (Complex.I ^ a.val * Complex.I ^ b.val * (-1 : ℂ) ^ (a * b).val *
              ((-1 : ℂ) ^ (∑ i, ∑ k, q i k * x i * x k).val *
                (-1 : ℂ) ^ (∑ i, ∑ k, q i k * u i * u k).val * (-1 : ℂ) ^ s.val)))
            = ((-1 : ℂ) ^ (a * b).val * (-1 : ℂ) ^ (a * b).val) *
              ((-1 : ℂ) ^ s.val * (-1 : ℂ) ^ s.val) *
              (lam * (c * (Complex.I ^ a.val * (-1 : ℂ) ^ (∑ i, ∑ k, q i k * x i * x k).val))) := by
                simp only [lam]; ring
        _ = lam * (c * (Complex.I ^ a.val * (-1 : ℂ) ^ (∑ i, ∑ k, q i k * x i * x k).val)) := by
              rw [hsq1, hsq2, one_mul, one_mul]
    · simp [hmem, hmem_iff]
  -- Show `(0, w) ∈ stabSubmodule` for every `w ∈ Uorth`.
  have hO_mem : ∀ w ∈ Uorth, (0, w) ∈ stabSubmodule (fun x => c * stabEvalOn U t l q x) := by
    intro w hw
    refine ⟨(-1 : ℂ) ^ (bitDot w t).val, pow_ne_zero _ (by norm_num), ?_⟩
    funext x
    simp only [pauliAct, stabEvalOn]
    rw [add_zero]
    by_cases hmem : x - t ∈ U
    · simp only [hmem, ↓reduceIte]
      have hx : bitDot w x = bitDot w t := by
        have h0 : bitDot w (x - t) = 0 := hw (x - t) hmem
        have hsub : x = (x - t) + t := by abel
        rw [hsub, bitDot_add_right, h0, zero_add]
      rw [hx]
    · simp [hmem]
  -- Embed `U × Uorth` injectively into `stabSubmodule f`.
  let emb : (U × Uorth) →ₗ[ZMod 2] stabSubmodule (fun x => c * stabEvalOn U t l q x) :=
    { toFun := fun p =>
        ⟨(p.1.1, vMap p.1.1 + p.2.1), by
          have h1 := hU_mem p.1.1 p.1.2
          have h2 := hO_mem p.2.1 p.2.2
          have hadd := (stabSubmodule _).add_mem h1 h2
          simpa using hadd⟩
      map_add' := fun p₁ p₂ => by
        ext
        · rfl
        · simp [map_add]; abel
      map_smul' := fun r p => by
        ext
        · rfl
        · simp [map_smul] }
  have hinj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ h
    have hval := congrArg Subtype.val h
    have hu0 : u = 0 := congrArg Prod.fst hval
    have hw0 : vMap u + w = 0 := congrArg Prod.snd hval
    subst hu0
    simp only [map_zero, zero_add] at hw0
    subst hw0
    rfl
  -- Compute `finrank U + finrank Uorth = card α`.
  have hU_orth_dim : Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) Uorth = Fintype.card α := by
    let dotMap : (α → ZMod 2) →ₗ[ZMod 2] (U →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun w =>
          { toFun := fun u => bitDot w u.1
            map_add' := fun u₁ u₂ => bitDot_add_right w u₁.1 u₂.1
            map_smul' := fun r u => by
              rcases zmod2_eq_zero_or_one r with rfl | rfl
              · simp [bitDot]
              · simp }
        map_add' := fun w₁ w₂ => by ext u; exact bitDot_add_left w₁ w₂ u.1
        map_smul' := fun r w => by
          ext u
          rcases zmod2_eq_zero_or_one r with rfl | rfl
          · simp [bitDot]
          · simp }
    have hker : LinearMap.ker dotMap = Uorth := by
      ext w
      simp only [LinearMap.mem_ker, Uorth, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, LinearMap.ext_iff, LinearMap.zero_apply]
      exact ⟨fun h u hu => h ⟨u, hu⟩, fun h u => h u.1 u.2⟩
    have hsurj : Function.Surjective dotMap := by
      classical
      intro φ
      obtain ⟨K, hK⟩ := Submodule.exists_isCompl U
      let ψ : (α → ZMod 2) →ₗ[ZMod 2] ZMod 2 := φ.comp (Submodule.projectionOnto U K hK)
      refine ⟨fun i => ψ (Pi.single i 1), ?_⟩
      ext u
      change bitDot (fun i => ψ (Pi.single i 1)) u.1 = φ u
      have hu_exp : u.1 = ∑ i : α, u.1 i • Pi.single i (1 : ZMod 2) := by
        funext k; simp [Finset.sum_apply, Pi.single_apply]
      have hψu : ψ u.1 = bitDot (fun i => ψ (Pi.single i 1)) u.1 := by
        conv_lhs => rw [hu_exp]
        rw [map_sum]
        simp only [bitDot, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [← hψu]
      change φ (Submodule.projectionOnto U K hK u.1) = φ u
      rw [Submodule.projectionOnto_apply_left hK u]
    have hrk := LinearMap.finrank_range_add_finrank_ker dotMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Subspace.dual_finrank_eq,
      Module.finrank_pi] at hrk
    exact hrk
  have hge : Fintype.card α ≤ Module.finrank (ZMod 2) (stabSubmodule (fun x => c * stabEvalOn U t l q x)) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_prod, hU_orth_dim] at h1
    exact h1
  have hle : Module.finrank (ZMod 2) (stabSubmodule (fun x => c * stabEvalOn U t l q x)) ≤ Fintype.card α :=
    finrank_le_of_isIsotropic (stabSubmodule_isIsotropic hf0)
  omega

/-! ## Elementary local Clifford transformations with explicit invertible kernels -/

/-- A local Clifford transformation on register `α`: an explicit invertible kernel
`K` together with its inverse kernel `Kinv` and induced symplectic automorphism `symp`. -/
structure LocalCliff (α : Type) [Fintype α] [DecidableEq α] where
  K : (α → ZMod 2) → (α → ZMod 2) → ℂ
  Kinv : (α → ZMod 2) → (α → ZMod 2) → ℂ
  symp : PhaseSpace α ≃ₗ[ZMod 2] PhaseSpace α
  left_inv : ∀ x y, (∑ z, K x z * Kinv z y) = if x = y then 1 else 0
  right_inv : ∀ x y, (∑ z, Kinv x z * K z y) = if x = y then 1 else 0
  pauli_conj : ∀ (p : PhaseSpace α),
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ (f : (α → ZMod 2) → ℂ),
      pauliAct (symp p) (fun y => ∑ x, f x * K x y) =
        fun y => μ * ∑ x, pauliAct p f x * K x y

namespace LocalCliff

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Action of a `LocalCliff` transformation on state vectors. -/
def apply (G : LocalCliff α) (f : (α → ZMod 2) → ℂ) : (α → ZMod 2) → ℂ :=
  fun y => ∑ x, f x * G.K x y

/-- Inverse action of a `LocalCliff` transformation. -/
def applyInv (G : LocalCliff α) (f : (α → ZMod 2) → ℂ) : (α → ZMod 2) → ℂ :=
  fun y => ∑ x, f x * G.Kinv x y

lemma applyInv_apply (G : LocalCliff α) (f : (α → ZMod 2) → ℂ) :
    G.applyInv (G.apply f) = f := by
  classical
  funext y
  simp only [applyInv, apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ x, (∑ z, f x * G.K x z * G.Kinv z y) = if x = y then f x else 0 := by
    intro x
    simp_rw [mul_assoc, ← Finset.mul_sum, G.left_inv]
    split_ifs <;> simp
  simp_rw [h]
  simp

lemma apply_applyInv (G : LocalCliff α) (f : (α → ZMod 2) → ℂ) :
    G.apply (G.applyInv f) = f := by
  classical
  funext y
  simp only [applyInv, apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ x, (∑ z, f x * G.Kinv x z * G.K z y) = if x = y then f x else 0 := by
    intro x
    simp_rw [mul_assoc, ← Finset.mul_sum, G.right_inv]
    split_ifs <;> simp
  simp_rw [h]
  simp

lemma apply_ne_zero (G : LocalCliff α) {f : (α → ZMod 2) → ℂ} (hf : f ≠ 0) :
    G.apply f ≠ 0 := by
  intro h0
  apply hf
  rw [← G.applyInv_apply f, h0]
  funext y; simp [applyInv]

/-- Identity local Clifford transformation. -/
def id (α : Type) [Fintype α] [DecidableEq α] : LocalCliff α where
  K x y := if x = y then 1 else 0
  Kinv x y := if x = y then 1 else 0
  symp := LinearEquiv.refl (ZMod 2) (PhaseSpace α)
  left_inv x y := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz; simp [hz.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  right_inv x y := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz; simp [hz.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  pauli_conj p := ⟨1, one_ne_zero, fun f => by
    funext y
    have h1 : (fun y => ∑ x, f x * (if x = y then (1 : ℂ) else 0)) = f := by
      funext z; simp
    rw [h1]
    simp⟩

/-- Composition `G₂ ∘ G₁`: applies `G₁` first, then `G₂`. -/
def comp (G₂ G₁ : LocalCliff α) : LocalCliff α where
  K x z := ∑ y, G₁.K x y * G₂.K y z
  Kinv z x := ∑ y, G₂.Kinv z y * G₁.Kinv y x
  symp := G₁.symp.trans G₂.symp
  left_inv x w := by
    calc
      (∑ z, (∑ y, G₁.K x y * G₂.K y z) * (∑ y', G₂.Kinv z y' * G₁.Kinv y' w))
          = ∑ y, ∑ y', G₁.K x y * (∑ z, G₂.K y z * G₂.Kinv z y') * G₁.Kinv y' w := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y' _ => ?_
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ y, G₁.K x y * G₁.Kinv y w := by
            refine Finset.sum_congr rfl fun y _ => ?_
            simp_rw [G₂.left_inv]
            rw [Finset.sum_eq_single y]
            · simp
            · intro y' _ hy'
              rw [ite_eq_right_of_eq_false _ _ (eq_false hy'.symm), mul_zero, zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim
      _ = if x = w then 1 else 0 := G₁.left_inv x w
  right_inv x w := by
    calc
      (∑ z, (∑ y, G₂.Kinv x y * G₁.Kinv y z) * (∑ y', G₁.K z y' * G₂.K y' w))
          = ∑ y, ∑ y', G₂.Kinv x y * (∑ z, G₁.Kinv y z * G₁.K z y') * G₂.K y' w := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y' _ => ?_
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ y, G₂.Kinv x y * G₂.K y w := by
            refine Finset.sum_congr rfl fun y _ => ?_
            simp_rw [G₁.right_inv]
            rw [Finset.sum_eq_single y]
            · simp
            · intro y' _ hy'
              rw [ite_eq_right_of_eq_false _ _ (eq_false hy'.symm), mul_zero, zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim
      _ = if x = w then 1 else 0 := G₂.right_inv x w
  pauli_conj p := by
    obtain ⟨μ₁, hμ₁, hp₁⟩ := G₁.pauli_conj p
    obtain ⟨μ₂, hμ₂, hp₂⟩ := G₂.pauli_conj (G₁.symp p)
    refine ⟨μ₂ * μ₁, mul_ne_zero hμ₂ hμ₁, fun f => ?_⟩
    have hcomp_apply : ∀ g : (α → ZMod 2) → ℂ,
        (fun z => ∑ x, g x * ∑ y, G₁.K x y * G₂.K y z) =
        fun z => ∑ y, (∑ x, g x * G₁.K x y) * G₂.K y z := by
      intro g; funext z
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hcomp_apply f]
    change pauliAct (G₂.symp (G₁.symp p)) _ = _
    rw [hp₂ (fun y => ∑ x, f x * G₁.K x y)]
    funext z
    rw [congrFun (hcomp_apply (pauliAct p f)) z]
    simp_rw [hp₁ f, mul_assoc, ← Finset.mul_sum]

/-- Single-qubit Hadamard gate on coordinate `j`: swaps `u j ↔ v j`. -/
def hadamard (j : α) : LocalCliff α where
  K x y := if (∀ i, i ≠ j → x i = y i) then (-1 : ℂ) ^ (x j * y j).val else 0
  Kinv x y := if (∀ i, i ≠ j → x i = y i) then (2 : ℂ)⁻¹ * (-1 : ℂ) ^ (x j * y j).val else 0
  symp :=
    { toFun := fun p => (Function.update p.1 j (p.2 j), Function.update p.2 j (p.1 j))
      invFun := fun p => (Function.update p.1 j (p.2 j), Function.update p.2 j (p.1 j))
      left_inv := fun p => by
        ext i <;> by_cases h : i = j <;> simp [h]
      right_inv := fun p => by
        ext i <;> by_cases h : i = j <;> simp [h]
      map_add' := fun p q => by
        ext i <;> by_cases h : i = j <;> simp [h]
      map_smul' := fun r p => by
        ext i <;> by_cases h : i = j <;> simp [h] }
  left_inv x y := by
    by_cases hrest : ∀ i, i ≠ j → x i = y i
    · have hsum : (∑ z : α → ZMod 2,
          (if ∀ i, i ≠ j → x i = z i then (-1 : ℂ) ^ (x j * z j).val else 0) *
          (if ∀ i, i ≠ j → z i = y i then (2 : ℂ)⁻¹ * (-1 : ℂ) ^ (z j * y j).val else 0)) =
          ∑ b : ZMod 2, (2 : ℂ)⁻¹ * (-1 : ℂ) ^ ((x j + y j) * b).val := by
        let S : Finset (α → ZMod 2) := Finset.univ.image (fun b : ZMod 2 => Function.update x j b)
        have hsub : (∑ z : α → ZMod 2,
            (if ∀ i, i ≠ j → x i = z i then (-1 : ℂ) ^ (x j * z j).val else 0) *
            (if ∀ i, i ≠ j → z i = y i then (2 : ℂ)⁻¹ * (-1 : ℂ) ^ (z j * y j).val else 0)) =
            ∑ z ∈ S,
              (if ∀ i, i ≠ j → x i = z i then (-1 : ℂ) ^ (x j * z j).val else 0) *
              (if ∀ i, i ≠ j → z i = y i then (2 : ℂ)⁻¹ * (-1 : ℂ) ^ (z j * y j).val else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
          have hnot : ¬ (∀ i, i ≠ j → x i = z i) := by
            intro h
            apply hz
            refine Finset.mem_image.mpr ⟨z j, Finset.mem_univ _, ?_⟩
            funext i
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, h i hij]
          simp [hnot]
        rw [hsub, Finset.sum_image]
        · refine Finset.sum_congr rfl fun b _ => ?_
          have h1 : ∀ i, i ≠ j → x i = Function.update x j b i := fun i hi => by simp [hi]
          have h2 : ∀ i, i ≠ j → Function.update x j b i = y i := fun i hi => by simp [hi, hrest i hi]
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
          simp only [Function.update_self]
          rw [add_mul, neg_one_pow_zmod2_add, mul_comm (y j) b]
          ring
        · intro a _ b _ hab
          have := congrFun hab j
          simpa using this
      rw [hsum, sum_zmod2]
      have hxy_iff : (x = y) ↔ (x j = y j) := by
        constructor
        · intro h; rw [h]
        · intro h
          funext i
          by_cases hij : i = j
          · subst hij; exact h
          · exact hrest i hij
      rcases zmod2_eq_zero_or_one (x j) with hx | hx <;>
        rcases zmod2_eq_zero_or_one (y j) with hy | hy
      · have hxy : x = y := hxy_iff.mpr (by rw [hx, hy])
        simp only [hxy, ↓reduceIte, hy, add_zero, zero_mul, ZMod.val_zero, pow_zero, mul_one]
        norm_num
      · have hxy : x ≠ y := fun h => by have := hxy_iff.mp h; rw [hx, hy] at this; exact zero_ne_one this
        simp only [hxy, ↓reduceIte, hx, hy, zero_add, mul_zero, mul_one, ZMod.val_zero,
          ZMod.val_one, pow_zero, pow_one]
        norm_num
      · have hxy : x ≠ y := fun h => by have := hxy_iff.mp h; rw [hx, hy] at this; exact one_ne_zero this
        simp only [hxy, ↓reduceIte, hx, hy, add_zero, mul_zero, mul_one, ZMod.val_zero,
          ZMod.val_one, pow_zero, pow_one]
        norm_num
      · have hxy : x = y := hxy_iff.mpr (by rw [hx, hy])
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simp only [hxy, ↓reduceIte, hy, h11, zero_mul, ZMod.val_zero, pow_zero, mul_one]
        norm_num
    · have hne : x ≠ y := fun h => hrest (fun i _ => by rw [h])
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ i, i ≠ j → x i = z i
      · have h2 : ¬ (∀ i, i ≠ j → z i = y i) := fun h2 => hrest fun i hi => (h1 i hi).trans (h2 i hi)
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
  right_inv x y := by
    have hK : ∀ z : α → ZMod 2,
        (if ∀ i, i ≠ j → x i = z i then (2 : ℂ)⁻¹ * (-1 : ℂ) ^ (x j * z j).val else 0) *
        (if ∀ i, i ≠ j → z i = y i then (-1 : ℂ) ^ (z j * y j).val else 0) =
        (if ∀ i, i ≠ j → x i = z i then (-1 : ℂ) ^ (x j * z j).val else 0) *
        (if ∀ i, i ≠ j → z i = y i then (2 : ℂ)⁻¹ * (-1 : ℂ) ^ (z j * y j).val else 0) := by
      intro z; split_ifs <;> ring
    simp_rw [hK]
    by_cases hrest : ∀ i, i ≠ j → x i = y i
    · have hsum : (∑ z : α → ZMod 2,
          (if ∀ i, i ≠ j → x i = z i then (-1 : ℂ) ^ (x j * z j).val else 0) *
          (if ∀ i, i ≠ j → z i = y i then (2 : ℂ)⁻¹ * (-1 : ℂ) ^ (z j * y j).val else 0)) =
          ∑ b : ZMod 2, (2 : ℂ)⁻¹ * (-1 : ℂ) ^ ((x j + y j) * b).val := by
        let S : Finset (α → ZMod 2) := Finset.univ.image (fun b : ZMod 2 => Function.update x j b)
        have hsub : (∑ z : α → ZMod 2,
            (if ∀ i, i ≠ j → x i = z i then (-1 : ℂ) ^ (x j * z j).val else 0) *
            (if ∀ i, i ≠ j → z i = y i then (2 : ℂ)⁻¹ * (-1 : ℂ) ^ (z j * y j).val else 0)) =
            ∑ z ∈ S,
              (if ∀ i, i ≠ j → x i = z i then (-1 : ℂ) ^ (x j * z j).val else 0) *
              (if ∀ i, i ≠ j → z i = y i then (2 : ℂ)⁻¹ * (-1 : ℂ) ^ (z j * y j).val else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
          have hnot : ¬ (∀ i, i ≠ j → x i = z i) := by
            intro h
            apply hz
            refine Finset.mem_image.mpr ⟨z j, Finset.mem_univ _, ?_⟩
            funext i
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, h i hij]
          simp [hnot]
        rw [hsub, Finset.sum_image]
        · refine Finset.sum_congr rfl fun b _ => ?_
          have h1 : ∀ i, i ≠ j → x i = Function.update x j b i := fun i hi => by simp [hi]
          have h2 : ∀ i, i ≠ j → Function.update x j b i = y i := fun i hi => by simp [hi, hrest i hi]
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
          simp only [Function.update_self]
          rw [add_mul, neg_one_pow_zmod2_add, mul_comm (y j) b]
          ring
        · intro a _ b _ hab
          have := congrFun hab j
          simpa using this
      rw [hsum, sum_zmod2]
      have hxy_iff : (x = y) ↔ (x j = y j) := by
        constructor
        · intro h; rw [h]
        · intro h
          funext i
          by_cases hij : i = j
          · subst hij; exact h
          · exact hrest i hij
      rcases zmod2_eq_zero_or_one (x j) with hx | hx <;>
        rcases zmod2_eq_zero_or_one (y j) with hy | hy
      · have hxy : x = y := hxy_iff.mpr (by rw [hx, hy])
        simp only [hxy, ↓reduceIte, hy, add_zero, zero_mul, ZMod.val_zero, pow_zero, mul_one]
        norm_num
      · have hxy : x ≠ y := fun h => by have := hxy_iff.mp h; rw [hx, hy] at this; exact zero_ne_one this
        simp only [hxy, ↓reduceIte, hx, hy, zero_add, mul_zero, mul_one, ZMod.val_zero,
          ZMod.val_one, pow_zero, pow_one]
        norm_num
      · have hxy : x ≠ y := fun h => by have := hxy_iff.mp h; rw [hx, hy] at this; exact one_ne_zero this
        simp only [hxy, ↓reduceIte, hx, hy, add_zero, mul_zero, mul_one, ZMod.val_zero,
          ZMod.val_one, pow_zero, pow_one]
        norm_num
      · have hxy : x = y := hxy_iff.mpr (by rw [hx, hy])
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simp only [hxy, ↓reduceIte, hy, h11, zero_mul, ZMod.val_zero, pow_zero, mul_one]
        norm_num
    · have hne : x ≠ y := fun h => hrest (fun i _ => by rw [h])
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ i, i ≠ j → x i = z i
      · have h2 : ¬ (∀ i, i ≠ j → z i = y i) := fun h2 => hrest fun i hi => (h1 i hi).trans (h2 i hi)
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
  pauli_conj p := by
    refine ⟨(-1 : ℂ) ^ (p.1 j * p.2 j).val, pow_ne_zero _ (by norm_num), fun f => ?_⟩
    funext y
    simp only [pauliAct, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hrhs : (∑ x : α → ZMod 2,
          (-1 : ℂ) ^ (bitDot p.2 x).val * f (x + p.1) *
            (if ∀ i, i ≠ j → x i = y i then (-1 : ℂ) ^ (x j * y j).val else 0)) =
        ∑ x : α → ZMod 2,
          (-1 : ℂ) ^ (bitDot p.2 (x + p.1)).val * f x *
            (if ∀ i, i ≠ j → (x + p.1) i = y i then (-1 : ℂ) ^ ((x + p.1) j * y j).val else 0) := by
      refine (Fintype.sum_equiv (Equiv.addRight p.1) _ _ fun x => ?_).symm
      have hxx : x + p.1 + p.1 = x := by
        funext i; simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
      simp only [Equiv.coe_addRight, hxx]
      congr 1
    rw [hrhs, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcond : (∀ i, i ≠ j → x i = (y + Function.update p.1 j (p.2 j)) i) ↔
        (∀ i, i ≠ j → (x + p.1) i = y i) := by
      constructor <;> intro h i hi
      · have hi' := h i hi
        simp only [Pi.add_apply, Function.update_of_ne hi] at hi' ⊢
        rw [hi', add_assoc, zmod2_add_self, add_zero]
      · have hi' := h i hi
        simp only [Pi.add_apply, Function.update_of_ne hi] at hi' ⊢
        rw [← hi', add_assoc, zmod2_add_self, add_zero]
    by_cases hc : ∀ i, i ≠ j → (x + p.1) i = y i
    · have hc' : ∀ i, i ≠ j → x i = (y + Function.update p.1 j (p.2 j)) i := hcond.mpr hc
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc')]
      simp only [Pi.add_apply, Function.update_self]
      have hdot_diff : bitDot (Function.update p.2 j (p.1 j)) y + x j * (y j + p.2 j) =
          p.1 j * p.2 j + bitDot p.2 (x + p.1) + (x j + p.1 j) * y j := by
        have hsplit1 : bitDot (Function.update p.2 j (p.1 j)) y =
            p.1 j * y j + ∑ i ∈ Finset.univ.erase j, p.2 i * y i := by
          simp only [bitDot]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        have hsplit2 : bitDot p.2 (x + p.1) =
            p.2 j * (x j + p.1 j) + ∑ i ∈ Finset.univ.erase j, p.2 i * y i := by
          simp only [bitDot]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          congr 1
          refine Finset.sum_congr rfl fun i hi => by
            rw [hc i (Finset.ne_of_mem_erase hi)]
        rw [hsplit1, hsplit2]
        have hsum0 : p.1 j * p.2 j + p.1 j * p.2 j = 0 := zmod2_add_self _
        calc
          p.1 j * y j + ∑ i ∈ Finset.univ.erase j, p.2 i * y i + x j * (y j + p.2 j)
              = (p.1 j * y j + ∑ i ∈ Finset.univ.erase j, p.2 i * y i + x j * (y j + p.2 j)) +
                  (p.1 j * p.2 j + p.1 j * p.2 j) := by rw [hsum0, add_zero]
          _ = p.1 j * p.2 j + (p.2 j * (x j + p.1 j) + ∑ i ∈ Finset.univ.erase j, p.2 i * y i) +
                (x j + p.1 j) * y j := by ring
      have hsign : (-1 : ℂ) ^ (bitDot (Function.update p.2 j (p.1 j)) y).val *
          (-1 : ℂ) ^ (x j * (y j + p.2 j)).val =
          (-1 : ℂ) ^ (p.1 j * p.2 j).val * (-1 : ℂ) ^ (bitDot p.2 (x + p.1)).val *
          (-1 : ℂ) ^ ((x j + p.1 j) * y j).val := by
        rw [← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add, hdot_diff]
      calc
        (-1 : ℂ) ^ (bitDot (Function.update p.2 j (p.1 j)) y).val *
            (f x * (-1 : ℂ) ^ (x j * (y j + p.2 j)).val)
            = ((-1 : ℂ) ^ (bitDot (Function.update p.2 j (p.1 j)) y).val *
                (-1 : ℂ) ^ (x j * (y j + p.2 j)).val) * f x := by ring
        _ = ((-1 : ℂ) ^ (p.1 j * p.2 j).val * (-1 : ℂ) ^ (bitDot p.2 (x + p.1)).val *
                (-1 : ℂ) ^ ((x j + p.1 j) * y j).val) * f x := by rw [hsign]
        _ = (-1 : ℂ) ^ (p.1 j * p.2 j).val *
              ((-1 : ℂ) ^ (bitDot p.2 (x + p.1)).val * f x *
                (-1 : ℂ) ^ ((x j + p.1 j) * y j).val) := by ring
    · have hc' : ¬ (∀ i, i ≠ j → x i = (y + Function.update p.1 j (p.2 j)) i) :=
        fun h => hc (hcond.mp h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc')]
      ring

/-- Single-qubit phase gate `S_j`: multiplies by `I^(x j).val`, sending `v j ↦ v j + u j`. -/
def phaseS (j : α) : LocalCliff α where
  K x y := if x = y then Complex.I ^ (x j).val else 0
  Kinv x y := if x = y then (-Complex.I) ^ (x j).val else 0
  symp :=
    { toFun := fun p => (p.1, Function.update p.2 j (p.2 j + p.1 j))
      invFun := fun p => (p.1, Function.update p.2 j (p.2 j + p.1 j))
      left_inv := fun p => by
        ext i
        · rfl
        · by_cases h : i = j
          · subst h; simp [add_assoc, zmod2_add_self]
          · simp [h]
      right_inv := fun p => by
        ext i
        · rfl
        · by_cases h : i = j
          · subst h; simp [add_assoc, zmod2_add_self]
          · simp [h]
      map_add' := fun p q => by
        ext i
        · rfl
        · by_cases h : i = j
          · subst h; simp; ring
          · simp [h]
      map_smul' := fun r p => by
        ext i
        · rfl
        · by_cases h : i = j
          · subst h; simp; ring
          · simp [h] }
  left_inv x y := by
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte, ← mul_pow]
        rcases zmod2_eq_zero_or_one (x j) with hx | hx <;> simp [hx, ZMod.val_zero, ZMod.val_one]
      · simp [hxy]
    · intro z _ hz; simp [hz.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  right_inv x y := by
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte, ← mul_pow]
        rcases zmod2_eq_zero_or_one (x j) with hx | hx <;> simp [hx, ZMod.val_zero, ZMod.val_one]
      · simp [hxy]
    · intro z _ hz; simp [hz.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  pauli_conj p := by
    refine ⟨Complex.I ^ (p.1 j).val, pow_ne_zero _ Complex.I_ne_zero, fun f => ?_⟩
    funext y
    simp only [pauliAct, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hdiag : ∀ (g : (α → ZMod 2) → ℂ) (w : α → ZMod 2),
        (∑ x, g x * (if x = w then Complex.I ^ (x j).val else 0)) = g w * Complex.I ^ (w j).val := by
      intro g w
      rw [Finset.sum_eq_single w]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hdiag, hdiag]
    have hdot : bitDot (Function.update p.2 j (p.2 j + p.1 j)) y =
        bitDot p.2 y + p.1 j * y j := by
      simp only [bitDot]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase (s := Finset.univ) (f := fun i => p.2 i * y i) (Finset.mem_univ j),
        Function.update_self]
      have hrest : ∑ i ∈ Finset.univ.erase j, Function.update p.2 j (p.2 j + p.1 j) i * y i =
          ∑ i ∈ Finset.univ.erase j, p.2 i * y i :=
        Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest]
      ring
    rw [hdot, neg_one_pow_zmod2_add, Pi.add_apply, I_pow_zmod2_add, mul_comm (p.1 j) (y j)]
    have hsq : (-1 : ℂ) ^ (y j * p.1 j).val * (-1 : ℂ) ^ (y j * p.1 j).val = 1 := by
      rw [← neg_one_pow_zmod2_add, zmod2_add_self]; simp
    calc
      (-1 : ℂ) ^ (bitDot p.2 y).val * (-1 : ℂ) ^ (y j * p.1 j).val *
          (f (y + p.1) * (Complex.I ^ (y j).val * Complex.I ^ (p.1 j).val * (-1 : ℂ) ^ (y j * p.1 j).val))
          = ((-1 : ℂ) ^ (y j * p.1 j).val * (-1 : ℂ) ^ (y j * p.1 j).val) *
            (Complex.I ^ (p.1 j).val * ((-1 : ℂ) ^ (bitDot p.2 y).val * f (y + p.1) * Complex.I ^ (y j).val)) := by ring
      _ = Complex.I ^ (p.1 j).val * ((-1 : ℂ) ^ (bitDot p.2 y).val * f (y + p.1) * Complex.I ^ (y j).val) := by
            rw [hsq, one_mul]

/-- Controlled-Z gate `CZ_{i, j}` (`i ≠ j`): multiplies by `(-1)^(x i * x j).val`,
sending `v i ↦ v i + u j`, `v j ↦ v j + u i`. -/
def cz (i j : α) (hij : i ≠ j) : LocalCliff α where
  K x y := if x = y then (-1 : ℂ) ^ (x i * x j).val else 0
  Kinv x y := if x = y then (-1 : ℂ) ^ (x i * x j).val else 0
  symp :=
    { toFun := fun p =>
        (p.1, Function.update (Function.update p.2 i (p.2 i + p.1 j)) j (p.2 j + p.1 i))
      invFun := fun p =>
        (p.1, Function.update (Function.update p.2 i (p.2 i + p.1 j)) j (p.2 j + p.1 i))
      left_inv := fun p => by
        ext k
        · rfl
        · by_cases hk1 : k = j
          · subst hk1; simp [add_assoc, zmod2_add_self]
          · by_cases hk2 : k = i
            · subst hk2; simp [hij, add_assoc, zmod2_add_self]
            · simp [hk1, hk2]
      right_inv := fun p => by
        ext k
        · rfl
        · by_cases hk1 : k = j
          · subst hk1; simp [add_assoc, zmod2_add_self]
          · by_cases hk2 : k = i
            · subst hk2; simp [hij, add_assoc, zmod2_add_self]
            · simp [hk1, hk2]
      map_add' := fun p q => by
        ext k
        · rfl
        · by_cases hk1 : k = j
          · subst hk1; simp; ring
          · by_cases hk2 : k = i
            · subst hk2; simp [hij]; ring
            · simp [hk1, hk2]
      map_smul' := fun r p => by
        ext k
        · rfl
        · by_cases hk1 : k = j
          · subst hk1; simp; ring
          · by_cases hk2 : k = i
            · subst hk2; simp [hij]; ring
            · simp [hk1, hk2] }
  left_inv x y := by
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte, ← neg_one_pow_zmod2_add, zmod2_add_self]; simp
      · simp [hxy]
    · intro z _ hz; simp [hz.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  right_inv x y := by
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte, ← neg_one_pow_zmod2_add, zmod2_add_self]; simp
      · simp [hxy]
    · intro z _ hz; simp [hz.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  pauli_conj p := by
    refine ⟨(-1 : ℂ) ^ (p.1 i * p.1 j).val, pow_ne_zero _ (by norm_num), fun f => ?_⟩
    funext y
    simp only [pauliAct, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hdiag : ∀ (g : (α → ZMod 2) → ℂ) (w : α → ZMod 2),
        (∑ x, g x * (if x = w then (-1 : ℂ) ^ (x i * x j).val else 0)) =
        g w * (-1 : ℂ) ^ (w i * w j).val := by
      intro g w
      rw [Finset.sum_eq_single w]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hdiag, hdiag]
    have hdot : bitDot (Function.update (Function.update p.2 i (p.2 i + p.1 j)) j (p.2 j + p.1 i)) y =
        bitDot p.2 y + p.1 j * y i + p.1 i * y j := by
      let v' := Function.update (Function.update p.2 i (p.2 i + p.1 j)) j (p.2 j + p.1 i)
      have hdiff : ∀ k : α, v' k * y k =
          p.2 k * y k + (if k = i then p.1 j * y i else 0) + (if k = j then p.1 i * y j else 0) := by
        intro k
        by_cases hkj : k = j
        · subst hkj; simp [v', hij.symm, add_mul]
        · by_cases hki : k = i
          · subst hki; simp [v', hij, add_mul]
          · simp [v', hki, hkj]
      change (∑ k : α, v' k * y k) = _
      simp only [bitDot, hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hprod : (y + p.1) i * (y + p.1) j =
        y i * y j + p.1 i * p.1 j + p.1 j * y i + p.1 i * y j := by
      simp only [Pi.add_apply]; ring
    rw [hdot, hprod]
    simp only [neg_one_pow_zmod2_add]
    have hsq1 : (-1 : ℂ) ^ (p.1 j * y i).val * (-1 : ℂ) ^ (p.1 j * y i).val = 1 := by
      rw [← neg_one_pow_zmod2_add, zmod2_add_self]; simp
    have hsq2 : (-1 : ℂ) ^ (p.1 i * y j).val * (-1 : ℂ) ^ (p.1 i * y j).val = 1 := by
      rw [← neg_one_pow_zmod2_add, zmod2_add_self]; simp
    calc
      (-1 : ℂ) ^ (bitDot p.2 y).val * (-1 : ℂ) ^ (p.1 j * y i).val * (-1 : ℂ) ^ (p.1 i * y j).val *
          (f (y + p.1) * ((-1 : ℂ) ^ (y i * y j).val * (-1 : ℂ) ^ (p.1 i * p.1 j).val *
            (-1 : ℂ) ^ (p.1 j * y i).val * (-1 : ℂ) ^ (p.1 i * y j).val))
          = ((-1 : ℂ) ^ (p.1 j * y i).val * (-1 : ℂ) ^ (p.1 j * y i).val) *
            ((-1 : ℂ) ^ (p.1 i * y j).val * (-1 : ℂ) ^ (p.1 i * y j).val) *
            ((-1 : ℂ) ^ (p.1 i * p.1 j).val *
              ((-1 : ℂ) ^ (bitDot p.2 y).val * f (y + p.1) * (-1 : ℂ) ^ (y i * y j).val)) := by ring
      _ = (-1 : ℂ) ^ (p.1 i * p.1 j).val *
            ((-1 : ℂ) ^ (bitDot p.2 y).val * f (y + p.1) * (-1 : ℂ) ^ (y i * y j).val) := by
            rw [hsq1, hsq2, one_mul, one_mul]

/-- CNOT gate `cnot i j` (`i ≠ j`): `(G f)(y) = f(y with j ↦ y j + y i)`,
sending `u j ↦ u j + u i` and `v i ↦ v i + v j`. -/
def cnot (i j : α) (hij : i ≠ j) : LocalCliff α where
  K x y := if x = Function.update y j (y j + y i) then 1 else 0
  Kinv x y := if x = Function.update y j (y j + y i) then 1 else 0
  symp :=
    { toFun := fun p => (Function.update p.1 j (p.1 j + p.1 i), Function.update p.2 i (p.2 i + p.2 j))
      invFun := fun p => (Function.update p.1 j (p.1 j + p.1 i), Function.update p.2 i (p.2 i + p.2 j))
      left_inv := fun p => by
        ext k
        · by_cases hk : k = j
          · subst hk; simp [hij, add_assoc, zmod2_add_self]
          · simp [hk]
        · by_cases hk : k = i
          · subst hk; simp [hij.symm, add_assoc, zmod2_add_self]
          · simp [hk]
      right_inv := fun p => by
        ext k
        · by_cases hk : k = j
          · subst hk; simp [hij, add_assoc, zmod2_add_self]
          · simp [hk]
        · by_cases hk : k = i
          · subst hk; simp [hij.symm, add_assoc, zmod2_add_self]
          · simp [hk]
      map_add' := fun p q => by
        ext k
        · by_cases hk : k = j
          · subst hk; simp; ring
          · simp [hk]
        · by_cases hk : k = i
          · subst hk; simp; ring
          · simp [hk]
      map_smul' := fun r p => by
        ext k
        · by_cases hk : k = j
          · subst hk; simp; ring
          · simp [hk]
        · by_cases hk : k = i
          · subst hk; simp; ring
          · simp [hk] }
  left_inv x y := by
    let φ : (α → ZMod 2) → (α → ZMod 2) := fun w => Function.update w j (w j + w i)
    have hφφ : ∀ w, φ (φ w) = w := by
      intro w; funext k
      by_cases hk : k = j
      · subst hk; simp [φ, hij, add_assoc, zmod2_add_self]
      · simp [φ, hk]
    rw [Finset.sum_eq_single (φ x)]
    · have h1 : x = φ (φ x) := (hφφ x).symm
      have h2 : (φ x = φ y) ↔ (x = y) :=
        ⟨fun h => by rw [← hφφ x, h, hφφ y], fun h => congrArg φ h⟩
      change (if x = φ (φ x) then (1 : ℂ) else 0) * (if φ x = φ y then (1 : ℂ) else 0) = _
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), one_mul]
      simp only [h2]
    · intro z _ hz
      have hne : x ≠ φ z := fun h => hz (by rw [h, hφφ])
      simp [φ, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  right_inv x y := by
    let φ : (α → ZMod 2) → (α → ZMod 2) := fun w => Function.update w j (w j + w i)
    have hφφ : ∀ w, φ (φ w) = w := by
      intro w; funext k
      by_cases hk : k = j
      · subst hk; simp [φ, hij, add_assoc, zmod2_add_self]
      · simp [φ, hk]
    rw [Finset.sum_eq_single (φ x)]
    · have h1 : x = φ (φ x) := (hφφ x).symm
      have h2 : (φ x = φ y) ↔ (x = y) :=
        ⟨fun h => by rw [← hφφ x, h, hφφ y], fun h => congrArg φ h⟩
      change (if x = φ (φ x) then (1 : ℂ) else 0) * (if φ x = φ y then (1 : ℂ) else 0) = _
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), one_mul]
      simp only [h2]
    · intro z _ hz
      have hne : x ≠ φ z := fun h => hz (by rw [h, hφφ])
      simp [φ, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  pauli_conj p := by
    refine ⟨1, one_ne_zero, fun f => ?_⟩
    funext y
    let φ : (α → ZMod 2) → (α → ZMod 2) := fun w => Function.update w j (w j + w i)
    have hsum : ∀ (g : (α → ZMod 2) → ℂ) (w : α → ZMod 2),
        (∑ x, g x * (if x = φ w then (1 : ℂ) else 0)) = g (φ w) := by
      intro g w
      rw [Finset.sum_eq_single (φ w)]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [pauliAct, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
    rw [hsum, hsum]
    have hφ_add : φ (y + Function.update p.1 j (p.1 j + p.1 i)) = φ y + p.1 := by
      funext k
      by_cases hk : k = j
      · rcases hk with rfl
        simp only [φ, Function.update_self, Pi.add_apply, Function.update_of_ne hij]
        have : y k + (p.1 k + p.1 i) + (y i + p.1 i) = y k + y i + p.1 k + (p.1 i + p.1 i) := by ring
        rw [this, zmod2_add_self, add_zero]
      · simp [φ, hk]
    have hdot : bitDot (Function.update p.2 i (p.2 i + p.2 j)) y = bitDot p.2 (φ y) := by
      have hdiff1 : ∀ k, Function.update p.2 i (p.2 i + p.2 j) k * y k =
          p.2 k * y k + if k = i then p.2 j * y i else 0 := by
        intro k
        by_cases hk : k = i
        · subst hk; simp [add_mul]
        · simp [hk]
      have hdiff2 : ∀ k, p.2 k * φ y k = p.2 k * y k + if k = j then p.2 j * y i else 0 := by
        intro k
        by_cases hk : k = j
        · subst hk; simp [φ, mul_add]
        · simp [φ, hk]
      simp only [bitDot, hdiff1, hdiff2, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [hφ_add, hdot]

/-- Coordinate permutation gate induced by `σ : Equiv.Perm α`. -/
def perm (σ : Equiv.Perm α) : LocalCliff α where
  K x y := if x = y ∘ σ then 1 else 0
  Kinv x y := if x = y ∘ σ.symm then 1 else 0
  symp :=
    { toFun := fun p => (p.1 ∘ σ.symm, p.2 ∘ σ.symm)
      invFun := fun p => (p.1 ∘ σ, p.2 ∘ σ)
      left_inv := fun p => by ext i <;> simp
      right_inv := fun p => by ext i <;> simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  left_inv x y := by
    rw [Finset.sum_eq_single (x ∘ σ.symm)]
    · have h1 : x = (x ∘ σ.symm) ∘ σ := by funext i; simp
      have h2 : (x ∘ σ.symm = y ∘ σ.symm) ↔ (x = y) :=
        ⟨fun h => by funext i; have := congrFun h (σ i); simpa using this, fun h => by rw [h]⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), one_mul]
      simp only [h2]
    · intro z _ hz
      have hne : x ≠ z ∘ σ := fun h => hz (by funext i; rw [h]; simp)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  right_inv x y := by
    rw [Finset.sum_eq_single (x ∘ σ)]
    · have h1 : x = (x ∘ σ) ∘ σ.symm := by funext i; simp
      have h2 : (x ∘ σ = y ∘ σ) ↔ (x = y) :=
        ⟨fun h => by funext i; have := congrFun h (σ.symm i); simpa using this, fun h => by rw [h]⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), one_mul]
      simp only [h2]
    · intro z _ hz
      have hne : x ≠ z ∘ σ.symm := fun h => hz (by funext i; rw [h]; simp)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  pauli_conj p := by
    refine ⟨1, one_ne_zero, fun f => ?_⟩
    funext y
    have hsum : ∀ (g : (α → ZMod 2) → ℂ) (w : α → ZMod 2),
        (∑ x, g x * (if x = w ∘ σ then (1 : ℂ) else 0)) = g (w ∘ σ) := by
      intro g w
      rw [Finset.sum_eq_single (w ∘ σ)]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [pauliAct, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
    rw [hsum, hsum]
    have hadd : (y + p.1 ∘ σ.symm) ∘ σ = y ∘ σ + p.1 := by
      funext i; simp [Function.comp_apply, Pi.add_apply]
    have hdot : bitDot (p.2 ∘ σ.symm) y = bitDot p.2 (y ∘ σ) := by
      simp only [bitDot]
      rw [← Equiv.sum_comp σ (fun i => (p.2 ∘ σ.symm) i * y i)]
      refine Finset.sum_congr rfl fun i _ => by simp
    rw [hadd, hdot]

/-- Applying a `LocalCliff` transforms `stabSubmodule f` by `G.symp`. -/
lemma mem_stabSubmodule_apply (G : LocalCliff α) (f : (α → ZMod 2) → ℂ) (p : PhaseSpace α) :
    G.symp p ∈ stabSubmodule (G.apply f) ↔ p ∈ stabSubmodule f := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨μ, hμ, hconj_all⟩ := G.pauli_conj p
    have hconj : pauliAct (G.symp p) (G.apply f) = fun y => μ * G.apply (pauliAct p f) y :=
      hconj_all f
    refine ⟨μ⁻¹ * c, mul_ne_zero (inv_ne_zero hμ) hc, ?_⟩
    have h1 : G.apply (pauliAct p f) = G.apply (fun x => (μ⁻¹ * c) * f x) := by
      funext y
      have hy1 := congrFun h y
      have hy2 := congrFun hconj y
      have heq : μ * G.apply (pauliAct p f) y = c * G.apply f y := hy2.symm.trans hy1
      have h2 : G.apply (pauliAct p f) y = (μ⁻¹ * c) * G.apply f y := by
        calc
          G.apply (pauliAct p f) y = μ⁻¹ * (μ * G.apply (pauliAct p f) y) := by
            rw [← mul_assoc, inv_mul_cancel₀ hμ, one_mul]
          _ = μ⁻¹ * (c * G.apply f y) := by rw [heq]
          _ = (μ⁻¹ * c) * G.apply f y := by ring
      rw [h2]
      simp only [apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hinv := congrArg G.applyInv h1
    simpa only [G.applyInv_apply] using hinv
  · rintro ⟨c, hc, h⟩
    obtain ⟨μ, hμ, hconj_all⟩ := G.pauli_conj p
    have hconj : pauliAct (G.symp p) (G.apply f) = fun y => μ * G.apply (pauliAct p f) y :=
      hconj_all f
    refine ⟨μ * c, mul_ne_zero hμ hc, ?_⟩
    rw [hconj, h]
    funext y
    simp only [apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring

lemma apply_smul (G : LocalCliff α) (c : ℂ) (f : (α → ZMod 2) → ℂ) :
    G.apply (fun x => c * f x) = fun y => c * G.apply f y := by
  funext y
  simp only [apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Every `LocalCliff` symplectic automorphism preserves `sympForm`. -/
lemma symp_preserves_sympForm (G : LocalCliff α) (p q : PhaseSpace α) :
    sympForm (G.symp p) (G.symp q) = sympForm p q := by
  classical
  let δ : (α → ZMod 2) → ℂ := fun x => if x = 0 then 1 else 0
  let g : (α → ZMod 2) → ℂ := pauliAct q (pauliAct p δ)
  have hg_ne : g ≠ 0 := by
    intro h0
    have hx := congrFun h0 (q.1 + p.1)
    simp only [g, pauliAct, Pi.zero_apply] at hx
    have hadd : q.1 + p.1 + q.1 + p.1 = 0 := by
      funext i
      simp only [Pi.add_apply, Pi.zero_apply]
      have : q.1 i + p.1 i + q.1 i + p.1 i = (q.1 i + q.1 i) + (p.1 i + p.1 i) := by ring
      rw [this, zmod2_add_self, zmod2_add_self, add_zero]
    rw [hadd] at hx
    simp only [δ, ↓reduceIte, mul_one] at hx
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)) hx
  have hGg_ne : G.apply g ≠ 0 := G.apply_ne_zero hg_ne
  obtain ⟨y, hy⟩ : ∃ y, G.apply g y ≠ 0 := by
    by_contra h; push Not at h; exact hGg_ne (funext h)
  obtain ⟨μp, hμp, hp⟩ := G.pauli_conj p
  obtain ⟨μq, hμq, hq⟩ := G.pauli_conj q
  have hp' : ∀ f, pauliAct (G.symp p) (G.apply f) = fun y => μp * G.apply (pauliAct p f) y := hp
  have hq' : ∀ f, pauliAct (G.symp q) (G.apply f) = fun y => μq * G.apply (pauliAct q f) y := hq
  have h1 : pauliAct (G.symp p) (pauliAct (G.symp q) (G.apply δ)) y =
      (-1 : ℂ) ^ (sympForm (G.symp p) (G.symp q)).val * (μp * μq * G.apply g y) := by
    have hcomm := congrFun (pauliAct_comm (G.symp p) (G.symp q) (G.apply δ)) y
    rw [hcomm]
    change (-1 : ℂ) ^ (sympForm (G.symp p) (G.symp q)).val *
        pauliAct (G.symp q) (pauliAct (G.symp p) (G.apply δ)) y = _
    rw [hp' δ, pauliAct_smul, hq' (pauliAct p δ)]
    ring
  have h2 : pauliAct (G.symp p) (pauliAct (G.symp q) (G.apply δ)) y =
      (-1 : ℂ) ^ (sympForm p q).val * (μp * μq * G.apply g y) := by
    rw [hq' δ, pauliAct_smul, hp' (pauliAct q δ)]
    have hcomm_inner : pauliAct p (pauliAct q δ) =
        fun x => (-1 : ℂ) ^ (sympForm p q).val * g x := pauliAct_comm p q δ
    change μq * (μp * G.apply (pauliAct p (pauliAct q δ)) y) = _
    rw [hcomm_inner, G.apply_smul]
    ring
  have hne : μp * μq * G.apply g y ≠ 0 := mul_ne_zero (mul_ne_zero hμp hμq) hy
  have hsign : (-1 : ℂ) ^ (sympForm (G.symp p) (G.symp q)).val =
      (-1 : ℂ) ^ (sympForm p q).val := mul_right_cancel₀ hne (h1.symm.trans h2)
  rcases zmod2_eq_zero_or_one (sympForm (G.symp p) (G.symp q)) with ha | ha <;>
    rcases zmod2_eq_zero_or_one (sympForm p q) with hb | hb
  · rw [ha, hb]
  · rw [ha, hb, ZMod.val_zero, ZMod.val_one] at hsign; norm_num at hsign
  · rw [ha, hb, ZMod.val_zero, ZMod.val_one] at hsign; norm_num at hsign
  · rw [ha, hb]

/-- Lift `G : LocalCliff (Fin m)` to `LocalCliff (Fin (m + 1))` acting trivially on `0`
and as `G` on `Fin.succ`. -/
def liftSucc {m : ℕ} (G : LocalCliff (Fin m)) : LocalCliff (Fin (m + 1)) where
  K x y := if x 0 = y 0 then G.K (Fin.tail x) (Fin.tail y) else 0
  Kinv x y := if x 0 = y 0 then G.Kinv (Fin.tail x) (Fin.tail y) else 0
  symp :=
    { toFun := fun p =>
        (Fin.cons (p.1 0) (G.symp (Fin.tail p.1, Fin.tail p.2)).1,
         Fin.cons (p.2 0) (G.symp (Fin.tail p.1, Fin.tail p.2)).2)
      invFun := fun p =>
        (Fin.cons (p.1 0) (G.symp.symm (Fin.tail p.1, Fin.tail p.2)).1,
         Fin.cons (p.2 0) (G.symp.symm (Fin.tail p.1, Fin.tail p.2)).2)
      left_inv := fun p => by
        ext i
        · refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            simp only [Fin.cons_succ, Fin.tail_cons]
            simp [Fin.tail]
        · refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            simp only [Fin.cons_succ, Fin.tail_cons]
            simp [Fin.tail]
      right_inv := fun p => by
        ext i
        · refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            simp only [Fin.cons_succ, Fin.tail_cons]
            simp [Fin.tail]
        · refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            simp only [Fin.cons_succ, Fin.tail_cons]
            simp [Fin.tail]
      map_add' := fun p q => by
        ext i
        · refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            have hadd : (Fin.tail (p + q).1, Fin.tail (p + q).2) =
                (Fin.tail p.1, Fin.tail p.2) + (Fin.tail q.1, Fin.tail q.2) := rfl
            change (Fin.cons ((p + q).1 0) (G.symp (Fin.tail (p + q).1, Fin.tail (p + q).2)).1 : Fin (m + 1) → ZMod 2) j.succ =
              (Fin.cons (p.1 0) (G.symp (Fin.tail p.1, Fin.tail p.2)).1 : Fin (m + 1) → ZMod 2) j.succ +
              (Fin.cons (q.1 0) (G.symp (Fin.tail q.1, Fin.tail q.2)).1 : Fin (m + 1) → ZMod 2) j.succ
            rw [Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, hadd, map_add]
            rfl
        · refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            have hadd : (Fin.tail (p + q).1, Fin.tail (p + q).2) =
                (Fin.tail p.1, Fin.tail p.2) + (Fin.tail q.1, Fin.tail q.2) := rfl
            change (Fin.cons ((p + q).2 0) (G.symp (Fin.tail (p + q).1, Fin.tail (p + q).2)).2 : Fin (m + 1) → ZMod 2) j.succ =
              (Fin.cons (p.2 0) (G.symp (Fin.tail p.1, Fin.tail p.2)).2 : Fin (m + 1) → ZMod 2) j.succ +
              (Fin.cons (q.2 0) (G.symp (Fin.tail q.1, Fin.tail q.2)).2 : Fin (m + 1) → ZMod 2) j.succ
            rw [Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, hadd, map_add]
            rfl
      map_smul' := fun r p => by
        ext i
        · refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            have hsmul : (Fin.tail (r • p).1, Fin.tail (r • p).2) =
                r • (Fin.tail p.1, Fin.tail p.2) := rfl
            change (Fin.cons ((r • p).1 0) (G.symp (Fin.tail (r • p).1, Fin.tail (r • p).2)).1 : Fin (m + 1) → ZMod 2) j.succ =
              r * (Fin.cons (p.1 0) (G.symp (Fin.tail p.1, Fin.tail p.2)).1 : Fin (m + 1) → ZMod 2) j.succ
            rw [Fin.cons_succ, Fin.cons_succ, hsmul, map_smul]
            rfl
        · refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            have hsmul : (Fin.tail (r • p).1, Fin.tail (r • p).2) =
                r • (Fin.tail p.1, Fin.tail p.2) := rfl
            change (Fin.cons ((r • p).2 0) (G.symp (Fin.tail (r • p).1, Fin.tail (r • p).2)).2 : Fin (m + 1) → ZMod 2) j.succ =
              r * (Fin.cons (p.2 0) (G.symp (Fin.tail p.1, Fin.tail p.2)).2 : Fin (m + 1) → ZMod 2) j.succ
            rw [Fin.cons_succ, Fin.cons_succ, hsmul, map_smul]
            rfl }
  left_inv x y := by
    let e : (ZMod 2 × (Fin m → ZMod 2)) ≃ (Fin (m + 1) → ZMod 2) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun z => (z 0, Fin.tail z)
        left_inv := fun ⟨a, u⟩ => by simp
        right_inv := fun z => Fin.cons_self_tail z }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons]
    rw [Finset.sum_eq_single (x 0)]
    · by_cases h0 : x 0 = y 0
      · simp only [h0, ↓reduceIte]
        rw [G.left_inv (Fin.tail x) (Fin.tail y)]
        have hiff : (Fin.tail x = Fin.tail y) ↔ (x = y) := by
          constructor
          · intro ht
            funext i
            refine Fin.cases h0 (fun j => congrFun ht j) i
          · intro hxy; rw [hxy]
        simp [hiff]
      · have hxy : x ≠ y := fun h => h0 (congrFun h 0)
        simp [h0, hxy]
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  right_inv x y := by
    let e : (ZMod 2 × (Fin m → ZMod 2)) ≃ (Fin (m + 1) → ZMod 2) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun z => (z 0, Fin.tail z)
        left_inv := fun ⟨a, u⟩ => by simp
        right_inv := fun z => Fin.cons_self_tail z }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons]
    rw [Finset.sum_eq_single (x 0)]
    · by_cases h0 : x 0 = y 0
      · simp only [h0, ↓reduceIte]
        rw [G.right_inv (Fin.tail x) (Fin.tail y)]
        have hiff : (Fin.tail x = Fin.tail y) ↔ (x = y) := by
          constructor
          · intro ht
            funext i
            refine Fin.cases h0 (fun j => congrFun ht j) i
          · intro hxy; rw [hxy]
        simp [hiff]
      · have hxy : x ≠ y := fun h => h0 (congrFun h 0)
        simp [h0, hxy]
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  pauli_conj p := by
    obtain ⟨μ, hμ, hG⟩ := G.pauli_conj (Fin.tail p.1, Fin.tail p.2)
    refine ⟨μ, hμ, fun f => ?_⟩
    let e : (ZMod 2 × (Fin m → ZMod 2)) ≃ (Fin (m + 1) → ZMod 2) :=
      { toFun := fun q => Fin.cons q.1 q.2
        invFun := fun z => (z 0, Fin.tail z)
        left_inv := fun ⟨a, u⟩ => by simp
        right_inv := fun z => Fin.cons_self_tail z }
    funext y
    simp only [pauliAct, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum_single : ∀ (h : (Fin (m + 1) → ZMod 2) → ℂ) (w : Fin (m + 1) → ZMod 2),
        (∑ x : Fin (m + 1) → ZMod 2, h x * if x 0 = w 0 then G.K (Fin.tail x) (Fin.tail w) else 0) =
        ∑ u : Fin m → ZMod 2, h (Fin.cons (w 0) u) * G.K u (Fin.tail w) := by
      intro h w
      rw [← e.sum_comp, Fintype.sum_prod_type]
      simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons]
      rw [Finset.sum_eq_single (w 0)]
      · simp
      · intro b _ hb; simp [hb]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hsum_single, hsum_single]
    have hdot_lhs : bitDot (Fin.cons (p.2 0) (G.symp (Fin.tail p.1, Fin.tail p.2)).2) y =
        p.2 0 * y 0 + bitDot (G.symp (Fin.tail p.1, Fin.tail p.2)).2 (Fin.tail y) := by
      simp only [bitDot, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
    have htail_add : Fin.tail (y + Fin.cons (p.1 0) (G.symp (Fin.tail p.1, Fin.tail p.2)).1) =
        Fin.tail y + (G.symp (Fin.tail p.1, Fin.tail p.2)).1 := by
      funext j; simp [Fin.tail]
    have hhead_add : (y + (Fin.cons (p.1 0) (G.symp (Fin.tail p.1, Fin.tail p.2)).1 : Fin (m + 1) → ZMod 2)) 0 =
        y 0 + p.1 0 := by simp
    rw [hdot_lhs, htail_add, hhead_add, neg_one_pow_zmod2_add]
    have hG_inst := congrFun (hG (fun u => f (Fin.cons (y 0 + p.1 0) u))) (Fin.tail y)
    simp only [pauliAct] at hG_inst
    calc
      (-1 : ℂ) ^ (p.2 0 * y 0).val *
          (-1 : ℂ) ^ (bitDot (G.symp (Fin.tail p.1, Fin.tail p.2)).2 (Fin.tail y)).val *
          ∑ u, f (Fin.cons (y 0 + p.1 0) u) * G.K u (Fin.tail y + (G.symp (Fin.tail p.1, Fin.tail p.2)).1)
          = (-1 : ℂ) ^ (p.2 0 * y 0).val *
              ((-1 : ℂ) ^ (bitDot (G.symp (Fin.tail p.1, Fin.tail p.2)).2 (Fin.tail y)).val *
                ∑ u, f (Fin.cons (y 0 + p.1 0) u) * G.K u (Fin.tail y + (G.symp (Fin.tail p.1, Fin.tail p.2)).1)) := by ring
      _ = (-1 : ℂ) ^ (p.2 0 * y 0).val *
            (μ * ∑ u, (-1 : ℂ) ^ (bitDot (Fin.tail p.2) u).val *
              f (Fin.cons (y 0 + p.1 0) (u + Fin.tail p.1)) * G.K u (Fin.tail y)) := by rw [hG_inst]
      _ = μ * ∑ u, (-1 : ℂ) ^ (bitDot p.2 (Fin.cons (y 0) u)).val *
            f (Fin.cons (y 0) u + p.1) * G.K u (Fin.tail y) := by
          rw [mul_left_comm]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hdot_rhs : bitDot p.2 (Fin.cons (y 0) u) = p.2 0 * y 0 + bitDot (Fin.tail p.2) u := by
            simp only [bitDot, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
          have hcons_add : Fin.cons (y 0) u + p.1 = Fin.cons (y 0 + p.1 0) (u + Fin.tail p.1) := by
            funext i
            refine Fin.cases (by simp) (fun j => by simp [Fin.tail]) i
          rw [hdot_rhs, hcons_add, neg_one_pow_zmod2_add]
          ring

/-- Applying a `LocalCliff` preserves `Module.finrank` of `stabSubmodule`. -/
lemma finrank_stabSubmodule_apply (G : LocalCliff α) (f : (α → ZMod 2) → ℂ) :
    Module.finrank (ZMod 2) (stabSubmodule (G.apply f)) =
      Module.finrank (ZMod 2) (stabSubmodule f) := by
  have heq : stabSubmodule (G.apply f) = (stabSubmodule f).map G.symp.toLinearMap := by
    ext q
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · intro hq
      refine ⟨G.symp.symm q, ?_, G.symp.apply_symm_apply q⟩
      rw [← G.mem_stabSubmodule_apply f (G.symp.symm q), G.symp.apply_symm_apply q]
      exact hq
    · rintro ⟨p, hp, rfl⟩
      exact (G.mem_stabSubmodule_apply f p).mpr hp
  rw [heq]
  exact LinearEquiv.finrank_map_eq G.symp (stabSubmodule f)

/-! ## Symplectic normal forms via local Cliffords -/

/-- Lemma 1: Any nonzero vector in `PhaseSpace (Fin (m + 1))` can be mapped to `(0, Pi.single 0 1)`
by a local Clifford transformation. -/
lemma exists_cliff_to_Z0 {m : ℕ} {p : PhaseSpace (Fin (m + 1))} (hp : p ≠ 0) :
    ∃ G : LocalCliff (Fin (m + 1)), G.symp p = (0, Pi.single 0 1) := by
  have hclear_u : ∀ (S : Finset (Fin (m + 1))) (q : PhaseSpace (Fin (m + 1))),
      ∃ G : LocalCliff (Fin (m + 1)),
        (∀ i ∈ S, (G.symp q).1 i = 0) ∧ (∀ i ∉ S, (G.symp q).1 i = q.1 i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro q
      exact ⟨LocalCliff.id _, fun _ hi => (Finset.notMem_empty _ hi).elim, fun _ _ => rfl⟩
    | insert a S ha ih =>
      intro q
      obtain ⟨G₁, h1, h1'⟩ := ih q
      set q₁ := G₁.symp q
      by_cases hu : q₁.1 a = 0
      · refine ⟨G₁, fun i hi => ?_, fun i hi => ?_⟩
        · rcases Finset.mem_insert.mp hi with rfl | hiS
          · exact hu
          · exact h1 i hiS
        · exact h1' i (fun h => hi (Finset.mem_insert_of_mem h))
      · have hua : q₁.1 a = 1 := (zmod2_eq_zero_or_one _).resolve_left hu
        by_cases hv : q₁.2 a = 0
        · refine ⟨(LocalCliff.hadamard a).comp G₁, fun i hi => ?_, fun i hi => ?_⟩
          · change ((LocalCliff.hadamard a).symp q₁).1 i = 0
            rcases Finset.mem_insert.mp hi with rfl | hiS
            · simp [LocalCliff.hadamard, hv]
            · have hne : i ≠ a := fun h => ha (h ▸ hiS)
              simp [LocalCliff.hadamard, hne, h1 i hiS]
          · change ((LocalCliff.hadamard a).symp q₁).1 i = q.1 i
            have hne : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a S)
            have hiS : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
            simp [LocalCliff.hadamard, hne, h1' i hiS]
        · have hva : q₁.2 a = 1 := (zmod2_eq_zero_or_one _).resolve_left hv
          refine ⟨((LocalCliff.hadamard a).comp (LocalCliff.phaseS a)).comp G₁, fun i hi => ?_, fun i hi => ?_⟩
          · change ((LocalCliff.hadamard a).symp ((LocalCliff.phaseS a).symp q₁)).1 i = 0
            rcases Finset.mem_insert.mp hi with rfl | hiS
            · simp [LocalCliff.hadamard, LocalCliff.phaseS, hua, hva, zmod2_add_self]
            · have hne : i ≠ a := fun h => ha (h ▸ hiS)
              simp [LocalCliff.hadamard, LocalCliff.phaseS, hne, h1 i hiS]
          · change ((LocalCliff.hadamard a).symp ((LocalCliff.phaseS a).symp q₁)).1 i = q.1 i
            have hne : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a S)
            have hiS : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
            simp [LocalCliff.hadamard, LocalCliff.phaseS, hne, h1' i hiS]
  obtain ⟨G₁, hG₁u, _⟩ := hclear_u Finset.univ p
  set p₁ := G₁.symp p
  have hp₁u : p₁.1 = 0 := funext fun i => hG₁u i (Finset.mem_univ i)
  have hp₁_ne : p₁ ≠ 0 := by
    intro h0; exact hp (G₁.symp.injective (by rw [map_zero]; exact h0))
  have hp₁v_ne : p₁.2 ≠ 0 := by
    intro h0
    apply hp₁_ne
    exact Prod.ext hp₁u h0
  obtain ⟨j, hj⟩ : ∃ j, p₁.2 j = 1 := by
    by_contra hall
    push Not at hall
    apply hp₁v_ne
    funext i
    exact (zmod2_eq_zero_or_one _).resolve_right (hall i)
  let G₂ := (LocalCliff.perm (Equiv.swap (0 : Fin (m + 1)) j)).comp G₁
  set p₂ := G₂.symp p
  have hp₂u : p₂.1 = 0 := by
    funext i
    change p₁.1 ((Equiv.swap 0 j).symm i) = 0
    rw [hp₁u]; rfl
  have hp₂v0 : p₂.2 0 = 1 := by
    change p₁.2 ((Equiv.swap 0 j).symm 0) = 1
    simp [hj]
  have hclear_v : ∀ (S : Finset (Fin (m + 1))), (0 : Fin (m + 1)) ∉ S →
      ∀ (q : PhaseSpace (Fin (m + 1))), q.1 = 0 → q.2 0 = 1 →
      ∃ G : LocalCliff (Fin (m + 1)),
        (G.symp q).1 = 0 ∧ (G.symp q).2 0 = 1 ∧
        (∀ i ∈ S, (G.symp q).2 i = 0) ∧ (∀ i ∉ S, (G.symp q).2 i = q.2 i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ q hqu hqv0
      exact ⟨LocalCliff.id _, hqu, hqv0, fun _ hi => (Finset.notMem_empty _ hi).elim, fun _ _ => rfl⟩
    | insert a S ha ih =>
      intro h0not q hqu hqv0
      have ha0 : a ≠ 0 := fun h => h0not (h ▸ Finset.mem_insert_self a S)
      have h0S : (0 : Fin (m + 1)) ∉ S := fun h => h0not (Finset.mem_insert_of_mem h)
      obtain ⟨G', h'u, h'v0, h'in, h'out⟩ := ih h0S q hqu hqv0
      set q' := G'.symp q
      by_cases hva : q'.2 a = 0
      · refine ⟨G', h'u, h'v0, fun i hi => ?_, fun i hi => ?_⟩
        · rcases Finset.mem_insert.mp hi with rfl | hiS
          · exact hva
          · exact h'in i hiS
        · exact h'out i (fun h => hi (Finset.mem_insert_of_mem h))
      · have hva1 : q'.2 a = 1 := (zmod2_eq_zero_or_one _).resolve_left hva
        refine ⟨(LocalCliff.cnot a 0 ha0).comp G', ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
        · funext i
          change ((LocalCliff.cnot a 0 ha0).symp q').1 i = 0
          by_cases hi0 : i = 0
          · subst hi0; simp [LocalCliff.cnot, h'u]
          · simp [LocalCliff.cnot, h'u]
        · change ((LocalCliff.cnot a 0 ha0).symp q').2 0 = 1
          simp [LocalCliff.cnot, ha0.symm, h'v0]
        · change ((LocalCliff.cnot a 0 ha0).symp q').2 i = 0
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · simp [LocalCliff.cnot, hva1, h'v0, zmod2_add_self]
          · have hne : i ≠ a := fun h => ha (h ▸ hiS)
            simp [LocalCliff.cnot, hne, h'in i hiS]
        · change ((LocalCliff.cnot a 0 ha0).symp q').2 i = q.2 i
          have hne : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a S)
          have hiS : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
          simp [LocalCliff.cnot, hne, h'out i hiS]
  obtain ⟨G₃, h3u, h3v0, h3in, _⟩ := hclear_v (Finset.univ.erase 0) (Finset.notMem_erase 0 _) p₂ hp₂u hp₂v0
  refine ⟨G₃.comp G₂, ?_⟩
  ext i
  · exact congrFun h3u i
  · by_cases hi0 : i = 0
    · subst hi0
      change (G₃.symp p₂).2 0 = (Pi.single 0 (1 : ZMod 2) : Fin (m + 1) → ZMod 2) 0
      simpa [Pi.single_eq_same] using h3v0
    · have hi : i ∈ Finset.univ.erase (0 : Fin (m + 1)) := Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
      change (G₃.symp p₂).2 i = (Pi.single 0 (1 : ZMod 2) : Fin (m + 1) → ZMod 2) i
      simpa [Pi.single_eq_of_ne hi0] using h3in i hi

/-- Lemma 2: Any hyperbolic pair `(p, q)` (`sympForm p q = 1`) in `PhaseSpace (Fin (m + 1))`
can be mapped simultaneously to `((0, Pi.single 0 1), (Pi.single 0 1, 0))`. -/
lemma exists_cliff_to_ZX0 {m : ℕ} {p q : PhaseSpace (Fin (m + 1))}
    (hpq : sympForm p q = 1) :
    ∃ G : LocalCliff (Fin (m + 1)),
      G.symp p = (0, Pi.single 0 1) ∧ G.symp q = (Pi.single 0 1, 0) := by
  have hp : p ≠ 0 := by
    intro h0; rw [h0] at hpq
    simp [sympForm, bitDot] at hpq
  obtain ⟨G₁, hG₁p⟩ := exists_cliff_to_Z0 hp
  set z0 : PhaseSpace (Fin (m + 1)) := (0, Pi.single 0 1)
  set q₁ := G₁.symp q
  have hq₁u0 : q₁.1 0 = 1 := by
    have h := G₁.symp_preserves_sympForm p q
    rw [hG₁p, hpq] at h
    simpa [z0, q₁, sympForm, bitDot_zero_left, bitDot_single_left] using h
  have hclear_qu : ∀ (S : Finset (Fin (m + 1))), (0 : Fin (m + 1)) ∉ S →
      ∀ (r : PhaseSpace (Fin (m + 1))), r.1 0 = 1 →
      ∃ G : LocalCliff (Fin (m + 1)),
        G.symp z0 = z0 ∧ (G.symp r).1 0 = 1 ∧
        (∀ i ∈ S, (G.symp r).1 i = 0) ∧ (∀ i ∉ S, (G.symp r).1 i = r.1 i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ r hr0
      exact ⟨LocalCliff.id _, rfl, hr0, fun _ hi => (Finset.notMem_empty _ hi).elim, fun _ _ => rfl⟩
    | insert a S ha ih =>
      intro h0not r hr0
      have ha0 : (0 : Fin (m + 1)) ≠ a := fun h => h0not (h.symm ▸ Finset.mem_insert_self a S)
      have h0S : (0 : Fin (m + 1)) ∉ S := fun h => h0not (Finset.mem_insert_of_mem h)
      obtain ⟨G', h'z, h'u0, h'in, h'out⟩ := ih h0S r hr0
      set r' := G'.symp r
      by_cases hra : r'.1 a = 0
      · refine ⟨G', h'z, h'u0, fun i hi => ?_, fun i hi => ?_⟩
        · rcases Finset.mem_insert.mp hi with rfl | hiS
          · exact hra
          · exact h'in i hiS
        · exact h'out i (fun h => hi (Finset.mem_insert_of_mem h))
      · have hra1 : r'.1 a = 1 := (zmod2_eq_zero_or_one _).resolve_left hra
        refine ⟨(LocalCliff.cnot 0 a ha0).comp G', ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
        · change (LocalCliff.cnot 0 a ha0).symp (G'.symp z0) = z0
          rw [h'z]
          ext i
          · by_cases hi : i = a <;> simp [LocalCliff.cnot, z0, hi]
          · by_cases hi : i = 0
            · subst hi; simp [LocalCliff.cnot, z0, Pi.single_eq_of_ne ha0.symm]
            · simp [LocalCliff.cnot, z0, hi]
        · change ((LocalCliff.cnot 0 a ha0).symp r').1 0 = 1
          simp [LocalCliff.cnot, ha0, h'u0]
        · change ((LocalCliff.cnot 0 a ha0).symp r').1 i = 0
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · simp [LocalCliff.cnot, hra1, h'u0, zmod2_add_self]
          · have hne : i ≠ a := fun h => ha (h ▸ hiS)
            simp [LocalCliff.cnot, hne, h'in i hiS]
        · change ((LocalCliff.cnot 0 a ha0).symp r').1 i = r.1 i
          have hne : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a S)
          have hiS : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
          simp [LocalCliff.cnot, hne, h'out i hiS]
  obtain ⟨G₂, hG₂z, h2u0, h2in, _⟩ := hclear_qu (Finset.univ.erase 0) (Finset.notMem_erase 0 _) q₁ hq₁u0
  set q₂ := G₂.symp q₁
  have hq₂u : q₂.1 = Pi.single 0 1 := by
    funext i
    by_cases hi0 : i = 0
    · subst hi0; simpa [Pi.single_eq_same] using h2u0
    · have hi : i ∈ Finset.univ.erase (0 : Fin (m + 1)) := Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
      simpa [Pi.single_eq_of_ne hi0] using h2in i hi
  let G₃ : LocalCliff (Fin (m + 1)) :=
    if q₂.2 0 = 0 then LocalCliff.id _ else LocalCliff.phaseS 0
  have hG₃z : G₃.symp z0 = z0 := by
    by_cases h0 : q₂.2 0 = 0
    · simp [G₃, h0, LocalCliff.id]
    · simp only [G₃, h0, ↓reduceIte]
      ext i
      · rfl
      · by_cases hi : i = 0 <;> simp [LocalCliff.phaseS, z0, hi]
  set q₃ := G₃.symp q₂
  have hq₃u : q₃.1 = Pi.single 0 1 := by
    by_cases h0 : q₂.2 0 = 0
    · simpa [q₃, G₃, h0, LocalCliff.id] using hq₂u
    · simpa [q₃, G₃, h0, LocalCliff.phaseS] using hq₂u
  have hq₃v0 : q₃.2 0 = 0 := by
    by_cases h0 : q₂.2 0 = 0
    · simp [q₃, G₃, h0, LocalCliff.id]
    · have h1 : q₂.2 0 = 1 := (zmod2_eq_zero_or_one _).resolve_left h0
      simp [q₃, G₃, LocalCliff.phaseS, h1, hq₂u, zmod2_add_self]
  have hclear_qv : ∀ (S : Finset (Fin (m + 1))), (0 : Fin (m + 1)) ∉ S →
      ∀ (r : PhaseSpace (Fin (m + 1))), r.1 = Pi.single 0 1 → r.2 0 = 0 →
      ∃ G : LocalCliff (Fin (m + 1)),
        G.symp z0 = z0 ∧ (G.symp r).1 = Pi.single 0 1 ∧ (G.symp r).2 0 = 0 ∧
        (∀ i ∈ S, (G.symp r).2 i = 0) ∧ (∀ i ∉ S, (G.symp r).2 i = r.2 i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ r hru hrv0
      exact ⟨LocalCliff.id _, rfl, hru, hrv0, fun _ hi => (Finset.notMem_empty _ hi).elim, fun _ _ => rfl⟩
    | insert a S ha ih =>
      intro h0not r hru hrv0
      have ha0 : (0 : Fin (m + 1)) ≠ a := fun h => h0not (h.symm ▸ Finset.mem_insert_self a S)
      have h0S : (0 : Fin (m + 1)) ∉ S := fun h => h0not (Finset.mem_insert_of_mem h)
      obtain ⟨G', h'z, h'u, h'v0, h'in, h'out⟩ := ih h0S r hru hrv0
      set r' := G'.symp r
      by_cases hra : r'.2 a = 0
      · refine ⟨G', h'z, h'u, h'v0, fun i hi => ?_, fun i hi => ?_⟩
        · rcases Finset.mem_insert.mp hi with rfl | hiS
          · exact hra
          · exact h'in i hiS
        · exact h'out i (fun h => hi (Finset.mem_insert_of_mem h))
      · have hra1 : r'.2 a = 1 := (zmod2_eq_zero_or_one _).resolve_left hra
        refine ⟨(LocalCliff.cz 0 a ha0).comp G', ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
        · change (LocalCliff.cz 0 a ha0).symp (G'.symp z0) = z0
          rw [h'z]
          ext i
          · rfl
          · by_cases hi1 : i = a
            · subst hi1; simp [LocalCliff.cz, z0]
            · by_cases hi2 : i = 0
              · subst hi2; simp [LocalCliff.cz, z0, ha0]
              · simp [LocalCliff.cz, z0, hi1, hi2]
        · exact h'u
        · change ((LocalCliff.cz 0 a ha0).symp r').2 0 = 0
          simp [LocalCliff.cz, ha0, h'v0, h'u]
        · change ((LocalCliff.cz 0 a ha0).symp r').2 i = 0
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · simp [LocalCliff.cz, hra1, h'u, zmod2_add_self]
          · have hne : i ≠ a := fun h => ha (h ▸ hiS)
            by_cases hi0 : i = 0
            · subst hi0; exact (h0S hiS).elim
            · simp [LocalCliff.cz, hne, hi0, h'in i hiS]
        · change ((LocalCliff.cz 0 a ha0).symp r').2 i = r.2 i
          have hne : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a S)
          have hiS : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
          by_cases hi0 : i = 0
          · subst hi0; simp [LocalCliff.cz, ha0, h'v0, hrv0, h'u]
          · simp [LocalCliff.cz, hne, hi0, h'out i hiS]
  obtain ⟨G₄, hG₄z, h4u, h4v0, h4in, _⟩ := hclear_qv (Finset.univ.erase 0) (Finset.notMem_erase 0 _) q₃ hq₃u hq₃v0
  refine ⟨G₄.comp (G₃.comp (G₂.comp G₁)), ?_, ?_⟩
  · change G₄.symp (G₃.symp (G₂.symp (G₁.symp p))) = z0
    rw [hG₁p, hG₂z, hG₃z, hG₄z]
  · change G₄.symp (G₃.symp (G₂.symp (G₁.symp q))) = (Pi.single 0 1, 0)
    ext i
    · exact congrFun h4u i
    · by_cases hi0 : i = 0
      · subst hi0; exact h4v0
      · exact h4in i (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)

/-- Lemma 3: Any Lagrangian subspace `L ≤ PhaseSpace (Fin m)` can be mapped into the pure-`Z`
subspace (`u = 0`) by a local Clifford transformation. -/
lemma exists_cliff_lagrangian_to_pureZ :
    ∀ {m : ℕ} {L : Submodule (ZMod 2) (PhaseSpace (Fin m))},
      IsIsotropic L → Module.finrank (ZMod 2) L = m →
      ∃ G : LocalCliff (Fin m), ∀ p ∈ L, (G.symp p).1 = 0 := by
  intro m
  induction m with
  | zero =>
    intro L _ _
    exact ⟨LocalCliff.id (Fin 0), fun _ _ => funext fun i => i.elim0⟩
  | succ m ih =>
    intro L hL hrk
    have hLne : L ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hrk
      omega
    obtain ⟨p₀, hp₀L, hp₀ne⟩ : ∃ p₀ ∈ L, p₀ ≠ 0 := by
      by_contra h
      push Not at h
      apply hLne
      rw [Submodule.eq_bot_iff]
      exact h
    obtain ⟨G₁, hG₁p⟩ := exists_cliff_to_Z0 hp₀ne
    let L₁ : Submodule (ZMod 2) (PhaseSpace (Fin (m + 1))) := L.map G₁.symp.toLinearMap
    have hL₁_iso : IsIsotropic L₁ := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact (G₁.symp_preserves_sympForm a b).trans (hL a ha b hb)
    have hL₁_rk : Module.finrank (ZMod 2) L₁ = m + 1 := by
      rw [LinearEquiv.finrank_map_eq G₁.symp L, hrk]
    set z0 : PhaseSpace (Fin (m + 1)) := (0, Pi.single 0 1)
    have hz0_mem : z0 ∈ L₁ := ⟨p₀, hp₀L, hG₁p⟩
    have hL₁_u0 : ∀ r ∈ L₁, r.1 0 = 0 := by
      intro r hr
      have h := hL₁_iso z0 hz0_mem r hr
      simpa [z0, sympForm, bitDot_zero_left, bitDot_single_left] using h
    let tailProj : PhaseSpace (Fin (m + 1)) →ₗ[ZMod 2] PhaseSpace (Fin m) :=
      { toFun := fun r => (Fin.tail r.1, Fin.tail r.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let L' : Submodule (ZMod 2) (PhaseSpace (Fin m)) := L₁.map tailProj
    have hL'_iso : IsIsotropic L' := by
      rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
      have hu1 := hL₁_u0 r₁ hr₁
      have hu2 := hL₁_u0 r₂ hr₂
      have hsymp := hL₁_iso r₁ hr₁ r₂ hr₂
      have hsplit : sympForm r₁ r₂ =
          r₁.1 0 * r₂.2 0 + r₁.2 0 * r₂.1 0 + sympForm (tailProj r₁) (tailProj r₂) := by
        change bitDot r₁.1 r₂.2 + bitDot r₁.2 r₂.1 =
          r₁.1 0 * r₂.2 0 + r₁.2 0 * r₂.1 0 + (bitDot (Fin.tail r₁.1) (Fin.tail r₂.2) + bitDot (Fin.tail r₁.2) (Fin.tail r₂.1))
        simp only [bitDot, Fin.sum_univ_succ, Fin.tail]
        ring
      rw [hsplit, hu1, hu2, zero_mul, mul_zero, add_zero, zero_add] at hsymp
      exact hsymp
    have hL'_rk : Module.finrank (ZMod 2) L' = m := by
      let f := tailProj.domRestrict L₁
      have hrange : LinearMap.range f = L' := by
        ext x
        simp only [LinearMap.mem_range, L', Submodule.mem_map, f, LinearMap.domRestrict_apply]
        exact ⟨fun ⟨⟨r, hr⟩, h⟩ => ⟨r, hr, h⟩, fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩⟩
      let z0sub : L₁ := ⟨z0, hz0_mem⟩
      have hker : LinearMap.ker f = Submodule.span (ZMod 2) {z0sub} := by
        ext ⟨r, hr⟩
        simp only [LinearMap.mem_ker, f, LinearMap.domRestrict_apply, tailProj,
          Submodule.mem_span_singleton]
        constructor
        · intro h0
          have hu : Fin.tail r.1 = 0 := congrArg Prod.fst h0
          have hv : Fin.tail r.2 = 0 := congrArg Prod.snd h0
          refine ⟨r.2 0, ?_⟩
          apply Subtype.ext
          ext i
          · refine Fin.cases ?_ ?_ i
            · simp [z0sub, z0, hL₁_u0 r hr]
            · intro j
              have hj := congrFun hu j
              simpa [z0sub, z0, Fin.tail] using hj.symm
          · refine Fin.cases ?_ ?_ i
            · simp [z0sub, z0]
            · intro j
              have hj := congrFun hv j
              have hne : j.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero j
              simpa [z0sub, z0, Fin.tail, Pi.single_eq_of_ne hne] using hj.symm
        · rintro ⟨a, ha⟩
          have hr_eq : r = a • z0 := (congrArg Subtype.val ha).symm
          rw [hr_eq]
          ext j
          · change Fin.tail (a • z0).1 j = 0
            simp [z0, Fin.tail]
          · change Fin.tail (a • z0).2 j = 0
            simp [z0, Fin.tail]
      have hz0_ne : z0sub ≠ 0 := by
        intro h0
        have := congrFun (congrArg Prod.snd (congrArg Subtype.val h0)) 0
        simp [z0sub, z0] at this
      have hker_rk : Module.finrank (ZMod 2) (LinearMap.ker f) = 1 := by
        rw [hker, finrank_span_singleton hz0_ne]
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      rw [hrange, hker_rk, hL₁_rk] at hrn
      omega
    obtain ⟨G₂, hG₂⟩ := ih hL'_iso hL'_rk
    refine ⟨(liftSucc G₂).comp G₁, fun p hp => ?_⟩
    have hr_mem : G₁.symp p ∈ L₁ := ⟨p, hp, rfl⟩
    have hu0 : (G₁.symp p).1 0 = 0 := hL₁_u0 _ hr_mem
    have htail_mem : tailProj (G₁.symp p) ∈ L' := ⟨G₁.symp p, hr_mem, rfl⟩
    have htail0 : (G₂.symp (tailProj (G₁.symp p))).1 = 0 := hG₂ _ htail_mem
    funext i
    refine Fin.cases ?_ ?_ i
    · change (Fin.cons ((G₁.symp p).1 0) (G₂.symp (tailProj (G₁.symp p))).1 : Fin (m + 1) → ZMod 2) 0 = 0
      simpa using hu0
    · intro j
      change (Fin.cons ((G₁.symp p).1 0) (G₂.symp (tailProj (G₁.symp p))).1 : Fin (m + 1) → ZMod 2) j.succ = 0
      simpa using congrFun htail0 j

end LocalCliff

end MagicStateRank

end
