import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M01

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.ES.Basic
section
noncomputable section
namespace RamanujanPetersson
open Polynomial
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℤ
abbrev HeckeAlg := MonoidAlgebra ℚ Mat2
abbrev hk (M : Mat2) : HeckeAlg := MonoidAlgebra.of ℚ Mat2 M
def matS : Mat2 := !![0, -1; 1, 0]
def matT : Mat2 := !![1, 1; 0, 1]
def matU : Mat2 := !![1, -1; 1, 0]
theorem det_matS : matS.det = 1 := by decide
theorem det_matT : matT.det = 1 := by decide
theorem det_matU : matU.det = 1 := by decide
def pmSpan : Submodule ℚ HeckeAlg := Submodule.span ℚ {x | ∃ M : Mat2, x = hk M - hk (-M)}
def PMEq (x y : HeckeAlg) : Prop := x - y ∈ pmSpan
def SupportedDet (n : ℕ) (ξ : HeckeAlg) : Prop := ∀ M ∈ ξ.coeff.support, M.det = n
def heckeInfty (n : ℕ) : HeckeAlg :=
  ∑ a ∈ n.divisors, ∑ b ∈ Finset.range (n / a), hk !![(a : ℤ), b; 0, (n / a : ℕ)]
def PropA (n : ℕ) (ξ : HeckeAlg) : Prop :=
  ∃ η : HeckeAlg, PMEq ((1 - hk matS) * ξ - heckeInfty n * (1 - hk matS)) ((1 - hk matT) * η)
def PropB (ξ : HeckeAlg) : Prop :=
  (∃ η : HeckeAlg, PMEq (ξ * (1 + hk matS)) ((1 + hk matU + hk (matU * matU)) * η)) ∧
    ∃ η : HeckeAlg, PMEq (ξ * (1 + hk matU + hk (matU * matU))) ((1 + hk matS) * η)
def PMConj (M N : Mat2) : Prop :=
  ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
    N = (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1 ∨
      N = -((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1)
def centralizerCard (M : Mat2) : ℕ :=
  Nat.card {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ // γ.1 * M = M * γ.1} / 2
def pzWeight (M : Mat2) : ℚ :=
  let t := M.trace
  let D := t ^ 2 - 4 * M.det
  if M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 then 1 / 6
  else if D < 0 then -1 / (centralizerCard M : ℚ)
  else if 0 < D ∧ IsSquare D then 1 else 0
open Classical in
def PropC (n : ℕ) (ξ : HeckeAlg) : Prop :=
  ∀ M₀ : Mat2, M₀.det = n →
    ∑ M ∈ ξ.coeff.support with PMConj M₀ M, ξ.coeff M = pzWeight M₀
def polyAct (M : Mat2) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun P := ∑ i ∈ Finset.range 11, C (P.coeff i) *
    (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i * (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (10 - i)
  map_add' P Q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [RingHom.id_apply, Finset.smul_sum, smul_eq_C_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, C_mul]; ring
def algAct (ξ : HeckeAlg) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) • polyAct M
def V10 : Submodule ℂ ℂ[X] := Polynomial.degreeLT ℂ 11
def W10 : Submodule ℂ ℂ[X] :=
  V10 ⊓ LinearMap.ker (algAct (1 + hk matS)) ⊓
    LinearMap.ker (algAct (1 + hk matU + hk (matU * matU)))
def hurwitzExt (D : ℤ) : ℚ :=
  if 0 ≤ D then hurwitz D else if IsSquare (-D) then -(Int.sqrt (-D) : ℚ) / 2 else 0
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.Region
section
section
namespace RamanujanPetersson
def wt2 (e₁ e₂ : Prop) [Decidable e₁] [Decidable e₂] (w : ℚ) : ℚ :=
  if e₁ ∧ e₂ then w else if e₁ ∨ e₂ then 1 / 2 else 1
def wt3 (e₁ e₂ e₃ : Prop) [Decidable e₁] [Decidable e₂] [Decidable e₃] : ℚ :=
  if e₁ ∧ e₃ then 1 / 4 else if (e₁ ∧ e₂) ∨ (e₂ ∧ e₃) then 1 / 6
  else if e₁ ∨ e₂ ∨ e₃ then 1 / 2 else 1
def pzE (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if b < 0 ∧ 0 < c ∧ 0 ≤ a - d ∧ a - d ≤ -b ∧ a - d ≤ c then
    (if a - d = -b ∧ a - d = c then 1 / 3
      else if 0 = a - d ∨ a - d = -b ∨ a - d = c then 1 / 2 else 1)
  else 0
def pzH (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if c = 0 ∧ 0 < a ∧ a - d ≤ -b ∧ -b ≤ c then wt2 (a - d = -b) (-b = c) (1 / 6) else 0
def pzX (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if b < 0 ∧ 0 < d ∧ 0 ≤ a - d ∧ -b ≤ c then wt2 (0 = a - d) (-b = c) (1 / 4) else 0
def pzY (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if 0 < c ∧ c < a ∧ a - d ≤ -b ∧ -b ≤ c then wt2 (a - d = -b) (-b = c) (1 / 6) else 0
def pzZ (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if 0 < a ∧ 0 < c ∧ a - d ≤ c ∧ c ≤ -b then wt2 (a - d = c) (c = -b) (1 / 6) else 0
def pzT1 (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if 0 ≤ c ∧ c < a ∧ a - d ≤ -b ∧ -b ≤ c then wt2 (a - d = -b) (-b = c) (1 / 6) else 0
def pzT2 (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if b < d ∧ d ≤ 0 ∧ -b ≤ a - d ∧ a - d ≤ c then wt2 (-b = a - d) (a - d = c) (1 / 6) else 0
def pzT3 (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if a ≤ 0 ∧ 0 < c ∧ 0 ≤ a - d ∧ a - d ≤ c ∧ c ≤ -b then wt3 (0 = a - d) (a - d = c) (c = -b)
  else 0
def pzT4 (M : Mat2) : ℚ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  if d ≤ 0 ∧ 0 < -b ∧ 0 ≤ a - d ∧ a - d ≤ -b ∧ -b ≤ c then wt3 (0 = a - d) (a - d = -b) (-b = c)
  else 0
def pzFun (M : Mat2) : ℚ := pzT1 M - pzT2 M - pzT3 M - pzT4 M
def pzHat (f : Mat2 → ℚ) (M : Mat2) : ℚ := f M + f (-M)
abbrev matSinv : Mat2 := Matrix.adjugate matS
abbrev matUinv : Mat2 := Matrix.adjugate matU
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.IdentBounds
section
section
namespace RamanujanPetersson
section ints
lemma bT1 {a b c d n : ℤ} (hn : 1 ≤ n) (hdet : a * d - b * c = n)
    (h1 : 0 ≤ c) (h2 : c < a) (h3 : a - d ≤ -b) (h4 : -b ≤ c) :
    |a| ≤ n ∧ |b| ≤ n ∧ |c| ≤ n ∧ |d| ≤ n := by
  have hd : 0 < d := by omega
  have e0 : 0 ≤ (d - a - b) * c := mul_nonneg (by omega) h1
  have key : d * (a - c) + a * c ≤ n := by nlinarith
  have e1 : d ≤ d * (a - c) := by nlinarith
  have e2 : a ≤ n := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith
lemma bT2 {a b c d n : ℤ} (hn : 1 ≤ n) (hdet : a * d - b * c = n)
    (h1 : b < d) (h2 : d ≤ 0) (h3 : -b ≤ a - d) (h4 : a - d ≤ c) :
    |a| ≤ n ∧ |b| ≤ n ∧ |c| ≤ n ∧ |d| ≤ n := by
  have ha : 0 < a := by omega
  have hc : 0 < c := by omega
  have hb : 0 < -b := by omega
  have e1 : a ≤ n := by nlinarith
  have e2 : -b ≤ n := by nlinarith
  have e3 : c ≤ n := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith
lemma bT3 {a b c d n : ℤ} (hn : 1 ≤ n) (hdet : a * d - b * c = n)
    (h1 : a ≤ 0) (h2 : 0 < c) (h3 : 0 ≤ a - d) (h4 : a - d ≤ c) (h5 : c ≤ -b) :
    |a| ≤ n ∧ |b| ≤ n ∧ |c| ≤ n ∧ |d| ≤ n := by
  have e1 : 0 ≤ a * d := by nlinarith
  have e2 : c ≤ (-b) * c := by nlinarith
  have e3 : -b ≤ n := by nlinarith
  have e4 : -a ≤ -a * -a := by nlinarith
  have e5 : -d ≤ n := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith
lemma bT4 {a b c d n : ℤ} (hn : 1 ≤ n) (hdet : a * d - b * c = n)
    (h1 : d ≤ 0) (h2 : 0 < -b) (h3 : 0 ≤ a - d) (h4 : a - d ≤ -b) (h5 : -b ≤ c) :
    |a| ≤ n ∧ |b| ≤ n ∧ |c| ≤ n ∧ |d| ≤ n := by
  obtain ⟨e, he⟩ : ∃ e, e = -d := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = -b := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by omega
  have key : β * β - e * β + e * e ≤ n := by
    have : e * (β - (a - d)) ≥ 0 := mul_nonneg e0 (by omega)
    have : β * (c - β) ≥ 0 := mul_nonneg (by omega) (by omega)
    nlinarith
  have hβn : β ≤ n := by
    rcases Nat.eq_zero_or_pos e.toNat with h | h
    · have : e = 0 := by omega
      subst this; nlinarith
    · nlinarith [sq_nonneg (e - β)]
  have hen : e ≤ n := by nlinarith [sq_nonneg (e - β)]
  have key2 : β * c - e * β + e * e ≤ n := by
    have : e * (β - (a - d)) ≥ 0 := mul_nonneg e0 (by omega)
    nlinarith
  have hcn : c ≤ n := by
    rcases le_total e c with h | h
    · have : β * (c - e) ≥ c - e := by nlinarith
      nlinarith [mul_nonneg e0 (show 0 ≤ e - 1 + 1 by omega)]
    · rcases eq_or_lt_of_le h with h' | h'
      · nlinarith
      · nlinarith [mul_nonneg e0 (show 0 ≤ e - β - 1 by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> omega
lemma bH {a b c d n : ℤ} (hn : 1 ≤ n) (hdet : a * d - b * c = n)
    (h1 : c = 0) (h2 : 0 < a) (h3 : a - d ≤ -b) (h4 : -b ≤ c) :
    |a| ≤ n ∧ |b| ≤ n ∧ |c| ≤ n ∧ |d| ≤ n := by
  subst h1
  have hd : 0 < d := by
    by_contra h; push Not at h; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith
lemma bX {a b c d n : ℤ} (hn : 1 ≤ n) (hdet : a * d - b * c = n)
    (h1 : b < 0) (h2 : 0 < d) (h3 : 0 ≤ a - d) (h4 : -b ≤ c) :
    |a| ≤ n ∧ |b| ≤ n ∧ |c| ≤ n ∧ |d| ≤ n := by
  have e1 : 1 ≤ a * d := by nlinarith
  have e2 : 1 ≤ (-b) * c := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith
lemma bY {a b c d n : ℤ} (hn : 1 ≤ n) (hdet : a * d - b * c = n)
    (h1 : 0 < c) (h2 : c < a) (h3 : a - d ≤ -b) (h4 : -b ≤ c) :
    |a| ≤ n ∧ |b| ≤ n ∧ |c| ≤ n ∧ |d| ≤ n := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith
lemma bZ {a b c d n : ℤ} (_hn : 1 ≤ n) (hdet : a * d - b * c = n)
    (h1 : 0 < a) (h2 : 0 < c) (h3 : a - d ≤ c) (h4 : c ≤ -b) :
    |a| ≤ n ∧ |b| ≤ n ∧ |c| ≤ n ∧ |d| ≤ n := by
  have key : a * a - a * c + c * c ≤ n := by
    have : a * (c - (a - d)) ≥ 0 := mul_nonneg h1.le (by omega)
    have : c * (-b - c) ≥ 0 := mul_nonneg h2.le (by omega)
    nlinarith
  have h5 : a ≤ n := by nlinarith [sq_nonneg (a - c), mul_nonneg h1.le (show 0 ≤ c - 1 by omega)]
  have h6 : c ≤ n := by nlinarith [sq_nonneg (a - c), mul_nonneg h2.le (show 0 ≤ a - 1 by omega)]
  have h7 : -b ≤ n := by
    have : (-b - c) * (c - 1) ≥ 0 := mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg (a - c), mul_nonneg h2.le (show 0 ≤ a - 1 by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor
  all_goals try omega
  nlinarith
lemma bE {a b c d n : ℤ} (hn : 1 ≤ n) (hdet : a * d - b * c = n)
    (h1 : b < 0) (h2 : 0 < c) (h3 : 0 ≤ a - d) (h4 : a - d ≤ -b) (h5 : a - d ≤ c) :
    |a| ≤ n ∧ |b| ≤ n ∧ |c| ≤ n ∧ |d| ≤ n := by
  obtain ⟨t, ht⟩ : ∃ t, t = a - d := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = -b := ⟨_, rfl⟩
  have hβ1 : 1 ≤ β := by omega
  have hq : 4 * (d * a) + t * t ≥ 0 := by nlinarith [sq_nonneg (d + a)]
  have htt : t * t ≤ β * c := by nlinarith [mul_nonneg h3 (show 0 ≤ β - t by omega)]
  have hsmall : (c = 1 ∨ β = 1) → 0 ≤ d * a := by
    intro h
    have : t ≤ 1 := by rcases h with h | h <;> omega
    have : t = 0 ∨ t = 1 := by omega
    rcases this with h | h
    · nlinarith [sq_nonneg d, show a = d by omega]
    · have : a = d + 1 := by omega
      subst this; nlinarith [sq_nonneg d, mul_self_nonneg (d+1), sq_nonneg (2*d+1)]
  have hβn : β ≤ n := by
    by_cases hc : c = 1
    · have := hsmall (Or.inl hc); subst hc; nlinarith
    · have : 2 ≤ c := by omega
      nlinarith
  have hcn : c ≤ n := by
    by_cases hb : β = 1
    · have := hsmall (Or.inr hb); subst hb; nlinarith
    · have : 2 ≤ β := by omega
      nlinarith
  have htn : t ≤ n := by omega
  have hP : 1 ≤ β * c := by nlinarith
  have hAD : a ≤ n ∧ -a ≤ n ∧ d ≤ n ∧ -d ≤ n := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 d with hd | hd
    all_goals first
      | omega
      | (refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> omega
end ints
section mats
lemma abs_of_four {n : ℕ} {M : Mat2} (hM : M.det = n)
    (H : ∀ {n' : ℤ}, 1 ≤ n' → M 0 0 * M 1 1 - M 0 1 * M 1 0 = n' →
      |M 0 0| ≤ n' ∧ |M 0 1| ≤ n' ∧ |M 1 0| ≤ n' ∧ |M 1 1| ≤ n') (hn : 1 ≤ n) (i j : Fin 2) :
    |M i j| ≤ n := by
  rw [Matrix.det_fin_two] at hM
  obtain ⟨h1, h2, h3, h4⟩ := H (n' := n) (by exact_mod_cast hn) hM
  fin_cases i <;> fin_cases j <;> simpa using ‹_›
lemma pzT1_cond {M : Mat2} (h : pzT1 M ≠ 0) :
    0 ≤ M 1 0 ∧ M 1 0 < M 0 0 ∧ M 0 0 - M 1 1 ≤ -M 0 1 ∧ -M 0 1 ≤ M 1 0 := by
  by_contra hc; exact h (by simp only [pzT1, ite_eq_right hc])
lemma pzT2_cond {M : Mat2} (h : pzT2 M ≠ 0) :
    M 0 1 < M 1 1 ∧ M 1 1 ≤ 0 ∧ -M 0 1 ≤ M 0 0 - M 1 1 ∧ M 0 0 - M 1 1 ≤ M 1 0 := by
  by_contra hc; exact h (by simp only [pzT2, ite_eq_right hc])
lemma pzT3_cond {M : Mat2} (h : pzT3 M ≠ 0) :
    M 0 0 ≤ 0 ∧ 0 < M 1 0 ∧ 0 ≤ M 0 0 - M 1 1 ∧ M 0 0 - M 1 1 ≤ M 1 0 ∧ M 1 0 ≤ -M 0 1 := by
  by_contra hc; exact h (by simp only [pzT3, ite_eq_right hc])
lemma pzT4_cond {M : Mat2} (h : pzT4 M ≠ 0) :
    M 1 1 ≤ 0 ∧ 0 < -M 0 1 ∧ 0 ≤ M 0 0 - M 1 1 ∧ M 0 0 - M 1 1 ≤ -M 0 1 ∧ -M 0 1 ≤ M 1 0 := by
  by_contra hc; exact h (by simp only [pzT4, ite_eq_right hc])
lemma pzE_cond {M : Mat2} (h : pzE M ≠ 0) :
    M 0 1 < 0 ∧ 0 < M 1 0 ∧ 0 ≤ M 0 0 - M 1 1 ∧ M 0 0 - M 1 1 ≤ -M 0 1 ∧
      M 0 0 - M 1 1 ≤ M 1 0 := by
  by_contra hc; exact h (by simp only [pzE, ite_eq_right hc])
lemma pzH_cond {M : Mat2} (h : pzH M ≠ 0) :
    M 1 0 = 0 ∧ 0 < M 0 0 ∧ M 0 0 - M 1 1 ≤ -M 0 1 ∧ -M 0 1 ≤ M 1 0 := by
  by_contra hc; exact h (by simp only [pzH, ite_eq_right hc])
lemma pzX_cond {M : Mat2} (h : pzX M ≠ 0) :
    M 0 1 < 0 ∧ 0 < M 1 1 ∧ 0 ≤ M 0 0 - M 1 1 ∧ -M 0 1 ≤ M 1 0 := by
  by_contra hc; exact h (by simp only [pzX, ite_eq_right hc])
lemma pzY_cond {M : Mat2} (h : pzY M ≠ 0) :
    0 < M 1 0 ∧ M 1 0 < M 0 0 ∧ M 0 0 - M 1 1 ≤ -M 0 1 ∧ -M 0 1 ≤ M 1 0 := by
  by_contra hc; exact h (by simp only [pzY, ite_eq_right hc])
lemma pzZ_cond {M : Mat2} (h : pzZ M ≠ 0) :
    0 < M 0 0 ∧ 0 < M 1 0 ∧ M 0 0 - M 1 1 ≤ M 1 0 ∧ M 1 0 ≤ -M 0 1 := by
  by_contra hc; exact h (by simp only [pzZ, ite_eq_right hc])
lemma pzFun_cases {M : Mat2} (h : pzFun M ≠ 0) :
    pzT1 M ≠ 0 ∨ pzT2 M ≠ 0 ∨ pzT3 M ≠ 0 ∨ pzT4 M ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  exact h (by simp [pzFun, h1, h2, h3, h4])
end mats
theorem pzFun_normalized' {M : Mat2} (h : pzFun M ≠ 0) :
    0 < M 1 0 ∨ (M 1 0 = 0 ∧ 0 < M 0 0) := by
  rcases pzFun_cases h with h | h | h | h
  · obtain ⟨h1, h2, -, -⟩ := pzT1_cond h; omega
  · obtain ⟨h1, h2, h3, h4⟩ := pzT2_cond h; omega
  · obtain ⟨h1, h2, -, -, -⟩ := pzT3_cond h; omega
  · obtain ⟨h1, h2, h3, h4, h5⟩ := pzT4_cond h; omega
theorem pzFun_bound' {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzFun M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  refine abs_of_four hM ?_ hn i j
  intro n' hn' hd
  rcases pzFun_cases h with h | h | h | h
  · obtain ⟨h1, h2, h3, h4⟩ := pzT1_cond h; exact bT1 hn' hd h1 h2 h3 h4
  · obtain ⟨h1, h2, h3, h4⟩ := pzT2_cond h; exact bT2 hn' hd h1 h2 h3 h4
  · obtain ⟨h1, h2, h3, h4, h5⟩ := pzT3_cond h; exact bT3 hn' hd h1 h2 h3 h4 h5
  · obtain ⟨h1, h2, h3, h4, h5⟩ := pzT4_cond h; exact bT4 hn' hd h1 h2 h3 h4 h5
theorem pzE_bound' {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzE M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  refine abs_of_four hM ?_ hn i j
  intro n' hn' hd
  obtain ⟨h1, h2, h3, h4, h5⟩ := pzE_cond h; exact bE hn' hd h1 h2 h3 h4 h5
theorem pzH_bound' {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzH M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  refine abs_of_four hM ?_ hn i j
  intro n' hn' hd
  obtain ⟨h1, h2, h3, h4⟩ := pzH_cond h; exact bH hn' hd h1 h2 h3 h4
theorem pzX_bound' {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzX M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  refine abs_of_four hM ?_ hn i j
  intro n' hn' hd
  obtain ⟨h1, h2, h3, h4⟩ := pzX_cond h; exact bX hn' hd h1 h2 h3 h4
theorem pzY_bound' {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzY M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  refine abs_of_four hM ?_ hn i j
  intro n' hn' hd
  obtain ⟨h1, h2, h3, h4⟩ := pzY_cond h; exact bY hn' hd h1 h2 h3 h4
theorem pzZ_bound' {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzZ M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  refine abs_of_four hM ?_ hn i j
  intro n' hn' hd
  obtain ⟨h1, h2, h3, h4⟩ := pzZ_cond h; exact bZ hn' hd h1 h2 h3 h4
theorem pzE_ne_zero' {M : Mat2} (h : pzE M ≠ 0) : M.trace ^ 2 < 4 * M.det ∧ 0 < M 1 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := pzE_cond h
  refine ⟨?_, h2⟩
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  nlinarith [mul_nonneg h3 (show 0 ≤ -M 0 1 - (M 0 0 - M 1 1) by omega),
    mul_nonneg (show 0 ≤ M 1 0 - (M 0 0 - M 1 1) by omega) (show 0 ≤ -M 0 1 by omega),
    mul_pos (show 0 < -M 0 1 by omega) h2]
theorem pzH_ne_zero' {M : Mat2} (h : pzH M ≠ 0) :
    M 1 0 = 0 ∧ 0 < M 0 0 ∧ 0 ≤ M 0 1 ∧ M 0 1 ≤ M 1 1 - M 0 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := pzH_cond h
  refine ⟨h1, h2, by omega, by omega⟩
theorem pzH_scalar' (a : ℤ) (ha : 0 < a) : pzH !![a, 0; 0, a] = 1 / 6 := by
  simp [pzH, wt2, ha]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.IdentUpper
section
section
namespace RamanujanPetersson
lemma sinv_mul_upper (a x d : ℤ) :
    matSinv * !![a, x; 0, d] = !![0, d; -a, -x] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matSinv, matS, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
lemma neg_upper (a x d : ℤ) : -(!![a, x; 0, d] : Mat2) = !![-a, -x; 0, -d] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
lemma neg_sinv (a x d : ℤ) : -(!![0, d; -a, -x] : Mat2) = !![0, -d; a, x] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
lemma upper_summand (a x d : ℤ) (ha : 0 < a) (hd : 0 < d) :
    pzHat pzFun !![a, x; 0, d] - pzHat pzFun (matSinv * !![a, x; 0, d])
    = (if 0 ≤ x ∧ x ≤ d - a then wt2 (a - d = -x) (-x = 0) (1 / 6) else 0)
      + (if a ≤ d ∧ -a ≤ x ∧ x ≤ 0 then wt3 (0 = -x) (-x = a) (a = d) else 0)
      + (if d ≤ a ∧ -d ≤ x ∧ x ≤ 0 then wt3 (0 = -x) (-x = d) (d = a) else 0) := by
  rw [sinv_mul_upper, pzHat, pzHat, neg_upper, neg_sinv]
  simp only [pzFun, pzT1, pzT2, pzT3, pzT4]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Std.le_refl, tsub_le_iff_right,
      le_neg_add_iff_add_le, Left.neg_nonpos_iff, true_and, neg_eq_zero, one_div,
      neg_le_sub_iff_le_add, zero_add, lt_self_iff_false, Int.sub_nonneg, Int.neg_nonneg,
      false_and, and_false, ↓reduceIte, sub_zero, Int.neg_pos, sub_neg_eq_add, neg_neg,
      neg_add_le_iff_le_add, neg_lt_neg_iff, add_zero, Int.neg_neg_iff_pos, neg_le_neg_iff,
      neg_inj, zero_sub, zero_eq_neg]
  simp (disch := omega) only [ite_eq_right]
  simp only [sub_zero, zero_sub, zero_add, add_zero]
  split_ifs <;> first | (exfalso; omega) | ring
def upperG (a d x : ℤ) : ℚ :=
  (if 0 ≤ x ∧ x ≤ d - a then wt2 (a - d = -x) (-x = 0) (1 / 6) else 0)
    + (if a ≤ d ∧ -a ≤ x ∧ x ≤ 0 then wt3 (0 = -x) (-x = a) (a = d) else 0)
    + (if d ≤ a ∧ -d ≤ x ∧ x ≤ 0 then wt3 (0 = -x) (-x = d) (d = a) else 0)
lemma upperG_zero_of {a d x : ℤ} (ha : 0 < a) (hd : 0 < d) (h : x < -d ∨ d ≤ x) :
    upperG a d x = 0 := by
  unfold upperG
  simp (disch := omega) only [ite_eq_right, add_zero]
lemma upperG_two (a d r : ℤ) (ha : 0 < a) (hd : 0 < d) (hr0 : 0 ≤ r) (hr : r < d) :
    upperG a d (r - d) + upperG a d r = 1 := by
  rcases lt_trichotomy a d with h | h | h
  · rcases eq_or_lt_of_le hr0 with h0 | h0
    · subst h0; (simp only [upperG, wt2, wt3]; simp (disch := omega) only [ite_eq_left, ite_eq_right]; norm_num)
    · rcases lt_trichotomy r (d - a) with h1 | h1 | h1
      · (simp only [upperG, wt2, wt3]; simp (disch := omega) only [ite_eq_left, ite_eq_right]; norm_num)
      · (simp only [upperG, wt2, wt3]; simp (disch := omega) only [ite_eq_left, ite_eq_right]; norm_num)
      · (simp only [upperG, wt2, wt3]; simp (disch := omega) only [ite_eq_left, ite_eq_right]; norm_num)
  · subst h
    rcases eq_or_lt_of_le hr0 with h0 | h0
    · subst h0; (simp only [upperG, wt2, wt3]; simp (disch := omega) only [ite_eq_left, ite_eq_right]; norm_num)
    · (simp only [upperG, wt2, wt3]; simp (disch := omega) only [ite_eq_left, ite_eq_right]; norm_num)
  · rcases eq_or_lt_of_le hr0 with h0 | h0
    · subst h0; (simp only [upperG, wt2, wt3]; simp (disch := omega) only [ite_eq_left, ite_eq_right]; norm_num)
    · (simp only [upperG, wt2, wt3]; simp (disch := omega) only [ite_eq_left, ite_eq_right]; norm_num)
lemma upperG_finsum (a d r : ℤ) (ha : 0 < a) (hd : 0 < d) (hr0 : 0 ≤ r) (hr : r < d) :
    ∑ᶠ k : ℤ, upperG a d (r + k * d) = 1 := by
  rw [finsum_eq_sum_of_support_subset (s := {-1, 0})]
  · rw [Finset.sum_pair (by norm_num)]
    have := upperG_two a d r ha hd hr0 hr
    simpa [sub_eq_add_neg, add_comm] using this
  · intro k hk
    by_contra hk'
    apply hk
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hk'
    apply upperG_zero_of ha hd
    rcases lt_or_gt_of_ne hk'.1 with h | h
    · left; nlinarith
    · right; have : 1 ≤ k := by omega
      nlinarith
theorem pzHat_upper_sum' (a d b : ℤ) (ha : 0 < a) (hd : 0 < d) :
    ∑ᶠ k : ℤ, (pzHat pzFun !![a, b + k * d; 0, d]
        - pzHat pzFun (matSinv * !![a, b + k * d; 0, d])) = 1 := by
  simp_rw [upper_summand a _ d ha hd]
  change ∑ᶠ k : ℤ, upperG a d (b + k * d) = 1
  have hq := Int.emod_add_mul_ediv b d
  rw [← finsum_comp_equiv (Equiv.subRight (b / d))]
  have := upperG_finsum a d (b % d) ha hd (Int.emod_nonneg _ hd.ne') (Int.emod_lt_of_pos _ hd)
  rw [← this]
  refine finsum_congr fun k => ?_
  congr 1
  simp only [Equiv.subRight_apply]
  nlinarith
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.Sign
section
section
namespace RamanujanPetersson
structure Sg where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  ac : ℤ
  amd : ℤ
  amdb : ℤ
  bc : ℤ
  db : ℤ
  amdc : ℤ
def Sg.neg (s : Sg) : Sg :=
  ⟨-s.a, -s.b, -s.c, -s.d, -s.ac, -s.amd, -s.amdb, -s.bc, -s.db, -s.amdc⟩
def sgOf (a b c d : ℤ) : Sg :=
  ⟨Int.sign a, Int.sign b, Int.sign c, Int.sign d, Int.sign (a - c), Int.sign (a - d),
    Int.sign (a - d + b), Int.sign (b + c), Int.sign (d - b), Int.sign (a - d - c)⟩
def pzT1S (s : Sg) : ℚ :=
  if 0 ≤ s.c ∧ 0 < s.ac ∧ s.amdb ≤ 0 ∧ 0 ≤ s.bc then wt2 (s.amdb = 0) (s.bc = 0) (1 / 6) else 0
def pzT2S (s : Sg) : ℚ :=
  if 0 < s.db ∧ s.d ≤ 0 ∧ 0 ≤ s.amdb ∧ s.amdc ≤ 0 then wt2 (s.amdb = 0) (s.amdc = 0) (1 / 6)
  else 0
def pzT3S (s : Sg) : ℚ :=
  if s.a ≤ 0 ∧ 0 < s.c ∧ 0 ≤ s.amd ∧ s.amdc ≤ 0 ∧ s.bc ≤ 0 then
    wt3 (s.amd = 0) (s.amdc = 0) (s.bc = 0) else 0
def pzT4S (s : Sg) : ℚ :=
  if s.d ≤ 0 ∧ s.b < 0 ∧ 0 ≤ s.amd ∧ s.amdb ≤ 0 ∧ 0 ≤ s.bc then
    wt3 (s.amd = 0) (s.amdb = 0) (s.bc = 0) else 0
def pzES (s : Sg) : ℚ :=
  if s.b < 0 ∧ 0 < s.c ∧ 0 ≤ s.amd ∧ s.amdb ≤ 0 ∧ s.amdc ≤ 0 then
    (if s.amdb = 0 ∧ s.amdc = 0 then 1 / 3
      else if s.amd = 0 ∨ s.amdb = 0 ∨ s.amdc = 0 then 1 / 2 else 1)
  else 0
def pzHS (s : Sg) : ℚ :=
  if s.c = 0 ∧ 0 < s.a ∧ s.amdb ≤ 0 ∧ 0 ≤ s.bc then wt2 (s.amdb = 0) (s.bc = 0) (1 / 6) else 0
def pzXS (s : Sg) : ℚ :=
  if s.b < 0 ∧ 0 < s.d ∧ 0 ≤ s.amd ∧ 0 ≤ s.bc then wt2 (s.amd = 0) (s.bc = 0) (1 / 4) else 0
def pzYS (s : Sg) : ℚ :=
  if 0 < s.c ∧ 0 < s.ac ∧ s.amdb ≤ 0 ∧ 0 ≤ s.bc then wt2 (s.amdb = 0) (s.bc = 0) (1 / 6) else 0
def pzZS (s : Sg) : ℚ :=
  if 0 < s.a ∧ 0 < s.c ∧ s.amdc ≤ 0 ∧ s.bc ≤ 0 then wt2 (s.amdc = 0) (s.bc = 0) (1 / 6) else 0
def pzFunS (s : Sg) : ℚ := pzT1S s - pzT2S s - pzT3S s - pzT4S s
theorem sgn_pos {x : ℤ} (h : 0 < x) : Int.sign x = 1 := Int.sign_eq_one_of_pos h
theorem sgn_neg {x : ℤ} (h : x < 0) : Int.sign x = -1 := Int.sign_eq_neg_one_of_neg h
theorem sgn_zero {x : ℤ} (h : x = 0) : Int.sign x = 0 := by simp [h]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.SignRefl
section
section
namespace RamanujanPetersson
theorem pzT1_eq (a b c d : ℤ) : pzT1 !![a, b; c, d] = pzT1S (sgOf a b c d) := by
  simp only [pzT1, pzT1S, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases lt_trichotomy ((c : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy ((a - c : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy ((a - d + b : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h3 | h3 | h3
  <;> simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, ite_eq_left, ite_eq_right, wt2]
  all_goals norm_num
theorem pzT2_eq (a b c d : ℤ) : pzT2 !![a, b; c, d] = pzT2S (sgOf a b c d) := by
  simp only [pzT2, pzT2S, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases lt_trichotomy ((d - b : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy ((d : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy ((a - d + b : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy ((a - d - c : ℤ)) 0 with h3 | h3 | h3
  <;> simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, ite_eq_left, ite_eq_right, wt2]
  all_goals norm_num
theorem pzT3_eq (a b c d : ℤ) : pzT3 !![a, b; c, d] = pzT3S (sgOf a b c d) := by
  simp only [pzT3, pzT3S, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases lt_trichotomy ((a : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy ((c : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy ((a - d : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy ((a - d - c : ℤ)) 0 with h3 | h3 | h3
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h4 | h4 | h4
  <;> simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, ite_eq_left, ite_eq_right, wt3]
  all_goals norm_num
theorem pzT4_eq (a b c d : ℤ) : pzT4 !![a, b; c, d] = pzT4S (sgOf a b c d) := by
  simp only [pzT4, pzT4S, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases lt_trichotomy ((d : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy ((b : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy ((a - d : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy ((a - d + b : ℤ)) 0 with h3 | h3 | h3
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h4 | h4 | h4
  <;> simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, ite_eq_left, ite_eq_right, wt3]
  all_goals norm_num
theorem pzE_eq (a b c d : ℤ) : pzE !![a, b; c, d] = pzES (sgOf a b c d) := by
  simp only [pzE, pzES, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases lt_trichotomy ((b : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy ((c : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy ((a - d : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy ((a - d + b : ℤ)) 0 with h3 | h3 | h3
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy ((a - d - c : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, ite_eq_left, ite_eq_right]
  all_goals norm_num
theorem pzH_eq (a b c d : ℤ) : pzH !![a, b; c, d] = pzHS (sgOf a b c d) := by
  simp only [pzH, pzHS, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases lt_trichotomy ((c : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy ((a : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy ((a - d + b : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h3 | h3 | h3
  <;> simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, ite_eq_left, ite_eq_right, wt2]
  all_goals norm_num
theorem pzX_eq (a b c d : ℤ) : pzX !![a, b; c, d] = pzXS (sgOf a b c d) := by
  simp only [pzX, pzXS, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases lt_trichotomy ((b : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy ((d : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy ((a - d : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h3 | h3 | h3
  <;> simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, ite_eq_left, ite_eq_right, wt2]
  all_goals norm_num
theorem pzY_eq (a b c d : ℤ) : pzY !![a, b; c, d] = pzYS (sgOf a b c d) := by
  simp only [pzY, pzYS, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases lt_trichotomy ((c : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy ((a - c : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy ((a - d + b : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h3 | h3 | h3
  <;> simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, ite_eq_left, ite_eq_right, wt2]
  all_goals norm_num
theorem pzZ_eq (a b c d : ℤ) : pzZ !![a, b; c, d] = pzZS (sgOf a b c d) := by
  simp only [pzZ, pzZS, sgOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases lt_trichotomy ((a : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy ((c : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy ((a - d - c : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy ((b + c : ℤ)) 0 with h3 | h3 | h3
  <;> simp (disch := omega) only [sgn_pos, sgn_neg, sgn_zero, ite_eq_left, ite_eq_right, wt2]
  all_goals norm_num
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.SignHat
section
section
namespace RamanujanPetersson
theorem sgOf_neg (a b c d : ℤ) : sgOf (-a) (-b) (-c) (-d) = (sgOf a b c d).neg := by
  unfold sgOf Sg.neg
  congr 1 <;> rw [← Int.sign_neg] <;> congr 1 <;> ring
def pzFunH (s : Sg) : ℚ := pzFunS s + pzFunS s.neg
def pzEH (s : Sg) : ℚ := pzES s + pzES s.neg
def pzHH (s : Sg) : ℚ := pzHS s + pzHS s.neg
def pzXH (s : Sg) : ℚ := pzXS s + pzXS s.neg
def pzYH (s : Sg) : ℚ := pzYS s + pzYS s.neg
def pzZH (s : Sg) : ℚ := pzZS s + pzZS s.neg
theorem neg_mk (a b c d : ℤ) : -(!![a, b; c, d] : Mat2) = !![-a, -b; -c, -d] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pzFun_eq (a b c d : ℤ) : pzFun !![a, b; c, d] = pzFunS (sgOf a b c d) := by
  simp only [pzFun, pzFunS, pzT1_eq, pzT2_eq, pzT3_eq, pzT4_eq]
theorem pzHat_pzFun_mk (a b c d : ℤ) : pzHat pzFun !![a, b; c, d] = pzFunH (sgOf a b c d) := by
  simp only [pzHat, pzFunH, neg_mk, pzFun_eq, sgOf_neg]
theorem pzHat_pzE_mk (a b c d : ℤ) : pzHat pzE !![a, b; c, d] = pzEH (sgOf a b c d) := by
  simp only [pzHat, pzEH, neg_mk, pzE_eq, sgOf_neg]
theorem pzHat_pzH_mk (a b c d : ℤ) : pzHat pzH !![a, b; c, d] = pzHH (sgOf a b c d) := by
  simp only [pzHat, pzHH, neg_mk, pzH_eq, sgOf_neg]
theorem pzHat_pzX_mk (a b c d : ℤ) : pzHat pzX !![a, b; c, d] = pzXH (sgOf a b c d) := by
  simp only [pzHat, pzXH, neg_mk, pzX_eq, sgOf_neg]
theorem pzHat_pzY_mk (a b c d : ℤ) : pzHat pzY !![a, b; c, d] = pzYH (sgOf a b c d) := by
  simp only [pzHat, pzYH, neg_mk, pzY_eq, sgOf_neg]
theorem pzHat_pzZ_mk (a b c d : ℤ) : pzHat pzZ !![a, b; c, d] = pzZH (sgOf a b c d) := by
  simp only [pzHat, pzZH, neg_mk, pzZ_eq, sgOf_neg]
theorem mat_mk (N : Mat2) : N = !![N 0 0, N 0 1; N 1 0, N 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
end RamanujanPetersson
end
end
