import Mathlib

/-!
# Binary Quadratic Forms and Bounded SL₂(ℤ) Parameterization

For any non-square integer discriminant `D₀` (either `D₀ < 0` or `D₀ > 0`), we construct the
explicit finite set `reducedForms D₀` of reduced binary quadratic forms and prove that every
binary quadratic form `Q = (m, B, c)` of discriminant `D₀` with `m > 0` admits a representation
`Q = Q₀.act M` with `Q₀ ∈ reducedForms D₀`, `M ∈ SL₂(ℤ)`, `0 ≤ M.s`, and `|M.r|, |M.s| ≤ C √m`
for a constant `C` depending only on `D₀`.
-/

noncomputable section

open Finset Real
open scoped BigOperators Classical

namespace Iwaniec1978

/-- An integer binary quadratic form `a r^2 + b r s + c s^2`. -/
structure BinQuad where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

/-- An element `[[r, β], [s, δ]]` of `SL₂(ℤ)`. -/
structure SL2Z where
  r : ℤ
  β : ℤ
  s : ℤ
  δ : ℤ
  det_one : r * δ - s * β = 1

lemma BinQuad.ext_iff_fields {Q₁ Q₂ : BinQuad} (ha : Q₁.a = Q₂.a) (hb : Q₁.b = Q₂.b)
    (hc : Q₁.c = Q₂.c) : Q₁ = Q₂ := by
  cases Q₁; cases Q₂; simp_all

lemma SL2Z.ext_iff_fields {M₁ M₂ : SL2Z} (hr : M₁.r = M₂.r) (hβ : M₁.β = M₂.β)
    (hs : M₁.s = M₂.s) (hδ : M₁.δ = M₂.δ) : M₁ = M₂ := by
  cases M₁; cases M₂; simp_all

namespace SL2Z

def one : SL2Z := ⟨1, 0, 0, 1, by norm_num⟩

def mul (M N : SL2Z) : SL2Z where
  r := M.r * N.r + M.β * N.s
  β := M.r * N.β + M.β * N.δ
  s := M.s * N.r + M.δ * N.s
  δ := M.s * N.β + M.δ * N.δ
  det_one := by
    have hM := M.det_one
    have hN := N.det_one
    calc (M.r * N.r + M.β * N.s) * (M.s * N.β + M.δ * N.δ) -
          (M.s * N.r + M.δ * N.s) * (M.r * N.β + M.β * N.δ)
        = (M.r * M.δ - M.s * M.β) * (N.r * N.δ - N.s * N.β) := by ring
      _ = 1 := by rw [hM, hN]; norm_num

def inv (M : SL2Z) : SL2Z where
  r := M.δ
  β := -M.β
  s := -M.s
  δ := M.r
  det_one := by linarith [M.det_one]

def neg (M : SL2Z) : SL2Z where
  r := -M.r
  β := -M.β
  s := -M.s
  δ := -M.δ
  det_one := by linear_combination M.det_one

def S : SL2Z := ⟨0, -1, 1, 0, by norm_num⟩

def T (k : ℤ) : SL2Z := ⟨1, k, 0, 1, by ring⟩

lemma mul_inv_self (M : SL2Z) : M.mul M.inv = one := by
  apply SL2Z.ext_iff_fields <;> dsimp [mul, inv, one]
  · linear_combination M.det_one
  · ring
  · ring
  · linear_combination M.det_one

lemma inv_mul_self (M : SL2Z) : M.inv.mul M = one := by
  apply SL2Z.ext_iff_fields <;> dsimp [mul, inv, one]
  · linear_combination M.det_one
  · ring
  · ring
  · linear_combination M.det_one

/-- Natural power of an `SL2Z` matrix. -/
def npow (M : SL2Z) : ℕ → SL2Z
  | 0 => one
  | n + 1 => M.mul (M.npow n)

/-- Integer power of an `SL2Z` matrix. -/
def zpow (M : SL2Z) : ℤ → SL2Z
  | Int.ofNat n => M.npow n
  | Int.negSucc n => M.inv.npow (n + 1)

end SL2Z

namespace BinQuad

def disc (Q : BinQuad) : ℤ := Q.b ^ 2 - 4 * Q.a * Q.c

def eval (Q : BinQuad) (r s : ℤ) : ℤ := Q.a * r ^ 2 + Q.b * r * s + Q.c * s ^ 2

/-- Right action of `M ∈ SL₂(ℤ)` on `Q`: `(Q.act M)(x, y) = Q(M.r x + M.β y, M.s x + M.δ y)`. -/
def act (Q : BinQuad) (M : SL2Z) : BinQuad where
  a := Q.eval M.r M.s
  b := 2 * Q.a * M.r * M.β + Q.b * (M.r * M.δ + M.s * M.β) + 2 * Q.c * M.s * M.δ
  c := Q.eval M.β M.δ

lemma act_one (Q : BinQuad) : Q.act SL2Z.one = Q := by
  apply BinQuad.ext_iff_fields <;> dsimp [act, eval, SL2Z.one] <;> ring

lemma act_mul (Q : BinQuad) (M N : SL2Z) : (Q.act M).act N = Q.act (M.mul N) := by
  apply BinQuad.ext_iff_fields <;> dsimp [act, eval, SL2Z.mul] <;> ring

lemma act_neg (Q : BinQuad) (M : SL2Z) : Q.act M.neg = Q.act M := by
  apply BinQuad.ext_iff_fields <;> dsimp [act, eval, SL2Z.neg] <;> ring

lemma act_disc (Q : BinQuad) (M : SL2Z) : (Q.act M).disc = Q.disc := by
  have hM := M.det_one
  dsimp [disc, act, eval]
  calc (2 * Q.a * M.r * M.β + Q.b * (M.r * M.δ + M.s * M.β) + 2 * Q.c * M.s * M.δ) ^ 2 -
        4 * (Q.a * M.r ^ 2 + Q.b * M.r * M.s + Q.c * M.s ^ 2) *
          (Q.a * M.β ^ 2 + Q.b * M.β * M.δ + Q.c * M.δ ^ 2)
      = (M.r * M.δ - M.s * M.β) ^ 2 * (Q.b ^ 2 - 4 * Q.a * Q.c) := by ring
    _ = Q.b ^ 2 - 4 * Q.a * Q.c := by rw [hM]; ring

lemma act_a (Q : BinQuad) (M : SL2Z) : (Q.act M).a = Q.eval M.r M.s := rfl

/-- Key linear relation linking `B = (Q₀.act M).b` and `m = (Q₀.act M).a`:
`s * B + (2 a₀ r + b₀ s) = 2 δ m`. -/
lemma act_b_linear_rel (Q₀ : BinQuad) (M : SL2Z) :
    M.s * (Q₀.act M).b + (2 * Q₀.a * M.r + Q₀.b * M.s) = 2 * M.δ * (Q₀.act M).a := by
  have hM := M.det_one
  dsimp [act, eval]
  linear_combination -(2 * Q₀.a * M.r + Q₀.b * M.s) * hM

lemma act_T_a (Q : BinQuad) (k : ℤ) : (Q.act (SL2Z.T k)).a = Q.a := by
  dsimp [act, eval, SL2Z.T]; ring

lemma act_T_b (Q : BinQuad) (k : ℤ) : (Q.act (SL2Z.T k)).b = Q.b + 2 * Q.a * k := by
  dsimp [act, eval, SL2Z.T]; ring

lemma act_S_a (Q : BinQuad) : (Q.act SL2Z.S).a = Q.c := by
  dsimp [act, eval, SL2Z.S]; ring

lemma act_npow_fixed {Q : BinQuad} {U : SL2Z} (hU : Q.act U = Q) (n : ℕ) :
    Q.act (U.npow n) = Q := by
  induction n with
  | zero => exact Q.act_one
  | succ n ih => rw [SL2Z.npow, ← act_mul, hU, ih]

lemma act_inv_fixed {Q : BinQuad} {U : SL2Z} (hU : Q.act U = Q) :
    Q.act U.inv = Q := by
  calc Q.act U.inv = (Q.act U).act U.inv := by rw [hU]
    _ = Q.act (U.mul U.inv) := act_mul Q U U.inv
    _ = Q.act SL2Z.one := by rw [U.mul_inv_self]
    _ = Q := Q.act_one

lemma act_zpow_fixed {Q : BinQuad} {U : SL2Z} (hU : Q.act U = Q) (k : ℤ) :
    Q.act (U.zpow k) = Q := by
  cases k with
  | ofNat n => exact act_npow_fixed hU n
  | negSucc n => exact act_npow_fixed (act_inv_fixed hU) (n + 1)

lemma a_ne_zero_of_not_sq {Q : BinQuad} (hnsq : ∀ d : ℤ, d ^ 2 ≠ Q.disc) : Q.a ≠ 0 := by
  intro ha
  apply hnsq Q.b
  unfold disc
  rw [ha]
  ring

/-- The explicit finite set of reduced-box binary quadratic forms of discriminant `D₀`:
all forms `(a, b, c)` with `disc = D₀`, `a ≠ 0`, and `|a|, |b|, |c| ≤ |D₀|`. -/
def reducedForms (D₀ : ℤ) : Finset BinQuad :=
  let I := Finset.Icc (-|D₀|) |D₀|
  ((I ×ˢ (I ×ˢ I)).image (fun t => BinQuad.mk t.1 t.2.1 t.2.2)).filter
    (fun Q => Q.disc = D₀ ∧ Q.a ≠ 0)

lemma mem_reducedForms_iff {D₀ : ℤ} {Q : BinQuad} :
    Q ∈ reducedForms D₀ ↔
      Q.disc = D₀ ∧ Q.a ≠ 0 ∧ |Q.a| ≤ |D₀| ∧ |Q.b| ≤ |D₀| ∧ |Q.c| ≤ |D₀| := by
  unfold reducedForms
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, rfl⟩, hdisc, ha0⟩
    exact ⟨hdisc, ha0, abs_le.mpr ha, abs_le.mpr hb, abs_le.mpr hc⟩
  · rintro ⟨hdisc, ha0, ha, hb, hc⟩
    refine ⟨⟨⟨Q.a, Q.b, Q.c⟩, ⟨abs_le.mp ha, abs_le.mp hb, abs_le.mp hc⟩, ?_⟩, hdisc, ha0⟩
    cases Q; rfl

/-- Given `a ≠ 0` and `b`, there exists `k : ℤ` such that `|b + 2 a k| ≤ |a|`. -/
lemma exists_shift_abs_le {a : ℤ} (ha : a ≠ 0) (b : ℤ) :
    ∃ k : ℤ, |b + 2 * a * k| ≤ |a| := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  let m : ℤ := 2 * |a|
  have hm_pos : 0 < m := by positivity
  let q : ℤ := (b + |a|) / m
  let r : ℤ := (b + |a|) % m
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hm_pos.ne'
  have hrm : r < m := Int.emod_lt_of_pos _ hm_pos
  have hdiv : m * q + r = b + |a| := Int.mul_ediv_add_emod (b + |a|) m
  by_cases ha_sign : 0 < a
  · refine ⟨-q, ?_⟩
    have h1 : |a| = a := abs_of_pos ha_sign
    have h2 : b + 2 * a * (-q) = r - |a| := by
      dsimp only [m] at hdiv; rw [h1] at hdiv ⊢; linarith
    rw [h2, abs_le]
    dsimp only [m] at hrm
    constructor <;> linarith
  · refine ⟨q, ?_⟩
    have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_sign) ha
    have h1 : |a| = -a := abs_of_neg ha_neg
    have h2 : b + 2 * a * q = r - |a| := by
      dsimp only [m] at hdiv; rw [h1] at hdiv ⊢; linarith
    rw [h2, abs_le]
    dsimp only [m] at hrm
    constructor <;> linarith

/-- Every binary quadratic form `Q` of non-square discriminant `D₀` is `SL₂(ℤ)`-equivalent to a
form `Q₀ ∈ reducedForms D₀`. Works uniformly for both `D₀ < 0` and `D₀ > 0`. -/
theorem exists_reduced_equiv {D₀ : ℤ} (hnsq : ∀ d : ℤ, d ^ 2 ≠ D₀) (Q : BinQuad)
    (hQ : Q.disc = D₀) :
    ∃ Q₀ ∈ reducedForms D₀, ∃ M : SL2Z, Q₀.act M = Q := by
  have hex : ∃ n : ℕ, ∃ M : SL2Z, (Q.act M).a.natAbs = n := ⟨Q.a.natAbs, SL2Z.one, by rw [Q.act_one]⟩
  let n₀ := Nat.find hex
  obtain ⟨M₁, hM₁⟩ := Nat.find_spec hex
  have hmin : ∀ M : SL2Z, n₀ ≤ (Q.act M).a.natAbs := fun M =>
    Nat.find_min' hex ⟨M, rfl⟩
  let Q₁ := Q.act M₁
  have hQ₁_disc : Q₁.disc = D₀ := by rw [Q.act_disc M₁, hQ]
  have hQ₁_a0 : Q₁.a ≠ 0 := a_ne_zero_of_not_sq (hQ₁_disc ▸ hnsq)
  obtain ⟨t, ht⟩ := exists_shift_abs_le hQ₁_a0 Q₁.b
  let M₂ := M₁.mul (SL2Z.T t)
  let Q₀ := Q.act M₂
  have hQ₀_eq : Q₀ = Q₁.act (SL2Z.T t) := by dsimp [Q₀, M₂, Q₁]; rw [← Q.act_mul]
  have hQ₀_disc : Q₀.disc = D₀ := by rw [Q.act_disc M₂, hQ]
  have hQ₀_a : Q₀.a = Q₁.a := by rw [hQ₀_eq, act_T_a]
  have hQ₀_a0 : Q₀.a ≠ 0 := by rw [hQ₀_a]; exact hQ₁_a0
  have hQ₀_b : |Q₀.b| ≤ |Q₀.a| := by rw [hQ₀_eq, act_T_b, act_T_a]; exact ht
  have hQ₀_ac : |Q₀.a| ≤ |Q₀.c| := by
    have hS := hmin (M₂.mul SL2Z.S)
    rw [← Q.act_mul, act_S_a] at hS
    have hnat : Q₀.a.natAbs ≤ Q₀.c.natAbs := by
      rw [hQ₀_a, hM₁]; exact hS
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact_mod_cast hnat
  have hQ₀_a_pos : 1 ≤ |Q₀.a| := by
    have : 0 < |Q₀.a| := abs_pos.mpr hQ₀_a0
    omega
  have ha_le : |Q₀.a| ≤ |D₀| ∧ |Q₀.c| ≤ |D₀| := by
    have hdisc_eq : Q₀.b ^ 2 - 4 * Q₀.a * Q₀.c = D₀ := hQ₀_disc
    have hb_sq : Q₀.b ^ 2 ≤ Q₀.a ^ 2 := sq_le_sq.mpr hQ₀_b
    have hprod_abs : |Q₀.a * Q₀.c| = |Q₀.a| * |Q₀.c| := abs_mul Q₀.a Q₀.c
    have ha_sq_le : Q₀.a ^ 2 ≤ |Q₀.a| * |Q₀.c| := by
      have : |Q₀.a| * |Q₀.a| ≤ |Q₀.a| * |Q₀.c| :=
        mul_le_mul_of_nonneg_left hQ₀_ac (abs_nonneg _)
      rwa [← sq, sq_abs] at this
    by_cases hD : D₀ < 0
    · have hD_abs : |D₀| = -D₀ := abs_of_neg hD
      have hac_pos : 0 < Q₀.a * Q₀.c := by nlinarith [sq_nonneg Q₀.b]
      have hac_abs : |Q₀.a| * |Q₀.c| = Q₀.a * Q₀.c := by rw [← hprod_abs, abs_of_pos hac_pos]
      have h3a : 3 * Q₀.a ^ 2 ≤ |D₀| := by nlinarith
      have h4ac : 4 * (|Q₀.a| * |Q₀.c|) ≤ Q₀.a ^ 2 + |D₀| := by nlinarith
      have ha1 : |Q₀.a| ≤ Q₀.a ^ 2 := by nlinarith [sq_abs Q₀.a]
      constructor
      · nlinarith
      · nlinarith
    · have hD_ne : D₀ ≠ 0 := fun h0 => hnsq 0 (by simp [h0])
      have hD_pos : 0 < D₀ := lt_of_le_of_ne (not_lt.mp hD) hD_ne.symm
      have hD_abs : |D₀| = D₀ := abs_of_pos hD_pos
      have hac_neg : Q₀.a * Q₀.c ≤ 0 := by
        by_contra hpos
        have hpos' : 0 < Q₀.a * Q₀.c := not_le.mp hpos
        have hac_abs : |Q₀.a| * |Q₀.c| = Q₀.a * Q₀.c := by rw [← hprod_abs, abs_of_pos hpos']
        nlinarith
      have hac_abs : |Q₀.a| * |Q₀.c| = -(Q₀.a * Q₀.c) := by rw [← hprod_abs, abs_of_nonpos hac_neg]
      have h4ac : 4 * (|Q₀.a| * |Q₀.c|) ≤ |D₀| := by nlinarith [sq_nonneg Q₀.b]
      have ha1 : |Q₀.a| ≤ Q₀.a ^ 2 := by nlinarith [sq_abs Q₀.a]
      constructor
      · nlinarith
      · nlinarith
  have hQ₀_mem : Q₀ ∈ reducedForms D₀ :=
    mem_reducedForms_iff.mpr ⟨hQ₀_disc, hQ₀_a0, ha_le.1, hQ₀_b.trans ha_le.1, ha_le.2⟩
  refine ⟨Q₀, hQ₀_mem, M₂.inv, ?_⟩
  dsimp [Q₀]
  rw [Q.act_mul, M₂.mul_inv_self, Q.act_one]

/-- Pell automorph matrix `[[x - b y, -2 c y], [2 a y, x + b y]]` preserving `Q` when
`x^2 - Q.disc * y^2 = 1`. -/
def pellAutomorph (Q : BinQuad) (x y : ℤ) (hpell : x ^ 2 - Q.disc * y ^ 2 = 1) : SL2Z where
  r := x - Q.b * y
  β := -2 * Q.c * y
  s := 2 * Q.a * y
  δ := x + Q.b * y
  det_one := by
    unfold disc at hpell
    linear_combination hpell

lemma act_pellAutomorph (Q : BinQuad) (x y : ℤ) (hpell : x ^ 2 - Q.disc * y ^ 2 = 1) :
    Q.act (Q.pellAutomorph x y hpell) = Q := by
  unfold disc at hpell
  apply BinQuad.ext_iff_fields <;> dsimp [act, eval, pellAutomorph]
  · linear_combination Q.a * hpell
  · linear_combination Q.b * hpell
  · linear_combination Q.c * hpell

/-- Eigenvalue action of the Pell automorph on the positive/negative real root linear forms
`L±(r, s) = 2 a r + (b ± √D₀) s`. -/
lemma pellAutomorph_eigen_pos (Q : BinQuad) {D₀ : ℤ} (hD : Q.disc = D₀) (hD_pos : 0 < D₀)
    (x y : ℤ) (hpell : x ^ 2 - Q.disc * y ^ 2 = 1) (r s : ℤ) :
    let U := Q.pellAutomorph x y hpell
    let r' : ℤ := U.r * r + U.β * s
    let s' : ℤ := U.s * r + U.δ * s
    2 * (Q.a : ℝ) * (r' : ℝ) + ((Q.b : ℝ) + √(D₀ : ℝ)) * (s' : ℝ) =
      ((x : ℝ) + (y : ℝ) * √(D₀ : ℝ)) *
        (2 * (Q.a : ℝ) * (r : ℝ) + ((Q.b : ℝ) + √(D₀ : ℝ)) * (s : ℝ)) := by
  dsimp only [pellAutomorph]
  have hsq : √(D₀ : ℝ) ^ 2 = (D₀ : ℝ) := Real.sq_sqrt (by exact_mod_cast hD_pos.le)
  have hD_eq : (Q.b : ℝ) ^ 2 - 4 * (Q.a : ℝ) * (Q.c : ℝ) = (D₀ : ℝ) := by
    unfold disc at hD; exact_mod_cast hD
  push_cast
  linear_combination (y : ℝ) * (s : ℝ) * (hD_eq - hsq)

lemma pellAutomorph_inv_eigen_pos (Q : BinQuad) {D₀ : ℤ} (hD : Q.disc = D₀) (hD_pos : 0 < D₀)
    (x y : ℤ) (hpell : x ^ 2 - Q.disc * y ^ 2 = 1) (r s : ℤ) :
    let U := (Q.pellAutomorph x y hpell).inv
    let r' : ℤ := U.r * r + U.β * s
    let s' : ℤ := U.s * r + U.δ * s
    2 * (Q.a : ℝ) * (r' : ℝ) + ((Q.b : ℝ) + √(D₀ : ℝ)) * (s' : ℝ) =
      ((x : ℝ) - (y : ℝ) * √(D₀ : ℝ)) *
        (2 * (Q.a : ℝ) * (r : ℝ) + ((Q.b : ℝ) + √(D₀ : ℝ)) * (s : ℝ)) := by
  dsimp only [pellAutomorph, SL2Z.inv]
  have hsq : √(D₀ : ℝ) ^ 2 = (D₀ : ℝ) := Real.sq_sqrt (by exact_mod_cast hD_pos.le)
  have hD_eq : (Q.b : ℝ) ^ 2 - 4 * (Q.a : ℝ) * (Q.c : ℝ) = (D₀ : ℝ) := by
    unfold disc at hD; exact_mod_cast hD
  push_cast
  linear_combination -(y : ℝ) * (s : ℝ) * (hD_eq - hsq)

lemma pellAutomorph_zpow_eigen_pos (Q : BinQuad) {D₀ : ℤ} (hD : Q.disc = D₀) (hD_pos : 0 < D₀)
    (x y : ℤ) (hpell : x ^ 2 - Q.disc * y ^ 2 = 1) (M : SL2Z) (k : ℤ) :
    let U := Q.pellAutomorph x y hpell
    let N := (U.zpow k).mul M
    2 * (Q.a : ℝ) * (N.r : ℝ) + ((Q.b : ℝ) + √(D₀ : ℝ)) * (N.s : ℝ) =
      ((x : ℝ) + (y : ℝ) * √(D₀ : ℝ)) ^ k *
        (2 * (Q.a : ℝ) * (M.r : ℝ) + ((Q.b : ℝ) + √(D₀ : ℝ)) * (M.s : ℝ)) := by
  have hsq : √(D₀ : ℝ) ^ 2 = (D₀ : ℝ) := Real.sq_sqrt (by exact_mod_cast hD_pos.le)
  have hunit : ((x : ℝ) + (y : ℝ) * √(D₀ : ℝ)) * ((x : ℝ) - (y : ℝ) * √(D₀ : ℝ)) = 1 := by
    have hp : (x : ℝ) ^ 2 - (D₀ : ℝ) * (y : ℝ) ^ 2 = 1 := by
      rw [hD] at hpell; exact_mod_cast hpell
    linear_combination hp - (y : ℝ) ^ 2 * hsq
  have hinv_eq : ((x : ℝ) + (y : ℝ) * √(D₀ : ℝ))⁻¹ = (x : ℝ) - (y : ℝ) * √(D₀ : ℝ) := by
    have hne : (x : ℝ) + (y : ℝ) * √(D₀ : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hunit; norm_num at hunit
    exact eq_inv_of_mul_eq_one_right hunit |>.symm
  cases k with
  | ofNat n =>
    change 2 * (Q.a : ℝ) * (((Q.pellAutomorph x y hpell).npow n).mul M).r +
        ((Q.b : ℝ) + √(D₀ : ℝ)) * (((Q.pellAutomorph x y hpell).npow n).mul M).s =
      ((x : ℝ) + (y : ℝ) * √(D₀ : ℝ)) ^ (n : ℤ) *
        (2 * (Q.a : ℝ) * (M.r : ℝ) + ((Q.b : ℝ) + √(D₀ : ℝ)) * (M.s : ℝ))
    rw [zpow_natCast]
    induction n with
    | zero =>
      simp only [SL2Z.npow, SL2Z.mul, SL2Z.one, pow_zero, one_mul]
      push_cast; ring
    | succ n ih =>
      simp only [SL2Z.npow]
      have hassoc : (((Q.pellAutomorph x y hpell).mul ((Q.pellAutomorph x y hpell).npow n)).mul M) =
          (Q.pellAutomorph x y hpell).mul (((Q.pellAutomorph x y hpell).npow n).mul M) := by
        apply SL2Z.ext_iff_fields <;> dsimp [SL2Z.mul] <;> ring
      rw [hassoc]
      set N := ((Q.pellAutomorph x y hpell).npow n).mul M
      have hstep := pellAutomorph_eigen_pos Q hD hD_pos x y hpell N.r N.s
      dsimp only [SL2Z.mul]
      rw [hstep, ih, pow_succ']
      ring
  | negSucc n =>
    simp only [SL2Z.zpow, zpow_negSucc, ← inv_pow, hinv_eq]
    induction (n + 1) with
    | zero =>
      simp only [SL2Z.npow, SL2Z.mul, SL2Z.one, pow_zero, one_mul]
      push_cast; ring
    | succ m ih =>
      simp only [SL2Z.npow]
      have hassoc : (((Q.pellAutomorph x y hpell).inv.mul
            ((Q.pellAutomorph x y hpell).inv.npow m)).mul M) =
          (Q.pellAutomorph x y hpell).inv.mul
            (((Q.pellAutomorph x y hpell).inv.npow m).mul M) := by
        apply SL2Z.ext_iff_fields <;> dsimp [SL2Z.mul] <;> ring
      rw [hassoc]
      set N := ((Q.pellAutomorph x y hpell).inv.npow m).mul M
      have hstep := pellAutomorph_inv_eigen_pos Q hD hD_pos x y hpell N.r N.s
      dsimp only [SL2Z.mul]
      rw [hstep, ih, pow_succ']
      ring

/-- Main bounded-box parameterization theorem: for any non-square discriminant `D₀`, there exists
`C ≥ 1` (depending only on `D₀`) such that every binary quadratic form `Q` of discriminant `D₀`
with `Q.a > 0` admits `Q₀ ∈ reducedForms D₀` and `M ∈ SL₂(ℤ)` with `Q₀.act M = Q`, `0 ≤ M.s`,
and `|M.r|, |M.s| ≤ C √(Q.a)`. -/
theorem exists_bounded_representation {D₀ : ℤ} (hnsq : ∀ d : ℤ, d ^ 2 ≠ D₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Q : BinQuad, Q.disc = D₀ → 0 < Q.a →
      ∃ Q₀ ∈ reducedForms D₀, ∃ M : SL2Z,
        Q₀.act M = Q ∧ 0 ≤ M.s ∧
        (|(M.r : ℝ)| ≤ C * √(Q.a : ℝ)) ∧ (|(M.s : ℝ)| ≤ C * √(Q.a : ℝ)) := by
  by_cases hD_neg : D₀ < 0
  · refine ⟨4 * (|D₀| : ℝ) ^ 2 + 1, by nlinarith [sq_nonneg (|D₀| : ℝ)], ?_⟩
    intro Q hQ hQa
    obtain ⟨Q₀, hQ₀_mem, M₀, hM₀⟩ := exists_reduced_equiv hnsq Q hQ
    obtain ⟨hQ₀_disc, hQ₀_a0, hQ₀_a_le, hQ₀_b_le, _⟩ := mem_reducedForms_iff.mp hQ₀_mem
    let M : SL2Z := if 0 ≤ M₀.s then M₀ else M₀.neg
    have hM_act : Q₀.act M = Q := by
      dsimp only [M]; split_ifs
      · exact hM₀
      · rw [Q₀.act_neg]; exact hM₀
    have hMs : 0 ≤ M.s := by
      dsimp only [M]; split_ifs with h
      · exact h
      · dsimp [SL2Z.neg]; omega
    have hQa_eq : Q₀.eval M.r M.s = Q.a := by rw [← Q₀.act_a M, hM_act]
    have hiden : 4 * Q₀.a * Q.a = (2 * Q₀.a * M.r + Q₀.b * M.s) ^ 2 + (-D₀) * M.s ^ 2 := by
      rw [← hQa_eq, ← hQ₀_disc]
      unfold eval disc; ring
    have hQ₀_a_pos : 0 < Q₀.a := by
      have hnn : 0 ≤ (2 * Q₀.a * M.r + Q₀.b * M.s) ^ 2 + (-D₀) * M.s ^ 2 := by
        nlinarith [sq_nonneg (2 * Q₀.a * M.r + Q₀.b * M.s), sq_nonneg M.s]
      have h4 : 0 ≤ 4 * Q₀.a * Q.a := by linarith
      by_contra hle
      have hneg : Q₀.a < 0 := lt_of_le_of_ne (not_lt.mp hle) hQ₀_a0
      nlinarith
    have hQa_posR : (0 : ℝ) < (Q.a : ℝ) := by exact_mod_cast hQa
    have hD_absR : (1 : ℝ) ≤ (|D₀| : ℝ) := by
      have h1 : 1 ≤ |D₀| := by rw [abs_of_neg hD_neg]; omega
      exact_mod_cast h1
    have ha_leR : (Q₀.a : ℝ) ≤ (|D₀| : ℝ) := by
      have : Q₀.a ≤ |D₀| := (abs_of_pos hQ₀_a_pos) ▸ hQ₀_a_le
      exact_mod_cast this
    have hb_leR : |(Q₀.b : ℝ)| ≤ (|D₀| : ℝ) := by exact_mod_cast hQ₀_b_le
    have hidenR : 4 * (Q₀.a : ℝ) * (Q.a : ℝ) =
        (2 * (Q₀.a : ℝ) * (M.r : ℝ) + (Q₀.b : ℝ) * (M.s : ℝ)) ^ 2 +
          (|D₀| : ℝ) * (M.s : ℝ) ^ 2 := by
      have habs : (-D₀ : ℤ) = |D₀| := (abs_of_neg hD_neg).symm
      rw [habs] at hiden
      exact_mod_cast hiden
    have hs_sq : (M.s : ℝ) ^ 2 ≤ 4 * (|D₀| : ℝ) * (Q.a : ℝ) := by
      have h1 : (|D₀| : ℝ) * (M.s : ℝ) ^ 2 ≤ 4 * (Q₀.a : ℝ) * (Q.a : ℝ) := by
        nlinarith [sq_nonneg (2 * (Q₀.a : ℝ) * (M.r : ℝ) + (Q₀.b : ℝ) * (M.s : ℝ))]
      nlinarith [sq_nonneg (M.s : ℝ)]
    have hs_le : |(M.s : ℝ)| ≤ 2 * (|D₀| : ℝ) * √(Q.a : ℝ) := by
      have hsq : |(M.s : ℝ)| ^ 2 ≤ (2 * (|D₀| : ℝ) * √(Q.a : ℝ)) ^ 2 := by
        rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hQa_posR.le]
        nlinarith
      exact le_of_sq_le_sq hsq (by positivity)
    have hlin_le : |2 * (Q₀.a : ℝ) * (M.r : ℝ) + (Q₀.b : ℝ) * (M.s : ℝ)| ≤
        2 * (|D₀| : ℝ) * √(Q.a : ℝ) := by
      have hsq : |2 * (Q₀.a : ℝ) * (M.r : ℝ) + (Q₀.b : ℝ) * (M.s : ℝ)| ^ 2 ≤
          (2 * (|D₀| : ℝ) * √(Q.a : ℝ)) ^ 2 := by
        rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hQa_posR.le]
        nlinarith [sq_nonneg (M.s : ℝ)]
      exact le_of_sq_le_sq hsq (by positivity)
    have hr_le : |(M.r : ℝ)| ≤ (4 * (|D₀| : ℝ) ^ 2 + 1) * √(Q.a : ℝ) := by
      have h2a_ge : (2 : ℝ) ≤ 2 * (Q₀.a : ℝ) := by
        have : (1 : ℝ) ≤ (Q₀.a : ℝ) := by exact_mod_cast hQ₀_a_pos
        linarith
      have htri : |2 * (Q₀.a : ℝ) * (M.r : ℝ)| ≤
          |2 * (Q₀.a : ℝ) * (M.r : ℝ) + (Q₀.b : ℝ) * (M.s : ℝ)| + |(Q₀.b : ℝ) * (M.s : ℝ)| := by
        have h := abs_sub (2 * (Q₀.a : ℝ) * (M.r : ℝ) + (Q₀.b : ℝ) * (M.s : ℝ))
          ((Q₀.b : ℝ) * (M.s : ℝ))
        simpa [add_sub_cancel_right] using h
      have hlhs_eq : |2 * (Q₀.a : ℝ) * (M.r : ℝ)| = 2 * (Q₀.a : ℝ) * |(M.r : ℝ)| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by exact_mod_cast hQ₀_a_pos : (0 : ℝ) < (Q₀.a : ℝ))]
      rw [hlhs_eq, abs_mul] at htri
      have hbm : |(Q₀.b : ℝ)| * |(M.s : ℝ)| ≤ 2 * (|D₀| : ℝ) ^ 2 * √(Q.a : ℝ) := by
        calc |(Q₀.b : ℝ)| * |(M.s : ℝ)|
            ≤ (|D₀| : ℝ) * (2 * (|D₀| : ℝ) * √(Q.a : ℝ)) :=
              mul_le_mul hb_leR hs_le (abs_nonneg _) (by positivity)
          _ = 2 * (|D₀| : ℝ) ^ 2 * √(Q.a : ℝ) := by ring
      have h2r : 2 * |(M.r : ℝ)| ≤ 2 * (Q₀.a : ℝ) * |(M.r : ℝ)| :=
        mul_le_mul_of_nonneg_right h2a_ge (abs_nonneg _)
      have hD_le_sq : (|D₀| : ℝ) ≤ (|D₀| : ℝ) ^ 2 := by nlinarith
      have hsq_nn : 0 ≤ √(Q.a : ℝ) := Real.sqrt_nonneg _
      have h2D : 2 * (|D₀| : ℝ) * √(Q.a : ℝ) ≤ 2 * (|D₀| : ℝ) ^ 2 * √(Q.a : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hsq_nn
      have hpos : 0 ≤ (|D₀| : ℝ) ^ 2 * √(Q.a : ℝ) := by positivity
      rw [add_mul, one_mul]
      linarith
    refine ⟨Q₀, hQ₀_mem, M, hM_act, hMs, hr_le, ?_⟩
    have hD_le_sq : (|D₀| : ℝ) ≤ (|D₀| : ℝ) ^ 2 := by nlinarith
    have hsq_nn : 0 ≤ √(Q.a : ℝ) := Real.sqrt_nonneg _
    have h2 : 2 * (|D₀| : ℝ) * √(Q.a : ℝ) ≤ (4 * (|D₀| : ℝ) ^ 2 + 1) * √(Q.a : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hsq_nn
    linarith
  · have hD_ne : D₀ ≠ 0 := fun h0 => hnsq 0 (by simp [h0])
    have hD_pos : 0 < D₀ := lt_of_le_of_ne (not_lt.mp hD_neg) hD_ne.symm
    have hD_not_sq : ¬IsSquare D₀ := by
      rintro ⟨d, hd⟩
      exact hnsq d (by rw [sq, hd])
    obtain ⟨x₀, y₀, hpell₀, hy₀⟩ := Pell.exists_of_not_isSquare hD_pos hD_not_sq
    let x : ℤ := |x₀|
    let y : ℤ := |y₀|
    have hpell : x ^ 2 - D₀ * y ^ 2 = 1 := by
      dsimp only [x, y]; rw [sq_abs, sq_abs]; exact hpell₀
    have hy_pos : 1 ≤ y := by
      have : 0 < |y₀| := abs_pos.mpr hy₀
      exact Int.add_one_le_iff.mpr this
    have hx_ge : 1 ≤ x := by
      have : 1 ≤ x ^ 2 := by nlinarith
      nlinarith [abs_nonneg x₀]
    let ε : ℝ := (x : ℝ) + (y : ℝ) * √(D₀ : ℝ)
    have hsqrtD_pos : 0 < √(D₀ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD_pos)
    have hsqrtD_ge : 1 ≤ √(D₀ : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by exact_mod_cast hD_pos.le)]
      have : (1 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD_pos
      linarith
    have hε_gt_one : 1 < ε := by
      dsimp only [ε]
      have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_ge
      have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_pos
      nlinarith
    have hε_pos : 0 < ε := by linarith
    have hD_absR : (1 : ℝ) ≤ (|D₀| : ℝ) := by
      have h1 : 1 ≤ |D₀| := by rw [abs_of_pos hD_pos]; omega
      exact_mod_cast h1
    refine ⟨4 * ε * (|D₀| : ℝ) ^ 2 + 1, by nlinarith [sq_nonneg (|D₀| : ℝ)], ?_⟩
    intro Q hQ hQa
    obtain ⟨Q₀, hQ₀_mem, M₀, hM₀⟩ := exists_reduced_equiv hnsq Q hQ
    obtain ⟨hQ₀_disc, hQ₀_a0, hQ₀_a_le, hQ₀_b_le, _⟩ := mem_reducedForms_iff.mp hQ₀_mem
    have hpellQ : x ^ 2 - Q₀.disc * y ^ 2 = 1 := by rw [hQ₀_disc]; exact hpell
    let U := Q₀.pellAutomorph x y hpellQ
    have hU_fix : Q₀.act U = Q₀ := Q₀.act_pellAutomorph x y hpellQ
    let L₀ : ℝ := 2 * (Q₀.a : ℝ) * (M₀.r : ℝ) + ((Q₀.b : ℝ) + √(D₀ : ℝ)) * (M₀.s : ℝ)
    let R₀ : ℝ := 2 * (Q₀.a : ℝ) * (M₀.r : ℝ) + ((Q₀.b : ℝ) - √(D₀ : ℝ)) * (M₀.s : ℝ)
    have hQa_eq₀ : Q₀.eval M₀.r M₀.s = Q.a := by rw [← Q₀.act_a M₀, hM₀]
    have hprod₀ : L₀ * R₀ = 4 * (Q₀.a : ℝ) * (Q.a : ℝ) := by
      dsimp only [L₀, R₀]
      have hsq : √(D₀ : ℝ) ^ 2 = (D₀ : ℝ) := Real.sq_sqrt (by exact_mod_cast hD_pos.le)
      have hD_eq : (Q₀.b : ℝ) ^ 2 - 4 * (Q₀.a : ℝ) * (Q₀.c : ℝ) = (D₀ : ℝ) := by
        unfold disc at hQ₀_disc; exact_mod_cast hQ₀_disc
      have hev : (Q₀.a : ℝ) * (M₀.r : ℝ) ^ 2 + (Q₀.b : ℝ) * (M₀.r : ℝ) * (M₀.s : ℝ) +
          (Q₀.c : ℝ) * (M₀.s : ℝ) ^ 2 = (Q.a : ℝ) := by
        unfold eval at hQa_eq₀; exact_mod_cast hQa_eq₀
      linear_combination 4 * (Q₀.a : ℝ) * hev + (M₀.s : ℝ) ^ 2 * (hD_eq - hsq)
    have hQa_posR : (0 : ℝ) < (Q.a : ℝ) := by exact_mod_cast hQa
    have hQ₀_a_neR : (Q₀.a : ℝ) ≠ 0 := by exact_mod_cast hQ₀_a0
    have hL₀_ne : L₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hprod₀
      have h4 : 4 * (Q₀.a : ℝ) * (Q.a : ℝ) ≠ 0 := by positivity
      exact h4 hprod₀.symm
    let B : ℝ := √(4 * |(Q₀.a : ℝ)| * (Q.a : ℝ))
    have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
    have hlogε_pos : 0 < Real.log ε := Real.log_pos hε_gt_one
    let k : ℤ := -⌊Real.log (|L₀| / B) / Real.log ε⌋
    let M₁ := (U.zpow k).mul M₀
    have hM₁_act : Q₀.act M₁ = Q := by
      dsimp only [M₁]
      rw [← Q₀.act_mul, act_zpow_fixed hU_fix k, hM₀]
    let M : SL2Z := if 0 ≤ M₁.s then M₁ else M₁.neg
    have hM_act : Q₀.act M = Q := by
      dsimp only [M]; split_ifs
      · exact hM₁_act
      · rw [Q₀.act_neg]; exact hM₁_act
    have hMs : 0 ≤ M.s := by
      dsimp only [M]; split_ifs with h
      · exact h
      · dsimp [SL2Z.neg]; omega
    let L₁ : ℝ := 2 * (Q₀.a : ℝ) * (M₁.r : ℝ) + ((Q₀.b : ℝ) + √(D₀ : ℝ)) * (M₁.s : ℝ)
    have hL₁_eq : L₁ = ε ^ k * L₀ :=
      pellAutomorph_zpow_eigen_pos Q₀ hQ₀_disc hD_pos x y hpellQ M₀ k
    have hL₁_abs : |L₁| = ε ^ k * |L₀| := by
      rw [hL₁_eq, abs_mul, abs_of_pos (zpow_pos hε_pos k)]
    have hL₁_bounds : B ≤ |L₁| ∧ |L₁| ≤ ε * B := by
      set t : ℝ := Real.log (|L₀| / B) / Real.log ε
      have hfl1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
      have hfl2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
      have hlog_eq : Real.log (|L₁| / B) = (t - (⌊t⌋ : ℝ)) * Real.log ε := by
        rw [hL₁_abs, mul_div_assoc, Real.log_mul (zpow_pos hε_pos k).ne'
          (div_pos (abs_pos.mpr hL₀_ne) hB_pos).ne', Real.log_zpow]
        dsimp only [k, t]
        push_cast
        have hne := hlogε_pos.ne'
        field_simp
        ring
      have hge0 : 0 ≤ Real.log (|L₁| / B) := by
        rw [hlog_eq]
        exact mul_nonneg (by linarith) hlogε_pos.le
      have hleε : Real.log (|L₁| / B) ≤ Real.log ε := by
        rw [hlog_eq]
        nlinarith
      have hdiv_pos : 0 < |L₁| / B := by
        rw [hL₁_abs]; exact div_pos (mul_pos (zpow_pos hε_pos k) (abs_pos.mpr hL₀_ne)) hB_pos
      constructor
      · have h1 : (1 : ℝ) ≤ |L₁| / B := by
          rw [← Real.log_le_log_iff zero_lt_one hdiv_pos, Real.log_one]
          exact hge0
        have h2 := (le_div_iff₀ hB_pos).mp h1
        linarith
      · have h2 : |L₁| / B ≤ ε := by
          rw [← Real.log_le_log_iff hdiv_pos hε_pos]
          exact hleε
        exact (div_le_iff₀ hB_pos).mp h2
    let Lp : ℝ := 2 * (Q₀.a : ℝ) * (M.r : ℝ) + ((Q₀.b : ℝ) + √(D₀ : ℝ)) * (M.s : ℝ)
    let Lm : ℝ := 2 * (Q₀.a : ℝ) * (M.r : ℝ) + ((Q₀.b : ℝ) - √(D₀ : ℝ)) * (M.s : ℝ)
    have hLp_abs : |Lp| = |L₁| := by
      dsimp only [Lp, L₁, M]
      split_ifs
      · rfl
      · dsimp only [SL2Z.neg]
        push_cast
        have : 2 * (Q₀.a : ℝ) * -(M₁.r : ℝ) + ((Q₀.b : ℝ) + √(D₀ : ℝ)) * -(M₁.s : ℝ) =
            -(2 * (Q₀.a : ℝ) * (M₁.r : ℝ) + ((Q₀.b : ℝ) + √(D₀ : ℝ)) * (M₁.s : ℝ)) := by ring
        rw [this, abs_neg]
    have hQa_eq : Q₀.eval M.r M.s = Q.a := by rw [← Q₀.act_a M, hM_act]
    have hprod : Lp * Lm = 4 * (Q₀.a : ℝ) * (Q.a : ℝ) := by
      dsimp only [Lp, Lm]
      have hsq : √(D₀ : ℝ) ^ 2 = (D₀ : ℝ) := Real.sq_sqrt (by exact_mod_cast hD_pos.le)
      have hD_eq : (Q₀.b : ℝ) ^ 2 - 4 * (Q₀.a : ℝ) * (Q₀.c : ℝ) = (D₀ : ℝ) := by
        unfold disc at hQ₀_disc; exact_mod_cast hQ₀_disc
      have hev : (Q₀.a : ℝ) * (M.r : ℝ) ^ 2 + (Q₀.b : ℝ) * (M.r : ℝ) * (M.s : ℝ) +
          (Q₀.c : ℝ) * (M.s : ℝ) ^ 2 = (Q.a : ℝ) := by
        unfold eval at hQa_eq; exact_mod_cast hQa_eq
      linear_combination 4 * (Q₀.a : ℝ) * hev + (M.s : ℝ) ^ 2 * (hD_eq - hsq)
    have hB_sq : B ^ 2 = 4 * |(Q₀.a : ℝ)| * (Q.a : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hLm_le : |Lm| ≤ B := by
      have habs_prod : |Lp| * |Lm| = B ^ 2 := by
        rw [← abs_mul, hprod, hB_sq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos hQa_posR]
      have hLp_ge : B ≤ |Lp| := by rw [hLp_abs]; exact hL₁_bounds.1
      have hmul : B * |Lm| ≤ |Lp| * |Lm| := mul_le_mul_of_nonneg_right hLp_ge (abs_nonneg _)
      rw [habs_prod, sq] at hmul
      exact le_of_mul_le_mul_left hmul hB_pos
    have hLp_le : |Lp| ≤ ε * B := by rw [hLp_abs]; exact hL₁_bounds.2
    have ha_leR : |(Q₀.a : ℝ)| ≤ (|D₀| : ℝ) := by exact_mod_cast hQ₀_a_le
    have ha_geR : (1 : ℝ) ≤ |(Q₀.a : ℝ)| := by
      have h1 : 1 ≤ |Q₀.a| := Int.add_one_le_iff.mpr (abs_pos.mpr hQ₀_a0)
      exact_mod_cast h1
    have hb_leR : |(Q₀.b : ℝ)| ≤ (|D₀| : ℝ) := by exact_mod_cast hQ₀_b_le
    have hD_le_sq : (|D₀| : ℝ) ≤ (|D₀| : ℝ) ^ 2 := by
      calc (|D₀| : ℝ) = (|D₀| : ℝ) * 1 := (mul_one _).symm
        _ ≤ (|D₀| : ℝ) * (|D₀| : ℝ) := mul_le_mul_of_nonneg_left hD_absR (by linarith)
        _ = (|D₀| : ℝ) ^ 2 := (sq _).symm
    have hB_le : B ≤ 2 * (|D₀| : ℝ) * √(Q.a : ℝ) := by
      have hsq : B ^ 2 ≤ (2 * (|D₀| : ℝ) * √(Q.a : ℝ)) ^ 2 := by
        rw [hB_sq, mul_pow, mul_pow, Real.sq_sqrt hQa_posR.le]
        have ha_sq : |(Q₀.a : ℝ)| ≤ (|D₀| : ℝ) ^ 2 := ha_leR.trans hD_le_sq
        have h4 : 4 * |(Q₀.a : ℝ)| ≤ 2 ^ 2 * (|D₀| : ℝ) ^ 2 := by linarith
        exact mul_le_mul_of_nonneg_right h4 hQa_posR.le
      exact le_of_sq_le_sq hsq (by positivity)
    have hB_le_ε : B ≤ ε * B := by
      calc B = 1 * B := (one_mul _).symm
        _ ≤ ε * B := mul_le_mul_of_nonneg_right hε_gt_one.le hB_pos.le
    have hs_rel : 2 * √(D₀ : ℝ) * (M.s : ℝ) = Lp - Lm := by dsimp only [Lp, Lm]; ring
    have hs_le : |(M.s : ℝ)| ≤ 2 * ε * (|D₀| : ℝ) * √(Q.a : ℝ) := by
      have h1 : 2 * √(D₀ : ℝ) * |(M.s : ℝ)| ≤ |Lp| + |Lm| := by
        have := abs_sub Lp Lm
        rw [← hs_rel, abs_mul, abs_of_pos (by positivity : 0 < 2 * √(D₀ : ℝ))] at this
        exact this
      have h2 : |Lp| + |Lm| ≤ 2 * ε * B := by linarith
      have h3 : 2 * |(M.s : ℝ)| ≤ 2 * √(D₀ : ℝ) * |(M.s : ℝ)| := by
        have := mul_le_mul_of_nonneg_right hsqrtD_ge (abs_nonneg (M.s : ℝ))
        linarith
      have h4 : 2 * ε * B ≤ 2 * ε * (2 * (|D₀| : ℝ) * √(Q.a : ℝ)) :=
        mul_le_mul_of_nonneg_left hB_le (by positivity)
      linarith
    have hr_rel : 4 * (Q₀.a : ℝ) * (M.r : ℝ) + 2 * (Q₀.b : ℝ) * (M.s : ℝ) = Lp + Lm := by
      dsimp only [Lp, Lm]; ring
    have hr_le : |(M.r : ℝ)| ≤ (4 * ε * (|D₀| : ℝ) ^ 2 + 1) * √(Q.a : ℝ) := by
      have h1 : 4 * |(Q₀.a : ℝ)| * |(M.r : ℝ)| ≤ |Lp| + |Lm| + 2 * |(Q₀.b : ℝ)| * |(M.s : ℝ)| := by
        have hsub : 4 * (Q₀.a : ℝ) * (M.r : ℝ) = (Lp + Lm) - 2 * (Q₀.b : ℝ) * (M.s : ℝ) := by
          linarith
        have habs : |4 * (Q₀.a : ℝ) * (M.r : ℝ)| ≤ |Lp + Lm| + |2 * (Q₀.b : ℝ) * (M.s : ℝ)| := by
          rw [hsub]; exact abs_sub _ _
        have habs2 : |Lp + Lm| ≤ |Lp| + |Lm| := abs_add_le Lp Lm
        have hlhs : |4 * (Q₀.a : ℝ) * (M.r : ℝ)| = 4 * |(Q₀.a : ℝ)| * |(M.r : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have hrhs : |2 * (Q₀.b : ℝ) * (M.s : ℝ)| = 2 * |(Q₀.b : ℝ)| * |(M.s : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have h2 : |Lp| + |Lm| ≤ 4 * ε * (|D₀| : ℝ) * √(Q.a : ℝ) := by
        have hεB : 2 * ε * B ≤ 2 * ε * (2 * (|D₀| : ℝ) * √(Q.a : ℝ)) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
        linarith
      have h3 : 2 * |(Q₀.b : ℝ)| * |(M.s : ℝ)| ≤ 4 * ε * (|D₀| : ℝ) ^ 2 * √(Q.a : ℝ) := by
        calc 2 * |(Q₀.b : ℝ)| * |(M.s : ℝ)|
            ≤ 2 * (|D₀| : ℝ) * (2 * ε * (|D₀| : ℝ) * √(Q.a : ℝ)) := by
              have hba := mul_le_mul_of_nonneg_left hb_leR (by norm_num : (0 : ℝ) ≤ 2)
              exact mul_le_mul hba hs_le (abs_nonneg _) (by positivity)
          _ = 4 * ε * (|D₀| : ℝ) ^ 2 * √(Q.a : ℝ) := by ring
      have h4 : 4 * |(M.r : ℝ)| ≤ 4 * |(Q₀.a : ℝ)| * |(M.r : ℝ)| := by
        have := mul_le_mul_of_nonneg_right ha_geR (abs_nonneg (M.r : ℝ))
        linarith
      have h2' : 4 * ε * (|D₀| : ℝ) * √(Q.a : ℝ) ≤ 4 * ε * (|D₀| : ℝ) ^ 2 * √(Q.a : ℝ) := by
        have := mul_le_mul_of_nonneg_left hD_le_sq (by positivity : (0 : ℝ) ≤ 4 * ε)
        exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      have hsq_nn : 0 ≤ √(Q.a : ℝ) := Real.sqrt_nonneg _
      have hpos : 0 ≤ ε * (|D₀| : ℝ) ^ 2 * √(Q.a : ℝ) := by positivity
      rw [add_mul, one_mul]
      linarith
    refine ⟨Q₀, hQ₀_mem, M, hM_act, hMs, hr_le, ?_⟩
    have hcoeff : 2 * ε * (|D₀| : ℝ) ≤ 4 * ε * (|D₀| : ℝ) ^ 2 + 1 := by
      have h1 : 2 * ε * (|D₀| : ℝ) ≤ 2 * ε * (|D₀| : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hD_le_sq (by positivity)
      have h2 : 0 ≤ 2 * ε * (|D₀| : ℝ) ^ 2 := by positivity
      linarith
    exact hs_le.trans (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))

end BinQuad

end Iwaniec1978
