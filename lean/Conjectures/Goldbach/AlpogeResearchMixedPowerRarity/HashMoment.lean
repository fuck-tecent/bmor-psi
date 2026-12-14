import Mathlib
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.HashPrune

/- HashMomentGram -/
section

/-! The orthogonal projection from a rational evaluation matrix. We record
the identities needed for the sampling argument after casting to the reals. -/

open Matrix Finset

namespace MixPow.Hash.Moment
noncomputable section

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]

def proj (V : Matrix ι σ ℚ) : Matrix σ σ ℚ :=
  Vᵀ * (V * Vᵀ)⁻¹ * V

def P (V : Matrix ι σ ℚ) (i j : σ) : ℝ := proj V i j

theorem symm (V : Matrix ι σ ℚ) (i j : σ) : P V i j = P V j i := by
  have h : (proj V)ᵀ = proj V := by
    unfold proj
    rw [transpose_mul, transpose_mul, transpose_nonsing_inv, transpose_mul,
      transpose_transpose, Matrix.mul_assoc]
  exact congrArg (fun T : Matrix σ σ ℚ => (T j i : ℝ)) h

variable (V : Matrix ι σ ℚ) (h : (V * Vᵀ).det ≠ 0)
include h

private theorem proj_cols : proj V * Vᵀ = Vᵀ := by
  rw [proj, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.mul_one]

private theorem proj_idem : proj V * proj V = proj V := by
  conv_lhs => rhs; unfold proj
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_cols V h]
  rfl

theorem row (i : σ) : ∑ j, P V i j ^ 2 = P V i i := by
  have h₁ : (proj V * proj V) i i = proj V i i := by rw [proj_idem V h]
  rw [Matrix.mul_apply] at h₁
  calc
    _ = ∑ j, P V i j * P V j i := by
      exact sum_congr rfl fun j _ => by rw [symm V j i, sq]
    _ = _ := by
      unfold P
      exact_mod_cast h₁

theorem diag_sum : ∑ i, P V i i = (Fintype.card ι:ℝ) := by
  have h₁ : (proj V).trace = (Fintype.card ι:ℚ) := by
    rw [proj, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      Matrix.trace_one]
  change (∑ i, (proj V i i:ℝ)) = _
  rw [← Rat.cast_sum]
  change ((proj V).trace : ℝ) = _
  rw [h₁, Rat.cast_natCast]

theorem fixed (c : ι → ℚ) (i : σ) :
    ∑ j, P V i j * ((Vᵀ *ᵥ c) j : ℝ) = ((Vᵀ *ᵥ c) i : ℝ) := by
  have h₁ : (proj V *ᵥ (Vᵀ *ᵥ c)) i = (Vᵀ *ᵥ c) i := by
    rw [Matrix.mulVec_mulVec, proj_cols V h]
  change (∑ j, proj V i j * (Vᵀ *ᵥ c) j) = _ at h₁
  unfold P
  exact_mod_cast h₁

theorem faithful (c : ι → ℚ) (hc : ∀ i, ((Vᵀ *ᵥ c) i : ℝ) = 0) : c = 0 := by
  have he : Vᵀ *ᵥ c = 0 := funext fun i => Rat.cast_eq_zero.mp (hc i)
  have h₁ := congrArg (fun z => (V * Vᵀ)⁻¹ *ᵥ (V *ᵥ z)) he
  rw [Matrix.mulVec_mulVec c V, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec,
    Matrix.mulVec_zero, Matrix.mulVec_zero] at h₁
  exact h₁

end
end MixPow.Hash.Moment

end

/- HashMomentEstimate -/
section

/-! A second moment estimate for a diagonal random perturbation compressed
to the column space. Pairwise orthogonality suffices. -/

open Matrix Finset
open scoped BigOperators
namespace MixPow.Hash.Moment
noncomputable section

variable {ι σ Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype Ω]

def entry (V : Matrix ι σ ℚ) (s : σ → ℝ) (i j : σ) : ℝ :=
  ∑ k, s k * (P V i k * P V k j)

def energy (V : Matrix ι σ ℚ) (s : σ → ℝ) : ℝ :=
  ∑ i, ∑ j, entry V s i j ^ 2

theorem energy_nonneg (V : Matrix ι σ ℚ) (s : σ → ℝ) : 0 ≤ energy V s :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private theorem second [DecidableEq σ] (s : Ω → σ → ℝ) (b : ℝ)
    (hs : ∀ i j, (𝔼 a, s a i * s a j) = if i = j then b else 0) (c : σ → ℝ) :
    (𝔼 a, (∑ k, s a k * c k) ^ 2) = b * ∑ k, c k ^ 2 := by
  simp only [sq, sum_mul_sum, expect_sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hf (j : σ) :
      (𝔼 a, s a i * c i * (s a j * c j)) =
        (if i = j then b else 0) * (c i * c j) := by
    rw [← hs, expect_mul]
    exact expect_congr rfl fun _ _ => by ring
  simp only [hf]
  simp

theorem energy_mean [DecidableEq σ] (V : Matrix ι σ ℚ) (h : (V * Vᵀ).det ≠ 0)
    (s : Ω → σ → ℝ) (b : ℝ)
    (hs : ∀ i j, (𝔼 a, s a i * s a j) = if i = j then b else 0) :
    (𝔼 a, energy V (s a)) = b * ∑ k, P V k k ^ 2 := by
  have hs' (i j : σ) : (𝔼 a, entry V (s a) i j ^ 2) =
      b * ∑ k, (P V i k * P V k j) ^ 2 :=
    second s b hs (fun k => P V i k * P V k j)
  simp only [energy, expect_sum_comm, hs', ← mul_sum]
  congr 1
  calc
    _ = ∑ i, ∑ k, ∑ j, (P V i k * P V k j) ^ 2 :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k, ∑ i, ∑ j, (P V i k * P V k j) ^ 2 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun k _ => ?_
      simp only [mul_pow, ← mul_sum, row V h, ← sum_mul]
      rw [show (∑ i, P V i k ^ 2) = P V k k by
        simpa only [symm V k] using row V h k]
      ring

theorem mean_le [DecidableEq σ] (V : Matrix ι σ ℚ) (h : (V * Vᵀ).det ≠ 0)
    (s : Ω → σ → ℝ) (p θ : ℝ) (hp : 0 ≤ p) (_hθ : 0 ≤ θ)
    (hs : ∀ i j, (𝔼 a, s a i * s a j) = if i = j then p - 1 else 0)
    (hle : ∀ w, P V w w ≤ θ) :
    (𝔼 a, energy V (s a)) ≤ p * θ * (Fintype.card ι:ℝ) := by
  rw [energy_mean V h s _ hs, mul_assoc]
  refine mul_le_mul (sub_le_self _ zero_le_one) ?_ (sum_nonneg fun _ _ => sq_nonneg _) hp
  rw [← diag_sum V h, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h0 : 0 ≤ P V i i := (row V h i) ▸ sum_nonneg fun _ _ => sq_nonneg _
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hle i) h0

end
end MixPow.Hash.Moment

end

/- HashMomentKernel -/
section

/-! A nonzero vector negated by the compressed perturbation forces its
squared Frobenius norm to be at least one. -/

open Matrix Finset
namespace MixPow.Hash.Moment

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]

private theorem negated (V : Matrix ι σ ℚ) (s y : σ → ℝ)
    (hy : ∀ i, ∑ j, P V i j * y j = y i) (hs : ∀ i, s i * y i = - y i)
    (i : σ) : ∑ j, entry V s i j * y j = -y i := by
  unfold entry
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ k, P V i k * (s k * ∑ j, P V k j * y j) := by
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = -y i := by
      simp_rw [hy, hs, mul_neg, sum_neg_distrib, hy]

private theorem zero_of_small (V : Matrix ι σ ℚ) (s y : σ → ℝ)
    (hy : ∀ i, ∑ j, P V i j * y j = y i) (hs : ∀ i, s i * y i = - y i)
    (hsmall : energy V s < 1) : ∀ i, y i = 0 := by
  have hsum : ∑ i, y i ^ 2 ≤ energy V s * ∑ j, y j ^ 2 := by
    rw [energy, sum_mul]
    refine sum_le_sum fun i _ => ?_
    have hh := sum_mul_sq_le_sq_mul_sq univ (entry V s i) y
    rw [negated V s y hy hs i, neg_sq] at hh
    exact hh
  intro i
  by_contra h
  have hpos : 0 < ∑ j, y j ^ 2 :=
    (sq_pos_of_ne_zero h).trans_le (single_le_sum (f := fun j => y j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i))
  exact (not_lt_of_ge hsum) (mul_lt_of_lt_one_left hpos hsmall)

theorem kernel (V : Matrix ι σ ℚ) (h : (V * Vᵀ).det ≠ 0)
    (s : σ → ℝ) (hsmall : energy V s < 1)
    (c : ι → ℚ) (hc : ∀ i, s i ≠ -1 → (Vᵀ *ᵥ c) i = 0) : c = 0 := by
  refine faithful V h c (zero_of_small V s _ (fixed V h c) ?_ hsmall)
  intro i
  by_cases hs : s i = -1
  · rw [hs, neg_one_mul]
  · rw [hc i hs, Rat.cast_zero, mul_zero, neg_zero]

end MixPow.Hash.Moment

end

/- HashPair -/
section

/-! Pairwise-independent affine hashing mod a prime `p`. -/

namespace MixPow.Hash

noncomputable section

open scoped Classical BigOperators

abbrev Key (p : ℕ) := ZMod p × ZMod p × ZMod p

def hit {p : ℕ} [Fact p.Prime] (a : Key p) (z : ZMod p × ZMod p) : Prop :=
  a.1 + a.2.1 * z.1 + a.2.2 * z.2 = 0

def sign {p : ℕ} [Fact p.Prime] (a : Key p) (z : ZMod p × ZMod p) : ℝ :=
  if hit a z then (p : ℝ) - 1 else -1

theorem cov {p : ℕ} [Fact p.Prime] (z z' : ZMod p × ZMod p) :
    (𝔼 a : Key p, sign a z * sign a z') = if z = z' then (p : ℝ) - 1 else 0 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hcard : (Fintype.card (Key p) : ℝ) = (p : ℝ) ^ 3 := by
    simp only [Key, Fintype.card_prod, ZMod.card, Nat.cast_mul]
    ring
  have hsum_hit : ∀ w : ZMod p × ZMod p,
      (∑ a : Key p, if hit a w then (1 : ℝ) else 0) = (p : ℝ) ^ 2 := by
    intro w
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hinner : ∀ a1 : ZMod p,
        (∑ a0 : ZMod p, ∑ a2 : ZMod p, if hit (a0, a1, a2) w then (1 : ℝ) else 0) = (p : ℝ) := by
      intro a1
      rw [Finset.sum_comm]
      have h0 : ∀ a2 : ZMod p,
          (∑ a0 : ZMod p, if hit (a0, a1, a2) w then (1 : ℝ) else 0) = 1 := by
        intro a2
        have heq : ∀ a0 : ZMod p, hit (a0, a1, a2) w ↔ a0 = -(a1 * w.1 + a2 * w.2) := by
          intro a0
          simp only [hit, eq_neg_iff_add_eq_zero, add_assoc]
        simp_rw [heq]
        simp
      simp_rw [h0]
      simp [ZMod.card]
    simp_rw [hinner]
    simp [ZMod.card, sq]
  have hsum_both : z ≠ z' →
      (∑ a : Key p, if hit a z ∧ hit a z' then (1 : ℝ) else 0) = (p : ℝ) := by
    intro hne
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hstep0 : ∀ a1 a2 : ZMod p,
        (∑ a0 : ZMod p, if hit (a0, a1, a2) z ∧ hit (a0, a1, a2) z' then (1 : ℝ) else 0) =
          if a1 * (z.1 - z'.1) + a2 * (z.2 - z'.2) = 0 then (1 : ℝ) else 0 := by
      intro a1 a2
      have heq : ∀ a0 : ZMod p,
          (hit (a0, a1, a2) z ∧ hit (a0, a1, a2) z') ↔
            (a0 = -(a1 * z.1 + a2 * z.2) ∧ a1 * (z.1 - z'.1) + a2 * (z.2 - z'.2) = 0) := by
        intro a0
        constructor
        · rintro ⟨h1, h2⟩
          simp only [hit] at h1 h2
          constructor
          · linear_combination h1
          · linear_combination h1 - h2
        · rintro ⟨h1, h2⟩
          simp only [hit]
          constructor
          · linear_combination h1
          · linear_combination h1 - h2
      simp_rw [heq]
      by_cases hlin : a1 * (z.1 - z'.1) + a2 * (z.2 - z'.2) = 0
      · simp [hlin]
      · simp [hlin]
    have hswap :
        (∑ a1 : ZMod p, ∑ a0 : ZMod p, ∑ a2 : ZMod p,
          if hit (a0, a1, a2) z ∧ hit (a0, a1, a2) z' then (1 : ℝ) else 0) =
        ∑ a1 : ZMod p, ∑ a2 : ZMod p,
          if a1 * (z.1 - z'.1) + a2 * (z.2 - z'.2) = 0 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a2 _ => hstep0 a1 a2
    rw [hswap]
    have hcoord : z.1 ≠ z'.1 ∨ z.2 ≠ z'.2 := by
      by_cases h1 : z.1 = z'.1
      · exact Or.inr fun h2 => hne (Prod.ext h1 h2)
      · exact Or.inl h1
    rcases hcoord with h1 | h2
    · have hd1 : z.1 - z'.1 ≠ 0 := sub_ne_zero.mpr h1
      rw [Finset.sum_comm]
      have hinner : ∀ a2 : ZMod p,
          (∑ a1 : ZMod p,
            if a1 * (z.1 - z'.1) + a2 * (z.2 - z'.2) = 0 then (1 : ℝ) else 0) = 1 := by
        intro a2
        have heq : ∀ a1 : ZMod p,
            a1 * (z.1 - z'.1) + a2 * (z.2 - z'.2) = 0 ↔
              a1 = -(a2 * (z.2 - z'.2)) * (z.1 - z'.1)⁻¹ := by
          intro a1
          constructor
          · intro h
            have hmul : a1 * (z.1 - z'.1) = -(a2 * (z.2 - z'.2)) := by linear_combination h
            calc
              a1 = a1 * (z.1 - z'.1) * (z.1 - z'.1)⁻¹ := by rw [mul_inv_cancel_right₀ hd1]
              _ = -(a2 * (z.2 - z'.2)) * (z.1 - z'.1)⁻¹ := by rw [hmul]
          · intro h
            rw [h, mul_assoc, inv_mul_cancel₀ hd1, mul_one, neg_add_cancel]
        simp_rw [heq]
        simp
      simp_rw [hinner]
      simp [ZMod.card]
    · have hd2 : z.2 - z'.2 ≠ 0 := sub_ne_zero.mpr h2
      have hinner : ∀ a1 : ZMod p,
          (∑ a2 : ZMod p,
            if a1 * (z.1 - z'.1) + a2 * (z.2 - z'.2) = 0 then (1 : ℝ) else 0) = 1 := by
        intro a1
        have heq : ∀ a2 : ZMod p,
            a1 * (z.1 - z'.1) + a2 * (z.2 - z'.2) = 0 ↔
              a2 = -(a1 * (z.1 - z'.1)) * (z.2 - z'.2)⁻¹ := by
          intro a2
          constructor
          · intro h
            have hmul : a2 * (z.2 - z'.2) = -(a1 * (z.1 - z'.1)) := by linear_combination h
            calc
              a2 = a2 * (z.2 - z'.2) * (z.2 - z'.2)⁻¹ := by rw [mul_inv_cancel_right₀ hd2]
              _ = -(a1 * (z.1 - z'.1)) * (z.2 - z'.2)⁻¹ := by rw [hmul]
          · intro h
            rw [h, mul_assoc, inv_mul_cancel₀ hd2, mul_one, add_neg_cancel]
        simp_rw [heq]
        simp
      simp_rw [hinner]
      simp [ZMod.card]
  have hdecomp : ∀ a : Key p,
      sign a z * sign a z' =
        (p : ℝ) ^ 2 * (if hit a z ∧ hit a z' then (1 : ℝ) else 0)
          - (p : ℝ) * (if hit a z then (1 : ℝ) else 0)
          - (p : ℝ) * (if hit a z' then (1 : ℝ) else 0)
          + 1 := by
    intro a
    unfold sign
    by_cases h1 : hit a z <;> by_cases h2 : hit a z' <;> simp [h1, h2] <;> ring
  rw [Fintype.expect_eq_sum_div_card, hcard]
  simp_rw [hdecomp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum_hit z, hsum_hit z']
  have hsum1 : (∑ _a : Key p, (1 : ℝ)) = (p : ℝ) ^ 3 := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hcard
  rw [hsum1]
  by_cases hzz : z = z'
  · subst hzz
    simp only [and_self, ↓reduceIte]
    rw [hsum_hit z]
    field_simp [hp]
    ring
  · simp only [hzz, ↓reduceIte]
    rw [hsum_both hzz]
    field_simp [hp]
    ring

theorem first {p : ℕ} [Fact p.Prime] :
    (𝔼 a : Key p, if a.2.1 = 0 then (1 : ℝ) else 0) = 1 / (p : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hcard : (Fintype.card (Key p) : ℝ) = (p : ℝ) ^ 3 := by
    simp only [Key, Fintype.card_prod, ZMod.card, Nat.cast_mul]
    ring
  rw [Fintype.expect_eq_sum_div_card, hcard, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hsum :
      (∑ _a0 : ZMod p, ∑ a1 : ZMod p, ∑ _a2 : ZMod p,
        if a1 = 0 then (1 : ℝ) else 0) = (p : ℝ) ^ 2 := by
    simp [ZMod.card, sq]
  rw [hsum]
  field_simp [hp]

end
end MixPow.Hash

end

/- HashMoment -/
section

/-! Choose the affine function after the leverage bound is known.
The selected columns detect every rational linear functional, including
functionals subsequently chosen as a function of the affine coefficients. -/

open Matrix Finset
open scoped BigOperators
namespace MixPow.Hash

theorem exists_hash {ι α : Type} [Fintype ι] [DecidableEq ι]
    (T : Finset α) (v : α → ι → ℚ) (p : ℕ) [Fact p.Prime]
    (z : α → ZMod p × ZMod p) (hz : Set.InjOn z T)
    (θ : ℝ) (hθ : 0 ≤ θ) (hbudget : (p:ℝ)*θ*(Fintype.card ι:ℝ) + 1/p < 1)
    (hinv : (gram T v).det ≠ 0)
    (hle : ∀ w : ↥T, (((cols T v)ᵀ * (gram T v)⁻¹ * cols T v) w w : ℝ) ≤ θ) :
    ∃ a : ZMod p × ZMod p × ZMod p, a.2.1 ≠ 0 ∧
      ∀ c : ι → ℚ, (∀ w ∈ T, a.1 + a.2.1 * (z w).1 + a.2.2 * (z w).2 = 0 →
        (∑ i, c i * v w i) = 0) → c = 0 := by
  classical
  let V := cols T v
  let s : Key p → ↥T → ℝ := fun a w => sign a (z w)
  have hcov (i j : ↥T) : (𝔼 a, s a i * s a j) = if i = j then (p:ℝ) - 1 else 0 := by
    have hiff : z i = z j ↔ i = j :=
      ⟨fun h => Subtype.ext (hz i.property j.property h), fun h => by rw [h]⟩
    unfold s
    simp only [cov, hiff]
  have hmean : (𝔼 a : Key p, (Moment.energy V (s a) +
      (if a.2.1 = 0 then (1:ℝ) else 0))) ≤ (p:ℝ)*θ*Fintype.card ι + 1/p := by
    rw [expect_add_distrib, first]
    exact add_le_add (Moment.mean_le V hinv s p θ (Nat.cast_nonneg _) hθ hcov hle) le_rfl
  obtain ⟨a, _, ha⟩ := exists_le_of_expect_le univ_nonempty hmean
  have hall := ha.trans_lt hbudget
  have ha' : a.2.1 ≠ 0 := by
    intro hz'
    rw [ite_eq_left hz'] at hall
    linarith only [hall, Moment.energy_nonneg V (s a)]
  rw [ite_eq_right ha', add_zero] at hall
  refine ⟨a, ha', fun c hc => Moment.kernel V hinv (s a) hall c ?_⟩
  intro w hw
  have hh : hit a (z w) := by
    by_contra hn
    exact hw (ite_eq_right hn)
  change (∑ i, v w i * c i) = 0
  simpa only [mul_comm] using hc w w.property hh

end MixPow.Hash

end
