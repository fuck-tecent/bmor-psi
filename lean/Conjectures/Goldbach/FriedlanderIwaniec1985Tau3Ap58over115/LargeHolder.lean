import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.ReciprocalFourth

/-!
Hölder for one frequency in the third interval of the divisor problem.
The multiplicity of the inner frequency is at most gcd(t,q), also for
composite moduli, so there is no need to discard imprimitive frequencies.
-/

noncomputable section
open Finset

namespace Dwork.Tau.Recip

variable {q u U v V x y a : ℕ} [NeZero q]

def freq (a : ℕ) (t : ZMod q) (y : ℕ) : ZMod q :=
  (a : ZMod q) * t * (y : ZMod q)⁻¹

def block (u U v V a : ℕ) (t : ZMod q) : ℂ :=
  ∑ y ∈ units q v V, invK u U (freq a t y)

omit [NeZero q] in
private lemma cross_product {t : ZMod q} (ha : a.Coprime q)
    (hx : x.Coprime q) (hy : y.Coprime q) (he : freq a t x = freq a t y) :
    t * x = t * y := by
  calc
    _ = t * x * (a * (a : ZMod q)⁻¹) * (y * (y : ZMod q)⁻¹) := by
      rw [ZMod.coe_mul_inv_eq_one _ ha, ZMod.coe_mul_inv_eq_one _ hy, mul_one, mul_one]
    _ = freq a t y * (a : ZMod q)⁻¹ * x * y := by unfold freq; ring
    _ = freq a t x * (a : ZMod q)⁻¹ * x * y := by rw [he]
    _ = t * y * (a * (a : ZMod q)⁻¹) * (x * (x : ZMod q)⁻¹) := by unfold freq; ring
    _ = _ := by
      rw [ZMod.coe_mul_inv_eq_one _ ha, ZMod.coe_mul_inv_eq_one _ hx, mul_one, mul_one]

omit [NeZero q] in
private lemma freq_mod {t : ZMod q} (ha : a.Coprime q)
    (hx : x ∈ units q v V) (hy : y ∈ units q v V) (he : freq a t x = freq a t y) :
    (t.val.gcd q * (x - 1)) % q = (t.val.gcd q * (y - 1)) % q := by
  obtain ⟨⟨hx,_⟩,hcx⟩ := mem_units.mp hx
  obtain ⟨⟨hy,_⟩,hcy⟩ := mem_units.mp hy
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_sub (by omega : 1 ≤ y), Nat.cast_one,
    ← ZMod.mul_inv_eq_gcd t, mul_comm t, mul_assoc, mul_assoc, mul_sub t, mul_sub t,
    cross_product ha hcx hcy he]

lemma freq_card (hV : V ≤ q) (ha : a.Coprime q) (t k : ZMod q) :
    ((units q v V).filter (fun y => freq a t y = k)).card ≤ t.val.gcd q := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd := Nat.gcd_pos_of_pos_right t.val hq
  refine le_trans (card_le_card_of_injOn (fun y => t.val.gcd q * (y - 1) / q) ?_ ?_)
    (card_range (t.val.gcd q)).le
  · intro x hx
    obtain ⟨hx₁,hx₂⟩ := (mem_units.mp (mem_filter.mp hx).1).1
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr
      (Nat.mul_lt_mul_of_pos_left (by omega) hd))
  · intro x hx y hy he
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    dsimp only at he
    have hm := freq_mod ha hx hy (hx'.trans hy'.symm)
    have hh : t.val.gcd q * (x - 1) = t.val.gcd q * (y - 1) := calc
      _ = _ := (Nat.mod_add_div _ q).symm
      _ = _ := by rw [hm, he, Nat.mod_add_div]
    have hxy := Nat.mul_left_cancel hd hh
    have h₁ := (mem_units.mp hx).1.1
    have h₂ := (mem_units.mp hy).1.1
    omega

lemma sum_freq_le {g : ZMod q → ℝ} (hg : ∀ k, 0 ≤ g k)
    (hV : V ≤ q) (ha : a.Coprime q) (t : ZMod q) :
    (∑ y ∈ units q v V, g (freq a t y)) ≤ (t.val.gcd q : ℝ) * ∑ k, g k := by
  rw [← sum_fiberwise _ (freq a t), mul_sum]
  refine sum_le_sum fun k _ => ?_
  let T := (units q v V).filter (fun y => freq a t y = k)
  calc
    _ = ∑ _y ∈ T, g k := sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast freq_card hV ha t k) (hg k)

private lemma sum_sq {ι : Type} (I : Finset ι) (f : ι → ℝ) :
    (∑ y ∈ I, f y) ^ 2 ≤ (I.card : ℝ) * ∑ y ∈ I, f y ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) f

lemma holder_four {ι : Type} (I : Finset ι) (f : ι → ℂ) :
    ‖∑ y ∈ I, f y‖ ^ 4 ≤ (I.card : ℝ) ^ 3 * ∑ y ∈ I, ‖f y‖ ^ 4 := by
  have h₂ := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I f) 2).trans
    (sum_sq I (fun y => ‖f y‖))
  have h₄ := sum_sq I (fun y => ‖f y‖ ^ 2)
  simp_rw [← pow_mul, show 2 * 2 = 4 by decide] at h₄
  calc
    _ = (‖∑ y ∈ I, f y‖ ^ 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h₂ 2
    _ ≤ _ := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left h₄ (sq_nonneg _)).trans_eq (by ring)

theorem block_four (u U : ℕ) (hV : V ≤ q) (ha : a.Coprime q) (t : ZMod q) :
    ‖block u U v V a t‖ ^ 4 ≤ (V : ℝ) ^ 3 * ((t.val.gcd q : ℝ) *
        ∑ k : ZMod q, ‖invK u U k‖ ^ 4) := by
  refine (holder_four _ _).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast units_card_le _ _ _) _
  · exact sum_freq_le (g := fun k => ‖invK u U k‖ ^ 4) (fun _ => by positivity) hV ha t

end Dwork.Tau.Recip
