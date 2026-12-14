import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCubic

/-!
Composite moduli in the principal box estimate, following the decomposition
in D. R. Heath-Brown, *The divisor function d₃(n) in arithmetic progressions*,
Acta Arith. 47 (1986), §§3–4. We allow a further independent mask on
each frequency and use only its coefficient envelope and coprimality.
-/

noncomputable section

open Finset

namespace Dwork.Tau

def PrimeCubicEstimate : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (p f : ℕ) [Fact p.Prime], 1 ≤ f → CubicBounds (p ^ f) C

variable {q : ℕ} [NeZero q]

def Mask (M d g : ℕ) (f : ZMod q → ℂ) (F : ℕ → ℂ) : Prop :=
  ∀ r ∈ Icc 1 q, F r = 0 ∨ r.Coprime M ∧ ∃ u : ZMod q,
    u ≠ 0 ∧ min u.val (-u).val = d * g * r ∧ ‖F r‖ = ‖f u‖

def BucketBound (q : ℕ) [NeZero q] (f g h : ZMod q → ℂ) (B : ℝ) : Prop :=
  ∀ (d V M g₁ g₂ g₃ : ℕ) [NeZero M], 2 ≤ M → d * V * M = q →
    1 ≤ d → 1 ≤ V → 1 ≤ g₁ → 1 ≤ g₂ → 1 ≤ g₃ → g₁ ≤ V → g₂ ≤ V → g₃ ≤ V →
    ∀ (F G H : ℕ → ℂ), Mask M d g₁ f F → Mask M d g₂ g G → Mask M d g₃ h H →
    ∀ z : ZMod M, IsUnit z →
      (d : ℝ) ^ 2 * ((g₁ : ℝ) * g₂ * g₃ / V) *
        ‖∑ r ∈ Icc 1 q, ∑ s ∈ Icc 1 q, ∑ t ∈ Icc 1 q,
          F r * G s * H t * K3 (z * ((r * s * t : ℕ) : ZMod M))‖ ≤ B

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem phase_reduce (x : ZMod (m * n)) :
    phase ((n : ZMod (m * n)) * x) =
      phase (ZMod.castHom (dvd_mul_right m n) (ZMod m) x) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, (j : ZMod (m * n)) = x := ⟨x.val, ZMod.natCast_zmod_val x⟩
  unfold phase
  rw [map_natCast, ← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast,
    ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  push_cast
  congr 1
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

theorem phase_reduce_left (x : ZMod (m * n)) :
    phase ((m : ZMod (m * n)) * x) =
      phase (ZMod.castHom (dvd_mul_left n m) (ZMod n) x) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, (j : ZMod (m * n)) = x := ⟨x.val, ZMod.natCast_zmod_val x⟩
  unfold phase
  rw [map_natCast, ← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast,
    ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  push_cast
  congr 1
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

theorem phase_crt (h : m.Coprime n) :
    ∃ a : ZMod m, ∃ b : ZMod n, IsUnit a ∧ IsUnit b ∧
      ∀ z : ZMod (m * n), phase z =
        phase (a * (ZMod.chineseRemainder h z).1) *
        phase (b * (ZMod.chineseRemainder h z).2) := by
  obtain ⟨s,t,hst⟩ := h.isCoprime
  have he (k : ℕ) : (s : ZMod k) * m + (t : ZMod k) * n = 1 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using
      congrArg (fun j : ℤ => (j : ZMod k)) hst
  refine ⟨t,s,IsUnit.of_mul_eq_one (n : ZMod m) ?_,IsUnit.of_mul_eq_one (m : ZMod n) ?_,?_⟩
  · simpa only [ZMod.natCast_self, mul_zero, zero_add] using he m
  · simpa only [ZMod.natCast_self, mul_zero, add_zero] using he n
  intro z
  have e : ZMod.chineseRemainder h z =
      (ZMod.castHom (dvd_mul_right m n) (ZMod m) z,
        ZMod.castHom (dvd_mul_left n m) (ZMod n) z) := by
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, (j : ZMod (m * n)) = z := ⟨z.val, ZMod.natCast_zmod_val z⟩
    simp only [map_natCast]
    rfl
  have ez : z = (n : ZMod (m * n)) * ((t : ZMod (m * n)) * z) +
      (m : ZMod (m * n)) * ((s : ZMod (m * n)) * z) := by
    linear_combination -z * he (m * n)
  calc
    _ = phase ((n : ZMod (m * n)) * ((t : ZMod (m * n)) * z) +
      (m : ZMod (m * n)) * ((s : ZMod (m * n)) * z)) := congrArg _ ez
    _ = _ := by
      rw [phase_add, phase_reduce, phase_reduce_left, e]
      simp only [map_mul, map_intCast]

end Dwork.Tau
