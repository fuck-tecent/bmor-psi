import Mathlib

-- Fourier definitions adapted from Conjectures.LonelyRunner.TwoSupportRelationComponents.
namespace SGrid
open Finset
noncomputable section

def Sep {p : ℕ} (v w : ZMod p) : Prop :=
  ∀ {a b : ℤ}, a.natAbs ≤ 378 → b.natAbs ≤ 378 →
    (a : ZMod p) * v + (b : ZMod p) * w = 0 → a = 0 ∧ b = 0

abbrev Frequency := {k : ℤ // k ∈ Finset.Icc (-189 : ℤ) 189}

theorem freq_abs (a : Frequency) : a.val.natAbs ≤ 189 := by
  have ha := Finset.mem_Icc.mp a.property
  omega

theorem freq_sub_abs (a b : Frequency) : (a.val - b.val).natAbs ≤ 378 := by
  have ha := Finset.mem_Icc.mp a.property
  have hb := Finset.mem_Icc.mp b.property
  omega

def mode {p : ℕ} [NeZero p] (v l : ZMod p) (a : Frequency) : ℂ :=
  ZMod.stdAddChar ((a.val : ZMod p) * v * l)

def series {p : ℕ} [NeZero p] (v : ZMod p) (c : Frequency → ℂ) (l : ZMod p) : ℂ :=
  ∑ a, c a * mode v l a

def meanC {p : ℕ} [NeZero p] (f : ZMod p → ℂ) : ℂ :=
  (∑ l, f l) / (p : ℂ)

theorem char_sum {p : ℕ} [NeZero p] (t : ZMod p) :
    ∑ l : ZMod p, ZMod.stdAddChar (t * l) = if t = 0 then (p : ℂ) else 0 := by
  classical
  split_ifs with h
  · simp [h, ZMod.card p]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)

theorem mean_chars {p : ℕ} [NeZero p] {A : Type*} [Fintype A]
    (t : A → ZMod p) (c : A → ℂ) :
    meanC (fun l => ∑ a, c a * ZMod.stdAddChar (t a * l)) =
      ∑ a, if t a = 0 then c a else 0 := by
  classical
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  unfold meanC
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, char_sum]
  split_ifs <;> simp [hp]

theorem pair_mean {p : ℕ} [NeZero p] {v w : ZMod p}
    (hij : Sep v w) (c d : Frequency → ℂ) :
    let z : Frequency := ⟨0, by decide⟩
    meanC (fun l => series v c l * series w d l) = c z * d z := by
  classical
  let z : Frequency := ⟨0, by decide⟩
  change _ = c z * d z
  let t (a : Frequency × Frequency) : ZMod p := (a.1.val : ZMod p) * v +
    (a.2.val : ZMod p) * w
  let e (a : Frequency × Frequency) : ℂ := c a.1 * d a.2
  have heq (l : ZMod p) : series v c l * series w d l =
      ∑ a : Frequency × Frequency, e a * ZMod.stdAddChar (t a * l) := by
    rw [series, series, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [e, t, mode, add_mul, AddChar.map_add_eq_mul]
    ac_rfl
  simp only [heq, mean_chars]
  have hz : t (z, z) = 0 := by simp [t, z]
  rw [Finset.sum_eq_single (z, z)]
  · simp [hz, e]
  · intro a _ ha
    apply ite_eq_right
    intro ht
    obtain ⟨h₁, h₂⟩ := hij
      ((freq_abs a.1).trans (by decide)) ((freq_abs a.2).trans (by decide)) ht
    exact ha (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))
  · simp

end
end SGrid
