import Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Rosser.Weights
import Mathlib.Tactic.FieldSimp

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/tree/ac3ddfb89ad29579bfb398e213a45e9999dfe493/k2/ChenRay
Adapted for Goldbach Proofs.
-/

namespace Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Rosser

abbrev Tab := Bool → ℕ → ℝ

noncomputable def Step (x : Item) (T : Tab) : Tab
  | true, k => (T true k + psum (fun p => p.2 * (if 3 * p.1 < k then T false (k - p.1) else 1))
      x.parts) / (1 - x.g)
  | false, k => (T false k + psum (fun p => p.2 * T true (k - p.1)) x.parts) / (1 - x.g)

def Bnd (L : List Item) (T : Tab) : Prop :=
  ∀ k : ℤ, W true k L ≤ V L * (1 + T true k.toNat) ∧ V L * (1 - T false k.toNat) ≤ W false k L

lemma toNat_sub_nat (k : ℤ) (c : ℕ) : (k - c).toNat = k.toNat - c := by omega

lemma three_lt_iff (k : ℤ) (c : ℕ) : 3 * (c : ℤ) < k ↔ 3 * c < k.toNat := by omega

theorem bnd_nil (T : Tab) (h : ∀ ε k, 0 ≤ T ε k) : Bnd [] T := by
  intro k; simp only [W_nil, V]
  constructor <;> linarith [h true k.toNat, h false k.toNat]

theorem bnd_cons {x : Item} {L : List Item} {T : Tab} (hx : x.Valid) (hg : x.g < 1)
    (hL : ∀ y ∈ L, y.Valid) (hB : Bnd L T) : Bnd (x :: L) (Step x T) := by
  have hV := V_nonneg hL
  have h1g : 0 < 1 - x.g := by linarith
  intro k
  constructor
  · rw [W_true_cons]
    have key : psum (fun p => V L * p.2 - V L * (p.2 *
        (if 3 * p.1 < k.toNat then T false (k.toNat - p.1) else 1))) x.parts ≤
        psum (fun p => if 3 * (p.1 : ℤ) < k then p.2 * W false (k - p.1) L else 0) x.parts := by
      apply psum_le; intro p hp
      have hw := hx.nonneg p hp
      by_cases hc : 3 * (p.1 : ℤ) < k
      · simp only [hc, (three_lt_iff k p.1).1 hc, ↓reduceIte]
        have := (hB (k - p.1)).2
        rw [toNat_sub_nat] at this
        nlinarith
      · have hc' : ¬ 3 * p.1 < k.toNat := fun h => hc ((three_lt_iff k p.1).2 h)
        simp only [hc, hc', ↓reduceIte]; ring_nf; rfl
    rw [psum_sub, psum_mul_left, psum_mul_left] at key
    have hW := (hB k).1
    have e : V (x :: L) * (1 + Step x T true k.toNat) = V L * ((1 - x.g) + T true k.toNat +
        psum (fun p => p.2 * (if 3 * p.1 < k.toNat then T false (k.toNat - p.1) else 1))
          x.parts) := by
      simp only [V, Step]; field_simp [h1g.ne']; ring
    rw [e]; unfold Item.g at *
    nlinarith
  · rw [W_false_cons]
    have key : psum (fun p => p.2 * W true (k - p.1) L) x.parts ≤
        psum (fun p => V L * p.2 + V L * (p.2 * T true (k.toNat - p.1))) x.parts := by
      apply psum_le; intro p hp
      have hw := hx.nonneg p hp
      have := (hB (k - p.1)).1
      rw [toNat_sub_nat] at this
      nlinarith
    rw [psum_add, psum_mul_left, psum_mul_left] at key
    have hW := (hB k).2
    have e : V (x :: L) * (1 - Step x T false k.toNat) = V L * ((1 - x.g) - T false k.toNat -
        psum (fun p => p.2 * T true (k.toNat - p.1)) x.parts) := by
      simp only [V, Step]; field_simp [h1g.ne']; ring
    rw [e]; unfold Item.g at *
    nlinarith

def TLe (T T' : Tab) : Prop := ∀ ε k, T ε k ≤ T' ε k

theorem bnd_mono {L : List Item} {T T' : Tab} (hL : ∀ y ∈ L, y.Valid) (hB : Bnd L T)
    (h : TLe T T') : Bnd L T' := by
  have hV := V_nonneg hL
  intro k
  obtain ⟨h1, h2⟩ := hB k
  constructor
  · nlinarith [h true k.toNat]
  · nlinarith [h false k.toNat]

theorem step_mono {x : Item} {T T' : Tab} (hx : x.Valid) (hg : x.g < 1) (h : TLe T T') :
    TLe (Step x T) (Step x T') := by
  have h1g : 0 < 1 - x.g := by linarith
  intro ε k
  cases ε
  · simp only [Step]
    apply div_le_div_of_nonneg_right _ h1g.le
    apply add_le_add (h false k)
    apply psum_le; intro p hp
    exact mul_le_mul_of_nonneg_left (h true _) (hx.nonneg p hp)
  · simp only [Step]
    apply div_le_div_of_nonneg_right _ h1g.le
    apply add_le_add (h true k)
    apply psum_le; intro p hp
    apply mul_le_mul_of_nonneg_left _ (hx.nonneg p hp)
    split_ifs
    · exact h false _
    · exact le_rfl

theorem step_nonneg {x : Item} {T : Tab} (hx : x.Valid) (hg : x.g < 1) (h : ∀ ε k, 0 ≤ T ε k) :
    ∀ ε k, 0 ≤ Step x T ε k := by
  have h1g : 0 < 1 - x.g := by linarith
  intro ε k
  cases ε
  · simp only [Step]
    apply div_nonneg _ h1g.le
    exact add_nonneg (h false k) (psum_nonneg fun p hp => mul_nonneg (hx.nonneg p hp) (h true _))
  · simp only [Step]
    apply div_nonneg _ h1g.le
    refine add_nonneg (h true k) (psum_nonneg fun p hp => mul_nonneg (hx.nonneg p hp) ?_)
    split_ifs
    · exact h false _
    · exact zero_le_one

end Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Rosser
