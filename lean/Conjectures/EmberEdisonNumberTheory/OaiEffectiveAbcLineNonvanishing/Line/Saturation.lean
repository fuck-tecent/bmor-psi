import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcLineNonvanishing.Line.TangentSupport
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcLineNonvanishing.Line.ValuationBounds

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Line/Saturation.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero OAI.RingTheory

variable {σ K : Type} [Field K] {s p : ℕ} [Fact p.Prime]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {M : ℕ} {g : Data σ s M p K Γ} {j k : Fin s} {i : σ}
variable {f h : WP σ s K}

local instance (n : ℕ) : (g.μ n).Faithful := g.faithful n

variable (g j k i f) in

 
inductive Sat : WP σ s K → Prop
  | self : Sat f
  | tangent {x} : Sat x → Sat ((D p i j) x)
  | combine {u b c x y z} :
      Sat x → Sat y →
      Lower p k u → Lower p k b → Lower p k c →
      u ≠ 0 → (g.μ j.val) b ≤ (g.μ j.val) u → (g.μ j.val) c ≤ (g.μ j.val) u → u * z = b * x + c * y →
      Sat z

namespace Sat

theorem zero : Sat g j k i f 0 :=
  combine self self Lower.one Lower.zero Lower.zero one_ne_zero
    (by simp) (by simp) (by simp)

theorem add {x y} (hx : Sat g j k i f x) (hy : Sat g j k i f y) :
    Sat g j k i f (x + y) :=
  combine hx hy Lower.one Lower.one Lower.one one_ne_zero le_rfl le_rfl (by simp)

theorem iterate (n : ℕ) : Sat g j k i f ((D p i j)^[n] f) := by
  induction n with
  | zero => exact self
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.tangent

theorem plus (hh : Sat g j k i f h) : (g.μ j.val) h ≤ (g.μ j.val) f := by
  induction hh with
  | self => exact le_rfl
  | tangent _ ih => exact (g.free i j _).trans ih
  | combine _ _ _ _ _ hu hb hc he ih₁ ih₂ =>
    apply WithBot.le_of_add_le_add_left ((g.μ j.val).ne_bot hu)
    rw [← (g.μ j.val).map_mul, he]
    exact (g.μ j.val).map_add_le (by rw [(g.μ j.val).map_mul]; exact add_le_add hb ih₁)
      (by rw [(g.μ j.val).map_mul]; exact add_le_add hc ih₂)

theorem eq_zero (hh : Sat g j k i f h) (hf : f = 0) : h = 0 :=
  (g.μ j.val).eq_bot_iff.mp (bot_unique (hh.plus.trans_eq (by rw [hf, (g.μ j.val).map_zero])))

theorem on_word (hh : Sat g j k i f h) (w : List σ) :
    Sat g j k i (word p k w f) (word p k w h) := by
  induction hh with
  | self => exact self
  | tangent _ ih => rw [word_tangent]; exact ih.tangent
  | combine _ _ hlu hlb hlc hu hb hc he ih₁ ih₂ =>
    refine combine ih₁ ih₂ hlu hlb hlc hu hb hc ?_
    rw [← hlu.word_mul, he, map_add, hlb.word_mul, hlc.word_mul]

theorem lower (hh : Sat g j k i f h) (hf : Lower p k f) : Lower p k h := by
  intro i'
  have hx := hh.on_word [i']
  simp only [word_cons, word_nil] at hx
  exact hx.eq_zero (hf i')

variable {w : List σ}

 
theorem eliminate (hh : Sat g j k i f h) (ha : Lower p k ((word p k w) f)) (hne : (word p k w) f ≠ 0) :
    Sat g j k i ((word p k w) f * (D p i j) f - (D p i j) ((word p k w) f) * f) ((word p k w) f * h - (word p k w) h * f) := by
  induction hh with
  | self => rw [sub_self]; exact zero
  | @tangent h hh ih =>
    rw [word_tangent, ← add_sub_cancel ((D p i j) ((word p k w) f * h - (word p k w) h * f)) ((word p k w) f * (D p i j) h - (D p i j) ((word p k w) h) * f)]
    have hb := hh.on_word w
    refine ih.tangent.add (combine self ih ha (hb.lower ha) (ha.tangent i j).neg hne
      hb.plus (by rw [(g.μ j.val).map_neg]; exact g.free i j _) ?_)
    rw [map_sub, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  | combine _ _ hlu hlb hlc hu hb hc he ih₁ ih₂ =>
    refine combine ih₁ ih₂ hlu hlb hlc hu hb hc ?_
    have hL := congrArg (word p k w) he
    rw [hlu.word_mul, map_add, hlb.word_mul, hlc.word_mul] at hL
    linear_combination (word p k w) f * he - f * hL

end Sat
end OAI.NumberTheory.ABC.Effective.Line.Valued
