import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SplitDefs
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositiveStages

/-! The six normalized coordinate projections in the two presentations. -/
noncomputable section
namespace Dwork.FKM

variable {p : ℕ} [Fact p.Prime] {τ : Type} {T : τ → ℂ_[p]} {large : Bool}

/-- One reduction step, with the unscaled relation and the previous projections. -/
structure Stage (S : Idx → Prop) (P₀ P₁ op P : EndW p) : Prop extends Proj S P where
  split : ∃ Q, SplitStep P₀ P₁ (P₀.comp op) P Q
  kill (v : W p) : P (op v) = 0
  old (v : W p) : P (P₀ v) = P v

/-- The two incoming rows of projections meet at the last relation. -/
structure Tower (A : Params large T) where
  P1 : Bool → τ → EndW p
  P2 : Bool → τ → EndW p
  P3 : Bool → τ → EndW p
  P4 : Bool → τ → EndW p
  P5 : Bool → τ → EndW p
  P : τ → EndW p
  step1 (e t) : Stage S1 1 1 (dxe e) (P1 e t)
  step2 (e t) : Stage S2 (P1 e t) (P1 e t) (dye large e) (P2 e t)
  step3 (e t) : Stage S3 (P2 e t) (P2 e t) dz (P3 e t)
  step4 (e t) : Stage S4 (P3 e t) (P3 e t) (R1 (A.a t)) (P4 e t)
  step5 (e t) : Stage (S5 large) (P4 e t) (P4 e t) (R2 large (A.b t)) (P5 e t)
  step6 (t) : Stage (S6 large) (P5 false t) (P5 true t) (R3 large (A.l t)) (P t)
  poly : PolyOp T P



namespace Stage

variable {P₀ P₁ op P : EndW p} {S : Idx → Prop}

lemma inherits (h : Stage S P₀ P₁ op P) {X : EndW p}
    (hX : ∀ v, P₀ (X v) = 0) (v : W p) : P (X v) = 0 := by
  rw [← h.old, hX, map_zero]

lemma descent (h : Stage S P₀ P₁ op P)
    {E : Type*} [AddCommGroup E] [Module ℂ_[p] E]
    (φ : W p →ₗ[ℂ_[p]] E) (h₀ : ∀ v, φ (P₀ v) = φ v)
    (hL : ∀ v, φ (op v) = 0) (v : W p) : φ (P v) = φ v := by
  obtain ⟨Q,hQ⟩ := h.split
  rw [hQ.remainder, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, map_sub, h₀, h₀, hL, sub_zero]

end Stage

namespace Tower

variable {A : Params large T} (D : Tower A)

lemma kill_dx (t : τ) (v : W p) : D.P t (dxe false v) = 0 :=
  (D.step6 t).inherits
    ((D.step5 false t).inherits
    ((D.step4 false t).inherits
    ((D.step3 false t).inherits
    ((D.step2 false t).inherits
    ((D.step1 false t).kill))))) v

lemma kill_dy (t : τ) (v : W p) : D.P t (dye large false v) = 0 :=
  (D.step6 t).inherits
    ((D.step5 false t).inherits
    ((D.step4 false t).inherits
    ((D.step3 false t).inherits
    ((D.step2 false t).kill)))) v

lemma kill_dz (t : τ) (v : W p) : D.P t (dz v) = 0 :=
  (D.step6 t).inherits
    ((D.step5 false t).inherits
    ((D.step4 false t).inherits
    ((D.step3 false t).kill))) v

lemma kill_R1 (t : τ) (v : W p) : D.P t (R1 (A.a t) v) = 0 :=
  (D.step6 t).inherits
    ((D.step5 false t).inherits
    ((D.step4 false t).kill)) v

lemma kill_R2 (t : τ) (v : W p) : D.P t (R2 large (A.b t) v) = 0 :=
  (D.step6 t).inherits
    ((D.step5 false t).kill) v

lemma kill_R3 (t : τ) (v : W p) : D.P t (R3 large (A.l t) v) = 0 :=
  (D.step6 t).kill v

lemma descent (t : τ) {E : Type*} [AddCommGroup E] [Module ℂ_[p] E]
    (φ : W p →ₗ[ℂ_[p]] E)
    (hx : ∀ f, φ (dxe false f) = 0)
    (hy : ∀ f, φ (dye large false f) = 0)
    (hz : ∀ f, φ (dz f) = 0)
    (h1 : ∀ f, φ (R1 (A.a t) f) = 0)
    (h2 : ∀ f, φ (R2 large (A.b t) f) = 0)
    (h3 : ∀ f, φ (R3 large (A.l t) f) = 0)
    (v : W p) : φ (D.P t v) = φ v := by
  have b1 := (D.step1 false t).descent φ (fun _ => rfl) hx
  have b2 := (D.step2 false t).descent φ b1 hy
  have b3 := (D.step3 false t).descent φ b2 hz
  have b4 := (D.step4 false t).descent φ b3 h1
  have b5 := (D.step5 false t).descent φ b4 h2
  exact (D.step6 t).descent φ b5 h3 v

end Tower
end Dwork.FKM
