import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SplitStage
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositivePivot
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositiveLast

/-!
Successive division by the three twisted Euler operators and the three
multiplication relations. The commutator identities ensure that each such
operator acts on the already constructed quotient. In the last step the
source and target use different twists.
-/

noncomputable section
namespace Dwork.FKM
open Division

variable {p : ℕ} [Fact p.Prime] {τ : Type} {T : τ → ℂ_[p]} {large : Bool}

private lemma push {S : Idx → Prop} {P₀ P₁ op P Q₀ Q₁ op' Q : EndW p}
    (s₀ : Stage S P₀ P₁ op P) (s₁ : Stage S Q₀ Q₁ op' Q) (R : EndW p)
    (h : ∀ v, P₀ (R (Q₀ v)) = P₀ (R v)) (hc : ∀ f, op (R f) = R (op' f))
    (v : W p) : P (R (Q v)) = P (R v) := by
  refine s₁.descent (P.comp R).toLinearMap ?_ ?_ v
  · intro f
    change P (R (Q₀ f)) = P (R f)
    rw [← s₀.old, h f, s₀.old]
  · intro f
    change P (R (op' f)) = 0
    rw [← hc f, s₀.kill]

private theorem plain_stage {S : Idx → Prop} {j : Fin 6} {d : ℕ}
    {P₀ P₁ op : τ → EndW p} (hP₀ : ∀ t, Proj S (P₀ t)) (hP₁ : ∀ t, Proj S (P₁ t))
    (hp : PolyOp T P₀) (ho : PolyOp T op)
    (hpiv : UniformPivot S j d (fun t => (P₀ t).comp (op t)))
    (hfree : Free S j d) (hc : ∀ t v, P₀ t (op t (P₁ t v)) = P₀ t (op t v)) :
    ∃ P : τ → EndW p, PolyOp T P ∧
      ∀ t, Stage (Within S j d) (P₀ t) (P₁ t) (op t) (P t) := by
  exact stage (1 : ℂ_[p]) hP₀ hP₁ hp (by simpa using ho) (by simpa using hpiv) hfree hc

private lemma first_five (hp : 101 < p) (A : Params large T) (e : Bool) :
    ∃ P₁ P₂ P₃ P₄ P₅ : τ → EndW p,
      (∀ t, Stage S1 1 1 (dxe e) (P₁ t)) ∧
      (∀ t, Stage S2 (P₁ t) (P₁ t) (dye large e) (P₂ t)) ∧
      (∀ t, Stage S3 (P₂ t) (P₂ t) dz (P₃ t)) ∧
      (∀ t, Stage S4 (P₃ t) (P₃ t) (R1 (A.a t)) (P₄ t)) ∧
      (∀ t, Stage (S5 large) (P₄ t) (P₄ t) (R2 large (A.b t)) (P₅ t)) ∧
      PolyOp T P₅ := by
  let P₀ : τ → EndW p := fun _ => 1
  have h₀ : ∀ t, Proj S0 (P₀ t) :=
    fun _ => ⟨fun _ _ => rfl,fun _ _ h => (h trivial).elim,
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => (one_mul ‖f‖).symm.le)⟩
  have hp₀ : PolyOp T P₀ := fun v => PolyFam.mk v
  obtain ⟨P₁,hp₁,h₁⟩ := stage (op := fun _ => dxe e) (dworkGamma p)⁻¹ h₀ h₀ hp₀
    (poly_ex T e) (pivot_ex hp e h₀) (fun _ => Iff.rfl) (fun _ _ => rfl)
  have hj₁ : ∀ t, Proj S1 (P₁ t) := fun t => (h₁ t).toProj
  have hc₂ (t) : ∀ v, P₁ t (dye large e (P₁ t v)) = P₁ t (dye large e v) :=
    push (h₁ t) (h₁ t) _ (fun _ => rfl) (dxe_dye large e)
  obtain ⟨P₂,hp₂,h₂⟩ := stage (op := fun _ => dye large e) (dworkGamma p)⁻¹ hj₁ hj₁ hp₁
    (poly_ey T large e) (pivot_ey hp large e hj₁) (by simp [Free,S1,S0]) hc₂
  have hj₂ : ∀ t, Proj S2 (P₂ t) := fun t => (h₂ t).toProj
  have hc₃ (t) : ∀ v, P₂ t (dz (P₂ t v)) = P₂ t (dz v) :=
    push (h₂ t) (h₂ t) _ (push (h₁ t) (h₁ t) _ (fun _ => rfl) (dxe_dz e)) (dye_dz large e)
  obtain ⟨P₃,hp₃,h₃⟩ := stage (op := fun _ => dz) (dworkGamma p)⁻¹ hj₂ hj₂ hp₂
    (poly_ez T) (pivot_ez hp hj₂) (by simp [Free,S2,S1,S0]) hc₃
  have hj₃ : ∀ t, Proj S3 (P₃ t) := fun t => (h₃ t).toProj
  have hx (t) : ∀ v, P₃ t (dxe e v) = 0 :=
    (h₃ t).inherits ((h₂ t).inherits (h₁ t).kill)
  have hc₄ (t) : ∀ v, P₃ t (R1 (A.a t) (P₃ t v)) = P₃ t (R1 (A.a t) v) :=
    push (h₃ t) (h₃ t) _ (push (h₂ t) (h₂ t) _
      (push (h₁ t) (h₁ t) _ (fun _ => rfl) (dxe_R1 e _)) (dye_R1 large e _)) (dz_R1 _)
  obtain ⟨P₄,hp₄,h₄⟩ := plain_stage hj₃ hj₃ hp₃ (poly_R1 A) (pivot_R1 hp A hj₃ hx)
    (by simp [Free,S3,S2,S1,S0]) hc₄
  have hj₄ : ∀ t, Proj S4 (P₄ t) := fun t => (h₄ t).toProj
  have hy (t) : ∀ v, P₄ t (dye large e v) = 0 :=
    (h₄ t).inherits ((h₃ t).inherits (h₂ t).kill)
  have hc₅ (t) : ∀ v, P₄ t (R2 large (A.b t) (P₄ t v)) = P₄ t (R2 large (A.b t) v) :=
    push (h₄ t) (h₄ t) _ (push (h₃ t) (h₃ t) _ (push (h₂ t) (h₂ t) _
      (push (h₁ t) (h₁ t) _ (fun _ => rfl) (dxe_R2 large e _))
      (dye_R2 large e _)) (dz_R2 large _)) (R1_R2 large _ _)
  obtain ⟨P₅,hp₅,h₅⟩ := plain_stage hj₄ hj₄ hp₄ (poly_R2 A) (pivot_R2 hp A hj₄ hy)
    (by simp [Free,S4,S3,S2,S1,S0]) hc₅
  exact ⟨P₁,P₂,P₃,P₄,P₅,h₁,h₂,h₃,h₄,h₅,hp₅⟩

private theorem tower_nonempty (hp : 101 < p) (A : Params large T) : Nonempty (Tower A) := by
  choose P₁ P₂ P₃ P₄ P₅ h using first_five hp A
  have h₁ := fun e => (h e).1
  have h₂ := fun e => (h e).2.1
  have h₃ := fun e => (h e).2.2.1
  have h₄ := fun e => (h e).2.2.2.1
  have h₅ := fun e => (h e).2.2.2.2.1
  have hj (e t) : Proj (S5 large) (P₅ e t) := (h₅ e t).toProj
  have hp₅ : PolyOp T (P₅ false) := (h false).2.2.2.2.2
  have hx (t) : ∀ v, P₅ false t (dxe false v) = 0 :=
    (h₅ false t).inherits ((h₄ false t).inherits ((h₃ false t).inherits
      ((h₂ false t).inherits (h₁ false t).kill)))
  have hy (t) : ∀ v, P₅ false t (dye large false v) = 0 :=
    (h₅ false t).inherits ((h₄ false t).inherits ((h₃ false t).inherits (h₂ false t).kill))
  have hz (t) : ∀ v, P₅ false t (dz v) = 0 :=
    (h₅ false t).inherits ((h₄ false t).inherits (h₃ false t).kill)
  have hₐ (t) : ∀ v, P₅ false t (R1 (A.a t) v) = 0 := (h₅ false t).inherits (h₄ false t).kill
  have hb (t) : ∀ v, P₅ false t (R2 large (A.b t) v) = 0 := (h₅ false t).kill
  have hc (t) : ∀ v, P₅ false t (R3 large (A.l t) (P₅ true t v)) = P₅ false t (R3 large (A.l t) v) :=
    push (h₅ false t) (h₅ true t) _
      (push (h₄ false t) (h₄ true t) _
        (push (h₃ false t) (h₃ true t) _
          (push (h₂ false t) (h₂ true t) _
            (push (h₁ false t) (h₁ true t) _ (fun _ => rfl) (dxe_R3 large _))
            (dye_R3 large _)) (dz_R3 large _)) (R1_R3 large _ _)) (R2_R3 large _ _)
  obtain ⟨P,hp₆,h₆⟩ := plain_stage (hj false) (hj true) hp₅ (poly_R3 A)
    (pivot_R3 hp A (hj false) hx hy hz hₐ hb)
    (by simp [Free,S5,S4,S3,S2,S1,S0]) hc
  exact ⟨⟨P₁, P₂, P₃, P₄, P₅, P, h₁, h₂, h₃, h₄, h₅, h₆, hp₆⟩⟩

/-- Simultaneous coordinate projections for both twists of the three Euler operators
and the final three multiplication relations. -/
def buildTower (hp : 101 < p) (A : Params large T) : Tower A :=
  Classical.choice (tower_nonempty hp A)

end Dwork.FKM
