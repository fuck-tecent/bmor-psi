import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SplitIteration
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SplitTower

/-!
The quotient operator constructed by triangular division is a left inverse
on the current normal coordinates. The residual projection has norm at most
one and restricts the pivot exponent to the prescribed initial segment.
-/

noncomputable section
namespace Dwork.FKM
open DworkSpace

variable {p : ℕ} [Fact p.Prime] {τ : Type} {T : τ → ℂ_[p]}
    {S : Idx → Prop} {j : Fin 6} {d : ℕ} {L : τ → EndW p}

namespace Proj
variable {P : EndW p}

lemma eq_on (hP : Proj S P) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
    {A B : W p →L[ℂ_[p]] E} (h : ∀ v, S v → A (FKM.mk v) = B (FKM.mk v)) (f : W p) :
    A (P f) = B (P f) := by
  have ha := (hasSum_monomial (P f)).map A.toLinearMap.toAddMonoidHom A.continuous
  have hb := (hasSum_monomial (P f)).map B.toLinearMap.toAddMonoidHom B.continuous
  apply (ha.congr_fun ?_).unique hb
  intro v
  symm
  change A (monomial v ((P f).coeff v)) = B (monomial v ((P f).coeff v))
  by_cases hv : S v
  · rw [show (monomial v ((P f).coeff v) : W p) = (P f).coeff v • FKM.mk v by
      rw [FKM.mk, ← monomial_smul, mul_one], map_smul, map_smul, h v hv]
  · rw [hP.support f v hv, monomial_zero, map_zero, map_zero]

lemma idem (hP : Proj S P) (f : W p) : P (P f) = P f :=
  hP.eq_on (A := P) (B := 1) hP.on f

lemma norm_comp (hP : Proj S P) {A : EndW p}
    (h : ∀ v, S v → ‖A (FKM.mk v)‖ ≤ Division.wt p v) : ‖A.comp P‖ ≤ 1 := by
  classical
  let col (v : Idx) := if S v then A (FKM.mk v) else 0
  have hc (v : Idx) : ‖col v‖ ≤ 1 * (dworkWeight p 6 (1/6) v).1 := by
    rw [one_mul]
    unfold col
    split
    · exact h _ (by assumption)
    · rw [norm_zero]; exact (dworkWeight p 6 (1/6) v).2.le
  let B : EndW p := mkCLM col 1 zero_le_one hc
  have hb : ‖B‖ ≤ 1 := norm_mkCLM_le col 1 zero_le_one hc
  have he : A.comp P = B.comp P := by
    refine ContinuousLinearMap.ext fun f => hP.eq_on (A := A) (B := B) ?_ f
    intro v hv
    rw [show B (FKM.mk v) = col v by unfold B; rw [FKM.mk, mkCLM_monomial, one_smul]]
    exact (ite_eq_left hv).symm
  rw [he]
  exact (B.opNorm_comp_le P).trans ((mul_le_mul hb hP.bound (norm_nonneg _) zero_le_one).trans
    (by simp))

end Proj

namespace Division

/-- In the current coordinate subspace, membership survives translation along the pivot. -/
def Free (S : Idx → Prop) (j : Fin 6) (d : ℕ) : Prop :=
  ∀ v, S (v + Pi.single j d) ↔ S v

lemma pivot_of_le (hfree : Free S j d) (u : Idx) (hu : S u) (hle : d ≤ u j) :
    Data.PivotAt S j d u := by
  let v : Idx := fun i => u i - (Pi.single j d : Idx) i
  have he : u = v + Pi.single j d := by
    funext i
    by_cases hi : i = j
    · subst i
      simp only [v, Pi.add_apply, Pi.single_eq_same]
      omega
    · simp [v, hi]
  exact ⟨v,(hfree v).mp (by rwa [← he]),he⟩

def Within (S : Idx → Prop) (j : Fin 6) (d : ℕ) (w : Idx) : Prop :=
  S w ∧ w j < d

def Good (S : Idx → Prop) (j : Fin 6) (d : ℕ) (u : Idx) (f : W p) : Prop :=
  ‖f‖ ≤ wt p u ∧ ∀ w, ¬ Within S j d w → f.coeff w = 0

lemma lower_good {u : Idx} {f : W p} (h : Lower S j u f) {A : EndW p}
    (ht : ∀ w, S w → rank j w < rank j u → Good S j d w (A (mk w))) :
    Good S j d u (A f) := by
  induction h with
  | zero =>
    rw [map_zero]
    exact ⟨by rw [norm_zero]; exact (dworkWeight p 6 (1/6) u).2.le,fun _ _ => rfl⟩
  | atom w c hw hd hc =>
    rw [map_smul]
    have hg := ht w hw (rank_lt hd)
    refine ⟨?_, fun z hz => by rw [coeff_smul, hg.2 z hz, mul_zero]⟩
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hg.1 (norm_nonneg _)).trans hc
  | add _ _ ih ik =>
    rw [map_add]
    exact ⟨(DworkSpace.norm_add_le_max _ _).trans (max_le ih.1 ik.1),
      fun z hz => by rw [coeff_add, ih.2 z hz, ik.2 z hz, zero_add]⟩
  | sub _ _ ih ik =>
    rw [map_sub]
    exact ⟨sub_le ih.1 ik.1,fun z hz => by rw [coeff_sub, ih.2 z hz, ik.2 z hz, sub_zero]⟩

namespace Data

variable (D : Data S j d L)

def rem (t : τ) : EndW p := 1 - (L t).comp (D.quotient t)

lemma rem_apply (t : τ) (f : W p) :
    D.rem t f = f - L t (D.quotient t f) := rfl

lemma rem_on (t : τ) (u : Idx) (hu : u j < d) : D.rem t (mk u) = mk u := by
  rw [rem_apply, D.quotient_normal t u hu, map_zero, sub_zero]

lemma rem_kill (t : τ) (v : Idx) (hv : S v) : D.rem t (L t (mk v)) = 0 := by
  rw [rem_apply, D.quotient_left t v hv, sub_self]

lemma rem_good_aux (hfree : Free S j d) (t : τ) (n : ℕ) (u : Idx)
    (hu : S u) (hn : rank j u < n) : Good S j d u (D.rem t (mk u)) := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    by_cases hs : u j < d
    · rw [rem_on _ _ _ hs]
      refine ⟨(mk_norm u).le,fun w hw => ?_⟩
      exact coeff_monomial_ne (fun (h : w = u) => hw (h.symm ▸ (show Within S j d u from ⟨hu,hs⟩))) 1
    obtain ⟨v,hv,rfl⟩ := pivot_of_le hfree u hu (le_of_not_gt hs)
    have hg := lower_good (D.tri t v hv) (A := D.rem t) (d := d)
      (fun w hw hlt => ih w hw (by omega))
    rw [map_sub, map_smul, D.rem_kill t v hv, zero_sub] at hg
    have hc : D.c v ≠ 0 := norm_ne_zero_iff.mp ((D.unit v hv).trans_ne one_ne_zero)
    refine ⟨?_, fun w hw => ?_⟩
    · simpa only [norm_neg, norm_smul, D.unit v hv, one_mul] using hg.1
    · have he := hg.2 w hw
      rw [coeff_neg, coeff_smul, neg_eq_zero, mul_eq_zero] at he
      exact he.resolve_left hc

lemma rem_good (hfree : Free S j d) (t : τ) (u : Idx) (hu : S u) :
    Good S j d u (D.rem t (mk u)) := D.rem_good_aux hfree t (rank j u + 1) u hu (by omega)

lemma rem_proj (hfree : Free S j d) (t : τ) {P : EndW p} (hP : Proj S P) :
    Proj (Within S j d) ((D.rem t).comp P) where
  on u hu := by
    rw [ContinuousLinearMap.comp_apply, hP.on u hu.1, D.rem_on t u hu.2]
  support f w hw := hP.eq_on (A := (coordCLM w).comp (D.rem t)) (B := 0)
    (fun u hu => (D.rem_good hfree t u hu).2 w hw) f
  bound := hP.norm_comp (fun u hu => (D.rem_good hfree t u hu).1)

lemma rem_poly (hl : PolyOp T L) : PolyOp T D.rem :=
  fun v => (PolyFam.mk v).sub (hl.apply (D.quotient_poly hl v))

end Data
private lemma recover {P₀ P₁ op P Q : EndW p} (hP₀ : Proj S P₀)
    (hp : Proj (Within S j d) P) (hc : ∀ v, P₀ (op (P₁ v)) = P₀ (op v))
    (hs : SplitStep P₀ P₁ (P₀.comp op) P Q) : Stage (Within S j d) P₀ P₁ op P where
  toProj := hp
  split := ⟨Q,hs⟩
  kill v := by
    have h₁ : Q (P₀ (op (P₁ v))) = P₁ v := DFunLike.congr_fun hs.left_inv _
    have h₂ : Q (P₀ (op v)) = Q (op v) := DFunLike.congr_fun hs.div_in _
    rw [hc, h₂] at h₁
    rw [hs.remainder, sub_apply, ContinuousLinearMap.comp_apply, h₁,
      ContinuousLinearMap.comp_apply, hc, sub_self]
  old v := by
    have h : Q (P₀ v) = Q v := DFunLike.congr_fun hs.div_in _
    rw [hs.remainder, sub_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply (g := P₀.comp op) (f := Q), hP₀.idem, h]

/-- Split off a single relation. The scalar normalizes its pivot only in the division
algorithm. All resulting identities use the original relation. -/
theorem stage {P₀ P₁ op : τ → EndW p} (c : ℂ_[p])
    (hP₀ : ∀ t, Proj S (P₀ t)) (hP₁ : ∀ t, Proj S (P₁ t))
    (hp : PolyOp T P₀) (ho : PolyOp T (fun t => c • op t))
    (hpiv : UniformPivot S j d (fun t => (P₀ t).comp (c • op t)))
    (hfree : Free S j d) (hc : ∀ t v, P₀ t (op t (P₁ t v)) = P₀ t (op t v)) :
    ∃ P : τ → EndW p, PolyOp T P ∧
      ∀ t, Stage (Within S j d) (P₀ t) (P₁ t) (op t) (P t) := by
  obtain ⟨D⟩ := data_exists hpiv
  refine ⟨fun t => (D.rem t).comp (P₀ t), (D.rem_poly (hp.comp ho)).comp hp, ?_⟩
  intro t
  let Q : EndW p := c • ((D.quotient t).comp (P₀ t))
  have applyQ (v : W p) : Q v = c • D.quotient t (P₀ t v) := rfl
  refine recover (Q := Q) (hP₀ t) (D.rem_proj hfree t (hP₀ t)) (hc t) ⟨?_,?_,?_,?_⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [ContinuousLinearMap.comp_apply, applyQ, (hP₀ t).idem, applyQ]
  · refine ContinuousLinearMap.ext fun v => ?_
    have h : P₁ t (D.quotient t (P₀ t v)) = D.quotient t (P₀ t v) :=
      DFunLike.congr_fun (D.quotient_fixed (hP₁ t) t) _
    rw [ContinuousLinearMap.comp_apply, applyQ, map_smul, h]
  · refine ContinuousLinearMap.ext fun v => ?_
    have h := (hP₁ t).eq_on (A := (D.quotient t).comp ((P₀ t).comp (c • op t)))
        (B := 1) (D.quotient_left t) v
    change D.quotient t (P₀ t (c • op t (P₁ t v))) = P₁ t v at h
    change Q (P₀ t (op t (P₁ t v))) = P₁ t v
    rw [applyQ, (hP₀ t).idem]
    rwa [map_smul, map_smul] at h
  · refine ContinuousLinearMap.ext fun v => ?_
    change P₀ t v - P₀ t (c • op t (D.quotient t (P₀ t v))) =
      P₀ t v - P₀ t (op t (Q v))
    rw [applyQ, map_smul (op t)]

end Division
end Dwork.FKM
