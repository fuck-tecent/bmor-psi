import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.CRTActive
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.AuxCRT
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ContractDefs

/-! Combining the base residue and two auxiliary residues. Each endpoint depends on only
one of the two triples of auxiliary labels. -/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Five.Line.Edge
open Aux Contract

/-- A labelling and two endpoint maps for a given target residue. The first map varies
only with the last triple, the second only with the middle triple. -/
structure Layout (q l Q d e f : ℕ) (n : ZMod q) (R : ℝ) where
  target : ZMod Q
  key : (Fin d × Fin e × Fin f) ≃ Fin l
  GA : Tri (Fin e) → Prop
  GB : Tri (Fin f) → Prop
  probA : 0.99999 ≤ prob GA
  probB : 0.99999 ≤ prob GB
  x : ZMod Q → Tri (Fin f) → ZMod q
  y : ZMod Q → Tri (Fin e) → ZMod q
  x_act : ∀ u r, ok (active Q d) GB u r → R ≤ active q l (x u r)
  y_act : ∀ v s, ok (active Q d) GA v s → R ≤ active q l (y v s)
  balance : ∀ (t : ZMod Q) (a b c : Fin d) (s : Tri (Fin e)) (r : Tri (Fin f)),
    x (t - 2^a.val) r + y (target - t - 2^b.val - 2^c.val) s +
      2^(key (a,s.1,r.1)).val + 2^(key (b,s.2.1,r.2.1)).val +
      2^(key (c,s.2.2,r.2.2)).val = n

variable {Q A B d e f : ℕ} {K : ℝ} {P P' : ℕ}

private def partner (n x : ZMod A) (s : Tri (Fin e)) : ZMod A :=
  n - x - 2^s.1.val - 2^s.2.1.val - 2^s.2.2.val

private theorem good_side (hA : GoodWheel K 0.00001 P d A e) (n : ZMod A) :
    ∃ x : ZMod A, Real.exp K ≤ active A e x ∧
      0.99999 ≤ prob (fun s : Tri (Fin e) => 1/2 ≤ active A e (partner n x s)) := by
  let : NeZero e := ⟨hA.dpos.ne'⟩
  obtain ⟨x,hx,hp⟩ := hA.choose_prod n
  refine ⟨x, ?_, ?_⟩
  · simpa only [active, hx, ite_true, Fintype.expect_const, mul_one] using hA.lower
  · refine (by norm_num : (0.99999:ℝ) ≤ 1 - 0.00001).trans (hp.trans_eq ?_)
    unfold prob partner
    refine expect_congr rfl fun i _ => ?_
    split_ifs <;> rfl

private def glue (ha : Q.Coprime A) (hb : (Q*A).Coprime B)
    (u : ZMod Q) (x : ZMod A) (y : ZMod B) : ZMod (Q*A*B) :=
  (ZMod.chineseRemainder hb).symm ((ZMod.chineseRemainder ha).symm (u,x),y)

private def join (ha : d.Coprime e) (hb : (d*e).Coprime f) :
    (Fin d × Fin e × Fin f) ≃ Fin (d*e*f) :=
  (Equiv.prodAssoc (Fin d) (Fin e) (Fin f)).symm.trans
    (((labelCRT ha).symm.prodCongr (Equiv.refl (Fin f))).trans (labelCRT hb).symm)

private theorem join_val (ha : d.Coprime e) (hb : (d*e).Coprime f)
    (a : Fin d) (s : Fin e) (r : Fin f) :
    join ha hb (a,s,r) = (labelCRT hb).symm ((labelCRT ha).symm (a,s),r) := rfl

private theorem glue_active (ha : Q.Coprime A) (hb : (Q*A).Coprime B)
    (hde : d.Coprime e) (hef : (d*e).Coprime f)
    (hp : 2^d ≡ 1 [MOD Q]) (hA : 2^e ≡ 1 [MOD A]) (hB : 2^f ≡ 1 [MOD B])
    (u : ZMod Q) (x : ZMod A) (y : ZMod B) :
    active (Q*A*B) (d*e*f) (glue ha hb u x y) = active Q d u * active A e x * active B f y := by
  rw [glue, active_prod hb hef (period_prod ha hp hA) hB, RingEquiv.apply_symm_apply,
    active_prod ha hde hp hA, RingEquiv.apply_symm_apply]

private theorem glue_balance (ha : Q.Coprime A) (hb : (Q*A).Coprime B)
    (hde : d.Coprime e) (hef : (d*e).Coprime f)
    (hp : 2^d ≡ 1 [MOD Q]) (hA : 2^e ≡ 1 [MOD A]) (hB : 2^f ≡ 1 [MOD B])
    (n : ZMod (Q*A*B)) (x : ZMod A) (y : ZMod B)
    (t : ZMod Q) (a b c : Fin d) (s : Tri (Fin e)) (r : Tri (Fin f)) :
    let t₀ := ZMod.chineseRemainder hb n
    let u := ZMod.chineseRemainder ha t₀.1
    glue ha hb (t - 2^a.val) x (partner t₀.2 y r) +
      glue ha hb (u.1 - t - 2^b.val - 2^c.val) (partner u.2 x s) y +
      2^(join hde hef (a,s.1,r.1)).val + 2^(join hde hef (b,s.2.1,r.2.1)).val +
      2^(join hde hef (c,s.2.2,r.2.2)).val = n := by
  dsimp only
  apply (ZMod.chineseRemainder hb).injective
  simp only [map_add, glue, RingEquiv.apply_symm_apply, join_val,
    labelCRT_pow_symm hb hef (period_prod ha hp hA) hB]
  apply Prod.ext
  · apply (ZMod.chineseRemainder ha).injective
    simp only [Prod.fst_add, map_add, RingEquiv.apply_symm_apply, labelCRT_pow_symm ha hde hp hA]
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, partner] <;> abel
  · simp only [Prod.snd_add, partner]
    abel

private theorem weight_floor {u v w : ℝ} (hu : 0.00000001 ≤ u) (hv : Real.exp K ≤ v)
    (hw : 1/2 ≤ w) : 0.000000005 * Real.exp K ≤ u*v*w := by
  have hp := Real.exp_pos K
  have hu₀ : 0 ≤ u := by linarith
  have hv₀ : 0 ≤ v := hp.le.trans hv
  calc
    _ = 0.00000001 * Real.exp K * (1/2) := by ring
    _ ≤ u*v*w := by gcongr

theorem layout (hp : 2^d ≡ 1 [MOD Q])
    (hA : GoodWheel K 0.00001 P d A e) (hB : GoodWheel K 0.00001 P' (d*e) B f)
    (ha : Q.Coprime A) (hb : (Q*A).Coprime B) (n : ZMod (Q*A*B)) :
    Nonempty (Layout (Q*A*B) (d*e*f) Q d e f n (0.000000005 * Real.exp K)) := by
  let t₀ := ZMod.chineseRemainder hb n
  let u := ZMod.chineseRemainder ha t₀.1
  obtain ⟨x,hx,px⟩ := good_side hA u.2
  obtain ⟨y,hy,py⟩ := good_side hB t₀.2
  have hde := hA.cop.symm
  have hef := hB.cop.symm
  have heq := glue_active ha hb hde hef hp hA.period hB.period
  refine ⟨⟨u.1, join hde hef, _, _, px, py, (fun t r => glue ha hb t x (partner t₀.2 y r)),
    (fun t s => glue ha hb t (partner u.2 x s) y), ?_, ?_, ?_⟩⟩
  · intro t r hr
    rw [heq]
    exact weight_floor hr.1 hx hr.2
  · intro t s hs
    rw [heq, mul_right_comm]
    exact weight_floor hs.1 hy hs.2
  · exact glue_balance ha hb hde hef hp hA.period hB.period n x y

end Five.Line.Edge
