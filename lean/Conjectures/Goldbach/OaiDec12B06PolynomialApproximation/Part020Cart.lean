import Mathlib.Tactic.Abel
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part020Fiber

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Cx.Cart
section

/-!
# Fiber sequences and homotopy cartesian squares

* `FiberSeq f g H` for a sequence X → Y → Z with nullhomotopy H
  and `fiber.lift` a quasi-isomorphism. Long exact sequence.
* `IsCart t l r b` (top, left, right, bottom): strictly commuting
  square which is homotopy cartesian (row-fibers quasi-isomorphic).
  Flipping, pasting, cubes; Mayer–Vietoris sequence.
* `fiber.triple`: long exact sequence of three fibers.
-/

section
noncomputable section

open Function
universe u v w s u' v' w' s'

namespace OAI.NumberTheory.Transcendence.Cx

variable {A : Cx.{u}} {B : Cx.{v}} {C : Cx.{w}} {D : Cx.{s}}
  {A' : Cx.{u'}} {B' : Cx.{v'}} {C' : Cx.{w'}} {D' : Cx.{s'}}
  {R : Type*} [Ring R] {i j : ℤ}

section
variable {f : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (B))}

lemma Hom.Qiso.acyclic_iff (h : f.Qiso) : A.Acyclic ↔ B.Acyclic :=
  forall_congr' fun i => (Equiv.ofBijective _ (h i)).subsingleton_congr

lemma qiso_iff_square {f' : (OAI.NumberTheory.Transcendence.Cx.Hom (A') (B'))} {a : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (A'))} {b : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (B'))}
    (sq : f'.comp a = b.comp f) (ha : a.Qiso) (hb : b.Qiso) :
    f.Qiso ↔ f'.Qiso := by
  constructor
  · intro h; apply ha.cancel_right; rw [sq]; exact hb.comp h
  · intro h; apply hb.cancel_left; rw [← sq]; exact h.comp ha

def Hom.Qiso.equiv (hf : f.Qiso) (i : ℤ) : A.H i ≃+ B.H i :=
  AddEquiv.ofBijective _ (hf i)

lemma Hom.Qiso.equiv_apply (hf : f.Qiso) (x : A.H i) : hf.equiv i x = f.H i x := rfl

end

/-! ## Fiber sequences -/

/-- Homotopy fiber sequence. -/
structure FiberSeq (f : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (B))) (g : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (C))) (H : Homotopy (g.comp f) 0) : Prop where
  qiso : (fiber.lift f H).Qiso

section
variable {f : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (B))} {g : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (C))} {H : Homotopy (g.comp f) 0}

namespace FiberSeq

def δ (s : FiberSeq f g H) ⦃i j⦄ (h : i+1=j) : C.H i →+ A.H j :=
  (s.qiso.equiv j).symm.toAddMonoidHom.comp (fiber.δ g h)

variable (s : FiberSeq f g H)

lemma lift_δ (h : i+1=j) (x : C.H i) :
    (fiber.lift f H).H j (s.δ h x) = fiber.δ g h x :=
  (s.qiso.equiv j).apply_symm_apply _

lemma les : LES f.H g.H s.δ where
  left i j h x := by
    nth_rw 1 [← fiber.π_lift f H, Hom.comp_H, AddMonoidHom.comp_apply, (fiber.les g).left h]
    simp_rw [Set.mem_range, ← s.lift_δ, (s.qiso j).1.eq_iff]
  mid i x := by
    rw [(fiber.les g).mid i, ← fiber.π_lift f H, Hom.comp_H, AddMonoidHom.coe_comp,
      (s.qiso i).2.range_comp]
  right i j h x := by
    rw [← (s.qiso j).1.eq_iff, s.lift_δ, map_zero]
    exact (fiber.les g).right h x

lemma δ_smul [A.Scalar R] [B.Scalar R] [C.Scalar R]
    (hf : f.Linear R) (hg : g.Linear R) (hH : H.Linear R)
    (h : i+1=j) (r : R) (z : C.H i) :
    s.δ h (r • z) = r • s.δ h z := by
  have : Fact (g.Linear R) := ⟨hg⟩
  apply (s.qiso j).1
  rw [(fiber.linear_lift hf hH).H_smul, s.lift_δ, s.lift_δ, fiber.δ_smul]

lemma δ_cl (h : i+1=j) {z : C.E i} (hz : C.Cycle z)
    {x : A.E j} (hx : A.Cycle x)
    (rel : (fiber g).Bdry (fiber.mk 0 (-C.reindex (by omega) z) - (fiber.lift f H).f j x)) :
    s.δ h (C.cl z) = A.cl x := by
  apply (s.qiso j).1
  rw [s.lift_δ, fiber.δ_cl h hz, Hom.H_cl _ hx]
  exact (cl_eq_cl (fiber.cycle_δ_mk h hz) (hx.map _)).mpr rel

variable {f' : (OAI.NumberTheory.Transcendence.Cx.Hom (A') (B'))} {g' : (OAI.NumberTheory.Transcendence.Cx.Hom (B') (C'))} {H' : Homotopy (g'.comp f') 0}
  (s' : FiberSeq f' g' H')
  (a : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (A'))) (b : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (B'))) (c : (OAI.NumberTheory.Transcendence.Cx.Hom (C) (C')))
  (l : f'.comp a = b.comp f)
  (r : g'.comp b = c.comp g)
  (t : ∀ i x, H'.s i (a.f i x) = c.f _ (H.s i x))
include l r t

lemma lift_naturality :
    (fiber.lift f' H').comp a = (fiber.map b c r).comp (fiber.lift f H) := by
  apply Cx.Hom.ext; intro i x; apply Cx.fiber.ext
  · exact congrArg (fun u => u.f i x) l
  · exact t i x

lemma naturality (h : i+1=j) (x : C.H i) :
    s'.δ h (c.H i x) = a.H j (s.δ h x) := by
  apply (s'.qiso j).1
  rw [s'.lift_δ, fiber.naturality b c r,
    ← AddMonoidHom.comp_apply _ (a.H j), ← Hom.comp_H,
    lift_naturality a b c l r t, Hom.comp_H, AddMonoidHom.comp_apply, s.lift_δ]

lemma maps : s.les.Maps s'.les a.H b.H c.H where
  comm_f _ := by rw [← Hom.comp_H, ← Hom.comp_H, l]
  comm_g _ := by rw [← Hom.comp_H, ← Hom.comp_H, r]
  comm_δ _ _ h := AddMonoidHom.ext (s.naturality s' a b c l r t h)

lemma iff_of_qiso (ha : a.Qiso) (hb : b.Qiso) (hc : c.Qiso) :
    FiberSeq f g H ↔ FiberSeq f' g' H' := by
  have e := qiso_iff_square (lift_naturality a b c l r t) ha (fiber.qiso_map r hb hc)
  exact ⟨fun m => ⟨e.mp m.qiso⟩, fun m => ⟨e.mpr m.qiso⟩⟩

end FiberSeq

lemma fiber.fiberSeq (g : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (C))) : FiberSeq (π g) g (homotopy g) :=
  ⟨Hom.qiso_id⟩

lemma fiber.fiberSeq_δ (g : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (C))) (h : i+1=j) :
    (fiberSeq g).δ h = fiber.δ g h := by
  ext x
  have := (fiberSeq g).lift_δ h x
  exact (by simpa using show (Hom.id _).H j _ = _ from this)

lemma ShortExact.fiberSeq (m : ShortExact f g) :
    FiberSeq f g (Homotopy.ofEq m.comp_eq_zero) :=
  ⟨m.qiso_toFiber⟩

lemma ShortExact.fiberSeq_δ (m : ShortExact f g) (h : i+1=j) :
    m.fiberSeq.δ h = m.δ h := by
  ext x
  apply (m.fiberSeq.qiso j).1
  rw [m.fiberSeq.lift_δ]
  exact (m.toFiber_δ h x).symm

end

/-! ## Cartesian squares -/

/-- A strictly commuting homotopy cartesian square. -/
structure IsCart (t : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (B))) (l : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (C))) (r : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (D))) (b : (OAI.NumberTheory.Transcendence.Cx.Hom (C) (D))) : Prop where
  comm : r.comp t = b.comp l
  qiso : (fiber.map l r comm.symm).Qiso

variable {t : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (B))} {l : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (C))} {r : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (D))} {b : (OAI.NumberTheory.Transcendence.Cx.Hom (C) (D))}

namespace fiber
variable (sq : b.comp l = r.comp t)

/-- Swap iterated fibers. -/
def swap (sq : b.comp l = r.comp t) :
    (OAI.NumberTheory.Transcendence.Cx.Hom (fiber (map l r sq)) (fiber (map t b sq.symm))) where
  f _ := {
    toFun := fun x => mk (mk (fst (fst x)) (fst (snd x))) (mk (snd (fst x)) (-snd (snd x)))
    map_zero' := by apply Cx.fiber.ext <;> (try apply Cx.fiber.ext) <;> (try apply Cx.prod.ext) <;> simp
    map_add' := by intros; apply Cx.fiber.ext <;> (try apply Cx.fiber.ext) <;> (try apply Cx.prod.ext) <;> simp; exact add_comm _ _ }
  comm _ _ := by
    apply Cx.fiber.ext <;> (try apply Cx.fiber.ext) <;> (try apply Cx.prod.ext) <;> simp
    abel

@[simp] lemma swap_f_apply (x : (fiber (map l r sq)).E i) :
    (swap sq).f i x =
      mk (mk (fst (fst x)) (fst (snd x))) (mk (snd (fst x)) (-snd (snd x))) := rfl

@[simp] lemma swap_swap : (swap sq.symm).comp (swap sq) = Hom.id _ := by
  apply Cx.Hom.ext; intro i x; apply Cx.fiber.ext <;> simp

lemma qiso_swap : (swap sq).Qiso :=
  Hom.qiso_of_bijective _ fun i => by
    have hl : LeftInverse ((swap sq.symm).f i) ((swap sq).f i) :=
      fun x => congrArg (fun u => u.f i x) (swap_swap sq)
    have hr : RightInverse ((swap sq.symm).f i) ((swap sq).f i) :=
      fun x => congrArg (fun u => u.f i x) (swap_swap sq.symm)
    exact ⟨hl.injective, hr.surjective⟩

end fiber

namespace IsCart

lemma flip (m : IsCart t l r b) : IsCart l t b r :=
  ⟨m.comm.symm, fiber.acyclic_iff.mp
    ((fiber.qiso_swap m.comm.symm).acyclic_iff.mp (fiber.acyclic_iff.mpr m.qiso))⟩

lemma of_vert (sq : r.comp t = b.comp l) (hl : l.Qiso) (hr : r.Qiso) :
    IsCart t l r b :=
  ⟨sq, fiber.qiso_map _ hl hr⟩

lemma of_horiz (sq : r.comp t = b.comp l) (ht : t.Qiso) (hb : b.Qiso) :
    IsCart t l r b :=
  (of_vert sq.symm ht hb).flip

lemma horiz_iff (m : IsCart t l r b) : t.Qiso ↔ b.Qiso :=
  fiber.acyclic_iff.symm.trans (m.qiso.acyclic_iff.trans fiber.acyclic_iff)

lemma vert_iff (m : IsCart t l r b) : l.Qiso ↔ r.Qiso := m.flip.horiz_iff

section
variable {l' : (OAI.NumberTheory.Transcendence.Cx.Hom (C) (C'))} {r' : (OAI.NumberTheory.Transcendence.Cx.Hom (D) (D'))} {b' : (OAI.NumberTheory.Transcendence.Cx.Hom (C') (D'))}

set_option maxHeartbeats 1800000 in
lemma paste_vert (m : IsCart t l r b) (n : IsCart b l' r' b') :
    IsCart t (l'.comp l) (r'.comp r) b' :=
  ⟨by rw [Hom.comp_assoc, m.comm, ← Hom.comp_assoc, n.comm, Hom.comp_assoc],
   by
    have h := n.qiso.comp m.qiso
    rw [fiber.map_comp] at h
    exact h⟩

lemma cancel_bottom (p : IsCart t (l'.comp l) (r'.comp r) b') (n : IsCart b l' r' b')
    (sq : r.comp t = b.comp l) : IsCart t l r b :=
  ⟨sq, n.qiso.cancel_left (by rw [fiber.map_comp]; exact p.qiso)⟩

lemma cancel_top (p : IsCart t (l'.comp l) (r'.comp r) b') (m : IsCart t l r b)
    (sq : r'.comp b = b'.comp l') : IsCart b l' r' b' :=
  ⟨sq, m.qiso.cancel_right (by rw [fiber.map_comp]; exact p.qiso)⟩

end

section
variable {t' : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (B'))} {b' : (OAI.NumberTheory.Transcendence.Cx.Hom (D) (D'))} {r' : (OAI.NumberTheory.Transcendence.Cx.Hom (B') (D'))}

set_option maxHeartbeats 1800000 in
lemma paste_horiz (m : IsCart t l r b) (n : IsCart t' r r' b') :
    IsCart (t'.comp t) l r' (b'.comp b) :=
  (m.flip.paste_vert n.flip).flip

lemma cancel_right (p : IsCart (t'.comp t) l r' (b'.comp b)) (n : IsCart t' r r' b')
    (sq : r.comp t = b.comp l) : IsCart t l r b :=
  (p.flip.cancel_bottom n.flip sq.symm).flip

lemma cancel_left (p : IsCart (t'.comp t) l r' (b'.comp b)) (m : IsCart t l r b)
    (sq : r'.comp t' = b'.comp r) : IsCart t' r r' b' :=
  (p.flip.cancel_top m.flip sq.symm).flip

end
end IsCart

section
variable {t' : (OAI.NumberTheory.Transcendence.Cx.Hom (A') (B'))} {l' : (OAI.NumberTheory.Transcendence.Cx.Hom (A') (C'))} {r' : (OAI.NumberTheory.Transcendence.Cx.Hom (B') (D'))} {b' : (OAI.NumberTheory.Transcendence.Cx.Hom (C') (D'))}
  {α : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (A'))} {β : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (B'))} {γ : (OAI.NumberTheory.Transcendence.Cx.Hom (C) (C'))} {ε : (OAI.NumberTheory.Transcendence.Cx.Hom (D) (D'))}
  (T : β.comp t = t'.comp α) (L : γ.comp l = l'.comp α)
  (R' : ε.comp r = r'.comp β) (S : ε.comp b = b'.comp γ)

namespace fiber

lemma cube_sides (w : r.comp t = b.comp l) (w' : r'.comp t' = b'.comp l') :
    (map r r' R').comp (map t t' T) = (map b b' S).comp (map l l' L) := by
  apply Cx.Hom.ext; intro i x; apply Cx.fiber.ext
  · exact congrArg (fun f => f.f i (fst x)) w
  · exact congrArg (fun f => f.f _ (snd x)) w'

include L R' in
lemma cube_rows (w : r.comp t = b.comp l) (w' : r'.comp t' = b'.comp l') :
    (map γ ε S.symm).comp (map l r w.symm) =
      (map l' r' w'.symm).comp (map α β T.symm) :=
  cube_sides _ _ _ _ L R'

end fiber

variable (α β γ ε) in
/-- Comparison across a cube with quasi-isomorphic vertices. -/
lemma isCart_iff_of_cube (T : β.comp t = t'.comp α) (L : γ.comp l = l'.comp α)
    (R' : ε.comp r = r'.comp β) (S : ε.comp b = b'.comp γ)
    (w : r.comp t = b.comp l) (w' : r'.comp t' = b'.comp l')
    (a : α.Qiso) (u : β.Qiso) (v : γ.Qiso) (d : ε.Qiso) :
    IsCart t l r b ↔ IsCart t' l' r' b' := by
  have h := qiso_iff_square (fiber.cube_rows T L R' S w w').symm
    (fiber.qiso_map _ a u) (fiber.qiso_map _ v d)
  exact ⟨fun m => ⟨w', h.mp m.qiso⟩, fun m => ⟨w, h.mpr m.qiso⟩⟩

open fiber in
lemma cube_cart_iff (w : r.comp t = b.comp l) (w' : r'.comp t' = b'.comp l') :
    IsCart (map t t' T) (map l l' L) (map r r' R') (map b b' S) ↔
    IsCart (map α β T.symm) (map l r w.symm) (map l' r' w'.symm) (map γ ε S.symm) := by
  have h := cube_sides T L R' S w w'
  have h' := cube_rows T L R' S w w'
  have k : (map _ _ h').comp (fiber.swap T) = (fiber.swap S).comp (map _ _ h.symm) := by
    apply Cx.Hom.ext; intro i x; apply Cx.fiber.ext <;> apply Cx.fiber.ext <;> simp
  have e := qiso_iff_square k (qiso_swap T) (qiso_swap S)
  exact ⟨fun m => ⟨h'.symm, e.mp m.qiso⟩, fun m => ⟨h, e.mpr m.qiso⟩⟩

namespace IsCart
open fiber

lemma fibers (m : IsCart t l r b) (m' : IsCart t' l' r' b') :
    IsCart (map t t' T) (map l l' L) (map r r' R') (map b b' S) :=
  (cube_cart_iff T L R' S m.comm m'.comm).mpr
    (of_vert (cube_rows T L R' S m.comm m'.comm).symm m.qiso m'.qiso)

lemma iff_of_fibers (M : IsCart (map t t' T) (map l l' L) (map r r' R') (map b b' S))
    (w : r.comp t = b.comp l) (w' : r'.comp t' = b'.comp l') :
    IsCart t l r b ↔ IsCart t' l' r' b' :=
  have e := ((cube_cart_iff _ _ _ _ w w').mp M).vert_iff
  ⟨fun m => ⟨w', e.mp m.qiso⟩, fun m => ⟨w, e.mpr m.qiso⟩⟩

end IsCart
end

/-! ## Mayer–Vietoris -/

namespace MV

def diff (r : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (D))) (b : (OAI.NumberTheory.Transcendence.Cx.Hom (C) (D))) : (OAI.NumberTheory.Transcendence.Cx.Hom (B.prod C) (D)) :=
  r.comp (prod.π₁ _ _) - b.comp (prod.π₂ _ _)

@[simp] lemma diff_f (r : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (D))) (b : (OAI.NumberTheory.Transcendence.Cx.Hom (C) (D))) (x : (B.prod C).E i) :
    (diff r b).f i x = r.f i (prod.fst x) - b.f i (prod.snd x) := rfl

lemma diff_H (r : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (D))) (b : (OAI.NumberTheory.Transcendence.Cx.Hom (C) (D))) (x : (B.prod C).H i) :
    (diff r b).H i x =
      r.H i ((prod.π₁ _ _).H i x) - b.H i ((prod.π₂ _ _).H i x) := by simp [diff]

lemma linear_diff [B.Scalar R] [C.Scalar R] [D.Scalar R] (hr : r.Linear R) (hb : b.Linear R) :
    (diff r b).Linear R := by
  intro i s x; simp [hr.map_smul, hb.map_smul, smul_sub]

lemma diff_lift : (diff r b).comp (prod.lift t l) = r.comp t - b.comp l := rfl

lemma zero (sq : r.comp t = b.comp l) : (diff r b).comp (prod.lift t l) = 0 := by
  rw [diff_lift, sq, sub_self]

open fiber

def map (sq : r.comp t = b.comp l) : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (fiber (diff r b))) :=
  lift _ (Homotopy.ofEq (zero sq))

@[simp] lemma map_f (sq : r.comp t = b.comp l) (x : A.E i) :
    (map sq).f i x = fiber.mk (prod.mk (t.f i x) (l.f i x)) 0 := rfl

private def pivot (sq : r.comp t = b.comp l) :
    (OAI.NumberTheory.Transcendence.Cx.Hom (fiber (fiber.map l r sq.symm)) (fiber (map sq))) where
  f _ := {
    toFun := fun x => fiber.mk (fst (fst x))
      (fiber.mk (prod.mk (snd (fst x)) (fst (snd x))) (-snd (snd x)))
    map_zero' := by apply Cx.fiber.ext <;> (try apply Cx.fiber.ext) <;> (try apply Cx.prod.ext) <;> simp
    map_add' := by intros; apply Cx.fiber.ext <;> (try apply Cx.fiber.ext) <;> (try apply Cx.prod.ext) <;> simp; exact add_comm _ _ }
  comm _ _ := by apply Cx.fiber.ext <;> (try apply Cx.fiber.ext) <;> (try apply Cx.prod.ext) <;> simp; abel

private lemma bijective_pivot (sq : r.comp t = b.comp l) (i : ℤ) :
    Bijective ((pivot sq).f i) := by
  let g (x : (fiber (map sq)).E i) : (fiber (fiber.map l r sq.symm)).E i :=
    fiber.mk (fiber.mk (fst x) (prod.fst (fst (snd x))))
      (fiber.mk (prod.snd (fst (snd x))) (-snd (snd x)))
  have hl : LeftInverse g ((pivot sq).f i) := by intro; apply Cx.fiber.ext <;> (try apply Cx.fiber.ext) <;> (try apply Cx.prod.ext) <;> simp [pivot, g]
  have hr : RightInverse g ((pivot sq).f i) := by intro; apply Cx.fiber.ext <;> (try apply Cx.fiber.ext) <;> (try apply Cx.prod.ext) <;> simp [pivot, g]
  exact ⟨hl.injective, hr.surjective⟩

lemma isCart_iff (sq : r.comp t = b.comp l) :
    IsCart t l r b ↔ (map sq).Qiso := by
  rw [← acyclic_iff, ← (Hom.qiso_of_bijective _ (bijective_pivot sq)).acyclic_iff, acyclic_iff]
  exact ⟨fun m => m.qiso, fun h => ⟨sq, h⟩⟩

end MV

namespace IsCart
open MV

lemma mv (m : IsCart t l r b) :
    FiberSeq (prod.lift t l) (diff r b) (Homotopy.ofEq (zero m.comm)) :=
  ⟨(isCart_iff m.comm).mp m⟩

lemma of_shortExact (s : ShortExact (prod.lift t l) (diff r b)) : IsCart t l r b := by
  have sq := s.comp_eq_zero
  rw [diff_lift, sub_eq_zero] at sq
  exact (isCart_iff sq).mpr s.qiso_toFiber

/-- Mayer–Vietoris boundary (difference map is right minus bottom). -/
def δ (m : IsCart t l r b) ⦃i j⦄ (h : i+1=j) : D.H i →+ A.H j := m.mv.δ h

lemma δ_of_shortExact (m : IsCart t l r b) (s : ShortExact (prod.lift t l) (diff r b))
    (h : i+1=j) : m.δ h = s.δ h := s.fiberSeq_δ h

variable (m : IsCart t l r b)

lemma les : LES (prod.lift t l).H (diff r b).H m.δ := m.mv.les

lemma δ_smul [A.Scalar R] [B.Scalar R] [C.Scalar R] [D.Scalar R]
    (ht : t.Linear R) (hl : l.Linear R) (hr : r.Linear R) (hb : b.Linear R)
    (h : i+1=j) (s : R) (x : D.H i) :
    m.δ h (s • x) = s • m.δ h x :=
  m.mv.δ_smul (prod.linear_lift ht hl) (linear_diff hr hb) (by intro; simp) h s x

private lemma lift_eq (x : A.H i) :
    prod.HEquiv B C i ((prod.lift t l).H i x) = (t.H i x, l.H i x) := by
  rw [prod.HEquiv_apply, ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Hom.comp_H, ← Hom.comp_H, prod.π₁_lift, prod.π₂_lift]

lemma left_exact (h : i+1=j) (x : A.H j) :
    t.H j x = 0 ∧ l.H j x = 0 ↔ ∃ z, m.δ h z = x := by
  rw [← Set.mem_range, ← m.les.left h,
    ← (prod.HEquiv B C j).injective.eq_iff (a := (prod.lift t l).H j x),
    lift_eq, map_zero]
  rw [Prod.ext_iff]; rfl

include m in
lemma mid_exact (x : B.H i) (y : C.H i) :
    r.H i x = b.H i y ↔ ∃ z, t.H i z = x ∧ l.H i z = y := by
  obtain ⟨z, hz⟩ := (prod.HEquiv B C i).surjective (x, y)
  rw [prod.HEquiv_apply, Prod.mk.injEq] at hz
  obtain ⟨rfl,rfl⟩ := hz
  rw [← sub_eq_zero, ← diff_H, m.les.mid, Set.mem_range]
  exact exists_congr fun _ => by
    rw [← (prod.HEquiv B C i).injective.eq_iff, lift_eq, prod.HEquiv_apply, Prod.mk.injEq]

lemma right_exact (h : i+1=j) (z : D.H i) :
    m.δ h z = 0 ↔ ∃ x y, r.H i x - b.H i y = z := by
  rw [m.les.right h, Set.mem_range]
  simp_rw [diff_H]
  constructor
  · rintro ⟨_, h⟩; exact ⟨_, _, h⟩
  · rintro ⟨x, y, rfl⟩
    obtain ⟨z, hz⟩ := (prod.HEquiv B C i).surjective (x, y)
    rw [prod.HEquiv_apply, Prod.mk.injEq] at hz
    obtain ⟨rfl,rfl⟩ := hz
    exact ⟨z,rfl⟩

include m in
lemma joint_inj (h : i+1=j) (hD : Subsingleton (D.H i)) {x y : A.H j}
    (e : t.H j x = t.H j y) (k : l.H j x = l.H j y) : x = y := by
  obtain ⟨z, hz⟩ := (m.left_exact h (x-y)).mp (by simp [e,k])
  rw [← sub_eq_zero, ← hz, hD.elim z 0, map_zero]

lemma naturality
    {t' : (OAI.NumberTheory.Transcendence.Cx.Hom (A') (B'))} {l' : (OAI.NumberTheory.Transcendence.Cx.Hom (A') (C'))} {r' : (OAI.NumberTheory.Transcendence.Cx.Hom (B') (D'))} {b' : (OAI.NumberTheory.Transcendence.Cx.Hom (C') (D'))}
    (m' : IsCart t' l' r' b')
    (α : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (A'))) (β : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (B'))) (γ : (OAI.NumberTheory.Transcendence.Cx.Hom (C) (C'))) (ε : (OAI.NumberTheory.Transcendence.Cx.Hom (D) (D')))
    (T : β.comp t = t'.comp α) (L : γ.comp l = l'.comp α)
    (R' : ε.comp r = r'.comp β) (S : ε.comp b = b'.comp γ)
    (h : i+1=j) (z : D.H i) :
    m'.δ h (ε.H i z) = α.H j (m.δ h z) := by
  refine m.mv.naturality m'.mv α (prod.map β γ) ε ?_ ?_ (by simp) h z
  · apply Cx.Hom.ext; intro n x; apply Cx.prod.ext
    · exact congrArg (fun f => f.f n x) T.symm
    · exact congrArg (fun f => f.f n x) L.symm
  · apply Cx.Hom.ext; intro n x; simp
    exact congrArg₂ (· - ·)
      (congrArg (fun f => f.f n (prod.fst x)) R'.symm)
      (congrArg (fun f => f.f n (prod.snd x)) S.symm)

lemma flip_δ (h : i+1=j) (z : D.H i) : m.flip.δ h z = -m.δ h z := by
  have e := m.flip.mv.naturality m.mv (Hom.id _)
    (prod.lift (prod.π₂ _ _) (prod.π₁ _ _)) (-Hom.id _)
    rfl (by apply Cx.Hom.ext; intro i x; simp) (by simp) h z
  simpa [δ] using e.symm

lemma δ_via_columns (h : i+1=j) (z : D.H i) (a : (fiber l).H j)
    (eq : (fiber.map t b m.comm).H j a = fiber.δ r h z) :
    m.δ h z = (fiber.π l).H j a := by
  obtain rfl : i = j-1 := by omega
  obtain ⟨z,hz,rfl⟩ := cl_surj z
  obtain ⟨a,ha,rfl⟩ := cl_surj a
  rw [Hom.H_cl _ ha, fiber.δ_cl _ hz,
    cl_eq_cl (ha.map _) (fiber.cycle_δ_mk h hz)] at eq
  obtain ⟨x,hx⟩ := eq
  rw [fiber.ext_iff] at hx
  simp at hx
  rw [Hom.H_cl _ ha]
  refine m.mv.δ_cl h hz (ha.map _) ?_
  refine ⟨-fiber.mk (prod.mk (fiber.fst x) (fiber.snd a)) (fiber.snd x), ?_⟩
  apply Cx.fiber.ext <;> (try apply Cx.prod.ext) <;> simp
  · exact hx.1
  · exact ((fiber.cycle_iff a).mp ha).2.symm
  · rw [sub_eq_iff_eq_add.mp hx.2]
    abel

end IsCart

/-! ## Squares in fiber sequences -/

section

variable {f : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (B))} {g : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (C))} {f' : (OAI.NumberTheory.Transcendence.Cx.Hom (A') (B'))} {g' : (OAI.NumberTheory.Transcendence.Cx.Hom (B') (C'))}
  (a : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (A'))) (u : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (B'))) (c : (OAI.NumberTheory.Transcendence.Cx.Hom (C) (C')))
  (L : f'.comp a = u.comp f) (S : g'.comp u = c.comp g)

include L S

lemma FiberSeq.isCart_iff {H : Homotopy (g.comp f) 0} {H' : Homotopy (g'.comp f') 0}
    (s : FiberSeq f g H) (s' : FiberSeq f' g' H')
    (k : ∀ i x, H'.s i (a.f i x) = c.f _ (H.s i x)) :
    IsCart g u c g' ↔ a.Qiso := by
  have e := qiso_iff_square (lift_naturality a u c L S k).symm s.qiso s'.qiso
  exact ⟨fun m => e.mpr m.qiso, fun h => ⟨S.symm,e.mp h⟩⟩

lemma ShortExact.isCart_right_iff (s : ShortExact f g) (s' : ShortExact f' g') :
    IsCart g u c g' ↔ a.Qiso :=
  FiberSeq.isCart_iff a u c L S s.fiberSeq s'.fiberSeq (by simp)

omit L in
lemma fiber.isCart_π_iff :
    IsCart (π g) (map u c S) u (π g') ↔ c.Qiso := by
  rw [ShortExact.isCart_right_iff (c.shift _) _ _ (map_ι u c S).symm (π_map u c S)
    (shortExact g) (shortExact g'), Hom.qiso_shift]

lemma FiberSeq.isCart_left_iff {H : Homotopy (g.comp f) 0} {H' : Homotopy (g'.comp f') 0}
    (s : FiberSeq f g H) (s' : FiberSeq f' g' H')
    (k : ∀ i x, H'.s i (a.f i x) = c.f _ (H.s i x)) :
    IsCart f a u f' ↔ c.Qiso := by
  rw [← fiber.isCart_π_iff u c S]
  exact isCart_iff_of_cube (fiber.lift f H) (Hom.id _) (fiber.lift f' H') (Hom.id _)
    rfl (lift_naturality a u c L S k) rfl rfl L.symm (fiber.π_map u c S).symm
    s.qiso Hom.qiso_id s'.qiso Hom.qiso_id

lemma ShortExact.isCart_left_iff (s : ShortExact f g) (s' : ShortExact f' g') :
    IsCart f a u f' ↔ c.Qiso :=
  FiberSeq.isCart_left_iff a u c L S s.fiberSeq s'.fiberSeq (by simp)

lemma ShortExact.fiber_maps (s : ShortExact f g) (s' : ShortExact f' g') :
    ShortExact (fiber.map f f' L.symm) (fiber.map g g' S.symm) where
  inj i _ _ e := fiber.ext (s.inj _ (congrArg fiber.fst e)) (s'.inj _ (congrArg fiber.snd e))
  exact i x := by
    constructor
    · intro e
      rw [fiber.ext_iff] at e
      obtain ⟨y, hy⟩ := (s.exact i (fiber.fst x)).mp e.1
      obtain ⟨z, hz⟩ := (s'.exact _ (fiber.snd x)).mp e.2
      exact ⟨fiber.mk y z, fiber.ext hy hz⟩
    · rintro ⟨_,rfl⟩
      exact fiber.ext (s.zero _) (s'.zero _)
  surj i x := by
    obtain ⟨y, hy⟩ := s.surj i (fiber.fst x)
    obtain ⟨z, hz⟩ := s'.surj _ (fiber.snd x)
    exact ⟨fiber.mk y z, fiber.ext hy hz⟩

end

/-! ## The long exact sequence of a triple -/

namespace fiber

variable {f : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (B))} {g : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (C))} {p : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (C))}
  (w : g.comp f = p)

namespace Triple

def left (w : g.comp f = p) : (OAI.NumberTheory.Transcendence.Cx.Hom (fiber f) (fiber p)) := map (Hom.id _) g (by rw [w]; rfl)
def right (w : g.comp f = p) : (OAI.NumberTheory.Transcendence.Cx.Hom (fiber p) (fiber g)) := map f (Hom.id _) (by rw [w]; rfl)

def null (w : g.comp f = p) : Homotopy ((right w).comp (left w)) 0 where
  s _ := {
    toFun := fun x => mk (snd x) 0
    map_zero' := by apply Cx.fiber.ext <;> (try apply Cx.fiber.ext) <;> (try apply Cx.prod.ext) <;> simp
    map_add' := by intros; apply Cx.fiber.ext <;> (try apply Cx.fiber.ext) <;> (try apply Cx.prod.ext) <;> simp }
  s_d _ _ := by
    apply Cx.fiber.ext <;> (try apply Cx.fiber.ext) <;> (try apply Cx.prod.ext) <;> simp [right,left]

lemma cart : IsCart (right w) (π p) (π g) f :=
  ((isCart_π_iff f (Hom.id _) (by simpa using w)).mpr Hom.qiso_id).flip

lemma seq : FiberSeq (left w) (right w) (null w) := by
  refine ⟨(cart w).qiso.cancel_left ?_⟩
  exact Hom.qiso_id

lemma δ_eq (h : i+1=j) (x : (fiber g).H i) :
    (seq w).δ h x = δ f h ((π g).H i x) := by
  have e := (seq w).naturality (fiberSeq f) (Hom.id _) (π p) (π g)
    rfl (cart w).comm.symm (fun _ _ => rfl) h x
  simpa only [Hom.id_H, AddMonoidHom.id_apply, fiberSeq_δ] using e.symm

end Triple

/-- The fiber triple long exact sequence. -/
lemma triple : LES
    (map (Hom.id _) g (show p.comp _ = g.comp f by rw [w]; rfl)).H
    (map f (Hom.id _) (show g.comp f = (Hom.id _).comp p by rw [w]; rfl)).H
    (fun _ _ h => (δ f h).comp ((π g).H _)) := by
  have eq : (fun ⦃i j⦄ (h : i+1=j) => (δ f h).comp ((π g).H _)) =
      (Triple.seq w).δ := by
    funext i j h
    exact AddMonoidHom.ext (fun x => (Triple.δ_eq w h x).symm)
  rw [eq]
  exact (Triple.seq w).les

end fiber
end OAI.NumberTheory.Transcendence.Cx

end
end
end
