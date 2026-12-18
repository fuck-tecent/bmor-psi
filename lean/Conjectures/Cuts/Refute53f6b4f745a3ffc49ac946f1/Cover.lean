import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Disks

/-!
Cover pairs of ratios by repeated bisection. A terminal region
either has an explicit separating inequality or can be discarded
by the energy, order or target-disk condition.
-/

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

def shift (dir : Bool) (w : ℕ) : ℤ :=
  if dir then ((w/2:ℕ):ℤ) else -((w/2:ℕ):ℤ)

theorem half_box {x : ℝ} {w : ℕ} (h : |x| ≤ w) (d : Bool)
    (hs : if d then 0 ≤ x else x ≤ 0) :
    |x-(shift d w:ℝ)| ≤ ((w-w/2:ℕ):ℝ) := by
  rw [Nat.cast_sub (by omega : w/2 ≤ w)]
  have h2 : (w/2:ℕ)*2 ≤ w := by omega
  have h3 : ((w/2:ℕ):ℝ)*2 ≤ w := by exact_mod_cast h2
  obtain ⟨h1,h4⟩ := abs_le.mp h
  cases d <;> simp only [shift,Bool.false_eq_true,↓reduceIte,Int.cast_neg,Int.cast_natCast] at hs ⊢ <;>
    apply abs_le.mpr <;> constructor <;> linarith

namespace Rect
variable (t : Rect)

def cut (axis dir : Bool) : Rect :=
  if axis then ⟨⟨t.c.re, t.c.im + shift dir t.y⟩,t.x,t.y-t.y/2⟩
  else ⟨⟨t.c.re+shift dir t.x,t.c.im⟩,t.x-t.x/2,t.y⟩

theorem belongs {u : ℂ} (h : t.has u) (axis dir : Bool)
    (hs : let a := if axis then (t.err u).im else (t.err u).re
          if dir then 0 ≤ a else a ≤ 0) :
    (t.cut axis dir).has u := by
  cases axis
  · refine ⟨?_,h.2⟩
    have he : ((t.cut false dir).err u).re = (t.err u).re - (shift dir t.x:ℝ) := by
      simp [err,cut,GI.val,liftC,sub_add_eq_sub_sub]
    rw [he]
    exact half_box h.1 dir hs
  refine ⟨h.1,?_⟩
  have he : ((t.cut true dir).err u).im = (t.err u).im - (shift dir t.y:ℝ) := by
    simp [err,cut,GI.val,liftC,sub_add_eq_sub_sub]
  rw [he]
  exact half_box h.2 dir hs

theorem either {u : ℂ} (h : t.has u) (axis : Bool) :
    (t.cut axis false).has u ∨ (t.cut axis true).has u := by
  rcases le_total (if axis then (t.err u).im else (t.err u).re) 0 with hl|hr
  · exact Or.inl (t.belongs h axis false hl)
  exact Or.inr (t.belongs h axis true hr)

theorem of_dist {w : ℕ} {c : GI} {u : ℂ} (h : displacement c u ≤ w) :
    (Rect.mk c w w).has u :=
  ⟨(Complex.abs_re_le_norm _).trans h,(Complex.abs_im_le_norm _).trans h⟩

end Rect

namespace Brick
variable (D : Brick)

def cut (i : ℕ) (dir : Bool) : Brick :=
  if i < 2 then ⟨D.a.cut (decide (i=1)) dir,D.b⟩
  else ⟨D.a,D.b.cut (decide (i=3)) dir⟩

theorem either {u v : ℂ} (h : D.has u v) (i : ℕ) :
    (D.cut i false).has u v ∨ (D.cut i true).has u v := by
  unfold cut
  split
  · exact (D.a.either h.1 (decide (i=1))).imp (fun l => ⟨l,h.2⟩) (fun r => ⟨r,h.2⟩)
  exact (D.b.either h.2 (decide (i=3))).imp (fun l => ⟨h.1,l⟩) (fun r => ⟨h.1,r⟩)

end Brick

namespace Stage
variable (T : Stage)

def start : Brick :=
  let t := Rect.mk T.origin T.initial T.initial
  if T.narrow then ⟨t,t⟩ else ⟨t.cut true true,t⟩

theorem beginning {u v : ℂ} (hu : T.close u) (hv : T.close v)
    (hi : T.narrow = false → 0 ≤ u.im) : T.start.has u v := by
  have ha := Rect.of_dist hu
  have hb := Rect.of_dist hv
  unfold start
  dsimp only
  split
  · exact ⟨ha,hb⟩
  next h =>
    refine ⟨Rect.belongs _ ha true true ?_,hb⟩
    have he := Bool.eq_false_iff.mpr h
    simp only [Rect.err,origin,he,Bool.false_eq_true,↓reduceIte,GI.zero_val,sub_zero,
      Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero]
    exact mul_nonneg denom_pos.le (hi he)

end Stage
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

theorem coord_bds {x : ℝ} {a b : ℤ} {w : ℕ} (h : |x-a| ≤ w) :
    (((a-b).natAbs-w:ℕ):ℝ)^2 ≤ (x-b)^2 ∧
    (x-b)^2 ≤ (((a-b).natAbs+w:ℕ):ℝ)^2 := by
  have he : ((a-b).natAbs:ℝ) = |(a:ℝ)-b| := by simp
  have hl : (((a-b).natAbs-w:ℕ):ℝ) ≤ |x-b| := by
    by_cases hc : w ≤ (a-b).natAbs
    · rw [Nat.cast_sub hc,he]
      have hi := abs_sub_le (a:ℝ) x b
      rw [abs_sub_comm (a:ℝ) x] at hi
      linarith
    rw [Nat.sub_eq_zero_of_le (by omega : (a-b).natAbs ≤ w),Nat.cast_zero]
    exact abs_nonneg _
  have hu : |x-b| ≤ (((a-b).natAbs+w:ℕ):ℝ) := by
    rw [Nat.cast_add,he]
    linarith [abs_sub_le x (a:ℝ) b]
  exact ⟨by simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hl 2,
    by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2⟩

namespace Rect
variable (t : Rect)

def nearSq (g : GI) := ((t.c.re-g.re).natAbs-t.x)^2+((t.c.im-g.im).natAbs-t.y)^2
def farSq (g : GI) := ((t.c.re-g.re).natAbs+t.x)^2+((t.c.im-g.im).natAbs+t.y)^2

theorem bounds {u : ℂ} (h : t.has u) (g : GI) :
    (t.nearSq g:ℝ) ≤ displacement g u ^ 2 ∧
    displacement g u ^ 2 ≤ (t.farSq g:ℝ) := by
  have h1 := coord_bds (x := ((denom:ℂ)*u).re) (a := t.c.re) (b := g.re) (w := t.x) h.1
  have h2 := coord_bds (x := ((denom:ℂ)*u).im) (a := t.c.im) (b := g.im) (w := t.y) h.2
  simp only [Nat.cast_add] at h1 h2
  simp only [displacement,nearSq,farSq,Nat.cast_add,Nat.cast_pow,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,← sq]
  exact ⟨add_le_add h1.1 h2.1,add_le_add h1.2 h2.2⟩

theorem above {u : ℂ} (h : t.has u) (ht : (t.y:ℤ) < t.c.im) : 0 < u.im := by
  have h1 := (abs_le.mp h.2).1
  have h2 : (t.y:ℝ) < t.c.im := by exact_mod_cast ht
  simp only [err,GI.val,liftC,Complex.sub_im,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
    zero_mul,add_zero] at h1
  exact pos_of_mul_pos_right (by linarith : 0 < (denom:ℝ)*u.im) denom_pos.le

end Rect
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

namespace Stage
variable (T : Stage)

def charge := lattice 922000 * denom

structure Eligible (S : Scene) : Prop where
  tested : S.Tested T.small
  left : T.Confined S.A
  right : T.Confined S.B
  first : T.close S.u
  second : T.close S.v
  upper : T.narrow = false → 0 ≤ S.u.im
  order : T.directed = false → displacement T.origin S.v ≤ displacement T.origin S.u
  charge : T.small = false → displacement T.origin S.u ^ 2 +
    displacement T.origin S.v ^ 2 ≤ (Stage.charge:ℝ)

def reaches (S : Scene) : Prop :=
  0 < T.goal ∧ displacement T.dest S.u ≤ T.goal ∧ (T.directed = true → 0 < S.v.im)

def outOfRange (D : Brick) : Bool :=
  (!T.small && decide (charge < D.a.nearSq T.origin + D.b.nearSq T.origin)) ||
  (!T.directed && decide (D.a.farSq T.origin < D.b.nearSq T.origin)) ||
  (decide (0 < T.goal) && decide (D.a.farSq T.dest ≤ T.goal^2) &&
    (!T.directed || decide ((D.b.y:ℤ) < D.b.c.im)))

variable {T : Stage}

theorem discard {S : Scene} (h : T.Eligible S) {D : Brick} (hd : D.inside S)
    (ho : T.outOfRange D = true) : T.reaches S := by
  have h1 := D.a.bounds hd.1 T.origin
  have h2 := D.b.bounds hd.2 T.origin
  simp only [outOfRange,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ho
  rcases ho with ((⟨hb,hc⟩|⟨hb,hc⟩)|⟨⟨hg,hc⟩,hp⟩)
  · have hn := (add_le_add h1.1 h2.1).trans (h.charge hb)
    have hm : (D.a.nearSq T.origin + D.b.nearSq T.origin:ℕ) ≤ charge := by exact_mod_cast hn
    exact (not_lt_of_ge hm hc).elim
  · have hn := (h2.1.trans (pow_le_pow_left₀ (norm_nonneg _) (h.order hb) 2)).trans h1.2
    have hm : D.b.nearSq T.origin ≤ D.a.farSq T.origin := by exact_mod_cast hn
    exact (not_lt_of_ge hm hc).elim
  refine ⟨hg,?_,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    exact (D.a.bounds hd.1 T.dest).2.trans (by exact_mod_cast hc)
  intro he
  exact D.b.above hd.2 (hp.resolve_left (by simp [he]))

def Verified : Prop := ∀ S : Scene, T.Eligible S → T.reaches S

end Stage
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

def Rect.agree (z t : Rect) : Bool :=
  decide (z.c.re=t.c.re) && decide (z.c.im=t.c.im) && decide (z.x=t.x) && decide (z.y=t.y)

theorem Rect.same {z t : Rect} (h : z.agree t = true) : z = t := by
  obtain ⟨⟨a,b⟩,p,q⟩ := z
  obtain ⟨⟨c,d⟩,r,s⟩ := t
  simp only [agree,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [h.1.1.1,h.1.1.2,h.1.2,h.2]

def Brick.agree (D E : Brick) : Bool := D.a.agree E.a && D.b.agree E.b

theorem Brick.same {D E : Brick} (h : D.agree E = true) : D = E := by
  obtain ⟨a,b⟩ := D
  obtain ⟨c,d⟩ := E
  simp only [agree,Bool.and_eq_true] at h
  rw [Rect.same h.1,Rect.same h.2]

inductive Tiling (T : Stage) where
  | skip
  | branch (i : ℕ) (l r : Tiling T)
  | known (D : Brick) (h : ∀ S, T.Eligible S → D.inside S → T.reaches S)

namespace Tiling
variable {T : Stage}

def leaf (w : Witness T) : Tiling T :=
  .known w.D fun _ h hd => (Stage.impossible hd h.left h.right h.tested w.accepted).elim

def check : Tiling T → Brick → Bool
  | .skip, D => T.outOfRange D
  | .branch i l r, D => l.check (D.cut i false) && r.check (D.cut i true)
  | .known E _, D => D.agree E

theorem covers (t : Tiling T) {D : Brick} (ht : t.check D = true) (S : Scene)
    (h : T.Eligible S) (hd : D.inside S) : T.reaches S := by
  induction t generalizing D with
  | skip => exact Stage.discard h hd ht
  | known E he =>
    have heq : D = E := Brick.same ht
    exact he S h (heq ▸ hd)
  | branch i l r hl hr =>
    rw [check,Bool.and_eq_true] at ht
    rcases D.either hd i with h1|h2
    · exact hl ht.1 h1
    exact hr ht.2 h2

def combine (D : Brick) (t : Tiling T) (ht : t.check D = true) : Tiling T :=
  .known D (t.covers ht)

theorem verify (t : Tiling T) (ht : t.check T.start = true) : T.Verified :=
  fun S h => t.covers ht S h (T.beginning h.first h.second h.upper)

end Tiling
end MaxTerm513
end
