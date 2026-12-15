import Conjectures.Goldbach.PcSphericalMobiusParity.Boxes

open Finset CarryGap PCDist
noncomputable section
namespace SpherePC

abbrev Mark (h : ℕ) := Fin h × Fin h

def alt (n : ℕ) := if n = 0 then 1 else n-1

theorem alt_ne (n : ℕ) : alt n ≠ n := by unfold alt; split <;> omega
theorem alt_le {n K : ℕ} (hn : n ≤ K) (hk : 1 ≤ K) : alt n ≤ K := by
  unfold alt; split <;> omega

def trial {h} (r : Fin h → ℕ) (u : Mark h) (i : Fin h) :=
  if i = u.1 ∨ i = u.2 then alt (r i) else r i

def stepSign (s : ℤ) (n : ℕ) : ℤ :=
  if s = 1 then (if n = 0 then 1 else -1) else (if n = 0 then -1 else 1)

theorem sign_abs (s : ℤ) (n : ℕ) : (stepSign s n).natAbs = 1 := by
  unfold stepSign; split_ifs <;> rfl

variable {h : ℕ}

structure Blocks (a : Cfg h) where
  A : Finset (Fin h)
  B : Finset (Fin h)
  ha : A ⊆ a.J
  hb : B ⊆ a.J
  away : ∀ i ∈ A ∪ B, 0 < i.val
  sep : Disjoint A B
  wa : h ≤ 200000*A.card
  wb : h ≤ 200000*B.card
  used : h ≤ (a.J \ (A ∪ B)).card + 3*(h/100000)

namespace Blocks
variable {a : Cfg h} (L : Blocks a)

def C := a.J \ (L.A ∪ L.B)
def marks := L.A ×ˢ L.B

theorem sub : L.C ⊆ a.J := sdiff_subset
theorem inside {u : Mark h} (hu : u ∈ L.marks) : u.1 ∈ L.A ∧ u.2 ∈ L.B :=
  mem_product.mp hu
theorem distinct {u v : Mark h} (hu : u ∈ L.marks) (hv : v ∈ L.marks) : u.1 ≠ v.2 :=
  fun e => disjoint_left.mp L.sep (L.inside hu).1 (e.symm ▸ (L.inside hv).2)
theorem pos {u : Mark h} (hu : u ∈ L.marks) : 0 < u.1.val ∧ 0 < u.2.val :=
  ⟨L.away _ (mem_union_left _ (L.inside hu).1),L.away _ (mem_union_right _ (L.inside hu).2)⟩
theorem zero {u : Mark h} (hu : u ∈ L.marks) (r : Fin h → ℕ) (hp : 0 < h) :
    trial r u ⟨0,hp⟩ = r ⟨0,hp⟩ := by
  have := L.pos hu
  unfold trial; split <;> simp_all only [Fin.ext_iff]; omega

theorem trial_inj {r : Fin h → ℕ} {u v : Mark h} (hu : u ∈ L.marks)
    (hv : v ∈ L.marks) (he : trial r u = trial r v) : u = v := by
  apply Prod.ext
  · by_contra hn
    have h1 := congrFun he u.1
    simp only [trial,true_or,ite_true,hn,L.distinct hu hv,or_self,ite_false] at h1
    exact alt_ne _ h1
  · by_contra hn
    have h2 := congrFun he u.2
    have hx := (L.distinct hv hu).symm
    simp only [trial,or_true,ite_true,hn,hx,or_self,ite_false] at h2
    exact alt_ne _ h2

end Blocks

namespace Cfg
variable (a : Cfg h)

theorem trial_ok {r} (hr : r ∈ grid a.mdl.plans) (u : Mark h) :
    trial r u ∈ grid a.mdl.plans := by
  apply a.valid_iff.mpr
  intro i
  unfold trial
  split
  · exact alt_le (a.valid hr i) a.hk
  · exact a.valid hr i

def move (σ : Fin h → ℤ) (r w : Fin h → ℕ) (i : Fin h) :=
  orient a.b (σ i) (a.len r i - 1 - w i)

def dest (σ r w) := value a.b (a.move σ r w)

theorem move_lt {r w} (σ) (hw : w ∈ grid (a.mdl.digits r)) (i) :
    a.move σ r w i < a.b := by
  have h1 : w i < a.len r i := mem_range.mp (mem.mp hw i)
  have h2 := a.len_le r i
  exact orient_lt _ (by omega)

theorem dest_lt {r w} (σ) (hw : w ∈ grid (a.mdl.digits r)) : a.dest σ r w < a.b^h :=
  value_lt _ _ (a.move_lt σ hw)

def jump (σ : Fin h → ℤ) (r : Fin h → ℕ) (i : Fin h) : ℤ :=
  (a.d:ℤ) * stepSign (σ i) (r i) * (a.b:ℤ)^i.val

def shift (σ r) (u : Mark h) := a.jump σ r u.1 + a.jump σ r u.2

def diff (σ r) (u v : Mark h) := a.shift σ r v - a.shift σ r u

theorem move_change (σ) {r : Fin h → ℕ} (hr : r ∈ grid a.mdl.plans) (u : Mark h)
    {w} (hw : w ∈ grid (a.mdl.digits (trial r u))) (hw' : w ∈ grid (a.mdl.digits r))
    (i) (hi : i = u.1 ∨ i = u.2) :
    (a.move σ (trial r u) w i:ℤ) =
      a.move σ r w i + (a.d:ℤ) * stepSign (σ i) (r i) := by
  have h1 : w i < a.len (trial r u) i := mem_range.mp (mem.mp hw i)
  have h2 : w i < a.len r i := mem_range.mp (mem.mp hw' i)
  have h3 := a.len_le r i
  have h4 := a.len_le (trial r u) i
  have hx := (a.mdl.s i).rel (a.valid (a.trial_ok hr u) i)
  have hy := (a.mdl.s i).rel (a.valid hr i)
  have hl : a.len (trial r u) i + a.d * alt (r i) = a.len r i + a.d * r i := by
    rw [← show trial r u i = alt (r i) by simp [trial,hi]]
    exact hx.trans hy.symm
  unfold move orient stepSign
  unfold alt at hl
  rcases a.hd with e|e <;> rw [e] at hl ⊢ <;> split_ifs at * <;>
    simp only [Nat.cast_one,Nat.cast_ofNat,mul_one,mul_neg] <;> omega

theorem dest_trial (σ) {r} (hr : r ∈ grid a.mdl.plans) {u : Mark h} (hu : u.1 ≠ u.2)
    {w} (hw : w ∈ grid (a.mdl.digits (trial r u))) (hw' : w ∈ grid (a.mdl.digits r)) :
    (a.dest σ (trial r u) w:ℤ) = a.dest σ r w + a.shift σ r u := by
  rw [dest,dest,value,value]
  push_cast
  rw [← sub_eq_iff_eq_add',← sum_sub_distrib]
  have h1 (i) : (a.move σ (trial r u) w i:ℤ) * (a.b:ℤ)^i.val -
      a.move σ r w i * (a.b:ℤ)^i.val =
      (if i = u.1 then a.jump σ r i else 0) + (if i = u.2 then a.jump σ r i else 0) := by
    by_cases h : i = u.1 ∨ i = u.2
    · rw [a.move_change σ hr u hw hw' i h]
      rcases h with h|h
      · simp only [h,hu,ite_true,ite_false,jump]; ring
      · simp only [h,hu.symm,ite_true,ite_false,jump]; ring
    · have e : a.move σ (trial r u) w i = a.move σ r w i := by
        simp only [move,len,trial,ite_eq_right h]
      simp [e,not_or.mp h]
  simp only [h1,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,shift]

end Cfg
end SpherePC
