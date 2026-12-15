import Conjectures.Goldbach.PcSphericalMobiusParity.SphResidue

open Finset Function SpherePC CycleBox
noncomputable section
namespace CheckDD

variable {d a m : ℕ} {r : ℕ} {z : Row r}

def offset (d a m v w : ℕ) : ℤ :=
  ((v-a) % d:ℕ) - (((w-a) % d:ℕ):ℤ) - (d:ℤ) * ((size d a m w:ℤ)-1)

theorem pack_eq {x} (hx : x ∈ cyc (lens d a m z)) (i j : Fin r) :
    ((pack d a m z x i).1:ℤ) - (pack d a m z x j).2 =
      offset d a m (z i).1 (z j).2 + (d:ℤ) * ((x (ev i) + x (od j) : ℕ):ℤ) := by
  have h := (cyc_mem hx j).2
  unfold pack put offset
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  ring

theorem map_one (hd : d = 1 ∨ d = 2) (hz : z ∈ rowset r a m)
    {x y} (hx : x ∈ cyc (lens d a m z)) (hy : y ∈ cyc (lens d a m z))
    (π : Equiv.Perm (Fin r)) (j : Fin r) :
    mk d π (pack d a m z y) j = mk d π (pack d a m z x) j ↔
      y (ev (π j)) + y (od j) = x (ev (π j)) + x (od j) := by
  have he := (mem_filter.mp (pack_mem hd hz hy).1).2.trans
    (mem_filter.mp (pack_mem hd hz hx).1).2.symm
  have e1 := congrArg Prod.fst (congrFun he (π j))
  have e2 := congrArg Prod.snd (congrFun he j)
  dsimp only [pk] at e1 e2
  have hn : (d:ℤ) ≠ 0 := by omega
  simp only [mk,lab,Prod.mk.injEq,e1,e2,and_true,pack_eq hx,pack_eq hy,add_right_inj,mul_right_inj' hn,Nat.cast_inj]

theorem pack_tot {x} (hx : x ∈ cyc (lens d a m z)) :
    tot (pack d a m z x) = (∑ j, offset d a m (z j).1 (z j).2) + (d:ℤ) * total x := by
  rw [total_split,Nat.cast_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => pack_eq hx j j

theorem row_gap {hr : 2 ≤ r} {q : ℝ} (h : CycleGap r hr q)
    (hd : d = 1 ∨ d = 2) (hm : 4 ≤ m) (a : ℕ) :
    Gap (rowset r a m) (mk d (Equiv.refl (Fin r))) (mk d (finRotate r)) (wk d) q := by
  refine chart_gap h (mk_refine _ _ _) (mk_refine _ _ _) (p := pk d)
    (fun _ _ _ _ e => congrArg Prod.fst e) ?_
  intro z hz
  obtain ⟨h1,h2⟩ := length_ok hd hm z a
  refine ⟨_,h1,h2,chart hd hz,?_,?_,?_⟩
  · intro x hx y hy
    rw [funext_iff,funext_iff]
    exact forall_congr' (fun j => map_one hd hz hx hy _ j)
  · intro x hx y hy
    rw [funext_iff,funext_iff]
    exact forall_congr' (fun j => by
      rw [second_eq,second_eq]; exact map_one hd hz hx hy _ j)
  · intro x hx y hy
    have he := (mem_filter.mp (pack_mem hd hz hy).1).2.trans
      (mem_filter.mp (pack_mem hd hz hx).1).2.symm
    have hn : (d:ℤ) ≠ 0 := by omega
    change wk d (pack d a m z y) = wk d (pack d a m z x) ↔ _
    simp only [wk,Prod.mk.injEq,he,true_and,pack_tot hx,pack_tot hy,add_right_inj,
      mul_right_inj' hn,Nat.cast_inj]

end CheckDD
