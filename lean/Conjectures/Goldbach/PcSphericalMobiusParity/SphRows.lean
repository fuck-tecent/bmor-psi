import Conjectures.Goldbach.PcSphericalMobiusParity.SphFiber

open Finset Function SpherePC CycleBox
noncomputable section
namespace CheckDD

abbrev Row (r : ℕ) := Fin r → ℕ × ℕ
abbrev Label := ℤ × ℕ × ℕ

def lab (d : ℕ) (x y : ℕ) : Label := ((x:ℤ) - y,x % d,y % d)
def rowset (r a m : ℕ) := grid (fun _ : Fin r => Ico a (a+m) ×ˢ Ico a (a+m))
def pk {r} (d : ℕ) (z : Row r) := fun j => ((z j).1 % d,(z j).2 % d)
def tot {r} (z : Row r) := ∑ j, ((z j).1 - ((z j).2:ℤ))
def wk {r} (d : ℕ) (z : Row r) := (pk d z,tot z)
def mk {r} (d : ℕ) (π : Equiv.Perm (Fin r)) (z : Row r) (j : Fin r) :=
  lab d (z (π j)).1 (z j).2

variable {r : ℕ}

theorem mk_refine (s : Finset (Row r)) (d : ℕ) (π : Equiv.Perm (Fin r)) :
    Refines s (mk d π) (wk d) := by
  intro x _ y _ he
  have hu (j) := congrFun he j
  simp only [mk,lab,Prod.mk.injEq] at hu
  apply Prod.ext
  · change pk d y = pk d x
    funext j
    exact Prod.ext (by simpa [pk] using (hu (π.symm j)).2.1) (hu j).2.2
  · have h (z : Row r) : tot z = ∑ j, ((z (π j)).1 - ((z j).2:ℤ)) := by
      rw [tot,sum_sub_distrib,sum_sub_distrib,Equiv.sum_comp π (fun j => ((z j).1:ℤ))]
    exact (h y).trans ((sum_congr rfl fun j _ => (hu j).1).trans (h x).symm)

def ev (j : Fin r) : Fin (2*r) := ⟨2*j.val,by omega⟩
def od (j : Fin r) : Fin (2*r) := ⟨2*j.val+1,by omega⟩
def zip2 {α} (a b : Fin r → α) (i : Fin (2*r)) :=
  let j : Fin r := ⟨i.val/2,by omega⟩
  if i.val % 2 = 0 then a j else b j

theorem zip_ev {α} (a b : Fin r → α) (j : Fin r) : zip2 a b (ev j) = a j := by
  have h : (⟨(ev j).val/2,by have := (ev j).isLt; omega⟩ : Fin r) = j :=
    Fin.ext (by simp [ev])
  simpa [zip2,h,show (ev j).val % 2 = 0 by unfold ev;dsimp;omega]

theorem zip_od {α} (a b : Fin r → α) (j : Fin r) : zip2 a b (od j) = b j := by
  have h : (⟨(od j).val/2,by have := (od j).isLt; omega⟩ : Fin r) = j :=
    Fin.ext (by simp only [od];omega)
  simpa [zip2,h,show (od j).val % 2 ≠ 0 by unfold od;dsimp;omega]

theorem ev_od (i : Fin (2*r)) : ∃ j : Fin r, i = ev j ∨ i = od j := by
  refine ⟨⟨i.val/2,by omega⟩,?_⟩
  simp only [ev,od,Fin.ext_iff]
  omega

theorem total_split (x : W (2*r)) :
    total x = ∑ j : Fin r, (x (ev j) + x (od j)) := by
  let f : Fin r ⊕ Fin r → Fin (2*r) := Sum.elim ev od
  have hj : Injective f := by
    rintro (i|i) (j|j) <;> simp only [f,Sum.elim_inl,Sum.elim_inr,reduceCtorEq,
      Sum.inl.injEq,Sum.inr.injEq,ev,od,Fin.ext_iff] <;> omega
  have hs : Surjective f := by
    intro i
    obtain ⟨j,hj|hj⟩ := ev_od i
    · exact ⟨.inl j,hj.symm⟩
    · exact ⟨.inr j,hj.symm⟩
  let e := Equiv.ofBijective f ⟨hj,hs⟩
  rw [total,← e.sum_comp x,Fintype.sum_sum_type,sum_add_distrib]
  rfl

theorem second_eq (hr : 2 ≤ r) (x : W (2*r)) (j : Fin r) :
    second r hr x j = x (ev (finRotate r j)) + x (od j) := by
  letI : NeZero r := ⟨by omega⟩
  have hx : 2 * (finRotate r j).val = Nat.mod (2*j.val+2) (2*r) := by
    change _ = (2*j.val+2) % (2*r)
    rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < r by omega),
      show 2*j.val+2 = 2*(j.val+1) by omega,Nat.mul_mod_mul_left]
  unfold second od ev
  rw [add_comm]
  exact congrArg (· + _) (congrArg x (Fin.ext hx.symm))

end CheckDD
