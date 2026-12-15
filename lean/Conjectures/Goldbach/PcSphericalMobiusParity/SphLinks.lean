import Conjectures.Goldbach.PcSphericalMobiusParity.SphTranspose

open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {h r d : ℕ} {π : Equiv.Perm (Fin r)} {s t : Box h} {V U : Finset (Fin h)}
  {f : Two h → ℝ}

def tags (d : ℕ) (V : Finset (Fin h)) (x : Two h) : Fin h → Label := tag d V x

def batch (s t : Box h) (d : ℕ) (V : Finset (Fin h)) (π : Equiv.Perm (Fin r))
    (f : Two h → ℝ) := matrixVal π (pr (grid s ×ˢ grid t) (tags d V) f)

def axisK (h d : ℕ) (π : Equiv.Perm (Fin r)) (_ : Fin h) := mk d π
def axisW (h d r : ℕ) (_ : Fin h) := @wk r d

theorem fixed_batch (π : Equiv.Perm (Fin r)) :
    fix (rows r s t) (axisK h d π) Vᶜ (batch s t d V π f) := by
  intro i hi x _ y _ he
  obtain ⟨ho,he⟩ := axis_iff.mp he
  unfold batch matrixVal
  exact prod_congr rfl fun j _ => pr_same (grid s ×ˢ grid t) (tags d V) f (y := cols π y j) (x := cols π x j) (by
    funext k
    by_cases hk : k = i
    · subst k
      simp only [tags,tag,ite_eq_right (mem_compl.mp hi)]
      exact congrFun he j
    · simp only [tags,tag,cols,ho _ hk])

def narrow (d : ℕ) (U : Finset (Fin h)) (x : Fin h → ℕ) :=
  fun i => if i ∈ U then x i % d else x i
def bucket (d : ℕ) (U : Finset (Fin h)) (z : Two h) := (narrow d U z.1,narrow d U z.2)
def delta (U : Finset (Fin h)) (z : Two h) := fun i =>
  if i ∈ U then (z.1 i:ℤ) - z.2 i else 0
def sumD (U : Finset (Fin h)) (z : Fin r → Two h) := ∑ j, delta U (z j)
def fullKey (d : ℕ) (U : Finset (Fin h)) (z : Fin r → Two h) :=
  (multi (bucket d U) z,sumD U z)

theorem delta_tot (z : Fin r → Two h) (i : Fin h) (hi : i ∈ U) :
    tot (uncols π z i) = sumD U z i := by
  simp only [tot,uncols,sumD,Finset.sum_apply,delta,hi,ite_true,sum_sub_distrib]
  rw [Equiv.sum_comp π.symm (fun j => ((z j).1 i:ℤ))]

theorem batch_high {g : Mat h r → ℝ}
    (hg : fix (rows r s t) (axisW h d r) U g) (π : Equiv.Perm (Fin r)) :
    stable (cube (grid s ×ˢ grid t) r) (fullKey d U) (fun z => g (uncols π z)) := by
  intro x hx y hy he
  have hu := (matChart s t π).onU
  refine fix_global hg (hu _ hx) (hu _ hy) ?_ ?_
  · intro i hi
    have h (j) := congrFun (congrArg Prod.fst he) j
    refine Prod.ext ?_ ?_
    · funext j
      have h1 := congrFun (congrArg Prod.fst (h (π.symm j))) i
      have h2 := congrFun (congrArg Prod.snd (h j)) i
      simpa only [axisW,wk,pk,uncols,fullKey,multi,bucket,narrow,hi,ite_true] using congrArg₂ Prod.mk h1 h2
    · change tot (uncols π y i) = tot (uncols π x i)
      rw [delta_tot y i hi,delta_tot x i hi]
      exact congrFun (congrArg Prod.snd he) i
  · intro i hi
    funext j
    have h (j) := congrFun (congrArg Prod.fst he) j
    have h1 := congrFun (congrArg Prod.fst (h (π.symm j))) i
    have h2 := congrFun (congrArg Prod.snd (h j)) i
    simpa only [uncols,fullKey,multi,bucket,narrow,hi,ite_false] using congrArg₂ Prod.mk h1 h2

def Pinned (s t : Box h) (V : Finset (Fin h)) :=
  ∀ i ∈ V, ∀ x ∈ s i ×ˢ t i, ∀ y ∈ s i ×ˢ t i, x = y

theorem batch_stable {g : Mat h r → ℝ} (hp : Pinned s t V)
    (hg : fix (rows r s t) (axisW h d r) U g)
    (ha : fix (rows r s t) (axisK h d π) (Vᶜ \ U) g) :
    stable (cube (grid s ×ˢ grid t) r) (multi (tags d V)) (fun z => g (uncols π z)) := by
  intro x hx y hy he
  have hu := (matChart s t π).onU
  have hk : fix (rows r s t) (axisK h d π) Vᶜ g := by
    intro i hi
    by_cases hh : i ∈ U
    · intro u hu' v hv' e
      obtain ⟨ho,e'⟩ := axis_iff.mp e
      refine hg i hh _ hu' _ hv' (axis_iff.mpr ⟨ho,?_⟩)
      exact mk_refine _ _ π _ (mem.mp hu' i) _ (mem.mp hv' i) e'
    · exact ha _ (mem_sdiff.mpr ⟨hi,hh⟩)
  refine fix_global hk (hu _ hx) (hu _ hy) ?_ ?_
  · intro i hi
    funext j
    have hh := congrFun (congrFun he j) i
    simpa only [show Nat.mod = (fun x y : ℕ => x % y) from rfl,axisK,mk,lab,matChart,uncols,Equiv.symm_apply_apply,multi,tags,tag,
      ite_eq_right (mem_compl.mp hi)] using hh
  · intro i hi
    funext j
    exact hp i (by simpa using hi) _ (mem.mp (mem.mp (hu _ hy) i) j)
      _ (mem.mp (mem.mp (hu _ hx) i) j)

end CheckDD
