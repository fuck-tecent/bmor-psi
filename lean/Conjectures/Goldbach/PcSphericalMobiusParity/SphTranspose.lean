import Conjectures.Goldbach.PcSphericalMobiusParity.SphRefine
import Conjectures.Goldbach.PcSphericalMobiusParity.SphMatch
import Conjectures.Goldbach.PcSphericalMobiusParity.SphPower
import Conjectures.Goldbach.PcSphericalMobiusParity.Projection

open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {h r : ℕ} {α β : Type}

theorem Chart.card {s : Finset α} {t : Finset β} (c : Chart s t) : s.card = t.card :=
  card_bij' (fun x _ => c.v x) (fun y _ => c.u y) c.onV c.onU c.uv c.vu

theorem Chart.avg {s : Finset α} {t : Finset β} (c : Chart s t) (f : α → ℝ) :
    mean s f = mean t (fun x => f (c.u x)) := by rw [mean,mean,c.card,c.sum]

theorem mean_prod (s : Finset α) (t : Finset β) (f : α × β → ℝ) :
    mean (s ×ˢ t) f = mean s (fun a => mean t (fun b => f (a,b))) := by
  simp only [mean,card_product,Nat.cast_mul,mul_inv,sum_product,← mul_sum,mul_assoc]

theorem mean_pi {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → Finset α) (f : ι → α → ℝ) :
    mean (grid t) (fun z => ∏ i, f i (z i)) = ∏ i, mean (t i) (f i) := by
  simp only [mean,grid,Fintype.card_piFinset,Nat.cast_prod,prod_mul_distrib,prod_inv_distrib,
    prod_univ_sum]

def multi (k : α → β) (v : Fin r → α) := fun j => k (v j)
def copies (f : α → ℝ) (v : Fin r → α) := ∏ j, f (v j)

theorem pr_cube [DecidableEq β] (s : Finset α) (k : α → β) (f : α → ℝ)
    (z : Fin r → α) :
    pr (cube s r) (multi k) (copies f) z = ∏ j, pr s k f (z j) := by
  have h : fiber (cube s r) (multi k) z = grid (fun j => fiber s k (z j)) := by
    ext w
    simp only [fiber,cube,mem_filter,mem,multi,funext_iff,forall_and]
  rw [pr,h]
  exact mean_pi _ (fun _ => f)

abbrev Mat (h r : ℕ) := Fin h → Row r
abbrev Box (h : ℕ) := Fin h → Finset ℕ

def rows (r : ℕ) (s t : Box h) (i : Fin h) : Finset (Row r) :=
  cube (s i ×ˢ t i) r
def cols (π : Equiv.Perm (Fin r)) (x : Mat h r) (j : Fin r) : Two h :=
  (fun i => (x i (π j)).1,fun i => (x i j).2)
def uncols (π : Equiv.Perm (Fin r)) (z : Fin r → Two h) : Mat h r :=
  fun i j => ((z (π.symm j)).1 i,(z j).2 i)

def matChart (s t : Box h) (π : Equiv.Perm (Fin r)) :
    Chart (grid (rows r s t)) (cube (grid s ×ˢ grid t) r) where
  u := uncols π
  v := cols π
  onU z hz := mem.mpr fun i => mem.mpr fun j => mem_product.mpr
    ⟨mem.mp (mem_product.mp (mem.mp hz (π.symm j))).1 i,
      mem.mp (mem_product.mp (mem.mp hz j)).2 i⟩
  onV x hx := mem.mpr fun j => mem_product.mpr
    ⟨mem.mpr fun i => (mem_product.mp (mem.mp (mem.mp hx i) (π j))).1,
      mem.mpr fun i => (mem_product.mp (mem.mp (mem.mp hx i) j)).2⟩
  uv x _ := by ext i j <;> simp [cols,uncols]
  vu y _ := by ext j i <;> simp [cols,uncols]

def pairChart (s : Finset α) (t : Finset β) (r : ℕ) :
    Chart (cube (s ×ˢ t) r) (cube s r ×ˢ cube t r) where
  u z := fun j => (z.1 j,z.2 j)
  v x := (fun j => (x j).1,fun j => (x j).2)
  onU z hz := mem.mpr fun j => mem_product.mpr
    ⟨mem.mp (mem_product.mp hz).1 j,mem.mp (mem_product.mp hz).2 j⟩
  onV x hx := mem_product.mpr
    ⟨mem.mpr fun j => (mem_product.mp (mem.mp hx j)).1,
      mem.mpr fun j => (mem_product.mp (mem.mp hx j)).2⟩
  uv _ _ := rfl
  vu _ _ := rfl

def matrixVal (π : Equiv.Perm (Fin r)) (A : Two h → ℝ) (x : Mat h r) :=
  ∏ j, A (cols π x j)

theorem matrix_mean (s t : Box h) (A : Two h → ℝ) (r : ℕ) :
    mean (grid (rows r s t)) (fun x =>
      matrixVal (finRotate r) A x * matrixVal (Equiv.refl (Fin r)) A x) =
      cycMean (grid s) (kernel (grid t) (fun x y => A (x,y))) r := by
  rw [(matChart s t (Equiv.refl (Fin r))).avg,(pairChart _ _ r).avg,mean_prod,cycMean]
  refine avg_congr fun x _ => ?_
  rw [show (∏ j, kernel (grid t) (fun x y => A (x,y)) (x j) (x (finRotate r j))) =
    mean (cube (grid t) r) (fun y => ∏ j, A (x j,y j) * A (x (finRotate r j),y j))
    from (mean_pi (fun _ : Fin r => grid t)
      (fun j y => A (x j,y) * A (x (finRotate r j),y))).symm]
  refine avg_congr fun y _ => ?_
  rw [matrixVal,matrixVal,mul_comm,← prod_mul_distrib]
  rfl

end CheckDD
