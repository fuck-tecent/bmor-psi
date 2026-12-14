import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.OdBridge
import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.OdIter
import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.OdMatrix
import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.OdSearch
import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.SzLists
import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.SzActive

namespace Od13
open Finset

def Decomposition : Prop := (by
  classical
  exact
    let val := fun (α : ℂ) (u : List ℤ) => ∑ i ∈ Finset.range u.length, ((List.getD u i 0 : ℤ) : ℂ)*α^i
    let poly := fun (u : List ℤ) => ∑ i ∈ Finset.range u.length, Polynomial.C ((List.getD u i 0 : ℤ) : ℚ)*Polynomial.X^i
    ∃ alg : List ℤ × ℕ × List (List ℤ) × List (List ℤ) → List ℕ × List (ℕ × ℕ), Computable alg ∧
    ∀ (P : List ℤ) (d : ℕ) (c v : List (List ℤ)) (α : ℂ) (u : ℕ → ℂ),
    Irreducible (poly P) → val α P = 0 → 0 < d → 0 < c.length → v.length = c.length →
    (∀ i < c.length, (d : ℂ)*u i = val α (List.getD v i [])) →
    (∀ n, (d : ℂ)*u (n+c.length) = ∑ i ∈ Finset.range c.length, val α (List.getD c i []) * u (n+i)) →
    let out := alg (P,d,c,v)
    (∀ p ∈ out.2, 0 < p.2) ∧ ∀ n, (u n = 0 ↔ n ∈ out.1 ∨ ∃ p ∈ out.2, ∃ j : ℕ, n = p.1+p.2*j))

theorem solve : Decomposition := by
  classical
  obtain ⟨alg,hcomp,hzero⟩ := SkolemLists.of_active Sz13.active
  let obs (x : Inp) := min (k x.1) (dim x)
  have hp : Primrec obs := Primrec.nat_min.comp (pr_k.comp Primrec.fst) pr_dim
  obtain ⟨z,hinit,hstep,hy⟩ := iterate_exists dim obs system init pr_dim hp pr_system pr_init
  let y (x : Inp) (n : ℕ) := ∑ i ∈ range (obs x), z x n i * z x n i
  let m (x : Inp) := dim x * dim x
  have he (x : Inp) := matrix_rec (dim x) (obs x) (min_le_right _ _) (Nat.succ_pos _)
    (z x) (system x) (hstep x)
  obtain ⟨f,hf,hspec⟩ := search m (Primrec.nat_mul.comp pr_dim pr_dim) y hy he
  refine ⟨fun x => alg (f x), hcomp.comp hf, ?_⟩
  intro P d c v α u hir hz hd hc _hv hi hu
  let x : Inp := (P,d,c,v)
  obtain ⟨hlen,hvlen,hs,hs'⟩ := hspec x
  obtain ⟨a,ha,ha'⟩ := he x
  rw [ha] at ha'
  rw [hlen] at hs'
  have hm : 0 < m x := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hrec := extend_rec (m x) hm (y x) a (f x).1 ha hlen ha' hs'
  obtain ⟨hl,hper⟩ := hzero (f x).1 (f x).2 (y x) (hlen.symm ▸ hm)
    (hvlen.trans hlen.symm) (by dsimp only; rw [hlen]; exact ⟨hs,hrec⟩)
  refine ⟨hl, fun n => Iff.trans ?_ (hper n)⟩
  have hc' : obs x = k P :=
    min_eq_left (le_trans (Nat.le_mul_of_pos_right (k P) hc) (Nat.le_succ _))
  unfold y
  rw [hc']
  exact bridge hir hz hd hc hi hu (z x) (hinit x) (hstep x) n

end Od13
