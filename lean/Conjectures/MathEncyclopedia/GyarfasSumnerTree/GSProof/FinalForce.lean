import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Batch
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Model

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Batch
open Limit

 


theorem finalForce {c : Ctx} {h : ℕ} (t : Tower c h) : t.FinalForce := by
  rintro i P W inc hp hw ⟨N,path⟩
  let a := fun l => size (i l :: P l)
  let b := fun l j => size (j :: W l j)
  let r := fun l => (Finset.range (i (l+1))).sup (b l)
  let s := Finset.range (h+1)
  let M := N + s.sup a + s.sup r
  have le : N ≤ M := by unfold M; omega
  have p (l) (hl : l ≤ h) : Fits (i l :: P l) M := by
    have : a l ≤ s.sup a := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
    exact fits (hp l) (this.trans (by unfold M; omega))
  have w (l) (hl : l < h) (j) (hj : j < i (l+1)) : Fits (j :: W l j) M := by
    have u : b l j ≤ r l := Finset.le_sup (f := b l) (Finset.mem_range.mpr hj)
    have v : r l ≤ s.sup r := Finset.le_sup (Finset.mem_range.mpr (by omega : l < h+1))
    exact fits (hw l j) ((u.trans v).trans (by unfold M; omega))
  have over (n) (hn : M ≤ n) : t.x n ∈ t.X M (t.r n) := t.nesting hn _ (t.mem n)
  obtain ⟨l,hl,step⟩ := t.force M i P inc p (by
    intro n x hx l u lu uh
    exact (t.stable M _ _ (p u uh) (p l (by omega)) n x hx _ _ (t.mem M)).trans
      (path M le l u lu uh))
  refine ⟨l,hl,?_⟩
  rintro j lt hi ⟨D,hd⟩
  have tw := w l hl j hi
  refine ⟨M,?_⟩
  intro e he n hn eq
  have hx := over n (he.trans hn.le)
  have fit : Fits [e] n := ⟨List.pairwise_singleton _ _,by simpa⟩
  have mem := (lands (t.valid n) fit (t.mem n)).1
  have hy : pick c (t.A e) (t.r n) (t.x n) ∈ t.X M (t.r n) :=
    t.nesting he _ (t.inside e _ mem)
  have meet := (t.stable M _ _ tw (p l hl.le) _ _ (over (M+D) (by omega)) _ _ hx).mp
    (hd (M+D) (by omega))
  unfold Tower.v at eq ⊢
  rw [eval_append] at eq ⊢
  exact step j lt hi _ tw _ _ hx _ hy meet eq

end GS.Batch
