import Conjectures.Goldbach.Anon13Eventual.ApPredDefs
import Conjectures.Goldbach.Anon13Eventual.ApAtoms
import Conjectures.Goldbach.Anon13Eventual.ApVec

/-! Finite enumeration of all relations between bounded power products. -/

namespace AP.Q
open Primrec

theorem pr_wordsN : Primrec₂ wordsN := by
  have h : Primrec₂ (fun M k => wordsN k M) := by
    refine nat_rec (g := fun M (t : ℕ × List (List ℕ)) =>
      (List.range (M + 1)).flatMap fun i => t.2.map (List.cons i))
      (const [[]]) (Primrec₂.mk ?_)
    refine list_flatMap (list_range.comp (succ.comp fst)) (Primrec₂.mk ?_)
    exact list_map (snd.comp (snd.comp fst)) (Primrec₂.mk (list_cons.comp (snd.comp fst) snd))
  exact h.swap

private theorem wordsN_succ (m M : ℕ) :
    wordsN (m+1) M = (List.range (M+1)).flatMap fun i => (wordsN m M).map (List.cons i) :=
  rfl

theorem mem_wordsN {m M : ℕ} {r : List ℕ} :
    r ∈ wordsN m M ↔ r.length = m ∧ ∀ j ∈ r, j ≤ M := by
  induction m generalizing r with
  | zero =>
    cases r <;> simp [wordsN]
  | succ m ih =>
    cases r <;> simp [wordsN_succ, List.mem_flatMap, List.mem_map, ih,
      and_comm, and_left_comm, and_assoc]

private def wordVal (m : ℕ) (r : List ℕ) (i : Fin m) : ℕ := r.getD i.val 0

private theorem word_bound {m M : ℕ} {r : List ℕ} (h : r ∈ wordsN m M) :
    ∀ i, wordVal m r i ≤ M := by
  obtain ⟨hl, hh⟩ := mem_wordsN.mp h
  intro i
  have hi : i.val < r.length := by rw [hl]; exact i.isLt
  rw [wordVal, List.getD_eq_getElem _ _ hi]
  exact hh _ (List.getElem_mem hi)

private theorem word_rep {m M : ℕ} (f : Fin m → ℕ) (hf : ∀ i, f i ≤ M) :
    ∃ r ∈ wordsN m M, wordVal m r = f := by
  refine ⟨List.ofFn f, mem_wordsN.mpr ⟨List.length_ofFn, ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    exact hf i
  · funext i
    rw [wordVal, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem pr_prodV : Primrec₂ prodV := by
  unfold prodV
  refine Primrec₂.mk (pr_cprod.comp (list_map (list_range.comp fst) (Primrec₂.mk ?_)))
  exact pr_cpow.comp (pr_getC.comp (fst.comp (snd.comp fst)) snd)
    (pr_getN.comp (snd.comp (snd.comp fst)) snd)

private theorem eval_prodV (e : Env) (m : ℕ) (w : Vec) (r : List ℕ) :
    ce e (prodV m (w,r)) = ∏ i, arr e m w i ^ wordVal m r i := by
  simp only [prodV, ce_cprod, List.map_map, Function.comp_def, ce_cpow]
  rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range, Finset.prod_range]
  rfl

theorem pr_relC : Primrec₂ relC := by
  unfold relC
  refine Primrec₂.mk ?_
  have hw : Primrec (fun x : (ℕ × ℕ) × Vec × Vec => wordsN x.1.1 x.1.2) :=
    pr_wordsN.comp (fst.comp fst) (snd.comp fst)
  refine pr_allC.comp (list_map hw (Primrec₂.mk ?_))
  refine pr_allC.comp (list_map (hw.comp fst) (Primrec₂.mk ?_))
  let T := ((((ℕ × ℕ) × Vec × Vec) × List ℕ) × List ℕ)
  have hm : Primrec (fun x : T => x.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  have hw' : Primrec (fun x : T => x.1.1.2.1) := fst.comp (snd.comp (fst.comp fst))
  have hu : Primrec (fun x : T => x.1.1.2.2) := snd.comp (snd.comp (fst.comp fst))
  have hp {v : T → Vec} (hv : Primrec v) :
      Primrec (fun x => same (prodV x.1.1.1.1 (v x, x.1.2)) (prodV x.1.1.1.1 (v x, x.2))) :=
    pr_same.comp (pr_prodV.comp hm (pair hv (snd.comp fst))) (pr_prodV.comp hm (pair hv snd))
  exact pr_orC.comp (pr_notC.comp (hp hw')) (hp hu)

theorem sat_relC (e : Env) (m M : ℕ) (w u : Vec) :
    Sat e (relC (m,M) (w,u)) ↔ closeRel (arr e m w) (arr e m u) M := by
  simp only [relC, sat_allC, List.forall_mem_map, sat_orC, sat_notC, sat_same,
    eval_prodV, ← imp_iff_not_or]
  constructor
  · intro h f g hf hg
    obtain ⟨r, hr, rfl⟩ := word_rep f hf
    obtain ⟨s, hs, rfl⟩ := word_rep g hg
    exact h r hr s hs
  · intro h r hr s hs
    exact h _ _ (word_bound hr) (word_bound hs)

end AP.Q
