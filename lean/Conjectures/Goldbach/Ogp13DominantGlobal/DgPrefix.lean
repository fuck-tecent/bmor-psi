import Conjectures.Goldbach.Ogp13DominantTail.OgQPre
import Conjectures.Goldbach.Anon13Eventual.ApElim
import Conjectures.Goldbach.Anon13Eventual.ApDecide

/- Adapted from Ogp13DominantTail.OgQPre, OgSequence and OgQHas in
   Goldbach.  A block of length k + (N + 1) suffices for the k initial
   values and the first N + 1 recurrence equations. -/
noncomputable section
namespace DG

open OG OG.Q AP.Q Primrec Finset

private def initC (x : Input × ℕ) : Cond :=
  let (P,l,r,d,c,v) := x.1
  let t := (cv 0).1
  let k := c.length
  andC (rootC (P,l,r,d) t) <|
  andC (allN k fun i => same (cmul (cc d) (cv (1+i))) (valC (co t) (v.getD i []))) <|
  allN (x.2+1) fun n =>
    same (cmul (cc d) (cv (1+(n+k)))) (csum ((List.range k).map fun i =>
      cmul (valC (co t) (c.getD i [])) (cv (1+(n+i)))))

private theorem pr_initC : Primrec initC := by
  have hx : Primrec (fun x : Input × ℕ => x.1.2) := snd.comp fst
  have hdcv := snd.comp (snd.comp hx)
  have hd := fst.comp hdcv
  have hcc := pr_cc.comp (pr_zcast.comp hd)
  have hc := fst.comp (snd.comp hdcv)
  have hv := snd.comp (snd.comp hdcv)
  have hk := list_length.comp hc
  have hlen : Primrec (fun x : Input × ℕ => x.2 + 1) := Primrec.succ.comp snd
  have hr := pr_rootC.comp (pair (fst.comp fst) (pair (fst.comp hx) (pair (fst.comp (snd.comp hx)) hd)))
    (const (cv 0).1)
  unfold initC
  refine pr_andC.comp hr (pr_andC.comp (pr_allN hk (Primrec₂.mk ?_))
    (pr_allN hlen (Primrec₂.mk ?_)))
  · exact pr_same.comp (pr_cmul.comp (hcc.comp fst) (pr_cv.comp (pr_add.comp (const 1) snd)))
      (pr_valC.comp (const (co (cv 0).1)) ((list_getD []).comp (hv.comp fst) snd))
  · refine pr_same.comp (pr_cmul.comp (hcc.comp fst)
      (pr_cv.comp (pr_add.comp (const 1) (pr_add.comp snd (hk.comp fst)))))
      (pr_csum.comp (list_map (list_range.comp (hk.comp fst)) (Primrec₂.mk ?_)))
    exact pr_cmul.comp
      (pr_valC.comp (const (co (cv 0).1)) ((list_getD []).comp (hc.comp (fst.comp fst)) snd))
      (pr_cv.comp (pr_add.comp (const 1) (pr_add.comp (snd.comp fst) snd)))

private theorem ce_span (e : Env) (k : ℕ) (f : ℕ → CP) :
    ce e (csum ((List.range k).map f)) = ∑ i ∈ range k, ce e (f i) := by
  rw [ce_csum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

private theorem sat_initC (e : Env) (P : List ℤ) (l r : ℤ) (d : ℕ) (c v : Data) (N : ℕ) :
    Sat e (initC ((P,l,r,d,c,v),N)) ↔
      Root P l r d (readAt e 0).re ∧
      (∀ i < c.length, (d : ℂ) * readSeq e i = OG.val (readAt e 0).re (v.getD i [])) ∧
      (∀ n < N+1, (d : ℂ) * readSeq e (n+c.length) =
        ∑ i ∈ range c.length, OG.val (readAt e 0).re (c.getD i []) * readSeq e (n+i)) := by
  simp only [initC, sat_andC, sat_rootC, sat_allN, sat_same, ce_span, ce_cmul, ce_cc,
    ce_cv, ce_valC, ce_co, Int.cast_natCast]
  rw [← ce_re e (cv 0), ce_cv]
  rfl

private def queryC (x : Input × ℕ) : Cond :=
  let k := x.1.2.2.2.2.1.length
  someV (0,1) <| someV (1,k+(x.2+1)) <|
    andC (initC x) (allN (x.2+1) fun i => nonneg (cv (1+i)))

private theorem pr_queryC : Primrec queryC := by
  have hk : Primrec (fun x : Input × ℕ => x.1.2.2.2.2.1.length) :=
    list_length.comp (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fst)))))
  have hn : Primrec (fun x : Input × ℕ => x.2 + 1) := Primrec.succ.comp snd
  unfold queryC
  refine pr_someV.comp (const (0,1)) <| pr_someV.comp (pair (const 1) (pr_add.comp hk hn)) <|
    pr_andC.comp pr_initC (pr_allN hn (Primrec₂.mk ?_))
  exact pr_nonneg.comp (pr_cv.comp (pr_add.comp (const 1) snd))

private theorem realize (e : Env) (k : ℕ) (α : ℝ) (u : ℕ → ℝ) :
    ∃ (X : Fin 1 → ℂ) (V : Fin k → ℂ),
      let e' := setV (setV e 0 1 X) 1 k V
      (readAt e' 0).re = α ∧ ∀ n < k, readSeq e' n = (u n : ℂ) := by
  let X : Fin 1 → ℂ := fun _ => α
  let V : Fin k → ℂ := fun i => u i.val
  refine ⟨X, V, ?_, ?_⟩
  · rw [readAt_before _ 1 k V 0 (by decide)]
    exact congrArg Complex.re (congrFun (readV_setV e 0 1 X) 0)
  · intro n hn
    exact congrFun (readV_setV _ 1 k V) ⟨n, hn⟩

private theorem init_eq {P : List ℤ} {l r : ℤ} {d : ℕ} {c v : Data} {α : ℝ}
    {u : ℕ → ℝ} {N : ℕ} {e : Env} (hun : ∀ x, Root P l r d x → x = α)
    (hd : 0 < d) (hu : Rec α d c v u) (hw : Sat e (initC ((P,l,r,d,c,v),N))) :
    ∀ n < N+1, readSeq e n = (u n : ℂ) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [sat_initC] at hw
  rw [hun _ hw.1] at hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    apply mul_left_cancel₀ hd'
    by_cases hi : n < c.length
    · exact (hw.2.1 n hi).trans (hu.1 n hi).symm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hi)
    rw [hw.2.2 m (by omega), hu.2]
    refine sum_congr rfl fun i h => ?_
    have hit := Nat.add_lt_add_left (mem_range.mp h) m
    rw [ih _ hit (hit.trans hn)]

theorem prefix_exists :
    ∃ test : OG.Input × ℕ → Bool, Computable test ∧
    ∀ (P : List ℤ) (l r : ℤ) (d : ℕ) (c v : OG.Data) (α : ℝ) (u : ℕ → ℝ),
      Irreducible (OG.poly P) → OG.Root P l r d α →
      (∀ x, OG.Root P l r d x → x = α) → 0 < d → 0 < c.length → v.length = c.length →
      OG.Rec α d c v u → ∀ N : ℕ, (test ((P,l,r,d,c,v),N) = true ↔ ∀ n ≤ N, 0 ≤ u n) := by
  refine ⟨fun x => checkC (queryC x), (pr_checkC.comp pr_queryC).to_comp, ?_⟩
  intro P l r d c v α u _ ha hun hd _ _ hu N
  simp only [checkC_iff, queryC, sat_someV, sat_andC, sat_allN, sat_nonneg, ce_cv]
  constructor
  · rintro ⟨X,V,hw,hpos⟩ n hn
    have h := hpos n (Nat.lt_succ_of_le hn)
    rw [← readSeq, init_eq hun hd hu hw n (Nat.lt_succ_of_le hn)] at h
    exact h
  · intro hpos
    obtain ⟨X,V,hα,hw⟩ := realize (fun _ => 0) (c.length+(N+1)) α u
    refine ⟨X,V,?_,?_⟩
    · rw [sat_initC, hα]
      refine ⟨ha, ?_, ?_⟩
      · intro i hi
        rw [hw i (by omega)]
        exact hu.1 i hi
      · intro n hn
        rw [hw (n+c.length) (by omega), hu.2]
        refine sum_congr rfl fun i hi => ?_
        rw [hw (n+i) (by have := mem_range.mp hi; omega)]
    · intro i hi
      rw [← readSeq, hw i (by omega)]
      exact hpos i (Nat.le_of_lt_succ hi)

end DG
end
