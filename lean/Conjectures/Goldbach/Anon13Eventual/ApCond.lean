import Conjectures.Goldbach.Anon13Eventual.ApCondDefs
import Conjectures.Goldbach.Anon13Eventual.ApSign

namespace AP.Q
open Primrec

theorem pr_topC {α : Type} [Primcodable α] : Primrec (fun _ : α => topC) :=
  const _

theorem pr_botC {α : Type} [Primcodable α] : Primrec (fun _ : α => botC) :=
  const _

theorem pr_atom : Primrec₂ atom :=
  list_cons.comp (list_cons.comp Primrec.id (const [])) (const [])

theorem pr_orC : Primrec₂ orC := list_append

theorem pr_andC : Primrec₂ andC := by
  unfold andC
  refine Primrec₂.mk (list_flatMap fst (Primrec₂.mk ?_))
  exact list_map (snd.comp fst) (Primrec₂.mk (list_append.comp (snd.comp fst) snd))

theorem pr_allC : Primrec allC :=
  list_foldr Primrec.id (const topC) (h := fun _ x => andC x.1 x.2)
    (Primrec₂.mk (pr_andC.comp (fst.comp snd) (snd.comp snd)))

theorem pr_anyC : Primrec anyC :=
  list_foldr Primrec.id (const botC) (h := fun _ x => orC x.1 x.2)
    (Primrec₂.mk (pr_orC.comp (fst.comp snd) (snd.comp snd)))

theorem pr_notC : Primrec notC := by
  unfold notC
  apply pr_allC.comp
  refine list_map Primrec.id (Primrec₂.mk ?_)
  refine list_flatMap snd (Primrec₂.mk ?_)
  refine list_flatMap (const [(0 : ℤ), 1, -1]) (Primrec₂.mk ?_)
  exact Primrec.ite (Primrec.eq.comp snd (snd.comp (snd.comp fst))) (const botC)
    (pr_atom.comp (fst.comp (snd.comp fst)) snd)

theorem sat_topC (e : Env) : Sat e topC := by
  simp [Sat, topC, Holds]

theorem sat_botC (e : Env) : ¬ Sat e botC := by
  simp [Sat, botC]

theorem sat_atom (e : Env) (p : MP) (t : ℤ) : Sat e (atom p t) ↔ sg (ev e p) = t := by
  simp [Sat, atom, Holds]

theorem sat_orC (e : Env) (p q : Cond) : Sat e (orC p q) ↔ Sat e p ∨ Sat e q := by
  simp only [Sat, orC, List.mem_append, or_and_right, exists_or]

theorem sat_andC (e : Env) (p q : Cond) : Sat e (andC p q) ↔ Sat e p ∧ Sat e q := by
  have ha (c d : Clause) : Holds e (c ++ d) ↔ Holds e c ∧ Holds e d := by
    simp only [Holds, List.mem_append, or_imp, forall_and]
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
    exact ⟨⟨c,hc,((ha c d).mp h).1⟩, d,hd,((ha c d).mp h).2⟩
  · rintro ⟨⟨c,hc,h⟩,d,hd,h'⟩
    exact ⟨c ++ d, List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨d,hd,rfl⟩⟩,
      (ha c d).mpr ⟨h,h'⟩⟩

theorem sat_allC (e : Env) (ps : List Cond) : Sat e (allC ps) ↔ ∀ p ∈ ps, Sat e p := by
  induction ps with
  | nil => simp [allC, sat_topC]
  | cons p ps ih =>
    change Sat e (andC p (allC ps)) ↔ _
    rw [sat_andC, ih, List.forall_mem_cons]

theorem sat_anyC (e : Env) (ps : List Cond) : Sat e (anyC ps) ↔ ∃ p ∈ ps, Sat e p := by
  induction ps with
  | nil => simp [anyC, sat_botC]
  | cons p ps ih =>
    change Sat e (orC p (anyC ps)) ↔ _
    rw [sat_orC, ih]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

private theorem sat_flatMap {α : Type} (e : Env) (l : List α) (f : α → Cond) :
    Sat e (l.flatMap f) ↔ ∃ x ∈ l, Sat e (f x) := by
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨x,hx,hcx⟩ := List.mem_flatMap.mp hc
    exact ⟨x,hx,c,hcx,h⟩
  · rintro ⟨x,hx,c,hc,h⟩
    exact ⟨c,List.mem_flatMap.mpr ⟨x,hx,hc⟩,h⟩

private theorem sat_neg_atom (e : Env) (t : MP × ℤ) :
    Sat e ([(0 : ℤ), 1, -1].flatMap fun s => if s = t.2 then botC else atom t.1 s) ↔
      sg (ev e t.1) ≠ t.2 := by
  rw [sat_flatMap]
  constructor
  · rintro ⟨s,_,h⟩
    by_cases hs : s = t.2
    · rw [ite_eq_left hs] at h
      exact (sat_botC e h).elim
    rw [ite_eq_right hs, sat_atom] at h
    exact h ▸ hs
  · intro h
    refine ⟨sg (ev e t.1), ?_, ?_⟩
    · rcases sg_cases (ev e t.1) with hs | hs | hs <;> simp [hs]
    · rw [ite_eq_right h, sat_atom]

theorem sat_notC (e : Env) (p : Cond) : Sat e (notC p) ↔ ¬ Sat e p := by
  rw [notC, sat_allC]
  have hc (c : Clause) :
      Sat e (c.flatMap fun t => [(0 : ℤ), 1, -1].flatMap fun s =>
        if s = t.2 then botC else atom t.1 s) ↔ ¬ Holds e c := by
    rw [sat_flatMap]
    simp only [sat_neg_atom]
    simp [Holds]
  simp only [List.forall_mem_map, hc]
  simp [Sat]

end AP.Q
