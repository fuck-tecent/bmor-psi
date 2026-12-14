import Conjectures.Goldbach.Anon13Eventual.ApElimRead
import Conjectures.Goldbach.Anon13Eventual.ApPrimNat
import Conjectures.Goldbach.Anon13Eventual.ApQEOne

namespace AP.Q
open Primrec

theorem pr_existsC : Primrec₂ existsC := by
  unfold existsC
  refine Primrec₂.mk (list_flatMap snd (Primrec₂.mk ?_))
  exact pr_qeOne.comp (pr_project.comp (fst.comp fst) snd)

theorem pr_someV : Primrec₂ someV := by
  have hidx : Primrec (fun q : ℕ × ℕ =>
      (List.range (2 * q.2)).map fun j => 2 * q.1 + j) :=
    list_map (list_range.comp (pr_mul.comp (const 2) snd)) (Primrec₂.mk
      (pr_add.comp (pr_mul.comp (const 2) (fst.comp fst)) snd))
  unfold someV
  exact Primrec₂.mk (list_foldr (h := fun _ q => existsC q.1 q.2) (hidx.comp fst)
    snd (Primrec₂.mk (pr_existsC.comp (fst.comp snd) (snd.comp snd))))

theorem sat_existsC (e : Env) (i : ℕ) (p : Cond) :
    Sat e (existsC i p) ↔ ∃ x, Sat (Function.update e i x) p := by
  constructor
  · rintro ⟨t, ht, he⟩
    obtain ⟨c, hc, ht'⟩ := List.mem_flatMap.mp ht
    obtain ⟨x, hx⟩ := (sat_qeOne e (project i c)).mp ⟨t, ht', he⟩
    exact ⟨x, c, hc, (fits_project e i c x).mp hx⟩
  · rintro ⟨x, c, hc, hx⟩
    obtain ⟨t, ht, he⟩ := (sat_qeOne e (project i c)).mpr
      ⟨x, (fits_project e i c x).mpr hx⟩
    exact ⟨t, List.mem_flatMap.mpr ⟨c, hc, ht⟩, he⟩

private theorem sat_fold (e : Env) (l : List ℕ) (p : Cond) :
    Sat e (l.foldr existsC p) ↔ ∃ e' : Env, (∀ j, j ∉ l → e' j = e j) ∧ Sat e' p := by
  induction l generalizing e with
  | nil =>
    constructor
    · exact fun h => ⟨e, fun _ _ => rfl, h⟩
    · rintro ⟨e', he, hs⟩
      exact (show e' = e from funext fun j => he j (by simp)) ▸ hs
  | cons i l ih =>
    rw [List.foldr_cons, sat_existsC]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨e', he, hs⟩ := (ih _).mp hx
      refine ⟨e', ?_, hs⟩
      intro j hj
      simp only [List.mem_cons, not_or] at hj
      rw [he j hj.2, Function.update_of_ne hj.1]
    · rintro ⟨e', he, hs⟩
      refine ⟨e' i, (ih _).mpr ⟨e', ?_, hs⟩⟩
      intro j hj
      by_cases h : j = i
      · subst j
        rw [Function.update_self]
      · rw [Function.update_of_ne h]
        exact he j (by simp [h, hj])

private theorem mem_coords (i n l : ℕ) :
    l ∈ ((List.range (2 * n)).map fun j => 2 * i + j) ↔
      i ≤ l/2 ∧ l/2 < i+n := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    omega
  · intro h
    exact ⟨l - 2*i, by omega, by omega⟩

theorem sat_someV (e : Env) (i n : ℕ) (p : Cond) :
    Sat e (someV (i,n) p) ↔ ∃ f : Fin n → ℂ, Sat (setV e i n f) p := by
  rw [someV, sat_fold]
  constructor
  · rintro ⟨e', he, hs⟩
    refine ⟨readV e' i n, ?_⟩
    rw [setV_eq_readV e e' i n (fun l hl => he l (mt (mem_coords i n l).mp hl))]
    exact hs
  · rintro ⟨f, hs⟩
    refine ⟨setV e i n f, ?_, hs⟩
    intro l hl
    exact dite_eq_right (mt (mem_coords i n l).mpr hl)

end AP.Q
