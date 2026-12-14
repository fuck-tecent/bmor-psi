import Conjectures.Goldbach.Anon13Positive.Tail

namespace APos
open Anon13Zeros AP.Q

private def checkSigns (p : Input × ℕ) : Bool :=
  (List.range (p.2 + 1)).all fun i => decide (¬ (simulate p.1 p.2).getD i 0 < 0)

private theorem check_rec : Primrec checkSigns := by
  refine Primrec.list_all (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
    (Primrec₂.mk ?_)
  exact (pr_zlt.comp ((Primrec.list_getD 0).comp
    (pr_simulate.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
    Primrec.snd) (.const 0)).not.decide

private theorem check_spec {c v : List ℤ} {u : ℕ → ℤ}
    (hc : 0 < c.length) (hv : v.length = c.length) (hu : AP.Rec c v u) (N : ℕ) :
    checkSigns ((c,v),N) = true ↔ ∀ i ≤ N, 0 ≤ u i := by
  have he := (simulate_spec c v u hv hu.1 hu.2 N).2
  simp only [checkSigns, List.all_eq_true, List.mem_range, decide_eq_true_eq, not_lt]
  exact forall_congr' fun i => by
    by_cases hi : i ≤ N
    · rw [he i (by omega)]
      simp [hi]
    · simp [hi]

theorem global (h : PowerEstimate)
    (eventual : ∃ alg : Input → Bool, Computable alg ∧
      ∀ (c v : List ℤ) (u : ℕ → ℤ), 0 < c.length → v.length = c.length →
      AP.Rec c v u → Squarefree (AP.charP c) →
      (alg (c,v) = true ↔ ∃ N : ℕ, ∀ n ≥ N, 0 ≤ u n)) :
    ∃ alg : Input → Bool, Computable alg ∧
      ∀ (c v : List ℤ) (u : ℕ → ℤ), 0 < c.length → v.length = c.length →
      AP.Rec c v u → Squarefree (AP.charP c) →
      (alg (c,v) = true ↔ ∀ n, 0 ≤ u n) := by
  obtain ⟨test,htest,hspec⟩ := eventual
  obtain ⟨bound,hbound,htail⟩ := tail h
  let stop := fun p : Input => bound (p.1.length, magnitude p)
  have hm : Primrec magnitude := pr_max.comp (pr_size.comp Primrec.fst) (pr_size.comp Primrec.snd)
  have hs : Computable stop := hbound.comp
    (((Primrec.list_length.comp Primrec.fst).pair hm).to_comp)
  refine ⟨fun p => test p && checkSigns (p,stop p),
    Primrec.and.to_comp.comp htest (check_rec.to_comp.comp (Computable.id.pair hs)), ?_⟩
  intro c v u hc hv hu hsf
  rw [Bool.and_eq_true, hspec c v u hc hv hu hsf, check_spec hc hv hu]
  constructor
  · rintro ⟨he,hc'⟩ n
    rcases le_or_gt n (stop (c,v)) with hle | hgt
    · exact hc' n hle
    exact htail c v u hc hv hu hsf (magnitude (c,v))
      (le_max_of_le_left (size_spec c).1) (fun i => le_max_of_le_left ((size_spec c).2 i))
      (fun i hi => by rw [hu.1 i hi]; exact le_max_of_le_right ((size_spec v).2 i)) he n hgt
  · intro hall
    exact ⟨⟨0,fun i _ => hall i⟩,fun i _ => hall i⟩
end APos
