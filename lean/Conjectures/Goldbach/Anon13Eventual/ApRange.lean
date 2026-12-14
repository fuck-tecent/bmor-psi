import Conjectures.Goldbach.Anon13Eventual.ApPredDefs
import Conjectures.Goldbach.Anon13Eventual.ApCond
import Conjectures.Goldbach.Anon13Eventual.ApPrimNat

namespace AP.Q

theorem pr_allN {α : Type} [Primcodable α] {k : α → ℕ} {f : α → ℕ → Cond}
    (hk : Primrec k) (hf : Primrec₂ f) : Primrec (fun x => allN (k x) (f x)) :=
  pr_allC.comp (Primrec.list_map (Primrec.list_range.comp hk) hf)

theorem pr_anyN {α : Type} [Primcodable α] {k : α → ℕ} {f : α → ℕ → Cond}
    (hk : Primrec k) (hf : Primrec₂ f) : Primrec (fun x => anyN (k x) (f x)) :=
  pr_anyC.comp (Primrec.list_map (Primrec.list_range.comp hk) hf)

theorem pr_testLE : Primrec₂ testLE :=
  Primrec.ite pr_le pr_topC pr_botC

theorem pr_period : Primrec period :=
  pr_fact.comp (pr_mul.comp (.const 2) (pr_pow.comp pr_fact (.const 2)))

theorem sat_allN (e : Env) (k : ℕ) (f : ℕ → Cond) :
    Sat e (allN k f) ↔ ∀ i < k, Sat e (f i) := by
  simp only [allN, sat_allC, List.forall_mem_map, List.mem_range]

theorem sat_allFin (e : Env) (k : ℕ) (f : ℕ → Cond) :
    Sat e (allN k f) ↔ ∀ i : Fin k, Sat e (f i.val) := by
  rw [sat_allN]
  exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩

theorem sat_anyN (e : Env) (k : ℕ) (f : ℕ → Cond) :
    Sat e (anyN k f) ↔ ∃ i < k, Sat e (f i) := by
  rw [anyN, sat_anyC]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact ⟨i,List.mem_range.mp hi,h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨f i,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,h⟩

theorem sat_anyFin (e : Env) (k : ℕ) (f : ℕ → Cond) :
    Sat e (anyN k f) ↔ ∃ i : Fin k, Sat e (f i.val) := by
  rw [sat_anyN]
  exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩, fun ⟨i,h⟩ => ⟨i.val,i.isLt,h⟩⟩

theorem sat_testLE (e : Env) (a b : ℕ) : Sat e (testLE a b) ↔ a ≤ b := by
  by_cases h : a ≤ b <;> simp [testLE, h, sat_topC, sat_botC]

end AP.Q
