import Mathlib

namespace AP

theorem search {α : Type} [Primcodable α] (yes done : α → ℕ → Bool)
    (hy : Primrec₂ yes) (hd : Primrec₂ done) (ht : ∀ a, ∃ n, done a n = true) :
    ∃ alg : α → Bool, Computable alg ∧ ∀ a, ∃ n, done a n = true ∧ alg a = yes a n := by
  have hp : ComputablePred (fun x : α × ℕ => done x.1 x.2 = true) :=
    (Primrec.eq.comp (hd.comp Primrec.fst Primrec.snd) (Primrec.const true)).computablePred
  have hf := Computable.find (P := fun a n => done a n = true) hp ht
  exact ⟨fun a => yes a (Nat.find (ht a)), hy.to_comp.comp Computable.id hf,
    fun a => ⟨Nat.find (ht a), Nat.find_spec (ht a), rfl⟩⟩

end AP
