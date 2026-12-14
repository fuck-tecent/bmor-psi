import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Certificate

namespace RadicalSieve.Mesh
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

def ascending : ℕ → Row
  | 0 => ⟨fun i => if i=0 then 1 else 0, narrow⟩
  | j+1 => ⟨fun i => if i=j then 0 else if i=j+1 then 2 else 1, whole⟩

def initial (m : ℕ) := ((List.range m).map ascending).reverse

def costed (m b : ℕ) (t : ProofTree) := checks m t (initial m) 1 0 && (valueBound t == b)

theorem starter {b : ℕ} {t : ProofTree} (hm : 0<m) (ht : costed m b t = true) :
    covers m (initial m) 1 0 b := by
  rw [costed,Bool.and_eq_true,beq_iff_eq] at ht
  exact ht.2 ▸ checks_spec hm ht.1

end
end RadicalSieve.Mesh
