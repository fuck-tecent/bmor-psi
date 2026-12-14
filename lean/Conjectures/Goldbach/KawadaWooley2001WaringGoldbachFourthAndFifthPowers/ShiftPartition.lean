import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticShiftPairs

namespace KawadaWooley.QuarticShift
open Finset
noncomputable section

def rowKey (p : ℕ × ℕ) : ℕ × ℕ := ((coords p.1 p.2).1,(coords p.1 p.2).2.2)
def rowIndex (p : ℕ × ℕ) : ℕ := (coords p.1 p.2).2.1
def rowPair (k : ℕ × ℕ) (n : ℕ) : ℕ × ℕ := (k.1*n,k.1*(n+k.2))
def rowSet (S : Finset (ℕ × ℕ)) (k : ℕ × ℕ) : Finset ℕ :=
  (S.filter fun p => rowKey p=k).image rowIndex

theorem recover_pair (p : ℕ × ℕ) (hx : 0 < p.1) (hxy : p.1<p.2) :
    rowPair (rowKey p) (rowIndex p)=p := by
  have h := coords_spec hx hxy
  unfold rowPair rowKey rowIndex
  generalize he : coords p.1 p.2 = t at h ⊢
  rcases t with ⟨g,n,l⟩
  exact Prod.ext h.2.2.2.2.1 h.2.2.2.2.2.1

/-- Exact regrouping of off-diagonal terms: each admissible pair occurs once. -/
theorem sum_primitive_rows (S K : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℝ)
    (hpos : ∀ p ∈ S, 0 < p.1 ∧ p.1 < p.2) (hK : ∀ p ∈ S, rowKey p ∈ K) :
    (∑ p ∈ S, F p) = ∑ k ∈ K, ∑ n ∈ rowSet S k, F (rowPair k n) := by
  rw [←sum_fiberwise_of_maps_to hK F]
  apply sum_congr rfl
  intro k _
  have hrec p (hp : p ∈ S.filter fun p => rowKey p=k) : rowPair k (rowIndex p)=p := by
    obtain ⟨hm,hk⟩ := mem_filter.mp hp
    rw [←hk]
    exact recover_pair p (hpos p hm).1 (hpos p hm).2
  unfold rowSet
  rw [sum_image]
  · apply sum_congr rfl
    intro p hp
    rw [hrec p hp]
  · intro p hp q hq he
    exact (hrec p hp).symm.trans ((congrArg (rowPair k) he).trans (hrec q hq))

theorem row_member {S : Finset (ℕ × ℕ)} {k : ℕ × ℕ} {n : ℕ} (hn : n ∈ rowSet S k)
    (hpos : ∀ p ∈ S, 0 < p.1 ∧ p.1 < p.2) :
    rowPair k n ∈ S ∧ 0 < k.1 ∧ 0 < n ∧ 0 < k.2 ∧ n.Coprime k.2 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  obtain ⟨hm,rfl⟩ := mem_filter.mp hp
  have hp' := hpos p hm
  rw [recover_pair p hp'.1 hp'.2]
  refine ⟨hm,?_⟩
  have h := coords_spec hp'.1 hp'.2
  unfold rowKey rowIndex
  generalize he : coords p.1 p.2 = t at h ⊢
  rcases t with ⟨g,n,l⟩
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

end
end KawadaWooley.QuarticShift
