import Conjectures.Goldbach.RefinedChenCount17693.DuetBad
import Conjectures.Goldbach.RefinedChenCount17693.ChenInitial
import Conjectures.Goldbach.RefinedChenCount17693.ChenUniversal

/-!
# Passing from the ordinary count to a refined count

The first factor r is permitted to be 1. In that case the complementary
integer is prime and its smaller factor automatically meets the restriction.
-/
noncomputable section
namespace DuetMass
open Finset Filter
open scoped Classical

def refined (N a b : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun p =>
    p.Prime ∧ ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      p + r * q = N ∧ r^a ≤ q^b

private theorem one_good {r q a b : ℕ} (he : r = 1) (hq : q.Prime) :
    r^a ≤ q^b := by
  rw [he,one_pow]
  exact Nat.one_le_pow b q hq.pos

private theorem exponent_comparison {r q a b c d j : ℕ} (hq : q.Prime)
    (h : r^a ≤ q^b) (he : c = a * j) (hd : b * j ≤ d) : r^c ≤ q^d := by
  rw [he,pow_mul]
  exact (Nat.pow_le_pow_left h j).trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hq.pos hd)

theorem ordinary_split (N : ℕ) :
    (ChenMass.ordinary N).card ≤ (refined N 500 377).card + (bad N).card := by
  suffices ChenMass.ordinary N ⊆ refined N 500 377 ∪ bad N from
    (card_le_card this).trans (card_union_le _ _)
  intro p hp
  obtain ⟨hm,hp',r,q,hr,hq,hrs,he⟩ := mem_filter.mp hp
  rcases le_or_gt (r^500) (q^377) with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨hm,hp',r,q,hr,hq,he.symm,h⟩)
  rcases hr with hr|hr
  · exact False.elim (h.not_ge (one_good (a:=500) (b:=377) hr hq))
  exact mem_union_right _ (mem_filter.mpr ⟨hm,hp',r,q,hr,hq,hrs,he,h⟩)

theorem relax (N : ℕ) : refined N 500 377 ⊆ refined N 10000 7693 := by
  intro p hp
  obtain ⟨hm,hp',r,q,hr,hq,he,h⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hm,hp',r,q,hr,hq,he,?_⟩
  exact exponent_comparison (c:=10000) (d:=7693) (j:=20) hq h (by decide) (by decide)

theorem refined_lower
    (hcount : ∀ᶠ N : ℕ in atTop, Even N →
      (2027/1000:ℝ) * WangSieve.H N ≤ ((ChenMass.ordinary N).card:ℝ))
    (hsw : ∀ᶠ N : ℕ in atTop, Even N →
      ((switched N).card:ℝ) ≤ (4050/1000:ℝ) * WangSieve.H N) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (1/1000:ℝ) * WangSieve.H N ≤ ((refined N 500 377).card:ℝ) := by
  filter_upwards [hcount,hsw,bad_bound] with N hn hu hb hev
  have hc : ((ChenMass.ordinary N).card:ℝ) ≤
      ((refined N 500 377).card:ℝ) + ((bad N).card:ℝ) := by
    exact_mod_cast ordinary_split N
  linarith only [hn hev,hu hev,hb,hc]

theorem target
    (hstrong : ∀ᶠ N : ℕ in atTop, Even N →
      (1/1000:ℝ)*WangSieve.H N ≤ ((refined N 500 377).card:ℝ)) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      ((∏' l : Nat.Primes, if 2 < l.1 then 1-1/((l.1:ℝ)-1)^2 else 1) *
        (∏ l ∈ N.primeFactors.filter (2 < ·), ((l:ℝ)-1)/((l:ℝ)-2)) * (N:ℝ) /
        (Real.log (N:ℝ))^2) / 2000 ≤ ((refined N 10000 7693).card:ℝ) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 hstrong
  refine ⟨max 4 n,le_max_left _ _,fun N hN he => ?_⟩
  have hp := ChenMass.scale_pos (N:=N) (by omega)
  have hw : ((refined N 500 377).card:ℝ) ≤ ((refined N 10000 7693).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card (relax N))
  rw [← ChenMass.universal_eq]
  change WangSieve.H N / 2000 ≤ _
  linarith only [hn N (by omega) he,hp,hw]

end DuetMass
end
