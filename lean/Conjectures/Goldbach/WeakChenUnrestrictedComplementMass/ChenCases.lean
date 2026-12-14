import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBands
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenFactor
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenSquaresCount

/-!
# Every surviving prime is paid for

For a square-free complement having at least three prime factors,
two distinct small ones are charged at one half each. If only one
is small, the other two primes give two different ordered triples,
each charged at one quarter.
-/
noncomputable section
namespace ChenMass
open Finset
open scoped Classical

def fibre (N p : ℕ) := (switched N).filter fun v => N - value v = p

private theorem in_fibre {N p r s t : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hr1 : (N:ℝ)^(1/10:ℝ) ≤ r) (hr2 : (r:ℝ) < (N:ℝ)^(1/3:ℝ))
    (hs1 : (N:ℝ)^(1/3:ℝ) ≤ s) (ht1 : (N:ℝ)^(1/3:ℝ) ≤ t)
    (he : N = p + r*s*t) : (r,s,t) ∈ fibre N p := by
  have hlt : r*s*t < N := by have := hp.pos; omega
  have hpos : 0 < r*s*t := Nat.mul_pos (Nat.mul_pos hr.pos hs.pos) ht.pos
  have hrN := (Nat.le_of_dvd hpos (show r ∣ r*s*t from
    ⟨s*t,mul_assoc r s t⟩)).trans hlt.le
  have hsN := (Nat.le_of_dvd hpos (show s ∣ r*s*t from
    ⟨r*t,by ring⟩)).trans hlt.le
  have htN := (Nat.le_of_dvd hpos (dvd_mul_left t (r*s))).trans hlt.le
  have hp' : N - value (r,s,t) = p := by change N - r*s*t = p; omega
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hr,hs,ht,hr1,hr2,hs1,ht1,hlt⟩,
    hp'.symm ▸ hp⟩, hp'⟩
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨hr.two_le,hrN⟩,
    mem_product.mpr ⟨mem_Icc.mpr ⟨hs.two_le,hsN⟩,mem_Icc.mpr ⟨ht.two_le,htN⟩⟩⟩

theorem survivor_cases {N p : ℕ} (hp : p ∈ picked N (1/10)) :
    p ∈ ordinary N ∨ p ∈ squareCost N ∨
    2 ≤ (interval N (N-p) (1/10) (1/3)).card ∨
    (1 ≤ (interval N (N-p) (1/10) (1/3)).card ∧ 2 ≤ (fibre N p).card) := by
  obtain ⟨hm,hpr,_,hrough⟩ := mem_filter.mp hp
  have hpN := mem_range.mp hm
  have hpos : 0 < N-p := by omega
  have hlt : N-p < N := by have := hpr.pos; omega
  have hmem : p ∈ range (N+1) := mem_range.mpr (by omega)
  by_cases hsq : p ∈ squareCost N
  · exact Or.inr (Or.inl hsq)
  have hne : N-p ≠ 1 := fun he => hsq (mem_filter.mpr ⟨hm,Or.inl he⟩)
  have no_sq (q : ℕ) (hq : q.Prime) (hq' : q ∣ N-p) (h : q^2 ∣ N-p) : False :=
    hsq (mem_filter.mpr ⟨hm, Or.inr ⟨q,hrough q hq hq',h⟩⟩)
  rcases split_factors (show 1 < N-p by omega) hlt with h | ⟨r,s,hr,hs,hrs,he⟩ |
      ⟨r,s,t,hr,hs,_,hst,he,hr2,hcase⟩
  · exact Or.inl (mem_filter.mpr ⟨hmem,hpr,1,N-p,Or.inl rfl,h,h.one_lt.le,
      by rw [one_mul]; omega⟩)
  · exact Or.inl (mem_filter.mpr ⟨hmem,hpr,r,s,Or.inr hr,hs,hrs,by omega⟩)
  right; right
  have hrdiv : r ∣ N-p := ⟨s*t,he.trans (mul_assoc _ _ _)⟩
  have hsdiv : s ∣ N-p := ⟨r*t,by rw [he]; ring⟩
  have hr1 := hrough r hr hrdiv
  have hrm : r ∈ interval N (N-p) (1/10) (1/3) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, hrdiv, hpos.ne'⟩, hr1, hr2⟩
  by_cases hs2 : (s:ℝ) < (N:ℝ)^(1/3:ℝ)
  · have hsm : s ∈ interval N (N-p) (1/10) (1/3) :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hs,hsdiv,hpos.ne'⟩,hrough s hs hsdiv,hs2⟩
    have hdiff : r ≠ s := by
      rintro rfl
      exact no_sq r hr hrdiv ⟨t,by rw [sq,← he]⟩
    exact Or.inl (one_lt_card.mpr ⟨r,hrm,s,hsm,hdiff⟩)
  have hs1 := le_of_not_gt hs2
  have ht := hcase.resolve_left hs2
  have ht1 := hs1.trans (Nat.cast_le.mpr hst)
  have hdiff : s ≠ t := by
    rintro rfl
    exact no_sq s hs hsdiv ⟨r,by rw [he]; ring⟩
  have h1 := in_fibre hpr hr hs ht hr1 hr2 hs1 ht1 (by omega)
  have h2 := in_fibre hpr hr ht hs hr1 hr2 ht1 hs1 (by rw [mul_right_comm r t s]; omega)
  exact Or.inr ⟨card_pos.mpr ⟨r,hrm⟩,one_lt_card.mpr
    ⟨(r,s,t),h1,(r,t,s),h2,fun h => hdiff (congrArg (fun v : Triple => v.2.1) h)⟩⟩

end ChenMass
end
