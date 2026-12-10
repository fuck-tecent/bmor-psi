import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.SixthMoment

/-! The common-coordinate part of the Robert–Sargos quadratic-quartic system. -/

namespace RivatSargos2001

open Finset
noncomputable section

def pairPower (j : ℕ) (p : ℕ × ℕ) : ℤ := (p.1:ℤ)^j + (p.2:ℤ)^j

def pairSum (p : ℕ × ℕ) : ℤ := (p.1:ℤ) + p.2

/-- The fourth-power gap factors into the sum gap times two large factors. -/
theorem quadratic_pair_factor (p q : ℕ × ℕ) (hs : pairPower 2 p = pairPower 2 q) :
    pairPower 4 p - pairPower 4 q =
      (pairSum q - pairSum p)*(pairSum q + pairSum p)*
        ((q.1:ℤ)*q.2 + (p.1:ℤ)*p.2) := by
  dsimp [pairPower,pairSum] at *
  linear_combination ((p.1:ℤ)^2+(p.2:ℤ)^2+(q.1:ℤ)^2+(q.2:ℤ)^2+
    (p.1:ℤ)*p.2+(q.1:ℤ)*q.2) * hs

/-- Equal sums and equal sums of squares determine a pair up to order. -/
theorem quadratic_pair_rigidity {p q : ℕ × ℕ} (hs : pairPower 2 p = pairPower 2 q)
    (h1 : pairSum p = pairSum q) : q = p ∨ q = p.swap := by
  dsimp [pairSum,pairPower] at *
  have hz : ((q.1:ℤ)-p.1)*((q.1:ℤ)-p.2) = 0 := by
    nlinarith [sq_nonneg ((p.1:ℤ)+(p.2:ℤ)-(q.1:ℤ)-q.2),
      congrArg (fun r : ℤ => r^2) h1,
      congrArg (fun r : ℤ => r*(q.1:ℤ)) h1]
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (Prod.ext (by omega) (by omega))
  · exact Or.inr (Prod.ext (by change q.1 = p.2; omega) (by change q.2 = p.1; omega))

def pairBox (N : ℕ) := (Ioc N (2*N)) ×ˢ (Ioc N (2*N))

private theorem quadratic_gap_minimum {N : ℕ} {p q : ℕ × ℕ}
    (hp1 : N ≤ p.1) (hp2 : N ≤ p.2) (hq1 : N ≤ q.1) (hq2 : N ≤ q.2)
    (hs : pairPower 2 p = pairPower 2 q) :
    |pairSum q - pairSum p| * (8*(N:ℤ)^3) ≤ |pairPower 4 p - pairPower 4 q| := by
  have hp12 : (N:ℤ)*N ≤ (p.1:ℤ)*p.2 := by exact_mod_cast Nat.mul_le_mul hp1 hp2
  have hq12 : (N:ℤ)*N ≤ (q.1:ℤ)*q.2 := by exact_mod_cast Nat.mul_le_mul hq1 hq2
  have ha : 4*(N:ℤ) ≤ pairSum q + pairSum p := by unfold pairSum; omega
  have hb : 2*(N:ℤ)^2 ≤ (q.1:ℤ)*q.2 + (p.1:ℤ)*p.2 := by linarith only [hp12,hq12]
  have hprod := mul_le_mul ha hb (by positivity) (by unfold pairSum; positivity)
  rw [quadratic_pair_factor p q hs,abs_mul,abs_mul,abs_of_nonneg (by unfold pairSum; positivity :
    0 ≤ pairSum q + pairSum p),abs_of_nonneg (by positivity : 0 ≤ (q.1:ℤ)*q.2 + (p.1:ℤ)*p.2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hprod]) (abs_nonneg _)

theorem quadratic_gap_spacing {N : ℕ} {p q : ℕ × ℕ} (hp : p ∈ pairBox N)
    (hq : q ∈ pairBox N) (hs : pairPower 2 p = pairPower 2 q) :
    |pairSum q - pairSum p| * (8*(N:ℤ)^3) ≤ |pairPower 4 p - pairPower 4 q| := by
  obtain ⟨hp1,hp2⟩ := mem_product.mp hp
  obtain ⟨hq1,hq2⟩ := mem_product.mp hq
  exact quadratic_gap_minimum (mem_Ioc.mp hp1).1.le (mem_Ioc.mp hp2).1.le
    (mem_Ioc.mp hq1).1.le (mem_Ioc.mp hq2).1.le hs

theorem pair_rigid_below_cubic {N : ℕ} {p q : ℕ × ℕ} (hp : p ∈ pairBox N)
    (hq : q ∈ pairBox N) (hs : pairPower 2 p = pairPower 2 q)
    (hsmall : |pairPower 4 p - pairPower 4 q| ≤ 8*(N:ℤ)^3) :
    q = p ∨ q = p.swap := by
  obtain ⟨hp1,hp2⟩ := mem_product.mp hp
  obtain ⟨hq1,hq2⟩ := mem_product.mp hq
  have hh := (quadratic_gap_minimum (N := N+1) (mem_Ioc.mp hp1).1 (mem_Ioc.mp hp2).1
    (mem_Ioc.mp hq1).1 (mem_Ioc.mp hq2).1 hs).trans hsmall
  apply quadratic_pair_rigidity hs
  by_contra hne
  have hh' : 1 ≤ |pairSum q - pairSum p| :=
    Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  have hpos := mul_le_mul_of_nonneg_right hh' (show 0 ≤ 8*((N+1:ℕ):ℤ)^3 by positivity)
  push_cast at hh hpos
  have finalGap := hpos.trans hh
  nlinarith only [finalGap, sq_nonneg (N:ℤ), Nat.cast_nonneg (α := ℤ) N]

/-- The two coordinates remaining after cancellation of a common coordinate. -/
def pairPartners (N D : ℕ) (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (pairBox N).filter (fun q => pairPower 2 q = pairPower 2 p ∧
    |pairPower 4 p - pairPower 4 q| ≤ (D:ℤ))

/-- Every sum fiber contains at most its two permutations. -/
private theorem pair_fiber_card (N D : ℕ) (p : ℕ × ℕ) (t : ℤ) :
    #((pairPartners N D p).filter (fun q => pairSum q = t)) ≤ 2 := by
  let F := (pairPartners N D p).filter (fun q => pairSum q = t)
  by_cases hn : F.Nonempty
  · obtain ⟨q,hq⟩ := hn
    have hsub : F ⊆ {q,q.swap} := by
      intro r hr
      obtain ⟨hqr,hqt⟩ := mem_filter.mp hq
      obtain ⟨hrr,hrt⟩ := mem_filter.mp hr
      have hs := (mem_filter.mp hqr).2.1.trans (mem_filter.mp hrr).2.1.symm
      simpa only [mem_insert, mem_singleton] using quadratic_pair_rigidity hs (hqt.trans hrt.symm)
    exact (card_le_card hsub).trans card_le_two
  · change #F ≤ 2
    simp [Finset.not_nonempty_iff_eq_empty.mp hn]

/-- Uniform over the whole range of quartic tolerances D. -/
theorem pairPartners_card {N : ℕ} (hN : 0 < N) (D : ℕ) {p : ℕ × ℕ} (hp : p ∈ pairBox N) :
    #(pairPartners N D p) ≤ 2*(2*(D/(8*N^3))+1) := by
  let r := D/(8*N^3)
  let J := Icc (pairSum p - (r:ℤ)) (pairSum p + (r:ℤ))
  have hmaps : Set.MapsTo pairSum (pairPartners N D p) J := by
    intro q hq
    obtain ⟨hq,h2,h4⟩ := mem_filter.mp hq
    have h := (quadratic_gap_spacing hp hq h2.symm).trans h4
    have hr : |pairSum q - pairSum p| ≤ (r:ℤ) := by
      have hz := (Int.le_ediv_iff_mul_le (by positivity : 0 < 8*(N:ℤ)^3)).mpr h
      exact_mod_cast hz
    have := abs_le.mp hr
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hcard : #J = 2*r+1 := by simp only [J,Int.card_Icc]; omega
  calc
    _ = ∑ t ∈ J, #((pairPartners N D p).filter (fun q => pairSum q = t)) :=
      card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _t ∈ J, 2 := sum_le_sum (fun t _ => pair_fiber_card N D p t)
    _ = _ := by simp [hcard,r,mul_comm]

/-- Move each of the three coordinates into the first position. -/
def tripleTurn (i : Fin 3) (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if i = 0 then p else if i = 1 then (p.2.1,p.2.2,p.1) else (p.2.2,p.1,p.2.1)

private theorem turn_inj (i : Fin 3) : Function.Injective (tripleTurn i) := by
  intro ⟨a,b,c⟩ ⟨u,v,w⟩ h
  fin_cases i <;> simp_all [tripleTurn]

private theorem turn_in_box {N : ℕ} {p : ℕ × ℕ × ℕ}
    (hp : p ∈ momentTriples (Ioc N (2*N))) (i : Fin 3) :
    (tripleTurn i p).2 ∈ pairBox N := by
  rcases p with ⟨a,b,c⟩
  fin_cases i <;> simp_all [momentTriples,tripleTurn,pairBox]

private theorem power_turn (i : Fin 3) (p : ℕ × ℕ × ℕ) (d : ℕ) :
    (triplePower d p : ℤ) = ((tripleTurn i p).1:ℤ)^d + pairPower d (tripleTurn i p).2 := by
  rcases p with ⟨a,b,c⟩
  fin_cases i <;> simp [triplePower,tripleTurn,pairPower] <;> ring

def coordinateSextuples (N D : ℕ) (p : ℕ × ℕ × ℕ) (ij : Fin 3 × Fin 3) :=
  (momentTriples (Ioc N (2*N))).filter (fun q =>
    (tripleTurn ij.1 p).1 = (tripleTurn ij.2 q).1 ∧ triplePower 2 p = triplePower 2 q ∧
      |(triplePower 4 p:ℤ) - triplePower 4 q| ≤ (D:ℤ))

private theorem shared_tails {N D : ℕ} {p q : ℕ × ℕ × ℕ} {ij : Fin 3 × Fin 3}
    (hq : q ∈ coordinateSextuples N D p ij) :
    (tripleTurn ij.2 q).2 ∈ pairPartners N D (tripleTurn ij.1 p).2 := by
  obtain ⟨hq,he,hs,hd⟩ := mem_filter.mp hq
  have hs' : (triplePower 2 p : ℤ) = triplePower 2 q := by exact_mod_cast hs
  rw [power_turn ij.1 p 2, power_turn ij.2 q 2, he] at hs'
  rw [power_turn ij.1 p 4, power_turn ij.2 q 4, he, add_sub_add_left_eq_sub] at hd
  exact mem_filter.mpr ⟨turn_in_box hq _,(add_left_cancel hs').symm,hd⟩

theorem coordinateSextuples_card {N D : ℕ} (hN : 0 < N) {p : ℕ × ℕ × ℕ}
    (hp : p ∈ momentTriples (Ioc N (2*N))) (ij : Fin 3 × Fin 3) :
    #(coordinateSextuples N D p ij) ≤ 2*(2*(D/(8*N^3))+1) := by
  have hm : Set.MapsTo (fun q => (tripleTurn ij.2 q).2) (coordinateSextuples N D p ij)
      (pairPartners N D (tripleTurn ij.1 p).2) := fun _ hq => shared_tails hq
  have hinj : Set.InjOn (fun q => (tripleTurn ij.2 q).2) (coordinateSextuples N D p ij) := by
    intro x hx y hy he
    exact turn_inj ij.2 (Prod.ext ((mem_filter.mp hx).2.1.symm.trans (mem_filter.mp hy).2.1) he)
  exact (card_le_card_of_injOn _ hm hinj).trans (pairPartners_card hN D (turn_in_box hp _))

/-- All nine ways of sharing a coordinate are included; overlap is harmless. -/
def sharedPartners (N D : ℕ) (p : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  univ.biUnion (coordinateSextuples N D p)

@[simp] theorem mem_sharedPartners {N D : ℕ} {p q : ℕ × ℕ × ℕ} :
    q ∈ sharedPartners N D p ↔ q ∈ momentTriples (Ioc N (2*N)) ∧
      (∃ i j : Fin 3, (tripleTurn i p).1 = (tripleTurn j q).1) ∧
      triplePower 2 p = triplePower 2 q ∧ |(triplePower 4 p:ℤ)-triplePower 4 q| ≤ (D:ℤ) := by
  simp only [sharedPartners,mem_biUnion,mem_univ,true_and,coordinateSextuples,mem_filter]
  constructor
  · rintro ⟨⟨i,j⟩,hq,he,h2,h4⟩
    exact ⟨hq,⟨i,j,he⟩,h2,h4⟩
  · rintro ⟨hq,⟨i,j,he⟩,h2,h4⟩
    exact ⟨⟨i,j⟩,hq,he,h2,h4⟩

/-- The common-coordinate contribution to Theorem 1' is O(N³+D) throughout,
with no loss N^ε. -/
theorem shared_sextuples_card {N : ℕ} (hN : 0 < N) (D : ℕ) :
    (∑ p ∈ momentTriples (Ioc N (2*N)), #(sharedPartners N D p)) ≤ 18*N^3+5*D := by
  have hbase (p) (hp : p ∈ momentTriples (Ioc N (2*N))) :
      #(sharedPartners N D p) ≤ 9*(2*(2*(D/(8*N^3))+1)) := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ij : Fin 3 × Fin 3, (2*(2*(D/(8*N^3))+1)) :=
        sum_le_sum (fun ij _ => coordinateSextuples_card hN hp ij)
      _ = _ := by simp
  have hc : #(momentTriples (Ioc N (2*N))) = N^3 := by
    simp only [momentTriples,card_product,Nat.card_Ioc,show 2*N-N=N by omega]
    ring
  have hd := Nat.div_mul_le_self D (8*N^3)
  calc
    _ ≤ ∑ _p ∈ momentTriples (Ioc N (2*N)), 9*(2*(2*(D/(8*N^3))+1)) :=
      sum_le_sum hbase
    _ = N^3 * (9*(2*(2*(D/(8*N^3))+1))) := by simp [hc]
    _ ≤ _ := by nlinarith only [hd, Nat.zero_le ((D/(8*N^3))*N^3)]

def tripleList (p : ℕ × ℕ × ℕ) : List ℕ := [p.1,p.2.1,p.2.2]

private theorem tripleList_injective : Function.Injective tripleList := by
  rintro ⟨a,b,c⟩ ⟨u,v,w⟩ h
  simpa [tripleList] using h

private theorem tripleTurn_perm (i : Fin 3) (p : ℕ × ℕ × ℕ) :
    (tripleList (tripleTurn i p)).Perm (tripleList p) := by
  rcases p with ⟨a,b,c⟩
  fin_cases i
  · exact List.Perm.refl _
  · exact List.rotate_perm [a,b,c] 1
  · exact List.rotate_perm [a,b,c] 2

/-- Completely diagonal partners are permutations of the three entries. -/
def diagonalPartners (S : Finset ℕ) (p : ℕ × ℕ × ℕ) :=
  (momentTriples S).filter (fun q => (tripleList q).Perm (tripleList p))

theorem diagonalPartners_card (S : Finset ℕ) (p : ℕ × ℕ × ℕ) :
    #(diagonalPartners S p) ≤ 6 := by
  have hmap : Set.MapsTo tripleList (diagonalPartners S p) (tripleList p).permutations.toFinset := by
    intro q hq
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr (mem_filter.mp hq).2)
  apply (card_le_card_of_injOn tripleList hmap tripleList_injective.injOn).trans
  apply (List.toFinset_card_le (l := (tripleList p).permutations)).trans
  rw [List.length_permutations]
  change (3:ℕ).factorial ≤ 6
  decide

theorem diagonal_sextuples_card (S : Finset ℕ) :
    (∑ p ∈ momentTriples S, #(diagonalPartners S p)) ≤ 6*S.card^3 := by
  calc
    _ ≤ ∑ _p ∈ momentTriples S, 6 := sum_le_sum (fun p _ => diagonalPartners_card S p)
    _ = _ := by simp [momentTriples]; ring

/-- Below the cubic gap the common-coordinate stratum is entirely diagonal. -/
theorem shared_diagonal_of_small_gap {N D : ℕ} (hD : D ≤ 8*N^3)
    {p q : ℕ × ℕ × ℕ} (hp : p ∈ momentTriples (Ioc N (2*N))) (hq : q ∈ sharedPartners N D p) :
    q ∈ diagonalPartners (Ioc N (2*N)) p := by
  obtain ⟨hqT,⟨i,j,he⟩,hs,hd⟩ := mem_sharedPartners.mp hq
  have hj : q ∈ coordinateSextuples N D p (i,j) := mem_filter.mpr ⟨hqT,he,hs,hd⟩
  obtain ⟨hb,hs',hd'⟩ := mem_filter.mp (shared_tails hj)
  have h := pair_rigid_below_cubic (turn_in_box hp i) hb hs'.symm
    (hd'.trans (by exact_mod_cast hD))
  have hperm : (tripleList (tripleTurn j q)).Perm (tripleList (tripleTurn i p)) := by
    rcases h with h | h
    · exact List.Perm.of_eq (congrArg tripleList (Prod.ext he.symm h))
    · dsimp only [tripleList]
      rw [← he,h]
      exact List.Perm.cons _ (List.Perm.swap _ _ [])
  exact mem_filter.mpr ⟨hqT,(tripleTurn_perm j q).symm.trans (hperm.trans (tripleTurn_perm i p))⟩

theorem shared_sextuples_card_small {N D : ℕ} (hD : D ≤ 8*N^3) :
    (∑ p ∈ momentTriples (Ioc N (2*N)), #(sharedPartners N D p)) ≤ 6*N^3 := by
  apply (sum_le_sum (fun p hp => card_le_card (fun _ hq => shared_diagonal_of_small_gap hD hp hq))).trans
  simpa [Nat.card_Ioc,show 2*N-N=N by omega] using diagonal_sextuples_card (Ioc N (2*N))

end
end RivatSargos2001
