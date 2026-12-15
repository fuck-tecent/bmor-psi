import Conjectures.OddPerfect.RedASoleHubAndWindow.RedALiftWindow
namespace RedAMulti
open Finset RedAOneStep
open scoped Classical
noncomputable section
variable {j n r s m p q P C : ℕ} {K : Finset ℕ}

/-- This window needs no restriction on the exponents at either place. -/
theorem pair_window (d : Seed j n r s) (hd : CloseSeed j n) (room : Room j r s)
    (a : Completion n m) (b : LargeBlock P s K) (hk : 1 + (oddSet s).card < K.card)
    (hj : 24 ≤ j) (hP : 48*j ≤ P) (he : liftSupport s m = {p,q}) (hpq : p < q) :
    p ∈ freshSet s m ∧ ¬ p ∣ n*s ∧ 2*j < p ∧ 9*p < 320*j ∧ p < 36*j ∧ P ≤ q := by
  have hp := (mem_filter.mp (show p ∈ liftSupport s m by rw [he]; simp)).1
  have hq := (mem_filter.mp (show q ∈ liftSupport s m by rw [he]; simp)).1
  have pp := Nat.prime_of_mem_primeFactors hp
  have qp := Nat.prime_of_mem_primeFactors hq
  have hbig : P ≤ q := by
    obtain ⟨u,hu,hl,hh⟩ := large_raised d a b hk
    have ht : u ∈ liftSupport s m := mem_filter.mpr ⟨hu,hh⟩
    rw [he,mem_insert,mem_singleton] at ht
    omega
  have h := lift_mass d hd room a hj
  rw [he,sum_pair hpq.ne] at h
  have hj0 : (0:ℚ) < j := by exact_mod_cast (show 0 < j by omega)
  have hb : loss s q ≤ 1/(48*(j:ℚ)) := by
    apply (loss_le_recip s qp).trans (one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast (hP.trans hbig)
  have low : 9/(320*(j:ℚ)) < loss s p := by
    have h1 : 47/(960*(j:ℚ)) - 1/(48*(j:ℚ)) = 9/(320*(j:ℚ)) := by ring
    linarith only [h,hb,h1]
  have hpr := prime_lower d hd a hp
  have hp0 : (0:ℚ) < p := by exact_mod_cast pp.pos
  have bound := low.trans_le (loss_le_recip s pp)
  field_simp at bound
  have lt : 9*p < 320*j := by exact_mod_cast bound
  have hnew : p ∉ s.primeFactors := by
    intro hs
    rw [loss,ite_eq_left hs] at low
    field_simp at low
    have he' : 9*p^3 < 320*j := by exact_mod_cast low
    have h1 : 576 ≤ p^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left p h1]
  have hcop : ¬p ∣ n*s := by
    intro hv
    rcases pp.dvd_mul.mp hv with hn|hs
    · exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,hn,Nat.dvd_of_mem_primeFactors hp⟩ a.cop
    exact hnew (Nat.mem_primeFactors.mpr ⟨pp,hs,d.hs.ne'⟩)
  exact ⟨mem_sdiff.mpr ⟨hp,hnew⟩,hcop,hpr,lt,by omega,hbig⟩

theorem pair_heavy (d : Seed j n r s) (hd : CloseSeed j n) (room : Room j r s)
    (a : Completion n m) (b : LargeBlock P s K) (hj : 24 ≤ j) (hP : 48*j ≤ P)
    (he : liftSupport s m = {p,q}) (hpq : p < q)
    (hk : (2*j+5)*C ≤ K.card) (ho : 2*(oddSet s).card ≤ C) (hC : 0 < C) :
    (j*C)^2 ≤ (m/s).factorization q := by
  have hk' : 1 + (oddSet s).card < K.card := by nlinarith
  obtain ⟨_,_,_,_,hl,_⟩ := pair_window d hd room a b hk' hj hP he hpq
  have hq := (mem_filter.mp (show q ∈ liftSupport s m by rw [he]; simp)).1
  rw [sq]
  apply sole_large_hub d a b hq hk ho hC
  intro t ht hne
  obtain ⟨htm,hpt⟩ := mem_filter.mp ht
  by_contra h
  have hh : (sqCover s).factorization t < m.factorization t := by unfold raisedAt at h; omega
  have hm : t ∈ liftSupport s m := mem_filter.mpr ⟨htm,hh⟩
  rw [he,mem_insert,mem_singleton] at hm
  omega

end
end RedAMulti

