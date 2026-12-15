import Conjectures.OddPerfect.RedASoleHubAndWindow.RedACollapse

/-!
Exclusion for every j ≥ 3. The nearby deficient seed gives 5r < 6s,
and the pre-repair margin forces a fresh prime below 24 j once the
modulo-three argument has collapsed the set of new rows to one.
-/
namespace RedAMulti
open Finset RedAOneStep
noncomputable section
variable {j n r s p q : ℕ} {Z : Finset ℕ}

theorem self_le_sig (hs : 0 < s) : s ≤ sig s := by
  have hm : s ∈ s.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hs.ne'⟩
  exact single_le_sum (f := fun a : ℕ => a) (fun _ _ => Nat.zero_le _) hm

theorem only_fourth (hs : 0 < s) (hn : s ≠ 1)
    (hhigh : ∀ q ∈ s.primeFactors, Even (s.factorization q) ∧ 4 ≤ s.factorization q)
    (hsmall : s < s.minFac^6) : s = s.minFac^4 := by
  let q := s.minFac
  have hq : q.Prime := Nat.minFac_prime hn
  have hm : q ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,Nat.minFac_dvd s,hs.ne'⟩
  have hd4 : ∀ a ∈ s.primeFactors, a^4 ∣ s := fun a ha =>
    (pow_dvd_pow _ (hhigh a ha).2).trans (Nat.ordProj_dvd _ _)
  have huniq : s.primeFactors = {q} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hm,?_⟩
    intro x hx
    by_contra hne
    have px := Nat.prime_of_mem_primeFactors hx
    have hle : q ≤ x := Nat.minFac_le_of_dvd px.two_le (Nat.dvd_of_mem_primeFactors hx)
    have hc := (Nat.coprime_primes hq px).mpr (Ne.symm hne)
    have hd : q^4*x^4 ∣ s :=
      ((hc.pow_left 4).pow_right 4).mul_dvd_of_dvd_of_dvd (hd4 q hm) (hd4 x hx)
    apply (not_le_of_gt hsmall)
    calc
      q^6 = q^4*q^2 := pow_add q 4 2
      _ ≤ q^4*x^4 := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hle 2).trans
        (Nat.pow_le_pow_right px.pos (by decide : 2 ≤ 4)))
      _ ≤ s := Nat.le_of_dvd hs hd
  have hl : s.factorization q < 6 := by
    by_contra! hh
    exact (not_le_of_gt hsmall) (Nat.le_of_dvd hs ((pow_dvd_pow q hh).trans (Nat.ordProj_dvd s q)))
  obtain ⟨⟨k,hk⟩,h4⟩ := hhigh q hm
  have he := Nat.prod_primeFactors_pow_factorization hs.ne'
  rw [huniq,prod_singleton,show s.factorization q = 4 by omega] at he
  exact he

theorem fourth_not_square (hq : q.Prime) (hl : 5 ≤ q) (p : ℕ) : sig (q^4) ≠ p^2 := by
  have he : sig (q^4) = q^4+q^3+q^2+q+1 := by
    unfold sig
    rw [Nat.divisors_prime_pow hq]
    simp [sum_range_succ]
    ring
  intro h
  let a := 2*q^2+q
  have h1 : a^2 < (2*p)^2 := by
    unfold a
    nlinarith only [he,h,Nat.zero_le (q^2),hl]
  have h2 : (2*p)^2 < (a+1)^2 := by
    unfold a
    nlinarith only [he,h,hl,Nat.mul_le_mul_left q hl]
  rcases le_or_gt (2*p) a with hle|hgt
  · exact (not_le_of_gt h1) (Nat.pow_le_pow_left hle 2)
  · exact (not_le_of_gt h2) (Nat.pow_le_pow_left (show a+1 ≤ 2*p from hgt) 2)

/-- Only the pre-repair margin is used. The fresh prime squares may
be arbitrarily numerous. No requirement is made on the origin of r's input. -/
theorem no_multi (d : Seed j n r s) (hd : CloseSeed j n) (room : Room j r s)
    (t : Thin s) (f : Fresh n s Z) : ¬ Closed n s Z := by
  intro c
  obtain ⟨p,hp,hl,_,he⟩ := small_square d t f c hd room
  have hpl := (f p hp).2.1
  have hn : s ≠ 1 := by
    intro hs
    rw [hs] at he
    have hs1 : sig 1 = 1 := by simp [sig]
    nlinarith only [he,hs1,hpl,Nat.mul_le_mul_left p hpl]
  have hq := Nat.minFac_prime hn
  have hm : s.minFac ∈ s.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq,Nat.minFac_dvd s,d.hs.ne'⟩
  have hqj := d.rough _ hm
  have hj := d.hj
  have h5 : 5 ≤ s.minFac := by
    obtain ⟨k,hk⟩ := hq.odd_of_ne_two (by omega)
    omega
  have hlt : p < s.minFac^3 := by
    have hsq : 24 ≤ s.minFac^2 := by nlinarith
    nlinarith only [hl,hqj,Nat.mul_le_mul_left s.minFac hsq]
  have hsmall : s < s.minFac^6 := by
    have hh := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    rw [← pow_mul] at hh
    exact ((self_le_sig d.hs).trans_eq he).trans_lt hh
  have h4 := only_fourth d.hs hn (fun _ h => large_exponents d t f c hp h) hsmall
  have hh := congrArg sig h4
  exact fourth_not_square hq h5 p (hh.symm.trans he)

/-- Any successful squarefree extension of the least cover must have
an old cofactor prime with an odd valuation at least three. -/
theorem odd_high (d : Seed j n r s) (hd : CloseSeed j n) (room : Room j r s)
    (f : Fresh n s Z) (c : Closed n s Z) :
    ∃ q ∈ s.primeFactors, Odd (s.factorization q) ∧ 3 ≤ s.factorization q := by
  by_contra! bad
  apply no_multi d hd room _ f c
  intro q hq ho
  have hl := bad q hq ho
  obtain ⟨k,hk⟩ := ho
  omega

end
end RedAMulti

