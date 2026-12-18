import Conjectures.OddPerfect.ZelinskyZ09.Interface
import Conjectures.OddPerfect.ZelinskyZ09.Finite

namespace Zed09

def Counts (r c t : ℕ) : Prop := r.primeFactors.card = c ∧ r.totient = t

theorem countUnit : Counts 1 0 1 := by simp [Counts]

theorem countExtend {p r c t : ℕ} (hc : Counts r c t) (hp : p.Prime)
    (hd : ¬ p ∣ r) : Counts (p*r) (c+1) ((p-1)*t) := by
  have hr : r ≠ 0 := fun h => hd (h.symm ▸ dvd_zero p)
  have hnot : p ∉ r.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
  constructor
  · rw [Nat.primeFactors_mul hp.ne_zero hr, hp.primeFactors, Finset.singleton_union,
      Finset.card_insert_of_notMem hnot, hc.1]
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd, hc.2]

def NineCheck (r : ℕ) : Prop :=
    r.primeFactors.card ≤ 7 ∧ 2*r.totient < r ∧
    r - 2*r.totient < r.primeFactors.card - 1 + 3

theorem checkNine {r c t : ℕ} (hc : Counts r c t)
    (h : c ≤ 7 ∧ 2*t < r ∧ r - 2*t < c - 1 + 3) : NineCheck r := by
  rw [NineCheck, hc.1, hc.2]
  exact h

theorem three_le_min {r : ℕ} (h : 1 < r) (ho : Odd r) : 3 ≤ r.minFac := by
  have htwo : r.minFac ≠ 2 := fun h2 =>
    Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr ((Nat.minFac_eq_two_iff r).mp h2))
  have := (Nat.minFac_prime (show r ≠ 1 by omega)).two_le
  omega

theorem listed_of_roots (roots : Roots) {R : ℕ} (hn : 1 < R) (ho : Odd R)
    (hs : Squarefree R) (hk : R.primeFactors.card ≤ 10) (hgt : 2 * R.totient < R)
    (hcond : (R.primeFactors.card ≤ 7 ∧
        R - 2 * R.totient < R.primeFactors.card - 1 + R.minFac) ∨
      (8 ≤ R.primeFactors.card ∧ 5 ≤ R.minFac ∧
        2 * (R - 2 * R.totient) < R.primeFactors.card - 1 + R.minFac)) :
    Listed R := by
  obtain ⟨l, hl, hpr, hlen, hprod, hm, hfirst⟩ := asTree hn ho hs
  cases l with
  | nil => simp at hfirst
  | cons p l =>
    have heq : p = R.minFac := by simpa using hfirst
    have hp := hpr p (List.mem_cons_self ..)
    have hp3 : 3 ≤ p := heq.symm ▸ three_le_min hn ho
    have hsrt := List.pairwise_cons.mp hl
    have hsmall := upperNext (P := 1) (T := 2) (x := p) (qs := p :: l) (by decide)
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl|hz'
        · exact le_rfl
        · exact (hsrt.1 z hz').le)
      hp.1.pos (by rw [hm, hprod, one_mul]; exact hgt)
    rw [hlen] at hsmall
    have h3 : 3 ≤ R.primeFactors.card := by
      by_contra! h
      have he : p = 3 := by omega
      have hlength : l.length = 1 := by simp only [List.length_cons] at hlen; omega
      obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp hlength
      have hq : p < q := hsrt.1 q (by simp)
      rw [← hm, ← hprod, he] at hgt
      simp [mProd] at hgt
      omega
    have hd : Odd (R - 2*R.totient) := by
      rw [Nat.odd_sub hgt.le]
      exact iff_of_true ho (even_two.mul_right _)
    rw [← heq] at hcond
    rw [List.prod_cons] at hprod
    rw [← hprod]
    apply roots p R.primeFactors.card (R - 2*R.totient) hp.1 hp.2 h3 hk (by omega) hd hcond
      l hsrt.2
    · intro q hq
      exact ⟨(hpr q (List.mem_cons_of_mem _ hq)).1,
        (hpr q (List.mem_cons_of_mem _ hq)).2, hsrt.1 q hq⟩
    · simp only [List.length_cons] at hlen
      omega
    · rw [hprod, mul_assoc, ← mProd_cons, hm]
      omega

theorem listed_check {R : ℕ} (h : Listed R) : NineCheck R := by
  simp only [Listed, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkNine (countExtend (countExtend (countExtend countUnit FC.pc13 (by decide +kernel)) FC.pc5 (by decide +kernel)) FC.pc3 (by decide +kernel)) (by decide +kernel)
  · exact checkNine (countExtend (countExtend (countExtend (countExtend countUnit FC.pc251 (by decide +kernel)) FC.pc17 (by decide +kernel)) FC.pc5 (by decide +kernel)) FC.pc3 (by decide +kernel)) (by decide +kernel)
  · exact checkNine (countExtend (countExtend (countExtend (countExtend countUnit FC.pc19 (by decide +kernel)) FC.pc13 (by decide +kernel)) FC.pc7 (by decide +kernel)) FC.pc3 (by decide +kernel)) (by decide +kernel)
  · exact checkNine (countExtend (countExtend (countExtend (countExtend (countExtend (countExtend countUnit FC.pc148727 (by decide +kernel)) FC.pc117163 (by decide +kernel)) FC.pc257 (by decide +kernel)) FC.pc17 (by decide +kernel)) FC.pc5 (by decide +kernel)) FC.pc3 (by decide +kernel)) (by decide +kernel)
  · exact checkNine (countExtend (countExtend (countExtend (countExtend (countExtend (countExtend countUnit FC.pc4294967291 (by decide +kernel)) FC.pc65537 (by decide +kernel)) FC.pc257 (by decide +kernel)) FC.pc17 (by decide +kernel)) FC.pc5 (by decide +kernel)) FC.pc3 (by decide +kernel)) (by decide +kernel)
  · exact checkNine (countExtend (countExtend (countExtend (countExtend (countExtend (countExtend countUnit FC.pc83623931 (by decide +kernel)) FC.pc929 (by decide +kernel)) FC.pc353 (by decide +kernel)) FC.pc17 (by decide +kernel)) FC.pc5 (by decide +kernel)) FC.pc3 (by decide +kernel)) (by decide +kernel)
  · exact checkNine (countExtend (countExtend (countExtend (countExtend (countExtend (countExtend (countExtend countUnit FC.pc4494603392933 (by decide +kernel)) FC.pc10414721 (by decide +kernel)) FC.pc65951 (by decide +kernel)) FC.pc257 (by decide +kernel)) FC.pc17 (by decide +kernel)) FC.pc5 (by decide +kernel)) FC.pc3 (by decide +kernel)) (by decide +kernel)
  · exact checkNine (countExtend (countExtend (countExtend (countExtend (countExtend (countExtend (countExtend countUnit FC.pc113258009 (by decide +kernel)) FC.pc919901 (by decide +kernel)) FC.pc70607 (by decide +kernel)) FC.pc257 (by decide +kernel)) FC.pc17 (by decide +kernel)) FC.pc5 (by decide +kernel)) FC.pc3 (by decide +kernel)) (by decide +kernel)
  · exact checkNine (countExtend (countExtend (countExtend (countExtend (countExtend (countExtend (countExtend countUnit FC.pc418600093 (by decide +kernel)) FC.pc104499937 (by decide +kernel)) FC.pc929 (by decide +kernel)) FC.pc353 (by decide +kernel)) FC.pc17 (by decide +kernel)) FC.pc5 (by decide +kernel)) FC.pc3 (by decide +kernel)) (by decide +kernel)

theorem z08_of_roots (roots : Roots) :
open scoped Classical in
∀ R : ℕ, 1 < R → Odd R → Squarefree R →
 let k := R.primeFactors.card
 (k ≤ 7 →
 ((2*R.totient < R ∧ R-2*R.totient < k-1+R.minFac) ↔
   R ∈ ({195,
    64005,
    5187,
    1141967133868035,
    18446744047939747845,
    6992962170388485,
    202317618492499837497376768005,
    482093278843953165107205,
    3658018932844533311864835} : Finset ℕ))) ∧
 (8 ≤ k → k ≤ 10 → 5 ≤ R.minFac →
  ¬ (2*R.totient < R ∧ 2*(R-2*R.totient) < k-1+R.minFac)) := by
  intro R hn ho hs
  dsimp only
  constructor
  · intro hk
    constructor
    · rintro ⟨h1, h2⟩
      exact listed_of_roots roots hn ho hs (by omega) h1 (.inl ⟨hk, h2⟩)
    · intro h
      obtain ⟨_,h1,h2⟩ := listed_check h
      have := three_le_min hn ho
      exact ⟨h1,by omega⟩
  · rintro hlo hhi hmin ⟨h1,h2⟩
    have hh := listed_of_roots roots hn ho hs hhi h1 (.inr ⟨hlo,hmin,h2⟩)
    have hc := (listed_check hh).1
    omega

end Zed09
