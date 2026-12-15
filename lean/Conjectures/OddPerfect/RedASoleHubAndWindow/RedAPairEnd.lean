import Conjectures.OddPerfect.RedASoleHubAndWindow.RedAPureWindow
namespace RedAMulti
open Finset RedAOneStep
open scoped Classical
noncomputable section
variable {j n r s m p q P C : ℕ} {K : Finset ℕ}

theorem cycle_gap {t : ℕ} (ht : 1 < t) (hP : 3 ≤ P) :
    t^(P-1) < cycleSum P t ∧ cycleSum P t < (t+1)^(P-1) := by
  have ht0 : 0 < t := by omega
  induction P, hP using Nat.le_induction with
  | base =>
    constructor <;> norm_num [cycleSum,sum_range_succ]
    nlinarith
  | succ P hP ih =>
    have he : cycleSum (P+1) t = cycleSum P t + t^P := sum_range_succ _ _
    have ha : t^P ≤ t*(t+1)^(P-1) := by
      have hh := Nat.mul_le_mul_left t (Nat.pow_le_pow_left (Nat.le_succ t) (P-1))
      rwa [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ P)] at hh
    rw [he]
    constructor
    · rw [Nat.add_sub_cancel]
      exact Nat.lt_add_of_pos_left (lt_trans (pow_pos ht0 _) ih.1)
    · rw [show P+1-1 = P-1+1 by omega,pow_succ]; nlinarith [ih.2]

theorem pure_exponent {t k : ℕ} (ht : 1 < t) (hP : 3 ≤ P) (he : cycleSum P t = q^k) :
    ¬ (P-1) ∣ k := by
  rintro ⟨u,rfl⟩
  rw [mul_comm,pow_mul] at he
  obtain ⟨h1,h2⟩ := cycle_gap ht hP
  rw [he] at h1 h2
  rcases le_or_gt (q^u) t with h|h
  · exact h1.not_ge (Nat.pow_le_pow_left h _)
  · exact h2.not_ge (Nat.pow_le_pow_left h _)

/-- A finite exclusion criterion only involving potential fresh primes in
the short interval. It is not assumed to hold for every seed. -/
theorem window_exclusion (d : Seed j n r s) (hd : CloseSeed j n) (room : Room j r s)
    (a : Completion n m) (b : LargeBlock P s K) (hj : 24 ≤ j) (hP : 48*j ≤ P)
    (hk : (2*j+5)*C ≤ K.card) (ho : 2*(oddSet s).card ≤ C) (hC : 0 < C)
    (hclosed : ∀ t : ℕ, t.Prime → 2*j < t → 37*t < 960*j → t ∣ n*s) :
    3 ≤ (liftSupport s m).card := by
  have hk' : 1 + (oddSet s).card < K.card := by nlinarith
  have hlo := two_lifts d hd room a b hk' hj hP
  by_contra! bad
  obtain ⟨u,v,hne,h⟩ := card_eq_two.mp (show (liftSupport s m).card = 2 by omega)
  have ordered : ∃ p q, liftSupport s m = {p,q} ∧ p < q := by
    rcases lt_or_gt_of_ne hne with huv|hvu
    · exact ⟨u,v,h,huv⟩
    · exact ⟨v,u,h.trans (pair_comm _ _),hvu⟩
  obtain ⟨p,q,he,hpq⟩ := ordered
  obtain ⟨hp,hcop,hlo',hhi,_⟩ := narrow_pair d hd room a b hj hP he hpq hk ho hC
  exact hcop (hclosed p (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1) hlo' hhi)

end
end RedAMulti

