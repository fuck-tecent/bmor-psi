import Conjectures.OddPerfect.RedASoleHubAndWindow.RedAHighLoad

/-! Use the pairwise coprimality returned by step2_build_A1_T, before
it is discarded in the upstream SeedData construction. -/
namespace RedAMulti
open Finset RedAOneStep
open scoped Classical
noncomputable section
variable {j n r s m p q B : ℕ}

variable {C P : ℕ} {A T : Finset ℕ}

def cycleSum (P p : ℕ) := ∑ i ∈ range P, p^i

theorem separate_support {U : Finset ℕ} (hP : 1 < P)
    (hp : ∀ p ∈ U, p.Prime)
    (sep : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → (cycleSum P p).Coprime (cycleSum P q)) :
    U.card ≤ (∏ p ∈ U, cycleSum P p).primeFactors.card := by
  have hgt : ∀ p ∈ U, 1 < cycleSum P p := fun p h => geom_gt (hp p h).one_lt hP
  have hpos : 0 < ∏ p ∈ U, cycleSum P p :=
    prod_pos (fun p h => lt_trans Nat.zero_lt_one (hgt p h))
  apply card_le_card_of_injOn (fun p => (cycleSum P p).minFac)
  · intro p h
    exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (hgt p h).ne',
      (Nat.minFac_dvd _).trans (dvd_prod_of_mem (cycleSum P) h),hpos.ne'⟩
  · intro p h q k he
    by_contra hne
    have hd : (cycleSum P p).minFac ∣ cycleSum P q := by
      change (cycleSum P p).minFac = (cycleSum P q).minFac at he
      rw [he]
      exact Nat.minFac_dvd _
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨_,Nat.minFac_prime (hgt p h).ne',Nat.minFac_dvd _,hd⟩ (sep p h q k hne)

/-- These data are about a chosen witness, not every seed in the problem. -/
structure WideSeed (j n s C : ℕ) : Prop where
  support : (2*j + 5)*C ≤ s.primeFactors.card
  targets : (caught j n).card ≤ C+1

theorem from_family (hP : 1 < P) (hdis : Disjoint A T)
    (hA : A.card = (2*j+4)*C) (hT : T.card = C)
    (hp : ∀ p ∈ A ∪ T, p.Prime)
    (sep : ∀ p ∈ A ∪ T, ∀ q ∈ A ∪ T, p ≠ q →
      (cycleSum P p).Coprime (cycleSum P q))
    (hs : (∏ p ∈ A ∪ T, cycleSum P p).primeFactors ⊆ s.primeFactors)
    (hc : (caught j n).card ≤ C+1) : WideSeed j n s C := by
  refine ⟨?_,hc⟩
  have h := (separate_support hP hp sep).trans (card_le_card hs)
  rw [card_union_of_disjoint hdis,hA,hT] at h
  rwa [show (2*j+5)*C = (2*j+4)*C + C by ring]

theorem wide_cost (d : Seed j n r s) (a : Completion n m)
    (w : WideSeed j n s C) (hB : 1 ≤ B) (hj : B < j) (budget : capBudget j n m) :
    (2*j+5)*C ≤ B + B*(B-1)*(C+2) + B*highLoad B s m := by
  refine (w.support.trans (high_cost d a hB hj budget)).trans ?_
  have h := Nat.mul_le_mul_left (B*(B-1)) (Nat.add_le_add_right w.targets 1)
  rw [show C+1+1 = C+2 by omega] at h
  omega

theorem four_cost (d : Seed j n r s) (a : Completion n m)
    (w : WideSeed j n s C) (hj : 5 ≤ j) (budget : capBudget j n m) :
    2*j*C ≤ 7*C + 28 + 4*highLoad 4 s m := by
  have h := wide_cost d a w (by decide : 1 ≤ 4) hj budget
  norm_num at h
  linarith only [h]

theorem wide_six (d : Seed j n r s) (a : Completion n m)
    (w : WideSeed j n s C) (hj : 5 ≤ j) (hC : 10 ≤ C)
    (thin : Thin s) (budget : capBudget j n m) :
    (∃ q ∈ freshSet s m, 6 ≤ m.factorization q) ∨
    ∃ q ∈ s.primeFactors, 6 ≤ m.factorization q ∧
      (sqCover s).factorization q < m.factorization q := by
  refine past_four a thin (s_dvd d a) ?_
  have h := four_cost d a w hj budget
  nlinarith only [h,hC,Nat.mul_le_mul_right C hj]

/-- A growing cutoff. The load here counts remaining valuations, not
the number of distinct primes. -/
theorem scale_cost (d : Seed j n r s) (a : Completion n m)
    (w : WideSeed j n s C) (hC : 2 ≤ C) (hB : 2 ≤ B)
    (hscale : B*B ≤ j) (budget : capBudget j n m) :
    B*(C-2) + C + 1 < highLoad B s m := by
  have hj : B < j := by nlinarith only [hB,hscale]
  have h := wide_cost d a w (by omega) hj budget
  apply Nat.lt_of_mul_lt_mul_left (a := B)
  have h1 : B - 1 + 1 = B := Nat.sub_add_cancel (by omega)
  have h2 : C - 2 + 2 = C := Nat.sub_add_cancel hC
  have h3 : B*(B-1)*(C+2) + B*(C+2) = B*B*(C+2) := by
    rw [← add_mul, ← Nat.mul_succ, Nat.succ_eq_add_one,h1]
  have h4 : B*(B*(C-2)) + 2*(B*B) = B*B*C := by
    rw [← mul_assoc, mul_comm 2, ← mul_add, h2]
  nlinarith only [h,h3,h4,hC,Nat.mul_le_mul_right C hscale]

theorem sqrt_escape (d : Seed j n r s) (a : Completion n m) (w : WideSeed j n s C)
    (hj : 4 ≤ j) (hC : 2 ≤ C) (budget : capBudget j n m) :
    ∃ q ∈ m.primeFactors, j.sqrt < m.factorization q ∧
      s.factorization q < m.factorization q := by
  have h := scale_cost d a w hC (Nat.le_sqrt.mpr (show 2 * 2 ≤ j from hj))
    (Nat.sqrt_le j) budget
  exact high_witness (lt_of_le_of_lt (Nat.zero_le _) h) (s_dvd d a)

end
end RedAMulti

