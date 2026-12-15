import Conjectures.OddPerfect.RedASoleHubAndWindow.RedAFull

/-! Short-order targets in the coprime square repair problem. -/
namespace RedAMulti
open Finset RedAOneStep
open scoped Classical
noncomputable section
variable {j n r s m p q B : ℕ}

/-- The set whose cardinality is called captured in the task. -/
def hitAt (j n q : ℕ) : Prop :=
  ∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sig (p ^ n.factorization p) ∧
    ∃ h ∈ Icc 1 j, p ^ h % q = 1

def caught (j n : ℕ) := n.primeFactors.filter (hitAt j n)

def capBudget (j n m : ℕ) : Prop :=
  (caught j (n*m)).card ≤ 2 * (caught j n).card + 1

theorem caught_left (j : ℕ) (hn : 0 < n) (hm : 0 < m) (hc : n.Coprime m) :
    caught j n ⊆ caught j (n*m) := by
  intro q hq
  obtain ⟨hq,p,hp,hne,hdiv,h⟩ := mem_filter.mp hq
  have hsub := Nat.primeFactors_mono (dvd_mul_right n m) (Nat.mul_ne_zero hn.ne' hm.ne')
  have hnot : ¬p ∣ m := fun hh =>
    Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,Nat.prime_of_mem_primeFactors hp,Nat.dvd_of_mem_primeFactors hp,hh⟩ hc
  refine mem_filter.mpr ⟨hsub hq,p,hsub hp,hne,?_,h⟩
  rwa [Nat.factorization_mul hn.ne' hm.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnot,add_zero]

theorem caught_budget (hn : 0 < n) (a : Completion n m) (budget : capBudget j n m) :
    (caught j m).card ≤ (caught j n).card + 1 := by
  have hdis : Disjoint (caught j n) (caught j m) :=
    Disjoint.mono (filter_subset _ _) (filter_subset _ _) a.cop.disjoint_primeFactors
  have hsub : caught j n ∪ caught j m ⊆ caught j (n*m) := by
    refine union_subset (caught_left j hn a.pos a.cop) ?_
    rw [mul_comm]
    exact caught_left j a.pos hn a.cop.symm
  have h := (card_le_card hsub).trans budget
  rw [card_union_of_disjoint hdis] at h
  omega

def outRow (m p : ℕ) := ∑ i ∈ range (m.factorization p+1), p^i

theorem geom_gt (hp : 1 < p) {d : ℕ} (hd : 1 < d) :
    1 < ∑ i ∈ range d, p^i := by
  have h := single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr hd)
  rw [pow_one] at h
  exact hp.trans_le h

theorem row_gt (hp : p ∈ m.primeFactors) : 1 < outRow m p := by
  obtain ⟨hpr,hd,hm⟩ := Nat.mem_primeFactors.mp hp
  exact geom_gt hpr.one_lt (by have := hpr.factorization_pos_of_dvd hm hd; omega)

theorem row_prod (hm : 0 < m) : sig m = ∏ p ∈ m.primeFactors, outRow m p :=
  Nat.sum_divisors hm.ne'

theorem row_capture (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors)
    (hj : m.factorization p < j) (hdiv : q ∣ outRow m p) : q ∈ caught j m := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have pq := Nat.prime_of_mem_primeFactors hq
  have he : outRow m p * (p-1) + 1 = p^(m.factorization p+1) := by
    simpa only [Nat.sub_add_cancel pp.one_lt.le,outRow] using
      geom_sum_mul_add (p-1) (m.factorization p+1)
  have hmod : p^(m.factorization p+1) % q = 1 := by
    rw [← he, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdiv _),
      Nat.mod_eq_of_lt pq.one_lt,zero_add,Nat.mod_eq_of_lt pq.one_lt]
  have hne : p ≠ q := by
    rintro rfl
    rw [Nat.mod_eq_zero_of_dvd (dvd_pow_self p (Nat.succ_ne_zero _))] at hmod
    contradiction
  refine mem_filter.mpr ⟨hq,p,hp,hne,?_,_,mem_Icc.mpr ⟨by omega,hj⟩,hmod⟩
  change q ∣ ∑ x ∈ (p^m.factorization p).divisors, x
  rw [← ArithmeticFunction.sigma_one_apply,ArithmeticFunction.sigma_one_apply_prime_pow pp]
  exact hdiv

/-- Any collection of rows which each hit some member of T must be paid
for by the sum of the actual column valuations on T. -/
theorem incidence {U T : Finset ℕ} (hm : 0 < m) (hu : U ⊆ m.primeFactors)
    (ht : ∀ p ∈ U, ∃ q ∈ T, q.Prime ∧ q ∣ outRow m p) :
    U.card ≤ ∑ q ∈ T, (sig m).factorization q := by
  calc
    U.card = ∑ _ ∈ U, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ U, ∑ q ∈ T, (outRow m p).factorization q := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨q,hq,hpr,hd⟩ := ht p hp
      have hpos : 0 < outRow m p := lt_trans Nat.zero_lt_one (row_gt (hu hp))
      exact (hpr.factorization_pos_of_dvd hpos.ne' hd).trans_le
        (single_le_sum (fun _ _ => Nat.zero_le _) hq)
    _ ≤ _ := by
      rw [sum_comm,row_prod hm]
      refine sum_le_sum fun q _ => ?_
      rw [Nat.factorization_prod_apply (fun p hp =>
        (lt_trans Nat.zero_lt_one (row_gt hp)).ne')]
      exact sum_le_sum_of_subset hu

theorem ticket_bound (d : Seed j n r s) (a : Completion n m)
    {U T : Finset ℕ} (hu : U ⊆ m.primeFactors) (ht : T ⊆ m.primeFactors)
    (hc : ∀ p ∈ U, ∀ q ∈ m.primeFactors, q ∣ outRow m p → q ∈ T) :
    U.card ≤ 1 + ∑ q ∈ T, (m/s).factorization q := by
  have hrm : ¬r ∣ m := fun h =>
    Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,d.hr,d.hrn,h⟩ a.cop
  have hrt : r ∉ T := fun h => hrm (Nat.dvd_of_mem_primeFactors (ht h))
  have hacc : ∀ p ∈ U, ∃ q ∈ insert r T, q.Prime ∧ q ∣ outRow m p := by
    intro p hp
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (row_gt (hu hp)).ne'
    have hdv : q ∣ sig m := by
      rw [row_prod a.pos]
      exact hd.trans (dvd_prod_of_mem (outRow m) (hu hp))
    refine ⟨q,?_,hq,hd⟩
    rw [paid_balance d a] at hdv
    rcases hq.dvd_mul.mp hdv with h|h
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq d.hr).mp h))
    · have hm := h.trans (Nat.div_dvd_of_dvd (s_dvd d a))
      exact mem_insert_of_mem (hc p hp q (Nat.mem_primeFactors.mpr ⟨hq,hm,a.pos.ne'⟩) hd)
  refine (incidence a.pos hu hacc).trans ?_
  have hpos := Nat.div_pos (Nat.le_of_dvd a.pos (s_dvd d a)) d.hs
  have hr0 := Nat.factorization_eq_zero_of_not_dvd
    (show ¬ r ∣ m/s from fun h => hrm (h.trans (Nat.div_dvd_of_dvd (s_dvd d a))))
  rw [paid_balance d a,Nat.factorization_mul d.hr.ne_zero hpos.ne',d.hr.factorization,
    sum_insert hrt,Finsupp.add_apply,Finsupp.single_eq_same,hr0,add_zero]
  apply Nat.add_le_add_left
  refine sum_le_sum fun q hq => ?_
  have hne : r ≠ q := by rintro rfl; exact hrt hq
  rw [Finsupp.add_apply,Finsupp.single_eq_of_ne (Ne.symm hne),zero_add]

end
end RedAMulti

