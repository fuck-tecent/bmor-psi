import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Divisors
import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Reduction

namespace SignedDebit
open Finset MidpointRows MidpointWindow MidpointSeed MidpointWorkbench MidpointDebit
open scoped Classical
noncomputable section

def marked (r t : ℕ) := if r = t then r else r*t

structure Parameters (N D L r t : ℕ) (X : ℝ) : Prop where
  first : r.Prime
  second : t.Prime
  above : (N:ℝ)^cutoff ≤ X
  left : X ≤ (r:ℝ)
  right : X ≤ (t:ℝ)
  level : X ≤ (L:ℝ)
  enough : 1 < L
  fit : marked r t * L ≤ D

variable {N D L r t n : ℕ} {X : ℝ}

theorem Parameters.pos (h : Parameters N D L r t X) : 0 < marked r t := by
  unfold marked
  split
  · exact h.first.pos
  · exact Nat.mul_pos h.first.pos h.second.pos

theorem Parameters.divides (h : Parameters N D L r t X) (hn : 0 < n) :
    marked r t ∣ n ↔ r ∈ n.primeFactors ∧ t ∈ n.primeFactors := by
  simp only [Nat.mem_primeFactors,h.first,h.second,ne_eq,hn.ne',not_false_eq_true,true_and,and_true]
  by_cases e : r = t
  · simp [marked,e]
  rw [marked,ite_eq_right e]
  exact ⟨fun hd => ⟨(dvd_mul_right _ _).trans hd,(dvd_mul_left _ _).trans hd⟩,
    fun hh => ((Nat.coprime_primes h.first h.second).mpr e).mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩

theorem Parameters.support (h : Parameters N D L r t X) {v : Finset ℕ → ℝ}
    (hv : ∀ s, |v s| ≤ 1) : Supported N D r t (liftWeight N (marked r t) L X v) := by
  obtain ⟨hr,ht⟩ := (h.divides h.pos).mp dvd_rfl
  exact lift_supported hv (mem_filter.mpr ⟨hr,h.above.trans h.left⟩)
    (mem_filter.mpr ⟨ht,h.above.trans h.right⟩)

theorem Parameters.eval_eq (h : Parameters N D L r t X) (hn : 0 < n) {v : Finset ℕ → ℝ}
    (hz : ∀ s : Finset ℕ, L ≤ s.prod id → v s = 0) :
    eval D n (liftWeight N (marked r t) L X v) =
      if marked r t ∣ n then ∑ s ∈ (primes N X ∩ n.primeFactors).powerset, v s else 0 := by
  apply lift_eval h.pos h.fit hn _ hz
  intro p hp
  obtain ⟨_,hpr,hlt⟩ := mem_filter.mp hp
  have h₁ := (Nat.coprime_primes h.first hpr).mpr
    (ne_of_gt (by exact_mod_cast (hlt.trans_le h.left)))
  have h₂ := (Nat.coprime_primes h.second hpr).mpr
    (ne_of_gt (by exact_mod_cast (hlt.trans_le h.right)))
  unfold marked
  split
  · exact h₁
  · exact Nat.coprime_mul_iff_left.mpr ⟨h₁,h₂⟩

theorem sift_eq (h : Parameters N D L r t X) (hn : 0 < n) (hu : n ≤ N) :
    sift N r t n X ↔ marked r t ∣ n ∧ primes N X ∩ n.primeFactors = ∅ := by
  rw [h.divides hn]
  constructor
  · rintro ⟨hr,ht,hh⟩
    refine ⟨⟨hr,ht⟩,eq_empty_iff_forall_notMem.mpr ?_⟩
    intro p hp
    obtain ⟨hl,hp⟩ := mem_inter.mp hp
    exact (not_lt_of_ge (hh p hp)) (mem_filter.mp hl).2.2
  · rintro ⟨⟨hr,ht⟩,he⟩
    refine ⟨hr,ht,?_⟩
    intro p hp
    by_contra! hl
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpn := (Nat.le_of_mem_primeFactors hp).trans hu
    exact eq_empty_iff_forall_notMem.mp he p (mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hpr,hl⟩,hp⟩)

theorem rosser_upper (h : Parameters N D L r t X) :
    Majorant N D r t X (liftWeight N (marked r t) L X (upperRosserSetWeight L)) := by
  refine ⟨h.support (by intro s; unfold upperRosserSetWeight; split_ifs <;> norm_num),?_⟩
  intro n hn hu
  rw [h.eval_eq hn (fun s hs => by unfold upperRosserSetWeight;
                                      rw [ite_eq_right (fun e => (not_lt.mpr hs) e.1)])]
  simp only [sift_eq h hn hu]
  by_cases hm : marked r t ∣ n
  · simp only [hm, true_and,ite_true]
    rcases (primes N X ∩ n.primeFactors).eq_empty_or_nonempty with he|he
    · simp [he,upperRosserSetWeight,h.enough,UpperRosserAdmissibleSet]
    · rw [ite_eq_right (nonempty_iff_ne_empty.mp he)]
      exact sum_upperRosserSetWeight_nonneg he
        (fun _ hp => Nat.prime_of_mem_primeFactors (mem_inter.mp hp).2)
        (fun _ hp => by exact_mod_cast ((mem_filter.mp (mem_inter.mp hp).1).2.2.trans_le h.level))
  · simp [hm]

theorem rosser_lower (h : Parameters N D L r t X) :
    Minorant N D r t X (liftWeight N (marked r t) L X (lowerRosserSetWeight L)) := by
  refine ⟨h.support (by intro s; unfold lowerRosserSetWeight; split_ifs <;> norm_num),?_⟩
  intro n hn hu
  rw [h.eval_eq hn (fun s hs => by unfold lowerRosserSetWeight;
                                      rw [ite_eq_right (fun e => (not_lt.mpr hs) e.1)])]
  simp only [sift_eq h hn hu]
  by_cases hm : marked r t ∣ n
  · simp only [hm, true_and,ite_true]
    rcases (primes N X ∩ n.primeFactors).eq_empty_or_nonempty with he|he
    · simp [he,lowerRosserSetWeight,h.enough,LowerRosserAdmissibleSet]
    · rw [ite_eq_right (nonempty_iff_ne_empty.mp he)]
      exact sum_lowerRosserSetWeight_nonpos he
        (fun _ hp => Nat.prime_of_mem_primeFactors (mem_inter.mp hp).2)
        (fun _ hp => by exact_mod_cast ((mem_filter.mp (mem_inter.mp hp).1).2.2.trans_le h.level))
  · simp [hm]

end
end SignedDebit
