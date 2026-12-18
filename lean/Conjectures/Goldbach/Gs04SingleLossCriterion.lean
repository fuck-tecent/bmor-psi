import Mathlib

open Finset
namespace LossGS

def good (A : Finset ℕ) := ∀ p ∈ A, Nat.Prime p
def V (A : Finset ℕ) := A.powerset.image fun s => ∏ p ∈ s, p
def full (A : Finset ℕ) := ∀ t : ℕ, t ≤ (∑ a ∈ A, a) →
  ∃ S : Finset ℕ, S ⊆ A ∧ (∑ a ∈ S, a) = t
def bound (A : Finset ℕ) := ∀ r ∈ A, r ≤ 1 + ∏ s ∈ A.filter (· < r), (s+1)

lemma memV {A : Finset ℕ} (h : good A) {d : ℕ} :
    d ∈ V A ↔ Squarefree d ∧ d.primeFactors ⊆ A := by
  simp only [V, mem_image, mem_powerset]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have e := Nat.primeFactors_prod (s := s) (fun p hp => h p (hs hp))
    refine ⟨?_, by rw [e]; exact hs⟩
    have hh := Nat.squarefree_prod_primeFactors (∏ p ∈ s, p)
    rw [e] at hh
    exact hh
  · rintro ⟨hd, hs⟩
    exact ⟨_, hs, Nat.prod_primeFactors_of_squarefree hd⟩

lemma total {A : Finset ℕ} (h : good A) :
    (∑ d ∈ V A, d) = ∏ p ∈ A, (p+1) := by
  unfold V
  rw [sum_image, prod_add_one]
  intro s hs t ht e
  have es := Nat.primeFactors_prod (s := s) (fun p hp => h p (mem_powerset.mp hs hp))
  have et := Nat.primeFactors_prod (s := t) (fun p hp => h p (mem_powerset.mp ht hp))
  exact es.symm.trans ((congrArg Nat.primeFactors e).trans et)

lemma need {A : Finset ℕ} (h : good A) (c : full (V A)) : bound A := by
  intro r hr
  have rv : r ∈ V A := mem_image.mpr ⟨{r}, mem_powerset.mpr (singleton_subset_iff.mpr hr), by simp⟩
  have le : r ≤ ∑ d ∈ V A, d := single_le_sum (f := id) (by intros; omega) rv
  obtain ⟨S, hs, he⟩ := c (r-1) (by omega)
  have sub : S ⊆ V (A.filter (· < r)) := by
    intro d hd
    obtain ⟨sq, inc⟩ := (memV h).mp (hs hd)
    refine (memV (A := A.filter (· < r)) (fun p hp => h p (mem_filter.mp hp).1)).mpr ⟨sq, ?_⟩
    intro p hp
    have dl : d ≤ ∑ x ∈ S, x := single_le_sum (f := id) (by intros; omega) hd
    have pl := Nat.le_of_dvd (Nat.pos_of_ne_zero sq.ne_zero) (Nat.mem_primeFactors.mp hp).2.1
    have := (h r hr).pos
    exact mem_filter.mpr ⟨inc hp, by omega⟩
  have l : (∑ d ∈ S, d) ≤ ∑ d ∈ V (A.filter (· < r)), d := sum_le_sum_of_subset sub
  rw [total (fun p hp => h p (mem_filter.mp hp).1)] at l
  omega

lemma splitNum (p M t : ℕ) (hp : 0 < p) (hb : p ≤ 1 + M) (ht : t ≤ (p+1)*M) :
    ∃ a b : ℕ, a ≤ M ∧ b ≤ M ∧ a + p*b = t := by
  by_cases l : t < M*p
  · exact ⟨t % p, t / p, by have := Nat.mod_lt t hp; omega,
      ((Nat.div_lt_iff_lt_mul hp).mpr l).le, by rw [add_comm, Nat.div_add_mod]⟩
  rw [add_mul, one_mul] at ht
  rw [mul_comm M] at l
  exact ⟨t-p*M, M, by omega, le_rfl, by omega⟩

lemma sufficesV {A : Finset ℕ} (h : good A) (b : bound A) : full (V A) := by
  induction A using Finset.induction_on_max with
  | empty =>
    intro t ht
    simp [V] at ht
    interval_cases t
    · exact ⟨∅, empty_subset _, by simp⟩
    · exact ⟨{1}, by simp [V], by simp⟩
  | insert p A lt ih =>
    have np : p ∉ A := fun hp => (lt p hp).false
    have ha : good A := fun r hr => h r (mem_insert_of_mem hr)
    have pp := h p (mem_insert_self p A)
    have c := ih ha (by
      intro r hr
      have br := b r (mem_insert_of_mem hr)
      simpa [filter_insert, (lt r hr).not_gt] using br)
    have bp := b p (mem_insert_self p A)
    rw [filter_insert, ite_eq_right (lt_irrefl p), filter_true_of_mem lt] at bp
    intro t ht
    rw [total h, prod_insert np, ← total ha] at ht
    rw [← total ha] at bp
    obtain ⟨a, d, al, dl, eq⟩ := splitNum _ _ _ pp.pos bp ht
    obtain ⟨X, hx, ex⟩ := c a al
    obtain ⟨Y, hy, ey⟩ := c d dl
    have dis : Disjoint X (Y.image (p * ·)) := by
      rw [disjoint_left]
      intro x xx xy
      obtain ⟨y, _, rfl⟩ := mem_image.mp xy
      obtain ⟨sq, inc⟩ := (memV ha).mp (hx xx)
      exact np (inc (Nat.mem_primeFactors.mpr ⟨pp, dvd_mul_right _ _, sq.ne_zero⟩))
    refine ⟨X ∪ Y.image (p * ·), union_subset ?_ ?_, ?_⟩
    · intro x xx
      obtain ⟨sq, inc⟩ := (memV ha).mp (hx xx)
      exact (memV h).mpr ⟨sq, inc.trans (subset_insert _ _)⟩
    · intro x xx
      obtain ⟨y, yy, rfl⟩ := mem_image.mp xx
      obtain ⟨s, hs, rfl⟩ := mem_image.mp (hy yy)
      have sub := mem_powerset.mp hs
      exact mem_image.mpr ⟨insert p s, mem_powerset.mpr (insert_subset_insert p sub),
        prod_insert (fun hp => np (sub hp))⟩
    · rw [sum_union dis, sum_image, ← mul_sum, ex, ey, eq]
      exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left pp.pos e

lemma dropV {A : Finset ℕ} (h : good A) {u : ℕ} (hu : Nat.Prime u) :
    (V A).filter (fun d => ¬ u ∣ d) = V (A.erase u) := by
  ext d
  rw [mem_filter, memV h, memV (A := A.erase u) (fun p hp => h p (mem_erase.mp hp).2)]
  constructor
  · rintro ⟨⟨sq, sub⟩, nd⟩
    refine ⟨sq, fun p hp => mem_erase.mpr ⟨?_, sub hp⟩⟩
    rintro rfl
    exact nd (Nat.mem_primeFactors.mp hp).2.1
  · rintro ⟨sq, sub⟩
    exact ⟨⟨sq, sub.trans (erase_subset _ _)⟩, fun dv =>
      (mem_erase.mp (sub (Nat.mem_primeFactors.mpr ⟨hu, dv, sq.ne_zero⟩))).1 rfl⟩

end LossGS
open LossGS

theorem Conjectures.Goldbach.Gs04SingleLossCriterion : (by
  classical
  exact
    let D := fun m : ℕ => (Finset.Icc 1 m).filter (fun d => d ∣ m ∧ Squarefree d)
    let P := fun m : ℕ => (Finset.Icc 1 m).filter (fun r => Nat.Prime r ∧ r ∣ m)
    let T := fun m r : ℕ => (P m).filter (fun s => s < r)
    let C := fun A : Finset ℕ => ∀ t : ℕ, t ≤ (∑ a ∈ A, a) → ∃ S : Finset ℕ, S ⊆ A ∧ (∑ a ∈ S, a) = t
    let R := fun m : ℕ => C (D m) ∧ ∀ r ∈ P m, 5 ≤ r → C ((D m).filter (fun d => ¬ r ∣ d))
    let G := fun m r : ℕ => ∀ u : ℕ, (u = 1 ∨ (u ∈ T m r ∧ 5 ≤ u)) →
      r ≤ 1 + ∏ s ∈ (T m r).erase u, (s+1)
    ∀ m : ℕ, 0 < m → (R m ↔ ∀ r ∈ P m, G m r)) := by
  classical
  intro D P T C R G m hm
  have h : good (P m) := fun p hp => (mem_filter.mp hp).2.1
  have pe : P m = m.primeFactors := by
    ext p
    rw [Nat.mem_primeFactors]
    constructor
    · intro hp
      exact ⟨h p hp, (mem_filter.mp hp).2.2, hm.ne'⟩
    · rintro ⟨pr, dv, _⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos, Nat.le_of_dvd hm dv⟩, pr, dv⟩
  have de : D m = V (P m) := by
    ext d
    rw [memV h, pe, ← Nat.prod_primeFactors_dvd_iff hm.ne']
    constructor
    · intro hd
      obtain ⟨_, dv, sq⟩ := mem_filter.mp hd
      exact ⟨sq, by rwa [Nat.prod_primeFactors_of_squarefree sq]⟩
    · rintro ⟨sq, dv⟩
      rw [Nat.prod_primeFactors_of_squarefree sq] at dv
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero sq.ne_zero, Nat.le_of_dvd hm dv⟩, dv, sq⟩
  have one (r : ℕ) : 1 ∉ T m r := fun e => Nat.not_prime_one (h 1 (mem_filter.mp e).1)
  change (full (D m) ∧ ∀ u ∈ P m, 5 ≤ u → full ((D m).filter (fun d => ¬ u ∣ d))) ↔ _
  rw [de]
  constructor
  · rintro ⟨c, k⟩ r hr u (rfl | ⟨hu, big⟩)
    · rw [erase_eq_of_notMem (one r)]
      exact need h c r hr
    · obtain ⟨up, lt⟩ := mem_filter.mp hu
      have cu := k u up big
      rw [dropV h (h u up)] at cu
      have br := need (A := (P m).erase u) (fun p hp => h p (mem_erase.mp hp).2)
        cu r (mem_erase.mpr ⟨lt.ne', hr⟩)
      rw [filter_erase] at br
      exact br
  · intro g
    have b : bound (P m) := by
      intro r hr
      have br := g r hr 1 (Or.inl rfl)
      rw [erase_eq_of_notMem (one r)] at br
      exact br
    refine ⟨sufficesV h b, ?_⟩
    intro u hu big
    rw [dropV h (h u hu)]
    apply sufficesV (fun p hp => h p (mem_erase.mp hp).2)
    intro r hr
    have rp := (mem_erase.mp hr).2
    rw [filter_erase]
    by_cases e : u ∈ T m r
    · exact g r rp u (Or.inr ⟨e, big⟩)
    · rw [erase_eq_of_notMem e]
      exact b r rp
