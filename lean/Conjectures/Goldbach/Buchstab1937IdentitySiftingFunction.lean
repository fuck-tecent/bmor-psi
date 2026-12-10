import Mathlib
open Finset
theorem Conjectures.Goldbach.Buchstab1937IdentitySiftingFunction : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (P : ℕ → Prop) (w z : ℕ), 2 ≤ w → w ≤ z →
  ((A.filter (fun a : ℕ => ∀ q : ℕ, q < z → Nat.Prime q → P q → ¬(q ∣ a))).card : ℤ) =
  ((A.filter (fun a : ℕ => ∀ q : ℕ, q < w → Nat.Prime q → P q → ¬(q ∣ a))).card : ℤ) -
  Finset.sum ((Finset.Ico w z).filter (fun p : ℕ => Nat.Prime p ∧ P p))
    (fun p : ℕ =>
      (((A.filter (fun a : ℕ => p ∣ a)).filter
        (fun a : ℕ => ∀ q : ℕ, q < p → Nat.Prime q → P q → ¬(q ∣ a))).card : ℤ))) := by
  classical
  intro A P w z hw hwz
  letI := Classical.propDecidable
  let safe := fun (p a : ℕ) => ∀ q < p, Nat.Prime q → P q → ¬q ∣ a
  let B := fun p => A.filter (safe p)
  let C := fun p => (A.filter (p ∣ ·)).filter (safe p)
  let term := fun p => if p.Prime ∧ P p then ((C p).card:ℤ) else 0
  have step (p : ℕ) : ((B (p+1)).card:ℤ) = ((B p).card:ℤ)-term p := by
    by_cases hh : p.Prime ∧ P p
    · have same : B (p+1) = (B p).filter (fun a => ¬p ∣ a) := by
        ext a
        simp only [B,mem_filter]
        constructor
        · rintro ⟨ha,h⟩
          exact ⟨⟨ha,fun q hq => h q (Nat.lt_succ_of_lt hq)⟩,h p (Nat.lt_succ_self p) hh.1 hh.2⟩
        · rintro ⟨⟨ha,h⟩,hp⟩
          refine ⟨ha,fun q hq hprime hP => ?_⟩
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hlt|rfl
          · exact h _ hlt hprime hP
          · exact hp
      have flip : C p = (B p).filter (p ∣ ·) := by ext a; simp [C,B,and_assoc,and_left_comm,and_comm]
      have h := card_filter_add_card_filter_not (s:=B p) (p ∣ ·)
      rw [same,show term p=((C p).card:ℤ) from if_pos hh,flip]
      apply eq_sub_of_add_eq
      exact_mod_cast (add_comm ..).trans h
    · have same : B (p+1)=B p := by
        ext a
        simp only [B,mem_filter]
        refine and_congr_right fun _ => ⟨fun h q hq => h q (Nat.lt_succ_of_lt hq),?_⟩
        intro h q hq hprime hP
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hlt|rfl
        · exact h _ hlt hprime hP
        · exact (hh ⟨hprime,hP⟩).elim
      simp [same,term,hh]
  change ((B z).card:ℤ) = ((B w).card:ℤ)-∑ p ∈ (Ico w z).filter (fun p => p.Prime ∧ P p), ((C p).card:ℤ)
  rw [sum_filter]
  change ((B z).card:ℤ) = ((B w).card:ℤ)-∑ p ∈ Ico w z,term p
  induction z,hwz using Nat.le_induction with
  | base => simp
  | succ i hi ih => rw [step,ih,sum_Ico_succ_top hi]; ring

