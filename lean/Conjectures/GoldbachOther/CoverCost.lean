import Mathlib

namespace CoverCostAux

noncomputable section
abbrev Terms := List (ℂ × ℂ)

def ev (l : Terms) (a : ℕ) : ℂ :=
  (l.map fun t => t.1 * t.2 ^ a).sum

lemma step (l : Terms) (z : ℂ) (a : ℕ) :
    ev (l.map fun t => (t.1 * (t.2 - z), t.2)) a =
    ev l (a+1) - z * ev l a := by
  induction l with
  | nil => simp [ev]
  | cons t l ih =>
    simp only [ev, List.map_cons, List.sum_cons, pow_succ] at ih ⊢
    rw [ih]
    ring

lemma propagate (l : Terms) (h : ∀ a : ℕ, 1 ≤ a → a ≤ l.length → ev l a = 0) :
    ∀ a : ℕ, 1 ≤ a → ev l a = 0 := by
  cases l with
  | nil => simp [ev]
  | cons t l =>
    have recu (a : ℕ) : ev (l.map fun u => (u.1 * (u.2 - t.2), u.2)) a =
        ev (t::l) (a+1) - t.2 * ev (t::l) a := by
      rw [step]
      simp only [ev, List.map_cons, List.sum_cons, pow_succ]
      ring
    have hz := propagate (l.map fun u => (u.1 * (u.2 - t.2), u.2)) (by
      intro a ha hb
      simp only [List.length_map] at hb
      rw [recu, h _ (by omega) (by simp; omega), h _ ha (by simp; omega)]
      ring)
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => exact h 1 le_rfl (by simp)
    | succ b hb ihb =>
      have he := hz b hb
      rw [recu, ihb, mul_zero, sub_zero] at he
      exact he
termination_by l.length
decreasing_by subst_vars; simp

def extend (l : Terms) (z c : ℂ) : Terms :=
  l.map (fun t => (t.1, t.2 * z)) ++ l.map (fun t => (-c * t.1, t.2))

lemma evalExtend (l : Terms) (z c : ℂ) (a : ℕ) :
    ev (extend l z c) a = ev l a * (z ^ a - c) := by
  induction l with
  | nil => simp [extend, ev]
  | cons t l ih =>
    simp only [extend, ev, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, mul_pow] at ih ⊢
    linear_combination ih

lemma build (n : ℕ) (S : Finset ℕ) (hp : ∀ q ∈ S, Nat.Prime q ∧ Odd q) :
    ∃ l : Terms, l.length ≤ 4 ^ S.card ∧ ∀ a : ℕ,
      ev l a = 0 ↔ ∃ q ∈ S, Nat.ModEq q n (2 * a ^ 2) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[(1,1)], by simp, by simp [ev]⟩
  | @insert q S hq ih =>
    obtain ⟨l, hl, he⟩ := ih fun r hr => hp r (Finset.mem_insert_of_mem hr)
    obtain ⟨pq, oq⟩ := hp q (by simp)
    have : Fact q.Prime := ⟨pq⟩
    have h2 : (2 : ZMod q) ≠ 0 := by
      have hlt : 2 < q := by have := pq.two_le; obtain ⟨k,hk⟩ := oq; omega
      have hn : ¬ q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hlt
      simpa using (mt (ZMod.natCast_eq_zero_iff 2 q).mp hn)
    simp only [Finset.exists_mem_insert, Finset.card_insert_of_notMem hq, pow_succ (4 : ℕ) S.card]
    by_cases hr : ∃ b : ℕ, Nat.ModEq q n (2 * b ^ 2)
    · obtain ⟨b, hb⟩ := hr
      let χ : AddChar (ZMod q) ℂ := ZMod.stdAddChar
      have hc (a : ℕ) : χ 1 ^ a = χ (a : ZMod q) := by
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
      refine ⟨extend (extend l (χ 1) (χ (b : ZMod q))) (χ 1) (χ (-(b : ZMod q))), ?_, ?_⟩
      · simp only [extend, List.length_append, List.length_map]
        omega
      intro a
      have ha : Nat.ModEq q n (2 * a ^ 2) ↔
          (a : ZMod q) = b ∨ (a : ZMod q) = -(b : ZMod q) := by
        rw [← ZMod.natCast_eq_natCast_iff] at hb ⊢
        rw [hb, eq_comm]
        push_cast
        rw [mul_right_inj' h2, sq_eq_sq_iff_eq_or_eq_neg]
      have inj : Function.Injective χ := ZMod.injective_stdAddChar
      rw [evalExtend, evalExtend, mul_eq_zero, mul_eq_zero, he, hc,
        sub_eq_zero, sub_eq_zero, inj.eq_iff, inj.eq_iff, ha]
      exact (or_assoc).trans or_comm
    · refine ⟨l, by omega, fun a => ?_⟩
      simp [he, show ¬ Nat.ModEq q n (2 * a ^ 2) from fun h => hr ⟨a,h⟩]

end
end CoverCostAux
open CoverCostAux

theorem Conjectures.GoldbachOther.CoverCost : (by
  classical
  exact ∀ (n : ℕ) (S : Finset ℕ), (∀ q ∈ S, Nat.Prime q ∧ Odd q) →
    ∀ A : ℕ, (∀ a : ℕ, 1 ≤ a → a ≤ A → ∃ q ∈ S, Nat.ModEq q n (2 * a ^ 2)) →
      A < 9 ^ S.card) := by
  classical
  intro n S hp A h
  obtain ⟨l,hl,he⟩ := build n S hp
  by_contra! hA
  have hz := propagate l (fun a ha hb => (he a).mpr
    (h a ha (hb.trans (hl.trans ((Nat.pow_le_pow_left (by decide : 4 ≤ 9) S.card).trans hA)))))
  let r := fun q : ℕ => if q ∣ n then 1 else 0
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset r (fun i : ℕ => i) S
    (fun i hi => (hp i hi).1.ne_zero)
    (fun i hi j hj hij => (Nat.coprime_primes (hp i hi).1 (hp j hj).1).mpr hij)
  let m := ∏ i ∈ S, i
  have hm : 0 < m := Finset.prod_pos fun i hi => (hp i hi).1.pos
  obtain ⟨q,hq,heq⟩ := (he (k+m)).mp (hz _ (by omega))
  have hd : q ∣ m := Finset.dvd_prod_of_mem (fun i : ℕ => i) hq
  have hr : Nat.ModEq q (k+m) (r q) := by
    simpa using (hk q hq).add (Nat.modEq_zero_iff_dvd.mpr hd)
  have hc := heq.trans ((hr.pow 2).mul_left 2)
  by_cases hn : q ∣ n
  · have ht : Nat.ModEq q 2 0 := by
      simpa [r, hn] using hc.symm.trans (Nat.modEq_zero_iff_dvd.mpr hn)
    have hq2 := (hp q hq).1.two_le
    obtain ⟨j,hj⟩ := (hp q hq).2
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < q))
      (Nat.modEq_zero_iff_dvd.mp ht)
  · exact hn (Nat.modEq_zero_iff_dvd.mp (by simpa [r,hn] using hc))
