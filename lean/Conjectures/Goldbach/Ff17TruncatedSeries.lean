import Mathlib

open Finset Polynomial
namespace Conjectures.Goldbach.Ff17TruncatedSeries_aux
abbrev R := Polynomial (ZMod 2)

noncomputable def T (w : R → ℝ) (s : Finset R) (k : ℕ) :=
  ∑ D ∈ s.powerset.filter (fun D => (∑ p ∈ D, p.natDegree) ≤ k), ∏ p ∈ D, w p

lemma step (w : R → ℝ) (s : Finset R) (k : ℕ) (a : R) (ha : a ∉ s) :
    T w (insert a s) k = T w s k +
      if a.natDegree ≤ k then w a * T w s (k-a.natDegree) else 0 := by
  unfold T
  simp only [sum_filter, sum_powerset_insert ha]
  congr 1
  split
  · rename_i h
    rw [mul_sum]
    apply sum_congr rfl
    intro D hD
    have hd : a ∉ D := fun e => ha (mem_powerset.mp hD e)
    simp only [sum_insert hd, prod_insert hd, ← Nat.le_sub_iff_add_le' h, mul_ite, mul_zero]
  · rename_i h
    apply sum_eq_zero
    intro D hD
    have hd : a ∉ D := fun e => ha (mem_powerset.mp hD e)
    rw [sum_insert hd, ite_eq_right (by omega)]

set_option maxHeartbeats 800000 in
lemma lower (w b : R → ℝ) (s : Finset R)
    (hb : ∀ p ∈ s, 0 ≤ b p) (hw : ∀ p ∈ s, -b p ≤ w p)
    (hs : ∑ p ∈ s, b p ≤ 8/9) (k : ℕ) :
    1 - ∑ p ∈ s, b p ≤ T w s k ∧ ((∀ p ∈ s, w p ≤ 0) → T w s k ≤ 1) := by
  induction s using Finset.strongInductionOn generalizing k with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|⟨x,hx⟩
    · subst s
      simp [T, sum_filter]
    have pick : ∃ a ∈ s, 0 ≤ w a ∨ ∀ p ∈ s, w p ≤ 0 := by
      by_cases h : ∀ p ∈ s, w p ≤ 0
      · exact ⟨x,hx,.inr h⟩
      push Not at h
      obtain ⟨a,ha,h⟩ := h
      exact ⟨a,ha,.inl h.le⟩
    obtain ⟨a,ha,h⟩ := pick
    have sub := erase_ssubset ha
    have eq := sum_erase_add s b ha
    have ba := hb a ha
    have small : ∑ p ∈ s.erase a, b p ≤ 8/9 := by linarith
    have recu := ih _ sub (fun p hp => hb p (sub.1 hp)) (fun p hp => hw p (sub.1 hp)) small
    have u := recu k
    have v := recu (k-a.natDegree)
    have pos : 0 ≤ T w (s.erase a) (k-a.natDegree) := by linarith [v.1]
    have E := step w (s.erase a) k a (notMem_erase _ _)
    rw [insert_erase ha] at E
    rw [E]
    split
    · constructor
      · rcases h with h|h
        · linarith [u.1, mul_nonneg h pos]
        have up := v.2 (fun p hp => h p (sub.1 hp))
        nlinarith [u.1, hw a ha]
      · intro hn
        exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (hn a ha) pos)).trans
          (u.2 fun p hp => hn p (sub.1 hp))
    · rw [add_zero]
      exact ⟨by linarith [u.1], fun hn => u.2 fun p hp => hn p (sub.1 hp)⟩

lemma mono {p : R} (hp : Irreducible p) : p.Monic := by
  have h : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  exact h _ (leadingCoeff_ne_zero.mpr hp.ne_zero)

noncomputable def B (d : ℕ) : ℝ := if 2 ≤ d then 16/9 * (1/4 : ℝ)^d else 0

lemma mass (s : Finset R) (hs : ∀ p ∈ s, Irreducible p) :
    ∑ p ∈ s, B p.natDegree ≤ 8/9 := by
  let n := s.sup natDegree + 1
  have hm : ∀ p ∈ s, p.natDegree ∈ range (2+n) := by
    intro p hp
    apply mem_range.mpr
    have := le_sup (f := natDegree) hp
    unfold n
    omega
  rw [← sum_fiberwise_of_maps_to (g := natDegree) hm]
  refine le_trans (b := ∑ d ∈ range (2+n), (2:ℝ)^d * B d) (sum_le_sum ?_) ?_
  · intro d _
    let t := s.filter fun p => p.natDegree = d
    have hc : t.card ≤ 2^d := by
      have h := card_le_card_of_injOn (s := t) (t := univ)
        (fun p (i : Fin d) => p.coeff i.val) (fun _ _ => mem_univ _) (by
          intro p hp q hq e
          obtain ⟨hp,dp⟩ := mem_filter.mp hp
          obtain ⟨hq,dq⟩ := mem_filter.mp hq
          ext i
          rcases lt_trichotomy i d with hi|hi|hi
          · exact congrFun e ⟨i,hi⟩
          · rw [hi, ← dp, coeff_natDegree, (mono (hs p hp)).leadingCoeff, dp,
              ← dq, coeff_natDegree, (mono (hs q hq)).leadingCoeff]
          · rw [coeff_eq_zero_of_natDegree_lt (dp.trans_lt hi),
              coeff_eq_zero_of_natDegree_lt (dq.trans_lt hi)])
      simpa [Fintype.card_fun, ZMod.card] using h
    calc
      _ = ∑ _p ∈ t, B d := sum_congr rfl fun p hp => congrArg B (mem_filter.mp hp).2
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast hc
        · unfold B
          split <;> positivity
  · rw [sum_range_add]
    have e : ∀ i : ℕ, (2:ℝ)^(2+i) * B (2+i) = 4/9 * (1/2:ℝ)^i := by
      intro i
      unfold B
      rw [ite_eq_left (by omega), pow_add, pow_add, show (1/2:ℝ) = 2*(1/4) by norm_num, mul_pow]
      ring
    simp only [e, ← mul_sum]
    have z : ∑ d ∈ range 2, (2:ℝ)^d * B d = 0 := by norm_num [sum_range_succ, B]
    rw [z]
    linarith [geom_sum_mul (1/2:ℝ) n, show 0 ≤ (1/2:ℝ)^n by positivity]

lemma estimate (d : ℕ) (hd : 2 ≤ d) :
    -B d ≤ -1 / ((2:ℝ)^d - 1)^2 := by
  have h : (4:ℝ) ≤ 2^d := by
    convert (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd) using 1 <;> norm_num
  unfold B
  rw [ite_eq_left hd, neg_div, neg_le_neg_iff, one_div, div_pow, one_pow,
    show (4:ℝ)^d = (2^d : ℝ)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  have hp : 0 < (2:ℝ)^d - 1 := by linarith
  field_simp
  nlinarith

end Conjectures.Goldbach.Ff17TruncatedSeries_aux
open Conjectures.Goldbach.Ff17TruncatedSeries_aux

theorem Conjectures.Goldbach.Ff17TruncatedSeries : (by
  classical
  exact
    let w := fun (H p : Polynomial (ZMod 2)) =>
      let v := (2 : ℝ)^p.natDegree - 1
      if p ∣ H then 1/v else -1/v^2
    let S := fun (n : ℕ) (P : Finset (Polynomial (ZMod 2))) (H : Polynomial (ZMod 2)) =>
      ∑ D ∈ P.powerset.filter (fun D => (∑ p ∈ D, p.natDegree) ≤ n/2), ∏ p ∈ D, w H p
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P : Finset (Polynomial (ZMod 2))) (H : Polynomial (ZMod 2)),
      (∀ p ∈ P, Irreducible p) → H ≠ 0 → H.natDegree ≤ n →
      Polynomial.X * (Polynomial.X + 1) ∣ H → (1 : ℝ)/32 ≤ S n P H) := by
  classical
  intro w S
  refine ⟨0, ?_⟩
  intro n _ P H hir _ _ had
  have hb : ∀ p ∈ P, 0 ≤ B p.natDegree := by
    intro p _
    unfold B
    split <;> positivity
  have hw : ∀ p ∈ P, -B p.natDegree ≤ w H p := by
    intro p hp
    dsimp only [w]
    split
    · have ht : 0 ≤ (2:ℝ)^p.natDegree - 1 :=
        sub_nonneg.mpr (one_le_pow₀ (by norm_num))
      exact (neg_nonpos.mpr (hb p hp)).trans (by positivity)
    · rename_i hn
      apply estimate
      by_contra! h
      have hm := mono (hir p hp)
      have cases2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      apply hn
      apply dvd_trans _ had
      by_cases hz : p.natDegree = 0
      · have hc := coeff_natDegree (p := p)
        rw [hz, hm.leadingCoeff] at hc
        rw [eq_C_of_natDegree_eq_zero hz, hc, map_one]
        exact one_dvd _
      have he := hm.eq_X_add_C (by omega)
      rcases cases2 (p.coeff 0) with e|e
      · rw [he, e, map_zero, add_zero]
        exact dvd_mul_right _ _
      · rw [he, e, map_one]
        exact dvd_mul_left _ _
  have h := mass P hir
  exact le_trans (by linarith : (1:ℝ)/32 ≤ 1 - ∑ p ∈ P, B p.natDegree)
    (lower (w H) (fun p => B p.natDegree) P hb hw h (n/2)).1
