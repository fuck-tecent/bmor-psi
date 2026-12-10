import Mathlib
import Conjectures.Goldbach.SharpMultiplicativeLargeSieve
import Conjectures.NegMoments.BdhUncenteredVarianceClosure

/-!
# Classical sieves: target conjuncts 1, 2, 3

* `conj1`: sharp additive large sieve over Farey fractions, constant `(N - 1) + Q^2`.
* `conj2`: multiplicative large sieve over primitive characters, same constant.
* `conj3`: Gallagher mean-value lemma.

The library gives `N + 1/δ` for `δ`-separated points (`separated_additive_sieve`).
Farey fractions with denominators at most `Q` are `1/(Q(Q-1))`-separated on the circle
for `Q ≥ 2` (`farey_sep`), giving `N + Q^2 - Q ≤ N - 1 + Q^2`; for `Q = 1` there is a single
point, separated for every `δ > 0`, and letting `δ → ∞` gives the constant `N`.
-/

namespace DISoft

open Finset
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann
open OAI.LargePrimeGaps

/-- Separation of two distinct fractions `a/q`, `b/q'` in `[0,1)` with denominators at most `Q`. -/
theorem farey_sep {Q q q' a b : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Q) (hq1' : 1 ≤ q') (hqQ' : q' ≤ Q)
    (ha : a < q) (hb : b < q') (hne : (a : ℝ) / q ≠ (b : ℝ) / q') (m : ℤ) {δ : ℝ} (hδ : 0 < δ)
    (hδQ : δ * ((Q : ℝ) * ((Q : ℝ) - 1)) ≤ 1) :
    δ ≤ |(a : ℝ) / q - (b : ℝ) / q' - m| := by
  have hq : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  have key : ∀ (j : ℤ) (D : ℝ), 0 < D → j ≠ 0 → 1 / D ≤ |(j : ℝ) / D| := by
    intro j D hD hj
    rw [abs_div, abs_of_pos hD]
    apply div_le_div_of_nonneg_right _ hD.le
    have := Int.one_le_abs hj
    have h2 : ((|j| : ℤ) : ℝ) = |(j : ℝ)| := Int.cast_abs
    rw [← h2]; exact_mod_cast this
  -- the difference is not an integer
  have hx0 : 0 ≤ (a : ℝ) / q := by positivity
  have hx1 : (a : ℝ) / q < 1 := (div_lt_one hq).mpr (by exact_mod_cast ha)
  have hy0 : 0 ≤ (b : ℝ) / q' := by positivity
  have hy1 : (b : ℝ) / q' < 1 := (div_lt_one hq').mpr (by exact_mod_cast hb)
  have hnz : (a : ℝ) / q - (b : ℝ) / q' - m ≠ 0 := by
    intro h
    have hlo : (-1 : ℝ) < m := by linarith
    have hhi : (m : ℝ) < 1 := by linarith
    have h1 : (-1 : ℤ) < m := by exact_mod_cast hlo
    have h2 : m < 1 := by exact_mod_cast hhi
    have hm : m = 0 := by omega
    subst hm
    apply hne; simp at h; linarith
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hq1.trans hqQ
  have hqQr : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hqQr' : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
  by_cases hqq : q = q'
  · subst hqq
    set j : ℤ := (a : ℤ) - b - m * q with hj
    have hx : (a : ℝ) / q - (b : ℝ) / q - m = (j : ℝ) / q := by
      rw [hj]; push_cast; field_simp
    have hj0 : j ≠ 0 := by
      intro h0; apply hnz; rw [hx, h0]; simp
    have hab : a ≠ b := by intro h; apply hne; rw [h]
    have hq2 : (2 : ℝ) ≤ q := by
      have : 2 ≤ q := by omega
      exact_mod_cast this
    have hQ2 : (2 : ℝ) ≤ Q := hq2.trans hqQr
    have hδq : δ ≤ 1 / (q : ℝ) := by
      rw [le_div_iff₀ hq]
      have k1 : δ * q ≤ δ * Q := mul_le_mul_of_nonneg_left hqQr hδ.le
      have k2 : δ * Q ≤ δ * ((Q : ℝ) * ((Q : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hδ.le
      linarith
    rw [hx]; exact hδq.trans (key j q hq hj0)
  · set j : ℤ := (a : ℤ) * q' - b * q - m * q * q' with hj
    have hD : (0 : ℝ) < q * q' := mul_pos hq hq'
    have hx : (a : ℝ) / q - (b : ℝ) / q' - m = (j : ℝ) / (q * q') := by
      rw [hj]; push_cast; field_simp
    have hj0 : j ≠ 0 := by
      intro h0; apply hnz; rw [hx, h0]; simp
    have hprod : (q : ℝ) * q' ≤ Q * (Q - 1) := by
      rcases Nat.lt_or_gt_of_ne hqq with h | h
      · have h' : (q : ℝ) + 1 ≤ q' := by exact_mod_cast h
        nlinarith
      · have h' : (q' : ℝ) + 1 ≤ q := by exact_mod_cast h
        nlinarith
    have hδq : δ ≤ 1 / ((q : ℝ) * q') := by
      rw [le_div_iff₀ hD]
      nlinarith
    rw [hx]; exact hδq.trans (key j _ hD hj0)

/-- The separated additive sieve with constant `(L - 1) + Q^2`, given Farey-type separation. -/
theorem sieve_QQ {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (Q : ℕ) (hQ : 1 ≤ Q)
    (hx : ∀ δ : ℝ, 0 < δ → δ * ((Q : ℝ) * ((Q : ℝ) - 1)) ≤ 1 → CircleSeparated x δ)
    (L : ℕ) (J : ℝ) (c : Fin L → ℂ) :
    (∑ s, ‖∑ n, c n * sieveHalfPhase (2 * (J + (n.val : ℝ)) * x s)‖ ^ 2) ≤
      ((L : ℝ) - 1 + (Q : ℝ) ^ 2) * ∑ n, ‖c n‖ ^ 2 := by
  set A := ∑ s, ‖∑ n, c n * sieveHalfPhase (2 * (J + (n.val : ℝ)) * x s)‖ ^ 2 with hA
  set S := ∑ n, ‖c n‖ ^ 2 with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h : ∀ δ : ℝ, 0 < δ → δ * ((Q : ℝ) * ((Q : ℝ) - 1)) ≤ 1 → A ≤ ((L : ℝ) + 1 / δ) * S :=
    fun δ hδ hδQ => separated_additive_sieve x δ hδ (hx δ hδ hδQ) L J c
  rcases eq_or_lt_of_le hQ with h1 | h2
  · subst h1
    simp only [Nat.cast_one, sub_self, mul_zero, one_pow] at h ⊢
    by_contra hlt
    rw [not_le] at hlt
    set d := A - (L : ℝ) * S with hd
    have hdpos : 0 < d := by rw [hd]; nlinarith
    have hδ : 0 < (S + 1) / d := by positivity
    have hh := h ((S + 1) / d) hδ zero_le_one
    rw [one_div_div] at hh
    have hfrac : d / (S + 1) * S < d := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    nlinarith
  · have hQ2 : (2 : ℝ) ≤ Q := by exact_mod_cast h2
    have hpos : (0 : ℝ) < (Q : ℝ) * ((Q : ℝ) - 1) := by nlinarith
    have hh := h (1 / ((Q : ℝ) * ((Q : ℝ) - 1))) (by positivity)
      (by rw [one_div_mul_cancel hpos.ne'])
    rw [one_div_one_div] at hh
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ hS)
    nlinarith

open Classical in
theorem conj1 : ∀ (M : ℤ) (N Q : ℕ) (a : ℕ → ℂ), 1 ≤ N → 1 ≤ Q → ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ‖∑ n ∈ Finset.range N, a n * Complex.exp (2 * Real.pi * Complex.I * (((r : ℂ) * ((M + (n : ℤ) : ℤ) : ℂ)) / (q : ℂ)))‖ ^ 2 ≤ ((N - 1 : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  intro M N Q a _hN hQ
  let S : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 Q).sigma (fun q => (Finset.range q).filter (fun r => Nat.Coprime r q))
  let x : S → ℝ := fun s => (s.1.2 : ℝ) / (s.1.1 : ℝ)
  have hx : ∀ δ : ℝ, 0 < δ → δ * ((Q : ℝ) * ((Q : ℝ) - 1)) ≤ 1 → CircleSeparated x δ := by
    intro δ hδ hδQ s t hst m
    obtain ⟨⟨q, r⟩, hs⟩ := s
    obtain ⟨⟨q', r'⟩, ht⟩ := t
    simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hs ht
    have hne : (r : ℝ) / q ≠ (r' : ℝ) / q' := by
      intro he
      apply hst
      have hq : (q : ℝ) ≠ 0 := by have := hs.1.1; positivity
      have hq' : (q' : ℝ) ≠ 0 := by have := ht.1.1; positivity
      rw [div_eq_div_iff hq hq'] at he
      have hn : r * q' = r' * q := by exact_mod_cast he
      have h1 : q ∣ q' := by
        have : q ∣ q' * r := ⟨r', by rw [mul_comm q' r, hn, mul_comm]⟩
        exact hs.2.2.symm.dvd_of_dvd_mul_right this
      have h2 : q' ∣ q := by
        have : q' ∣ q * r' := ⟨r, by rw [mul_comm q r', ← hn, mul_comm]⟩
        exact ht.2.2.symm.dvd_of_dvd_mul_right this
      have hqq : q = q' := Nat.dvd_antisymm h1 h2
      subst hqq
      have hrr : r = r' := Nat.eq_of_mul_eq_mul_right (by omega) hn
      subst hrr
      rfl
    exact farey_sep hs.1.1 hs.1.2 ht.1.1 ht.1.2 hs.2.1 ht.2.1 hne m hδ hδQ
  have hs := sieve_QQ x Q hQ hx N (M : ℝ) (fun n => a n.val)
  have hL : (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      ‖∑ n ∈ Finset.range N, a n * Complex.exp (2 * Real.pi * Complex.I *
        (((r : ℂ) * ((M + (n : ℤ) : ℤ) : ℂ)) / (q : ℂ)))‖ ^ 2) =
      ∑ s : S, ‖∑ n : Fin N, a n.val * sieveHalfPhase (2 * ((M : ℝ) + (n.val : ℝ)) * x s)‖ ^ 2 := by
    rw [Finset.sum_sigma', ← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro s _
    congr 2
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    unfold sieveHalfPhase
    congr 1
    simp only [x]
    push_cast
    ring
  rw [hL, ← Fin.sum_univ_eq_sum_range (fun n => ‖a n‖ ^ 2)]
  exact hs

section Mult

private theorem intervalSum' {G : Type*} [AddCommMonoid G] (M L : ℕ) (f : ℕ → G) :
    (∑ j : Fin L, f (M + j.val)) = ∑ n ∈ Ico M (M + L), f n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (M + j)) L, Finset.sum_Ico_eq_sum_range]
  simp

private theorem paddedSum' {G : Type*} [AddCommMonoid G] (M L : ℕ) (f : ℕ → G) :
    (∑ n : Fin (M + L), if M ≤ n.val then f n.val else 0) = ∑ n ∈ Ico M (M + L), f n := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun n => if M ≤ n then f n else 0) (M + L), ← Finset.sum_filter]
  congr 1
  ext n
  simp [and_comm]

private theorem denominatorSum' (Q : ℕ) (f : ℕ → ℝ) :
    (∑ q : Fin Q, f (q.val + 1)) = ∑ q ∈ Icc 1 Q, f q := by
  have he : Icc 1 Q = Ico 1 (1 + Q) := by ext q; simp; omega
  rw [he, ← intervalSum']
  simp [Nat.add_comm]

private theorem phase_eq' (n : ℝ) (r : ℝ) :
    bvExp (n * r) = sieveHalfPhase (2 * (n : ℝ) * r) := by
  unfold bvExp sieveHalfPhase
  push_cast
  congr 1
  ring

theorem farey_cast {Q : ℕ} (q : Fin Q) (u : (ZMod (q.val + 1))ˣ) :
    ((fareyFrequency (⟨q, u⟩ : Σ q : Fin Q, (ZMod (q.val + 1))ˣ) : ℚ) : ℝ) =
      ((u : ZMod (q.val + 1)).val : ℝ) / ((q.val + 1 : ℕ) : ℝ) := by
  unfold fareyFrequency unitFrequency
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]

open Classical in
/-- `SharpMultiplicativeInterval.sharp` with the constant `(L - 1) + Q^2`. -/
theorem sharp_mult (M L Q : ℕ) (hQ : 1 ≤ Q) (a : ℕ → ℂ) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
        ‖∑ n ∈ Ico M (M + L), a n * χ (n : ZMod q)‖ ^ 2) ≤
      ((L : ℝ) - 1 + (Q : ℝ) ^ 2) * ∑ n ∈ Ico M (M + L), ‖a n‖ ^ 2 := by
  let I := (q : Fin Q) × (ZMod (q.val + 1))ˣ
  let x : I → ℝ := fun i => (fareyFrequency i : ℝ)
  have hsep : ∀ δ : ℝ, 0 < δ → δ * ((Q : ℝ) * ((Q : ℝ) - 1)) ≤ 1 → CircleSeparated x δ := by
    intro δ hδ hδQ s t hst m
    have hne : x s ≠ x t := fun he => hst (fareyFrequency_injective Q (Rat.cast_injective he))
    obtain ⟨q, u⟩ := s
    obtain ⟨q', v⟩ := t
    simp only [x, farey_cast] at hne ⊢
    exact farey_sep (Nat.le_add_left 1 _) q.isLt (Nat.le_add_left 1 _) q'.isLt
      (ZMod.val_lt _) (ZMod.val_lt _) hne m hδ hδQ
  let pad : Fin (M + L) → ℂ := fun n => if M ≤ n.val then a n.val else 0
  have hχ {q : ℕ} (χ : DirichletCharacter ℂ q) :
      sequenceCharacterSum pad χ = ∑ n ∈ Ico M (M + L), a n * χ (n : ZMod q) := by
    unfold sequenceCharacterSum
    simpa only [pad, ite_mul, zero_mul] using paddedSum' M L (fun n => a n * χ (n : ZMod q))
  have hu {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
      modularFourierSum (q := q) pad (u : ZMod q) =
      ∑ j : Fin L, a (M + j.val) * sieveHalfPhase (2 * ((M : ℝ) + j.val) * (unitFrequency u : ℝ)) := by
    rw [modularFourierSum_eq_bvExp]
    simp only [pad, ite_mul, zero_mul]
    rw [paddedSum' M L (fun n => a n * bvExp ((n : ℝ) * (unitFrequency u : ℝ))), ← intervalSum']
    simp only [Nat.cast_add, phase_eq']
  have hs := sieve_QQ x Q hQ hsep L (M : ℝ) (fun j => a (M + j.val))
  change (∑ i : I, ‖∑ j : Fin L, a (M + j.val) * sieveHalfPhase (2 * ((M : ℝ) + j.val) * x i)‖ ^ 2) ≤
    ((L : ℝ) - 1 + (Q : ℝ) ^ 2) * ∑ j : Fin L, ‖a (M + j.val)‖ ^ 2 at hs
  rw [intervalSum' M L (fun n => ‖a n‖ ^ 2)] at hs
  rw [← denominatorSum']
  have bound (q : Fin Q) := primitive_character_energy_le (q := q.val + 1) pad
  simp only [hχ] at bound
  refine (Finset.sum_le_sum (fun q _ => bound q)).trans ?_
  rw [Fintype.sum_sigma] at hs
  simpa only [hu, x, fareyFrequency] using hs

end Mult

open Classical in
theorem conj2 : ∀ (M N Q : ℕ) (a : ℕ → ℂ), 1 ≤ N → 1 ≤ Q → ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) * (if hq : q ≠ 0 then (haveI : NeZero q := ⟨hq⟩; ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive), ‖∑ n ∈ Finset.range N, a n * χ (M + n)‖ ^ 2) else 0) ≤ ((N - 1 : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  intro M N Q a _hN hQ
  have h := sharp_mult M N Q hQ (fun n => a (n - M))
  have hR : (∑ n ∈ Ico M (M + N), ‖a (n - M)‖ ^ 2) = ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    simp
  rw [hR] at h
  refine le_of_eq_of_le ?_ h
  apply Finset.sum_congr rfl
  intro q hq
  have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
  rw [dite_cond_eq_true (eq_true hq0)]
  congr 1
  apply Finset.sum_congr (by congr 1)
  intro χ _
  congr 2
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro n _
  simp

theorem conj3 : ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N → ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * ((n : ℂ) ^ (-(Complex.I * (t : ℂ))))‖ ^ 2 ≤ C * T ^ 2 * ∫ x in Set.Ioi (0 : ℝ), ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp (1 / T)), a n‖ ^ 2 / x := by
  refine ⟨Real.pi ^ 3 / 2, by positivity, ?_⟩
  intro T N a hT _hN
  have hS : ∀ n ∈ Finset.Icc 1 N, 1 ≤ n := fun n hn => (Finset.mem_Icc.mp hn).1
  have h := Conjectures.NegMoments.BdhUncenteredVarianceClosure_aux.tent_gallagher_integral_bound
    (Finset.Icc 1 N) hS a hT
  set G : ℝ → ℝ := fun u =>
    ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => |u - T * Real.log (n : ℝ)| ≤ 1 / 2), a n‖ ^ 2
    with hG
  set H : ℝ → ℝ := fun x =>
    ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => x ≤ (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp (1 / T)),
      a n‖ ^ 2 with hH
  have hpt : ∀ v : ℝ, G (T * v + 1 / 2) = Real.exp v • (H (Real.exp v) / Real.exp v) := by
    intro v
    rw [smul_eq_mul, mul_div_cancel₀ _ (Real.exp_pos v).ne']
    simp only [hG, hH]
    congr 3
    apply Finset.filter_congr
    intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have e1 : Real.exp v ≤ n ↔ v ≤ Real.log n := (Real.le_log_iff_exp_le hnpos).symm
    have e2 : (n : ℝ) ≤ Real.exp v * Real.exp (1 / T) ↔ Real.log n ≤ v + 1 / T := by
      rw [← Real.exp_add]; exact (Real.log_le_iff_le_exp hnpos).symm
    have hTT : T * (v + 1 / T) = T * v + 1 := by field_simp
    rw [abs_le, e1, e2]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨le_of_mul_le_mul_left (by linarith) hT, le_of_mul_le_mul_left ?_ hT⟩
      rw [hTT]; linarith
    · rintro ⟨h1, h2⟩
      have k1 := mul_le_mul_of_nonneg_left h1 hT.le
      have k2 := mul_le_mul_of_nonneg_left h2 hT.le
      rw [hTT] at k2
      constructor <;> linarith
  have hint : (∫ u : ℝ, G u) = T * ∫ x in Set.Ioi (0 : ℝ), H x / x := by
    have h1 : (∫ v : ℝ, G (T * v + 1 / 2)) = T⁻¹ * ∫ u : ℝ, G u := by
      have := MeasureTheory.Measure.integral_comp_mul_left (fun u => G (u + 1 / 2)) T
      rw [this, MeasureTheory.integral_add_right_eq_self, abs_of_pos (inv_pos.mpr hT), smul_eq_mul]
    have h2 : (∫ v : ℝ, G (T * v + 1 / 2)) = ∫ x in Set.Ioi (0 : ℝ), H x / x := by
      simp_rw [hpt]
      exact MeasureTheory.integral_comp_exp (fun x => H x / x)
    rw [h2] at h1
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  calc _ ≤ (Real.pi ^ 3 / 2) * T * ∫ u : ℝ, G u := h
    _ = (Real.pi ^ 3 / 2) * T ^ 2 * ∫ x in Set.Ioi (0 : ℝ), H x / x := by
      rw [hint]; ring

end DISoft
