import Conjectures.LonelyRunner.TenOpenFaceCompression.Seek
import Conjectures.LonelyRunner.TenOpenFaceCompression.Bad

namespace TFace
open Finset

theorem score_ok {h : ℕ} {a : Fin 10 → ℕ} {φ : Fin 10 → ℚ} {S : Finset (Fin 10)} {k : ℕ}
    (hp : 0 < score h a φ S k) : ok h a φ S k := by
  unfold score at hp
  intro i hi
  have lim := single_le_sum (f := fun j => bad 1 (x h a φ j k))
    (fun j _ => by rw [badOne]; split <;> norm_num) hi
  rw [badOne] at lim
  split at lim
  · assumption
  · omega

private lemma single_bound {r h d : ℕ} {c : ℤ} (hr : r ≤ 9) (hh : 0 < h)
    (hd : 10 * r / (10-r) < d)
    (hc : 10 * c ≤ (h:ℤ) + 10 * ((h / d : ℕ) : ℤ)) : (r:ℤ) * c < h := by
  have hd' := (Nat.div_lt_iff_lt_mul (by omega : 0 < 10-r)).mp hd
  have ht : 10 * r * (h / d) < h * (10-r) := by
    by_cases e : h / d = 0
    · rw [e, mul_zero]
      exact Nat.mul_pos hh (by omega)
    calc
      _ < d * (10-r) * (h / d) := Nat.mul_lt_mul_of_pos_right hd' (Nat.pos_of_ne_zero e)
      _ = h / d * d * (10-r) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self h d)
  rw [Nat.mul_sub] at ht
  have hu : 10 * r * (h / d) + h * r < h * 10 := by omega
  have hu' : 10 * (r:ℤ) * ((h / d : ℕ):ℤ) + (h:ℤ)*r < h*10 := by exact_mod_cast hu
  linarith only [hu', mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg r)]

theorem badSmall (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (S : Finset (Fin 10))
    (hh : 0 < h) (hc : S.card ≤ 9) (hd : ∀ i ∈ S, cap S.card < d h a i) :
    ∃ out, Spec h a φ S out 1 ∧ ∃ k, seek h (score h a φ S) k ∧ out = some k := by
  have pos : 0 < ∑ k ∈ range h, score h a φ S k := by
    unfold score
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, sum_comm, sub_pos]
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simpa using hh
    have all (i : Fin 10) (hi : i ∈ S) :
        (S.card:ℤ) * (∑ k ∈ range h, bad 1 (x h a φ i k)) < h := by
      apply single_bound hc hh _ (badBound h a φ i hh)
      simpa [cap, show S.card ≠ 10 by omega] using hd i hi
    have strict := sum_lt_sum_of_nonempty ne all
    rw [← mul_sum, sum_const, nsmul_eq_mul] at strict
    exact lt_of_mul_lt_mul_left strict (Int.natCast_nonneg _)
  obtain ⟨k, hk, hs, hp⟩ := findSeek h _ hh pos
  have okk := score_ok hp
  refine ⟨some k, ?_, k, hs, rfl⟩
  refine ⟨⟨by simp, fun hn => (hn ⟨k,hk,okk⟩).elim⟩, ?_, ?_⟩
  · intro j he
    obtain rfl := Option.some.inj he
    exact ⟨hk,okk⟩
  · have hb : ∀ r : ℕ, r ≤ 9 → 1 ≤ lim r := by
      intro r hr
      interval_cases r <;> decide
    exact hb _ hc

end TFace
