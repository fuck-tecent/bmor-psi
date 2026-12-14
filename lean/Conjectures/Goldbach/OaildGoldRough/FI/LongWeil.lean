import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/LongWeil.lean, Apache-2.0. -/

/-!
# Completion in a fixed residue class

We use logtrusoul's Dyadic2kLitHighModulusGhClosure.Part017,
R5Weil (Apache-2.0). Parametrizing the residue class before completion
turns its additive offset into a translation modulo m. The new multiplier
is a unit, so the gcd in the resulting bound depends only on the original
frequency. Three consecutive intervals suffice even when the original
summation length exceeds m.
-/

noncomputable section
namespace FIGold

open Finset Goldbach.Dyadic2k.HighModulus

private theorem positive_progression {e : ℕ} (he : 0 < e) (c L : ℕ) :
    ∃ a J : ℕ, J ≤ L ∧ ∀ f : ℕ → ℂ,
      (∑ n ∈ (Ioc 0 L).filter (fun n => n ≡ c [MOD e]), f n) =
        ∑ j ∈ range J, f (a + e*j) := by
  let a := if c % e = 0 then e else c % e
  have ha : 0 < a := by unfold a; split <;> omega
  have hac : a ≡ c [MOD e] := by
    unfold a
    split
    · rename_i h
      change e % e = c % e
      rw [h, Nat.mod_self]
    · exact Nat.mod_modEq c e
  let J := if a ≤ L then (L - a) / e + 1 else 0
  have hJ : J ≤ L := by
    have := Nat.div_le_self (L - a) e
    unfold J
    split <;> omega
  have hiff (j : ℕ) : j < J ↔ a + e * j ≤ L := by
    unfold J
    split
    · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le he, Nat.mul_comm j]
      omega
    · omega
  refine ⟨a, J, hJ, fun f => ?_⟩
  symm
  refine sum_bij (fun j _ => a + e * j) ?_ ?_ ?_ ?_
  · intro j hj
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, (hiff j).mp (mem_range.mp hj)⟩, ?_⟩
    change (a + e * j) % e = c % e
    rw [Nat.add_mul_mod_self_left]
    exact hac
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left he (Nat.add_left_cancel h)
  · intro n hn
    obtain ⟨hn', hnc⟩ := mem_filter.mp hn
    obtain ⟨hn₀, hnL⟩ := mem_Ioc.mp hn'
    have hmod : n % e = c % e := hnc
    have han : a ≤ n := by
      unfold a
      split
      · rename_i h
        exact Nat.le_of_dvd hn₀ (Nat.dvd_iff_mod_eq_zero.mpr (hmod.trans h))
      · rw [← hmod]
        exact Nat.mod_le _ _
    have hd : e ∣ n - a := (Nat.modEq_iff_dvd' han).mp (hac.trans hnc.symm)
    obtain ⟨j, hj⟩ := hd
    exact ⟨j, mem_range.mpr ((hiff j).mpr (by omega)), by omega⟩
  · intro _ _
    rfl

private theorem translated_phase {m e ρ : ℕ} [NeZero m] (hρ : ρ.Coprime m)
    (hec : e.Coprime m) (A : ℤ) (a : ℕ) :
    ∃ t : ℕ, ∀ j : ℕ,
      (if (a + e*j).Coprime m then dispersionInversePhase m A ((a + e*j)*ρ) else 0) =
        r5Inv m (e*ρ) A (t+j) := by
  let t := ((a : ZMod m) * (e : ZMod m)⁻¹).val
  have he := (ZMod.isUnit_iff_coprime e m).mpr hec
  have ht : (e : ZMod m) * t = a := by
    rw [show (t : ZMod m) = (a : ZMod m) * (e : ZMod m)⁻¹ from ZMod.natCast_zmod_val _,
      mul_left_comm, ZMod.mul_inv_of_unit _ he, mul_one]
  refine ⟨t, fun j => ?_⟩
  have hx : (((e*ρ)*(t+j) : ℕ) : ZMod m) = (((a + e*j)*ρ : ℕ) : ZMod m) := by
    push_cast
    rw [mul_right_comm (e : ZMod m), mul_add, ht]
  have hcop : ((e*ρ)*(t+j)).Coprime m ↔ (a + e*j).Coprime m := by
    rw [← ZMod.isUnit_iff_coprime, hx, ZMod.isUnit_iff_coprime,
      Nat.coprime_mul_iff_left, and_iff_left hρ]
  simp only [r5Inv, hcop, dispersionInversePhase_of_neZero, hx]

private theorem translated_sum {m e ρ : ℕ} (hm : 0 < m) (hρ : ρ.Coprime m)
    (he : 0 < e) (hec : e.Coprime m) (A : ℤ) (c L : ℕ) :
    ∃ t J : ℕ, J ≤ L ∧
      (∑ n ∈ (Ioc 0 L).filter (fun n => n ≡ c [MOD e] ∧ n.Coprime m),
        dispersionInversePhase m A (n*ρ)) =
        ∑ v ∈ Ico t (t+J), r5Inv m (e*ρ) A v := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨a, J, hJ, hsum⟩ := positive_progression he c L
  obtain ⟨t, ht⟩ := translated_phase hρ hec A a
  refine ⟨t, J, hJ, ?_⟩
  rw [← filter_filter, sum_filter, hsum, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact sum_congr rfl fun j _ => ht j

private theorem three_intervals {m t J : ℕ} (hm : 0 < m) (hJ : J ≤ 3 * m)
    (b : ℕ) (A : ℤ) :
    ‖∑ v ∈ Ico t (t+J), r5Inv m b A v‖ ≤ 3 * r5Weil m A := by
  have hshort {i j : ℕ} (hij : j - i ≤ m) :
      ‖∑ v ∈ Ico i j, r5Inv m b A v‖ ≤ r5Weil m A := by
    simpa only [Nat.cast_one, neg_mul_neg, one_mul, r5Weil, Int.natAbs_neg] using
      r5_inv_le hm (Nat.coprime_one_left m) b (-A) hij
  let u := min (t + m) (t + J)
  let v := min (t + 2*m) (t + J)
  have htu : t ≤ u := by unfold u; omega
  have huv : u ≤ v := by unfold u v; omega
  have hvt : v ≤ t + J := min_le_right _ _
  rw [← sum_Ico_consecutive _ (htu.trans huv) hvt, ← sum_Ico_consecutive _ htu huv]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add
    (hshort (by unfold u; omega)) (hshort (by unfold u v; omega))))
    (hshort (by unfold v; omega))).trans ?_
  exact le_of_eq (by ring)

theorem long_weil {m N Hpow ρ e c : ℕ} (hm : 0 < m) (hN : N ≤ m) (hH : m ≤ Hpow)
    (hρ : ρ.Coprime m) (he : 0 < e) (hec : e.Coprime m) (A : ℤ) :
    ‖∑ n ∈ (Finset.Ioc 0 (3*N)).filter (fun n => n ≡ c [MOD e] ∧ n.Coprime m),
        dispersionInversePhase m A (n*ρ)‖ ≤
      9 * (r3Tau Hpow : ℝ) * (1 + Real.log Hpow) *
        Real.sqrt m * Real.sqrt (Nat.gcd A.natAbs m) := by
  obtain ⟨t, J, hJ, ht⟩ := translated_sum hm hρ he hec A c (3*N)
  rw [ht]
  have htau : (m.divisors.card : ℝ) ≤ r3Tau Hpow := by exact_mod_cast r3Tau_bound hm hH
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hH)
  have hl₀ := Real.log_natCast_nonneg m
  have hl₁ := Real.log_natCast_nonneg Hpow
  refine (three_intervals hm (hJ.trans (Nat.mul_le_mul_left 3 hN)) _ _).trans ?_
  unfold r5Weil
  rw [Nat.gcd_comm m A.natAbs]
  calc
    _ ≤ 3 * ((3 * (1 + Real.log Hpow)) *
        ((r3Tau Hpow : ℝ) * Real.sqrt (A.natAbs.gcd m) * Real.sqrt m)) := by
      gcongr
      linarith
    _ = _ := by ring

end FIGold
