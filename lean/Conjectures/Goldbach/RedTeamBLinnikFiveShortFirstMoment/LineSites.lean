import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.LineDefs

/-! Periodic unit slices and their integral translations.
The period and carry arguments adapt GBLin's
BlueLinnikSubpowerTripleVariance.CycleWheel and CycleCells. -/

noncomputable section
open Finset GBLin GBLin.Fiber
open scoped Classical BigOperators
namespace Five.Line
variable {Q d m T : ℕ}

theorem wheel_shift (h : 2^d ≡ 1 [MOD Q]) (m : ℕ) : shiftDiv d m (2*Q) := by
  intro a i
  have hi := h.pow i.val
  rw [← pow_mul, one_pow] at hi
  exact Nat.mul_dvd_mul (dvd_pow_self 2 (Nat.succ_ne_zero _))
    ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hi.symm)

theorem slices (h : 2^d ≡ 1 [MOD Q]) (x : ZMod Q) (m : ℕ) :
    (slice Q (d*m) x).card = m * (slice Q d x).card := by
  have hp : (2 : ZMod Q)^d = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  simp only [slice, card_filter]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, Nat.succ_mul, ih]
    simp only [pow_add, pow_mul, hp, one_pow, one_mul]

theorem active_count [NeZero d] (h : 2^d ≡ 1 [MOD Q]) (x : ZMod Q) (m : ℕ) :
    Aux.active Q d x * ((d*m:ℕ):ℝ) =
      ((Q:ℝ)/Q.totient) * (slice Q (d*m) x).card := by
  rw [slices h, Aux.active, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => if IsUnit (x - 2^i) then (1:ℝ) else 0),
    sum_boole, ← slice, Nat.cast_mul, Nat.cast_mul, mul_assoc, ← mul_assoc (_ / (d:ℝ)),
    div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne d), mul_comm _ (m:ℝ)]

theorem count_pos [NeZero d] (hp : 2^d ≡ 1 [MOD Q]) (x : ZMod Q)
    (h : 0 < Aux.active Q d x) : 0 < (slice Q d x).card := by
  have he := active_count hp x 1
  rw [mul_one] at he
  by_contra! hc
  rw [Nat.eq_zero_of_le_zero hc, Nat.cast_zero, mul_zero] at he
  exact (mul_pos h (Nat.cast_pos.mpr (NeZero.pos d) : 0 < (d:ℝ))).ne' he

theorem le_card [NeZero d] (hp : 2^d ≡ 1 [MOD Q]) (x : ZMod Q)
    (h : 0 < Aux.active Q d x) (m : ℕ) : m ≤ (slice Q (d*m) x).card := by
  rw [slices hp]
  exact Nat.le_mul_of_pos_right m (count_pos hp x h)

private theorem slice_sub {l : ℕ} (x : ZMod Q) : slice Q l x ⊆ range l :=
  filter_subset _ _

private theorem slice_unit {l i : ℕ} {x : ZMod Q} (hi : i ∈ slice Q l x) :
    IsUnit (x - 2^i) := (mem_filter.mp hi).2

variable [NeZero Q] [NeZero T]

private theorem offset_dvd (ho : Odd Q) (r : ZMod Q) (i : ℕ) :
    (2:ℤ)*Q ∣ (rep r:ℤ) - 2^(i+1) - site Q r i := by
  let s := r - 2^i
  have hmod : rep s + 2^(i+1) ≡ rep r [MOD 2*Q] := by
    refine (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr ho)).mp ⟨?_, ?_⟩
    · have he : Odd (rep s + 2^(i+1)) :=
        (rep_odd ho s).add_even (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (Nat.succ_ne_zero _))
      exact (Nat.odd_iff.mp he).trans (Nat.odd_iff.mp (rep_odd ho r)).symm
    · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, rep_cast, rep_cast, Nat.cast_pow,
        Nat.cast_ofNat, pow_succ]
      unfold s
      ring
  have h := Nat.modEq_iff_dvd.mp hmod
  push_cast at h
  rw [sub_sub, add_comm]
  exact h

theorem translate (ho : Odd Q) (x : ZMod Q) (i : ℕ) (t : ZMod T) :
    (site Q x i : ZMod (2*Q*T)) + (2:ZMod (2*Q*T))*Q*(t + offset Q T x i).val =
      (Fiber.rep x : ZMod (2*Q*T)) + (2:ZMod (2*Q*T))*Q*t.val - 2^(i+1) := by
  let j : ℤ := ((rep x:ℤ) - 2^(i+1) - site Q x i) / ((2:ℤ)*Q)
  let v := t + offset Q T x i
  have hj : ((2:ℤ)*Q)*j = (rep x:ℤ) - 2^(i+1) - site Q x i :=
    Int.mul_ediv_cancel' (offset_dvd ho x i)
  have ht : ((v.val:ℤ):ZMod T) = (((t.val:ℤ) + j:ℤ):ZMod T) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_add,
      Int.cast_natCast, ZMod.natCast_zmod_val]
    rfl
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ht
  apply eq_sub_iff_add_eq.mpr
  have he : site Q x i + 2*Q*v.val + 2^(i+1) ≡ rep x + 2*Q*t.val [MOD 2*Q*T] := by
    refine Nat.modEq_iff_dvd.mpr ⟨k, ?_⟩
    push_cast
    linear_combination (2*(Q:ℤ))*hk - hj
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr he

theorem family [NeZero d] [NeZero m] (ho : Odd Q) (hp : 2^d ≡ 1 [MOD Q])
    (x : ZMod Q) (hx : 0 < Aux.active Q d x) :
    Family (2*Q) T (d*m) (slice Q (d*m) x) (site Q x) (offset Q T x) := by
  refine ⟨slice_sub x, card_pos.mp ?_, fun _ _ => rep_pos ho _, fun _ _ => rep_lt _,
    fun _ hi => (rep_coprime ho _).mpr (slice_unit hi), ?_⟩
  · rw [slices hp]
    exact Nat.mul_pos (NeZero.pos m) (count_pos hp x hx)
  intro i _ j _
  have h (n : ℕ) := translate ho x n (0 : ZMod T)
  simp only [zero_add, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero] at h
  rw [Nat.cast_mul, Nat.cast_ofNat, h j, h i, sub_add_cancel]

end Five.Line
