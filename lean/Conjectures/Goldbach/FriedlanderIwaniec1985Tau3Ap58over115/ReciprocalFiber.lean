import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.ReciprocalBase

/-!
Heath-Brown's reciprocal-sum argument (Acta Arith. 47 (1986), §6).
Each fixed lift of the congruence gives a product equation in the integers.
For the zero product, fixing either coordinate determines the other.
-/

noncomputable section
open Finset

namespace Dwork.Tau.Recip

variable {X q u U x y : ℕ} {α γ : ℤ} {s : ZMod q} {z : ℕ × ℕ} {D : ℝ}

private def line (α γ : ℤ) (x : ℕ) := γ * (x : ℤ) - α

private def liftIndex (q : ℕ) (α γ : ℤ) (z : ℕ × ℕ) : ℤ :=
  (γ * z.1 * z.2 - α * (z.1 + z.2 : ℤ)) / q

private lemma line_inj (hγ : γ ≠ 0) (h : line α γ x = line α γ y) : x = y := by
  exact Int.ofNat_inj.mp (mul_left_cancel₀ hγ (sub_left_inj.mp h))

private lemma line_le (ha : 0 < α) (hα : (α : ℝ) ≤ rad q U)
    (hγ : |(γ : ℝ)| * U ≤ rad q U) (hx : x ≤ U) :
    |(line α γ x : ℝ)| ≤ 2 * rad q U := by
  simp only [line, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, Nat.abs_cast, abs_of_pos (by exact_mod_cast ha : 0 < (α : ℝ)), two_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left (by exact_mod_cast hx)
    (abs_nonneg _)).trans hγ) hα

private lemma lift_eq (h : (γ : ZMod q) = (α : ZMod q) * s) (hz : z ∈ fiber u U s) :
    liftIndex q α γ z * (q : ℤ) = γ * z.1 * z.2 - α * (z.1 + z.2 : ℤ) := by
  apply Int.ediv_mul_cancel
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨hp,he⟩ := mem_fiber.mp hz
  push_cast
  rw [h, ← he, mul_assoc _ (invSum q z), mul_assoc (α : ZMod q), mul_invSum hp, sub_self]

private lemma prod_line (h : (γ : ZMod q) = (α : ZMod q) * s) (hz : z ∈ fiber u U s) :
    line α γ z.1 * line α γ z.2 = γ * (liftIndex q α γ z * (q : ℤ)) + α ^ 2 := by
  rw [lift_eq h hz]
  unfold line
  ring

private lemma lift_le [NeZero q] (ha : 0 < α) (h : (γ : ZMod q) = (α : ZMod q) * s)
    (hα : (α : ℝ) ≤ rad q U) (hγ : |(γ : ℝ)| * U ≤ rad q U) (hz : z ∈ fiber u U s) :
    |(liftIndex q α γ z : ℝ)| ≤ 3 * scale q U := by
  obtain ⟨h₁,h₂⟩ := mem_pairs.mp (mem_fiber.mp hz).1
  have hx : (z.1 : ℝ) ≤ U := by exact_mod_cast (mem_units.mp h₁).1.2
  have hy : (z.2 : ℝ) ≤ U := by exact_mod_cast (mem_units.mp h₂).1.2
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [scale, ← mul_div_assoc, le_div_iff₀ hq, ← abs_of_pos hq, ← abs_mul,
    ← Int.cast_natCast, ← Int.cast_mul, lift_eq h hz]
  push_cast
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast,
    abs_of_nonneg (by positivity : 0 ≤ (z.1 : ℝ) + z.2),
    abs_of_pos (by exact_mod_cast ha : 0 < (α : ℝ))]
  have h₁' := (mul_le_mul_of_nonneg_left hx (abs_nonneg (γ : ℝ))).trans hγ
  have h₂' := add_le_add hx hy
  refine (add_le_add (mul_le_mul h₁' hy (by positivity) (rad_nonneg _ _))
    (mul_le_mul hα h₂' (by positivity) (rad_nonneg _ _))).trans_eq ?_
  ring

private lemma natAbs_real (t : ℤ) : (t.natAbs : ℝ) = |(t : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private lemma prod_size (hX : 2 ≤ X) (hq : q ≤ X) (hU : U ≤ q)
    (ha : 0 < α) (hα : (α : ℝ) ≤ rad q U) (hγ : |(γ : ℝ)| * U ≤ rad q U)
    (hz : z ∈ fiber u U s) :
    (line α γ z.1 * line α γ z.2).natAbs ≤ X ^ 4 := by
  obtain ⟨h₁,h₂⟩ := mem_pairs.mp (mem_fiber.mp hz).1
  have hx := line_le ha hα hγ (mem_units.mp h₁).1.2
  have hy := line_le ha hα hγ (mem_units.mp h₂).1.2
  have hr := rad_nonneg q U
  have he : ((line α γ z.1 * line α γ z.2).natAbs : ℝ) ≤ 4 * (q : ℝ) * U := by
    rw [natAbs_real, Int.cast_mul, abs_mul]
    refine (mul_le_mul hx hy (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [← sq, mul_pow, rad_sq]
    ring
  have hn : 4 * q * U ≤ X ^ 4 := calc
    _ ≤ X ^ 2 * X * X := Nat.mul_le_mul (Nat.mul_le_mul (by nlinarith) hq) (hU.trans hq)
    _ = _ := by ring
  exact le_trans (by exact_mod_cast he : (line α γ z.1 * line α γ z.2).natAbs ≤ 4 * q * U) hn

private lemma card_zero_prod [NeZero q] {T : Finset (ℕ × ℕ)}
    (hU : U ≤ q) (hg : γ ≠ 0) (hT : T ⊆ fiber u U s)
    (hp : ∀ z ∈ T, line α γ z.1 * line α γ z.2 = 0) : T.card ≤ 2 := by
  have ht : T.card ≤ (univ : Finset Bool).card := by
    apply card_le_card_of_injOn (fun z => decide (line α γ z.1 = 0)) (fun _ _ => mem_univ _)
    intro z hz z' hz' he
    have hiff : line α γ z.1 = 0 ↔ line α γ z'.1 = 0 := by simpa using he
    by_cases hx : line α γ z.1 = 0
    · exact fst_inj hU (hT hz) (hT hz') (line_inj hg (hx.trans (hiff.mp hx).symm))
    · have hy := (mul_eq_zero.mp (hp z hz)).resolve_left hx
      have hy' := (mul_eq_zero.mp (hp z' hz')).resolve_left (mt hiff.mpr hx)
      exact snd_inj hU (hT hz) (hT hz') (line_inj hg (hy.trans hy'.symm))
  simpa using ht

private lemma card_nz_prod [NeZero q] {T : Finset (ℕ × ℕ)} {m : ℤ}
    (hU : U ≤ q) (hg : γ ≠ 0) (hT : T ⊆ fiber u U s)
    (hp : ∀ z ∈ T, line α γ z.1 * line α γ z.2 = m) (hm : m ≠ 0) :
    T.card ≤ 2 * m.natAbs.divisors.card := by
  have ht : T.card ≤ (m.natAbs.divisors ×ˢ (univ : Finset Bool)).card := by
    refine card_le_card_of_injOn
      (fun z => ((line α γ z.1).natAbs, decide (line α γ z.1 < 0))) ?_ ?_
    · intro z hz
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr
        ⟨Int.natAbs_dvd_natAbs.mpr ⟨line α γ z.2, (hp z hz).symm⟩,
          Int.natAbs_ne_zero.mpr hm⟩, mem_univ _⟩
    · intro z hz z' hz' he
      simp only [Prod.mk.injEq, decide_eq_decide] at he
      apply fst_inj hU (hT hz) (hT hz')
      exact line_inj hg (α := α) (by omega)
  simpa [mul_comm] using ht

private lemma card_lift_le [NeZero q] (hX : 2 ≤ X) (hq : q ≤ X) (hU : U ≤ q)
    (hD : 1 ≤ D) (hdiv : ∀ m : ℕ, 1 ≤ m → m ≤ X ^ 4 → (m.divisors.card : ℝ) ≤ D)
    (ha : 0 < α) (h : (γ : ZMod q) = (α : ZMod q) * s) (hg : γ ≠ 0)
    (hα : (α : ℝ) ≤ rad q U) (hγ : |(γ : ℝ)| * U ≤ rad q U) (j : ℤ) :
    (((fiber u U s).filter (fun z => liftIndex q α γ z = j)).card : ℝ) ≤ 2 * D := by
  let T := (fiber u U s).filter (fun z => liftIndex q α γ z = j)
  let m := γ * (j * (q : ℤ)) + α ^ 2
  have hs : T ⊆ fiber u U s := filter_subset _ _
  have hp : ∀ z ∈ T, line α γ z.1 * line α γ z.2 = m := by
    intro z hz
    rw [prod_line h (hs hz), (mem_filter.mp hz).2]
  change (T.card : ℝ) ≤ 2 * D
  by_cases hm : m = 0
  · have h₂ := card_zero_prod hU hg hs (fun z hz => (hp z hz).trans hm)
    exact (show (T.card : ℝ) ≤ 2 by exact_mod_cast h₂).trans (by linarith)
  rcases T.eq_empty_or_nonempty with hem | ⟨z,hz⟩
  · rw [hem, card_empty, Nat.cast_zero]
    linarith
  have hx : m.natAbs ≤ X ^ 4 := by
    rw [← hp z hz]
    exact prod_size hX hq hU ha hα hγ (hs hz)
  exact le_trans (by exact_mod_cast card_nz_prod hU hg hs hp hm :
      (T.card : ℝ) ≤ 2 * m.natAbs.divisors.card)
    (mul_le_mul_of_nonneg_left (hdiv _ (Int.natAbs_pos.mpr hm) hx) (by norm_num))

private lemma card_range (q U : ℕ) :
    let b := ⌊3 * scale q U⌋₊
    ((Icc (-(b : ℤ)) (b : ℤ)).card : ℝ) ≤ 1 + 6 * scale q U := by
  intro b
  have he : (Icc (-(b : ℤ)) (b : ℤ)).card = 2 * b + 1 := by rw [Int.card_Icc]; omega
  have hb : (b : ℝ) ≤ 3 * scale q U :=
    Nat.floor_le (mul_nonneg (by norm_num) (scale_nonneg q U))
  rw [he]
  push_cast
  linarith

theorem fiber_bound [NeZero q] (hX : 2 ≤ X) (hq : q ≤ X) (hu : 0 < U) (hU : U ≤ q)
    (hD : 1 ≤ D) (hdiv : ∀ m : ℕ, 1 ≤ m → m ≤ X ^ 4 → (m.divisors.card : ℝ) ≤ D)
    (s : ZMod q) :
    ((fiber u U s).card : ℝ) ≤
      2 * D * (1 + 6 * scale q U) + (s.val.gcd q : ℝ) * scale q U := by
  have hD' : 0 ≤ D := by linarith
  have hB := scale_nonneg q U
  obtain ⟨α,γ,ha,h,hα,hγ⟩ := approximation s hu
  by_cases hg : γ = 0
  · have hz : (α : ZMod q) * s = 0 := by rw [← h, hg, Int.cast_zero]
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    exact le_trans (by exact_mod_cast card_fiber_le hU s : ((fiber u U s).card : ℝ) ≤ U)
      (scale_large ha hα hz)
  let b := ⌊3 * scale q U⌋₊
  let J := Icc (-(b : ℤ)) (b : ℤ)
  have hm : Set.MapsTo (liftIndex q α γ) (fiber u U s) J := by
    intro z hz
    have hj : (liftIndex q α γ z).natAbs ≤ b := by
      apply Nat.le_floor
      rw [natAbs_real]
      exact lift_le ha h hα hγ hz
    rw [mem_coe, mem_Icc]
    omega
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum, mul_comm (2 * D)]
  refine le_trans (sum_le_card_nsmul J _ (2 * D)
    (fun j _ => card_lift_le hX hq hU hD hdiv ha h hg hα hγ j)) ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_range q U) (by positivity)

end Dwork.Tau.Recip
