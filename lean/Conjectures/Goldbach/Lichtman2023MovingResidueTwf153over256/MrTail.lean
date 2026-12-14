import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrCellDefs
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrTailSquare

/-! Summing divisor-bounded errors over a thin collection of moduli. -/
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (Weight save)
namespace MR

theorem Rect.tame {H M N : ℕ} {x : Shell} {B α : Weight} (h : Rect H M N x B α) :
    BB.Blocks.Tame H 8 8 (α*B) := by
  have hs : BB.Blocks.Tame H 1 0 α := by
    intro n _
    simpa using h.bound n
  have ht : BB.Blocks.Tame H 7 7 B := by
    intro n _
    simpa only [mul_pow] using h.phys.longWeight n
  exact hs.mul ht

namespace Tail
variable {ε : ℝ} {x : Shell} {H J q n b c : ℕ} {V U : Finset ℕ}

private def kernel (J q n : ℕ) : ℝ :=
  (if n % q = J % q then 1 else 0) + 1/q

private lemma kernel_nn (J q n : ℕ) : 0 ≤ kernel J q n := by
  unfold kernel
  positivity

private lemma bound (hq : 0 < q) (J n : ℕ) :
    |hbKernel J q n| ≤ (q.divisors.card:ℝ) * kernel J q n := by
  have hτ : (1:ℝ) ≤ q.divisors.card := FouvryRadziwill.tau_pos hq
  rw [hbKernel, kernel, mul_add]
  apply (abs_sub ..).trans
  apply add_le_add
  · rw [abs_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (by positivity) hτ
  · rw [← mul_div_assoc, mul_one, abs_of_nonneg (by positivity)]
    split
    · exact reciprocal_totient_le_divisor_card_div hq
    · positivity

private lemma sum_n (hu : U ⊆ Ico 1 H) (hq : q ∈ Icc 1 H) (J : ℕ) :
    (∑ n ∈ U, kernel J q n) ≤ 3 * H * (1/(q:ℝ)) := by
  obtain ⟨hp, hl⟩ := mem_Icc.mp hq
  have hp' : 0 < (q:ℝ) := by exact_mod_cast hp
  let T := U.filter (fun n => n % q = J % q)
  have hT : T ⊆ Icc 0 (0+H) := by
    intro n hn
    have hn' := mem_Ico.mp (hu (mem_filter.mp hn).1)
    exact mem_Icc.mpr (by omega)
  have hc := abl_card_modEq_fiber_interval_le (c := q) T hT (by
    intro i hi j hj
    exact Eq.trans (mem_filter.mp hi).2 (mem_filter.mp hj).2.symm)
  have hTc : (T.card:ℝ) ≤ (H:ℝ)/q + 1 :=
    (Nat.cast_le.mpr hc).trans (by rw [Nat.cast_add, Nat.cast_one]; gcongr; exact Nat.cast_div_le)
  have hUc : (U.card:ℝ) ≤ H := by
    exact_mod_cast (card_le_card hu).trans (by rw [Nat.card_Ico]; omega)
  have h1 : 1 ≤ (H:ℝ)/q := (one_le_div hp').mpr (by exact_mod_cast hl)
  simp only [kernel, sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul]
  change (T.card:ℝ) + U.card * (1/(q:ℝ)) ≤ _
  calc
    _ ≤ ((H:ℝ) / q + 1) + H * (1/(q:ℝ)) := by gcongr
    _ ≤ _ := by simp only [div_eq_mul_inv] at *; linarith

private lemma cap_cube (hx : Site ε H x) :
    x.D ^ 3 ≤ (H:ℝ) ^ 2 := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by have := hx.big; omega)
  have hd := hx.level
  calc
    _ ≤ ((H:ℝ) ^ (0.598 : ℝ)) ^ 3 := pow_le_pow_left₀ (by linarith) hx.cap _
    _ = (H:ℝ) ^ ((0.598 : ℝ) * (3:ℕ)) := (Real.rpow_mul_natCast (by positivity) ..).symm
    _ ≤ (H:ℝ) ^ ((2:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
    _ = _ := Real.rpow_natCast ..

private lemma cube_pay {X D Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hc : D^3 ≤ X^2) : D * Y ≤ X + Y^3 := by
  rcases le_total D (Y^2) with h|h
  · exact le_add_of_nonneg_of_le hx
      ((mul_le_mul_of_nonneg_right h hy).trans_eq (by ring))
  apply le_add_of_le_of_nonneg _ (by positivity)
  have hb := mul_le_mul_of_nonneg_left h (sq_nonneg D)
  nlinarith

private lemma subset (hx : Site ε H x) (hv : V ⊆ Ioc 0 ⌊x.D⌋₊) :
    V ⊆ Icc 1 H := by
  intro q hq
  obtain ⟨hp, hl⟩ := mem_Ioc.mp (hv hq)
  exact mem_Icc.mpr ⟨hp, hl.trans (Nat.floor_le_of_le hx.le)⟩

private lemma colsum (hx : Site ε H x) (hv : V ⊆ Ioc 0 ⌊x.D⌋₊)
    (hm : (∑ q ∈ V, 1/(q:ℝ)) ≤ 1) (n : ℕ) :
    (∑ q ∈ V, kernel x.J q n) ≤
      (if (n:ℤ) = x.a then x.D else (((n:ℤ)-x.a).natAbs.divisors.card:ℝ)) + 1 := by
  simp only [kernel, sum_add_distrib, sum_boole]
  refine add_le_add ?_ hm
  split
  · have hc := (card_filter_le V (fun q => n % q = x.J % q)).trans (card_le_card hv)
    rw [Nat.card_Ioc, Nat.sub_zero] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (zero_le_one.trans hx.level))
  · rename_i ha
    apply Nat.cast_le.mpr
    apply card_le_card
    intro q hq
    obtain ⟨hvq, hh⟩ := mem_filter.mp hq
    obtain ⟨hp, hl⟩ := mem_Icc.mp (subset hx hv hvq)
    have hrep := hx.rep q hp (hl.trans (Nat.le_self_pow (by decide : 10 ≠ 0) H))
    have he : (x.J:ℤ) ≡ (n:ℤ) [ZMOD (q:ℤ)] := Int.natCast_modEq_iff.mpr hh.symm
    apply Nat.mem_divisors.mpr
    refine ⟨?_, by omega⟩
    simpa using Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp (hrep.symm.trans he))

private lemma col_single {A B D K X : ℝ} {r : ℕ} (hr : 1 ≤ r) (P : Prop) [Decidable P]
    (ha : 1 ≤ A) (hb : 0 ≤ B) (hX : 0 ≤ X) (hc : D^3 ≤ X^2)
    (hk : K ≤ (if P then D else B) + 1) :
    A^r * K ≤ (if P then X else 0) + 2 * A^(r*3) + B^(r*3) := by
  have ha' := zero_le_one.trans ha
  have hh : A^r ≤ A^(r*3) := pow_le_pow_right₀ ha (by omega)
  refine (mul_le_mul_of_nonneg_left hk (pow_nonneg ha' _)).trans ?_
  rw [mul_add, mul_one]
  split
  · have h := cube_pay hX (pow_nonneg ha' r) hc
    rw [← pow_mul] at h
    linarith [pow_nonneg hb (r*3)]
  · rcases le_total A B with h | h
    · have hl : A^r * B ≤ B^(r*3) := by
        refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha' h r) hb).trans ?_
        rw [← pow_succ]
        exact pow_le_pow_right₀ (ha.trans h) (by omega)
      linarith [pow_nonneg ha' (r*3)]
    · have hl : A^r * B ≤ A^(r*3) := by
        refine (mul_le_mul_of_nonneg_left h (pow_nonneg ha' _)).trans ?_
        rw [← pow_succ]
        exact pow_le_pow_right₀ ha (by omega)
      linarith [pow_nonneg hb (r*3)]

private lemma col_charge {r : ℕ} (hr : 1 ≤ r)
    (hx : Site ε H x) (hv : V ⊆ Ioc 0 ⌊x.D⌋₊) (hu : U ⊆ Ico 1 H)
    (hm : (∑ q ∈ V, 1/(q:ℝ)) ≤ 1)
    (D : ℕ) (hs : ∀ a : ℤ, a.natAbs ≤ H^2 →
      (∑ n ∈ Icc 1 (6*H), (((n:ℤ)-a).natAbs.divisors.card:ℝ)^(r*3)) ≤
        (H:ℝ) * Real.log H ^ D) :
    (∑ q ∈ V, ∑ n ∈ U, (n.divisors.card:ℝ)^r * kernel x.J q n) ≤
      H + 3 * ((H:ℝ) * Real.log H ^ D) := by
  have hu' : U ⊆ Icc 1 (6*H) := by
    intro n hn
    have h := mem_Ico.mp (hu hn)
    exact mem_Icc.mpr (by omega)
  have hs' (a : ℤ) (ha : a.natAbs ≤ H^2) :
      (∑ n ∈ U, (((n:ℤ)-a).natAbs.divisors.card:ℝ)^(r*3)) ≤ (H:ℝ) * Real.log H ^ D :=
    (sum_le_sum_of_subset_of_nonneg hu' fun _ _ _ => by positivity).trans (hs a ha)
  have ht : (∑ n ∈ U, (n.divisors.card:ℝ)^(r*3)) ≤ (H:ℝ) * Real.log H ^ D := by
    simpa using hs' 0 (by simp)
  have hg := hx.gate
  unfold Shell.W Shell.L at hg
  have ht' := hs' x.a (by omega)
  have ha : (∑ n ∈ U, if (n:ℤ) = x.a then (H:ℝ) else 0) ≤ H := by
    have hl : (U.filter (fun i : ℕ => (i:ℤ) = x.a)).card ≤ 1 := by
      rw [card_le_one]
      intro i hi j hj
      exact_mod_cast (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hl)
  rw [sum_comm]
  simp only [← mul_sum]
  calc
    _ ≤ ∑ n ∈ U, ((if (n:ℤ) = x.a then (H:ℝ) else 0) +
        2 * (n.divisors.card:ℝ)^(r*3) + (((n:ℤ)-x.a).natAbs.divisors.card:ℝ)^(r*3)) := by
      refine sum_le_sum fun n hn => col_single hr _ ?_ (by positivity)
        (by positivity) (cap_cube hx) (colsum hx hv hm n)
      exact FouvryRadziwill.tau_pos (mem_Ico.mp (hu hn)).1
    _ ≤ _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum]; linarith

private lemma row_charge (hu : U ⊆ Ico 1 H) (hv : V ⊆ Icc 1 H) (J : ℕ)
    (w : ℕ → ℝ) (hw : ∀ q ∈ V, 0 ≤ w q) :
    (∑ q ∈ V, ∑ n ∈ U, w q * kernel J q n) ≤
      3 * H * (∑ q ∈ V, w q / q) := by
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_n hu (hv hq) J) (hw q hq)).trans_eq (by ring)

private lemma row_charge_v (hu : U ⊆ Ico 1 H) (hv : V ⊆ Icc 1 H)
    (J : ℕ) (T : ℝ) (hs : (∑ q ∈ V, 1/(q:ℝ)) ≤ 1/T^2) :
    (∑ q ∈ V, ∑ n ∈ U, T^2 * kernel J q n) ≤ 3 * H := by
  refine (row_charge hu hv J (fun _ => T^2) (fun _ _ => by positivity)).trans ?_
  refine mul_le_of_le_one_right (by positivity) ?_
  simp only [div_eq_mul_inv] at hs ⊢
  simp only [one_mul] at hs
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans mul_inv_le_one

private lemma row_charge_q (hu : U ⊆ Ico 1 H) (hv : V ⊆ Icc 1 H)
    (J i : ℕ) (hs : (∑ q ∈ Icc 1 H, (q.divisors.card:ℝ)^12 / q) ≤ Real.log H ^ i) :
    (∑ q ∈ V, ∑ n ∈ U, (q.divisors.card:ℝ)^12 * kernel J q n) ≤
      3 * H * Real.log H ^ i :=
  (row_charge hu hv J (fun q => (q.divisors.card:ℝ)^12) (fun _ _ => by positivity)).trans
    (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hv fun _ _ _ => by positivity).trans hs) (by positivity))

private lemma single_abs {A B F K L Y T : ℝ} (hF : |F| ≤ L^b * B^c) (hk : |K| ≤ A * Y)
    (ha : 0 ≤ A) (hb : 1 ≤ B) (hl : 0 ≤ L) (hy : 0 ≤ Y) (ht : 0 ≤ T) :
    T * (A^2 * |F*K|) ≤ L^b * (T^2 * Y + A^12 * Y + B^(4*c+1) * Y) := by
  have hb' := zero_le_one.trans hb
  have h₁ := sq_nonneg (T - A^3 * B^c)
  have h₂ := sq_nonneg (A^6 - (B^c)^2)
  have h₃ : (B^c)^4 ≤ B^(4*c+1) := by
    rw [← pow_mul, Nat.mul_comm c]
    exact pow_le_pow_right₀ hb (Nat.le_succ _)
  have h : T * (A^3 * B^c) ≤ T^2 + A^12 + B^(4*c+1) := by
    nlinarith [sq_nonneg T, pow_nonneg ha 12, pow_nonneg hb' (4*c+1)]
  rw [abs_mul]
  calc
    _ ≤ T * (A^2 * (L^b * B^c * (A*Y))) := by gcongr
    _ = L^b * ((T * (A^3 * B^c)) * Y) := by ring
    _ ≤ L^b * ((T^2 + A^12 + B^(4*c+1)) * Y) := by gcongr
    _ = _ := by ring

private lemma sum_abs {F : Weight} (hf : BB.Blocks.Tame H b c F) (hv : V ⊆ Icc 1 H)
    (J : ℕ) {T : ℝ} (ht : 0 ≤ T) :
    T * (∑ q ∈ V, (q.divisors.card:ℝ)^2 * |centered H J q F|) ≤
      Real.log H ^ b * (∑ q ∈ V, ∑ n ∈ (Ico 1 H).filter Odd, (T^2 * kernel J q n +
        (q.divisors.card:ℝ)^12 * kernel J q n + (n.divisors.card:ℝ)^(4*c+1) * kernel J q n)) := by
  have hl := Real.log_natCast_nonneg H
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro q hq
  have hqp := (mem_Icc.mp (hv hq)).1
  unfold centered
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)) ht).trans ?_
  rw [mul_sum, mul_sum, mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp (mem_filter.mp hn).1
  exact single_abs (hf n (mem_Ioc.mpr ⟨hn₁,hn₂.le⟩))
    (bound hqp J n) (by positivity) (FouvryRadziwill.tau_pos hn₁) hl (kernel_nn ..) ht

private lemma simplify_pay {Y L : ℝ} (hy : 0 ≤ Y) (hl : 10 ≤ L) (i j a b : ℕ) :
    L^b * (3*Y + 3*Y*L^i + (Y + 3*(Y*L^j))) ≤
      L^(i+j+1+b+a) * (Y/L^a) := by
  have hl' : 1 ≤ L := by linarith
  have hl'' : 0 < L := by linarith
  have h₁ : Y ≤ Y*L^(i+j) := le_mul_of_one_le_right hy (one_le_pow₀ hl')
  have h₂ : Y*L^i ≤ Y*L^(i+j) := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hl' (by omega)) hy
  have h₃ : Y*L^j ≤ Y*L^(i+j) := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hl' (by omega)) hy
  calc
    _ ≤ L^b * (10 * (Y*L^(i+j))) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ L^b * (L * (Y*L^(i+j))) := by gcongr
    _ = _ := by rw [pow_add _ _ a, pow_add _ _ b, pow_succ _ (i+j)]; field_simp

end Tail

open Tail in
theorem discard (a b c : ℕ) : ∃ D : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ {ε : ℝ} {x : Shell}, Site ε H x →
    ∀ {F : Weight}, BB.Blocks.Tame H b c F → ∀ V ⊆ Ioc 0 ⌊x.D⌋₊,
    (∑ q∈V, 1/(q:ℝ)) ≤ 1/(Real.log H)^D →
    (∑ q∈V, (q.divisors.card:ℝ)^2 * |centered H x.J q F|) ≤ save H a := by
  obtain ⟨i, hi⟩ := recip_tau_moment 12
  obtain ⟨j, hj⟩ := shift_moment ((4*c+1)*3) (by omega)
  unfold ShiftBound at hj
  let P := i+j+1+b+a
  refine ⟨P*2, ?_⟩
  filter_upwards [hi, hj, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (10:ℝ))] with H hq hn hl
  change 10 ≤ Real.log H at hl
  intro ε x hx F hf V hv hrec
  let T := Real.log H ^ P
  have hl' : 1 ≤ Real.log H := by linarith
  have ht : 0 < T := pow_pos (zero_lt_one.trans_le hl') _
  have h1 := hrec.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_pow₀ (n := P*2) hl'))
  rw [div_one] at h1
  rw [pow_mul] at hrec
  have hV := Tail.subset hx hv
  have hu := filter_subset Odd (Ico 1 H)
  have hrow := row_charge_v hu hV x.J T hrec
  have htw := row_charge_q hu hV x.J i hq
  have hcol := col_charge (r:=4*c+1) (by omega) hx hv hu h1 j hn
  apply le_of_mul_le_mul_left _ ht
  refine (sum_abs hf hV x.J ht.le).trans ?_
  simp only [sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hrow htw) hcol)
    (pow_nonneg (Real.log_natCast_nonneg H) b)).trans (simplify_pay (by positivity) hl i j a b)

end MR
end
