import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RShiftAverage

/-!
Transfer the first moment of the Selberg weight from a complete period to
a finite segment of a reduced residue class. The expansion and coefficient
estimates are those of the Goldbach project authors in
BlueLinnikSubpowerTripleVariance.SievePair (ShiftSelTransfer, ShiftSelCost).
-/
noncomputable section
namespace Five.AP
open Finset Filter GBLin.ShiftSel GBLin.Fiber
open scoped BigOperators

private def hits (M s q T : ℕ) : ℝ :=
  ∑ i ∈ range T, if q ∣ s + M*i then (1:ℝ) else 0

private theorem hits_mono (M s q : ℕ) : Monotone (hits M s q) := by
  intro X Y h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => by split <;> norm_num)

private theorem hits_unit {M s q : ℕ} (hs : s.Coprime M) (hq : 0 < q) :
    hits M s q q ≤ 1 := by
  let _ : NeZero q := ⟨hq.ne'⟩
  unfold hits
  by_cases hx : ∃ i ∈ range q, q ∣ s+M*i
  · obtain ⟨i,hi,h⟩ := hx
    have hco : q.Coprime M := Nat.Coprime.of_dvd_left h
      ((Nat.coprime_add_mul_left_left s M i).mpr hs)
    have hu := (ZMod.isUnit_iff_coprime M q).mpr hco.symm
    rw [sum_eq_single_of_mem i hi, ite_eq_left h]
    intro j hj hn
    apply ite_eq_right
    intro hd
    have he : ((j:ℕ):ZMod q) = i := by
      have e := ((ZMod.natCast_eq_zero_iff _ q).mpr hd).trans
        ((ZMod.natCast_eq_zero_iff _ q).mpr h).symm
      simp only [Nat.cast_add, Nat.cast_mul] at e
      exact hu.mul_left_cancel (add_left_cancel e)
    apply hn
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hj),
      ZMod.val_natCast_of_lt (mem_range.mp hi)] using congrArg ZMod.val he
  · have hz (i : ℕ) (hi : i ∈ range q) : ¬ q ∣ s+M*i := fun h => hx ⟨i,hi,h⟩
    rw [sum_eq_zero (fun i hi => ite_eq_right (hz i hi))]
    exact zero_le_one

private theorem hits_period (M s q k : ℕ) :
    hits M s q (q*k) = k * hits M s q q := by
  induction k with
  | zero => simp [hits]
  | succ k ih =>
    have he (i : ℕ) : q ∣ s + M*(q*k+i) ↔ q ∣ s + M*i := by
      rw [show s + M*(q*k+i) = q*(M*k)+(s+M*i) by ring, Nat.dvd_add_right (dvd_mul_right q (M*k))]
    unfold hits at *
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    simp only [he]

private theorem hits_error {M s P q : ℕ} (hs : s.Coprime M) (hq : 0 < q)
    (hP : 0 < P) (hd : q ∣ P) (T : ℕ) :
    |hits M s q T - T * (hits M s q P / P)| ≤ 1 := by
  let z := hits M s q q
  have hz : 0 ≤ z := sum_nonneg fun _ _ => by split <;> norm_num
  have hz' : z ≤ 1 := hits_unit hs hq
  have hp : hits M s q P / P = z / q := by
    obtain ⟨k,rfl⟩ := hd
    rw [hits_period, Nat.cast_mul]
    have hk : 0 < k := Nat.pos_of_mul_pos_left hP
    unfold z
    field_simp
  rw [hp]
  have hl := hits_mono M s q (Nat.mul_div_le T q)
  have hu := hits_mono M s q (Nat.lt_mul_div_succ T hq).le
  rw [hits_period] at hl
  rw [hits_period, Nat.cast_succ] at hu
  have h₁ : (q:ℝ) * ↑(T/q) ≤ T := by exact_mod_cast Nat.mul_div_le T q
  have h₂ : (T:ℝ) ≤ q * (↑(T/q) + 1) := by exact_mod_cast (Nat.lt_mul_div_succ T hq).le
  have h₃ := mul_le_mul_of_nonneg_right h₁ (div_nonneg hz (Nat.cast_nonneg q))
  have h₄ := mul_le_mul_of_nonneg_right h₂ (div_nonneg hz (Nat.cast_nonneg q))
  rw [mul_comm (q:ℝ), mul_assoc, mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)] at h₃ h₄
  change (↑(T/q):ℝ) * z ≤ _ at hl
  change _ ≤ ((↑(T/q):ℝ) + 1) * z at hu
  rw [abs_le]
  constructor <;> linarith only [hz',hl,hu,h₃,h₄]

private def totalWeight (u : ℝ → ℝ) (R M s T : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 (R^2), sqCoef u R q * hits M s q T

private theorem total_error {u : ℝ → ℝ} {R M s P : ℕ} {C : ℝ}
    (hs : s.Coprime M) (hP : 0 < P) (hp : ∀ q ∈ Icc 1 (R^2), q ∣ P)
    (hc : ∀ q ∈ Icc 1 (R^2), |sqCoef u R q| ≤ C * R) (T : ℕ) :
    |totalWeight u R M s T - T * (totalWeight u R M s P / P)| ≤ C * (R:ℝ)^3 := by
  unfold totalWeight
  rw [sum_div, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ Icc 1 (R^2), C * (R:ℝ) := by
      refine sum_le_sum fun q hq => ?_
      rw [mul_div_assoc, mul_left_comm (T:ℝ), ← mul_sub, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (hits_error hs (mem_Icc.mp hq).1 hP (hp q hq) T)).trans (hc q hq)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_pow]
      ring

private theorem range_sum_F {u : ℝ → ℝ} {R : ℕ} (hR : 2 ≤ R)
    (h0 : ∀ x : ℝ, 1 ≤ x → u x = 0) (M s T : ℕ) :
    (∑ i ∈ range T, F u R ((s+M*i:ℕ):ℤ)) = totalWeight u R M s T / G u R 2 := by
  simp only [F, ← series_eq u hR h0, ← sum_div]
  unfold totalWeight series hits
  simp only [Int.natCast_dvd_natCast, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]

private theorem range_class {M s : ℕ} (hs : s < M) (f : ℕ → ℝ) (T : ℕ) :
    (∑ j ∈ range (M*T), if (j:ZMod M) = s then f j else 0) =
      ∑ i ∈ range T, f (s + M*i) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    congr 1
    have h (j : ℕ) (hj : j ∈ range M) :
        ((↑(M*T+j:ℕ):ZMod M) = s) ↔ j = s := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (mem_range.mp hj), Nat.mod_eq_of_lt hs]
    rw [sum_eq_single_of_mem s (mem_range.mpr hs),
      ite_eq_left ((h s (mem_range.mpr hs)).mpr rfl), add_comm]
    exact fun j hj hn => ite_eq_right (mt (h j hj).mp hn)

private theorem sum_residues (T : ℕ) [NeZero T] (f : ℕ → ℝ) :
    (∑ i : ZMod T, f i.val) = ∑ i ∈ range T, f i := by
  refine sum_nbij' ZMod.val (fun i => (i:ZMod T)) (fun i _ => mem_range.mpr (ZMod.val_lt i))
    (fun _ _ => mem_univ _) (fun _ _ => ZMod.natCast_zmod_val _) ?_ (fun _ _ => rfl)
  exact fun i hi => ZMod.val_natCast_of_lt (mem_range.mp hi)

theorem site_error {u : ℝ → ℝ} {R M s P T : ℕ} [NeZero T] {C : ℝ}
    (hR : 2 ≤ R) (h0 : ∀ x : ℝ, 1 ≤ x → u x = 0) (hG : 1 ≤ G u R 2)
    (hs : s.Coprime M) (hs' : s < M) (hP : 0 < P) (hp : ∀ q ∈ Icc 1 (R^2), q ∣ P)
    (hc : ∀ q ∈ Icc 1 (R^2), |sqCoef u R q| ≤ C * R) :
    |(𝔼 t : ZMod T, normW M * F u R ((s:ℤ)+M*t.val)) -
      (M:ℝ) * normW M * ((∑ j ∈ range (M*P),
        if (j:ZMod M) = s then F u R j else 0) / (↑(M*P:ℕ):ℝ))| ≤
      C * (R:ℝ)^3 / T := by
  have hM : 0 < M := by omega
  have hT := NeZero.pos T
  have hA : (𝔼 t : ZMod T, normW M * F u R ((s:ℤ)+M*t.val)) =
      normW M / G u R 2 * (totalWeight u R M s T / T) := by
    rw [Fintype.expect_eq_sum_div_card, ZMod.card]
    simp only [← Int.natCast_mul, ← Int.natCast_add]
    rw [← mul_sum, sum_residues T (fun i => F u R ((s+M*i:ℕ):ℤ)), range_sum_F hR h0]
    ring
  have hB : (M:ℝ) * normW M * ((∑ j ∈ range (M*P),
        if (j:ZMod M) = s then F u R j else 0) / (↑(M*P:ℕ):ℝ)) =
      normW M / G u R 2 * (totalWeight u R M s P / P) := by
    rw [range_class hs' (fun j => F u R j), range_sum_F hR h0, Nat.cast_mul]
    have hg := zero_lt_one.trans_le hG
    field_simp
  rw [hA, hB, ← mul_sub, abs_mul]
  obtain ⟨hn,hn'⟩ := SiteHigh.normW_range hM
  have hu : |normW M / G u R 2| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hn (zero_le_one.trans hG))]
    exact (div_le_self hn hG).trans hn'
  apply (mul_le_of_le_one_left (abs_nonneg _) hu).trans
  rw [div_sub' (by positivity : (T:ℝ) ≠ 0), abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (total_error hs hP hp hc T) (by positivity)

end Five.AP
