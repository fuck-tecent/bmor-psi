import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScheduleDefs

/- Probability bound for two integer coordinates having large greatest common divisor. -/

namespace GBDiag.Schedule
open Finset
open scoped Classical BigOperators
noncomputable section

private lemma card_rad (V : ℕ) : (rad V).card = 2 * V + 1 := by
  rw [rad, Int.card_Icc]
  omega

private lemma card_rad_dvd_le (V d : ℕ) (hd : 0 < d) :
    ((rad V).filter (fun x : ℤ => x ≠ 0 ∧ (d : ℤ) ∣ x)).card ≤ 2 * (V / d) := by
  let M : ℕ := V / d
  have hsub :
      (rad V).filter (fun x : ℤ => x ≠ 0 ∧ (d : ℤ) ∣ x) ⊆
        ((rad M).erase 0).image (fun k : ℤ => (d : ℤ) * k) := by
    intro x hx
    rw [mem_filter] at hx
    rcases hx with ⟨hxrad, hx0, k, rfl⟩
    rw [mem_image]
    refine ⟨k, ?_, rfl⟩
    rw [mem_erase]
    refine ⟨?_, ?_⟩
    · intro hk0
      apply hx0
      simp [hk0]
    · rw [rad, mem_Icc] at hxrad ⊢
      have habs : d * k.natAbs ≤ V := by
        have hmul : ((d : ℤ) * k).natAbs ≤ V := by omega
        simpa [Int.natAbs_mul] using hmul
      have hkM : k.natAbs ≤ M := (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using habs)
      omega
  have hzero : (0 : ℤ) ∈ rad M :=
    mem_Icc.mpr ⟨Int.neg_nonpos_of_nonneg (Int.natCast_nonneg M), Int.natCast_nonneg M⟩
  calc
    ((rad V).filter (fun x : ℤ => x ≠ 0 ∧ (d : ℤ) ∣ x)).card
      ≤ (((rad M).erase 0).image (fun k : ℤ => (d : ℤ) * k)).card := card_le_card hsub
    _ ≤ ((rad M).erase 0).card := card_image_le
    _ = (rad M).card - 1 := card_erase_of_mem hzero
    _ = 2 * (V / d) := by
      rw [card_rad M]
      simp [M]

private lemma expect_dvd_nonneg (V d : ℕ) :
    0 ≤ (𝔼 x ∈ rad V, if x ≠ 0 ∧ (d : ℤ) ∣ x then (1 : ℝ) else 0) := by
  refine expect_nonneg fun x _ => ?_
  split_ifs <;> norm_num

private lemma expect_dvd_le (V d : ℕ) (hd : 0 < d) :
    (𝔼 x ∈ rad V, if x ≠ 0 ∧ (d : ℤ) ∣ x then (1 : ℝ) else 0) ≤ 1 / (d : ℝ) := by
  rw [expect_eq_sum_div_card]
  have hsum :
      (∑ x ∈ rad V, if x ≠ 0 ∧ (d : ℤ) ∣ x then (1 : ℝ) else 0) =
        (((rad V).filter (fun x : ℤ => x ≠ 0 ∧ (d : ℤ) ∣ x)).card : ℝ) := by
    simp [sum_boole]
  rw [hsum, card_rad V]
  have hcard : (((rad V).filter (fun x : ℤ => x ≠ 0 ∧ (d : ℤ) ∣ x)).card : ℝ) ≤
      ((2 * (V / d) : ℕ) : ℝ) := by
    exact_mod_cast card_rad_dvd_le V d hd
  have hposV : (0 : ℝ) < ((2 * V + 1 : ℕ) : ℝ) := by positivity
  have hposd : (0 : ℝ) < (d : ℝ) := by positivity
  calc
    (((rad V).filter (fun x : ℤ => x ≠ 0 ∧ (d : ℤ) ∣ x)).card : ℝ) / ((2 * V + 1 : ℕ) : ℝ)
      ≤ ((2 * (V / d) : ℕ) : ℝ) / ((2 * V + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hcard hposV.le
    _ ≤ 1 / (d : ℝ) := by
      rw [div_le_div_iff₀ hposV hposd, one_mul]
      have hnat : 2 * (V / d) * d ≤ 2 * V + 1 := by
        have hmul : d * (V / d) ≤ V := Nat.mul_div_le V d
        calc
          2 * (V / d) * d = 2 * (d * (V / d)) := by ring
          _ ≤ 2 * V := Nat.mul_le_mul_left 2 hmul
          _ ≤ 2 * V + 1 := Nat.le_succ _
      exact_mod_cast hnat

private lemma inv_sq_le_sub (d : ℕ) (hd : 2 ≤ d) :
    (1 / (d : ℝ)) * (1 / (d : ℝ)) ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
  have hd1_nat : 0 < d - 1 := by omega
  have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by positivity
  have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsub :
      1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) = 1 / (((d - 1 : ℕ) : ℝ) * (d : ℝ)) := by
    rw [div_sub_div _ _ hd1.ne' hd0.ne', one_mul, mul_one, hcast]
    ring
  rw [hsub]
  have hmul : (1 / (d : ℝ)) * (1 / (d : ℝ)) = 1 / ((d : ℝ) * (d : ℝ)) := by ring
  rw [hmul]
  refine one_div_le_one_div_of_le (by positivity) ?_
  nlinarith [hcast]

private lemma sum_Ioc_telescope (G Z : ℕ) (hG : 1 ≤ G) :
    ∑ d ∈ Ioc G Z, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) ≤ 1 / (G : ℝ) := by
  by_cases hGZ : G ≤ Z
  · have htel :
        ∑ d ∈ Ioc G Z, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) =
          1 / (G : ℝ) - 1 / (Z : ℝ) := by
      refine Nat.le_induction ?_ ?_ Z hGZ
      · simp
      · intro n hn ih
        rw [sum_Ioc_succ_top hn, ih]
        simp only [Nat.add_sub_cancel]
        ring
    rw [htel]
    have hZ : (0 : ℝ) ≤ 1 / (Z : ℝ) := by positivity
    linarith
  · have hempty : Ioc G Z = ∅ := Ioc_eq_empty (by omega)
    rw [hempty, sum_empty]
    positivity

theorem gcd_prob (Z Y : ℕ) {G : ℕ} (hG : 1 ≤ G) :
    (𝔼 h ∈ rad Z, 𝔼 g ∈ rad Y, if h ≠ 0 ∧ g ≠ 0 ∧ G < h.gcd g
      then (1 : ℝ) else 0) ≤ 1 / (G:ℝ) := by
  have hpt : ∀ h ∈ rad Z, ∀ g ∈ rad Y,
      (if h ≠ 0 ∧ g ≠ 0 ∧ G < h.gcd g then (1 : ℝ) else 0) ≤
        ∑ d ∈ Ioc G Z,
          (if h ≠ 0 ∧ (d : ℤ) ∣ h then (1 : ℝ) else 0) *
            (if g ≠ 0 ∧ (d : ℤ) ∣ g then (1 : ℝ) else 0) := by
    intro h hh g _
    split_ifs with hcond
    · rcases hcond with ⟨hh0, hg0, hGt⟩
      have hd_le_abs : h.gcd g ≤ h.natAbs := by
        rw [Int.gcd_def]
        exact Nat.le_of_dvd (Int.natAbs_pos.mpr hh0) (Nat.gcd_dvd_left h.natAbs g.natAbs)
      have habs_le : h.natAbs ≤ Z := by
        rw [rad, mem_Icc] at hh
        omega
      have hd_mem : h.gcd g ∈ Ioc G Z := mem_Ioc.mpr ⟨hGt, hd_le_abs.trans habs_le⟩
      calc
        (1 : ℝ)
          = (if h ≠ 0 ∧ (h.gcd g : ℤ) ∣ h then (1 : ℝ) else 0) *
              (if g ≠ 0 ∧ (h.gcd g : ℤ) ∣ g then (1 : ℝ) else 0) := by
            simp [hh0, hg0, Int.gcd_dvd_left, Int.gcd_dvd_right]
        _ ≤ ∑ d ∈ Ioc G Z,
              (if h ≠ 0 ∧ (d : ℤ) ∣ h then (1 : ℝ) else 0) *
                (if g ≠ 0 ∧ (d : ℤ) ∣ g then (1 : ℝ) else 0) := by
            refine single_le_sum
              (f := fun d : ℕ =>
                (if h ≠ 0 ∧ (d : ℤ) ∣ h then (1 : ℝ) else 0) *
                  (if g ≠ 0 ∧ (d : ℤ) ∣ g then (1 : ℝ) else 0))
              (fun d _ => ?_) hd_mem
            split_ifs <;> norm_num
    · refine sum_nonneg fun d _ => ?_
      split_ifs <;> norm_num
  have hexp :
      (𝔼 h ∈ rad Z, 𝔼 g ∈ rad Y, if h ≠ 0 ∧ g ≠ 0 ∧ G < h.gcd g then (1 : ℝ) else 0) ≤
        ∑ d ∈ Ioc G Z,
          (𝔼 h ∈ rad Z, if h ≠ 0 ∧ (d : ℤ) ∣ h then (1 : ℝ) else 0) *
            (𝔼 g ∈ rad Y, if g ≠ 0 ∧ (d : ℤ) ∣ g then (1 : ℝ) else 0) := by
    calc
      (𝔼 h ∈ rad Z, 𝔼 g ∈ rad Y, if h ≠ 0 ∧ g ≠ 0 ∧ G < h.gcd g then (1 : ℝ) else 0)
        ≤ 𝔼 h ∈ rad Z, 𝔼 g ∈ rad Y,
            ∑ d ∈ Ioc G Z,
              (if h ≠ 0 ∧ (d : ℤ) ∣ h then (1 : ℝ) else 0) *
                (if g ≠ 0 ∧ (d : ℤ) ∣ g then (1 : ℝ) else 0) := by
          refine expect_le_expect fun h hh => ?_
          exact expect_le_expect fun g hg => hpt h hh g hg
      _ = 𝔼 h ∈ rad Z, ∑ d ∈ Ioc G Z,
            𝔼 g ∈ rad Y,
              (if h ≠ 0 ∧ (d : ℤ) ∣ h then (1 : ℝ) else 0) *
                (if g ≠ 0 ∧ (d : ℤ) ∣ g then (1 : ℝ) else 0) := by
          refine expect_congr rfl fun h _ => ?_
          exact expect_sum_comm _ _ _
      _ = ∑ d ∈ Ioc G Z,
            𝔼 h ∈ rad Z, 𝔼 g ∈ rad Y,
              (if h ≠ 0 ∧ (d : ℤ) ∣ h then (1 : ℝ) else 0) *
                (if g ≠ 0 ∧ (d : ℤ) ∣ g then (1 : ℝ) else 0) := by
          exact expect_sum_comm _ _ _
      _ = ∑ d ∈ Ioc G Z,
            (𝔼 h ∈ rad Z, if h ≠ 0 ∧ (d : ℤ) ∣ h then (1 : ℝ) else 0) *
              (𝔼 g ∈ rad Y, if g ≠ 0 ∧ (d : ℤ) ∣ g then (1 : ℝ) else 0) := by
          refine sum_congr rfl fun d _ => ?_
          have hinner :
              ∀ h : ℤ,
                (𝔼 g ∈ rad Y,
                  (if h ≠ 0 ∧ (d : ℤ) ∣ h then (1 : ℝ) else 0) *
                    (if g ≠ 0 ∧ (d : ℤ) ∣ g then (1 : ℝ) else 0)) =
                  (if h ≠ 0 ∧ (d : ℤ) ∣ h then (1 : ℝ) else 0) *
                    (𝔼 g ∈ rad Y, if g ≠ 0 ∧ (d : ℤ) ∣ g then (1 : ℝ) else 0) := by
            intro h
            rw [mul_expect]
          simp_rw [hinner]
          rw [expect_mul]
  calc
    (𝔼 h ∈ rad Z, 𝔼 g ∈ rad Y, if h ≠ 0 ∧ g ≠ 0 ∧ G < h.gcd g then (1 : ℝ) else 0)
      ≤ ∑ d ∈ Ioc G Z,
          (𝔼 h ∈ rad Z, if h ≠ 0 ∧ (d : ℤ) ∣ h then (1 : ℝ) else 0) *
            (𝔼 g ∈ rad Y, if g ≠ 0 ∧ (d : ℤ) ∣ g then (1 : ℝ) else 0) := hexp
    _ ≤ ∑ d ∈ Ioc G Z, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) := by
      refine sum_le_sum fun d hd => ?_
      have hGt : G < d := (mem_Ioc.mp hd).1
      have hd2 : 2 ≤ d := by omega
      have hd0 : 0 < d := by omega
      have hmul :
          (𝔼 h ∈ rad Z, if h ≠ 0 ∧ (d : ℤ) ∣ h then (1 : ℝ) else 0) *
            (𝔼 g ∈ rad Y, if g ≠ 0 ∧ (d : ℤ) ∣ g then (1 : ℝ) else 0) ≤
              (1 / (d : ℝ)) * (1 / (d : ℝ)) :=
        mul_le_mul (expect_dvd_le Z d hd0) (expect_dvd_le Y d hd0)
          (expect_dvd_nonneg Y d) (by positivity)
      exact hmul.trans (inv_sq_le_sub d hd2)
    _ ≤ 1 / (G : ℝ) := sum_Ioc_telescope G Z hG

end
end GBDiag.Schedule
