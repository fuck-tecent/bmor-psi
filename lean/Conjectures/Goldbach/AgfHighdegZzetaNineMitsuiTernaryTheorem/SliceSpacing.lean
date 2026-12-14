import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SlicePigeon
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Torsion

/- Spacing for the differences in a bilinear exponential sum. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGoldNine.Slice

variable {K : Type} [Field K] [NumberField K]

theorem card_cube_le_four (K : Type) [Field K] [NumberField K] {Y L : ℕ} (hY : 1 ≤ Y)
    (hL : L ≤ 4 * Y) :
    ((cube K L).card : ℝ) ≤ (9 : ℝ) ^ deg K * (Y : ℝ) ^ deg K := by
  rw [card_cube, ← mul_pow]
  exact_mod_cast Nat.pow_le_pow_left (by omega : 2 * L + 1 ≤ 9 * Y) (deg K)

/-- The major arc width and denominator needed for a dense exceptional set. -/
private lemma major_of_dense {Q X M Y N : ℕ} {P : ℝ} {t : Fr K}
    {S : Finset (𝓞 K)} (hS : S ⊆ cube K (2 * Y)) (hs : ∀ y ∈ S, ‖t y‖ ≤ P / M)
    (hcard : (cube K (4 * Y)).card < (N + 1) * S.card)
    (hX : 0 < X) (hP : 1 ≤ P) (hN : 1 ≤ N) (hNP : (N : ℝ) ≤ P ^ 2)
    (hM : 8 * P ^ 5 ≤ M) (hY : P ^ 2 ≤ Y) (hlen : (X : ℝ) ≤ P * M * Y)
    (hQ : 2 * P ^ (2 * deg K + 4) ≤ Q) : major Q X t := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hM0 : 0 < (M : ℝ) := lt_of_lt_of_le (by positivity) hM
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast hX
  have hNY : N ≤ Y := by exact_mod_cast hNP.trans hY
  have hsmall : 2 * (N : ℝ) ^ 2 * (2 * (P / M)) ≤ 1 / 2 := by
    calc
      _ ≤ 2 * (P ^ 2) ^ 2 * (2 * (P / M)) := by gcongr
      _ = (8 * P ^ 5) / M * (1 / 2) := by ring
      _ ≤ 1 / 2 := mul_le_of_le_one_left (by norm_num) ((div_le_one hM0).mpr hM)
  obtain ⟨m, hm, hmN, hw⟩ :=
    approx_of_dense hN hNY (by positivity) hsmall hS hs hcard
  have hmP : (m : ℝ) ≤ P ^ (2 * deg K) := by
    rw [pow_mul]
    exact (show (m : ℝ) ≤ (N : ℝ) ^ deg K by exact_mod_cast hmN).trans
      (pow_le_pow_left₀ (by positivity) hNP _)
  have hmQ : m ≤ Q := by
    have h : (m : ℝ) ≤ Q := calc
      _ ≤ P ^ (2 * deg K + 4) := hmP.trans (pow_le_pow_right₀ hP (by omega))
      _ ≤ 2 * P ^ (2 * deg K + 4) := le_mul_of_one_le_left (by positivity) (by norm_num)
      _ ≤ _ := hQ
    exact_mod_cast h
  apply major_of_width_nsmul_le hm hmQ
  rw [le_div_iff₀ hX0, mul_comm]
  calc
    _ ≤ P * M * Y * width (m • t) := mul_le_mul_of_nonneg_right hlen (width_nonneg _)
    _ = P * M * (Y * width (m • t)) := by ring
    _ ≤ P * M * ((N : ℝ) * m * (2 * (P / M))) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = 2 * P ^ 2 * (N : ℝ) * m := by field_simp
    _ ≤ 2 * P ^ 2 * P ^ 2 * P ^ (2 * deg K) := by gcongr
    _ = 2 * P ^ (2 * deg K + 4) := by rw [pow_add]; ring
    _ ≤ _ := hQ

/-- Outside the major arcs the small values have density at most a constant
times the reciprocal of the spacing parameter. -/
theorem card_small_values {Q X M Y : ℕ} {P : ℝ} {t : Fr K}
    (hX : 0 < X) (hP : 1 ≤ P) (hPdeg : (9 : ℝ) ^ deg K ≤ P)
    (hM : 8 * P ^ 5 ≤ M) (hY : P ^ 2 ≤ Y) (hlen : (X : ℝ) ≤ P * M * Y)
    (hQ : 2 * P ^ (2 * deg K + 4) ≤ Q) (ht : ¬ major Q X t) :
    (((cube K (2 * Y)).filter (fun y => ‖t y‖ ≤ P / M)).card : ℝ) ≤ (Y : ℝ) ^ deg K / P := by
  let N := ⌊P ^ 2⌋₊
  let S := (cube K (2 * Y)).filter (fun y => ‖t y‖ ≤ P / M)
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hN : 1 ≤ N := Nat.le_floor (by simpa using one_le_pow₀ (n := 2) hP)
  have hNP : (N : ℝ) ≤ P ^ 2 := Nat.floor_le (by positivity)
  have hYP : 1 ≤ Y := by exact_mod_cast (one_le_pow₀ hP).trans hY
  by_contra! h
  have hYS : (Y : ℝ) ^ deg K < (S.card : ℝ) * P := (div_lt_iff₀ hP0).mp h
  have hcard : (cube K (4 * Y)).card < (N + 1) * S.card := by
    have hc : ((cube K (4 * Y)).card : ℝ) < ((N : ℝ) + 1) * S.card := calc
      _ ≤ (9 : ℝ) ^ deg K * (Y : ℝ) ^ deg K := card_cube_le_four K hYP le_rfl
      _ ≤ P * (Y : ℝ) ^ deg K := by gcongr
      _ < P * ((S.card : ℝ) * P) := by gcongr
      _ = P ^ 2 * S.card := by ring
      _ ≤ ((N : ℝ) + 1) * S.card :=
        mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (by positivity)
    exact_mod_cast hc
  exact ht (major_of_dense (Finset.filter_subset _ _) (fun _ hy => (Finset.mem_filter.mp hy).2)
    hcard hX hP hN hNP hM hY hlen hQ)

/-- Majorant of the normalized correlation kernel. -/
def loss (t : Fr K) (M : ℕ) (P : ℝ) (x : 𝓞 K) : ℝ :=
  if ‖t x‖ ≤ P / M then 1 else 1 / P

theorem loss_neg (t : Fr K) (M : ℕ) (P : ℝ) (x : 𝓞 K) :
    loss t M P (-x) = loss t M P x := by simp [loss]

theorem loss_nonneg (t : Fr K) (M : ℕ) {P : ℝ} (hP : 1 ≤ P) (x : 𝓞 K) :
    0 ≤ loss t M P x := by unfold loss; split <;> positivity

theorem row_trivial {Y : ℕ} (t : Fr K) (M : ℕ) {P : ℝ} (hP : 1 ≤ P) (hY : 1 ≤ Y)
    (y : 𝓞 K) :
    ∑ z ∈ cube K Y, loss t M P (y - z) ≤
      (1 + (9 : ℝ) ^ deg K) * (Y : ℝ) ^ deg K := by
  calc
    _ ≤ ∑ _z ∈ cube K Y, (1 : ℝ) := by
      refine Finset.sum_le_sum fun z _ => ?_
      unfold loss
      split
      · exact le_rfl
      · exact (div_le_one (by linarith : 0 < P)).mpr hP
    _ = ((cube K Y).card : ℝ) := by simp
    _ ≤ (9 : ℝ) ^ deg K * (Y : ℝ) ^ deg K := card_cube_le_four K hY (by omega)
    _ ≤ _ := by gcongr; linarith

theorem row_minor {Q X M Y : ℕ} {P : ℝ} {t : Fr K}
    (hX : 0 < X) (hP : 1 ≤ P) (hPdeg : (9 : ℝ) ^ deg K ≤ P)
    (hM : 8 * P ^ 5 ≤ M) (hY : P ^ 2 ≤ Y) (hlen : (X : ℝ) ≤ P * M * Y)
    (hQ : 2 * P ^ (2 * deg K + 4) ≤ Q) (ht : ¬ major Q X t) {y : 𝓞 K} (hy : y ∈ cube K Y) :
    ∑ z ∈ cube K Y, loss t M P (y - z) ≤
      (1 + (9 : ℝ) ^ deg K) * (Y : ℝ) ^ deg K / P := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hY1 : 1 ≤ Y := by exact_mod_cast (one_le_pow₀ hP).trans hY
  let S := (cube K (2 * Y)).filter (fun x => ‖t x‖ ≤ P / M)
  have hS : (S.card : ℝ) ≤ (Y : ℝ) ^ deg K / P :=
    card_small_values hX hP hPdeg hM hY hlen hQ ht
  calc
    _ ≤ ∑ x ∈ cube K (2 * Y), loss t M P x := by
      have hinj : Function.Injective (fun z : 𝓞 K => y - z) := fun _ _ h => sub_right_injective h
      rw [← Finset.sum_image (f := loss t M P) hinj.injOn]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => loss_nonneg t M hP x)
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      apply mem_cube.mpr
      push_cast
      exact (ht_sub_le y z).trans (by linarith only [mem_cube.mp hy, mem_cube.mp hz])
    _ ≤ ∑ x ∈ cube K (2 * Y), ((if ‖t x‖ ≤ P / M then 1 else 0 : ℝ) + 1 / P) := by
      refine Finset.sum_le_sum fun x _ => ?_
      unfold loss
      split
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left le_rfl
    _ = (S.card : ℝ) + ((cube K (2 * Y)).card : ℝ) * (1 / P) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]; simp [S]
    _ ≤ (Y : ℝ) ^ deg K / P + (9 : ℝ) ^ deg K * (Y : ℝ) ^ deg K * (1 / P) :=
      by exact add_le_add hS (mul_le_mul_of_nonneg_right (card_cube_le_four K hY1 (by omega))
        (by positivity))
    _ = _ := by ring

end CMGoldNine.Slice
end
