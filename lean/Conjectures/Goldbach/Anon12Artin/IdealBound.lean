import Conjectures.Goldbach.Anon12Artin.Splitting
import Conjectures.Erdos.Ea14IdealPsi
import Conjectures.Erdos.Beal55SplitPrimeEstimate.SplitPrimes

namespace Conjectures.Goldbach.Anon12Artin_aux

open Finset Module NumberField Beal55Split

lemma psi_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] [NumberField K] (X : ℕ), 16 ≤ X →
      Real.log |(NumberField.discr K : ℝ)| ≤ 6 * finrank ℚ K * Real.log X →
      (∑ m ∈ range (X+1), idealVonMangoldt K m) ≤
        X + C * Real.sqrt X * (finrank ℚ K : ℝ) * Real.log X ^ 2 := by
  classical
  obtain ⟨cost, hcost, hpsi⟩ := Erdos.Ea14IdealPsi
  refine ⟨16 * cost, by positivity, fun K _ _ X hx hd => ?_⟩
  have hx' : (16 : ℝ) ≤ X := by exact_mod_cast hx
  have hmain := hpsi K X (by linarith)
  dsimp only at hmain
  rw [Nat.floor_natCast] at hmain
  have heq := Ea14IdealPsiAux.ideal_psi_eq_sum_idealVonMangoldt K X
  dsimp only at heq
  rw [← heq]
  have hl := Real.log_pos (show (1 : ℝ) < X by linarith)
  have hl2 := Real.log_pos (show (1 : ℝ) < 2*X by linarith)
  have htwice : Real.log (2*X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ X by linarith)]
  have hfirst := (mul_le_mul_of_nonneg_left hd hl2.le).trans
    (mul_le_mul_of_nonneg_right htwice (by positivity))
  have hsecond := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl2.le htwice 2)
    (Nat.cast_nonneg (α := ℝ) (finrank ℚ K))
  have hboth := mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond)
    (show 0 ≤ cost * Real.sqrt X by positivity)
  linarith only [(abs_le.mp hmain).2, hboth]

lemma split_mass {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {X : ℕ} (hx : 16 ≤ X) {points : Finset ℕ} (hsub : points ⊆ block X)
    (hsplit : ∀ p ∈ points, BK.SplitP K p) :
    (points.card : ℝ) * finrank ℚ K ≤ ∑ m ∈ range (X+1), idealVonMangoldt K m := by
  calc
    _ = ∑ _p ∈ points, (finrank ℚ K : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ points, idealVonMangoldt K p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨_, hlo, hrep⟩ := mem_block.mp (hsub hp)
      rw [idealVonMangoldt_prime_of_isSplit K hrep.1 (hsplit p hp)]
      apply le_mul_of_one_le_right (by positivity)
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
      rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < p)]
      linarith [Real.exp_one_lt_d9]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun p hp => mem_range.mpr
      (Nat.lt_succ_of_le (mem_block.mp (hsub hp)).1)) (fun p _ _ => idealVonMangoldt_nonneg K p)

lemma offender_bound : ∃ C : ℝ, 0 < C ∧ ∀ (b : ℤ), 1 < b.natAbs →
    ∀ (X q : ℕ), 16 ≤ X → q.Prime → b.natAbs < q → q ≤ X →
      count (block X) (offender b q) ≤
        2 * X * ((q : ℝ)^2)⁻¹ + C * Real.sqrt X * Real.log X ^ 2 := by
  obtain ⟨cost, hcost, hpsi⟩ := psi_bound
  refine ⟨cost, hcost, fun b hb X q hx hq hlarge hle => ?_⟩
  obtain ⟨K, hfield, hnum, hgal, z, x, hz, hrad, hgen, hdim, hdisc⟩ :=
    kummer_field hb hq hlarge
  let points := select (block X) (offender b q)
  have hsplit (p : ℕ) (hp : p ∈ points) : BK.SplitP K p := by
    obtain ⟨hmem, ho⟩ := mem_select.mp hp
    obtain ⟨_, hlo, hrep⟩ := mem_block.mp hmem
    exact split_of_offender hrep.1 (by omega) hq (by omega) hz hrad hgen ho
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hlog := Real.log_le_log hq0 (Nat.cast_le.mpr hle)
  have hsum := (split_mass hx (fun _ hp => (mem_select.mp hp).1) hsplit).trans
    (hpsi K X hx (hdisc.trans (mul_le_mul_of_nonneg_left hlog (by positivity))))
  have hd : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hhalf : (q : ℝ)^2 ≤ 2 * finrank ℚ K := by
    rw [hdim, Nat.cast_mul, Nat.cast_sub hq.one_lt.le, Nat.cast_one]
    nlinarith [show (2 : ℝ) ≤ q by exact_mod_cast hq.two_le]
  have hmain : (X : ℝ) ≤ 2 * X * ((q : ℝ)^2)⁻¹ * finrank ℚ K := by
    field_simp
    exact hhalf
  change (points.card : ℝ) ≤ _
  apply le_of_mul_le_mul_right _ hd
  linarith only [hsum, hmain]

end Conjectures.Goldbach.Anon12Artin_aux
