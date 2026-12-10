import Mathlib

namespace GouFixed

open Finset ArithmeticFunction Filter Real

/- The even-part estimate is adapted from LinnikElevenHighRangeGrh, revision a072e191a. -/
private lemma even_vonMangoldt_sum_le (M : ℕ) (hM : 1 ≤ M) :
    (∑ n ∈ (Finset.Icc 1 M).filter Even, ArithmeticFunction.vonMangoldt n) ≤ Real.log (M : ℝ) := by
  have hsub : (Finset.Icc 1 M).filter (fun n => Even n ∧ IsPrimePow n) ⊆
      (Finset.Icc 1 (Nat.log 2 M)).image (fun k => 2 ^ k) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hn ⊢
    rcases hn with ⟨⟨_, hn_le⟩, hev, hpp⟩
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have h2dvd : 2 ∣ p ^ k := even_iff_two_dvd.mp hev
    have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p |>.symm
    subst hp2
    exact ⟨k, ⟨hk, (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hn_le⟩, rfl⟩
  have hfilt : (∑ n ∈ (Finset.Icc 1 M).filter Even, ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ (Finset.Icc 1 M).filter (fun n => Even n ∧ IsPrimePow n), ArithmeticFunction.vonMangoldt n := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hpp : IsPrimePow n
    · simp only [hpp, and_true]
    · simp only [hpp, and_false, ↓reduceIte, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, ite_self]
  rw [hfilt]
  calc (∑ n ∈ (Finset.Icc 1 M).filter (fun n => Even n ∧ IsPrimePow n), ArithmeticFunction.vonMangoldt n)
      ≤ ∑ n ∈ (Finset.Icc 1 (Nat.log 2 M)).image (fun k => 2 ^ k), ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    _ = ∑ k ∈ Finset.Icc 1 (Nat.log 2 M), ArithmeticFunction.vonMangoldt (2 ^ k) := by
        refine Finset.sum_image fun a _ b _ h => Nat.pow_right_injective (by decide : 2 ≤ 2) h
    _ = (Nat.log 2 M : ℝ) * Real.log 2 := by
        have htk : ∀ k ∈ Finset.Icc 1 (Nat.log 2 M), ArithmeticFunction.vonMangoldt (2 ^ k) = Real.log 2 := fun k hk => by
          have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
          rw [ArithmeticFunction.vonMangoldt_apply_pow hk0, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
          simp
        rw [Finset.sum_congr rfl htk, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ = Real.log ((2 : ℝ) ^ Nat.log 2 M) := (Real.log_pow 2 _).symm
    _ ≤ Real.log (M : ℝ) := by
        refine Real.log_le_log (by positivity) ?_
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : M ≠ 0)

private noncomputable def evenWeight (n : ℕ) : ℝ := if Even n then vonMangoldt n else 0

private lemma sum_evenWeight {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ range (M + 1), evenWeight n ≤ Real.log M := by
  have hz : evenWeight 0 = 0 := by simp [evenWeight]
  have heq : range (M+1) = insert 0 (Icc 1 M) := by
    ext n
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [heq, sum_insert (by simp), hz, zero_add]
  simpa only [Finset.sum_filter, evenWeight] using even_vonMangoldt_sum_le M hM

private lemma odd_bound (M h : ℕ) (hh : ¬ Even h) (hM : 1 ≤ M) :
    ∑ n ∈ range (M + 1), vonMangoldt n * vonMangoldt (n+h) ≤
      2 * Real.log (M+h : ℕ) ^ 2 := by
  let L := Real.log (M+h : ℕ)
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hlog (n : ℕ) (hn : n ≤ M+h) : vonMangoldt n ≤ L := by
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simpa using hL
    · exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hn))
  have hw (n : ℕ) : 0 ≤ evenWeight n := by unfold evenWeight; split <;> positivity
  have hpoint (n : ℕ) (hn : n ∈ range (M+1)) :
      vonMangoldt n * vonMangoldt (n+h) ≤
        (evenWeight n + evenWeight (n+h)) * L := by
    have hnM : n ≤ M := by simpa using hn
    by_cases he : Even n
    · have he' : ¬ Even (n+h) := by simpa [Nat.even_add, he] using hh
      simpa [evenWeight, he, he'] using
        mul_le_mul_of_nonneg_left (hlog (n+h) (by omega)) vonMangoldt_nonneg
    · have he' : Even (n+h) := Nat.even_add.mpr (by tauto)
      simpa [evenWeight, he, he', mul_comm] using
        mul_le_mul_of_nonneg_right (hlog n (by omega)) (vonMangoldt_nonneg (n := n+h))
  have hshift : ∑ n ∈ range (M+1), evenWeight (n+h) ≤
      ∑ n ∈ range (M+h+1), evenWeight n := by
    refine Finset.sum_le_sum_of_injOn (fun n => n+h) ?_ ?_ (fun _ _ => le_rfl) (fun n _ _ => hw n)
    · exact fun _ _ _ _ hij => Nat.add_right_cancel hij
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      simp only [mem_range] at hj ⊢
      omega
  have hM' : 1 ≤ M+h := by omega
  have h₁ := (sum_evenWeight hM).trans (Real.log_le_log (by positivity) (show (M:ℝ) ≤ (↑(M+h):ℝ) by exact_mod_cast Nat.le_add_right M h))
  have h₂ := hshift.trans (sum_evenWeight hM')
  calc _ ≤ ∑ n ∈ range (M+1), (evenWeight n + evenWeight (n+h)) * L :=
            sum_le_sum hpoint
       _ = ((∑ n ∈ range (M+1), evenWeight n) + ∑ n ∈ range (M+1), evenWeight (n+h)) * L := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib]
       _ ≤ (L + L) * L := mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) hL
       _ = _ := by dsimp [L]; ring

theorem odd_shift (h : ℕ) (hh : ¬ Even h) (ω ε : ℝ) (hω : ω ≤ 1/2) (hε : 0 < ε) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      |∑ n ∈ range (⌊X⌋₊+1), vonMangoldt n * vonMangoldt (n+h)| ≤ C * X ^ (1-ω+ε) := by
  have hd : 0 < 1-ω+ε := by linarith
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((isLittleO_log_rpow_rpow_atTop 2 hd).bound zero_lt_one)
  refine ⟨8, max (max (h : ℝ) 2) T, by norm_num, (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro X hX
  have hhX := ((le_max_left (h : ℝ) 2).trans (le_max_left _ T)).trans hX
  have h2X : 2 ≤ X := ((le_max_right (h : ℝ) 2).trans (le_max_left _ T)).trans hX
  have hX0 : 0 < X := by linarith
  have hM : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hL : Real.log ↑(⌊X⌋₊+h) ≤ 2*Real.log X := by
    calc
      _ ≤ Real.log (X*X) := by
        apply Real.log_le_log (by positivity)
        push_cast
        nlinarith [Nat.floor_le hX0.le, mul_nonneg hX0.le (sub_nonneg.mpr h2X)]
      _ = _ := by rw [Real.log_mul hX0.ne' hX0.ne']; ring
  have hpow := hT X ((le_max_right _ T).trans hX)
  simp only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log X)),
    abs_of_nonneg (Real.rpow_nonneg hX0.le _), one_mul] at hpow
  rw [abs_of_nonneg (sum_nonneg (fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg))]
  refine (odd_bound _ _ hh hM).trans ?_
  have hn := Real.log_natCast_nonneg (⌊X⌋₊+h)
  have hxlog := Real.log_nonneg (show 1 ≤ X by linarith)
  have hs := pow_le_pow_left₀ hn hL 2
  nlinarith

end GouFixed
