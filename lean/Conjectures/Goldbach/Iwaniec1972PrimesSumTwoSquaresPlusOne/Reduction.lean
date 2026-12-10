import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Semilinear
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.SieveFactor

open Finset Filter
namespace IwaniecShift

noncomputable def level (ε : ℝ) (N : ℕ) : ℕ := ⌊(N : ℝ)^(1/2-ε/4)⌋₊
noncomputable def cutoff (ε : ℝ) (N : ℕ) : ℕ := ⌈(N : ℝ)^(1/2-ε)⌉₊

theorem cutoff_geometry {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/6) :
    ∀ᶠ N : ℕ in atTop, 1 < level ε N ∧ cutoff ε N ≤ level ε N ∧
      (level ε N : ℝ) ≤ (N:ℝ)^(1/2-ε/4) ∧ N / 2 < (cutoff ε N)^4 := by
  let a := 1/2-ε
  let b := 1/2-ε/4
  have ha : 0 < a := by dsimp [a]; linarith
  have hd : 0 < b-a := by dsimp [a,b]; linarith
  have grow (r : ℝ) (hr : 0 < r) := (tendsto_rpow_atTop hr).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [(grow a ha).eventually_ge_atTop 2,
    (grow (b-a) hd).eventually_ge_atTop 2, eventually_ge_atTop (4:ℕ)] with N hA hB hN
  change 2 ≤ (N:ℝ)^a at hA
  change 2 ≤ (N:ℝ)^(b-a) at hB
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0:ℝ) < N := lt_of_lt_of_le zero_lt_one hn1
  have hgap : (N:ℝ)^a + 1 ≤ (N:ℝ)^b := by
    have H := mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hn.le a)
    rw [← Real.rpow_add hn, add_sub_cancel] at H
    linarith
  have hzD : cutoff ε N ≤ level ε N := by
    unfold cutoff level
    exact (Nat.le_floor_iff (Real.rpow_nonneg hn.le b)).mpr
      ((Nat.ceil_lt_add_one (Real.rpow_nonneg hn.le a)).le.trans hgap)
  have hz2 : 2 ≤ cutoff ε N := by
    exact_mod_cast (hA.trans (Nat.le_ceil ((N:ℝ)^a)))
  refine ⟨by omega,hzD,Nat.floor_le (Real.rpow_nonneg hn.le b),?_⟩
  have h4a : 1 ≤ a * (4 : ℝ) := by dsimp [a]; linarith
  have hpow : (N:ℝ) ≤ ((cutoff ε N : ℝ))^4 := calc
    _ = (N:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ (N:ℝ)^(a*4) := Real.rpow_le_rpow_of_exponent_le hn1 h4a
    _ = ((N:ℝ)^a)^4 := by rw [← Real.rpow_mul_natCast hn.le]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 4
  have h' : N ≤ (cutoff ε N)^4 := by exact_mod_cast hpow
  omega

noncomputable def pairCountSum (N z : ℕ) : ℝ :=
  ∑ kq ∈ (Icc 1 (N/2)).product (Icc z N), ((affinePairs N z kq.1 kq.2).card : ℝ)

/-- Two arithmetic estimates at the stated cutoffs suffice for the prime count. -/
theorem of_main_and_pairs (L U : ℝ) (hL : 0 < L) (hU : 0 < U)
    (main : ∀ ε : ℝ, 0 < ε → ε < 1/6 → ∀ᶠ N : ℕ in atTop,
      L * Real.sqrt ε / Real.sqrt (Real.log N) ≤ lowerMain (level ε N) (cutoff ε N))
    (pairs : ∀ ε : ℝ, 0 < ε → ε < 1/6 → ∀ᶠ N : ℕ in atTop,
      pairCountSum N (cutoff ε N) ≤ U * ε * Real.sqrt ε * N /
        ((Real.log N)^((3:ℝ)/2))) :
letI := Classical.propDecidable;
∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, 4 ≤ N0 ∧
  ∀ N : ℕ, N0 ≤ N →
    c * (N : ℝ) / ((Real.log (N : ℝ)) ^ ((3 : ℝ) / 2)) ≤
      (((Finset.Icc 2 N).filter (fun p : ℕ =>
        Nat.Prime p ∧ ∃ a b : ℕ, a ^ 2 + b ^ 2 + 1 = p)).card : ℝ) := by
  apply of_sieve_estimates cutoff (L/8) U (by positivity) hU
  · intro ε he he'
    let η := L * Real.sqrt ε / 8
    have hη : 0 < η := by dsimp [η]; positivity
    filter_upwards [cutoff_geometry he he',main ε he he',
      lowerMain_transfer (δ := ε/4) (by positivity) hη] with N hg hm ht
    have h := ht _ _ hg.1 hg.2.1 hg.2.2.1
    have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ (N:ℝ)/4 by positivity)
    refine le_trans ?_ ((sub_le_sub_right hh _).trans h)
    dsimp only [η]
    ring_nf
    exact le_rfl
  · intro ε he he'
    filter_upwards [cutoff_geometry he he',pairs ε he he',eventually_ge_atTop (4:ℕ)] with N hg hp hN
    have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    refine (exceptional_weight_le_pairs N (cutoff ε N) hN hg.2.2.2).trans
      ((mul_le_mul_of_nonneg_right hp hlog.le).trans_eq ?_)
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hlog, Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp

end IwaniecShift
