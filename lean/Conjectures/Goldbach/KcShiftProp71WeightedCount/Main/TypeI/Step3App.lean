import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Step3
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.GenSum
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Reduce

/-!
# Step 3 for one modulus, in the variables of Proposition 7.1

For the weight `G_a(q) = W(q) 1_(q prime, a q + N ∈ J_a)` and a weight `ω(v)` that is
non-decreasing with values in `[0, Ω]` on `J_a`, the sum over `q` with `m ∣ a q + N` is
`φ(m)⁻¹` times the full sum, up to `4 Ω (E(Y; m) + E(Y; 1)/φ(m))`.
-/

namespace KcShiftP71.TypeI

open Finset

theorem sum_rng_eq_Ioc (x : ℝ) (N : ℤ) (a : ℕ) (ha : 1 ≤ a) (W : ℝ → ℝ) (u v : ℕ → ℝ)
    (hu : (N : ℝ) < u a) (hvx : (v a - N) / a ≤ x + (N.natAbs : ℝ)) (F : ℕ → ℝ) :
    ∑ q ∈ rng x N, Gw N W u v a q * F q =
      ∑ q ∈ Ioc (Nat.ceil ((u a - N) / a) - 1) (Nat.floor ((v a - N) / a)),
        (if q.Prime then W (q : ℝ) * F q else 0) := by
  have hsub : Ioc (Nat.ceil ((u a - N) / a) - 1) (Nat.floor ((v a - N) / a)) ⊆ rng x N := by
    intro q hq
    unfold rng
    rw [Finset.mem_range]
    have h1 := (Finset.mem_Ioc.mp hq).2
    have h2 : Nat.floor ((v a - N) / a) ≤ Nat.floor (x + (N.natAbs : ℝ)) := Nat.floor_le_floor hvx
    omega
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro q hq
    unfold Gw
    have hw := (window_iff a ha N (u a) (v a) hu q).mpr hq
    by_cases hp : q.Prime
    · rw [if_pos ⟨hp, hw⟩, if_pos hp]
    · rw [if_neg (fun h => hp h.1), if_neg hp, zero_mul]
  · intro q _ hq
    unfold Gw
    rw [if_neg, zero_mul]
    rintro ⟨_, hw⟩
    exact hq ((window_iff a ha N (u a) (v a) hu q).mp hw)

/-- Step 3 at one modulus `m`. -/
theorem step3_term (x Y : ℝ) (hY : 0 ≤ Y) (N : ℤ) (a : ℕ) (ha : 1 ≤ a) (W : ℝ → ℝ)
    (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) (hWm : ∀ s t, s ≤ t → W s ≤ W t)
    (u v : ℕ → ℝ) (hu : (N : ℝ) < u a) (hu0 : 0 < u a)
    (hvx : (v a - N) / a ≤ x + (N.natAbs : ℝ)) (hvY : (v a - N) / a ≤ Y)
    (ω : ℕ → ℝ) (Ω : ℝ) (hΩ : 0 ≤ Ω)
    (hω0 : ∀ n : ℕ, u a ≤ (n : ℝ) → (n : ℝ) ≤ v a → 0 ≤ ω n)
    (hωΩ : ∀ n : ℕ, u a ≤ (n : ℝ) → (n : ℝ) ≤ v a → ω n ≤ Ω)
    (hωm : ∀ n n' : ℕ, u a ≤ (n : ℝ) → n ≤ n' → (n' : ℝ) ≤ v a → ω n ≤ ω n')
    (m : ℕ) (hm : 1 ≤ m) (ham : Nat.Coprime a m) (hNm : Int.gcd N m = 1) :
    |∑ q ∈ rng x N, Gw N W u v a q *
        (if m ∣ Int.toNat ((a : ℤ) * (q : ℤ) + N) then ω (Int.toNat ((a : ℤ) * (q : ℤ) + N))
          else 0) -
      (1 / (m.totient : ℝ)) * ∑ q ∈ rng x N, Gw N W u v a q *
        ω (Int.toNat ((a : ℤ) * (q : ℤ) + N))| ≤
      4 * Ω * (ChenCore.maxPrimeAPError Y m + ChenCore.maxPrimeAPError Y 1 / (m.totient : ℝ)) := by
  set lo := Nat.ceil ((u a - N) / a) - 1
  set hi := Nat.floor ((v a - N) / a)
  set nq : ℕ → ℕ := fun q => Int.toNat ((a : ℤ) * (q : ℤ) + N) with hnq
  have hwin : ∀ q, q ∈ Ioc lo hi →
      (u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a) :=
    fun q hq => (window_iff a ha N (u a) (v a) hu q).mpr hq
  -- on the window, `nq q = a q + N`
  have hnqR : ∀ q, q ∈ Ioc lo hi → ((nq q : ℕ) : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
    intro q hq
    have h1 := (hwin q hq).1
    have hpos : (0 : ℝ) < (a : ℝ) * (q : ℝ) + (N : ℝ) := by linarith
    have hposZ : (0 : ℤ) ≤ (a : ℤ) * (q : ℤ) + N := by
      have : (0 : ℝ) ≤ (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hZ : ((nq q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hposZ
    have : (((nq q : ℕ) : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by rw [hZ]
    push_cast at this
    exact this
  have hnqZ : ∀ q, q ∈ Ioc lo hi → ((nq q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N := by
    intro q hq
    have h := hnqR q hq
    have : (((nq q : ℕ) : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by push_cast; exact h
    exact_mod_cast this
  obtain ⟨c, hc, hcm, hres⟩ := residue_of_dvd a m N hm ham hNm
  rw [sum_rng_eq_Ioc x N a ha W u v hu hvx, sum_rng_eq_Ioc x N a ha W u v hu hvx]
  have e1 : ∑ q ∈ Ioc lo hi, (if q.Prime then W (q : ℝ) *
        (if m ∣ nq q then ω (nq q) else 0) else 0) =
      ∑ q ∈ Ioc lo hi, (if q.Prime ∧ Nat.mod q m = c then W (q : ℝ) * ω (nq q) else 0) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hd : (m ∣ nq q ↔ Nat.mod q m = c) := by
      rw [← hres q, ← hnqZ q hq]
      exact Int.natCast_dvd_natCast.symm
    by_cases hp : q.Prime
    · by_cases hmq : m ∣ nq q
      · rw [if_pos hp, if_pos hmq, if_pos ⟨hp, hd.mp hmq⟩]
      · rw [if_pos hp, if_neg hmq, if_neg (fun h => hmq (hd.mpr h.2)), mul_zero]
    · rw [if_neg hp, if_neg (fun h => hp h.1)]
  rw [e1]
  rcases le_or_gt lo hi with hlh | hlh
  · have hhiY : (hi : ℝ) ≤ Y := by
      rcases le_or_gt 0 ((v a - N) / a) with h | h
      · exact le_trans (Nat.floor_le h) hvY
      · have hz : hi = 0 := Nat.floor_eq_zero.mpr (by linarith)
        rw [hz, Nat.cast_zero]
        exact hY
    have hstep := step3_progression Y hY m hm c hc hcm lo hi hlh hhiY
      (fun q => W (q : ℝ) * ω (nq q)) Ω hΩ
      (fun q h1 h2 => mul_nonneg (hW0 _) (by
        have hw := hwin q (Finset.mem_Ioc.mpr ⟨h1, h2⟩)
        rw [← hnqR q (Finset.mem_Ioc.mpr ⟨h1, h2⟩)] at hw
        exact hω0 _ hw.1 hw.2))
      (fun q h1 h2 => by
        have hw := hwin q (Finset.mem_Ioc.mpr ⟨h1, h2⟩)
        rw [← hnqR q (Finset.mem_Ioc.mpr ⟨h1, h2⟩)] at hw
        have h0 := hω0 _ hw.1 hw.2
        have hΩ' := hωΩ _ hw.1 hw.2
        calc W (q : ℝ) * ω (nq q) ≤ 1 * Ω := mul_le_mul (hW1 _) hΩ' h0 (by norm_num)
          _ = Ω := one_mul Ω)
      (fun q h1 h2 => by
        have hq1 : q ∈ Ioc lo hi := Finset.mem_Ioc.mpr ⟨h1, h2.le⟩
        have hq2 : q + 1 ∈ Ioc lo hi := Finset.mem_Ioc.mpr ⟨by omega, h2⟩
        have hw1 := hwin q hq1
        have hw2 := hwin (q + 1) hq2
        rw [← hnqR q hq1] at hw1
        rw [← hnqR (q + 1) hq2] at hw2
        have hle : nq q ≤ nq (q + 1) := by
          have h3 := hnqR q hq1
          have h4 := hnqR (q + 1) hq2
          have : ((nq q : ℕ) : ℝ) ≤ ((nq (q + 1) : ℕ) : ℝ) := by
            rw [h3, h4]; push_cast
            have : (0 : ℝ) ≤ a := by positivity
            nlinarith
          exact_mod_cast this
        have hωle := hωm _ _ hw1.1 hle hw2.2
        have h0 := hω0 _ hw1.1 hw1.2
        have hWle := hWm (q : ℝ) ((q + 1 : ℕ) : ℝ) (by push_cast; linarith)
        exact mul_le_mul hWle hωle h0 (hW0 _))
    convert hstep using 3
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, Finset.sum_empty, mul_zero, sub_zero,
      abs_zero]
    have h1 := PrimeBV.maxPrimeAPError_nonneg Y m
    have h2 := PrimeBV.maxPrimeAPError_nonneg Y 1
    have h3 : (0 : ℝ) ≤ (m.totient : ℝ) := Nat.cast_nonneg _
    positivity

end KcShiftP71.TypeI
