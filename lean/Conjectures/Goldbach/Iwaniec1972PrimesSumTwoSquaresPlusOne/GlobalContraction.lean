import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Interior
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.SplitEstimate

open Finset Real
namespace IwaniecShift

/-- A unit gap between log n and L controls the singular endpoint of the
unrestricted prime transition. The prime threshold is independent of L. -/
theorem global_contraction : ∃ M : ℝ, ∀ (upper : Bool) (m n : ℕ) (L : ℝ),
    2 ≤ m → m ≤ n → M ≤ Real.log m → Real.log n + 1 ≤ L →
    (upper = false → 2*Real.log n ≤ L) →
    let W (t : ℝ) := profile upper (sieveCoordinate L t) / Real.sqrt (L-Real.log t)
    (∑ p ∈ Finset.Ioc m n, primeDensity p*W p) ≤
      (39/40:ℝ)/((1+(sieveCoordinate L n)^2)*Real.sqrt L) := by
  obtain ⟨B,hB⟩ := interior_contraction
  obtain ⟨C,hC,hQ⟩ := discrete_kernel_split
  refine ⟨max B (max 4 (max (320*C) ((640*C)^2))),?_⟩
  intro upper m n L hm hmn hM hgap hfalse
  rcases max_le_iff.mp hM with ⟨hB',hM'⟩
  by_cases hi : 2*log n ≤ L
  · exact hB upper m n L hm hmn hB' hi
  cases upper with
  | false => exact False.elim (hi (hfalse rfl))
  | true =>
    rcases max_le_iff.mp hM' with ⟨hm4,hM''⟩
    rcases max_le_iff.mp hM'' with ⟨h320,h640⟩
    have hml : 0 < log m := by linarith
    have hmn' : log m ≤ log n := log_le_log (by positivity) (by exact_mod_cast hmn)
    have hnl := hml.trans_le hmn'
    have hL : 0 < L := by linarith
    have hs := Real.sqrt_pos.mpr hL
    have hsr := Real.sq_sqrt hL.le
    have h640' : 640*C ≤ sqrt L := by nlinarith
    let k := max m ⌊exp (L/2)⌋₊
    have hmk : m ≤ k := le_max_left .. 
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hkn : k ≤ n := max_le hmn (Nat.floor_le_of_le (by
      rw [← Real.log_le_log_iff (Real.exp_pos _) hn0,Real.log_exp]; linarith))
    have hx : 2 ≤ exp (L/4) := by linarith [Real.add_one_le_exp (L/4)]
    have hfloor := Nat.lt_floor_add_one (exp (L/2))
    have hex : exp (L/2) = (exp (L/4))^2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hlogk : L/4 ≤ log k := by
      rw [← Real.exp_le_exp,Real.exp_log (by exact_mod_cast (show 0 < k by omega))]
      have hf : exp (L/4) ≤ (⌊exp (L/2)⌋₊:ℝ) := by nth_rw 1 [hex] at hfloor; nlinarith [mul_nonneg (sub_nonneg.mpr hx) (Real.exp_pos (L/4)).le]
      exact hf.trans (by exact_mod_cast (le_max_right m ⌊exp (L/2)⌋₊))
    have hklog : 0 < log k := by linarith
    have hkerr : C/log k ≤ (1/160)/sqrt L := by
      apply (div_le_div_iff₀ hklog hs).mpr
      nlinarith only [mul_le_mul_of_nonneg_right h640' hs.le,hlogk,hsr]
    let W (t : ℝ) := profile true (sieveCoordinate L t)/sqrt (L-log t)
    have hp (v : ℝ) : profile true v ≤ 1 := by
      change 1/max 2 (v^2) ≤ _
      exact (div_le_one (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left ..))).mpr
        ((by norm_num : (1:ℝ)≤2).trans (le_max_left ..))
    have hW {t : ℝ} (h : 1 ≤ L-log t) : W t ≤ 1 := by
      have hs' : 1 ≤ sqrt (L-log t) := Real.le_sqrt_of_sq_le (by linarith)
      exact (div_le_one (by linarith)).mpr ((hp _).trans hs')
    have hnW : W n ≤ 1 := hW (by linarith)
    have err₂ : C/log k*W n ≤ (1/160)/sqrt L :=
      (mul_le_mul_of_nonneg_left hnW (div_nonneg hC.le hklog.le)).trans (by simpa using hkerr)
    have err₁ : C/log m*W k ≤ (1/160)/sqrt L := by
      by_cases he : k = m
      · rw [← he]
        apply (mul_le_mul_of_nonneg_left (hW (t:=k) (by
          have h := log_le_log (by positivity : 0 < (k:ℝ)) (by exact_mod_cast hkn : (k:ℝ)≤n)
          linarith)) (div_nonneg hC.le hklog.le)).trans
        simpa using hkerr
      · have hk : k = ⌊exp (L/2)⌋₊ := max_eq_right (by dsimp [k] at he; omega)
        have hk' : (k:ℝ) ≤ exp (L/2) := by rw [hk]; exact Nat.floor_le (Real.exp_pos _).le
        have hk2 := log_le_log (by positivity : 0 < (k:ℝ)) hk'
        rw [Real.log_exp] at hk2
        have hroot := sqrt_pos.mpr (by linarith : 0 < L-log k)
        have hcomp : sqrt L ≤ 2*sqrt (L-log k) := by
          have h := Real.sqrt_le_sqrt (by linarith : L ≤ 4*(L-log k))
          rwa [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show sqrt (4:ℝ)=2 by norm_num] at h
        have hweight : W k ≤ 2/sqrt L := by
          apply (div_le_div_iff₀ hroot hs).mpr
          exact (mul_le_mul_of_nonneg_right (hp _) hs.le).trans (by simpa using hcomp)
        have herr : C/log m ≤ 1/320 := (div_le_iff₀ hml).mpr (by linarith)
        calc
          _ ≤ C/log m * (2/sqrt L) := mul_le_mul_of_nonneg_left hweight (by positivity)
          _ ≤ (1/320)*(2/sqrt L) := mul_le_mul_of_nonneg_right herr (by positivity)
          _ = _ := by ring
    let u := sieveCoordinate L n
    have hu : u^2 = L/log n - 1 := Real.sq_sqrt (sub_nonneg.mpr ((one_le_div hnl).mpr (by linarith)))
    have hu' : 1+u^2 ≤ 2 := by rw [hu]; have := (div_le_iff₀ hnl).mpr (le_of_not_ge hi); linarith
    have hest := hQ true m k n L hm hmk hkn (by linarith) (by simp)
    change _ ≤ (19/20:ℝ)/((1+u^2)*sqrt L) + C/log m * W k + C/log k * W n at hest
    change _ ≤ (39/40:ℝ)/((1+u^2)*sqrt L)
    have hr : (1/80:ℝ)/sqrt L ≤ (1/40:ℝ)/((1+u^2)*sqrt L) := by
      apply (div_le_div_iff₀ hs (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hu' hs.le]
    calc
      _ ≤ (19/20:ℝ)/((1+u^2)*sqrt L) + _ + _ := hest
      _ ≤ (19/20:ℝ)/((1+u^2)*sqrt L) + (1/80)/sqrt L := by
        rw [show (1/80:ℝ)/sqrt L = (1/160)/sqrt L + (1/160)/sqrt L by ring]
        linarith only [err₁,err₂]
      _ ≤ _ := (add_le_add (le_refl _) hr).trans_eq (by ring)

end IwaniecShift
