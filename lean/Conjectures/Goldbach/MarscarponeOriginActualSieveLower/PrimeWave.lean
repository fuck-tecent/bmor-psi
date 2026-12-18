import Conjectures.Goldbach.AlpogeWangShortSidePrimeTwistGrh
import Conjectures.Goldbach.AlpogeWangShortSideProductSeparator
import Main
import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.Projection
namespace OriginSieve
open Finset Filter
noncomputable section

def tiny (N : ℕ) := (N : ℝ)^(1/100000:ℝ)

lemma tiny_large : Tendsto tiny atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100000)).comp tendsto_natCast_atTop_atTop

lemma tiny_one {N : ℕ} (hn : 2 ≤ N) : 1 ≤ tiny N :=
  Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)

lemma prime_wave :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), q ≤ N → χ ≠ 1 →
      ∀ s : ℝ, |s| ≤ (N:ℝ)^3 → ∀ l u j, u ≤ N →
      ‖∑ p ∈ band l u j, wave s p * χ (p : ZMod q)‖ ≤ tiny N*r j := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.AlpogeWangShortSidePrimeTwistGrh
    LFunction_eq_zero_re (1/200000) (by norm_num)
  have hg := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/200000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hg.eventually_ge_atTop C,eventually_ge_atTop 2] with N hc hn
  intro q _ χ hq hχ s hs l u j hu
  have ht := tiny_one hn
  have htr : 0 ≤ tiny N := by linarith
  by_cases he : (band l u j).Nonempty
  · obtain ⟨p,hp⟩ := he
    have hj := (dyadic_range hp).1.trans ((mem_band.mp hp).2.1.trans hu)
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hU : min u (2^(j+1)-1) ≤ 2*2^j := by rw [pow_succ]; omega
    have hy : (1:ℝ) ≤ ↑(2^j : ℕ) := by exact_mod_cast (show 1 ≤ (2:ℕ)^j by change 0 < _; positivity)
    have hy' : (↑(2^j : ℕ):ℝ) ≤ N := by exact_mod_cast hj
    have hts : |-s| ≤ 2*(N:ℝ)^4 := by
      rw [abs_neg]
      have h34 := pow_le_pow_right₀ hN (by decide : 3 ≤ 4)
      linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) N) 4]
    have hi := h N q 1 (max l (2^j)) (min u (2^(j+1)-1)) (↑(2^j : ℕ)) (-s) χ
      hn le_rfl (by omega) hq hχ (by linarith) (by linarith)
      (Nat.cast_le.mpr (le_max_right _ _)) (by exact_mod_cast hU) hts
    have hx : C * (N:ℝ)^(1/200000:ℝ) ≤ tiny N := by
      change C ≤ (N:ℝ)^(1/200000:ℝ) at hc
      refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (N:ℝ)^(1/200000:ℝ))).trans_eq ?_
      rw [← Real.rpow_add (by linarith : (0:ℝ) < N)]
      norm_num [tiny]
    have hh : ‖∑ p ∈ band l u j, wave s p * χ (p : ZMod q)‖ ≤
        C * r j * (N:ℝ)^(1/200000:ℝ) := by
      have heq : (fun p : ℕ => p.Prime ∧ p.Coprime 1) = Nat.Prime := by funext p; simp
      simpa [wave,band,r,heq,mul_comm] using hi
    exact hh.trans (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hx (rpos _))
  · rw [not_nonempty_iff_eq_empty.mp he,sum_empty,norm_zero]
    exact mul_nonneg htr (rpos _)
end
end OriginSieve
