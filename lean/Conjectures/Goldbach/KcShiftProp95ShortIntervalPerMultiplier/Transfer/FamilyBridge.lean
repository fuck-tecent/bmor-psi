import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.Concrete
namespace KcShift95.Transfer
open scoped BigOperators
open Classical Finset Filter
noncomputable section

lemma mark_legacy (H : ℕ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (B θ : ℝ)
    (hN : N ≠ 0) (hH : 4 ≤ H) (hL20 : Real.exp 20 ≤ Real.log (H:ℝ)) (hB : 2 ≤ B) (hθ : θ < 1/2)
    (hFam : KcThm26.Family H k lam B θ)
    (hpow2 : ∀ p : ℕ, p.Prime → 2 < p → ¬ p ∣ H)
    (hn : (N.natAbs:ℝ) < Real.log (H:ℝ)) :
    (∀ i : Fin k, KcThm26.markSet H k lam i = KcShiftTII.markSet (H:ℝ) N k lam i) ∧
    (∀ i : Fin k, ∀ p ∈ KcThm26.markSet H k lam i, ¬ (p:ℤ) ∣ N) ∧
    (∀ i : Fin k, 0 ≤ lam ((i : ℕ)+1)) ∧
    (∀ i : Fin k, lam ((i : ℕ)+1) ≤ Real.log (H:ℝ)^θ) := by
  have hB0 : 0 < B := by linarith
  have hH3 : 3 ≤ H := by omega
  obtain ⟨h40,hcap,_⟩ := KcThm26.MinRed.family_large hFam hB hθ hL20
  have hL1 : 1 < Real.log (H:ℝ) := by have := Real.add_one_le_exp (20:ℝ); linarith
  have hL0 := zero_lt_one.trans hL1
  have hloglog : 0 ≤ Real.log (Real.log (H:ℝ)) := Real.log_nonneg hL1.le
  have hlow : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ)+1) :=
    fun i => KcThm26.MinRed.lam_one_le hFam hB0 hH3 _ (by omega) (by omega)
  have hhi : ∀ i : Fin k, lam ((i : ℕ)+1) ≤ lam k :=
    fun i => KcThm26.MinRed.lam_mono hFam hB0 hH3 _ _ (by omega) (by omega) le_rfl
  have hln : (N.natAbs:ℝ) < Real.exp (lam 1) := by
    refine hn.trans_le ?_
    rw [← Real.exp_log hL0]
    apply Real.exp_le_exp.mpr
    have h := hFam.1
    nlinarith
  refine ⟨?_,?_,fun i => by linarith [hlow i],fun i => (hhi i).trans hFam.2.1⟩
  · refine concrete_marks H N k lam (by omega) ?_ ?_
    · intro i
      have hH0 : (0:ℝ) < H := by exact_mod_cast (by omega : 0 < H)
      rw [← Real.exp_log hH0]
      exact Real.exp_le_exp.mpr (by linarith [hhi i])
    · intro i p hp hlo
      apply hpow2 p hp
      have he := Real.add_one_le_exp (lam ((i:ℕ)+1))
      have hp2 : (2:ℝ) < p := by linarith [hlow i]
      exact_mod_cast hp2
  · intro i p hp hpN
    have hpd : p ∣ N.natAbs := Int.natCast_dvd.mp hpN
    have hpN' : (p:ℝ) ≤ N.natAbs := by
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hN) hpd
    have hpe := (mem_filter.mp hp).2.2.2.1
    have he := Real.exp_le_exp.mpr (hlow i)
    linarith

lemma sum_mark_bound (k : ℕ) (lam : ℕ → ℝ) (L θ ι : ℝ) (hL : 1 ≤ L) (hi : 0 ≤ ι)
    (hHi : ∀ i : Fin k, lam ((i : ℕ)+1) ≤ L^θ) (h13 : 13*(k:ℝ)*L^(θ+ι) ≤ L) :
    (∑ i : Fin k, 2*lam ((i:ℕ)+1)) ≤ L := by
  have hθle := Real.rpow_le_rpow_of_exponent_le hL (show θ ≤ θ+ι by linarith)
  calc (∑ i : Fin k, 2*lam ((i:ℕ)+1)) ≤ ∑ _i : Fin k, 2*L^θ :=
        sum_le_sum fun i _ => by linarith [hHi i]
    _ = 2*(k:ℝ)*L^θ := by simp; ring
    _ ≤ 13*(k:ℝ)*L^(θ+ι) := by
        have hkk := mul_le_mul_of_nonneg_left hθle (Nat.cast_nonneg (α := ℝ) k)
        have hnn : 0 ≤ (k:ℝ)*L^(θ+ι) := by positivity
        linarith
    _ ≤ L := h13

end
end KcShift95.Transfer
