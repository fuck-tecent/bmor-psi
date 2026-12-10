import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Spec
import Conjectures.Goldbach.KcOmegaSatheTarget.Vaughan
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop118

/-! Proposition 11.8 at the target from its three sub-blocks and Vaughan's identity (KOM). -/

namespace KcSatheTarget

open Finset Filter

/-- `(log N)^A ≤ N^s` for large `N` -/
lemma ev_logpow (A s : ℝ) (hs : 0 < s) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Real.log (N:ℝ) ^ A ≤ (N:ℝ) ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop A hs).bound one_pos
  have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (h.and (eventually_ge_atTop (0:ℝ)))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp h'
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 N hN
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h2 s)] at h1
  exact le_trans (le_abs_self _) h1

/-- `N^(1-s) ≤ N (log N)^(-A)` once `(log N)^A ≤ N^s`, `N ≥ 3` -/
lemma rpow_one_sub_le (A s : ℝ) (N : ℕ) (hN : 3 ≤ N) (h : Real.log (N:ℝ) ^ A ≤ (N:ℝ) ^ s) :
    (N:ℝ) ^ (1 - s) ≤ (N:ℝ) * Real.log (N:ℝ) ^ (-A) := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one, Real.rpow_neg hNpos.le,
    Real.rpow_neg hL.le]
  apply mul_le_mul_of_nonneg_left _ hNpos.le
  exact inv_anti₀ (Real.rpow_pos_of_pos hL A) h

/-- `N^(λ/10) < η N` for large `N` -/
lemma ev_small_cut (lam η : ℝ) (hl0 : 0 < lam) (hl : lam ≤ 1/8) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N:ℝ) ^ (lam / 10) < η * (N:ℝ) := by
  have ht := (tendsto_rpow_neg_atTop (by linarith : (0:ℝ) < 1 - lam / 10)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev := ht.eventually (gt_mem_nhds hη)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  refine ⟨max N0 1, fun N hN => ?_⟩
  have h1 := hN0 N (le_trans (le_max_left _ _) hN)
  have hNpos : (0:ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hN))
  simp only [Function.comp] at h1
  have : (N:ℝ) ^ (lam / 10) = (N:ℝ) * (N:ℝ) ^ (-(1 - lam / 10)) := by
    rw [← Real.rpow_one_add' hNpos.le (by linarith)]
    · congr 1; ring
  rw [this, mul_comm η]
  exact mul_lt_mul_of_pos_left h1 hNpos

theorem prop118_of_blocks (hP : Blk118Prime) (h2 : Blk118TypeII) (h1 : Blk118TypeI) :
    Prop118Stmt := by
  intro η hη hη2 ζ hζ hζ1 lam hl hl8 AH hAH A hA
  obtain ⟨C1, hC1, N1, hP'⟩ := hP η hη hη2 ζ hζ hζ1 lam hl hl8
  obtain ⟨C2, hC2, N2, h2'⟩ := h2 η hη hη2 ζ hζ hζ1 lam hl hl8 AH hAH
  obtain ⟨C3, hC3, N3, h1'⟩ := h1 η hη hη2 ζ hζ hζ1 lam hl hl8 A hA
  set s : ℝ := min (1/4) (lam / 2) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (by linarith)
  obtain ⟨N4, hN4⟩ := ev_logpow A s hs0
  obtain ⟨N5, hN5⟩ := ev_small_cut lam η hl hl8 hη
  refine ⟨C1 + C2 + C3 + 1, by linarith, max (max (max N1 N2) (max N3 N4)) (max N5 3), ?_⟩
  intro N hN Aset hA' hH cs hcs hcs'
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hN)
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hN)
  have hN3 : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hN)
  have hN4' : N4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hN)
  have hN5' : N5 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN3' : 3 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1r : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  -- Vaughan's identity
  have hcut : (N:ℝ) ^ (lam / 10) ≤ (N:ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hN1r (by linarith : lam / 10 ≤ 1)
    simpa using this
  have hUle : ((Ucut lam N : ℕ) : ℝ) ≤ (N:ℝ) ^ (lam / 10) :=
    Nat.floor_le (Real.rpow_nonneg hNpos.le _)
  have hUN : Ucut lam N ≤ N := by exact_mod_cast le_trans hUle hcut
  have hcore : (∑ v ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) * Rzf (zcut ζ N) v *
        Fv lam η N Aset cs v) =
      T1 ζ lam η N Aset cs - T2 ζ lam η N Aset cs + T3 ζ lam η N Aset cs := by
    refine Vaughan.vaughan_core (zcut ζ N) N (Ucut lam N) (Ucut lam N) ((N:ℝ) ^ (lam / 10))
      (Rzf (zcut ζ N)) (fun n => rfl) hUle (Nat.lt_floor_add_one _) hUN hUN
      (Fv lam η N Aset cs) ?_
    intro v hv
    unfold Fv at hv
    split_ifs at hv with hc
    · refine ⟨lt_of_lt_of_le (hN5 N hN5') hc.1, le_trans hc.2 ?_⟩
      nlinarith
    · exact absurd rfl hv
  -- the three blocks
  have eP := hP' N hN1 Aset hA' cs hcs hcs'
  have e2 := h2' N hN2 Aset hA' hH cs hcs hcs'
  have e1 := h1' N hN3 Aset hA' cs hcs hcs'
  have hLA := hN4 N hN4'
  have k1 : (N:ℝ) ^ ((3:ℝ)/4) ≤ (N:ℝ) * Real.log (N:ℝ) ^ (-A) := by
    refine le_trans ?_ (rpow_one_sub_le A s N hN3' hLA)
    exact Real.rpow_le_rpow_of_exponent_le hN1r (by
      have : s ≤ 1/4 := min_le_left _ _
      linarith)
  have k2 : (N:ℝ) ^ (1 - lam / 2) ≤ (N:ℝ) * Real.log (N:ℝ) ^ (-A) := by
    refine le_trans ?_ (rpow_one_sub_le A s N hN3' hLA)
    exact Real.rpow_le_rpow_of_exponent_le hN1r (by
      have : s ≤ lam / 2 := min_le_right _ _
      linarith)
  have hLpos : 0 ≤ (N:ℝ) * Real.log (N:ℝ) ^ (1 - AH) := by positivity
  have hLpos' : 0 ≤ (N:ℝ) * Real.log (N:ℝ) ^ (-A) := by positivity
  -- combine in ℂ
  set S := (∑ v ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) * Rzf (zcut ζ N) v *
        Fv lam η N Aset cs v)
  have hdecomp : (((lhs118 lam η N Aset cs - rhs118 lam η N Aset cs : ℝ)) : ℂ) =
      -(S - ((lhs118 lam η N Aset cs : ℝ) : ℂ)) + T3 ζ lam η N Aset cs +
        (T1 ζ lam η N Aset cs - T2 ζ lam η N Aset cs - ((rhs118 lam η N Aset cs : ℝ) : ℂ)) := by
    rw [hcore]; push_cast; ring
  have habs : |lhs118 lam η N Aset cs - rhs118 lam η N Aset cs| =
      ‖(((lhs118 lam η N Aset cs - rhs118 lam η N Aset cs : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs, hdecomp]
  calc ‖-(S - ((lhs118 lam η N Aset cs : ℝ) : ℂ)) + T3 ζ lam η N Aset cs +
        (T1 ζ lam η N Aset cs - T2 ζ lam η N Aset cs - ((rhs118 lam η N Aset cs : ℝ) : ℂ))‖
      ≤ ‖S - ((lhs118 lam η N Aset cs : ℝ) : ℂ)‖ + ‖T3 ζ lam η N Aset cs‖ +
        ‖T1 ζ lam η N Aset cs - T2 ζ lam η N Aset cs - ((rhs118 lam η N Aset cs : ℝ) : ℂ)‖ := by
        refine le_trans (norm_add_le _ _) ?_
        gcongr
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_neg]
    _ ≤ C1 * (N:ℝ) ^ ((3:ℝ)/4) +
          (C2 * (N:ℝ) * Real.log (N:ℝ) ^ (1 - AH) + C2 * (N:ℝ) ^ (1 - lam / 2)) +
          C3 * (N:ℝ) * Real.log (N:ℝ) ^ (-A) := by gcongr
    _ ≤ (C1 + C2 + C3 + 1) * (N:ℝ) * Real.log (N:ℝ) ^ (1 - AH) +
          (C1 + C2 + C3 + 1) * (N:ℝ) * Real.log (N:ℝ) ^ (-A) := by
        have a1 := mul_le_mul_of_nonneg_left k1 hC1.le
        have a2 := mul_le_mul_of_nonneg_left k2 hC2.le
        nlinarith [mul_nonneg hC3.le hLpos', mul_nonneg hC1.le hLpos', mul_nonneg hC2.le hLpos',
          mul_nonneg hC1.le hLpos, mul_nonneg hC3.le hLpos, hLpos, hLpos']

end KcSatheTarget
