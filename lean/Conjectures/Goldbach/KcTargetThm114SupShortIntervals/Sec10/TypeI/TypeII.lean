import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.TypeIIa
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.TypeIId
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.TypeIIs

/-! Block (c) (owner TypeIAsm): derivation of `TypeIICellsStmt (1 / 10) (1 / 10)` from
`KcSec10.Lem1019Stmt`, via the dyadic decomposition (`TypeIIb`-`TypeIId`), the coprime error
(`TypeIIa`), and `sigmaStar_cPr` (`TypeIIs`). -/

namespace KcSec10.TypeI

open Finset Filter
open Classical

/-- Enlarge each `J a` (for `a ∈ S`) to a closed cell `T a ⊂ [Pm, Pp]` of exact length `l`,
and set `T a = (Pm, Pm + l)` outside `S`. -/
noncomputable def mkCells (S : Finset ℕ) (Pm Pp l : ℝ) (J : ℕ → ℝ × ℝ) (a : ℕ) : ℝ × ℝ :=
  if a ∈ S then
    if (J a).1 + l ≤ Pp then ((J a).1, (J a).1 + l) else (Pp - l, Pp)
  else (Pm, Pm + l)

theorem mkCells_props {S : Finset ℕ} {Pm Pp l : ℝ} {J : ℕ → ℝ × ℝ}
    (hl : 0 < l) (hlT : l ≤ Pp - Pm) (hJ : KcThm114.CellChoice S Pm Pp l J) (a : ℕ) :
    Pm ≤ (mkCells S Pm Pp l J a).1 ∧
    (mkCells S Pm Pp l J a).2 ≤ Pp ∧
    (mkCells S Pm Pp l J a).2 - (mkCells S Pm Pp l J a).1 = l ∧
    (mkCells S Pm Pp l J a).1 < (mkCells S Pm Pp l J a).2 ∧
    (mkCells S Pm Pp l J a).1 ≤ (Ihat S J (mkCells S Pm Pp l J) a).1 ∧
    (Ihat S J (mkCells S Pm Pp l J) a).2 ≤ (mkCells S Pm Pp l J a).2 := by
  by_cases ha : a ∈ S
  · obtain ⟨h1, h2, h3, h4⟩ := hJ a ha
    simp only [mkCells, Ihat, ha, ↓reduceIte]
    split_ifs with hfit
    · exact ⟨h1, hfit, by ring, by linarith, le_rfl, by linarith⟩
    · push Not at hfit
      exact ⟨by linarith, le_rfl, by ring, by linarith, by linarith, h3⟩
  · simp only [mkCells, Ihat, ha, ↓reduceIte]
    exact ⟨le_rfl, by linarith, by ring, by linarith, by linarith, by linarith⟩

/-- Upper bound for `Vmass` under the standard family. -/
theorem vmass_std_le {N k : ℕ} {B : ℝ} (hB : 0 ≤ B) (hL : 1 ≤ Real.log (N : ℝ)) :
    0 ≤ KcThm26.Vmass N k (KcThm114.stdLam N B) ∧
    KcThm26.Vmass N k (KcThm114.stdLam N B) ≤
      (1 + 2 * ((7 : ℝ) ^ k * B * Real.log (Real.log (N : ℝ)))) ^ k := by
  have hLg : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hL
  unfold KcThm26.Vmass
  refine ⟨prod_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity, ?_⟩
  calc ∏ i : Fin k, ∑ ℓ ∈ KcThm26.markSet N k (KcThm114.stdLam N B) i, (1 : ℝ) / (ℓ : ℝ)
      ≤ ∏ _i : Fin k, (1 + 2 * ((7 : ℝ) ^ k * B * Real.log (Real.log (N : ℝ)))) := by
        refine prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) fun i _ => ?_
        refine (sum_inv_markSet_le i (stdLam_nonneg hB hLg i)).trans ?_
        have := stdLam_le (N := N) hB hLg i
        linarith
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

/-- If `Vmass = 0` then `Aset` is empty. -/
theorem aset_empty_of_vmass_zero {N k : ℕ} {lam : ℕ → ℝ} (hV : KcThm26.Vmass N k lam = 0) :
    KcThm114.Aset N k lam = ∅ := by
  unfold KcThm26.Vmass at hV
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hV
  have hmi : KcThm26.markSet N k lam i = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ℓ hℓ
    have hpos : (0 : ℝ) < (1 : ℝ) / (ℓ : ℝ) := by
      have h1 : 1 ≤ ℓ := (mem_Icc.mp (mem_filter.mp hℓ).1).1
      positivity
    have hge : (1 : ℝ) / (ℓ : ℝ) ≤ ∑ x ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (x : ℝ) :=
      Finset.single_le_sum (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) (fun x _ => by positivity) hℓ
    linarith
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have hone := (mem_filter.mp ha).2.2.2 i
  rw [hmi] at hone
  simp at hone

/-- Every `a ∈ Aset` is coprime to `N`. -/
theorem coprime_of_mem_aset {N k : ℕ} {lam : ℕ → ℝ}
    (hsep : ∀ i j : Fin k, i < j → 2 * lam ((i : ℕ) + 1) ≤ lam ((j : ℕ) + 1))
    {a : ℕ} (ha : a ∈ KcThm114.Aset N k lam) : Nat.Coprime a N := by
  obtain ⟨g, hg, rfl⟩ := aset_struct hsep ha
  refine Nat.Coprime.prod_left fun i _ => ?_
  have h1 := mem_filter.mp (hg i)
  exact (h1.2.1.coprime_iff_not_dvd).mpr h1.2.2.1

/-- The cell-density condition of Lemma 10.19 holds with `d₁ = 2γ + 1`. -/
theorem lem1019_d1_cond {N : ℕ} {Pm Pp l γ M : ℝ} (hL : 0 < Real.log (N : ℝ))
    (hPm : 0 ≤ Pm) (hPp : Pp ≤ (N : ℝ)) (hl : 0 < l) (hlT : l ≤ Pp - Pm)
    (hw : KcThm114.wTl N Pm Pp l ≤ l * Real.log (N : ℝ) ^ (γ + 1 / 2))
    (hM0 : 0 < M) (hMP : M < Pp) :
    Real.log (N : ℝ) ^ (-(2 * (2 * γ + 1))) * ((N : ℝ) - Pm) ≤ min 1 (l / M) * l := by
  set L := Real.log (N : ℝ)
  have hNP : 0 ≤ (N : ℝ) - Pm := by linarith
  have hPp0 : 0 ≤ Pp := by linarith
  have hX0 : 0 ≤ Pp * ((N : ℝ) - Pm) := mul_nonneg hPp0 hNP
  have hw0 : 0 ≤ KcThm114.wTl N Pm Pp l := by unfold KcThm114.wTl; positivity
  have hw4 : KcThm114.wTl N Pm Pp l ^ 4 = l ^ 2 * (Pp * ((N : ℝ) - Pm)) := by
    unfold KcThm114.wTl
    rw [mul_pow]
    congr 1
    · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hl.le]
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]; norm_num
  have hL4 : L ^ (4 * γ + 2) = (L ^ (γ + 1 / 2)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; congr 1; push_cast; ring
  have hPpN : Pp * ((N : ℝ) - Pm) ≤ l ^ 2 * L ^ (4 * γ + 2) := by
    have h1 : KcThm114.wTl N Pm Pp l ^ 4 ≤ (l * L ^ (γ + 1 / 2)) ^ 4 :=
      pow_le_pow_left₀ hw0 hw 4
    rw [hw4, mul_pow, ← hL4] at h1
    have h2 : l ^ 2 * (Pp * ((N : ℝ) - Pm)) ≤ l ^ 2 * (l ^ 2 * L ^ (4 * γ + 2)) := by
      calc l ^ 2 * (Pp * ((N : ℝ) - Pm)) ≤ l ^ 4 * L ^ (4 * γ + 2) := h1
        _ = l ^ 2 * (l ^ 2 * L ^ (4 * γ + 2)) := by ring
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hneg : L ^ (-(2 * (2 * γ + 1))) = (L ^ (4 * γ + 2))⁻¹ := by
    rw [show -(2 * (2 * γ + 1)) = -(4 * γ + 2) by ring, Real.rpow_neg hL.le]
  rw [hneg, inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hL _)]
  rcases le_total 1 (l / M) with hmin | hmin
  · rw [min_eq_left hmin, one_mul]
    have hlPp : l ≤ Pp := by linarith
    have : l * ((N : ℝ) - Pm) ≤ l * (l * L ^ (4 * γ + 2)) := by
      calc l * ((N : ℝ) - Pm) ≤ Pp * ((N : ℝ) - Pm) :=
            mul_le_mul_of_nonneg_right hlPp hNP
        _ ≤ l ^ 2 * L ^ (4 * γ + 2) := hPpN
        _ = l * (l * L ^ (4 * γ + 2)) := by ring
    exact le_of_mul_le_mul_left this hl
  · rw [min_eq_right hmin]
    have : M * ((N : ℝ) - Pm) ≤ M * (l / M * l * L ^ (4 * γ + 2)) := by
      calc M * ((N : ℝ) - Pm) ≤ Pp * ((N : ℝ) - Pm) :=
            mul_le_mul_of_nonneg_right hMP.le hNP
        _ ≤ l ^ 2 * L ^ (4 * γ + 2) := hPpN
        _ = M * (l / M * l * L ^ (4 * γ + 2)) := by field_simp
    exact le_of_mul_le_mul_left this hM0

/-- Bounding `Nat.log 2 n` by `2 * Real.log n`. -/
theorem natLog2_le_two_log (n : ℕ) (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have h := Real.natLog_le_logb n 2
  rw [Real.logb] at h
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have h3 : Real.log (n : ℝ) / Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h4 : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log ((n : ℕ) : ℝ) / Real.log ((2 : ℕ) : ℝ) := h
  push_cast at h4
  linarith

/-- `cPr N` has norm at most `1`. -/
theorem cPr_norm_le_one (N q : ℕ) : ‖cPr N q‖ ≤ 1 := by
  unfold cPr
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_of_nonneg]
    · have hN2 : 2 ≤ N := h.1.two_le.trans h.2
      have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      rw [div_le_one hL]
      exact Real.log_le_log (by exact_mod_cast h.1.pos) (by exact_mod_cast h.2)
    · exact div_nonneg (Real.log_natCast_nonneg q) (Real.log_natCast_nonneg N)
  · simp

/-- `betaJ` has norm at most `1` (hence at most `L^C` for `L ≥ 1`, `C ≥ 0`). -/
theorem betaJ_norm_le_one (N : ℕ) (z V₀ : ℝ) (y₁ y₂ r : ℕ) (hy₂ : y₂ ≤ 2 * N)
    (hL : 2 ≤ Real.log (N : ℝ)) :
    ‖betaJ N z V₀ y₁ y₂ r‖ ≤ 2 := by
  unfold betaJ
  split_ifs with h
  · have hL0 : 0 < Real.log (N : ℝ) := by linarith
    have hr1 : 1 ≤ r := by omega
    have hr2N : (r : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (h.2.1.trans hy₂)
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL0.le, div_le_iff₀ hL0]
    have h1 : ‖cV V₀ r‖ ≤ Real.log (r : ℝ) := cV_norm_le V₀ r
    have h2 : ‖Rz z r‖ ≤ 1 := rz_norm_le z r
    have h3 : Real.log (r : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hr1) hr2N
    have h4 : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num) (by
        have : 1 < (N : ℝ) := by
          by_contra hc; push Not at hc
          have := Real.log_nonpos (Nat.cast_nonneg N) hc; linarith
        linarith)
    have h5 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h6 : 0 ≤ ‖cV V₀ r‖ := norm_nonneg _
    have h7 : ‖cV V₀ r‖ * ‖Rz z r‖ ≤ Real.log (r : ℝ) := by nlinarith
    linarith
  · simp

/-- `betaJ` vanishes outside rough integers. -/
theorem betaJ_rough (N : ℕ) (ζ V₀ : ℝ) (y₁ y₂ n : ℕ)
    (hnot : ¬ KcThm114.Rough N ζ n) :
    betaJ N (Real.exp (Real.log (N : ℝ) ^ ζ)) V₀ y₁ y₂ n = 0 := by
  unfold betaJ
  split_ifs with h
  · have hn1 : 1 ≤ n := by omega
    have hrz : Rz (Real.exp (Real.log (N : ℝ) ^ ζ)) n = 0 := by
      unfold Rz
      rw [ite_eq_right_iff]
      intro hp
      exact absurd ((rough_iff_rz N ζ hn1).mpr hp) hnot
    simp [hrz]
  · rfl

theorem log_four_facts (N : ℕ) (h100 : (100 : ℝ) ≤ N) :
    4 ≤ Real.log (N : ℝ) ∧ 1 ≤ Real.log (Real.log (N : ℝ)) := by
  have he4 : Real.exp 4 ≤ 100 := by
    have h := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 ^ 4 ≤ (2.72 : ℝ) ^ 4 := pow_le_pow_left₀ h0.le (by linarith) 4
    rw [h1]; norm_num at h2; linarith
  have hL4 : 4 ≤ Real.log (N : ℝ) :=
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 4) (he4.trans h100)
  refine ⟨hL4, ?_⟩
  have : Real.exp 1 ≤ Real.log (N : ℝ) := by have := Real.exp_one_lt_d9; linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.log (N : ℝ)) := Real.log_le_log (Real.exp_pos 1) this

theorem aux_div_cancel (N P : ℝ) (hP : 0 < P) : 4 * P * (N * P⁻¹ / 4) = N := by
  field_simp

set_option maxHeartbeats 4000000 in
/-- Main theorem: `TypeIICellsStmt (1 / 10) (1 / 10)` from `Lem1019Stmt`. -/
theorem typeIICells_of_lem1019 (h1019 : KcSec10.Lem1019Stmt) :
    TypeIICellsStmt (1 / 10) (1 / 10) := by
  intro hyp γ hγ k hk
  set Δ : ℝ := (k : ℝ) - (7 + 4 * γ) with hΔdef
  have hΔ : 0 < Δ := by linarith
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  set ε : ℝ := min (1 / 10) (Δ / (20 + 4 * (k : ℝ))) with hεdef
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hΔ (by positivity))
  have hε10 : ε ≤ 1 / 10 := min_le_left _ _
  have hεΔ : (20 + 4 * (k : ℝ)) * ε ≤ Δ := by
    have h1 : ε ≤ Δ / (20 + 4 * (k : ℝ)) := min_le_right _ _
    have h2 : (0 : ℝ) < 20 + 4 * (k : ℝ) := by positivity
    exact (le_div_iff₀' h2).mp h1
  set θ₂ : ℝ := ε
  set ζ : ℝ := 1 - ε
  set ϱ : ℝ := 1 - 2 * ε
  set ι : ℝ := 1 - 4 * ε
  set δ : ℝ := (1 : ℝ) / 11
  set C : ℝ := ε
  set E : ℝ := 2 * γ + 5 + ε
  set d₁ : ℝ := 2 * γ + 1
  set F : ℝ := E + 4 * C - ζ - ζ with hFdef
  have hFval : F = 2 * γ + 3 + 7 * ε := by simp only [F, E, C, ζ]; ring
  have hFpos : 0 < F := by linarith
  have h2F : 2 * F + ϱ < ι * (k : ℝ) := by
    have h1 : 2 * F + ϱ = 7 + 4 * γ + 12 * ε := by rw [hFval]; simp only [ϱ]; ring
    have h2 : ι * (k : ℝ) = (k : ℝ) - 4 * (k : ℝ) * ε := by simp only [ι]; ring
    nlinarith
  have hFd : F + d₁ + ϱ < ι * (k : ℝ) := by
    have h1 : F + d₁ + ϱ = 5 + 4 * γ + 5 * ε := by rw [hFval]; simp only [d₁, ϱ]; ring
    have h2 : 2 * F + ϱ = 7 + 4 * γ + 12 * ε := by rw [hFval]; simp only [ϱ]; ring
    linarith
  obtain ⟨A₀, B₁, hA₀, hA₀low, hB₁2, h1019'⟩ :=
    h1019 hyp θ₂ ζ ι ϱ hε0 (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
      δ C E d₁ (by norm_num) (by norm_num) hε0 (by linarith) (by linarith)
      true hFpos k h2F hFd
  have hA₀low' : F + d₁ + 3 ≤ A₀ := by rw [if_pos rfl] at hA₀low; exact hA₀low
  clear hA₀low
  refine ⟨ζ, by linarith, by linarith, B₁, hB₁2, fun B hB => ?_⟩
  have hB0 : 0 ≤ B := by linarith
  set γ₀ : ℝ := 4 * γ + 3 with hγ₀def
  have hγ₀1 : 1 ≤ γ₀ := by linarith
  have hγ₀A : γ₀ ≤ 3 * A₀ - 1 := by
    have : 4 * γ + 7 ≤ A₀ := by
      have : F + d₁ + 3 = 4 * γ + 7 + 7 * ε := by rw [hFval]; simp only [d₁]; ring
      linarith
    linarith
  set Z : ℝ := 4 * (C + 4 * γ + 12) with hZdef
  obtain ⟨C₁, hC₁, N₁, hBil⟩ := h1019' γ₀ hγ₀1 hγ₀A B hB Z (by positivity)
  obtain ⟨Csc, hCsc, Nsc, hSig⟩ := sigmaStar_cPr
  -- constants for eventual bounds
  set cA : ℝ := 2 * (k : ℝ) * (7 : ℝ) ^ k * B with hcAdef
  set Kvm : ℝ := (1 + 2 * (7 : ℝ) ^ k * B) ^ k with hKvmdef
  set Km : ℝ := 2 * γ₀ + 6 with hKmdef
  set Kns : ℝ := 2 * cA + 1 with hKnsdef
  set Kmain : ℝ := C₁ * Real.sqrt Csc * (Kvm * 3 * Km * Kns) with hKmaindef
  set Kerr : ℝ := C₁ * (Kvm * 3 * Km) with hKerrdef
  have hKvm0 : 0 < Kvm := by positivity
  have hKm0 : 0 < Km := by positivity
  have hKns0 : 0 < Kns := by positivity
  have hKmain0 : 0 < Kmain := by positivity
  have hKerr0 : 0 < Kerr := by positivity
  -- eventual conditions on N
  have ev : ∀ᶠ N : ℕ in atTop,
      (N₁ ≤ N ∧ Nsc ≤ N ∧ 100 ≤ N) ∧
      ((7 : ℝ) ^ ((k : ℝ) - 1) * B * Real.log (Real.log (N : ℝ)) ^ (1 : ℝ) ≤
        Real.log (N : ℝ) ^ θ₂) ∧
      (2 ≤ Real.log (N : ℝ) ^ C) ∧
      (2 * Real.log (N : ℝ) ^ (4 * (γ + 1 / 2)) ≤ (N : ℝ) ^ ((1 : ℝ) / 4)) ∧
      ((N : ℝ) ^ δ + 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 10)) ∧
      (4 * Real.log (N : ℝ) ^ (2 * cA + 2 + (4 * γ + 3 / 2)) ≤ (N : ℝ) ^ ((1 : ℝ) / 2)) ∧
      (2 * Real.log (N : ℝ) ^ (cA + γ₀) ≤ (N : ℝ) ^ ((1 : ℝ) / 2)) ∧
      (Kmain * Real.log (Real.log (N : ℝ)) ^ ((k + 3 : ℕ) : ℝ) ≤
        Real.log (N : ℝ) ^ (ε / 2)) ∧
      (2 * Kerr * Real.log (Real.log (N : ℝ)) ^ ((k + 1 : ℕ) : ℝ) ≤
        Real.log (N : ℝ) ^ ((1 : ℝ) / 2)) := by
    have q1 := ev_nat_loglog ((7 : ℝ) ^ ((k : ℝ) - 1) * B) 1 θ₂ hε0
    have q2 := ((tendsto_rpow_atTop hε0).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop (2 : ℝ)
    have q3 := ev_nat 2 (4 * (γ + 1 / 2)) ((1 : ℝ) / 4) (by norm_num)
    have q4 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ δ + 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := by
      have hdiff : (0 : ℝ) < (1 : ℝ) / 10 - δ := by simp only [δ]; norm_num
      have h := ((tendsto_rpow_atTop hdiff).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 : ℝ)
      filter_upwards [h, eventually_ge_atTop 2] with N hN hN2
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1 (by positivity)
      have hmul : (N : ℝ) ^ δ * (N : ℝ) ^ ((1 : ℝ) / 10 - δ) = (N : ℝ) ^ ((1 : ℝ) / 10) := by
        rw [← Real.rpow_add hNpos]; ring_nf
      have hN' : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10 - δ) := hN
      nlinarith [mul_le_mul_of_nonneg_left hN' (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ δ)]
    have q5 := ev_nat 4 (2 * cA + 2 + (4 * γ + 3 / 2)) ((1 : ℝ) / 2) (by norm_num)
    have q6 := ev_nat 2 (cA + γ₀) ((1 : ℝ) / 2) (by norm_num)
    have q7 := ev_nat_loglog Kmain (k + 3 : ℕ) (ε / 2) (by positivity)
    have q8 := ev_nat_loglog (2 * Kerr) (k + 1 : ℕ) ((1 : ℝ) / 2) (by norm_num)
    filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop Nsc, eventually_ge_atTop 100,
      q1, q2, q3, q4, q5, q6, q7, q8] with N h1 h2 h3 r1 r2 r3 r4 r5 r6 r7 r8
    exact ⟨⟨h1, h2, h3⟩, r1, r2, r3, r4, r5, r6, r7, r8⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨3, by norm_num, N₀, ?_⟩
  intro N hN hEven Pm Pp l hPm hPmPp hPpN hl hlT hw S hS J hJ hJcut
  obtain ⟨⟨hN1, hNsc, hN100⟩, P1, P2, P3, P4, P5, P6, P7, P8⟩ := hN₀ N hN
  have h100 : (100 : ℝ) ≤ N := by exact_mod_cast hN100
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log (N : ℝ) with hLdef
  set Lg := Real.log L with hLgdef
  obtain ⟨hL4, hLg1⟩ := log_four_facts N h100
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLg0 : 0 ≤ Lg := by linarith
  set z := Real.exp (L ^ ζ) with hzdef
  set U := ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊ with hUdef
  set lam := KcThm114.stdLam N B with hlamdef
  set w := KcThm114.wTl N Pm Pp l with hwdef
  set W := L ^ (-γ) * w with hWdef
  have hw0 : 0 ≤ w := by
    rw [hwdef, KcThm114.wTl]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_nonneg (mul_nonneg (by linarith) (by linarith)) _)
  have hW0 : 0 ≤ W := mul_nonneg (Real.rpow_nonneg hL0.le _) hw0
  -- Case 1: Vmass = 0 implies Aset = ∅, S = ∅, Fcells = 0, T3 = 0
  obtain ⟨hVnn, hVle⟩ := vmass_std_le (N := N) (k := k) hB0 hL1
  rcases hVnn.eq_or_lt with hV0 | hVpos
  · have hAemp : KcThm114.Aset N k lam = ∅ := aset_empty_of_vmass_zero hV0.symm
    have hSemp : S = ∅ := Finset.subset_empty.mp (hS.trans (by rw [hAemp]))
    have hF0 : ∀ v, Fcells N S J v = 0 := fun v => by unfold Fcells; rw [hSemp]; simp
    have hT30 : T3 z N U U ((N : ℝ) ^ ((1 : ℝ) / 10)) (Fcells N S J) = 0 := by
      unfold T3; simp [hF0]
    rw [hT30, norm_zero]
    positivity
  -- Case 2: 0 < Vmass
  obtain ⟨hl_low, hw_low⟩ := wTl_lower N Pm Pp l (γ + 1 / 2) hL0 hPm hPpN hl hlT hw
  have hWlow : (N : ℝ) / (2 * L ^ (4 * γ + 3 / 2)) ≤ W := by
    rw [hWdef, Real.rpow_neg hL0.le]
    have hsplit : L ^ (4 * γ + 3 / 2) = L ^ γ * L ^ (3 * (γ + 1 / 2)) := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    rw [hsplit]
    have h1 : 0 < L ^ γ := Real.rpow_pos_of_pos hL0 γ
    have h2 : 0 < L ^ (3 * (γ + 1 / 2)) := Real.rpow_pos_of_pos hL0 _
    rw [div_le_iff₀ (by positivity)] at hw_low ⊢
    calc (N : ℝ) ≤ w * (2 * L ^ (3 * (γ + 1 / 2))) := hw_low
      _ = (L ^ γ)⁻¹ * w * (2 * (L ^ γ * L ^ (3 * (γ + 1 / 2)))) := by field_simp
  -- Part A: coprime error `‖T3 - T3cop‖ ≤ W`
  have hsep := stdLam_sep (N := N) (k := k) hB0 hLg0
  have hN12 : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = N := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hcop_err : ‖T3 z N U U ((N : ℝ) ^ ((1 : ℝ) / 10)) (Fcells N S J) -
      T3cop z N U U ((N : ℝ) ^ ((1 : ℝ) / 10)) (Fcells N S J)‖ ≤ W := by
    have h1 := t3_sub_t3cop_le z N U U ((N : ℝ) ^ ((1 : ℝ) / 10)) S J
      (fun a ha => (mem_Icc.mp (mem_filter.mp (hS ha)).1).1)
      (fun a ha => coprime_of_mem_aset hsep (hS ha))
      (fun a ha => by
        have haLe : (a : ℝ) ≤ L ^ cA := aset_le_std hB0 hL1 (hS ha)
        have hJa := (hJcut a ha).2
        have hsqrt : Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
        rw [hsqrt]
        have hLγ0 : 0 < L ^ γ₀ := Real.rpow_pos_of_pos hL0 _
        have hcut : (N : ℝ) / L ^ γ₀ ≤ (N : ℝ) - (J a).2 := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hL0.le]; linarith
        have hlt : (N : ℝ) ^ ((1 : ℝ) / 2) * (a : ℝ) < (N : ℝ) / L ^ γ₀ := by
          rw [lt_div_iff₀ hLγ0]
          have hLcA : L ^ (cA + γ₀) = L ^ cA * L ^ γ₀ := Real.rpow_add hL0 _ _
          have hsq0 : 0 < (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hNpos _
          have hprod : (a : ℝ) * L ^ γ₀ ≤ L ^ cA * L ^ γ₀ :=
            mul_le_mul_of_nonneg_right haLe hLγ0.le
          nlinarith
        exact lt_of_lt_of_le hlt hcut)
    refine h1.trans (le_trans ?_ hWlow)
    have hScard : (S.card : ℝ) ≤ L ^ cA :=
      le_trans (by exact_mod_cast card_le_card hS) (card_aset_std hB0 hL1)
    have hsqrt : Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
    rw [hsqrt, le_div_iff₀ (by positivity)]
    have hpow : L ^ (2 * cA + 2 + (4 * γ + 3 / 2)) =
        L ^ cA * L ^ cA * L ^ 2 * L ^ (4 * γ + 3 / 2) := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0]
      rw [show (2 : ℝ) * cA = cA + cA by ring, Real.rpow_add hL0]
      norm_num
    have hsq0 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hNpos.le _
    have hL4g0 : 0 ≤ L ^ (4 * γ + 3 / 2) := Real.rpow_nonneg hL0.le _
    calc (S.card : ℝ) * (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) * (L * ((S.card : ℝ) * L)) *
          (2 * L ^ (4 * γ + 3 / 2))
        = 4 * ((S.card : ℝ) * (S.card : ℝ) * L ^ 2 * L ^ (4 * γ + 3 / 2)) *
            (N : ℝ) ^ ((1 : ℝ) / 2) := by ring
      _ ≤ 4 * (L ^ cA * L ^ cA * L ^ 2 * L ^ (4 * γ + 3 / 2)) *
            (N : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
      _ = (4 * L ^ (2 * cA + 2 + (4 * γ + 3 / 2))) * (N : ℝ) ^ ((1 : ℝ) / 2) := by rw [← hpow]
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
      _ = N := hN12
  -- Part B: `T3cop` via dyadic decomposition and Lemma 10.19
  have hU_ge : (N : ℝ) ^ δ ≤ (U : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 10))
    linarith
  have hU1 : 1 ≤ U := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by linarith) (by positivity)
    exact_mod_cast h1.trans hU_ge
  set K : ℕ := Nat.log 2 N + 2 with hKdef
  have hUK : N ≤ U * 2 ^ K := by
    have hpow : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have h2 : 2 ^ (Nat.log 2 N + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ K ≤ U * 2 ^ K := Nat.le_mul_of_pos_left _ hU1
    omega
  set e : ℝ := (N : ℝ) * L ^ (-γ₀) with hedef
  have he0 : 0 < e := by positivity
  set T := mkCells S Pm Pp l J with hTdef
  have hTprops : ∀ a, Pm ≤ (T a).1 ∧ (T a).2 ≤ Pp ∧ (T a).2 - (T a).1 = l ∧
      (T a).1 < (T a).2 ∧ (T a).1 ≤ (Ihat S J T a).1 ∧ (Ihat S J T a).2 ≤ (T a).2 :=
    fun a => mkCells_props (by linarith) hlT hJ a
  set m : ℕ := Nat.log 2 ⌊4 * L ^ γ₀⌋₊ + 1 with hmdef
  set sc : ℝ := Real.sqrt (Csc / L) with hscdef
  set Bbox : ℝ := C₁ * ((KcSec10.nScales N k lam : ℝ) * w * L ^ (-E / 2) * sc * Lg +
    (N : ℝ) * L ^ (C + 9 / 2 - Z / 4)) with hBboxdef
  have hBbox0 : 0 ≤ Bbox := by
    have hsc0 : 0 ≤ sc := Real.sqrt_nonneg _
    positivity
  have hfam : KcThm26.Family N k lam B θ₂ := by
    refine stdLam_family hB0 θ₂ ?_
    simpa [Real.rpow_one] using P1
  have hsig := hSig N hNsc
  have hl34 : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ l := by
    refine le_trans ?_ hl_low
    have hN34 : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = N := by
      rw [← Real.rpow_add hNpos]; norm_num
    rw [le_div_iff₀ (by positivity)]
    calc (N : ℝ) ^ ((3 : ℝ) / 4) * (2 * L ^ (4 * (γ + 1 / 2)))
        ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) := by gcongr
      _ = N := hN34
  have hT3cop_le : ‖T3cop z N U U ((N : ℝ) ^ ((1 : ℝ) / 10)) (Fcells N S J)‖ ≤
      L ^ 2 * KcThm26.Vmass N k lam * ((K : ℝ) * (m : ℝ) * Bbox) := by
    refine t3cop_le_boxes N k lam ζ U U K ((N : ℝ) ^ ((1 : ℝ) / 10)) S J T e Pp Bbox m
      hS (fun a => (hTprops a).2.2.2.1) hUK hUK hL0 hVpos
      (fun a ha => ⟨(hJcut a ha).1, (hJ a ha).2.2.1⟩) he0 hU1 hU1 hBbox0 ?_ ?_
    · intro i _ j _ hge hlt
      set M₁ := U * 2 ^ i
      set M₂ := U * 2 ^ j
      have hM₁ge : (N : ℝ) ^ δ ≤ (M₁ : ℝ) := by
        refine hU_ge.trans ?_
        have : U ≤ M₁ := Nat.le_mul_of_pos_right U (by positivity)
        exact_mod_cast this
      have hM₂ge : (N : ℝ) ^ δ ≤ (M₂ : ℝ) := by
        refine hU_ge.trans ?_
        have : U ≤ M₂ := Nat.le_mul_of_pos_right U (by positivity)
        exact_mod_cast this
      have hM₁M₂pos : (0 : ℝ) < (M₁ : ℝ) * (M₂ : ℝ) := by
        have h1 : (0 : ℝ) < (M₁ : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hM₁ge
        have h2 : (0 : ℝ) < (M₂ : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hM₂ge
        exact mul_pos h1 h2
      have hM₁M₂lo : (N : ℝ) * L ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by
        have hsplit : L ^ (-γ₀ - 1) = L ^ (-γ₀) / L := by
          rw [sub_eq_add_neg, Real.rpow_add hL0, Real.rpow_neg_one, div_eq_mul_inv]
        rw [hsplit, ← mul_div_assoc]
        have h1 : (N : ℝ) * L ^ (-γ₀) / L ≤ e / 4 := by
          rw [hedef]; exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hL4
        linarith
      have hM₁M₂hi : (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) := hlt.le.trans hPpN
      have h2M₂ : 2 * M₂ ≤ 2 * N := by
        have hM₁1 : 1 ≤ M₁ := by
          have : (1 : ℝ) ≤ (M₁ : ℝ) := (Real.one_le_rpow (by linarith) (by positivity)).trans hM₁ge
          exact_mod_cast this
        have hleN : M₁ * M₂ ≤ N := by exact_mod_cast (show ((M₁ * M₂ : ℕ) : ℝ) ≤ N by push_cast; exact hM₁M₂hi)
        have hM₂N : M₂ ≤ N := le_trans (Nat.le_mul_of_pos_left M₂ hM₁1) hleN
        omega
      have hβeq : betaJ N z ((N : ℝ) ^ ((1 : ℝ) / 10)) M₂ (U * 2 ^ (j + 1)) =
          betaJ N z ((N : ℝ) ^ ((1 : ℝ) / 10)) M₂ (2 * M₂) := by
        congr 1; simp only [M₂]; ring
      rw [hβeq]
      have hbil := hBil N hN1 lam hfam M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂)
        hM₁ge hM₂ge hM₁M₂lo hM₁M₂hi le_rfl le_rfl le_rfl le_rfl
        (betaJ N z ((N : ℝ) ^ ((1 : ℝ) / 10)) M₂ (2 * M₂))
        (fun n => (betaJ_norm_le_one N z ((N : ℝ) ^ ((1 : ℝ) / 10)) M₂ (2 * M₂) n h2M₂ (by linarith)).trans P2)
        (fun n hn => by unfold betaJ; rw [if_neg hn])
        (fun _ n hn => betaJ_rough N ζ ((N : ℝ) ^ ((1 : ℝ) / 10)) M₂ (2 * M₂) n hn)
        Pm Pp l T hPm hPmPp.le hPpN hl34 hlT
        (lem1019_d1_cond hL0 hPm hPpN (by linarith) hlT hw hM₁M₂pos hlt)
        (fun a _ => ⟨(hTprops a).1, (hTprops a).2.1, (hTprops a).2.2.1⟩)
        (Ihat S J T) (fun a _ => ⟨(hTprops a).2.2.2.2.1, (hTprops a).2.2.2.2.2⟩)
        (cPr N) sc (cPr_norm_le_one N) hsig
      refine hbil.trans ?_
      have hfac := lem1019_factor_le N Pm Pp l ((M₁ : ℝ) * (M₂ : ℝ))
        (hPmPp.le.trans hPpN) (by linarith) hM₁M₂pos hlt.le
      have hsc0 : 0 ≤ sc := Real.sqrt_nonneg _
      rw [hBboxdef]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC₁.le
      have key : ∀ x : ℝ, x ≤ w → (KcSec10.nScales N k lam : ℝ) * x * L ^ (-E / 2) * sc * Lg ≤
          (KcSec10.nScales N k lam : ℝ) * w * L ^ (-E / 2) * sc * Lg := by
        intro x hx; gcongr
      exact le_trans (le_of_eq (by ring)) (key _ hfac)
    · intro i _
      have hcpos : 0 < ((U * 2 ^ i : ℕ) : ℝ) * (U : ℝ) := by positivity
      have hcard := good_j_card K (((U * 2 ^ i : ℕ) : ℝ) * (U : ℝ)) Pp (e / 4) hcpos (by positivity)
      refine hcard.trans ?_
      have hdiv : Pp / (e / 4) ≤ 4 * L ^ γ₀ := by
        rw [hedef, div_le_iff₀ (by positivity)]
        have : 4 * L ^ γ₀ * ((N : ℝ) * L ^ (-γ₀) / 4) = (N : ℝ) := by
          rw [Real.rpow_neg hL0.le]; exact aux_div_cancel _ _ (by positivity)
        linarith
      have hfl : ⌊Pp / (e / 4)⌋₊ ≤ ⌊4 * L ^ γ₀⌋₊ := Nat.floor_mono hdiv
      exact Nat.add_le_add_right (Nat.log_mono_right hfl) 1
  -- Estimate the factors `Vmass`, `K`, `m`, `nScales`
  have hV_est : KcThm26.Vmass N k lam ≤ Kvm * Lg ^ k := by
    refine hVle.trans ?_
    have h1 : 1 + 2 * ((7 : ℝ) ^ k * B * Lg) ≤ (1 + 2 * (7 : ℝ) ^ k * B) * Lg := by nlinarith
    calc (1 + 2 * ((7 : ℝ) ^ k * B * Lg)) ^ k
        ≤ ((1 + 2 * (7 : ℝ) ^ k * B) * Lg) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = Kvm * Lg ^ k := by rw [mul_pow]
  have hK_est : (K : ℝ) ≤ 3 * L := by
    have h1 := natLog2_le_two_log N (by omega)
    push_cast [K]
    linarith
  have hm_est : (m : ℝ) ≤ Km * Lg := by
    set X := ⌊4 * L ^ γ₀⌋₊
    have hXle : (X : ℝ) ≤ 4 * L ^ γ₀ := Nat.floor_le (by positivity)
    have hlogX : (Nat.log 2 X : ℝ) ≤ 2 * (2 + γ₀ * Lg) := by
      rcases Nat.eq_zero_or_pos X with hX0 | hXpos
      · rw [hX0]; simp; positivity
      · refine (natLog2_le_two_log X hXpos).trans ?_
        have h1 : Real.log (X : ℝ) ≤ Real.log (4 * L ^ γ₀) :=
          Real.log_le_log (by exact_mod_cast hXpos) hXle
        have h2 : Real.log (4 * L ^ γ₀) = Real.log 4 + γ₀ * Lg := by
          rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hL0 _).ne', Real.log_rpow hL0]
        have h3 : Real.log 4 ≤ 2 := by
          have : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
          have := Real.log_two_lt_d9; linarith
        linarith
    push_cast [m, Km]
    nlinarith
  have hns_est : (KcSec10.nScales N k lam : ℝ) ≤ Kns * Lg := by
    have hamax1 : 1 ≤ L ^ cA := Real.one_le_rpow hL1 (by positivity)
    have h1 := nScales_le N k lam (L ^ cA) hamax1 (fun a hA => inA_le_std hB0 hL1 hA)
    have h2 : Real.logb 2 (L ^ cA) ≤ 2 * cA * Lg := by
      rw [Real.logb, Real.log_rpow hL0]
      have hl2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ cA * Lg := by positivity
      nlinarith
    simp only [Kns]
    nlinarith
  -- Split `L^2 * Vmass * (K * m * Bbox)` into main term and Z-error term, each ≤ W
  have hT3cop_W : ‖T3cop z N U U ((N : ℝ) ^ ((1 : ℝ) / 10)) (Fcells N S J)‖ ≤ 2 * W := by
    refine hT3cop_le.trans ?_
    have hsplit : L ^ 2 * KcThm26.Vmass N k lam * ((K : ℝ) * (m : ℝ) * Bbox) =
        L ^ 2 * KcThm26.Vmass N k lam * (K : ℝ) * (m : ℝ) *
          (C₁ * ((KcSec10.nScales N k lam : ℝ) * w * L ^ (-E / 2) * sc * Lg)) +
        L ^ 2 * KcThm26.Vmass N k lam * (K : ℝ) * (m : ℝ) *
          (C₁ * ((N : ℝ) * L ^ (C + 9 / 2 - Z / 4))) := by
      simp only [Bbox]; ring
    rw [hsplit]
    have hmain_le : L ^ 2 * KcThm26.Vmass N k lam * (K : ℝ) * (m : ℝ) *
        (C₁ * ((KcSec10.nScales N k lam : ℝ) * w * L ^ (-E / 2) * sc * Lg)) ≤ W := by
      have hsc_eq : sc = Real.sqrt Csc * L ^ (-(1 : ℝ) / 2) := by
        rw [hscdef, Real.sqrt_div hCsc.le, Real.sqrt_eq_rpow L, div_eq_mul_inv,
          ← Real.rpow_neg hL0.le]; congr 2; ring
      have hLpow : L ^ 2 * L * L ^ (-E / 2) * L ^ (-(1 : ℝ) / 2) = L ^ (-γ) * L ^ (-(ε / 2)) := by
        have hL2 : L ^ (2 : ℕ) = L ^ (2 : ℝ) := (Real.rpow_natCast L 2).symm
        have hL1' : L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        calc L ^ 2 * L * L ^ (-E / 2) * L ^ (-(1 : ℝ) / 2)
            = L ^ (2 : ℝ) * L ^ (1 : ℝ) * L ^ (-E / 2) * L ^ (-(1 : ℝ) / 2) := by
              rw [← hL2, ← hL1']
          _ = L ^ ((2 : ℝ) + 1 + (-E / 2) + (-(1 : ℝ) / 2)) := by
              rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
          _ = L ^ (-γ + -(ε / 2)) := by congr 1; simp only [E]; ring
          _ = L ^ (-γ) * L ^ (-(ε / 2)) := Real.rpow_add hL0 _ _
      have hLgpow : Lg ^ k * Lg * Lg * Lg = Lg ^ ((k + 3 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; ring
      have hstep : L ^ 2 * KcThm26.Vmass N k lam * (K : ℝ) * (m : ℝ) *
          (C₁ * ((KcSec10.nScales N k lam : ℝ) * w * L ^ (-E / 2) * sc * Lg)) ≤
          (Kmain * Lg ^ ((k + 3 : ℕ) : ℝ)) * L ^ (-(ε / 2)) * W := by
        calc L ^ 2 * KcThm26.Vmass N k lam * (K : ℝ) * (m : ℝ) *
              (C₁ * ((KcSec10.nScales N k lam : ℝ) * w * L ^ (-E / 2) * sc * Lg))
            ≤ L ^ 2 * (Kvm * Lg ^ k) * (3 * L) * (Km * Lg) *
              (C₁ * ((Kns * Lg) * w * L ^ (-E / 2) * sc * Lg)) := by
                have hsc0 : 0 ≤ sc := Real.sqrt_nonneg _
                gcongr
          _ = (C₁ * Real.sqrt Csc * (Kvm * 3 * Km * Kns)) * (Lg ^ k * Lg * Lg * Lg) *
              (L ^ 2 * L * L ^ (-E / 2) * L ^ (-(1 : ℝ) / 2)) * w := by rw [hsc_eq]; ring
          _ = (Kmain * Lg ^ ((k + 3 : ℕ) : ℝ)) * L ^ (-(ε / 2)) * W := by
              rw [hLgpow, hLpow, hKmaindef, hWdef]; ring
      refine hstep.trans ?_
      have hcan : L ^ (ε / 2) * L ^ (-(ε / 2)) = 1 := by
        rw [← Real.rpow_add hL0]; simp
      calc (Kmain * Lg ^ ((k + 3 : ℕ) : ℝ)) * L ^ (-(ε / 2)) * W
          ≤ L ^ (ε / 2) * L ^ (-(ε / 2)) * W := by gcongr
        _ = W := by rw [hcan, one_mul]
    have herr_le : L ^ 2 * KcThm26.Vmass N k lam * (K : ℝ) * (m : ℝ) *
        (C₁ * ((N : ℝ) * L ^ (C + 9 / 2 - Z / 4))) ≤ W := by
      refine le_trans ?_ hWlow
      rw [le_div_iff₀ (by positivity)]
      have hLgpow : Lg ^ k * Lg = Lg ^ ((k + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; ring
      have hLexp : L ^ 2 * L * L ^ (C + 9 / 2 - Z / 4) * L ^ (4 * γ + 3 / 2) = L ^ (-(3 : ℝ)) := by
        have hL2 : L ^ (2 : ℕ) = L ^ (2 : ℝ) := (Real.rpow_natCast L 2).symm
        have hL1' : L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        calc L ^ 2 * L * L ^ (C + 9 / 2 - Z / 4) * L ^ (4 * γ + 3 / 2)
            = L ^ (2 : ℝ) * L ^ (1 : ℝ) * L ^ (C + 9 / 2 - Z / 4) * L ^ (4 * γ + 3 / 2) := by
              rw [← hL2, ← hL1']
          _ = L ^ ((2 : ℝ) + 1 + (C + 9 / 2 - Z / 4) + (4 * γ + 3 / 2)) := by
              rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
          _ = L ^ (-(3 : ℝ)) := by congr 1; simp only [Z]; ring
      have hLhalf3 : L ^ ((1 : ℝ) / 2) * L ^ (-(3 : ℝ)) ≤ 1 := by
        rw [← Real.rpow_add hL0]
        exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
      calc L ^ 2 * KcThm26.Vmass N k lam * (K : ℝ) * (m : ℝ) *
            (C₁ * ((N : ℝ) * L ^ (C + 9 / 2 - Z / 4))) * (2 * L ^ (4 * γ + 3 / 2))
          ≤ L ^ 2 * (Kvm * Lg ^ k) * (3 * L) * (Km * Lg) *
            (C₁ * ((N : ℝ) * L ^ (C + 9 / 2 - Z / 4))) * (2 * L ^ (4 * γ + 3 / 2)) := by
              gcongr
        _ = (2 * Kerr * (Lg ^ k * Lg)) *
            (L ^ 2 * L * L ^ (C + 9 / 2 - Z / 4) * L ^ (4 * γ + 3 / 2)) * (N : ℝ) := by
              simp only [Kerr]; ring
        _ = (2 * Kerr * Lg ^ ((k + 1 : ℕ) : ℝ)) * L ^ (-(3 : ℝ)) * (N : ℝ) := by
              rw [hLgpow, hLexp]
        _ ≤ L ^ ((1 : ℝ) / 2) * L ^ (-(3 : ℝ)) * (N : ℝ) := by gcongr
        _ ≤ 1 * (N : ℝ) := by gcongr
        _ = (N : ℝ) := one_mul _
    linarith
  -- Combine coprime error and `T3cop`
  have htri : ‖T3 z N U U ((N : ℝ) ^ ((1 : ℝ) / 10)) (Fcells N S J)‖ ≤
      ‖T3 z N U U ((N : ℝ) ^ ((1 : ℝ) / 10)) (Fcells N S J) -
        T3cop z N U U ((N : ℝ) ^ ((1 : ℝ) / 10)) (Fcells N S J)‖ +
      ‖T3cop z N U U ((N : ℝ) ^ ((1 : ℝ) / 10)) (Fcells N S J)‖ := by
    have := norm_add_le
      (T3 z N U U ((N : ℝ) ^ ((1 : ℝ) / 10)) (Fcells N S J) -
        T3cop z N U U ((N : ℝ) ^ ((1 : ℝ) / 10)) (Fcells N S J))
      (T3cop z N U U ((N : ℝ) ^ ((1 : ℝ) / 10)) (Fcells N S J))
    simpa only [sub_add_cancel] using this
  linarith

end KcSec10.TypeI
