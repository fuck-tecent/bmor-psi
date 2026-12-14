import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.WeylVaughan
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part022
import Mathlib

/- HuaLinearTypeII. Adapted from Hua1938WaringGoldbachFivePrimeSquares, including a linear phase. -/
section
namespace Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate

noncomputable section

lemma huaLinear_finset_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have hsub : ∀ i ∈ s, (∑ j ∈ s, (f i - f j) ^ 2) =
        (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
      intro i _
      have hrew : ∀ j ∈ s, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sq]
      ring
    rw [hmid]
    ring
  linarith

lemma huaLinear_log_le_rpow_div {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    Real.log x ≤ x ^ ε / ε := by
  have h1 : ε * Real.log x = Real.log (x ^ ε) := (Real.log_rpow hx ε).symm
  have h2 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  rw [le_div_iff₀ hε]
  linarith

lemma typeI_quad_linear_bound (P M : ℕ) (hP : 1 ≤ P) (_hM : 1 ≤ M) (hMP : M ≤ P)
    (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (hcop : Int.gcd a q = 1)
    (α γ : ℝ) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (A B : ℕ → ℕ) (hAB : ∀ m ∈ Icc 1 M, 1 ≤ A m ∧ B m ≤ P / m)
    (C_d : ℝ) (hCd_nn : 0 ≤ C_d) (hCd : ∀ r ∈ Icc 1 (2 * M * P), (r.divisors.card : ℝ) ≤ C_d) :
    (∑ m ∈ Icc 1 M, ‖∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖) ^ 2 ≤
      (M : ℝ) * ((P : ℝ) * (1 + Real.log (P : ℝ)) +
        10 * C_d * ((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
          ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hcs := huaLinear_finset_sq_sum_le_card_mul_sum_sq (Icc 1 M)
    (fun m => ‖∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖)
  have hcardM : ((Icc 1 M).card : ℝ) = (M : ℝ) := by simp [Nat.card_Icc]
  rw [hcardM] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M))
  have hweyl_m : ∀ m ∈ Icc 1 M,
      ‖∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖ ^ 2 ≤
        (P : ℝ) / (m : ℝ) +
          2 * ∑ h ∈ Icc 1 (P / m), distBound (P : ℝ) (α * ((2 * m ^ 2 * h : ℕ) : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hA1 : 1 ≤ A m := (hAB m hm).1
    have hBP : B m ≤ P / m := (hAB m hm).2
    have hrew : (∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))) =
        ∑ k ∈ Icc (A m) (B m), ePhase ((α * (m : ℝ) ^ 2) * (k : ℝ) ^ 2 + (γ * (m : ℝ)) * (k : ℝ)) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      congr 1; push_cast; ring
    rw [hrew]
    have hw := weyl_quad_linear_sum_sq_le (A m) (B m) (α * (m : ℝ) ^ 2) (γ * (m : ℝ))
    have hcard_le_Pm : (Icc (A m) (B m)).card ≤ P / m := by
      rw [Nat.card_Icc]
      omega
    have hcard_le_P : ((Icc (A m) (B m)).card : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast hcard_le_Pm.trans (Nat.div_le_self P m)
    have hcard_le_div : ((Icc (A m) (B m)).card : ℝ) ≤ (P : ℝ) / (m : ℝ) := by
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      rw [le_div_iff₀ hmR]
      calc ((Icc (A m) (B m)).card : ℝ) * (m : ℝ)
          ≤ ((P / m : ℕ) : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le_Pm) hmR.le
        _ ≤ (P : ℝ) := by exact_mod_cast Nat.div_mul_le_self P m
    have hsub_h : Icc 1 (B m - A m) ⊆ Icc 1 (P / m) := Icc_subset_Icc le_rfl (by omega)
    have hsum_h : (∑ h ∈ Icc 1 (B m - A m),
          distBound ((Icc (A m) (B m)).card : ℝ) (2 * (α * (m : ℝ) ^ 2) * (h : ℝ))) ≤
        ∑ h ∈ Icc 1 (P / m), distBound (P : ℝ) (α * ((2 * m ^ 2 * h : ℕ) : ℝ)) := by
      calc _ ≤ ∑ h ∈ Icc 1 (B m - A m), distBound (P : ℝ) (α * ((2 * m ^ 2 * h : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum (fun h _ => ?_)
            have harg : 2 * (α * (m : ℝ) ^ 2) * (h : ℝ) = α * ((2 * m ^ 2 * h : ℕ) : ℝ) := by
              push_cast; ring
            rw [harg]
            exact distBound_mono_left hcard_le_P _
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_h
            (fun _ _ _ => distBound_nonneg hP_pos.le _)
    linarith
  have hsum_split : (∑ m ∈ Icc 1 M, ‖∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖ ^ 2) ≤
      (∑ m ∈ Icc 1 M, (P : ℝ) / (m : ℝ)) +
        2 * ∑ m ∈ Icc 1 M, ∑ h ∈ Icc 1 (P / m), distBound (P : ℝ) (α * ((2 * m ^ 2 * h : ℕ) : ℝ)) := by
    calc _ ≤ ∑ m ∈ Icc 1 M, ((P : ℝ) / (m : ℝ) +
              2 * ∑ h ∈ Icc 1 (P / m), distBound (P : ℝ) (α * ((2 * m ^ 2 * h : ℕ) : ℝ))) :=
          Finset.sum_le_sum hweyl_m
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine hsum_split.trans ?_
  have hdiag : (∑ m ∈ Icc 1 M, (P : ℝ) / (m : ℝ)) ≤ (P : ℝ) * (1 + Real.log (P : ℝ)) := by
    have hrew : (∑ m ∈ Icc 1 M, (P : ℝ) / (m : ℝ)) = (P : ℝ) * ∑ m ∈ Icc 1 M, (1 : ℝ) / (m : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => by ring)
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ hP_pos.le
    calc (∑ m ∈ Icc 1 M, (1 : ℝ) / (m : ℝ))
        ≤ ∑ m ∈ Icc 1 P, (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hMP) (fun _ _ _ => by positivity)
      _ ≤ 1 + Real.log (max 1 (P : ℝ)) := harmonic_Icc_le P
      _ = 1 + Real.log (P : ℝ) := by rw [max_eq_right (by exact_mod_cast hP)]
  
  let S := (Icc 1 M).sigma (fun m => Icc 1 (P / m))
  let φ : (Σ _ : ℕ, ℕ) → ℕ := fun x => 2 * x.1 ^ 2 * x.2
  have hmaps : ∀ x ∈ S, φ x ∈ Icc 1 (2 * M * P) := by
    intro x hx
    obtain ⟨hm, hh⟩ := mem_sigma.mp hx
    obtain ⟨hm1, hmM⟩ := mem_Icc.mp hm
    obtain ⟨hh1, hhPm⟩ := mem_Icc.mp hh
    have hmh : x.1 * x.2 ≤ P := (Nat.mul_le_mul_left x.1 hhPm).trans (Nat.mul_div_le P x.1)
    have hpos : 1 ≤ 2 * x.1 ^ 2 * x.2 := by nlinarith
    have hle : 2 * x.1 ^ 2 * x.2 ≤ 2 * M * P := by
      calc 2 * x.1 ^ 2 * x.2 = 2 * x.1 * (x.1 * x.2) := by ring
        _ ≤ 2 * M * P := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hmM) hmh
    exact mem_Icc.mpr ⟨hpos, hle⟩
  have hfiber : ∀ r ∈ Icc 1 (2 * M * P), ((S.filter (fun x => φ x = r)).card : ℝ) ≤ C_d := by
    intro r hr
    have hr0 : r ≠ 0 := by have := (mem_Icc.mp hr).1; omega
    have hinj : Set.InjOn (fun x : Σ _ : ℕ, ℕ => x.1) ((S.filter (fun x => φ x = r)) : Set (Σ _ : ℕ, ℕ)) := by
      intro x hx y hy hxy
      have hx_eq : 2 * x.1 ^ 2 * x.2 = r := (mem_filter.mp hx).2
      have hy_eq : 2 * y.1 ^ 2 * y.2 = r := (mem_filter.mp hy).2
      have hx1 : 1 ≤ x.1 := (mem_Icc.mp (mem_sigma.mp (mem_filter.mp hx).1).1).1
      have h2x_pos : 0 < 2 * x.1 ^ 2 := by positivity
      dsimp only at hxy
      have h2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left h2x_pos (hx_eq.trans (by rw [hxy]; exact hy_eq.symm))
      cases x; cases y; simp only at hxy h2; subst hxy; subst h2; rfl
    have hsub : (S.filter (fun x => φ x = r)).image (fun x => x.1) ⊆ r.divisors := by
      intro d hd
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
      have hxeq : 2 * x.1 ^ 2 * x.2 = r := (mem_filter.mp hx).2
      exact Nat.mem_divisors.mpr ⟨⟨2 * x.1 * x.2, by rw [← hxeq]; ring⟩, hr0⟩
    have hcard_le : (S.filter (fun x => φ x = r)).card ≤ r.divisors.card := by
      rw [← card_image_of_injOn hinj]
      exact card_le_card hsub
    exact (by exact_mod_cast hcard_le : ((S.filter (fun x => φ x = r)).card : ℝ) ≤ (r.divisors.card : ℝ)).trans
      (hCd r hr)
  have hdouble : (∑ m ∈ Icc 1 M, ∑ h ∈ Icc 1 (P / m), distBound (P : ℝ) (α * ((2 * m ^ 2 * h : ℕ) : ℝ))) ≤
      5 * C_d * ((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
        ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
    have hsig : (∑ m ∈ Icc 1 M, ∑ h ∈ Icc 1 (P / m), distBound (P : ℝ) (α * ((2 * m ^ 2 * h : ℕ) : ℝ))) =
        ∑ x ∈ S, distBound (P : ℝ) (α * (φ x : ℝ)) := by
      symm
      exact Finset.sum_sigma _ _ _
    rw [hsig, ← Finset.sum_fiberwise_of_maps_to hmaps]
    have hstep : (∑ r ∈ Icc 1 (2 * M * P), ∑ x ∈ S.filter (fun x => φ x = r),
          distBound (P : ℝ) (α * (φ x : ℝ))) ≤
        C_d * ∑ r ∈ Icc 1 (2 * M * P), distBound (P : ℝ) (α * (r : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun r hr => ?_)
      have hcongr : ∀ x ∈ S.filter (fun x => φ x = r),
          distBound (P : ℝ) (α * (φ x : ℝ)) = distBound (P : ℝ) (α * (r : ℝ)) := fun x hx => by
        rw [(mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hfiber r hr) (distBound_nonneg hP_pos.le _)
    refine hstep.trans ?_
    have hbd := sum_distBound_le q a hq hcop α happrox (2 * M * P) (P : ℝ) hP_pos.le
    have hcast : ((2 * M * P : ℕ) : ℝ) = 2 * (M : ℝ) * (P : ℝ) := by push_cast; ring
    rw [hcast] at hbd
    calc C_d * ∑ r ∈ Icc 1 (2 * M * P), distBound (P : ℝ) (α * (r : ℝ))
        ≤ C_d * (5 * ((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
            ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) :=
          mul_le_mul_of_nonneg_left hbd hCd_nn
      _ = 5 * C_d * ((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
            ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) := by ring
  linarith

lemma huaLinear_sum_log_mul_eq_abel (K : ℕ) (z : ℕ → ℂ) :
    (∑ k ∈ Icc 1 K, (Real.log (k : ℝ) : ℂ) * z k) =
      ∑ j ∈ Icc 1 (K - 1), ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) *
        ∑ k ∈ Icc (j + 1) K, z k := by
  have hlog_tel : ∀ k : ℕ, 1 ≤ k →
      (Real.log (k : ℝ) : ℂ) =
        ∑ j ∈ Icc 1 (k - 1), ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hsplit : Icc 1 (m + 1 - 1) = insert m (Icc 1 (m - 1)) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      have hnot : m ∉ Icc 1 (m - 1) := by simp only [mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot, ← ih]
      push_cast; ring
  have hlhs : (∑ k ∈ Icc 1 K, (Real.log (k : ℝ) : ℂ) * z k) =
      ∑ k ∈ Icc 1 K, ∑ j ∈ Icc 1 (K - 1),
        if j < k then ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) * z k else 0 := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkK : k ≤ K := (mem_Icc.mp hk).2
    rw [hlog_tel k hk1, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp only [mem_filter, mem_Icc]; omega
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  ext k; simp only [mem_filter, mem_Icc]; omega

lemma typeII_dyadic_linear_bound (P M₁ M₂ M V : ℕ)
    (hM : 1 ≤ M) (hM1 : M ≤ M₁) (hM2 : M₂ ≤ 2 * M) (_hM2P : M₂ ≤ P) (hV : 1 ≤ V)
    (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (hcop : Int.gcd a q = 1)
    (α γ : ℝ) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (w c : ℕ → ℂ) (B_w B_c C_d : ℝ) (_hBw_nn : 0 ≤ B_w) (hBc_nn : 0 ≤ B_c) (_hCd_nn : 0 ≤ C_d)
    (hw : ∀ m ∈ Icc M₁ M₂, ‖w m‖ ≤ B_w)
    (hc : ∀ k ∈ Icc 1 (P / M), ‖c k‖ ≤ B_c)
    (hCd : ∀ r ∈ Icc 1 (4 * (P / M) ^ 2 * M), (r.divisors.card : ℝ) ≤ C_d) :
    let K := P / M
    ‖∑ m ∈ Icc M₁ M₂, w m * ∑ k ∈ Icc (V + 1) (P / m),
        c k * ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))‖ ^ 4 ≤
      8 * (M : ℝ) ^ 2 * B_w ^ 4 * B_c ^ 4 *
        (4 * (M : ℝ) ^ 2 * (K : ℝ) ^ 2 +
         2 * (K : ℝ) ^ 4 * (M : ℝ) +
         40 * (K : ℝ) ^ 2 * C_d ^ 2 * ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
           (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
  intro K
  let S : ℂ := ∑ m ∈ Icc M₁ M₂, w m * ∑ k ∈ Icc (V + 1) (P / m),
    c k * ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))
  have hcardM_nat : (Icc M₁ M₂).card ≤ 2 * M := by rw [Nat.card_Icc]; omega
  have hcardM : ((Icc M₁ M₂).card : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hcardM_nat
  
  let inner : ℕ → ℂ := fun m => ∑ k ∈ Icc (V + 1) (P / m), c k * ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))
  have hcs1 : ‖S‖ ^ 2 ≤ (2 * (M : ℝ) * B_w ^ 2) * ∑ m ∈ Icc M₁ M₂, ‖inner m‖ ^ 2 := by
    have htri : ‖S‖ ≤ B_w * ∑ m ∈ Icc M₁ M₂, ‖inner m‖ := by
      calc ‖S‖ ≤ ∑ m ∈ Icc M₁ M₂, ‖w m * inner m‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Icc M₁ M₂, B_w * ‖inner m‖ := by
            refine Finset.sum_le_sum (fun m hm => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hw m hm) (norm_nonneg _)
        _ = B_w * ∑ m ∈ Icc M₁ M₂, ‖inner m‖ := (Finset.mul_sum _ _ _).symm
    have hsq := pow_le_pow_left₀ (norm_nonneg S) htri 2
    rw [mul_pow] at hsq
    have hcs := huaLinear_finset_sq_sum_le_card_mul_sum_sq (Icc M₁ M₂) (fun m => ‖inner m‖)
    calc ‖S‖ ^ 2 ≤ B_w ^ 2 * (∑ m ∈ Icc M₁ M₂, ‖inner m‖) ^ 2 := hsq
      _ ≤ B_w ^ 2 * (((Icc M₁ M₂).card : ℝ) * ∑ m ∈ Icc M₁ M₂, ‖inner m‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg B_w)
      _ ≤ B_w ^ 2 * ((2 * (M : ℝ)) * ∑ m ∈ Icc M₁ M₂, ‖inner m‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcardM (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
            (sq_nonneg B_w)
      _ = (2 * (M : ℝ) * B_w ^ 2) * ∑ m ∈ Icc M₁ M₂, ‖inner m‖ ^ 2 := by ring
  
  let Off := (Icc 1 K ×ˢ Icc 1 K).filter (fun p => p.1 ≠ p.2)
  let upperM : ℕ → ℕ → ℕ := fun k₁ k₂ => min M₂ (min (P / k₁) (P / k₂))
  let J : ℝ := ∑ p ∈ Off, ‖∑ m ∈ Icc M₁ (upperM p.1 p.2),
      ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((p.1 : ℝ) - (p.2 : ℝ))) * (m : ℝ))‖
  have hsum_inner : (∑ m ∈ Icc M₁ M₂, ‖inner m‖ ^ 2) ≤
      B_c ^ 2 * (2 * (M : ℝ) * (K : ℝ) + J) := by
    have hinner_sq : ∀ m ∈ Icc M₁ M₂,
        ((‖inner m‖ ^ 2 : ℝ) : ℂ) =
          ∑ k₁ ∈ Icc (V + 1) K, ∑ k₂ ∈ Icc (V + 1) K,
            if m ≤ upperM k₁ k₂ then
              c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((k₁ : ℝ) - (k₂ : ℝ))) * (m : ℝ))
            else 0 := by
      intro m hm
      have hm1 : 1 ≤ m := (hM.trans hM1).trans (mem_Icc.mp hm).1
      have hmM2 : m ≤ M₂ := (mem_Icc.mp hm).2
      have hPmK : P / m ≤ K := Nat.div_le_div_left (hM1.trans (mem_Icc.mp hm).1) hM
      have h1 : ((‖inner m‖ ^ 2 : ℝ) : ℂ) = inner m * conj (inner m) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
      rw [h1]
      have hconj : conj (inner m) = ∑ k ∈ Icc (V + 1) (P / m),
          conj (c k) * ePhase (-(α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))) := by
        dsimp only [inner]; rw [map_sum]
        refine Finset.sum_congr rfl (fun k _ => by rw [map_mul, star_ePhase])
      rw [hconj]
      dsimp only [inner]
      rw [Finset.sum_mul]
      have hsubI : Icc (V + 1) (P / m) ⊆ Icc (V + 1) K := Icc_subset_Icc le_rfl hPmK
      have hiff : ∀ k₁ ∈ Icc (V + 1) K, ∀ k₂ ∈ Icc (V + 1) K,
          (m ≤ upperM k₁ k₂) ↔ (k₁ ≤ P / m ∧ k₂ ≤ P / m) := by
        intro k₁ hk₁ k₂ hk₂
        have hk1_pos : 0 < k₁ := by have := (mem_Icc.mp hk₁).1; omega
        have hk2_pos : 0 < k₂ := by have := (mem_Icc.mp hk₂).1; omega
        dsimp only [upperM]
        simp only [le_min_iff, hmM2, true_and]
        rw [Nat.le_div_iff_mul_le hk1_pos, Nat.le_div_iff_mul_le hk2_pos,
          Nat.le_div_iff_mul_le hm1, Nat.le_div_iff_mul_le hm1, mul_comm k₁ m, mul_comm k₂ m]
      have hstep1 : (∑ k₁ ∈ Icc (V + 1) (P / m),
            c k₁ * ePhase (α * ((m * k₁ : ℕ) : ℝ) ^ 2 + γ * ((m * k₁ : ℕ) : ℝ)) *
              ∑ k₂ ∈ Icc (V + 1) (P / m), conj (c k₂) * ePhase (-(α * ((m * k₂ : ℕ) : ℝ) ^ 2 + γ * ((m * k₂ : ℕ) : ℝ)))) =
          ∑ k₁ ∈ Icc (V + 1) (P / m), ∑ k₂ ∈ Icc (V + 1) (P / m),
            c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((k₁ : ℝ) - (k₂ : ℝ))) * (m : ℝ)) := by
        refine Finset.sum_congr rfl (fun k₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k₂ _ => ?_)
        have hph : ePhase (α * ((m * k₁ : ℕ) : ℝ) ^ 2 + γ * ((m * k₁ : ℕ) : ℝ)) * ePhase (-(α * ((m * k₂ : ℕ) : ℝ) ^ 2 + γ * ((m * k₂ : ℕ) : ℝ))) =
            ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((k₁ : ℝ) - (k₂ : ℝ))) * (m : ℝ)) := by
          rw [← ePhase_add]; congr 1; push_cast; ring
        rw [← hph]; ring
      rw [hstep1]
      have hpad1 : (∑ k₁ ∈ Icc (V + 1) (P / m), ∑ k₂ ∈ Icc (V + 1) (P / m),
            c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((k₁ : ℝ) - (k₂ : ℝ))) * (m : ℝ))) =
          ∑ k₁ ∈ Icc (V + 1) K, ∑ k₂ ∈ Icc (V + 1) K,
            if k₁ ≤ P / m ∧ k₂ ≤ P / m then
              c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((k₁ : ℝ) - (k₂ : ℝ))) * (m : ℝ))
            else 0 := by
        have h1' : (∑ k₁ ∈ Icc (V + 1) (P / m), ∑ k₂ ∈ Icc (V + 1) (P / m),
              c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((k₁ : ℝ) - (k₂ : ℝ))) * (m : ℝ))) =
            ∑ k₁ ∈ Icc (V + 1) K, if k₁ ≤ P / m then
              ∑ k₂ ∈ Icc (V + 1) (P / m),
                c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((k₁ : ℝ) - (k₂ : ℝ))) * (m : ℝ))
            else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext k; simp only [mem_filter, mem_Icc]; omega
        rw [h1']
        refine Finset.sum_congr rfl (fun k₁ _ => ?_)
        by_cases hk1 : k₁ ≤ P / m
        · rw [ite_eq_left hk1]
          have h2' : (∑ k₂ ∈ Icc (V + 1) (P / m),
                c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((k₁ : ℝ) - (k₂ : ℝ))) * (m : ℝ))) =
              ∑ k₂ ∈ Icc (V + 1) K, if k₂ ≤ P / m then
                c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((k₁ : ℝ) - (k₂ : ℝ))) * (m : ℝ))
              else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext k; simp only [mem_filter, mem_Icc]; omega
          rw [h2']
          refine Finset.sum_congr rfl (fun k₂ _ => ?_)
          by_cases hk2 : k₂ ≤ P / m <;> simp [hk1, hk2]
        · rw [ite_eq_right hk1]
          symm
          exact Finset.sum_eq_zero (fun k₂ _ => by simp [hk1])
      rw [hpad1]
      refine Finset.sum_congr rfl (fun k₁ hk₁ => Finset.sum_congr rfl (fun k₂ hk₂ => ?_))
      by_cases hcond : m ≤ upperM k₁ k₂
      · rw [ite_eq_left hcond, ite_eq_left ((hiff k₁ hk₁ k₂ hk₂).mp hcond)]
      · rw [ite_eq_right hcond, ite_eq_right (mt (hiff k₁ hk₁ k₂ hk₂).mpr hcond)]
    have hsumC : ((∑ m ∈ Icc M₁ M₂, ‖inner m‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ Icc (V + 1) K ×ˢ Icc (V + 1) K,
          c p.1 * conj (c p.2) *
            ∑ m ∈ Icc M₁ (upperM p.1 p.2),
              ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((p.1 : ℝ) - (p.2 : ℝ))) * (m : ℝ)) := by
      rw [Complex.ofReal_sum, Finset.sum_congr rfl hinner_sq, Finset.sum_comm]
      have hswap2 : (∑ k₁ ∈ Icc (V + 1) K, ∑ m ∈ Icc M₁ M₂, ∑ k₂ ∈ Icc (V + 1) K,
            if m ≤ upperM k₁ k₂ then
              c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((k₁ : ℝ) - (k₂ : ℝ))) * (m : ℝ))
            else 0) =
          ∑ k₁ ∈ Icc (V + 1) K, ∑ k₂ ∈ Icc (V + 1) K, ∑ m ∈ Icc M₁ M₂,
            if m ≤ upperM k₁ k₂ then
              c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((k₁ : ℝ) - (k₂ : ℝ))) * (m : ℝ))
            else 0 :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      rw [hswap2, Finset.sum_product]
      refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun k₂ _ => ?_))
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr ?_ (fun _ _ => rfl))
      ext m
      simp only [mem_filter, mem_Icc, upperM, le_min_iff]
      omega
    have hnorm_eq : (∑ m ∈ Icc M₁ M₂, ‖inner m‖ ^ 2) =
        ‖((∑ m ∈ Icc M₁ M₂, ‖inner m‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    rw [hnorm_eq, hsumC]
    have hbox_sub : Icc (V + 1) K ×ˢ Icc (V + 1) K ⊆ Icc 1 K ×ˢ Icc 1 K :=
      Finset.product_subset_product (Icc_subset_Icc (by omega) le_rfl) (Icc_subset_Icc (by omega) le_rfl)
    calc ‖∑ p ∈ Icc (V + 1) K ×ˢ Icc (V + 1) K, c p.1 * conj (c p.2) *
            ∑ m ∈ Icc M₁ (upperM p.1 p.2),
              ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((p.1 : ℝ) - (p.2 : ℝ))) * (m : ℝ))‖
        ≤ ∑ p ∈ Icc (V + 1) K ×ˢ Icc (V + 1) K,
            ‖c p.1 * conj (c p.2) *
              ∑ m ∈ Icc M₁ (upperM p.1 p.2),
                ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((p.1 : ℝ) - (p.2 : ℝ))) * (m : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Icc 1 K ×ˢ Icc 1 K,
            B_c ^ 2 * ‖∑ m ∈ Icc M₁ (upperM p.1 p.2),
              ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((p.1 : ℝ) - (p.2 : ℝ))) * (m : ℝ))‖ := by
          refine (Finset.sum_le_sum (fun p hp => ?_)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hbox_sub (fun _ _ _ => by positivity))
          rw [norm_mul, norm_mul, Complex.norm_conj]
          have h1 := hc p.1 (mem_product.mp (hbox_sub hp)).1
          have h2 := hc p.2 (mem_product.mp (hbox_sub hp)).2
          have hprod : ‖c p.1‖ * ‖c p.2‖ ≤ B_c ^ 2 := by
            rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) hBc_nn
          exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      _ = B_c ^ 2 * ∑ p ∈ Icc 1 K ×ˢ Icc 1 K,
            ‖∑ m ∈ Icc M₁ (upperM p.1 p.2),
              ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((p.1 : ℝ) - (p.2 : ℝ))) * (m : ℝ))‖ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ B_c ^ 2 * (2 * (M : ℝ) * (K : ℝ) + J) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B_c)
          rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 K ×ˢ Icc 1 K) (fun p => p.1 = p.2)]
          have hoff_eq : (Icc 1 K ×ˢ Icc 1 K).filter (fun p => ¬ p.1 = p.2) = Off := rfl
          rw [hoff_eq]
          refine add_le_add ?_ le_rfl
          have hdiag_le : (∑ p ∈ (Icc 1 K ×ˢ Icc 1 K).filter (fun p => p.1 = p.2),
                ‖∑ m ∈ Icc M₁ (upperM p.1 p.2),
                  ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((p.1 : ℝ) - (p.2 : ℝ))) * (m : ℝ))‖) ≤
              ∑ _p ∈ (Icc 1 K ×ˢ Icc 1 K).filter (fun p => p.1 = p.2), (2 * (M : ℝ)) := by
            refine Finset.sum_le_sum (fun p _ => ?_)
            calc ‖∑ m ∈ Icc M₁ (upperM p.1 p.2),
                    ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((p.1 : ℝ) - (p.2 : ℝ))) * (m : ℝ))‖
                ≤ ∑ m ∈ Icc M₁ (upperM p.1 p.2),
                    ‖ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((p.1 : ℝ) - (p.2 : ℝ))) * (m : ℝ))‖ := norm_sum_le _ _
              _ = ((Icc M₁ (upperM p.1 p.2)).card : ℝ) := by simp [norm_ePhase]
              _ ≤ ((Icc M₁ M₂).card : ℝ) := by
                  exact_mod_cast card_le_card (Icc_subset_Icc le_rfl (min_le_left _ _))
              _ ≤ 2 * (M : ℝ) := hcardM
          refine hdiag_le.trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hdiag_card : ((Icc 1 K ×ˢ Icc 1 K).filter (fun p => p.1 = p.2)).card ≤ K := by
            have hbij : ((Icc 1 K ×ˢ Icc 1 K).filter (fun p => p.1 = p.2)).card = (Icc 1 K).card := by
              refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
              · intro p hp; exact (mem_product.mp (mem_filter.mp hp).1).1
              · intro p hp q hq heq
                have hp' := (mem_filter.mp hp).2
                have hq' := (mem_filter.mp hq).2
                exact Prod.ext heq (hp'.symm.trans (heq.trans hq'))
              · intro k hk
                exact ⟨(k, k), mem_filter.mpr ⟨mem_product.mpr ⟨hk, hk⟩, rfl⟩, rfl⟩
            simp [hbij, Nat.card_Icc]
          have hcardK : (((Icc 1 K ×ˢ Icc 1 K).filter (fun p => p.1 = p.2)).card : ℝ) ≤ (K : ℝ) := by
            exact_mod_cast hdiag_card
          nlinarith
  
  have hJ_sq : J ^ 2 ≤
      2 * (K : ℝ) ^ 4 * (M : ℝ) +
      40 * (K : ℝ) ^ 2 * C_d ^ 2 * ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
        (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
    have hcs2 := huaLinear_finset_sq_sum_le_card_mul_sum_sq Off
      (fun p => ‖∑ m ∈ Icc M₁ (upperM p.1 p.2),
        ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((p.1 : ℝ) - (p.2 : ℝ))) * (m : ℝ))‖)
    have hOff_card : (Off.card : ℝ) ≤ (K : ℝ) ^ 2 := by
      have h1 : Off.card ≤ (Icc 1 K ×ˢ Icc 1 K).card := card_filter_le _ _
      have h2 : (Icc 1 K ×ˢ Icc 1 K).card = K ^ 2 := by simp [card_product, Nat.card_Icc, sq]
      exact_mod_cast h1.trans_eq h2
    have hcs2' : J ^ 2 ≤ (K : ℝ) ^ 2 * ∑ p ∈ Off,
        ‖∑ m ∈ Icc M₁ (upperM p.1 p.2),
          ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((p.1 : ℝ) - (p.2 : ℝ))) * (m : ℝ))‖ ^ 2 :=
      hcs2.trans (mul_le_mul_of_nonneg_right hOff_card (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    let diffSq : ℕ × ℕ → ℕ := fun p => (max p.1 p.2) ^ 2 - (min p.1 p.2) ^ 2
    have hweyl_p : ∀ p ∈ Off,
        ‖∑ m ∈ Icc M₁ (upperM p.1 p.2),
          ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((p.1 : ℝ) - (p.2 : ℝ))) * (m : ℝ))‖ ^ 2 ≤
        2 * (M : ℝ) +
          2 * ∑ h ∈ Icc 1 (2 * M), distBound (2 * (M : ℝ)) (α * ((2 * diffSq p * h : ℕ) : ℝ)) := by
      intro p _
      have hrew : (∑ m ∈ Icc M₁ (upperM p.1 p.2),
            ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((p.1 : ℝ) - (p.2 : ℝ))) * (m : ℝ))) =
          ∑ m ∈ Icc M₁ (upperM p.1 p.2),
            ePhase ((α * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2)) * (m : ℝ) ^ 2 + (γ * ((p.1 : ℝ) - (p.2 : ℝ))) * (m : ℝ)) := by
        refine Finset.sum_congr rfl (fun m _ => by congr 1; ring)
      rw [hrew]
      have hw := weyl_quad_linear_sum_sq_le M₁ (upperM p.1 p.2) (α * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2)) (γ * ((p.1:ℝ)-(p.2:ℝ)))
      have hcard_le : ((Icc M₁ (upperM p.1 p.2)).card : ℝ) ≤ 2 * (M : ℝ) :=
        (by exact_mod_cast card_le_card (Icc_subset_Icc le_rfl (min_le_left _ _)) :
          ((Icc M₁ (upperM p.1 p.2)).card : ℝ) ≤ ((Icc M₁ M₂).card : ℝ)).trans hcardM
      have hsub_h : Icc 1 (upperM p.1 p.2 - M₁) ⊆ Icc 1 (2 * M) := by
        refine Icc_subset_Icc le_rfl ?_
        have h1 : upperM p.1 p.2 ≤ M₂ := min_le_left _ _
        omega
      have hsum_h : (∑ h ∈ Icc 1 (upperM p.1 p.2 - M₁),
            distBound ((Icc M₁ (upperM p.1 p.2)).card : ℝ)
              (2 * (α * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2)) * (h : ℝ))) ≤
          ∑ h ∈ Icc 1 (2 * M), distBound (2 * (M : ℝ)) (α * ((2 * diffSq p * h : ℕ) : ℝ)) := by
        calc _ ≤ ∑ h ∈ Icc 1 (upperM p.1 p.2 - M₁),
                distBound (2 * (M : ℝ)) (α * ((2 * diffSq p * h : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum (fun h _ => ?_)
              have hdb_eq : distBound (2 * (M : ℝ)) (2 * (α * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2)) * (h : ℝ)) =
                  distBound (2 * (M : ℝ)) (α * ((2 * diffSq p * h : ℕ) : ℝ)) := by
                rcases le_total p.1 p.2 with hle | hge
                · have hds : (diffSq p : ℝ) = (p.2 : ℝ) ^ 2 - (p.1 : ℝ) ^ 2 := by
                    dsimp only [diffSq]
                    rw [max_eq_right hle, min_eq_left hle, Nat.cast_sub (Nat.pow_le_pow_left hle 2)]
                    push_cast; rfl
                  have hneg : 2 * (α * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2)) * (h : ℝ) =
                      -(α * ((2 * diffSq p * h : ℕ) : ℝ)) := by
                    push_cast; rw [hds]; ring
                  rw [hneg, distBound_neg]
                · have hds : (diffSq p : ℝ) = (p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2 := by
                    dsimp only [diffSq]
                    rw [max_eq_left hge, min_eq_right hge, Nat.cast_sub (Nat.pow_le_pow_left hge 2)]
                    push_cast; rfl
                  have hpos : 2 * (α * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2)) * (h : ℝ) =
                      α * ((2 * diffSq p * h : ℕ) : ℝ) := by
                    push_cast; rw [hds]; ring
                  rw [hpos]
              rw [← hdb_eq]
              exact distBound_mono_left hcard_le _
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_h
              (fun _ _ _ => distBound_nonneg (by positivity) _)
      linarith
    have hsum_Off : (∑ p ∈ Off,
          ‖∑ m ∈ Icc M₁ (upperM p.1 p.2),
            ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2) + (γ * ((p.1 : ℝ) - (p.2 : ℝ))) * (m : ℝ))‖ ^ 2) ≤
        2 * (K : ℝ) ^ 2 * (M : ℝ) +
          2 * ∑ p ∈ Off, ∑ h ∈ Icc 1 (2 * M),
            distBound (2 * (M : ℝ)) (α * ((2 * diffSq p * h : ℕ) : ℝ)) := by
      calc _ ≤ ∑ p ∈ Off, (2 * (M : ℝ) +
                2 * ∑ h ∈ Icc 1 (2 * M), distBound (2 * (M : ℝ)) (α * ((2 * diffSq p * h : ℕ) : ℝ))) :=
            Finset.sum_le_sum hweyl_p
        _ = (Off.card : ℝ) * (2 * (M : ℝ)) +
              2 * ∑ p ∈ Off, ∑ h ∈ Icc 1 (2 * M),
                distBound (2 * (M : ℝ)) (α * ((2 * diffSq p * h : ℕ) : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        _ ≤ 2 * (K : ℝ) ^ 2 * (M : ℝ) + _ := by
            have := mul_le_mul_of_nonneg_right hOff_card (show 0 ≤ 2 * (M : ℝ) by positivity)
            linarith
    
    let Triples := Off ×ˢ Icc 1 (2 * M)
    let ψ : (ℕ × ℕ) × ℕ → ℕ := fun x => 2 * diffSq x.1 * x.2
    have hmaps : ∀ x ∈ Triples, ψ x ∈ Icc 1 (4 * K ^ 2 * M) := by
      intro x hx
      obtain ⟨hp, hh⟩ := mem_product.mp hx
      obtain ⟨hbox, hne⟩ := mem_filter.mp hp
      obtain ⟨hk1, hk2⟩ := mem_product.mp hbox
      obtain ⟨hh1, hh2M⟩ := mem_Icc.mp hh
      have hmin_lt : min x.1.1 x.1.2 < max x.1.1 x.1.2 := by
        rcases lt_or_gt_of_ne hne with h | h
        · rw [min_eq_left h.le, max_eq_right h.le]; exact h
        · rw [min_eq_right h.le, max_eq_left h.le]; exact h
      have hmax_le : max x.1.1 x.1.2 ≤ K := max_le (mem_Icc.mp hk1).2 (mem_Icc.mp hk2).2
      have hds_pos : 1 ≤ diffSq x.1 := by
        dsimp only [diffSq]
        have : (min x.1.1 x.1.2) ^ 2 < (max x.1.1 x.1.2) ^ 2 := Nat.pow_lt_pow_left hmin_lt (by norm_num)
        omega
      have hds_le : diffSq x.1 ≤ K ^ 2 := (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hmax_le 2)
      refine mem_Icc.mpr ⟨by dsimp only [ψ]; nlinarith, ?_⟩
      dsimp only [ψ]
      calc 2 * diffSq x.1 * x.2 ≤ 2 * K ^ 2 * (2 * M) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hds_le) hh2M
        _ = 4 * K ^ 2 * M := by ring
    have hfiber : ∀ r ∈ Icc 1 (4 * K ^ 2 * M),
        ((Triples.filter (fun x => ψ x = r)).card : ℝ) ≤ 2 * C_d ^ 2 := by
      intro r hr
      have hr0 : r ≠ 0 := by have := (mem_Icc.mp hr).1; omega
      let enc : (ℕ × ℕ) × ℕ → Bool × ℕ × ℕ :=
        fun x => (decide (x.1.1 < x.1.2), x.2, max x.1.1 x.1.2 - min x.1.1 x.1.2)
      have hinj : Set.InjOn enc ((Triples.filter (fun x => ψ x = r)) : Set ((ℕ × ℕ) × ℕ)) := by
        intro x hx y hy heq
        have hx_r : 2 * diffSq x.1 * x.2 = r := (mem_filter.mp hx).2
        have hy_r : 2 * diffSq y.1 * y.2 = r := (mem_filter.mp hy).2
        have hx_ne : x.1.1 ≠ x.1.2 := (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).1).2
        have hy_ne : y.1.1 ≠ y.1.2 := (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).1).2
        have hx_h : 1 ≤ x.2 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hx).1).2).1
        have hbool : decide (x.1.1 < x.1.2) = decide (y.1.1 < y.1.2) := congrArg Prod.fst heq
        have hh_eq : x.2 = y.2 := congrArg (fun z => z.2.1) heq
        have hd_eq : max x.1.1 x.1.2 - min x.1.1 x.1.2 = max y.1.1 y.1.2 - min y.1.1 y.1.2 :=
          congrArg (fun z => z.2.2) heq
        have hds_eq : diffSq x.1 = diffSq y.1 := by
          have h1 : 2 * x.2 * diffSq x.1 = 2 * x.2 * diffSq y.1 := by
            calc 2 * x.2 * diffSq x.1 = 2 * diffSq x.1 * x.2 := by ring
              _ = r := hx_r
              _ = 2 * diffSq y.1 * y.2 := hy_r.symm
              _ = 2 * x.2 * diffSq y.1 := by rw [hh_eq]; ring
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * x.2) h1
        have hxmin_lt : min x.1.1 x.1.2 < max x.1.1 x.1.2 := by
          rcases lt_or_gt_of_ne hx_ne with h | h
          · rw [min_eq_left h.le, max_eq_right h.le]; exact h
          · rw [min_eq_right h.le, max_eq_left h.le]; exact h
        have hymin_lt : min y.1.1 y.1.2 < max y.1.1 y.1.2 := by
          rcases lt_or_gt_of_ne hy_ne with h | h
          · rw [min_eq_left h.le, max_eq_right h.le]; exact h
          · rw [min_eq_right h.le, max_eq_left h.le]; exact h
        have hxfac : (max x.1.1 x.1.2 - min x.1.1 x.1.2) * (max x.1.1 x.1.2 + min x.1.1 x.1.2) = diffSq x.1 := by
          dsimp only [diffSq]
          zify [hxmin_lt.le, Nat.pow_le_pow_left hxmin_lt.le 2]; ring
        have hyfac : (max y.1.1 y.1.2 - min y.1.1 y.1.2) * (max y.1.1 y.1.2 + min y.1.1 y.1.2) = diffSq y.1 := by
          dsimp only [diffSq]
          zify [hymin_lt.le, Nat.pow_le_pow_left hymin_lt.le 2]; ring
        have hsum_eq : max x.1.1 x.1.2 + min x.1.1 x.1.2 = max y.1.1 y.1.2 + min y.1.1 y.1.2 := by
          apply Nat.eq_of_mul_eq_mul_left (show 0 < max x.1.1 x.1.2 - min x.1.1 x.1.2 by omega)
          rw [hxfac, hds_eq, ← hyfac, hd_eq]
        have hmax_eq : max x.1.1 x.1.2 = max y.1.1 y.1.2 := by omega
        have hmin_eq : min x.1.1 x.1.2 = min y.1.1 y.1.2 := by omega
        have hp_eq : x.1 = y.1 := by
          by_cases hxlt : x.1.1 < x.1.2
          · have hylt : y.1.1 < y.1.2 := by
              have : decide (y.1.1 < y.1.2) = true := by rw [← hbool, decide_eq_true_iff]; exact hxlt
              exact of_decide_eq_true this
            rw [max_eq_right hxlt.le, max_eq_right hylt.le] at hmax_eq
            rw [min_eq_left hxlt.le, min_eq_left hylt.le] at hmin_eq
            exact Prod.ext hmin_eq hmax_eq
          · have hylt : ¬ y.1.1 < y.1.2 := by
              have : decide (y.1.1 < y.1.2) = false := by rw [← hbool, decide_eq_false_iff_not]; exact hxlt
              exact of_decide_eq_false this
            have hxgt : x.1.2 ≤ x.1.1 := by omega
            have hygt : y.1.2 ≤ y.1.1 := by omega
            rw [max_eq_left hxgt, max_eq_left hygt] at hmax_eq
            rw [min_eq_right hxgt, min_eq_right hygt] at hmin_eq
            exact Prod.ext hmax_eq hmin_eq
        exact Prod.ext hp_eq hh_eq
      have hsub : (Triples.filter (fun x => ψ x = r)).image enc ⊆
          ({true, false} : Finset Bool) ×ˢ (r.divisors ×ˢ r.divisors) := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        have hx_r : 2 * diffSq x.1 * x.2 = r := (mem_filter.mp hx).2
        have hx_ne : x.1.1 ≠ x.1.2 := (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).1).2
        have hxmin_lt : min x.1.1 x.1.2 < max x.1.1 x.1.2 := by
          rcases lt_or_gt_of_ne hx_ne with h | h
          · rw [min_eq_left h.le, max_eq_right h.le]; exact h
          · rw [min_eq_right h.le, max_eq_left h.le]; exact h
        have hxfac : (max x.1.1 x.1.2 - min x.1.1 x.1.2) * (max x.1.1 x.1.2 + min x.1.1 x.1.2) = diffSq x.1 := by
          dsimp only [diffSq]
          zify [hxmin_lt.le, Nat.pow_le_pow_left hxmin_lt.le 2]; ring
        refine mem_product.mpr ⟨by cases decide (x.1.1 < x.1.2) <;> simp, mem_product.mpr ⟨?_, ?_⟩⟩
        · exact Nat.mem_divisors.mpr ⟨⟨2 * diffSq x.1, by rw [← hx_r]; ring⟩, hr0⟩
        · exact Nat.mem_divisors.mpr ⟨⟨2 * (max x.1.1 x.1.2 + min x.1.1 x.1.2) * x.2, by
            rw [← hx_r, ← hxfac]; ring⟩, hr0⟩
      have hcard_le : (Triples.filter (fun x => ψ x = r)).card ≤ 2 * r.divisors.card ^ 2 := by
        rw [← card_image_of_injOn hinj]
        refine (card_le_card hsub).trans ?_
        simp [card_product, sq]
      calc ((Triples.filter (fun x => ψ x = r)).card : ℝ)
          ≤ 2 * (r.divisors.card : ℝ) ^ 2 := by exact_mod_cast hcard_le
        _ ≤ 2 * C_d ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (hCd r hr) 2) (by norm_num)
    have htriple_bd : (∑ p ∈ Off, ∑ h ∈ Icc 1 (2 * M),
          distBound (2 * (M : ℝ)) (α * ((2 * diffSq p * h : ℕ) : ℝ))) ≤
        10 * C_d ^ 2 * ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
          (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
      have hprod : (∑ p ∈ Off, ∑ h ∈ Icc 1 (2 * M),
            distBound (2 * (M : ℝ)) (α * ((2 * diffSq p * h : ℕ) : ℝ))) =
          ∑ x ∈ Triples, distBound (2 * (M : ℝ)) (α * (ψ x : ℝ)) := by
        symm
        exact Finset.sum_product _ _ _
      rw [hprod, ← Finset.sum_fiberwise_of_maps_to hmaps]
      have hstep : (∑ r ∈ Icc 1 (4 * K ^ 2 * M), ∑ x ∈ Triples.filter (fun x => ψ x = r),
            distBound (2 * (M : ℝ)) (α * (ψ x : ℝ))) ≤
          (2 * C_d ^ 2) * ∑ r ∈ Icc (1 : ℕ) (4 * K ^ 2 * M), distBound (2 * (M : ℝ)) (α * (r : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun r hr => ?_)
        have hcongr : ∀ x ∈ Triples.filter (fun x => ψ x = r),
            distBound (2 * (M : ℝ)) (α * (ψ x : ℝ)) = distBound (2 * (M : ℝ)) (α * (r : ℝ)) :=
          fun x hx => by rw [(mem_filter.mp hx).2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hfiber r hr) (distBound_nonneg (by positivity) _)
      refine hstep.trans ?_
      have hbd := sum_distBound_le q a hq hcop α happrox (4 * K ^ 2 * M) (2 * (M : ℝ)) (by positivity)
      have hcast : ((4 * K ^ 2 * M : ℕ) : ℝ) = 4 * (K : ℝ) ^ 2 * (M : ℝ) := by push_cast; ring
      rw [hcast] at hbd
      calc (2 * C_d ^ 2) * ∑ r ∈ Icc (1 : ℕ) (4 * K ^ 2 * M), distBound (2 * (M : ℝ)) (α * (r : ℝ))
          ≤ (2 * C_d ^ 2) * (5 * ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
              (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = 10 * C_d ^ 2 * ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
              (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) := by ring
    have hbd_nonneg : 0 ≤ (K : ℝ) ^ 2 * C_d ^ 2 * ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
        (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
      have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
      positivity
    calc J ^ 2 ≤ (K : ℝ) ^ 2 * (2 * (K : ℝ) ^ 2 * (M : ℝ) +
            2 * (10 * C_d ^ 2 * ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
              (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))))) :=
          hcs2'.trans (mul_le_mul_of_nonneg_left
            (hsum_Off.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left htriple_bd (by norm_num))))
            (sq_nonneg _))
      _ = 2 * (K : ℝ) ^ 4 * (M : ℝ) +
            20 * (K : ℝ) ^ 2 * C_d ^ 2 * ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
              (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) := by ring
      _ ≤ 2 * (K : ℝ) ^ 4 * (M : ℝ) +
            40 * (K : ℝ) ^ 2 * C_d ^ 2 * ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
              (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) := by linarith
  
  have hS2 : ‖S‖ ^ 2 ≤ (2 * (M : ℝ) * B_w ^ 2 * B_c ^ 2) * (2 * (M : ℝ) * (K : ℝ) + J) := by
    calc ‖S‖ ^ 2 ≤ (2 * (M : ℝ) * B_w ^ 2) * (B_c ^ 2 * (2 * (M : ℝ) * (K : ℝ) + J)) :=
          hcs1.trans (mul_le_mul_of_nonneg_left hsum_inner (by positivity))
      _ = _ := by ring
  have hS4 : ‖S‖ ^ 4 ≤ (2 * (M : ℝ) * B_w ^ 2 * B_c ^ 2) ^ 2 * (2 * (2 * (M : ℝ) * (K : ℝ)) ^ 2 + 2 * J ^ 2) := by
    have hpow := pow_le_pow_left₀ (sq_nonneg ‖S‖) hS2 2
    have hsq4 : (‖S‖ ^ 2) ^ 2 = ‖S‖ ^ 4 := by ring
    rw [hsq4, mul_pow] at hpow
    have hadd_sq : (2 * (M : ℝ) * (K : ℝ) + J) ^ 2 ≤ 2 * (2 * (M : ℝ) * (K : ℝ)) ^ 2 + 2 * J ^ 2 := by
      nlinarith [sq_nonneg (2 * (M : ℝ) * (K : ℝ) - J)]
    exact hpow.trans (mul_le_mul_of_nonneg_left hadd_sq (sq_nonneg _))
  calc ‖S‖ ^ 4
      ≤ (2 * (M : ℝ) * B_w ^ 2 * B_c ^ 2) ^ 2 * (2 * (2 * (M : ℝ) * (K : ℝ)) ^ 2 + 2 * J ^ 2) := hS4
    _ = 8 * (M : ℝ) ^ 2 * B_w ^ 4 * B_c ^ 4 * (4 * (M : ℝ) ^ 2 * (K : ℝ) ^ 2 + J ^ 2) := by ring
    _ ≤ 8 * (M : ℝ) ^ 2 * B_w ^ 4 * B_c ^ 4 *
          (4 * (M : ℝ) ^ 2 * (K : ℝ) ^ 2 +
            (2 * (K : ℝ) ^ 4 * (M : ℝ) +
             40 * (K : ℝ) ^ 2 * C_d ^ 2 * ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
               (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ_sq) (by positivity)
    _ = _ := by ring

end
end Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
end
