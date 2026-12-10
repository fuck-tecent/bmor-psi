import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.WeylVaughan

namespace Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate

noncomputable section

/-! ## Elementary Cauchy-Schwarz and Logarithm-Power Helpers -/

private lemma finset_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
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

private lemma log_le_rpow_div {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    Real.log x ≤ x ^ ε / ε := by
  have h1 : ε * Real.log x = Real.log (x ^ ε) := (Real.log_rpow hx ε).symm
  have h2 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  rw [le_div_iff₀ hε]
  linarith

/-! ## Type-I Quadratic Exponential Sum Bounds -/

lemma typeI_quad_bound (P M : ℕ) (hP : 1 ≤ P) (_hM : 1 ≤ M) (hMP : M ≤ P)
    (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (hcop : Int.gcd a q = 1)
    (α : ℝ) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (A B : ℕ → ℕ) (hAB : ∀ m ∈ Icc 1 M, 1 ≤ A m ∧ B m ≤ P / m)
    (C_d : ℝ) (hCd_nn : 0 ≤ C_d) (hCd : ∀ r ∈ Icc 1 (2 * M * P), (r.divisors.card : ℝ) ≤ C_d) :
    (∑ m ∈ Icc 1 M, ‖∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖) ^ 2 ≤
      (M : ℝ) * ((P : ℝ) * (1 + Real.log (P : ℝ)) +
        10 * C_d * ((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
          ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hcs := finset_sq_sum_le_card_mul_sum_sq (Icc 1 M)
    (fun m => ‖∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖)
  have hcardM : ((Icc 1 M).card : ℝ) = (M : ℝ) := by simp [Nat.card_Icc]
  rw [hcardM] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M))
  have hweyl_m : ∀ m ∈ Icc 1 M,
      ‖∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖ ^ 2 ≤
        (P : ℝ) / (m : ℝ) +
          2 * ∑ h ∈ Icc 1 (P / m), distBound (P : ℝ) (α * ((2 * m ^ 2 * h : ℕ) : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hA1 : 1 ≤ A m := (hAB m hm).1
    have hBP : B m ≤ P / m := (hAB m hm).2
    have hrew : (∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)) =
        ∑ k ∈ Icc (A m) (B m), ePhase ((α * (m : ℝ) ^ 2) * (k : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      congr 1; push_cast; ring
    rw [hrew]
    have hw := weyl_quad_sum_sq_le (A m) (B m) (α * (m : ℝ) ^ 2)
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
  have hsum_split : (∑ m ∈ Icc 1 M, ‖∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖ ^ 2) ≤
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
  -- Group double sum by r = 2 * m^2 * h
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

private lemma sum_log_mul_eq_abel (K : ℕ) (z : ℕ → ℂ) :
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

/-! ## Type-II Dyadic Bilinear Quadratic Exponential Sum Bound -/

lemma typeII_dyadic_bound (P M₁ M₂ M V : ℕ)
    (hM : 1 ≤ M) (hM1 : M ≤ M₁) (hM2 : M₂ ≤ 2 * M) (_hM2P : M₂ ≤ P) (hV : 1 ≤ V)
    (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (hcop : Int.gcd a q = 1)
    (α : ℝ) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (w c : ℕ → ℂ) (B_w B_c C_d : ℝ) (_hBw_nn : 0 ≤ B_w) (hBc_nn : 0 ≤ B_c) (_hCd_nn : 0 ≤ C_d)
    (hw : ∀ m ∈ Icc M₁ M₂, ‖w m‖ ≤ B_w)
    (hc : ∀ k ∈ Icc 1 (P / M), ‖c k‖ ≤ B_c)
    (hCd : ∀ r ∈ Icc 1 (4 * (P / M) ^ 2 * M), (r.divisors.card : ℝ) ≤ C_d) :
    let K := P / M
    ‖∑ m ∈ Icc M₁ M₂, w m * ∑ k ∈ Icc (V + 1) (P / m),
        c k * ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖ ^ 4 ≤
      8 * (M : ℝ) ^ 2 * B_w ^ 4 * B_c ^ 4 *
        (4 * (M : ℝ) ^ 2 * (K : ℝ) ^ 2 +
         2 * (K : ℝ) ^ 4 * (M : ℝ) +
         40 * (K : ℝ) ^ 2 * C_d ^ 2 * ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
           (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
  intro K
  let S : ℂ := ∑ m ∈ Icc M₁ M₂, w m * ∑ k ∈ Icc (V + 1) (P / m),
    c k * ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)
  have hcardM_nat : (Icc M₁ M₂).card ≤ 2 * M := by rw [Nat.card_Icc]; omega
  have hcardM : ((Icc M₁ M₂).card : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hcardM_nat
  -- Step 1: First Cauchy-Schwarz over m
  let inner : ℕ → ℂ := fun m => ∑ k ∈ Icc (V + 1) (P / m), c k * ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)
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
    have hcs := finset_sq_sum_le_card_mul_sum_sq (Icc M₁ M₂) (fun m => ‖inner m‖)
    calc ‖S‖ ^ 2 ≤ B_w ^ 2 * (∑ m ∈ Icc M₁ M₂, ‖inner m‖) ^ 2 := hsq
      _ ≤ B_w ^ 2 * (((Icc M₁ M₂).card : ℝ) * ∑ m ∈ Icc M₁ M₂, ‖inner m‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg B_w)
      _ ≤ B_w ^ 2 * ((2 * (M : ℝ)) * ∑ m ∈ Icc M₁ M₂, ‖inner m‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcardM (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
            (sq_nonneg B_w)
      _ = (2 * (M : ℝ) * B_w ^ 2) * ∑ m ∈ Icc M₁ M₂, ‖inner m‖ ^ 2 := by ring
  -- Step 2: Expand sum_m ‖inner m‖^2 and swap with (k₁, k₂)
  let Off := (Icc 1 K ×ˢ Icc 1 K).filter (fun p => p.1 ≠ p.2)
  let upperM : ℕ → ℕ → ℕ := fun k₁ k₂ => min M₂ (min (P / k₁) (P / k₂))
  let J : ℝ := ∑ p ∈ Off, ‖∑ m ∈ Icc M₁ (upperM p.1 p.2),
      ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2))‖
  have hsum_inner : (∑ m ∈ Icc M₁ M₂, ‖inner m‖ ^ 2) ≤
      B_c ^ 2 * (2 * (M : ℝ) * (K : ℝ) + J) := by
    have hinner_sq : ∀ m ∈ Icc M₁ M₂,
        ((‖inner m‖ ^ 2 : ℝ) : ℂ) =
          ∑ k₁ ∈ Icc (V + 1) K, ∑ k₂ ∈ Icc (V + 1) K,
            if m ≤ upperM k₁ k₂ then
              c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2))
            else 0 := by
      intro m hm
      have hm1 : 1 ≤ m := (hM.trans hM1).trans (mem_Icc.mp hm).1
      have hmM2 : m ≤ M₂ := (mem_Icc.mp hm).2
      have hPmK : P / m ≤ K := Nat.div_le_div_left (hM1.trans (mem_Icc.mp hm).1) hM
      have h1 : ((‖inner m‖ ^ 2 : ℝ) : ℂ) = inner m * conj (inner m) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
      rw [h1]
      have hconj : conj (inner m) = ∑ k ∈ Icc (V + 1) (P / m),
          conj (c k) * ePhase (-(α * ((m * k : ℕ) : ℝ) ^ 2)) := by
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
            c k₁ * ePhase (α * ((m * k₁ : ℕ) : ℝ) ^ 2) *
              ∑ k₂ ∈ Icc (V + 1) (P / m), conj (c k₂) * ePhase (-(α * ((m * k₂ : ℕ) : ℝ) ^ 2))) =
          ∑ k₁ ∈ Icc (V + 1) (P / m), ∑ k₂ ∈ Icc (V + 1) (P / m),
            c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2)) := by
        refine Finset.sum_congr rfl (fun k₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k₂ _ => ?_)
        have hph : ePhase (α * ((m * k₁ : ℕ) : ℝ) ^ 2) * ePhase (-(α * ((m * k₂ : ℕ) : ℝ) ^ 2)) =
            ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2)) := by
          rw [← ePhase_add]; congr 1; push_cast; ring
        rw [← hph]; ring
      rw [hstep1]
      have hpad1 : (∑ k₁ ∈ Icc (V + 1) (P / m), ∑ k₂ ∈ Icc (V + 1) (P / m),
            c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2))) =
          ∑ k₁ ∈ Icc (V + 1) K, ∑ k₂ ∈ Icc (V + 1) K,
            if k₁ ≤ P / m ∧ k₂ ≤ P / m then
              c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2))
            else 0 := by
        have h1' : (∑ k₁ ∈ Icc (V + 1) (P / m), ∑ k₂ ∈ Icc (V + 1) (P / m),
              c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2))) =
            ∑ k₁ ∈ Icc (V + 1) K, if k₁ ≤ P / m then
              ∑ k₂ ∈ Icc (V + 1) (P / m),
                c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2))
            else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext k; simp only [mem_filter, mem_Icc]; omega
        rw [h1']
        refine Finset.sum_congr rfl (fun k₁ _ => ?_)
        by_cases hk1 : k₁ ≤ P / m
        · rw [ite_eq_left hk1]
          have h2' : (∑ k₂ ∈ Icc (V + 1) (P / m),
                c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2))) =
              ∑ k₂ ∈ Icc (V + 1) K, if k₂ ≤ P / m then
                c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2))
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
              ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2)) := by
      rw [Complex.ofReal_sum, Finset.sum_congr rfl hinner_sq, Finset.sum_comm]
      have hswap2 : (∑ k₁ ∈ Icc (V + 1) K, ∑ m ∈ Icc M₁ M₂, ∑ k₂ ∈ Icc (V + 1) K,
            if m ≤ upperM k₁ k₂ then
              c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2))
            else 0) =
          ∑ k₁ ∈ Icc (V + 1) K, ∑ k₂ ∈ Icc (V + 1) K, ∑ m ∈ Icc M₁ M₂,
            if m ≤ upperM k₁ k₂ then
              c k₁ * conj (c k₂) * ePhase (α * (((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) * (m : ℝ) ^ 2))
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
              ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2))‖
        ≤ ∑ p ∈ Icc (V + 1) K ×ˢ Icc (V + 1) K,
            ‖c p.1 * conj (c p.2) *
              ∑ m ∈ Icc M₁ (upperM p.1 p.2),
                ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2))‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Icc 1 K ×ˢ Icc 1 K,
            B_c ^ 2 * ‖∑ m ∈ Icc M₁ (upperM p.1 p.2),
              ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2))‖ := by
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
              ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2))‖ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ B_c ^ 2 * (2 * (M : ℝ) * (K : ℝ) + J) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B_c)
          rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 K ×ˢ Icc 1 K) (fun p => p.1 = p.2)]
          have hoff_eq : (Icc 1 K ×ˢ Icc 1 K).filter (fun p => ¬ p.1 = p.2) = Off := rfl
          rw [hoff_eq]
          refine add_le_add ?_ le_rfl
          have hdiag_le : (∑ p ∈ (Icc 1 K ×ˢ Icc 1 K).filter (fun p => p.1 = p.2),
                ‖∑ m ∈ Icc M₁ (upperM p.1 p.2),
                  ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2))‖) ≤
              ∑ _p ∈ (Icc 1 K ×ˢ Icc 1 K).filter (fun p => p.1 = p.2), (2 * (M : ℝ)) := by
            refine Finset.sum_le_sum (fun p _ => ?_)
            calc ‖∑ m ∈ Icc M₁ (upperM p.1 p.2),
                    ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2))‖
                ≤ ∑ m ∈ Icc M₁ (upperM p.1 p.2),
                    ‖ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2))‖ := norm_sum_le _ _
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
  -- Step 3: Bound J^2 via second Cauchy-Schwarz and Weyl differencing
  have hJ_sq : J ^ 2 ≤
      2 * (K : ℝ) ^ 4 * (M : ℝ) +
      40 * (K : ℝ) ^ 2 * C_d ^ 2 * ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
        (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
    have hcs2 := finset_sq_sum_le_card_mul_sum_sq Off
      (fun p => ‖∑ m ∈ Icc M₁ (upperM p.1 p.2),
        ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2))‖)
    have hOff_card : (Off.card : ℝ) ≤ (K : ℝ) ^ 2 := by
      have h1 : Off.card ≤ (Icc 1 K ×ˢ Icc 1 K).card := card_filter_le _ _
      have h2 : (Icc 1 K ×ˢ Icc 1 K).card = K ^ 2 := by simp [card_product, Nat.card_Icc, sq]
      exact_mod_cast h1.trans_eq h2
    have hcs2' : J ^ 2 ≤ (K : ℝ) ^ 2 * ∑ p ∈ Off,
        ‖∑ m ∈ Icc M₁ (upperM p.1 p.2),
          ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2))‖ ^ 2 :=
      hcs2.trans (mul_le_mul_of_nonneg_right hOff_card (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    let diffSq : ℕ × ℕ → ℕ := fun p => (max p.1 p.2) ^ 2 - (min p.1 p.2) ^ 2
    have hweyl_p : ∀ p ∈ Off,
        ‖∑ m ∈ Icc M₁ (upperM p.1 p.2),
          ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2))‖ ^ 2 ≤
        2 * (M : ℝ) +
          2 * ∑ h ∈ Icc 1 (2 * M), distBound (2 * (M : ℝ)) (α * ((2 * diffSq p * h : ℕ) : ℝ)) := by
      intro p _
      have hrew : (∑ m ∈ Icc M₁ (upperM p.1 p.2),
            ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2))) =
          ∑ m ∈ Icc M₁ (upperM p.1 p.2),
            ePhase ((α * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2)) * (m : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl (fun m _ => by congr 1; ring)
      rw [hrew]
      have hw := weyl_quad_sum_sq_le M₁ (upperM p.1 p.2) (α * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2))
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
            ePhase (α * (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * (m : ℝ) ^ 2))‖ ^ 2) ≤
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
    -- Group triple sum by r = 2 * diffSq p * h in Icc 1 (4 * K^2 * M)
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
  -- Step 4: Combine hcs1, hsum_inner, hJ_sq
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

/-! ## Minor-Arc Pointwise Power-Saving Bound and Integral Bound -/

private lemma minorArc_typeI_helper (P U q : ℕ) (a : ℤ) (α C_d C_log : ℝ)
    (hP1 : 1 ≤ P) (hP_pos : (0 : ℝ) < (P : ℝ)) (hP_ge1 : (1 : ℝ) ≤ (P : ℝ))
    (hUV_le_rpow : ((U * U : ℕ) : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 80)) (hUVP : U * U ≤ P)
    (hq1 : 1 ≤ q) (hqpos : (0 : ℝ) < (q : ℝ)) (hcop : Int.gcd a q = 1)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hq_ge : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32) ≤ (q : ℝ))
    (hq_le : (q : ℝ) ≤ 6 * (P : ℝ) ^ ((63 : ℝ) / 32))
    (hCd_ge1 : (1 : ℝ) ≤ C_d) (hClog_ge1 : (1 : ℝ) ≤ C_log)
    (hlogP : 1 + Real.log (P : ℝ) ≤ C_log * (P : ℝ) ^ ((1 : ℝ) / 5000))
    (hlogq : 1 + Real.log (q : ℝ) ≤ C_log * (P : ℝ) ^ ((1 : ℝ) / 5000))
    (hdiv_bound : ∀ r : ℕ, 1 ≤ r → r ≤ 4 * P ^ 2 →
      (r.divisors.card : ℝ) ≤ C_d * (P : ℝ) ^ ((1 : ℝ) / 5000))
    (M : ℕ) (hM1 : 1 ≤ M) (hMle : M ≤ U * U) (A B : ℕ → ℕ)
    (hAB : ∀ m ∈ Icc 1 M, 1 ≤ A m ∧ B m ≤ P / m) :
    (∑ m ∈ Icc 1 M, ‖∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖) ≤
      (Real.sqrt (1000 * C_d * C_log) + 1) * (P : ℝ) ^ ((998 : ℝ) / 1000) := by
  let C_I : ℝ := Real.sqrt (1000 * C_d * C_log) + 1
  have hCI_pos : 0 < C_I := by dsimp only [C_I]; positivity
  change _ ≤ C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)
  have hMP : M ≤ P := hMle.trans hUVP
  have hM_rpow : (M : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 80) :=
    (by exact_mod_cast hMle : (M : ℝ) ≤ ((U * U : ℕ) : ℝ)).trans hUV_le_rpow
  have hM2_rpow : (M : ℝ) ^ 2 ≤ (P : ℝ) ^ ((1 : ℝ) / 40) := by
    calc (M : ℝ) ^ 2 ≤ ((P : ℝ) ^ ((1 : ℝ) / 80)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg M) hM_rpow 2
      _ = (P : ℝ) ^ ((1 : ℝ) / 40) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hP_pos.le]; norm_num
  have h2MP_le : 2 * M * P ≤ 4 * P ^ 2 := by nlinarith only [hMP]
  have hsq := typeI_quad_bound P M hP1 hM1 hMP q a hq1 hcop α happrox
    A B hAB (C_d * (P : ℝ) ^ ((1 : ℝ) / 5000)) (by positivity)
    (fun r hr => hdiv_bound r (mem_Icc.mp hr).1 ((mem_Icc.mp hr).2.trans h2MP_le))
  -- Expand M * ((2MP/q + 1) * (P + q * (1 + log q))) into 4 clean terms
  have hexpand :
      (M : ℝ) * (((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
        ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) =
      2 * (M : ℝ) ^ 2 * (P : ℝ) ^ 2 / (q : ℝ) +
      2 * (M : ℝ) ^ 2 * (P : ℝ) * (1 + Real.log (q : ℝ)) +
      (M : ℝ) * (P : ℝ) +
      (M : ℝ) * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    field_simp [hqpos.ne']
    ring
  have ht1 : 2 * (M : ℝ) ^ 2 * (P : ℝ) ^ 2 / (q : ℝ) ≤
      4 * C_log * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) := by
    have hdiv : 2 * (M : ℝ) ^ 2 * (P : ℝ) ^ 2 / (q : ℝ) ≤ 4 * (P : ℝ) ^ ((319 : ℝ) / 160) := by
      rw [div_le_iff₀ hqpos]
      have hmul : (P : ℝ) ^ ((319 : ℝ) / 160) * (P : ℝ) ^ ((1 : ℝ) / 32) =
          (P : ℝ) ^ ((81 : ℝ) / 40) := by
        rw [← Real.rpow_add hP_pos]; norm_num
      have hM2P2 : (M : ℝ) ^ 2 * (P : ℝ) ^ 2 ≤ (P : ℝ) ^ ((81 : ℝ) / 40) := by
        calc (M : ℝ) ^ 2 * (P : ℝ) ^ 2
            ≤ (P : ℝ) ^ ((1 : ℝ) / 40) * (P : ℝ) ^ (2 : ℝ) := by
              rw [Real.rpow_two]; exact mul_le_mul_of_nonneg_right hM2_rpow (sq_nonneg _)
          _ = (P : ℝ) ^ ((81 : ℝ) / 40) := by rw [← Real.rpow_add hP_pos]; norm_num
      calc 2 * (M : ℝ) ^ 2 * (P : ℝ) ^ 2 ≤ 2 * (P : ℝ) ^ ((81 : ℝ) / 40) := by linarith
        _ = 4 * (P : ℝ) ^ ((319 : ℝ) / 160) * ((1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32)) := by
            rw [← hmul]; ring
        _ ≤ 4 * (P : ℝ) ^ ((319 : ℝ) / 160) * (q : ℝ) :=
            mul_le_mul_of_nonneg_left hq_ge (by positivity)
    have hexp : (P : ℝ) ^ ((319 : ℝ) / 160) ≤ (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) :=
      Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
    have hC1 : 4 * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) ≤
        4 * C_log * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) := by
      nlinarith only [hClog_ge1, Real.rpow_nonneg hP_pos.le ((319 : ℝ) / 160 + (1 : ℝ) / 5000)]
    linarith
  have ht2 : 2 * (M : ℝ) ^ 2 * (P : ℝ) * (1 + Real.log (q : ℝ)) ≤
      2 * C_log * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) := by
    have h1 : (M : ℝ) ^ 2 * (P : ℝ) ≤ (P : ℝ) ^ ((41 : ℝ) / 40) := by
      calc (M : ℝ) ^ 2 * (P : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 40) * (P : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hM2_rpow hP_pos.le
        _ = (P : ℝ) ^ ((41 : ℝ) / 40) := by rw [← Real.rpow_add hP_pos]; norm_num
    calc 2 * (M : ℝ) ^ 2 * (P : ℝ) * (1 + Real.log (q : ℝ))
        ≤ 2 * (P : ℝ) ^ ((41 : ℝ) / 40) * (C_log * (P : ℝ) ^ ((1 : ℝ) / 5000)) :=
          mul_le_mul (by linarith) hlogq (by positivity) (by positivity)
      _ = 2 * C_log * ((P : ℝ) ^ ((41 : ℝ) / 40) * (P : ℝ) ^ ((1 : ℝ) / 5000)) := by ring
      _ = 2 * C_log * (P : ℝ) ^ ((41 : ℝ) / 40 + (1 : ℝ) / 5000) := by rw [← Real.rpow_add hP_pos]
      _ ≤ 2 * C_log * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)) (by positivity)
  have ht3 : (M : ℝ) * (P : ℝ) ≤
      C_log * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) := by
    have h1 : (M : ℝ) * (P : ℝ) ≤ (P : ℝ) ^ ((81 : ℝ) / 80) := by
      calc (M : ℝ) * (P : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 80) * (P : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hM_rpow hP_pos.le
        _ = (P : ℝ) ^ ((81 : ℝ) / 80) := by rw [← Real.rpow_add hP_pos]; norm_num
    have h2 : (P : ℝ) ^ ((81 : ℝ) / 80) ≤ (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) :=
      Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
    nlinarith only [h1, h2, hClog_ge1, Real.rpow_nonneg hP_pos.le ((319 : ℝ) / 160 + (1 : ℝ) / 5000)]
  have ht4 : (M : ℝ) * (q : ℝ) * (1 + Real.log (q : ℝ)) ≤
      6 * C_log * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) := by
    have h1 : (M : ℝ) * (q : ℝ) ≤ 6 * (P : ℝ) ^ ((317 : ℝ) / 160) := by
      calc (M : ℝ) * (q : ℝ)
          ≤ (P : ℝ) ^ ((1 : ℝ) / 80) * (6 * (P : ℝ) ^ ((63 : ℝ) / 32)) :=
            mul_le_mul hM_rpow hq_le hqpos.le (by positivity)
        _ = 6 * ((P : ℝ) ^ ((1 : ℝ) / 80) * (P : ℝ) ^ ((63 : ℝ) / 32)) := by ring
        _ = 6 * (P : ℝ) ^ ((317 : ℝ) / 160) := by rw [← Real.rpow_add hP_pos]; norm_num
    calc (M : ℝ) * (q : ℝ) * (1 + Real.log (q : ℝ))
        ≤ (6 * (P : ℝ) ^ ((317 : ℝ) / 160)) * (C_log * (P : ℝ) ^ ((1 : ℝ) / 5000)) :=
          mul_le_mul h1 hlogq (by positivity) (by positivity)
      _ = 6 * C_log * ((P : ℝ) ^ ((317 : ℝ) / 160) * (P : ℝ) ^ ((1 : ℝ) / 5000)) := by ring
      _ = 6 * C_log * (P : ℝ) ^ ((317 : ℝ) / 160 + (1 : ℝ) / 5000) := by rw [← Real.rpow_add hP_pos]
      _ ≤ 6 * C_log * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)) (by positivity)
  have hsum4 :
      (M : ℝ) * (((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
        ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) ≤
      13 * C_log * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000) := by
    rw [hexpand]; linarith
  have hdiag_t : (M : ℝ) * ((P : ℝ) * (1 + Real.log (P : ℝ))) ≤
      C_d * C_log * (P : ℝ) ^ ((1996 : ℝ) / 1000) := by
    have h1 : (M : ℝ) * (P : ℝ) ≤ (P : ℝ) ^ ((81 : ℝ) / 80) := by
      calc (M : ℝ) * (P : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 80) * (P : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hM_rpow hP_pos.le
        _ = (P : ℝ) ^ ((81 : ℝ) / 80) := by rw [← Real.rpow_add hP_pos]; norm_num
    calc (M : ℝ) * ((P : ℝ) * (1 + Real.log (P : ℝ)))
        = ((M : ℝ) * (P : ℝ)) * (1 + Real.log (P : ℝ)) := by ring
      _ ≤ (P : ℝ) ^ ((81 : ℝ) / 80) * (C_log * (P : ℝ) ^ ((1 : ℝ) / 5000)) :=
          mul_le_mul h1 hlogP (by positivity) (by positivity)
      _ = C_log * ((P : ℝ) ^ ((81 : ℝ) / 80) * (P : ℝ) ^ ((1 : ℝ) / 5000)) := by ring
      _ = C_log * (P : ℝ) ^ ((81 : ℝ) / 80 + (1 : ℝ) / 5000) := by rw [← Real.rpow_add hP_pos]
      _ ≤ C_log * (P : ℝ) ^ ((1996 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)) (by positivity)
      _ ≤ C_d * C_log * (P : ℝ) ^ ((1996 : ℝ) / 1000) := by
          have hnn_d : 0 ≤ C_log * (P : ℝ) ^ ((1996 : ℝ) / 1000) := by positivity
          nlinarith only [hCd_ge1, hnn_d]
  have hbig_t :
      (M : ℝ) * (10 * (C_d * (P : ℝ) ^ ((1 : ℝ) / 5000)) *
        ((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
          ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) ≤
      130 * C_d * C_log * (P : ℝ) ^ ((1996 : ℝ) / 1000) := by
    have hrearr :
        (M : ℝ) * (10 * (C_d * (P : ℝ) ^ ((1 : ℝ) / 5000)) *
          ((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
            ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) =
        10 * C_d * (P : ℝ) ^ ((1 : ℝ) / 5000) *
          ((M : ℝ) * (((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
            ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))))) := by ring
    rw [hrearr]
    calc 10 * C_d * (P : ℝ) ^ ((1 : ℝ) / 5000) *
            ((M : ℝ) * (((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
              ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))))
        ≤ 10 * C_d * (P : ℝ) ^ ((1 : ℝ) / 5000) *
            (13 * C_log * (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000)) :=
          mul_le_mul_of_nonneg_left hsum4 (by positivity)
      _ = 130 * C_d * C_log * ((P : ℝ) ^ ((1 : ℝ) / 5000) *
            (P : ℝ) ^ ((319 : ℝ) / 160 + (1 : ℝ) / 5000)) := by ring
      _ = 130 * C_d * C_log * (P : ℝ) ^ ((1 : ℝ) / 5000 + ((319 : ℝ) / 160 + (1 : ℝ) / 5000)) := by
          rw [← Real.rpow_add hP_pos]
      _ ≤ 130 * C_d * C_log * (P : ℝ) ^ ((1996 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)) (by positivity)
  have hCI_sq : 131 * C_d * C_log ≤ C_I ^ 2 := by
    dsimp only [C_I]
    have hsq' : (Real.sqrt (1000 * C_d * C_log)) ^ 2 = 1000 * C_d * C_log :=
      Real.sq_sqrt (by positivity)
    nlinarith only [hsq', hCd_ge1, hClog_ge1, Real.sqrt_nonneg (1000 * C_d * C_log)]
  have hrhs_sq :
      (∑ m ∈ Icc 1 M, ‖∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖) ^ 2 ≤
        (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) ^ 2 := by
    have hsq_exp : ((P : ℝ) ^ ((998 : ℝ) / 1000)) ^ 2 = (P : ℝ) ^ ((1996 : ℝ) / 1000) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hP_pos.le]; norm_num
    calc (∑ m ∈ Icc 1 M, ‖∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖) ^ 2
        ≤ (M : ℝ) * ((P : ℝ) * (1 + Real.log (P : ℝ))) +
            (M : ℝ) * (10 * (C_d * (P : ℝ) ^ ((1 : ℝ) / 5000)) *
              ((2 * (M : ℝ) * (P : ℝ)) / (q : ℝ) + 1) *
                ((P : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
          linarith
      _ ≤ 131 * C_d * C_log * (P : ℝ) ^ ((1996 : ℝ) / 1000) := by linarith
      _ ≤ C_I ^ 2 * (P : ℝ) ^ ((1996 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_right hCI_sq (Real.rpow_nonneg hP_pos.le _)
      _ = (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) ^ 2 := by rw [mul_pow, hsq_exp]
  have hlhs_nn : 0 ≤ ∑ m ∈ Icc 1 M, ‖∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hrhs_nn : 0 ≤ C_I * (P : ℝ) ^ ((998 : ℝ) / 1000) := by positivity
  nlinarith only [hrhs_sq, hlhs_nn, hrhs_nn]

private lemma minorArc_typeII_block_helper (P U q j : ℕ) (a : ℤ) (α C_d C_log : ℝ)
    (hP1 : 1 ≤ P) (hP_pos : (0 : ℝ) < (P : ℝ)) (hP_ge1 : (1 : ℝ) ≤ (P : ℝ))
    (hU1 : 1 ≤ U) (hU_ge_half : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 160) ≤ (U : ℝ))
    (hq1 : 1 ≤ q) (hqpos : (0 : ℝ) < (q : ℝ)) (hcop : Int.gcd a q = 1)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hq_ge : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32) ≤ (q : ℝ))
    (hq_le : (q : ℝ) ≤ 6 * (P : ℝ) ^ ((63 : ℝ) / 32))
    (hCd_ge1 : (1 : ℝ) ≤ C_d) (hClog_ge1 : (1 : ℝ) ≤ C_log)
    (hlogP : 1 + Real.log (P : ℝ) ≤ C_log * (P : ℝ) ^ ((1 : ℝ) / 5000))
    (hlogq : 1 + Real.log (q : ℝ) ≤ C_log * (P : ℝ) ^ ((1 : ℝ) / 5000))
    (hdiv_bound : ∀ r : ℕ, 1 ≤ r → r ≤ 4 * P ^ 2 →
      (r.divisors.card : ℝ) ≤ C_d * (P : ℝ) ^ ((1 : ℝ) / 5000)) :
    ‖∑ m ∈ Icc (max (U + 1) (2 ^ j)) (min (P / U) (2 ^ (j + 1) - 1)), (vaughanCoeffB U m : ℂ) *
      ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
        ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖ ≤
      ((100000 * C_d ^ 6 * C_log ^ 5) ^ ((1 : ℝ) / 4) + 1) * (P : ℝ) ^ ((999 : ℝ) / 1000) := by
  let C_II : ℝ := (100000 * C_d ^ 6 * C_log ^ 5) ^ ((1 : ℝ) / 4) + 1
  have hCII_pos : 0 < C_II := by dsimp only [C_II]; positivity
  let dyad : ℕ → Finset ℕ := fun j => Icc (max (U + 1) (2 ^ j)) (min (P / U) (2 ^ (j + 1) - 1))
  change ‖∑ m ∈ dyad j, (vaughanCoeffB U m : ℂ) *
    ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
      ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖ ≤ C_II * (P : ℝ) ^ ((999 : ℝ) / 1000)
  set M : ℕ := 2 ^ j
  set M₁ : ℕ := max (U + 1) M
  set M₂ : ℕ := min (P / U) (2 ^ (j + 1) - 1)
  by_cases hemp : M₂ < M₁
  · have hE : dyad j = ∅ := by
      dsimp only [dyad]
      ext m; simp only [mem_Icc, notMem_empty, iff_false]; omega
    rw [hE, Finset.sum_empty, norm_zero]
    positivity
  have hM1M2 : M₁ ≤ M₂ := not_lt.mp hemp
  have hM_pos : 1 ≤ M := Nat.one_le_pow j 2 (by norm_num)
  have hM_le_M1 : M ≤ M₁ := le_max_right _ _
  have hM2_le_2M : M₂ ≤ 2 * M := by
    have h1 : M₂ ≤ 2 ^ (j + 1) - 1 := min_le_right _ _
    have h2 : 2 ^ (j + 1) = 2 * M := by dsimp only [M]; ring
    omega
  have hM2_le_PU : M₂ ≤ P / U := min_le_left _ _
  have hM2_le_P : M₂ ≤ P := hM2_le_PU.trans (Nat.div_le_self P U)
  have hU_lt_2M : U < 2 * M := by
    have h1 : U + 1 ≤ M₁ := le_max_left _ _
    omega
  have hM_le_PU : M ≤ P / U := hM_le_M1.trans (hM1M2.trans hM2_le_PU)
  set K : ℕ := P / M
  have hMK_le_P : M * K ≤ P := Nat.mul_div_le P M
  have hM_ge_r : (1 / 4 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 160) ≤ (M : ℝ) := by
    have h1 : (U : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hU_lt_2M.le
    linarith
  have hM_le_r : (M : ℝ) ≤ 2 * (P : ℝ) ^ ((159 : ℝ) / 160) := by
    have hMU : (M : ℝ) * (U : ℝ) ≤ (P : ℝ) := by
      have : M * U ≤ P := (Nat.mul_le_mul_right U hM_le_PU).trans (Nat.div_mul_le_self P U)
      exact_mod_cast this
    have hmul : (P : ℝ) ^ ((159 : ℝ) / 160) * (P : ℝ) ^ ((1 : ℝ) / 160) = (P : ℝ) := by
      rw [← Real.rpow_add hP_pos]; norm_num
    have h1 : (M : ℝ) * ((1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 160)) ≤ (P : ℝ) :=
      (mul_le_mul_of_nonneg_left hU_ge_half (Nat.cast_nonneg M)).trans hMU
    have hpos160 : 0 < (P : ℝ) ^ ((1 : ℝ) / 160) := Real.rpow_pos_of_pos hP_pos _
    nlinarith only [h1, hmul, hpos160]
  have hK_le_r : (K : ℝ) ≤ 4 * (P : ℝ) ^ ((159 : ℝ) / 160) := by
    have hMK : (M : ℝ) * (K : ℝ) ≤ (P : ℝ) := by exact_mod_cast hMK_le_P
    have hmul : (P : ℝ) ^ ((159 : ℝ) / 160) * (P : ℝ) ^ ((1 : ℝ) / 160) = (P : ℝ) := by
      rw [← Real.rpow_add hP_pos]; norm_num
    have h1 : ((1 / 4 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 160)) * (K : ℝ) ≤ (P : ℝ) :=
      (mul_le_mul_of_nonneg_right hM_ge_r (Nat.cast_nonneg K)).trans hMK
    have hpos160 : 0 < (P : ℝ) ^ ((1 : ℝ) / 160) := Real.rpow_pos_of_pos hP_pos _
    nlinarith only [h1, hmul, hpos160]
  have h4K2M_le : 4 * K ^ 2 * M ≤ 4 * P ^ 2 := by
    have hKP : K ≤ P := Nat.div_le_self P M
    calc 4 * K ^ 2 * M = 4 * (M * K) * K := by ring
      _ ≤ 4 * P * P := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hMK_le_P) hKP
      _ = 4 * P ^ 2 := by ring
  let Bw : ℝ := C_d * (P : ℝ) ^ ((1 : ℝ) / 5000)
  let Bc : ℝ := C_log * (P : ℝ) ^ ((1 : ℝ) / 5000)
  let Cd' : ℝ := C_d * (P : ℝ) ^ ((1 : ℝ) / 5000)
  have h4 := typeII_dyadic_bound P M₁ M₂ M U hM_pos hM_le_M1 hM2_le_2M hM2_le_P hU1
    q a hq1 hcop α happrox
    (fun m => (vaughanCoeffB U m : ℂ)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
    Bw Bc Cd' (by positivity) (by positivity) (by positivity)
    (fun m hm => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hm1 : 1 ≤ m := hM_pos.trans (hM_le_M1.trans (mem_Icc.mp hm).1)
      have hmP : m ≤ P := (mem_Icc.mp hm).2.trans hM2_le_P
      exact (abs_vaughanCoeffB_le U m).trans (hdiv_bound m hm1 (by nlinarith only [hmP, hP1])))
    (fun k hk => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hkP : k ≤ P := (mem_Icc.mp hk).2.trans (Nat.div_le_self P M)
      have hlg : Real.log (k : ℝ) ≤ Real.log (P : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hkP)
      exact (ArithmeticFunction.vonMangoldt_le_log.trans hlg).trans (by linarith))
    (fun r hr => hdiv_bound r (mem_Icc.mp hr).1 ((mem_Icc.mp hr).2.trans h4K2M_le))
  dsimp only at h4
  -- Bound every piece of M^2 * (...) cleanly
  have hMK_r : (M : ℝ) * (K : ℝ) ≤ (P : ℝ) := by exact_mod_cast hMK_le_P
  have hMK2_r : (M : ℝ) ^ 2 * (K : ℝ) ^ 2 ≤ (P : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hMK_r 2
    linarith [show ((M : ℝ) * (K : ℝ)) ^ 2 = (M : ℝ) ^ 2 * (K : ℝ) ^ 2 by ring]
  have hMK3_r : (M : ℝ) ^ 3 * (K : ℝ) ^ 3 ≤ (P : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) hMK_r 3
    linarith [show ((M : ℝ) * (K : ℝ)) ^ 3 = (M : ℝ) ^ 3 * (K : ℝ) ^ 3 by ring]
  have hMK4_r : (M : ℝ) ^ 4 * (K : ℝ) ^ 4 ≤ (P : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) hMK_r 4
    linarith [show ((M : ℝ) * (K : ℝ)) ^ 4 = (M : ℝ) ^ 4 * (K : ℝ) ^ 4 by ring]
  have hpiece1 : (M : ℝ) ^ 2 * (4 * (M : ℝ) ^ 2 * (K : ℝ) ^ 2) ≤
      16 * C_d ^ 2 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (3 : ℝ) / 5000) := by
    have hM2_le : (M : ℝ) ^ 2 ≤ 4 * (P : ℝ) ^ ((159 : ℝ) / 80) := by
      calc (M : ℝ) ^ 2 ≤ (2 * (P : ℝ) ^ ((159 : ℝ) / 160)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_r 2
        _ = 4 * ((P : ℝ) ^ ((159 : ℝ) / 160)) ^ 2 := by ring
        _ = 4 * (P : ℝ) ^ ((159 : ℝ) / 80) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hP_pos.le]; norm_num
    have hbase : (M : ℝ) ^ 2 * (4 * (M : ℝ) ^ 2 * (K : ℝ) ^ 2) ≤
        16 * (P : ℝ) ^ ((319 : ℝ) / 80) := by
      calc (M : ℝ) ^ 2 * (4 * (M : ℝ) ^ 2 * (K : ℝ) ^ 2)
          = 4 * ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (M : ℝ) ^ 2 := by ring
        _ ≤ 4 * (P : ℝ) ^ 2 * (4 * (P : ℝ) ^ ((159 : ℝ) / 80)) :=
            mul_le_mul (by linarith) hM2_le (sq_nonneg _) (by positivity)
        _ = 16 * ((P : ℝ) ^ (2 : ℝ) * (P : ℝ) ^ ((159 : ℝ) / 80)) := by rw [Real.rpow_two]; ring
        _ = 16 * (P : ℝ) ^ ((319 : ℝ) / 80) := by rw [← Real.rpow_add hP_pos]; norm_num
    have hexp : (P : ℝ) ^ ((319 : ℝ) / 80) ≤ (P : ℝ) ^ ((639 : ℝ) / 160 + (3 : ℝ) / 5000) :=
      Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
    have h1C : (1 : ℝ) ≤ C_d ^ 2 * C_log := by
      have hcd2 : (1 : ℝ) ≤ C_d ^ 2 := one_le_pow₀ hCd_ge1
      nlinarith only [hcd2, hClog_ge1]
    nlinarith only [hbase, hexp, h1C, Real.rpow_nonneg hP_pos.le ((639 : ℝ) / 160 + (3 : ℝ) / 5000)]
  have hpiece2 : (M : ℝ) ^ 2 * (2 * (K : ℝ) ^ 4 * (M : ℝ)) ≤
      8 * C_d ^ 2 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (3 : ℝ) / 5000) := by
    have hbase : (M : ℝ) ^ 2 * (2 * (K : ℝ) ^ 4 * (M : ℝ)) ≤
        8 * (P : ℝ) ^ ((639 : ℝ) / 160) := by
      calc (M : ℝ) ^ 2 * (2 * (K : ℝ) ^ 4 * (M : ℝ))
          = 2 * ((M : ℝ) ^ 3 * (K : ℝ) ^ 3) * (K : ℝ) := by ring
        _ ≤ 2 * (P : ℝ) ^ 3 * (4 * (P : ℝ) ^ ((159 : ℝ) / 160)) :=
            mul_le_mul (by linarith) hK_le_r (Nat.cast_nonneg K) (by positivity)
        _ = 8 * ((P : ℝ) ^ (3 : ℝ) * (P : ℝ) ^ ((159 : ℝ) / 160)) := by
            rw [show (P : ℝ) ^ (3 : ℝ) = (P : ℝ) ^ 3 by exact_mod_cast Real.rpow_natCast (P : ℝ) 3]; ring
        _ = 8 * (P : ℝ) ^ ((639 : ℝ) / 160) := by rw [← Real.rpow_add hP_pos]; norm_num
    have hexp : (P : ℝ) ^ ((639 : ℝ) / 160) ≤ (P : ℝ) ^ ((639 : ℝ) / 160 + (3 : ℝ) / 5000) :=
      Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
    have h1C : (1 : ℝ) ≤ C_d ^ 2 * C_log := by
      have hcd2 : (1 : ℝ) ≤ C_d ^ 2 := one_le_pow₀ hCd_ge1
      nlinarith only [hcd2, hClog_ge1]
    nlinarith only [hbase, hexp, h1C, Real.rpow_nonneg hP_pos.le ((639 : ℝ) / 160 + (3 : ℝ) / 5000)]
  have hpiece3 :
      (M : ℝ) ^ 2 * (40 * (K : ℝ) ^ 2 * Cd' ^ 2 *
        ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
          (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) ≤
      1600 * C_d ^ 2 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (3 : ℝ) / 5000) := by
    have hexp4 :
        (M : ℝ) ^ 2 * (K : ℝ) ^ 2 * (((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
          (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) =
        8 * ((M : ℝ) ^ 4 * (K : ℝ) ^ 4) / (q : ℝ) +
        4 * ((M : ℝ) ^ 3 * (K : ℝ) ^ 3) * (K : ℝ) * (1 + Real.log (q : ℝ)) +
        2 * ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (M : ℝ) +
        ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
      field_simp [hqpos.ne']
      ring
    have ha : 8 * ((M : ℝ) ^ 4 * (K : ℝ) ^ 4) / (q : ℝ) ≤
        16 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000) := by
      have hdiv : 8 * ((M : ℝ) ^ 4 * (K : ℝ) ^ 4) / (q : ℝ) ≤ 16 * (P : ℝ) ^ ((127 : ℝ) / 32) := by
        rw [div_le_iff₀ hqpos]
        have hmul : (P : ℝ) ^ ((127 : ℝ) / 32) * (P : ℝ) ^ ((1 : ℝ) / 32) = (P : ℝ) ^ 4 := by
          rw [← Real.rpow_add hP_pos]
          norm_num
        calc 8 * ((M : ℝ) ^ 4 * (K : ℝ) ^ 4) ≤ 8 * (P : ℝ) ^ 4 := by linarith
          _ = 16 * (P : ℝ) ^ ((127 : ℝ) / 32) * ((1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32)) := by
              rw [← hmul]; ring
          _ ≤ 16 * (P : ℝ) ^ ((127 : ℝ) / 32) * (q : ℝ) :=
              mul_le_mul_of_nonneg_left hq_ge (by positivity)
      have hexp : (P : ℝ) ^ ((127 : ℝ) / 32) ≤ (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000) :=
        Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
      nlinarith only [hdiv, hexp, hClog_ge1, Real.rpow_nonneg hP_pos.le ((639 : ℝ) / 160 + (1 : ℝ) / 5000)]
    have hb : 4 * ((M : ℝ) ^ 3 * (K : ℝ) ^ 3) * (K : ℝ) * (1 + Real.log (q : ℝ)) ≤
        16 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000) := by
      have h1 : 4 * ((M : ℝ) ^ 3 * (K : ℝ) ^ 3) * (K : ℝ) ≤ 16 * (P : ℝ) ^ ((639 : ℝ) / 160) := by
        calc 4 * ((M : ℝ) ^ 3 * (K : ℝ) ^ 3) * (K : ℝ)
            ≤ 4 * (P : ℝ) ^ 3 * (4 * (P : ℝ) ^ ((159 : ℝ) / 160)) :=
              mul_le_mul (by linarith) hK_le_r (Nat.cast_nonneg K) (by positivity)
          _ = 16 * ((P : ℝ) ^ (3 : ℝ) * (P : ℝ) ^ ((159 : ℝ) / 160)) := by
              rw [show (P : ℝ) ^ (3 : ℝ) = (P : ℝ) ^ 3 by exact_mod_cast Real.rpow_natCast (P : ℝ) 3]; ring
          _ = 16 * (P : ℝ) ^ ((639 : ℝ) / 160) := by rw [← Real.rpow_add hP_pos]; norm_num
      calc 4 * ((M : ℝ) ^ 3 * (K : ℝ) ^ 3) * (K : ℝ) * (1 + Real.log (q : ℝ))
          ≤ (16 * (P : ℝ) ^ ((639 : ℝ) / 160)) * (C_log * (P : ℝ) ^ ((1 : ℝ) / 5000)) :=
            mul_le_mul h1 hlogq (by positivity) (by positivity)
        _ = 16 * C_log * ((P : ℝ) ^ ((639 : ℝ) / 160) * (P : ℝ) ^ ((1 : ℝ) / 5000)) := by ring
        _ = 16 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000) := by rw [← Real.rpow_add hP_pos]
    have hc_t : 2 * ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (M : ℝ) ≤
        2 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000) := by
      have hMP_r : (M : ℝ) ≤ (P : ℝ) := by exact_mod_cast hM_le_PU.trans (Nat.div_le_self P U)
      have h1 : 2 * ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (M : ℝ) ≤ 2 * (P : ℝ) ^ (3 : ℝ) := by
        rw [show (P : ℝ) ^ (3 : ℝ) = (P : ℝ) ^ 3 by exact_mod_cast Real.rpow_natCast (P : ℝ) 3]
        calc 2 * ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (M : ℝ)
            ≤ 2 * (P : ℝ) ^ 2 * (P : ℝ) := mul_le_mul (by linarith) hMP_r (Nat.cast_nonneg M) (by positivity)
          _ = 2 * (P : ℝ) ^ 3 := by ring
      have hexp : (P : ℝ) ^ (3 : ℝ) ≤ (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000) :=
        Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
      nlinarith only [h1, hexp, hClog_ge1, Real.rpow_nonneg hP_pos.le ((639 : ℝ) / 160 + (1 : ℝ) / 5000)]
    have hd_t : ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (q : ℝ) * (1 + Real.log (q : ℝ)) ≤
        6 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000) := by
      have h1 : ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (q : ℝ) ≤ 6 * (P : ℝ) ^ ((127 : ℝ) / 32) := by
        calc ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (q : ℝ)
            ≤ (P : ℝ) ^ 2 * (6 * (P : ℝ) ^ ((63 : ℝ) / 32)) :=
              mul_le_mul hMK2_r hq_le hqpos.le (sq_nonneg _)
          _ = 6 * ((P : ℝ) ^ (2 : ℝ) * (P : ℝ) ^ ((63 : ℝ) / 32)) := by rw [Real.rpow_two]; ring
          _ = 6 * (P : ℝ) ^ ((127 : ℝ) / 32) := by rw [← Real.rpow_add hP_pos]; norm_num
      calc ((M : ℝ) ^ 2 * (K : ℝ) ^ 2) * (q : ℝ) * (1 + Real.log (q : ℝ))
          ≤ (6 * (P : ℝ) ^ ((127 : ℝ) / 32)) * (C_log * (P : ℝ) ^ ((1 : ℝ) / 5000)) :=
            mul_le_mul h1 hlogq (by positivity) (by positivity)
        _ = 6 * C_log * ((P : ℝ) ^ ((127 : ℝ) / 32) * (P : ℝ) ^ ((1 : ℝ) / 5000)) := by ring
        _ = 6 * C_log * (P : ℝ) ^ ((127 : ℝ) / 32 + (1 : ℝ) / 5000) := by rw [← Real.rpow_add hP_pos]
        _ ≤ 6 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)) (by positivity)
    have hsum_abcd :
        (M : ℝ) ^ 2 * (K : ℝ) ^ 2 * (((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
          (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) ≤
        40 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000) := by
      rw [hexp4]; linarith
    have hCd'2 : Cd' ^ 2 = C_d ^ 2 * (P : ℝ) ^ ((2 : ℝ) / 5000) := by
      dsimp only [Cd']
      rw [mul_pow, ← Real.rpow_natCast ((P : ℝ) ^ ((1 : ℝ) / 5000)) 2, ← Real.rpow_mul hP_pos.le]
      norm_num
    have hrearr :
        (M : ℝ) ^ 2 * (40 * (K : ℝ) ^ 2 * Cd' ^ 2 *
          ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
            (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) =
        40 * Cd' ^ 2 * ((M : ℝ) ^ 2 * (K : ℝ) ^ 2 *
          (((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
            (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))))) := by ring
    rw [hrearr, hCd'2]
    calc 40 * (C_d ^ 2 * (P : ℝ) ^ ((2 : ℝ) / 5000)) *
            ((M : ℝ) ^ 2 * (K : ℝ) ^ 2 * (((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
              (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))))
        ≤ 40 * (C_d ^ 2 * (P : ℝ) ^ ((2 : ℝ) / 5000)) *
            (40 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000)) :=
          mul_le_mul_of_nonneg_left hsum_abcd (by positivity)
      _ = 1600 * C_d ^ 2 * C_log * ((P : ℝ) ^ ((2 : ℝ) / 5000) *
            (P : ℝ) ^ ((639 : ℝ) / 160 + (1 : ℝ) / 5000)) := by ring
      _ = 1600 * C_d ^ 2 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (3 : ℝ) / 5000) := by
          rw [← Real.rpow_add hP_pos]; congr 2; ring
  have hBwBc4 : 8 * Bw ^ 4 * Bc ^ 4 = 8 * C_d ^ 4 * C_log ^ 4 * (P : ℝ) ^ ((8 : ℝ) / 5000) := by
    dsimp only [Bw, Bc]
    have hp4 : ((P : ℝ) ^ ((1 : ℝ) / 5000)) ^ 4 = (P : ℝ) ^ ((4 : ℝ) / 5000) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hP_pos.le]; norm_num
    have hp8 : (P : ℝ) ^ ((4 : ℝ) / 5000) * (P : ℝ) ^ ((4 : ℝ) / 5000) = (P : ℝ) ^ ((8 : ℝ) / 5000) := by
      rw [← Real.rpow_add hP_pos]; norm_num
    calc 8 * (C_d * (P : ℝ) ^ ((1 : ℝ) / 5000)) ^ 4 * (C_log * (P : ℝ) ^ ((1 : ℝ) / 5000)) ^ 4
        = 8 * C_d ^ 4 * C_log ^ 4 * (((P : ℝ) ^ ((1 : ℝ) / 5000)) ^ 4 *
            ((P : ℝ) ^ ((1 : ℝ) / 5000)) ^ 4) := by ring
      _ = 8 * C_d ^ 4 * C_log ^ 4 * (P : ℝ) ^ ((8 : ℝ) / 5000) := by rw [hp4, hp8]
  have hCII_pow4 : 100000 * C_d ^ 6 * C_log ^ 5 ≤ C_II ^ 4 := by
    dsimp only [C_II]
    have hpos_in : 0 ≤ 100000 * C_d ^ 6 * C_log ^ 5 := by positivity
    have hle : (100000 * C_d ^ 6 * C_log ^ 5) ^ ((1 : ℝ) / 4) ≤
        (100000 * C_d ^ 6 * C_log ^ 5) ^ ((1 : ℝ) / 4) + 1 := by linarith
    calc 100000 * C_d ^ 6 * C_log ^ 5
        = ((100000 * C_d ^ 6 * C_log ^ 5) ^ ((1 : ℝ) / 4)) ^ 4 := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hpos_in]; norm_num
      _ ≤ ((100000 * C_d ^ 6 * C_log ^ 5) ^ ((1 : ℝ) / 4) + 1) ^ 4 :=
          pow_le_pow_left₀ (Real.rpow_nonneg hpos_in _) hle 4
  have hS4_final :
      ‖∑ m ∈ dyad j, (vaughanCoeffB U m : ℂ) *
        ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
          ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖ ^ 4 ≤
      (C_II * (P : ℝ) ^ ((999 : ℝ) / 1000)) ^ 4 := by
    have hP4_exp : ((P : ℝ) ^ ((999 : ℝ) / 1000)) ^ 4 = (P : ℝ) ^ ((3996 : ℝ) / 1000) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hP_pos.le]; norm_num
    have hrearr4 :
        8 * (M : ℝ) ^ 2 * Bw ^ 4 * Bc ^ 4 *
          (4 * (M : ℝ) ^ 2 * (K : ℝ) ^ 2 + 2 * (K : ℝ) ^ 4 * (M : ℝ) +
            40 * (K : ℝ) ^ 2 * Cd' ^ 2 * ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
              (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)))) =
        (8 * Bw ^ 4 * Bc ^ 4) *
          ((M : ℝ) ^ 2 * (4 * (M : ℝ) ^ 2 * (K : ℝ) ^ 2) +
           (M : ℝ) ^ 2 * (2 * (K : ℝ) ^ 4 * (M : ℝ)) +
           (M : ℝ) ^ 2 * (40 * (K : ℝ) ^ 2 * Cd' ^ 2 *
             ((4 * (K : ℝ) ^ 2 * (M : ℝ)) / (q : ℝ) + 1) *
               (2 * (M : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))))) := by ring
    calc ‖∑ m ∈ dyad j, (vaughanCoeffB U m : ℂ) *
            ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
              ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖ ^ 4
        ≤ (8 * Bw ^ 4 * Bc ^ 4) *
            (1624 * C_d ^ 2 * C_log * (P : ℝ) ^ ((639 : ℝ) / 160 + (3 : ℝ) / 5000)) := by
          refine h4.trans ?_
          rw [hrearr4]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 12992 * C_d ^ 6 * C_log ^ 5 *
            ((P : ℝ) ^ ((8 : ℝ) / 5000) * (P : ℝ) ^ ((639 : ℝ) / 160 + (3 : ℝ) / 5000)) := by
          rw [hBwBc4]; ring
      _ = 12992 * C_d ^ 6 * C_log ^ 5 * (P : ℝ) ^ ((8 : ℝ) / 5000 + ((639 : ℝ) / 160 + (3 : ℝ) / 5000)) := by
          rw [← Real.rpow_add hP_pos]
      _ ≤ 100000 * C_d ^ 6 * C_log ^ 5 * (P : ℝ) ^ ((3996 : ℝ) / 1000) := by
          have hexp := Real.rpow_le_rpow_of_exponent_le hP_ge1
            (show (8 : ℝ) / 5000 + ((639 : ℝ) / 160 + (3 : ℝ) / 5000) ≤ 3996 / 1000 by norm_num)
          have hnn : 0 ≤ C_d ^ 6 * C_log ^ 5 := by positivity
          have hnnP : 0 ≤ (P : ℝ) ^ ((3996 : ℝ) / 1000) := Real.rpow_nonneg hP_pos.le _
          nlinarith only [hexp, hnn, hnnP]
      _ ≤ C_II ^ 4 * (P : ℝ) ^ ((3996 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_right hCII_pow4 (Real.rpow_nonneg hP_pos.le _)
      _ = (C_II * (P : ℝ) ^ ((999 : ℝ) / 1000)) ^ 4 := by rw [mul_pow, hP4_exp]
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hS4_final

private lemma minorArc_S3_helper (P U q : ℕ) (a : ℤ) (α C_d C_log : ℝ)
    (hP1 : 1 ≤ P) (hP_pos : (0 : ℝ) < (P : ℝ)) (hP_ge1 : (1 : ℝ) ≤ (P : ℝ))
    (hU1 : 1 ≤ U) (hU_ge_half : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 160) ≤ (U : ℝ))
    (hq1 : 1 ≤ q) (hqpos : (0 : ℝ) < (q : ℝ)) (hcop : Int.gcd a q = 1)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hq_ge : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32) ≤ (q : ℝ))
    (hq_le : (q : ℝ) ≤ 6 * (P : ℝ) ^ ((63 : ℝ) / 32))
    (hCd_ge1 : (1 : ℝ) ≤ C_d) (hClog_ge1 : (1 : ℝ) ≤ C_log)
    (hlogP : 1 + Real.log (P : ℝ) ≤ C_log * (P : ℝ) ^ ((1 : ℝ) / 5000))
    (hlogq : 1 + Real.log (q : ℝ) ≤ C_log * (P : ℝ) ^ ((1 : ℝ) / 5000))
    (hdiv_bound : ∀ r : ℕ, 1 ≤ r → r ≤ 4 * P ^ 2 →
      (r.divisors.card : ℝ) ≤ C_d * (P : ℝ) ^ ((1 : ℝ) / 5000)) :
    ‖∑ m ∈ Icc (U + 1) (P / U), (vaughanCoeffB U m : ℂ) *
      ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
        ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖ ≤
      4 * C_log * ((100000 * C_d ^ 6 * C_log ^ 5) ^ ((1 : ℝ) / 4) + 1) * (P : ℝ) ^ ((1999 : ℝ) / 2000) := by
  let C_II : ℝ := (100000 * C_d ^ 6 * C_log ^ 5) ^ ((1 : ℝ) / 4) + 1
  have hCII_pos : 0 < C_II := by dsimp only [C_II]; positivity
  let S3 : ℂ := ∑ m ∈ Icc (U + 1) (P / U), (vaughanCoeffB U m : ℂ) *
    ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
      ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)
  change ‖S3‖ ≤ 4 * C_log * C_II * (P : ℝ) ^ ((1999 : ℝ) / 2000)
  let dyad : ℕ → Finset ℕ := fun j => Icc (max (U + 1) (2 ^ j)) (min (P / U) (2 ^ (j + 1) - 1))
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (Nat.log 2 P + 1)) : Set ℕ) dyad := by
    intro i _ j _ hij
    change Disjoint (dyad i) (dyad j)
    rw [Finset.disjoint_left]
    intro m hmi hmj
    obtain ⟨hmi1, hmi2⟩ := mem_Icc.mp hmi
    obtain ⟨hmj1, hmj2⟩ := mem_Icc.mp hmj
    have hi1 : 2 ^ i ≤ m := (le_max_right _ _).trans hmi1
    have hi2 : m ≤ 2 ^ (i + 1) - 1 := hmi2.trans (min_le_right _ _)
    have hj1 : 2 ^ j ≤ m := (le_max_right _ _).trans hmj1
    have hj2 : m ≤ 2 ^ (j + 1) - 1 := hmj2.trans (min_le_right _ _)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
      have hpos : 0 < 2 ^ (i + 1) := by positivity
      omega
    · have hpow : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
      have hpos : 0 < 2 ^ (j + 1) := by positivity
      omega
  have hbiU : (Finset.range (Nat.log 2 P + 1)).biUnion dyad = Icc (U + 1) (P / U) := by
    ext m
    simp only [mem_biUnion, mem_range, mem_Icc, dyad]
    constructor
    · rintro ⟨j, _, hm1, hm2⟩
      exact ⟨(le_max_left _ _).trans hm1, hm2.trans (min_le_left _ _)⟩
    · rintro ⟨hmU, hmPU⟩
      have hm1 : 1 ≤ m := by omega
      have hmP : m ≤ P := hmPU.trans (Nat.div_le_self P U)
      refine ⟨Nat.log 2 m, Nat.lt_succ_of_le (Nat.log_mono_right hmP), ?_, ?_⟩
      · exact max_le hmU (Nat.pow_log_le_self 2 (by omega))
      · refine le_min hmPU ?_
        have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
        omega
  have hS3_decomp : S3 = ∑ j ∈ Finset.range (Nat.log 2 P + 1),
      ∑ m ∈ dyad j, (vaughanCoeffB U m : ℂ) *
        ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
          ePhase (α * ((m * k : ℕ) : ℝ) ^ 2) := by
    dsimp only [S3]
    rw [← hbiU, Finset.sum_biUnion hdisj]
  have hblock : ∀ j ∈ Finset.range (Nat.log 2 P + 1),
      ‖∑ m ∈ dyad j, (vaughanCoeffB U m : ℂ) *
        ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
          ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖ ≤ C_II * (P : ℝ) ^ ((999 : ℝ) / 1000) :=
    fun j _ => minorArc_typeII_block_helper P U q j a α C_d C_log hP1 hP_pos hP_ge1 hU1 hU_ge_half
      hq1 hqpos hcop happrox hq_ge hq_le hCd_ge1 hClog_ge1 hlogP hlogq hdiv_bound
  have hlog2_le : ((Nat.log 2 P + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (P : ℝ)) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 P) ≤ (P : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlg
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
      linarith
    push_cast
    nlinarith only [hlg, hlog2_ge]
  calc ‖S3‖
      ≤ ∑ j ∈ Finset.range (Nat.log 2 P + 1),
          ‖∑ m ∈ dyad j, (vaughanCoeffB U m : ℂ) *
            ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
              ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖ := by
        rw [hS3_decomp]; exact norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (Nat.log 2 P + 1), (C_II * (P : ℝ) ^ ((999 : ℝ) / 1000)) :=
        Finset.sum_le_sum hblock
    _ = ((Nat.log 2 P + 1 : ℕ) : ℝ) * (C_II * (P : ℝ) ^ ((999 : ℝ) / 1000)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * (1 + Real.log (P : ℝ))) * (C_II * (P : ℝ) ^ ((999 : ℝ) / 1000)) :=
        mul_le_mul_of_nonneg_right hlog2_le (by positivity)
    _ ≤ (2 * (C_log * (P : ℝ) ^ ((1 : ℝ) / 5000))) * (C_II * (P : ℝ) ^ ((999 : ℝ) / 1000)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2 * C_log * C_II * ((P : ℝ) ^ ((1 : ℝ) / 5000) * (P : ℝ) ^ ((999 : ℝ) / 1000)) := by ring
    _ = 2 * C_log * C_II * (P : ℝ) ^ ((1 : ℝ) / 5000 + (999 : ℝ) / 1000) := by
        rw [← Real.rpow_add hP_pos]
    _ ≤ 4 * C_log * C_II * (P : ℝ) ^ ((1999 : ℝ) / 2000) := by
        have hexp := Real.rpow_le_rpow_of_exponent_le hP_ge1
          (show (1 : ℝ) / 5000 + (999 : ℝ) / 1000 ≤ 1999 / 2000 by norm_num)
        have hnn : 0 ≤ C_log * C_II := by positivity
        have hnnP : 0 ≤ (P : ℝ) ^ ((1999 : ℝ) / 2000) := Real.rpow_nonneg hP_pos.le _
        nlinarith only [hexp, hnn, hnnP]

/-- Minor-arc pointwise saving for `T_sum P α` with `Q = floor(P^(1/32))`. -/
theorem minorArc_T_sum_bound :
    ∃ C_min : ℝ, ∃ P₀ : ℕ, 0 < C_min ∧ 100 ≤ P₀ ∧
      ∀ (N : ℕ), P₀ ^ 2 ≤ N →
        let P := Nat.sqrt N
        let Q := Nat.floor ((P : ℝ) ^ ((1 : ℝ) / 32))
        ∀ α ∈ minorSet Q N,
          ‖T_sum P α‖ ≤ C_min * (P : ℝ) ^ ((1999 : ℝ) / 2000) := by
  obtain ⟨C_div, hCdiv_pos, hCdiv⟩ := card_divisors_le_rpow ((1 : ℝ) / 10000) (by norm_num)
  have hCdiv_ge1 : (1 : ℝ) ≤ C_div := by simpa using hCdiv 1 le_rfl
  let C_log : ℝ := 100000
  let C_d : ℝ := 2 * C_div
  have hCd_ge1 : (1 : ℝ) ≤ C_d := by dsimp only [C_d]; linarith
  have hClog_ge1 : (1 : ℝ) ≤ C_log := by dsimp only [C_log]; norm_num
  let P₀ : ℕ := 16 ^ 80
  have hP0_100 : 100 ≤ P₀ :=
    le_trans (by norm_num : 100 ≤ 16 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  -- Collect a generous explicit constant C_min
  let C_I : ℝ := Real.sqrt (1000 * C_d * C_log) + 1
  let C_II : ℝ := (100000 * C_d ^ 6 * C_log ^ 5) ^ ((1 : ℝ) / 4) + 1
  let C_min : ℝ := 4 + 2 * C_log * C_I + 4 * C_log * C_II
  have hCI_pos : 0 < C_I := by dsimp only [C_I]; positivity
  have hCII_pos : 0 < C_II := by dsimp only [C_II]; positivity
  have hCmin_pos : 0 < C_min := by
    dsimp only [C_min, C_log]; positivity
  refine ⟨C_min, P₀, hCmin_pos, hP0_100, fun N hN => ?_⟩
  dsimp only
  set P : ℕ := Nat.sqrt N
  set Q : ℕ := Nat.floor ((P : ℝ) ^ ((1 : ℝ) / 32))
  have hP_ge : P₀ ≤ P := by
    dsimp only [P]
    exact Nat.le_sqrt.mpr (by simpa [sq] using hN)
  have hP100 : 100 ≤ P := hP0_100.trans hP_ge
  have hP1 : 1 ≤ P := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
  have hP_ge4 : (4 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 4 ≤ P by omega)
  have hN_le : (N : ℝ) ≤ 2 * (P : ℝ) ^ 2 := by
    have h1 : N < (P + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt N
      simpa [P, sq] using this
    have h1R : (N : ℝ) ≤ ((P : ℝ) + 1) ^ 2 := by exact_mod_cast h1.le
    nlinarith only [h1R, hP_ge4]
  have hP2_le_N : P ^ 2 ≤ N := by simpa [P, sq] using Nat.sqrt_le N
  -- Helper powers of P
  have hP160 : (4 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 160) := by
    have hge : (16 : ℝ) ^ (80 : ℕ) ≤ (P : ℝ) := by
      dsimp only [P₀] at hP_ge
      exact_mod_cast hP_ge
    have h1 : (4 : ℝ) = ((16 : ℝ) ^ (80 : ℕ)) ^ ((1 : ℝ) / 160) := by
      rw [← Real.rpow_natCast (16 : ℝ) 80, ← Real.rpow_mul (by norm_num)]
      have hexp : ((80 : ℕ) : ℝ) * ((1 : ℝ) / 160) = (1 : ℝ) / 2 := by norm_num
      rw [hexp, ← Real.sqrt_eq_rpow]
      norm_num
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hge (by norm_num)
  have hP32 : (4 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 32) := by
    have h1 : (P : ℝ) ^ ((1 : ℝ) / 160) ≤ (P : ℝ) ^ ((1 : ℝ) / 32) :=
      Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
    linarith
  have hQ_ge_half : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32) ≤ (Q : ℝ) := by
    have hfl : (P : ℝ) ^ ((1 : ℝ) / 32) - 1 < (Q : ℝ) := by
      linarith [Nat.lt_floor_add_one ((P : ℝ) ^ ((1 : ℝ) / 32))]
    linarith
  have hQ_le : (Q : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 32) :=
    Nat.floor_le (Real.rpow_nonneg hP_pos.le _)
  have hQ1 : 1 ≤ Q := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by linarith
    exact_mod_cast this
  have hQN : 2 * Q ^ 2 < N := by
    have hQ2 : (Q : ℝ) ^ 2 ≤ (P : ℝ) ^ ((1 : ℝ) / 16) := by
      calc (Q : ℝ) ^ 2 ≤ ((P : ℝ) ^ ((1 : ℝ) / 32)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 2
        _ = (P : ℝ) ^ ((1 : ℝ) / 16) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hP_pos.le]; norm_num
    have hlt : 2 * (P : ℝ) ^ ((1 : ℝ) / 16) < (P : ℝ) ^ 2 := by
      have h1 : (P : ℝ) ^ ((1 : ℝ) / 16) ≤ (P : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
      rw [Real.rpow_one] at h1
      have hP4 : (4 : ℝ) ≤ (P : ℝ) := by
        calc (4 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 32) := hP32
          _ ≤ (P : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
          _ = (P : ℝ) := Real.rpow_one _
      nlinarith only [h1, hP4]
    have h2Q2 : (2 * Q ^ 2 : ℝ) < (P ^ 2 : ℝ) := by nlinarith only [hQ2, hlt]
    have hnat : 2 * Q ^ 2 < P ^ 2 := by exact_mod_cast h2Q2
    exact lt_of_lt_of_le hnat hP2_le_N
  -- Choose Vaughan parameters U = V = floor(P^(1/160))
  set U : ℕ := Nat.floor ((P : ℝ) ^ ((1 : ℝ) / 160))
  have hU_ge_half : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 160) ≤ (U : ℝ) := by
    linarith [Nat.lt_floor_add_one ((P : ℝ) ^ ((1 : ℝ) / 160))]
  have hU_le : (U : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 160) :=
    Nat.floor_le (Real.rpow_nonneg hP_pos.le _)
  have hU1 : 1 ≤ U := by
    have : (1 : ℝ) ≤ (U : ℝ) := by linarith
    exact_mod_cast this
  have hUV_le_rpow : ((U * U : ℕ) : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 80) := by
    push_cast
    calc (U : ℝ) * (U : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 160) * (P : ℝ) ^ ((1 : ℝ) / 160) :=
          mul_le_mul hU_le hU_le (Nat.cast_nonneg U) (Real.rpow_nonneg hP_pos.le _)
      _ = (P : ℝ) ^ ((1 : ℝ) / 80) := by rw [← Real.rpow_add hP_pos]; norm_num
  have hUVP : U * U ≤ P := by
    have h1 : ((U * U : ℕ) : ℝ) ≤ (P : ℝ) :=
      hUV_le_rpow.trans ((Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)).trans_eq (Real.rpow_one _))
    exact_mod_cast h1
  -- Log and divisor bounds in terms of P^(1/5000)
  have hlog_bound : ∀ Y : ℝ, 1 ≤ Y → Y ≤ 4 * (P : ℝ) ^ 2 →
      1 + Real.log Y ≤ C_log * (P : ℝ) ^ ((1 : ℝ) / 5000) := by
    intro Y hY1 hYle
    have hYpos : 0 < Y := by linarith
    have h1 := log_le_rpow_div (ε := (1 : ℝ) / 10000) (x := Y) (by norm_num) hYpos
    have hYrpow : Y ^ ((1 : ℝ) / 10000) ≤ 2 * (P : ℝ) ^ ((1 : ℝ) / 5000) := by
      calc Y ^ ((1 : ℝ) / 10000) ≤ (4 * (P : ℝ) ^ 2) ^ ((1 : ℝ) / 10000) :=
            Real.rpow_le_rpow hYpos.le hYle (by norm_num)
        _ = (4 : ℝ) ^ ((1 : ℝ) / 10000) * ((P : ℝ) ^ 2) ^ ((1 : ℝ) / 10000) :=
            Real.mul_rpow (by norm_num) (sq_nonneg _)
        _ ≤ 2 * (P : ℝ) ^ ((1 : ℝ) / 5000) := by
            have h4 : (4 : ℝ) ^ ((1 : ℝ) / 10000) ≤ 2 := by
              calc (4 : ℝ) ^ ((1 : ℝ) / 10000) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
            have hP2r : ((P : ℝ) ^ 2) ^ ((1 : ℝ) / 10000) = (P : ℝ) ^ ((1 : ℝ) / 5000) := by
              rw [← Real.rpow_natCast (P : ℝ) 2, ← Real.rpow_mul hP_pos.le]; norm_num
            rw [hP2r]
            exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hP_pos.le _)
    have h1le : (1 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 5000) := Real.one_le_rpow hP_ge1 (by norm_num)
    dsimp only [C_log]
    linarith
  have hdiv_bound : ∀ r : ℕ, 1 ≤ r → r ≤ 4 * P ^ 2 →
      (r.divisors.card : ℝ) ≤ C_d * (P : ℝ) ^ ((1 : ℝ) / 5000) := by
    intro r hr1 hrle
    have hrR_le : (r : ℝ) ≤ 4 * (P : ℝ) ^ 2 := by exact_mod_cast hrle
    have h1 := hCdiv r hr1
    have hrpow : (r : ℝ) ^ ((1 : ℝ) / 10000) ≤ 2 * (P : ℝ) ^ ((1 : ℝ) / 5000) := by
      calc (r : ℝ) ^ ((1 : ℝ) / 10000) ≤ (4 * (P : ℝ) ^ 2) ^ ((1 : ℝ) / 10000) :=
            Real.rpow_le_rpow (Nat.cast_nonneg r) hrR_le (by norm_num)
        _ = (4 : ℝ) ^ ((1 : ℝ) / 10000) * ((P : ℝ) ^ 2) ^ ((1 : ℝ) / 10000) :=
            Real.mul_rpow (by norm_num) (sq_nonneg _)
        _ ≤ 2 * (P : ℝ) ^ ((1 : ℝ) / 5000) := by
            have h4 : (4 : ℝ) ^ ((1 : ℝ) / 10000) ≤ 2 := by
              calc (4 : ℝ) ^ ((1 : ℝ) / 10000) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
            have hP2r : ((P : ℝ) ^ 2) ^ ((1 : ℝ) / 10000) = (P : ℝ) ^ ((1 : ℝ) / 5000) := by
              rw [← Real.rpow_natCast (P : ℝ) 2, ← Real.rpow_mul hP_pos.le]; norm_num
            rw [hP2r]
            exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hP_pos.le _)
    dsimp only [C_d]
    calc (r.divisors.card : ℝ) ≤ C_div * (r : ℝ) ^ ((1 : ℝ) / 10000) := h1
      _ ≤ C_div * (2 * (P : ℝ) ^ ((1 : ℝ) / 5000)) := mul_le_mul_of_nonneg_left hrpow hCdiv_pos.le
      _ = 2 * C_div * (P : ℝ) ^ ((1 : ℝ) / 5000) := by ring
  -- Now take α ∈ minorSet Q N
  intro α hα
  obtain ⟨q, a, hQq, hqR, hcop, happrox⟩ := minorSet_diophantine Q N hQ1 hQN hα
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq_ge : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32) ≤ (q : ℝ) := by
    have : (Q : ℝ) ≤ (q : ℝ) := by exact_mod_cast hQq.le
    linarith
  have hq_le : (q : ℝ) ≤ 6 * (P : ℝ) ^ ((63 : ℝ) / 32) := by
    have h1 : (q : ℝ) ≤ (N : ℝ) / (Q : ℝ) + 1 := by
      have hdiv : ((N / Q : ℕ) : ℝ) ≤ (N : ℝ) / (Q : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast (show 0 < Q by omega) : (0 : ℝ) < (Q : ℝ))]
        exact_mod_cast Nat.div_mul_le_self N Q
      have hqR' : (q : ℝ) ≤ ((N / Q : ℕ) : ℝ) + 1 := by exact_mod_cast hqR
      linarith
    have hNQ : (N : ℝ) / (Q : ℝ) ≤ 4 * (P : ℝ) ^ ((63 : ℝ) / 32) := by
      have hQpos' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
      rw [div_le_iff₀ hQpos']
      have hmul : (P : ℝ) ^ ((63 : ℝ) / 32) * (P : ℝ) ^ ((1 : ℝ) / 32) = (P : ℝ) ^ 2 := by
        rw [← Real.rpow_add hP_pos]; norm_num
      calc (N : ℝ) ≤ 2 * (P : ℝ) ^ 2 := hN_le
        _ = 4 * (P : ℝ) ^ ((63 : ℝ) / 32) * ((1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32)) := by
            rw [← hmul]; ring
        _ ≤ 4 * (P : ℝ) ^ ((63 : ℝ) / 32) * (Q : ℝ) :=
            mul_le_mul_of_nonneg_left hQ_ge_half (by positivity)
    have h1le : (1 : ℝ) ≤ (P : ℝ) ^ ((63 : ℝ) / 32) := Real.one_le_rpow hP_ge1 (by norm_num)
    linarith
  have hq_le_4P2 : (q : ℝ) ≤ 4 * (P : ℝ) ^ 2 := by
    have hP32_4 : (4 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 32) := hP32
    have hmul : (P : ℝ) ^ ((63 : ℝ) / 32) * (P : ℝ) ^ ((1 : ℝ) / 32) = (P : ℝ) ^ 2 := by
      rw [← Real.rpow_add hP_pos]; norm_num
    nlinarith only [hq_le, hP32_4, hmul, Real.rpow_nonneg hP_pos.le ((63 : ℝ) / 32)]
  have hlogP : 1 + Real.log (P : ℝ) ≤ C_log * (P : ℝ) ^ ((1 : ℝ) / 5000) :=
    hlog_bound (P : ℝ) hP_ge1 (by nlinarith only [hP_ge1])
  have hlogq : 1 + Real.log (q : ℝ) ≤ C_log * (P : ℝ) ^ ((1 : ℝ) / 5000) :=
    hlog_bound (q : ℝ) (by exact_mod_cast hq1) hq_le_4P2
  have hlogP_nn : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg hP_ge1
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
  -- Apply Vaughan's identity
  rw [vaughan_identity_T_sum P U U hU1 hU1 hUVP α]
  let S0 : ℂ := ∑ n ∈ Icc 1 U, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2)
  let S1 : ℂ := ∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
    ∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * ePhase (α * ((d * k : ℕ) : ℝ) ^ 2)
  let S2 : ℂ := ∑ m ∈ Icc 1 (U * U), (vaughanCoeffA U U m : ℂ) *
    ∑ k ∈ Icc 1 (P / m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)
  let S3 : ℂ := ∑ m ∈ Icc (U + 1) (P / U), (vaughanCoeffB U m : ℂ) *
    ∑ k ∈ Icc (U + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
      ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)
  change ‖S0 + S1 - S2 - S3‖ ≤ C_min * (P : ℝ) ^ ((1999 : ℝ) / 2000)
  have htri_all : ‖S0 + S1 - S2 - S3‖ ≤ ‖S0‖ + ‖S1‖ + ‖S2‖ + ‖S3‖ := by
    have h1 := norm_sub_le (S0 + S1 - S2) S3
    have h2 := norm_sub_le (S0 + S1) S2
    have h3 := norm_add_le S0 S1
    linarith
  -- Bound S0
  have hS0 : ‖S0‖ ≤ 4 * (P : ℝ) ^ ((1999 : ℝ) / 2000) := by
    have h1 : ‖S0‖ ≤ (U : ℝ) * Real.log (P : ℝ) := by
      calc ‖S0‖ ≤ ∑ n ∈ Icc 1 U, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _n ∈ Icc 1 U, Real.log (P : ℝ) := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            rw [norm_mul, norm_ePhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hnP : n ≤ P := (mem_Icc.mp hn).2.trans ((Nat.le_mul_self U).trans hUVP)
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn).1) (by exact_mod_cast hnP))
        _ = (U : ℝ) * Real.log (P : ℝ) := by simp [Nat.card_Icc]
    have hlog_le_half : Real.log (P : ℝ) ≤ 2 * (P : ℝ) ^ ((1 : ℝ) / 2) := by
      have := log_le_rpow_div (ε := (1 : ℝ) / 2) (x := (P : ℝ)) (by norm_num) hP_pos
      linarith
    calc ‖S0‖ ≤ (P : ℝ) ^ ((1 : ℝ) / 160) * (2 * (P : ℝ) ^ ((1 : ℝ) / 2)) :=
          h1.trans (mul_le_mul hU_le hlog_le_half hlogP_nn (Real.rpow_nonneg hP_pos.le _))
      _ = 2 * (P : ℝ) ^ ((81 : ℝ) / 160) := by
          rw [mul_left_comm, ← Real.rpow_add hP_pos]; norm_num
      _ ≤ 4 * (P : ℝ) ^ ((1999 : ℝ) / 2000) := by
          have := Real.rpow_le_rpow_of_exponent_le hP_ge1 (show (81 : ℝ) / 160 ≤ 1999 / 2000 by norm_num)
          linarith [Real.rpow_nonneg hP_pos.le ((1999 : ℝ) / 2000)]
  -- Unified Type-I bound for any M <= U * U
  have hTypeI_any : ∀ (M : ℕ) (_hM1 : 1 ≤ M) (hMle : M ≤ U * U) (A B : ℕ → ℕ)
      (_hAB : ∀ m ∈ Icc 1 M, 1 ≤ A m ∧ B m ≤ P / m),
      (∑ m ∈ Icc 1 M, ‖∑ k ∈ Icc (A m) (B m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖) ≤
        C_I * (P : ℝ) ^ ((998 : ℝ) / 1000) :=
    fun M hM1 hMle A B hAB => minorArc_typeI_helper P U q a α C_d C_log hP1 hP_pos hP_ge1
      hUV_le_rpow hUVP hq1 hqpos hcop happrox hq_ge hq_le hCd_ge1 hClog_ge1 hlogP hlogq
      hdiv_bound M hM1 hMle A B hAB
  -- Bound S1 via Abel summation + hTypeI_any
  have hS1 : ‖S1‖ ≤ C_log * C_I * (P : ℝ) ^ ((1999 : ℝ) / 2000) := by
    have hlog_tel_R : (∑ j ∈ Icc 1 (P - 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ))) =
        Real.log (P : ℝ) := by
      have hgen : ∀ n : ℕ, 1 ≤ n →
          (∑ j ∈ Icc 1 (n - 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ))) = Real.log (n : ℝ) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hsplit : Icc 1 (m + 1 - 1) = insert m (Icc 1 (m - 1)) := by
            ext j; simp only [mem_Icc, mem_insert]; omega
          have hnot : m ∉ Icc 1 (m - 1) := by simp only [mem_Icc]; omega
          rw [hsplit, Finset.sum_insert hnot, ih]
          push_cast; ring
      exact hgen P hP1
    have hinner_d : ∀ d ∈ Icc 1 U,
        ‖∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * ePhase (α * ((d * k : ℕ) : ℝ) ^ 2)‖ ≤
          ∑ j ∈ Icc 1 (P - 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) *
            ‖∑ k ∈ Icc (j + 1) (P / d), ePhase (α * ((d * k : ℕ) : ℝ) ^ 2)‖ := by
      intro d _
      rw [sum_log_mul_eq_abel (P / d) (fun k => ePhase (α * ((d * k : ℕ) : ℝ) ^ 2))]
      have hpad : (∑ j ∈ Icc 1 (P / d - 1),
            ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) *
              ∑ k ∈ Icc (j + 1) (P / d), ePhase (α * ((d * k : ℕ) : ℝ) ^ 2)) =
          ∑ j ∈ Icc 1 (P - 1),
            ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) *
              ∑ k ∈ Icc (j + 1) (P / d), ePhase (α * ((d * k : ℕ) : ℝ) ^ 2) := by
        refine Finset.sum_subset (Icc_subset_Icc le_rfl (Nat.sub_le_sub_right (Nat.div_le_self P d) 1)) ?_
        intro j hj hnot
        have hjgt : P / d ≤ j := by
          simp only [mem_Icc] at hj hnot
          omega
        have hemp : Icc (j + 1) (P / d) = ∅ := by
          ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty, mul_zero]
      rw [hpad]
      calc ‖∑ j ∈ Icc 1 (P - 1),
              ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) *
                ∑ k ∈ Icc (j + 1) (P / d), ePhase (α * ((d * k : ℕ) : ℝ) ^ 2)‖
          ≤ ∑ j ∈ Icc 1 (P - 1),
              ‖((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) *
                ∑ k ∈ Icc (j + 1) (P / d), ePhase (α * ((d * k : ℕ) : ℝ) ^ 2)‖ := norm_sum_le _ _
        _ = ∑ j ∈ Icc 1 (P - 1),
              (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) *
                ‖∑ k ∈ Icc (j + 1) (P / d), ePhase (α * ((d * k : ℕ) : ℝ) ^ 2)‖ := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
            have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
            have hle : Real.log (j : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) :=
              Real.log_le_log (by exact_mod_cast (show 0 < j by omega)) (by exact_mod_cast (by omega : j ≤ j + 1))
            linarith
    have hnorm_mu : ∀ d : ℕ, ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
      intro d
      by_cases hsq : Squarefree d
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · simp [ArithmeticFunction.moebius, hsq]
    have hS1_step : ‖S1‖ ≤ Real.log (P : ℝ) * (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) := by
      calc ‖S1‖
          ≤ ∑ d ∈ Icc 1 U, ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              ∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * ePhase (α * ((d * k : ℕ) : ℝ) ^ 2)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ d ∈ Icc 1 U, ∑ j ∈ Icc 1 (P - 1),
              (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) *
                ‖∑ k ∈ Icc (j + 1) (P / d), ePhase (α * ((d * k : ℕ) : ℝ) ^ 2)‖ := by
            refine Finset.sum_le_sum (fun d hd => ?_)
            rw [norm_mul]
            calc ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ *
                    ‖∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * ePhase (α * ((d * k : ℕ) : ℝ) ^ 2)‖
                ≤ 1 * ‖∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * ePhase (α * ((d * k : ℕ) : ℝ) ^ 2)‖ :=
                  mul_le_mul_of_nonneg_right (hnorm_mu d) (norm_nonneg _)
              _ = ‖∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * ePhase (α * ((d * k : ℕ) : ℝ) ^ 2)‖ :=
                  one_mul _
              _ ≤ _ := hinner_d d hd
        _ = ∑ j ∈ Icc 1 (P - 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) *
              ∑ d ∈ Icc 1 U, ‖∑ k ∈ Icc (j + 1) (P / d), ePhase (α * ((d * k : ℕ) : ℝ) ^ 2)‖ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
        _ ≤ ∑ j ∈ Icc 1 (P - 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) *
              (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hdiff_nn : 0 ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) := by
              have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
              have hle : Real.log (j : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) :=
                Real.log_le_log (by exact_mod_cast (show 0 < j by omega))
                  (by exact_mod_cast (by omega : j ≤ j + 1))
              linarith
            refine mul_le_mul_of_nonneg_left ?_ hdiff_nn
            exact hTypeI_any U hU1 (Nat.le_mul_self U) (fun _ => j + 1) (fun d => P / d)
              (fun _ _ => ⟨by omega, le_rfl⟩)
        _ = (∑ j ∈ Icc 1 (P - 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ))) *
              (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) := (Finset.sum_mul _ _ _).symm
        _ = Real.log (P : ℝ) * (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) := by rw [hlog_tel_R]
    calc ‖S1‖ ≤ (C_log * (P : ℝ) ^ ((1 : ℝ) / 5000)) * (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) :=
          hS1_step.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = C_log * C_I * ((P : ℝ) ^ ((1 : ℝ) / 5000) * (P : ℝ) ^ ((998 : ℝ) / 1000)) := by ring
      _ = C_log * C_I * (P : ℝ) ^ ((1 : ℝ) / 5000 + (998 : ℝ) / 1000) := by rw [← Real.rpow_add hP_pos]
      _ ≤ C_log * C_I * (P : ℝ) ^ ((1999 : ℝ) / 2000) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)) (by positivity)
  -- Bound S2 via abs_vaughanCoeffA_le + hTypeI_any
  have hS2 : ‖S2‖ ≤ C_log * C_I * (P : ℝ) ^ ((1999 : ℝ) / 2000) := by
    have hS2_step : ‖S2‖ ≤ Real.log (P : ℝ) * (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) := by
      calc ‖S2‖
          ≤ ∑ m ∈ Icc 1 (U * U), ‖(vaughanCoeffA U U m : ℂ) *
              ∑ k ∈ Icc 1 (P / m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Icc 1 (U * U), Real.log (P : ℝ) *
              ‖∑ k ∈ Icc 1 (P / m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖ := by
            refine Finset.sum_le_sum (fun m hm => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
            have hmP : m ≤ P := (mem_Icc.mp hm).2.trans hUVP
            have hcm : |vaughanCoeffA U U m| ≤ Real.log (P : ℝ) :=
              (abs_vaughanCoeffA_le U U m).trans
                (Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hmP))
            exact mul_le_mul_of_nonneg_right hcm (norm_nonneg _)
        _ = Real.log (P : ℝ) * ∑ m ∈ Icc 1 (U * U),
              ‖∑ k ∈ Icc 1 (P / m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ Real.log (P : ℝ) * (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) :=
            mul_le_mul_of_nonneg_left
              (hTypeI_any (U * U) (Nat.mul_pos hU1 hU1) le_rfl (fun _ => 1) (fun m => P / m)
                (fun _ _ => ⟨le_rfl, le_rfl⟩)) hlogP_nn
    calc ‖S2‖ ≤ (C_log * (P : ℝ) ^ ((1 : ℝ) / 5000)) * (C_I * (P : ℝ) ^ ((998 : ℝ) / 1000)) :=
          hS2_step.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = C_log * C_I * ((P : ℝ) ^ ((1 : ℝ) / 5000) * (P : ℝ) ^ ((998 : ℝ) / 1000)) := by ring
      _ = C_log * C_I * (P : ℝ) ^ ((1 : ℝ) / 5000 + (998 : ℝ) / 1000) := by rw [← Real.rpow_add hP_pos]
      _ ≤ C_log * C_I * (P : ℝ) ^ ((1999 : ℝ) / 2000) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)) (by positivity)
  -- Bound S3 via dyadic decomposition + typeII_dyadic_bound
  have hS3 : ‖S3‖ ≤ 4 * C_log * C_II * (P : ℝ) ^ ((1999 : ℝ) / 2000) :=
    minorArc_S3_helper P U q a α C_d C_log hP1 hP_pos hP_ge1 hU1 hU_ge_half
      hq1 hqpos hcop happrox hq_ge hq_le hCd_ge1 hClog_ge1 hlogP hlogq hdiv_bound
  have hfinal : ‖S0‖ + ‖S1‖ + ‖S2‖ + ‖S3‖ ≤ C_min * (P : ℝ) ^ ((1999 : ℝ) / 2000) := by
    dsimp only [C_min]
    linarith
  exact htri_all.trans hfinal

/-- Minor-arc integral bound combining the pointwise power saving with Hua's 4th moment. -/
theorem minorArc_integral_bound :
    ∃ C_m : ℝ, ∃ P₀ : ℕ, 0 < C_m ∧ 100 ≤ P₀ ∧
      ∀ (N : ℕ), P₀ ^ 2 ≤ N →
        let P := Nat.sqrt N
        let Q := Nat.floor ((P : ℝ) ^ ((1 : ℝ) / 32))
        ‖∫ α in minorSet Q N, T_sum P α ^ 5 * ePhase (-(N : ℝ) * α)‖ ≤
          C_m * (P : ℝ) ^ ((5999 : ℝ) / 2000) * (Real.log (P : ℝ) + 1) ^ 7 := by
  obtain ⟨C_min, P₀, hCmin_pos, hP0, hpt⟩ := minorArc_T_sum_bound
  refine ⟨24 * C_min, P₀, by positivity, hP0, fun N hN => ?_⟩
  dsimp only
  set P : ℕ := Nat.sqrt N
  set Q : ℕ := Nat.floor ((P : ℝ) ^ ((1 : ℝ) / 32))
  have hP_ge : P₀ ≤ P := Nat.le_sqrt.mpr (by simpa [sq] using hN)
  have hP2 : 2 ≤ P := le_trans (by omega : 2 ≤ 100) (hP0.trans hP_ge)
  have hP1 : 1 ≤ P := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  let a : ℝ := -(Q : ℝ) / (N : ℝ)
  have ha1 : a + 1 = 1 - (Q : ℝ) / (N : ℝ) := by dsimp only [a]; ring
  have hsub : minorSet Q N ⊆ Set.Icc a (a + 1) := by
    intro α hα
    rw [ha1]
    exact hα.1
  have hcontT4 : Continuous (fun α => ‖T_sum P α‖ ^ 4) := (continuous_T_sum P).norm.pow 4
  have hint_Icc_T4 : IntegrableOn (fun α => ‖T_sum P α‖ ^ 4) (Set.Icc a (a + 1)) volume :=
    hcontT4.integrableOn_Icc
  have hint_minor_T4 : IntegrableOn (fun α => ‖T_sum P α‖ ^ 4) (minorSet Q N) volume :=
    hint_Icc_T4.mono_set hsub
  have hcont_f : Continuous (fun α => ‖T_sum P α ^ 5 * ePhase (-(N : ℝ) * α)‖) :=
    (((continuous_T_sum P).pow 5).mul (continuous_ePhase.comp (by fun_prop))).norm
  have hint_minor_f : IntegrableOn (fun α => ‖T_sum P α ^ 5 * ePhase (-(N : ℝ) * α)‖) (minorSet Q N) volume :=
    hcont_f.integrableOn_Icc.mono_set hsub
  have hstep1 : ‖∫ α in minorSet Q N, T_sum P α ^ 5 * ePhase (-(N : ℝ) * α)‖ ≤
      ∫ α in minorSet Q N, ‖T_sum P α ^ 5 * ePhase (-(N : ℝ) * α)‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have hstep2 : (∫ α in minorSet Q N, ‖T_sum P α ^ 5 * ePhase (-(N : ℝ) * α)‖) ≤
      ∫ α in minorSet Q N, (C_min * (P : ℝ) ^ ((1999 : ℝ) / 2000)) * ‖T_sum P α‖ ^ 4 := by
    refine MeasureTheory.setIntegral_mono_on hint_minor_f (hint_minor_T4.const_mul _) ?_ ?_
    · exact measurableSet_Icc.diff
        (Finset.measurableSet_biUnion (majorIndex Q) (fun _ _ => measurableSet_Icc))
    · intro α hα
      rw [norm_mul, norm_pow, norm_ePhase, mul_one]
      have hpow5 : ‖T_sum P α‖ ^ 5 = ‖T_sum P α‖ * ‖T_sum P α‖ ^ 4 := by ring
      rw [hpow5]
      exact mul_le_mul_of_nonneg_right (hpt N hN α hα) (pow_nonneg (norm_nonneg _) 4)
  have hstep3 : (∫ α in minorSet Q N, (C_min * (P : ℝ) ^ ((1999 : ℝ) / 2000)) * ‖T_sum P α‖ ^ 4) ≤
      (C_min * (P : ℝ) ^ ((1999 : ℝ) / 2000)) * ∫ α in a..(a + 1), ‖T_sum P α‖ ^ 4 := by
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hset : (∫ α in minorSet Q N, ‖T_sum P α‖ ^ 4) ≤
        ∫ α in Set.Icc a (a + 1), ‖T_sum P α‖ ^ 4 :=
      MeasureTheory.setIntegral_mono_set hint_Icc_T4
        (Filter.Eventually.of_forall (fun _ => pow_nonneg (norm_nonneg _) 4))
        (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]))
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 1)] at hset
    exact hset
  have h4 := fourth_moment_T_sum P hP2 a
  have hlog_nn : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by exact_mod_cast hP1)
  have h4_clean : (∫ α in a..(a + 1), ‖T_sum P α‖ ^ 4) ≤
      24 * (P : ℝ) ^ 2 * (Real.log (P : ℝ) + 1) ^ 7 := by
    have hlog4 : (Real.log (P : ℝ)) ^ 4 ≤ (Real.log (P : ℝ) + 1) ^ 4 :=
      pow_le_pow_left₀ hlog_nn (by linarith) 4
    have hlog3 : (1 + 2 * Real.log (P : ℝ)) ^ 3 ≤ 8 * (Real.log (P : ℝ) + 1) ^ 3 := by
      have h1 : 1 + 2 * Real.log (P : ℝ) ≤ 2 * (Real.log (P : ℝ) + 1) := by linarith
      calc (1 + 2 * Real.log (P : ℝ)) ^ 3 ≤ (2 * (Real.log (P : ℝ) + 1)) ^ 3 :=
            pow_le_pow_left₀ (by linarith) h1 3
        _ = 8 * (Real.log (P : ℝ) + 1) ^ 3 := by ring
    calc (∫ α in a..(a + 1), ‖T_sum P α‖ ^ 4)
        ≤ (Real.log (P : ℝ)) ^ 4 * (3 * (P : ℝ) ^ 2 * (1 + 2 * Real.log (P : ℝ)) ^ 3) := h4
      _ ≤ (Real.log (P : ℝ) + 1) ^ 4 * (3 * (P : ℝ) ^ 2 * (8 * (Real.log (P : ℝ) + 1) ^ 3)) :=
          mul_le_mul hlog4 (mul_le_mul_of_nonneg_left hlog3 (by positivity)) (by positivity) (by positivity)
      _ = 24 * (P : ℝ) ^ 2 * (Real.log (P : ℝ) + 1) ^ 7 := by ring
  have hrpow : (P : ℝ) ^ ((1999 : ℝ) / 2000) * (P : ℝ) ^ 2 = (P : ℝ) ^ ((5999 : ℝ) / 2000) := by
    rw [← Real.rpow_natCast (P : ℝ) 2, ← Real.rpow_add hP_pos]
    norm_num
  calc ‖∫ α in minorSet Q N, T_sum P α ^ 5 * ePhase (-(N : ℝ) * α)‖
      ≤ (C_min * (P : ℝ) ^ ((1999 : ℝ) / 2000)) * ∫ α in a..(a + 1), ‖T_sum P α‖ ^ 4 :=
        hstep1.trans (hstep2.trans hstep3)
    _ ≤ (C_min * (P : ℝ) ^ ((1999 : ℝ) / 2000)) * (24 * (P : ℝ) ^ 2 * (Real.log (P : ℝ) + 1) ^ 7) :=
        mul_le_mul_of_nonneg_left h4_clean (by positivity)
    _ = 24 * C_min * ((P : ℝ) ^ ((1999 : ℝ) / 2000) * (P : ℝ) ^ 2) * (Real.log (P : ℝ) + 1) ^ 7 := by ring
    _ = 24 * C_min * (P : ℝ) ^ ((5999 : ℝ) / 2000) * (Real.log (P : ℝ) + 1) ^ 7 := by rw [hrpow]

end

end Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
