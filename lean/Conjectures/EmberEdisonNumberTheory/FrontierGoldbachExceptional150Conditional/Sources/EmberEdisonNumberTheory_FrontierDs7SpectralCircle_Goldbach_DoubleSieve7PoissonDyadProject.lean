import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7SpectralCircle_Goldbach_DoubleSieve7PoissonDyad

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7PoissonDyadProject (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7

open Finset Function DS5Plan DoubleSieve5TypeI2Shell
open scoped ContDiff

noncomputable section

theorem dualPhase_unitsMap {q h c : ℕ} [NeZero q] [NeZero h] (hh : h ∣ q)
    (z : (ZMod h)ˣ) (hz : (z : ZMod h) = c) (a : (ZMod q)ˣ) (n : ℕ) (k : ℤ) :
    ZMod.stdAddChar ((↑((-1 : (ZMod h)ˣ) * z⁻¹ * (ZMod.unitsMap hh a)⁻¹) : ZMod h) *
      (k : ZMod h) * invResidue n) = dualPhase c n (ZMod.unitsMap hh a : ZMod h) k := by
  unfold dualPhase
  rw [Units.val_mul, Units.val_mul, Units.coe_neg_one, ← ZMod.inv_coe_unit, ← ZMod.inv_coe_unit, hz]
  ring_nf

theorem project_common_rectangle {q h : ℕ} [NeZero q] [NeZero h] (hh : h ∣ q)
    (c : ℕ) (I : Finset ℕ) (S : Finset (ℤ × ℤ)) (J : Finset ℤ) (P : ℂ)
    (hJ : ∀ p ∈ S, p.1 * p.2 ≠ 0 → p.1 * p.2 ∈ J)
    (W : ℕ → ℤ × ℤ → ℂ) (a : (ZMod q)ˣ) :
    project (fun v => P * ∑ n ∈ I.filter (fun n => n.Coprime h), ∑ p ∈ S,
      W n p * dualPhase c n (ZMod.unitsMap hh v : ZMod h) (p.1 * p.2)) a =
    project (fun v => P * shortPoissonSum c I J 0 (fun n k _ => dualCoefficient S (W n) k)
      (ZMod.unitsMap hh v : ZMod h)) a := by
  let I' := I.filter (fun n => n.Coprime h)
  let F (v : (ZMod q)ˣ) := P * ∑ n ∈ I', ∑ p ∈ S,
    W n p * dualPhase c n (ZMod.unitsMap hh v : ZMod h) (p.1 * p.2)
  let G (v : (ZMod q)ˣ) := P * shortPoissonSum c I J 0 (fun n k _ => dualCoefficient S (W n) k)
    (ZMod.unitsMap hh v : ZMod h)
  let A := P * ∑ n ∈ I', ∑ p ∈ S.filter (fun p => p.1 * p.2 = 0), W n p
  have hsplit (v : (ZMod q)ˣ) (n : ℕ) :
      (∑ p ∈ S, W n p * dualPhase c n (ZMod.unitsMap hh v : ZMod h) (p.1 * p.2)) =
        (∑ k ∈ J, dualCoefficient S (W n) k * dualPhase c n (ZMod.unitsMap hh v : ZMod h) k) +
          ∑ p ∈ S.filter (fun p => p.1 * p.2 = 0), W n p := by
    let phase := dualPhase c n (ZMod.unitsMap hh v : ZMod h)
    rw [← dual_group_sum S J (W n) phase hJ]
    have haxis : (∑ p ∈ S.filter (fun p => p.1 * p.2 = 0), W n p) =
        ∑ p ∈ S.filter (fun p => p.1 * p.2 = 0), W n p * phase (p.1 * p.2) := by
      refine sum_congr rfl fun p hp => ?_
      simp [phase, dualPhase, (mem_filter.mp hp).2]
    rw [haxis]
    simpa only [not_not] using (sum_filter_add_sum_filter_not S
      (fun p => p.1 * p.2 ≠ 0) (fun p => W n p * phase (p.1 * p.2))).symm
  have he : (fun v => F v - G v) = fun _ => A := by
    funext v
    unfold F G A shortPoissonSum
    simp_rw [hsplit v]
    rw [sum_add_distrib]
    ring
  have hφ : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hconst : project (fun _ : (ZMod q)ˣ => A) a = 0 := by
    simp only [project, sum_const, card_univ, ZMod.card_units_eq_totient,
      nsmul_eq_mul, mul_comm (q.totient : ℂ), mul_div_cancel_right₀ _ hφ, sub_self]
  have hproj := project_sub F G a
  rw [he, hconst] at hproj
  exact sub_eq_zero.mp hproj.symm

private theorem projected_gcd_eq {g h V : ℕ} [NeZero (g * h)]
    (hgV : g ∣ V) (hc : h.Coprime (V / g)) :
    (g * h).gcd V = g := by
  have hq := NeZero.pos (g * h)
  have hg : 0 < g := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hq)
  rw [← gcd_mul_eq_left_iff hg] at hc
  rwa [Nat.mul_div_cancel_left' hgV] at hc

private theorem projected_height_eq {g h V : ℕ} [NeZero (g * h)]
    (hgd : (g * h).gcd V = g) :
    h = (g * h) / (g * h).gcd V := by
  have hq := NeZero.pos (g * h)
  have hg : 0 < g := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hq)
  rw [hgd, Nat.mul_div_cancel_left _ hg]

private theorem projected_unit_coe {g h V : ℕ} [NeZero h]
    (hc : h.Coprime (V / g)) (hgd : (g * h).gcd V = g) :
    (ZMod.unitOfCoprime (V / g) hc.symm : ZMod h) =
      ((V / (g * h).gcd V : ℕ) : ZMod h) := by
  rw [hgd, ZMod.coe_unitOfCoprime]

private theorem projected_phase_transport {q h c : ℕ} [NeZero q] [NeZero h]
    (hh : h ∣ q) (z : (ZMod h)ˣ) (hz : (z : ZMod h) = c)
    (v : (ZMod q)ˣ) (n : ℕ) (k : ℤ) :
    ZMod.stdAddChar ((↑((-1 : (ZMod h)ˣ) * z⁻¹ * (ZMod.unitsMap hh v)⁻¹) : ZMod h) *
      (k : ZMod h) * invResidue n) =
      dualPhase c n (ZMod.unitsMap hh v : ZMod h) k :=
  dualPhase_unitsMap hh z hz v n k

private theorem commonPoissonCoeff_apply (S : Finset (ℤ × ℤ)) (A B H : ℝ)
    (c : ℕ → ℂ) (W : ℕ → ℝ → ℝ → ℂ) (n : ℕ) (k : ℤ) (u : ℝ) :
    commonPoissonCoeff S A B H c W n k u =
      dualCoefficient S (fun p => c n * modulusScaledFT (W n) A B H p u) k := rfl

private theorem projected_poisson_identity {q h : ℕ} [NeZero q] [NeZero h]
    (hh : h ∣ q) (c : ℕ) (I : Finset ℕ) (S : Finset (ℤ × ℤ)) (J : Finset ℤ)
    (P : ℂ) (W : ℕ → ℤ × ℤ → ℂ) (f : ℕ → ℤ → ℝ → ℂ) (u : ℝ)
    (hJ : ∀ p ∈ S, p.1 * p.2 ≠ 0 → p.1 * p.2 ∈ J)
    (hf : ∀ n k, f n k u = dualCoefficient S (W n) k) (a : (ZMod q)ˣ) :
    project (fun v => P * ∑ n ∈ I.filter (fun n => n.Coprime h), ∑ p ∈ S,
      W n p * dualPhase c n (ZMod.unitsMap hh v : ZMod h) (p.1 * p.2)) a =
    project (fun v => P * shortPoissonSum c I J u f
      (ZMod.unitsMap hh v : ZMod h)) a := by
  have hrect := project_common_rectangle hh c I S J P hJ W a
  unfold shortPoissonSum at hrect
  unfold shortPoissonSum
  simp_rw [hf]
  exact hrect

private theorem projected_error_of_local {q : ℕ} [NeZero q]
    {f g target : (ZMod q)ˣ → ℂ} {E : ℝ} (a : (ZMod q)ˣ)
    (hlocal : ∀ v, ‖f v - g v‖ ≤ E)
    (hg : project g a = project target a) :
    ‖project f a - project target a‖ ≤ 2 * E := by
  rw [← hg, ← project_sub]
  exact norm_project_le_uniform hlocal a

private theorem norm_le_of_eq {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hz : z₁ = z₂) (hr : r₁ = r₂) (hbound : ‖z₁‖ ≤ r₁) : ‖z₂‖ ≤ r₂ := by
  rw [← hz, ← hr]
  exact hbound

set_option maxHeartbeats 2400000 in
private theorem projected_local_error_exists {r : ℝ} (Derv : ℕ → ℝ)
    (hDerv : ∀ j, 0 ≤ Derv j) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X g h d₀ d₁ d₂ t₁ t₂ : ℕ) [NeZero (g * h)] [NeZero h]
      (b : TwoSmoothBox) (W : ℕ → ℝ → ℝ → ℂ) (H : ℝ)
      (V c : ℕ) (A B T : ℝ) (S : Finset (ℤ × ℤ)) (I : Finset ℕ) (hh : h ∣ g * h),
      V = d₀ * (d₁ * t₁) * (d₂ * t₂) →
      c = V / g →
      A = b.left / (d₁ * t₁ : ℕ) →
      B = b.right / (d₂ * t₂ : ℕ) →
      T = A * B / h →
      S = commonRectangle X r A B H →
      I = dividedShort X g 1 d₀ b →
      g ∣ V → h.Coprime c → d₀ ∣ g →
      0 < H → (h : ℝ) / H ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) →
      1 ≤ x X → (x X)⁻¹ ≤ A / h → (x X)⁻¹ ≤ B / h → T ≤ x X ^ 2 →
      0 ≤ L X → L X ≤ 2 * x X →
      (∀ n, ContDiff ℝ ∞ (uncurry (W n))) →
      (∀ n u v, u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3 → W n u v = 0) →
      (∀ n j p, ‖iteratedFDeriv ℝ j (uncurry (W n)) p‖ ≤
        Derv j * x X ^ (11 * r * j) * L X ^ 2) →
      ∀ a : (ZMod (g * h))ˣ,
        ‖smoothChart X b d₀ d₁ d₂ t₁ t₂ W a -
          (T : ℂ) * ∑ n ∈ I.filter (fun n => n.Coprime h), ∑ p ∈ S,
            (b.c (d₀ * n) * modulusScaledFT (W (d₀ * n)) A B H p ((h : ℝ) / H)) *
              dualPhase c n (ZMod.unitsMap hh a : ZMod h) (p.1 * p.2)‖ ≤
          C * x X ^ (-50 : ℝ) * ∑ n ∈ I.filter (fun n => n.Coprime h), ‖b.c (d₀ * n)‖ := by
  obtain ⟨C, hC, ht⟩ := common_poisson_truncation Derv hDerv hr
  refine ⟨C, hC, ?_⟩
  intro X g h d₀ d₁ d₂ t₁ t₂ _ _ b W H V c A B T S I hh hV hcdef hAdef hBdef hTdef hSdef hIdef
    hgV hc hd hH hDy hx hA hB hT hL hLX hW hS hder a
  have hq := NeZero.pos (g * h)
  have hg : 0 < g := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hq)
  have hcV : h.Coprime (V / g) := by
    rw [hcdef] at hc
    exact hc
  have hgd := projected_gcd_eq hgV hcV
  have hhv := projected_height_eq hgd
  have hhv₀ : h = (g * h) / (g * h).gcd (d₀ * (d₁ * t₁) * (d₂ * t₂)) := by
    rw [hV] at hhv
    exact hhv
  have hdq : d₀ ∣ g * h := hd.trans (dvd_mul_right _ _)
  have hd₀ : 0 < d₀ := Nat.pos_of_dvd_of_pos hd hg
  let z := ZMod.unitOfCoprime (V / g) hcV.symm
  have hz : (z : ZMod h) = ((V / (g * h).gcd V : ℕ) : ZMod h) :=
    projected_unit_coe hcV hgd
  have hzc : (z : ZMod h) = c := by
    have hzc₀ : (z : ZMod h) = ((V / g : ℕ) : ZMod h) :=
      ZMod.coe_unitOfCoprime _ _
    rw [hcdef]
    exact hzc₀
  have hz₀ : (z : ZMod h) =
      (((d₀ * (d₁ * t₁) * (d₂ * t₂)) / (g * h).gcd
        (d₀ * (d₁ * t₁) * (d₂ * t₂)) : ℕ) : ZMod h) := by
    rw [hV] at hz
    exact hz
  have hA₀ : (x X)⁻¹ ≤ (b.left / (d₁ * t₁ : ℕ)) / h := by
    rw [hAdef] at hA
    exact hA
  have hB₀ : (x X)⁻¹ ≤ (b.right / (d₂ * t₂ : ℕ)) / h := by
    rw [hBdef] at hB
    exact hB
  have hT₀ : (b.left / (d₁ * t₁ : ℕ)) * (b.right / (d₂ * t₂ : ℕ)) / h ≤ x X ^ 2 := by
    rw [hTdef, hAdef, hBdef] at hT
    exact hT
  have hcommon :
      ‖smoothChart X b d₀ d₁ d₂ t₁ t₂ W a -
        (((b.left / (d₁ * t₁ : ℕ)) * (b.right / (d₂ * t₂ : ℕ)) / h : ℝ) : ℂ) *
          ∑ n ∈ dividedShort X (g * h) h d₀ b, ∑ p ∈
            commonRectangle X r (b.left / (d₁ * t₁ : ℕ)) (b.right / (d₂ * t₂ : ℕ)) H,
            (b.c (d₀ * n) * modulusScaledFT (W (d₀ * n))
              (b.left / (d₁ * t₁ : ℕ)) (b.right / (d₂ * t₂ : ℕ)) H p ((h : ℝ) / H)) *
              ZMod.stdAddChar ((↑((-1 : (ZMod h)ˣ) * z⁻¹ *
                (ZMod.unitsMap hh a)⁻¹) : ZMod h) * (↑(p.1 * p.2) : ZMod h) *
                invResidue n)‖ ≤
      C * x X ^ (-50 : ℝ) * ∑ n ∈ dividedShort X (g * h) h d₀ b, ‖b.c (d₀ * n)‖ := by
    exact ht X (g * h) h d₀ d₁ d₂ t₁ t₂ b W H hdq hh hhv₀ hH hDy hx hA₀ hB₀ hT₀
      hL hLX hW hS hder z hz₀ a
  have hI₀ : dividedShort X (g * h) h d₀ b = I.filter (fun n => n.Coprime h) := by
    rw [dividedShort_eq_filter hd₀ hd, hIdef]
  have hS₀ : commonRectangle X r (b.left / (d₁ * t₁ : ℕ))
      (b.right / (d₂ * t₂ : ℕ)) H = S := by
    rw [← hAdef, ← hBdef, hSdef]
  have hTeq : (((b.left / (d₁ * t₁ : ℕ)) * (b.right / (d₂ * t₂ : ℕ)) / h : ℝ) : ℂ) =
      (T : ℂ) := by
    rw [← hAdef, ← hBdef, hTdef]
  have hinner (n : ℕ) :
      (∑ p ∈ commonRectangle X r (b.left / (d₁ * t₁ : ℕ))
        (b.right / (d₂ * t₂ : ℕ)) H,
        (b.c (d₀ * n) * modulusScaledFT (W (d₀ * n))
          (b.left / (d₁ * t₁ : ℕ)) (b.right / (d₂ * t₂ : ℕ)) H p ((h : ℝ) / H)) *
          ZMod.stdAddChar ((↑((-1 : (ZMod h)ˣ) * z⁻¹ *
            (ZMod.unitsMap hh a)⁻¹) : ZMod h) * (↑(p.1 * p.2) : ZMod h) *
            invResidue n)) =
      (∑ p ∈ S, (b.c (d₀ * n) * modulusScaledFT (W (d₀ * n)) A B H p ((h : ℝ) / H)) *
        dualPhase c n (ZMod.unitsMap hh a : ZMod h) (p.1 * p.2)) := by
    refine Finset.sum_congr hS₀ fun p _ => ?_
    rw [projected_phase_transport hh z hzc a n (p.1 * p.2)]
    rw [← hAdef, ← hBdef]
  have houter :
      (∑ n ∈ dividedShort X (g * h) h d₀ b, ∑ p ∈
        commonRectangle X r (b.left / (d₁ * t₁ : ℕ)) (b.right / (d₂ * t₂ : ℕ)) H,
        (b.c (d₀ * n) * modulusScaledFT (W (d₀ * n))
          (b.left / (d₁ * t₁ : ℕ)) (b.right / (d₂ * t₂ : ℕ)) H p ((h : ℝ) / H)) *
          ZMod.stdAddChar ((↑((-1 : (ZMod h)ˣ) * z⁻¹ *
            (ZMod.unitsMap hh a)⁻¹) : ZMod h) * (↑(p.1 * p.2) : ZMod h) *
            invResidue n)) =
      (∑ n ∈ I.filter (fun n => n.Coprime h), ∑ p ∈ S,
        (b.c (d₀ * n) * modulusScaledFT (W (d₀ * n)) A B H p ((h : ℝ) / H)) *
          dualPhase c n (ZMod.unitsMap hh a : ZMod h) (p.1 * p.2)) :=
    Finset.sum_congr hI₀ fun n _ => hinner n
  have hnorm : (∑ n ∈ dividedShort X (g * h) h d₀ b, ‖b.c (d₀ * n)‖) =
      ∑ n ∈ I.filter (fun n => n.Coprime h), ‖b.c (d₀ * n)‖ :=
    Finset.sum_congr hI₀ fun _ _ => rfl
  have happrox :
      (((b.left / (d₁ * t₁ : ℕ)) * (b.right / (d₂ * t₂ : ℕ)) / h : ℝ) : ℂ) *
        ∑ n ∈ dividedShort X (g * h) h d₀ b, ∑ p ∈
          commonRectangle X r (b.left / (d₁ * t₁ : ℕ)) (b.right / (d₂ * t₂ : ℕ)) H,
          (b.c (d₀ * n) * modulusScaledFT (W (d₀ * n))
            (b.left / (d₁ * t₁ : ℕ)) (b.right / (d₂ * t₂ : ℕ)) H p ((h : ℝ) / H)) *
            ZMod.stdAddChar ((↑((-1 : (ZMod h)ˣ) * z⁻¹ *
              (ZMod.unitsMap hh a)⁻¹) : ZMod h) * (↑(p.1 * p.2) : ZMod h) *
              invResidue n) =
      (T : ℂ) * ∑ n ∈ I.filter (fun n => n.Coprime h), ∑ p ∈ S,
        (b.c (d₀ * n) * modulusScaledFT (W (d₀ * n)) A B H p ((h : ℝ) / H)) *
          dualPhase c n (ZMod.unitsMap hh a : ZMod h) (p.1 * p.2) := by
    rw [hTeq, houter]
  have hleft :
      smoothChart X b d₀ d₁ d₂ t₁ t₂ W a -
        (((b.left / (d₁ * t₁ : ℕ)) * (b.right / (d₂ * t₂ : ℕ)) / h : ℝ) : ℂ) *
          ∑ n ∈ dividedShort X (g * h) h d₀ b, ∑ p ∈
            commonRectangle X r (b.left / (d₁ * t₁ : ℕ)) (b.right / (d₂ * t₂ : ℕ)) H,
            (b.c (d₀ * n) * modulusScaledFT (W (d₀ * n))
              (b.left / (d₁ * t₁ : ℕ)) (b.right / (d₂ * t₂ : ℕ)) H p ((h : ℝ) / H)) *
              ZMod.stdAddChar ((↑((-1 : (ZMod h)ˣ) * z⁻¹ *
                (ZMod.unitsMap hh a)⁻¹) : ZMod h) * (↑(p.1 * p.2) : ZMod h) *
                invResidue n) =
      smoothChart X b d₀ d₁ d₂ t₁ t₂ W a -
        (T : ℂ) * ∑ n ∈ I.filter (fun n => n.Coprime h), ∑ p ∈ S,
          (b.c (d₀ * n) * modulusScaledFT (W (d₀ * n)) A B H p ((h : ℝ) / H)) *
            dualPhase c n (ZMod.unitsMap hh a : ZMod h) (p.1 * p.2) :=
    congrArg (fun s : ℂ => smoothChart X b d₀ d₁ d₂ t₁ t₂ W a - s) happrox
  have hright :
      C * x X ^ (-50 : ℝ) * ∑ n ∈ dividedShort X (g * h) h d₀ b, ‖b.c (d₀ * n)‖ =
        C * x X ^ (-50 : ℝ) * ∑ n ∈ I.filter (fun n => n.Coprime h), ‖b.c (d₀ * n)‖ :=
    congrArg (fun s : ℝ => C * x X ^ (-50 : ℝ) * s) hnorm
  exact norm_le_of_eq hleft hright hcommon

private theorem projected_common_poisson_truncation_aux {r : ℝ} (Derv : ℕ → ℝ)
    (hDerv : ∀ j, 0 ≤ Derv j) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X g h d₀ d₁ d₂ t₁ t₂ : ℕ) [NeZero (g * h)] [NeZero h]
      (b : TwoSmoothBox) (W : ℕ → ℝ → ℝ → ℂ) (H : ℝ) (J : Finset ℤ),
      let V := d₀ * (d₁ * t₁) * (d₂ * t₂)
      let c := V / g
      let A := b.left / (d₁ * t₁ : ℕ)
      let B := b.right / (d₂ * t₂ : ℕ)
      let T := A * B / h
      let S := commonRectangle X r A B H
      let I := dividedShort X g 1 d₀ b
      let f := commonPoissonCoeff S A B H (fun n => b.c (d₀ * n)) (fun n => W (d₀ * n))
      let hh : h ∣ g * h := dvd_mul_left _ _
      g ∣ V → h.Coprime c → d₀ ∣ g →
      0 < H → (h : ℝ) / H ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) →
      1 ≤ x X → (x X)⁻¹ ≤ A / h → (x X)⁻¹ ≤ B / h → T ≤ x X ^ 2 →
      0 ≤ L X → L X ≤ 2 * x X →
      (∀ n, ContDiff ℝ ∞ (uncurry (W n))) →
      (∀ n u v, u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3 → W n u v = 0) →
      (∀ n j p, ‖iteratedFDeriv ℝ j (uncurry (W n)) p‖ ≤
        Derv j * x X ^ (11 * r * j) * L X ^ 2) →
      (∀ p ∈ S, p.1 * p.2 ≠ 0 → p.1 * p.2 ∈ J) →
      ∀ a : (ZMod (g * h))ˣ,
        ‖project (smoothChart X b d₀ d₁ d₂ t₁ t₂ W) a -
          project (fun v => (T : ℂ) * shortPoissonSum c I J ((h : ℝ) / H) f
            (ZMod.unitsMap hh v : ZMod h)) a‖ ≤
          C * x X ^ (-50 : ℝ) * ∑ n ∈ I.filter (fun n => n.Coprime h), ‖b.c (d₀ * n)‖ := by
  obtain ⟨C, hC, hlocal⟩ := projected_local_error_exists Derv hDerv hr
  refine ⟨2 * C, by positivity, ?_⟩
  intro X g h d₀ d₁ d₂ t₁ t₂ _ _ b W H J V c A B T S I f hh hgV hc hd hH hDy hx hA hB hT
    hL hLX hW hS hder hJ a
  have hf (n : ℕ) (k : ℤ) :
      f n k ((h : ℝ) / H) =
        dualCoefficient S (fun p => b.c (d₀ * n) *
          modulusScaledFT (W (d₀ * n)) A B H p ((h : ℝ) / H)) k := by
    simpa only [f] using commonPoissonCoeff_apply S A B H
      (fun n => b.c (d₀ * n)) (fun n => W (d₀ * n)) n k ((h : ℝ) / H)
  have hp := projected_poisson_identity hh c I S J (T : ℂ)
    (fun n p => b.c (d₀ * n) * modulusScaledFT (W (d₀ * n)) A B H p ((h : ℝ) / H))
    f ((h : ℝ) / H) hJ hf a
  have hl := hlocal X g h d₀ d₁ d₂ t₁ t₂ b W H V c A B T S I hh rfl rfl rfl rfl rfl rfl
    rfl hgV hc hd hH hDy hx hA hB hT hL hLX hW hS hder
  exact (projected_error_of_local a hl hp).trans_eq (by ring)

theorem projected_common_poisson_truncation {r : ℝ} (Derv : ℕ → ℝ) (hDerv : ∀ j, 0 ≤ Derv j)
    (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X g h d₀ d₁ d₂ t₁ t₂ : ℕ) [NeZero (g * h)] [NeZero h]
      (b : TwoSmoothBox) (W : ℕ → ℝ → ℝ → ℂ) (H : ℝ) (J : Finset ℤ),
      let V := d₀ * (d₁ * t₁) * (d₂ * t₂)
      let c := V / g
      let A := b.left / (d₁ * t₁ : ℕ)
      let B := b.right / (d₂ * t₂ : ℕ)
      let T := A * B / h
      let S := commonRectangle X r A B H
      let I := dividedShort X g 1 d₀ b
      let f := commonPoissonCoeff S A B H (fun n => b.c (d₀ * n)) (fun n => W (d₀ * n))
      let hh : h ∣ g * h := dvd_mul_left _ _
      g ∣ V → h.Coprime c → d₀ ∣ g →
      0 < H → (h : ℝ) / H ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) →
      1 ≤ x X → (x X)⁻¹ ≤ A / h → (x X)⁻¹ ≤ B / h → T ≤ x X ^ 2 →
      0 ≤ L X → L X ≤ 2 * x X →
      (∀ n, ContDiff ℝ ∞ (uncurry (W n))) →
      (∀ n u v, u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3 → W n u v = 0) →
      (∀ n j p, ‖iteratedFDeriv ℝ j (uncurry (W n)) p‖ ≤ Derv j * x X ^ (11 * r * j) * L X ^ 2) →
      (∀ p ∈ S, p.1 * p.2 ≠ 0 → p.1 * p.2 ∈ J) →
      ∀ a : (ZMod (g * h))ˣ,
        ‖project (smoothChart X b d₀ d₁ d₂ t₁ t₂ W) a -
          project (fun v => (T : ℂ) * shortPoissonSum c I J ((h : ℝ) / H) f
            (ZMod.unitsMap hh v : ZMod h)) a‖ ≤
          C * x X ^ (-50 : ℝ) * ∑ n ∈ I.filter (fun n => n.Coprime h), ‖b.c (d₀ * n)‖ :=
  projected_common_poisson_truncation_aux Derv hDerv hr

end

end Goldbach.DS7
