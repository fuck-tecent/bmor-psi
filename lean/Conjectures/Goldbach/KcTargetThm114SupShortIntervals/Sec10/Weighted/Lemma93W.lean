import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.PrimeList
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.Defs

/-! Weighted fork (owner KTw) of Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Lemma93
(origin/main, owner MF): the dyadic decomposition of Lemma 9.3, with the transition factor
`w a b (mn) (rs)` of Step 4 of Proposition 10.17 in the kernel `K_T` and in the sum over the
tuples.  Changes: the parameter `W : TW`, the factor in `K_T` and in the summands, and the
algebra of the term identity.  Original doc follows.

The dyadic decomposition of Lemma 9.3 for the reduction (helper MF), forked from
`bijection_pairT_single_scale` and `lemma93_dyadic_sum_bound` of
Conjectures.Goldbach.ChowlaMinorArcDeterminantForm (origin/main 94ecfa98c).
Substitutions: the marks `inInt j p`, `j ∈ Jp`, become `p ∈ markSet H k lam i`, `i : Fin k`;
`exp(-L^(ε/8))` becomes `exp(-(lam 1))`; the Möbius weights become complex coefficients `α`,
with the conjugate on the `r` side (so `f_D` carries `star α`); the fiber variable is named `g`. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcSec10.W

open KcThm26 KcThm26.MinRed

open Classical in
/-- Forked from `bijection_pairT_single_scale`: the scale-`D` piece of the dyadic decomposition. -/
lemma bijection_pairTw_single_scale
    {H k J M N₀ M₁ M₂ N₁ N₂ Y D : ℕ} {ζ A₀ : ℝ} {lam : ℕ → ℝ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (hD : 1 ≤ D)
    {η ψ : ℝ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet H k lam i) (markSet H k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    (hM1 : M ≤ M₁) (hM2 : M₂ ≤ 2 * M) (hN01 : N₀ ≤ N₁) (hN2 : N₂ ≤ 2 * N₀)
    (hY1 : 1 ≤ Y) (h4Y_le_H : 4 * Y ≤ H)
    (hz : ∀ i : Fin k, ∀ p ∈ markSet H k lam i,
      (p : ℝ) < Real.exp ((Real.log (H : ℝ)) ^ ζ))
    (hV_pos : 0 < Vmass H k lam)
    (α β : ℕ → ℂ) (W : TW) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ζ)
    let P := markSet H k lam
    let V := Vmass H k lam
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧
        c = ∏ i, ∏ p ∈ S i, p
    let A_Y := AY H k lam Y
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := Finset.Ioc N₁ N₂
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ majorArcs L A₀ Y
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let inFiber := fun (g : ℕ) (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let S_fiber := fun (g : ℕ) =>
      (B_D.filter (inFiber g)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        ((W.w a b ((u.1.1 / u.2) * u'.1.2) ((u'.1.1 / u'.2) * u.1.2) : ℝ) : ℂ) * (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
      if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then star (α (u.1.1 / u.2)) * β u.1.2 else 0
    let pairT : ℂ :=
      ∑ g ∈ Finset.range H, (κ_J : ℂ) *
        ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_T u u' * f_D u'
    let isPrim := fun (a b m r n s : ℕ) =>
      Nat.Coprime a b ∧ Nat.Coprime b s ∧ Nat.Coprime a n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
    let D_J_D := (Finset.Icc D (2 * D - 1)).filter (isProdCard J)
    ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * pairT =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ((W.w a b (m * n) (r * s) * η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b *
            ∑ d ∈ D_J_D.filter (fun d => Nat.Coprime d (a * b * n * s)),
              ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
        else 0 := by
  intro L z P V isProdCard A_Y I_M I_N m_arc H_min κ_J inFiber B_D S_fiber K_T f_D pairT isPrim
    D_J_D
  have : NeZero H := ⟨by omega⟩
  have hAY_prod : ∀ a ∈ A_Y, ∃ f : Fin k → ℕ, (∀ i, f i ∈ P i) ∧ a = ∏ i, f i := fun a ha =>
    (inA_iff_prod hdisj a).mp (Finset.mem_filter.mp ha).2
  have hAY_copH : ∀ a ∈ A_Y, Nat.Coprime a H := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := hAY_prod a ha
    exact Nat.Coprime.prod_left fun i _ =>
      (mem_markSet.mp (hf i)).2.1.coprime_iff_not_dvd.mpr (mem_markSet.mp (hf i)).2.2.1
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  -- Helper: coprimality of any prodCard with I_M
  have hcop_pc_IM : ∀ m₀ c m, isProdCard m₀ c → m ∈ I_M → Nat.Coprime c m := by
    intro m₀ c m hc hm
    refine coprime_of_lt_z_rough (fun p hp hpc => ?_) (Finset.mem_filter.mp hm).2.1
    rcases (prodCard_props hdisj hk hlam hle hc).2.2.2.1 p hp hpc with ⟨i, hpP⟩
    exact hz i p hpP
  -- Flatten LHS onto Cod and RHS onto Dom
  let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
  let State := B_D ×ˢ C_set
  have hSf_sub : ∀ g, S_fiber g ⊆ State := by
    intro g u hu
    rcases Finset.mem_biUnion.mp hu with ⟨v, hv, hu_img⟩
    rcases Finset.mem_image.mp hu_img with ⟨c, hc, rfl⟩
    rcases Finset.mem_filter.mp hc with ⟨hc_dvd, hc_le, hc_pc⟩
    have hc_pos : 1 ≤ c :=
      Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hc_dvd).1 (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hc_dvd).2)
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hv).1,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc_pos, hc_le⟩, hc_pc⟩⟩
  let Cod := (Finset.range H ×ˢ (State ×ˢ State)).filter (fun x =>
    let g := x.1; let u := x.2.1; let u' := x.2.2
    let d := Nat.gcd u.2 u'.2
    let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
    u ∈ S_fiber g ∧ u' ∈ S_fiber g ∧
    (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N ∧ (u'.1.1 / u'.2) ∈ I_M ∧ u'.1.2 ∈ I_N ∧
    (u.2 / d) ∈ A_Y ∧ (u'.2 / d) ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv)
  let Dom := (((A_Y ×ˢ A_Y) ×ˢ (I_M ×ˢ I_M)) ×ˢ ((I_N ×ˢ I_N) ×ˢ D_J_D)).filter (fun x =>
    let a := x.1.1.1; let b := x.1.1.2; let m := x.1.2.1; let r := x.1.2.2
    let n := x.2.1.1; let s := x.2.1.2; let d := x.2.2
    isPrim a b m r n s ∧ Nat.Coprime d (a * b * n * s) ∧
    (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s)
  -- Rewrite LHS as sum over Cod
  have hLHS : ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * pairT =
      ∑ x ∈ Cod, ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) *
        star (f_D x.2.1) * K_T x.2.1 x.2.2 * f_D x.2.2 := by
    dsimp only [pairT, Cod]
    rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_product, ← mul_assoc]
    have h1 : ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g,
        ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * (star (f_D u) * K_T u u' * f_D u') =
        ∑ u ∈ State, ∑ u' ∈ State,
          if u ∈ S_fiber g ∧ u' ∈ S_fiber g ∧
              (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N ∧ (u'.1.1 / u'.2) ∈ I_M ∧ u'.1.2 ∈ I_N ∧
              (u.2 / Nat.gcd u.2 u'.2) ∈ A_Y ∧ (u'.2 / Nat.gcd u.2 u'.2) ∈ A_Y ∧
              D ≤ Nat.gcd u.2 u'.2 ∧ Nat.gcd u.2 u'.2 < 2 * D ∧
              ((Nat.gcd u.2 u'.2 : ℤ) ∣ (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ))
          then ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * star (f_D u) * K_T u u' * f_D u' else 0 := by
      have hsub1 : ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g,
          ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * (star (f_D u) * K_T u u' * f_D u') =
          ∑ u ∈ State, ∑ u' ∈ State,
            if u ∈ S_fiber g ∧ u' ∈ S_fiber g then
              ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * star (f_D u) * K_T u u' * f_D u' else 0 := by
        rw [← Finset.sum_subset (hSf_sub g) (fun u _ hu => by
          refine Finset.sum_eq_zero fun u' _ => ?_; simp only [hu, false_and, ↓reduceIte])]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [← Finset.sum_subset (hSf_sub g) (fun u' _ hu' => by simp only [hu', and_false, ↓reduceIte])]
        refine Finset.sum_congr rfl fun u' hu' => by simp only [hu, hu', and_self, ↓reduceIte]; ring
      rw [hsub1]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
      split_ifs with h1 h2 h3
      · rfl
      · have hzero : star (f_D u) * K_T u u' * f_D u' = 0 := by
          by_cases hfu : (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N
          · by_cases hfu' : (u'.1.1 / u'.2) ∈ I_M ∧ u'.1.2 ∈ I_N
            · have hKT0 : K_T u u' = 0 := by
                dsimp only [K_T]; split_ifs with hKT
                · exfalso; exact h2 ⟨h1.1, h1.2, hfu.1, hfu.2, hfu'.1, hfu'.2, hKT⟩
                · rfl
              rw [hKT0, mul_zero, zero_mul]
            · have hf0 : f_D u' = 0 := by dsimp only [f_D]; simp only [hfu', ↓reduceIte]
              rw [hf0, mul_zero]
          · have hf0 : f_D u = 0 := by dsimp only [f_D]; simp only [hfu, ↓reduceIte]
            rw [hf0, star_zero, zero_mul, zero_mul]
        calc ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * star (f_D u) * K_T u u' * f_D u'
            = ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * (star (f_D u) * K_T u u' * f_D u') := by ring
          _ = 0 := by rw [hzero, mul_zero]
      · exfalso; exact h1 ⟨h3.1, h3.2.1⟩
      · rfl
    calc ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) *
            ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_T u u' * f_D u'
        = ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g,
            ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) * (star (f_D u) * K_T u u' * f_D u') := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = _ := h1
  -- Rewrite RHS as sum over Dom
  have hRHS :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ((W.w a b (m * n) (r * s) * η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b *
            ∑ d ∈ D_J_D.filter (fun d => Nat.Coprime d (a * b * n * s)),
              ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
        else 0) =
      ∑ x ∈ Dom,
        ((W.w x.1.1.1 x.1.1.2 (x.1.2.1 * x.2.1.1) (x.1.2.2 * x.2.1.2) * η ((x.1.1.1 : ℝ) / (Y : ℝ)) * η ((x.1.1.2 : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
          α x.1.2.1 * star (α x.1.2.2) * β x.2.1.1 * star (β x.2.1.2) *
          H_min ((x.1.1.2 : ℤ) * x.1.2.1 * x.2.1.1 - (x.1.1.1 : ℤ) * x.1.2.2 * x.2.1.2) x.1.1.1 x.1.1.2 *
          ((((Nat.factorial J : ℝ) ^ k) / ((x.2.2 : ℝ) * V ^ J) : ℝ) : ℂ) := by
    symm
    dsimp only [Dom]
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases hpr : isPrim a b m r n s
    · simp only [hpr, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hcd : Nat.Coprime d (a * b * n * s)
      · simp only [eq_true hcd, true_and, ↓reduceIte]
        by_cases hHd : (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s
        · simp only [hHd, ↓reduceIte]
        · simp only [hHd, ↓reduceIte]
          have hH0 : H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b = 0 := by
            dsimp only [H_min]; simp only [hHd, ↓reduceIte]
          rw [hH0, mul_zero, zero_mul]
      · simp only [eq_false hcd, false_and, ↓reduceIte, mul_zero]
    · simp only [hpr, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [hLHS, hRHS]
  -- Define mutual inverse maps fwd : Dom → Cod and inv : Cod → Dom
  let fwd : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) → ℕ × (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) := fun x =>
    let a := x.1.1.1; let b := x.1.1.2; let m := x.1.2.1; let r := x.1.2.2
    let n := x.2.1.1; let s := x.2.1.2; let d := x.2.2
    let c := b * d; let c' := a * d
    let v := (c * m, s); let v' := (c' * r, n)
    let g := ((s : ZMod H) * ((v.1 : ZMod H)⁻¹)).val
    (g, ((v, c), (v', c')))
  let inv : ℕ × (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) := fun y =>
    let u := y.2.1; let u' := y.2.2
    let d := Nat.gcd u.2 u'.2
    let b := u.2 / d; let a := u'.2 / d
    let m := u.1.1 / u.2; let r := u'.1.1 / u'.2
    let s := u.1.2; let n := u'.1.2
    (((a, b), (m, r)), ((n, s), d))
  symm
  refine Finset.sum_nbij' fwd inv ?_ ?_ ?_ ?_ ?_
  · -- fwd maps Dom into Cod
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxP, hpr, hcop_d, hHdvd⟩
    rcases Finset.mem_product.mp hxP with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp hx1 with ⟨hab, hmr⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rcases Finset.mem_product.mp hmr with ⟨hm, hr⟩
    rcases Finset.mem_product.mp hx2 with ⟨hns, hdD⟩
    rcases Finset.mem_product.mp hns with ⟨hn, hs⟩
    rcases Finset.mem_filter.mp hdD with ⟨hdI, hd_pc⟩
    set a := x.1.1.1; set b := x.1.1.2; set m := x.1.2.1; set r := x.1.2.2
    set n := x.2.1.1; set s := x.2.1.2; set d := x.2.2
    set c := b * d; set c' := a * d
    set v : ℕ × ℕ := (c * m, s); set v' : ℕ × ℕ := (c' * r, n)
    set g : ℕ := ((s : ZMod H) * ((v.1 : ZMod H)⁻¹)).val
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    have hmI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
    have hrI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1
    have hnI := Finset.mem_Ioc.mp hn
    have hsI := Finset.mem_Ioc.mp hs
    have hd_rng : D ≤ d ∧ d < 2 * D := by
      have := Finset.mem_Icc.mp hdI; omega
    have ha_copH : Nat.Coprime a H := hAY_copH a ha
    have hb_copH : Nat.Coprime b H := hAY_copH b hb
    have hd_copH : Nat.Coprime d H := (prodCard_props hdisj hk hlam hle hd_pc).2.1
    have hm_copH : Nat.Coprime m H := (Finset.mem_filter.mp hm).2.2
    have hr_copH : Nat.Coprime r H := (Finset.mem_filter.mp hr).2.2
    have hv1_copH : Nat.Coprime v.1 H := (hb_copH.mul_left hd_copH).mul_left hm_copH
    have hv'1_copH : Nat.Coprime v'.1 H := (ha_copH.mul_left hd_copH).mul_left hr_copH
    have hcop_da : Nat.Coprime d a :=
      Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a b) n) s) hcop_d
    have hcop_db : Nat.Coprime d b :=
      Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left b a) n) s) hcop_d
    have hcop_dn : Nat.Coprime d n :=
      Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left n (a * b)) s) hcop_d
    have hcop_ds : Nat.Coprime d s :=
      Nat.Coprime.coprime_dvd_right (dvd_mul_left s (a * b * n)) hcop_d
    have hc_pc : isProdCard (J + 1) c :=
      activeProd_mul_prodCard (hAY_prod b hb) hd_pc hcop_db.symm
    have hc'_pc : isProdCard (J + 1) c' :=
      activeProd_mul_prodCard (hAY_prod a ha) hd_pc hcop_da.symm
    have hc_le : c ≤ 8 * D * Y := by
      calc b * d ≤ (4 * Y) * (2 * D) := Nat.mul_le_mul hbI.2 hd_rng.2.le
        _ = 8 * D * Y := by ring
    have hc'_le : c' ≤ 8 * D * Y := by
      calc a * d ≤ (4 * Y) * (2 * D) := Nat.mul_le_mul haI.2 hd_rng.2.le
        _ = 8 * D * Y := by ring
    have hc_pos : 0 < c := Nat.mul_pos (by omega) (by omega)
    have hc'_pos : 0 < c' := Nat.mul_pos (by omega) (by omega)
    have hv_BD : v ∈ B_D := by
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        Finset.mem_Icc.mpr ⟨hN01.trans hsI.1.le, hsI.2.trans hN2⟩⟩
      · calc D * Y * M = Y * D * M := by ring
          _ ≤ b * d * m := Nat.mul_le_mul (Nat.mul_le_mul hbI.1 hd_rng.1) (hM1.trans hmI.1.le)
      · calc b * d * m ≤ (4 * Y) * (2 * D) * (2 * M) :=
              Nat.mul_le_mul (Nat.mul_le_mul hbI.2 hd_rng.2.le) (hmI.2.trans hM2)
          _ = 16 * D * Y * M := by ring
    have hv'_BD : v' ∈ B_D := by
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        Finset.mem_Icc.mpr ⟨hN01.trans hnI.1.le, hnI.2.trans hN2⟩⟩
      · calc D * Y * M = Y * D * M := by ring
          _ ≤ a * d * r := Nat.mul_le_mul (Nat.mul_le_mul haI.1 hd_rng.1) (hM1.trans hrI.1.le)
      · calc a * d * r ≤ (4 * Y) * (2 * D) * (2 * M) :=
              Nat.mul_le_mul (Nat.mul_le_mul haI.2 hd_rng.2.le) (hrI.2.trans hM2)
          _ = 16 * D * Y * M := by ring
    have hg_lt : g < H := ZMod.val_lt _
    have hv_dvdH : (H : ℤ) ∣ (s : ℤ) - (g : ℤ) * (v.1 : ℤ) := by
      have hzmod : (((s : ℤ) - (g : ℤ) * (v.1 : ℤ) : ℤ) : ZMod H) = 0 := by
        push_cast
        have hval : ((g : ℕ) : ZMod H) = (s : ZMod H) * ((v.1 : ZMod H)⁻¹) := ZMod.natCast_zmod_val _
        rw [hval, mul_assoc, ZMod.inv_mul_of_unit _ (ZMod.isUnit_iff_coprime v.1 H |>.mpr hv1_copH),
          mul_one, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ H).mp hzmod
    have hv'_dvdH : (H : ℤ) ∣ (n : ℤ) - (g : ℤ) * (v'.1 : ℤ) := by
      have hident : (v.1 : ℤ) * ((n : ℤ) - (g : ℤ) * (v'.1 : ℤ)) =
          (d : ℤ) * ((b : ℤ) * m * n - (a : ℤ) * r * s) + (v'.1 : ℤ) * ((s : ℤ) - (g : ℤ) * (v.1 : ℤ)) := by
        dsimp only [v, v', c, c']; push_cast; ring
      have hdvd_prod : (H : ℤ) ∣ (v.1 : ℤ) * ((n : ℤ) - (g : ℤ) * (v'.1 : ℤ)) := by
        rw [hident]
        exact dvd_add (dvd_mul_of_dvd_right hHdvd _) (dvd_mul_of_dvd_right hv_dvdH _)
      exact hv1_copH.symm.isCoprime.dvd_of_dvd_mul_left hdvd_prod
    have hv_fib : inFiber g v := by
      refine ⟨hv_dvdH, (inFiber_gcd_iff_coprime (by omega) hv1_copH hv_dvdH).mpr ?_⟩
      exact (hpr.2.1.mul_left hcop_ds).mul_left hpr.2.2.2.1
    have hv'_fib : inFiber g v' := by
      refine ⟨hv'_dvdH, (inFiber_gcd_iff_coprime (by omega) hv'1_copH hv'_dvdH).mpr ?_⟩
      exact (hpr.2.2.1.mul_left hcop_dn).mul_left hpr.2.2.2.2
    have hu_sf : (v, c) ∈ S_fiber g := by
      refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hv_BD, hv_fib⟩,
        Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right c m, ?_⟩,
          hc_le, hc_pc⟩, rfl⟩⟩
      exact Nat.ne_of_gt (Nat.mul_pos hc_pos (by omega))
    have hu'_sf : (v', c') ∈ S_fiber g := by
      refine Finset.mem_biUnion.mpr ⟨v', Finset.mem_filter.mpr ⟨hv'_BD, hv'_fib⟩,
        Finset.mem_image.mpr ⟨c', Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right c' r, ?_⟩,
          hc'_le, hc'_pc⟩, rfl⟩⟩
      exact Nat.ne_of_gt (Nat.mul_pos hc'_pos (by omega))
    have hgcd_cc' : Nat.gcd c c' = d := by
      dsimp only [c, c']
      rw [Nat.gcd_mul_right, hpr.1.symm.gcd_eq_one, one_mul]
    have hdet_eq : (v.1 : ℤ) * (v'.2 : ℤ) - (v.2 : ℤ) * (v'.1 : ℤ) =
        (d : ℤ) * ((b : ℤ) * m * n - (a : ℤ) * r * s) := by
      dsimp only [v, v', c, c']; push_cast; ring
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hg_lt,
      Finset.mem_product.mpr ⟨hSf_sub g hu_sf, hSf_sub g hu'_sf⟩⟩, ?_⟩
    dsimp only [fwd]
    refine ⟨hu_sf, hu'_sf, ?_, hs, ?_, hn, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.mul_div_cancel_left _ hc_pos]; exact hm
    · rw [Nat.mul_div_cancel_left _ hc'_pos]; exact hr
    · rw [hgcd_cc', Nat.mul_div_cancel _ (by omega)]; exact hb
    · rw [hgcd_cc', Nat.mul_div_cancel _ (by omega)]; exact ha
    · rw [hgcd_cc']; exact hd_rng.1
    · rw [hgcd_cc']; exact hd_rng.2
    · rw [hgcd_cc', hdet_eq]; exact dvd_mul_right _ _
  · -- inv maps Cod into Dom
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyP, hu_sf, hu'_sf, hm, hs, hr, hn, hb, ha, hd1, hd2, hd_det⟩
    rcases Finset.mem_biUnion.mp hu_sf with ⟨v₀, hv₀, hu_img⟩
    rcases Finset.mem_image.mp hu_img with ⟨c₀, hc₀, hu_eq⟩
    rcases Finset.mem_biUnion.mp hu'_sf with ⟨v'₀, hv'₀, hu'_img⟩
    rcases Finset.mem_image.mp hu'_img with ⟨c'₀, hc'₀, hu'_eq⟩
    have hv_eq : y.2.1.1 = v₀ := congrArg Prod.fst hu_eq.symm
    have hc_eq : y.2.1.2 = c₀ := congrArg Prod.snd hu_eq.symm
    have hv'_eq : y.2.2.1 = v'₀ := congrArg Prod.fst hu'_eq.symm
    have hc'_eq : y.2.2.2 = c'₀ := congrArg Prod.snd hu'_eq.symm
    set g := y.1; set u := y.2.1; set u' := y.2.2
    set d := Nat.gcd u.2 u'.2
    set b := u.2 / d; set a := u'.2 / d
    set m := u.1.1 / u.2; set r := u'.1.1 / u'.2
    set s := u.1.2; set n := u'.1.2
    have hc_dvd_v1 : u.2 ∣ u.1.1 := by
      rw [hv_eq, hc_eq]; exact (Nat.mem_divisors.mp (Finset.mem_filter.mp hc₀).1).1
    have hc'_dvd_v'1 : u'.2 ∣ u'.1.1 := by
      rw [hv'_eq, hc'_eq]; exact (Nat.mem_divisors.mp (Finset.mem_filter.mp hc'₀).1).1
    have hc_pc : isProdCard (J + 1) u.2 := by rw [hc_eq]; exact (Finset.mem_filter.mp hc₀).2.2
    have hc'_pc : isProdCard (J + 1) u'.2 := by rw [hc'_eq]; exact (Finset.mem_filter.mp hc'₀).2.2
    have hu_fib : inFiber g u.1 := by rw [hv_eq]; exact (Finset.mem_filter.mp hv₀).2
    have hu'_fib : inFiber g u'.1 := by rw [hv'_eq]; exact (Finset.mem_filter.mp hv'₀).2
    have hd_pos : 0 < d := by omega
    have hcop_ab : Nat.Coprime a b := (Nat.coprime_div_gcd_div_gcd hd_pos).symm
    have hb_dvd_c : b ∣ u.2 := ⟨d, (Nat.div_mul_cancel (Nat.gcd_dvd_left u.2 u'.2)).symm⟩
    have ha_dvd_c' : a ∣ u'.2 := ⟨d, (Nat.div_mul_cancel (Nat.gcd_dvd_right u.2 u'.2)).symm⟩
    have hb_pos : 0 < b := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1; omega
    have ha_pos : 0 < a := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1; omega
    have hcb_eq : u.2 / b = d := by
      have h1 : b * d = u.2 := Nat.div_mul_cancel (Nat.gcd_dvd_left u.2 u'.2)
      rw [← h1, Nat.mul_div_cancel_left _ hb_pos]
    have hc'a_eq : u'.2 / a = d := by
      have h1 : a * d = u'.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right u.2 u'.2)
      rw [← h1, Nat.mul_div_cancel_left _ ha_pos]
    obtain ⟨hd_pc, hcop_bd⟩ := prodCard_div_activeProd hdisj hk hlam hle hc_pc (hAY_prod b hb) hb_dvd_c
    rw [hcb_eq] at hd_pc hcop_bd
    obtain ⟨_, hcop_ad⟩ := prodCard_div_activeProd hdisj hk hlam hle hc'_pc (hAY_prod a ha) ha_dvd_c'
    rw [hc'a_eq] at hcop_ad
    have hu1_eq : u.1.1 = b * d * m := by
      calc u.1.1 = u.2 * m := (Nat.mul_div_cancel' hc_dvd_v1).symm
        _ = b * d * m := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left u.2 u'.2)]
    have hu'1_eq : u'.1.1 = a * d * r := by
      calc u'.1.1 = u'.2 * r := (Nat.mul_div_cancel' hc'_dvd_v'1).symm
        _ = a * d * r := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right u.2 u'.2)]
    have hu1_copH : Nat.Coprime u.1.1 H := by
      rw [← Nat.mul_div_cancel' hc_dvd_v1]
      exact (prodCard_props hdisj hk hlam hle hc_pc).2.1.mul_left (Finset.mem_filter.mp hm).2.2
    have hu'1_copH : Nat.Coprime u'.1.1 H := by
      rw [← Nat.mul_div_cancel' hc'_dvd_v'1]
      exact (prodCard_props hdisj hk hlam hle hc'_pc).2.1.mul_left (Finset.mem_filter.mp hr).2.2
    have hcop_u1s : Nat.Coprime (b * d * m) s := by
      rw [← hu1_eq]; exact (inFiber_gcd_iff_coprime (by omega) hu1_copH hu_fib.1).mp hu_fib.2
    have hcop_u'1n : Nat.Coprime (a * d * r) n := by
      rw [← hu'1_eq]; exact (inFiber_gcd_iff_coprime (by omega) hu'1_copH hu'_fib.1).mp hu'_fib.2
    have hcop_bs : Nat.Coprime b s := Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right b d) m) hcop_u1s
    have hcop_ds : Nat.Coprime d s := Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left d b) m) hcop_u1s
    have hcop_ms : Nat.Coprime m s := Nat.Coprime.coprime_dvd_left (dvd_mul_left m (b * d)) hcop_u1s
    have hcop_an : Nat.Coprime a n := Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a d) r) hcop_u'1n
    have hcop_dn : Nat.Coprime d n := Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left d a) r) hcop_u'1n
    have hcop_rn : Nat.Coprime r n := Nat.Coprime.coprime_dvd_left (dvd_mul_left r (a * d)) hcop_u'1n
    have hHdvd : (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s := by
      have hdet_dvdH : (H : ℤ) ∣ (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ) := by
        have hident : (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ) =
            (u.1.1 : ℤ) * ((u'.1.2 : ℤ) - (g : ℤ) * (u'.1.1 : ℤ)) -
            ((u.1.2 : ℤ) - (g : ℤ) * (u.1.1 : ℤ)) * (u'.1.1 : ℤ) := by ring
        rw [hident]
        exact dvd_sub (dvd_mul_of_dvd_right hu'_fib.1 _) (dvd_mul_of_dvd_left hu_fib.1 _)
      have hdet_fac : (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ) =
          (d : ℤ) * ((b : ℤ) * m * n - (a : ℤ) * r * s) := by
        rw [hu1_eq, hu'1_eq]; dsimp only [n, s]; push_cast; ring
      rw [hdet_fac] at hdet_dvdH
      exact (prodCard_props hdisj hk hlam hle hd_pc).2.1.symm.isCoprime.dvd_of_dvd_mul_left hdet_dvdH
    have hd_mem : d ∈ D_J_D := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, by omega⟩, hd_pc⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨
      Finset.mem_product.mpr ⟨ha, hb⟩, Finset.mem_product.mpr ⟨hm, hr⟩⟩,
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hn, hs⟩, hd_mem⟩⟩, ?_⟩
    exact ⟨⟨hcop_ab, hcop_bs, hcop_an, hcop_ms, hcop_rn⟩,
      ((hcop_ad.symm.mul_right hcop_bd.symm).mul_right hcop_dn).mul_right hcop_ds, hHdvd⟩
  · -- inv (fwd x) = x
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxP, hpr, _, _⟩
    rcases Finset.mem_product.mp hxP with ⟨hx1, hx2⟩
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hx1).1).1).1
    have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hx1).1).2).1
    have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hx2).2).1
    have hd_pos : 0 < x.2.2 := by omega
    have hbd_pos : 0 < x.1.1.2 * x.2.2 := Nat.mul_pos (by omega) hd_pos
    have had_pos : 0 < x.1.1.1 * x.2.2 := Nat.mul_pos (by omega) hd_pos
    have hgcd : Nat.gcd (x.1.1.2 * x.2.2) (x.1.1.1 * x.2.2) = x.2.2 := by
      rw [Nat.gcd_mul_right, hpr.1.symm.gcd_eq_one, one_mul]
    dsimp only [inv, fwd]
    rw [hgcd, Nat.mul_div_cancel _ hd_pos, Nat.mul_div_cancel _ hd_pos,
      Nat.mul_div_cancel_left _ hbd_pos, Nat.mul_div_cancel_left _ had_pos]
  · -- fwd (inv y) = y
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyP, hu_sf, hu'_sf, hm, _, _, _, _, _, _, _, _⟩
    have hg_lt : y.1 < H := Finset.mem_range.mp (Finset.mem_product.mp hyP).1
    rcases Finset.mem_biUnion.mp hu_sf with ⟨v₀, hv₀, hu_img⟩
    rcases Finset.mem_image.mp hu_img with ⟨c₀, hc₀, hu_eq⟩
    rcases Finset.mem_biUnion.mp hu'_sf with ⟨v'₀, hv'₀, hu'_img⟩
    rcases Finset.mem_image.mp hu'_img with ⟨c'₀, hc'₀, hu'_eq⟩
    have hv_eq : y.2.1.1 = v₀ := congrArg Prod.fst hu_eq.symm
    have hc_eq : y.2.1.2 = c₀ := congrArg Prod.snd hu_eq.symm
    have hv'_eq : y.2.2.1 = v'₀ := congrArg Prod.fst hu'_eq.symm
    have hc'_eq : y.2.2.2 = c'₀ := congrArg Prod.snd hu'_eq.symm
    have hc_dvd : y.2.1.2 ∣ y.2.1.1.1 := by
      rw [hv_eq, hc_eq]; exact (Nat.mem_divisors.mp (Finset.mem_filter.mp hc₀).1).1
    have hc'_dvd : y.2.2.2 ∣ y.2.2.1.1 := by
      rw [hv'_eq, hc'_eq]; exact (Nat.mem_divisors.mp (Finset.mem_filter.mp hc'₀).1).1
    have hu_c : (y.2.1.2 / Nat.gcd y.2.1.2 y.2.2.2) * Nat.gcd y.2.1.2 y.2.2.2 = y.2.1.2 :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hu'_c : (y.2.2.2 / Nat.gcd y.2.1.2 y.2.2.2) * Nat.gcd y.2.1.2 y.2.2.2 = y.2.2.2 :=
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hu_v1 : y.2.1.2 * (y.2.1.1.1 / y.2.1.2) = y.2.1.1.1 := Nat.mul_div_cancel' hc_dvd
    have hu'_v1 : y.2.2.2 * (y.2.2.1.1 / y.2.2.2) = y.2.2.1.1 := Nat.mul_div_cancel' hc'_dvd
    have hu1_copH : Nat.Coprime y.2.1.1.1 H := by
      rw [← hu_v1]
      have hc_pc : isProdCard (J + 1) y.2.1.2 := by rw [hc_eq]; exact (Finset.mem_filter.mp hc₀).2.2
      exact (prodCard_props hdisj hk hlam hle hc_pc).2.1.mul_left (Finset.mem_filter.mp hm).2.2
    have hg_eq : ((y.2.1.1.2 : ZMod H) * ((y.2.1.1.1 : ZMod H)⁻¹)).val = y.1 := by
      have hu_dvdH : (H : ℤ) ∣ (y.2.1.1.2 : ℤ) - (y.1 : ℤ) * (y.2.1.1.1 : ℤ) := by
        rw [hv_eq]; exact (Finset.mem_filter.mp hv₀).2.1
      have hz0 : (((y.2.1.1.2 : ℤ) - (y.1 : ℤ) * (y.2.1.1.1 : ℤ) : ℤ) : ZMod H) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ H).mpr hu_dvdH
      push_cast at hz0
      have hseq : (y.2.1.1.2 : ZMod H) = (y.1 : ZMod H) * (y.2.1.1.1 : ZMod H) := sub_eq_zero.mp hz0
      rw [hseq, mul_assoc, ZMod.mul_inv_of_unit _ (ZMod.isUnit_iff_coprime _ _ |>.mpr hu1_copH),
        mul_one, ZMod.val_natCast_of_lt hg_lt]
    dsimp only [fwd, inv]
    rw [hu_c, hu'_c, hu_v1, hu'_v1, hg_eq]
  · -- Term equality on Dom
    rintro ⟨⟨⟨a, b⟩, ⟨m, r⟩⟩, ⟨⟨n, s⟩, d⟩⟩ hx
    rcases Finset.mem_filter.mp hx with ⟨hxP, hpr, _, _⟩
    rcases Finset.mem_product.mp hxP with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp hx1 with ⟨hab, hmr⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rcases Finset.mem_product.mp hmr with ⟨hm, hr⟩
    rcases Finset.mem_product.mp hx2 with ⟨hns, hdD⟩
    rcases Finset.mem_product.mp hns with ⟨hn, hs⟩
    rcases Finset.mem_filter.mp hdD with ⟨hdI, _⟩
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    have hdI' := Finset.mem_Icc.mp hdI
    dsimp only at haI hbI hdI'
    have hd_rng : D ≤ d ∧ d < 2 * D := by omega
    have hd_pos : 0 < d := by omega
    have hbd_pos : 0 < b * d := Nat.mul_pos (by omega) hd_pos
    have had_pos : 0 < a * d := Nat.mul_pos (by omega) hd_pos
    have hgcd : Nat.gcd (b * d) (a * d) = d := by
      rw [Nat.gcd_mul_right, hpr.1.symm.gcd_eq_one, one_mul]
    have hdet : ((b * d * m : ℕ) : ℤ) * (n : ℤ) - (s : ℤ) * ((a * d * r : ℕ) : ℤ) =
        (d : ℤ) * ((b : ℤ) * m * n - (a : ℤ) * r * s) := by push_cast; ring
    have hdet_div : (((b * d * m : ℕ) : ℤ) * (n : ℤ) - (s : ℤ) * ((a * d * r : ℕ) : ℤ)) / (d : ℤ) =
        (b : ℤ) * m * n - (a : ℤ) * r * s := by
      rw [hdet, Int.mul_ediv_cancel_left _ (by omega)]
    dsimp only [fwd, f_D, K_T]
    rw [Nat.mul_div_cancel_left _ hbd_pos, Nat.mul_div_cancel_left _ had_pos,
      hgcd, Nat.mul_div_cancel _ hd_pos, Nat.mul_div_cancel _ hd_pos, hdet_div]
    have hKT_cond : b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧
        (d : ℤ) ∣ ((b * d * m : ℕ) : ℤ) * (n : ℤ) - (s : ℤ) * ((a * d * r : ℕ) : ℤ) :=
      ⟨hb, ha, hd_rng.1, hd_rng.2, hdet ▸ dvd_mul_right _ _⟩
    rw [if_pos (show m ∈ I_M ∧ s ∈ I_N from ⟨hm, hs⟩), if_pos hKT_cond,
      if_pos (show r ∈ I_M ∧ n ∈ I_N from ⟨hr, hn⟩)]
    have hscalar :
        (V ^ 2 / (D : ℝ)) * κ_J * ((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ))) =
        ((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) := by
      dsimp only [κ_J]
      have hfac : (Nat.factorial (J + 1) : ℝ) ^ k = ((J + 1 : ℝ) ^ k) * ((Nat.factorial J : ℝ) ^ k) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]; push_cast; rfl
      have hVpow : V ^ (J + 1) = V ^ J * V := pow_succ V J
      have hJ1_ne : ((J + 1 : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by positivity)
      have hV_ne : V ≠ 0 := hV_pos.ne'
      have hVJ_ne : V ^ J ≠ 0 := pow_ne_zero _ hV_ne
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have hD_ne : (D : ℝ) ≠ 0 := hDpos.ne'
      rw [hfac, hVpow]
      field_simp [hJ1_ne, hV_ne, hVJ_ne, hd_ne, hD_ne]
    have hscalarC :
        ((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * (κ_J : ℂ) *
          (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) : ℝ) : ℂ) =
        ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hscalar]
    -- Align the real/complex product factors cleanly
    have hrew_r :
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) =
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
          (η ((a : ℝ) / (Y : ℝ)) : ℂ) * (η ((b : ℝ) / (Y : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hrew_r, star_mul', star_star]
    have hη : ((W.w a b (m * n) (r * s) * η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) =
        ((W.w a b (m * n) (r * s) : ℝ) : ℂ) * (η ((a : ℝ) / (Y : ℝ)) : ℂ) *
          (η ((b : ℝ) / (Y : ℝ)) : ℂ) := by push_cast; ring
    rw [hη, ← hscalarC]
    ring

open Classical in
/-- Forked from `lemma93_dyadic_sum_bound`: the dyadic sum of the `pairT` pieces. -/
lemma lemma93w_dyadic_sum_bound
    {H k J M N₀ M₁ M₂ N₁ N₂ Y : ℕ} {ζ A₀ : ℝ} {lam : ℕ → ℝ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (hJ : 1 ≤ J)
    {η ψ : ℝ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet H k lam i) (markSet H k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    (hM1 : M ≤ M₁) (hM2 : M₂ ≤ 2 * M) (hN01 : N₀ ≤ N₁) (hN2 : N₂ ≤ 2 * N₀)
    (hN2_le_H : N₂ ≤ H)
    (hY1 : 1 ≤ Y) (h4Y_le_H : 4 * Y ≤ H)
    (hz : ∀ i : Fin k, ∀ p ∈ markSet H k lam i,
      (p : ℝ) < Real.exp ((Real.log (H : ℝ)) ^ ζ))
    (hVj_lo : ∀ i : Fin k, (1 : ℝ) / 30 ≤ ∑ p ∈ markSet H k lam i, (1 : ℝ) / (p : ℝ))
    (α β : ℕ → ℂ) (W : TW) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ζ)
    let P := markSet H k lam
    let V := Vmass H k lam
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧
        c = ∏ i, ∏ p ∈ S i, p
    let A_Y := AY H k lam Y
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := Finset.Ioc N₁ N₂
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ majorArcs L A₀ Y
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let inFiber := fun (g : ℕ) (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    let pairT_of := fun (D : ℕ) =>
      let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
      let S_fiber := fun (g : ℕ) =>
        (B_D.filter (inFiber g)).biUnion (fun v =>
          (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
            (fun c => (v, c)))
      let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
        let d := Nat.gcd u.2 u'.2
        let b := u.2 / d
        let a := u'.2 / d
        let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
        if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
          ((W.w a b ((u.1.1 / u.2) * u'.1.2) ((u'.1.1 / u'.2) * u.1.2) : ℝ) : ℂ) * (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
            η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
            H_min (detv / (d : ℤ)) a b
        else 0
      let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
        if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then star (α (u.1.1 / u.2)) * β u.1.2 else 0
      ∑ g ∈ Finset.range H, (κ_J : ℂ) *
        ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_T u u' * f_D u'
    let isPrim := fun (a b m r n s : ℕ) =>
      Nat.Coprime a b ∧ Nat.Coprime b s ∧ Nat.Coprime a n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
    let S_Y_min_prim : ℂ :=
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ((W.w a b (m * n) (r * s) * η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
        else 0
    let S_Y_abs_prim : ℝ :=
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ‖((W.w a b (m * n) (r * s) * η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖
        else 0
    A_Y.Nonempty →
      let DyadicR := (Finset.range (Nat.log 2 ((4 * Y) ^ (2 * J)) + 1)).filter
        (fun r => Real.exp ((J : ℝ) * lam 1) / 2 ≤ ((2 ^ r : ℕ) : ℝ))
      ‖S_Y_min_prim - ∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairT_of (2 ^ r)‖ ≤
        30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) * S_Y_abs_prim := by
  intro L z P V isProdCard A_Y I_M I_N m_arc H_min κ_J inFiber pairT_of isPrim S_Y_min_prim
    S_Y_abs_prim hAY_ne DyadicR
  have hV_pos : 0 < V := by
    show 0 < Vmass H k lam
    unfold Vmass
    exact Finset.prod_pos fun i _ => lt_of_lt_of_le (by norm_num) (hVj_lo i)
  let D_J := (Finset.Icc 1 ((4 * Y) ^ (2 * J))).filter (isProdCard J)
  -- Partition D_J across r ∈ DyadicR
  have hpart_DJ : ∀ M_bad : ℕ,
      (∑ r ∈ DyadicR, ∑ d ∈ ((Finset.Icc (2 ^ r) (2 * 2 ^ r - 1)).filter (isProdCard J)).filter
          (fun d => Nat.Coprime d M_bad), ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)) =
      ∑ d ∈ D_J.filter (fun d => Nat.Coprime d M_bad),
        ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ) := by
    intro M_bad
    let piece := fun r : ℕ => ((Finset.Icc (2 ^ r) (2 * 2 ^ r - 1)).filter (isProdCard J)).filter
      (fun d => Nat.Coprime d M_bad)
    have hdisjP : Set.PairwiseDisjoint (DyadicR : Set ℕ) piece := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun, piece]
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd1).1).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd2).1).1
      have h2r1 : 1 ≤ 2 ^ r₁ := Nat.one_le_pow r₁ 2 (by norm_num)
      have h2r2 : 1 ≤ 2 ^ r₂ := Nat.one_le_pow r₂ 2 (by norm_num)
      have hlt1 : d < 2 ^ (r₁ + 1) := by rw [pow_succ']; omega
      have hlt2 : d < 2 ^ (r₂ + 1) := by rw [pow_succ']; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ (r₁ + 1) ≤ 2 ^ r₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 2 ^ (r₂ + 1) ≤ 2 ^ r₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    rw [← Finset.sum_biUnion hdisjP]
    congr 1
    ext d
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, piece,
      DyadicR, D_J]
    constructor
    · rintro ⟨r, _, ⟨⟨hd1, _⟩, hd_pc⟩, hcop⟩
      obtain ⟨_, hd_le⟩ : _ ∧ _ := ⟨(prodCard_props hdisj hk hlam hle hd_pc).2.2.2.2, prodCard_le_of_AY hdisj hAY_ne hd_pc⟩
      have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      exact ⟨⟨⟨by omega, hd_le⟩, hd_pc⟩, hcop⟩
    · rintro ⟨⟨⟨hd1, hd2⟩, hd_pc⟩, hcop⟩
      obtain ⟨hd_ge, _⟩ : _ ∧ _ := ⟨(prodCard_props hdisj hk hlam hle hd_pc).2.2.2.2, prodCard_le_of_AY hdisj hAY_ne hd_pc⟩
      refine ⟨Nat.log 2 d, ⟨Nat.lt_succ_of_le (Nat.log_mono_right hd2), ?_⟩, ⟨⟨?_, ?_⟩, hd_pc⟩, hcop⟩
      · have hlt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
        have hltr : (d : ℝ) < 2 * ((2 ^ Nat.log 2 d : ℕ) : ℝ) := by
          have : d < 2 * 2 ^ Nat.log 2 d := by rw [← pow_succ']; exact hlt
          exact_mod_cast this
        linarith only [hd_ge, hltr]
      · exact Nat.pow_log_le_self 2 (by omega)
      · have hlt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
        rw [pow_succ'] at hlt; omega
  -- Sum bijection_pairT_single_scale over r ∈ DyadicR
  have hsum_pairT :
      (∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairT_of (2 ^ r)) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        if isPrim a b m r n s then
          ((W.w a b (m * n) (r * s) * η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b *
            ∑ d ∈ D_J.filter (fun d => Nat.Coprime d (a * b * n * s)),
              ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
        else 0 := by
    have hstep :
        (∑ r ∈ DyadicR, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) * pairT_of (2 ^ r)) =
        ∑ r ∈ DyadicR, ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r' ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          if isPrim a b m r' n s then
            ((W.w a b (m * n) (r' * s) * η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              α m * star (α r') * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r' * s) a b *
              ∑ d ∈ ((Finset.Icc (2 ^ r) (2 * 2 ^ r - 1)).filter (isProdCard J)).filter
                (fun d => Nat.Coprime d (a * b * n * s)),
                ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
          else 0 :=
      Finset.sum_congr rfl fun r _ =>
        bijection_pairTw_single_scale hH hk (Nat.one_le_pow r 2 (by norm_num)) hdisj hlam hle
          hM1 hM2 hN01 hN2 hY1 h4Y_le_H hz hV_pos α β W
    rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hpr : isPrim a b m r' n s
    · simp only [hpr, ↓reduceIte, ← Finset.mul_sum, hpart_DJ]
    · simp only [hpr, ↓reduceIte, Finset.sum_const_zero]
  rw [hsum_pairT]
  dsimp only [S_Y_min_prim, S_Y_abs_prim]
  simp_rw [← Finset.sum_sub_distrib]
  have htri :
      ‖∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        ((if isPrim a b m r n s then
            ((W.w a b (m * n) (r * s) * η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
          else 0) -
         (if isPrim a b m r n s then
            ((W.w a b (m * n) (r * s) * η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b *
              ∑ d ∈ D_J.filter (fun d => Nat.Coprime d (a * b * n * s)),
                ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
          else 0))‖ ≤
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        ‖(if isPrim a b m r n s then
            ((W.w a b (m * n) (r * s) * η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
          else 0) -
         (if isPrim a b m r n s then
            ((W.w a b (m * n) (r * s) * η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b *
              ∑ d ∈ D_J.filter (fun d => Nat.Coprime d (a * b * n * s)),
                ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)
          else 0)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  refine htri.trans ?_
  set errC : ℝ := 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1))
  have hmul_sum : errC * ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      (if isPrim a b m r n s then
        ‖((W.w a b (m * n) (r * s) * η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
          α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖
      else 0) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        errC * (if isPrim a b m r n s then
          ‖((W.w a b (m * n) (r * s) * η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖
        else 0) := by
    simp_rw [Finset.mul_sum]
  rw [hmul_sum]
  refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
    Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ =>
      Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs => ?_
  by_cases hpr : isPrim a b m r n s
  · simp only [hpr, ↓reduceIte]
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    have hnI := Finset.mem_Ioc.mp hn
    have hsI := Finset.mem_Ioc.mp hs
    have hM_pos : 1 ≤ a * b * n * s :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    have hM_le : a * b * n * s ≤ 16 * H ^ 4 := by
      have haH : a ≤ H := haI.2.trans h4Y_le_H
      have hbH : b ≤ H := hbI.2.trans h4Y_le_H
      have hnH : n ≤ H := hnI.2.trans hN2_le_H
      have hsH : s ≤ H := hsI.2.trans hN2_le_H
      calc a * b * n * s ≤ H * H * H * H :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul haH hbH) hnH) hsH
        _ ≤ 16 * H ^ 4 := by ring_nf; omega
    obtain ⟨h0, h1⟩ := primeList_union_bound hH hk hJ hM_pos hM_le hdisj hlam hle hVj_lo hAY_ne
    set W_real : ℝ := ∑ d ∈ D_J.filter (fun d => Nat.Coprime d (a * b * n * s)),
      ((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J)
    have hW_cast :
        (∑ d ∈ D_J.filter (fun d => Nat.Coprime d (a * b * n * s)),
          ((((Nat.factorial J : ℝ) ^ k) / ((d : ℝ) * V ^ J) : ℝ) : ℂ)) = (W_real : ℂ) := by
      dsimp only [W_real]; rw [Complex.ofReal_sum]
    set Z : ℂ := ((W.w a b (m * n) (r * s) * η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
      α m * star (α r) * β n * star (β s) * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
    rw [hW_cast, show Z - Z * (W_real : ℂ) = ((1 - W_real : ℝ) : ℂ) * Z by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg Z)
  · simp only [hpr, ↓reduceIte, sub_self, norm_zero, mul_zero, le_rfl]

end KcSec10.W
