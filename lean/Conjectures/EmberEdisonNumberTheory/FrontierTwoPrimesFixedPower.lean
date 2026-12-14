import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierHereditaryEnergyThird
import Conjectures.EmberEdisonNumberTheory.FrontierPowerMomentCount

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

namespace FrontierFixedPower
open Finset

def matching (T : Finset ℕ) (s : ℕ) (f : ℕ → ℕ) : Finset ((Fin s → ℕ) × (Fin s → ℕ)) :=
  let U := Fintype.piFinset (fun _ : Fin s => T)
  (U ×ˢ U).filter (fun v => (∑ i, f (v.1 i)) = ∑ i, f (v.2 i))

theorem matching_complements_le {N k s M : ℕ} (B : Finset ℕ) (hB : B ⊆ Icc 1 M)
    (hsize : ∀ b ∈ B, b ^ k ≤ N) :
    let A := B.image (fun b => N - b ^ k)
    (matching A s id).card ≤ (matching (Icc 1 M) s (fun b => b ^ k)).card := by
  classical
  let f (b : ℕ) := N - b ^ k
  let A := B.image f
  let g := Function.invFunOn f (B : Set ℕ)
  have hg {a} (ha : a ∈ A) : g a ∈ B ∧ f (g a) = a := by
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp ha
    exact Function.invFunOn_pos ⟨b, hb, he⟩
  have hadd (v : Fin s → ℕ) (hv : ∀ i, v i ∈ A) :
      (∑ i, v i) + (∑ i, (g (v i)) ^ k) = s * N := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i : Fin s, N := sum_congr rfl fun i _ => by
        obtain ⟨hm, he⟩ := hg (hv i)
        change N - g (v i) ^ k = v i at he
        exact (congrArg (fun n => n + (g (v i)) ^ k) he.symm).trans
          (Nat.sub_add_cancel (hsize _ hm))
      _ = _ := by simp
  let lift (v : (Fin s → ℕ) × (Fin s → ℕ)) := (g ∘ v.1, g ∘ v.2)
  apply Finset.card_le_card_of_injOn lift
  · intro v hv
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hv
    have h₁ := Fintype.mem_piFinset.mp (Finset.mem_product.mp hm).1
    have h₂ := Fintype.mem_piFinset.mp (Finset.mem_product.mp hm).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => hB (hg (h₁ i)).1,
      Fintype.mem_piFinset.mpr fun i => hB (hg (h₂ i)).1⟩, ?_⟩
    change (∑ i, v.1 i) = ∑ i, v.2 i at he
    change (∑ i, (g (v.1 i)) ^ k) = ∑ i, (g (v.2 i)) ^ k
    have hu := hadd v.1 h₁
    have hw := hadd v.2 h₂
    omega
  · intro u hu v hv heq
    have hm := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
    have hn := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1
    apply Prod.ext <;> funext i
    · calc
        u.1 i = f (g (u.1 i)) := (hg (Fintype.mem_piFinset.mp hm.1 i)).2.symm
        _ = f (g (v.1 i)) := congrArg (fun vt : (Fin s → ℕ) × (Fin s → ℕ) => f (vt.1 i)) heq
        _ = v.1 i := (hg (Fintype.mem_piFinset.mp hn.1 i)).2
    · calc
        u.2 i = f (g (u.2 i)) := (hg (Fintype.mem_piFinset.mp hm.2 i)).2.symm
        _ = f (g (v.2 i)) := congrArg (fun vt : (Fin s → ℕ) × (Fin s → ℕ) => f (vt.2 i)) heq
        _ = v.2 i := (hg (Fintype.mem_piFinset.mp hn.2 i)).2

end FrontierFixedPower

theorem Conjectures.EmberEdisonNumberTheory.FrontierTwoPrimesFixedPower :
    (∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∃ p q m : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ m ∧ p + q + m ^ k = N) := by
  classical
  intro k hk
  have hk₀ : k ≠ 0 := by omega
  let s : ℕ := 2 ^ (k - 1)
  let d : ℕ := 2 ^ k
  let b : ℝ := (k : ℝ) / 2
  let t : ℝ := (d : ℝ) - (k : ℝ) + 1 / 4
  have hds : 2 * s = d := by
    change 2 * 2 ^ (k - 1) = 2 ^ k
    exact (pow_succ' 2 (k - 1)).symm.trans (congrArg (fun n : ℕ => 2 ^ n) (by omega))
  obtain ⟨C, hC, hMoment⟩ := Conjectures.EmberEdisonNumberTheory.FrontierPowerMomentCount k k hk le_rfl (1 / 4) (by norm_num)
  have hs : 1 ≤ s := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _)
  obtain ⟨X₀, hEnergy⟩ := Conjectures.EmberEdisonNumberTheory.FrontierHereditaryEnergyThird s hs (1 / 6) (by norm_num)
  have hgap : 0 < b - 1 / 4 := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [b]
    linarith
  let D : ℝ := C * (2 : ℝ) ^ t * Real.sqrt 2 * (4 : ℝ) ^ b
  obtain ⟨j, hj⟩ := Filter.eventually_atTop.1 (((tendsto_rpow_atTop hgap).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop D)
  let L₀ := max 1 j
  refine ⟨max (2 * (2 * L₀) ^ k) (max 6 (2 * X₀)), ?_⟩
  intro N hN
  let X := (N + 1) / 2
  let R := Nat.nthRoot k (N / 2)
  let L := R / 2
  let M := 2 * L
  have hN₆ : 6 ≤ N := by omega
  have hX₀ : X₀ ≤ X := by dsimp [X]; omega
  have hR₀ : 2 * L₀ ≤ R := (Nat.le_nthRoot_iff hk₀).mpr (by omega)
  have hL₀ : L₀ ≤ L := by dsimp [L]; omega
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL₀
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL₁
  have hM₁ : 1 ≤ M := by dsimp [M]; omega
  have hMpow : M ^ k ≤ N / 2 := (Nat.le_nthRoot_iff hk₀).mp (by dsimp [M,L]; omega)
  have hNlt := Nat.lt_pow_nthRoot_add_one hk₀ (N / 2)
  have hXbig : X ≤ 2 * (4 * L) ^ k := by
    change N / 2 < (R + 1) ^ k at hNlt
    have hR : R + 1 ≤ 4 * L := by dsimp [L] at *; omega
    have hPow := Nat.pow_le_pow_left hR k
    dsimp only [X]
    omega
  let base (j : ℕ) : ℕ := 2 * (j + 1) - N % 2
  let B := (Finset.range L).image base
  let f (m : ℕ) := N - m ^ k
  let A := B.image f
  have hbase : Function.Injective base := by intro u v h; dsimp [base] at h; omega
  have hBcard : B.card = L := (Finset.card_image_of_injective _ hbase).trans (Finset.card_range _)
  have hB : B ⊆ Finset.Icc 1 M := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have hj' := Finset.mem_range.mp hj
    apply Finset.mem_Icc.mpr
    dsimp [base, M]
    omega
  have hpow (m : ℕ) (hm : m ∈ B) : m ^ k ≤ N / 2 :=
    (Nat.pow_le_pow_left (Finset.mem_Icc.mp (hB hm)).2 _).trans hMpow
  have hAcard : A.card = L := by
    rw [Finset.card_image_of_injOn, hBcard]
    intro m hm n hn hmn
    apply Nat.pow_left_injective hk₀
    have hm' : m ^ k ≤ N := (hpow m hm).trans (Nat.div_le_self _ _)
    have hn' : n ^ k ≤ N := (hpow n hn).trans (Nat.div_le_self _ _)
    change N - m ^ k = N - n ^ k at hmn
    change m ^ k = n ^ k
    omega
  by_contra hnone
  have hA (n : ℕ) (hn : n ∈ A) : n ∈ Finset.Icc X (2 * X) ∧ Even n ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    have hp := hpow m hm
    have hm₁ := (Finset.mem_Icc.mp (hB hm)).1
    refine ⟨Finset.mem_Icc.mpr (by dsimp [X,f]; omega), ?_, ?_⟩
    · change Even (N - m ^ k)
      apply (Nat.even_sub' (show m ^ k ≤ N by omega)).mpr
      rw [Nat.odd_pow_iff hk₀, Nat.odd_iff, Nat.odd_iff]
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      dsimp [base]
      omega
    · rintro ⟨p, q, h₁, h₂, hsum⟩
      exact hnone ⟨p, q, m, h₁, h₂, hm₁, by dsimp [f] at hsum; omega⟩
  have hLo := hEnergy X hX₀ A hA
  have hHi := hMoment M hM₁
  have hmap := FrontierFixedPower.matching_complements_le (k := k) (s := s) B hB
    (fun m hm => (hpow m hm).trans (Nat.div_le_self _ _))
  change (A.card : ℝ) ^ (2 * s) * (X : ℝ) ^ (-((1:ℝ)/3 + 1/6)) ≤
    ((FrontierFixedPower.matching A s id).card : ℝ) at hLo
  change ((FrontierFixedPower.matching (Finset.Icc 1 M) s (fun m => m ^ k)).card : ℝ) ≤
    C * (M : ℝ) ^ t at hHi
  rw [hAcard, hds, show -((1:ℝ)/3 + 1/6) = -(1/2 : ℝ) by norm_num] at hLo
  have hbound := hLo.trans ((Nat.cast_le.mpr hmap).trans hHi)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by dsimp [X]; omega)
  rw [Real.rpow_neg hXpos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hXpos _)] at hbound
  have hXr : (X : ℝ) ≤ 2 * (4 * (L : ℝ)) ^ k := by exact_mod_cast hXbig
  have hroot : (X : ℝ) ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * ((4 : ℝ) * L) ^ b := by
    refine (Real.rpow_le_rpow hXpos.le hXr (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2
    dsimp [b]
    ring
  have htotal : (L : ℝ) ^ d ≤ D * (L : ℝ) ^ (t + b) := by
    calc
      _ ≤ C * (M : ℝ) ^ t * (X : ℝ) ^ (1 / 2 : ℝ) := hbound
      _ ≤ C * (M : ℝ) ^ t * (Real.sqrt 2 * ((4 : ℝ) * L) ^ b) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = _ := by
        have hM : (M : ℝ) = 2 * (L : ℝ) := by dsimp [M]; push_cast; rfl
        have hMprod : (M : ℝ) ^ t = (2 : ℝ) ^ t * (L : ℝ) ^ t :=
          hM ▸ Real.mul_rpow (by norm_num) hLpos.le
        have hLprod : ((4 : ℝ) * L) ^ b = (4 : ℝ) ^ b * (L : ℝ) ^ b :=
          Real.mul_rpow (by norm_num) hLpos.le
        have hsum : (L : ℝ) ^ (t + b) = (L : ℝ) ^ t * (L : ℝ) ^ b :=
          Real.rpow_add hLpos _ _
        rw [hMprod, hLprod, hsum]
        change C * ((2 : ℝ) ^ t * (L : ℝ) ^ t) * (Real.sqrt 2 * ((4 : ℝ) ^ b * (L : ℝ) ^ b)) =
          (C * (2 : ℝ) ^ t * Real.sqrt 2 * (4 : ℝ) ^ b) * ((L : ℝ) ^ t * (L : ℝ) ^ b)
        ring
  have hExp : (d : ℝ) = (b - 1/4) + (t+b) := by dsimp [t,b]; ring
  rw [← Real.rpow_natCast, hExp, Real.rpow_add hLpos] at htotal
  exact (not_lt_of_ge (le_of_mul_le_mul_right htotal (Real.rpow_pos_of_pos hLpos _)))
    (hj L ((le_max_right _ _).trans hL₀))
