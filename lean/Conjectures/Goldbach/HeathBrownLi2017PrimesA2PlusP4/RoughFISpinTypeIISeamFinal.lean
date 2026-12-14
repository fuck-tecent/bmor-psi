import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIISeamTuple

/-! A quadratic large sieve bound on a fixed lattice slice. -/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical
open Complex Real MeasureTheory

set_option maxHeartbeats 6500000 in
/-- Swapped QLS bound for the good-pair sum on a fixed good `t₀` and `(c₄, s_pos)` slice `S_z`. -/
theorem seam_good_t0_slice_qls_bound {C_hb ε : ℝ} (hC : 0 < C_hb) (hε : 0 < ε)
    (hPrimal : ∀ {M' R' T_τ' D₀' : ℕ}, 1 ≤ M' → 1 ≤ R' → 1 ≤ D₀' → D₀' ≤ 2 * R' →
      ∀ (α : ℤ × ℤ → ℂ),
        let Dset := oddSqfDyadicDiv R' T_τ'
        let L_f := 2 * M' + 2
        let K : ℝ := ((M' : ℝ) * (2 * (R' : ℝ))) ^ ε
        let M_qls : ℝ := (D₀' : ℝ) +
          4 * C_hb * K * (4 * (D₀' : ℝ) * (M' : ℝ) +
            ((Nat.log 2 M' + 1 : ℕ) : ℝ) * Real.sqrt (M' : ℝ) * (2 * (R' : ℝ)))
        let B_tot : ℝ :=
          8 * (T_τ' : ℝ) * ((2 / (D₀' : ℝ)) * ((L_f : ℝ) + 12 * (R' : ℝ)) ^ 2 +
              48 * (R' : ℝ) * ((L_f : ℝ) + 12 * (R' : ℝ))) +
          4 * ((L_f : ℝ) + (D₀' : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ' : ℝ) / (R' : ℝ)) * M_qls
        (∑ r ∈ Dset, ∑ t ∈ Finset.range r,
            ‖∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ),
                if (r : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 r : ℂ) else 0‖ ^ 2) ≤
          B_tot * ∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ), ‖α ab‖ ^ 2)
    {L D p K_lat E₂ G_s B_s B_u Δ_min R_lo R_hi K_box D₀ T_r j_lo j_hi t₀ : ℕ}
    {c_exp T_f M_τ : ℝ}
    (_hL : 1 ≤ L) (hD : 1 ≤ D) (hp : p.Prime) (hp_odd : Odd p)
    (hKlat : 1 ≤ K_lat) (hKlat_p : K_lat ≤ p)
    (_hE₂ : 1 ≤ E₂) (_hGs : 1 ≤ G_s) (hBs : 1 ≤ B_s) (hBu : 1 ≤ B_u)
    (hΔ_min : 2 ≤ Δ_min) (hKbox : 1 ≤ K_box) (hD₀ : 1 ≤ D₀)
    (hRhi_le : R_hi ≤ 2 * L ^ 2) (hGsB_le : G_s * B_s * B_s ≤ 2 * L ^ 2)
    (hj_lo : ∀ r' : ℕ, R_lo ≤ (G_s * B_s * B_s) * B_u * r' → j_lo ≤ Nat.log 2 r')
    (hj_hi : Nat.log 2 R_hi ≤ j_hi) (hD₀_le : D₀ ≤ 2 * 2 ^ j_lo) (h2jhi_le : 2 ^ j_hi ≤ R_hi)
    (hc_exp : 0 ≤ c_exp) (hTf : 1 ≤ T_f) (hMτ : 1 ≤ M_τ)
    (hRlo_exp : (R_lo : ℝ) * Real.exp c_exp ≤ (Δ_min : ℝ) / ((E₂ : ℝ) * (G_s : ℝ) * (B_s : ℝ) ^ 2 * (D : ℝ)))
    (hRhi_exp : (2 * (L : ℝ) ^ 2 / (p : ℝ) ^ 2) / (D : ℝ) * Real.exp c_exp ≤ (R_hi : ℝ))
    (hτ_all : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * L ^ 2 → (m.divisors.card : ℝ) ≤ M_τ ∧ m.divisors.card ≤ T_r)
    (ht0_good : ∀ v : ℤ × ℤ, v ≠ (0, 0) → InCongLattice (p ^ 2) t₀ v →
      ((p / K_lat : ℕ) : ℤ) ^ 2 ≤ z2NormSq v)
    (hsmall_box : let M' := 4 * (L * K_lat / p + 1); 8 * M' * (2 * M' / K_box + 1) < Δ_min)
    (c₄ : ℤ) (s_pos : Bool) (α : ℤ × ℤ → ℂ) (hα : ∀ z, ‖α z‖ ≤ 1) :
    let M' := 4 * (L * K_lat / p + 1)
    let s_b := 2 * M' / K_box + 1
    let L_f := 2 * M' + 2
    let R_min := 2 ^ j_lo
    let B_tot_max : ℝ :=
      8 * (T_r : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_hi : ℝ)) ^ 2 +
          48 * (R_hi : ℝ) * ((L_f : ℝ) + 12 * (R_hi : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_r : ℝ) / (R_min : ℝ)) *
        ((D₀ : ℝ) + 4 * C_hb * (((M' : ℝ) * (2 * (R_hi : ℝ))) ^ ε) *
          (4 * (D₀ : ℝ) * (M' : ℝ) + ((Nat.log 2 M' + 1 : ℕ) : ℝ) * Real.sqrt (M' : ℝ) * (2 * (R_hi : ℝ))))
    let S_z := (boxPrimOdd L).filter (fun z => ¬ (p : ℤ) ∣ z.1 ∧ InCongLattice (p ^ 2) t₀ z ∧
      z.1 % 4 = c₄ ∧ ((0 < z.1) ↔ (s_pos = true)))
    let BadPairs := (S_z ×ˢ S_z).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧ ¬ IsGoodSeamPair p E₂ G_s B_s Δ_min z.1 z.2)
    ‖∑ z₁ ∈ S_z, ∑ z₂ ∈ S_z,
      if IsGoodSeamPair p E₂ G_s B_s Δ_min z₁ z₂ then
        α z₁ * starRingEnd ℂ (α z₂) *
        ∑ d ∈ (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z₁ z₂),
          (Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2) : ℂ) * (jacobiSym (z₁.1 * z₂.1) d : ℂ)
      else 0‖ ≤
      4 * (S_z.card : ℝ) * M_τ ^ 4 +
      Real.exp (-c_exp ^ 2) * M_τ ^ 4 * (S_z.card : ℝ) ^ 2 +
      162 * (M' : ℝ) ^ 4 / (B_u : ℝ) * M_τ ^ 4 +
      2 * ((j_hi + 1 : ℕ) : ℝ) * M_τ ^ 9 * (BadPairs.card : ℝ) +
      (2 * ((Nat.log 2 E₂ + 1 : ℕ) : ℝ) * ((j_hi + 1 : ℕ) : ℝ) *
        (G_s : ℝ) ^ 2 * (B_s : ℝ) ^ 2 * (B_u : ℝ) * M_τ ^ 2) *
        ((2 * T_f) * B_tot_max * (K_box : ℝ) ^ 2 * (S_z.card : ℝ)) +
      (4 * Real.exp (-(T_f ^ 2) / 4) + 8 * T_f ^ 2 * (M' : ℝ) * (s_b : ℝ) / ((Δ_min / 2 : ℕ) : ℝ)) *
        (2 * ((j_hi + 1 : ℕ) : ℝ) * M_τ ^ 9 * (S_z.card : ℝ) ^ 2) := by
  dsimp only
  set M' := 4 * (L * K_lat / p + 1)
  set s_b := 2 * M' / K_box + 1
  set L_f := 2 * M' + 2
  set R_min := 2 ^ j_lo
  set B_tot_max : ℝ :=
    8 * (T_r : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_hi : ℝ)) ^ 2 +
        48 * (R_hi : ℝ) * ((L_f : ℝ) + 12 * (R_hi : ℝ))) +
    4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_r : ℝ) / (R_min : ℝ)) *
      ((D₀ : ℝ) + 4 * C_hb * (((M' : ℝ) * (2 * (R_hi : ℝ))) ^ ε) *
        (4 * (D₀ : ℝ) * (M' : ℝ) + ((Nat.log 2 M' + 1 : ℕ) : ℝ) * Real.sqrt (M' : ℝ) * (2 * (R_hi : ℝ))))
  set S_z := (boxPrimOdd L).filter (fun z => ¬ (p : ℤ) ∣ z.1 ∧ InCongLattice (p ^ 2) t₀ z ∧
    z.1 % 4 = c₄ ∧ ((0 < z.1) ↔ (s_pos = true)))
  set BadPairs := (S_z ×ˢ S_z).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧ ¬ IsGoodSeamPair p E₂ G_s B_s Δ_min z.1 z.2)
  have hM'_pos : 1 ≤ M' := by change 0 < 4 * (L * K_lat / p + 1); positivity
  have hsb_pos : 1 ≤ s_b := Nat.succ_pos _
  obtain ⟨v₁, v₂, _, _, hdet_v, hbasis⟩ := seam_good_t0_basis_box hp hKlat hKlat_p ht0_good
  dsimp only at hbasis
  let φ : ℤ × ℤ → ℤ × ℤ := seamPhi v₁ v₂
  have hφ_det : ∀ p₁ p₂ : ℤ × ℤ, z2Det (φ p₁) (φ p₂) = ((p ^ 2 : ℕ) : ℤ) * z2Det p₁ p₂ := fun p₁ p₂ => by
    dsimp only [φ, seamPhi]; rw [z2Det_basis_mul, hdet_v]; unfold z2Det; ring
  have hφ_inj : Function.Injective φ := by
    intro u₁ u₂ heq
    have h1 : (u₁.1 - u₂.1) * v₁.1 + (u₁.2 - u₂.2) * v₂.1 = 0 := by
      have := congrArg Prod.fst heq; dsimp only [φ, seamPhi] at this; linarith
    have h2 : (u₁.1 - u₂.1) * v₁.2 + (u₁.2 - u₂.2) * v₂.2 = 0 := by
      have := congrArg Prod.snd heq; dsimp only [φ, seamPhi] at this; linarith
    have hp2_ne : ((p ^ 2 : ℕ) : ℤ) ≠ 0 := by have := hp.pos; positivity
    have hu1 : (u₁.1 - u₂.1) * ((p ^ 2 : ℕ) : ℤ) = 0 := by
      rw [← hdet_v]; unfold z2Det; linear_combination v₂.2 * h1 - v₂.1 * h2
    have hu2 : (u₁.2 - u₂.2) * ((p ^ 2 : ℕ) : ℤ) = 0 := by
      rw [← hdet_v]; unfold z2Det; linear_combination -v₁.2 * h1 + v₁.1 * h2
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hu1).resolve_right hp2_ne))
      (sub_eq_zero.mp ((mul_eq_zero.mp hu2).resolve_right hp2_ne))
  set BoxM := Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ)
  set S_p := BoxM.filter (fun u => Int.gcd u.1 u.2 = 1 ∧ φ u ∈ S_z)
  have hSp_bij : S_p.image φ = S_z := by
    ext z; simp only [Finset.mem_image, S_p, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨_, _, huS⟩, rfl⟩; exact huS
    · intro hz
      have hz_m := Finset.mem_filter.mp hz
      obtain ⟨u, v, heq, hu_Icc, hv_Icc, hgcd⟩ := hbasis z hz_m.1 hz_m.2.2.1
      exact ⟨(u, v), ⟨Finset.mem_product.mpr ⟨hu_Icc, hv_Icc⟩, hgcd, by simpa only [φ, seamPhi, ← heq] using hz⟩, heq.symm⟩
  have hSp_card : S_p.card = S_z.card := by rw [← hSp_bij, Finset.card_image_of_injective _ hφ_inj]
  -- Helper: reindex origSum to `S_p × S_p` and swap via `seam_good_pair_swap_eq`
  let origSum : ℂ := ∑ z₁ ∈ S_z, ∑ z₂ ∈ S_z,
    if IsGoodSeamPair p E₂ G_s B_s Δ_min z₁ z₂ then
      α z₁ * starRingEnd ℂ (α z₂) *
      ∑ d ∈ (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z₁ z₂),
        (Real.exp (-(Real.log ((d : ℝ) / (D : ℝ))) ^ 2) : ℂ) * (jacobiSym (z₁.1 * z₂.1) d : ℂ)
    else 0
  let swappedPair (p₁ p₂ : ℤ × ℤ) (P_r : ℕ → ℕ → ℕ → ℕ → Prop) : ℂ :=
    let g := Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs
    let Δ := (z2Det p₁ p₂).natAbs
    let e := (Δ / g).factorization 2
    seamPairCoeff α v₁ v₂ p₁ p₂ e g (intSign (z2Det p₁ p₂)) *
      ∑ ℓ ∈ g.divisors, (ArithmeticFunction.moebius ℓ : ℂ) *
      ∑ k ∈ (Finset.Icc 1 B_s).filter Odd, (ArithmeticFunction.moebius k : ℂ) *
      ∑ m' ∈ (Finset.Icc 1 B_s).filter Odd,
      ∑ r_sf ∈ (oddSqf (2 * L ^ 2)).filter (fun r_sf =>
        (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sf) ∣ Δ ∧ ¬ (2 ^ (e + 1) * g) ∣ Δ),
        if P_r ℓ k m' r_sf then
          (Real.exp (-(Real.log ((Δ : ℝ) / ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ))) ^ 2) : ℂ) *
            (jacobiSym (((φ p₁).1 / (g : ℤ)) * ((φ p₂).1 / (g : ℤ))) r_sf : ℂ)
        else 0
  have horig_eq : origSum = ∑ p₁ ∈ S_p, ∑ p₂ ∈ S_p,
      if IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂) then swappedPair p₁ p₂ (fun _ _ _ _ => True) else 0 := by
    dsimp only [origSum]; rw [← hSp_bij, Finset.sum_image (fun _ _ _ _ h => hφ_inj h)]
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => hφ_inj h)]
    refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
    split_ifs with hgood
    · have hz1 := Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).2.2
      have hz2 := Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).2.2
      have hsw := seam_good_pair_swap_eq (L := L) (D := D) (E₂ := E₂) (G_s := G_s) (B_s := B_s)
        (Δ_min := Δ_min) hD hp hp_odd hz1.1 hz2.1 hz1.2.1 hz2.2.1 hz1.2.2.1 hz2.2.2.1
        (hz1.2.2.2.1.trans hz2.2.2.2.1.symm) (hz1.2.2.2.2.trans hz2.2.2.2.2.symm) hgood
      dsimp only at hsw
      have hΔ'_eq : z2Det (φ p₁) (φ p₂) / ((p ^ 2 : ℕ) : ℤ) = z2Det p₁ p₂ := by
        rw [hφ_det, Int.mul_ediv_cancel_left _ (by have := hp.pos; positivity)]
      have hsign_eq : intSign (gImDet ⟨(φ p₁).1 / (Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs : ℤ), (φ p₁).2⟩
          ⟨(φ p₂).1 / (Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs : ℤ), (φ p₂).2⟩) = intSign (z2Det p₁ p₂) := by
        set g := Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Finset.mem_filter.mp hz1.1).2.2.pos
        have hmul_im : (g : ℤ) * gImDet ⟨(φ p₁).1 / (g : ℤ), (φ p₁).2⟩ ⟨(φ p₂).1 / (g : ℤ), (φ p₂).2⟩ =
            ((p ^ 2 : ℕ) : ℤ) * z2Det p₁ p₂ := by
          rw [← hφ_det, gImDet_eq]; unfold z2Det
          have h1 : (g : ℤ) * ((φ p₁).1 / (g : ℤ)) = (φ p₁).1 :=
            Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
          have h2 : (g : ℤ) * ((φ p₂).1 / (g : ℤ)) = (φ p₂).1 :=
            Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
          linear_combination (φ p₂).2 * h1 - (φ p₁).2 * h2
        unfold intSign
        have hpos_g : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg_pos
        have hpos_p2 : (0 : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by have := hp.pos; positivity
        have hiff : 0 ≤ gImDet ⟨(φ p₁).1 / (g : ℤ), (φ p₁).2⟩ ⟨(φ p₂).1 / (g : ℤ), (φ p₂).2⟩ ↔ 0 ≤ z2Det p₁ p₂ :=
          ⟨fun h => by nlinarith, fun h => by nlinarith⟩
        by_cases hz : 0 ≤ z2Det p₁ p₂ <;> simp [hz, hiff]
      dsimp only [swappedPair, seamPairCoeff]; simp only [↓reduceIte]
      rw [hsw, hΔ'_eq, hsign_eq]; ring
    · rfl
  -- Define `coreSum` and bound `‖origSum - coreSum‖` (Tails 1, 2, 3)
  set S_p0 := S_p.filter (fun u => u.1 ≠ 0)
  let corePred (p₁ p₂ : ℤ × ℤ) (ℓ k m' r_sf : ℕ) : Prop :=
    let g := Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs
    let e := ((z2Det p₁ p₂).natAbs / g).factorization 2
    R_lo ≤ r_sf ∧ r_sf ≤ R_hi ∧
    Nat.gcd (r_sf / Nat.gcd r_sf (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2)) p₁.1.natAbs ≤ B_u
  let coreSum : ℂ := ∑ p₁ ∈ S_p0, ∑ p₂ ∈ S_p0,
    if IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂) then swappedPair p₁ p₂ (corePred p₁ p₂) else 0
  have htail_diff : ‖origSum - coreSum‖ ≤
      4 * (S_z.card : ℝ) * M_τ ^ 4 + Real.exp (-c_exp ^ 2) * M_τ ^ 4 * (S_z.card : ℝ) ^ 2 +
      162 * (M' : ℝ) ^ 4 / (B_u : ℝ) * M_τ ^ 4 := by
    have hcore_Sp : coreSum = ∑ p₁ ∈ S_p, ∑ p₂ ∈ S_p,
        if IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂) then
          if p₁.1 ≠ 0 ∧ p₂.1 ≠ 0 then swappedPair p₁ p₂ (corePred p₁ p₂) else 0
        else 0 := by
      dsimp only [coreSum, S_p0]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      by_cases h1 : p₁.1 ≠ 0
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), Finset.sum_filter]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        by_cases h2 : p₂.1 ≠ 0
        · rw [if_pos h2, if_pos (And.intro h1 h2)]
        · rw [if_neg h2, if_neg (show ¬ (p₁.1 ≠ 0 ∧ p₂.1 ≠ 0) from fun h => h2 h.2), ite_self]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
        symm; refine Finset.sum_eq_zero fun p₂ _ => by simp only [h1, false_and, ↓reduceIte, ite_self]
    rw [horig_eq, hcore_Sp, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hpair_bd : ∀ p₁ ∈ S_p, ∀ p₂ ∈ S_p,
        ‖(if IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂) then swappedPair p₁ p₂ (fun _ _ _ _ => True) else 0) -
         (if IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂) then
            if p₁.1 ≠ 0 ∧ p₂.1 ≠ 0 then swappedPair p₁ p₂ (corePred p₁ p₂) else 0 else 0)‖ ≤
        (if p₁.1 = 0 ∨ p₂.1 = 0 then M_τ ^ 4 else 0) + Real.exp (-c_exp ^ 2) * M_τ ^ 4 +
        (if p₁.1 ≠ 0 ∧ p₂.1 ≠ 0 ∧ ∃ h : ℕ, B_u < h ∧ (h : ℤ) ∣ p₁.1 ∧ (h : ℤ) ∣ p₂.1 then M_τ ^ 4 else 0) := by
      intro p₁ hp₁ p₂ hp₂
      have hz1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).2.2).1
      have hz2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).2.2).1
      have hnn0 : 0 ≤ if p₁.1 = 0 ∨ p₂.1 = 0 then M_τ ^ 4 else 0 := by split_ifs <;> positivity
      have hnn1 : 0 ≤ Real.exp (-c_exp ^ 2) * M_τ ^ 4 := by positivity
      have hnn2 : 0 ≤ if p₁.1 ≠ 0 ∧ p₂.1 ≠ 0 ∧ ∃ h : ℕ, B_u < h ∧ (h : ℤ) ∣ p₁.1 ∧ (h : ℤ) ∣ p₂.1 then M_τ ^ 4 else 0 := by
        split_ifs <;> positivity
      by_cases hgood : IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂)
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hgood hn), ite_eq_left_iff.mpr (fun hn => absurd hgood hn)]
        by_cases hzero : p₁.1 = 0 ∨ p₂.1 = 0
        · rw [if_neg (show ¬ (p₁.1 ≠ 0 ∧ p₂.1 ≠ 0) from fun h => hzero.elim h.1 h.2), sub_zero, if_pos hzero]
          dsimp only [swappedPair]; rw [norm_mul]
          have h1 := seam_good_pair_inner4_le (D := D) hp (by norm_num : (0 : ℝ) ≤ 1) (by linarith) v₁ v₂ p₁ p₂ hdet_v
            hz1 hz2 hgood (fun m h1 h2 => (hτ_all m h1 h2).1) (fun _ _ _ _ => True)
            (fun _ _ _ _ _ _ _ _ _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
          refine (mul_le_mul (norm_seamPairCoeff_le_one hα _ _ _ _ _ _ _) h1 (norm_nonneg _) (by norm_num)).trans ?_
          linarith only [hnn1, hnn2]
        · push Not at hzero
          rw [ite_eq_left_iff.mpr (fun hn => absurd hzero hn)]
          have hsplit : swappedPair p₁ p₂ (fun _ _ _ _ => True) - swappedPair p₁ p₂ (corePred p₁ p₂) =
              swappedPair p₁ p₂ (fun _ _ _ r_sf => r_sf < R_lo ∨ R_hi < r_sf) +
              swappedPair p₁ p₂ (fun ℓ k m' r_sf => R_lo ≤ r_sf ∧ r_sf ≤ R_hi ∧
                B_u < Nat.gcd (r_sf / Nat.gcd r_sf (2 ^ (((z2Det p₁ p₂).natAbs / Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs).factorization 2) *
                  Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs * Nat.lcm ℓ (k ^ 2) * m' ^ 2)) p₁.1.natAbs) := by
            dsimp only [swappedPair, corePred]
            rw [← mul_sub, ← mul_add]; congr 1
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun ℓ _ => ?_; rw [← mul_sub, ← mul_add]; congr 1
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_; rw [← mul_sub, ← mul_add]; congr 1
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m' _ => ?_; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r_sf _ => ?_
            by_cases hout : r_sf < R_lo ∨ R_hi < r_sf
            · rcases hout with hlt | hgt
              · simp [hlt, not_le.mpr hlt]
              · simp [hgt, not_le.mpr hgt]
            · have hin : R_lo ≤ r_sf ∧ r_sf ≤ R_hi := by omega
              by_cases hh : Nat.gcd (r_sf / Nat.gcd r_sf (2 ^ (((z2Det p₁ p₂).natAbs / Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs).factorization 2) *
                  Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs * Nat.lcm ℓ (k ^ 2) * m' ^ 2)) p₁.1.natAbs ≤ B_u
              · simp [hout, hin.1, hin.2, hh, not_lt.mpr hh]
              · simp [hout, hin.1, hin.2, hh, lt_of_not_ge hh]
          rw [hsplit]
          have h1 : ‖swappedPair p₁ p₂ (fun _ _ _ r_sf => r_sf < R_lo ∨ R_hi < r_sf)‖ ≤ Real.exp (-c_exp ^ 2) * M_τ ^ 4 := by
            dsimp only [swappedPair]; rw [norm_mul]
            have hin := seam_good_pair_inner4_le (D := D) hp (Real.exp_pos (-c_exp ^ 2)).le (by linarith) v₁ v₂ p₁ p₂ hdet_v
              hz1 hz2 hgood (fun m h1 h2 => (hτ_all m h1 h2).1) (fun _ _ _ r_sf => r_sf < R_lo ∨ R_hi < r_sf) (by
                intro ℓ k m' r_sf
                dsimp only
                intro _ _ hm' hrsf hout
                have hna : (z2Det (φ p₁) (φ p₂)).natAbs = p ^ 2 * (z2Det p₁ p₂).natAbs := by
                  have := congrArg Int.natAbs (hφ_det p₁ p₂); simpa [Int.natAbs_mul] using this
                have hΔ_ge : Δ_min ≤ (z2Det p₁ p₂).natAbs := by
                  have hdiv : (z2Det (φ p₁) (φ p₂)).natAbs / p ^ 2 = (z2Det p₁ p₂).natAbs := by
                    rw [hna, Nat.mul_div_cancel_left _ (by have := hp.pos; positivity)]
                  rw [← hdiv]; exact hgood.2.2.1
                have hΔ_hi : ((z2Det p₁ p₂).natAbs : ℝ) ≤ 2 * (L : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
                  have hle : p ^ 2 * (z2Det p₁ p₂).natAbs ≤ 2 * L ^ 2 := hna ▸ z2Det_natAbs_le_of_mem_boxPrimOdd hz1 hz2
                  rw [le_div_iff₀ (by have := hp.pos; positivity)]
                  have : ((p ^ 2 * (z2Det p₁ p₂).natAbs : ℕ) : ℝ) ≤ ((2 * L ^ 2 : ℕ) : ℝ) := by exact_mod_cast hle
                  push_cast at this; linarith
                have he_le : 2 ^ (((z2Det p₁ p₂).natAbs / Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs).factorization 2) ≤ E₂ := by
                  have hdiv : (z2Det (φ p₁) (φ p₂)).natAbs / (p ^ 2 * Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs) =
                      (z2Det p₁ p₂).natAbs / Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs := by
                    rw [hna, Nat.mul_div_mul_left _ _ (by have := hp.pos; positivity)]
                  simpa only [hdiv] using hgood.2.2.2.2.1
                have hg_pos : 1 ≤ Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs :=
                  Nat.gcd_pos_of_pos_left _ (Finset.mem_filter.mp hz1).2.2.pos
                have hm'_m := Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1
                exact seam_r_sf_range_exp_le hc_exp hD (mem_oddSqf_iff.mp (Finset.mem_filter.mp hrsf).1).1
                  (by omega) he_le hg_pos hgood.2.2.2.1 hm'_m.1 hm'_m.2 hΔ_ge hΔ_hi hRlo_exp hRhi_exp hout)
            calc _ ≤ 1 * (Real.exp (-c_exp ^ 2) * M_τ ^ 4) :=
                  mul_le_mul (norm_seamPairCoeff_le_one hα _ _ _ _ _ _ _) hin (norm_nonneg _) (by norm_num)
              _ = _ := one_mul _
          have h2 : ‖swappedPair p₁ p₂ (fun ℓ k m' r_sf => R_lo ≤ r_sf ∧ r_sf ≤ R_hi ∧
                B_u < Nat.gcd (r_sf / Nat.gcd r_sf (2 ^ (((z2Det p₁ p₂).natAbs / Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs).factorization 2) *
                  Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs * Nat.lcm ℓ (k ^ 2) * m' ^ 2)) p₁.1.natAbs)‖ ≤
              if p₁.1 ≠ 0 ∧ p₂.1 ≠ 0 ∧ ∃ h : ℕ, B_u < h ∧ (h : ℤ) ∣ p₁.1 ∧ (h : ℤ) ∣ p₂.1 then M_τ ^ 4 else 0 := by
            by_cases hex : ∃ h : ℕ, B_u < h ∧ (h : ℤ) ∣ p₁.1 ∧ (h : ℤ) ∣ p₂.1
            · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hzero.1, hzero.2, hex⟩ hn)]
              dsimp only [swappedPair]; rw [norm_mul]
              have hin := seam_good_pair_inner4_le (D := D) hp (by norm_num : (0 : ℝ) ≤ 1) (by linarith) v₁ v₂ p₁ p₂ hdet_v
                hz1 hz2 hgood (fun m h1 h2 => (hτ_all m h1 h2).1)
                (fun ℓ k m' r_sf => R_lo ≤ r_sf ∧ r_sf ≤ R_hi ∧
                  B_u < Nat.gcd (r_sf / Nat.gcd r_sf (2 ^ (((z2Det p₁ p₂).natAbs / Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs).factorization 2) *
                    Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs * Nat.lcm ℓ (k ^ 2) * m' ^ 2)) p₁.1.natAbs)
                (fun _ _ _ _ _ _ _ _ _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
              calc _ ≤ 1 * (1 * M_τ ^ 4) := mul_le_mul (norm_seamPairCoeff_le_one hα _ _ _ _ _ _ _) hin (norm_nonneg _) (by norm_num)
                _ = M_τ ^ 4 := by ring
            · rw [ite_eq_right_iff.mpr (fun h => absurd h.2.2 hex)]
              have hz_sp : swappedPair p₁ p₂ (fun ℓ k m' r_sf => R_lo ≤ r_sf ∧ r_sf ≤ R_hi ∧
                  B_u < Nat.gcd (r_sf / Nat.gcd r_sf (2 ^ (((z2Det p₁ p₂).natAbs / Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs).factorization 2) *
                    Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs * Nat.lcm ℓ (k ^ 2) * m' ^ 2)) p₁.1.natAbs) = 0 := by
                dsimp only [swappedPair]
                refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ℓ hℓ => mul_eq_zero_of_right _
                  (Finset.sum_eq_zero fun k hk => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m' hm' =>
                  Finset.sum_eq_zero fun r_sf hrsf => ?_)))
                split
                case isFalse => rfl
                rename_i hcond
                exfalso
                apply hex
                have hr_m := mem_oddSqf_iff.mp (Finset.mem_filter.mp hrsf).1
                have hg_pos : 1 ≤ Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs :=
                  Nat.gcd_pos_of_pos_left _ (Finset.mem_filter.mp hz1).2.2.pos
                have hQ0_pos : 1 ≤ 2 ^ (((z2Det p₁ p₂).natAbs / Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs).factorization 2) *
                    Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs * Nat.lcm ℓ (k ^ 2) * m' ^ 2 := by
                  have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hℓ) (by omega)
                  have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
                  have hm'_pos : 1 ≤ m' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).1
                  have hlcm_pos : 1 ≤ Nat.lcm ℓ (k ^ 2) := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by positivity))
                  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) hg_pos) hlcm_pos) (by positivity)
                have hsp := seam_r_sf_coprime_split hQ0_pos hr_m.2.2.1 hr_m.2.2.2
                  (Finset.mem_filter.mp hp₁).2.1 (Finset.mem_filter.mp hp₂).2.1
                  (Int.natCast_dvd.mpr (dvd_trans (dvd_mul_left _ _) (Finset.mem_filter.mp hrsf).2.1))
                exact ⟨_, hcond.2.2, Int.natCast_dvd.mpr hsp.2.2.2.2.2.2.2.1, Int.natCast_dvd.mpr hsp.2.2.2.2.2.2.2.2.1⟩
              rw [hz_sp, norm_zero]
          have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
          linarith
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hgood), ite_eq_right_iff.mpr (fun h => absurd h hgood),
          sub_self, norm_zero]
        linarith
    refine le_trans (b :=
        (∑ p₁ ∈ S_p, ∑ p₂ ∈ S_p, if p₁.1 = 0 ∨ p₂.1 = 0 then M_τ ^ 4 else 0) +
        (∑ p₁ ∈ S_p, ∑ p₂ ∈ S_p, Real.exp (-c_exp ^ 2) * M_τ ^ 4) +
        (∑ p₁ ∈ S_p, ∑ p₂ ∈ S_p, if p₁.1 ≠ 0 ∧ p₂.1 ≠ 0 ∧ ∃ h : ℕ, B_u < h ∧ (h : ℤ) ∣ p₁.1 ∧ (h : ℤ) ∣ p₂.1 then M_τ ^ 4 else 0)) ?_ ?_
    · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p₁ hp₁ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (hpair_bd p₁ hp₁))
    have ht1 : (∑ p₁ ∈ S_p, ∑ p₂ ∈ S_p, if p₁.1 = 0 ∨ p₂.1 = 0 then M_τ ^ 4 else 0) ≤ 4 * (S_z.card : ℝ) * M_τ ^ 4 := by
      have hcz := card_prim_fst_zero_le S_p fun u hu => (Finset.mem_filter.mp hu).2.1
      have hcnt : ((S_p ×ˢ S_p).filter (fun z => z.1.1 = 0 ∨ z.2.1 = 0)).card ≤ 4 * S_p.card := by
        have hsub : (S_p ×ˢ S_p).filter (fun z => z.1.1 = 0 ∨ z.2.1 = 0) ⊆
            ((S_p.filter (fun u => u.1 = 0)) ×ˢ S_p) ∪ (S_p ×ˢ (S_p.filter (fun u => u.1 = 0))) := by
          intro z hz; rcases Finset.mem_filter.mp hz with ⟨hzp, h1 | h2⟩ <;> rcases Finset.mem_product.mp hzp with ⟨a, b⟩
          · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨a, h1⟩, b⟩)
          · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨a, Finset.mem_filter.mpr ⟨b, h2⟩⟩)
        calc _ ≤ _ := Finset.card_le_card hsub
          _ ≤ _ := Finset.card_union_le _ _
          _ = (S_p.filter (fun u => u.1 = 0)).card * S_p.card + S_p.card * (S_p.filter (fun u => u.1 = 0)).card := by
              rw [Finset.card_product, Finset.card_product]
          _ ≤ 2 * S_p.card + S_p.card * 2 := Nat.add_le_add (Nat.mul_le_mul_right _ hcz) (Nat.mul_le_mul_left _ hcz)
          _ = 4 * S_p.card := by ring
      rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hSp_card]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (by positivity)
    have ht2 : (∑ p₁ ∈ S_p, ∑ p₂ ∈ S_p, Real.exp (-c_exp ^ 2) * M_τ ^ 4) = Real.exp (-c_exp ^ 2) * M_τ ^ 4 * (S_z.card : ℝ) ^ 2 := by
      simp [hSp_card]; ring
    have ht3 : (∑ p₁ ∈ S_p, ∑ p₂ ∈ S_p,
        if p₁.1 ≠ 0 ∧ p₂.1 ≠ 0 ∧ ∃ h : ℕ, B_u < h ∧ (h : ℤ) ∣ p₁.1 ∧ (h : ℤ) ∣ p₂.1 then M_τ ^ 4 else 0) ≤
        162 * (M' : ℝ) ^ 4 / (B_u : ℝ) * M_τ ^ 4 := by
      rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : (S_p ×ˢ S_p).filter (fun z => z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ ∃ h : ℕ, B_u < h ∧ (h : ℤ) ∣ z.1.1 ∧ (h : ℤ) ∣ z.2.1) ⊆
          (BoxM ×ˢ BoxM).filter (fun z => z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ ∃ h : ℕ, B_u < h ∧ (h : ℤ) ∣ z.1.1 ∧ (h : ℤ) ∣ z.2.1) := by
        intro z hz; rcases Finset.mem_filter.mp hz with ⟨hzp, hc⟩; rcases Finset.mem_product.mp hzp with ⟨a, b⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a).1, (Finset.mem_filter.mp b).1⟩, hc⟩
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (seam_card_pairs_h_gt_le hM'_pos hBu)) (by positivity)
    exact add_le_add (add_le_add ht1 ht2.le) ht3
  -- Step 2: Grid squares `cell i` and active-cell decoupled `rectSum` via `seamTupleSum`!
  set G := Finset.range K_box ×ˢ Finset.range K_box
  let cell (i : ℕ × ℕ) : Finset (ℤ × ℤ) := S_p0.filter (fun u => seamGridIdx M' s_b u = i)
  let isActive (i₁ i₂ : ℕ × ℕ) : Prop := ∃ p₁ ∈ cell i₁, ∃ p₂ ∈ cell i₂, Δ_min ≤ (z2Det p₁ p₂).natAbs
  let σ_cell (i₁ i₂ : ℕ × ℕ) : ℤ := if h : isActive i₁ i₂ then intSign (z2Det h.choose h.choose_spec.2.choose) else 1
  have hact_props : ∀ i₁ ∈ G, ∀ i₂ ∈ G, isActive i₁ i₂ → ∀ p₁ ∈ cell i₁, ∀ p₂ ∈ cell i₂,
      Δ_min / 2 ≤ (z2Det p₁ p₂).natAbs ∧ intSign (z2Det p₁ p₂) = σ_cell i₁ i₂ := by
    intro i₁ _ i₂ _ hact p₁ hp₁ p₂ hp₂
    have h1 := seam_active_box_det_and_sign
      (fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1)
      (fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1)
      (fun u v hu hv => seamGridIdx_diam_le hsb_pos
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).1
        ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
      (fun u v hu hv => seamGridIdx_diam_le hsb_pos
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).1
        ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
      hsmall_box hact.choose_spec.1 hact.choose_spec.2.choose_spec.1 hact.choose_spec.2.choose_spec.2 p₁ hp₁ p₂ hp₂
    simpa only [σ_cell, dif_pos hact] using h1
  let pairTerm (i₁ i₂ : ℕ × ℕ) (p₁ p₂ : ℤ × ℤ) (e g g₁ ℓ k m' r_sh h b j : ℕ) : ℂ :=
    let Q₀ := 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2
    let Q_det := 2 ^ b * (Q₀ * r_sh * h)
    let C_scale : ℝ := ((2 ^ e * g * m' ^ 2 * r_sh * h * D : ℕ) : ℝ)
    let a' : ℤ × ℤ → ℤ := fun p => (φ p).1 / (g : ℤ)
    if ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 ∧ h ∣ p₁.1.natAbs ∧ ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1 ∧ h ∣ p₂.1.natAbs ∧
       (Q_det : ℤ) ∣ z2Det p₁ p₂ then
      seamPairCoeff α v₁ v₂ p₁ p₂ e g (σ_cell i₁ i₂) * (jacobiSym (a' p₁ * a' p₂) (r_sh * h) : ℂ) *
      ∑ r' ∈ ((oddSqfDyadicDiv (2 ^ j) T_r).filter (fun r : ℕ => Nat.Coprime g r)).filter
          (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
        (if R_lo ≤ r_sh * h * r' ∧ r_sh * h * r' ≤ R_hi ∧ Nat.Coprime r' (Q₀ * h) then (1 : ℂ) else 0) *
        (Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (C_scale * (r' : ℝ)))) ^ 2) : ℂ) *
        (jacobiSym (a' p₁ * a' p₂) r' : ℂ)
    else 0
  let rectSum : ℂ := seamTupleSum E₂ G_s B_s B_u j_lo j_hi fun e g g₁ ℓ k m' r_sh h b j =>
    ∑ i₁ ∈ G, ∑ i₂ ∈ G, if isActive i₁ i₂ then ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂, pairTerm i₁ i₂ p₁ p₂ e g g₁ ℓ k m' r_sh h b j else 0
  have hpart_Sp0 : ∀ {β : Type} [AddCommMonoid β] (f : ℤ × ℤ → β), ∑ p ∈ S_p0, f p = ∑ i ∈ G, ∑ p ∈ cell i, f p := by
    intro β _ f
    rw [← Finset.sum_biUnion]
    · congr 1; ext u; simp only [Finset.mem_biUnion, cell, Finset.mem_filter]
      exact ⟨fun hu => ⟨seamGridIdx M' s_b u, seamGridIdx_mem_range hKbox
        (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1, hu, rfl⟩, fun ⟨_, _, hu, _⟩ => hu⟩
    · intro a _ b _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro u h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hrect_comm : rectSum = ∑ i₁ ∈ G, ∑ i₂ ∈ G, if isActive i₁ i₂ then
      ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂, seamTupleSum E₂ G_s B_s B_u j_lo j_hi (pairTerm i₁ i₂ p₁ p₂) else 0 := by
    dsimp only [rectSum]
    rw [seamTupleSum_sum_comm G]; refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [seamTupleSum_sum_comm G]; refine Finset.sum_congr rfl fun i₂ _ => ?_
    by_cases hact : isActive i₁ i₂
    · simp only [hact, ↓reduceIte]
      rw [seamTupleSum_sum_comm (cell i₁)]; refine Finset.sum_congr rfl fun p₁ _ => seamTupleSum_sum_comm (cell i₂) _ _ _ _ _ _ _
    · simp only [hact, ↓reduceIte]
      dsimp only [seamTupleSum]; simp
  -- Step 2b: `‖coreSum - rectSum‖ ≤ 2 * (j_hi + 1) * M_τ ^ 9 * BadPairs.card`
  have hcore_sub_rect : ‖coreSum - rectSum‖ ≤ 2 * ((j_hi + 1 : ℕ) : ℝ) * M_τ ^ 9 * (BadPairs.card : ℝ) := by
    have hcore_eq : coreSum = ∑ i₁ ∈ G, ∑ i₂ ∈ G, if isActive i₁ i₂ then
        ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
          if IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂) then
            seamTupleSum E₂ G_s B_s B_u j_lo j_hi (pairTerm i₁ i₂ p₁ p₂) else 0 else 0 := by
      dsimp only [coreSum]
      rw [hpart_Sp0]; refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
      have h2 : (∑ p₁ ∈ cell i₁, ∑ p₂ ∈ S_p0,
          if IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂) then swappedPair p₁ p₂ (corePred p₁ p₂) else 0) =
          ∑ i₂ ∈ G, ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
            if IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂) then swappedPair p₁ p₂ (corePred p₁ p₂) else 0 := by
        rw [Finset.sum_congr rfl fun p₁ _ => hpart_Sp0 _]; exact Finset.sum_comm
      rw [h2]; refine Finset.sum_congr rfl fun i₂ hi₂ => ?_
      by_cases hact : isActive i₁ i₂
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hact hn)]
        refine Finset.sum_congr rfl fun p₁ hp₁ => Finset.sum_congr rfl fun p₂ hp₂ => ?_
        by_cases hgood : IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂)
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hgood hn), ite_eq_left_iff.mpr (fun hn => absurd hgood hn)]
          have hσ := (hact_props i₁ hi₁ i₂ hi₂ hact p₁ hp₁ p₂ hp₂).2
          set g₀ := Nat.gcd (φ p₁).1.natAbs (φ p₂).1.natAbs
          set Δ := (z2Det p₁ p₂).natAbs
          set e₀ := (Δ / g₀).factorization 2
          have hp1_Sp : p₁ ∈ S_p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1
          have hp2_Sp : p₂ ∈ S_p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1
          have hp1_prim : Int.gcd p₁.1 p₁.2 = 1 := (Finset.mem_filter.mp hp1_Sp).2.1
          have hp2_prim : Int.gcd p₂.1 p₂.2 = 1 := (Finset.mem_filter.mp hp2_Sp).2.1
          have hz1_B := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1_Sp).2.2).1
          have ha1_odd : Odd (φ p₁).1.natAbs := (Finset.mem_filter.mp hz1_B).2.2
          have hg₀_odd : Odd g₀ := by
            rcases Nat.gcd_dvd_left (φ p₁).1.natAbs (φ p₂).1.natAbs with ⟨t, ht⟩
            rw [ht] at ha1_odd; exact (Nat.odd_mul.mp ha1_odd).1
          have hg₀_pos : 1 ≤ g₀ := hg₀_odd.pos
          have hg₀_le : g₀ ≤ G_s := hgood.2.2.2.1
          have h2e₀_le : 2 ^ e₀ ≤ E₂ := by
            have hna : (z2Det (φ p₁) (φ p₂)).natAbs / (p ^ 2 * g₀) = Δ / g₀ := by
              have h1 : (z2Det (φ p₁) (φ p₂)).natAbs = p ^ 2 * Δ := by
                have := congrArg Int.natAbs (hφ_det p₁ p₂); simpa [Int.natAbs_mul] using this
              rw [h1, Nat.mul_div_mul_left _ _ (by have := hp.pos; positivity)]
            simpa only [g₀, e₀, hna] using hgood.2.2.2.2.1
          have he₀_lt : e₀ < Nat.log 2 E₂ + 1 := Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) h2e₀_le)
          have he_iff_e0 : ∀ e : ℕ, (2 ^ e * g₀ ∣ Δ ∧ ¬ 2 ^ (e + 1) * g₀ ∣ Δ) ↔ e = e₀ := by
            intro e
            have hg₀_dvd_Δ : g₀ ∣ Δ := by
              have hg_det : (g₀ : ℤ) ∣ z2Det (φ p₁) (φ p₂) := by
                unfold z2Det
                exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)) _)
                  (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _)
              have hcop : Nat.Coprime (p ^ 2) g₀ :=
                (hp.coprime_iff_not_dvd.mpr fun hpg =>
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hp1_Sp).2.2).2.1
                    (Int.natCast_dvd.mpr (dvd_trans hpg (Nat.gcd_dvd_left _ _)))).pow_left 2
              have hna : g₀ ∣ p ^ 2 * Δ := by
                have h1 : (z2Det (φ p₁) (φ p₂)).natAbs = p ^ 2 * Δ := by
                  have := congrArg Int.natAbs (hφ_det p₁ p₂); simpa [Int.natAbs_mul] using this
                rw [← h1]; exact Int.natCast_dvd.mp hg_det
              exact hcop.symm.dvd_of_dvd_mul_left hna
            have hΔ_pos : 0 < Δ := by have := (hact_props i₁ hi₁ i₂ hi₂ hact p₁ hp₁ p₂ hp₂).1; omega
            have hq_ne0 : Δ / g₀ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hΔ_pos hg₀_dvd_Δ) hg₀_pos).ne'
            have hdvd_iff : ∀ k : ℕ, 2 ^ k * g₀ ∣ Δ ↔ k ≤ e₀ := fun k => by
              rw [show 2 ^ k * g₀ = g₀ * 2 ^ k by ring, ← Nat.mul_div_cancel' hg₀_dvd_Δ,
                Nat.mul_dvd_mul_iff_left hg₀_pos]
              exact Nat.prime_two.pow_dvd_iff_le_factorization hq_ne0
            rw [hdvd_iff e, hdvd_iff (e + 1)]; omega
          -- Evaluate `seamTupleSum (pairTerm i₁ i₂ p₁ p₂)` -> equals `swappedPair p₁ p₂ (corePred p₁ p₂)`!
          symm
          dsimp only [seamTupleSum, pairTerm]
          -- Collapse `g₁` Möbius sum inside each `(e, g)`
          have hg₁_eval : ∀ g ∈ (Finset.Icc 1 G_s).filter Odd,
              (∑ g₁ ∈ (Finset.Icc 1 G_s).filter Odd,
                if ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 ∧ ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1 then
                  (ArithmeticFunction.moebius g₁ : ℂ) else 0) = if g = g₀ then 1 else 0 := by
            intro g hg_m
            have hg_pos : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg_m).1).1
            by_cases hgdvd : g ∣ g₀
            · have hq_pos : 1 ≤ g₀ / g := Nat.div_pos (Nat.le_of_dvd hg₀_pos hgdvd) hg_pos
              have hq_le : g₀ / g ≤ G_s := (Nat.div_le_self g₀ g).trans hg₀_le
              have hq_odd : Odd (g₀ / g) := by
                have hm := Nat.mul_div_cancel' hgdvd; rw [← hm] at hg₀_odd; exact (Nat.odd_mul.mp hg₀_odd).2
              have hfilt : ((Finset.Icc 1 G_s).filter Odd).filter (fun g₁ =>
                  ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 ∧ ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1) = (g₀ / g).divisors := by
                ext g₁; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
                constructor
                · rintro ⟨_, h1, h2⟩
                  have hgg : g * g₁ ∣ g * (g₀ / g) := (Nat.mul_div_cancel' hgdvd).symm ▸
                    Nat.dvd_gcd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2)
                  exact ⟨(Nat.mul_dvd_mul_iff_left hg_pos).mp hgg, by omega⟩
                · rintro ⟨hd, _⟩
                  have hgg : g * g₁ ∣ g₀ := (Nat.mul_div_cancel' hgdvd) ▸ Nat.mul_dvd_mul_left g hd
                  exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd hq_pos, (Nat.le_of_dvd hq_pos hd).trans hq_le⟩,
                    by rcases hd with ⟨t, ht⟩; rw [ht] at hq_odd; exact (Nat.odd_mul.mp hq_odd).1⟩,
                    Int.natCast_dvd.mpr (dvd_trans hgg (Nat.gcd_dvd_left _ _)),
                    Int.natCast_dvd.mpr (dvd_trans hgg (Nat.gcd_dvd_right _ _))⟩
              rw [← Finset.sum_filter, hfilt]
              have hm1 : (∑ d ∈ (g₀ / g).divisors, (ArithmeticFunction.moebius d : ℂ)) = if g₀ / g = 1 then 1 else 0 := by
                have h := sum_moebius_coprime_seam hq_pos hq_pos
                rw [Finset.filter_true_of_mem (fun _ hd => Nat.dvd_of_mem_divisors hd)] at h
                simpa only [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] using h
              rw [hm1]
              have hiff : g₀ / g = 1 ↔ g = g₀ := ⟨fun h1 => by have := Nat.mul_div_cancel' hgdvd; rw [h1, mul_one] at this; exact this,
                fun h1 => by subst h1; exact Nat.div_self hg_pos⟩
              simp only [hiff]
            · rw [if_neg (show g ≠ g₀ from fun h => hgdvd (dvd_of_eq h))]
              refine Finset.sum_eq_zero fun g₁ _ => ite_eq_right_iff.mpr fun ⟨h1, h2⟩ =>
                False.elim (hgdvd (dvd_trans (dvd_mul_right g g₁) (Nat.dvd_gcd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2))))
          -- Collapse `g = g₀` for every `e`
          have hcoll_g : ∀ e ∈ Finset.range (Nat.log 2 E₂ + 1),
              (∑ g ∈ (Finset.Icc 1 G_s).filter Odd,
                ∑ g₁ ∈ (Finset.Icc 1 G_s).filter Odd, (ArithmeticFunction.moebius g₁ : ℂ) *
                ∑ ℓ ∈ g.divisors, (ArithmeticFunction.moebius ℓ : ℂ) *
                ∑ k ∈ (Finset.Icc 1 B_s).filter Odd, (ArithmeticFunction.moebius k : ℂ) *
                ∑ m' ∈ (Finset.Icc 1 B_s).filter Odd,
                ∑ r_sh ∈ (g * k * m').divisors.filter (fun r => Odd r ∧ Squarefree r),
                ∑ h ∈ (Finset.Icc 1 B_u).filter (fun h => Odd h ∧ Squarefree h ∧
                  Nat.Coprime h (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2)),
                ∑ b ∈ ({0, 1} : Finset ℕ), ((-1 : ℂ) ^ b) *
                ∑ j ∈ Finset.Icc j_lo j_hi,
                  if ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 ∧ h ∣ p₁.1.natAbs ∧
                     ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1 ∧ h ∣ p₂.1.natAbs ∧
                     ((2 ^ b * (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h) : ℕ) : ℤ) ∣ z2Det p₁ p₂ then
                    seamPairCoeff α v₁ v₂ p₁ p₂ e g (σ_cell i₁ i₂) *
                    (jacobiSym (((φ p₁).1 / (g : ℤ)) * ((φ p₂).1 / (g : ℤ))) (r_sh * h) : ℂ) *
                    ∑ r' ∈ ((oddSqfDyadicDiv (2 ^ j) T_r).filter (fun r : ℕ => Nat.Coprime g r)).filter
                        (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                      (if R_lo ≤ r_sh * h * r' ∧ r_sh * h * r' ≤ R_hi ∧
                          Nat.Coprime r' (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * h) then (1 : ℂ) else 0) *
                      (Real.exp (-(Real.log ((Δ : ℝ) / (((2 ^ e * g * m' ^ 2 * r_sh * h * D : ℕ) : ℝ) * (r' : ℝ)))) ^ 2) : ℂ) *
                      (jacobiSym (((φ p₁).1 / (g : ℤ)) * ((φ p₂).1 / (g : ℤ))) r' : ℂ)
                  else 0) =
              ∑ ℓ ∈ g₀.divisors, (ArithmeticFunction.moebius ℓ : ℂ) *
              ∑ k ∈ (Finset.Icc 1 B_s).filter Odd, (ArithmeticFunction.moebius k : ℂ) *
              ∑ m' ∈ (Finset.Icc 1 B_s).filter Odd,
              ∑ r_sh ∈ (g₀ * k * m').divisors.filter (fun r => Odd r ∧ Squarefree r),
              ∑ h ∈ (Finset.Icc 1 B_u).filter (fun h => Odd h ∧ Squarefree h ∧
                Nat.Coprime h (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2)),
              ∑ b ∈ ({0, 1} : Finset ℕ), ((-1 : ℂ) ^ b) *
              ∑ j ∈ Finset.Icc j_lo j_hi,
                if h ∣ p₁.1.natAbs ∧ h ∣ p₂.1.natAbs ∧
                   ((2 ^ b * (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h) : ℕ) : ℤ) ∣ z2Det p₁ p₂ then
                  seamPairCoeff α v₁ v₂ p₁ p₂ e g₀ (σ_cell i₁ i₂) *
                  (jacobiSym (((φ p₁).1 / (g₀ : ℤ)) * ((φ p₂).1 / (g₀ : ℤ))) (r_sh * h) : ℂ) *
                  ∑ r' ∈ ((oddSqfDyadicDiv (2 ^ j) T_r).filter (fun r : ℕ => Nat.Coprime g₀ r)).filter
                      (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                    (if R_lo ≤ r_sh * h * r' ∧ r_sh * h * r' ≤ R_hi ∧
                        Nat.Coprime r' (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * h) then (1 : ℂ) else 0) *
                    (Real.exp (-(Real.log ((Δ : ℝ) / (((2 ^ e * g₀ * m' ^ 2 * r_sh * h * D : ℕ) : ℝ) * (r' : ℝ)))) ^ 2) : ℂ) *
                    (jacobiSym (((φ p₁).1 / (g₀ : ℤ)) * ((φ p₂).1 / (g₀ : ℤ))) r' : ℂ)
                else 0 := by
            intro e _
            have hper_g : ∀ g ∈ (Finset.Icc 1 G_s).filter Odd,
                (∑ g₁ ∈ (Finset.Icc 1 G_s).filter Odd, (ArithmeticFunction.moebius g₁ : ℂ) *
                  ∑ ℓ ∈ g.divisors, (ArithmeticFunction.moebius ℓ : ℂ) *
                  ∑ k ∈ (Finset.Icc 1 B_s).filter Odd, (ArithmeticFunction.moebius k : ℂ) *
                  ∑ m' ∈ (Finset.Icc 1 B_s).filter Odd,
                  ∑ r_sh ∈ (g * k * m').divisors.filter (fun r => Odd r ∧ Squarefree r),
                  ∑ h ∈ (Finset.Icc 1 B_u).filter (fun h => Odd h ∧ Squarefree h ∧
                    Nat.Coprime h (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2)),
                  ∑ b ∈ ({0, 1} : Finset ℕ), ((-1 : ℂ) ^ b) *
                  ∑ j ∈ Finset.Icc j_lo j_hi,
                    if ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 ∧ h ∣ p₁.1.natAbs ∧
                       ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1 ∧ h ∣ p₂.1.natAbs ∧
                       ((2 ^ b * (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h) : ℕ) : ℤ) ∣ z2Det p₁ p₂ then
                      seamPairCoeff α v₁ v₂ p₁ p₂ e g (σ_cell i₁ i₂) *
                      (jacobiSym (((φ p₁).1 / (g : ℤ)) * ((φ p₂).1 / (g : ℤ))) (r_sh * h) : ℂ) *
                      ∑ r' ∈ ((oddSqfDyadicDiv (2 ^ j) T_r).filter (fun r : ℕ => Nat.Coprime g r)).filter
                          (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                        (if R_lo ≤ r_sh * h * r' ∧ r_sh * h * r' ≤ R_hi ∧
                            Nat.Coprime r' (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * h) then (1 : ℂ) else 0) *
                        (Real.exp (-(Real.log ((Δ : ℝ) / (((2 ^ e * g * m' ^ 2 * r_sh * h * D : ℕ) : ℝ) * (r' : ℝ)))) ^ 2) : ℂ) *
                        (jacobiSym (((φ p₁).1 / (g : ℤ)) * ((φ p₂).1 / (g : ℤ))) r' : ℂ)
                    else 0) =
                (if g = g₀ then (1 : ℂ) else 0) *
                ∑ ℓ ∈ g.divisors, (ArithmeticFunction.moebius ℓ : ℂ) *
                ∑ k ∈ (Finset.Icc 1 B_s).filter Odd, (ArithmeticFunction.moebius k : ℂ) *
                ∑ m' ∈ (Finset.Icc 1 B_s).filter Odd,
                ∑ r_sh ∈ (g * k * m').divisors.filter (fun r => Odd r ∧ Squarefree r),
                ∑ h ∈ (Finset.Icc 1 B_u).filter (fun h => Odd h ∧ Squarefree h ∧
                  Nat.Coprime h (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2)),
                ∑ b ∈ ({0, 1} : Finset ℕ), ((-1 : ℂ) ^ b) *
                ∑ j ∈ Finset.Icc j_lo j_hi,
                  if h ∣ p₁.1.natAbs ∧ h ∣ p₂.1.natAbs ∧
                     ((2 ^ b * (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h) : ℕ) : ℤ) ∣ z2Det p₁ p₂ then
                    seamPairCoeff α v₁ v₂ p₁ p₂ e g (σ_cell i₁ i₂) *
                    (jacobiSym (((φ p₁).1 / (g : ℤ)) * ((φ p₂).1 / (g : ℤ))) (r_sh * h) : ℂ) *
                    ∑ r' ∈ ((oddSqfDyadicDiv (2 ^ j) T_r).filter (fun r : ℕ => Nat.Coprime g r)).filter
                        (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                      (if R_lo ≤ r_sh * h * r' ∧ r_sh * h * r' ≤ R_hi ∧
                          Nat.Coprime r' (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * h) then (1 : ℂ) else 0) *
                      (Real.exp (-(Real.log ((Δ : ℝ) / (((2 ^ e * g * m' ^ 2 * r_sh * h * D : ℕ) : ℝ) * (r' : ℝ)))) ^ 2) : ℂ) *
                      (jacobiSym (((φ p₁).1 / (g : ℤ)) * ((φ p₂).1 / (g : ℤ))) r' : ℂ)
                  else 0 := by
              intro g hg_m; rw [← hg₁_eval g hg_m, Finset.sum_mul]
              refine Finset.sum_congr rfl fun g₁ _ => ?_
              by_cases hgg : ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 ∧ ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1
              · simp only [hgg.1, hgg.2, true_and, ↓reduceIte]
              · rcases not_and_or.mp hgg with hneg | hneg <;>
                  simp only [hneg, false_and, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero, zero_mul]
            rw [Finset.sum_congr rfl hper_g, Finset.sum_eq_single g₀]
            · simp only [↓reduceIte, one_mul]
            · intro g _ hne; rw [if_neg hne, zero_mul]
            · intro habs; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg₀_pos, hg₀_le⟩, hg₀_odd⟩) habs
          rw [Finset.sum_congr rfl hcoll_g]
          -- Collapse `b` and `e` -> `e = e₀`, then apply `seam_pair_r_sf_reindex`
          have hcoll_e : ∀ e ∈ Finset.range (Nat.log 2 E₂ + 1),
              (∑ ℓ ∈ g₀.divisors, (ArithmeticFunction.moebius ℓ : ℂ) *
                ∑ k ∈ (Finset.Icc 1 B_s).filter Odd, (ArithmeticFunction.moebius k : ℂ) *
                ∑ m' ∈ (Finset.Icc 1 B_s).filter Odd,
                ∑ r_sh ∈ (g₀ * k * m').divisors.filter (fun r => Odd r ∧ Squarefree r),
                ∑ h ∈ (Finset.Icc 1 B_u).filter (fun h => Odd h ∧ Squarefree h ∧
                  Nat.Coprime h (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2)),
                ∑ b ∈ ({0, 1} : Finset ℕ), ((-1 : ℂ) ^ b) *
                ∑ j ∈ Finset.Icc j_lo j_hi,
                  if h ∣ p₁.1.natAbs ∧ h ∣ p₂.1.natAbs ∧
                     ((2 ^ b * (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h) : ℕ) : ℤ) ∣ z2Det p₁ p₂ then
                    seamPairCoeff α v₁ v₂ p₁ p₂ e g₀ (σ_cell i₁ i₂) *
                    (jacobiSym (((φ p₁).1 / (g₀ : ℤ)) * ((φ p₂).1 / (g₀ : ℤ))) (r_sh * h) : ℂ) *
                    ∑ r' ∈ ((oddSqfDyadicDiv (2 ^ j) T_r).filter (fun r : ℕ => Nat.Coprime g₀ r)).filter
                        (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                      (if R_lo ≤ r_sh * h * r' ∧ r_sh * h * r' ≤ R_hi ∧
                          Nat.Coprime r' (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * h) then (1 : ℂ) else 0) *
                      (Real.exp (-(Real.log ((Δ : ℝ) / (((2 ^ e * g₀ * m' ^ 2 * r_sh * h * D : ℕ) : ℝ) * (r' : ℝ)))) ^ 2) : ℂ) *
                      (jacobiSym (((φ p₁).1 / (g₀ : ℤ)) * ((φ p₂).1 / (g₀ : ℤ))) r' : ℂ)
                  else 0) =
              if e = e₀ then swappedPair p₁ p₂ (corePred p₁ p₂) else 0 := by
            intro e _
            have hstep_b : ∀ ℓ ∈ g₀.divisors, ∀ k ∈ (Finset.Icc 1 B_s).filter Odd, ∀ m' ∈ (Finset.Icc 1 B_s).filter Odd,
                ∀ r_sh ∈ (g₀ * k * m').divisors.filter (fun r => Odd r ∧ Squarefree r),
                ∀ h ∈ (Finset.Icc 1 B_u).filter (fun h => Odd h ∧ Squarefree h ∧
                  Nat.Coprime h (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2)),
                (∑ b ∈ ({0, 1} : Finset ℕ), ((-1 : ℂ) ^ b) * ∑ j ∈ Finset.Icc j_lo j_hi,
                  if h ∣ p₁.1.natAbs ∧ h ∣ p₂.1.natAbs ∧
                     ((2 ^ b * (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h) : ℕ) : ℤ) ∣ z2Det p₁ p₂ then
                    seamPairCoeff α v₁ v₂ p₁ p₂ e g₀ (σ_cell i₁ i₂) *
                    (jacobiSym (((φ p₁).1 / (g₀ : ℤ)) * ((φ p₂).1 / (g₀ : ℤ))) (r_sh * h) : ℂ) *
                    ∑ r' ∈ ((oddSqfDyadicDiv (2 ^ j) T_r).filter (fun r : ℕ => Nat.Coprime g₀ r)).filter
                        (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                      (if R_lo ≤ r_sh * h * r' ∧ r_sh * h * r' ≤ R_hi ∧
                          Nat.Coprime r' (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * h) then (1 : ℂ) else 0) *
                      (Real.exp (-(Real.log ((Δ : ℝ) / (((2 ^ e * g₀ * m' ^ 2 * r_sh * h * D : ℕ) : ℝ) * (r' : ℝ)))) ^ 2) : ℂ) *
                      (jacobiSym (((φ p₁).1 / (g₀ : ℤ)) * ((φ p₂).1 / (g₀ : ℤ))) r' : ℂ)
                  else 0) =
                if e = e₀ ∧ h ∣ p₁.1.natAbs ∧ h ∣ p₂.1.natAbs ∧ 2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h ∣ Δ then
                  seamPairCoeff α v₁ v₂ p₁ p₂ e g₀ (σ_cell i₁ i₂) *
                  ∑ j ∈ Finset.Icc j_lo j_hi,
                    ∑ r' ∈ ((oddSqfDyadicDiv (2 ^ j) T_r).filter (fun r : ℕ => Nat.Coprime g₀ r)).filter
                        (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                      if R_lo ≤ r_sh * h * r' ∧ r_sh * h * r' ≤ R_hi ∧
                          Nat.Coprime r' (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * h) then
                        (Real.exp (-(Real.log ((Δ : ℝ) / ((2 ^ e * g₀ * m' ^ 2 * (r_sh * h * r') * D : ℕ) : ℝ))) ^ 2) : ℂ) *
                          (jacobiSym (((φ p₁).1 / (g₀ : ℤ)) * ((φ p₂).1 / (g₀ : ℤ))) (r_sh * h * r') : ℂ)
                      else 0
                else 0 := by
              intro ℓ hℓ k hk m' hm' r_sh hrsh h hh
              have hℓ_odd : Odd ℓ := by rcases Nat.dvd_of_mem_divisors hℓ with ⟨t, ht⟩; rw [ht] at hg₀_odd; exact (Nat.odd_mul.mp hg₀_odd).1
              have hpow2 := seam_pow2_lcm_eq_two_mul (e := e) (Δ := Δ) hg₀_odd hℓ_odd (Finset.mem_filter.mp hk).2
                (Finset.mem_filter.mp hm').2 (Finset.mem_filter.mp hrsh).2.1 (Finset.mem_filter.mp hh).2.1
              dsimp only at hpow2
              rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
              simp only [pow_zero, one_mul, pow_one, neg_one_mul]
              have hd0 : ((2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h : ℕ) : ℤ) ∣ z2Det p₁ p₂ ↔
                  2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h ∣ Δ := Int.natCast_dvd
              have hd1 : ((2 * (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h) : ℕ) : ℤ) ∣ z2Det p₁ p₂ ↔
                  2 * (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h) ∣ Δ := Int.natCast_dvd
              by_cases hh12 : h ∣ p₁.1.natAbs ∧ h ∣ p₂.1.natAbs
              · have hpull : ∀ b : ℕ,
                    (∑ j ∈ Finset.Icc j_lo j_hi,
                      if h ∣ p₁.1.natAbs ∧ h ∣ p₂.1.natAbs ∧
                         ((2 ^ b * (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h) : ℕ) : ℤ) ∣ z2Det p₁ p₂ then
                        seamPairCoeff α v₁ v₂ p₁ p₂ e g₀ (σ_cell i₁ i₂) *
                        (jacobiSym (((φ p₁).1 / (g₀ : ℤ)) * ((φ p₂).1 / (g₀ : ℤ))) (r_sh * h) : ℂ) *
                        ∑ r' ∈ ((oddSqfDyadicDiv (2 ^ j) T_r).filter (fun r : ℕ => Nat.Coprime g₀ r)).filter
                            (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                          (if R_lo ≤ r_sh * h * r' ∧ r_sh * h * r' ≤ R_hi ∧
                              Nat.Coprime r' (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * h) then (1 : ℂ) else 0) *
                          (Real.exp (-(Real.log ((Δ : ℝ) / (((2 ^ e * g₀ * m' ^ 2 * r_sh * h * D : ℕ) : ℝ) * (r' : ℝ)))) ^ 2) : ℂ) *
                          (jacobiSym (((φ p₁).1 / (g₀ : ℤ)) * ((φ p₂).1 / (g₀ : ℤ))) r' : ℂ)
                      else 0) =
                    if ((2 ^ b * (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h) : ℕ) : ℤ) ∣ z2Det p₁ p₂ then
                      seamPairCoeff α v₁ v₂ p₁ p₂ e g₀ (σ_cell i₁ i₂) *
                      ∑ j ∈ Finset.Icc j_lo j_hi,
                        ∑ r' ∈ ((oddSqfDyadicDiv (2 ^ j) T_r).filter (fun r : ℕ => Nat.Coprime g₀ r)).filter
                            (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                          if R_lo ≤ r_sh * h * r' ∧ r_sh * h * r' ≤ R_hi ∧
                              Nat.Coprime r' (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * h) then
                            (Real.exp (-(Real.log ((Δ : ℝ) / ((2 ^ e * g₀ * m' ^ 2 * (r_sh * h * r') * D : ℕ) : ℝ))) ^ 2) : ℂ) *
                              (jacobiSym (((φ p₁).1 / (g₀ : ℤ)) * ((φ p₂).1 / (g₀ : ℤ))) (r_sh * h * r') : ℂ)
                          else 0
                    else 0 := by
                  intro b
                  by_cases hQb : ((2 ^ b * (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h) : ℕ) : ℤ) ∣ z2Det p₁ p₂
                  · rw [ite_eq_left_iff.mpr (fun hn => absurd hQb hn), Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hh12.1, hh12.2, hQb⟩ hn), mul_assoc, Finset.mul_sum]
                    congr 1; refine Finset.sum_congr rfl fun r' hr' => ?_
                    have hcd : (((2 ^ e * g₀ * m' ^ 2 * r_sh * h * D : ℕ) : ℝ) * (r' : ℝ)) =
                        ((2 ^ e * g₀ * m' ^ 2 * (r_sh * h * r') * D : ℕ) : ℝ) := by push_cast; ring
                    have hrs : r_sh * h ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Finset.mem_filter.mp hrsh).2.1.pos
                      (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1)
                    have hrpos : r' ≠ 0 := Nat.ne_of_gt (mem_oddSqf_iff.mp
                      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr').1).1).1).1
                    rw [hcd, jacobiSym.mul_right' _ hrs hrpos, Int.cast_mul]; split_ifs <;> ring
                  · rw [ite_eq_right_iff.mpr (fun h => absurd h hQb)]
                    exact Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr (fun hc => absurd hc.2.2 hQb)
                have h0 := hpull 0; simp only [pow_zero, one_mul, hd0] at h0
                have h1 := hpull 1; simp only [pow_one, hd1] at h1
                simp only [hd0, hd1]
                rw [h0, h1]
                by_cases hQ : 2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h ∣ Δ
                · by_cases h2Q : 2 * (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h) ∣ Δ
                  · have hne : e ≠ e₀ := fun heq => (hpow2.mp ⟨hQ, ((he_iff_e0 e).mpr heq).2⟩).2 h2Q
                    simp [hQ, h2Q, hne]
                  · have heq : e = e₀ := (he_iff_e0 e).mp ⟨dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) hQ, (hpow2.mpr ⟨hQ, h2Q⟩).2⟩
                    simp only [hQ, h2Q, hh12.1, hh12.2, true_and, and_true, ↓reduceIte, neg_zero, add_zero, if_pos heq]
                · have h2Q : ¬ 2 * (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h) ∣ Δ :=
                    fun hd => hQ (dvd_trans (dvd_mul_left _ _) hd)
                  simp [hQ, h2Q]
              · have hz : ∀ b : ℕ, (∑ j ∈ Finset.Icc j_lo j_hi,
                    if h ∣ p₁.1.natAbs ∧ h ∣ p₂.1.natAbs ∧
                       ((2 ^ b * (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h) : ℕ) : ℤ) ∣ z2Det p₁ p₂ then
                      seamPairCoeff α v₁ v₂ p₁ p₂ e g₀ (σ_cell i₁ i₂) *
                      (jacobiSym (((φ p₁).1 / (g₀ : ℤ)) * ((φ p₂).1 / (g₀ : ℤ))) (r_sh * h) : ℂ) *
                      ∑ r' ∈ ((oddSqfDyadicDiv (2 ^ j) T_r).filter (fun r : ℕ => Nat.Coprime g₀ r)).filter
                          (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                        (if R_lo ≤ r_sh * h * r' ∧ r_sh * h * r' ≤ R_hi ∧
                            Nat.Coprime r' (2 ^ e * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * h) then (1 : ℂ) else 0) *
                        (Real.exp (-(Real.log ((Δ : ℝ) / (((2 ^ e * g₀ * m' ^ 2 * r_sh * h * D : ℕ) : ℝ) * (r' : ℝ)))) ^ 2) : ℂ) *
                        (jacobiSym (((φ p₁).1 / (g₀ : ℤ)) * ((φ p₂).1 / (g₀ : ℤ))) r' : ℂ)
                    else 0) = 0 :=
                  fun _ => Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr (fun hc => absurd ⟨hc.1, hc.2.1⟩ hh12)
                have hz0 := hz 0; simp only [pow_zero, one_mul] at hz0
                have hz1 := hz 1; simp only [pow_one] at hz1
                rw [hz0, hz1, neg_zero, add_zero, ite_eq_right_iff.mpr (fun hc => absurd ⟨hc.2.1, hc.2.2.1⟩ hh12)]
            by_cases heq : e = e₀
            · subst heq; rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
              dsimp only [swappedPair, corePred]; rw [hσ, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ℓ hℓ => ?_
              conv_rhs => rw [mul_left_comm]; rhs; rw [Finset.mul_sum]
              apply congrArg (fun z : ℂ => (ArithmeticFunction.moebius ℓ : ℂ) * z)
              refine Finset.sum_congr rfl fun k hk => ?_
              conv_rhs => rw [mul_left_comm]; rhs; rw [Finset.mul_sum]
              apply congrArg (fun z : ℂ => (ArithmeticFunction.moebius k : ℂ) * z)
              refine Finset.sum_congr rfl fun m' hm' => ?_
              have hk_m := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
              have hm'_m := Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1
              have hℓ_dvd : ℓ ∣ g₀ := Nat.dvd_of_mem_divisors hℓ
              have hQ0_pos : 1 ≤ 2 ^ e₀ * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 := by
                have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_dvd_of_pos hℓ_dvd hg₀_pos
                have hlcm_pos : 1 ≤ Nat.lcm ℓ (k ^ 2) :=
                  Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (pow_ne_zero _ (Nat.ne_of_gt hk_m.1)))
                exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) hg₀_pos) hlcm_pos)
                  (pow_pos hm'_m.1 _)
              have hj_lo' : ∀ r' : ℕ, R_lo ≤ (g₀ * k * m') * B_u * r' → j_lo ≤ Nat.log 2 r' := fun r' hr' =>
                hj_lo r' (hr'.trans (Nat.mul_le_mul_right r' (Nat.mul_le_mul_right B_u
                  (Nat.mul_le_mul (Nat.mul_le_mul hg₀_le hk_m.2) hm'_m.2))))
              have hbij := seam_pair_r_sf_reindex (L := L) (e := e₀) (Q₀ := 2 ^ e₀ * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2)
                (g := g₀) (ℓ := ℓ) (k := k) (m' := m') (B_u := B_u) (R_lo := R_lo) (R_hi := R_hi) (T_r := T_r)
                (p₁ := p₁) (p₂ := p₂) (Δ := Δ)
                (f := fun r_sf => (Real.exp (-(Real.log ((Δ : ℝ) / ((2 ^ e₀ * g₀ * m' ^ 2 * r_sf * D : ℕ) : ℝ))) ^ 2) : ℂ) *
                  (jacobiSym (((φ p₁).1 / (g₀ : ℤ)) * ((φ p₂).1 / (g₀ : ℤ))) r_sf : ℂ))
                rfl hQ0_pos hg₀_pos hk_m.1 hm'_m.1 hℓ_dvd hp1_prim hp2_prim rfl hRhi_le
                (fun r hr1 hr2 => (hτ_all r hr1 hr2).2) j_lo j_hi hj_lo' hj_hi
              dsimp only at hbij
              have hfilt_rsf :
                  (∑ r_sf ∈ (oddSqf (2 * L ^ 2)).filter (fun r_sf =>
                    (2 ^ e₀ * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sf) ∣ Δ ∧ ¬ (2 ^ (e₀ + 1) * g₀) ∣ Δ),
                    if R_lo ≤ r_sf ∧ r_sf ≤ R_hi ∧
                        Nat.gcd (r_sf / Nat.gcd r_sf (2 ^ e₀ * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2)) p₁.1.natAbs ≤ B_u then
                      (Real.exp (-(Real.log ((Δ : ℝ) / ((2 ^ e₀ * g₀ * m' ^ 2 * r_sf * D : ℕ) : ℝ))) ^ 2) : ℂ) *
                        (jacobiSym (((φ p₁).1 / (g₀ : ℤ)) * ((φ p₂).1 / (g₀ : ℤ))) r_sf : ℂ) else 0) =
                  ∑ r_sf ∈ (oddSqf (2 * L ^ 2)).filter (fun r_sf =>
                    (2 ^ e₀ * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sf) ∣ Δ ∧ R_lo ≤ r_sf ∧ r_sf ≤ R_hi ∧
                    Nat.gcd (r_sf / Nat.gcd r_sf (2 ^ e₀ * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2)) p₁.1.natAbs ≤ B_u),
                    (Real.exp (-(Real.log ((Δ : ℝ) / ((2 ^ e₀ * g₀ * m' ^ 2 * r_sf * D : ℕ) : ℝ))) ^ 2) : ℂ) *
                      (jacobiSym (((φ p₁).1 / (g₀ : ℤ)) * ((φ p₂).1 / (g₀ : ℤ))) r_sf : ℂ) := by
                rw [← Finset.sum_filter]; congr 1; ext r_sf; simp only [Finset.mem_filter]
                have hnot2e1 : ¬ 2 ^ (e₀ + 1) * g₀ ∣ Δ := ((he_iff_e0 e₀).mpr rfl).2
                tauto
              refine Eq.trans ?_ ((congrArg
                (fun w : ℂ => seamPairCoeff α v₁ v₂ p₁ p₂ e₀ g₀ (σ_cell i₁ i₂) * w)
                (hfilt_rsf.trans hbij)).symm.trans ?_)
              swap
              · apply congrArg (fun w : ℂ => seamPairCoeff α v₁ v₂ p₁ p₂ e₀ g₀ (σ_cell i₁ i₂) * w)
                refine Finset.sum_congr rfl fun r_sf _ => ?_
                have hdec {P : Prop} {d₁ d₂ : Decidable P} {x : ℂ} :
                    @ite ℂ P d₁ x 0 = @ite ℂ P d₂ x 0 := by rw [Subsingleton.elim d₁ d₂]
                exact hdec
              conv_rhs => rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r_sh hrsh => ?_
              conv_rhs => rw [Finset.mul_sum]
              have hfilt_h : (Finset.Icc 1 B_u).filter (fun h => Odd h ∧ Squarefree h ∧
                  Nat.Coprime h (2 ^ e₀ * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2) ∧ h ∣ p₁.1.natAbs ∧ h ∣ p₂.1.natAbs) =
                  ((Finset.Icc 1 B_u).filter (fun h => Odd h ∧ Squarefree h ∧
                    Nat.Coprime h (2 ^ e₀ * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2))).filter
                    (fun h => h ∣ p₁.1.natAbs ∧ h ∣ p₂.1.natAbs) := by ext h; simp only [Finset.mem_filter]; tauto
              conv_rhs => rw [hfilt_h, Finset.sum_filter]
              refine Finset.sum_congr rfl fun h hh => ?_
              rw [hstep_b ℓ hℓ k hk m' hm' r_sh hrsh h hh]
              by_cases hh12 : h ∣ p₁.1.natAbs ∧ h ∣ p₂.1.natAbs
              · by_cases hQ : 2 ^ e₀ * g₀ * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h ∣ Δ
                · simp [hh12.1, hh12.2, hQ, Finset.mul_sum]
                · simp [hh12.1, hh12.2, hQ]
              · rw [ite_eq_right_iff.mpr (fun hc => absurd ⟨hc.2.1, hc.2.2.1⟩ hh12),
                    ite_eq_right_iff.mpr (fun hc => absurd hc hh12)]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h heq)]
              exact Finset.sum_eq_zero fun ℓ hℓ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k hk =>
                mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m' hm' => Finset.sum_eq_zero fun r_sh hrsh =>
                Finset.sum_eq_zero fun h hh => by rw [hstep_b ℓ hℓ k hk m' hm' r_sh hrsh h hh]; simp [heq]))
          rw [Finset.sum_congr rfl hcoll_e, Finset.sum_eq_single e₀]
          · simp
          · intro e _ hne; simp [hne]
          · intro habs; exact absurd (Finset.mem_range.mpr he₀_lt) habs
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hgood), ite_eq_right_iff.mpr (fun h => absurd h hgood)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hact)]
        refine Finset.sum_eq_zero fun p₁ hp₁ => Finset.sum_eq_zero fun p₂ hp₂ => ite_eq_right_iff.mpr fun hgood => False.elim (hact ?_)
        have hΔ_ge : Δ_min ≤ (z2Det p₁ p₂).natAbs := by
          have h1 : (z2Det (φ p₁) (φ p₂)).natAbs / p ^ 2 = (z2Det p₁ p₂).natAbs := by
            have h2 : (z2Det (φ p₁) (φ p₂)).natAbs = p ^ 2 * (z2Det p₁ p₂).natAbs := by
              have := congrArg Int.natAbs (hφ_det p₁ p₂); simpa [Int.natAbs_mul] using this
            rw [h2, Nat.mul_div_cancel_left _ (by have := hp.pos; positivity)]
          rw [← h1]; exact hgood.2.2.1
        exact ⟨p₁, hp₁, p₂, hp₂, hΔ_ge⟩
    -- Subtract `coreSum - rectSum` and bound active non-good pairs via `seamTupleSumReal_dvd_le`!
    rw [hcore_eq, hrect_comm, ← Finset.sum_sub_distrib]
    have hdiff : (∑ i₁ ∈ G, ((∑ i₂ ∈ G, if isActive i₁ i₂ then ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
          if IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂) then
            seamTupleSum E₂ G_s B_s B_u j_lo j_hi (pairTerm i₁ i₂ p₁ p₂) else 0 else 0) -
        (∑ i₂ ∈ G, if isActive i₁ i₂ then ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
          seamTupleSum E₂ G_s B_s B_u j_lo j_hi (pairTerm i₁ i₂ p₁ p₂) else 0))) =
      ∑ i₁ ∈ G, ∑ i₂ ∈ G, if isActive i₁ i₂ then ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
        if ¬ IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂) then
          -seamTupleSum E₂ G_s B_s B_u j_lo j_hi (pairTerm i₁ i₂ p₁ p₂) else 0 else 0 := by
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i₂ _ => ?_
      split_ifs
      · rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p₂ _ => by split_ifs <;> ring
      · simp
    rw [hdiff]
    have hpair_norm : ∀ i₁ ∈ G, ∀ i₂ ∈ G, isActive i₁ i₂ → ∀ p₁ ∈ cell i₁, ∀ p₂ ∈ cell i₂,
        ‖seamTupleSum E₂ G_s B_s B_u j_lo j_hi (pairTerm i₁ i₂ p₁ p₂)‖ ≤ 2 * ((j_hi + 1 : ℕ) : ℝ) * M_τ ^ 9 := by
      intro i₁ hi₁ i₂ hi₂ hact p₁ hp₁ p₂ hp₂
      set Δ := (z2Det p₁ p₂).natAbs
      have hΔ_pos : 1 ≤ Δ := by have := (hact_props i₁ hi₁ i₂ hi₂ hact p₁ hp₁ p₂ hp₂).1; omega
      have hp1_Sp : p₁ ∈ S_p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1
      have hp2_Sp : p₂ ∈ S_p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1
      have hΔ_le : Δ ≤ 2 * L ^ 2 := by
        have h1 : p ^ 2 * Δ ≤ 2 * L ^ 2 := by
          have := congrArg Int.natAbs (hφ_det p₁ p₂)
          have hna : p ^ 2 * Δ = (z2Det (φ p₁) (φ p₂)).natAbs := by simpa [Int.natAbs_mul] using this.symm
          rw [hna]; exact z2Det_natAbs_le_of_mem_boxPrimOdd
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp1_Sp).2.2).1
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp2_Sp).2.2).1
        have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos; nlinarith
      have hτΔ : (Δ.divisors.card : ℝ) ≤ M_τ := (hτ_all Δ hΔ_pos hΔ_le).1
      have hgg1_Δ : ∀ g g₁ : ℕ, ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 → ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1 → g * g₁ ∣ Δ := fun g g₁ h1 h2 => by
        have hnp1 : ¬ (p : ℤ) ∣ (φ p₁).1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1_Sp).2.2).2.1
        have hcop : Nat.Coprime (p ^ 2) (g * g₁) :=
          (hp.coprime_iff_not_dvd.mpr fun hpg => hnp1 (dvd_trans (Int.natCast_dvd_natCast.mpr hpg) h1)).pow_left 2
        have hd_det : ((g * g₁ : ℕ) : ℤ) ∣ z2Det (φ p₁) (φ p₂) := by
          unfold z2Det; exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
        have hna : g * g₁ ∣ p ^ 2 * Δ := by
          have h1' : (z2Det (φ p₁) (φ p₂)).natAbs = p ^ 2 * Δ := by
            have := congrArg Int.natAbs (hφ_det p₁ p₂); simpa [Int.natAbs_mul] using this
          rw [← h1']; exact Int.natCast_dvd.mp hd_det
        exact hcop.symm.dvd_of_dvd_mul_left hna
      refine (norm_seamTupleSum_le _).trans ?_
      refine (seamTupleSumReal_le_of_le (F₂ := fun e g g₁ ℓ k m' r_sh h _ _ =>
        if 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h ∣ Δ ∧ g * g₁ ∣ Δ then M_τ else 0) ?_).trans ?_
      · intro e _ g _ g₁ _ ℓ _ k _ m' _ r_sh _ h _ b _ j _
        dsimp only [pairTerm]
        split
        rename_i hcond
        · have hd : 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h ∣ Δ ∧ g * g₁ ∣ Δ :=
            ⟨dvd_trans (dvd_mul_left _ _) (Int.natCast_dvd.mp hcond.2.2.2.2), hgg1_Δ g g₁ hcond.1 hcond.2.2.1⟩
          rw [ite_eq_left_iff.mpr (fun hn => absurd hd hn), norm_mul, norm_mul]
          refine le_trans (b := 1 * 1 * M_τ) (mul_le_mul (mul_le_mul (norm_seamPairCoeff_le_one hα _ _ _ _ _ _ _)
                (norm_jacobiSym_complex_le_one _ _) (norm_nonneg _) (by norm_num)) ?_ (norm_nonneg _) (by norm_num)) (by simp)
          · refine (norm_sum_le _ _).trans ?_
            calc _ ≤ ∑ _r' ∈ _, (1 : ℝ) := Finset.sum_le_sum fun r' _ => by
                  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
                  have h1 : ‖if R_lo ≤ r_sh * h * r' ∧ r_sh * h * r' ≤ R_hi ∧
                      Nat.Coprime r' (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * h) then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
                  calc _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))) (Real.exp_pos _).le (by norm_num))
                        (norm_jacobiSym_complex_le_one _ _) (norm_nonneg _) (by norm_num)
                    _ = 1 := by ring
              _ ≤ (Δ.divisors.card : ℝ) := by
                  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
                  apply Nat.cast_le.mpr
                  apply Finset.card_le_card
                  intro r' hr'
                  exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (Finset.mem_filter.mp hr').2.1, by omega⟩
              _ ≤ M_τ := hτΔ
        · rw [norm_zero]; split_ifs <;> positivity
      · refine (seamTupleSumReal_dvd_le hΔ_pos (by linarith)).trans ?_
        calc _ ≤ 2 * ((j_hi + 1 : ℕ) : ℝ) * M_τ ^ 8 * M_τ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hτΔ 8) (by positivity)) (by linarith)
          _ = 2 * ((j_hi + 1 : ℕ) : ℝ) * M_τ ^ 9 := by ring
    refine (norm_sum_le _ _).trans ?_
    have hsum_le : (∑ i₁ ∈ G, ‖∑ i₂ ∈ G, if isActive i₁ i₂ then ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
          if ¬ IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂) then
            -seamTupleSum E₂ G_s B_s B_u j_lo j_hi (pairTerm i₁ i₂ p₁ p₂) else 0 else 0‖) ≤
        (2 * ((j_hi + 1 : ℕ) : ℝ) * M_τ ^ 9) * ∑ i₁ ∈ G, ∑ i₂ ∈ G, if isActive i₁ i₂ then
          ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂, if ¬ IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂) then (1 : ℝ) else 0 else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i₁ hi₁ => ?_
      rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i₂ hi₂ => ?_)
      split_ifs with hact
      · rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₁ hp₁ => ?_)
        rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₂ hp₂ => ?_)
        by_cases hg : IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂)
        · simp [hg]
        · simp only [if_pos hg, norm_neg, mul_one]; exact hpair_norm i₁ hi₁ i₂ hi₂ hact p₁ hp₁ p₂ hp₂
      · simp
    refine hsum_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hle_Sp0 : (∑ i₁ ∈ G, ∑ i₂ ∈ G, if isActive i₁ i₂ then ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
          if ¬ IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂) then (1 : ℝ) else 0 else 0) ≤
        ∑ i₁ ∈ G, ∑ i₂ ∈ G, ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
          if z2Det (φ p₁) (φ p₂) ≠ 0 ∧ ¬ IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂) then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun i₁ hi₁ => Finset.sum_le_sum fun i₂ hi₂ => ?_
      split_ifs with hact
      · refine Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ => ?_
        have hne : z2Det (φ p₁) (φ p₂) ≠ 0 := by
          have h1 := (hact_props i₁ hi₁ i₂ hi₂ hact p₁ hp₁ p₂ hp₂).1
          rw [hφ_det]; intro h0; have : z2Det p₁ p₂ = 0 := (mul_eq_zero.mp h0).resolve_left (by have := hp.pos; positivity)
          rw [this] at h1; simp at h1; omega
        by_cases hng : ¬ IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂) <;> simp [hne, hng]
      · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hre_Sp0 : (∑ i₁ ∈ G, ∑ i₂ ∈ G, ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
          if z2Det (φ p₁) (φ p₂) ≠ 0 ∧ ¬ IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂) then (1 : ℝ) else 0) =
        (((S_p0 ×ˢ S_p0).filter (fun z => z2Det (φ z.1) (φ z.2) ≠ 0 ∧ ¬ IsGoodSeamPair p E₂ G_s B_s Δ_min (φ z.1) (φ z.2))).card : ℝ) := by
      have h1 : (∑ i₁ ∈ G, ∑ i₂ ∈ G, ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
          if z2Det (φ p₁) (φ p₂) ≠ 0 ∧ ¬ IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂) then (1 : ℝ) else 0) =
          ∑ p₁ ∈ S_p0, ∑ p₂ ∈ S_p0,
            if z2Det (φ p₁) (φ p₂) ≠ 0 ∧ ¬ IsGoodSeamPair p E₂ G_s B_s Δ_min (φ p₁) (φ p₂) then (1 : ℝ) else 0 := by
        rw [hpart_Sp0]; refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₁ _ => (hpart_Sp0 _).symm
      rw [h1, ← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hinj_bad : ((S_p0 ×ˢ S_p0).filter (fun z => z2Det (φ z.1) (φ z.2) ≠ 0 ∧
        ¬ IsGoodSeamPair p E₂ G_s B_s Δ_min (φ z.1) (φ z.2))).card ≤ BadPairs.card := by
      refine Finset.card_le_card_of_injOn (fun z => (φ z.1, φ z.2)) ?_ ?_
      · intro z hz; rcases Finset.mem_filter.mp hz with ⟨hzp, hne, hng⟩; rcases Finset.mem_product.mp hzp with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2, (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2⟩, hne, hng⟩
      · intro a _ b _ heq; exact Prod.ext (hφ_inj (congrArg Prod.fst heq)) (hφ_inj (congrArg Prod.snd heq))
    exact hle_Sp0.trans (hre_Sp0.le.trans (by exact_mod_cast hinj_bad))
  -- Step 3: Bound `‖rectSum‖` via `norm_seamTupleSum_le` + `seam_fixed_tuple_square_box_bound`!
  have hrect_bd : ‖rectSum‖ ≤
      (2 * ((Nat.log 2 E₂ + 1 : ℕ) : ℝ) * ((j_hi + 1 : ℕ) : ℝ) *
        (G_s : ℝ) ^ 2 * (B_s : ℝ) ^ 2 * (B_u : ℝ) * M_τ ^ 2) *
        ((2 * T_f) * B_tot_max * (K_box : ℝ) ^ 2 * (S_z.card : ℝ)) +
      (4 * Real.exp (-(T_f ^ 2) / 4) + 8 * T_f ^ 2 * (M' : ℝ) * (s_b : ℝ) / ((Δ_min / 2 : ℕ) : ℝ)) *
        (2 * ((j_hi + 1 : ℕ) : ℝ) * M_τ ^ 9 * (S_z.card : ℝ) ^ 2) := by
    set C_qls : ℝ := (2 * T_f) * B_tot_max * (K_box : ℝ) ^ 2 * (S_z.card : ℝ)
    set C_err : ℝ := 4 * Real.exp (-(T_f ^ 2) / 4) + 8 * T_f ^ 2 * (M' : ℝ) * (s_b : ℝ) / ((Δ_min / 2 : ℕ) : ℝ)
    refine (norm_seamTupleSum_le _).trans ?_
    have hper_t : ∀ e ∈ Finset.range (Nat.log 2 E₂ + 1), ∀ g ∈ (Finset.Icc 1 G_s).filter Odd,
        ∀ g₁ ∈ (Finset.Icc 1 G_s).filter Odd, ∀ ℓ ∈ g.divisors,
        ∀ k ∈ (Finset.Icc 1 B_s).filter Odd, ∀ m' ∈ (Finset.Icc 1 B_s).filter Odd,
        ∀ r_sh ∈ (g * k * m').divisors.filter (fun r => Odd r ∧ Squarefree r),
        ∀ h ∈ (Finset.Icc 1 B_u).filter (fun h => Odd h ∧ Squarefree h ∧
          Nat.Coprime h (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2)),
        ∀ b ∈ ({0, 1} : Finset ℕ), ∀ j ∈ Finset.Icc j_lo j_hi,
        ‖∑ i₁ ∈ G, ∑ i₂ ∈ G, if isActive i₁ i₂ then ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
            pairTerm i₁ i₂ p₁ p₂ e g g₁ ℓ k m' r_sh h b j else 0‖ ≤
          C_qls + C_err * ∑ p₁ ∈ S_p0, ∑ p₂ ∈ S_p0,
            if ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 ∧ ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1 ∧
               ((2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h : ℕ) : ℤ) ∣ z2Det p₁ p₂ ∧ z2Det p₁ p₂ ≠ 0 then
              (((z2Det p₁ p₂).natAbs.divisors.card : ℕ) : ℝ) else 0 := by
      intro e _ g hg g₁ _ ℓ _ k _ m' hm' r_sh hrsh h hh b _ j hj
      have hm'1 : 1 ≤ m' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).1
      have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
      have hrsh1 : 1 ≤ r_sh := (Finset.mem_filter.mp hrsh).2.1.pos
      have hh1 : 1 ≤ h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1
      have hj_m := Finset.mem_Icc.mp hj
      have hR_pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have hR_ge : R_min ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj_m.1
      have hR_le : 2 ^ j ≤ R_hi := (Nat.pow_le_pow_right (by norm_num) hj_m.2).trans h2jhi_le
      have hBtot_le :
          (8 * (T_r : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * ((2 ^ j : ℕ) : ℝ)) ^ 2 +
              48 * ((2 ^ j : ℕ) : ℝ) * ((L_f : ℝ) + 12 * ((2 ^ j : ℕ) : ℝ))) +
            4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_r : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
              ((D₀ : ℝ) + 4 * C_hb * (((M' : ℝ) * (2 * ((2 ^ j : ℕ) : ℝ))) ^ ε) *
                (4 * (D₀ : ℝ) * (M' : ℝ) + ((Nat.log 2 M' + 1 : ℕ) : ℝ) * Real.sqrt (M' : ℝ) * (2 * ((2 ^ j : ℕ) : ℝ))))) ≤
          B_tot_max := by
        have hRj_Rhi : ((2 ^ j : ℕ) : ℝ) ≤ (R_hi : ℝ) := by exact_mod_cast hR_le
        have hRmin_Rj : (R_min : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hR_ge
        have hRmin_pos : (0 : ℝ) < (R_min : ℝ) := by dsimp only [R_min]; positivity
        dsimp only [B_tot_max]
        have hp1 : (2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * ((2 ^ j : ℕ) : ℝ)) ^ 2 ≤ (2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_hi : ℝ)) ^ 2 := by gcongr
        have hp2 : 48 * ((2 ^ j : ℕ) : ℝ) * ((L_f : ℝ) + 12 * ((2 ^ j : ℕ) : ℝ)) ≤ 48 * (R_hi : ℝ) * ((L_f : ℝ) + 12 * (R_hi : ℝ)) := by gcongr
        have hp3 : (T_r : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤ (T_r : ℝ) / (R_min : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hRmin_pos hRmin_Rj
        have hp4 : (((M' : ℝ) * (2 * ((2 ^ j : ℕ) : ℝ))) ^ ε) ≤ (((M' : ℝ) * (2 * (R_hi : ℝ))) ^ ε) :=
          Real.rpow_le_rpow (by positivity) (by gcongr) hε.le
        have hp5 : (D₀ : ℝ) + 4 * C_hb * (((M' : ℝ) * (2 * ((2 ^ j : ℕ) : ℝ))) ^ ε) *
              (4 * (D₀ : ℝ) * (M' : ℝ) + ((Nat.log 2 M' + 1 : ℕ) : ℝ) * Real.sqrt (M' : ℝ) * (2 * ((2 ^ j : ℕ) : ℝ))) ≤
            (D₀ : ℝ) + 4 * C_hb * (((M' : ℝ) * (2 * (R_hi : ℝ))) ^ ε) *
              (4 * (D₀ : ℝ) * (M' : ℝ) + ((Nat.log 2 M' + 1 : ℕ) : ℝ) * Real.sqrt (M' : ℝ) * (2 * (R_hi : ℝ))) := by gcongr
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left hp3 (by positivity)) hp5 (by positivity) (by positivity))
      have hbox_bd : ∀ i₁ ∈ G, ∀ i₂ ∈ G, isActive i₁ i₂ →
          ‖∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂, pairTerm i₁ i₂ p₁ p₂ e g g₁ ℓ k m' r_sh h b j‖ ≤
          (2 * T_f) * B_tot_max * Real.sqrt (((cell i₁).card : ℝ) * ((cell i₂).card : ℝ)) +
          C_err * ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
            if ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 ∧ ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1 ∧
               ((2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h : ℕ) : ℤ) ∣ z2Det p₁ p₂ ∧ z2Det p₁ p₂ ≠ 0 then
              (((z2Det p₁ p₂).natAbs.divisors.card : ℕ) : ℝ) else 0 := by
        intro i₁ hi₁ i₂ hi₂ hact
        set B₁ := (cell i₁).filter (fun p => ((g * g₁ : ℕ) : ℤ) ∣ (φ p).1 ∧ h ∣ p.1.natAbs)
        set B₂ := (cell i₂).filter (fun p => ((g * g₁ : ℕ) : ℤ) ∣ (φ p).1 ∧ h ∣ p.1.natAbs)
        have hB1_sub : B₁ ⊆ cell i₁ := Finset.filter_subset _ _
        have hB2_sub : B₂ ⊆ cell i₂ := Finset.filter_subset _ _
        let β₁ : ℤ × ℤ → ℂ := fun p =>
          let z := φ p; let z' : GaussianInt := ⟨z.1 / (g : ℤ), z.2⟩
          let c₀ : ℤ := if z'.re.natAbs % 4 = 3 then -1 else 1
          let f₁ : ℤ := jacobiSym (σ_cell i₁ i₂) z'.re.natAbs * jacobiSym (-1) z'.re.natAbs *
            jacobiSym ((2 ^ e : ℕ) : ℤ) z'.re.natAbs * gSpin z' * jacobiSym z'.re (r_sh * h)
          α z * (c₀ : ℂ) * (f₁ : ℂ)
        let β₂ : ℤ × ℤ → ℂ := fun p =>
          let z := φ p; let z' : GaussianInt := ⟨z.1 / (g : ℤ), z.2⟩
          let f₂ : ℤ := jacobiSym (σ_cell i₁ i₂) z'.re.natAbs *
            jacobiSym ((2 ^ e : ℕ) : ℤ) z'.re.natAbs * gSpin z' * jacobiSym z'.re (r_sh * h)
          starRingEnd ℂ (α z) * (f₂ : ℂ)
        have hrew : (∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂, pairTerm i₁ i₂ p₁ p₂ e g g₁ ℓ k m' r_sh h b j) =
            ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
              if ((2 ^ b * (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h) : ℕ) : ℤ) ∣ z2Det p₁ p₂ then
                β₁ p₁ * β₂ p₂ *
                ∑ r' ∈ ((oddSqfDyadicDiv (2 ^ j) T_r).filter (fun r : ℕ => Nat.Coprime g r)).filter
                    (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                  (if R_lo ≤ r_sh * h * r' ∧ r_sh * h * r' ≤ R_hi ∧
                      Nat.Coprime r' (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * h) then (1 : ℂ) else 0) *
                  (Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (((2 ^ e * g * m' ^ 2 * r_sh * h * D : ℕ) : ℝ) * (r' : ℝ)))) ^ 2) : ℂ) *
                  (jacobiSym (((φ p₁).1 / (g : ℤ)) * ((φ p₂).1 / (g : ℤ))) r' : ℂ)
              else 0 := by
          dsimp only [B₁, B₂, pairTerm]; conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          by_cases h1 : ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 ∧ h ∣ p₁.1.natAbs
          · conv_rhs => rw [if_pos h1, Finset.sum_filter]
            refine Finset.sum_congr rfl fun p₂ _ => ?_
            by_cases h2 : ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1 ∧ h ∣ p₂.1.natAbs
            · rw [ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
              by_cases hQ : ((2 ^ b * (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h) : ℕ) : ℤ) ∣ z2Det p₁ p₂
              · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨h1.1, h1.2, h2.1, h2.2, hQ⟩ hn),
                    ite_eq_left_iff.mpr (fun hn => absurd hQ hn)]
                dsimp only [seamPairCoeff, β₁, β₂]; rw [jacobiSym.mul_left]; simp only [Int.cast_mul]; ring
              · rw [ite_eq_right_iff.mpr (fun hc => absurd hc.2.2.2.2 hQ), ite_eq_right_iff.mpr (fun hc => absurd hc hQ)]
            · rw [ite_eq_right_iff.mpr (fun hc => absurd ⟨hc.2.2.1, hc.2.2.2.1⟩ h2), ite_eq_right_iff.mpr (fun hc => absurd hc h2)]
          · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h1)]
            exact Finset.sum_eq_zero fun p₂ _ => ite_eq_right_iff.mpr (fun hc => absurd ⟨hc.1, hc.2.1⟩ h1)
        rw [hrew]
        have hm1 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 := fun a b ha ha1 hb hb1 => by nlinarith
        have hsp : ∀ z : GaussianInt, ‖(gSpin z : ℂ)‖ ≤ 1 := fun z => by unfold gSpin; exact norm_jacobiSym_complex_le_one _ _
        have hβ1 : ∀ p, ‖β₁ p‖ ≤ 1 := fun p => by
          dsimp only [β₁]; rw [norm_mul, norm_mul]
          have hc0 : ‖((if ((φ p).1 / (g : ℤ)).natAbs % 4 = 3 then (-1 : ℤ) else 1 : ℤ) : ℂ)‖ ≤ 1 := by split_ifs <;> simp
          have hf1 : ‖((jacobiSym (σ_cell i₁ i₂) ((φ p).1 / (g : ℤ)).natAbs * jacobiSym (-1) ((φ p).1 / (g : ℤ)).natAbs *
              jacobiSym ((2 ^ e : ℕ) : ℤ) ((φ p).1 / (g : ℤ)).natAbs * gSpin ⟨(φ p).1 / (g : ℤ), (φ p).2⟩ *
              jacobiSym ((φ p).1 / (g : ℤ)) (r_sh * h) : ℤ) : ℂ)‖ ≤ 1 := by
            simp only [Int.cast_mul, norm_mul]
            exact hm1 _ _ (by positivity) (hm1 _ _ (by positivity) (hm1 _ _ (by positivity) (hm1 _ _ (norm_nonneg _)
              (norm_jacobiSym_complex_le_one _ _) (norm_nonneg _) (norm_jacobiSym_complex_le_one _ _))
              (norm_nonneg _) (norm_jacobiSym_complex_le_one _ _)) (norm_nonneg _) (hsp _))
              (norm_nonneg _) (norm_jacobiSym_complex_le_one _ _)
          exact hm1 _ _ (by positivity) (hm1 _ _ (norm_nonneg _) (hα _) (norm_nonneg _) hc0) (norm_nonneg _) hf1
        have hβ2 : ∀ p, ‖β₂ p‖ ≤ 1 := fun p => by
          dsimp only [β₂]; rw [norm_mul, starRingEnd_apply, norm_star]
          have hf2 : ‖((jacobiSym (σ_cell i₁ i₂) ((φ p).1 / (g : ℤ)).natAbs *
              jacobiSym ((2 ^ e : ℕ) : ℤ) ((φ p).1 / (g : ℤ)).natAbs * gSpin ⟨(φ p).1 / (g : ℤ), (φ p).2⟩ *
              jacobiSym ((φ p).1 / (g : ℤ)) (r_sh * h) : ℤ) : ℂ)‖ ≤ 1 := by
            simp only [Int.cast_mul, norm_mul]
            exact hm1 _ _ (by positivity) (hm1 _ _ (by positivity) (hm1 _ _ (norm_nonneg _)
              (norm_jacobiSym_complex_le_one _ _) (norm_nonneg _) (norm_jacobiSym_complex_le_one _ _))
              (norm_nonneg _) (hsp _)) (norm_nonneg _) (norm_jacobiSym_complex_le_one _ _)
          exact hm1 _ _ (norm_nonneg _) (hα _) (norm_nonneg _) hf2
        have hsq := seam_fixed_tuple_square_box_bound (T_τ := T_r)
          (Q_det := 2 ^ b * (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h))
          hC hε hPrimal hM'_pos hR_pos hD₀ (hD₀_le.trans (Nat.mul_le_mul_left 2 hR_ge)) hg1 (by omega : 1 ≤ Δ_min / 2) v₁ v₂
          (fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hB1_sub hu)).1).1).1)
          (fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hB2_sub hu)).1).1).1)
          (fun u v hu hv => seamGridIdx_diam_le hsb_pos
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hB1_sub hu)).1).1).1
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hB1_sub hv)).1).1).1
            ((Finset.mem_filter.mp (hB1_sub hu)).2.trans (Finset.mem_filter.mp (hB1_sub hv)).2.symm))
          (fun u v hu hv => seamGridIdx_diam_le hsb_pos
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hB2_sub hu)).1).1).1
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hB2_sub hv)).1).1).1
            ((Finset.mem_filter.mp (hB2_sub hu)).2.trans (Finset.mem_filter.mp (hB2_sub hv)).2.symm))
          (fun u hu => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hB1_sub hu)).1).1).2.1,
            dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right g g₁)) (Finset.mem_filter.mp hu).2.1⟩)
          (fun u hu => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hB2_sub hu)).1).1).2.1,
            dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right g g₁)) (Finset.mem_filter.mp hu).2.1⟩)
          (fun p₁ hp₁ p₂ hp₂ => (hact_props i₁ hi₁ i₂ hi₂ hact p₁ (hB1_sub hp₁) p₂ (hB2_sub hp₂)).1)
          hβ1 hβ2 (w₀ := fun r' => if R_lo ≤ r_sh * h * r' ∧ r_sh * h * r' ≤ R_hi ∧
            Nat.Coprime r' (2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * h) then (1 : ℂ) else 0)
          (fun _ => by split_ifs <;> simp)
          (C_scale := ((2 ^ e * g * m' ^ 2 * r_sh * h * D : ℕ) : ℝ)) (by positivity) hTf
        dsimp only at hsq
        refine hsq.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity)))
        · have hBnn : 0 ≤ B_tot_max := by dsimp only [B_tot_max]; positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hBtot_le (by positivity))
            (Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast Finset.card_le_card hB1_sub)
              (by exact_mod_cast Finset.card_le_card hB2_sub) (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
            (Real.sqrt_nonneg _) (by positivity)
        · dsimp only [B₁, B₂]; conv_lhs => rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun p₁ hp₁ => ?_
          by_cases h1 : ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 ∧ h ∣ p₁.1.natAbs
          · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), Finset.sum_filter]
            refine Finset.sum_le_sum fun p₂ hp₂ => ?_
            by_cases h2 : ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1 ∧ h ∣ p₂.1.natAbs
            · rw [ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
              split_ifs with hQb hc
              · exact le_rfl
              · exfalso; apply hc
                have hne : z2Det p₁ p₂ ≠ 0 := by
                  have := (hact_props i₁ hi₁ i₂ hi₂ hact p₁ hp₁ p₂ hp₂).1
                  intro h0; rw [h0] at this; simp at this; omega
                exact ⟨h1.1, h2.1, dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)) hQb, hne⟩
              · positivity
              · exact le_rfl
            · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h2)]; split_ifs <;> positivity
          · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h1)]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      -- Sum `hbox_bd` over `(i₁, i₂) ∈ G × G`
      refine (norm_sum_le _ _).trans ?_
      have h1 : (∑ i₁ ∈ G, ‖∑ i₂ ∈ G, if isActive i₁ i₂ then ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
            pairTerm i₁ i₂ p₁ p₂ e g g₁ ℓ k m' r_sh h b j else 0‖) ≤
          ((2 * T_f) * B_tot_max) * (∑ i₁ ∈ G, Real.sqrt ((cell i₁).card : ℝ)) * (∑ i₂ ∈ G, Real.sqrt ((cell i₂).card : ℝ)) +
          C_err * ∑ i₁ ∈ G, ∑ i₂ ∈ G, ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
            if ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 ∧ ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1 ∧
               ((2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h : ℕ) : ℤ) ∣ z2Det p₁ p₂ ∧ z2Det p₁ p₂ ≠ 0 then
              (((z2Det p₁ p₂).natAbs.divisors.card : ℕ) : ℝ) else 0 := by
        have hBnn : 0 ≤ B_tot_max := by dsimp only [B_tot_max]; positivity
        have hper_i1 : ∀ i₁ ∈ G, ‖∑ i₂ ∈ G, if isActive i₁ i₂ then ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
              pairTerm i₁ i₂ p₁ p₂ e g g₁ ℓ k m' r_sh h b j else 0‖ ≤
            ((2 * T_f) * B_tot_max) * Real.sqrt ((cell i₁).card : ℝ) * (∑ i₂ ∈ G, Real.sqrt ((cell i₂).card : ℝ)) +
            C_err * ∑ i₂ ∈ G, ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
              if ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 ∧ ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1 ∧
                 ((2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h : ℕ) : ℤ) ∣ z2Det p₁ p₂ ∧ z2Det p₁ p₂ ≠ 0 then
                (((z2Det p₁ p₂).natAbs.divisors.card : ℕ) : ℝ) else 0 := by
          intro i₁ hi₁; refine (norm_sum_le _ _).trans ?_
          have h2 : ∑ i₂ ∈ G, ‖if isActive i₁ i₂ then ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
                pairTerm i₁ i₂ p₁ p₂ e g g₁ ℓ k m' r_sh h b j else 0‖ ≤
              ∑ i₂ ∈ G, ((2 * T_f) * B_tot_max * Real.sqrt (((cell i₁).card : ℝ) * ((cell i₂).card : ℝ)) +
                C_err * ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
                  if ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 ∧ ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1 ∧
                     ((2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h : ℕ) : ℤ) ∣ z2Det p₁ p₂ ∧ z2Det p₁ p₂ ≠ 0 then
                    (((z2Det p₁ p₂).natAbs.divisors.card : ℕ) : ℝ) else 0) :=
            Finset.sum_le_sum fun i₂ hi₂ => by
              split_ifs with hact
              · exact hbox_bd i₁ hi₁ i₂ hi₂ hact
              · rw [norm_zero]
                have hS : 0 ≤ ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
                    if ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 ∧ ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1 ∧
                       ((2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h : ℕ) : ℤ) ∣ z2Det p₁ p₂ ∧ z2Det p₁ p₂ ≠ 0 then
                      (((z2Det p₁ p₂).natAbs.divisors.card : ℕ) : ℝ) else 0 :=
                  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
                have hCnn : 0 ≤ C_err := by dsimp only [C_err]; positivity
                have hBnn : 0 ≤ B_tot_max := by dsimp only [B_tot_max]; positivity
                exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) hBnn) (Real.sqrt_nonneg _)) (mul_nonneg hCnn hS)
          refine h2.trans_eq ?_; rw [Finset.sum_add_distrib, ← Finset.mul_sum _ _ C_err]; congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ => by rw [Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc]
        refine (Finset.sum_le_sum hper_i1).trans_eq ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum _ _ C_err]; congr 1
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      refine h1.trans ?_
      have hcs := seam_grid_sum_sqrt_le (K_box := K_box) (M' := M') (s_b := s_b) (S := S_p0)
        (fun p hp => seamGridIdx_mem_range hKbox (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      have hSp0_le : (S_p0.card : ℝ) ≤ (S_z.card : ℝ) := by rw [← hSp_card]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hcs_sq : (∑ i ∈ G, Real.sqrt ((cell i).card : ℝ)) * (∑ i ∈ G, Real.sqrt ((cell i).card : ℝ)) ≤
          (K_box : ℝ) ^ 2 * (S_z.card : ℝ) := by
        have hnn : 0 ≤ ∑ i ∈ G, Real.sqrt ((cell i).card : ℝ) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
        calc _ ≤ ((K_box : ℝ) * Real.sqrt (S_p0.card : ℝ)) * ((K_box : ℝ) * Real.sqrt (S_p0.card : ℝ)) :=
              mul_le_mul hcs hcs hnn (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
          _ = (K_box : ℝ) ^ 2 * (Real.sqrt (S_p0.card : ℝ) ^ 2) := by ring
          _ = (K_box : ℝ) ^ 2 * (S_p0.card : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
          _ ≤ (K_box : ℝ) ^ 2 * (S_z.card : ℝ) := mul_le_mul_of_nonneg_left hSp0_le (by positivity)
      have hre_err : (∑ i₁ ∈ G, ∑ i₂ ∈ G, ∑ p₁ ∈ cell i₁, ∑ p₂ ∈ cell i₂,
            if ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 ∧ ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1 ∧
               ((2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h : ℕ) : ℤ) ∣ z2Det p₁ p₂ ∧ z2Det p₁ p₂ ≠ 0 then
              (((z2Det p₁ p₂).natAbs.divisors.card : ℕ) : ℝ) else 0) =
          ∑ p₁ ∈ S_p0, ∑ p₂ ∈ S_p0,
            if ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 ∧ ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1 ∧
               ((2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h : ℕ) : ℤ) ∣ z2Det p₁ p₂ ∧ z2Det p₁ p₂ ≠ 0 then
              (((z2Det p₁ p₂).natAbs.divisors.card : ℕ) : ℝ) else 0 := by
        rw [hpart_Sp0]; refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₁ _ => (hpart_Sp0 _).symm
      rw [hre_err, mul_assoc ((2 * T_f) * B_tot_max)]
      have hBnn : 0 ≤ B_tot_max := by dsimp only [B_tot_max]; positivity
      have hA : ((2 * T_f) * B_tot_max) * ((∑ i ∈ G, Real.sqrt ((cell i).card : ℝ)) *
            (∑ i ∈ G, Real.sqrt ((cell i).card : ℝ))) ≤ C_qls := by
        calc _ ≤ ((2 * T_f) * B_tot_max) * ((K_box : ℝ) ^ 2 * (S_z.card : ℝ)) := mul_le_mul_of_nonneg_left hcs_sq (by positivity)
          _ = C_qls := by dsimp only [C_qls]; ring
      exact add_le_add_left hA _
    refine (seamTupleSumReal_le_of_le hper_t).trans ?_
    rw [seamTupleSumReal_add_le, seamTupleSumReal_const_mul C_err]
    have hCerr_nn : 0 ≤ C_err := by dsimp only [C_err]; positivity
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hCerr_nn)
    · have hCqls_nn : 0 ≤ C_qls := by
        have : 0 ≤ B_tot_max := by dsimp only [B_tot_max]; positivity
        dsimp only [C_qls]; positivity
      exact seamTupleSumReal_const_le hBs (by linarith) hCqls_nn
        (fun g hg1 hg2 => (hτ_all g hg1 ((hg2.trans ((Nat.le_mul_of_pos_right _ hBs).trans
          (Nat.le_mul_of_pos_right _ hBs))).trans hGsB_le)).1)
        (fun g k m' hg1 hg2 hk1 hk2 hm1 hm2 => (hτ_all (g * k * m') (Nat.mul_pos (Nat.mul_pos hg1 hk1) hm1)
          ((Nat.mul_le_mul (Nat.mul_le_mul hg2 hk2) hm2).trans hGsB_le)).1)
    · rw [seamTupleSumReal_sum_comm S_p0]
      have hper_p1 : ∀ p₁ ∈ S_p0,
          seamTupleSumReal E₂ G_s B_s B_u j_lo j_hi (fun e g g₁ ℓ k m' r_sh h b j =>
            ∑ p₂ ∈ S_p0, if ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 ∧ ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1 ∧
               ((2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h : ℕ) : ℤ) ∣ z2Det p₁ p₂ ∧ z2Det p₁ p₂ ≠ 0 then
              (((z2Det p₁ p₂).natAbs.divisors.card : ℕ) : ℝ) else 0) ≤
          (S_p0.card : ℝ) * (2 * ((j_hi + 1 : ℕ) : ℝ) * M_τ ^ 9) := by
        intro p₁ hp₁; rw [seamTupleSumReal_sum_comm S_p0]
        calc _ ≤ ∑ _p₂ ∈ S_p0, (2 * ((j_hi + 1 : ℕ) : ℝ) * M_τ ^ 9) := Finset.sum_le_sum fun p₂ hp₂ => ?_
          _ = (S_p0.card : ℝ) * (2 * ((j_hi + 1 : ℕ) : ℝ) * M_τ ^ 9) := by simp
        by_cases hdet0 : z2Det p₁ p₂ = 0
        · have hz : seamTupleSumReal E₂ G_s B_s B_u j_lo j_hi (fun e g g₁ ℓ k m' r_sh h _ _ =>
              if ((g * g₁ : ℕ) : ℤ) ∣ (φ p₁).1 ∧ ((g * g₁ : ℕ) : ℤ) ∣ (φ p₂).1 ∧
                 ((2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h : ℕ) : ℤ) ∣ z2Det p₁ p₂ ∧ z2Det p₁ p₂ ≠ 0 then
                (((z2Det p₁ p₂).natAbs.divisors.card : ℕ) : ℝ) else 0) = 0 := by
            dsimp only [seamTupleSumReal]; simp [hdet0]
          rw [hz]; positivity
        · set Δ := (z2Det p₁ p₂).natAbs
          have hΔ_pos : 1 ≤ Δ := Int.natAbs_pos.mpr hdet0
          have hp1_Sp : p₁ ∈ S_p := (Finset.mem_filter.mp hp₁).1
          have hp2_Sp : p₂ ∈ S_p := (Finset.mem_filter.mp hp₂).1
          have hΔ_le : Δ ≤ 2 * L ^ 2 := by
            have h1 : p ^ 2 * Δ ≤ 2 * L ^ 2 := by
              have := congrArg Int.natAbs (hφ_det p₁ p₂)
              have hna : p ^ 2 * Δ = (z2Det (φ p₁) (φ p₂)).natAbs := by simpa [Int.natAbs_mul] using this.symm
              rw [hna]; exact z2Det_natAbs_le_of_mem_boxPrimOdd
                (Finset.mem_filter.mp (Finset.mem_filter.mp hp1_Sp).2.2).1
                (Finset.mem_filter.mp (Finset.mem_filter.mp hp2_Sp).2.2).1
            have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos; nlinarith
          have hτΔ : (Δ.divisors.card : ℝ) ≤ M_τ := (hτ_all Δ hΔ_pos hΔ_le).1
          refine (seamTupleSumReal_le_of_le (F₂ := fun e g g₁ ℓ k m' r_sh h _ _ =>
            if 2 ^ e * g * Nat.lcm ℓ (k ^ 2) * m' ^ 2 * r_sh * h ∣ Δ ∧ g * g₁ ∣ Δ then M_τ else 0) ?_).trans ?_
          · intro e _ g _ g₁ _ ℓ _ k _ m' _ r_sh _ h _ _ _ _ _
            split
            rename_i hcond
            · have hnp1 : ¬ (p : ℤ) ∣ (φ p₁).1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1_Sp).2.2).2.1
              have hcop : Nat.Coprime (p ^ 2) (g * g₁) :=
                (hp.coprime_iff_not_dvd.mpr fun hpg => hnp1 (dvd_trans (Int.natCast_dvd_natCast.mpr hpg) hcond.1)).pow_left 2
              have hd_det : ((g * g₁ : ℕ) : ℤ) ∣ z2Det (φ p₁) (φ p₂) := by
                unfold z2Det; exact dvd_sub (dvd_mul_of_dvd_left hcond.1 _) (dvd_mul_of_dvd_right hcond.2.1 _)
              have hgg1 : g * g₁ ∣ Δ := hcop.symm.dvd_of_dvd_mul_left (by
                have h1 : (z2Det (φ p₁) (φ p₂)).natAbs = p ^ 2 * Δ := by
                  have := congrArg Int.natAbs (hφ_det p₁ p₂); simpa [Int.natAbs_mul] using this
                rw [← h1]; exact Int.natCast_dvd.mp hd_det)
              rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨Int.natCast_dvd.mp hcond.2.2.1, hgg1⟩ hn)]
              exact hτΔ
            · split_ifs <;> positivity
          · refine (seamTupleSumReal_dvd_le hΔ_pos (by linarith)).trans ?_
            calc _ ≤ 2 * ((j_hi + 1 : ℕ) : ℝ) * M_τ ^ 8 * M_τ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hτΔ 8) (by positivity)) (by linarith)
              _ = 2 * ((j_hi + 1 : ℕ) : ℝ) * M_τ ^ 9 := by ring
      have hSp0_le : (S_p0.card : ℝ) ≤ (S_z.card : ℝ) := by rw [← hSp_card]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      calc _ ≤ ∑ _p₁ ∈ S_p0, ((S_p0.card : ℝ) * (2 * ((j_hi + 1 : ℕ) : ℝ) * M_τ ^ 9)) := Finset.sum_le_sum hper_p1
        _ = (S_p0.card : ℝ) ^ 2 * (2 * ((j_hi + 1 : ℕ) : ℝ) * M_τ ^ 9) := by simp [sq]; ring
        _ ≤ (S_z.card : ℝ) ^ 2 * (2 * ((j_hi + 1 : ℕ) : ℝ) * M_τ ^ 9) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hSp0_le 2) (by positivity)
        _ = 2 * ((j_hi + 1 : ℕ) : ℝ) * M_τ ^ 9 * (S_z.card : ℝ) ^ 2 := by ring
  -- Final triangle inequality
  have htri : ‖origSum‖ ≤ ‖origSum - coreSum‖ + ‖coreSum - rectSum‖ + ‖rectSum‖ := by
    have heq : origSum = (origSum - coreSum) + (coreSum - rectSum) + rectSum := by ring
    calc ‖origSum‖ = ‖((origSum - coreSum) + (coreSum - rectSum)) + rectSum‖ := congrArg norm heq
      _ ≤ ‖(origSum - coreSum) + (coreSum - rectSum)‖ + ‖rectSum‖ := norm_add_le _ _
      _ ≤ (‖origSum - coreSum‖ + ‖coreSum - rectSum‖) + ‖rectSum‖ := add_le_add_left (norm_add_le _ _) _
  rw [show (2 : ℝ) ^ j_lo = (R_min : ℝ) by simp [R_min]]
  exact htri.trans ((add_le_add (add_le_add htail_diff hcore_sub_rect) hrect_bd).trans_eq
    (add_assoc _ _ _).symm)

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
