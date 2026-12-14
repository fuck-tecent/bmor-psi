import Conjectures.Goldbach.Ogp07CancellationBoth.PeluseConcatArith
import Conjectures.Goldbach.Ogp07CancellationFull.VPPETAnalytic

/- Adapted from meredith2328, 599c62b32, PeluseConcatMulti.lean.
   A common multiple replaces the common leading coefficient. -/

open scoped BigOperators Classical

namespace Conjectures.Goldbach.Ogp07.Peluse.Varied

/-! ## Section 2: Good-Tuple Fraction & One-Variable Affine Concatenation -/

/-- Good 4-tuple predicate for `v : Fin T → ℤ` across `d_dep` injective 4-tuples `depIdx`. -/
def GoodTuple (H K_d K_g : ℕ) {T d_dep : ℕ} (depIdx : Fin d_dep → Fin 4 → Fin T) (v : Fin T → ℤ) : Prop :=
  ∀ k : Fin d_dep,
    let d₁ := v (depIdx k 0) - v (depIdx k 3)
    let d₂ := v (depIdx k 1) - v (depIdx k 3)
    let d₃ := v (depIdx k 2) - v (depIdx k 3)
    d₁ ≠ 0 ∧ H ≤ K_d * d₁.natAbs ∧ Nat.gcd (Int.gcd d₁ d₂) d₃.natAbs ≤ K_g

/-- Single 4-tuple bad fraction on `[-H, H]^4`: at most `1 / K_d + 1 / H + 8 / K_g`. -/
private lemma bad_fourtuple_fraction {H K_d K_g : ℕ} (hH : 1 ≤ H) (hKd : 1 ≤ K_d) (hKg : 1 ≤ K_g) :
    let I := Finset.Icc (-(H : ℤ)) (H : ℤ)
    let Bad4 := (I ×ˢ I ×ˢ I ×ˢ I).filter (fun p : ℤ × ℤ × ℤ × ℤ =>
      ¬ (p.1 - p.2.2.2 ≠ 0 ∧ H ≤ K_d * (p.1 - p.2.2.2).natAbs ∧
          Nat.gcd (Int.gcd (p.1 - p.2.2.2) (p.2.1 - p.2.2.2)) (p.2.2.1 - p.2.2.2).natAbs ≤ K_g))
    (((2 * H + 1 : ℕ) : ℝ) ^ 4)⁻¹ * (Bad4.card : ℝ) ≤
      1 / (K_d : ℝ) + 1 / (H : ℝ) + 8 / (K_g : ℝ) := by
  intro I Bad4
  have hIcard : I.card = 2 * H + 1 := by rw [Int.card_Icc]; omega
  let Bad_small := (I ×ˢ I ×ˢ I ×ˢ I).filter (fun p : ℤ × ℤ × ℤ × ℤ =>
    p.1 - p.2.2.2 = 0 ∨ K_d * (p.1 - p.2.2.2).natAbs < H)
  let Bad_gcd := (I ×ˢ I ×ˢ I ×ˢ I).filter (fun p : ℤ × ℤ × ℤ × ℤ =>
    p.1 - p.2.2.2 ≠ 0 ∧ K_g < Nat.gcd (Int.gcd (p.1 - p.2.2.2) (p.2.1 - p.2.2.2)) (p.2.2.1 - p.2.2.2).natAbs)
  have hsub : Bad4 ⊆ Bad_small ∪ Bad_gcd := by
    intro p hp
    have hpf := Finset.mem_filter.mp hp
    rw [Finset.mem_union]
    by_cases h0 : p.1 - p.2.2.2 = 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨hpf.1, Or.inl h0⟩)
    · by_cases hsm : K_d * (p.1 - p.2.2.2).natAbs < H
      · exact Or.inl (Finset.mem_filter.mpr ⟨hpf.1, Or.inr hsm⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hpf.1, h0, by omega⟩)
  -- Bound `Bad_small`: for fixed `(x₁, x₂, x₃)`, `|x₀ - x₃| ≤ H / K_d` gives `≤ 2 * (H / K_d) + 1` choices!
  have hsmall_nat : Bad_small.card ≤ (2 * (H / K_d) + 1) * (2 * H + 1) ^ 3 := by
    have hfib : Bad_small.card = ∑ q ∈ I ×ˢ I ×ˢ I,
        (Bad_small.filter (fun p => p.2 = q)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd)
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
      exact Finset.sum_congr rfl fun q _ => by
        rw [Finset.sum_const, smul_eq_mul, mul_one]
    rw [hfib]
    have hq_le : ∀ q ∈ I ×ˢ I ×ˢ I, (Bad_small.filter (fun p => p.2 = q)).card ≤ 2 * (H / K_d) + 1 := by
      intro q _
      let J := Finset.Icc (q.2.2 - ((H / K_d : ℕ) : ℤ)) (q.2.2 + ((H / K_d : ℕ) : ℤ))
      have hcardJ : J.card = 2 * (H / K_d) + 1 := by rw [Int.card_Icc]; omega
      rw [← hcardJ]
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_filter.mp h1.1
        have hq3 : p.2.2.2 = q.2.2 := by rw [h1.2]
        rw [hq3] at h2
        have habs : (p.1 - q.2.2).natAbs ≤ H / K_d := by
          rcases h2.2 with h0 | hlt
          · rw [h0]; simp
          · exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; omega)
        exact Finset.mem_Icc.mpr (by omega)
      · intro p hp r hr h1
        exact Prod.ext h1 ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hr).2.symm)
    calc ∑ q ∈ I ×ˢ I ×ˢ I, (Bad_small.filter (fun p => p.2 = q)).card
        ≤ ∑ _q ∈ I ×ˢ I ×ˢ I, (2 * (H / K_d) + 1) := Finset.sum_le_sum hq_le
      _ = (2 * (H / K_d) + 1) * (2 * H + 1) ^ 3 := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_product, Finset.card_product, hIcard]
        ring
  have hsmall_real :
      (((2 * H + 1 : ℕ) : ℝ) ^ 4)⁻¹ * (Bad_small.card : ℝ) ≤ 1 / (K_d : ℝ) + 1 / (H : ℝ) := by
    have h2Hpos : (0 : ℝ) < ((2 * H + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hKdpos : (0 : ℝ) < (K_d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv : ((H / K_d : ℕ) : ℝ) ≤ (H : ℝ) / (K_d : ℝ) := by
      rw [le_div_iff₀ hKdpos]; exact_mod_cast Nat.div_mul_le_self H K_d
    calc (((2 * H + 1 : ℕ) : ℝ) ^ 4)⁻¹ * (Bad_small.card : ℝ)
        ≤ (((2 * H + 1 : ℕ) : ℝ) ^ 4)⁻¹ * (((2 * (H / K_d) + 1 : ℕ) : ℝ) * ((2 * H + 1 : ℕ) : ℝ) ^ 3) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast hsmall_nat
      _ = ((2 * (H / K_d) + 1 : ℕ) : ℝ) / ((2 * H + 1 : ℕ) : ℝ) := by field_simp
      _ ≤ (2 * ((H : ℝ) / (K_d : ℝ)) + 1) / ((2 * H + 1 : ℕ) : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt h2Hpos)
          push_cast; linarith
      _ ≤ 1 / (K_d : ℝ) + 1 / (H : ℝ) := by
          rw [div_le_iff₀ h2Hpos]
          have h1 : (2 * (H : ℝ)) / (K_d : ℝ) ≤ ((2 * H + 1 : ℕ) : ℝ) / (K_d : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hKdpos); push_cast; linarith
          have h2 : (1 : ℝ) ≤ ((2 * H + 1 : ℕ) : ℝ) / (H : ℝ) := by
            rw [le_div_iff₀ hHpos]; push_cast; linarith
          ring_nf at h1 h2 ⊢
          nlinarith only [h1, h2]
  -- Bound `Bad_gcd`: union over `g ∈ Icc (K_g + 1) (2 * H)`!
  have hgcd_real :
      (((2 * H + 1 : ℕ) : ℝ) ^ 4)⁻¹ * (Bad_gcd.card : ℝ) ≤ 8 / (K_g : ℝ) := by
    let Bg : ℕ → Finset (ℤ × ℤ × ℤ × ℤ) := fun g =>
      (I ×ˢ I ×ˢ I ×ˢ I).filter (fun p =>
        (g : ℤ) ∣ (p.1 - p.2.2.2) ∧ (g : ℤ) ∣ (p.2.1 - p.2.2.2) ∧ (g : ℤ) ∣ (p.2.2.1 - p.2.2.2))
    have hsub_u : Bad_gcd ⊆ (Finset.Icc (K_g + 1) (2 * H)).biUnion Bg := by
      intro p hp
      have hpf := Finset.mem_filter.mp hp
      set g := Nat.gcd (Int.gcd (p.1 - p.2.2.2) (p.2.1 - p.2.2.2)) (p.2.2.1 - p.2.2.2).natAbs
      have hp0 := Finset.mem_Icc.mp (Finset.mem_product.mp hpf.1).1
      have hp3 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hpf.1).2).2).2
      have hd1_pos : 0 < (p.1 - p.2.2.2).natAbs := Int.natAbs_pos.mpr hpf.2.1
      have hg_dvd1 : g ∣ (p.1 - p.2.2.2).natAbs :=
        (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
      have hg_dvd2 : g ∣ (p.2.1 - p.2.2.2).natAbs :=
        (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
      have hg_dvd3 : g ∣ (p.2.2.1 - p.2.2.2).natAbs := Nat.gcd_dvd_right _ _
      have hg_le2H : g ≤ 2 * H := (Nat.le_of_dvd hd1_pos hg_dvd1).trans (by omega)
      refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_Icc.mpr ⟨by omega, hg_le2H⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hpf.1, Int.natCast_dvd.mpr hg_dvd1,
        Int.natCast_dvd.mpr hg_dvd2, Int.natCast_dvd.mpr hg_dvd3⟩
    have hBg_card : ∀ g ∈ Finset.Icc (K_g + 1) (2 * H),
        (((2 * H + 1 : ℕ) : ℝ) ^ 4)⁻¹ * ((Bg g).card : ℝ) ≤
          8 * ((((g - 1 : ℕ) : ℝ))⁻¹ - (g : ℝ)⁻¹) := by
      intro g hg
      have hgr := Finset.mem_Icc.mp hg
      have hg1 : 1 ≤ g := by omega
      have hBg_nat : (Bg g).card ≤ (2 * H + 1) * ((2 * H) / g + 1) ^ 3 := by
        -- Fiber over `x₃ = p.2.2.2 ∈ I`
        have hfib : (Bg g).card = ∑ x₃ ∈ I, ((Bg g).filter (fun p => p.2.2.2 = x₃)).card := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ × ℤ × ℤ => p.2.2.2)
            (fun p hp => (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp hp).1).2).2).2)]
          exact Finset.sum_congr rfl fun x₃ _ => by
            rw [Finset.sum_const, smul_eq_mul, mul_one]
        rw [hfib]
        have hx₃_le : ∀ x₃ ∈ I, ((Bg g).filter (fun p => p.2.2.2 = x₃)).card ≤ ((2 * H) / g + 1) ^ 3 := by
          intro x₃ _
          let C := I.filter (fun x : ℤ => (g : ℤ) ∣ (x - x₃))
          have hC : C.card ≤ (2 * H) / g + 1 := by
            have h := card_Icc_mod_le (-(H : ℤ)) (H : ℤ) x₃ hg1
            have h2H : ((H : ℤ) - (-(H : ℤ))).toNat = 2 * H := by omega
            rwa [h2H] at h
          have hle : ((Bg g).filter (fun p => p.2.2.2 = x₃)).card ≤ (C ×ˢ C ×ˢ C).card := by
            refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2.1, p.2.2.1)) ?_ ?_
            · intro p hp
              have h1 := Finset.mem_filter.mp hp
              have h2 := Finset.mem_filter.mp h1.1
              have h0 := Finset.mem_product.mp h2.1
              have ha := Finset.mem_product.mp h0.2
              have hb := Finset.mem_product.mp ha.2
              rw [h1.2] at h2
              exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h0.1, h2.2.1⟩,
                Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha.1, h2.2.2.1⟩,
                  Finset.mem_filter.mpr ⟨hb.1, h2.2.2.2⟩⟩⟩
            · intro p hp r hr heq
              have h123 : (p.1, p.2.1, p.2.2.1) = (r.1, r.2.1, r.2.2.1) := heq
              rcases Prod.mk.inj h123 with ⟨h1, h23⟩
              rcases Prod.mk.inj h23 with ⟨h2, h3⟩
              exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3
                ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hr).2.symm)))
          calc _ ≤ (C ×ˢ C ×ˢ C).card := hle
            _ = C.card ^ 3 := by rw [Finset.card_product, Finset.card_product]; ring
            _ ≤ ((2 * H) / g + 1) ^ 3 := Nat.pow_le_pow_left hC 3
        calc ∑ x₃ ∈ I, ((Bg g).filter (fun p => p.2.2.2 = x₃)).card
            ≤ ∑ _x₃ ∈ I, ((2 * H) / g + 1) ^ 3 := Finset.sum_le_sum hx₃_le
          _ = (2 * H + 1) * ((2 * H) / g + 1) ^ 3 := by rw [Finset.sum_const, smul_eq_mul, hIcard]
      have hgpos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
      have hgm1pos : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2Hpos : (0 : ℝ) < ((2 * H + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hratio : (((2 * H) / g + 1 : ℕ) : ℝ) / ((2 * H + 1 : ℕ) : ℝ) ≤ 2 / (g : ℝ) := by
        rw [div_le_div_iff₀ h2Hpos hgpos]
        have hdiv : ((2 * H) / g) * g ≤ 2 * H := Nat.div_mul_le_self (2 * H) g
        have hnat : ((2 * H) / g + 1) * g ≤ 2 * (2 * H + 1) := by
          rw [add_mul, one_mul]; omega
        exact_mod_cast hnat
      have hcube : (2 / (g : ℝ)) ^ 3 ≤ 8 * ((((g - 1 : ℕ) : ℝ))⁻¹ - (g : ℝ)⁻¹) := by
        have hdiff : (((g - 1 : ℕ) : ℝ))⁻¹ - (g : ℝ)⁻¹ = (((g - 1 : ℕ) : ℝ) * (g : ℝ))⁻¹ := by
          have hsub : (g : ℝ) - ((g - 1 : ℕ) : ℝ) = 1 := by
            have : g = (g - 1) + 1 := by omega
            have hcast : (g : ℝ) = ((g - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast this
            linarith
          field_simp; linarith
        rw [hdiff]
        have hle_den : ((g - 1 : ℕ) : ℝ) * (g : ℝ) ≤ (g : ℝ) ^ 3 := by
          have hg2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (show 2 ≤ g by omega)
          have hgm1 : ((g - 1 : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.sub_le g 1
          have hsq : (g : ℝ) * (g : ℝ) ≤ (g : ℝ) ^ 3 := by nlinarith only [hg2]
          nlinarith only [hsq, hgm1, hg2]
        have hinv := inv_anti₀ (by positivity) hle_den
        calc (2 / (g : ℝ)) ^ 3 = 8 * ((g : ℝ) ^ 3)⁻¹ := by field_simp; ring
          _ ≤ 8 * (((g - 1 : ℕ) : ℝ) * (g : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
      calc (((2 * H + 1 : ℕ) : ℝ) ^ 4)⁻¹ * ((Bg g).card : ℝ)
          ≤ (((2 * H + 1 : ℕ) : ℝ) ^ 4)⁻¹ *
              (((2 * H + 1 : ℕ) : ℝ) * (((2 * H) / g + 1 : ℕ) : ℝ) ^ 3) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact_mod_cast hBg_nat
        _ = ((((2 * H) / g + 1 : ℕ) : ℝ) / ((2 * H + 1 : ℕ) : ℝ)) ^ 3 := by field_simp
        _ ≤ (2 / (g : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hratio 3
        _ ≤ 8 * ((((g - 1 : ℕ) : ℝ))⁻¹ - (g : ℝ)⁻¹) := hcube
    -- Telescope `∑_{g = K_g + 1}^{2 H} 8 * ((g - 1)⁻¹ - g⁻¹) ≤ 8 / K_g`!
    have htele : ∀ n : ℕ,
        ∑ g ∈ Finset.Icc (K_g + 1) (K_g + n), 8 * ((((g - 1 : ℕ) : ℝ))⁻¹ - (g : ℝ)⁻¹) ≤
        8 / (K_g : ℝ) := by
      intro n
      have hexact :
          ∑ g ∈ Finset.Icc (K_g + 1) (K_g + n), ((((g - 1 : ℕ) : ℝ))⁻¹ - (g : ℝ)⁻¹) =
          (K_g : ℝ)⁻¹ - ((K_g + n : ℕ) : ℝ)⁻¹ := by
        induction n with
        | zero =>
          have hempty : Finset.Icc (K_g + 1) (K_g + 0) = ∅ := by
            ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
          rw [hempty, Finset.sum_empty, add_zero, sub_self]
        | succ n ih =>
          have hsplit : Finset.Icc (K_g + 1) (K_g + (n + 1)) =
              insert (K_g + n + 1) (Finset.Icc (K_g + 1) (K_g + n)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : K_g + n + 1 ∉ Finset.Icc (K_g + 1) (K_g + n) := by
            simp only [Finset.mem_Icc]; omega
          rw [hsplit, Finset.sum_insert hnot, ih]
          have hsub : K_g + n + 1 - 1 = K_g + n := by omega
          rw [hsub]
          have hadd : K_g + (n + 1) = K_g + n + 1 := by omega
          rw [hadd]; ring
      rw [← Finset.mul_sum, hexact]
      have hnn : (0 : ℝ) ≤ ((K_g + n : ℕ) : ℝ)⁻¹ := by positivity
      have : (8 : ℝ) * ((K_g : ℝ)⁻¹ - ((K_g + n : ℕ) : ℝ)⁻¹) ≤ 8 * (K_g : ℝ)⁻¹ := by linarith
      simpa only [div_eq_mul_inv] using this
    have hcard_u : (Bad_gcd.card : ℝ) ≤ ∑ g ∈ Finset.Icc (K_g + 1) (2 * H), ((Bg g).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
    calc (((2 * H + 1 : ℕ) : ℝ) ^ 4)⁻¹ * (Bad_gcd.card : ℝ)
        ≤ ∑ g ∈ Finset.Icc (K_g + 1) (2 * H), (((2 * H + 1 : ℕ) : ℝ) ^ 4)⁻¹ * ((Bg g).card : ℝ) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hcard_u (by positivity)
      _ ≤ ∑ g ∈ Finset.Icc (K_g + 1) (2 * H), 8 * ((((g - 1 : ℕ) : ℝ))⁻¹ - (g : ℝ)⁻¹) :=
          Finset.sum_le_sum hBg_card
      _ ≤ 8 / (K_g : ℝ) := by
          by_cases hle : K_g ≤ 2 * H
          · have heq : 2 * H = K_g + (2 * H - K_g) := by omega
            rw [heq]; exact htele (2 * H - K_g)
          · have hempty : Finset.Icc (K_g + 1) (2 * H) = ∅ := by
              ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hempty, Finset.sum_empty]; positivity
  have hcard_tot : (Bad4.card : ℝ) ≤ (Bad_small.card : ℝ) + (Bad_gcd.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc (((2 * H + 1 : ℕ) : ℝ) ^ 4)⁻¹ * (Bad4.card : ℝ)
      ≤ (((2 * H + 1 : ℕ) : ℝ) ^ 4)⁻¹ * (Bad_small.card : ℝ) +
        (((2 * H + 1 : ℕ) : ℝ) ^ 4)⁻¹ * (Bad_gcd.card : ℝ) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left hcard_tot (by positivity)
    _ ≤ (1 / (K_d : ℝ) + 1 / (H : ℝ)) + 8 / (K_g : ℝ) := add_le_add hsmall_real hgcd_real
    _ = 1 / (K_d : ℝ) + 1 / (H : ℝ) + 8 / (K_g : ℝ) := by ring

/-- Fraction of `v ∈ [-H, H]^T` failing `GoodTuple` across `d_dep` injective 4-tuples. -/
lemma good_tuple_fraction {H K_d K_g T d_dep : ℕ} (hH : 1 ≤ H) (hKd : 1 ≤ K_d) (hKg : 1 ≤ K_g)
    (depIdx : Fin d_dep → Fin 4 → Fin T) (hinj : ∀ k : Fin d_dep, Function.Injective (depIdx k)) :
    let P := Fintype.piFinset (fun _ : Fin T => Finset.Icc (-(H : ℤ)) (H : ℤ))
    (((2 * H + 1 : ℕ) : ℝ) ^ T)⁻¹ * ((P.filter (fun v => ¬ GoodTuple H K_d K_g depIdx v)).card : ℝ) ≤
      (d_dep : ℝ) * (1 / (K_d : ℝ) + 1 / (H : ℝ) + 8 / (K_g : ℝ)) := by
  intro P
  set I := Finset.Icc (-(H : ℤ)) (H : ℤ)
  have hIcard : I.card = 2 * H + 1 := by rw [Int.card_Icc]; omega
  let Bk : Fin d_dep → Finset (Fin T → ℤ) := fun k =>
    P.filter (fun v =>
      ¬ (v (depIdx k 0) - v (depIdx k 3) ≠ 0 ∧
          H ≤ K_d * (v (depIdx k 0) - v (depIdx k 3)).natAbs ∧
          Nat.gcd (Int.gcd (v (depIdx k 0) - v (depIdx k 3)) (v (depIdx k 1) - v (depIdx k 3)))
            (v (depIdx k 2) - v (depIdx k 3)).natAbs ≤ K_g))
  have hsub : P.filter (fun v => ¬ GoodTuple H K_d K_g depIdx v) ⊆ Finset.univ.biUnion Bk := by
    intro v hv
    have hvf := Finset.mem_filter.mp hv
    have hex : ∃ k : Fin d_dep, ¬ (v (depIdx k 0) - v (depIdx k 3) ≠ 0 ∧
        H ≤ K_d * (v (depIdx k 0) - v (depIdx k 3)).natAbs ∧
        Nat.gcd (Int.gcd (v (depIdx k 0) - v (depIdx k 3)) (v (depIdx k 1) - v (depIdx k 3)))
          (v (depIdx k 2) - v (depIdx k 3)).natAbs ≤ K_g) := by
      by_contra hall; push Not at hall
      exact hvf.2 hall
    obtain ⟨k, hk⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hvf.1, hk⟩⟩
  have hBk_bound : ∀ k : Fin d_dep,
      (((2 * H + 1 : ℕ) : ℝ) ^ T)⁻¹ * ((Bk k).card : ℝ) ≤
        1 / (K_d : ℝ) + 1 / (H : ℝ) + 8 / (K_g : ℝ) := by
    intro k
    have hTge4 : 4 ≤ T := by
      have := Fintype.card_le_of_injective (depIdx k) (hinj k)
      simpa using this
    -- Split `Fin T` into the 4 coordinates `depIdx k` and the remaining `T - 4` coordinates!
    let S4 : Finset (Fin T) := Finset.univ.image (depIdx k)
    have hS4_card : S4.card = 4 := by
      rw [Finset.card_image_of_injective _ (hinj k), Finset.card_fin]
    let R := (Finset.univ : Finset (Fin T)) \ S4
    have hR_card : R.card = T - 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S4), Finset.card_fin, hS4_card]
    let Bad4 := (I ×ˢ I ×ˢ I ×ˢ I).filter (fun p : ℤ × ℤ × ℤ × ℤ =>
      ¬ (p.1 - p.2.2.2 ≠ 0 ∧ H ≤ K_d * (p.1 - p.2.2.2).natAbs ∧
          Nat.gcd (Int.gcd (p.1 - p.2.2.2) (p.2.1 - p.2.2.2)) (p.2.2.1 - p.2.2.2).natAbs ≤ K_g))
    let PR := Fintype.piFinset (fun _ : R => I)
    have hPR_card : PR.card = (2 * H + 1) ^ (T - 4) := by
      simp [PR, Fintype.card_piFinset, hIcard, hR_card]
    have hcard_eq : (Bk k).card ≤ Bad4.card * PR.card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn
        (fun v => ((v (depIdx k 0), v (depIdx k 1), v (depIdx k 2), v (depIdx k 3)),
          fun r : R => v r.1)) ?_ ?_
      · intro v hv
        have hvf := Finset.mem_filter.mp hv
        have hvP := Fintype.mem_piFinset.mp hvf.1
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨?_, hvf.2⟩,
          Fintype.mem_piFinset.mpr fun r => hvP r.1⟩
        exact Finset.mem_product.mpr ⟨hvP _, Finset.mem_product.mpr ⟨hvP _, Finset.mem_product.mpr ⟨hvP _, hvP _⟩⟩⟩
      · intro v₁ _ v₂ _ heq
        have h4 := congrArg Prod.fst heq
        have hR := congrArg Prod.snd heq
        ext t
        by_cases ht : t ∈ S4
        · rcases Finset.mem_image.mp ht with ⟨r, _, rfl⟩
          fin_cases r
          · exact congrArg Prod.fst h4
          · exact congrArg (fun p => p.2.1) h4
          · exact congrArg (fun p => p.2.2.1) h4
          · exact congrArg (fun p => p.2.2.2) h4
        · have htR : t ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩
          exact congrFun hR ⟨t, htR⟩
    have hpow_T : (((2 * H + 1 : ℕ) : ℝ) ^ T) =
        (((2 * H + 1 : ℕ) : ℝ) ^ 4) * (((2 * H + 1 : ℕ) : ℝ) ^ (T - 4)) := by
      rw [← pow_add]; congr 1; omega
    calc (((2 * H + 1 : ℕ) : ℝ) ^ T)⁻¹ * ((Bk k).card : ℝ)
        ≤ (((2 * H + 1 : ℕ) : ℝ) ^ T)⁻¹ * ((Bad4.card : ℝ) * (((2 * H + 1 : ℕ) : ℝ) ^ (T - 4))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : ((Bk k).card : ℝ) ≤ (Bad4.card : ℝ) * (PR.card : ℝ) := by exact_mod_cast hcard_eq
          rwa [hPR_card, Nat.cast_pow] at h1
      _ = (((2 * H + 1 : ℕ) : ℝ) ^ 4)⁻¹ * (Bad4.card : ℝ) := by
          rw [hpow_T]; have hne : ((2 * H + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp
      _ ≤ 1 / (K_d : ℝ) + 1 / (H : ℝ) + 8 / (K_g : ℝ) := bad_fourtuple_fraction hH hKd hKg
  have hcard_u : ((P.filter (fun v => ¬ GoodTuple H K_d K_g depIdx v)).card : ℝ) ≤
      ∑ k : Fin d_dep, ((Bk k).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc (((2 * H + 1 : ℕ) : ℝ) ^ T)⁻¹ * ((P.filter (fun v => ¬ GoodTuple H K_d K_g depIdx v)).card : ℝ)
      ≤ ∑ k : Fin d_dep, (((2 * H + 1 : ℕ) : ℝ) ^ T)⁻¹ * ((Bk k).card : ℝ) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hcard_u (by positivity)
    _ ≤ ∑ _k : Fin d_dep, (1 / (K_d : ℝ) + 1 / (H : ℝ) + 8 / (K_g : ℝ)) :=
        Finset.sum_le_sum fun k _ => hBk_bound k
    _ = (d_dep : ℝ) * (1 / (K_d : ℝ) + 1 / (H : ℝ) + 8 / (K_g : ℝ)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- **One-Variable Affine Concatenation Step (`affine_concat_step`)**:
    Given `s` active coordinates `(unifSymm (L_act j)).scale (A_act j * a + B_act j)` and
    `q` passive coordinates `L_pass u` with `2 ≤ s + q`, eliminates the averaging variable `a ∈ [-H, H]`
    at the cost of replacing each active length `L_act j` by `6 * H * L_act j` and replacing
    `A_act j * a + B_act j` by `A_act j`! -/
theorem affine_concat_step (s q : ℕ) (hsq : 2 ≤ s + q) :
    ∃ (d_dep d_pass exp C_A : ℕ)
      (depJ : Fin d_dep → Fin s)
      (passU : Fin d_pass → Fin q),
      2 ≤ d_dep + d_pass ∧ s ≤ d_dep ∧ (∀ u : Fin q, ∃ k : Fin d_pass, passU k = u) ∧ 1 ≤ exp ∧
      ∀ {N H K_d K_g : ℕ}, 1 ≤ N → 1 ≤ H → 1 ≤ K_d → 1 ≤ K_g →
        ∀ {A : ℝ}, 1 ≤ A →
        ∀ (L_act : Fin s → ℕ), (∀ j, 2 * H ≤ L_act j) →
        ∀ (A_act B_act : Fin s → ℤ) (L_pass : Fin q → DirWeight)
          {f : ℤ → ℂ}, SuppTriple N A f →
        (((2 * H + 1 : ℕ) : ℝ)⁻¹ *
          ∑ a ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            (N : ℝ)⁻¹ * boxPowR
              (Fin.append
                (fun j : Fin s => (DirWeight.unifSymm (L_act j)).scale (A_act j * a + B_act j))
                L_pass) f) ^ exp ≤
          A ^ C_A *
            ((80 * (K_d : ℝ) * (K_g : ℝ)) ^ (2 * d_dep) *
              ((N : ℝ)⁻¹ * boxPowR
                (Fin.append
                  (fun k : Fin d_dep => (DirWeight.unifSymm (6 * H * L_act (depJ k))).scale (A_act (depJ k)))
                  (fun u : Fin d_pass => L_pass (passU u))) f) +
            (d_dep : ℝ) * (1 / (K_d : ℝ) + 1 / (H : ℝ) + 8 / (K_g : ℝ))) := by
  obtain ⟨T, d_dep, d_pass, exp, C_A, depJ, depIdx, passU, hT, hexp, hinj, hsurj_d, hsurj_p, hcf⟩ :=
    concat_fourfold s q (by omega)
  have hge_d : s ≤ d_dep := by
    have h1 := Fintype.card_le_of_surjective depJ hsurj_d
    simpa using h1
  have hge_p : q ≤ d_pass := by
    have h1 := Fintype.card_le_of_surjective passU hsurj_p
    simpa using h1
  refine ⟨d_dep, d_pass, exp, C_A, depJ, passU, by omega, hge_d, hsurj_p, hexp, ?_⟩
  intro N H K_d K_g hN hH hKd hKg A hA L_act hL_act A_act B_act L_pass f hf
  set I := Finset.Icc (-(H : ℤ)) (H : ℤ)
  have hIcard : I.card = 2 * H + 1 := by rw [Int.card_Icc]; omega
  have hIne : I.Nonempty := ⟨0, Finset.mem_Icc.mpr (by omega)⟩
  let Hw : ℤ → Fin s → DirWeight := fun a j =>
    (DirWeight.unifSymm (L_act j)).scale (A_act j * a + B_act j)
  have hmain := hcf hN hA I hIne Hw L_pass hf
  rw [hIcard] at hmain
  refine hmain.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set P := Fintype.piFinset (fun _ : Fin T => I)
  let GoodP := P.filter (fun v => GoodTuple H K_d K_g depIdx v)
  let BadP := P.filter (fun v => ¬ GoodTuple H K_d K_g depIdx v)
  let term : (Fin T → ℤ) → ℝ := fun v =>
    (N : ℝ)⁻¹ * boxPowR
      (Fin.append
        (fun k : Fin d_dep =>
          ((Hw (v (depIdx k 0)) (depJ k)).sub (Hw (v (depIdx k 1)) (depJ k))).sub
          ((Hw (v (depIdx k 2)) (depJ k)).sub (Hw (v (depIdx k 3)) (depJ k))))
        (fun u : Fin d_pass => L_pass (passU u))) f
  have hsplit : ∑ v ∈ P, term v = ∑ v ∈ GoodP, term v + ∑ v ∈ BadP, term v :=
    (Finset.sum_filter_add_sum_filter_not P (fun v => GoodTuple H K_d K_g depIdx v) term).symm
  rw [hsplit, mul_add]
  obtain ⟨B_supp, hBcard, _, hBsupp⟩ := hf.2
  have hgood_bound : ∀ v ∈ GoodP,
      term v ≤ (80 * (K_d : ℝ) * (K_g : ℝ)) ^ (2 * d_dep) *
        ((N : ℝ)⁻¹ * boxPowR
          (Fin.append
            (fun k : Fin d_dep => (DirWeight.unifSymm (6 * H * L_act (depJ k))).scale (A_act (depJ k)))
            (fun u : Fin d_pass => L_pass (passU u))) f) := by
    intro v hv
    have hvP := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1
    have hvG := (Finset.mem_filter.mp hv).2
    let α_vec : Fin d_dep → DirWeight := fun k =>
      (DirWeight.unifSymm (6 * H * L_act (depJ k))).scale (A_act (depJ k))
    let β_vec : Fin d_dep → DirWeight := fun k =>
      (DirWeight.unifSymm (4 * L_act (depJ k))).scale (A_act (depJ k) * v (depIdx k 3) + B_act (depJ k))
    let dirac0 : DirWeight := DirWeight.unif {0} (Finset.singleton_nonempty 0)
    -- Enlarge active coords by `80 * K_d * K_g`, passive coords by `1`!
    let K_vec : Fin (d_dep + d_pass) → ℝ :=
      Fin.append (fun _ => 80 * (K_d : ℝ) * (K_g : ℝ)) (fun _ => 1)
    have hK_nn : ∀ i, 0 ≤ K_vec i := fun i => by
      cases i using Fin.addCases with
      | left _ => simp [K_vec]; positivity
      | right _ => simp [K_vec]
    have hdom_all : ∀ i z,
        (Fin.append
          (fun k : Fin d_dep =>
            ((Hw (v (depIdx k 0)) (depJ k)).sub (Hw (v (depIdx k 1)) (depJ k))).sub
            ((Hw (v (depIdx k 2)) (depJ k)).sub (Hw (v (depIdx k 3)) (depJ k))))
          (fun u : Fin d_pass => L_pass (passU u)) i).w z ≤
        K_vec i * (Fin.append (fun k => (α_vec k).add (β_vec k)) (fun u => L_pass (passU u)) i).w z := by
      intro i z
      cases i using Fin.addCases with
      | left k =>
        simp only [Fin.append_left, K_vec]
        obtain ⟨hd1, hKd_b, hKg_b⟩ := hvG k
        exact fourfold_weight_dom hH (hL_act (depJ k)) hKd hKg
          (A_act (depJ k)) (B_act (depJ k))
          (v (depIdx k 0)) (v (depIdx k 1)) (v (depIdx k 2)) (v (depIdx k 3))
          (hvP _) (hvP _) (hvP _) (hvP _) hd1 hKd_b hKg_b z
      | right u =>
        simp only [Fin.append_right, K_vec, one_mul, le_rfl]
    have hen := boxPowR_enlarge (by omega : 2 ≤ d_dep + d_pass) _ _ K_vec hK_nn hdom_all hBsupp
    have hprodK : (∏ i : Fin (d_dep + d_pass), (K_vec i) ^ 2) =
        (80 * (K_d : ℝ) * (K_g : ℝ)) ^ (2 * d_dep) := by
      rw [Fin.prod_univ_add]
      simp only [K_vec, Fin.append_left, Fin.append_right, one_pow, Finset.prod_const_one, mul_one,
        Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm 2 d_dep]
    -- Trim `β_vec` from active coordinates (using `boxPowR_trim_add` with `dirac0` on passive coordinates)!
    have hdirac_w : ∀ (ν : DirWeight) (z : ℤ), (ν.add dirac0).w z = ν.w z := by
      intro ν z
      apply Complex.ofReal_injective
      rw [DirWeight.w_eq_sum_ite, DirWeight.sum_add]
      simp only [dirac0, DirWeight.unif, Finset.sum_singleton, Finset.mem_singleton, ↓reduceIte,
        Finset.card_singleton, Nat.cast_one, div_one, Complex.ofReal_one, mul_one, add_zero]
      exact (DirWeight.w_eq_sum_ite ν z).symm
    have hfejer_dirac : ∀ (ν : DirWeight) (z : ℤ), (ν.add dirac0).fejer.w z = ν.fejer.w z := by
      intro ν z
      apply Complex.ofReal_injective
      rw [DirWeight.w_eq_sum_ite, DirWeight.w_eq_sum_ite]
      unfold DirWeight.fejer
      rw [DirWeight.sum_sub, DirWeight.sum_sub]
      have h1 : ∀ (μ₁ μ₂ : DirWeight) (g : ℤ → ℂ),
          (∀ t, μ₁.w t = μ₂.w t) →
          ∑ x ∈ μ₁.supp, (μ₁.w x : ℂ) * g x = ∑ x ∈ μ₂.supp, (μ₂.w x : ℂ) * g x := by
        intro μ₁ μ₂ g hw
        rw [← μ₁.sum_subset (Finset.subset_union_left (s₂ := μ₂.supp)),
            ← μ₂.sum_subset (Finset.subset_union_right (s₁ := μ₁.supp))]
        exact Finset.sum_congr rfl fun x _ => by rw [hw x]
      have hstep : ∀ x : ℤ,
          ∑ y ∈ (ν.add dirac0).supp, ((ν.add dirac0).w x : ℂ) * ((ν.add dirac0).w y : ℂ) *
            (if x - y = z then (1 : ℂ) else 0) =
          ((ν.add dirac0).w x : ℂ) * ∑ y ∈ ν.supp, (ν.w y : ℂ) * (if x - y = z then (1 : ℂ) else 0) := fun x => by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        exact h1 (ν.add dirac0) ν (fun y => if x - y = z then (1 : ℂ) else 0) (hdirac_w ν)
      simp_rw [hstep]
      rw [h1 (ν.add dirac0) ν (fun x => ∑ y ∈ ν.supp, (ν.w y : ℂ) * (if x - y = z then (1 : ℂ) else 0)) (hdirac_w ν)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    have hmid_eq :
        boxPowR (Fin.append (fun k => (α_vec k).add (β_vec k)) (fun u => L_pass (passU u))) f =
        boxPowR (fun i : Fin (d_dep + d_pass) =>
          (Fin.append α_vec (fun u => L_pass (passU u)) i).add
          (Fin.append β_vec (fun _ => dirac0) i)) f := by
      refine boxPowR_congr_fejer_w _ _ (fun i z => ?_) f
      cases i using Fin.addCases with
      | left k => simp only [Fin.append_left]
      | right u => simp only [Fin.append_right]; exact (hfejer_dirac _ z).symm
    have htrim := boxPowR_trim_add (by omega : 1 ≤ d_dep + d_pass)
      (Fin.append α_vec (fun u => L_pass (passU u))) (Fin.append β_vec (fun _ => dirac0)) hBsupp
    have hcomb :
        boxPowR
          (Fin.append
            (fun k : Fin d_dep =>
              ((Hw (v (depIdx k 0)) (depJ k)).sub (Hw (v (depIdx k 1)) (depJ k))).sub
              ((Hw (v (depIdx k 2)) (depJ k)).sub (Hw (v (depIdx k 3)) (depJ k))))
            (fun u : Fin d_pass => L_pass (passU u))) f ≤
        (80 * (K_d : ℝ) * (K_g : ℝ)) ^ (2 * d_dep) *
          boxPowR (Fin.append α_vec (fun u => L_pass (passU u))) f := by
      rw [hprodK] at hen
      exact hen.trans (mul_le_mul_of_nonneg_left ((le_of_eq hmid_eq).trans htrim) (by positivity))
    dsimp only [term]
    calc (N : ℝ)⁻¹ * boxPowR _ f
        ≤ (N : ℝ)⁻¹ * ((80 * (K_d : ℝ) * (K_g : ℝ)) ^ (2 * d_dep) *
            boxPowR (Fin.append α_vec (fun u => L_pass (passU u))) f) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = _ := by ring
  have hbad_bound : ∀ v ∈ BadP, term v ≤ 1 := by
    intro v _
    dsimp only [term]
    have hle := boxPowR_le_card_supp
      (Fin.append
        (fun k : Fin d_dep =>
          ((Hw (v (depIdx k 0)) (depJ k)).sub (Hw (v (depIdx k 1)) (depJ k))).sub
          ((Hw (v (depIdx k 2)) (depJ k)).sub (Hw (v (depIdx k 3)) (depJ k))))
        (fun u : Fin d_pass => L_pass (passU u))) hBsupp hf.1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (N : ℝ)⁻¹ * boxPowR _ f ≤ (N : ℝ)⁻¹ * (B_supp.card : ℝ) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hBcard) (by positivity)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hNpos)
  have hsum_good :
      (((2 * H + 1 : ℕ) : ℝ) ^ T)⁻¹ * ∑ v ∈ GoodP, term v ≤
      (80 * (K_d : ℝ) * (K_g : ℝ)) ^ (2 * d_dep) *
        ((N : ℝ)⁻¹ * boxPowR
          (Fin.append
            (fun k : Fin d_dep => (DirWeight.unifSymm (6 * H * L_act (depJ k))).scale (A_act (depJ k)))
            (fun u : Fin d_pass => L_pass (passU u))) f) := by
    have hGcard : (GoodP.card : ℝ) ≤ ((2 * H + 1 : ℕ) : ℝ) ^ T := by
      have hsubP : GoodP ⊆ P := Finset.filter_subset _ _
      have hPcard : P.card = (2 * H + 1) ^ T := by simp [P, Fintype.card_piFinset, hIcard]
      exact_mod_cast (Finset.card_le_card hsubP).trans_eq hPcard
    have hbox_nn : 0 ≤ (80 * (K_d : ℝ) * (K_g : ℝ)) ^ (2 * d_dep) *
        ((N : ℝ)⁻¹ * boxPowR
          (Fin.append
            (fun k : Fin d_dep => (DirWeight.unifSymm (6 * H * L_act (depJ k))).scale (A_act (depJ k)))
            (fun u : Fin d_pass => L_pass (passU u))) f) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (boxPowR_nonneg (by omega) _ hBsupp))
    calc (((2 * H + 1 : ℕ) : ℝ) ^ T)⁻¹ * ∑ v ∈ GoodP, term v
        ≤ (((2 * H + 1 : ℕ) : ℝ) ^ T)⁻¹ * ∑ _v ∈ GoodP,
            ((80 * (K_d : ℝ) * (K_g : ℝ)) ^ (2 * d_dep) *
              ((N : ℝ)⁻¹ * boxPowR
                (Fin.append
                  (fun k : Fin d_dep => (DirWeight.unifSymm (6 * H * L_act (depJ k))).scale (A_act (depJ k)))
                  (fun u : Fin d_pass => L_pass (passU u))) f)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hgood_bound) (by positivity)
      _ = ((((2 * H + 1 : ℕ) : ℝ) ^ T)⁻¹ * (GoodP.card : ℝ)) * _ := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right
          ((inv_mul_le_one₀ (by positivity)).mpr hGcard) hbox_nn
      _ = _ := one_mul _
  have hsum_bad :
      (((2 * H + 1 : ℕ) : ℝ) ^ T)⁻¹ * ∑ v ∈ BadP, term v ≤
      (d_dep : ℝ) * (1 / (K_d : ℝ) + 1 / (H : ℝ) + 8 / (K_g : ℝ)) := by
    calc (((2 * H + 1 : ℕ) : ℝ) ^ T)⁻¹ * ∑ v ∈ BadP, term v
        ≤ (((2 * H + 1 : ℕ) : ℝ) ^ T)⁻¹ * ∑ _v ∈ BadP, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbad_bound) (by positivity)
      _ = (((2 * H + 1 : ℕ) : ℝ) ^ T)⁻¹ * (BadP.card : ℝ) := by simp
      _ ≤ (d_dep : ℝ) * (1 / (K_d : ℝ) + 1 / (H : ℝ) + 8 / (K_g : ℝ)) :=
          good_tuple_fraction hH hKd hKg depIdx hinj
  exact add_le_add hsum_good hsum_bad

/-! ## Section 3: `MPoly` Last-Variable Peeling & `r`-Step `multilinear_box_concat` -/

/-- Partial derivative wrt the last variable of `p : MPoly d (r + 1)` (degree-1 coefficient). -/
def derivLast {d r : ℕ} (hd : 1 ≤ d) (p : MPoly d (r + 1)) : MPoly d r :=
  fun v => p (Fin.snoc (α := fun _ => Fin (d + 1)) v ⟨1, by omega⟩)

/-- Restriction setting the last variable of `p : MPoly d (r + 1)` to `0` (degree-0 coefficient). -/
def restrictLast {d r : ℕ} (p : MPoly d (r + 1)) : MPoly d r :=
  fun v => p (Fin.snoc (α := fun _ => Fin (d + 1)) v ⟨0, Nat.succ_pos d⟩)

lemma evalMPoly_peel_last {d r : ℕ} (hd : 1 ≤ d) {c : ℤ} {deg : ℕ} {p : MPoly d (r + 1)}
    (hp : IsPureMultilinearHomog c deg p) (h : Fin r → ℤ) (a : ℤ) :
    evalMPoly p (Fin.snoc (α := fun _ => ℤ) h a) =
      evalMPoly (derivLast hd p) h * a + evalMPoly (restrictLast p) h := by
  unfold evalMPoly derivLast restrictLast
  let E : (Fin (r + 1) → Fin (d + 1)) ≃ (Fin r → Fin (d + 1)) × Fin (d + 1) :=
    { toFun := fun u => (fun k => u (Fin.castSucc k), u (Fin.last r))
      invFun := fun q => Fin.snoc (α := fun _ => Fin (d + 1)) q.1 q.2
      left_inv := fun u => by
        ext k; cases k using Fin.lastCases with
        | last => simp [Fin.snoc_last]
        | cast j => simp [Fin.snoc_castSucc]
      right_inv := fun ⟨v, b⟩ => by ext <;> simp [Fin.snoc_castSucc, Fin.snoc_last] }
  rw [← Equiv.sum_comp E.symm, Fintype.sum_prod_type]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hsum_b : ∀ b : Fin (d + 1), b ≠ ⟨0, Nat.succ_pos d⟩ → b ≠ ⟨1, by omega⟩ →
      p (E.symm (v, b)) * ∏ k : Fin (r + 1), (Fin.snoc (α := fun _ => ℤ) h a k) ^ (E.symm (v, b) k).val = 0 := by
    intro b hb0 hb1
    have hp0 : p (E.symm (v, b)) = 0 := by
      by_contra hne
      have hle := (hp.2 _ hne).1 (Fin.last r)
      dsimp only [E, Equiv.coe_fn_symm_mk] at hle
      rw [Fin.snoc_last] at hle
      have h0 : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
      have h1 : b.val ≠ 1 := fun h => hb1 (Fin.ext h)
      omega
    rw [hp0, zero_mul]
  let b0 : Fin (d + 1) := ⟨0, Nat.succ_pos d⟩
  let b1 : Fin (d + 1) := ⟨1, by omega⟩
  have hb01 : b0 ≠ b1 := fun h => by have := congrArg Fin.val h; simp [b0, b1] at this
  have hsub2 : ({b0, b1} : Finset (Fin (d + 1))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub2 (fun b _ hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact hsum_b b hb.1 hb.2)]
  rw [Finset.sum_pair hb01]
  dsimp only [E, Equiv.coe_fn_symm_mk, b0, b1]
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, pow_zero, pow_one, mul_one]
  ring

lemma isPure_derivLast {d r : ℕ} (hd : 1 ≤ d) {c : ℤ} {deg : ℕ} {p : MPoly d (r + 1)}
    (hp : IsPureMultilinearHomog c deg p) (hne : derivLast hd p ≠ 0) :
    1 ≤ deg ∧ IsPureMultilinearHomog c (deg - 1) (derivLast hd p) := by
  have hex : ∃ v : Fin r → Fin (d + 1), derivLast hd p v ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨v₀, hv₀⟩ := hex
  have hsum₀ := (hp.2 _ hv₀).2.1
  rw [Fin.sum_univ_castSucc] at hsum₀
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at hsum₀
  have hdeg1 : 1 ≤ deg := by omega
  refine ⟨hdeg1, hne, fun v hv => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hp.2 _ hv
  rw [Fin.sum_univ_castSucc] at h2
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at h2
  refine ⟨fun k => ?_, by omega, h3⟩
  have hk := h1 (Fin.castSucc k)
  simpa only [Fin.snoc_castSucc] using hk

lemma isPure_restrictLast {d r : ℕ} (hd : 1 ≤ d) {c : ℤ} {deg : ℕ} {p : MPoly d (r + 1)}
    (hp : IsPureMultilinearHomog c deg p) (hzero : derivLast hd p = 0) :
    IsPureMultilinearHomog c deg (restrictLast p) := by
  have hne : restrictLast p ≠ 0 := by
    intro hr0
    apply hp.1
    ext u
    by_contra hu
    have hle := (hp.2 u hu).1 (Fin.last r)
    have hu_eq : u = Fin.snoc (α := fun _ => Fin (d + 1)) (fun k => u (Fin.castSucc k)) (u (Fin.last r)) := by
      ext k; cases k using Fin.lastCases with
      | last => simp [Fin.snoc_last]
      | cast j => simp [Fin.snoc_castSucc]
    by_cases h0 : (u (Fin.last r)).val = 0
    · have hl : u (Fin.last r) = ⟨0, Nat.succ_pos d⟩ := Fin.ext h0
      have := congrFun hr0 (fun k => u (Fin.castSucc k))
      dsimp only [restrictLast, Pi.zero_apply] at this
      rw [← hl, ← hu_eq] at this
      exact hu this
    · have hl : u (Fin.last r) = ⟨1, by omega⟩ := Fin.ext (by change (u (Fin.last r)).val = 1; omega)
      have := congrFun hzero (fun k => u (Fin.castSucc k))
      dsimp only [derivLast, Pi.zero_apply] at this
      rw [← hl, ← hu_eq] at this
      exact hu this
  refine ⟨hne, fun v hv => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hp.2 _ hv
  rw [Fin.sum_univ_castSucc] at h2
  simp only [Fin.snoc_last, Fin.snoc_castSucc, add_zero] at h2
  refine ⟨fun k => ?_, h2, h3⟩
  have hk := h1 (Fin.castSucc k)
  simpa only [Fin.snoc_castSucc] using hk

lemma isPure_zero_vars {d : ℕ} {c : ℤ} {deg : ℕ} {p : MPoly d 0}
    (hp : IsPureMultilinearHomog c deg p) :
    deg = 0 ∧ evalMPoly p Fin.elim0 ∣ c := by
  have hne : p Fin.elim0 ≠ 0 := by
    intro h0; apply hp.1; ext u
    have hu : u = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hu, h0]; rfl
  obtain ⟨_, h2, h3⟩ := hp.2 Fin.elim0 hne
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at h2
  refine ⟨h2.symm, ?_⟩
  unfold evalMPoly
  have huniv : (Finset.univ : Finset (Fin 0 → Fin (d + 1))) = {Fin.elim0} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact funext fun i => Fin.elim0 i
  rw [huniv, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, mul_one]; exact h3

private lemma pow_add_le_two_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (k : ℕ) :
    (u + v) ^ k ≤ 2 ^ k * (u ^ k + v ^ k) := by
  have h1 : u + v ≤ 2 * max u v := by
    have := le_max_left u v
    have := le_max_right u v
    linarith
  have h2 : (u + v) ^ k ≤ (2 * max u v) ^ k := pow_le_pow_left₀ (by linarith) h1 k
  rw [mul_pow] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv]; linarith [pow_nonneg hu k]
  · rw [max_eq_left hvu]; linarith [pow_nonneg hv k]

private def multiPermIn {s_act q_pass m q_ext : ℕ} (hsum : s_act + q_pass = m)
    (eP : Fin (s_act + q_pass) ≃ Fin m) :
    Fin (s_act + (q_pass + q_ext)) ≃ Fin (m + q_ext) where
  toFun := fun i =>
    if h1 : i.val < s_act then Fin.castAdd q_ext (eP (Fin.castAdd q_pass ⟨i.val, h1⟩))
    else if h2 : i.val < s_act + q_pass then Fin.castAdd q_ext (eP (Fin.natAdd s_act ⟨i.val - s_act, by omega⟩))
    else Fin.natAdd m ⟨i.val - (s_act + q_pass), by omega⟩
  invFun := fun i =>
    if h1 : i.val < m then ⟨(eP.symm ⟨i.val, h1⟩).val, by have := (eP.symm ⟨i.val, h1⟩).isLt; omega⟩
    else ⟨s_act + q_pass + (i.val - m), by omega⟩
  left_inv := fun i => by
    ext; dsimp only
    by_cases h1 : i.val < s_act
    · simp only [eq_true h1, ↓reduceDIte, Fin.val_castAdd]
      have hlt : (eP (Fin.castAdd q_pass ⟨i.val, h1⟩)).val < m := (eP _).isLt
      simp only [eq_true hlt, ↓reduceDIte]
      have harg : (⟨(eP (Fin.castAdd q_pass ⟨i.val, h1⟩)).val, hlt⟩ : Fin m) = eP (Fin.castAdd q_pass ⟨i.val, h1⟩) := rfl
      rw [harg, Equiv.symm_apply_apply]; simp
    · by_cases h2 : i.val < s_act + q_pass
      · simp only [eq_false h1, eq_true h2, ↓reduceDIte, Fin.val_castAdd]
        have hlt : (eP (Fin.natAdd s_act ⟨i.val - s_act, by omega⟩)).val < m := (eP _).isLt
        simp only [eq_true hlt, ↓reduceDIte]
        have harg : (⟨(eP (Fin.natAdd s_act ⟨i.val - s_act, by omega⟩)).val, hlt⟩ : Fin m) =
            eP (Fin.natAdd s_act ⟨i.val - s_act, by omega⟩) := rfl
        rw [harg, Equiv.symm_apply_apply]; simp; omega
      · simp only [eq_false h1, eq_false h2, ↓reduceDIte, Fin.val_natAdd]
        have hge : ¬ (m + (i.val - (s_act + q_pass)) < m) := by omega
        simp only [eq_false hge, ↓reduceDIte, Fin.val_mk]; omega
  right_inv := fun y => by
    let toF : Fin (s_act + (q_pass + q_ext)) → Fin (m + q_ext) := fun i =>
      if h1 : i.val < s_act then Fin.castAdd q_ext (eP (Fin.castAdd q_pass ⟨i.val, h1⟩))
      else if h2 : i.val < s_act + q_pass then Fin.castAdd q_ext (eP (Fin.natAdd s_act ⟨i.val - s_act, by omega⟩))
      else Fin.natAdd m ⟨i.val - (s_act + q_pass), by omega⟩
    let invF : Fin (m + q_ext) → Fin (s_act + (q_pass + q_ext)) := fun i =>
      if h1 : i.val < m then ⟨(eP.symm ⟨i.val, h1⟩).val, by have := (eP.symm ⟨i.val, h1⟩).isLt; omega⟩
      else ⟨s_act + q_pass + (i.val - m), by omega⟩
    have hleft : ∀ i, invF (toF i) = i := fun i => by
      ext; dsimp only [toF, invF]
      by_cases h1 : i.val < s_act
      · simp only [eq_true h1, ↓reduceDIte, Fin.val_castAdd]
        have hlt : (eP (Fin.castAdd q_pass ⟨i.val, h1⟩)).val < m := (eP _).isLt
        simp only [eq_true hlt, ↓reduceDIte]
        have harg : (⟨(eP (Fin.castAdd q_pass ⟨i.val, h1⟩)).val, hlt⟩ : Fin m) = eP (Fin.castAdd q_pass ⟨i.val, h1⟩) := rfl
        rw [harg, Equiv.symm_apply_apply]; simp
      · by_cases h2 : i.val < s_act + q_pass
        · simp only [eq_false h1, eq_true h2, ↓reduceDIte, Fin.val_castAdd]
          have hlt : (eP (Fin.natAdd s_act ⟨i.val - s_act, by omega⟩)).val < m := (eP _).isLt
          simp only [eq_true hlt, ↓reduceDIte]
          have harg : (⟨(eP (Fin.natAdd s_act ⟨i.val - s_act, by omega⟩)).val, hlt⟩ : Fin m) =
              eP (Fin.natAdd s_act ⟨i.val - s_act, by omega⟩) := rfl
          rw [harg, Equiv.symm_apply_apply]; simp; omega
        · simp only [eq_false h1, eq_false h2, ↓reduceDIte, Fin.val_natAdd]
          have hge : ¬ (m + (i.val - (s_act + q_pass)) < m) := by omega
          simp only [eq_false hge, ↓reduceDIte, Fin.val_mk]; omega
    have hbij : Function.Bijective toF :=
      (Fintype.bijective_iff_injective_and_card toF).mpr
        ⟨fun x₁ x₂ h => by rw [← hleft x₁, ← hleft x₂, h], by simp; omega⟩
    obtain ⟨x, rfl⟩ := hbij.surjective y
    exact congrArg toF (hleft x)

private def multiPermOut {d_dep d_pp q_ext_next d_pass : ℕ} (hsum : d_pp + q_ext_next = d_pass)
    (eU : Fin (d_pp + q_ext_next) ≃ Fin d_pass) :
    Fin ((d_dep + d_pp) + q_ext_next) ≃ Fin (d_dep + d_pass) where
  toFun := fun i =>
    if h1 : i.val < d_dep then Fin.castAdd d_pass ⟨i.val, h1⟩
    else if h2 : i.val < d_dep + d_pp then Fin.natAdd d_dep (eU (Fin.castAdd q_ext_next ⟨i.val - d_dep, by omega⟩))
    else Fin.natAdd d_dep (eU (Fin.natAdd d_pp ⟨i.val - (d_dep + d_pp), by omega⟩))
  invFun := fun i =>
    if h1 : i.val < d_dep then ⟨i.val, by omega⟩
    else ⟨d_dep + (eU.symm ⟨i.val - d_dep, by omega⟩).val, by have := (eU.symm ⟨i.val - d_dep, by omega⟩).isLt; omega⟩
  left_inv := fun i => by
    ext; dsimp only
    by_cases h1 : i.val < d_dep
    · simp only [eq_true h1, ↓reduceDIte, Fin.val_castAdd, Fin.val_mk]
    · by_cases h2 : i.val < d_dep + d_pp
      · simp only [eq_false h1, eq_true h2, ↓reduceDIte, Fin.val_natAdd]
        have hge : ¬ (d_dep + (eU (Fin.castAdd q_ext_next ⟨i.val - d_dep, by omega⟩)).val < d_dep) := by omega
        simp only [eq_false hge, ↓reduceDIte, Fin.val_mk]
        have harg : (⟨d_dep + (eU (Fin.castAdd q_ext_next ⟨i.val - d_dep, by omega⟩)).val - d_dep, by omega⟩ : Fin d_pass) =
            eU (Fin.castAdd q_ext_next ⟨i.val - d_dep, by omega⟩) := by ext; simp
        rw [harg, Equiv.symm_apply_apply]; simp; omega
      · simp only [eq_false h1, eq_false h2, ↓reduceDIte, Fin.val_natAdd]
        have hge : ¬ (d_dep + (eU (Fin.natAdd d_pp ⟨i.val - (d_dep + d_pp), by omega⟩)).val < d_dep) := by omega
        simp only [eq_false hge, ↓reduceDIte, Fin.val_mk]
        have harg : (⟨d_dep + (eU (Fin.natAdd d_pp ⟨i.val - (d_dep + d_pp), by omega⟩)).val - d_dep, by omega⟩ : Fin d_pass) =
            eU (Fin.natAdd d_pp ⟨i.val - (d_dep + d_pp), by omega⟩) := by ext; simp
        rw [harg, Equiv.symm_apply_apply]; simp; omega
  right_inv := fun y => by
    let toF : Fin ((d_dep + d_pp) + q_ext_next) → Fin (d_dep + d_pass) := fun i =>
      if h1 : i.val < d_dep then Fin.castAdd d_pass ⟨i.val, h1⟩
      else if h2 : i.val < d_dep + d_pp then Fin.natAdd d_dep (eU (Fin.castAdd q_ext_next ⟨i.val - d_dep, by omega⟩))
      else Fin.natAdd d_dep (eU (Fin.natAdd d_pp ⟨i.val - (d_dep + d_pp), by omega⟩))
    let invF : Fin (d_dep + d_pass) → Fin ((d_dep + d_pp) + q_ext_next) := fun i =>
      if h1 : i.val < d_dep then ⟨i.val, by omega⟩
      else ⟨d_dep + (eU.symm ⟨i.val - d_dep, by omega⟩).val, by have := (eU.symm ⟨i.val - d_dep, by omega⟩).isLt; omega⟩
    have hleft : ∀ i, invF (toF i) = i := fun i => by
      ext; dsimp only [toF, invF]
      by_cases h1 : i.val < d_dep
      · simp only [eq_true h1, ↓reduceDIte, Fin.val_castAdd, Fin.val_mk]
      · by_cases h2 : i.val < d_dep + d_pp
        · simp only [eq_false h1, eq_true h2, ↓reduceDIte, Fin.val_natAdd]
          have hge : ¬ (d_dep + (eU (Fin.castAdd q_ext_next ⟨i.val - d_dep, by omega⟩)).val < d_dep) := by omega
          simp only [eq_false hge, ↓reduceDIte, Fin.val_mk]
          have harg : (⟨d_dep + (eU (Fin.castAdd q_ext_next ⟨i.val - d_dep, by omega⟩)).val - d_dep, by omega⟩ : Fin d_pass) =
              eU (Fin.castAdd q_ext_next ⟨i.val - d_dep, by omega⟩) := by ext; simp
          rw [harg, Equiv.symm_apply_apply]; simp; omega
        · simp only [eq_false h1, eq_false h2, ↓reduceDIte, Fin.val_natAdd]
          have hge : ¬ (d_dep + (eU (Fin.natAdd d_pp ⟨i.val - (d_dep + d_pp), by omega⟩)).val < d_dep) := by omega
          simp only [eq_false hge, ↓reduceDIte, Fin.val_mk]
          have harg : (⟨d_dep + (eU (Fin.natAdd d_pp ⟨i.val - (d_dep + d_pp), by omega⟩)).val - d_dep, by omega⟩ : Fin d_pass) =
              eU (Fin.natAdd d_pp ⟨i.val - (d_dep + d_pp), by omega⟩) := by ext; simp
          rw [harg, Equiv.symm_apply_apply]; simp; omega
    have hbij : Function.Bijective toF :=
      (Fintype.bijective_iff_injective_and_card toF).mpr
        ⟨fun x₁ x₂ h => by rw [← hleft x₁, ← hleft x₂, h], by simp; omega⟩
    obtain ⟨x, rfl⟩ := hbij.surjective y
    exact congrArg toF (hleft x)

/-- **Multi-Variable Quantitative Box-Norm Concatenation (`multilinear_box_concat`, Peluse Thm 3.7)**:
    For ANY `r` variables, `m ≥ 1` pure multilinear homogeneous polynomials `p k : MPoly d r` of
    degrees `e k ≤ d - 1` and common multiple of the nonzero coefficients `C_lead`, plus `q_ext` passive copies of
    an arbitrary `ν_pass : DirWeight` (`2 ≤ m + q_ext`), concatenates ALL `r` variables into
    `s_out ≥ 1` copies of `(DirWeight.unifSymm ((6 * H) ^ (d - 1) * L₀)).scale C_lead` appended
    with `q_out` copies of `ν_pass` (`2 ≤ s_out + q_out`)! -/
theorem multilinear_box_concat {d : ℕ} (hd : 1 ≤ d) :
    ∀ (r m q_ext : ℕ), 1 ≤ m → 2 ≤ m + q_ext → ∀ (C_lead : ℤ) (p : Fin m → MPoly d r) (e : Fin m → ℕ),
      (∀ k : Fin m, e k ≤ d - 1) →
      (∀ k : Fin m, IsPureMultilinearHomog C_lead (e k) (p k)) →
      ∃ (s_out q_out exp C_A C_M C_H : ℕ) (C_main C_err : ℝ) (steps : Fin s_out → ℤ),
        (∀ i, steps i ∣ C_lead) ∧ 1 ≤ s_out ∧ 2 ≤ s_out + q_out ∧ 1 ≤ exp ∧ 1 ≤ C_main ∧ 1 ≤ C_err ∧
        ∀ {N H L₀ M_cut : ℕ},
          1 ≤ N → 1 ≤ H → 2 * H ≤ L₀ → 1 ≤ M_cut →
          ∀ {A : ℝ}, 1 ≤ A →
          ∀ (ν_pass : DirWeight) {f : ℤ → ℂ}, SuppTriple N A f →
          ((((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ *
            ∑ h ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(H : ℤ)) H),
              (N : ℝ)⁻¹ * boxPowR
                (Fin.append
                  (fun k : Fin m =>
                    (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e k) * L₀)).scale (evalMPoly (p k) h))
                  (fun _ : Fin q_ext => ν_pass))
                f) ^ exp ≤
            A ^ C_A *
              (C_main * (M_cut : ℝ) ^ C_M *
                ((N : ℝ)⁻¹ * boxPowR
                  (Fin.append
                    (fun idx : Fin s_out =>
                      (DirWeight.unifSymm ((6 * H) ^ (d - 1) * L₀)).scale (steps idx))
                    (fun _ : Fin q_out => ν_pass)) f) +
              C_err * ((M_cut : ℝ)⁻¹ + (M_cut : ℝ) ^ C_H * (H : ℝ)⁻¹))
  | 0, m, q_ext, hm1, hm2, C_lead, p, e, _he, hp => by
    refine ⟨m, q_ext, 1, 0, 0, 0, 1, 1, (fun k => evalMPoly (p k) Fin.elim0), fun k => (isPure_zero_vars (hp k)).2, hm1, hm2, le_rfl, le_rfl, le_rfl, ?_⟩
    intro N H L₀ M_cut hN hH hHL₀ hM A hA ν_pass f hf
    have hpi0 : Fintype.piFinset (fun _ : Fin 0 => Finset.Icc (-(H : ℤ)) H) = {Fin.elim0} := by
      ext v; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext (fun i => Fin.elim0 i), fun _ i => Fin.elim0 i⟩
    rw [hpi0, Finset.sum_singleton]
    simp only [pow_zero, inv_one, one_mul, pow_one]
    have hdir : (fun k : Fin m =>
        (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e k) * L₀)).scale (evalMPoly (p k) Fin.elim0)) =
        fun k : Fin m => (DirWeight.unifSymm ((6 * H) ^ (d - 1) * L₀)).scale (evalMPoly (p k) Fin.elim0) := by
      ext k
      obtain ⟨he0, hval⟩ := isPure_zero_vars (hp k)
      rw [he0, Nat.sub_zero]
    rw [hdir]
    have hnn : (0 : ℝ) ≤ (M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹ := by positivity
    linarith
  | r + 1, m, q_ext, hm1, hm2, C_lead, p, e, he, hp => by
    -- Partition `Fin m` into active (`derivLast hd (p k) ≠ 0`) and passive (`derivLast hd (p k) = 0`)!
    let actList : List (Fin m) := (List.finRange m).filter (fun k => decide (derivLast hd (p k) ≠ 0))
    let passList : List (Fin m) := (List.finRange m).filter (fun k => decide (derivLast hd (p k) = 0))
    let s_act := actList.length
    let q_pass := passList.length
    have hpart : s_act + q_pass = m ∧
        ∃ eP : Fin (s_act + q_pass) ≃ Fin m,
          (∀ j : Fin s_act, eP (Fin.castAdd q_pass j) = actList.get j) ∧
          (∀ u : Fin q_pass, eP (Fin.natAdd s_act u) = passList.get u) := by
      have hna : actList.Nodup := (List.nodup_finRange m).filter _
      have hnp : passList.Nodup := (List.nodup_finRange m).filter _
      have hdisj : ∀ a ∈ actList, ∀ b ∈ passList, a ≠ b := by
        intro a ha b hb hab; subst hab
        have h1 := of_decide_eq_true (List.mem_filter.mp ha).2
        have h2 := of_decide_eq_true (List.mem_filter.mp hb).2
        exact h1 h2
      have hnodup : (actList ++ passList).Nodup := List.nodup_append.mpr ⟨hna, hnp, hdisj⟩
      have hmem : ∀ x : Fin m, x ∈ actList ++ passList := fun x => by
        rw [List.mem_append]
        by_cases h0 : derivLast hd (p x) = 0
        · exact Or.inr (List.mem_filter.mpr ⟨List.mem_finRange x, by simp [h0]⟩)
        · exact Or.inl (List.mem_filter.mpr ⟨List.mem_finRange x, by simp [h0]⟩)
      have hlen : (actList ++ passList).length = m := by
        have hperm : (actList ++ passList).Perm (List.finRange m) :=
          (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange m)).mpr
            fun x => ⟨fun _ => List.mem_finRange x, fun _ => hmem x⟩
        simpa using hperm.length_eq
      have hsum : s_act + q_pass = m := by simpa [s_act, q_pass] using hlen
      let fn : Fin (s_act + q_pass) → Fin m := fun x =>
        (actList ++ passList).get ⟨x.val, by rw [List.length_append]; exact x.isLt⟩
      have hinj : Function.Injective fn := fun x₁ x₂ h =>
        Fin.ext (by simpa using congrArg Fin.val ((List.Nodup.get_inj_iff hnodup).mp h))
      have hbij : Function.Bijective fn :=
        (Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, by simp [hsum]⟩
      refine ⟨hsum, Equiv.ofBijective fn hbij, ?_, ?_⟩
      · intro j; change (actList ++ passList).get ⟨j.val, _⟩ = actList.get j
        exact List.getElem_append_left j.isLt
      · intro u; change (actList ++ passList).get ⟨s_act + u.val, _⟩ = passList.get u
        simp [s_act]
    obtain ⟨hsum_part, eP, heP_a, heP_p⟩ := hpart
    -- Apply `affine_concat_step` to `s_act` active and `q_pass + q_ext` passive coordinates!
    obtain ⟨d_dep, d_pass, exp₁, C_A1, depJ, passU, hge2, hge_sact, hsurj_pass, hexp₁, haff⟩ :=
      affine_concat_step s_act (q_pass + q_ext) (by omega)
    -- Split `Fin d_pass` into polynomial passives (`(passU u).val < q_pass`) and `ν_pass` passives!
    let ppList : List (Fin d_pass) := (List.finRange d_pass).filter (fun u => decide ((passU u).val < q_pass))
    let peList : List (Fin d_pass) := (List.finRange d_pass).filter (fun u => decide (q_pass ≤ (passU u).val))
    let d_pp := ppList.length
    let q_ext_next := peList.length
    have hpartU : d_pp + q_ext_next = d_pass ∧
        ∃ eU : Fin (d_pp + q_ext_next) ≃ Fin d_pass,
          (∀ j : Fin d_pp, eU (Fin.castAdd q_ext_next j) = ppList.get j) ∧
          (∀ u : Fin q_ext_next, eU (Fin.natAdd d_pp u) = peList.get u) := by
      have hna : ppList.Nodup := (List.nodup_finRange d_pass).filter _
      have hnp : peList.Nodup := (List.nodup_finRange d_pass).filter _
      have hdisj : ∀ a ∈ ppList, ∀ b ∈ peList, a ≠ b := by
        intro a ha b hb hab; subst hab
        have h1 := of_decide_eq_true (List.mem_filter.mp ha).2
        have h2 := of_decide_eq_true (List.mem_filter.mp hb).2
        omega
      have hnodup : (ppList ++ peList).Nodup := List.nodup_append.mpr ⟨hna, hnp, hdisj⟩
      have hmem : ∀ x : Fin d_pass, x ∈ ppList ++ peList := fun x => by
        rw [List.mem_append]
        by_cases h0 : (passU x).val < q_pass
        · exact Or.inl (List.mem_filter.mpr ⟨List.mem_finRange x, by simp [h0]⟩)
        · exact Or.inr (List.mem_filter.mpr ⟨List.mem_finRange x, by simp [show q_pass ≤ (passU x).val by omega]⟩)
      have hlen : (ppList ++ peList).length = d_pass := by
        have hperm : (ppList ++ peList).Perm (List.finRange d_pass) :=
          (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange d_pass)).mpr
            fun x => ⟨fun _ => List.mem_finRange x, fun _ => hmem x⟩
        simpa using hperm.length_eq
      have hsum : d_pp + q_ext_next = d_pass := by simpa [d_pp, q_ext_next] using hlen
      let fn : Fin (d_pp + q_ext_next) → Fin d_pass := fun x =>
        (ppList ++ peList).get ⟨x.val, by rw [List.length_append]; exact x.isLt⟩
      have hinj : Function.Injective fn := fun x₁ x₂ h =>
        Fin.ext (by simpa using congrArg Fin.val ((List.Nodup.get_inj_iff hnodup).mp h))
      have hbij : Function.Bijective fn :=
        (Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, by simp [hsum]⟩
      refine ⟨hsum, Equiv.ofBijective fn hbij, ?_, ?_⟩
      · intro j; change (ppList ++ peList).get ⟨j.val, _⟩ = ppList.get j
        exact List.getElem_append_left j.isLt
      · intro u; change (ppList ++ peList).get ⟨d_pp + u.val, _⟩ = peList.get u
        simp [d_pp]
    obtain ⟨hsum_U, eU, heU_p, heU_e⟩ := hpartU
    have hm_next_pos : 1 ≤ d_dep + d_pp := by
      by_cases hs0 : 1 ≤ s_act
      · omega
      · have hqp : 1 ≤ q_pass := by omega
        obtain ⟨k, hk⟩ := hsurj_pass ⟨0, by omega⟩
        have hmem : k ∈ ppList := List.mem_filter.mpr ⟨List.mem_finRange k, by
          simp only [hk, decide_eq_true_eq]; omega⟩
        have hlen_pos : 0 < d_pp := List.length_pos_of_mem hmem
        omega
    let p_next : Fin (d_dep + d_pp) → MPoly d r :=
      Fin.append
        (fun k : Fin d_dep => derivLast hd (p (actList.get (depJ k))))
        (fun u : Fin d_pp =>
          have hlt : (passU (ppList.get u)).val < q_pass :=
            of_decide_eq_true (List.mem_filter.mp (List.get_mem _ u)).2
          restrictLast (p (passList.get ⟨(passU (ppList.get u)).val, hlt⟩)))
    let e_next : Fin (d_dep + d_pp) → ℕ :=
      Fin.append
        (fun k : Fin d_dep => e (actList.get (depJ k)) - 1)
        (fun u : Fin d_pp =>
          have hlt : (passU (ppList.get u)).val < q_pass :=
            of_decide_eq_true (List.mem_filter.mp (List.get_mem _ u)).2
          e (passList.get ⟨(passU (ppList.get u)).val, hlt⟩))
    have he_next : ∀ k : Fin (d_dep + d_pp), e_next k ≤ d - 1 := fun k => by
      cases k using Fin.addCases with
      | left j => simp only [e_next, Fin.append_left]; exact (Nat.sub_le _ 1).trans (he _)
      | right u => simp only [e_next, Fin.append_right]; exact he _
    have hp_next : ∀ k : Fin (d_dep + d_pp), IsPureMultilinearHomog C_lead (e_next k) (p_next k) := fun k => by
      cases k using Fin.addCases with
      | left j =>
        simp only [e_next, p_next, Fin.append_left]
        have hne := of_decide_eq_true (List.mem_filter.mp (List.get_mem _ (depJ j))).2
        exact (isPure_derivLast hd (hp _) hne).2
      | right u =>
        simp only [e_next, p_next, Fin.append_right]
        have hlt : (passU (ppList.get u)).val < q_pass :=
          of_decide_eq_true (List.mem_filter.mp (List.get_mem _ u)).2
        have h0 := of_decide_eq_true (List.mem_filter.mp (List.get_mem _ (⟨(passU (ppList.get u)).val, hlt⟩ : Fin q_pass))).2
        exact isPure_restrictLast hd (hp _) h0
    -- Apply IH for `r` variables!
    obtain ⟨s_out, q_out, exp₂, C_A2, C_M2, C_H2, C_main2, C_err2, steps, hsteps, hs_out, hsq_out, hexp₂, hCm2, hCe2, hIH⟩ :=
      multilinear_box_concat hd r (d_dep + d_pp) q_ext_next hm_next_pos (by omega) C_lead p_next e_next he_next hp_next
    -- Exponent `P_pow` so that `M_cut^(4 * d_dep * exp₂)` cancels cleanly against `(M_cut ^ P_pow)⁻¹`!
    let P_pow : ℕ := 4 * d_dep * exp₂ + 1
    let C_A_tot : ℕ := C_A1 * exp₂ + C_A2
    let C_M_tot : ℕ := 4 * d_dep * exp₂ + P_pow * C_M2
    let C_H_tot : ℕ := 4 * d_dep * exp₂ + P_pow * C_H2
    let C_main_tot : ℝ := 2 ^ exp₂ * (80 : ℝ) ^ (2 * d_dep * exp₂) * C_main2
    let C_err_tot : ℝ :=
      2 ^ exp₂ * (80 : ℝ) ^ (2 * d_dep * exp₂) * C_err2 +
      2 ^ exp₂ * (10 * (d_dep : ℝ)) ^ exp₂ * 2 ^ exp₂
    have hCm_tot : 1 ≤ C_main_tot := by
      have h2 : (1 : ℝ) ≤ 2 ^ exp₂ := one_le_pow₀ (by norm_num)
      have h80 : (1 : ℝ) ≤ (80 : ℝ) ^ (2 * d_dep * exp₂) := one_le_pow₀ (by norm_num)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 h80) hCm2
    have hCe_tot : 1 ≤ C_err_tot := by
      have h1 : (1 : ℝ) ≤ 2 ^ exp₂ * (80 : ℝ) ^ (2 * d_dep * exp₂) * C_err2 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))) hCe2
      have h2 : (0 : ℝ) ≤ 2 ^ exp₂ * (10 * (d_dep : ℝ)) ^ exp₂ * 2 ^ exp₂ := by positivity
      linarith
    refine ⟨s_out, q_out, exp₁ * exp₂, C_A_tot, C_M_tot, C_H_tot, C_main_tot, C_err_tot, steps, hsteps,
      hs_out, hsq_out, Nat.mul_pos hexp₁ hexp₂, hCm_tot, hCe_tot, ?_⟩
    intro N H L₀ M_cut hN hH hHL₀ hM A hA ν_pass f hf
    set I := Finset.Icc (-(H : ℤ)) (H : ℤ)
    have hIcard : I.card = 2 * H + 1 := by rw [Int.card_Icc]; omega
    set P_r := Fintype.piFinset (fun _ : Fin r => I)
    have hPr_card : P_r.card = (2 * H + 1) ^ r := by simp [P_r, Fintype.card_piFinset, hIcard]
    obtain ⟨B_supp, _, _, hBsupp⟩ := hf.2
    -- Split `∑ v ∈ I^(r+1)` into `∑ h ∈ I^r, ∑ a ∈ I` via `Fin.snoc`!
    let Es : (Fin (r + 1) → ℤ) ≃ (Fin r → ℤ) × ℤ :=
      { toFun := fun v => (fun k => v (Fin.castSucc k), v (Fin.last r))
        invFun := fun q => Fin.snoc (α := fun _ => ℤ) q.1 q.2
        left_inv := fun v => by
          ext k; cases k using Fin.lastCases with
          | last => simp [Fin.snoc_last]
          | cast j => simp [Fin.snoc_castSucc]
        right_inv := fun ⟨h, a⟩ => by ext <;> simp [Fin.snoc_castSucc, Fin.snoc_last] }
    have hpi_split : Fintype.piFinset (fun _ : Fin (r + 1) => I) = (P_r ×ˢ I).map Es.symm.toEmbedding := by
      ext v
      simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply, P_r]
      constructor
      · intro hv
        exact ⟨(fun k => v (Fin.castSucc k), v (Fin.last r)),
          ⟨fun k => hv _, hv _⟩, Es.left_inv v⟩
      · rintro ⟨⟨h, a⟩, ⟨hh, ha⟩, rfl⟩ k
        dsimp only [Es, Equiv.coe_fn_symm_mk]
        cases k using Fin.lastCases with
        | last => simpa [Fin.snoc_last] using ha
        | cast j => simpa [Fin.snoc_castSucc] using hh j
    let G_inner : (Fin r → ℤ) → ℝ := fun h =>
      ((2 * H + 1 : ℕ) : ℝ)⁻¹ * ∑ a ∈ I, (N : ℝ)⁻¹ * boxPowR
        (Fin.append
          (fun k : Fin m =>
            (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e k) * L₀)).scale
              (evalMPoly (p k) (Fin.snoc (α := fun _ => ℤ) h a)))
          (fun _ : Fin q_ext => ν_pass)) f
    have hsplit_avg :
        (((2 * H + 1 : ℕ) : ℝ) ^ (r + 1))⁻¹ *
          ∑ v ∈ Fintype.piFinset (fun _ : Fin (r + 1) => I),
            (N : ℝ)⁻¹ * boxPowR
              (Fin.append
                (fun k : Fin m =>
                  (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e k) * L₀)).scale (evalMPoly (p k) v))
                (fun _ : Fin q_ext => ν_pass)) f =
        (((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ * ∑ h ∈ P_r, G_inner h := by
      rw [hpi_split, Finset.sum_map, Finset.sum_product]
      have hpow : (((2 * H + 1 : ℕ) : ℝ) ^ (r + 1))⁻¹ =
          (((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ * ((2 * H + 1 : ℕ) : ℝ)⁻¹ := by
        rw [pow_succ, mul_inv]
      rw [hpow, mul_assoc, Finset.mul_sum]
      congr 1
    have hG_nn : ∀ h ∈ P_r, 0 ≤ G_inner h := fun h _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ =>
        mul_nonneg (by positivity) (boxPowR_nonneg (by omega) _ hBsupp))
    -- Apply Jensen `sum_mul_pow_le_of_prob` to pull `^ exp₁` inside `∑ h ∈ P_r`!
    have hJ1 :
        ((((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ * ∑ h ∈ P_r, G_inner h) ^ exp₁ ≤
        (((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ * ∑ h ∈ P_r, (G_inner h) ^ exp₁ := by
      have hW_sum : ∑ _h ∈ P_r, (((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, hPr_card, Nat.cast_pow,
          mul_inv_cancel₀ (by positivity)]
      have hj := sum_mul_pow_le_of_prob P_r (fun _ => (((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹)
        (fun _ _ => by positivity) hW_sum G_inner hG_nn exp₁
      simpa only [← Finset.mul_sum] using hj
    -- Helper index equivalences for input and output of `affine_concat_step`!
    let eIn : Fin (s_act + (q_pass + q_ext)) ≃ Fin (m + q_ext) := multiPermIn hsum_part eP
    let eOut : Fin ((d_dep + d_pp) + q_ext_next) ≃ Fin (d_dep + d_pass) := multiPermOut hsum_U eU
    -- Apply `haff` pointwise for each `h ∈ P_r`!
    have hpt_aff : ∀ h ∈ P_r,
        (G_inner h) ^ exp₁ ≤
          A ^ C_A1 *
            ((80 * (M_cut : ℝ) * (M_cut : ℝ)) ^ (2 * d_dep) *
              ((N : ℝ)⁻¹ * boxPowR
                (Fin.append
                  (fun k : Fin (d_dep + d_pp) =>
                    (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e_next k) * L₀)).scale
                      (evalMPoly (p_next k) h))
                  (fun _ : Fin q_ext_next => ν_pass)) f) +
            (d_dep : ℝ) * (1 / (M_cut : ℝ) + 1 / (H : ℝ) + 8 / (M_cut : ℝ))) := by
      intro h _
      let L_act : Fin s_act → ℕ := fun j => (6 * H) ^ ((d - 1) - e (actList.get j)) * L₀
      have hL_act : ∀ j : Fin s_act, 2 * H ≤ L_act j := fun j =>
        hHL₀.trans (Nat.le_mul_of_pos_left L₀ (Nat.pow_pos (by omega)))
      let A_act : Fin s_act → ℤ := fun j => evalMPoly (derivLast hd (p (actList.get j))) h
      let B_act : Fin s_act → ℤ := fun j => evalMPoly (restrictLast (p (actList.get j))) h
      let L_pass : Fin (q_pass + q_ext) → DirWeight :=
        Fin.append
          (fun u : Fin q_pass =>
            (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e (passList.get u)) * L₀)).scale
              (evalMPoly (restrictLast (p (passList.get u))) h))
          (fun _ : Fin q_ext => ν_pass)
      have hG_eq : G_inner h =
          ((2 * H + 1 : ℕ) : ℝ)⁻¹ * ∑ a ∈ I, (N : ℝ)⁻¹ *
            boxPowR (Fin.append (fun j => (DirWeight.unifSymm (L_act j)).scale (A_act j * a + B_act j)) L_pass) f := by
        dsimp only [G_inner]
        refine congrArg (((2 * H + 1 : ℕ) : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun a _ =>
          congrArg ((N : ℝ)⁻¹ * ·) ?_)
        have hcomp :
            Fin.append (fun j => (DirWeight.unifSymm (L_act j)).scale (A_act j * a + B_act j)) L_pass =
            (Fin.append
              (fun k : Fin m =>
                (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e k) * L₀)).scale
                  (evalMPoly (p k) (Fin.snoc (α := fun _ => ℤ) h a)))
              (fun _ : Fin q_ext => ν_pass)) ∘ eIn := by
          ext i
          dsimp only [Function.comp_apply, eIn, multiPermIn, Equiv.coe_fn_mk]
          by_cases h1 : i.val < s_act
          · simp only [eq_true h1, ↓reduceDIte]
            have hi : i = Fin.castAdd (q_pass + q_ext) ⟨i.val, h1⟩ := by ext; rfl
            conv_lhs => rw [hi]
            rw [Fin.append_left, Fin.append_left, heP_a, evalMPoly_peel_last hd (hp _)]
          · by_cases h2 : i.val < s_act + q_pass
            · simp only [eq_false h1, eq_true h2, ↓reduceDIte]
              let u : Fin q_pass := ⟨i.val - s_act, by omega⟩
              have hi : i = Fin.natAdd s_act (Fin.castAdd q_ext u) := by ext; simp [u]; omega
              conv_lhs => rw [hi]
              rw [Fin.append_right, Fin.append_left, heP_p u, evalMPoly_peel_last hd (hp _)]
              simp only [L_pass, Fin.append_left]
              have h0 := of_decide_eq_true (List.mem_filter.mp (List.get_mem _ u)).2
              rw [h0, evalMPoly_zero, zero_mul, zero_add]
            · simp only [eq_false h1, eq_false h2, ↓reduceDIte]
              let u : Fin q_ext := ⟨i.val - (s_act + q_pass), by omega⟩
              have hi : i = Fin.natAdd s_act (Fin.natAdd q_pass u) := by ext; simp [u]; omega
              conv_lhs => rw [hi]
              rw [Fin.append_right, Fin.append_right]
              simp only [L_pass, Fin.append_right]
        exact (boxPowR_equiv eIn _ f).symm.trans (congrArg (fun ν => boxPowR ν f) hcomp.symm)
      rw [hG_eq]
      have h1 := haff hN hH hM hM hA L_act hL_act A_act B_act L_pass hf
      refine h1.trans (le_of_eq ?_)
      refine congrArg (A ^ C_A1 * ·) (congrArg (· + (d_dep : ℝ) * (1 / (M_cut : ℝ) + 1 / (H : ℝ) + 8 / (M_cut : ℝ)))
        (congrArg ((80 * (M_cut : ℝ) * (M_cut : ℝ)) ^ (2 * d_dep) * ·) (congrArg ((N : ℝ)⁻¹ * ·) ?_)))
      have hcomp_out :
          Fin.append
            (fun k : Fin (d_dep + d_pp) =>
              (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e_next k) * L₀)).scale
                (evalMPoly (p_next k) h))
            (fun _ : Fin q_ext_next => ν_pass) =
          (Fin.append
            (fun k : Fin d_dep => (DirWeight.unifSymm (6 * H * L_act (depJ k))).scale (A_act (depJ k)))
            (fun u : Fin d_pass => L_pass (passU u))) ∘ eOut := by
        ext i
        dsimp only [Function.comp_apply, eOut, multiPermOut, Equiv.coe_fn_mk]
        by_cases h1 : i.val < d_dep
        · simp only [eq_true h1, ↓reduceDIte]
          let j : Fin d_dep := ⟨i.val, h1⟩
          have hi : i = Fin.castAdd q_ext_next (Fin.castAdd d_pp j) := by ext; rfl
          conv_lhs => rw [hi]
          rw [Fin.append_left, Fin.append_left]
          simp only [p_next, e_next, L_act, A_act, Fin.append_left]
          have hne := of_decide_eq_true (List.mem_filter.mp (List.get_mem _ (depJ j))).2
          have h1e := (isPure_derivLast hd (hp _) hne).1
          have hle_e := he (actList.get (depJ j))
          have hexp_eq : 6 * H * ((6 * H) ^ ((d - 1) - e (actList.get (depJ j))) * L₀) =
              (6 * H) ^ ((d - 1) - (e (actList.get (depJ j)) - 1)) * L₀ := by
            have hsub : (d - 1) - (e (actList.get (depJ j)) - 1) =
                ((d - 1) - e (actList.get (depJ j))) + 1 := by omega
            rw [hsub, pow_succ']; ring
          rw [hexp_eq]
        · by_cases h2 : i.val < d_dep + d_pp
          · simp only [eq_false h1, eq_true h2, ↓reduceDIte]
            let u : Fin d_pp := ⟨i.val - d_dep, by omega⟩
            have hi : i = Fin.castAdd q_ext_next (Fin.natAdd d_dep u) := by ext; simp [u]; omega
            conv_lhs => rw [hi]
            rw [Fin.append_left, Fin.append_right, heU_p u]
            simp only [p_next, e_next, Fin.append_right]
            have hlt : (passU (ppList.get u)).val < q_pass :=
              of_decide_eq_true (List.mem_filter.mp (List.get_mem _ u)).2
            have hp_idx : passU (ppList.get u) = Fin.castAdd q_ext ⟨(passU (ppList.get u)).val, hlt⟩ := by ext; rfl
            conv_rhs => rw [hp_idx]
            simp only [L_pass, Fin.append_left]
          · simp only [eq_false h1, eq_false h2, ↓reduceDIte]
            let u : Fin q_ext_next := ⟨i.val - (d_dep + d_pp), by omega⟩
            have hi : i = Fin.natAdd (d_dep + d_pp) u := by ext; simp [u]; omega
            conv_lhs => rw [hi]
            rw [Fin.append_right, Fin.append_right, heU_e u]
            have hge : q_pass ≤ (passU (peList.get u)).val :=
              of_decide_eq_true (List.mem_filter.mp (List.get_mem _ u)).2
            have hp_idx : passU (peList.get u) =
                Fin.natAdd q_pass ⟨(passU (peList.get u)).val - q_pass, by have := (passU (peList.get u)).isLt; omega⟩ := by
              ext; simp only [Fin.val_natAdd]; omega
            conv_rhs => rw [hp_idx]
            simp only [L_pass, Fin.append_right]
      exact (boxPowR_equiv eOut _ f).symm.trans (congrArg (fun ν => boxPowR ν f) hcomp_out.symm)
    -- Average `hpt_aff` over `h ∈ P_r`!
    set Avg_next := (((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ *
      ∑ h ∈ P_r, (N : ℝ)⁻¹ * boxPowR
        (Fin.append
          (fun k : Fin (d_dep + d_pp) =>
            (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e_next k) * L₀)).scale
              (evalMPoly (p_next k) h))
          (fun _ : Fin q_ext_next => ν_pass)) f
    have hAvg_nn : 0 ≤ Avg_next :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun h _ =>
        mul_nonneg (by positivity) (boxPowR_nonneg (by omega) _ hBsupp))
    have hstep1 :
        ((((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ * ∑ h ∈ P_r, G_inner h) ^ exp₁ ≤
        A ^ C_A1 * ((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep) * Avg_next +
          (10 * (d_dep : ℝ)) * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹)) := by
      refine hJ1.trans ?_
      calc (((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ * ∑ h ∈ P_r, (G_inner h) ^ exp₁
          ≤ (((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ * ∑ h ∈ P_r,
              (A ^ C_A1 * ((80 * (M_cut : ℝ) * (M_cut : ℝ)) ^ (2 * d_dep) *
                ((N : ℝ)⁻¹ * boxPowR
                  (Fin.append
                    (fun k : Fin (d_dep + d_pp) =>
                      (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e_next k) * L₀)).scale
                        (evalMPoly (p_next k) h))
                    (fun _ : Fin q_ext_next => ν_pass)) f) +
                (d_dep : ℝ) * (1 / (M_cut : ℝ) + 1 / (H : ℝ) + 8 / (M_cut : ℝ)))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_aff) (by positivity)
        _ = A ^ C_A1 * ((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep) * Avg_next +
              (d_dep : ℝ) * (9 * (M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              nsmul_eq_mul, hPr_card, Nat.cast_pow]
            have hne : ((2 * H + 1 : ℕ) : ℝ) ^ r ≠ 0 := by positivity
            have hsq : 80 * (M_cut : ℝ) * (M_cut : ℝ) = 80 * (M_cut : ℝ) ^ 2 := by ring
            have hAvg_mul :
                ∑ h ∈ P_r, (N : ℝ)⁻¹ * boxPowR
                  (Fin.append
                    (fun k : Fin (d_dep + d_pp) =>
                      (DirWeight.unifSymm ((6 * H) ^ ((d - 1) - e_next k) * L₀)).scale
                        (evalMPoly (p_next k) h))
                    (fun _ : Fin q_ext_next => ν_pass)) f =
                ((2 * H + 1 : ℕ) : ℝ) ^ r * Avg_next := by
              dsimp only [Avg_next]
              rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
            rw [hsq, hAvg_mul]
            field_simp; ring
        _ ≤ A ^ C_A1 * ((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep) * Avg_next +
              (10 * (d_dep : ℝ)) * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
            have hMnn : (0 : ℝ) ≤ (M_cut : ℝ)⁻¹ := by positivity
            have hHnn : (0 : ℝ) ≤ (H : ℝ)⁻¹ := by positivity
            have hdnn : (0 : ℝ) ≤ (d_dep : ℝ) := Nat.cast_nonneg _
            nlinarith only [hMnn, hHnn, hdnn]
    -- Raise `hstep1` to `exp₂` and apply IH with `M_cut' = M_cut ^ P_pow`!
    let M_cut' : ℕ := M_cut ^ P_pow
    have hM' : 1 ≤ M_cut' := Nat.pow_pos hM
    have hIH_app := hIH hN hH hHL₀ hM' hA ν_pass hf
    have hM'_cast : (M_cut' : ℝ) = (M_cut : ℝ) ^ P_pow := Nat.cast_pow M_cut P_pow
    rw [hsplit_avg, pow_mul]
    have hlhs_nn : 0 ≤ ((((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ * ∑ h ∈ P_r, G_inner h) ^ exp₁ :=
      pow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg hG_nn)) _
    have hpow2 :
        (((((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ * ∑ h ∈ P_r, G_inner h) ^ exp₁) ^ exp₂ ≤
        (A ^ C_A1) ^ exp₂ *
          (2 ^ exp₂ * ((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep * exp₂) * Avg_next ^ exp₂ +
            (10 * (d_dep : ℝ)) ^ exp₂ * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹) ^ exp₂)) := by
      calc _ ≤ (A ^ C_A1 * ((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep) * Avg_next +
                (10 * (d_dep : ℝ)) * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹))) ^ exp₂ :=
              pow_le_pow_left₀ hlhs_nn hstep1 exp₂
        _ = (A ^ C_A1) ^ exp₂ * (((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep) * Avg_next +
              (10 * (d_dep : ℝ)) * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹)) ^ exp₂) := mul_pow _ _ _
        _ ≤ (A ^ C_A1) ^ exp₂ * (2 ^ exp₂ *
              (((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep) * Avg_next) ^ exp₂ +
               ((10 * (d_dep : ℝ)) * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹)) ^ exp₂)) :=
            mul_le_mul_of_nonneg_left (pow_add_le_two_pow (by positivity) (by positivity) exp₂) (by positivity)
        _ = _ := by
            rw [mul_pow ((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep)) Avg_next exp₂,
              ← pow_mul (80 * (M_cut : ℝ) ^ 2) (2 * d_dep) exp₂,
              mul_pow (10 * (d_dep : ℝ)) ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹) exp₂]
    refine hpow2.trans ?_
    have herr_pow : ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹) ^ exp₂ ≤ 2 ^ exp₂ * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹) := by
      have hle2 : ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹) ^ exp₂ ≤
          2 ^ exp₂ * (((M_cut : ℝ)⁻¹) ^ exp₂ + ((H : ℝ)⁻¹) ^ exp₂) :=
        pow_add_le_two_pow (by positivity) (by positivity) exp₂
      have hM1 : ((M_cut : ℝ)⁻¹) ^ exp₂ ≤ (M_cut : ℝ)⁻¹ :=
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hM)) (by omega)
      have hH1 : ((H : ℝ)⁻¹) ^ exp₂ ≤ (H : ℝ)⁻¹ :=
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hH)) (by omega)
      exact hle2.trans (mul_le_mul_of_nonneg_left (add_le_add hM1 hH1) (by positivity))
    have h1leA2 : (1 : ℝ) ≤ A ^ C_A2 := one_le_pow₀ hA
    have hM_cancel : (M_cut : ℝ) ^ (4 * d_dep * exp₂) * (M_cut' : ℝ)⁻¹ = (M_cut : ℝ)⁻¹ := by
      rw [hM'_cast]
      have hP : P_pow = 4 * d_dep * exp₂ + 1 := rfl
      rw [hP, pow_succ, mul_inv]
      have hne : (M_cut : ℝ) ^ (4 * d_dep * exp₂) ≠ 0 := by positivity
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have hM_split : (80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep * exp₂) =
        (80 : ℝ) ^ (2 * d_dep * exp₂) * (M_cut : ℝ) ^ (4 * d_dep * exp₂) := by
      rw [mul_pow, ← pow_mul]
      congr 1; ring
    have hM_ge1 : (1 : ℝ) ≤ (M_cut : ℝ) ^ C_H_tot := one_le_pow₀ (by exact_mod_cast hM)
    have hM_main_pow : (M_cut : ℝ) ^ (4 * d_dep * exp₂) * (M_cut' : ℝ) ^ C_M2 = (M_cut : ℝ) ^ C_M_tot := by
      rw [hM'_cast, ← pow_mul, ← pow_add]
    have hM_H_pow : (M_cut : ℝ) ^ (4 * d_dep * exp₂) * (M_cut' : ℝ) ^ C_H2 = (M_cut : ℝ) ^ C_H_tot := by
      rw [hM'_cast, ← pow_mul, ← pow_add]
    have hA_comb : (A ^ C_A1) ^ exp₂ * A ^ C_A2 = A ^ C_A_tot := by
      rw [← pow_mul, ← pow_add]
    set BoxFinal := (N : ℝ)⁻¹ * boxPowR
      (Fin.append
        (fun idx : Fin s_out => (DirWeight.unifSymm ((6 * H) ^ (d - 1) * L₀)).scale (steps idx))
        (fun _ : Fin q_out => ν_pass)) f
    calc (A ^ C_A1) ^ exp₂ *
          (2 ^ exp₂ * ((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep * exp₂) * Avg_next ^ exp₂ +
            (10 * (d_dep : ℝ)) ^ exp₂ * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹) ^ exp₂))
        ≤ (A ^ C_A1) ^ exp₂ *
            (2 ^ exp₂ * ((80 * (M_cut : ℝ) ^ 2) ^ (2 * d_dep * exp₂) *
              (A ^ C_A2 * (C_main2 * (M_cut' : ℝ) ^ C_M2 * BoxFinal +
                C_err2 * ((M_cut' : ℝ)⁻¹ + (M_cut' : ℝ) ^ C_H2 * (H : ℝ)⁻¹))) +
              A ^ C_A2 * ((10 * (d_dep : ℝ)) ^ exp₂ * (2 ^ exp₂ * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)) (by positivity)
          · exact mul_le_mul_of_nonneg_left hIH_app (by positivity)
          · calc (10 * (d_dep : ℝ)) ^ exp₂ * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹) ^ exp₂
                ≤ (10 * (d_dep : ℝ)) ^ exp₂ * (2 ^ exp₂ * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹)) :=
                  mul_le_mul_of_nonneg_left herr_pow (by positivity)
              _ ≤ A ^ C_A2 * ((10 * (d_dep : ℝ)) ^ exp₂ * (2 ^ exp₂ * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹))) :=
                  le_mul_of_one_le_left (by positivity) h1leA2
      _ = A ^ C_A_tot *
            (C_main_tot * (M_cut : ℝ) ^ C_M_tot * BoxFinal +
            (2 ^ exp₂ * (80 : ℝ) ^ (2 * d_dep * exp₂) * C_err2) *
              ((M_cut : ℝ)⁻¹ + (M_cut : ℝ) ^ C_H_tot * (H : ℝ)⁻¹) +
            (2 ^ exp₂ * (10 * (d_dep : ℝ)) ^ exp₂ * 2 ^ exp₂) * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹)) := by
          rw [hM_split, ← hA_comb]
          dsimp only [C_main_tot]
          calc _ = ((A ^ C_A1) ^ exp₂ * A ^ C_A2) *
              (2 ^ exp₂ * (80 : ℝ) ^ (2 * d_dep * exp₂) * C_main2 *
                ((M_cut : ℝ) ^ (4 * d_dep * exp₂) * (M_cut' : ℝ) ^ C_M2) * BoxFinal +
              (2 ^ exp₂ * (80 : ℝ) ^ (2 * d_dep * exp₂) * C_err2) *
                ((M_cut : ℝ) ^ (4 * d_dep * exp₂) * (M_cut' : ℝ)⁻¹ +
                 (M_cut : ℝ) ^ (4 * d_dep * exp₂) * (M_cut' : ℝ) ^ C_H2 * (H : ℝ)⁻¹) +
              (2 ^ exp₂ * (10 * (d_dep : ℝ)) ^ exp₂ * 2 ^ exp₂) * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹)) := by ring
            _ = _ := by rw [hM_main_pow, hM_cancel, hM_H_pow]
      _ ≤ A ^ C_A_tot *
            (C_main_tot * (M_cut : ℝ) ^ C_M_tot * BoxFinal +
            C_err_tot * ((M_cut : ℝ)⁻¹ + (M_cut : ℝ) ^ C_H_tot * (H : ℝ)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hH_le : (M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹ ≤ (M_cut : ℝ)⁻¹ + (M_cut : ℝ) ^ C_H_tot * (H : ℝ)⁻¹ := by
            exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hM_ge1)
          have h2le :
              (2 ^ exp₂ * (10 * (d_dep : ℝ)) ^ exp₂ * 2 ^ exp₂) * ((M_cut : ℝ)⁻¹ + (H : ℝ)⁻¹) ≤
              (2 ^ exp₂ * (10 * (d_dep : ℝ)) ^ exp₂ * 2 ^ exp₂) * ((M_cut : ℝ)⁻¹ + (M_cut : ℝ) ^ C_H_tot * (H : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hH_le (by positivity)
          dsimp only [C_err_tot]
          linarith

end Conjectures.Goldbach.Ogp07.Peluse.Varied
