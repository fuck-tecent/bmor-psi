import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSeamCoreFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionTailsFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIJacobiDualFI

/-!
# Friedlander–Iwaniec 1998 Type II Dispersion: Seam Combinatorial & Tail Bounds

Provides the self-contained combinatorial identities and tail estimates needed by
`TypeIIDispersionSeamFI.lean`:

1. `boxPrimOdd L` and cardinality bounds (`card_boxPrimOdd_le`, `card_boxPrimOdd_re_dvd_le`).
2. Exact L² line-sum orthogonality (`jacobi_line_l2_eq_pair_sum`).
3. Determinant fibre counting (`card_pairs_z2Det_eq_le`, `sum_pairs_dvd_divisors_pow_le`):
   at most `96 L^2` primitive pairs `(z₁, z₂) ∈ [-L, L]^2` have `|z2Det z₁ z₂| = m`,
   giving divisor-moment bounds on `q ∣ z2Det z₁ z₂` with exact `1 / q` saving.
4. Lattice `r₃ ∣ u` counting (`card_congLattice_box_u_dvd_le`) and exact squarefree
   detection (`sum_moebius_sq_divisors_eq_ite_seam`, `sqfRootSeam`, `sqfCoreSeam`).
5. Seam pre-enlargement bounds: `seam_p_dvd_d_bound`, `seam_p_dvd_a_bound`, `seam_bad_t0_bound`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open Complex Real

/-! ### Section 1: Primitive Odd-Real Box & Orthogonality Identity -/

/-- Primitive integer lattice points `(a, b) ∈ [-L, L]^2` with odd first coordinate `a`. -/
def boxPrimOdd (L : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
    (fun ab => Int.gcd ab.1 ab.2 = 1 ∧ Odd ab.1.natAbs)

lemma card_boxPrimOdd_le {L : ℕ} (hL : 1 ≤ L) :
    ((boxPrimOdd L).card : ℝ) ≤ 9 * (L : ℝ) ^ 2 := by
  have hsub : (boxPrimOdd L).card ≤ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hIcc : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by rw [Int.card_Icc]; omega
  rw [Finset.card_product, hIcc] at hsub
  have hR : ((boxPrimOdd L).card : ℝ) ≤ (2 * (L : ℝ) + 1) * (2 * (L : ℝ) + 1) := by exact_mod_cast hsub
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  nlinarith

lemma card_boxPrimOdd_re_dvd_le {L p : ℕ} (hL : 1 ≤ L) (hp : 1 ≤ p) (hpL : p ≤ L) :
    (((boxPrimOdd L).filter (fun ab => (p : ℤ) ∣ ab.1)).card : ℝ) ≤ 12 * (L : ℝ) ^ 2 / (p : ℝ) := by
  set K := L / p
  have hsub : (boxPrimOdd L).filter (fun ab => (p : ℤ) ∣ ab.1) ⊆
      (Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).image
        (fun kb => (kb.1 * (p : ℤ), kb.2)) := by
    intro ab hab
    rcases Finset.mem_filter.mp hab with ⟨hB, hdvd⟩
    rcases Finset.mem_filter.mp hB with ⟨hpr, _, _⟩
    rcases Finset.mem_product.mp hpr with ⟨ha, hb⟩
    rcases hdvd with ⟨k, hk⟩
    have ha_abs : |ab.1| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp ha)
    have hk_nat : k.natAbs ≤ K := by
      have h1 : p * k.natAbs = ab.1.natAbs := by
        have := congr_arg Int.natAbs hk; simpa [Int.natAbs_mul] using this.symm
      have h2 : ab.1.natAbs ≤ L := by have := abs_le.mp ha_abs; omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
    refine Finset.mem_image.mpr ⟨(k, ab.2), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, hb⟩, ?_⟩
    · constructor <;> omega
    · dsimp only; exact Prod.ext (by linarith) rfl
  have hIccK : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by rw [Int.card_Icc]; omega
  have hIccL : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by rw [Int.card_Icc]; omega
  have hcard : ((boxPrimOdd L).filter (fun ab => (p : ℤ) ∣ ab.1)).card ≤ (2 * K + 1) * (2 * L + 1) := by
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_image_le
      _ = (2 * K + 1) * (2 * L + 1) := by rw [Finset.card_product, hIccK, hIccL]
  have hR : (((boxPrimOdd L).filter (fun ab => (p : ℤ) ∣ ab.1)).card : ℝ) ≤
      (2 * (K : ℝ) + 1) * (2 * (L : ℝ) + 1) := by exact_mod_cast hcard
  have hKp : (K : ℝ) ≤ (L : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (p : ℝ))]
    exact_mod_cast Nat.div_mul_le_self L p
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hL_ge_p : (p : ℝ) ≤ (L : ℝ) := by exact_mod_cast hpL
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h1le : (1 : ℝ) ≤ (L : ℝ) / (p : ℝ) := (one_le_div hp_pos).mpr hL_ge_p
  calc (((boxPrimOdd L).filter (fun ab => (p : ℤ) ∣ ab.1)).card : ℝ)
      ≤ (2 * ((L : ℝ) / (p : ℝ)) + (L : ℝ) / (p : ℝ)) * (2 * (L : ℝ) + (L : ℝ)) := by nlinarith
    _ = 9 * (L : ℝ) ^ 2 / (p : ℝ) := by ring
    _ ≤ 12 * (L : ℝ) ^ 2 / (p : ℝ) := by
        apply div_le_div_of_nonneg_right (by nlinarith) hp_pos.le

/-- Exact L² orthogonality identity for a single modulus `d ≥ 1`:
`∑_{t < d} ‖∑_{ab ∈ B, d ∣ b - t a} α(ab) (a / d)‖²` equals the pair sum
`∑_{z₁, z₂ ∈ B, d ∣ z2Det z₁ z₂} α(z₁) conj(α(z₂)) (z₁.1 * z₂.1 / d)` (as a complex equality). -/
theorem jacobi_line_l2_eq_pair_sum {d : ℕ} (hd : 1 ≤ d) (B : Finset (ℤ × ℤ)) (α : ℤ × ℤ → ℂ) :
    ((∑ t ∈ Finset.range d,
        ‖∑ ab ∈ B, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 : ℝ) : ℂ) =
      ∑ z₁ ∈ B, ∑ z₂ ∈ B,
        if (d : ℤ) ∣ z2Det z₁ z₂ then α z₁ * starRingEnd ℂ (α z₂) * (jacobiSym (z₁.1 * z₂.1) d : ℂ) else 0 := by
  have hd_pos : 0 < d := by omega
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [Complex.ofReal_sum, hsq, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z₁ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z₂ _ => ?_)
  have hterm : ∀ t ∈ Finset.range d,
      (if (d : ℤ) ∣ (z₁.2 - (t : ℤ) * z₁.1) then α z₁ * (jacobiSym z₁.1 d : ℂ) else 0) *
      starRingEnd ℂ (if (d : ℤ) ∣ (z₂.2 - (t : ℤ) * z₂.1) then α z₂ * (jacobiSym z₂.1 d : ℂ) else 0) =
      if (d : ℤ) ∣ (z₁.2 - (t : ℤ) * z₁.1) ∧ (d : ℤ) ∣ (z₂.2 - (t : ℤ) * z₂.1) then
        α z₁ * starRingEnd ℂ (α z₂) * (jacobiSym (z₁.1 * z₂.1) d : ℂ)
      else 0 := by
    intro t _
    by_cases h1 : (d : ℤ) ∣ (z₁.2 - (t : ℤ) * z₁.1) <;>
    by_cases h2 : (d : ℤ) ∣ (z₂.2 - (t : ℤ) * z₂.1)
    · simp only [h1, h2, and_self, ↓reduceIte, map_mul, map_intCast, jacobiSym.mul_left]
      push_cast; ring
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [Finset.sum_congr rfl hterm]
  by_cases hcop : Nat.Coprime z₁.1.natAbs d
  · have hcopZ : IsCoprime z₁.1 (d : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop.gcd_eq_one)
    rcases hcopZ with ⟨u, v, huv⟩
    set t0Z : ℤ := (z₁.2 * u) % (d : ℤ)
    have ht0_nn : 0 ≤ t0Z := Int.emod_nonneg _ (by positivity)
    have ht0_lt : t0Z < (d : ℤ) := Int.emod_lt_of_pos _ (by positivity)
    set t₀ : ℕ := t0Z.toNat
    have ht0_cast : (t₀ : ℤ) = t0Z := Int.toNat_of_nonneg ht0_nn
    have ht0_mem : t₀ ∈ Finset.range d := Finset.mem_range.mpr (by omega)
    have ht0_dvd : (d : ℤ) ∣ (z₁.2 - (t₀ : ℤ) * z₁.1) := by
      rw [ht0_cast]
      have hd1 : (d : ℤ) ∣ (z₁.2 * u - t0Z) := Int.modEq_iff_dvd.mp (Int.mod_modEq (z₁.2 * u) _)
      have hid : z₁.2 - t0Z * z₁.1 = z₁.1 * (z₁.2 * u - t0Z) + (d : ℤ) * (z₁.2 * v) := by
        linear_combination -z₁.2 * huv
      rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_right _ _)
    have huniq : ∀ t ∈ Finset.range d, (d : ℤ) ∣ (z₁.2 - (t : ℤ) * z₁.1) ↔ t = t₀ := by
      intro t ht
      constructor
      · intro hdt
        have hdiff : (d : ℤ) ∣ ((t : ℤ) - (t₀ : ℤ)) * z₁.1 := by
          have hid : ((t : ℤ) - (t₀ : ℤ)) * z₁.1 = (z₁.2 - (t₀ : ℤ) * z₁.1) - (z₁.2 - (t : ℤ) * z₁.1) := by ring
          rw [hid]; exact dvd_sub ht0_dvd hdt
        have hcopZ' : IsCoprime (d : ℤ) z₁.1 := ⟨v, u, by linarith⟩
        rcases hcopZ'.dvd_of_dvd_mul_right hdiff with ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_contra hne
          have h1 : (d : ℤ) ≤ |(t : ℤ) - (t₀ : ℤ)| := by
            rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have := Int.one_le_abs hne; nlinarith [Nat.cast_nonneg (α := ℤ) d]
          have h2 : |(t : ℤ) - (t₀ : ℤ)| < (d : ℤ) := by
            have := Finset.mem_range.mp ht; rw [abs_lt]; constructor <;> omega
          omega
        rw [hq0, mul_zero] at hq; omega
      · rintro rfl; exact ht0_dvd
    have hdet_iff : (d : ℤ) ∣ (z₂.2 - (t₀ : ℤ) * z₂.1) ↔ (d : ℤ) ∣ z2Det z₁ z₂ := by
      have hid : z₁.1 * (z₂.2 - (t₀ : ℤ) * z₂.1) = z2Det z₁ z₂ + z₂.1 * (z₁.2 - (t₀ : ℤ) * z₁.1) := by
        unfold z2Det; ring
      have hcopZ' : IsCoprime (d : ℤ) z₁.1 := ⟨v, u, by linarith⟩
      constructor
      · intro h2
        have h1 : (d : ℤ) ∣ z2Det z₁ z₂ + z₂.1 * (z₁.2 - (t₀ : ℤ) * z₁.1) := by
          rw [← hid]; exact dvd_mul_of_dvd_right h2 _
        exact (dvd_add_left (dvd_mul_of_dvd_right ht0_dvd _)).mp h1
      · intro hdet
        have h1 : (d : ℤ) ∣ z₁.1 * (z₂.2 - (t₀ : ℤ) * z₂.1) := by
          rw [hid]; exact dvd_add hdet (dvd_mul_of_dvd_right ht0_dvd _)
        exact hcopZ'.dvd_of_dvd_mul_left h1
    rw [Finset.sum_eq_single t₀]
    · simp only [ht0_dvd, true_and, hdet_iff]
    · intro t ht hne
      have : ¬ (d : ℤ) ∣ (z₁.2 - (t : ℤ) * z₁.1) := fun h => hne ((huniq t ht).mp h)
      simp [this]
    · intro h; exact absurd ht0_mem h
  · have hj0 : jacobiSym (z₁.1 * z₂.1) d = 0 := by
      haveI : NeZero d := ⟨by omega⟩
      rw [jacobiSym.mul_left]
      have h1 : jacobiSym z₁.1 d = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr (fun hg => by
        apply hcop; simpa [Int.gcd, Nat.Coprime] using hg)
      rw [h1, zero_mul]
    simp [hj0]

/-! ### Section 2: Determinant Fibre Counting & Divisor Moments on `q ∣ z2Det` -/

/-- For any primitive `z₁` with `z₁.1 ≠ 0` and any `m : ℤ`, the number of `z₂ ∈ [-L, L]^2`
with `z2Det z₁ z₂ = m` is at most `4 * L / max |z₁.1| |z₁.2| + 1`. -/
lemma card_z2_of_z2Det_eq_le {L : ℕ} {z₁ : ℤ × ℤ} (hprim : Int.gcd z₁.1 z₁.2 = 1) (ha1 : z₁.1 ≠ 0) (m : ℤ) :
    ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun z₂ => z2Det z₁ z₂ = m)).card ≤
      4 * L / max z₁.1.natAbs z₁.2.natAbs + 1 := by
  set S := (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
    (fun z₂ => z2Det z₁ z₂ = m)
  set r := max z₁.1.natAbs z₁.2.natAbs
  have hr_pos : 1 ≤ r := by
    have : 1 ≤ z₁.1.natAbs := Int.natAbs_pos.mpr ha1
    exact this.trans (le_max_left _ _)
  by_cases hne : S.Nonempty
  · rcases hne with ⟨z₀, hz₀⟩
    have hz₀_mem := Finset.mem_filter.mp hz₀
    have hz₀_box := Finset.mem_product.mp hz₀_mem.1
    have ha0 : |z₀.1| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hz₀_box.1)
    have hb0 : |z₀.2| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hz₀_box.2)
    set K := 2 * L / r
    have hsub : S ⊆ (Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun k => (z₀.1 + k * z₁.1, z₀.2 + k * z₁.2)) := by
      intro z₂ hz₂
      have hz₂_mem := Finset.mem_filter.mp hz₂
      have hz₂_box := Finset.mem_product.mp hz₂_mem.1
      have ha2 : |z₂.1| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hz₂_box.1)
      have hb2 : |z₂.2| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hz₂_box.2)
      have hdet0 : z₁.1 * (z₂.2 - z₀.2) = z₁.2 * (z₂.1 - z₀.1) := by
        have h1 := hz₀_mem.2; have h2 := hz₂_mem.2; unfold z2Det at h1 h2; linarith
      have hcop : IsCoprime z₁.1 z₁.2 := Int.isCoprime_iff_gcd_eq_one.mpr hprim
      rcases hcop.dvd_of_dvd_mul_left ⟨z₂.2 - z₀.2, hdet0.symm⟩ with ⟨k, hk⟩
      have hk2 : z₂.2 - z₀.2 = k * z₁.2 := mul_left_cancel₀ ha1 (by rw [hdet0, hk]; ring)
      have hka : k.natAbs * z₁.1.natAbs ≤ 2 * L := by
        have h1 : k.natAbs * z₁.1.natAbs = (z₂.1 - z₀.1).natAbs := by
          have := congr_arg Int.natAbs hk; simpa [Int.natAbs_mul, mul_comm] using this.symm
        have := abs_le.mp ha0; have := abs_le.mp ha2
        rw [h1]; omega
      have hkb : k.natAbs * z₁.2.natAbs ≤ 2 * L := by
        have h1 : k.natAbs * z₁.2.natAbs = (z₂.2 - z₀.2).natAbs := by
          have := congr_arg Int.natAbs hk2; simpa [Int.natAbs_mul] using this.symm
        have := abs_le.mp hb0; have := abs_le.mp hb2
        rw [h1]; omega
      have hkr : k.natAbs * r ≤ 2 * L := by
        dsimp only [r]; rcases le_total z₁.1.natAbs z₁.2.natAbs with hle | hle
        · rw [max_eq_right hle]; exact hkb
        · rw [max_eq_left hle]; exact hka
      have hk_leK : k.natAbs ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr hkr
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      exact Prod.ext (by linarith) (by linarith)
    have hcardI : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by rw [Int.card_Icc]; omega
    have h2K : 2 * K ≤ 4 * L / r := by
      have h1 : (2 * K) * r ≤ 4 * L := by
        calc (2 * K) * r = 2 * (K * r) := by ring
          _ ≤ 2 * (2 * L) := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self (2 * L) r)
          _ = 4 * L := by ring
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
    calc S.card ≤ ((Finset.Icc (-(K : ℤ)) (K : ℤ)).image _).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc (-(K : ℤ)) (K : ℤ)).card := Finset.card_image_le
      _ = 2 * K + 1 := hcardI
      _ ≤ 4 * L / r + 1 := by omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- For `L ≥ 1`, `B ⊆ boxPrimOdd L`, and any `m ≥ 1`, the number of pairs `(z₁, z₂) ∈ B × B`
with `|z2Det z₁ z₂| = m` is at most `120 * L ^ 2`. -/
theorem card_pairs_z2Det_eq_le {L m : ℕ} (hL : 1 ≤ L) {B : Finset (ℤ × ℤ)} (hB : B ⊆ boxPrimOdd L) :
    ((B ×ˢ B).filter (fun p => (z2Det p.1 p.2).natAbs = m)).card ≤ 120 * L ^ 2 := by
  have hfibre : ∀ z₁ ∈ B,
      (B.filter (fun z₂ => (z2Det z₁ z₂).natAbs = m)).card ≤
        2 * (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1) := by
    intro z₁ hz₁
    have hz₁_mem := Finset.mem_filter.mp (hB hz₁)
    have ha1_ne : z₁.1 ≠ 0 := by
      intro h0; rw [h0] at hz₁_mem; simp at hz₁_mem
    have hsub : B.filter (fun z₂ => (z2Det z₁ z₂).natAbs = m) ⊆
        ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun z₂ => z2Det z₁ z₂ = (m : ℤ))) ∪
        ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun z₂ => z2Det z₁ z₂ = -(m : ℤ))) := by
      intro z₂ hz₂
      rcases Finset.mem_filter.mp hz₂ with ⟨hz₂B, hnat⟩
      have hz₂_box := (Finset.mem_filter.mp (hB hz₂B)).1
      rcases Int.natAbs_eq_iff.mp hnat with hpos | hneg
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz₂_box, hpos⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz₂_box, hneg⟩)
    calc (B.filter (fun z₂ => (z2Det z₁ z₂).natAbs = m)).card
        ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1) + (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1) :=
          Nat.add_le_add (card_z2_of_z2Det_eq_le hz₁_mem.2.1 ha1_ne (m : ℤ))
            (card_z2_of_z2Det_eq_le hz₁_mem.2.1 ha1_ne (-(m : ℤ)))
      _ = 2 * (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1) := by ring
  have hsum_card : ((B ×ˢ B).filter (fun p => (z2Det p.1 p.2).natAbs = m)).card =
      ∑ z₁ ∈ B, (B.filter (fun z₂ => (z2Det z₁ z₂).natAbs = m)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun z₁ _ => by rw [Finset.card_filter])
  rw [hsum_card]
  have h1 : (∑ z₁ ∈ B, (B.filter (fun z₂ => (z2Det z₁ z₂).natAbs = m)).card) ≤
      ∑ z₁ ∈ B, 2 * (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1) :=
    Finset.sum_le_sum hfibre
  have hB_box : B ⊆ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
      (fun z₁ => 1 ≤ max z₁.1.natAbs z₁.2.natAbs) := by
    intro z₁ hz₁
    have hmem := Finset.mem_filter.mp (hB hz₁)
    refine Finset.mem_filter.mpr ⟨hmem.1, ?_⟩
    have ha1_pos : 1 ≤ z₁.1.natAbs := by rcases hmem.2.2 with ⟨k, hk⟩; omega
    exact ha1_pos.trans (le_max_left _ _)
  have h2 : (∑ z₁ ∈ B, 2 * (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1)) ≤
      ∑ r ∈ Finset.Icc 1 L,
        (((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
          (fun z₁ => max z₁.1.natAbs z₁.2.natAbs = r)).card) * (2 * (4 * L / r + 1)) := by
    calc (∑ z₁ ∈ B, 2 * (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1))
        ≤ ∑ z₁ ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
            (fun z₁ => 1 ≤ max z₁.1.natAbs z₁.2.natAbs), 2 * (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1) :=
          Finset.sum_le_sum_of_subset hB_box
      _ = ∑ r ∈ Finset.Icc 1 L, ∑ z₁ ∈ ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
            (fun z₁ => 1 ≤ max z₁.1.natAbs z₁.2.natAbs)).filter (fun z₁ => max z₁.1.natAbs z₁.2.natAbs = r),
              2 * (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1) := by
          symm
          refine Finset.sum_fiberwise_of_maps_to (fun z₁ hz₁ => ?_) _
          rcases Finset.mem_filter.mp hz₁ with ⟨hpr, h1r⟩
          rcases Finset.mem_product.mp hpr with ⟨ha, hb⟩
          have ha_le := Finset.mem_Icc.mp ha; have hb_le := Finset.mem_Icc.mp hb
          exact Finset.mem_Icc.mpr ⟨h1r, max_le (by omega) (by omega)⟩
      _ = _ := by
          refine Finset.sum_congr rfl (fun r hr => ?_)
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have heq_f : ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
                (fun z₁ => 1 ≤ max z₁.1.natAbs z₁.2.natAbs)).filter (fun z₁ => max z₁.1.natAbs z₁.2.natAbs = r) =
              (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
                (fun z₁ => max z₁.1.natAbs z₁.2.natAbs = r) := by
            ext z₁; simp only [Finset.mem_filter]; constructor
            · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
          rw [heq_f]
          calc ∑ z₁ ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
                (fun z₁ => max z₁.1.natAbs z₁.2.natAbs = r), 2 * (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1)
              = ∑ _z₁ ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
                (fun z₁ => max z₁.1.natAbs z₁.2.natAbs = r), 2 * (4 * L / r + 1) :=
                Finset.sum_congr rfl (fun z₁ hz₁ => by rw [(Finset.mem_filter.mp hz₁).2])
            _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hshell : ∀ r ∈ Finset.Icc 1 L,
      ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun z₁ => max z₁.1.natAbs z₁.2.natAbs = r)).card ≤ 12 * r := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hsub : (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
          (fun z₁ => max z₁.1.natAbs z₁.2.natAbs = r) ⊆
        (({(r : ℤ), -(r : ℤ)} ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)) ∪
         (Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ {(r : ℤ), -(r : ℤ)})) := by
      intro z₁ hz₁
      have hm := (Finset.mem_filter.mp hz₁).2
      have h1 : z₁.1.natAbs ≤ r := hm ▸ le_max_left _ _
      have h2 : z₁.2.natAbs ≤ r := hm ▸ le_max_right _ _
      have hor : z₁.1.natAbs = r ∨ z₁.2.natAbs = r := by omega
      rcases hor with ha | hb
      · apply Finset.mem_union_left
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        rcases Int.natAbs_eq_iff.mp ha with h | h <;> simp [h]
      · apply Finset.mem_union_right
        refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rcases Int.natAbs_eq_iff.mp hb with h | h <;> simp [h]
    have hIccr : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by rw [Int.card_Icc]; omega
    have hpair : ({(r : ℤ), -(r : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ({(r : ℤ), -(r : ℤ)} ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)).card +
          (Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ {(r : ℤ), -(r : ℤ)}).card := Finset.card_union_le _ _
      _ = ({(r : ℤ), -(r : ℤ)} : Finset ℤ).card * (2 * r + 1) +
          (2 * r + 1) * ({(r : ℤ), -(r : ℤ)} : Finset ℤ).card := by rw [Finset.card_product, Finset.card_product, hIccr]
      _ ≤ 2 * (2 * r + 1) + (2 * r + 1) * 2 := by nlinarith
      _ ≤ 12 * r := by omega
  have h3 : (∑ r ∈ Finset.Icc 1 L,
        ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
          (fun z₁ => max z₁.1.natAbs z₁.2.natAbs = r)).card * (2 * (4 * L / r + 1))) ≤
      ∑ _r ∈ Finset.Icc 1 L, 120 * L := by
    refine Finset.sum_le_sum (fun r hr => ?_)
    have hrL : r ≤ L := (Finset.mem_Icc.mp hr).2
    have hmul : r * (4 * L / r) ≤ 4 * L := Nat.mul_div_le (4 * L) r
    calc _ ≤ (12 * r) * (2 * (4 * L / r + 1)) := Nat.mul_le_mul_right _ (hshell r hr)
      _ = 24 * (r * (4 * L / r)) + 24 * r := by ring
      _ ≤ 24 * (4 * L) + 24 * L := by nlinarith
      _ = 120 * L := by ring
  have h4 : (∑ _r ∈ Finset.Icc 1 L, 120 * L) = 120 * L ^ 2 := by
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; have : L + 1 - 1 = L := by omega
    rw [this]; ring
  exact ((h1.trans h2).trans h3).trans_eq h4

/-- Determinant size bound on `boxPrimOdd L`: `|z2Det z₁ z₂| ≤ 2 * L ^ 2`. -/
lemma z2Det_natAbs_le_of_mem_boxPrimOdd {L : ℕ} {z₁ z₂ : ℤ × ℤ}
    (hz₁ : z₁ ∈ boxPrimOdd L) (hz₂ : z₂ ∈ boxPrimOdd L) :
    (z2Det z₁ z₂).natAbs ≤ 2 * L ^ 2 := by
  have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hz₁).1
  have h2 := Finset.mem_product.mp (Finset.mem_filter.mp hz₂).1
  have ha1 : |z₁.1| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp h1.1)
  have hb1 : |z₁.2| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp h1.2)
  have ha2 : |z₂.1| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp h2.1)
  have hb2 : |z₂.2| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp h2.2)
  have hdet : |z2Det z₁ z₂| ≤ 2 * (L : ℤ) ^ 2 := by
    unfold z2Det
    calc |z₁.1 * z₂.2 - z₁.2 * z₂.1|
        ≤ |z₁.1 * z₂.2| + |z₁.2 * z₂.1| := abs_sub _ _
      _ = |z₁.1| * |z₂.2| + |z₁.2| * |z₂.1| := by rw [abs_mul, abs_mul]
      _ ≤ (L : ℤ) * (L : ℤ) + (L : ℤ) * (L : ℤ) := by nlinarith [abs_nonneg z₁.1, abs_nonneg z₂.2, abs_nonneg z₁.2, abs_nonneg z₂.1]
      _ = 2 * (L : ℤ) ^ 2 := by ring
  have hcast : ((z2Det z₁ z₂).natAbs : ℤ) ≤ ((2 * L ^ 2 : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]; exact_mod_cast hdet
  exact_mod_cast hcast

/-- Divisor-moment bound over primitive pairs `(z₁, z₂) ∈ B × B` (`B ⊆ boxPrimOdd L`)
with `z2Det z₁ z₂ ≠ 0`, `q ∣ z2Det z₁ z₂`, and `|z2Det z₁ z₂| ≤ M_cap` (`q ≤ M_cap`):
`∑ τ(|Δ|)^r ≤ 120 * L^2 * τ(q)^r * (M_cap / q) * (log(M_cap / q) + 1)^{2^r}`. -/
theorem sum_pairs_dvd_divisors_pow_le {L q M_cap : ℕ} (r : ℕ) (hL : 1 ≤ L) (hq : 1 ≤ q)
    (hqM : q ≤ M_cap) {B : Finset (ℤ × ℤ)} (hB : B ⊆ boxPrimOdd L) :
    (∑ p ∈ (B ×ˢ B).filter (fun p => z2Det p.1 p.2 ≠ 0 ∧ (q : ℤ) ∣ z2Det p.1 p.2 ∧ (z2Det p.1 p.2).natAbs ≤ M_cap),
        ((z2Det p.1 p.2).natAbs.divisors.card : ℝ) ^ r) ≤
      120 * (L : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ r *
        (((M_cap / q : ℕ) : ℝ) * (Real.log ((M_cap / q : ℕ) : ℝ) + 1) ^ (2 ^ r)) := by
  set S := (B ×ˢ B).filter (fun p => z2Det p.1 p.2 ≠ 0 ∧ (q : ℤ) ∣ z2Det p.1 p.2 ∧ (z2Det p.1 p.2).natAbs ≤ M_cap)
  set K := M_cap / q
  have hK1 : 1 ≤ K := Nat.div_pos hqM (by omega)
  have hfib : (∑ p ∈ S, ((z2Det p.1 p.2).natAbs.divisors.card : ℝ) ^ r) =
      ∑ m ∈ Finset.Icc 1 K, ∑ p ∈ S.filter (fun p => (z2Det p.1 p.2).natAbs / q = m),
        ((z2Det p.1 p.2).natAbs.divisors.card : ℝ) ^ r := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
    rcases Finset.mem_filter.mp hp with ⟨_, hne, hdvd, hle⟩
    have hq_nat : q ∣ (z2Det p.1 p.2).natAbs := Int.natCast_dvd.mp hdvd
    have hpos : 1 ≤ (z2Det p.1 p.2).natAbs := Int.natAbs_pos.mpr hne
    have hdiv_pos : 1 ≤ (z2Det p.1 p.2).natAbs / q := Nat.div_pos (Nat.le_of_dvd hpos hq_nat) (by omega)
    exact Finset.mem_Icc.mpr ⟨hdiv_pos, Nat.div_le_div_right hle⟩
  rw [hfib]
  have hper_m : ∀ m ∈ Finset.Icc 1 K,
      (∑ p ∈ S.filter (fun p => (z2Det p.1 p.2).natAbs / q = m),
        ((z2Det p.1 p.2).natAbs.divisors.card : ℝ) ^ r) ≤
      120 * (L : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ r * (m.divisors.card : ℝ) ^ r := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hsub : S.filter (fun p => (z2Det p.1 p.2).natAbs / q = m) ⊆
        (B ×ˢ B).filter (fun p => (z2Det p.1 p.2).natAbs = q * m) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hdiv⟩
      rcases Finset.mem_filter.mp hpS with ⟨hpr, _, hdvd, _⟩
      have hq_nat : q ∣ (z2Det p.1 p.2).natAbs := Int.natCast_dvd.mp hdvd
      refine Finset.mem_filter.mpr ⟨hpr, ?_⟩
      rw [← hdiv, Nat.mul_div_cancel' hq_nat]
    have hterm : ∀ p ∈ S.filter (fun p => (z2Det p.1 p.2).natAbs / q = m),
        ((z2Det p.1 p.2).natAbs.divisors.card : ℝ) ^ r ≤
          (q.divisors.card : ℝ) ^ r * (m.divisors.card : ℝ) ^ r := by
      intro p hp
      have heq := (Finset.mem_filter.mp (hsub hp)).2
      rw [heq]
      have hd : ((q * m).divisors.card : ℝ) ≤ (q.divisors.card : ℝ) * (m.divisors.card : ℝ) := by
        exact_mod_cast divisors_card_mul_le (by omega) (by omega)
      calc ((q * m).divisors.card : ℝ) ^ r
          ≤ ((q.divisors.card : ℝ) * (m.divisors.card : ℝ)) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) hd r
        _ = (q.divisors.card : ℝ) ^ r * (m.divisors.card : ℝ) ^ r := mul_pow _ _ _
    have hcard : ((S.filter (fun p => (z2Det p.1 p.2).natAbs / q = m)).card : ℝ) ≤ 120 * (L : ℝ) ^ 2 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (card_pairs_z2Det_eq_le hL hB)
    calc (∑ p ∈ S.filter (fun p => (z2Det p.1 p.2).natAbs / q = m), ((z2Det p.1 p.2).natAbs.divisors.card : ℝ) ^ r)
        ≤ ∑ _p ∈ S.filter (fun p => (z2Det p.1 p.2).natAbs / q = m),
            (q.divisors.card : ℝ) ^ r * (m.divisors.card : ℝ) ^ r := Finset.sum_le_sum hterm
      _ = ((S.filter (fun p => (z2Det p.1 p.2).natAbs / q = m)).card : ℝ) *
            ((q.divisors.card : ℝ) ^ r * (m.divisors.card : ℝ) ^ r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (120 * (L : ℝ) ^ 2) * ((q.divisors.card : ℝ) ^ r * (m.divisors.card : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  calc (∑ m ∈ Finset.Icc 1 K, _)
      ≤ ∑ m ∈ Finset.Icc 1 K, 120 * (L : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ r * (m.divisors.card : ℝ) ^ r :=
        Finset.sum_le_sum hper_m
    _ = 120 * (L : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ r * ∑ m ∈ Finset.Icc 1 K, (m.divisors.card : ℝ) ^ r :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 120 * (L : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ r *
          ((K : ℝ) * (Real.log (K : ℝ) + 1) ^ (2 ^ r)) :=
        mul_le_mul_of_nonneg_left (sum_divisors_pow_le r hK1) (by positivity)

/-! ### Section 3: Lattice `r₃ ∣ u` Counting & Squarefree Detection -/

/-- For a Gauss-reduced basis `(v₁, v₂)` of `Λ(q, t₀)` (`1 ≤ q ≤ L`), the number of points
`z = u v₁ + v v₂ ∈ [-L, L]^2` with `u ≠ 0` and `r₃ ∣ u` is bounded by
`64 * L^2 / (r₃ * q) + 12 * L * √(‖v₂‖²) / (r₃ * q)`. -/
theorem card_congLattice_box_u_dvd_le {L q t₀ r₃ : ℕ} (hq : 1 ≤ q) (hr₃ : 1 ≤ r₃)
    {v₁ v₂ : ℤ × ℤ} (hvL₁ : InCongLattice q t₀ v₁) (hvL₂ : InCongLattice q t₀ v₂)
    (hvdet : z2Det v₁ v₂ = (q : ℤ)) (hv1_pos : 0 < z2NormSq v₁)
    (hvle : z2NormSq v₁ ≤ z2NormSq v₂) (hprod : 3 * z2NormSq v₁ * z2NormSq v₂ ≤ 4 * (q : ℤ) ^ 2) :
    let U := Nat.floor (Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) / (q : ℝ))
    let V := Nat.floor (Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₁ : ℝ)) / (q : ℝ))
    (((Finset.Icc (-(U : ℤ)) (U : ℤ)).filter (fun u => u ≠ 0 ∧ (r₃ : ℤ) ∣ u) ×ˢ
        Finset.Icc (-(V : ℤ)) (V : ℤ)).card : ℝ) ≤
      16 * (L : ℝ) ^ 2 / ((r₃ : ℝ) * (q : ℝ)) +
        4 * (L : ℝ) * Real.sqrt (z2NormSq v₂ : ℝ) / ((r₃ : ℝ) * (q : ℝ)) := by
  dsimp only
  set U := Nat.floor (Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) / (q : ℝ))
  set V := Nat.floor (Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₁ : ℝ)) / (q : ℝ))
  set K := U / r₃
  have hsubU : (Finset.Icc (-(U : ℤ)) (U : ℤ)).filter (fun u => u ≠ 0 ∧ (r₃ : ℤ) ∣ u) ⊆
      ((Finset.Icc 1 K).image (fun k : ℕ => (k : ℤ) * (r₃ : ℤ))) ∪
      ((Finset.Icc 1 K).image (fun k : ℕ => -((k : ℤ) * (r₃ : ℤ)))) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huI, hne, hdvd⟩
    rcases hdvd with ⟨k, hk⟩
    have hu_abs : u.natAbs ≤ U := by have := Finset.mem_Icc.mp huI; omega
    have hk_nat : r₃ * k.natAbs = u.natAbs := by
      have := congr_arg Int.natAbs hk; simpa [Int.natAbs_mul] using this.symm
    have hk_pos : 1 ≤ k.natAbs := by
      by_contra h0; have : k.natAbs = 0 := by omega
      rw [this, mul_zero] at hk_nat; exact hne (Int.natAbs_eq_zero.mp hk_nat.symm)
    have hk_le : k.natAbs ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨k.natAbs, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, ?_⟩
      have hk_neg : k < 0 := by nlinarith [Nat.cast_pos (α := ℤ).mpr (by omega : 0 < r₃)]
      have : (k.natAbs : ℤ) = -k := by omega
      rw [this]; linarith
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨k.natAbs, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, ?_⟩
      have hk_posZ : 0 < k := by nlinarith [Nat.cast_pos (α := ℤ).mpr (by omega : 0 < r₃)]
      have : (k.natAbs : ℤ) = k := by omega
      rw [this]; linarith
  have hcardU : ((Finset.Icc (-(U : ℤ)) (U : ℤ)).filter (fun u => u ≠ 0 ∧ (r₃ : ℤ) ∣ u)).card ≤ 2 * K := by
    calc _ ≤ _ := Finset.card_le_card hsubU
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 K).card + (Finset.Icc 1 K).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * K := by rw [Nat.card_Icc]; omega
  have hcardV : (Finset.Icc (-(V : ℤ)) (V : ℤ)).card = 2 * V + 1 := by rw [Int.card_Icc]; omega
  rw [Finset.card_product, hcardV]
  have hcardR : (((Finset.Icc (-(U : ℤ)) (U : ℤ)).filter (fun u => u ≠ 0 ∧ (r₃ : ℤ) ∣ u)).card * (2 * V + 1) : ℕ) ≤
      (2 * K) * (2 * V + 1) := Nat.mul_le_mul_right _ hcardU
  have hR : ((((Finset.Icc (-(U : ℤ)) (U : ℤ)).filter (fun u => u ≠ 0 ∧ (r₃ : ℤ) ∣ u)).card * (2 * V + 1) : ℕ) : ℝ) ≤
      2 * (K : ℝ) * (2 * (V : ℝ) + 1) := by exact_mod_cast hcardR
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hr₃_pos : (0 : ℝ) < (r₃ : ℝ) := by positivity
  have hU_le : (U : ℝ) ≤ Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) / (q : ℝ) :=
    Nat.floor_le (by positivity)
  have hV_le : (V : ℝ) ≤ Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₁ : ℝ)) / (q : ℝ) :=
    Nat.floor_le (by positivity)
  have hK_le : (K : ℝ) ≤ (U : ℝ) / (r₃ : ℝ) := by
    rw [le_div_iff₀ hr₃_pos]; exact_mod_cast Nat.div_mul_le_self U r₃
  have hK_bound : (K : ℝ) ≤ Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) / ((r₃ : ℝ) * (q : ℝ)) := by
    calc (K : ℝ) ≤ (U : ℝ) / (r₃ : ℝ) := hK_le
      _ ≤ (Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) / (q : ℝ)) / (r₃ : ℝ) :=
          div_le_div_of_nonneg_right hU_le hr₃_pos.le
      _ = Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) / ((r₃ : ℝ) * (q : ℝ)) := by ring
  have hprodR : (z2NormSq v₁ : ℝ) * (z2NormSq v₂ : ℝ) ≤ (4 / 3 : ℝ) * (q : ℝ) ^ 2 := by
    have h1 : 3 * ((z2NormSq v₁ : ℝ) * (z2NormSq v₂ : ℝ)) ≤ 4 * (q : ℝ) ^ 2 := by
      have := Int.cast_le (R := ℝ).mpr hprod; push_cast at this; linarith
    linarith
  have hv1_nn : (0 : ℝ) ≤ (z2NormSq v₁ : ℝ) := by exact_mod_cast hv1_pos.le
  have hv2_nn : (0 : ℝ) ≤ (z2NormSq v₂ : ℝ) := by exact_mod_cast (hv1_pos.le.trans hvle)
  have hKV_le : (K : ℝ) * (V : ℝ) ≤ 4 * (L : ℝ) ^ 2 / ((r₃ : ℝ) * (q : ℝ)) := by
    have hsq_prod : Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) *
        Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₁ : ℝ)) ≤ 4 * (L : ℝ) ^ 2 * (q : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have : 2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ) * (2 * (L : ℝ) ^ 2 * (z2NormSq v₁ : ℝ)) =
          4 * (L : ℝ) ^ 4 * ((z2NormSq v₁ : ℝ) * (z2NormSq v₂ : ℝ)) := by ring
      rw [this]
      have : (4 * (L : ℝ) ^ 2 * (q : ℝ)) ^ 2 = 16 * (L : ℝ) ^ 4 * (q : ℝ) ^ 2 := by ring
      rw [this]; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) L) 4]
    calc (K : ℝ) * (V : ℝ)
        ≤ (Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) / ((r₃ : ℝ) * (q : ℝ))) *
          (Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₁ : ℝ)) / (q : ℝ)) :=
          mul_le_mul hK_bound hV_le (Nat.cast_nonneg _) (by positivity)
      _ = (Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) * Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₁ : ℝ))) /
            ((r₃ : ℝ) * (q : ℝ) ^ 2) := by ring
      _ ≤ (4 * (L : ℝ) ^ 2 * (q : ℝ)) / ((r₃ : ℝ) * (q : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hsq_prod (by positivity)
      _ = 4 * (L : ℝ) ^ 2 / ((r₃ : ℝ) * (q : ℝ)) := by field_simp [hq_pos.ne', hr₃_pos.ne']
  have hsqrt2 : Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) ≤ 2 * (L : ℝ) * Real.sqrt (z2NormSq v₂ : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq (Nat.cast_nonneg _)]
    have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hnn : 0 ≤ (L : ℝ) * Real.sqrt (z2NormSq v₂ : ℝ) := by positivity
    nlinarith
  have hK_lin : (K : ℝ) ≤ 2 * (L : ℝ) * Real.sqrt (z2NormSq v₂ : ℝ) / ((r₃ : ℝ) * (q : ℝ)) :=
    hK_bound.trans (div_le_div_of_nonneg_right hsqrt2 (by positivity))
  calc _ ≤ 2 * (K : ℝ) * (2 * (V : ℝ) + 1) := hR
    _ = 4 * ((K : ℝ) * (V : ℝ)) + 2 * (K : ℝ) := by ring
    _ ≤ 4 * (4 * (L : ℝ) ^ 2 / ((r₃ : ℝ) * (q : ℝ))) +
          2 * (2 * (L : ℝ) * Real.sqrt (z2NormSq v₂ : ℝ) / ((r₃ : ℝ) * (q : ℝ))) := by linarith
    _ = 16 * (L : ℝ) ^ 2 / ((r₃ : ℝ) * (q : ℝ)) +
          4 * (L : ℝ) * Real.sqrt (z2NormSq v₂ : ℝ) / ((r₃ : ℝ) * (q : ℝ)) := by ring

/-- Square root of the largest square dividing `n`. -/
noncomputable def sqfRootSeam (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)

/-- Squarefree core of `n`. -/
noncomputable def sqfCoreSeam (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2)

lemma sqfRootSeam_sq_mul_sqfCoreSeam {n : ℕ} (hn : 1 ≤ n) :
    sqfRootSeam n ^ 2 * sqfCoreSeam n = n := by
  unfold sqfRootSeam sqfCoreSeam
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  have h1 : ∀ p ∈ n.primeFactors, (p ^ (n.factorization p / 2)) ^ 2 * p ^ (n.factorization p % 2) =
      p ^ (n.factorization p) := fun p _ => by
    rw [← pow_mul, ← pow_add, mul_comm, Nat.div_add_mod]
  rw [Finset.prod_congr rfl h1]
  have hfac := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
  rwa [Finsupp.prod, Nat.support_factorization] at hfac

lemma sqfCoreSeam_squarefree {n : ℕ} (hn : 1 ≤ n) : Squarefree (sqfCoreSeam n) := by
  have hne : sqfCoreSeam n ≠ 0 := by
    have hfac := sqfRootSeam_sq_mul_sqfCoreSeam hn
    intro h0; rw [h0, mul_zero] at hfac; omega
  rw [Nat.squarefree_iff_factorization_le_one hne]
  intro p
  unfold sqfCoreSeam
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  rw [← Finsupp.applyAddHom_apply, map_sum]
  simp only [Finsupp.applyAddHom_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p ∈ n.primeFactors
  · rw [Finset.sum_eq_single p]
    · rw [(Nat.prime_of_mem_primeFactors hp).factorization_self, mul_one]; omega
    · intro q hq hqp
      rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply, if_neg hqp, mul_zero]
    · intro h; exact absurd hp h
  · rw [Finset.sum_eq_zero (fun q hq => by
      have hqp : q ≠ p := fun h => hp (h ▸ hq)
      rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply, if_neg hqp, mul_zero])]
    omega

lemma sqfRootSeam_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ sqfRootSeam n := by
  have hfac := sqfRootSeam_sq_mul_sqfCoreSeam hn
  by_contra h0; have h1 : sqfRootSeam n = 0 := by omega
  rw [h1] at hfac; simp at hfac; omega

lemma sqfCoreSeam_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ sqfCoreSeam n := by
  have hfac := sqfRootSeam_sq_mul_sqfCoreSeam hn
  by_contra h0; have h1 : sqfCoreSeam n = 0 := by omega
  rw [h1, mul_zero] at hfac; omega

/-- Exact Möbius detection of `Squarefree m`:
`∑_{k ∈ Icc 1 m, k^2 ∣ m} μ(k) = if Squarefree m then 1 else 0` over `ℝ`. -/
theorem sum_moebius_sq_divisors_eq_ite_seam {m : ℕ} (hm : 1 ≤ m) :
    (∑ k ∈ (Finset.Icc 1 m).filter (fun k => k ^ 2 ∣ m), (ArithmeticFunction.moebius k : ℝ)) =
      if Squarefree m then 1 else 0 := by
  have hfac := sqfRootSeam_sq_mul_sqfCoreSeam hm
  have hsr_pos := sqfRootSeam_pos hm
  have hsc_sqf := sqfCoreSeam_squarefree hm
  have hsc_ne : sqfCoreSeam m ≠ 0 := by have := sqfCoreSeam_pos hm; omega
  have hset : (Finset.Icc 1 m).filter (fun k => k ^ 2 ∣ m) = (sqfRootSeam m).divisors := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hk1, _⟩, hk2⟩
      refine ⟨?_, by omega⟩
      rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
      intro p
      have hk2_fac : (k ^ 2).factorization p ≤ m.factorization p :=
        (Nat.factorization_le_iff_dvd (by positivity) (by omega)).mpr hk2 p
      have hsr2_ne : sqfRootSeam m ^ 2 ≠ 0 := by
        have := sqfRootSeam_pos hm; positivity
      have hm_fac : m.factorization p = 2 * (sqfRootSeam m).factorization p + (sqfCoreSeam m).factorization p := by
        conv_lhs => rw [← hfac]
        rw [Nat.factorization_mul hsr2_ne hsc_ne, Nat.factorization_pow]
        simp [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      have hsc1 : (sqfCoreSeam m).factorization p ≤ 1 :=
        (Nat.squarefree_iff_factorization_le_one hsc_ne).mp hsc_sqf p
      rw [Nat.factorization_pow] at hk2_fac
      simp only [Finsupp.smul_apply, smul_eq_mul] at hk2_fac
      omega
    · rintro ⟨hkd, _⟩
      have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hkd (by omega)
      have hk2 : k ^ 2 ∣ m := dvd_trans (pow_dvd_pow_of_dvd hkd 2) ⟨sqfCoreSeam m, hfac.symm⟩
      have hk_le : k ≤ m := Nat.le_of_dvd (by omega) (dvd_trans ⟨k, by ring⟩ hk2)
      exact ⟨⟨hk1, hk_le⟩, hk2⟩
  rw [hset]
  have hmob : (∑ k ∈ (sqfRootSeam m).divisors, (ArithmeticFunction.moebius k : ℝ)) =
      if sqfRootSeam m = 1 then 1 else 0 := by
    have hZ : (∑ k ∈ (sqfRootSeam m).divisors, ArithmeticFunction.moebius k) =
        if sqfRootSeam m = 1 then 1 else 0 := by
      have h := congr_arg (fun f : ArithmeticFunction ℤ => f (sqfRootSeam m)) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
      have hsum_eq : (∑ x ∈ (sqfRootSeam m).divisorsAntidiagonal,
          ArithmeticFunction.moebius x.1 * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2)) =
          ∑ k ∈ (sqfRootSeam m).divisors, ArithmeticFunction.moebius k := by
        have h1 : (∑ x ∈ (sqfRootSeam m).divisorsAntidiagonal,
            ArithmeticFunction.moebius x.1 * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2)) =
            ∑ x ∈ (sqfRootSeam m).divisorsAntidiagonal, ArithmeticFunction.moebius x.1 := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          have hx2 : x.2 ≠ 0 := by
            have := (Nat.mem_divisorsAntidiagonal.mp hx).1
            intro h0; rw [h0, mul_zero] at this; omega
          simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]
        rw [h1]
        exact Nat.sum_divisorsAntidiagonal (f := fun x _ => ArithmeticFunction.moebius x)
      rw [← hsum_eq]; exact h
    exact_mod_cast hZ
  rw [hmob]
  have hiff : sqfRootSeam m = 1 ↔ Squarefree m := by
    constructor
    · intro h1; rw [h1, one_pow, one_mul] at hfac; rw [← hfac]; exact hsc_sqf
    · intro hsqf
      by_contra hne1
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
      have hp2 : p * p ∣ m := dvd_trans (by rw [← sq]; exact pow_dvd_pow_of_dvd hpdvd 2) ⟨sqfCoreSeam m, hfac.symm⟩
      exact hp.ne_one (Nat.isUnit_iff.mp (hsqf p hp2))
  by_cases h : Squarefree m
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h1 => h (hiff.mp h1)), if_neg h]

/-! ### Section 4: Pre-Enlargement Seam Bounds (`p ∣ d`, `p ∣ a`, Bad `t₀`) -/

/-- Bound on the `p ∣ d` slice of `oddSqfDyadicDiv D T_τ`:
writes `d = p * d'` (`d' ∈ [D/p, 2D/p]`), partitions `p ∤ a` by `t₀ < p` with disjoint supports,
and applies `primal_jacobi_line_l2_heath_brown_FI` to at most two dyadic blocks (`D/p` and `2*(D/p)`). -/
theorem seam_p_dvd_d_bound {C_hb ε : ℝ} (hC : 0 < C_hb) (hε : 0 < ε)
    (hHB : ∀ {L' D' T' D₀' : ℕ}, 1 ≤ L' → 1 ≤ D' → 1 ≤ D₀' → D₀' ≤ 2 * D' →
      ∀ (α' : ℤ × ℤ → ℂ),
        let Dset := oddSqfDyadicDiv D' T'
        let L_f := 2 * L' + 2
        let K : ℝ := ((L' : ℝ) * (2 * (D' : ℝ))) ^ ε
        let M_qls : ℝ := (D₀' : ℝ) +
          4 * C_hb * K * (4 * (D₀' : ℝ) * (L' : ℝ) +
            ((Nat.log 2 L' + 1 : ℕ) : ℝ) * Real.sqrt (L' : ℝ) * (2 * (D' : ℝ)))
        let B_tot : ℝ :=
          8 * (T' : ℝ) * ((2 / (D₀' : ℝ)) * ((L_f : ℝ) + 12 * (D' : ℝ)) ^ 2 +
              48 * (D' : ℝ) * ((L_f : ℝ) + 12 * (D' : ℝ))) +
          4 * ((L_f : ℝ) + (D₀' : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T' : ℝ) / (D' : ℝ)) * M_qls
        (∑ d ∈ Dset, ∑ t ∈ Finset.range d,
            ‖∑ ab ∈ Finset.Icc (-(L' : ℤ)) (L' : ℤ) ×ˢ Finset.Icc (-(L' : ℤ)) (L' : ℤ),
                if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α' ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
          B_tot * ∑ ab ∈ Finset.Icc (-(L' : ℤ)) (L' : ℤ) ×ˢ Finset.Icc (-(L' : ℤ)) (L' : ℤ), ‖α' ab‖ ^ 2)
    {L D T_τ D₀ p : ℕ} (hL : 1 ≤ L) (hD : p ≤ D) (hp : p.Prime) (hp_odd : Odd p)
    (hD₀ : 1 ≤ D₀) (hD₀_le : D₀ ≤ 2 * (D / p)) (α : ℤ × ℤ → ℂ) :
    let D' := D / p
    let L_f := 2 * L + 2
    let B_dyad := fun (D1 : ℕ) =>
      let K : ℝ := ((L : ℝ) * (2 * (D1 : ℝ))) ^ ε
      let M_qls : ℝ := (D₀ : ℝ) +
        4 * C_hb * K * (4 * (D₀ : ℝ) * (L : ℝ) +
          ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D1 : ℝ)))
      8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D1 : ℝ)) ^ 2 +
          48 * (D1 : ℝ) * ((L_f : ℝ) + 12 * (D1 : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (D1 : ℝ)) * M_qls
    (∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => p ∣ d), ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ),
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      (B_dyad D' + B_dyad (2 * D')) *
        ∑ ab ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖α ab‖ ^ 2 := by
  intro D' L_f B_dyad
  have hp_pos : 0 < p := hp.pos
  have hD'1 : 1 ≤ D' := Nat.div_pos hD hp_pos
  set B := Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)
  -- For each `d = p * d'` (`p ∤ d'`), rewrite `∑_{t < p * d'}` via CRT `(t₁ < d', t₀ < p)`
  have hper_d : ∀ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => p ∣ d),
      (∑ t ∈ Finset.range d,
          ‖∑ ab ∈ B, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) =
      ∑ t₀ ∈ Finset.range p, ∑ t₁ ∈ Finset.range (d / p),
        ‖∑ ab ∈ B,
            if ((d / p : ℕ) : ℤ) ∣ (ab.2 - (t₁ : ℤ) * ab.1) then
              (if (p : ℤ) ∣ (ab.2 - (t₀ : ℤ) * ab.1) ∧ ¬ (p : ℤ) ∣ ab.1 then
                α ab * (jacobiSym ab.1 p : ℂ) else 0) * (jacobiSym ab.1 (d / p) : ℂ)
            else 0‖ ^ 2 := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_mem, hpd⟩
    simp only [oddSqfDyadicDiv, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hd_mem
    have hd_pos : 1 ≤ d := hd_mem.1.1.1
    have hd_sqf' : Squarefree d := hd_mem.1.2.2
    set d' := d / p
    have hd_eq : d = p * d' := (Nat.mul_div_cancel' hpd).symm
    have hcop : Nat.Coprime p d' := by
      rw [hp.coprime_iff_not_dvd]
      intro hpd'
      exact hp.ne_one (Nat.isUnit_iff.mp (hd_sqf' p (by rw [hd_eq]; exact mul_dvd_mul_left p hpd')))
    have hd'_pos : 0 < d' := by
      have h0le := Nat.zero_le d'
      by_contra h0; have hd'0 : d' = 0 := by omega
      rw [hd'0, mul_zero] at hd_eq; omega
    have hbij : (∑ t ∈ Finset.range d,
          ‖∑ ab ∈ B, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) =
        ∑ t01 ∈ Finset.range p ×ˢ Finset.range d',
          ‖∑ ab ∈ B, if ((p : ℤ) ∣ (ab.2 - (t01.1 : ℤ) * ab.1) ∧ (d' : ℤ) ∣ (ab.2 - (t01.2 : ℤ) * ab.1)) then
              α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 := by
      refine Finset.sum_bij (fun t _ => (t % p, t % d')) ?_ ?_ ?_ ?_
      · intro t _
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt t hp_pos),
          Finset.mem_range.mpr (Nat.mod_lt t hd'_pos)⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : t₁ ≡ t₂ [MOD p] := congr_arg Prod.fst heq
        have h2 : t₁ ≡ t₂ [MOD d'] := congr_arg Prod.snd heq
        have h12 : t₁ ≡ t₂ [MOD d] := by rw [hd_eq]; exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
        have ht1_lt : t₁ < d := Finset.mem_range.mp ht₁
        have ht2_lt : t₂ < d := Finset.mem_range.mp ht₂
        exact (Nat.ModEq.eq_of_lt_of_lt h12 ht1_lt ht2_lt)
      · intro t01 ht01
        rcases Finset.mem_product.mp ht01 with ⟨ht0, ht1⟩
        have ht0_lt := Finset.mem_range.mp ht0
        have ht1_lt := Finset.mem_range.mp ht1
        set crt := Nat.chineseRemainder hcop t01.1 t01.2
        refine ⟨crt.1 % d, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
        apply Prod.ext
        · have hmp : crt.1 % d ≡ crt.1 [MOD p] := (Nat.mod_modEq crt.1 d).of_dvd hpd
          have h1 := hmp.trans crt.2.1
          simpa [Nat.ModEq, Nat.mod_eq_of_lt ht0_lt] using h1
        · have hmd : crt.1 % d ≡ crt.1 [MOD d'] := (Nat.mod_modEq crt.1 d).of_dvd ⟨p, by rw [hd_eq, mul_comm]⟩
          have h2 := hmd.trans crt.2.2
          simpa [Nat.ModEq, Nat.mod_eq_of_lt ht1_lt] using h2
      · intro t _
        congr 2
        refine Finset.sum_congr rfl (fun ab _ => ?_)
        have hiff : (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) ↔
            ((p : ℤ) ∣ (ab.2 - ((t % p : ℕ) : ℤ) * ab.1) ∧ (d' : ℤ) ∣ (ab.2 - ((t % d' : ℕ) : ℤ) * ab.1)) := by
          have hp_mod : (p : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) ↔ (p : ℤ) ∣ (ab.2 - ((t % p : ℕ) : ℤ) * ab.1) := by
            have hdiff : (ab.2 - ((t % p : ℕ) : ℤ) * ab.1) - (ab.2 - (t : ℤ) * ab.1) =
                ((t - t % p : ℕ) : ℤ) * ab.1 := by
              have hle : t % p ≤ t := Nat.mod_le t p
              have : ((t - t % p : ℕ) : ℤ) = (t : ℤ) - ((t % p : ℕ) : ℤ) := Int.ofNat_sub hle
              rw [this]; ring
            have hpd_t : (p : ℤ) ∣ ((t - t % p : ℕ) : ℤ) * ab.1 := by
              refine dvd_mul_of_dvd_left ?_ _
              have : p ∣ (t - t % p) := by
                have := Nat.div_add_mod t p; exact ⟨t / p, by omega⟩
              exact_mod_cast this
            constructor <;> intro h
            · have heq : ab.2 - ((t % p : ℕ) : ℤ) * ab.1 = (ab.2 - (t : ℤ) * ab.1) + ((t - t % p : ℕ) : ℤ) * ab.1 := by linarith
              rw [heq]; exact dvd_add h hpd_t
            · have heq : ab.2 - (t : ℤ) * ab.1 = (ab.2 - ((t % p : ℕ) : ℤ) * ab.1) - ((t - t % p : ℕ) : ℤ) * ab.1 := by linarith
              rw [heq]; exact dvd_sub h hpd_t
          have hd'_mod : (d' : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) ↔ (d' : ℤ) ∣ (ab.2 - ((t % d' : ℕ) : ℤ) * ab.1) := by
            have hdiff : (ab.2 - ((t % d' : ℕ) : ℤ) * ab.1) - (ab.2 - (t : ℤ) * ab.1) =
                ((t - t % d' : ℕ) : ℤ) * ab.1 := by
              have hle : t % d' ≤ t := Nat.mod_le t d'
              have : ((t - t % d' : ℕ) : ℤ) = (t : ℤ) - ((t % d' : ℕ) : ℤ) := Int.ofNat_sub hle
              rw [this]; ring
            have hpd_t : (d' : ℤ) ∣ ((t - t % d' : ℕ) : ℤ) * ab.1 := by
              refine dvd_mul_of_dvd_left ?_ _
              have : d' ∣ (t - t % d') := by
                have := Nat.div_add_mod t d'; exact ⟨t / d', by omega⟩
              exact_mod_cast this
            constructor <;> intro h
            · have heq : ab.2 - ((t % d' : ℕ) : ℤ) * ab.1 = (ab.2 - (t : ℤ) * ab.1) + ((t - t % d' : ℕ) : ℤ) * ab.1 := by linarith
              rw [heq]; exact dvd_add h hpd_t
            · have heq : ab.2 - (t : ℤ) * ab.1 = (ab.2 - ((t % d' : ℕ) : ℤ) * ab.1) - ((t - t % d' : ℕ) : ℤ) * ab.1 := by linarith
              rw [heq]; exact dvd_sub h hpd_t
          rw [← hp_mod, ← hd'_mod, hd_eq, Nat.cast_mul]
          have hcopZ : IsCoprime (p : ℤ) (d' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
          exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
            fun ⟨h1, h2⟩ => hcopZ.mul_dvd h1 h2⟩
        simp only [hiff]
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl (fun t₀ _ => Finset.sum_congr rfl (fun t₁ _ => ?_))
    congr 2
    refine Finset.sum_congr rfl (fun ab _ => ?_)
    have : NeZero d' := ⟨by omega⟩
    by_cases hda : (p : ℤ) ∣ ab.1
    · have : NeZero p := ⟨hp.ne_zero⟩
      have hj0 : jacobiSym ab.1 p = 0 := by
        refine jacobiSym.eq_zero_iff_not_coprime.mpr (fun hg => ?_)
        have hpd_a : p ∣ ab.1.natAbs := Int.natCast_dvd.mp hda
        have h1 : p ∣ Nat.gcd ab.1.natAbs p := Nat.dvd_gcd hpd_a dvd_rfl
        have hg' : Nat.gcd ab.1.natAbs p = 1 := by simpa [Int.gcd] using hg
        rw [hg'] at h1; exact hp.ne_one (Nat.dvd_one.mp h1)
      have hjd0 : jacobiSym ab.1 d = 0 := by rw [hd_eq, jacobiSym.mul_right, hj0, zero_mul]
      simp [hda, hjd0]
    · have : NeZero p := ⟨hp.ne_zero⟩
      rw [hd_eq, jacobiSym.mul_right]; push_cast
      by_cases h1 : (p : ℤ) ∣ (ab.2 - (t₀ : ℤ) * ab.1) <;>
      by_cases h2 : (d' : ℤ) ∣ (ab.2 - (t₁ : ℤ) * ab.1)
      · simp only [h1, h2, hda, and_self, not_false_eq_true, ↓reduceIte]; ring
      · simp only [h1, h2, hda, and_false, false_and, not_false_eq_true, ↓reduceIte, zero_mul]
      · simp only [h1, h2, hda, and_false, false_and, not_false_eq_true, ↓reduceIte, zero_mul]
      · simp only [h1, h2, hda, and_false, false_and, not_false_eq_true, ↓reduceIte, zero_mul]
  -- Reindex `d ↦ d' = d / p ∈ oddSqfDyadicDiv D' T_τ ∪ oddSqfDyadicDiv (2 * D') T_τ`
  have himg_sub : ((oddSqfDyadicDiv D T_τ).filter (fun d => p ∣ d)).image (fun d => d / p) ⊆
      oddSqfDyadicDiv D' T_τ ∪ oddSqfDyadicDiv (2 * D') T_τ := by
    intro d' hd'
    rcases Finset.mem_image.mp hd' with ⟨d, hd, rfl⟩
    rcases Finset.mem_filter.mp hd with ⟨hd_mem, hpd⟩
    simp only [oddSqfDyadicDiv, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hd_mem
    have hd_pos : 1 ≤ d := hd_mem.1.1.1
    have hd_lt : d ≤ 2 * D - 1 := hd_mem.1.1.2
    have hd_odd : Odd d := hd_mem.1.2.1
    have hd_sf : Squarefree d := hd_mem.1.2.2
    have hD_le : D ≤ d := hd_mem.2.1
    have htau_le : d.divisors.card ≤ T_τ := hd_mem.2.2
    have hd_eq : p * (d / p) = d := Nat.mul_div_cancel' hpd
    have hd'_odd : Odd (d / p) := by
      rcases hd_odd with ⟨k, hk⟩; by_contra hne
      have hev : Even (d / p) := Nat.not_odd_iff_even.mp hne
      have : Even d := by rw [← hd_eq]; exact hev.mul_left p
      rw [Nat.even_iff] at this; omega
    have hd'_sf : Squarefree (d / p) := hd_sf.squarefree_of_dvd ⟨p, by rw [mul_comm, hd_eq]⟩
    have hd'_tau : (d / p).divisors.card ≤ T_τ :=
      (Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) ⟨p, by rw [mul_comm, hd_eq]⟩)).trans htau_le
    have hD'_le : D' ≤ d / p := Nat.div_le_div_right hD_le
    have hupper : d / p ≤ 2 * (2 * D') - 1 := by
      have hD_lt : D < D' * p + p := Nat.lt_div_mul_add (a := D) hp_pos
      have hmul : p * (d / p) ≤ 2 * D - 1 := by rw [hd_eq]; exact hd_lt
      have h2D : 2 * D - 1 < 2 * (D' * p + p) := by omega
      have h4D : 2 * (D' * p + p) ≤ p * (4 * D') := by nlinarith
      have hlt : p * (d / p) < p * (4 * D') := by omega
      have hlt' : d / p < 4 * D' := Nat.lt_of_mul_lt_mul_left hlt
      omega
    by_cases hle2 : d / p ≤ 2 * D' - 1
    · apply Finset.mem_union_left
      simp only [oddSqfDyadicDiv, oddSqf, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨by omega, hle2⟩, hd'_odd, hd'_sf⟩, hD'_le, hd'_tau⟩
    · apply Finset.mem_union_right
      simp only [oddSqfDyadicDiv, oddSqf, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨by omega, hupper⟩, hd'_odd, hd'_sf⟩, by omega, hd'_tau⟩
  have hinj : Set.InjOn (fun d => d / p) ↑((oddSqfDyadicDiv D T_τ).filter (fun d => p ∣ d)) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₁).2
    have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₂).2
    dsimp only at heq; rw [← h1, ← h2, heq]
  rw [Finset.sum_congr rfl hper_d, Finset.sum_comm]
  -- Apply `hHB` for each `t₀ ∈ range p` and sum over disjoint supports!
  have hper_t0 : ∀ t₀ ∈ Finset.range p,
      (∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => p ∣ d), ∑ t₁ ∈ Finset.range (d / p),
        ‖∑ ab ∈ B,
            if ((d / p : ℕ) : ℤ) ∣ (ab.2 - (t₁ : ℤ) * ab.1) then
              (if (p : ℤ) ∣ (ab.2 - (t₀ : ℤ) * ab.1) ∧ ¬ (p : ℤ) ∣ ab.1 then
                α ab * (jacobiSym ab.1 p : ℂ) else 0) * (jacobiSym ab.1 (d / p) : ℂ)
            else 0‖ ^ 2) ≤
      (B_dyad D' + B_dyad (2 * D')) *
        ∑ ab ∈ B, ‖if (p : ℤ) ∣ (ab.2 - (t₀ : ℤ) * ab.1) ∧ ¬ (p : ℤ) ∣ ab.1 then
          α ab * (jacobiSym ab.1 p : ℂ) else 0‖ ^ 2 := by
    intro t₀ _
    let α' : ℤ × ℤ → ℂ := fun ab =>
      if (p : ℤ) ∣ (ab.2 - (t₀ : ℤ) * ab.1) ∧ ¬ (p : ℤ) ∣ ab.1 then α ab * (jacobiSym ab.1 p : ℂ) else 0
    have hrew : (∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => p ∣ d), ∑ t₁ ∈ Finset.range (d / p),
          ‖∑ ab ∈ B, if ((d / p : ℕ) : ℤ) ∣ (ab.2 - (t₁ : ℤ) * ab.1) then α' ab * (jacobiSym ab.1 (d / p) : ℂ) else 0‖ ^ 2) =
        ∑ d' ∈ ((oddSqfDyadicDiv D T_τ).filter (fun d => p ∣ d)).image (fun d => d / p), ∑ t₁ ∈ Finset.range d',
          ‖∑ ab ∈ B, if (d' : ℤ) ∣ (ab.2 - (t₁ : ℤ) * ab.1) then α' ab * (jacobiSym ab.1 d' : ℂ) else 0‖ ^ 2 := by
      rw [Finset.sum_image hinj]
    rw [hrew]
    let g : ℕ → ℝ := fun d' => ∑ t₁ ∈ Finset.range d',
      ‖∑ ab ∈ B, if (d' : ℤ) ∣ (ab.2 - (t₁ : ℤ) * ab.1) then α' ab * (jacobiSym ab.1 d' : ℂ) else 0‖ ^ 2
    have hsub_le : (∑ d' ∈ ((oddSqfDyadicDiv D T_τ).filter (fun d => p ∣ d)).image (fun d => d / p), g d') ≤
        (∑ d' ∈ oddSqfDyadicDiv D' T_τ, g d') + (∑ d' ∈ oddSqfDyadicDiv (2 * D') T_τ, g d') := by
      have h1 : (∑ d' ∈ ((oddSqfDyadicDiv D T_τ).filter (fun d => p ∣ d)).image (fun d => d / p), g d') ≤
          ∑ d' ∈ oddSqfDyadicDiv D' T_τ ∪ oddSqfDyadicDiv (2 * D') T_τ, g d' :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hiu := Finset.sum_union_inter (s₁ := oddSqfDyadicDiv D' T_τ) (s₂ := oddSqfDyadicDiv (2 * D') T_τ) (f := g)
      have hinter_nn : 0 ≤ ∑ d' ∈ oddSqfDyadicDiv D' T_τ ∩ oddSqfDyadicDiv (2 * D') T_τ, g d' :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hb1 := hHB (T' := T_τ) hL hD'1 hD₀ hD₀_le α'
    have hb2 := hHB (T' := T_τ) hL (by omega : 1 ≤ 2 * D') hD₀ (by omega : D₀ ≤ 2 * (2 * D')) α'
    dsimp only at hb1 hb2
    calc _ ≤ _ := hsub_le
      _ ≤ B_dyad D' * (∑ ab ∈ B, ‖α' ab‖ ^ 2) + B_dyad (2 * D') * (∑ ab ∈ B, ‖α' ab‖ ^ 2) := add_le_add hb1 hb2
      _ = (B_dyad D' + B_dyad (2 * D')) * (∑ ab ∈ B, ‖α' ab‖ ^ 2) := by ring
  have hsum_t0 : (∑ t₀ ∈ Finset.range p, ∑ ab ∈ B,
        ‖if (p : ℤ) ∣ (ab.2 - (t₀ : ℤ) * ab.1) ∧ ¬ (p : ℤ) ∣ ab.1 then α ab * (jacobiSym ab.1 p : ℂ) else 0‖ ^ 2) ≤
      ∑ ab ∈ B, ‖α ab‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun ab _ => ?_)
    by_cases hda : (p : ℤ) ∣ ab.1
    · simp [hda]
    · -- Unique `t₀ ∈ range p` with `p ∣ ab.2 - t₀ * ab.1`
      have hcopZ : IsCoprime ab.1 (p : ℤ) := by
        have hcopN : Nat.Coprime p ab.1.natAbs :=
          hp.coprime_iff_not_dvd.mpr (fun h => hda (Int.natCast_dvd.mpr h))
        exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcopN.symm.gcd_eq_one)
      rcases hcopZ with ⟨u, v, huv⟩
      set t0Z : ℤ := (ab.2 * u) % (p : ℤ)
      have ht0_nn : 0 ≤ t0Z := Int.emod_nonneg _ (by positivity)
      have ht0_lt : t0Z < (p : ℤ) := Int.emod_lt_of_pos _ (by positivity)
      set t₀ := t0Z.toNat
      have ht0_cast : (t₀ : ℤ) = t0Z := Int.toNat_of_nonneg ht0_nn
      have ht0_dvd : (p : ℤ) ∣ (ab.2 - (t₀ : ℤ) * ab.1) := by
        rw [ht0_cast]
        have hd1 : (p : ℤ) ∣ (ab.2 * u - t0Z) := Int.modEq_iff_dvd.mp (Int.mod_modEq (ab.2 * u) _)
        have hid : ab.2 - t0Z * ab.1 = ab.1 * (ab.2 * u - t0Z) + (p : ℤ) * (ab.2 * v) := by
          linear_combination -ab.2 * huv
        rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_right _ _)
      have huniq : ∀ t ∈ Finset.range p, (p : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) → t = t₀ := by
        intro t ht hdt
        have hdiff : (p : ℤ) ∣ ((t : ℤ) - (t₀ : ℤ)) * ab.1 := by
          have hid : ((t : ℤ) - (t₀ : ℤ)) * ab.1 = (ab.2 - (t₀ : ℤ) * ab.1) - (ab.2 - (t : ℤ) * ab.1) := by ring
          rw [hid]; exact dvd_sub ht0_dvd hdt
        have hcop' : IsCoprime (p : ℤ) ab.1 := ⟨v, u, by linarith⟩
        rcases hcop'.dvd_of_dvd_mul_right hdiff with ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_contra hne
          have h1 : (p : ℤ) ≤ |(t : ℤ) - (t₀ : ℤ)| := by
            rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have := Int.one_le_abs hne; nlinarith [Nat.cast_nonneg (α := ℤ) p]
          have h2 : |(t : ℤ) - (t₀ : ℤ)| < (p : ℤ) := by
            have := Finset.mem_range.mp ht; rw [abs_lt]; constructor <;> omega
          omega
        rw [hq0, mul_zero] at hq; omega
      rw [Finset.sum_eq_single t₀]
      · rw [if_pos ⟨ht0_dvd, hda⟩, norm_mul, mul_pow]
        have hj : ‖(jacobiSym ab.1 p : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; rcases jacobiSym.trichotomy ab.1 p with h | h | h <;> (rw [h]; norm_num)
        have hj2 : ‖(jacobiSym ab.1 p : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hj
        nlinarith [sq_nonneg ‖α ab‖]
      · intro t ht hne
        have hnot : ¬ (p : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) := fun h => hne (huniq t ht h)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hBnn : 0 ≤ B_dyad D' + B_dyad (2 * D') := by positivity
  calc _ ≤ ∑ t₀ ∈ Finset.range p, (B_dyad D' + B_dyad (2 * D')) *
            ∑ ab ∈ B, ‖if (p : ℤ) ∣ (ab.2 - (t₀ : ℤ) * ab.1) ∧ ¬ (p : ℤ) ∣ ab.1 then
              α ab * (jacobiSym ab.1 p : ℂ) else 0‖ ^ 2 := Finset.sum_le_sum hper_t0
    _ = (B_dyad D' + B_dyad (2 * D')) * ∑ t₀ ∈ Finset.range p, ∑ ab ∈ B, _ := (Finset.mul_sum _ _ _).symm
    _ ≤ (B_dyad D' + B_dyad (2 * D')) * ∑ ab ∈ B, ‖α ab‖ ^ 2 := mul_le_mul_of_nonneg_left hsum_t0 hBnn

/-- Helper: for any subset `S ⊆ boxPrimOdd L` and any `α` with `‖α‖ ≤ 1`,
`∑_{d ∈ oddSqfDyadicDiv D T_τ} ∑_{t < d} ‖∑_{z ∈ S, d ∣ b - t a} α z (a / d)‖²`
is bounded by `2 * |S| * (2 * D) + ∑_{z₁, z₂ ∈ S, z2Det ≠ 0} τ(|z2Det z₁ z₂|)`. -/
theorem jacobi_l2_subset_le_diag_plus_tau {L D T_τ : ℕ} (hD : 1 ≤ D)
    {S : Finset (ℤ × ℤ)} (hS : S ⊆ boxPrimOdd L) {α : ℤ × ℤ → ℂ} (hα : ∀ z, ‖α z‖ ≤ 1) :
    (∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ S, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      4 * (D : ℝ) * (S.card : ℝ) +
      ∑ p ∈ (S ×ˢ S).filter (fun p => z2Det p.1 p.2 ≠ 0), ((z2Det p.1 p.2).natAbs.divisors.card : ℝ) := by
  set Dset := oddSqfDyadicDiv D T_τ
  have hcast : ((∑ d ∈ Dset, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ S, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ S ×ˢ S, α p.1 * starRingEnd ℂ (α p.2) *
        ∑ d ∈ Dset, if (d : ℤ) ∣ z2Det p.1 p.2 then (jacobiSym (p.1.1 * p.2.1) d : ℂ) else 0 := by
    simp_rw [Complex.ofReal_sum]
    have h1 : ∀ d ∈ Dset,
        (∑ t ∈ Finset.range d, ((‖∑ ab ∈ S, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then
          α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 : ℝ) : ℂ)) =
        ∑ z₁ ∈ S, ∑ z₂ ∈ S, if (d : ℤ) ∣ z2Det z₁ z₂ then
          α z₁ * starRingEnd ℂ (α z₂) * (jacobiSym (z₁.1 * z₂.1) d : ℂ) else 0 := fun d hd => by
      have hd1 : 1 ≤ d := hD.trans (Finset.mem_filter.mp hd).2.1
      simpa [Complex.ofReal_sum] using jacobi_line_l2_eq_pair_sum hd1 S α
    rw [Finset.sum_congr rfl h1]
    simp_rw [← Finset.sum_product' (s := S) (t := S)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => by split_ifs <;> simp)
  have hnorm : (∑ d ∈ Dset, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ S, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      ∑ p ∈ S ×ˢ S, ((Dset.filter (fun d : ℕ => (d : ℤ) ∣ z2Det p.1 p.2)).card : ℝ) := by
    have hnn : 0 ≤ ∑ d ∈ Dset, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ S, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.norm_of_nonneg hnn, ← Complex.norm_real, hcast]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have hα12 : ‖α p.1‖ * ‖α p.2‖ ≤ 1 := by
      have h1 := hα p.1; have h2 := hα p.2; nlinarith [norm_nonneg (α p.1), norm_nonneg (α p.2)]
    have hinner : ‖∑ d ∈ Dset, if (d : ℤ) ∣ z2Det p.1 p.2 then (jacobiSym (p.1.1 * p.2.1) d : ℂ) else 0‖ ≤
        ((Dset.filter (fun d : ℕ => (d : ℤ) ∣ z2Det p.1 p.2)).card : ℝ) := by
      rw [← Finset.sum_filter (p := fun d : ℕ => (d : ℤ) ∣ z2Det p.1 p.2)]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ d ∈ Dset.filter (fun d : ℕ => (d : ℤ) ∣ z2Det p.1 p.2), ‖(jacobiSym (p.1.1 * p.2.1) d : ℂ)‖
          ≤ ∑ _d ∈ Dset.filter (fun d : ℕ => (d : ℤ) ∣ z2Det p.1 p.2), (1 : ℝ) :=
            Finset.sum_le_sum (fun d _ => by
              rw [Complex.norm_intCast]
              rcases jacobiSym.trichotomy (p.1.1 * p.2.1) d with h | h | h <;> (rw [h]; norm_num))
        _ = _ := by simp
    calc ‖α p.1‖ * ‖α p.2‖ * ‖∑ d ∈ Dset, _‖
        ≤ 1 * ((Dset.filter (fun d : ℕ => (d : ℤ) ∣ z2Det p.1 p.2)).card : ℝ) :=
          mul_le_mul hα12 hinner (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  -- Split `S ×ˢ S` into `z2Det = 0` (`p.2 = ±p.1`) and `z2Det ≠ 0`
  have hsplit : (∑ p ∈ S ×ˢ S, ((Dset.filter (fun d : ℕ => (d : ℤ) ∣ z2Det p.1 p.2)).card : ℝ)) =
      (∑ p ∈ (S ×ˢ S).filter (fun p => z2Det p.1 p.2 = 0), ((Dset.filter (fun d : ℕ => (d : ℤ) ∣ z2Det p.1 p.2)).card : ℝ)) +
      (∑ p ∈ (S ×ˢ S).filter (fun p => z2Det p.1 p.2 ≠ 0), ((Dset.filter (fun d : ℕ => (d : ℤ) ∣ z2Det p.1 p.2)).card : ℝ)) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hDcard : (Dset.card : ℝ) ≤ 2 * (D : ℝ) := by
    have hsub : Dset ⊆ Finset.Icc 1 (2 * D - 1) := by
      intro d hd; simp only [Dset, oddSqfDyadicDiv, oddSqf, Finset.mem_filter] at hd; exact hd.1.1
    have h1 : Dset.card ≤ 2 * D := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast h1
  -- Diagonal `z2Det p.1 p.2 = 0` on primitive points implies `p.2 = p.1 ∨ p.2 = -p.1`
  have hdiag_card : ((S ×ˢ S).filter (fun p => z2Det p.1 p.2 = 0)).card ≤ 2 * S.card := by
    have hsub : (S ×ˢ S).filter (fun p => z2Det p.1 p.2 = 0) ⊆
        S.image (fun z => (z, z)) ∪ S.image (fun z => (z, (-z.1, -z.2))) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpr, hdet0⟩
      rcases Finset.mem_product.mp hpr with ⟨hz1, hz2⟩
      have hp1 := (Finset.mem_filter.mp (hS hz1)).2
      have hp2 := (Finset.mem_filter.mp (hS hz2)).2
      have hcop1 : IsCoprime p.1.1 p.1.2 := Int.isCoprime_iff_gcd_eq_one.mpr hp1.1
      have hcop2 : IsCoprime p.2.1 p.2.2 := Int.isCoprime_iff_gcd_eq_one.mpr hp2.1
      have hdet_eq : p.1.1 * p.2.2 = p.1.2 * p.2.1 := by unfold z2Det at hdet0; linarith
      have hd12 : p.1.1 ∣ p.2.1 := hcop1.dvd_of_dvd_mul_left ⟨p.2.2, by linarith⟩
      have hd21 : p.2.1 ∣ p.1.1 := hcop2.dvd_of_dvd_mul_left ⟨p.1.2, by linarith⟩
      have ha1_ne : p.1.1 ≠ 0 := by intro h0; rw [h0] at hp1; simp at hp1
      rcases Int.associated_iff.mp (associated_of_dvd_dvd hd21 hd12) with heq | hneg
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨p.1, hz1, ?_⟩
        have hb : p.2.2 = p.1.2 := mul_left_cancel₀ ha1_ne (by rw [hdet_eq, heq]; ring)
        exact Prod.ext rfl (Prod.ext heq.symm hb.symm)
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨p.1, hz1, ?_⟩
        have hb : p.2.2 = -p.1.2 := mul_left_cancel₀ ha1_ne (by rw [hdet_eq, hneg]; ring)
        exact Prod.ext rfl (Prod.ext (by linarith) (by linarith))
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * S.card := by ring
  have hD_le : ∀ p : (ℤ × ℤ) × (ℤ × ℤ), ((Dset.filter (fun d : ℕ => (d : ℤ) ∣ z2Det p.1 p.2)).card : ℝ) ≤ 2 * (D : ℝ) :=
    fun p => (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ Dset))).trans hDcard
  have hdiag_le : (∑ p ∈ (S ×ˢ S).filter (fun p => z2Det p.1 p.2 = 0),
        ((Dset.filter (fun d : ℕ => (d : ℤ) ∣ z2Det p.1 p.2)).card : ℝ)) ≤ 4 * (D : ℝ) * (S.card : ℝ) := by
    calc _ ≤ ∑ _p ∈ (S ×ˢ S).filter (fun p => z2Det p.1 p.2 = 0), (2 * (D : ℝ)) :=
          Finset.sum_le_sum (fun p _ => hD_le p)
      _ = (((S ×ˢ S).filter (fun p => z2Det p.1 p.2 = 0)).card : ℝ) * (2 * (D : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (S.card : ℝ)) * (2 * (D : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdiag_card) (by positivity)
      _ = 4 * (D : ℝ) * (S.card : ℝ) := by ring
  have hoff_le : (∑ p ∈ (S ×ˢ S).filter (fun p => z2Det p.1 p.2 ≠ 0),
        ((Dset.filter (fun d : ℕ => (d : ℤ) ∣ z2Det p.1 p.2)).card : ℝ)) ≤
      ∑ p ∈ (S ×ˢ S).filter (fun p => z2Det p.1 p.2 ≠ 0), ((z2Det p.1 p.2).natAbs.divisors.card : ℝ) := by
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hne := (Finset.mem_filter.mp hp).2
    have hsub : Dset.filter (fun d : ℕ => (d : ℤ) ∣ z2Det p.1 p.2) ⊆ (z2Det p.1 p.2).natAbs.divisors := by
      intro d hd
      exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (Finset.mem_filter.mp hd).2, Int.natAbs_ne_zero.mpr hne⟩
    exact_mod_cast Finset.card_le_card hsub
  exact hnorm.trans (hsplit.le.trans (add_le_add hdiag_le hoff_le))

/-- Bound on the `p ∣ a` slice after enlarging moduli: saves `p / (log L)^2`. -/
theorem seam_p_dvd_a_bound {L D T_τ p : ℕ} (hL : 1 ≤ L) (hD : 1 ≤ D) (hp : 1 ≤ p) (hpL : p ≤ L)
    {α : ℤ × ℤ → ℂ} (hsupp : ∀ z, z ∉ boxPrimOdd L → α z = 0) (hα : ∀ z, ‖α z‖ ≤ 1) :
    (∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun ab => (p : ℤ) ∣ ab.1),
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      48 * (D : ℝ) * (L : ℝ) ^ 2 / (p : ℝ) +
      132 * Real.sqrt 2 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (p : ℝ) := by
  set S := (boxPrimOdd L).filter (fun ab => (p : ℤ) ∣ ab.1)
  have heq : ∀ d ∈ oddSqfDyadicDiv D T_τ, ∀ t ∈ Finset.range d,
      (∑ ab ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun ab => (p : ℤ) ∣ ab.1),
          if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0) =
      ∑ ab ∈ S, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0 := by
    intro d _ t _
    symm
    refine Finset.sum_subset (fun ab hab => ?_) (fun ab hab hnot => ?_)
    · rcases Finset.mem_filter.mp hab with ⟨hB, hpd⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1, hpd⟩
    · have hnotB : ab ∉ boxPrimOdd L := fun hB => hnot (Finset.mem_filter.mpr ⟨hB, (Finset.mem_filter.mp hab).2⟩)
      simp [hsupp ab hnotB]
  have hrew : (∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun ab => (p : ℤ) ∣ ab.1),
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) =
      ∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ S, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 :=
    Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun t ht => by rw [heq d hd t ht]))
  rw [hrew]
  refine (jacobi_l2_subset_le_diag_plus_tau hD (Finset.filter_subset _ _) hα).trans ?_
  have hScard := card_boxPrimOdd_re_dvd_le hL hp hpL
  have hdiag : 4 * (D : ℝ) * (S.card : ℝ) ≤ 48 * (D : ℝ) * (L : ℝ) ^ 2 / (p : ℝ) := by
    calc 4 * (D : ℝ) * (S.card : ℝ)
        ≤ 4 * (D : ℝ) * (12 * (L : ℝ) ^ 2 / (p : ℝ)) := mul_le_mul_of_nonneg_left hScard (by positivity)
      _ = 48 * (D : ℝ) * (L : ℝ) ^ 2 / (p : ℝ) := by ring
  -- Off-diagonal via Cauchy–Schwarz + `sum_pairs_dvd_divisors_pow_le 2` with `q = 1`
  have hoff_cs : (∑ q_p ∈ (S ×ˢ S).filter (fun z => z2Det z.1 z.2 ≠ 0), ((z2Det q_p.1 q_p.2).natAbs.divisors.card : ℝ)) ≤
      Real.sqrt (((S ×ˢ S).filter (fun z => z2Det z.1 z.2 ≠ 0)).card : ℝ) *
      Real.sqrt (∑ q_p ∈ (S ×ˢ S).filter (fun z => z2Det z.1 z.2 ≠ 0), ((z2Det q_p.1 q_p.2).natAbs.divisors.card : ℝ) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((S ×ˢ S).filter (fun z => z2Det z.1 z.2 ≠ 0))
      (fun _ => (1 : ℝ)) (fun z => ((z2Det z.1 z.2).natAbs.divisors.card : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  have hcard1 : (((S ×ˢ S).filter (fun z => z2Det z.1 z.2 ≠ 0)).card : ℝ) ≤ (12 * (L : ℝ) ^ 2 / (p : ℝ)) ^ 2 := by
    have h1 : (((S ×ˢ S).filter (fun z => z2Det z.1 z.2 ≠ 0)).card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      have hcard_le := (Finset.card_le_card (Finset.filter_subset (fun z : (ℤ × ℤ) × (ℤ × ℤ) => z2Det z.1 z.2 ≠ 0) (S ×ˢ S))).trans_eq
        (Finset.card_product S S)
      have hR : (((S ×ˢ S).filter (fun z => z2Det z.1 z.2 ≠ 0)).card : ℝ) ≤ (S.card : ℝ) * (S.card : ℝ) := by
        exact_mod_cast hcard_le
      linarith [sq (S.card : ℝ)]
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hScard 2)
  have hmom2 : (∑ q_p ∈ (S ×ˢ S).filter (fun z => z2Det z.1 z.2 ≠ 0), ((z2Det q_p.1 q_p.2).natAbs.divisors.card : ℝ) ^ 2) ≤
      240 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 := by
    have hsub : (S ×ˢ S).filter (fun z => z2Det z.1 z.2 ≠ 0) ⊆
        ((boxPrimOdd L) ×ˢ (boxPrimOdd L)).filter
          (fun z => z2Det z.1 z.2 ≠ 0 ∧ ((1 : ℕ) : ℤ) ∣ z2Det z.1 z.2 ∧ (z2Det z.1 z.2).natAbs ≤ 2 * L ^ 2) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hpr, hne⟩
      rcases Finset.mem_product.mp hpr with ⟨hz1, hz2⟩
      have h1 := (Finset.mem_filter.mp hz1).1
      have h2 := (Finset.mem_filter.mp hz2).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hne, one_dvd _,
        z2Det_natAbs_le_of_mem_boxPrimOdd h1 h2⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun z => ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 2) (fun _ _ _ => sq_nonneg _)
    have h2 := sum_pairs_dvd_divisors_pow_le (L := L) (q := 1) (M_cap := 2 * L ^ 2) 2 hL le_rfl (by nlinarith) Finset.Subset.rfl
    simp only [Nat.div_one, Nat.divisors_one, Finset.card_singleton, Nat.cast_one, one_pow, mul_one] at h2
    have hcast : ((2 * L ^ 2 : ℕ) : ℝ) = 2 * (L : ℝ) ^ 2 := by push_cast; ring
    rw [hcast] at h2
    refine (h1.trans h2).trans_eq ?_; ring
  have hoff : (∑ q_p ∈ (S ×ˢ S).filter (fun z => z2Det z.1 z.2 ≠ 0), ((z2Det q_p.1 q_p.2).natAbs.divisors.card : ℝ)) ≤
      132 * Real.sqrt 2 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (p : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (2 * (L : ℝ) ^ 2) + 1 := by
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have h12 : (1 : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by nlinarith
      linarith [Real.log_nonneg h12]
    have hs1 : Real.sqrt (((S ×ˢ S).filter (fun z => z2Det z.1 z.2 ≠ 0)).card : ℝ) ≤ 12 * (L : ℝ) ^ 2 / (p : ℝ) := by
      exact (Real.sqrt_le_sqrt hcard1).trans_eq (Real.sqrt_sq (by positivity))
    have hs2 : Real.sqrt (∑ q_p ∈ (S ×ˢ S).filter (fun z => z2Det z.1 z.2 ≠ 0), ((z2Det q_p.1 q_p.2).natAbs.divisors.card : ℝ) ^ 2) ≤
        11 * Real.sqrt 2 * (L : ℝ) ^ 2 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 := by
      refine (Real.sqrt_le_sqrt hmom2).trans ?_
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hrhs : (11 * Real.sqrt 2 * (L : ℝ) ^ 2 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2) ^ 2 =
          242 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 := by
        calc _ = 121 * (Real.sqrt 2) ^ 2 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 := by ring
          _ = _ := by rw [hsq2]; ring
      rw [hrhs]
      have : 0 ≤ (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 := by positivity
      linarith
    calc _ ≤ (12 * (L : ℝ) ^ 2 / (p : ℝ)) * (11 * Real.sqrt 2 * (L : ℝ) ^ 2 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2) :=
          hoff_cs.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity))
      _ = 132 * Real.sqrt 2 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (p : ℝ) := by ring
  exact add_le_add hdiag hoff

/-- Bound on the bad `t₀` slice (`∃ v ≠ 0 ∈ Λ(p^2, t₀), ‖v‖² < (p / K_bad)^2`):
saves `K_bad / (log L)^2` with exact cancellation of `p^2`. -/
theorem seam_bad_t0_bound {L D T_τ p K_bad : ℕ} (hL : 1 ≤ L) (hD : 1 ≤ D)
    (hp : p.Prime) (hp2L : p ^ 2 ≤ L) (hK : 2 ≤ K_bad) (hKp : K_bad ≤ p)
    {α : ℤ × ℤ → ℂ} (hsupp : ∀ z, z ∉ boxPrimOdd L → α z = 0) (hα : ∀ z, ‖α z‖ ≤ 1) :
    let badT0 := (Finset.range (p ^ 2)).filter
      (fun t₀ => ∃ v : ℤ × ℤ, v ≠ (0, 0) ∧ InCongLattice (p ^ 2) t₀ v ∧ z2NormSq v < ((p / K_bad : ℕ) : ℤ) ^ 2)
    2 * ((p ^ 2 : ℕ) : ℝ) *
      (∑ t₀ ∈ badT0, ∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
            (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab),
          if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      3600 * (D : ℝ) * ((p : ℝ) ^ 2) * (L : ℝ) ^ 2 / (K_bad : ℝ) ^ 2 +
      27000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (K_bad : ℝ) := by
  dsimp only
  set badT0 := (Finset.range (p ^ 2)).filter
    (fun t₀ => ∃ v : ℤ × ℤ, v ≠ (0, 0) ∧ InCongLattice (p ^ 2) t₀ v ∧ z2NormSq v < ((p / K_bad : ℕ) : ℤ) ^ 2)
  let B_t : ℕ → Finset (ℤ × ℤ) := fun t₀ =>
    ((boxPrimOdd L).filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab)
  have hper_t0 : ∀ t₀ ∈ badT0,
      (∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
            (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab),
          if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      4 * (D : ℝ) * ((B_t t₀).card : ℝ) +
      ∑ q_p ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0), ((z2Det q_p.1 q_p.2).natAbs.divisors.card : ℝ) := by
    intro t₀ _
    have hrew : (∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
          ‖∑ ab ∈ ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
              (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab),
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) =
        ∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
          ‖∑ ab ∈ B_t t₀, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 := by
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun t _ => ?_))
      congr 2; symm
      refine Finset.sum_subset (fun ab hab => ?_) (fun ab hab hnot => ?_)
      · rcases Finset.mem_filter.mp hab with ⟨h1, hL0⟩
        rcases Finset.mem_filter.mp h1 with ⟨hB, hnd⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1, hnd⟩, hL0⟩
      · rcases Finset.mem_filter.mp hab with ⟨h1, hL0⟩
        rcases Finset.mem_filter.mp h1 with ⟨_, hnd⟩
        have hnotB : ab ∉ boxPrimOdd L := fun hB =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hB, hnd⟩, hL0⟩)
        simp [hsupp ab hnotB]
    rw [hrew]
    exact jacobi_l2_subset_le_diag_plus_tau hD ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hα
  have hBt_card : ∀ t₀ : ℕ, ((B_t t₀).card : ℝ) ≤ 50 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ) := fun t₀ => by
    have hsub : B_t t₀ ⊆ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun z => InCongLattice (p ^ 2) t₀ z) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨h1, hL0⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1, hL0⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (card_congLattice_box_le (by have := hp.one_lt; nlinarith : 1 ≤ p ^ 2) hp2L t₀)
  have hbad_card : (badT0.card : ℝ) ≤ 9 * ((p : ℝ) / (K_bad : ℝ)) ^ 2 := by
    have hnat := card_bad_t0_prime_sq_le hp (by omega : 1 ≤ K_bad) hKp
    have hR : (badT0.card : ℝ) ≤ 9 * ((p / K_bad : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat
    have hdiv : ((p / K_bad : ℕ) : ℝ) ≤ (p : ℝ) / (K_bad : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self p K_bad
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv 2
    linarith
  have hsum_le : (∑ t₀ ∈ badT0, ∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
            (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab),
          if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      (∑ t₀ ∈ badT0, 4 * (D : ℝ) * ((B_t t₀).card : ℝ)) +
      (∑ t₀ ∈ badT0, ∑ q_p ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0),
        ((z2Det q_p.1 q_p.2).natAbs.divisors.card : ℝ)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper_t0
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hK_pos : (0 : ℝ) < (K_bad : ℝ) := by positivity
  -- Diagonal bound
  have hdiag : 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ t₀ ∈ badT0, 4 * (D : ℝ) * ((B_t t₀).card : ℝ)) ≤
      3600 * (D : ℝ) * ((p : ℝ) ^ 2) * (L : ℝ) ^ 2 / (K_bad : ℝ) ^ 2 := by
    have h1 : (∑ t₀ ∈ badT0, 4 * (D : ℝ) * ((B_t t₀).card : ℝ)) ≤
        (badT0.card : ℝ) * (200 * (D : ℝ) * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) := by
      calc _ ≤ ∑ _t₀ ∈ badT0, (200 * (D : ℝ) * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) :=
            Finset.sum_le_sum (fun t₀ _ => by
              calc 4 * (D : ℝ) * ((B_t t₀).card : ℝ)
                  ≤ 4 * (D : ℝ) * (50 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_left (hBt_card t₀) (by positivity)
                _ = _ := by ring)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ t₀ ∈ badT0, 4 * (D : ℝ) * ((B_t t₀).card : ℝ))
        ≤ 2 * ((p ^ 2 : ℕ) : ℝ) * ((badT0.card : ℝ) * (200 * (D : ℝ) * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 400 * (badT0.card : ℝ) * (D : ℝ) * (L : ℝ) ^ 2 := by
          push_cast; field_simp [hp_pos.ne']; ring
      _ ≤ 400 * (9 * ((p : ℝ) / (K_bad : ℝ)) ^ 2) * (D : ℝ) * (L : ℝ) ^ 2 := by
          have : 0 ≤ 400 * (D : ℝ) * (L : ℝ) ^ 2 := by positivity
          nlinarith
      _ = 3600 * (D : ℝ) * ((p : ℝ) ^ 2) * (L : ℝ) ^ 2 / (K_bad : ℝ) ^ 2 := by ring
  -- Off-diagonal bound via Cauchy–Schwarz on `badT0.biUnion (fun t₀ => (B_t t₀ ×ˢ B_t t₀).filter (z2Det ≠ 0))`
  have hdisj : Set.PairwiseDisjoint (badT0 : Set ℕ)
      (fun t₀ => (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hz1).1).1
    have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hz2).1).1
    have hnd := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have hu := existsUnique_t0_mod_prime_sq hp (b := z.1.2) hnd
    have eq1 := hu.unique ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).1, (Finset.mem_filter.mp h1).2⟩
      ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).1, (Finset.mem_filter.mp h2).2⟩
    exact hne eq1
  set U := badT0.biUnion (fun t₀ => (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0))
  have hU_sum : (∑ t₀ ∈ badT0, ∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0),
        ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) =
      ∑ z ∈ U, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) := (Finset.sum_biUnion hdisj).symm
  have hU_card : (U.card : ℝ) ≤ 22500 * (L : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (K_bad : ℝ) ^ 2) := by
    rw [Finset.card_biUnion hdisj]
    have h1 : (∑ t₀ ∈ badT0, (((B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0)).card : ℝ)) ≤
        (badT0.card : ℝ) * (50 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 := by
      calc _ ≤ ∑ _t₀ ∈ badT0, (50 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 :=
            Finset.sum_le_sum (fun t₀ _ => by
              have hc : (((B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0)).card : ℝ) ≤ ((B_t t₀).card : ℝ) ^ 2 := by
                have hcard_le := (Finset.card_le_card
                  (Finset.filter_subset (fun z : (ℤ × ℤ) × (ℤ × ℤ) => z2Det z.1 z.2 ≠ 0) (B_t t₀ ×ˢ B_t t₀))).trans_eq
                  (Finset.card_product (B_t t₀) (B_t t₀))
                have hR : (((B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0)).card : ℝ) ≤
                    ((B_t t₀).card : ℝ) * ((B_t t₀).card : ℝ) := by exact_mod_cast hcard_le
                linarith [sq ((B_t t₀).card : ℝ)]
              exact hc.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hBt_card t₀) 2))
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcast : ((∑ t₀ ∈ badT0, ((B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0)).card : ℕ) : ℝ) =
        ∑ t₀ ∈ badT0, (((B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0)).card : ℝ) := by push_cast; rfl
    rw [hcast]
    calc _ ≤ (9 * ((p : ℝ) / (K_bad : ℝ)) ^ 2) * (50 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 :=
          h1.trans (mul_le_mul_of_nonneg_right hbad_card (by positivity))
      _ = 22500 * (L : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (K_bad : ℝ) ^ 2) := by
          push_cast; field_simp [hp_pos.ne', hK_pos.ne']; ring
  -- Every pair `z ∈ U` satisfies `(p^2 : ℤ) ∣ z2Det z.1 z.2`!
  have hU_sub : U ⊆ ((boxPrimOdd L) ×ˢ (boxPrimOdd L)).filter
      (fun z => z2Det z.1 z.2 ≠ 0 ∧ ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2 ∧ (z2Det z.1 z.2).natAbs ≤ 2 * L ^ 2) := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨t₀, _, hz_t⟩
    rcases Finset.mem_filter.mp hz_t with ⟨hpr, hne⟩
    rcases Finset.mem_product.mp hpr with ⟨hz1, hz2⟩
    have hB1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz1).1).1
    have hB2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz2).1).1
    have hL1 := (Finset.mem_filter.mp hz1).2
    have hL2 := (Finset.mem_filter.mp hz2).2
    have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2 := by
      have hid : z2Det z.1 z.2 = z.1.1 * (z.2.2 - (t₀ : ℤ) * z.2.1) - z.2.1 * (z.1.2 - (t₀ : ℤ) * z.1.1) := by
        unfold z2Det; ring
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right hL2 _) (dvd_mul_of_dvd_right hL1 _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hB1, hB2⟩, hne, hdvd,
      z2Det_natAbs_le_of_mem_boxPrimOdd hB1 hB2⟩
  have hU_mom2 : (∑ z ∈ U, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 2) ≤
      2160 * ((L : ℝ) ^ 4 / (p : ℝ) ^ 2) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hU_sub
      (f := fun z => ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 2) (fun _ _ _ => sq_nonneg _)
    have hp2_le : p ^ 2 ≤ 2 * L ^ 2 := by nlinarith
    have hp2_pos : 0 < p ^ 2 := by have := hp.pos; positivity
    have h2 := sum_pairs_dvd_divisors_pow_le (L := L) (q := p ^ 2) (M_cap := 2 * L ^ 2) 2 hL (by omega) hp2_le Finset.Subset.rfl
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at h2
    have htau_p2 : ((p ^ 2).divisors.card : ℝ) ≤ 3 := by
      have hcard : (p ^ 2).divisors.card = 3 := by
        rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      exact_mod_cast hcard.le
    have hdiv_le : ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) ≤ 2 * (L : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have := Nat.div_mul_le_self (2 * L ^ 2) (p ^ 2)
      exact_mod_cast this
    have hlog_le : Real.log ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) + 1 ≤ Real.log (2 * (L : ℝ) ^ 2) + 1 := by
      have hpos1 : (0 : ℝ) < ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_pos hp2_le hp2_pos
      have hle2 : ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by
        exact_mod_cast Nat.div_le_self (2 * L ^ 2) (p ^ 2)
      linarith [Real.log_le_log hpos1 hle2]
    have hlog_nn : 0 ≤ Real.log ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_pos hp2_le hp2_pos
      linarith [Real.log_nonneg h1]
    calc _ ≤ _ := h1.trans h2
      _ ≤ 120 * (L : ℝ) ^ 2 * (3 : ℝ) ^ 2 *
            ((2 * (L : ℝ) ^ 2 / (p : ℝ) ^ 2) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4) := by
          gcongr
      _ = 2160 * ((L : ℝ) ^ 4 / (p : ℝ) ^ 2) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 := by ring
  have hoff : 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ z ∈ U, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤
      27000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (K_bad : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun z => ((z2Det z.1 z.2).natAbs.divisors.card : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hle_sqrt : (∑ z ∈ U, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤
        Real.sqrt (U.card : ℝ) * Real.sqrt (∑ z ∈ U, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 2) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]; exact Real.le_sqrt_of_sq_le hcs
    have hs1 : Real.sqrt (U.card : ℝ) ≤ 150 * (L : ℝ) ^ 2 / ((p : ℝ) * (K_bad : ℝ)) := by
      refine (Real.sqrt_le_sqrt hU_card).trans ?_
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      ring_nf; exact le_rfl
    have hs2 : Real.sqrt (∑ z ∈ U, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 2) ≤
        90 * ((L : ℝ) ^ 2 / (p : ℝ)) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 := by
      refine (Real.sqrt_le_sqrt hU_mom2).trans ?_
      have hlog_nn : 0 ≤ Real.log (2 * (L : ℝ) ^ 2) + 1 := by
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        have h12 : (1 : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by nlinarith
        linarith [Real.log_nonneg h12]
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have hsq : (90 * ((L : ℝ) ^ 2 / (p : ℝ)) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2) ^ 2 =
          8100 * ((L : ℝ) ^ 4 / (p : ℝ) ^ 2) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 := by ring
      rw [hsq]
      have : 0 ≤ ((L : ℝ) ^ 4 / (p : ℝ) ^ 2) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 := by positivity
      linarith
    calc 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ z ∈ U, _)
        ≤ 2 * ((p ^ 2 : ℕ) : ℝ) * ((150 * (L : ℝ) ^ 2 / ((p : ℝ) * (K_bad : ℝ))) *
            (90 * ((L : ℝ) ^ 2 / (p : ℝ)) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hle_sqrt.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity))) (by positivity)
      _ = 27000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (K_bad : ℝ) := by
          push_cast; field_simp [hp_pos.ne', hK_pos.ne']; ring
  rw [hU_sum] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 2 * ((p ^ 2 : ℕ) : ℝ))
  rw [mul_add] at hmul
  exact hmul.trans (add_le_add hdiag hoff)

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

