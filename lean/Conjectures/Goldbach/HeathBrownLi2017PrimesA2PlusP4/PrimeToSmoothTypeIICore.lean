import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BoxPiecewiseRough
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.LatticeMultiplicity

/-!
# Stage 1 Type II Core: Gaussian Factorization, Cauchy-Schwarz, and Off-Diagonal Reduction

This module prepares the algebraic and combinatorial reduction for the Stage 1 Type II
comparison between `boxPrimeCount X` and `boxRoughSeqPiecewise X z0 H`:
1. Defines the signed weight `bWeight X z0 H b` on `boxRoughs X z0` with exact zero sum
   on every subinterval `subRoughs X z0 H j` and pointwise bound `|bWeight| <= 1`.
2. Strips non-coprime box pairs `(k, b)` with error `O(B^2 * (C_div + C_gauss) * K * P2 * (1/P1 + 2/z0))`.
3. Rewrites the coprime Type II difference as a bilinear sum over Gaussian integers
   `w in primaryPrimitiveSet M` and `z in zBox X M`.
4. Applies Cauchy-Schwarz in `z`, isolates the diagonal `detIm w1 w2 = 0` (which forces `w1 = w2`),
   and reduces each off-diagonal inner sum over `z` to a weighted pair count over
   `(b1, b2) in boxRoughs X z0 x boxRoughs X z0` satisfying `(2*q) | (b2^2 - lam2 * b1^2)`
   and the linear box inequalities `inKBox`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical

section SignedBoxWeight

/-- Signed piecewise weight on `b in boxRoughs X z0`: `+1` if `b` is prime, minus `piecewiseWeight`
    on the unique subinterval containing `b`. -/
noncomputable def bWeight (X z₀ H b : ℕ) : ℝ :=
  (if b ∈ boxPrimes X then (1 : ℝ) else 0) -
    ∑ j ∈ Finset.range H, if b ∈ subRoughs X z₀ H j then piecewiseWeight X z₀ H j else 0

lemma bWeight_on_subRoughs {X z₀ H j b : ℕ} (hX : 100000 ≤ X) (hH : 1 ≤ H)
    (hj : j < H) (hb : b ∈ subRoughs X z₀ H j) :
    bWeight X z₀ H b =
      (if b ∈ subPrimes X H j then (1 : ℝ) else 0) - piecewiseWeight X z₀ H j := by
  unfold bWeight
  have hdisj := subRoughs_pairwiseDisjoint X z₀ H
  have hsum : (∑ i ∈ Finset.range H,
        if b ∈ subRoughs X z₀ H i then piecewiseWeight X z₀ H i else 0) =
      piecewiseWeight X z₀ H j := by
    rw [Finset.sum_eq_single j]
    · simp [hb]
    · intro i hi hne
      have hnot : b ∉ subRoughs X z₀ H i := by
        intro hbi
        exact Finset.disjoint_left.mp (hdisj (Finset.mem_range.mpr hj) hi (Ne.symm hne)) hb hbi
      simp [hnot]
    · intro hjnot; exact absurd (Finset.mem_range.mpr hj) hjnot
  have hprime_iff : b ∈ boxPrimes X ↔ b ∈ subPrimes X H j := by
    rw [← biUnion_subPrimes_eq hX hH, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hi, hbi⟩
      have hbi_r : b ∈ subRoughs X z₀ H i := by
        have hbi' : b ∈ Finset.Icc (subLeft X H i + 1) (subRight X H i) ∧ Nat.Prime b := by
          unfold subPrimes at hbi; simpa only [Finset.mem_filter] using hbi
        have hbr : b ∈ Finset.Icc (subLeft X H j + 1) (subRight X H j) := by
          unfold subRoughs roughInterval at hb; exact (Finset.mem_filter.mp hb).1
        have heq : i = j := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (subInterval_pairwiseDisjoint X H hi (Finset.mem_range.mpr hj) hne) hbi'.1 hbr
        subst heq; exact hb
      have heq : i = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hi (Finset.mem_range.mpr hj) hne) hbi_r hb
      subst heq; exact hbi
    · intro hbp; exact ⟨j, Finset.mem_range.mpr hj, hbp⟩
  rw [hsum]
  by_cases hbp : b ∈ subPrimes X H j
  · rw [if_pos (hprime_iff.mpr hbp), if_pos hbp]
  · rw [if_neg (mt hprime_iff.mp hbp), if_neg hbp]

lemma abs_bWeight_le_one {X z₀ H b : ℕ} (hX : 100000 ≤ X) (hz : z₀ ≤ boxP1 X)
    (hH : 1 ≤ H) (hb : b ∈ boxRoughs X z₀) :
    |bWeight X z₀ H b| ≤ 1 := by
  rw [← biUnion_subRoughs_eq hX hH, Finset.mem_biUnion] at hb
  rcases hb with ⟨j, hj, hbj⟩
  have hj_lt : j < H := Finset.mem_range.mp hj
  rw [bWeight_on_subRoughs hX hH hj_lt hbj]
  have hw_nn : 0 ≤ piecewiseWeight X z₀ H j := piecewiseWeight_nonneg X z₀ H j
  have hw_le : piecewiseWeight X z₀ H j ≤ 1 := piecewiseWeight_le_one hX hz
  by_cases hp : b ∈ subPrimes X H j
  · rw [if_pos hp]; rw [abs_le]; constructor <;> linarith
  · rw [if_neg hp]; rw [abs_le]; constructor <;> linarith

lemma sum_bWeight_subRoughs_eq_zero {X z₀ H j : ℕ} (hX : 100000 ≤ X) (hz : z₀ ≤ boxP1 X)
    (hH : 1 ≤ H) (hj : j < H) :
    ∑ b ∈ subRoughs X z₀ H j, bWeight X z₀ H b = 0 := by
  have hrew : ∑ b ∈ subRoughs X z₀ H j, bWeight X z₀ H b =
      ∑ b ∈ subRoughs X z₀ H j,
        ((if b ∈ subPrimes X H j then (1 : ℝ) else 0) - piecewiseWeight X z₀ H j) :=
    Finset.sum_congr rfl (fun b hb => bWeight_on_subRoughs hX hH hj hb)
  rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have h1 : (∑ b ∈ subRoughs X z₀ H j, if b ∈ subPrimes X H j then (1 : ℝ) else 0) =
      ((subPrimes X H j).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext b
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨subPrimes_subset_subRoughs hX hz h, h⟩⟩
  rw [h1]
  have hmul : ((subRoughs X z₀ H j).card : ℝ) * piecewiseWeight X z₀ H j =
      ((subPrimes X H j).card : ℝ) := by
    unfold piecewiseWeight
    by_cases h0 : (subRoughs X z₀ H j).card = 0
    · rw [if_pos h0, h0, Nat.cast_zero, zero_mul]
      have hsub := Finset.card_le_card (subPrimes_subset_subRoughs (j := j) (H := H) hX hz)
      have hp0 : (subPrimes X H j).card = 0 := by omega
      rw [hp0, Nat.cast_zero]
    · rw [if_neg h0]
      have hne : ((subRoughs X z₀ H j).card : ℝ) ≠ 0 := by exact_mod_cast h0
      field_simp
  linarith

lemma boxPrimeCount_sub_piecewise_eq_sum_bWeight {X z₀ H n : ℕ}
    (hX : 100000 ≤ X) (hz : z₀ ≤ boxP1 X) (hH : 1 ≤ H) :
    (boxPrimeCount X n : ℝ) - boxRoughSeqPiecewise X z₀ H n =
      ∑ b ∈ boxRoughs X z₀,
        bWeight X z₀ H b *
          (((Finset.Icc 1 (boxK X)).filter (fun k => (2 * k) ^ 2 + b ^ 4 = n)).card : ℝ) := by
  have hprime_eq : (boxPrimeCount X n : ℝ) =
      ∑ b ∈ boxRoughs X z₀,
        (if b ∈ boxPrimes X then (1 : ℝ) else 0) *
          (((Finset.Icc 1 (boxK X)).filter (fun k => (2 * k) ^ 2 + b ^ 4 = n)).card : ℝ) := by
    have hnat : boxPrimeCount X n =
        ∑ b ∈ boxPrimes X, ((Finset.Icc 1 (boxK X)).filter (fun k => (2 * k) ^ 2 + b ^ 4 = n)).card := by
      unfold boxPrimeCount
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun kp _ => (⟨kp.2, kp.1⟩ : Sigma fun _ : ℕ => ℕ))
      · intro kp hkp
        simp only [Finset.mem_filter, Finset.mem_product] at hkp
        simp only [Finset.mem_sigma, Finset.mem_filter]
        exact ⟨hkp.1.2, hkp.1.1, hkp.2⟩
      · intro kp₁ _ kp₂ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        exact Prod.ext heq.2 heq.1
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_filter] at hs
        exact ⟨(s.2, s.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.2.1, hs.1⟩, hs.2.2⟩, rfl⟩
    rw [hnat, Nat.cast_sum]
    have hsub : boxPrimes X ⊆ boxRoughs X z₀ := by
      intro p hp
      rw [← biUnion_subPrimes_eq hX hH, Finset.mem_biUnion] at hp
      rcases hp with ⟨j, hj, hpj⟩
      rw [← biUnion_subRoughs_eq hX hH, Finset.mem_biUnion]
      exact ⟨j, hj, subPrimes_subset_subRoughs hX hz hpj⟩
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro b hb; rw [if_pos hb, one_mul]
    · intro b _ hnot; rw [if_neg hnot, zero_mul]
  have hrough_eq : boxRoughSeqPiecewise X z₀ H n =
      ∑ b ∈ boxRoughs X z₀,
        (∑ j ∈ Finset.range H, if b ∈ subRoughs X z₀ H j then piecewiseWeight X z₀ H j else 0) *
          (((Finset.Icc 1 (boxK X)).filter (fun k => (2 * k) ^ 2 + b ^ 4 = n)).card : ℝ) := by
    unfold boxRoughSeqPiecewise
    have hper_j : ∀ j ∈ Finset.range H,
        piecewiseWeight X z₀ H j * (boxRoughCountOn X z₀ H j n : ℝ) =
        ∑ b ∈ subRoughs X z₀ H j,
          piecewiseWeight X z₀ H j *
            (((Finset.Icc 1 (boxK X)).filter (fun k => (2 * k) ^ 2 + b ^ 4 = n)).card : ℝ) := by
      intro j _
      have hnat : boxRoughCountOn X z₀ H j n =
          ∑ b ∈ subRoughs X z₀ H j,
            ((Finset.Icc 1 (boxK X)).filter (fun k => (2 * k) ^ 2 + b ^ 4 = n)).card := by
        unfold boxRoughCountOn
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun kb _ => (⟨kb.2, kb.1⟩ : Sigma fun _ : ℕ => ℕ))
        · intro kb hkb
          simp only [Finset.mem_filter, Finset.mem_product] at hkb
          simp only [Finset.mem_sigma, Finset.mem_filter]
          exact ⟨hkb.1.2, hkb.1.1, hkb.2⟩
        · intro kb₁ _ kb₂ _ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          exact Prod.ext heq.2 heq.1
        · intro s hs
          simp only [Finset.mem_sigma, Finset.mem_filter] at hs
          exact ⟨(s.2, s.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.2.1, hs.1⟩, hs.2.2⟩, rfl⟩
      rw [hnat, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl hper_j]
    have hrew_j : ∀ j ∈ Finset.range H,
        (∑ b ∈ subRoughs X z₀ H j,
          piecewiseWeight X z₀ H j *
            (((Finset.Icc 1 (boxK X)).filter (fun k => (2 * k) ^ 2 + b ^ 4 = n)).card : ℝ)) =
        ∑ b ∈ boxRoughs X z₀,
          (if b ∈ subRoughs X z₀ H j then piecewiseWeight X z₀ H j else 0) *
            (((Finset.Icc 1 (boxK X)).filter (fun k => (2 * k) ^ 2 + b ^ 4 = n)).card : ℝ) := by
      intro j hj
      have hsub : subRoughs X z₀ H j ⊆ boxRoughs X z₀ := by
        intro b hb
        rw [← biUnion_subRoughs_eq hX hH, Finset.mem_biUnion]
        exact ⟨j, hj, hb⟩
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl; intro b hb; rw [if_pos hb]
      · intro b _ hnot; rw [if_neg hnot, zero_mul]
    rw [Finset.sum_congr rfl hrew_j, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_mul]
  rw [hprime_eq, hrough_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro b _
  unfold bWeight; ring

end SignedBoxWeight

section GaussianBoxAndStripping

/-- Finite set of Gaussian integers `z` with `1 <= z.norm <= X / M`. -/
def zBox (X M : ℕ) : Finset GaussianInt :=
  let R : ℤ := (Nat.sqrt (X / M) : ℤ)
  ((Finset.Icc (-R) R ×ˢ Finset.Icc (-R) R).image (fun p => (⟨p.1, p.2⟩ : GaussianInt))).filter
    (fun z => (1 : ℤ) ≤ z.norm ∧ z.norm ≤ (X / M : ℤ))

lemma mem_zBox_iff {X M : ℕ} {z : GaussianInt} :
    z ∈ zBox X M ↔ (1 : ℤ) ≤ z.norm ∧ z.norm ≤ (X / M : ℤ) := by
  unfold zBox
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨(z.re, z.im), ⟨?_, ?_⟩, rfl⟩, h⟩
    · have hsq : z.re ^ 2 ≤ (X / M : ℤ) := by
        have hgn := gnorm_eq z
        have : 0 ≤ z.im ^ 2 := sq_nonneg z.im
        linarith
      have habs : z.re.natAbs ^ 2 ≤ X / M := by
        have : ((z.re.natAbs ^ 2 : ℕ) : ℤ) ≤ (X / M : ℤ) := by
          push_cast; rw [sq_abs]; exact hsq
        exact_mod_cast this
      have hle : z.re.natAbs ≤ Nat.sqrt (X / M) := Nat.le_sqrt'.mpr habs
      have hle_z : (z.re.natAbs : ℤ) ≤ (Nat.sqrt (X / M) : ℤ) := by exact_mod_cast hle
      exact ⟨by linarith [neg_abs_le z.re, Int.natCast_natAbs z.re],
        by linarith [le_abs_self z.re, Int.natCast_natAbs z.re]⟩
    · have hsq : z.im ^ 2 ≤ (X / M : ℤ) := by
        have hgn := gnorm_eq z
        have : 0 ≤ z.re ^ 2 := sq_nonneg z.re
        linarith
      have habs : z.im.natAbs ^ 2 ≤ X / M := by
        have : ((z.im.natAbs ^ 2 : ℕ) : ℤ) ≤ (X / M : ℤ) := by
          push_cast; rw [sq_abs]; exact hsq
        exact_mod_cast this
      have hle : z.im.natAbs ≤ Nat.sqrt (X / M) := Nat.le_sqrt'.mpr habs
      have hle_z : (z.im.natAbs : ℤ) ≤ (Nat.sqrt (X / M) : ℤ) := by exact_mod_cast hle
      exact ⟨by linarith [neg_abs_le z.im, Int.natCast_natAbs z.im],
        by linarith [le_abs_self z.im, Int.natCast_natAbs z.im]⟩

lemma card_zBox_le {X M : ℕ} (hXM : 1 ≤ X / M) :
    (zBox X M).card ≤ 9 * (X / M) := by
  unfold zBox
  set R : ℕ := Nat.sqrt (X / M)
  have hR1 : 1 ≤ R := Nat.le_sqrt'.mpr (by simpa using hXM)
  have hRsq : R * R ≤ X / M := Nat.sqrt_le (X / M)
  have h1 : (((Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).image
      (fun p => (⟨p.1, p.2⟩ : GaussianInt))).filter
      (fun z => (1 : ℤ) ≤ z.norm ∧ z.norm ≤ (X / M : ℤ))).card ≤
      (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).card :=
    (Finset.card_filter_le _ _).trans Finset.card_image_le
  have hcard : (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1 := by
    rw [Int.card_Icc]; omega
  rw [Finset.card_product, hcard] at h1
  have h2 : (2 * R + 1) * (2 * R + 1) ≤ 9 * (R * R) := by nlinarith
  nlinarith

/-- Unrestricted Gaussian indicator weighted by `bWeight`: sums `bWeight b` over `(k, b)` in the
    box with `w * z = <2*k, b^2>`. Note that for fixed `(w, z)` at most one `(k, b)` matches. -/
noncomputable def gaussWeight (X z₀ H : ℕ) (w z : GaussianInt) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (boxK X), ∑ b ∈ boxRoughs X z₀,
    if w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then bWeight X z₀ H b else 0

lemma sum_noncoprime_box_pairs_le {X z₀ : ℕ} (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) :
    (((Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀).filter
      (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2)).card : ℝ) ≤
      2 * (boxK X : ℝ) * (boxP2 X : ℝ) / (z₀ : ℝ) := by
  have hmap : ∀ kb ∈ (Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀).filter
      (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
      Nat.gcd kb.1 kb.2 ∈ Finset.Icc z₀ (boxP2 X) := by
    intro kb hkb
    simp only [Finset.mem_filter, Finset.mem_product] at hkb
    have hbr := mem_boxRoughs_iff.mp hkb.1.2
    have hb_icc := Finset.mem_Icc.mp hbr.1
    have hb_odd : Odd kb.2 := by
      rw [Nat.odd_iff]
      by_contra h2
      have hd2 : 2 ∣ kb.2 := Nat.dvd_of_mod_eq_zero (by omega)
      exact hbr.2 2 Nat.prime_two (by omega) hd2
    have hnot_cop : ¬ Nat.Coprime kb.1 kb.2 := by
      intro hcop
      have h2cop : Nat.Coprime 2 kb.2 := by
        rw [Nat.coprime_comm]
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
          (fun h => hbr.2 2 Nat.prime_two (by omega) h) |>.symm
      exact hkb.2 (h2cop.mul_left hcop)
    set g := Nat.gcd kb.1 kb.2
    have hg_ne1 : g ≠ 1 := hnot_cop
    have hg_dvd_b : g ∣ kb.2 := Nat.gcd_dvd_right kb.1 kb.2
    have hb_pos : 0 < kb.2 := by have := (box_params_ge hX).1; omega
    have hg_le : g ≤ boxP2 X := (Nat.le_of_dvd hb_pos hg_dvd_b).trans hb_icc.2
    have hg_ge : z₀ ≤ g := by
      rcases Nat.exists_prime_and_dvd hg_ne1 with ⟨p, hp, hpg⟩
      by_contra hlt
      have hp_lt : p < z₀ := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hg_dvd_b hb_pos) hpg) (by omega)
      exact hbr.2 p hp hp_lt (dvd_trans hpg hg_dvd_b)
    exact Finset.mem_Icc.mpr ⟨hg_ge, hg_le⟩
  have hcard_eq : ((Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀).filter
      (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2)).card =
      ∑ g ∈ Finset.Icc z₀ (boxP2 X),
        (((Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀).filter
          (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2)).filter (fun kb => Nat.gcd kb.1 kb.2 = g)).card := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      (Finset.sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℕ))).symm
  rw [hcard_eq, Nat.cast_sum]
  have hfiber_le : ∀ g ∈ Finset.Icc z₀ (boxP2 X),
      ((((Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀).filter
        (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2)).filter (fun kb => Nat.gcd kb.1 kb.2 = g)).card : ℝ) ≤
        (boxK X : ℝ) * (boxP2 X : ℝ) * ((1 : ℝ) / ((g : ℝ) ^ 2)) := by
    intro g hg
    have hg_ge : z₀ ≤ g := (Finset.mem_Icc.mp hg).1
    have hg_pos : 0 < g := by omega
    have hsub : ((Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀).filter
        (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2)).filter (fun kb => Nat.gcd kb.1 kb.2 = g) ⊆
        ((Finset.Icc 1 (boxK X / g)).image (fun m => g * m)) ×ˢ
          ((Finset.Icc 1 (boxP2 X / g)).image (fun m => g * m)) := by
      intro kb hkb
      simp only [Finset.mem_filter, Finset.mem_product] at hkb
      have hgk : g ∣ kb.1 := hkb.2 ▸ Nat.gcd_dvd_left kb.1 kb.2
      have hgb : g ∣ kb.2 := hkb.2 ▸ Nat.gcd_dvd_right kb.1 kb.2
      have hk_icc := Finset.mem_Icc.mp hkb.1.1.1
      have hb_icc := Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hkb.1.1.2).1
      rcases hgk with ⟨m₁, hm₁⟩
      rcases hgb with ⟨m₂, hm₂⟩
      have hm1_pos : 1 ≤ m₁ := by
        by_contra h0; have : m₁ = 0 := by omega
        subst this; simp at hm₁; omega
      have hm2_pos : 1 ≤ m₂ := by
        have := (box_params_ge hX).1
        by_contra h0; have : m₂ = 0 := by omega
        subst this; simp at hm₂; omega
      have hm1_le : m₁ ≤ boxK X / g := (Nat.le_div_iff_mul_le hg_pos).mpr (by rw [mul_comm, ← hm₁]; exact hk_icc.2)
      have hm2_le : m₂ ≤ boxP2 X / g := (Nat.le_div_iff_mul_le hg_pos).mpr (by rw [mul_comm, ← hm₂]; exact hb_icc.2)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨m₁, Finset.mem_Icc.mpr ⟨hm1_pos, hm1_le⟩, hm₁.symm⟩,
         Finset.mem_image.mpr ⟨m₂, Finset.mem_Icc.mpr ⟨hm2_pos, hm2_le⟩, hm₂.symm⟩⟩
    have hnat_le : (((Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀).filter
        (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2)).filter (fun kb => Nat.gcd kb.1 kb.2 = g)).card ≤
        (boxK X / g) * (boxP2 X / g) := by
      calc _ ≤ (((Finset.Icc 1 (boxK X / g)).image (fun m => g * m)) ×ˢ
                ((Finset.Icc 1 (boxP2 X / g)).image (fun m => g * m))).card := Finset.card_le_card hsub
        _ = ((Finset.Icc 1 (boxK X / g)).image (fun m => g * m)).card *
              ((Finset.Icc 1 (boxP2 X / g)).image (fun m => g * m)).card := Finset.card_product _ _
        _ ≤ (Finset.Icc 1 (boxK X / g)).card * (Finset.Icc 1 (boxP2 X / g)).card :=
              Nat.mul_le_mul Finset.card_image_le Finset.card_image_le
        _ = (boxK X / g) * (boxP2 X / g) := by simp [Nat.card_Icc]
    have hr1 : ((((Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀).filter
        (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2)).filter (fun kb => Nat.gcd kb.1 kb.2 = g)).card : ℝ) ≤
        ((boxK X / g : ℕ) : ℝ) * ((boxP2 X / g : ℕ) : ℝ) := by exact_mod_cast hnat_le
    have hK_le : ((boxK X / g : ℕ) : ℝ) ≤ (boxK X : ℝ) / (g : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hg_pos)]
      exact_mod_cast Nat.div_mul_le_self (boxK X) g
    have hP_le : ((boxP2 X / g : ℕ) : ℝ) ≤ (boxP2 X : ℝ) / (g : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hg_pos)]
      exact_mod_cast Nat.div_mul_le_self (boxP2 X) g
    have hr2 : ((boxK X / g : ℕ) : ℝ) * ((boxP2 X / g : ℕ) : ℝ) ≤
        ((boxK X : ℝ) / (g : ℝ)) * ((boxP2 X : ℝ) / (g : ℝ)) :=
      mul_le_mul hK_le hP_le (Nat.cast_nonneg _) (by positivity)
    have hr3 : ((boxK X : ℝ) / (g : ℝ)) * ((boxP2 X : ℝ) / (g : ℝ)) =
        (boxK X : ℝ) * (boxP2 X : ℝ) * ((1 : ℝ) / ((g : ℝ) ^ 2)) := by
      have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
      field_simp
    linarith
  calc ∑ g ∈ Finset.Icc z₀ (boxP2 X),
        ((((Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀).filter
          (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2)).filter (fun kb => Nat.gcd kb.1 kb.2 = g)).card : ℝ)
      ≤ ∑ g ∈ Finset.Icc z₀ (boxP2 X), (boxK X : ℝ) * (boxP2 X : ℝ) * ((1 : ℝ) / ((g : ℝ) ^ 2)) :=
        Finset.sum_le_sum hfiber_le
    _ = (boxK X : ℝ) * (boxP2 X : ℝ) * ∑ g ∈ Finset.Icc z₀ (boxP2 X), (1 : ℝ) / ((g : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ (boxK X : ℝ) * (boxP2 X : ℝ) * (2 / (z₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le (by omega)) (by positivity)
    _ = 2 * (boxK X : ℝ) * (boxP2 X : ℝ) / (z₀ : ℝ) := by ring

/-- Helper: for any box pair `(k, b)` with `1 <= k <= boxK X` and `b in boxRoughs X z0`,
    `2 <= (2*k)^2 + b^4 <= X` and `(2*k)^2 + b^4` is odd. -/
lemma box_pair_bounds_and_odd {X z₀ k b : ℕ} (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀)
    (hk : k ∈ Finset.Icc 1 (boxK X)) (hb : b ∈ boxRoughs X z₀) :
    2 ≤ (2 * k) ^ 2 + b ^ 4 ∧ (2 * k) ^ 2 + b ^ 4 ≤ X ∧ Odd b := by
  have hk' := Finset.mem_Icc.mp hk
  have hbr := mem_boxRoughs_iff.mp hb
  have hb' := Finset.mem_Icc.mp hbr.1
  have hodd : Odd b := by
    rw [Nat.odd_iff]
    by_contra h2
    exact hbr.2 2 Nat.prime_two (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  have ha_le : (2 * k) ^ 2 ≤ X / 4 := by
    have h1 : 2 * k ≤ 2 * (Nat.sqrt X / 4) := by unfold boxK at hk'; omega
    have h2 : 2 * (Nat.sqrt X / 4) ≤ Nat.sqrt X / 2 := by omega
    have h3 : (2 * k) ^ 2 ≤ (Nat.sqrt X / 2) ^ 2 := Nat.pow_le_pow_left (h1.trans h2) 2
    have h4 : (Nat.sqrt X / 2) ^ 2 * 4 ≤ Nat.sqrt X ^ 2 := by
      have : (Nat.sqrt X / 2) * 2 ≤ Nat.sqrt X := Nat.div_mul_le_self _ 2
      nlinarith
    have h5 : Nat.sqrt X ^ 2 ≤ X := by simpa [sq] using Nat.sqrt_le X
    omega
  have hb_le : b ^ 4 ≤ X / 2 := by
    have h1 : b ^ 4 ≤ (boxP2 X) ^ 4 := Nat.pow_le_pow_left hb'.2 4
    have h2 := boxP2_pow_four_le X
    -- Actually boxP2 X = floor(X^(1/4))/2 so boxP2^4 <= X/16, even simpler: (2k)^2 <= X/4 and b^4 <= X?
    -- Wait: boxP2_pow_four_le gives (boxP2 X)^4 <= X; let's bound (boxP2 X)^4 <= X / 2 directly!
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hfl_le : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      Nat.floor_le (by positivity)
    have hdiv_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / 2 := by
      have hnat2 : 2 * boxP2 X ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) := by
        unfold boxP2; exact Nat.mul_div_le _ 2
      have hcast : ((2 * boxP2 X : ℕ) : ℝ) ≤ (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by
        exact_mod_cast hnat2
      rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
      linarith
    have h4 : (boxP2 X : ℝ) ^ (4 : ℕ) ≤ ((X : ℝ) ^ ((1 : ℝ) / 4) / 2) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_le 4
    have hrhs : ((X : ℝ) ^ ((1 : ℝ) / 4) / 2) ^ (4 : ℕ) = (X : ℝ) / 16 := by
      rw [div_pow, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hX_pos.le]; norm_num
    have hnat16 : (boxP2 X) ^ 4 * 16 ≤ X := by
      have : ((boxP2 X ^ 4 * 16 : ℕ) : ℝ) ≤ (X : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hge2 : 2 ≤ (2 * k) ^ 2 + b ^ 4 := by
    have hk1 : 1 ≤ k := hk'.1
    have h4 : 4 ≤ (2 * k) ^ 2 := by nlinarith
    omega
  refine ⟨hge2, by omega, hodd⟩

/-- Rewrite the Type II bilinear sum of `boxPrimeCount - boxRoughSeqPiecewise` as a bilinear sum
    over Gaussian integers `z in zBox X M` and `w in primaryPrimitiveSet M`, up to the small
    non-coprime error. -/
theorem typeII_diff_sub_gauss_le {X z₀ H M C_div C_gauss : ℕ} {B : ℝ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hz_le : z₀ ≤ boxP1 X) (hH : 1 ≤ H) (hM : 1 ≤ M)
    (hB : 0 ≤ B) (α β : ℕ → ℝ)
    (hα : ∀ m, |α m| ≤ B) (hβ : ∀ r, |β r| ≤ B)
    (hC_div : ∀ n ∈ Finset.Icc 2 X,
      ((Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ n)).card ≤ C_div)
    (hC_gauss : ∀ n ∈ Finset.Icc 2 X,
      ((primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤ C_gauss) :
    |(∑ m ∈ Finset.Icc M (2 * M), ∑ r ∈ Finset.Icc 1 (X / M),
        if 2 ≤ m * r ∧ m * r ≤ X then
          α m * β r * ((boxPrimeCount X (m * r) : ℝ) - boxRoughSeqPiecewise X z₀ H (m * r))
        else 0) -
      (∑ z ∈ zBox X M, β z.norm.natAbs *
        ∑ w ∈ primaryPrimitiveSet M, α w.norm.natAbs * gaussWeight X z₀ H w z)| ≤
      B ^ 2 * ((C_div : ℝ) + (C_gauss : ℝ)) * (2 * (boxK X : ℝ) * (boxP2 X : ℝ) / (z₀ : ℝ)) := by
  -- Step 1: Rewrite the first sum over box pairs (k, b) and divisors m | (2k)^2 + b^4
  set boxPairs := Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀
  set S_arith : ℝ := ∑ kb ∈ boxPairs, bWeight X z₀ H kb.2 *
    ∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
      α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)
  have hLHS_eq : (∑ m ∈ Finset.Icc M (2 * M), ∑ r ∈ Finset.Icc 1 (X / M),
        if 2 ≤ m * r ∧ m * r ≤ X then
          α m * β r * ((boxPrimeCount X (m * r) : ℝ) - boxRoughSeqPiecewise X z₀ H (m * r))
        else 0) = S_arith := by
    have h1 : ∀ m ∈ Finset.Icc M (2 * M), ∀ r ∈ Finset.Icc 1 (X / M),
        (if 2 ≤ m * r ∧ m * r ≤ X then
          α m * β r * ((boxPrimeCount X (m * r) : ℝ) - boxRoughSeqPiecewise X z₀ H (m * r))
        else 0) =
        ∑ kb ∈ boxPairs,
          if (2 * kb.1) ^ 2 + kb.2 ^ 4 = m * r then
            α m * β r * bWeight X z₀ H kb.2
          else 0 := by
      intro m hm r hr
      by_cases hmr : 2 ≤ m * r ∧ m * r ≤ X
      · rw [if_pos hmr, boxPrimeCount_sub_piecewise_eq_sum_bWeight hX hz_le hH]
        rw [Finset.mul_sum]
        have hprod : ∑ kb ∈ boxPairs,
              (if (2 * kb.1) ^ 2 + kb.2 ^ 4 = m * r then α m * β r * bWeight X z₀ H kb.2 else 0) =
            ∑ b ∈ boxRoughs X z₀, ∑ k ∈ Finset.Icc 1 (boxK X),
              if (2 * k) ^ 2 + b ^ 4 = m * r then α m * β r * bWeight X z₀ H b else 0 := by
          dsimp only [boxPairs]
          rw [Finset.sum_product, Finset.sum_comm]
        rw [hprod]
        apply Finset.sum_congr rfl; intro b _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      · rw [if_neg hmr]
        symm; apply Finset.sum_eq_zero; intro kb hkb
        have hkb' := Finset.mem_product.mp hkb
        have hbnd := box_pair_bounds_and_odd hX hz₀ hkb'.1 hkb'.2
        rw [if_neg]; intro heq; exact hmr ⟨heq ▸ hbnd.1, heq ▸ hbnd.2.1⟩
    rw [Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun r hr => h1 m hm r hr))]
    rw [Finset.sum_comm]
    have hswap2 : (∑ m ∈ Finset.Icc M (2 * M), ∑ kb ∈ boxPairs, ∑ r ∈ Finset.Icc 1 (X / M),
          if (2 * kb.1) ^ 2 + kb.2 ^ 4 = m * r then α m * β r * bWeight X z₀ H kb.2 else 0) =
        S_arith := by
      rw [Finset.sum_comm]
      dsimp only [S_arith]
      apply Finset.sum_congr rfl; intro kb hkb
      have hkb' := Finset.mem_product.mp hkb
      have hbnd := box_pair_bounds_and_odd hX hz₀ hkb'.1 hkb'.2
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro m hm
      have hm_pos : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
      by_cases hdvd : m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4
      · rw [if_pos hdvd]
        set r0 := ((2 * kb.1) ^ 2 + kb.2 ^ 4) / m
        have hr0_mem : r0 ∈ Finset.Icc 1 (X / M) := by
          refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hm_pos, ?_⟩
          have hmM : M ≤ m := (Finset.mem_Icc.mp hm).1
          exact (Nat.div_le_div_right hbnd.2.1).trans (Nat.div_le_div_left hmM (by omega))
        rw [Finset.sum_eq_single r0]
        · rw [if_pos (Nat.mul_div_cancel' hdvd).symm]; ring
        · intro r _ hne
          rw [if_neg]; intro heq
          have : r = r0 := by
            dsimp only [r0]; rw [heq, Nat.mul_div_cancel_left r hm_pos]
          exact hne this
        · intro hnot; exact absurd hr0_mem hnot
      · rw [if_neg hdvd]
        apply Finset.sum_eq_zero; intro r _
        rw [if_neg]; intro heq; exact hdvd ⟨r, heq⟩
    have hinner_swap : ∀ m ∈ Finset.Icc M (2 * M),
        (∑ r ∈ Finset.Icc 1 (X / M), ∑ kb ∈ boxPairs,
          if (2 * kb.1) ^ 2 + kb.2 ^ 4 = m * r then α m * β r * bWeight X z₀ H kb.2 else 0) =
        ∑ kb ∈ boxPairs, ∑ r ∈ Finset.Icc 1 (X / M),
          if (2 * kb.1) ^ 2 + kb.2 ^ 4 = m * r then α m * β r * bWeight X z₀ H kb.2 else 0 :=
      fun _ _ => Finset.sum_comm
    rw [← Finset.sum_comm]
    rw [Finset.sum_congr rfl hinner_swap]
    exact hswap2
  -- Step 2: Rewrite the Gaussian sum over box pairs (k, b) and w in primaryPrimitiveSet M
  set S_gauss : ℝ := ∑ kb ∈ boxPairs, bWeight X z₀ H kb.2 *
    ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
      α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)
  have hRHS_eq : (∑ z ∈ zBox X M, β z.norm.natAbs *
        ∑ w ∈ primaryPrimitiveSet M, α w.norm.natAbs * gaussWeight X z₀ H w z) = S_gauss := by
    have hexp : (∑ z ∈ zBox X M, β z.norm.natAbs *
          ∑ w ∈ primaryPrimitiveSet M, α w.norm.natAbs * gaussWeight X z₀ H w z) =
        ∑ w ∈ primaryPrimitiveSet M, ∑ kb ∈ boxPairs, ∑ z ∈ zBox X M,
          if w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt) then
            α w.norm.natAbs * β z.norm.natAbs * bWeight X z₀ H kb.2
          else 0 := by
      have h1 : ∀ z ∈ zBox X M,
          β z.norm.natAbs * ∑ w ∈ primaryPrimitiveSet M, α w.norm.natAbs * gaussWeight X z₀ H w z =
          ∑ w ∈ primaryPrimitiveSet M, ∑ kb ∈ boxPairs,
            if w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt) then
              α w.norm.natAbs * β z.norm.natAbs * bWeight X z₀ H kb.2
            else 0 := by
        intro z _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w _
        unfold gaussWeight
        dsimp only [boxPairs]
        rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      exact Finset.sum_comm
    rw [hexp, Finset.sum_comm]
    dsimp only [S_gauss]
    apply Finset.sum_congr rfl; intro kb hkb
    have hkb' := Finset.mem_product.mp hkb
    have hbnd := box_pair_bounds_and_odd hX hz₀ hkb'.1 hkb'.2
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro w hw
    have hw' := mem_primaryPrimitiveSet_iff.mp hw
    have hw_ne0 : w ≠ 0 := by
      intro h0; subst h0; simp [Zsqrtd.norm] at hw'; omega
    have hwn_pos : (0 : ℤ) < w.norm := by omega
    by_cases hdvd : w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)
    · rw [if_pos hdvd]
      rcases hdvd with ⟨z0, hz0_eq⟩
      have hnorm_eq : w.norm * z0.norm = ((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℤ) := by
        have h1 : (w * z0).norm = w.norm * z0.norm := Zsqrtd.norm_mul w z0
        rw [← hz0_eq, gnorm_eq] at h1
        dsimp only at h1
        linarith [show ((kb.2 : ℤ) ^ 2) ^ 2 = (kb.2 : ℤ) ^ 4 by ring]
      have hz0_norm_pos : (1 : ℤ) ≤ z0.norm := by
        have hpos : (0 : ℤ) < w.norm * z0.norm := by
          rw [hnorm_eq]; have := hbnd.1; exact_mod_cast (by omega : 0 < (2 * kb.1) ^ 2 + kb.2 ^ 4)
        have : 0 < z0.norm := by nlinarith
        omega
      have hz0_norm_le : z0.norm ≤ (X / M : ℤ) := by
        have hnat_mul : w.norm.natAbs * z0.norm.natAbs = (2 * kb.1) ^ 2 + kb.2 ^ 4 := by
          have h1 : ((w.norm.natAbs * z0.norm.natAbs : ℕ) : ℤ) = ((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℤ) := by
            push_cast
            rw [abs_of_nonneg hwn_pos.le, abs_of_nonneg (by omega : 0 ≤ z0.norm)]
            exact hnorm_eq
          exact_mod_cast h1
        have hwM : M ≤ w.norm.natAbs := by
          have : (M : ℤ) ≤ (w.norm.natAbs : ℤ) := by rw [Int.natAbs_of_nonneg hwn_pos.le]; exact hw'.1
          exact_mod_cast this
        have hle_nat : z0.norm.natAbs ≤ X / M := by
          have h1 : M * z0.norm.natAbs ≤ X := by
            calc M * z0.norm.natAbs ≤ w.norm.natAbs * z0.norm.natAbs := Nat.mul_le_mul_right _ hwM
              _ = (2 * kb.1) ^ 2 + kb.2 ^ 4 := hnat_mul
              _ ≤ X := hbnd.2.1
          exact (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr (by linarith)
        have : (z0.norm.natAbs : ℤ) ≤ (X / M : ℤ) := by exact_mod_cast hle_nat
        rwa [Int.natAbs_of_nonneg (by omega : 0 ≤ z0.norm)] at this
      have hz0_mem : z0 ∈ zBox X M := mem_zBox_iff.mpr ⟨hz0_norm_pos, hz0_norm_le⟩
      have hz0_div : z0.norm.natAbs = ((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs := by
        have hnat_mul : w.norm.natAbs * z0.norm.natAbs = (2 * kb.1) ^ 2 + kb.2 ^ 4 := by
          have h1 : ((w.norm.natAbs * z0.norm.natAbs : ℕ) : ℤ) = ((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℤ) := by
            push_cast
            rw [abs_of_nonneg hwn_pos.le, abs_of_nonneg (by omega : 0 ≤ z0.norm)]
            exact hnorm_eq
          exact_mod_cast h1
        rw [← hnat_mul, Nat.mul_div_cancel_left _ (by omega : 0 < w.norm.natAbs)]
      rw [Finset.sum_eq_single z0]
      · rw [if_pos hz0_eq.symm, hz0_div]; ring
      · intro z _ hne
        rw [if_neg]; intro heq
        have : w * z = w * z0 := heq.trans hz0_eq
        exact hne (mul_left_cancel₀ hw_ne0 this)
      · intro hnot; exact absurd hz0_mem hnot
    · rw [if_neg hdvd]
      apply Finset.sum_eq_zero; intro z _
      rw [if_neg]; intro heq; exact hdvd ⟨z, heq.symm⟩
  -- Step 3: On coprime pairs (k, b), the m-sum and w-sum are IDENTICAL by gaussian_factorization_of_a2_plus_b4!
  rw [hLHS_eq, hRHS_eq]
  dsimp only [S_arith, S_gauss]
  rw [← Finset.sum_sub_distrib]
  have hcop_cancel : ∀ kb ∈ boxPairs, Nat.Coprime (2 * kb.1) kb.2 →
      bWeight X z₀ H kb.2 *
        (∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
          α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)) -
      bWeight X z₀ H kb.2 *
        (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
          α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)) = 0 := by
    intro kb hkb hcop
    have hkb' := Finset.mem_product.mp hkb
    have hbnd := box_pair_bounds_and_odd hX hz₀ hkb'.1 hkb'.2
    have heq_sum : (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
          α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)) =
        ∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
          α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m) := by
      apply Finset.sum_bij (fun w _ => w.norm.natAbs)
      · intro w hw
        have hw' := Finset.mem_filter.mp hw
        have hpp := mem_primaryPrimitiveSet_iff.mp hw'.1
        have hwn_nn : 0 ≤ w.norm := by omega
        have hm_icc : w.norm.natAbs ∈ Finset.Icc M (2 * M) := by
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · have : (M : ℤ) ≤ (w.norm.natAbs : ℤ) := by rw [Int.natAbs_of_nonneg hwn_nn]; exact hpp.1
            exact_mod_cast this
          · have : (w.norm.natAbs : ℤ) ≤ (2 * M : ℤ) := by rw [Int.natAbs_of_nonneg hwn_nn]; exact hpp.2.1
            exact_mod_cast this
        have hdvd : w.norm.natAbs ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 := by
          rcases hw'.2 with ⟨z, hz⟩
          refine ⟨z.norm.natAbs, ?_⟩
          have h1 : (w * z).norm = w.norm * z.norm := Zsqrtd.norm_mul w z
          rw [← hz, gnorm_eq] at h1
          dsimp only at h1
          have h2 : ((2 * kb.1 : ℤ) ^ 2 + ((kb.2 : ℤ) ^ 2) ^ 2) = (((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℕ) : ℤ) := by
            push_cast; ring
          rw [h2] at h1
          have hzn_nn : 0 ≤ z.norm := by
            have : 0 ≤ w.norm * z.norm := by rw [← h1]; exact_mod_cast Nat.zero_le _
            nlinarith
          have h3 : ((w.norm.natAbs * z.norm.natAbs : ℕ) : ℤ) = (((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℕ) : ℤ) := by
            push_cast; rw [abs_of_nonneg hwn_nn, abs_of_nonneg hzn_nn]; exact h1.symm
          exact_mod_cast h3.symm
        exact Finset.mem_filter.mpr ⟨hm_icc, hdvd⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have hw1' := Finset.mem_filter.mp hw₁
        have hw2' := Finset.mem_filter.mp hw₂
        have hpp1 := mem_primaryPrimitiveSet_iff.mp hw1'.1
        have hpp2 := mem_primaryPrimitiveSet_iff.mp hw2'.1
        have hwn1_nn : 0 ≤ w₁.norm := by omega
        have hwn2_nn : 0 ≤ w₂.norm := by omega
        have hdvd : w₁.norm.natAbs ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 := by
          rcases hw1'.2 with ⟨z, hz⟩
          have h1 : (w₁ * z).norm = w₁.norm * z.norm := Zsqrtd.norm_mul w₁ z
          rw [← hz, gnorm_eq] at h1; dsimp only at h1
          have h2 : ((2 * kb.1 : ℤ) ^ 2 + ((kb.2 : ℤ) ^ 2) ^ 2) = (((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℕ) : ℤ) := by
            push_cast; ring
          rw [h2] at h1
          have hzn_nn : 0 ≤ z.norm := by
            have : 0 ≤ w₁.norm * z.norm := by rw [← h1]; exact_mod_cast Nat.zero_le _
            nlinarith
          refine ⟨z.norm.natAbs, ?_⟩
          have h3 : ((w₁.norm.natAbs * z.norm.natAbs : ℕ) : ℤ) = (((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℕ) : ℤ) := by
            push_cast; rw [abs_of_nonneg hwn1_nn, abs_of_nonneg hzn_nn]; exact h1.symm
          exact_mod_cast h3.symm
        obtain ⟨w0, _, huniq⟩ := gaussian_factorization_of_a2_plus_b4 (a := 2 * kb.1) (b := kb.2)
          (d := w₁.norm.natAbs) (even_two_mul kb.1) hbnd.2.2 hcop hdvd
        have h1eq : w₁ = w0 := huniq w₁ ⟨hpp1.2.2.1, hw1'.2, (Int.natAbs_of_nonneg hwn1_nn).symm⟩
        have h2eq : w₂ = w0 := huniq w₂ ⟨hpp2.2.2.1, hw2'.2, by rw [← Int.natAbs_of_nonneg hwn2_nn, heq]⟩
        exact h1eq.trans h2eq.symm
      · intro m hm
        have hm' := Finset.mem_filter.mp hm
        have hm_icc := Finset.mem_Icc.mp hm'.1
        obtain ⟨w, ⟨hw_prim, hw_dvd, hw_norm⟩, _⟩ :=
          gaussian_factorization_of_a2_plus_b4 (a := 2 * kb.1) (b := kb.2) (d := m)
            (even_two_mul kb.1) hbnd.2.2 hcop hm'.2
        have hα_prim : IsPrimitive (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt) := by
          unfold IsPrimitive
          have hcop2 : Nat.Coprime (2 * kb.1) (kb.2 ^ 2) := hcop.pow_right 2
          rw [Int.gcd]
          have h1' : (2 * (kb.1 : ℤ)).natAbs = 2 * kb.1 := by exact_mod_cast Int.natAbs_natCast (2 * kb.1)
          have h2' : ((kb.2 : ℤ) ^ 2).natAbs = kb.2 ^ 2 := by exact_mod_cast Int.natAbs_natCast (kb.2 ^ 2)
          rw [h1', h2']; exact hcop2
        have hw_pp : w ∈ primaryPrimitiveSet M :=
          mem_primaryPrimitiveSet_iff.mpr
            ⟨by rw [hw_norm]; exact_mod_cast hm_icc.1,
             by rw [hw_norm]; exact_mod_cast hm_icc.2,
             hw_prim, isPrimitive_of_dvd hw_dvd hα_prim⟩
        exact ⟨w, Finset.mem_filter.mpr ⟨hw_pp, hw_dvd⟩, by rw [hw_norm]; exact Int.natAbs_natCast m⟩
      · intro _ _; rfl
    rw [heq_sum]; ring
  -- Step 4: Bound the remaining non-coprime pairs by B^2 * (C_div + C_gauss) * card(non-coprime pairs)
  have hfilt : (∑ kb ∈ boxPairs,
        (bWeight X z₀ H kb.2 *
          (∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
            α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)) -
        bWeight X z₀ H kb.2 *
          (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
            α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)))) =
      ∑ kb ∈ boxPairs.filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
        (bWeight X z₀ H kb.2 *
          (∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
            α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)) -
        bWeight X z₀ H kb.2 *
          (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
            α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs))) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro kb hkb
    by_cases hc : Nat.Coprime (2 * kb.1) kb.2
    · rw [if_neg (not_not.mpr hc)]; exact hcop_cancel kb hkb hc
    · rw [if_pos hc]
  rw [hfilt]
  have hterm : ∀ kb ∈ boxPairs.filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
      |bWeight X z₀ H kb.2 *
          (∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
            α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)) -
        bWeight X z₀ H kb.2 *
          (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
            α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs))| ≤
      B ^ 2 * ((C_div : ℝ) + (C_gauss : ℝ)) := by
    intro kb hkb
    have hkb' := Finset.mem_product.mp (Finset.mem_filter.mp hkb).1
    have hbnd := box_pair_bounds_and_odd hX hz₀ hkb'.1 hkb'.2
    have hn_mem : (2 * kb.1) ^ 2 + kb.2 ^ 4 ∈ Finset.Icc 2 X := Finset.mem_Icc.mpr ⟨hbnd.1, hbnd.2.1⟩
    have hbw : |bWeight X z₀ H kb.2| ≤ 1 := abs_bWeight_le_one hX hz_le hH hkb'.2
    have h1 : |∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
          α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)| ≤ B ^ 2 * (C_div : ℝ) := by
      have hrew : (∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
            α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)) =
          ∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
            α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m) := by
        symm
        apply Finset.sum_subset
        · intro m hm; simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.2⟩
        · intro m hm hnot
          simp only [Finset.mem_filter] at hm hnot
          have h0 : α m = 0 := by by_contra hne; exact hnot ⟨hm.1, hne, hm.2⟩
          rw [h0, zero_mul]
      rw [hrew]
      calc |∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
              α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)|
          ≤ ∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
              |α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ (Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
              B ^ 2 := by
            apply Finset.sum_le_sum; intro m _
            calc |α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)| = |α m| * |β _| := abs_mul _ _
              _ ≤ B * B := mul_le_mul (hα m) (hβ _) (abs_nonneg _) hB
              _ = B ^ 2 := (sq B).symm
        _ = (((Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4)).card : ℝ) * B ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_div : ℝ) * B ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hC_div _ hn_mem) (sq_nonneg B)
        _ = B ^ 2 * (C_div : ℝ) := by ring
    have h2 : |∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
          α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)| ≤ B ^ 2 * (C_gauss : ℝ) := by
      have hsub : (primaryPrimitiveSet M).filter
          (fun w => α w.norm.natAbs ≠ 0 ∧ w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)) ⊆
          (primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4) := by
        intro w hw
        simp only [Finset.mem_filter] at hw ⊢
        refine ⟨hw.1, hw.2.1, ?_⟩
        have hpp := mem_primaryPrimitiveSet_iff.mp hw.1
        have hwn_nn : 0 ≤ w.norm := by omega
        rcases hw.2.2 with ⟨z, hz⟩
        have h1' : (w * z).norm = w.norm * z.norm := Zsqrtd.norm_mul w z
        rw [← hz, gnorm_eq] at h1'; dsimp only at h1'
        have h2' : ((2 * kb.1 : ℤ) ^ 2 + ((kb.2 : ℤ) ^ 2) ^ 2) = (((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℕ) : ℤ) := by
          push_cast; ring
        rw [h2'] at h1'
        have hzn_nn : 0 ≤ z.norm := by
          have : 0 ≤ w.norm * z.norm := by rw [← h1']; exact_mod_cast Nat.zero_le _
          nlinarith
        refine ⟨z.norm.natAbs, ?_⟩
        have h3' : ((w.norm.natAbs * z.norm.natAbs : ℕ) : ℤ) = (((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℕ) : ℤ) := by
          push_cast; rw [abs_of_nonneg hwn_nn, abs_of_nonneg hzn_nn]; exact h1'.symm
        exact_mod_cast h3'.symm
      have hrew : (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
            α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)) =
          ∑ w ∈ (primaryPrimitiveSet M).filter
              (fun w => α w.norm.natAbs ≠ 0 ∧ w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
            α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs) := by
        symm
        apply Finset.sum_subset
        · intro w hw; simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.2⟩
        · intro w hw hnot
          simp only [Finset.mem_filter] at hw hnot
          have h0 : α w.norm.natAbs = 0 := by by_contra hne; exact hnot ⟨hw.1, hne, hw.2⟩
          rw [h0, zero_mul]
      rw [hrew]
      calc |∑ w ∈ (primaryPrimitiveSet M).filter
              (fun w => α w.norm.natAbs ≠ 0 ∧ w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
              α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)|
          ≤ ∑ w ∈ (primaryPrimitiveSet M).filter
              (fun w => α w.norm.natAbs ≠ 0 ∧ w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
              |α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w ∈ (primaryPrimitiveSet M).filter
              (fun w => α w.norm.natAbs ≠ 0 ∧ w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
              B ^ 2 := by
            apply Finset.sum_le_sum; intro w _
            calc |α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)| = |α w.norm.natAbs| * |β _| := abs_mul _ _
              _ ≤ B * B := mul_le_mul (hα _) (hβ _) (abs_nonneg _) hB
              _ = B ^ 2 := (sq B).symm
        _ = (((primaryPrimitiveSet M).filter
              (fun w => α w.norm.natAbs ≠ 0 ∧ w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt))).card : ℝ) * B ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_gauss : ℝ) * B ^ 2 :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast ((Finset.card_le_card hsub).trans (hC_gauss _ hn_mem))) (sq_nonneg B)
        _ = B ^ 2 * (C_gauss : ℝ) := by ring
    calc |bWeight X z₀ H kb.2 * _ - bWeight X z₀ H kb.2 * _|
        ≤ |bWeight X z₀ H kb.2 * _| + |bWeight X z₀ H kb.2 * _| := abs_sub _ _
      _ = |bWeight X z₀ H kb.2| * |_| + |bWeight X z₀ H kb.2| * |_| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * (B ^ 2 * (C_div : ℝ)) + 1 * (B ^ 2 * (C_gauss : ℝ)) := add_le_add
            (mul_le_mul hbw h1 (abs_nonneg _) zero_le_one)
            (mul_le_mul hbw h2 (abs_nonneg _) zero_le_one)
      _ = B ^ 2 * ((C_div : ℝ) + (C_gauss : ℝ)) := by ring
  calc |∑ kb ∈ boxPairs.filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2), _|
      ≤ ∑ kb ∈ boxPairs.filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2), |_| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _kb ∈ boxPairs.filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
          (B ^ 2 * ((C_div : ℝ) + (C_gauss : ℝ))) := Finset.sum_le_sum hterm
    _ = ((boxPairs.filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2)).card : ℝ) *
          (B ^ 2 * ((C_div : ℝ) + (C_gauss : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (boxK X : ℝ) * (boxP2 X : ℝ) / (z₀ : ℝ)) * (B ^ 2 * ((C_div : ℝ) + (C_gauss : ℝ))) :=
        mul_le_mul_of_nonneg_right (sum_noncoprime_box_pairs_le hX hz₀) (by positivity)
    _ = B ^ 2 * ((C_div : ℝ) + (C_gauss : ℝ)) * (2 * (boxK X : ℝ) * (boxP2 X : ℝ) / (z₀ : ℝ)) := by ring

end GaussianBoxAndStripping

section CauchySchwarzAndOffDiagonal

/-- Two primary primitive Gaussian integers with `detIm w1 w2 = 0` must be equal. -/
lemma eq_of_detIm_eq_zero {w₁ w₂ : GaussianInt}
    (hp1 : IsPrimary w₁) (hpr1 : IsPrimitive w₁)
    (hp2 : IsPrimary w₂) (hpr2 : IsPrimitive w₂)
    (hdet : detIm w₁ w₂ = 0) : w₁ = w₂ := by
  -- detIm w1 w2 = w1.im * w2.re - w1.re * w2.im = 0
  unfold detIm at hdet
  have h1 : w₁.re * w₂.im = w₁.im * w₂.re := by linarith
  have hcop1 : Int.gcd w₁.re w₁.im = 1 := hpr1
  have hcop2 : Int.gcd w₂.re w₂.im = 1 := hpr2
  -- w1.re | w1.im * w2.re and gcd(w1.re, w1.im) = 1 => w1.re | w2.re
  have hdvd12 : w₁.re ∣ w₂.re :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hcop1).dvd_of_dvd_mul_left ⟨w₂.im, h1.symm⟩
  have hdvd21 : w₂.re ∣ w₁.re :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hcop2).dvd_of_dvd_mul_left ⟨w₁.im, by rw [mul_comm w₂.re, mul_comm w₂.im]; exact h1⟩
  have hre_ne0 : w₁.re ≠ 0 := by
    rcases hp1 with ⟨h, _⟩; intro h0; rw [h0] at h; omega
  have hre_abs : w₁.re = w₂.re ∨ w₁.re = -w₂.re := by
    rcases hdvd12 with ⟨c, hc⟩
    rcases hdvd21 with ⟨d, hd⟩
    have hcd : c * d = 1 := by
      apply mul_left_cancel₀ hre_ne0
      calc w₁.re * (c * d) = (w₁.re * c) * d := by ring
        _ = w₂.re * d := by rw [← hc]
        _ = w₁.re := hd.symm
        _ = w₁.re * 1 := (mul_one _).symm
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; linarith
    · right; linarith
  rcases hre_abs with hre_eq | hre_neg
  · have him_eq : w₁.im = w₂.im := by
      have : w₁.re * (w₂.im - w₁.im) = 0 := by
        calc w₁.re * (w₂.im - w₁.im) = w₁.re * w₂.im - w₁.re * w₁.im := by ring
          _ = w₁.im * w₂.re - w₁.re * w₁.im := by rw [h1]
          _ = 0 := by rw [← hre_eq]; ring
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hre_ne0
      · omega
    exact Zsqrtd.ext hre_eq him_eq
  · have him_neg : w₁.im = -w₂.im := by
      have : w₁.re * (w₂.im + w₁.im) = 0 := by
        calc w₁.re * (w₂.im + w₁.im) = w₁.re * w₂.im + w₁.re * w₁.im := by ring
          _ = w₁.im * w₂.re + w₁.re * w₁.im := by rw [h1]
          _ = 0 := by rw [hre_neg]; ring
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hre_ne0
      · omega
    -- Contradicts IsPrimary: w1.re + w1.im ≡ 1 (mod 4) and w2.re + w2.im ≡ 1 (mod 4)
    have hp1' := hp1.2
    have hp2' := hp2.2
    rw [hre_neg, him_neg] at hp1'
    omega

lemma abs_gaussWeight_le_one {X z₀ H : ℕ} {w z : GaussianInt}
    (hX : 100000 ≤ X) (hz : z₀ ≤ boxP1 X) (hH : 1 ≤ H) :
    |gaussWeight X z₀ H w z| ≤ 1 := by
  unfold gaussWeight
  by_cases hex : ∃ k ∈ Finset.Icc 1 (boxK X), ∃ b ∈ boxRoughs X z₀,
      w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt)
  · rcases hex with ⟨k0, hk0, b0, hb0, heq0⟩
    rw [Finset.sum_eq_single k0]
    · rw [Finset.sum_eq_single b0]
      · rw [if_pos heq0]; exact abs_bWeight_le_one hX hz hH hb0
      · intro b _ hne
        rw [if_neg]; intro heq
        have him : (b : ℤ) ^ 2 = (b0 : ℤ) ^ 2 := by
          have := congrArg Zsqrtd.im (heq.symm.trans heq0); simpa using this
        have : b = b0 := by nlinarith
        exact hne this
      · intro hnot; exact absurd hb0 hnot
    · intro k _ hne
      apply Finset.sum_eq_zero; intro b _
      rw [if_neg]; intro heq
      have hre : (2 * k : ℤ) = (2 * k0 : ℤ) := by
        have := congrArg Zsqrtd.re (heq.symm.trans heq0); simpa using this
      have : k = k0 := by omega
      exact hne this
    · intro hnot; exact absurd hk0 hnot
  · push_neg at hex
    have h0 : (∑ k ∈ Finset.Icc 1 (boxK X), ∑ b ∈ boxRoughs X z₀,
          if w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then bWeight X z₀ H b else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      apply Finset.sum_eq_zero; intro b hb
      rw [if_neg (hex k hk b hb)]
    rw [h0, abs_zero]; exact zero_le_one

lemma gaussWeight_sq_le_ind {X z₀ H : ℕ} {w z : GaussianInt}
    (hX : 100000 ≤ X) (hz : z₀ ≤ boxP1 X) (hH : 1 ≤ H) :
    (gaussWeight X z₀ H w z) ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 (boxK X), ∑ b ∈ boxRoughs X z₀,
        if w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 := by
  by_cases hex : ∃ k ∈ Finset.Icc 1 (boxK X), ∃ b ∈ boxRoughs X z₀,
      w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt)
  · rcases hex with ⟨k0, hk0, b0, hb0, heq0⟩
    have hle1 : (gaussWeight X z₀ H w z) ^ 2 ≤ 1 := by
      have h := abs_gaussWeight_le_one (w := w) (z := z) hX hz hH
      nlinarith [sq_abs (gaussWeight X z₀ H w z), abs_nonneg (gaussWeight X z₀ H w z)]
    have hrhs : (1 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (boxK X), ∑ b ∈ boxRoughs X z₀,
        if w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 := by
      have hnn : ∀ k b : ℕ, (0 : ℝ) ≤
          if w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 :=
        fun _ _ => by split_ifs <;> norm_num
      have hinner : (1 : ℝ) ≤ ∑ b ∈ boxRoughs X z₀,
          if w * z = (⟨(2 * k0 : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 := by
        have h1 : (if w * z = (⟨(2 * k0 : ℤ), (b0 ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0) ≤
            ∑ b ∈ boxRoughs X z₀,
              if w * z = (⟨(2 * k0 : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 :=
          Finset.single_le_sum
            (f := fun (b : ℕ) => if w * z = (⟨(2 * k0 : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0)
            (fun (b : ℕ) _ => hnn k0 b) hb0
        rwa [if_pos heq0] at h1
      have houter : (∑ b ∈ boxRoughs X z₀,
            if w * z = (⟨(2 * k0 : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0) ≤
          ∑ k ∈ Finset.Icc 1 (boxK X), ∑ b ∈ boxRoughs X z₀,
            if w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 :=
        Finset.single_le_sum
          (f := fun (k : ℕ) => ∑ b ∈ boxRoughs X z₀,
            if w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0)
          (fun (k : ℕ) _ => Finset.sum_nonneg (fun (b : ℕ) _ => hnn k b)) hk0
      exact hinner.trans houter
    exact hle1.trans hrhs
  · push_neg at hex
    have h0 : gaussWeight X z₀ H w z = 0 := by
      unfold gaussWeight
      apply Finset.sum_eq_zero; intro k hk
      apply Finset.sum_eq_zero; intro b hb
      rw [if_neg (hex k hk b hb)]
    rw [h0, zero_pow (by norm_num)]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))

/-- Cauchy-Schwarz in `z in zBox X M`, separating the diagonal `w1 = w2` (bounded via `C_gauss`)
    and the off-diagonal `detIm w1 w2 != 0`. -/
theorem gauss_bilinear_sq_le_diag_add_offdiag {X z₀ H M C_gauss : ℕ} {B : ℝ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hz_le : z₀ ≤ boxP1 X) (hH : 1 ≤ H) (hM : 1 ≤ M)
    (hB : 0 ≤ B) (α β : ℕ → ℝ)
    (hα : ∀ m, |α m| ≤ B) (hβ : ∀ r, |β r| ≤ B)
    (hC_gauss : ∀ n ∈ Finset.Icc 2 X,
      ((primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤ C_gauss) :
    (∑ z ∈ zBox X M, β z.norm.natAbs *
      ∑ w ∈ primaryPrimitiveSet M, α w.norm.natAbs * gaussWeight X z₀ H w z) ^ 2 ≤
      B ^ 4 * ((zBox X M).card : ℝ) *
        ((C_gauss : ℝ) * (boxK X : ℝ) * (boxP2 X : ℝ) +
          ∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            |∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z|) := by
  set S : GaussianInt → ℝ := fun z =>
    ∑ w ∈ primaryPrimitiveSet M, α w.norm.natAbs * gaussWeight X z₀ H w z
  have hCS : (∑ z ∈ zBox X M, β z.norm.natAbs * S z) ^ 2 ≤
      B ^ 2 * ((zBox X M).card : ℝ) * (∑ z ∈ zBox X M, (S z) ^ 2) := by
    have h1 : |∑ z ∈ zBox X M, β z.norm.natAbs * S z| ≤ B * ∑ z ∈ zBox X M, |S z| := by
      calc |∑ z ∈ zBox X M, β z.norm.natAbs * S z|
          ≤ ∑ z ∈ zBox X M, |β z.norm.natAbs * S z| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ z ∈ zBox X M, B * |S z| := by
            apply Finset.sum_le_sum; intro z _
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hβ _) (abs_nonneg _)
        _ = B * ∑ z ∈ zBox X M, |S z| := by rw [Finset.mul_sum]
    have hsq1 : (∑ z ∈ zBox X M, β z.norm.natAbs * S z) ^ 2 ≤ (B * ∑ z ∈ zBox X M, |S z|) ^ 2 := by
      rw [← sq_abs (∑ z ∈ zBox X M, β z.norm.natAbs * S z)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hcs2 : (∑ z ∈ zBox X M, |S z|) ^ 2 ≤ ((zBox X M).card : ℝ) * ∑ z ∈ zBox X M, (S z) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (zBox X M) (fun _ => (1 : ℝ)) (fun z => |S z|)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
      exact h
    calc (∑ z ∈ zBox X M, β z.norm.natAbs * S z) ^ 2
        ≤ B ^ 2 * (∑ z ∈ zBox X M, |S z|) ^ 2 := by rw [mul_pow] at hsq1; exact hsq1
      _ ≤ B ^ 2 * (((zBox X M).card : ℝ) * ∑ z ∈ zBox X M, (S z) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg B)
      _ = B ^ 2 * ((zBox X M).card : ℝ) * ∑ z ∈ zBox X M, (S z) ^ 2 := by ring
  refine hCS.trans ?_
  have hgoal_eq : B ^ 4 * ((zBox X M).card : ℝ) *
        ((C_gauss : ℝ) * (boxK X : ℝ) * (boxP2 X : ℝ) +
          ∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            |∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z|) =
      B ^ 2 * ((zBox X M).card : ℝ) *
        (B ^ 2 * ((C_gauss : ℝ) * (boxK X : ℝ) * (boxP2 X : ℝ) +
          ∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            |∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z|)) := by ring
  rw [hgoal_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- Expand ∑_z (S z)^2 = ∑_{w1, w2} α(N(w1)) α(N(w2)) ∑_z G(w1, z) G(w2, z)
  have hexp : ∑ z ∈ zBox X M, (S z) ^ 2 =
      ∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ primaryPrimitiveSet M,
        α w₁.norm.natAbs * α w₂.norm.natAbs *
          ∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z := by
    have h1 : ∀ z ∈ zBox X M, (S z) ^ 2 =
        ∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ primaryPrimitiveSet M,
          α w₁.norm.natAbs * α w₂.norm.natAbs * (gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z) := by
      intro z _
      dsimp only [S]
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro w₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w₂ _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w₂ _
    rw [Finset.mul_sum]
  rw [hexp]
  -- Split inner w2 sum into detIm = 0 (which is w2 = w1) and detIm != 0
  have hsplit : (∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ primaryPrimitiveSet M,
        α w₁.norm.natAbs * α w₂.norm.natAbs *
          ∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z) =
      (∑ w₁ ∈ primaryPrimitiveSet M,
        (α w₁.norm.natAbs) ^ 2 * ∑ z ∈ zBox X M, (gaussWeight X z₀ H w₁ z) ^ 2) +
      (∑ w₁ ∈ primaryPrimitiveSet M,
        ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          α w₁.norm.natAbs * α w₂.norm.natAbs *
            ∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro w₁ hw₁
    have hpp1 := mem_primaryPrimitiveSet_iff.mp hw₁
    have hpart : (∑ w₂ ∈ primaryPrimitiveSet M,
          α w₁.norm.natAbs * α w₂.norm.natAbs *
            ∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z) =
        (∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ = 0),
          α w₁.norm.natAbs * α w₂.norm.natAbs *
            ∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z) +
        (∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          α w₁.norm.natAbs * α w₂.norm.natAbs *
            ∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z) :=
      (Finset.sum_filter_add_sum_filter_not _ (fun w₂ => detIm w₁ w₂ = 0) _).symm
    rw [hpart]
    congr 1
    have hsing : (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ = 0) = {w₁} := by
      ext w₂
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hw₂, hdet⟩
        have hpp2 := mem_primaryPrimitiveSet_iff.mp hw₂
        exact (eq_of_detIm_eq_zero hpp1.2.2.1 hpp1.2.2.2 hpp2.2.2.1 hpp2.2.2.2 hdet).symm
      · rintro rfl
        exact ⟨hw₁, by unfold detIm; ring⟩
    rw [hsing, Finset.sum_singleton]
    have hsq : ∀ z : GaussianInt, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₁ z =
        (gaussWeight X z₀ H w₁ z) ^ 2 := fun z => (sq _).symm
    simp_rw [hsq, ← sq]
  rw [hsplit, mul_add]
  apply add_le_add
  · -- Diagonal bound
    have hdiag_le : (∑ w₁ ∈ primaryPrimitiveSet M,
          (α w₁.norm.natAbs) ^ 2 * ∑ z ∈ zBox X M, (gaussWeight X z₀ H w₁ z) ^ 2) ≤
        B ^ 2 * ∑ w₁ ∈ (primaryPrimitiveSet M).filter (fun w₁ => α w₁.norm.natAbs ≠ 0),
          ∑ z ∈ zBox X M, ∑ k ∈ Finset.Icc 1 (boxK X), ∑ b ∈ boxRoughs X z₀,
            if w₁ * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      have hrew : (∑ w₁ ∈ primaryPrimitiveSet M,
            (α w₁.norm.natAbs) ^ 2 * ∑ z ∈ zBox X M, (gaussWeight X z₀ H w₁ z) ^ 2) =
          ∑ w₁ ∈ (primaryPrimitiveSet M).filter (fun w₁ => α w₁.norm.natAbs ≠ 0),
            (α w₁.norm.natAbs) ^ 2 * ∑ z ∈ zBox X M, (gaussWeight X z₀ H w₁ z) ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro w₁ hw₁ hnot
        have h0 : α w₁.norm.natAbs = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hw₁, hne⟩)
        rw [h0]; norm_num
      rw [hrew]
      apply Finset.sum_le_sum; intro w₁ _
      have ha2 : (α w₁.norm.natAbs) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs (α w₁.norm.natAbs)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hα _) 2
      have hg2 : ∑ z ∈ zBox X M, (gaussWeight X z₀ H w₁ z) ^ 2 ≤
          ∑ z ∈ zBox X M, ∑ k ∈ Finset.Icc 1 (boxK X), ∑ b ∈ boxRoughs X z₀,
            if w₁ * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 :=
        Finset.sum_le_sum (fun z _ => gaussWeight_sq_le_ind hX hz_le hH)
      exact mul_le_mul ha2 hg2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg B)
    refine hdiag_le.trans ?_
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg B)
    -- Swap sums so (k, b) is outside and (w1, z) is inside
    have hswap : (∑ w₁ ∈ (primaryPrimitiveSet M).filter (fun w₁ => α w₁.norm.natAbs ≠ 0),
          ∑ z ∈ zBox X M, ∑ k ∈ Finset.Icc 1 (boxK X), ∑ b ∈ boxRoughs X z₀,
            if w₁ * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0) =
        ∑ k ∈ Finset.Icc 1 (boxK X), ∑ b ∈ boxRoughs X z₀,
          ∑ w₁ ∈ (primaryPrimitiveSet M).filter (fun w₁ => α w₁.norm.natAbs ≠ 0),
            ∑ z ∈ zBox X M,
              if w₁ * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 := by
      have h1 : ∀ w₁, (∑ z ∈ zBox X M, ∑ k ∈ Finset.Icc 1 (boxK X), ∑ b ∈ boxRoughs X z₀,
            if w₁ * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.Icc 1 (boxK X), ∑ b ∈ boxRoughs X z₀, ∑ z ∈ zBox X M,
            if w₁ * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 := by
        intro w₁
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _; exact Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      exact Finset.sum_comm
    rw [hswap]
    have hkb_le : ∀ k ∈ Finset.Icc 1 (boxK X), ∀ b ∈ boxRoughs X z₀,
        (∑ w₁ ∈ (primaryPrimitiveSet M).filter (fun w₁ => α w₁.norm.natAbs ≠ 0),
          ∑ z ∈ zBox X M,
            if w₁ * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0) ≤
        (C_gauss : ℝ) := by
      intro k hk b hb
      have hbnd := box_pair_bounds_and_odd hX hz₀ hk hb
      have hper_w : ∀ w₁ ∈ (primaryPrimitiveSet M).filter (fun w₁ => α w₁.norm.natAbs ≠ 0),
          (∑ z ∈ zBox X M,
            if w₁ * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0) ≤
          if w₁.norm.natAbs ∣ (2 * k) ^ 2 + b ^ 4 then (1 : ℝ) else 0 := by
        intro w₁ hw₁
        have hpp1 := mem_primaryPrimitiveSet_iff.mp (Finset.mem_filter.mp hw₁).1
        have hw1_ne0 : w₁ ≠ 0 := by intro h0; subst h0; simp [Zsqrtd.norm] at hpp1; omega
        by_cases hex : ∃ z ∈ zBox X M, w₁ * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt)
        · rcases hex with ⟨z0, hz0, heq0⟩
          have hdvd : w₁.norm.natAbs ∣ (2 * k) ^ 2 + b ^ 4 := by
            have h1' : (w₁ * z0).norm = w₁.norm * z0.norm := Zsqrtd.norm_mul w₁ z0
            rw [heq0, gnorm_eq] at h1'; dsimp only at h1'
            have h2' : ((2 * k : ℤ) ^ 2 + ((b : ℤ) ^ 2) ^ 2) = (((2 * k) ^ 2 + b ^ 4 : ℕ) : ℤ) := by
              push_cast; ring
            rw [h2'] at h1'
            have hwn_nn : 0 ≤ w₁.norm := by omega
            have hzn_nn : 0 ≤ z0.norm := by have := (mem_zBox_iff.mp hz0).1; omega
            refine ⟨z0.norm.natAbs, ?_⟩
            have h3' : ((w₁.norm.natAbs * z0.norm.natAbs : ℕ) : ℤ) = (((2 * k) ^ 2 + b ^ 4 : ℕ) : ℤ) := by
              push_cast; rw [abs_of_nonneg hwn_nn, abs_of_nonneg hzn_nn]; exact h1'.symm
            exact_mod_cast h3'.symm
          rw [if_pos hdvd, Finset.sum_eq_single z0]
          · rw [if_pos heq0]
          · intro z _ hne
            rw [if_neg]; intro heq
            exact hne (mul_left_cancel₀ hw1_ne0 (heq.trans heq0.symm))
          · intro hnot; exact absurd hz0 hnot
        · push_neg at hex
          have h0 : (∑ z ∈ zBox X M,
                if w₁ * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro z hz; rw [if_neg (hex z hz)]
          rw [h0]; split_ifs <;> norm_num
      calc (∑ w₁ ∈ (primaryPrimitiveSet M).filter (fun w₁ => α w₁.norm.natAbs ≠ 0),
              ∑ z ∈ zBox X M,
                if w₁ * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0)
          ≤ (∑ w₁ ∈ (primaryPrimitiveSet M).filter (fun w₁ => α w₁.norm.natAbs ≠ 0),
              if w₁.norm.natAbs ∣ (2 * k) ^ 2 + b ^ 4 then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hper_w
        _ = (((primaryPrimitiveSet M).filter
              (fun w₁ => α w₁.norm.natAbs ≠ 0 ∧ w₁.norm.natAbs ∣ (2 * k) ^ 2 + b ^ 4)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext w₁; simp only [Finset.mem_filter]; tauto
        _ ≤ (C_gauss : ℝ) := by exact_mod_cast hC_gauss _ (Finset.mem_Icc.mpr ⟨hbnd.1, hbnd.2.1⟩)
    have hbr_le : ((boxRoughs X z₀).card : ℝ) ≤ (boxP2 X : ℝ) := by
      have hsub : boxRoughs X z₀ ⊆ Finset.Icc 1 (boxP2 X) := by
        intro b hb
        have hbi := Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hb).1
        have hP1 := (box_params_ge hX).1
        exact Finset.mem_Icc.mpr ⟨by omega, hbi.2⟩
      have hnat : (boxRoughs X z₀).card ≤ boxP2 X := by
        calc (boxRoughs X z₀).card ≤ (Finset.Icc 1 (boxP2 X)).card := Finset.card_le_card hsub
          _ = boxP2 X := by simp [Nat.card_Icc]
      exact_mod_cast hnat
    calc (∑ k ∈ Finset.Icc 1 (boxK X), ∑ b ∈ boxRoughs X z₀,
            ∑ w₁ ∈ (primaryPrimitiveSet M).filter (fun w₁ => α w₁.norm.natAbs ≠ 0),
              ∑ z ∈ zBox X M,
                if w₁ * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0)
        ≤ (∑ _k ∈ Finset.Icc 1 (boxK X), ∑ _b ∈ boxRoughs X z₀, (C_gauss : ℝ)) :=
          Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (fun b hb => hkb_le k hk b hb))
      _ = (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ) * (C_gauss : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
          have : boxK X + 1 - 1 = boxK X := by omega
          rw [this]; ring
      _ ≤ (boxK X : ℝ) * (boxP2 X : ℝ) * (C_gauss : ℝ) := by
          have : (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ) ≤ (boxK X : ℝ) * (boxP2 X : ℝ) :=
            mul_le_mul_of_nonneg_left hbr_le (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
      _ = (C_gauss : ℝ) * (boxK X : ℝ) * (boxP2 X : ℝ) := by ring
  · -- Off-diagonal bound
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro w₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro w₂ _
    have hle : α w₁.norm.natAbs * α w₂.norm.natAbs *
          (∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z) ≤
        |α w₁.norm.natAbs * α w₂.norm.natAbs *
          (∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z)| := le_abs_self _
    refine hle.trans ?_
    rw [abs_mul, abs_mul]
    have ha : |α w₁.norm.natAbs| * |α w₂.norm.natAbs| ≤ B ^ 2 := by
      rw [sq]; exact mul_le_mul (hα _) (hα _) (abs_nonneg _) hB
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

/-- Even-refined congruence parameter `lam2 < 2 * q` for a primary primitive pair `(w1, w2)`
    with `|detIm w1 w2| = q >= 1`: ensures `(2*q) | (w2.re - lam2 * w1.re)` and `q | (w2.im - lam2 * w1.im)`. -/
def gaussPairCong2 (q lam₂ : ℕ) (w₁ w₂ : GaussianInt) : Prop :=
  (detIm w₁ w₂).natAbs = q ∧
    ((2 * q : ℕ) : ℤ) ∣ (w₂.re - (lam₂ : ℤ) * w₁.re) ∧
    (q : ℤ) ∣ (w₂.im - (lam₂ : ℤ) * w₁.im)

lemma exists_lam2_of_gaussPairCong {q lam : ℕ} {w₁ w₂ : GaussianInt}
    (hp1 : IsPrimary w₁) (hq : 1 ≤ q) (hlam : lam < q) (hc : gaussPairCong q lam w₁ w₂) :
    ∃ lam₂ : ℕ, lam₂ < 2 * q ∧ lam₂ % q = lam ∧ gaussPairCong2 q lam₂ w₁ w₂ := by
  rcases hc with ⟨hdet, hre, him⟩
  rcases hre with ⟨m0, hm0⟩
  have hodd_re : Odd w₁.re := by
    rcases hp1 with ⟨h, _⟩
    rw [Int.odd_iff]; omega
  by_cases hm_even : Even m0
  · rcases hm_even with ⟨t, ht⟩
    refine ⟨lam, by omega, Nat.mod_eq_of_lt hlam, hdet, ⟨t, ?_⟩, him⟩
    push_cast; nlinarith
  · have hm_odd : Odd m0 := Int.not_even_iff_odd.mp hm_even
    refine ⟨lam + q, by omega, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlam], hdet, ?_, ?_⟩
    · have hsub_even : Even (m0 - w₁.re) := hm_odd.sub_odd hodd_re
      rcases hsub_even with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      push_cast; nlinarith
    · rcases him with ⟨s, hs⟩
      refine ⟨s - w₁.im, ?_⟩
      push_cast; linarith

/-- Signed box range condition without division: `lo <= val / Δ <= hi` expressed as `ℤ` inequalities. -/
def inScaledRange (lo hi Δ val : ℤ) : Prop :=
  if 0 < Δ then lo * Δ ≤ val ∧ val ≤ hi * Δ
  else hi * Δ ≤ val ∧ val ≤ lo * Δ

/-- The dot product `Re(w1 * star w2) = w1.re * w2.re + w1.im * w2.im`. -/
def dotRe (w₁ w₂ : GaussianInt) : ℤ :=
  w₁.re * w₂.re + w₁.im * w₂.im

/-- Box condition `2 <= (w1*z).re <= 2*K` and `2 <= (w2*z).re <= 2*K` expressed purely in terms
    of `(w1, w2, b1, b2)` via Cramer's rule. -/
def inKBox (X : ℕ) (w₁ w₂ : GaussianInt) (b₁ b₂ : ℕ) : Prop :=
  inScaledRange 2 (2 * (boxK X : ℤ)) (detIm w₁ w₂)
    (dotRe w₁ w₂ * (b₁ : ℤ) ^ 2 - w₁.norm * (b₂ : ℤ) ^ 2) ∧
  inScaledRange 2 (2 * (boxK X : ℤ)) (detIm w₁ w₂)
    (w₂.norm * (b₁ : ℤ) ^ 2 - dotRe w₁ w₂ * (b₂ : ℤ) ^ 2)

/-- Exact off-diagonal inner sum identity: for primary primitive `w1, w2 in primaryPrimitiveSet M`
    with `gaussPairCong2 q lam2 w1 w2` (`q >= 1`), the `z`-sum equals the signed pair sum over
    `(b1, b2)` satisfying `(2*q) | (b2^2 - lam2 * b1^2)` and `inKBox X w1 w2 b1 b2`. -/
theorem offdiag_inner_sum_eq_pair_sum {X z₀ H M q lam₂ : ℕ} {w₁ w₂ : GaussianInt}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hM : 1 ≤ M) (hq : 1 ≤ q)
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hcong : gaussPairCong2 q lam₂ w₁ w₂) :
    (∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z) =
      ∑ b₁ ∈ boxRoughs X z₀, ∑ b₂ ∈ boxRoughs X z₀,
        if ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
            inKBox X w₁ w₂ b₁ b₂ then
          bWeight X z₀ H b₁ * bWeight X z₀ H b₂
        else 0 := by
  have hpp1 := mem_primaryPrimitiveSet_iff.mp hw₁
  have hpp2 := mem_primaryPrimitiveSet_iff.mp hw₂
  have hΔ_ne0 : detIm w₁ w₂ ≠ 0 := by
    intro h0; have := hcong.1; rw [h0] at this; simp at this; omega
  have hodd_re1 : Odd w₁.re := by rcases hpp1.2.2.1 with ⟨h, _⟩; rw [Int.odd_iff]; omega
  -- Expand gaussWeight * gaussWeight and swap z inside (b1, b2)
  have hexp : (∑ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z) =
      ∑ b₁ ∈ boxRoughs X z₀, ∑ b₂ ∈ boxRoughs X z₀,
        (bWeight X z₀ H b₁ * bWeight X z₀ H b₂) *
          ∑ z ∈ zBox X M, ∑ k₁ ∈ Finset.Icc 1 (boxK X), ∑ k₂ ∈ Finset.Icc 1 (boxK X),
            if w₁ * z = (⟨(2 * k₁ : ℤ), (b₁ ^ 2 : ℤ)⟩ : GaussianInt) ∧
               w₂ * z = (⟨(2 * k₂ : ℤ), (b₂ ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 := by
    have h1 : ∀ z ∈ zBox X M, gaussWeight X z₀ H w₁ z * gaussWeight X z₀ H w₂ z =
        ∑ b₁ ∈ boxRoughs X z₀, ∑ b₂ ∈ boxRoughs X z₀,
          (bWeight X z₀ H b₁ * bWeight X z₀ H b₂) *
            ∑ k₁ ∈ Finset.Icc 1 (boxK X), ∑ k₂ ∈ Finset.Icc 1 (boxK X),
              if w₁ * z = (⟨(2 * k₁ : ℤ), (b₁ ^ 2 : ℤ)⟩ : GaussianInt) ∧
                 w₂ * z = (⟨(2 * k₂ : ℤ), (b₂ ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 := by
      intro z _
      have hgw : ∀ w : GaussianInt, gaussWeight X z₀ H w z =
          ∑ b ∈ boxRoughs X z₀, ∑ k ∈ Finset.Icc 1 (boxK X),
            if w * z = (⟨(2 * k : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) then bWeight X z₀ H b else 0 :=
        fun w => Finset.sum_comm
      rw [hgw w₁, hgw w₂, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b₂ _
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k₁ _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k₂ _
      by_cases hc1 : w₁ * z = (⟨(2 * k₁ : ℤ), (b₁ ^ 2 : ℤ)⟩ : GaussianInt)
      · by_cases hc2 : w₂ * z = (⟨(2 * k₂ : ℤ), (b₂ ^ 2 : ℤ)⟩ : GaussianInt)
        · rw [if_pos hc1, if_pos hc2, if_pos ⟨hc1, hc2⟩, mul_one]
        · rw [if_pos hc1, if_neg hc2, if_neg (fun h => hc2 h.2), mul_zero, mul_zero]
      · rw [if_neg hc1, zero_mul, if_neg (fun h => hc1 h.1), mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b₂ _
    rw [Finset.mul_sum]
  rw [hexp]
  apply Finset.sum_congr rfl; intro b₁ hb₁
  apply Finset.sum_congr rfl; intro b₂ hb₂
  -- Now prove the inner triple indicator sum equals 1 iff (2q | b2^2 - lam2 b1^2 ∧ inKBox), else 0
  set cond := ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) ∧
    inKBox X w₁ w₂ b₁ b₂
  have hq_dvd_Δ : (q : ℤ) ∣ detIm w₁ w₂ := by
    rcases Int.natAbs_eq (detIm w₁ w₂) with h | h
    · rw [h, hcong.1]
    · rw [h, hcong.1]; exact dvd_neg.mpr (dvd_refl _)
  have hΔ_dvd_q : detIm w₁ w₂ ∣ (q : ℤ) := by
    rcases Int.natAbs_eq (detIm w₁ w₂) with h | h
    · rw [← hcong.1, ← h]
    · rw [← hcong.1]; exact ⟨-1, by linarith⟩
  have hiff : cond ↔ ∃ z ∈ zBox X M, ∃ k₁ ∈ Finset.Icc 1 (boxK X), ∃ k₂ ∈ Finset.Icc 1 (boxK X),
      w₁ * z = (⟨(2 * k₁ : ℤ), (b₁ ^ 2 : ℤ)⟩ : GaussianInt) ∧
      w₂ * z = (⟨(2 * k₂ : ℤ), (b₂ ^ 2 : ℤ)⟩ : GaussianInt) := by
    constructor
    · rintro ⟨h2q_dvd, hbox1, hbox2⟩
      -- Construct z explicitly via Cramer's formula
      have hq_dvd_b : (q : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) :=
        dvd_trans ⟨2, by push_cast; ring⟩ h2q_dvd
      have h2q_dvd_numRe : ((2 * q : ℕ) : ℤ) ∣ (w₂.re * (b₁ : ℤ) ^ 2 - w₁.re * (b₂ : ℤ) ^ 2) := by
        have hid : w₂.re * (b₁ : ℤ) ^ 2 - w₁.re * (b₂ : ℤ) ^ 2 =
            (w₂.re - (lam₂ : ℤ) * w₁.re) * (b₁ : ℤ) ^ 2 -
              w₁.re * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) := by ring
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_left hcong.2.1 _) (dvd_mul_of_dvd_right h2q_dvd _)
      have hq_dvd_numIm : (q : ℤ) ∣ (w₁.im * (b₂ : ℤ) ^ 2 - w₂.im * (b₁ : ℤ) ^ 2) := by
        have hid : w₁.im * (b₂ : ℤ) ^ 2 - w₂.im * (b₁ : ℤ) ^ 2 =
            w₁.im * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) -
              (w₂.im - (lam₂ : ℤ) * w₁.im) * (b₁ : ℤ) ^ 2 := by ring
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_right hq_dvd_b _) (dvd_mul_of_dvd_left hcong.2.2 _)
      have hΔ_dvd_numRe : detIm w₁ w₂ ∣ (w₂.re * (b₁ : ℤ) ^ 2 - w₁.re * (b₂ : ℤ) ^ 2) :=
        dvd_trans hΔ_dvd_q (dvd_trans ⟨2, by push_cast; ring⟩ h2q_dvd_numRe)
      have hΔ_dvd_numIm : detIm w₁ w₂ ∣ (w₁.im * (b₂ : ℤ) ^ 2 - w₂.im * (b₁ : ℤ) ^ 2) :=
        dvd_trans hΔ_dvd_q hq_dvd_numIm
      rcases hΔ_dvd_numRe with ⟨zRe, hzRe⟩
      rcases hΔ_dvd_numIm with ⟨zIm, hzIm⟩
      set z : GaussianInt := ⟨zRe, zIm⟩
      -- Check zRe is even
      have hzRe_even : Even zRe := by
        rcases h2q_dvd_numRe with ⟨t, ht⟩
        rcases hq_dvd_Δ with ⟨s, hs⟩
        have hs_abs : s = 1 ∨ s = -1 := by
          have : (q : ℤ) * s.natAbs = (q : ℤ) := by
            have := congrArg Int.natAbs hs
            rw [hcong.1, Int.natAbs_mul, Int.natAbs_natCast] at this
            exact_mod_cast this.symm
          have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
          have h1 : (s.natAbs : ℤ) = 1 := mul_left_cancel₀ hq_ne (by linarith)
          have h2 : s.natAbs = 1 := by exact_mod_cast h1
          rcases Int.natAbs_eq s with h | h <;> [left; right] <;> omega
        have h2t : (q : ℤ) * (2 * t) = (q : ℤ) * (s * zRe) := by
          have : ((2 * q : ℕ) : ℤ) * t = detIm w₁ w₂ * zRe := by rw [← ht, hzRe]
          push_cast at this; rw [hs] at this; linarith
        have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        have hsz : s * zRe = 2 * t := (mul_left_cancel₀ hq_ne h2t).symm
        rcases hs_abs with rfl | rfl
        · exact ⟨t, by linarith⟩
        · exact ⟨-t, by linarith⟩
      -- Check w1*z and w2*z imaginary parts and real parts
      have hw1_im : (w₁ * z).im = (b₁ : ℤ) ^ 2 := by
        have hmul : detIm w₁ w₂ * (w₁ * z).im = detIm w₁ w₂ * (b₁ : ℤ) ^ 2 := by
          rw [gmul_im]; dsimp only [z]
          have h1 : detIm w₁ w₂ * (w₁.re * zIm + w₁.im * zRe) =
              w₁.re * (detIm w₁ w₂ * zIm) + w₁.im * (detIm w₁ w₂ * zRe) := by ring
          rw [h1, ← hzIm, ← hzRe]; unfold detIm; ring
        exact mul_left_cancel₀ hΔ_ne0 hmul
      have hw2_im : (w₂ * z).im = (b₂ : ℤ) ^ 2 := by
        have hmul : detIm w₁ w₂ * (w₂ * z).im = detIm w₁ w₂ * (b₂ : ℤ) ^ 2 := by
          rw [gmul_im]; dsimp only [z]
          have h1 : detIm w₁ w₂ * (w₂.re * zIm + w₂.im * zRe) =
              w₂.re * (detIm w₁ w₂ * zIm) + w₂.im * (detIm w₁ w₂ * zRe) := by ring
          rw [h1, ← hzIm, ← hzRe]; unfold detIm; ring
        exact mul_left_cancel₀ hΔ_ne0 hmul
      have hw1_re_id : detIm w₁ w₂ * (w₁ * z).re =
          dotRe w₁ w₂ * (b₁ : ℤ) ^ 2 - w₁.norm * (b₂ : ℤ) ^ 2 := by
        rw [gmul_re]; dsimp only [z]
        have h1 : detIm w₁ w₂ * (w₁.re * zRe - w₁.im * zIm) =
            w₁.re * (detIm w₁ w₂ * zRe) - w₁.im * (detIm w₁ w₂ * zIm) := by ring
        rw [h1, ← hzRe, ← hzIm, gnorm_eq]; unfold dotRe; ring
      have hw2_re_id : detIm w₁ w₂ * (w₂ * z).re =
          w₂.norm * (b₁ : ℤ) ^ 2 - dotRe w₁ w₂ * (b₂ : ℤ) ^ 2 := by
        rw [gmul_re]; dsimp only [z]
        have h1 : detIm w₁ w₂ * (w₂.re * zRe - w₂.im * zIm) =
            w₂.re * (detIm w₁ w₂ * zRe) - w₂.im * (detIm w₁ w₂ * zIm) := by ring
        rw [h1, ← hzRe, ← hzIm, gnorm_eq]; unfold dotRe; ring
      -- Deduce 2 <= (w1*z).re <= 2*K and 2 <= (w2*z).re <= 2*K from inScaledRange
      have hrange : ∀ (v : ℤ), inScaledRange 2 (2 * (boxK X : ℤ)) (detIm w₁ w₂) (detIm w₁ w₂ * v) →
          2 ≤ v ∧ v ≤ 2 * (boxK X : ℤ) := by
        intro v hv
        unfold inScaledRange at hv
        by_cases hpos : 0 < detIm w₁ w₂
        · rw [if_pos hpos] at hv; exact ⟨by nlinarith, by nlinarith⟩
        · rw [if_neg hpos] at hv
          have hneg : detIm w₁ w₂ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hΔ_ne0
          exact ⟨by nlinarith, by nlinarith⟩
      have hw1_re_bnd := hrange (w₁ * z).re (hw1_re_id ▸ hbox1)
      have hw2_re_bnd := hrange (w₂ * z).re (hw2_re_id ▸ hbox2)
      -- Both (w1*z).re and (w2*z).re are even because w1.im, w2.im, zRe are even
      have hw1_im_even : Even w₁.im := by rcases hpp1.2.2.1 with ⟨h, _⟩; rw [Int.even_iff]; omega
      have hw2_im_even : Even w₂.im := by rcases hpp2.2.2.1 with ⟨h, _⟩; rw [Int.even_iff]; omega
      have hw1_re_even : Even (w₁ * z).re := by
        rw [gmul_re]; dsimp only [z]
        exact (hzRe_even.mul_left w₁.re).sub (hw1_im_even.mul_right zIm)
      have hw2_re_even : Even (w₂ * z).re := by
        rw [gmul_re]; dsimp only [z]
        exact (hzRe_even.mul_left w₂.re).sub (hw2_im_even.mul_right zIm)
      rcases hw1_re_even with ⟨k1z, hk1z⟩
      rcases hw2_re_even with ⟨k2z, hk2z⟩
      set k₁ : ℕ := k1z.toNat
      set k₂ : ℕ := k2z.toNat
      have hk1_cast : (k₁ : ℤ) = k1z := Int.toNat_of_nonneg (by omega)
      have hk2_cast : (k₂ : ℤ) = k2z := Int.toNat_of_nonneg (by omega)
      have hk1_mem : k₁ ∈ Finset.Icc 1 (boxK X) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hk2_mem : k₂ ∈ Finset.Icc 1 (boxK X) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hw1_eq : w₁ * z = (⟨(2 * k₁ : ℤ), (b₁ ^ 2 : ℤ)⟩ : GaussianInt) :=
        Zsqrtd.ext (by push_cast; linarith) hw1_im
      have hw2_eq : w₂ * z = (⟨(2 * k₂ : ℤ), (b₂ ^ 2 : ℤ)⟩ : GaussianInt) :=
        Zsqrtd.ext (by push_cast; linarith) hw2_im
      -- Finally check z ∈ zBox X M automatically from box_pair_bounds_and_odd
      have hbnd1 := box_pair_bounds_and_odd hX hz₀ hk1_mem hb₁
      have hz_mem : z ∈ zBox X M := by
        have hnorm_eq : w₁.norm * z.norm = ((2 * k₁) ^ 2 + b₁ ^ 4 : ℤ) := by
          have h1' : (w₁ * z).norm = w₁.norm * z.norm := Zsqrtd.norm_mul w₁ z
          rw [hw1_eq, gnorm_eq] at h1'; dsimp only at h1'
          linarith [show ((b₁ : ℤ) ^ 2) ^ 2 = (b₁ : ℤ) ^ 4 by ring]
        have hwn_pos : (0 : ℤ) < w₁.norm := by omega
        have hz_pos : (1 : ℤ) ≤ z.norm := by
          have : 0 < w₁.norm * z.norm := by
            rw [hnorm_eq]; have := hbnd1.1; exact_mod_cast (by omega : 0 < (2 * k₁) ^ 2 + b₁ ^ 4)
          nlinarith
        have hz_le : z.norm ≤ (X / M : ℤ) := by
          have h1' : (M : ℤ) * z.norm ≤ (X : ℤ) := by
            calc (M : ℤ) * z.norm ≤ w₁.norm * z.norm := mul_le_mul_of_nonneg_right hpp1.1 (by omega)
              _ = ((2 * k₁) ^ 2 + b₁ ^ 4 : ℤ) := hnorm_eq
              _ ≤ (X : ℤ) := by exact_mod_cast hbnd1.2.1
          have hnat : z.norm.natAbs ≤ X / M := by
            refine (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr ?_
            have : ((z.norm.natAbs * M : ℕ) : ℤ) ≤ (X : ℤ) := by
              push_cast; rw [abs_of_nonneg (by omega : 0 ≤ z.norm)]; linarith
            exact_mod_cast this
          have : (z.norm.natAbs : ℤ) ≤ (X / M : ℤ) := by exact_mod_cast hnat
          rwa [Int.natAbs_of_nonneg (by omega : 0 ≤ z.norm)] at this
        exact mem_zBox_iff.mpr ⟨hz_pos, hz_le⟩
      exact ⟨z, hz_mem, k₁, hk1_mem, k₂, hk2_mem, hw1_eq, hw2_eq⟩
    · rintro ⟨z, _, k₁, hk₁, k₂, hk₂, hw1_eq, hw2_eq⟩
      have hk1' := Finset.mem_Icc.mp hk₁
      have hk2' := Finset.mem_Icc.mp hk₂
      -- Extract Cramer identities from w1*z = <2k1, b1^2> and w2*z = <2k2, b2^2>
      have h1re : w₁.re * z.re - w₁.im * z.im = (2 * (k₁ : ℤ)) := by
        have := congrArg Zsqrtd.re hw1_eq; rw [gmul_re] at this; exact_mod_cast this
      have h1im : w₁.re * z.im + w₁.im * z.re = (b₁ : ℤ) ^ 2 := by
        have := congrArg Zsqrtd.im hw1_eq; rw [gmul_im] at this; exact_mod_cast this
      have h2re : w₂.re * z.re - w₂.im * z.im = (2 * (k₂ : ℤ)) := by
        have := congrArg Zsqrtd.re hw2_eq; rw [gmul_re] at this; exact_mod_cast this
      have h2im : w₂.re * z.im + w₂.im * z.re = (b₂ : ℤ) ^ 2 := by
        have := congrArg Zsqrtd.im hw2_eq; rw [gmul_im] at this; exact_mod_cast this
      have hzRe_id : detIm w₁ w₂ * z.re = w₂.re * (b₁ : ℤ) ^ 2 - w₁.re * (b₂ : ℤ) ^ 2 := by
        rw [← h1im, ← h2im]; unfold detIm; ring
      have hzIm_id : detIm w₁ w₂ * z.im = w₁.im * (b₂ : ℤ) ^ 2 - w₂.im * (b₁ : ℤ) ^ 2 := by
        rw [← h1im, ← h2im]; unfold detIm; ring
      have hk1_id : detIm w₁ w₂ * (2 * (k₁ : ℤ)) =
          dotRe w₁ w₂ * (b₁ : ℤ) ^ 2 - w₁.norm * (b₂ : ℤ) ^ 2 := by
        rw [← h1re, ← h1im, ← h2im, gnorm_eq]; unfold detIm dotRe; ring
      have hk2_id : detIm w₁ w₂ * (2 * (k₂ : ℤ)) =
          w₂.norm * (b₁ : ℤ) ^ 2 - dotRe w₁ w₂ * (b₂ : ℤ) ^ 2 := by
        rw [← h2re, ← h1im, ← h2im, gnorm_eq]; unfold detIm dotRe; ring
      -- Show z.re is even
      have hw1_im_even : Even w₁.im := by rcases hpp1.2.2.1 with ⟨h, _⟩; rw [Int.even_iff]; omega
      have hzRe_even : Even z.re := by
        rcases hw1_im_even with ⟨t, ht⟩
        have h2dvd : (2 : ℤ) ∣ w₁.re * z.re := ⟨(k₁ : ℤ) + t * z.im, by rw [ht] at h1re; linarith⟩
        rcases hodd_re1 with ⟨u, hu⟩
        rcases h2dvd with ⟨v, hv⟩
        exact ⟨v - u * z.re, by rw [hu] at hv; linarith⟩
      -- Deduce (2*q) | (b2^2 - lam2 * b1^2)
      have hq_dvd_re : (q : ℤ) ∣ w₁.re * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) := by
        have h1' : (q : ℤ) ∣ (w₂.re * (b₁ : ℤ) ^ 2 - w₁.re * (b₂ : ℤ) ^ 2) :=
          dvd_trans hq_dvd_Δ ⟨z.re, hzRe_id.symm⟩
        have h2' : (q : ℤ) ∣ (w₂.re - (lam₂ : ℤ) * w₁.re) * (b₁ : ℤ) ^ 2 :=
          dvd_mul_of_dvd_left (dvd_trans ⟨2, by push_cast; ring⟩ hcong.2.1) _
        have hid : w₁.re * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) =
            (w₂.re - (lam₂ : ℤ) * w₁.re) * (b₁ : ℤ) ^ 2 -
              (w₂.re * (b₁ : ℤ) ^ 2 - w₁.re * (b₂ : ℤ) ^ 2) := by ring
        rw [hid]; exact dvd_sub h2' h1'
      have hq_dvd_im : (q : ℤ) ∣ w₁.im * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) := by
        have h1' : (q : ℤ) ∣ (w₁.im * (b₂ : ℤ) ^ 2 - w₂.im * (b₁ : ℤ) ^ 2) :=
          dvd_trans hq_dvd_Δ ⟨z.im, hzIm_id.symm⟩
        have h2' : (q : ℤ) ∣ (w₂.im - (lam₂ : ℤ) * w₁.im) * (b₁ : ℤ) ^ 2 :=
          dvd_mul_of_dvd_left hcong.2.2 _
        have hid : w₁.im * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) =
            (w₁.im * (b₂ : ℤ) ^ 2 - w₂.im * (b₁ : ℤ) ^ 2) +
              (w₂.im - (lam₂ : ℤ) * w₁.im) * (b₁ : ℤ) ^ 2 := by ring
        rw [hid]; exact dvd_add h1' h2'
      have hq_dvd_b : (q : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) := by
        have hbez : (1 : ℤ) = w₁.re * Int.gcdA w₁.re w₁.im + w₁.im * Int.gcdB w₁.re w₁.im := by
          have := Int.gcd_eq_gcd_ab w₁.re w₁.im
          have hg : Int.gcd w₁.re w₁.im = 1 := hpp1.2.2.2
          rw [hg] at this; exact_mod_cast this
        have hcomb := dvd_add (dvd_mul_of_dvd_left hq_dvd_re (Int.gcdA w₁.re w₁.im))
          (dvd_mul_of_dvd_left hq_dvd_im (Int.gcdB w₁.re w₁.im))
        have hid : w₁.re * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) * Int.gcdA w₁.re w₁.im +
            w₁.im * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) * Int.gcdB w₁.re w₁.im =
            ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) *
              (w₁.re * Int.gcdA w₁.re w₁.im + w₁.im * Int.gcdB w₁.re w₁.im) := by ring
        rw [hid, ← hbez, mul_one] at hcomb
        exact hcomb
      have h2q_dvd_b : ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) := by
        rcases hq_dvd_b with ⟨t, ht⟩
        rcases hzRe_even with ⟨z2, hz2⟩
        have h2q_re : ((2 * q : ℕ) : ℤ) ∣ w₁.re * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) := by
          have h1' : ((2 * q : ℕ) : ℤ) ∣ (w₂.re * (b₁ : ℤ) ^ 2 - w₁.re * (b₂ : ℤ) ^ 2) := by
            rcases hq_dvd_Δ with ⟨s, hs⟩
            refine ⟨s * z2, ?_⟩
            rw [← hzRe_id, hs, hz2]; push_cast; ring
          have h2' : ((2 * q : ℕ) : ℤ) ∣ (w₂.re - (lam₂ : ℤ) * w₁.re) * (b₁ : ℤ) ^ 2 :=
            dvd_mul_of_dvd_left hcong.2.1 _
          have hid : w₁.re * ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) =
              (w₂.re - (lam₂ : ℤ) * w₁.re) * (b₁ : ℤ) ^ 2 -
                (w₂.re * (b₁ : ℤ) ^ 2 - w₁.re * (b₂ : ℤ) ^ 2) := by ring
          rw [hid]; exact dvd_sub h2' h1'
        rcases h2q_re with ⟨u, hu⟩
        have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        have h2eq : w₁.re * t = 2 * u := by
          have : (q : ℤ) * (w₁.re * t) = (q : ℤ) * (2 * u) := by
            have : w₁.re * ((q : ℤ) * t) = ((2 * q : ℕ) : ℤ) * u := by rw [← ht, hu]
            push_cast at this; linarith
          exact mul_left_cancel₀ hq_ne this
        have ht_even : Even t := by
          rcases hodd_re1 with ⟨v, hv⟩
          exact ⟨u - v * t, by rw [hv] at h2eq; linarith⟩
        rcases ht_even with ⟨t2, ht2⟩
        refine ⟨t2, ?_⟩
        rw [ht, ht2]; push_cast; ring
      have hmk_range : ∀ k : ℕ, 1 ≤ k → k ≤ boxK X →
          inScaledRange 2 (2 * (boxK X : ℤ)) (detIm w₁ w₂) (detIm w₁ w₂ * (2 * (k : ℤ))) := by
        intro k hk_lo hk_hi
        have hlo : (2 : ℤ) ≤ 2 * (k : ℤ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
        have hhi : 2 * (k : ℤ) ≤ 2 * (boxK X : ℤ) := by exact_mod_cast (by omega : 2 * k ≤ 2 * boxK X)
        unfold inScaledRange
        by_cases hpos : 0 < detIm w₁ w₂
        · rw [if_pos hpos, mul_comm (detIm w₁ w₂)]
          exact ⟨mul_le_mul_of_nonneg_right hlo hpos.le, mul_le_mul_of_nonneg_right hhi hpos.le⟩
        · rw [if_neg hpos, mul_comm (detIm w₁ w₂)]
          have hle0 : detIm w₁ w₂ ≤ 0 := not_lt.mp hpos
          exact ⟨mul_le_mul_of_nonpos_right hhi hle0, mul_le_mul_of_nonpos_right hlo hle0⟩
      exact ⟨h2q_dvd_b, hk1_id ▸ hmk_range k₁ hk1'.1 hk1'.2, hk2_id ▸ hmk_range k₂ hk2'.1 hk2'.2⟩
  -- Conclude using uniqueness of (z, k1, k2)
  by_cases hc : cond
  · rw [if_pos hc]
    rcases hiff.mp hc with ⟨z0, hz0, k10, hk10, k20, hk20, hw10, hw20⟩
    have huniq : ∀ (z : GaussianInt) (k₁ k₂ : ℕ),
        w₁ * z = (⟨(2 * k₁ : ℤ), (b₁ ^ 2 : ℤ)⟩ : GaussianInt) ∧
        w₂ * z = (⟨(2 * k₂ : ℤ), (b₂ ^ 2 : ℤ)⟩ : GaussianInt) →
        z = z0 ∧ k₁ = k10 ∧ k₂ = k20 := by
      intro z k₁ k₂ ⟨h1, h2⟩
      have h1im : w₁.re * z.im + w₁.im * z.re = (b₁ : ℤ) ^ 2 := by
        have := congrArg Zsqrtd.im h1; simpa [gmul_im] using this
      have h2im : w₂.re * z.im + w₂.im * z.re = (b₂ : ℤ) ^ 2 := by
        have := congrArg Zsqrtd.im h2; simpa [gmul_im] using this
      have h1im0 : w₁.re * z0.im + w₁.im * z0.re = (b₁ : ℤ) ^ 2 := by
        have := congrArg Zsqrtd.im hw10; simpa [gmul_im] using this
      have h2im0 : w₂.re * z0.im + w₂.im * z0.re = (b₂ : ℤ) ^ 2 := by
        have := congrArg Zsqrtd.im hw20; simpa [gmul_im] using this
      have hzRe_eq : z.re = z0.re := by
        apply mul_left_cancel₀ hΔ_ne0
        calc detIm w₁ w₂ * z.re = w₂.re * (w₁.re * z.im + w₁.im * z.re) - w₁.re * (w₂.re * z.im + w₂.im * z.re) := by
              unfold detIm; ring
          _ = w₂.re * (b₁ : ℤ) ^ 2 - w₁.re * (b₂ : ℤ) ^ 2 := by rw [h1im, h2im]
          _ = w₂.re * (w₁.re * z0.im + w₁.im * z0.re) - w₁.re * (w₂.re * z0.im + w₂.im * z0.re) := by rw [h1im0, h2im0]
          _ = detIm w₁ w₂ * z0.re := by unfold detIm; ring
      have hzIm_eq : z.im = z0.im := by
        apply mul_left_cancel₀ hΔ_ne0
        calc detIm w₁ w₂ * z.im = w₁.im * (w₂.re * z.im + w₂.im * z.re) - w₂.im * (w₁.re * z.im + w₁.im * z.re) := by
              unfold detIm; ring
          _ = w₁.im * (b₂ : ℤ) ^ 2 - w₂.im * (b₁ : ℤ) ^ 2 := by rw [h1im, h2im]
          _ = w₁.im * (w₂.re * z0.im + w₂.im * z0.re) - w₂.im * (w₁.re * z0.im + w₁.im * z0.re) := by rw [h1im0, h2im0]
          _ = detIm w₁ w₂ * z0.im := by unfold detIm; ring
      have hz_eq : z = z0 := Zsqrtd.ext hzRe_eq hzIm_eq
      subst hz_eq
      have hk1_eq : k₁ = k10 := by
        have := congrArg Zsqrtd.re (h1.symm.trans hw10); dsimp only at this; omega
      have hk2_eq : k₂ = k20 := by
        have := congrArg Zsqrtd.re (h2.symm.trans hw20); dsimp only at this; omega
      exact ⟨rfl, hk1_eq, hk2_eq⟩
    have hsum1 : (∑ z ∈ zBox X M, ∑ k₁ ∈ Finset.Icc 1 (boxK X), ∑ k₂ ∈ Finset.Icc 1 (boxK X),
          if w₁ * z = (⟨(2 * k₁ : ℤ), (b₁ ^ 2 : ℤ)⟩ : GaussianInt) ∧
             w₂ * z = (⟨(2 * k₂ : ℤ), (b₂ ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single z0]
      · rw [Finset.sum_eq_single k10]
        · rw [Finset.sum_eq_single k20]
          · rw [if_pos ⟨hw10, hw20⟩]
          · intro k₂ _ hne; rw [if_neg]; intro h; exact hne (huniq z0 k10 k₂ h).2.2
          · intro hnot; exact absurd hk20 hnot
        · intro k₁ _ hne
          apply Finset.sum_eq_zero; intro k₂ _; rw [if_neg]; intro h; exact hne (huniq z0 k₁ k₂ h).2.1
        · intro hnot; exact absurd hk10 hnot
      · intro z _ hne
        apply Finset.sum_eq_zero; intro k₁ _
        apply Finset.sum_eq_zero; intro k₂ _
        rw [if_neg]; intro h; exact hne (huniq z k₁ k₂ h).1
      · intro hnot; exact absurd hz0 hnot
    rw [hsum1, mul_one]
  · rw [if_neg hc]
    have hsum0 : (∑ z ∈ zBox X M, ∑ k₁ ∈ Finset.Icc 1 (boxK X), ∑ k₂ ∈ Finset.Icc 1 (boxK X),
          if w₁ * z = (⟨(2 * k₁ : ℤ), (b₁ ^ 2 : ℤ)⟩ : GaussianInt) ∧
             w₂ * z = (⟨(2 * k₂ : ℤ), (b₂ ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro z hz
      apply Finset.sum_eq_zero; intro k₁ hk₁
      apply Finset.sum_eq_zero; intro k₂ hk₂
      rw [if_neg]; intro h; exact hc (hiff.mpr ⟨z, hz, k₁, hk₁, k₂, hk₂, h.1, h.2⟩)
    rw [hsum0, mul_zero]

end CauchySchwarzAndOffDiagonal

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
