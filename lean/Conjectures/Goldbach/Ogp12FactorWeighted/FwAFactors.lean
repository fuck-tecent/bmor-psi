import Conjectures.Goldbach.Ogp12FactorWeighted.FwBase
import Conjectures.Goldbach.Ogp12FiWeighted.Factors

/- Adapted from Factors in Conjectures.Goldbach.Ogp12FiWeighted,
   based on OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, Apache-2.0. -/
namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
open ArithmeticFunction
open GaussianChen (gnorm gnorm_coe_int gnorm_mul gnorm_zero gnorm_eq_int gBall mem_gBall)
open Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
noncomputable section

lemma fwSmallFactor {X α : ℝ} (hx : 1 ≤ X) {b d : ℕ} (hb : fwLargeCut X α < b)
    (hn : b * d ≤ ⌊X⌋₊) : (d : ℝ) < X ^ ((1 - α) : ℝ) := by
  have hx0 : 0 < X := by linarith
  have hb' : X ^ (α : ℝ) < (b : ℝ) := (Nat.floor_lt (by positivity)).mp hb
  have hn' : (b : ℝ) * d ≤ X := by
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr hn).trans (Nat.floor_le hx0.le)
  by_contra! hd
  have he : X ^ (α : ℝ) * X ^ ((1 - α) : ℝ) = X := by
    rw [← Real.rpow_add hx0, show (α + (1 - α) : ℝ) = 1 by ring, Real.rpow_one]
  exact (mul_lt_mul_of_pos_right hb' (by positivity : 0 < X ^ ((1 - α) : ℝ))).not_ge
    ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg b)).trans (hn'.trans_eq he.symm))

def fwActive (X α β : ℝ) (t : ℕ × ℤ) := (normSq t).divisors.filter fun b =>
  fwLargeCut X α < b ∧ Squarefree b ∧ fwSmallCut X β < normSq t / b

def fwIndices (X α β : ℝ) (q c : ℕ) : Finset (Σ _ : ℕ × ℤ, ℕ) :=
  (fwPrimitivePairs X q c).sigma (fwActive X α β)

def fwGaussianPairs (X α β : ℝ) (q c : ℕ) : Finset (GaussianInt × GaussianInt) := by
  classical
  exact (gBall ⌊X⌋₊ ×ˢ gBall ⌊X⌋₊).filter fun p =>
    IsPrimary p.2 ∧ Odd (gnorm p.1) ∧ Squarefree (gnorm p.1) ∧
    fwLargeCut X α < gnorm p.1 ∧ fwSmallCut X β < gnorm p.2 ∧
    gnorm p.1 * gnorm p.2 ≤ ⌊X⌋₊ ∧ gnorm p.1 * gnorm p.2 % q = c % q ∧
    (dot p.1 p.2).toNat.Prime ∧ X ^ (7 / 16 : ℝ) < ((dot p.1 p.2).toNat : ℝ)

lemma fwMem_gaussianPairs {X α β : ℝ} {q c : ℕ} {p : GaussianInt × GaussianInt} :
    p ∈ fwGaussianPairs X α β q c ↔
    IsPrimary p.2 ∧ Odd (gnorm p.1) ∧ Squarefree (gnorm p.1) ∧
    fwLargeCut X α < gnorm p.1 ∧ fwSmallCut X β < gnorm p.2 ∧
    gnorm p.1 * gnorm p.2 ≤ ⌊X⌋₊ ∧ gnorm p.1 * gnorm p.2 % q = c % q ∧
    (dot p.1 p.2).toNat.Prime ∧ X ^ (7 / 16 : ℝ) < ((dot p.1 p.2).toNat : ℝ) := by
  classical
  rw [fwGaussianPairs, mem_filter, mem_product, mem_gBall, mem_gBall, and_iff_right_iff_imp]
  rintro ⟨_, _, _, hb, hd, hn, _⟩
  constructor <;> nlinarith

lemma fwProduct_agrees {X α β : ℝ} {q c : ℕ} {p : GaussianInt × GaussianInt}
    (hp : p ∈ fwGaussianPairs X α β q c) : product p = gauss (indexOf p).1 := by
  obtain ⟨_, _, _, _, _, _, _, h, _⟩ := fwMem_gaussianPairs.mp hp
  have hpos := h.pos
  apply (gauss_coords _).symm
  rw [product_re]; omega

lemma fwIndex_norm {X α β : ℝ} {q c : ℕ} {p : GaussianInt × GaussianInt}
    (hp : p ∈ fwGaussianPairs X α β q c) : normSq (indexOf p).1 = gnorm p.1 * gnorm p.2 := by
  rw [← gauss_norm, ← fwProduct_agrees hp, product_norm]

lemma fwIndex_mem {X α β : ℝ} (hx : 1 ≤ X) (hα : 9 / 16 < α) {q c : ℕ} {p : GaussianInt × GaussianInt}
    (hp : p ∈ fwGaussianPairs X α β q c) : indexOf p ∈ fwIndices X α β q c := by
  obtain ⟨hw, ho, hsf, hb, hd, hn, hc, hu, hℓ⟩ := fwMem_gaussianPairs.mp hp
  rw [← product_re] at hu hℓ
  have he := fwIndex_norm hp
  have hb' : 0 < gnorm p.1 := by omega
  have hd' : 0 < gnorm p.2 := by omega
  have ht : (indexOf p).1 ∈ fwRetained X q c := mem_filter.mpr
    ⟨mem_pairs.mpr ⟨hu.pos, he.trans_le hn, by rw [he]; exact hc⟩, hu, hℓ⟩
  have hl : gnorm p.2 < (indexOf p).1.1 :=
    Nat.cast_lt.mp (((fwSmallFactor hx hb hn).trans_le
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith : 1 - α ≤ 7 / 16))).trans hℓ)
  have how : Odd (gnorm p.2) := by
    rw [← Int.odd_natCast, gnorm_coe_int]; exact odd_norm_of_isPrimary hw
  have hprim : (indexOf p).1 ∈ fwPrimitivePairs X q c := mem_filter.mpr
    ⟨ht, primitive_of_split hu hsf hd' hl he, by rw [he]; exact ho.mul how⟩
  refine mem_sigma.mpr ⟨hprim, mem_filter.mpr ⟨?_, hb, hsf, ?_⟩⟩
  · rw [he]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, (Nat.mul_pos hb' hd').ne'⟩
  · change fwSmallCut X β < normSq (indexOf p).1 / gnorm p.1
    rw [he, Nat.mul_div_cancel_left _ hb']; exact hd

lemma fwIndex_inj {X α β : ℝ} (hx : 1 ≤ X) (hα : 9 / 16 < α) {q c : ℕ} {p r : GaussianInt × GaussianInt}
    (hp : p ∈ fwGaussianPairs X α β q c) (hr : r ∈ fwGaussianPairs X α β q c)
    (he : indexOf p = indexOf r) : p = r := by
  obtain ⟨ht, hb⟩ := mem_sigma.mp (fwIndex_mem hx hα hp)
  obtain ⟨_, hprim, hodd⟩ := mem_filter.mp ht
  have h := primary_factorization hprim hodd (mem_filter.mp hb).1
  apply h.unique
  · exact ⟨(fwMem_gaussianPairs.mp hp).1, fwProduct_agrees hp, rfl⟩
  · rw [he]
    exact ⟨(fwMem_gaussianPairs.mp hr).1, fwProduct_agrees hr, rfl⟩

lemma fwIndex_surj {X α β : ℝ} {q c : ℕ} {i : Σ _ : ℕ × ℤ, ℕ} (hi : i ∈ fwIndices X α β q c) :
    ∃ p ∈ fwGaussianPairs X α β q c, indexOf p = i := by
  rcases i with ⟨t, b⟩
  change Sigma.mk t b ∈ fwIndices X α β q c at hi
  obtain ⟨ht, hb⟩ := mem_sigma.mp hi
  change t ∈ fwPrimitivePairs X q c at ht
  change b ∈ fwActive X α β t at hb
  obtain ⟨ht, hprim, hodd⟩ := mem_filter.mp ht
  obtain ⟨ht, hu, hℓ⟩ := mem_filter.mp ht
  obtain ⟨_, hn, hc⟩ := mem_pairs.mp ht
  obtain ⟨hb, hbig, hsf, hsmall⟩ := mem_filter.mp hb
  obtain ⟨p, ⟨hw, hp, hb'⟩, _⟩ := primary_factorization hprim hodd hb
  have he : gnorm p.1 * gnorm p.2 = normSq t := by rw [← product_norm, hp, gauss_norm]
  have hd : normSq t / b = gnorm p.2 := by
    rw [← he, hb', Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors hb)]
  have hdot : (dot p.1 p.2).toNat = t.1 := by
    rw [← product_re, hp]; simp [gauss]
  refine ⟨p, fwMem_gaussianPairs.mpr ?_, ?_⟩
  · rw [he, hdot, hb']
    have ho := Nat.odd_mul.mp (he.symm ▸ hodd : Odd (gnorm p.1 * gnorm p.2))
    exact ⟨hw, hb' ▸ ho.1, hsf, hbig, hd ▸ hsmall, hn, hc, hu, hℓ⟩
  · rw [indexOf, hp, coords_gauss, hb']

def fwBilinear (X α β : ℝ) (q c : ℕ) := ∑ p ∈ fwGaussianPairs X α β q c,
  Real.log (dot p.1 p.2).toNat * ((moebius (gnorm p.1) : ℝ) * beta (fwSmallCut X β) (gnorm p.2))

def fwIndexWeight (X β : ℝ) (i : Σ _ : ℕ × ℤ, ℕ) : ℝ :=
  Real.log i.1.1 * ((moebius i.2 : ℝ) * beta (fwSmallCut X β) (normSq i.1 / i.2))

lemma fwSecondSum_eq_indices (X α β : ℝ) (q c : ℕ) : fwSecondSum X α β q c =
    ∑ i ∈ fwIndices X α β q c, fwIndexWeight X β i := by
  rw [fwSecondSum, fwIndices, sum_sigma]
  refine sum_congr rfl fun t _ => ?_
  rw [typeII, mul_sum]
  symm
  refine sum_subset (s₁ := fwActive X α β t) ?_ ?_
  · intro b hb
    obtain ⟨hd, hl, _⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hd, hl⟩
  · intro b hb hnot
    obtain ⟨hd, hl⟩ := mem_filter.mp hb
    by_cases hs : Squarefree b
    · have ht : normSq t / b ≤ fwSmallCut X β :=
        le_of_not_gt fun h => hnot (mem_filter.mpr ⟨hd, hl, hs, h⟩)
      simp only [fwIndexWeight, beta_zero ht, mul_zero]
    · simp [fwIndexWeight, moebius_eq_zero_of_not_squarefree hs]

theorem fwSecondSum_eq_bilinear {X α β : ℝ} (hx : 1 ≤ X) (hα : 9 / 16 < α) (q c : ℕ) :
    fwSecondSum X α β q c = fwBilinear X α β q c := by
  rw [fwSecondSum_eq_indices, fwBilinear]
  symm
  refine sum_bij (fun p _ => indexOf p) (fun p hp => fwIndex_mem hx hα hp)
    (fun p hp r hr he => fwIndex_inj hx hα hp hr he) ?_ ?_
  · intro i hi
    obtain ⟨p, hp, he⟩ := fwIndex_surj hi
    exact ⟨p, hp, he⟩
  intro p hp
  have hb : 0 < gnorm p.1 := lt_of_le_of_lt (Nat.zero_le _) (fwMem_gaussianPairs.mp hp).2.2.2.1
  have hd : normSq (indexOf p).1 / (indexOf p).2 = gnorm p.2 := by
    rw [fwIndex_norm hp]; exact Nat.mul_div_cancel_left _ hb
  rw [fwIndexWeight, hd, ← product_re]
  rfl

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
