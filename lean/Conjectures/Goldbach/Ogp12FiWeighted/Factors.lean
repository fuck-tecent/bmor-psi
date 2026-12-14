import Conjectures.Goldbach.Ogp12FiWeighted.Vaughan
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.GaussianFactorization
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic

namespace Conjectures.Goldbach.Ogp12FiWeighted_aux

open Finset ArithmeticFunction
open GaussianChen (gnorm gnorm_coe_int gnorm_mul gnorm_zero gnorm_eq_int gBall mem_gBall)
open Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
noncomputable section

def gauss (t : ℕ × ℤ) : GaussianInt := ⟨t.1, t.2⟩

def coords (x : GaussianInt) : ℕ × ℤ := (x.re.toNat, x.im)

def product (p : GaussianInt × GaussianInt) := p.1 * star p.2

def dot (z w : GaussianInt) : ℤ := z.re * w.re + z.im * w.im

lemma product_re (p : GaussianInt × GaussianInt) : (product p).re = dot p.1 p.2 := by
  rw [product, gmul_re]
  change p.1.re * p.2.re - p.1.im * -p.2.im = _
  simp [dot]

lemma product_norm (p : GaussianInt × GaussianInt) :
    gnorm (product p) = gnorm p.1 * gnorm p.2 := by
  rw [product, gnorm_mul]
  exact congrArg (gnorm p.1 * ·) (congrArg Int.natAbs (norm_star_eq p.2))

lemma gauss_norm (t : ℕ × ℤ) : gnorm (gauss t) = normSq t := by
  apply Int.natCast_inj.mp
  rw [gnorm_eq_int, normSq_eq, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq]
  rfl

lemma gauss_coords {x : GaussianInt} (hx : 0 ≤ x.re) : gauss (coords x) = x :=
  Zsqrtd.ext (Int.toNat_of_nonneg hx) rfl

lemma coords_gauss (t : ℕ × ℤ) : coords (gauss t) = t := by simp [gauss, coords]

lemma gauss_primitive {t : ℕ × ℤ} (ht : t.1.Coprime t.2.natAbs) : IsPrimitive (gauss t) := by
  change Int.gcd t.1 t.2 = 1
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact ht

lemma gauss_odd {t : ℕ × ℤ} (ht : Odd (normSq t)) : Odd (gauss t).norm := by
  rw [← gnorm_coe_int, gauss_norm, Int.odd_natCast]
  exact ht

lemma small_factor {X : ℝ} (hx : 1 ≤ X) {b d : ℕ} (hb : largeCut X < b)
    (hn : b * d ≤ ⌊X⌋₊) : (d : ℝ) < X ^ (3 / 8 : ℝ) := by
  have hx0 : 0 < X := by linarith
  have hb' : X ^ (5 / 8 : ℝ) < (b : ℝ) := (Nat.floor_lt (by positivity)).mp hb
  have hn' : (b : ℝ) * d ≤ X := by
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr hn).trans (Nat.floor_le hx0.le)
  by_contra! hd
  have he : X ^ (5 / 8 : ℝ) * X ^ (3 / 8 : ℝ) = X := by
    rw [← Real.rpow_add hx0, show (5 / 8 + 3 / 8 : ℝ) = 1 by norm_num, Real.rpow_one]
  exact (mul_lt_mul_of_pos_right hb' (by positivity : 0 < X ^ (3 / 8 : ℝ))).not_ge
    ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg b)).trans (hn'.trans_eq he.symm))

lemma primitive_of_split {t : ℕ × ℤ} {b d : ℕ} (hp : t.1.Prime) (hb : Squarefree b)
    (hd : 0 < d) (hsmall : d < t.1) (hn : normSq t = b * d) : t.1.Coprime t.2.natAbs := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hv
  have hdiv : t.1 ^ 2 ∣ b * d := by
    rw [← hn, normSq_eq]
    exact dvd_add (dvd_refl _) (pow_dvd_pow_of_dvd hv 2)
  have hcop := (Nat.coprime_of_lt_prime hd.ne' hsmall hp).pow_left 2
  exact Nat.squarefree_iff_prime_squarefree.mp hb t.1 hp (by
    rw [← sq]; exact hcop.dvd_of_dvd_mul_right hdiv)

theorem primary_factorization {t : ℕ × ℤ} (hprim : t.1.Coprime t.2.natAbs)
    (hodd : Odd (normSq t)) {b : ℕ} (hb : b ∈ (normSq t).divisors) :
    ∃! p : GaussianInt × GaussianInt,
      IsPrimary p.2 ∧ product p = gauss t ∧ gnorm p.1 = b := by
  let d := normSq t / b
  have hdvd := Nat.dvd_of_mem_divisors hb
  have hn := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hb).2
  have hb0 := Nat.pos_of_mem_divisors hb
  have hd0 : 0 < d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hb0
  have he : b * d = normSq t := Nat.mul_div_cancel' hdvd
  have hdiv : d ∣ (gauss t).norm.natAbs := by
    change d ∣ gnorm (gauss t)
    rw [gauss_norm]
    exact Nat.div_dvd_of_dvd hdvd
  obtain ⟨w, ⟨hw, hwdiv, hwN⟩, hu⟩ :=
    exists_unique_primary_dvd_of_dvd_norm (gauss_primitive hprim) (gauss_odd hodd) hdiv
  have hw' : gnorm w = d := by unfold gnorm; rw [hwN, Int.natAbs_natCast]
  have hw0 : w ≠ 0 := (GaussianChen.gnorm_pos_iff w).mp (hw'.symm ▸ hd0)
  obtain ⟨z, hz⟩ := hwdiv
  have hz' : gnorm z = b := by
    apply Nat.eq_of_mul_eq_mul_left hd0
    rw [← hw', ← gnorm_mul, ← hz, gauss_norm, hw', mul_comm d, he]
  refine ⟨(z, star w), ⟨isPrimary_star hw, ?_, hz'⟩, ?_⟩
  · change z * star (star w) = _
    rw [star_star, mul_comm, ← hz]
  rintro ⟨v, u⟩ ⟨hu₁, hv, hv₁⟩
  change v * star u = gauss t at hv
  change gnorm v = b at hv₁
  have huN : gnorm (star u) = d := by
    apply Nat.eq_of_mul_eq_mul_left hb0
    rw [he, ← hv₁, ← gnorm_mul, hv, gauss_norm]
  have hwu : star u = w := hu (star u) ⟨isPrimary_star hu₁, ⟨v, by rw [mul_comm, hv]⟩,
    by rw [← gnorm_coe_int, huN]⟩
  rw [hwu, hz, mul_comm w] at hv
  exact Prod.ext (mul_right_cancel₀ hw0 hv) (by rw [← hwu, star_star])

def active (X θ : ℝ) (t : ℕ × ℤ) := (normSq t).divisors.filter fun b =>
  largeCut X < b ∧ Squarefree b ∧ smallCut X θ < normSq t / b

def indices (X θ : ℝ) (q c : ℕ) : Finset (Σ _ : ℕ × ℤ, ℕ) :=
  (primitivePairs X q c).sigma (active X θ)

def gaussianPairs (X θ : ℝ) (q c : ℕ) : Finset (GaussianInt × GaussianInt) := by
  classical
  exact (gBall ⌊X⌋₊ ×ˢ gBall ⌊X⌋₊).filter fun p =>
    IsPrimary p.2 ∧ Odd (gnorm p.1) ∧ Squarefree (gnorm p.1) ∧
    largeCut X < gnorm p.1 ∧ smallCut X θ < gnorm p.2 ∧
    gnorm p.1 * gnorm p.2 ≤ ⌊X⌋₊ ∧ gnorm p.1 * gnorm p.2 % q = c % q ∧
    (dot p.1 p.2).toNat.Prime ∧ X ^ (3 / 8 : ℝ) < ((dot p.1 p.2).toNat : ℝ)

lemma mem_gaussianPairs {X θ : ℝ} {q c : ℕ} {p : GaussianInt × GaussianInt} :
    p ∈ gaussianPairs X θ q c ↔
    IsPrimary p.2 ∧ Odd (gnorm p.1) ∧ Squarefree (gnorm p.1) ∧
    largeCut X < gnorm p.1 ∧ smallCut X θ < gnorm p.2 ∧
    gnorm p.1 * gnorm p.2 ≤ ⌊X⌋₊ ∧ gnorm p.1 * gnorm p.2 % q = c % q ∧
    (dot p.1 p.2).toNat.Prime ∧ X ^ (3 / 8 : ℝ) < ((dot p.1 p.2).toNat : ℝ) := by
  classical
  rw [gaussianPairs, mem_filter, mem_product, mem_gBall, mem_gBall, and_iff_right_iff_imp]
  rintro ⟨_, _, _, hb, hd, hn, _⟩
  constructor <;> nlinarith

def indexOf (p : GaussianInt × GaussianInt) : (Σ _ : ℕ × ℤ, ℕ) :=
  ⟨coords (product p), gnorm p.1⟩

lemma product_agrees {X θ : ℝ} {q c : ℕ} {p : GaussianInt × GaussianInt}
    (hp : p ∈ gaussianPairs X θ q c) : product p = gauss (indexOf p).1 := by
  obtain ⟨_, _, _, _, _, _, _, h, _⟩ := mem_gaussianPairs.mp hp
  have hpos := h.pos
  apply (gauss_coords _).symm
  rw [product_re]; omega

lemma index_norm {X θ : ℝ} {q c : ℕ} {p : GaussianInt × GaussianInt}
    (hp : p ∈ gaussianPairs X θ q c) : normSq (indexOf p).1 = gnorm p.1 * gnorm p.2 := by
  rw [← gauss_norm, ← product_agrees hp, product_norm]

lemma index_mem {X θ : ℝ} (hx : 1 ≤ X) {q c : ℕ} {p : GaussianInt × GaussianInt}
    (hp : p ∈ gaussianPairs X θ q c) : indexOf p ∈ indices X θ q c := by
  obtain ⟨hw, ho, hsf, hb, hd, hn, hc, hu, hℓ⟩ := mem_gaussianPairs.mp hp
  rw [← product_re] at hu hℓ
  have he := index_norm hp
  have hb' : 0 < gnorm p.1 := by omega
  have hd' : 0 < gnorm p.2 := by omega
  have ht : (indexOf p).1 ∈ retained X q c := mem_filter.mpr
    ⟨mem_pairs.mpr ⟨hu.pos, he.trans_le hn, by rw [he]; exact hc⟩, hu, hℓ⟩
  have hl : gnorm p.2 < (indexOf p).1.1 := Nat.cast_lt.mp ((small_factor hx hb hn).trans hℓ)
  have how : Odd (gnorm p.2) := by
    rw [← Int.odd_natCast, gnorm_coe_int]; exact odd_norm_of_isPrimary hw
  have hprim : (indexOf p).1 ∈ primitivePairs X q c := mem_filter.mpr
    ⟨ht, primitive_of_split hu hsf hd' hl he, by rw [he]; exact ho.mul how⟩
  refine mem_sigma.mpr ⟨hprim, mem_filter.mpr ⟨?_, hb, hsf, ?_⟩⟩
  · rw [he]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, (Nat.mul_pos hb' hd').ne'⟩
  · change smallCut X θ < normSq (indexOf p).1 / gnorm p.1
    rw [he, Nat.mul_div_cancel_left _ hb']; exact hd

lemma index_inj {X θ : ℝ} (hx : 1 ≤ X) {q c : ℕ} {p r : GaussianInt × GaussianInt}
    (hp : p ∈ gaussianPairs X θ q c) (hr : r ∈ gaussianPairs X θ q c)
    (he : indexOf p = indexOf r) : p = r := by
  obtain ⟨ht, hb⟩ := mem_sigma.mp (index_mem hx hp)
  obtain ⟨_, hprim, hodd⟩ := mem_filter.mp ht
  have h := primary_factorization hprim hodd (mem_filter.mp hb).1
  apply h.unique
  · exact ⟨(mem_gaussianPairs.mp hp).1, product_agrees hp, rfl⟩
  · rw [he]
    exact ⟨(mem_gaussianPairs.mp hr).1, product_agrees hr, rfl⟩

lemma index_surj {X θ : ℝ} {q c : ℕ} {i : Σ _ : ℕ × ℤ, ℕ} (hi : i ∈ indices X θ q c) :
    ∃ p ∈ gaussianPairs X θ q c, indexOf p = i := by
  rcases i with ⟨t, b⟩
  change Sigma.mk t b ∈ indices X θ q c at hi
  obtain ⟨ht, hb⟩ := mem_sigma.mp hi
  change t ∈ primitivePairs X q c at ht
  change b ∈ active X θ t at hb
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
  refine ⟨p, mem_gaussianPairs.mpr ?_, ?_⟩
  · rw [he, hdot, hb']
    have ho := Nat.odd_mul.mp (he.symm ▸ hodd : Odd (gnorm p.1 * gnorm p.2))
    exact ⟨hw, hb' ▸ ho.1, hsf, hbig, hd ▸ hsmall, hn, hc, hu, hℓ⟩
  · rw [indexOf, hp, coords_gauss, hb']

def bilinear (X θ : ℝ) (q c : ℕ) := ∑ p ∈ gaussianPairs X θ q c,
  Real.log (dot p.1 p.2).toNat * ((moebius (gnorm p.1) : ℝ) * beta (smallCut X θ) (gnorm p.2))

def indexWeight (X θ : ℝ) (i : Σ _ : ℕ × ℤ, ℕ) : ℝ :=
  Real.log i.1.1 * ((moebius i.2 : ℝ) * beta (smallCut X θ) (normSq i.1 / i.2))

lemma secondSum_eq_indices (X θ : ℝ) (q c : ℕ) : secondSum X θ q c =
    ∑ i ∈ indices X θ q c, indexWeight X θ i := by
  rw [secondSum, indices, sum_sigma]
  refine sum_congr rfl fun t _ => ?_
  rw [typeII, mul_sum]
  symm
  refine sum_subset (s₁ := active X θ t) ?_ ?_
  · intro b hb
    obtain ⟨hd, hl, _⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hd, hl⟩
  · intro b hb hnot
    obtain ⟨hd, hl⟩ := mem_filter.mp hb
    by_cases hs : Squarefree b
    · have ht : normSq t / b ≤ smallCut X θ :=
        le_of_not_gt fun h => hnot (mem_filter.mpr ⟨hd, hl, hs, h⟩)
      simp only [indexWeight, beta_zero ht, mul_zero]
    · simp [indexWeight, moebius_eq_zero_of_not_squarefree hs]

theorem secondSum_eq_bilinear {X : ℝ} (hx : 1 ≤ X) (θ : ℝ) (q c : ℕ) :
    secondSum X θ q c = bilinear X θ q c := by
  rw [secondSum_eq_indices, bilinear]
  symm
  refine sum_bij (fun p _ => indexOf p) (fun p hp => index_mem hx hp)
    (fun p hp r hr he => index_inj hx hp hr he) ?_ ?_
  · intro i hi
    obtain ⟨p, hp, he⟩ := index_surj hi
    exact ⟨p, hp, he⟩
  intro p hp
  have hb : 0 < gnorm p.1 := lt_of_le_of_lt (Nat.zero_le _) (mem_gaussianPairs.mp hp).2.2.2.1
  have hd : normSq (indexOf p).1 / (indexOf p).2 = gnorm p.2 := by
    rw [index_norm hp]; exact Nat.mul_div_cancel_left _ hb
  rw [indexWeight, hd, ← product_re]
  rfl

end
end Conjectures.Goldbach.Ogp12FiWeighted_aux
