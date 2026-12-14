import Conjectures.Goldbach.Ogp12ErdosDistinct.Kernels

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset ComplexConjugate
noncomputable section

def grid (q : ℕ) := range q ×ˢ range q

def point (q : ℕ) (i : ℕ × ℕ) : ℝ × ℝ := (i.1 / (q : ℝ), i.2 / (q : ℝ))

def phaseDot (z : ℤ × ℤ) (t : ℝ × ℝ) := z.1 * t.1 + z.2 * t.2

def sample (f : ℤ × ℤ → ℂ) (t : ℝ × ℝ) := fourier f t.1 t.2

def whole (x : ℝ) : Prop := ∃ a : ℤ, x = (a : ℝ)

lemma whole_wave {t : ℝ} : whole t ↔ wave t = 1 := by
  constructor
  · rintro ⟨a, rfl⟩; exact wave_integer a
  · intro h
    have he : 4 * |t - round t| ≤ ‖wave t - 1‖ := B3.chord t
    rw [h, sub_self, norm_zero] at he
    exact ⟨round t, sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (t - round t)]))⟩

lemma whole.div_iff {q : ℕ} (hq : 0 < q) {a b : ℤ} :
    whole ((a : ℝ) / q - b / (q : ℝ)) ↔ Int.ModEq q b a := by
  rw [← sub_div, Int.modEq_iff_dvd]
  have hp : (q : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [div_eq_iff hp, mul_comm] at hm
    exact_mod_cast hm
  · rintro ⟨m, hm⟩
    refine ⟨m, (div_eq_iff hp).mpr ?_⟩
    rw [mul_comm]; exact_mod_cast hm

lemma whole.neg_iff {x : ℝ} : whole (-x) ↔ whole x := by
  constructor
  · rintro ⟨m, h⟩; exact ⟨-m, by rw [Int.cast_neg, ← h, neg_neg]⟩
  · rintro ⟨m, rfl⟩; exact ⟨-m, by rw [Int.cast_neg]⟩

lemma whole.sub {x y : ℝ} (hx : whole x) (hy : whole y) : whole (x - y) := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact ⟨m - n, by push_cast; rfl⟩

lemma wave_neg (t : ℝ) : wave (-t) = conj (wave t) := by
  unfold wave; rw [← Complex.exp_conj]; congr 1; simp [map_ofNat, mul_left_comm, mul_comm]

lemma wave_sub (x y : ℝ) : wave (x - y) = wave x * conj (wave y) := by
  rw [sub_eq_add_neg, wave_add, wave_neg]

def gridWave (i : ℕ × ℕ) (x : ℝ × ℝ) := wave (i.1 * x.1 + i.2 * x.2)

lemma geom_whole {q : ℕ} {t : ℝ} (ht : whole (q * t)) (hn : ¬ whole t) :
    (∑ j ∈ range q, wave (j * t)) = 0 := by
  simp_rw [wave_power]
  rw [geom_sum_eq (mt whole_wave.mpr hn), ← wave_power, whole_wave.mp ht, sub_self, zero_div]

lemma grid_zero {q : ℕ} {x : ℝ × ℝ} (hx : whole (q * x.1)) (hy : whole (q * x.2))
    (h : ¬ (whole x.1 ∧ whole x.2)) : ∑ i ∈ grid q, gridWave i x = 0 := by
  simp only [grid, sum_product, gridWave, wave_add, ← mul_sum, ← sum_mul]
  by_cases h₁ : whole x.1
  · rw [geom_whole hy (fun h₂ => h ⟨h₁, h₂⟩), mul_zero]
  · rw [geom_whole hx h₁, zero_mul]

def GridSeparated {ι : Type*} (q : ℕ) (S : Finset ι) (x : ι → ℝ × ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    whole (q * ((x i).1 - (x j).1)) ∧ whole (q * ((x i).2 - (x j).2)) ∧
      ¬ (whole ((x i).1 - (x j).1) ∧ whole ((x i).2 - (x j).2))

lemma grid_orthogonal {ι : Type*} [DecidableEq ι] {q : ℕ} {S : Finset ι} {x : ι → ℝ × ℝ}
    (hs : GridSeparated q S x) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    ∑ k ∈ grid q, gridWave k (x i) * conj (gridWave k (x j)) = if i = j then (q : ℂ) ^ 2 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [gridWave, Complex.mul_conj, Complex.normSq_eq_norm_sq, wave_unit,
      Complex.ofReal_one, sum_const, nsmul_eq_mul, mul_one, grid, card_product, card_range,
      Nat.cast_mul, sq, ↓reduceIte]
  · obtain ⟨hx, hy, hn⟩ := hs i hi j hj h
    rw [ite_eq_right h]
    refine Eq.trans ?_ (grid_zero (q := q) (x := x i - x j) hx hy hn)
    refine sum_congr rfl fun k _ => ?_
    simp only [gridWave, ← wave_sub, Prod.fst_sub, Prod.snd_sub, mul_sub, sub_add_sub_comm]

def gridDFT {ι : Type*} (S : Finset ι) (x : ι → ℝ × ℝ) (A : ι → ℂ) (k : ℕ × ℕ) :=
  ∑ i ∈ S, A i * gridWave k (x i)

theorem grid_pairing {ι : Type*} {q : ℕ} {S : Finset ι} {x : ι → ℝ × ℝ}
    (hs : GridSeparated q S x) (A B : ι → ℂ) :
    (∑ k ∈ grid q, gridDFT S x A k * conj (gridDFT S x B k)) =
      (q : ℂ) ^ 2 * ∑ i ∈ S, A i * conj (B i) := by
  classical
  simp only [gridDFT, map_sum, map_mul]
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, sum_eq_single_of_mem i hi]
  · have h := grid_orthogonal hs hi hi
    rw [ite_eq_left rfl] at h
    rw [← h, sum_mul]
    exact sum_congr rfl fun k _ => by ring
  · intro j hj hne
    have h := grid_orthogonal hs hj hi
    rw [ite_eq_right hne] at h
    rw [← zero_mul (A j * conj (B i)), ← h, sum_mul]
    exact sum_congr rfl fun k _ => by ring

theorem grid_parseval {ι : Type*} {q : ℕ} {S : Finset ι} {x : ι → ℝ × ℝ}
    (hs : GridSeparated q S x) (A : ι → ℂ) :
    (∑ k ∈ grid q, ‖gridDFT S x A k‖ ^ 2) = (q : ℝ) ^ 2 * ∑ i ∈ S, ‖A i‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
    Complex.mul_conj, Complex.normSq_eq_norm_sq] using grid_pairing hs A A

lemma grid_separated {q : ℕ} (hq : 0 < q) : GridSeparated q (grid q) (point q) := by
  intro i hi j hj hne
  have h (a b : ℕ) : whole (q * (a / (q : ℝ) - b / (q : ℝ))) := by
    exact ⟨(a : ℤ) - b, by push_cast; field_simp⟩
  refine ⟨h _ _, h _ _, ?_⟩
  have heq {a b : ℕ} (ha : a ∈ range q) (hb : b ∈ range q)
      (he : whole (a / (q : ℝ) - b / (q : ℝ))) : a = b := by
    have he' : Int.ModEq q (b : ℤ) a := (whole.div_iff hq).mp (by simpa using he)
    exact (Int.natCast_modEq_iff.mp he').symm.eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  exact fun hh => hne (Prod.ext (heq (mem_product.mp hi).1 (mem_product.mp hj).1 hh.1)
    (heq (mem_product.mp hi).2 (mem_product.mp hj).2 hh.2))

lemma GridSeparated.neg {ι : Type*} {q : ℕ} {S : Finset ι} {x : ι → ℝ × ℝ}
    (hs : GridSeparated q S x) : GridSeparated q S (fun i => -x i) := by
  intro i hi j hj hne
  simpa only [Prod.fst_neg, Prod.snd_neg, neg_sub_neg] using hs j hj i hi hne.symm

def sheetDFT (q : ℕ) := gridDFT (grid q) (fun j => -point q j)

lemma sheet_parseval {q : ℕ} (hq : 0 < q) (A : ℕ × ℕ → ℂ) :
    (∑ k ∈ grid q, ‖sheetDFT q A k‖ ^ 2) = (q : ℝ) ^ 2 * ∑ i ∈ grid q, ‖A i‖ ^ 2 :=
  grid_parseval (grid_separated hq).neg A

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
