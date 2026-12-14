import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIPhysical

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset ComplexConjugate
open scoped Classical
noncomputable section

-- GridParseval (from Ogp12FiWeighted/GridParseval.lean)

def grid (q : ℕ) : Finset (ℕ × ℕ) := range q ×ˢ range q

def point (q : ℕ) (i : ℕ × ℕ) : ℝ × ℝ := (i.1 / (q : ℝ), i.2 / (q : ℝ))

def sample (f : ℤ × ℤ → ℂ) (t : ℝ × ℝ) : ℂ := fourier f t.1 t.2

def whole (x : ℝ) : Prop := ∃ a : ℤ, x = (a : ℝ)

lemma whole_wave {t : ℝ} : whole t ↔ wave t = 1 := by
  constructor
  · rintro ⟨a, rfl⟩; exact wave_int a
  · intro h
    have he : 4 * |t - round t| ≤ ‖wave t - 1‖ := wave_chord t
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

lemma wave_sub (x y : ℝ) : wave (x - y) = wave x * conj (wave y) := by
  rw [sub_eq_add_neg, wave_add, wave_neg]

def gridWave (i : ℕ × ℕ) (x : ℝ × ℝ) : ℂ := wave (i.1 * x.1 + i.2 * x.2)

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

def gridDFT {ι : Type*} (S : Finset ι) (x : ι → ℝ × ℝ) (A : ι → ℂ) (k : ℕ × ℕ) : ℂ :=
  ∑ i ∈ S, A i * gridWave k (x i)

theorem grid_pairing {ι : Type*} {q : ℕ} {S : Finset ι} {x : ι → ℝ × ℝ}
    (hs : GridSeparated q S x) (A B : ι → ℂ) :
    (∑ k ∈ grid q, gridDFT S x A k * conj (gridDFT S x B k)) =
      (q : ℂ) ^ 2 * ∑ i ∈ S, A i * conj (B i) := by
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
  have h (a b : ℕ) : whole (q * (a / (q : ℝ) - b / (q : ℝ))) :=
    ⟨(a : ℤ) - b, by push_cast; field_simp⟩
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

def sheetDFT (q : ℕ) : (ℕ × ℕ → ℂ) → ℕ × ℕ → ℂ := gridDFT (grid q) (fun j => -point q j)

lemma sheet_parseval {q : ℕ} (hq : 0 < q) (A : ℕ × ℕ → ℂ) :
    (∑ k ∈ grid q, ‖sheetDFT q A k‖ ^ 2) = (q : ℝ) ^ 2 * ∑ i ∈ grid q, ‖A i‖ ^ 2 :=
  grid_parseval (grid_separated hq).neg A

-- GridSamples for fixed FormQuad Q

def scaledSite (m : ℕ) (z : ℤ × ℤ) : ℝ × ℝ := (z.1 / (m : ℝ), z.2 / (m : ℝ))

lemma discQ_coord {a b : ℤ} {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A)
    {Y : ℝ} {z : ℤ × ℤ} (hz : z ∈ discQ A Y) :
    |z.1| ≤ 2 * (⌊Y⌋₊ : ℤ) ∧ |z.2| ≤ 2 * (⌊Y⌋₊ : ℤ) := by
  have h : quadForm A (vec2 z) ≤ (⌊Y⌋₊ : ℤ) := by
    rw [← radForm_int hA]; exact_mod_cast (mem_discQ hA).mp hz
  have hsq : z.1 ^ 2 + z.2 ^ 2 ≤ 2 * (⌊Y⌋₊ : ℤ) := by
    have h1 := isReduced_sq_le hA (vec2 z)
    have h2 : vec2 z 0 ^ 2 + vec2 z 1 ^ 2 ≤ 2 * (⌊Y⌋₊ : ℤ) := by linarith
    simpa [vec2] using h2
  have he (x : ℤ) : |x| ≤ x ^ 2 := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; nlinarith
    · rw [abs_of_nonpos hx]; nlinarith
  exact ⟨by linarith [he z.1, sq_nonneg z.2], by linarith [he z.2, sq_nonneg z.1]⟩

lemma scaled_separated_Q {a b : ℤ} {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A)
    {Y : ℝ} {m : ℕ} (hm : 4 * ⌊Y⌋₊ < m) : GridSeparated m (discQ A Y) (scaledSite m) := by
  have hp : 0 < m := by omega
  have he (x y : ℤ) : whole (m * (x / (m : ℝ) - y / (m : ℝ))) :=
    ⟨x - y, by push_cast; field_simp⟩
  have hinj {x y : ℤ} (hx : |x| ≤ 2 * (⌊Y⌋₊ : ℤ)) (hy : |y| ≤ 2 * (⌊Y⌋₊ : ℤ))
      (h : whole (x / (m : ℝ) - y / (m : ℝ))) : x = y := by
    have hd := Int.modEq_iff_dvd.mp ((whole.div_iff hp).mp h)
    rw [abs_le] at hx hy
    exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))
  intro i hi j hj hij
  exact ⟨he _ _, he _ _, fun h => hij (Prod.ext
    (hinj (discQ_coord hA hi).1 (discQ_coord hA hj).1 h.1)
    (hinj (discQ_coord hA hi).2 (discQ_coord hA hj).2 h.2))⟩

lemma sample_sum {f : ℤ × ℤ → ℂ} {S : Finset (ℤ × ℤ)} (hf : Function.support f ⊆ S)
    (t : ℝ × ℝ) : sample f t = ∑ z ∈ S, f z * wave (phaseDot z t) := by
  apply tsum_eq_sum
  intro z hz
  exact mul_eq_zero_of_left (not_ne_iff.mp fun h => hz (hf h)) _

lemma sample_gridWave (z : ℤ × ℤ) (m : ℕ) (i : ℕ × ℕ) :
    wave (phaseDot z (point m i)) = gridWave i (scaledSite m z) := by
  unfold phaseDot point gridWave scaledSite
  congr 1; dsimp; ring

theorem sample_parseval_Q {a b : ℤ} {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A)
    {f : ℤ × ℤ → ℂ} {Y : ℝ} {m : ℕ} (hm : 4 * ⌊Y⌋₊ < m)
    (hf : Function.support f ⊆ discQ A Y) :
    ∑ k ∈ grid m, ‖sample f (point m k)‖ ^ 2 = (m : ℝ) ^ 2 * ∑' z, ‖f z‖ ^ 2 := by
  have he (k : ℕ × ℕ) : sample f (point m k) = gridDFT (discQ A Y) (scaledSite m) f k := by
    rw [sample_sum hf]; simp only [sample_gridWave, gridDFT]
  simp_rw [he]
  rw [grid_parseval (scaled_separated_Q hA hm), tsum_eq_sum (s := discQ A Y) (fun z hz => ?_)]
  have h : f z = 0 := not_ne_iff.mp fun h => hz (hf h)
  simp [h]

def sheetQ (q : ℕ) (t : ℝ × ℝ) (f : ℤ × ℤ → ℂ) (j : ℕ × ℕ) : ℂ := sample f (t + point q j)

lemma sample_add {f : ℤ × ℤ → ℂ} {S : Finset (ℤ × ℤ)} (hf : Function.support f ⊆ S)
    (q : ℕ) (t : ℝ × ℝ) (j : ℕ × ℕ) : sheetQ q t f j =
      ∑ z ∈ S, (f z * wave (phaseDot z t)) * gridWave j (scaledSite q z) := by
  rw [sheetQ, sample_sum hf]
  refine sum_congr rfl fun z _ => ?_
  have h : phaseDot z (t + point q j) = phaseDot z t + phaseDot z (point q j) := by
    simp only [phaseDot, Prod.fst_add, Prod.snd_add]; ring
  rw [h, wave_add, sample_gridWave, mul_assoc]

lemma wave_switch (i j : ℕ × ℕ) (q : ℕ) :
    gridWave i (-point q j) = gridWave j (-point q i) := by
  unfold gridWave point; congr 1; simp only [Prod.fst_neg, Prod.snd_neg]; ring

lemma sheet_sum_Q {f : ℤ × ℤ → ℂ} {S : Finset (ℤ × ℤ)} (hf : Function.support f ⊆ S)
    (q : ℕ) (t : ℝ × ℝ) (i : ℕ × ℕ) :
    sheetDFT q (sheetQ q t f) i = ∑ z ∈ S, f z * wave (phaseDot z t) *
      ∑ j ∈ grid q, gridWave j (scaledSite q z - point q i) := by
  simp only [sheetDFT, gridDFT, sample_add hf, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, wave_switch, gridWave, gridWave, gridWave, ← wave_add]
  congr 2
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring

lemma maskQ_support {Q : FormQuad} {f : ℤ × ℤ → ℂ} {S : Set (ℤ × ℤ)}
    (hf : Function.support f ⊆ S) (q c : ℕ) (w : ℤ × ℤ) :
    Function.support (maskQ Q q c w f) ⊆ S := fun _ hz => hf (maskQ_ne hz).2

lemma sheet_lock_Q {a b : ℤ} {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A)
    {q : ℕ} (hq : 0 < q) (z : ℤ × ℤ) (i : ℕ × ℕ)
    (hn : (∑ j ∈ grid q, gridWave j (scaledSite q z - point q i)) ≠ 0) :
    Nat.ModEq q (radForm A (liftResidue i)) (radForm A z) := by
  have hp (x : ℤ) (y : ℕ) : whole (q * (x / (q : ℝ) - y / (q : ℝ))) :=
    ⟨x - y, by push_cast; field_simp⟩
  have h : whole (z.1 / (q : ℝ) - i.1 / (q : ℝ)) ∧ whole (z.2 / (q : ℝ) - i.2 / (q : ℝ)) := by
    by_contra hneg
    exact hn (grid_zero (x := scaledSite q z - point q i) (hp _ _) (hp _ _) hneg)
  have h₁ : Int.ModEq q (i.1 : ℤ) z.1 := (whole.div_iff hq).mp (by simpa using h.1)
  have h₂ : Int.ModEq q (i.2 : ℤ) z.2 := (whole.div_iff hq).mp (by simpa using h.2)
  rw [← Int.natCast_modEq_iff, radForm_int hA, radForm_int hA,
    quadForm_expand A hA.sym, quadForm_expand A hA.sym]
  simp only [vec2, liftResidue, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (((h₁.pow 2).mul_left _).add ((h₁.mul_left (2 * A 0 1)).mul h₂)).add ((h₂.pow 2).mul_left _)

abbrev admissibleQ (Q : FormQuad) (q c : ℕ) (w : ℤ × ℤ) (i : ℕ × ℕ) : Prop :=
  Nat.ModEq q (radForm Q.2.1 w * radForm Q.1 (liftResidue i)) c

theorem sheet_mask_Q {a b : ℤ} {Q : FormQuad} (hA : IsReduced a b Q.1)
    {q : ℕ} (hq : 0 < q) (c : ℕ) (w : ℤ × ℤ) (t : ℝ × ℝ)
    {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite) (i : ℕ × ℕ) :
    sheetDFT q (sheetQ q t (maskQ Q q c w f)) i =
      if admissibleQ Q q c w i then sheetDFT q (sheetQ q t f) i else 0 := by
  have hs : Function.support f ⊆ (hf.toFinset : Set (ℤ × ℤ)) := fun _ hz => hf.mem_toFinset.mpr hz
  rw [sheet_sum_Q (maskQ_support hs q c w), sheet_sum_Q hs, ite_sum_zero]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : (∑ j ∈ grid q, gridWave j (scaledSite q z - point q i)) = 0
  · simp [he]
  have hm := (sheet_lock_Q hA hq z i he).mul_left (radForm Q.2.1 w)
  have hiff : radForm Q.2.1 w * radForm Q.1 z % q = c % q ↔ admissibleQ Q q c w i :=
    ⟨fun h => hm.trans h, fun h => hm.symm.trans h⟩
  simp only [maskQ, hiff, ite_mul, zero_mul]

-- DiskSamples for fixed FormQuad Q

def gridDiskIndices (V : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  Icc 1 ⌊V⌋₊ ×ˢ (range (⌊V⌋₊ + 1) ×ˢ range (⌊V⌋₊ + 1))

def gridDiskInterval (D : ℝ) (u a : ℕ) : Set ℝ :=
  Set.Icc (a / (u : ℝ) - D) (a / (u : ℝ) + D)

def gridDiskBox (D : ℝ) (i : ℕ × ℕ × ℕ) : Set (ℝ × ℝ) :=
  gridDiskInterval D i.1 i.2.1 ×ˢ gridDiskInterval D i.1 i.2.2

def gridDiskCover (V D : ℝ) : Set (ℝ × ℝ) :=
  ⋃ i ∈ gridDiskIndices V, gridDiskBox D i

def gridDiskSaving (V D U : ℝ) (f : ℤ × ℤ → ℂ) : Prop :=
  ∀ u : ℕ, 0 < u → (u : ℝ) ≤ V → ∀ r s : ℤ, ∀ x y : ℝ, |x| ≤ D → |y| ≤ D →
    ‖fourier f (r / (u : ℝ) + x) (s / (u : ℝ) + y)‖ ≤ U

lemma gridDiskCover_bound {V D U : ℝ} {f : ℤ × ℤ → ℂ} (hs : gridDiskSaving V D U f)
    {t : ℝ × ℝ} (ht : t ∈ gridDiskCover V D) : ‖sample f t‖ ≤ U := by
  obtain ⟨⟨u, r, s⟩, hi, hbox⟩ := Set.mem_iUnion₂.mp ht
  have hu := mem_Icc.mp (mem_product.mp hi).1
  have hu_pos : 0 < u := hu.1
  have hu_le : (u : ℝ) ≤ V := (Nat.cast_le.mpr hu.2).trans (Nat.floor_le (by
    by_contra hlt
    have hfl : ⌊V⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    omega))
  have hx : |t.1 - r / (u : ℝ)| ≤ D := by
    have := hbox.1; rw [gridDiskInterval, Set.mem_Icc] at this; rw [abs_le]; constructor <;> linarith
  have hy : |t.2 - s / (u : ℝ)| ≤ D := by
    have := hbox.2; rw [gridDiskInterval, Set.mem_Icc] at this; rw [abs_le]; constructor <;> linarith
  have h1 : (r : ℤ) / (u : ℝ) + (t.1 - r / (u : ℝ)) = t.1 := by push_cast; ring
  have h2 : (s : ℤ) / (u : ℝ) + (t.2 - s / (u : ℝ)) = t.2 := by push_cast; ring
  have h := hs u hu_pos hu_le r s (t.1 - r / (u : ℝ)) (t.2 - s / (u : ℝ)) hx hy
  rwa [h1, h2] at h

lemma grid_point {m : ℕ} {j : ℕ × ℕ} (hj : j ∈ grid m) :
    point m j ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  have h {n : ℕ} (hn : n ∈ range m) : (n : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 := by
    have hnm := mem_range.mp hn
    have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    exact ⟨by positivity, (div_le_one hm).mpr (Nat.cast_le.mpr hnm.le)⟩
  exact ⟨h (mem_product.mp hj).1, h (mem_product.mp hj).2⟩

def majorSites (m : ℕ) (V D : ℝ) : Finset (ℕ × ℕ) :=
  (grid m).filter fun i => point m i ∈ gridDiskCover V D

def majorLine (m : ℕ) (D : ℝ) (u a : ℕ) : Finset ℕ :=
  (range m).filter fun i : ℕ => (i : ℝ) / m ∈ gridDiskInterval D u a

private lemma nat_span_card (S : Finset ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ S, ∀ j ∈ S, |(i : ℝ) - (j : ℝ)| ≤ B) : (S.card : ℝ) ≤ B + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  let lo := S.min' hne
  let hi := S.max' hne
  have hsub : S ⊆ Icc lo hi := fun x hx => mem_Icc.mpr ⟨min'_le S x hx, le_max' S x hx⟩
  have hle : lo ≤ hi := min'_le S hi (max'_mem S hne)
  have hdiff : (hi : ℝ) - (lo : ℝ) ≤ B := by
    have h1 := h hi (max'_mem S hne) lo (min'_mem S hne)
    rwa [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))] at h1
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [Nat.card_Icc, Nat.cast_sub (by omega : lo ≤ hi + 1), Nat.cast_add, Nat.cast_one]
  linarith

lemma majorLine_card {m : ℕ} {D : ℝ} (hm : 0 < m) (hd : 0 < D) (hmd : 1 ≤ D * m) (u a : ℕ) :
    ((majorLine m D u a).card : ℝ) ≤ 3 * D * m := by
  let S := majorLine m D u a
  have hm' : (0 : ℝ) < m := by positivity
  have h : (S.card : ℝ) ≤ 2 * D * m + 1 := by
    apply nat_span_card S (by positivity)
    intro i hi j hj
    have hei := (mem_filter.mp hi).2
    have hej := (mem_filter.mp hj).2
    simp only [gridDiskInterval, Set.mem_Icc] at hei hej
    rw [← div_le_iff₀ hm', ← abs_of_pos hm', ← abs_div, sub_div, abs_le]
    constructor <;> linarith
  linarith

lemma majorSites_card {m : ℕ} {V D : ℝ} (hm : 0 < m) (hv : 1 ≤ V) (hd : 0 < D)
    (hmd : 1 ≤ D * m) : ((majorSites m V D).card : ℝ) ≤ 36 * V ^ 3 * D ^ 2 * m ^ 2 := by
  let A := fun i : ℕ × ℕ × ℕ => majorLine m D i.1 i.2.1 ×ˢ majorLine m D i.1 i.2.2
  have hs : majorSites m V D ⊆ (gridDiskIndices V).biUnion A := by
    intro j hj
    obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp hj'
    exact mem_biUnion.mpr ⟨i, hi, mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hj).1, h.1⟩,
      mem_filter.mpr ⟨(mem_product.mp hj).2, h.2⟩⟩⟩
  have hv' : 0 ≤ V := by linarith
  have hcard : ((gridDiskIndices V).card : ℝ) ≤ 4 * V ^ 3 := by
    simp only [gridDiskIndices, card_product, Nat.card_Icc, Nat.add_sub_cancel, card_range, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    rw [show 4 * V ^ 3 = V * (2 * V * (2 * V)) by ring]
    have hl := Nat.floor_le hv'
    gcongr <;> linarith
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ gridDiskIndices V, 3 * D * m * (3 * D * m) := by
      refine sum_le_sum fun i _ => ?_
      rw [show A i = _ ×ˢ _ from rfl, card_product, Nat.cast_mul]
      exact mul_le_mul (majorLine_card hm hd hmd _ _) (majorLine_card hm hd hmd _ _)
        (by positivity) (by positivity)
    _ ≤ 4 * V ^ 3 * (3 * D * m * (3 * D * m)) := by rw [sum_const, nsmul_eq_mul]; gcongr
    _ = _ := by ring

lemma grid_exists_Q (Qset : Finset ℕ) (hq : ∀ q ∈ Qset, 0 < q) (Y : ℝ) {D : ℝ} (hd : 0 < D) :
    ∃ m : ℕ, 4 * ⌊Y⌋₊ < m ∧ 1 ≤ D * m ∧ ∀ q ∈ Qset, q ∣ m := by
  let L := 4 * ⌊Y⌋₊ + ⌈1 / D⌉₊ + 1
  let M := ∏ q ∈ Qset, q
  have hm : 0 < M := prod_pos hq
  have hL := Nat.le_mul_of_pos_right L hm
  refine ⟨L * M, (by unfold L at *; omega), ?_, fun q h => dvd_mul_of_dvd_right (dvd_prod_of_mem _ h) _⟩
  rw [mul_comm, ← div_le_iff₀ hd]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((by unfold L; omega : ⌈1 / D⌉₊ ≤ L).trans hL))

theorem sampled_major_Q {m : ℕ} {V D U : ℝ} (hm : 0 < m) (hv : 1 ≤ V) (hd : 0 < D)
    (hmd : 1 ≤ D * m) {f : ℤ × ℤ → ℂ} (hs : gridDiskSaving V D U f) :
    ∑ j ∈ majorSites m V D, ‖sample f (point m j)‖ ^ 2 ≤
      (m : ℝ) ^ 2 * (36 * V ^ 3 * D ^ 2 * U ^ 2) := by
  calc
    _ ≤ ∑ _j ∈ majorSites m V D, U ^ 2 := sum_le_sum fun _ hj =>
      pow_le_pow_left₀ (norm_nonneg _) (gridDiskCover_bound hs (mem_filter.mp hj).2) 2
    _ ≤ 36 * V ^ 3 * D ^ 2 * m ^ 2 * U ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (majorSites_card hm hv hd hmd) (sq_nonneg _)
    _ = _ := by ring

def mobiusBandQ (a b : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ) (oddOnly : Bool)
    (lower upper : ℕ) (z : ℤ × ℤ) : ℂ :=
  let n := radForm A z
  if (oddOnly = true → Odd n ∧ n.Coprime (a * b)) ∧ lower < n ∧ n ≤ upper
  then (ArithmeticFunction.moebius n : ℂ) else 0

lemma mobiusBandQ_bound (a b : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ) (oddOnly : Bool)
    (lower upper : ℕ) (z : ℤ × ℤ) : ‖mobiusBandQ a b A oddOnly lower upper z‖ ≤ 1 := by
  unfold mobiusBandQ; dsimp only
  split
  · rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := radForm A z)
  · simp

lemma band_support_discQ {a b : ℕ} {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A)
    {Y : ℝ} (oddOnly : Bool) (lower : ℕ) {upper : ℕ} (hy : (upper : ℝ) ≤ Y) :
    Function.support (mobiusBandQ a b A oddOnly lower upper) ⊆ discQ A Y := by
  intro z hz
  rw [Function.mem_support, mobiusBandQ] at hz
  split at hz
  next h => exact (mem_discQ hA).mpr (h.2.2.trans (Nat.le_floor hy))
  next => exact (hz rfl).elim

theorem band_energy_Q {a b : ℕ} {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A)
    (oddOnly : Bool) (lower upper : ℕ) :
    (∑' z, ‖mobiusBandQ a b A oddOnly lower upper z‖ ^ 2) ≤ 18 * (upper : ℝ) + 1 := by
  let R := ⌊Real.sqrt (2 * (upper : ℝ))⌋₊
  let S := Icc (-(R : ℤ)) (R : ℤ) ×ˢ Icc (-(R : ℤ)) (R : ℤ)
  have hs (z : ℤ × ℤ) (hz : z ∉ S) : ‖mobiusBandQ a b A oddOnly lower upper z‖ ^ 2 = 0 := by
    have h : mobiusBandQ a b A oddOnly lower upper z = 0 := by
      unfold mobiusBandQ; dsimp only; split
      next hh =>
        exfalso; apply hz
        have hq : quadForm A (vec2 z) ≤ (upper : ℤ) := by
          rw [← radForm_int hA]; exact_mod_cast hh.2.2
        have hsq : z.1 ^ 2 + z.2 ^ 2 ≤ 2 * (upper : ℤ) := by
          have h1 := isReduced_sq_le hA (vec2 z)
          have h2 : vec2 z 0 ^ 2 + vec2 z 1 ^ 2 ≤ 2 * (upper : ℤ) := by linarith
          simpa [vec2] using h2
        have hw1 : z.1.natAbs ≤ R := by
          refine Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr ?_)
          have hnat : ((z.1.natAbs : ℕ) : ℝ) ^ 2 = (z.1 : ℝ) ^ 2 := by
            rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
          rw [hnat]
          have : z.1 ^ 2 ≤ 2 * (upper : ℤ) := by nlinarith [sq_nonneg z.2]
          exact_mod_cast this
        have hw2 : z.2.natAbs ≤ R := by
          refine Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr ?_)
          have hnat : ((z.2.natAbs : ℕ) : ℝ) ^ 2 = (z.2 : ℝ) ^ 2 := by
            rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
          rw [hnat]
          have : z.2 ^ 2 ≤ 2 * (upper : ℤ) := by nlinarith [sq_nonneg z.1]
          exact_mod_cast this
        exact mem_product.mpr ⟨mem_Icc.mpr (by omega), mem_Icc.mpr (by omega)⟩
      next => rfl
    simp [h]
  rw [tsum_eq_sum hs]
  refine (sum_le_sum fun z _ => pow_le_one₀ (norm_nonneg _) (mobiusBandQ_bound a b A oddOnly lower upper z)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one, card_product, Int.card_Icc]
  have hcard : ((((R : ℤ) + 1 - -(R : ℤ)).toNat) : ℝ) = 2 * (R : ℝ) + 1 := by
    have : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
    rw [this]; push_cast; ring
  rw [Nat.cast_mul, hcard]
  have hR : (R : ℝ) ≤ Real.sqrt (2 * (upper : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
  have hsq : Real.sqrt (2 * (upper : ℝ)) * Real.sqrt (2 * (upper : ℝ)) = 2 * (upper : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  rcases Nat.eq_zero_or_pos upper with rfl | hup
  · have hR0 : R = 0 := by simp [R]
    simp [hR0]
  · have h1 : (1 : ℝ) ≤ Real.sqrt (2 * (upper : ℝ)) :=
      (Real.le_sqrt zero_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 ≤ 2 * upper))
    nlinarith

-- LineSpectrum for fixed FormQuad Q

def lineArgQ (C : Matrix (Fin 2) (Fin 2) ℤ) (q : ℕ) (w : ℤ × ℤ) (t : ℝ × ℝ) : ℝ :=
  -((q : ℝ) * phaseDot (turnQ C w) t)

def responseQ (C : Matrix (Fin 2) (Fin 2) ℤ) (q : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) (t : ℝ × ℝ) : ℝ :=
  ‖multiplier p (lineArgQ C q w t)‖ ^ 2

lemma responseQ_le {b : ℕ} {Q : FormQuad} {X : ℝ} {q : ℕ} {w : ℤ × ℤ} {p : ℤ → ℂ}
    (hp : NormalKernelQ b Q X q w p) (t : ℝ × ℝ) :
    responseQ Q.2.2.2 q w p t ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (multiplier_norm_Q hp _)

lemma responseQ_sheet (C : Matrix (Fin 2) (Fin 2) ℤ) {q : ℕ} (hq : 0 < q) (w : ℤ × ℤ)
    (p : ℤ → ℂ) (t : ℝ × ℝ) (i : ℕ × ℕ) :
    responseQ C q w p (t + point q i) = responseQ C q w p t := by
  have he (k : ℤ) : (k : ℝ) * lineArgQ C q w (t + point q i) = (k : ℝ) * lineArgQ C q w t +
      ↑(-k * ((turnQ C w).1 * (i.1 : ℤ) + (turnQ C w).2 * (i.2 : ℤ))) := by
    simp only [lineArgQ, phaseDot, point, Prod.fst_add, Prod.snd_add]
    push_cast; field_simp; ring
  simp only [responseQ, multiplier, he, wave_add, wave_int, mul_one]

lemma shifted_wave_Q (C : Matrix (Fin 2) (Fin 2) ℤ) (q : ℕ) (w : ℤ × ℤ) (t : ℝ × ℝ)
    (k : ℤ) (z : ℤ × ℤ) :
    wave (phaseDot z t) = wave (k * lineArgQ C q w t) * wave (phaseDot (shiftQ C q w k z) t) := by
  rw [← wave_add]; congr 1
  simp only [lineArgQ, shiftQ, phaseDot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

lemma sample_summable {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite) (t : ℝ × ℝ) :
    Summable fun z => f z * wave (phaseDot z t) := by
  apply summable_of_ne_finset_zero (s := hf.toFinset)
  intro z hz
  exact mul_eq_zero_of_left (not_ne_iff.mp fun h => hz (hf.mem_toFinset.mpr h)) _

theorem sample_line_Q (C : Matrix (Fin 2) (Fin 2) ℤ) (q : ℕ) (w : ℤ × ℤ) {p : ℤ → ℂ}
    (hp : (Function.support p).Finite) {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite)
    (t : ℝ × ℝ) :
    sample (lineOpQ C q w p f) t = multiplier p (lineArgQ C q w t) * sample f t := by
  let K := hp.toFinset
  let F (z : ℤ × ℤ) := f z * wave (phaseDot z t)
  let P (k : ℤ) := p k * wave (k * lineArgQ C q w t)
  have hp₀ (k : ℤ) (hk : k ∉ K) : p k = 0 := not_ne_iff.mp fun h => hk (hp.mem_toFinset.mpr h)
  have he (z : ℤ × ℤ) : lineOpQ C q w p f z * wave (phaseDot z t) =
      ∑ k ∈ K, P k * F (shiftQ C q w k z) := by
    rw [lineOpQ, tsum_eq_sum (s := K) (fun k hk => by rw [hp₀ k hk, zero_mul]), sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [shifted_wave_Q C q w t k z]; unfold P F; ring
  have hfin : ∀ k ∈ K, Summable fun z => P k * F (shiftQ C q w k z) := fun k _ =>
    ((sample_summable hf t).comp_injective
      (Equiv.addRight ((k * (q : ℤ)) • turnQ C w)).injective).mul_left _
  change (∑' z, lineOpQ C q w p f z * wave (phaseDot z t)) = (∑' k, P k) * ∑' z, F z
  simp_rw [he]
  rw [Summable.tsum_finsetSum hfin, tsum_eq_sum (s := K) (fun k hk => by unfold P; rw [hp₀ k hk, zero_mul]),
    sum_mul]
  exact sum_congr rfl fun k _ => by
    rw [tsum_mul_left]
    exact congrArg (P k * ·) ((Equiv.addRight ((k * (q : ℤ)) • turnQ C w)).tsum_eq F)

lemma dual_multiplier (p : ℤ → ℂ) (s : ℝ) : multiplier (dualKernel p) s = conj (multiplier p s) := by
  rw [multiplier, multiplier, ← (Equiv.neg ℤ).tsum_eq, starRingEnd_apply, tsum_star]
  refine tsum_congr fun k => ?_
  simp [dualKernel, ← wave_neg, mul_comm]

lemma line_finite_Q (C : Matrix (Fin 2) (Fin 2) ℤ) {p : ℤ → ℂ} (hp : (Function.support p).Finite)
    {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite) (q : ℕ) (w : ℤ × ℤ) :
    (Function.support (lineOpQ C q w p f)).Finite := by
  apply (hp.biUnion (fun k _ => hf.preimage
    (Equiv.addRight ((k * (q : ℤ)) • turnQ C w)).injective.injOn)).subset
  intro z hz
  have hex : ∃ k, p k * f (shiftQ C q w k z) ≠ 0 := by
    by_contra! h; exact hz (by simp [lineOpQ, h])
  obtain ⟨k, hk⟩ := hex
  exact Set.mem_iUnion₂.mpr ⟨k, (mul_ne_zero_iff.mp hk).1, (mul_ne_zero_iff.mp hk).2⟩

theorem sample_gram_Q {b : ℕ} {Q : FormQuad} {X : ℝ} {q : ℕ} (c : ℕ) {w : ℤ × ℤ} {p : ℤ → ℂ}
    (hp : NormalKernelQ b Q X q w p) {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite)
    (t : ℝ × ℝ) :
    sample (gramQ Q q c w p f) t = responseQ Q.2.2.2 q w p t * sample (maskQ Q q c w f) t := by
  have hm : (Function.support (maskQ Q q c w f)).Finite :=
    hf.subset (maskQ_support Set.Subset.rfl q c w)
  rw [gramQ, sample_line_Q Q.2.2.2 q w (dual_normal_Q hp).1.1 (line_finite_Q Q.2.2.2 hp.1.1 hm q w),
    sample_line_Q Q.2.2.2 q w hp.1.1 hm, dual_multiplier, ← mul_assoc, mul_comm (conj _),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, responseQ]

theorem sample_aggregate_Q {b : ℕ} {Q : FormQuad} {X : ℝ} {Qset : Finset ℕ} (c : ℕ → ℕ)
    {w : ℤ × ℤ} {p : ℕ → ℤ × ℤ → ℤ → ℂ} (hp : ∀ q ∈ Qset, NormalKernelQ b Q X q w (p q w))
    {f : ℤ × ℤ → ℤ × ℤ → ℂ} (hf : (Function.support (f w)).Finite) (t : ℝ × ℝ) :
    sample (aggregateQ Q Qset c p f w) t =
      ∑ q ∈ Qset, (responseQ Q.2.2.2 q w (p q w) t : ℂ) * sample (maskQ Q q (c q) w (f w)) t := by
  let G := fun q => gramQ Q q (c q) w (p q w) (f w)
  have hg (q : ℕ) (hq : q ∈ Qset) : (Function.support (G q)).Finite := by
    have hm : (Function.support (maskQ Q q (c q) w (f w))).Finite :=
      hf.subset (maskQ_support Set.Subset.rfl q (c q) w)
    exact line_finite_Q Q.2.2.2 (dual_normal_Q (hp q hq)).1.1
      (line_finite_Q Q.2.2.2 (hp q hq).1.1 hm q w) q w
  change (∑' z, (∑ q ∈ Qset, G q z) * wave (phaseDot z t)) = _
  simp_rw [sum_mul]
  rw [Summable.tsum_finsetSum (fun q hq => sample_summable (hg q hq) t)]
  exact sum_congr rfl fun q hq => sample_gram_Q (c q) (hp q hq) hf t

def packetEnergyQ (Q : FormQuad) (q c : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) (f : ℤ × ℤ → ℂ) : ℝ :=
  ∑' z, ‖lineOpQ Q.2.2.2 q w p (maskQ Q q c w f) z‖ ^ 2

lemma energy_packet_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X : ℝ} (hx : 1 ≤ X) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) {w : ℤ × ℤ} (hw : 0 < radForm Q.2.1 w)
    {p : ℤ → ℂ} (hp : KernelQ b Q X q w p) :
    energyQ a b Q X q c w p = packetEnergyQ Q q c w p (amplitudeQ a b Q X w) :=
  (energyQ_eq ha hb hab hA hB hQ hx hq c hw hp).symm

lemma bounded_support_Q {a b : ℤ} {Q : FormQuad} (hA : IsReduced a b Q.1)
    {q c : ℕ} {w : ℤ × ℤ} {Y : ℝ} (hw : 0 < radForm Q.2.1 w) {f : ℤ × ℤ → ℂ}
    (hf : boundedMaskQ Q Y q c w f) : Function.support f ⊆ discQ Q.1 Y := by
  intro z hz
  apply (mem_discQ hA).mpr
  exact (Nat.le_mul_of_pos_left _ hw).trans (Nat.le_floor (by rw [Nat.cast_mul]; exact (hf.2 z hz).1))

theorem packet_samples_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X : ℝ} {q m : ℕ} (c : ℕ) {w : ℤ × ℤ} (hw : 0 < radForm Q.2.1 w)
    {p : ℤ → ℂ} (hp : NormalKernelQ b Q X q w p)
    {f : ℤ × ℤ → ℂ} (hf : boundedMaskQ Q X q c w (maskQ Q q c w f))
    (hm : 4 * ⌊4 * X⌋₊ < m) :
    (m : ℝ) ^ 2 * packetEnergyQ Q q c w p f =
      ∑ j ∈ grid m, responseQ Q.2.2.2 q w p (point m j) * ‖sample (maskQ Q q c w f) (point m j)‖ ^ 2 := by
  have hb' := bounded_line_Q ha hb hab hA hB hQ hp hf
  rw [show 2 * X + 2 * X = 4 * X by ring] at hb'
  have hfin := (discQ Q.1 X).finite_toSet.subset (bounded_support_Q hA hw hf)
  rw [packetEnergyQ, ← sample_parseval_Q hA hm (bounded_support_Q hA hw hb')]
  exact sum_congr rfl fun j _ => by
    rw [sample_line_Q Q.2.2.2 q w hp.1.1 hfin, norm_mul, mul_pow, responseQ]

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
