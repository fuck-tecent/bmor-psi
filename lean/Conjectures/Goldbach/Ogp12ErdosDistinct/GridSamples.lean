import Conjectures.Goldbach.Ogp12ErdosDistinct.GridParseval

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset ComplexConjugate
noncomputable section

def scaledSite (m : ℕ) (z : ℤ × ℤ) : ℝ × ℝ := (z.1 / (m : ℝ), z.2 / (m : ℝ))

lemma disc_coord {Y : ℝ} {z : ℤ × ℤ} (hz : z ∈ disc Y) :
    |z.1| ≤ (⌊Y⌋₊ : ℤ) ∧ |z.2| ≤ (⌊Y⌋₊ : ℤ) := by
  have h : (rad z : ℤ) ≤ ⌊Y⌋₊ := by exact_mod_cast mem_disc.mp hz
  rw [rad_int] at h
  have he (a : ℤ) : |a| ≤ a ^ 2 := by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]; nlinarith
    · rw [abs_of_nonpos ha]; nlinarith
  exact ⟨by linarith [he z.1, sq_nonneg z.2], by linarith [he z.2, sq_nonneg z.1]⟩

lemma scaled_separated {Y : ℝ} {m : ℕ} (hm : 2 * ⌊Y⌋₊ < m) : GridSeparated m (disc Y) (scaledSite m) := by
  have hp : 0 < m := by omega
  have he (a b : ℤ) : whole (m * (a / (m : ℝ) - b / (m : ℝ))) := by
    exact ⟨a - b, by push_cast; field_simp⟩
  have hinj {a b : ℤ} (ha : |a| ≤ (⌊Y⌋₊ : ℤ)) (hb : |b| ≤ (⌊Y⌋₊ : ℤ))
      (h : whole (a / (m : ℝ) - b / (m : ℝ))) : a = b := by
    have hd := Int.modEq_iff_dvd.mp ((whole.div_iff hp).mp h)
    rw [abs_le] at ha hb
    exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))
  intro i hi j hj hij
  exact ⟨he _ _, he _ _, fun h => hij (Prod.ext
    (hinj (disc_coord hi).1 (disc_coord hj).1 h.1) (hinj (disc_coord hi).2 (disc_coord hj).2 h.2))⟩

lemma sample_sum {f : ℤ × ℤ → ℂ} {S : Finset (ℤ × ℤ)} (hf : Function.support f ⊆ S)
    (t : ℝ × ℝ) : sample f t = ∑ z ∈ S, f z * wave (phaseDot z t) := by
  apply tsum_eq_sum
  intro z hz
  exact mul_eq_zero_of_left (not_ne_iff.mp fun h => hz (hf h)) _

lemma sample_gridWave (z : ℤ × ℤ) (m : ℕ) (i : ℕ × ℕ) :
    wave (phaseDot z (point m i)) = gridWave i (scaledSite m z) := by
  unfold phaseDot point gridWave scaledSite
  congr 1; dsimp; ring

theorem sample_parseval {f : ℤ × ℤ → ℂ} {Y : ℝ} {m : ℕ} (hm : 2 * ⌊Y⌋₊ < m)
    (hf : Function.support f ⊆ disc Y) :
    ∑ k ∈ grid m, ‖sample f (point m k)‖ ^ 2 = (m : ℝ) ^ 2 * ∑' z, ‖f z‖ ^ 2 := by
  have he (k : ℕ × ℕ) : sample f (point m k) = gridDFT (disc Y) (scaledSite m) f k := by
    rw [sample_sum hf]; simp only [sample_gridWave, gridDFT]
  simp_rw [he]
  rw [grid_parseval (scaled_separated hm), tsum_eq_sum (s := disc Y) (fun z hz => ?_)]
  have h : f z = 0 := not_ne_iff.mp fun h => hz (hf h)
  simp [h]

def sheet (q : ℕ) (t : ℝ × ℝ) (f : ℤ × ℤ → ℂ) (j : ℕ × ℕ) := sample f (t + point q j)

lemma sample_add {f : ℤ × ℤ → ℂ} {S : Finset (ℤ × ℤ)} (hf : Function.support f ⊆ S)
    (q : ℕ) (t : ℝ × ℝ) (j : ℕ × ℕ) : sheet q t f j =
      ∑ z ∈ S, (f z * wave (phaseDot z t)) * gridWave j (scaledSite q z) := by
  rw [sheet, sample_sum hf]
  refine sum_congr rfl fun z _ => ?_
  have h : phaseDot z (t + point q j) = phaseDot z t + phaseDot z (point q j) := by
    simp only [phaseDot, Prod.fst_add, Prod.snd_add]; ring
  rw [h, wave_add, sample_gridWave, mul_assoc]

lemma wave_switch (i j : ℕ × ℕ) (q : ℕ) :
    gridWave i (-point q j) = gridWave j (-point q i) := by
  unfold gridWave point; congr 1; simp only [Prod.fst_neg, Prod.snd_neg]; ring

lemma sheet_sum {f : ℤ × ℤ → ℂ} {S : Finset (ℤ × ℤ)} (hf : Function.support f ⊆ S)
    (q : ℕ) (t : ℝ × ℝ) (i : ℕ × ℕ) :
    sheetDFT q (sheet q t f) i = ∑ z ∈ S, f z * wave (phaseDot z t) *
      ∑ j ∈ grid q, gridWave j (scaledSite q z - point q i) := by
  simp only [sheetDFT, gridDFT, sample_add hf, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, wave_switch, gridWave, gridWave, gridWave, ← wave_add]
  congr 2
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring

lemma mask_support {f : ℤ × ℤ → ℂ} {S : Set (ℤ × ℤ)} (hf : Function.support f ⊆ S)
    (q c : ℕ) (w : ℤ × ℤ) : Function.support (mask q c w f) ⊆ S := fun _ hz => hf (mask_ne hz).2

lemma rad_lift (i : ℕ × ℕ) : rad (liftResidue i) = form i.1 i.2 := by
  apply Int.natCast_inj.mp; rw [rad_int]; simp [liftResidue, form]

lemma sheet_lock {q : ℕ} (hq : 0 < q) (z : ℤ × ℤ) (i : ℕ × ℕ)
    (hn : (∑ j ∈ grid q, gridWave j (scaledSite q z - point q i)) ≠ 0) :
    Nat.ModEq q (form i.1 i.2) (rad z) := by
  have hp (a : ℤ) (b : ℕ) : whole (q * (a / (q : ℝ) - b / (q : ℝ))) := by
    exact ⟨a - b, by push_cast; field_simp⟩
  have h : whole (z.1 / (q : ℝ) - i.1 / (q : ℝ)) ∧ whole (z.2 / (q : ℝ) - i.2 / (q : ℝ)) := by
    by_contra hneg
    exact hn (grid_zero (x := scaledSite q z - point q i) (hp _ _) (hp _ _) hneg)
  have h₁ : Int.ModEq q (i.1 : ℤ) z.1 := (whole.div_iff hq).mp (by simpa using h.1)
  have h₂ : Int.ModEq q (i.2 : ℤ) z.2 := (whole.div_iff hq).mp (by simpa using h.2)
  rw [← Int.natCast_modEq_iff, rad_int]
  simpa only [form, one_mul, Nat.cast_add, Nat.cast_pow] using (h₁.pow 2).add (h₂.pow 2)

abbrev admissible (q c : ℕ) (w : ℤ × ℤ) (i : ℕ × ℕ) := Nat.ModEq q (rad w * form i.1 i.2) c

theorem sheet_mask {q : ℕ} (hq : 0 < q) (c : ℕ) (w : ℤ × ℤ) (t : ℝ × ℝ)
    {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite) (i : ℕ × ℕ) :
    sheetDFT q (sheet q t (mask q c w f)) i =
      if admissible q c w i then sheetDFT q (sheet q t f) i else 0 := by
  have hs : Function.support f ⊆ (hf.toFinset : Set (ℤ × ℤ)) := fun _ hz => hf.mem_toFinset.mpr hz
  rw [sheet_sum (mask_support hs q c w), sheet_sum hs, ite_sum_zero]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : (∑ j ∈ grid q, gridWave j (scaledSite q z - point q i)) = 0
  · simp [he]
  have hm := (sheet_lock hq z i he).mul_left (rad w)
  have hiff : rad w * rad z % q = c % q ↔ admissible q c w i :=
    ⟨fun h => hm.trans h, fun h => hm.symm.trans h⟩
  simp only [mask, hiff, ite_mul, zero_mul]

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
