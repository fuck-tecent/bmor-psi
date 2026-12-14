import Conjectures.Goldbach.OaildTwinRough.Progressions
import Conjectures.Goldbach.OaildTwinRough.Divisor
import Conjectures.Goldbach.OaildTwinRough.Density

namespace Conjectures.Goldbach.OaildTwinRough_aux

open Finset Filter Topology
open scoped Classical
noncomputable section

/- Only the first projection of the project's fixed residue theorem is used. -/
def MayInput : Prop :=
  letI := Classical.propDecidable
  (∀ (a : ℤ), a ≠ 0 →
  ∀ (δ η A : ℝ),
    0 < δ → δ < (1 : ℝ) / 42 →
    0 < η → 2 * δ + η / 2 < min ((1 : ℝ) / 10 - 7 * δ / 5 - η) ((1 : ℝ) / 2 - 19 * δ - η) →
    0 < A →
    ∃ C_may : ℝ, 0 < C_may ∧
      ∀ (x : ℝ), 3 ≤ x →
        (let D₁ : ℝ := x ^ (2 * δ + η / 2);
         let D₂ : ℝ := min (x ^ ((1 : ℝ) / 10 - 7 * δ / 5 - η))
                           (x ^ ((1 : ℝ) / 2 - 19 * δ - η));
         ∑ q ∈ (Finset.Icc 1 ⌊x ^ (((1 : ℝ) / 2) + δ)⌋₊).filter
           (fun q : ℕ =>
             Nat.Coprime q (Int.natAbs a) ∧
             ∃ d ∈ q.divisors, D₁ ≤ (d : ℝ) ∧ (d : ℝ) ≤ D₂),
           |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
               ArithmeticFunction.vonMangoldt n) -
            (1 / (Nat.totient q : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
                ArithmeticFunction.vonMangoldt n)| ≤
         C_may * x / ((Real.log x) ^ A)))

def good (X : ℕ) :=
  (Icc 1 ⌊(X:ℝ) ^ (501/1000:ℝ)⌋₊).filter (fun q : ℕ =>
    q.Coprime 2 ∧ ∃ d ∈ q.divisors, (X:ℝ)^(1/400:ℝ) ≤ (d:ℝ) ∧
      (d:ℝ) ≤ min ((X:ℝ)^(61/625:ℝ)) ((X:ℝ)^(12/25:ℝ)))

lemma convenient_bound (hMay : MayInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (∑ q ∈ good X, |ap X q - (1 / (q.totient:ℝ)) * cop X q|) ≤
        C * X / (Real.log X)^2 := by
  obtain ⟨C,hC,h⟩ := hMay (-2) (by decide) (1/1000) (1/1000) 2 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro X hx
  specialize h X (by exact_mod_cast hx)
  dsimp only at h
  rw [show (2*(1/1000:ℝ)+1/1000/2) = 1/400 by norm_num,
    show (1/10:ℝ)-7*(1/1000)/5-1/1000 = 61/625 by norm_num,
    show (1/2:ℝ)-19*(1/1000)-1/1000 = 12/25 by norm_num,
    show (1/2:ℝ)+1/1000 = 501/1000 by norm_num, Real.rpow_two] at h
  simp only [Nat.floor_natCast, show Int.natAbs (-2) = 2 by decide] at h
  refine le_of_eq_of_le (sum_congr (by rfl) ?_) h
  intro q _
  have hI : Icc 1 X = Ioc 0 X := by ext n; simp; omega
  have hd (n : ℕ) : (q:ℤ) ∣ (n:ℤ) - -2 ↔ q ∣ n+2 := by
    rw [sub_neg_eq_add]
    norm_cast
  simp only [ap, cop, hI, hd]
  congr 6

lemma modulus_data {N X q : ℕ} (hn : N ≤ X) (hX : 1 ≤ X) (hm : q ∈ moduli N) :
    q ∈ Icc 1 X ∧ q.Coprime 2 ∧ (level N:ℝ) ≤ (X:ℝ)^(501/1000:ℝ) := by
  obtain ⟨hd, hq, _⟩ := mem_filter.mp hm
  have hX' : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hd' := (level_upper N).trans
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) (by norm_num))
  have hle : (X:ℝ)^(501/1000:ℝ) ≤ X := by
    simpa using (Real.rpow_le_rpow_of_exponent_le hX' (show (501/1000:ℝ) ≤ 1 by norm_num))
  exact ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hq.le.trans (Nat.cast_le.mp (hd'.trans hle))⟩,
    (P_coprime N).of_dvd_left (Nat.mem_divisors.mp hd).1,hd'⟩

lemma long_convenient {N X q : ℕ} (hn : N ≤ X) (hX : 2 ≤ X)
    (hy : (cut N:ℝ) ≤ (N:ℝ) ^ (26/100:ℝ)) (hm : q ∈ moduli N)
    (hl : ⌊(X:ℝ) ^ (49/100:ℝ)⌋₊ < q) : q ∈ good X := by
  obtain ⟨hmem, ho, hd⟩ := modulus_data hn (by omega) hm
  obtain ⟨hp,hq,ha⟩ := mem_filter.mp hm
  have hpd := (Nat.mem_divisors.mp hp).1
  have hXr : (1:ℝ) < X := by exact_mod_cast hX
  have hx : 0 < (X:ℝ) := by linarith
  have hq' : (X:ℝ)^(49/100:ℝ) < q := Nat.floor_lt (by positivity) |>.mp hl
  have hD : (X:ℝ)^(49/100:ℝ) < level N := hq'.trans (Nat.cast_lt.mpr hq)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hmem).1, Nat.le_floor ((Nat.cast_le.mpr hq.le).trans hd)⟩,
    ho, ?_⟩
  let R := (X:ℝ) ^ (1/200:ℝ)
  let W := (X:ℝ) ^ (2/100:ℝ)
  have hw : W < level N := lt_trans (Real.rpow_lt_rpow_of_exponent_lt hXr (by norm_num : (2/100:ℝ) < 49/100)) hD
  have hprime : ∀ p ∈ q.primeFactors, (p : ℝ) * W < level N := by
    intro p h
    have h' := P_bound (Nat.primeFactors_mono hpd (P_squarefree N).ne_zero h)
    have h'' := (Nat.cast_le (α:=ℝ) |>.mpr h').trans (hy.trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) (by norm_num)))
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h'' (show 0 ≤ W by unfold W; positivity)) ?_
    unfold W
    rw [← Real.rpow_add hx]
    exact lt_trans (Real.rpow_lt_rpow_of_exponent_lt hXr (by norm_num)) hD
  have hlarge : (level N:ℝ) * R ≤ (q:ℝ) * W := by
    refine le_trans (mul_le_mul_of_nonneg_right hd (by unfold R; positivity)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hq'.le (by unfold W; positivity))
    unfold R W
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le hXr.le (by norm_num)
  obtain ⟨d,hdv,hdl,hdu⟩ := divisor_window ((P_squarefree N).squarefree_of_dvd hpd)
    (R:=R) (W:=W) (Real.one_le_rpow hXr.le (by norm_num)) (Real.one_le_rpow hXr.le (by norm_num))
    hw hprime ha hlarge
  refine ⟨d,hdv, le_trans ?_ hdl, hdu.trans ?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le hXr.le (by norm_num)
  · unfold R W
    rw [← Real.rpow_add hx]
    exact le_min (Real.rpow_le_rpow_of_exponent_le hXr.le (by norm_num))
      (Real.rpow_le_rpow_of_exponent_le hXr.le (by norm_num))

end
end Conjectures.Goldbach.OaildTwinRough_aux
