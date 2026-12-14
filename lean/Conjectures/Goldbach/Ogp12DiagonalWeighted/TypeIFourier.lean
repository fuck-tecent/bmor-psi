import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIVariation

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
open Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares
noncomputable section

def rowShift (q d : ℕ) (x : ℝ) : ℝ := x / (q * (d : ℝ))

def fourierCost (q T Y : ℕ) (L : ℝ) : ℝ := 20 * L * Y / (q * (T : ℝ))

def angleTerm (q : ℕ) (t : ℕ → ℝ) (z : ℝ) (amp : ℤ → ℂ) (u : ℂ) (d : ℕ) (h : ℤ) (n : ℕ) : ℂ :=
  (Real.log n : ℂ) * amp h * (ePhase (h * (rowShift q d (t n) + z)) - u)

lemma phase_move {q T Y : ℕ} (_hq : 0 < q) (_ht : 0 < T) {L : ℝ} (hl : 0 ≤ L)
    {n : ℕ} (hn : |Real.log n| ≤ L) {h : ℤ} {amp : ℂ} (hamp : ‖amp‖ * |(h : ℝ)| ≤ 1)
    {x y : ℝ} {r : ℝ} (_hr : 0 ≤ r) (hx : |x - y| ≤ 2 * Y / (q * (T : ℝ)) * r) :
    ‖(Real.log n : ℂ) * amp * (ePhase (h * x) - ePhase (h * y))‖ ≤ fourierCost q T Y L * r := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) (norm_ePhase_sub_le _ _)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_sub, abs_mul]
  calc
    _ = (‖amp‖ * |(h : ℝ)|) * (2 * Real.pi * L * |x - y|) := by ring
    _ ≤ 1 * (2 * 5 * L * (2 * Y / (q * (T : ℝ)) * r)) := by gcongr; linarith [Real.pi_lt_four]
    _ = _ := by unfold fourierCost; ring

lemma angleTerm_variation {q T Y : ℕ} (hq : 0 < q) (ht : 0 < T) {L : ℝ} (hl : 0 ≤ L)
    {n : ℕ} (hn : |Real.log n| ≤ L) {h : ℤ} {amp : ℤ → ℂ} (hamp : ‖amp h‖ * |(h : ℝ)| ≤ 1)
    {t : ℕ → ℝ} (htn : |t n| ≤ 2 * Y) (z : ℝ) (u : ℂ) {d : ℕ} (hd : T ≤ d) :
    ‖angleTerm q t z amp u (d + 1) h n - angleTerm q t z amp u d h n‖ ≤
      fourierCost q T Y L / T := by
  rw [angleTerm, angleTerm, ← mul_sub, sub_sub_sub_cancel_right, div_eq_mul_one_div]
  apply phase_move hq ht hl hn hamp (by positivity)
  rw [add_sub_add_right_eq_sub, rowShift, rowShift]
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (ht.trans_le hd)
  have hd' : (T : ℝ) ≤ d := Nat.cast_le.mpr hd
  push_cast
  rw [show t n / (q * (d + 1 : ℝ)) - t n / (q * (d : ℝ)) = -t n / (q * d * (d + 1 : ℝ)) by
    field_simp; ring, abs_div, abs_neg, abs_of_pos (by positivity : 0 < q * d * (d + 1 : ℝ)),
    div_mul_div_comm, mul_one]
  gcongr; linarith

def sawBand (m : ℕ) : Finset ℤ :=
  (Icc (-(2 * (m : ℤ) - 2)) (2 * (m : ℤ) - 2)).filter (fun h => h ≠ 0)

def sawAmp (m : ℕ) (h : ℤ) : ℂ :=
  (jacksonCoeff m h : ℂ) * (Complex.I / (2 * (Real.pi : ℂ) * (h : ℂ)))

lemma sawAmp_bound {m : ℕ} (hm : 0 < m) {h : ℤ} (hh : h ≠ 0) : ‖sawAmp m h‖ * |(h : ℝ)| ≤ 1 := by
  have hp := Real.pi_pos
  have hh' : 0 < |(h : ℝ)| := abs_pos.mpr (by exact_mod_cast hh)
  rw [sawAmp, norm_mul, norm_div, Complex.norm_I, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, Complex.norm_ofNat,
    ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  field_simp
  linarith [abs_jacksonCoeff_le_one hm h, Real.pi_gt_three]

def fejerBand (m : ℕ) : Finset ℤ := (Icc (-(m : ℤ) + 1) ((m : ℤ) - 1)).erase 0

def fejerAmp (m : ℕ) (h : ℤ) : ℂ := ((1 - |(h : ℝ)| / (m : ℝ)) / m : ℝ)

lemma fejerAmp_bound {m : ℕ} (hm : 0 < m) {h : ℤ} (hh : h ∈ fejerBand m) :
    ‖fejerAmp m h‖ ≤ 1 / m ∧ ‖fejerAmp m h‖ * |(h : ℝ)| ≤ 1 := by
  have h0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hle : |(h : ℝ)| ≤ m := by
    have hi := mem_Icc.mp (mem_erase.mp hh).2
    rw [abs_le]; constructor <;> exact_mod_cast (by omega)
  have he : ‖fejerAmp m h‖ ≤ 1 / m := by
    rw [fejerAmp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg (sub_nonneg.mpr ((div_le_one h0).mpr hle)) h0.le)]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) h0.le
  exact ⟨he, (mul_le_mul he hle (abs_nonneg _) (by positivity)).trans_eq (one_div_mul_cancel h0.ne')⟩

def rowFunctional (a b q c : ℕ) (P : Finset ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ n ∈ P, ∑ v ∈ conicSection a b q c n, Real.log n * f n v

def shiftedCenter (q : ℕ) (p : ℕ × ℕ) (t : ℕ → ℝ) (n v : ℕ) : ℝ :=
  center q p n v + rowShift q p.1 (t n)

lemma angleTerm_eq (a b q c : ℕ) (P : Finset ℕ) (p : ℕ × ℕ) (t : ℕ → ℝ) (z : ℝ)
    (A : Finset ℤ) (amp : ℤ → ℂ) (u : ℂ) :
    signedPacket a b q c P p A (angleTerm q t z amp u) =
      ∑ n ∈ P, ∑ v ∈ conicSection a b q c n, (Real.log n : ℂ) *
        ∑ h ∈ A, amp h * (ePhase (h * (shiftedCenter q p t n v + z)) - u * ePhase (h * center q p n v)) := by
  rw [signedPacket, sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [angleTerm, shiftedCenter, add_assoc, mul_add (h : ℝ) (center q p n v), ePhase_add]
  ring

def smoothPacket (a b q c m : ℕ) (P : Finset ℕ) (p : ℕ × ℕ) (t : ℕ → ℝ) : ℝ :=
  rowFunctional a b q c P
    fun n v => sawSmooth m (shiftedCenter q p t n v) - sawSmooth m (center q p n v)

def fejerPacket (a b q c m : ℕ) (P : Finset ℕ) (p : ℕ × ℕ) (t : ℕ → ℝ) (z : ℝ) : ℝ :=
  rowFunctional a b q c P
    fun n v => (fejerK m (shiftedCenter q p t n v + z) - 1) / m

lemma smoothPacket_eq (a b q c : ℕ) {m : ℕ} (hm : 0 < m) (P : Finset ℕ) (p : ℕ × ℕ) (t : ℕ → ℝ) :
    (smoothPacket a b q c m P p t : ℂ) =
      signedPacket a b q c P p (sawBand m) (angleTerm q t 0 (sawAmp m) 1) := by
  rw [angleTerm_eq, smoothPacket, rowFunctional]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, sawSmooth_eq_fourier hm,
    sawBand, sawAmp, add_zero, one_mul, mul_sub, sum_sub_distrib]

lemma fejerPacket_eq (a b q c : ℕ) {m : ℕ} (hm : 0 < m) (P : Finset ℕ) (p : ℕ × ℕ) (t : ℕ → ℝ) (z : ℝ) :
    (fejerPacket a b q c m P p t z : ℂ) =
      signedPacket a b q c P p (fejerBand m) (angleTerm q t z (fejerAmp m) 0) := by
  rw [angleTerm_eq, fejerPacket, rowFunctional]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_sub, Complex.ofReal_one, zero_mul, sub_zero]
  refine sum_congr rfl fun n _ => sum_congr rfl fun v _ => congrArg ((Real.log n : ℂ) * ·) ?_
  have h0 : (0 : ℤ) ∈ Icc (-(m : ℤ) + 1) ((m : ℤ) - 1) := mem_Icc.mpr (by omega)
  rw [fejerK_eq_fourier hm, ← add_sum_erase _ _ h0]
  simp only [Int.cast_zero, abs_zero, zero_div, sub_zero, Complex.ofReal_one, zero_mul,
    ePhase_zero, one_mul, add_sub_cancel_left, sum_div, fejerBand]
  refine sum_congr rfl fun h _ => ?_
  rw [fejerAmp, Complex.ofReal_div, Complex.ofReal_natCast]; ring

def seriesCost (a b q T m Y : ℕ) (L : ℝ) : ℝ :=
  4 * packetCost a b q T (2 * m) Y * fourierCost q T Y L

theorem smoothPacket_bound {a b q c T m Y : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq : 0 < q) (ht : 0 < T)
    {S : Finset (ℕ × ℕ)} (hs : RootBlock a b T q S) (hm : 0 < m) (hy : q ≤ Y) (hc : c.Coprime q)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ 2 * m < n ∧ n ≤ Y)
    {L : ℝ} (hl : 0 ≤ L) (hlog : ∀ n ∈ P, |Real.log n| ≤ L)
    {t : ℕ → ℝ} (htn : ∀ n ∈ P, |t n| ≤ 2 * Y) :
    (∑ p ∈ S, |smoothPacket a b q c m P p t|) ≤ seriesCost a b q T m Y L := by
  have hA : ∀ h ∈ sawBand m, h ≠ 0 ∧ h.natAbs ≤ 2 * m := by
    intro h hh
    obtain ⟨hi, h0⟩ := mem_filter.mp hh
    exact ⟨h0, by have := mem_Icc.mp hi; omega⟩
  simp_rw [← Real.norm_eq_abs, ← Complex.norm_real, smoothPacket_eq a b q c hm]
  refine signed_variation ha hb hab hq ht hs (by omega) hy hc hp hA
    (by unfold fourierCost; positivity) ?_ ?_
  · intro h hh n hn
    rw [angleTerm, add_zero, ← ePhase_zero, ← mul_zero (h : ℝ), ← mul_one (fourierCost q T Y L)]
    apply phase_move hq ht hl (hlog n hn) (sawAmp_bound hm (hA h hh).1) zero_le_one
    rw [sub_zero, rowShift, abs_div, abs_of_nonneg (by positivity : 0 ≤ q * (T : ℝ)), mul_one]
    exact div_le_div_of_nonneg_right (htn n hn) (by positivity)
  · intro d hd h hh n hn
    exact angleTerm_variation hq ht hl (hlog n hn) (sawAmp_bound hm (hA h hh).1) (htn n hn)
      _ _ (mem_Ico.mp hd).1

theorem fejerPacket_bound {a b q c T m Y : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq : 0 < q) (ht : 0 < T)
    {S : Finset (ℕ × ℕ)} (hs : RootBlock a b T q S) (hm : 0 < m) (hy : q ≤ Y) (hc : c.Coprime q)
    (hmy : (q : ℝ) * T ≤ (m : ℝ) * Y)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ 2 * m < n ∧ n ≤ Y)
    {L : ℝ} (hl : 0 ≤ L) (hlog : ∀ n ∈ P, |Real.log n| ≤ L)
    {t : ℕ → ℝ} (htn : ∀ n ∈ P, |t n| ≤ 2 * Y) (z : ℝ) :
    (∑ p ∈ S, |fejerPacket a b q c m P p t z|) ≤ seriesCost a b q T m Y L := by
  have hA : ∀ h ∈ fejerBand m, h ≠ 0 ∧ h.natAbs ≤ 2 * m := by
    intro h hh
    obtain ⟨h0, hi⟩ := mem_erase.mp hh
    exact ⟨h0, by have := mem_Icc.mp hi; omega⟩
  simp_rw [← Real.norm_eq_abs, ← Complex.norm_real, fejerPacket_eq a b q c hm]
  refine signed_variation ha hb hab hq ht hs (by omega) hy hc hp hA
    (by unfold fourierCost; positivity) ?_ ?_
  · intro h hh n hn
    rw [angleTerm, sub_zero, norm_mul, norm_ePhase, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul (hlog n hn) (fejerAmp_bound hm hh).1 (norm_nonneg _) hl).trans ?_
    unfold fourierCost
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hmy hl, mul_nonneg hl (by positivity : 0 ≤ (m : ℝ) * Y)]
  · intro d hd h hh n hn
    exact angleTerm_variation hq ht hl (hlog n hn) (fejerAmp_bound hm hh).2 (htn n hn)
      _ _ (mem_Ico.mp hd).1

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
