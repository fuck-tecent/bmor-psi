import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.DeepThreeQuartersFromFareyError

-- Expand the character variance, then control the deletion of prime powers
-- and primes dividing the modulus before applying the pair estimate.
-- See also LiuSmoothCparseval for the character orthogonality argument.

open Set Filter Topology MeasureTheory
noncomputable section
namespace LiuVariance

abbrev V (m : ℕ) : ℝ := ArithmeticFunction.vonMangoldt m
abbrev Good (W : ℝ → ℂ) :=
  ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Ioi 0
def wt (W : ℝ → ℂ) (X : ℝ) (m : ℕ) := (V m : ℂ) * W (m/X)
def J (W : ℝ → ℂ) (y : ℝ) := ∫ u in Ioi (0:ℝ), W (u+y)*star (W u)
def seg (K : ℕ) := Finset.Icc 0 K
theorem mem_seg {m K : ℕ} : m ∈ seg K ↔ m ≤ K := by simp [seg]
def steps (n K : ℕ) := Finset.Icc 1 (K/n)
def clean (n : ℕ) (a : ℕ → ℂ) (m : ℕ) := if m.Coprime n then a m else 0
def dot (a : ℕ → ℂ) (m j : ℕ) := (a j * star (a m)).re
def lag (K : ℕ) (a : ℕ → ℂ) (h : ℕ) := ∑ m ∈ seg K, dot a m (m+h)
def diag (K : ℕ) (a : ℕ → ℂ) := ∑ m ∈ seg K, ‖a m‖^2
def tr (n K : ℕ) [NeZero n] (a : ℕ → ℂ) (χ : DirichletCharacter ℂ n) :=
  ∑ m ∈ seg K, a m * χ (m : ZMod n)
def var (n K : ℕ) [NeZero n] (a : ℕ → ℂ) :=
  (∑ χ : DirichletCharacter ℂ n, if χ = 1 then 0 else ‖tr n K a χ‖^2) / (n.totient : ℝ)

theorem dot_symm (a : ℕ → ℂ) (m j : ℕ) : dot a m j = dot a j m := by
  simp [dot, Complex.mul_re, mul_comm]

theorem dot_self (a : ℕ → ℂ) (m : ℕ) : dot a m m = ‖a m‖^2 := by
  simp only [dot, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem clean_dot (n : ℕ) (a : ℕ → ℂ) (m k : ℕ) :
    dot (clean n a) m (m+k*n) = if m.Coprime n then dot a m (m+k*n) else 0 := by
  simp only [dot, clean, Nat.coprime_add_mul_right_left]
  split_ifs <;> simp_all

theorem step_id (n K : ℕ) (hn : 0 < n) (a : ℕ → ℂ) (hs : ∀ m, K < m → a m = 0)
    {m : ℕ} (_hm : m ≤ K) :
    (∑ j ∈ (seg K).filter (fun j => m < j ∧ m ≡ j [MOD n]), dot a m j) =
      ∑ k ∈ steps n K, dot a m (m + k*n) := by
  symm
  rw [← Finset.sum_filter_of_ne (p := fun k => m + k*n ≤ K) (by
    intro k _ hk
    by_contra h
    exact hk (by simp [dot, hs _ (not_le.mp h)]))]
  refine Finset.sum_bij (fun k _ => m + k*n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    simp only [steps, Finset.mem_filter, Finset.mem_Icc] at hk
    have : 0 < k*n := Nat.mul_pos hk.1.1 hn
    exact Finset.mem_filter.mpr ⟨mem_seg.mpr hk.2, by omega, by simp [Nat.ModEq]⟩
  · intro k _ l _ h
    exact Nat.eq_of_mul_eq_mul_right hn (Nat.add_left_cancel h)
  · intro j hj
    obtain ⟨hjK, hjm, hmod⟩ := Finset.mem_filter.mp hj
    have hj' := mem_seg.mp hjK
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hjm.le).mp hmod
    rw [mul_comm] at hk
    have he : m + k*n = j := by omega
    have hk0 : 1 ≤ k := by
      by_contra! hz
      have : k = 0 := by omega
      simp [this] at he
      omega
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk0, (Nat.le_div_iff_mul_le hn).mpr ?_⟩,
      by omega⟩, he⟩
    omega

theorem split_square (n K : ℕ) (hn : 0 < n) (a : ℕ → ℂ) (hs : ∀ m, K < m → a m = 0) :
    (∑ m ∈ seg K, ∑ j ∈ seg K, if m ≡ j [MOD n] then dot a m j else 0) =
      diag K a + 2 * ∑ k ∈ steps n K, lag K a (k*n) := by
  let f := fun m j => if m < j ∧ m ≡ j [MOD n] then dot a m j else 0
  have h (m j : ℕ) : (if m ≡ j [MOD n] then dot a m j else 0) =
      (if m = j then ‖a m‖ ^ 2 else 0) + f m j + f j m := by
    rcases lt_trichotomy m j with h | rfl | h
    · simp [f, h.ne, h, not_lt.mpr h.le]
    · simp [f, dot_self, Nat.ModEq]
    · rw [dot_symm]
      by_cases hh : m ≡ j [MOD n]
      · simp only [f, ite_eq_left hh, h.ne', not_lt.mpr h.le, h, hh.symm, and_true, false_and,
          ↓reduceIte, zero_add]
      · have hh' : ¬ j ≡ m [MOD n] := fun e => hh e.symm
        simp only [f, ite_eq_right hh, h.ne', not_lt.mpr h.le, h, hh', and_false, false_and,
          ↓reduceIte, zero_add]
  have hupper : (∑ m ∈ seg K, ∑ j ∈ seg K, f m j) =
      ∑ k ∈ steps n K, lag K a (k*n) := by
    unfold lag
    rw [Finset.sum_comm (s := steps n K)]
    apply Finset.sum_congr rfl
    intro m hm
    simpa only [f, Finset.sum_filter] using step_id n K hn a hs (mem_seg.mp hm)
  have hlower : (∑ m ∈ seg K, ∑ j ∈ seg K, f j m) =
      ∑ k ∈ steps n K, lag K a (k*n) := by rw [Finset.sum_comm]; exact hupper
  simp_rw [h, Finset.sum_add_distrib]
  rw [hupper, hlower, two_mul, ← add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun m hm => by simp [hm]

theorem orthog (n : ℕ) [NeZero n] (m j : ℕ) (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ n, (a j * χ (j : ZMod n)) * star (a m * χ (m : ZMod n))) =
    (n.totient : ℂ) * (if m ≡ j [MOD n] then clean n a j * star (clean n a m) else 0) := by
  by_cases hm : m.Coprime n
  · have hu := (ZMod.isUnit_iff_coprime m n).mpr hm
    have hh (χ : DirichletCharacter ℂ n) :
        star (χ (m : ZMod n)) = χ (m : ZMod n)⁻¹ := by
      rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul, ZMod.mul_inv_of_unit _ hu, map_one]
    have hr (χ : DirichletCharacter ℂ n) :
        (a j * χ (j : ZMod n)) * star (a m * χ (m : ZMod n)) =
        (star (χ (m : ZMod n)) * χ (j : ZMod n)) * (a j * star (a m)) := by
      rw [star_mul]; ring
    simp_rw [hr, hh]
    rw [← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    simp only [ZMod.natCast_eq_natCast_iff]
    by_cases e : m ≡ j [MOD n]
    · have hj := (ZMod.isUnit_iff_coprime j n).mp
        ((ZMod.natCast_eq_natCast_iff m j n).mpr e ▸ hu : IsUnit (j : ZMod n))
      simp only [clean, ite_eq_left e, ite_eq_left hm, ite_eq_left hj]
    · simp [e]
  · have hz (χ : DirichletCharacter ℂ n) : χ (m : ZMod n) = 0 :=
      χ.map_nonunit (mt (ZMod.isUnit_iff_coprime m n).mp hm)
    simp [hz, clean, hm]

theorem full_norm (n K : ℕ) [NeZero n] (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ n, ‖tr n K a χ‖^2) =
      (n.totient : ℝ) * ∑ m ∈ seg K, ∑ j ∈ seg K,
        if m ≡ j [MOD n] then dot (clean n a) m j else 0 := by
  have hχ (χ : DirichletCharacter ℂ n) : ‖tr n K a χ‖^2 =
      ∑ m ∈ seg K, ∑ j ∈ seg K, ((a j * χ (j : ZMod n)) * star (a m * χ (m : ZMod n))).re := by
    rw [show ‖tr n K a χ‖^2 = (tr n K a χ * star (tr n K a χ)).re by
      simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]]
    simp only [tr, star_sum, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
  simp_rw [hχ]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.re_sum, orthog]
  split_ifs <;> simp [dot]

theorem variance_id (n K : ℕ) [NeZero n] (a : ℕ → ℂ) (hs : ∀ m, K < m → a m = 0) :
    var n K a = diag K (clean n a) + 2 * (∑ k ∈ steps n K, lag K (clean n a) (k*n)) -
      ‖∑ m ∈ seg K, clean n a m‖^2 / n.totient := by
  have hn := NeZero.pos n
  have ht : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  have hc : ∀ m, K < m → clean n a m = 0 := by
    intro m hm; simp [clean, hs m hm]
  have h1 : tr n K a 1 = ∑ m ∈ seg K, clean n a m := by
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : m.Coprime n
    · simp [clean, h, MulChar.one_apply ((ZMod.isUnit_iff_coprime m n).mpr h)]
    · have h0 := (1 : DirichletCharacter ℂ n).map_nonunit (mt (ZMod.isUnit_iff_coprime m n).mp h)
      simp [clean, h, h0]
  have he (χ : DirichletCharacter ℂ n) :
      (if χ = 1 then 0 else ‖tr n K a χ‖ ^ 2) =
      ‖tr n K a χ‖ ^ 2 - if χ = 1 then ‖tr n K a 1‖ ^ 2 else 0 := by
    by_cases h : χ = 1 <;> simp [h]
  unfold var
  simp_rw [he]
  rw [Finset.sum_sub_distrib, full_norm, split_square n K hn _ hc, sub_div,
    mul_div_cancel_left₀ _ ht, Finset.sum_ite_eq' _ 1, ite_eq_left (Finset.mem_univ _), h1]

end LiuVariance
end

open Set Filter Topology MeasureTheory
noncomputable section
namespace LiuVariance

def L (Y : ℝ) := 1 + Real.log Y
theorem lone {Y : ℝ} (hy : 1 ≤ Y) : 1 ≤ L Y := by
  exact le_add_of_nonneg_right (Real.log_nonneg hy)
theorem lpos {Y : ℝ} (hy : 1 ≤ Y) : 0 < L Y := zero_lt_one.trans_le (lone hy)
theorem vpos (m : ℕ) : 0 ≤ V m := ArithmeticFunction.vonMangoldt_nonneg

theorem log_le {Y : ℝ} (hy : 1 ≤ Y) {m : ℕ} (hm : m ∈ seg ⌊Y⌋₊) :
    Real.log m ≤ L Y := by
  by_cases h : m = 0
  · simpa only [h, Nat.cast_zero, Real.log_zero] using (lpos hy).le
  have hle := (Nat.le_floor_iff (by linarith : 0 ≤ Y)).mp (mem_seg.mp hm)
  exact (Real.log_le_log (by positivity) hle).trans (by unfold L; linarith)

theorem v_le {Y : ℝ} (hy : 1 ≤ Y) {m : ℕ} (hm : m ∈ seg ⌊Y⌋₊) : V m ≤ L Y :=
  ArithmeticFunction.vonMangoldt_le_log.trans (log_le hy hm)

def bad (n m : ℕ) : ℝ := if m.Prime ∧ m.Coprime n then 0 else V m

theorem bad_le {n : ℕ} (hn : 0 < n) {Y : ℝ} (hy : (n : ℝ) ≤ Y) :
    (∑ m ∈ seg ⌊Y⌋₊, bad n m) ≤ 3 * Real.sqrt Y * L Y := by
  have h1 : 1 ≤ Y := (show (1 : ℝ) ≤ n by exact_mod_cast hn).trans hy
  have hnp : (∑ m ∈ seg ⌊Y⌋₊, if m.Prime then 0 else V m) =
      Chebyshev.psi Y - Chebyshev.theta Y := by
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : m.Prime
    · simp [h, ArithmeticFunction.vonMangoldt_apply_prime h]
    · simp [V, h]
  have hpr : (∑ m ∈ seg ⌊Y⌋₊, if m ∈ n.primeFactors then Real.log m else 0) ≤ Real.log Y := by
    rw [← Finset.sum_filter]
    apply le_trans (b := ∑ m ∈ n.primeFactors, Real.log m)
    · exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm => (Finset.mem_filter.mp hm).2) (fun m _ _ => Real.log_natCast_nonneg m)
    rw [← Real.log_prod (fun m hm => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hm).ne_zero),
      ← Nat.cast_prod]
    have hp : 0 < ∏ m ∈ n.primeFactors, m :=
      Finset.prod_pos fun m hm => (Nat.prime_of_mem_primeFactors hm).pos
    exact Real.log_le_log (by positivity) ((Nat.cast_le.mpr (Nat.le_of_dvd hn
      n.prod_primeFactors_dvd)).trans hy)
  have aux (m : ℕ) : bad n m ≤ (if m.Prime then 0 else V m) +
      (if m ∈ n.primeFactors then Real.log m else 0) := by
    by_cases h : m.Prime
    · by_cases hc : m.Coprime n
      · simp only [bad, ite_eq_left (And.intro h hc), ite_eq_left h, zero_add]
        split <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl
      · have hd : m ∣ n := by simpa [h.coprime_iff_not_dvd] using hc
        simp [bad, V, h, hc, Nat.mem_primeFactors.mpr ⟨h, hd, hn.ne'⟩,
          ArithmeticFunction.vonMangoldt_apply_prime h]
    · simp [bad, h]
  apply (Finset.sum_le_sum (fun m _ => aux m)).trans
  rw [Finset.sum_add_distrib, hnp]
  have hlog := Real.log_nonneg h1
  have hs := Real.one_le_sqrt.mpr h1
  unfold L
  nlinarith [Chebyshev.psi_sub_theta_le h1, mul_le_mul_of_nonneg_right hs hlog]

theorem bad_nn (n m : ℕ) : 0 ≤ bad n m := by unfold bad; split <;> first | exact le_rfl | exact vpos _

theorem wt_le {W : ℝ → ℂ} {A : ℝ} (hW : ∀ u, ‖W u‖ ≤ A) (X : ℝ) (m : ℕ) :
    ‖wt W X m‖ ≤ V m * A := by
  rw [wt, norm_mul, Complex.norm_real, Real.norm_of_nonneg (vpos m)]
  exact mul_le_mul_of_nonneg_left (hW _) (vpos m)

theorem loss {n : ℕ} (hn : 0 < n) {Y : ℝ} (hy : (n : ℝ) ≤ Y)
    {W : ℝ → ℂ} {A : ℝ} (ha : 0 ≤ A) (hW : ∀ u, ‖W u‖ ≤ A) (X : ℝ) :
    ‖(∑ m ∈ seg ⌊Y⌋₊, clean n (wt W X) m) - ∑ m ∈ seg ⌊Y⌋₊, wt W X m‖ ≤
      3 * Real.sqrt Y * L Y * A := by
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (bad_le hn hy) ha)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  by_cases h : m.Coprime n
  · simpa only [clean, ite_eq_left h, sub_self, norm_zero] using mul_nonneg (bad_nn n m) ha
  · simpa [clean, bad, h] using wt_le hW X m

theorem lag_loss {n : ℕ} (hn : 0 < n) {Y : ℝ} (hy : (n : ℝ) ≤ Y)
    {W : ℝ → ℂ} {A : ℝ} (ha : 0 ≤ A) (hW : ∀ u, ‖W u‖ ≤ A) (X : ℝ)
    (hs : ∀ m, ⌊Y⌋₊ < m → wt W X m = 0) (k : ℕ) :
    |lag ⌊Y⌋₊ (clean n (wt W X)) (k*n) - lag ⌊Y⌋₊ (wt W X) (k*n)| ≤
      3 * Real.sqrt Y * L Y * (L Y * A^2) := by
  have h1 : 1 ≤ Y := (show (1 : ℝ) ≤ n by exact_mod_cast hn).trans hy
  have hl := lpos h1
  unfold lag
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (bad_le hn hy) (by positivity : 0 ≤ L Y * A^2))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [clean_dot]
  by_cases h : m.Coprime n
  · rw [ite_eq_left h, sub_self, abs_zero]
    exact mul_nonneg (bad_nn _ _) (by positivity)
  rw [ite_eq_right h, zero_sub, abs_neg, bad, ite_eq_right (fun hh => h hh.2)]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, norm_star]
  have hshift : ‖wt W X (m + k*n)‖ ≤ L Y * A := by
    by_cases hk : m + k*n ≤ ⌊Y⌋₊
    · exact (wt_le hW _ _).trans (mul_le_mul_of_nonneg_right (v_le h1 (mem_seg.mpr hk)) ha)
    rw [hs _ (not_le.mp hk), norm_zero]
    positivity
  exact (mul_le_mul hshift (wt_le hW X m) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem diag_loss {n : ℕ} (hn : 0 < n) {Y : ℝ} (hy : (n : ℝ) ≤ Y)
    {W : ℝ → ℂ} {A : ℝ} (_ha : 0 ≤ A) (hW : ∀ u, ‖W u‖ ≤ A) (X : ℝ) :
    |diag ⌊Y⌋₊ (clean n (wt W X)) -
      ∑ m ∈ seg ⌊Y⌋₊, V m * Real.log m * ‖W (m/X)‖^2| ≤
      3 * Real.sqrt Y * L Y * (L Y * A^2) := by
  have h1 : 1 ≤ Y := (show (1 : ℝ) ≤ n by exact_mod_cast hn).trans hy
  have hl := lpos h1
  unfold diag
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (bad_le hn hy) (by positivity : 0 ≤ L Y * A^2))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  have h0 := vpos m
  by_cases h : m.Prime ∧ m.Coprime n
  · rw [clean, ite_eq_left h.2, bad, ite_eq_left h, wt, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h0, show V m = Real.log m from ArithmeticFunction.vonMangoldt_apply_prime h.1,
      mul_pow, sq (Real.log _), sub_self, abs_zero, zero_mul]
  rw [bad, ite_eq_right h, abs_sub_comm]
  have hc : ‖clean n (wt W X) m‖^2 ≤ V m * Real.log m * ‖W (m/X)‖^2 := by
    unfold clean
    split
    · rw [wt, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, mul_pow, sq (V m)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log h0) (sq_nonneg _)
    · rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (mul_nonneg h0 (Real.log_natCast_nonneg m)) (sq_nonneg _)
  rw [abs_of_nonneg (sub_nonneg.mpr hc)]
  apply (sub_le_self _ (sq_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (log_le h1 hm)
    (pow_le_pow_left₀ (norm_nonneg _) (hW _) 2) (sq_nonneg _) hl.le) h0

end LiuVariance
end

open Set Filter Topology MeasureTheory
noncomputable section
namespace LiuVariance

def GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ s : ℂ,
      0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2

theorem pnt (grh : GRH) {Y t : ℝ} (hy : 1 ≤ Y) (ht : 0 ≤ t) (hty : t ≤ Y) :
    |Chebyshev.psi t - t| ≤ 1000 * Real.sqrt Y * (L Y)^2 := by
  have rh : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs _
    by_cases h : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h
    intro hz
    have h0 : (1 : DirichletCharacter ℂ 1).LFunction s = 0 := by
      rw [DirichletCharacter.LFunction_modOne_eq]; exact hz
    have := grh 1 1 DirichletCharacter.isPrimitive_one_level_one s (by linarith) (not_le.mp h) h0
    linarith
  have hl := lone hy
  have hsy := Real.one_le_sqrt.mpr hy
  by_cases h : 73.2 ≤ t
  · have hh := Conjectures.Goldbach.RhSchoenfeldPsi rh t h
    rw [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
    apply hh.trans
    have hp : 1 ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
    have ht' : 1 ≤ t := by linarith
    have hlog := Real.log_nonneg ht'
    have hle : Real.log t ≤ L Y := (Real.log_le_log (by linarith) hty).trans (by unfold L; linarith)
    apply (div_le_self (by positivity) hp).trans
    apply mul_le_mul _ (pow_le_pow_left₀ hlog hle 2) (sq_nonneg _) (by positivity)
    linarith [Real.sqrt_le_sqrt hty]
  · have h4 : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
    have hh : 1000 ≤ 1000 * Real.sqrt Y * (L Y)^2 := by
      simpa using mul_le_mul (show (1000:ℝ) ≤ 1000 * Real.sqrt Y by linarith)
        (one_le_pow₀ hl (n := 2)) zero_le_one (by positivity)
    apply le_trans _ hh
    have hψ := Chebyshev.psi_le_const_mul_self ht
    rw [abs_le]
    constructor <;> nlinarith [Chebyshev.psi_nonneg t]

theorem abel (grh : GRH) {F : ℝ → ℂ} (hf : ContDiff ℝ 1 F)
    {Y : ℝ} (hy : 1 ≤ Y) (hz : F Y = 0) {d : ℝ} (hd : 0 ≤ d)
    (hd' : ∀ t, ‖deriv F t‖ ≤ d) :
    ‖(∑ m ∈ seg ⌊Y⌋₊, (V m : ℂ) * F m) - ∫ t in (0 : ℝ)..Y, F t‖ ≤
      d * (1000 * Real.sqrt Y * (L Y)^2) * Y := by
  have hy' : 0 ≤ Y := by linarith
  have hF := hf.differentiable one_ne_zero
  have hc := hf.continuous_deriv le_rfl
  have hp : IntervalIntegrable (fun x => (Chebyshev.psi x : ℂ)) volume 0 Y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy']
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy').mp
      (Chebyshev.psi_mono.intervalIntegrable (μ := volume))).ofReal
  have hs : (∑ m ∈ seg ⌊Y⌋₊, (V m : ℂ) * F m) =
      -(∫ t in (0:ℝ)..Y, deriv F t * (Chebyshev.psi t : ℂ)) := by
    have h := sum_mul_eq_sub_integral_mul (fun m => (V m : ℂ)) hy'
      (f := F) (fun x _ => hF x) hc.integrableOn_Icc
    rw [intervalIntegral.integral_of_le hy']
    simpa only [hz, zero_mul, zero_sub, seg, Chebyshev.psi_eq_sum_Icc, Complex.ofReal_sum,
      V, mul_comm] using h
  have hid : (∫ t in (0:ℝ)..Y, F t) =
      -(∫ t in (0:ℝ)..Y, deriv F t * (t : ℂ)) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := F) (u' := deriv F) (v := fun x : ℝ => (x : ℂ)) (v' := fun _ => (1 : ℂ))
      (a := 0) (b := Y) (fun t _ => (hF t).hasDerivAt)
      (fun t _ => Complex.ofRealCLM.hasDerivAt) (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    simpa [hz] using h
  rw [hs, hid, neg_sub_neg, norm_sub_rev, ← intervalIntegral.integral_sub (g := fun t => deriv F t * (t : ℂ))
    (hp.continuousOn_mul hc.continuousOn)
    ((hc.mul Complex.continuous_ofReal).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := d * (1000 * Real.sqrt Y * (L Y)^2)) ?_).trans_eq (by simp [abs_of_nonneg hy'])
  intro x hx
  rw [Set.uIoc_of_le hy'] at hx
  rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (hd' x) (pnt grh hy hx.1.le hx.2) (abs_nonneg _) hd

theorem smooth (grh : GRH) {W : ℝ → ℂ} (hw : ContDiff ℝ 1 W)
    {B : ℝ} (hb : 1 ≤ B) (hs : ∀ x, W x ≠ 0 → 0 < x ∧ x < B)
    {A : ℝ} (ha : 0 ≤ A) (hd : ∀ x, ‖deriv W x‖ ≤ A) {X : ℝ} (hx : 1 ≤ X) :
    ‖(∑ m ∈ seg ⌊B*X⌋₊, wt W X m) - (X : ℂ) * ∫ u in Ioi (0 : ℝ), W u‖ ≤
      1000 * A * B * Real.sqrt (B*X) * L (B*X)^2 := by
  have hx' : 0 < X := by linarith
  have hb' : 0 < B := by linarith
  let F := fun t : ℝ => W (t/X)
  have hf : ContDiff ℝ 1 F := hw.comp (contDiff_id.div_const X)
  have hz : F (B*X) = 0 := by
    dsimp only [F]
    rw [mul_div_cancel_right₀ _ hx'.ne']
    exact by_contra fun h => (lt_irrefl _ (hs _ h).2)
  have hd' (t : ℝ) : ‖deriv F t‖ ≤ A / X := by
    have hh : HasDerivAt F ((1/X) • deriv W (t/X)) t :=
      ((hw.differentiable one_ne_zero _).hasDerivAt.scomp t ((hasDerivAt_id' t).div_const X))
    rw [hh.deriv, norm_smul, Real.norm_of_nonneg (by positivity), one_div, div_eq_inv_mul A X]
    exact mul_le_mul_of_nonneg_left (hd _) (by positivity)
  have hi : (∫ t in (0:ℝ)..B*X, F t) = (X : ℂ) * ∫ u in Ioi (0 : ℝ), W u := by
    unfold F
    rw [intervalIntegral.integral_comp_div W hx'.ne', zero_div, mul_div_cancel_right₀ _ hx'.ne',
      Complex.real_smul, intervalIntegral.integral_of_le hb'.le]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioc 0 B) (f := W) (fun x hx => by_contra fun h => hx ⟨(hs _ h).1, (hs _ h).2.le⟩),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Ioi 0) (f := W) (fun x hx => by_contra fun h => hx (hs _ h).1)]
  rw [← hi]
  apply (abel grh hf (one_le_mul_of_one_le_of_one_le hb hx) hz (div_nonneg ha hx'.le) hd').trans_eq
  field_simp

theorem smooth_real (grh : GRH) {W : ℝ → ℝ} (hw : ContDiff ℝ 1 W)
    {B : ℝ} (hb : 1 ≤ B) (hs : ∀ x, W x ≠ 0 → 0 < x ∧ x < B)
    {A : ℝ} (ha : 0 ≤ A) (hd : ∀ x, ‖deriv W x‖ ≤ A) {X : ℝ} (hx : 1 ≤ X) :
    |(∑ m ∈ seg ⌊B*X⌋₊, V m * W (m/X)) - X * ∫ u in Ioi (0 : ℝ), W u| ≤
      1000 * A * B * Real.sqrt (B*X) * L (B*X)^2 := by
  have hu (x : ℝ) : ‖deriv (fun t => (W t : ℂ)) x‖ ≤ A := by
    have h : HasDerivAt (fun t => (W t : ℂ)) ((deriv W x : ℝ) : ℂ) x :=
      (hw.differentiable one_ne_zero x).hasDerivAt.ofReal_comp
    rw [h.deriv, Complex.norm_real]
    exact hd _
  have h := smooth grh (W := fun t => (W t : ℂ)) (Complex.ofRealCLM.contDiff.comp hw)
    hb (fun x h => hs x (by exact_mod_cast h)) ha hu hx
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  simpa only [wt, integral_complex_ofReal] using h

end LiuVariance
end

open Set Filter Topology MeasureTheory
noncomputable section
namespace LiuVariance

def F (W : ℝ → ℂ) := fun x => ‖W x‖ ^ 2
def G (W : ℝ → ℂ) := fun x => F W x * Real.log x
def I (W : ℝ → ℂ) := ∫ x in Ioi (0:ℝ), W x
def mainD (W : ℝ → ℂ) (X : ℝ) :=
  X * Real.log X * (∫ x in Ioi (0:ℝ), F W x) + X * (∫ x in Ioi (0:ℝ), G W x)

structure Bounds (W : ℝ → ℂ) (A B : ℝ) : Prop where
  ha : 1 ≤ A
  hb : 1 ≤ B
  hs : ∀ x, W x ≠ 0 → 0 < x ∧ x < B
  hW : ∀ x, ‖W x‖ ≤ A
  hI : ‖I W‖ ≤ A
  hw : ContDiff ℝ 1 W
  hf : ContDiff ℝ 1 (F W)
  hg : ContDiff ℝ 1 (G W)
  dw : ∀ x, ‖deriv W x‖ ≤ A
  df : ∀ x, ‖deriv (F W) x‖ ≤ A
  dg : ∀ x, ‖deriv (G W) x‖ ≤ A

theorem bounds {W : ℝ → ℂ} (hw : Good W) (b : ℝ) :
    ∃ A B : ℝ, b ≤ B ∧ Bounds W A B := by
  have hd : ContDiff ℝ 1 W := hw.1.of_le (by simp)
  have hf : ContDiff ℝ 1 (F W) := hd.norm_sq ℂ
  have hg : ContDiff ℝ 1 (G W) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x = 0
    · subst x
      have hz : (0 : ℝ) ∉ tsupport W := fun h => lt_irrefl (0:ℝ) (hw.2.2 h)
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with t ht
      simp [G, F, ht]
    exact hf.contDiffAt.mul (Real.contDiffAt_log.mpr hx)
  have hf' : HasCompactSupport (F W) := hw.2.1.comp_left (g := fun z => ‖z‖ ^ 2) (by simp)
  have hg' : HasCompactSupport (G W) := hf'.mul_right (f' := Real.log)
  obtain ⟨a₀, h₀⟩ := hw.2.1.exists_bound_of_continuous hd.continuous
  obtain ⟨a₁, h₁⟩ := hw.2.1.deriv.exists_bound_of_continuous (hd.continuous_deriv le_rfl)
  obtain ⟨a₂, h₂⟩ := hf'.deriv.exists_bound_of_continuous (hf.continuous_deriv le_rfl)
  obtain ⟨a₃, h₃⟩ := hg'.deriv.exists_bound_of_continuous (hg.continuous_deriv le_rfl)
  obtain ⟨y, hy⟩ := hw.2.1.isCompact.bddAbove
  refine ⟨max 1 (max ‖I W‖ (max a₀ (max a₁ (max a₂ a₃)))), max b (max 1 (y+1)), le_max_left _ _,
    le_max_left _ _, ?_, ?_, fun x => (h₀ x).trans ?_, ?_, hd, hf, hg, fun x => (h₁ x).trans ?_,
    fun x => (h₂ x).trans ?_, fun x => (h₃ x).trans ?_⟩
  · exact le_max_of_le_right (le_max_left _ _)
  · intro x hx
    have ht : x ∈ tsupport W := subset_closure (show x ∈ Function.support W from hx)
    exact ⟨hw.2.2 ht, ((hy ht).trans_lt (lt_add_one y)).trans_le (le_max_of_le_right (le_max_right _ _))⟩
  all_goals simp

variable {W : ℝ → ℂ} {A B X : ℝ}

theorem Bounds.cut (r : Bounds W A B) (hx : 1 ≤ X) :
    ∀ m, ⌊B*X⌋₊ < m → wt W X m = 0 := by
  intro m hm
  have hx' : 0 < X := by linarith
  have h : B*X < m := (Nat.floor_lt (by have := r.hb; positivity)).mp hm
  have : W (m/X) = 0 := by_contra fun e => h.not_ge ((div_lt_iff₀ hx').mp (r.hs _ e).2).le
  simp [wt, this]

end LiuVariance
end

open Set Filter Topology MeasureTheory
noncomputable section
namespace LiuVariance

variable {W : ℝ → ℂ} {A B X Y : ℝ} {n : ℕ}

def mass (n : ℕ) (W : ℝ → ℂ) (X Y : ℝ) := ∑ m ∈ seg ⌊Y⌋₊, clean n (wt W X) m

theorem mass_le (r : Bounds W A B) (hy : 1 ≤ Y) (X : ℝ) (n : ℕ) :
    ‖mass n W X Y‖ ≤ 8 * A * Y := by
  have ha := r.ha
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ m ∈ seg ⌊Y⌋₊, V m * A := by
      refine Finset.sum_le_sum fun m _ => ?_
      unfold clean
      split
      · exact wt_le r.hW _ _
      · rw [norm_zero]; exact mul_nonneg (vpos _) (by linarith)
    _ = Chebyshev.psi Y * A := by rw [← Finset.sum_mul, Chebyshev.psi_eq_sum_Icc]; rfl
    _ ≤ (8 * Y) * A := by
      have h4 : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      apply (Chebyshev.psi_le_const_mul_self (by linarith : 0 ≤ Y)).trans
      gcongr; linarith
    _ = _ := by ring

theorem mass_approx (grh : GRH) (r : Bounds W A B) (hx : 1 ≤ X) (hn : 0 < n)
    (hnx : (n:ℝ) ≤ B*X) :
    ‖mass n W X (B*X) - (X:ℂ)*I W‖ ≤
      (3*A + 1000*A*B) * Real.sqrt (B*X) * L (B*X)^2 := by
  have ha := r.ha
  have hb := r.hb
  have h1 := smooth grh r.hw hb r.hs (zero_le_one.trans ha) r.dw hx
  have h2 := loss hn hnx (zero_le_one.trans ha) r.hW X
  have h := dist_triangle (mass n W X (B*X)) (∑ m ∈ seg ⌊B*X⌋₊, wt W X m) ((X:ℂ)*I W)
  simp only [dist_eq_norm] at h
  apply h.trans
  apply (add_le_add h2 h1).trans
  have hl := lone (one_le_mul_of_one_le_of_one_le hb hx)
  have h3 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 3 * Real.sqrt (B*X) * L (B*X) * A by positivity)
  linarith only [h3]

theorem ratio (hn : 0 < n) (hnx : (n:ℝ) ≤ Y) :
    (n:ℝ) / n.totient ≤ 2 * L Y := by
  have h := Conjectures.Goldbach.DeepThreeQuartersFromFareyError_aux.totient_ratio_le n hn
  have h2 : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h3 : Real.log n / Real.log 2 ≤ 2 * Real.log n := by
    rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Real.log_natCast_nonneg n)]
  unfold L
  linarith [Real.log_le_log (by positivity) hnx]

def pC (A B : ℝ) := 18 * A * (3*A + 1000*A*B)

theorem principal (grh : GRH) (r : Bounds W A B) (hx : 1 ≤ X) (hn : 0 < n)
    (hnx : (n:ℝ) ≤ B*X) :
    |‖mass n W X (B*X)‖^2 / (n.totient:ℝ) - X^2 / n.totient * ‖I W‖^2| ≤
      (B*X/n) * (pC A B * Real.sqrt (B*X) * L (B*X)^3) := by
  have ha := r.ha
  have hb := r.hb
  have hy := one_le_mul_of_one_le_of_one_le hb hx
  have hl := lone hy
  have hu : ‖mass n W X (B*X)‖ + ‖(X:ℂ)*I W‖ ≤ 9*A*(B*X) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have he := mul_le_mul (le_mul_of_one_le_left (by linarith : 0 ≤ X) hb) r.hI (norm_nonneg _)
      (by positivity)
    linarith only [he, mass_le r hy X n]
  have h₁ := (abs_norm_sub_norm_le _ _).trans (mass_approx grh r hx hn hnx)
  have h₂ := mul_le_mul h₁ hu (by positivity) (by positivity)
  rw [show X^2 / (n.totient : ℝ) * ‖I W‖^2 = ‖(X:ℂ)*I W‖^2 / (n.totient:ℝ) by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; ring,
    ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg n.totient : (0:ℝ) ≤ n.totient), sq_sub_sq, abs_mul,
    abs_of_nonneg (show 0 ≤ ‖mass n W X (B*X)‖ + ‖(X:ℂ)*I W‖ by positivity)]
  rw [mul_comm (_ + _) (|_ - _|)]
  apply (div_le_div_of_nonneg_right h₂ (by positivity : (0:ℝ) ≤ n.totient)).trans
  have he := mul_le_mul_of_nonneg_left (ratio hn hnx)
    (show 0 ≤ (B*X/n)*((3*A + 1000*A*B) * Real.sqrt (B*X) * L (B*X)^2 * (9*A)) by positivity)
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold pC
  convert he using 1 <;> field_simp
  ring

end LiuVariance
end

open Set Filter Topology MeasureTheory
noncomputable section
namespace LiuVariance

variable {W : ℝ → ℂ} {A B X : ℝ} {n : ℕ}

def dC (A B : ℝ) := 3*A^2 + 2*1000*A*B

theorem diag_split (W : ℝ → ℂ) {X : ℝ} (hx : 0 < X) (K : ℕ) :
    (∑ m ∈ seg K, V m * Real.log m * ‖W (m/X)‖^2) =
    Real.log X * (∑ m ∈ seg K, V m * F W (m/X)) + ∑ m ∈ seg K, V m * G W (m/X) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : m = 0
  · simp [h, V]
  unfold G F
  rw [Real.log_div (by positivity) hx.ne']
  ring

theorem diag_est (grh : GRH) (r : Bounds W A B) (hx : 1 ≤ X) (hn : 0 < n) (hnx : (n:ℝ) ≤ B*X) :
    |diag ⌊B*X⌋₊ (clean n (wt W X)) - mainD W X| ≤
      dC A B * Real.sqrt (B*X) * L (B*X)^3 := by
  have ha := r.ha
  have hb := r.hb
  have hx' : 0 < X := by linarith
  have hl := lone (one_le_mul_of_one_le_of_one_le hb hx)
  have hf := smooth_real grh r.hf hb (fun t e => r.hs t (fun he => e (by simp [F, he])))
    (zero_le_one.trans ha) r.df hx
  have hg := smooth_real grh r.hg hb (fun t e => r.hs t (fun he => e (by simp [G, F, he])))
    (zero_le_one.trans ha) r.dg hx
  have hd := diag_loss hn hnx (zero_le_one.trans ha) r.hW X
  rw [diag_split W hx'] at hd
  have hlog : |Real.log X| ≤ L (B*X) := by
    rw [abs_of_nonneg (Real.log_nonneg hx)]
    have : X ≤ B*X := le_mul_of_one_le_left hx'.le hb
    exact (Real.log_le_log hx' this).trans (by unfold L; linarith)
  have he := mul_le_mul hlog hf (abs_nonneg _) (by linarith)
  rw [← abs_mul] at he
  have hg' := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1000 * A * B * Real.sqrt (B*X) * L (B*X)^2 by positivity)
  have hd' := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 3 * Real.sqrt (B*X) * L (B*X) * (L (B*X) * A^2) by positivity)
  unfold mainD dC
  rw [abs_le] at hd hg he ⊢
  constructor <;> linarith only [hd.1, hd.2, hg.1, hg.2, he.1, he.2, hg', hd']

end LiuVariance
end

open Set Filter Topology MeasureTheory
noncomputable section
namespace LiuVariance

def series (S : ℕ → ℝ) (W : ℝ → ℂ) (X : ℝ) (n : ℕ) := ∑' k : ℕ,
  if k = 0 then (0:ℝ) else S (k*n) * (J W (k*n/X)).re

def corr (W : ℝ → ℂ) (X : ℝ) (h : ℕ) :=
  ∑' m : ℕ, (V (m+h):ℂ)*V m*W ((m+h:ℕ)/X)*star (W (m/X))

def Minus (S : ℕ → ℝ) := ∀ W, Good W → ∀ ε : ℝ, 0<ε → ∃ C X₀ : ℝ, 0<C ∧
  ∀ X : ℝ, X₀≤X → ∀ h : ℕ, 0<h →
    ‖corr W X h - (X:ℂ)*S h*J W (h/X)‖ ≤ C*X^((1:ℝ)/2+ε)

variable {W : ℝ → ℂ} {A B X Y : ℝ} {n : ℕ} {S : ℕ → ℝ}

theorem var_eq (r : Bounds W A B) (hx : 1 ≤ X) (n : ℕ) [NeZero n] :
    (∑ χ : DirichletCharacter ℂ n, if χ=1 then 0 else
      ‖∑' m : ℕ, (V m:ℂ)*χ (m:ZMod n)*W (m/X)‖^2) / (n.totient:ℝ) =
      var n ⌊B*X⌋₊ (wt W X) := by
  have hh (χ : DirichletCharacter ℂ n) (m : ℕ) :
      (V m:ℂ)*χ (m:ZMod n)*W (m/X) = wt W X m * χ (m:ZMod n) := by unfold wt; ring
  unfold var
  congr 1
  refine Finset.sum_congr rfl fun χ _ => ?_
  simp only [hh, tr]
  rw [tsum_eq_sum (s := seg ⌊B*X⌋₊) (fun m hm => by
    rw [r.cut hx m (lt_of_not_ge (mt mem_seg.mpr hm)), zero_mul])]

theorem J_zero (r : Bounds W A B) (hy : B ≤ Y) : J W Y = 0 := by
  unfold J
  apply (setIntegral_congr_fun (g := fun _ => (0:ℂ)) measurableSet_Ioi _).trans (by simp)
  intro x hx
  have hx' : 0 < x := hx
  have : W (x+Y) = 0 := by_contra fun e => (r.hs _ e).2.not_ge (by linarith)
  simp [this]

theorem series_eq (r : Bounds W A B) (hx : 1 ≤ X) (hn : 0 < n) (S : ℕ → ℝ) :
    series S W X n = ∑ k ∈ steps n ⌊B*X⌋₊, S (k*n) * (J W (k*n/X)).re := by
  unfold series
  rw [tsum_eq_sum (s := steps n ⌊B*X⌋₊)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := (Finset.mem_Icc.mp hk).1
    simp [show k ≠ 0 by omega]
  intro k hk
  by_cases he : k = 0
  · simp [he]
  have hb := r.hb
  have ha : ⌊B*X⌋₊ < k*n := lt_of_not_ge fun e =>
    hk (Finset.mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le hn).mpr e⟩)
  have hc := (Nat.floor_lt (by positivity : 0 ≤ B*X)).mp ha
  rw [Nat.cast_mul] at hc
  have hd := (le_div_iff₀ (by linarith : 0 < X)).mpr hc.le
  simp [J_zero r hd]

theorem corr_eq (r : Bounds W A B) (hx : 1 ≤ X) (h : ℕ) :
    (corr W X h).re = lag ⌊B*X⌋₊ (wt W X) h := by
  have he (m : ℕ) : (V (m+h):ℂ)*V m*W ((m+h:ℕ)/X)*star (W (m/X)) =
      wt W X (m+h) * star (wt W X m) := by
    simp only [wt, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  unfold corr lag dot
  simp only [he]
  rw [tsum_eq_sum (s := seg ⌊B*X⌋₊) (fun m hm => by
    simp [r.cut hx m (lt_of_not_ge (mt mem_seg.mpr hm))]), Complex.re_sum]

theorem step_card (n : ℕ) (hy : 0 ≤ Y) :
    ((steps n ⌊Y⌋₊).card:ℝ) ≤ Y/n := by
  simp only [steps, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hy) (Nat.cast_nonneg _))

def oC (A : ℝ) := 3*A^2

theorem offdiag (r : Bounds W A B) (hx : 1 ≤ X) (hn : 0 < n) (hnx : (n:ℝ) ≤ B*X)
    {E : ℝ} (he : 0 ≤ E)
    (hc : ∀ h : ℕ, 0 < h → ‖corr W X h - (X:ℂ)*S h*J W (h/X)‖ ≤ E) :
    |(∑ k ∈ steps n ⌊B*X⌋₊, lag ⌊B*X⌋₊ (clean n (wt W X)) (k*n)) - X * series S W X n| ≤
      (B*X/n) * (oC A * Real.sqrt (B*X) * L (B*X)^3 + E) := by
  have ha := r.ha
  have hb := r.hb
  have hl := lone (one_le_mul_of_one_le_of_one_le hb hx)
  rw [series_eq r hx hn, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hpos : 0 ≤ oC A * Real.sqrt (B*X) * L (B*X)^3 + E := by unfold oC; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (step_card n (by positivity : 0 ≤ B*X)) hpos)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : 0 < k := (Finset.mem_Icc.mp hk).1
  have hs := (Complex.abs_re_le_norm _).trans (hc (k*n) (Nat.mul_pos hk' hn))
  rw [Complex.sub_re, corr_eq r hx, ← Complex.ofReal_mul, Complex.re_ofReal_mul, mul_assoc, Nat.cast_mul] at hs
  have hh := lag_loss hn hnx (zero_le_one.trans ha) r.hW X (r.cut hx) k
  have hz := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 3 * Real.sqrt (B*X) * L (B*X) * (L (B*X) * A^2) by positivity)
  unfold oC
  rw [abs_le] at hs hh ⊢
  constructor <;> linarith only [hs.1, hs.2, hh.1, hh.2, hz]

end LiuVariance
end

open Set Filter Topology MeasureTheory
noncomputable section
namespace LiuVariance

def lC (B ε : ℝ) := (1 + Real.log B + 2/(ε/3))^3

variable {B X N ε D C : ℝ}

theorem log_pow_le (hb : 1 ≤ B) (he : 0 < ε) (hn : 1 ≤ N) (hx : 1 ≤ X) (hx' : X ≤ N^2) :
    L (B*X)^3 ≤ lC B ε * N^ε := by
  have h : 0 < ε/3 := by positivity
  have h1 := Real.log_le_rpow_div (by linarith : 0 ≤ N) h
  have h2 := Real.one_le_rpow hn h.le
  have h3 := Real.log_le_log (by linarith : 0 < X) hx'
  rw [Real.log_pow, Nat.cast_ofNat] at h3
  have h4 : 1 + Real.log B ≤ (1 + Real.log B)*N^(ε/3) :=
    le_mul_of_one_le_right (by linarith [Real.log_nonneg hb]) h2
  have h₅ : L (B*X) ≤ (1 + Real.log B + 2/(ε/3))*N^(ε/3) := by
    unfold L
    rw [Real.log_mul (by linarith) (by linarith)]
    rw [div_eq_mul_inv] at h1 ⊢
    linarith only [h1, h3, h4]
  refine (pow_le_pow_left₀ (lpos (one_le_mul_of_one_le_of_one_le hb hx)).le h₅ 3).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (by linarith : 0 ≤ N), show ε/3*(↑(3:ℕ):ℝ) = ε by push_cast; ring]
  rfl

def finalC (B ε D C : ℝ) := B * (D * Real.sqrt B * lC B ε + 2*C)

theorem growth (hb : 1 ≤ B) (he : 0 < ε) (hn : 1 ≤ N) (hx : 1 ≤ X) (hx' : X ≤ N^2)
    (hd : 0 ≤ D) (hc : 0 < C) :
    (B*X/N) * (D * Real.sqrt (B*X) * L (B*X)^3 + 2*(C*X^((1:ℝ)/2+ε/2))) ≤
      finalC B ε D C * X^((3:ℝ)/2) * N^(-1+ε) := by
  have hx0 : 0 < X := by linarith
  have hn0 : 0 < N := by linarith
  have h₁ := Real.rpow_le_rpow hx0.le hx' (show 0 ≤ ε/2 by positivity)
  rw [← Real.rpow_natCast_mul hn0.le, show (↑(2:ℕ):ℝ)*(ε/2) = ε by push_cast; ring] at h₁
  have h₂ := log_pow_le hb he hn hx hx'
  rw [Real.sqrt_mul (by linarith : 0 ≤ B), Real.sqrt_eq_rpow X, Real.rpow_add hx0]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ D * (Real.sqrt B * X^((1:ℝ)/2)) by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ X^((1:ℝ)/2) by positivity)) hc.le) (by norm_num : (0:ℝ) ≤ 2)))
      (show 0 ≤ B*X/N by positivity)).trans_eq ?_
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hx0, Real.rpow_one,
    Real.rpow_add hn0, Real.rpow_neg_one]
  unfold finalC
  ring

end LiuVariance
end

open Set Filter Topology MeasureTheory
noncomputable section
namespace LiuVariance

def Dtot (A B : ℝ) := dC A B + 2*oC A + pC A B

theorem total {W : ℝ → ℂ} {A B X E : ℝ} {n : ℕ} [NeZero n] {S : ℕ → ℝ}
    (grh : GRH) (r : Bounds W A B) (hx : 1 ≤ X) (hnx : (n:ℝ) ≤ B*X)
    (he : 0 ≤ E) (hc : ∀ h : ℕ, 0 < h → ‖corr W X h - (X:ℂ)*S h*J W (h/X)‖ ≤ E) :
    |var n ⌊B*X⌋₊ (wt W X) - (mainD W X + 2*X*series S W X n -
      X^2 / (n.totient:ℝ) * ‖I W‖^2)| ≤
        (B*X/n) * (Dtot A B * Real.sqrt (B*X) * L (B*X)^3 + 2*E) := by
  have hn := NeZero.pos n
  have ha := r.ha
  have hb := r.hb
  have hl := lone (one_le_mul_of_one_le_of_one_le hb hx)
  have h1 := diag_est grh r hx hn hnx
  have h2 := offdiag r hx hn hnx he hc
  have h3 := principal grh r hx hn hnx
  have h4 := le_mul_of_one_le_left
    (show 0 ≤ dC A B * Real.sqrt (B*X) * L (B*X)^3 by unfold dC; positivity)
    ((one_le_div (by positivity : (0:ℝ) < n)).mpr hnx)
  have hd := h1.trans h4
  rw [variance_id n _ _ (r.cut hx)]
  unfold Dtot
  unfold mass at h3
  rw [abs_le] at hd h2 h3 ⊢
  constructor <;> linarith only [hd.1, hd.2, h2.1, h2.2, h3.1, h3.2]

end LiuVariance
end

open LiuVariance

theorem Conjectures.Goldbach.LiuSmoothCvariance : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ s : ℂ,
      0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let T := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) => ∑' k : ℕ, if k=0 then (0:ℝ) else S (k*n)*(J W (k*n/X)).re
    let ψ := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) =>
      ∑' m : ℕ, (V m:ℂ)*χ (m:ZMod n)*W (m/X)
    let Var := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) [NeZero n] =>
      (∑ χ : DirichletCharacter ℂ n, if χ=1 then 0 else ‖ψ W X n χ‖^2)/(n.totient:ℝ)
    let FG := ∀ W, Good W → ∀ b ε : ℝ, 0<b → 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M≤n → ∀ X : ℝ, 1≤X → X≤(n:ℝ)^2 → (n:ℝ)≤b*X →
      let A := X*Real.log X*(∫ u in Set.Ioi (0:ℝ), ‖W u‖^2)+X*(∫ u in Set.Ioi (0:ℝ), ‖W u‖^2*Real.log u)
      |Var W X n-(A+2*X*T W X n-X^2/(n.totient:ℝ)*‖∫ u in Set.Ioi (0:ℝ), W u‖^2)| ≤ C*X^((3:ℝ)/2)*(n:ℝ)^(-1+ε)
    let Minus := ∀ W, Good W → ∀ ε : ℝ, 0<ε → ∃ C X₀ : ℝ, 0<C ∧ ∀ X : ℝ, X₀≤X → ∀ h : ℕ, 0<h →
      let T := ∑' m : ℕ, (V (m+h):ℂ)*V m*W ((m+h:ℕ)/X)*star (W (m/X))
      ‖T - (X:ℂ)*S h*J W (h/X)‖ ≤ C*X^((1:ℝ)/2+ε)
    GRH → Minus → FG) := by
  intro GRH twin S V R Good Small D J T ψ Var FG Minus grh hm W hw b ε hb he
  obtain ⟨A, B, hbB, r⟩ := LiuVariance.bounds hw b
  have ha := r.ha
  have hb' := r.hb
  have hlog := Real.log_nonneg hb'
  have hg : LiuVariance.GRH := grh
  have hm' : LiuVariance.Minus S := hm
  obtain ⟨C, X₀, hc, hc'⟩ := hm' W hw (ε/2) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (b*X₀)
  have hd : 0 ≤ Dtot A B := by unfold Dtot dC oC pC; positivity
  refine ⟨finalC B ε (Dtot A B) C, ?_, M, ?_⟩
  · unfold finalC lC
    positivity
  intro n inst hn X hx hxn hnx
  have hX₀ : X₀ ≤ X := by
    apply le_of_mul_le_mul_left _ hb
    exact le_trans hM.le ((Nat.cast_le.mpr hn).trans hnx)
  have hnB := hnx.trans (mul_le_mul_of_nonneg_right hbB (show 0 ≤ X by linarith))
  have h1 := total hg r hx hnB (by positivity) (hc' X hX₀)
  have h2 := growth hb' he (show (1:ℝ) ≤ n by exact_mod_cast NeZero.pos n) hx hxn hd hc
  rw [← var_eq r hx n] at h1
  exact h1.trans h2
