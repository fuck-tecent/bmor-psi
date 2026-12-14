import Mathlib

open Finset
open scoped BigOperators

namespace Goldbach.IsolatedLoggap.MinorArc

noncomputable section

def phase (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_zmod (W : ℕ) [NeZero W] (k : ℤ) :
    phase ((k : ℝ) / W) = ZMod.stdAddChar (k : ZMod W) := by
  rw [ZMod.stdAddChar_coe]
  unfold phase
  congr 1
  push_cast
  ring

lemma phase_zmod_nat (W : ℕ) [NeZero W] (n : ℕ) :
    phase ((n : ℝ) / W) = ZMod.stdAddChar (n : ZMod W) := by
  simpa only [Int.cast_natCast] using phase_zmod W (n : ℤ)

private lemma char_mul (W : ℕ) [NeZero W] (b : ZMod W) (n : ℕ) (j : ZMod W) :
    ZMod.stdAddChar (-(j * b)) * phase ((j.val : ℝ) / W * n) =
      ZMod.stdAddChar (((n : ZMod W) - b) * j) := by
  rw [show (j.val : ℝ) / W * n = ((j.val * n : ℕ) : ℝ) / W by push_cast; ring]
  rw [phase_zmod_nat, Nat.cast_mul, ZMod.natCast_zmod_val, ← AddChar.map_add_eq_mul]
  congr 1
  ring

private lemma sum_char {W : ℕ} [NeZero W] (t : ZMod W) :
    (∑ j : ZMod W, ZMod.stdAddChar (t * j)) = if t = 0 then (W : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card, nsmul_eq_mul]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar W h)

def exponentialSum (A : Finset ℕ) (c : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ A, c n * phase (α * n)

def restrictedSum {W : ℕ} (b : ZMod W) (A : Finset ℕ) (c : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ A, if (n : ZMod W) = b then c n * phase (α * n) else 0

theorem restrictedSum_eq_fourier_projection {W : ℕ} [NeZero W] (b : ZMod W)
    (A : Finset ℕ) (c : ℕ → ℂ) (α : ℝ) :
    restrictedSum b A c α = (W : ℂ)⁻¹ * ∑ j : ZMod W,
      ZMod.stdAddChar (-(j * b)) * exponentialSum A c (α + (j.val : ℝ) / W) := by
  classical
  symm
  unfold exponentialSum restrictedSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Finset.mul_sum]
  simp_rw [add_mul, phase_add]
  have hterm (j : ZMod W) :
      ZMod.stdAddChar (-(j * b)) * (c n * (phase (α * n) * phase ((j.val : ℝ) / W * n))) =
        (c n * phase (α * n)) * ZMod.stdAddChar (((n : ZMod W) - b) * j) := by
    rw [← char_mul W b n j]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_char]
  by_cases hn : (n : ZMod W) = b
  · have hW : (W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne W)
    simp only [hn, sub_self, ite_true]
    field_simp
  · simp [hn, sub_eq_zero]


theorem norm_restrictedSum_le {W : ℕ} [NeZero W] (b : ZMod W)
    (A : Finset ℕ) (c : ℕ → ℂ) (α M : ℝ)
    (h : ∀ j : ZMod W, ‖exponentialSum A c (α + (j.val : ℝ) / W)‖ ≤ M) :
    ‖restrictedSum b A c α‖ ≤ M := by
  have hW : (0 : ℝ) < W := Nat.cast_pos.mpr (NeZero.pos W)
  have hun (j : ZMod W) : ‖ZMod.stdAddChar (-(j * b))‖ = 1 := by
    rw [← ZMod.natCast_zmod_val (-(j * b)), ← phase_zmod_nat, norm_phase]
  rw [restrictedSum_eq_fourier_projection, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (W : ℝ)⁻¹ * ∑ _ : ZMod W, M := by
      apply mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_)) (by positivity)
      intro j _
      simpa only [norm_mul, hun j, one_mul] using h j
    _ = M := by simp [ZMod.card, nsmul_eq_mul, hW.ne']


def majorArcs (W P X : ℕ) : Set ℝ :=
  {t | ∃ r : ℚ, r.den ≤ P ∧ |t - r| ≤ (W : ℝ) * P / X}

private lemma den_nat_mul_sub_nat_le (s : ℚ) (W j : ℕ) :
    ((W : ℚ) * s - j).den ≤ s.den := by
  have heq : (W : ℚ) * s - j =
      Rat.divInt ((W : ℤ) * s.num - (j : ℤ) * s.den) (s.den : ℤ) := by
    rw [← Rat.intCast_div_eq_divInt]
    push_cast
    conv_lhs => rw [← s.num_div_den]
    field_simp [Nat.cast_ne_zero.mpr s.den_nz]
  rw [heq]
  exact Int.ofNat_le.mp (Int.le_of_dvd (Int.natCast_pos.mpr s.pos) (Rat.den_dvd _ _))



theorem shifted_minor_approximant {W P X : ℕ} (hW : 0 < W) (hP : 0 < P) (hPX : P ≤ X)
    {α : ℝ} (hminor : (W : ℝ) * α ∉ majorArcs W P X) (j : ℕ) :
    ∃ s : ℚ, P < s.den ∧ s.den ≤ X / P ∧
      |α + (j : ℝ) / W - s| ≤ 1 / (s.den : ℝ) ^ 2 := by
  let B := X / P
  have hB : 0 < B := Nat.div_pos hPX hP
  have hWr : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have hXr : (0 : ℝ) < X := Nat.cast_pos.mpr (hP.trans_le hPX)
  have hPr : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  obtain ⟨s, hs, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le (α + (j : ℝ) / W) hB
  have hsr : (0 : ℝ) < s.den := Nat.cast_pos.mpr s.pos
  refine ⟨s, ?_, hden, hs.trans ?_⟩
  · by_contra! hsmall
    let r : ℚ := (W : ℚ) * s - j
    refine hminor ⟨r, (den_nat_mul_sub_nat_le s W j).trans hsmall, ?_⟩
    have hscaled : (W : ℝ) * α - (r : ℝ) =
        (W : ℝ) * (α + (j : ℝ) / W - (s : ℝ)) := by
      dsimp [r]
      push_cast
      field_simp
      ring
    have hfloor : (X : ℝ) < (P : ℝ) * ((B : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ X hP
    have hsOne : (1 : ℝ) ≤ s.den := by exact_mod_cast s.pos
    have hwidth : 1 / (((B : ℝ) + 1) * s.den) ≤ (P : ℝ) / X := by
      apply (div_le_div_iff₀ (by positivity) hXr).2
      rw [one_mul, ← mul_assoc]
      exact hfloor.le.trans (le_mul_of_one_le_right (by positivity) hsOne)
    rw [hscaled, abs_mul, abs_of_pos hWr, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hs.trans hwidth) hWr.le
  · have hle : (s.den : ℝ) ≤ (B : ℝ) + 1 := by
      exact_mod_cast Nat.le_succ_of_le hden
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hle hsr.le



theorem norm_weightedSum_le {g : ℕ → ℂ} {w : ℕ → ℝ} (hw : Monotone w)
    (hw0 : 0 ≤ w 0) {M : ℝ} (hM : 0 ≤ M) (X : ℕ)
    (hprefix : ∀ x ≤ X, ‖∑ n ∈ range (x + 1), g n‖ ≤ M) :
    ‖∑ n ∈ range (X + 1), w n • g n‖ ≤ 2 * w X * M := by
  have hstep (n : ℕ) : 0 ≤ w (n + 1) - w n := sub_nonneg.mpr (hw (Nat.le_succ n))
  have hsum (n : ℕ) : (∑ i ∈ range n, (w (i + 1) - w i)) = w n - w 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  rw [sum_range_by_parts]
  simp only [Nat.add_sub_cancel]
  calc
    _ ≤ ‖w X • ∑ n ∈ range (X + 1), g n‖ +
        ‖∑ n ∈ range X, (w (n + 1) - w n) • ∑ i ∈ range (n + 1), g i‖ := norm_sub_le _ _
    _ ≤ w X * M + ∑ n ∈ range X, (w (n + 1) - w n) * M := by
      refine add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum ?_))
      · rw [norm_smul, Real.norm_of_nonneg (hw0.trans (hw (Nat.zero_le X)))]
        exact mul_le_mul_of_nonneg_left (hprefix X le_rfl) (hw0.trans (hw (Nat.zero_le X)))
      · intro n hn
        rw [norm_smul, Real.norm_of_nonneg (hstep n)]
        exact mul_le_mul_of_nonneg_left (hprefix n (mem_range.mp hn).le) (hstep n)
    _ ≤ 2 * w X * M := by
      rw [← sum_mul, hsum]
      nlinarith only [mul_nonneg hw0 hM]



theorem card_residue_le {W : ℕ} (b : ZMod W) (A : Finset ℕ) (X : ℕ)
    (hA : ∀ n ∈ A, n ≤ X) :
    #(A.filter fun n : ℕ => (n : ZMod W) = b) ≤ X / W + 1 := by
  let B := A.filter fun n : ℕ => (n : ZMod W) = b
  have hm : Set.MapsTo (fun n : ℕ => n / W) (B : Set ℕ) (range (X / W + 1) : Set ℕ) := by
    intro n hn
    have hnA := (mem_filter.mp (mem_coe.mp hn)).1
    exact mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hA n hnA))))
  have hi : Set.InjOn (fun n : ℕ => n / W) (B : Set ℕ) := by
    intro m hm' n hn h
    change m / W = n / W at h
    have hmb := (mem_filter.mp (mem_coe.mp hm')).2
    have hnb := (mem_filter.mp (mem_coe.mp hn)).2
    have hmod := (ZMod.natCast_eq_natCast_iff' m n W).mp (hmb.trans hnb.symm)
    rw [← Nat.div_add_mod m W, ← Nat.div_add_mod n W, h, hmod]
  simpa only [card_range, B] using card_le_card_of_injOn (fun n => n / W) hm hi

end

end Goldbach.IsolatedLoggap.MinorArc
