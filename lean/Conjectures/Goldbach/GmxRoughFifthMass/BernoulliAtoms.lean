import Conjectures.Goldbach.GmxRoughFifthMass.SquarefreeRows

/-!
Finite Bernoulli law on squarefree supports. A hit at p adds log (p - 2).
The same convolution evaluates both the cumulative distribution (including
the atom at the threshold) and the positive-part square in the dual bound.
-/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Atoms
open Finset Real Rows

def survival (q : ℕ) : ℝ := ∏ p ∈ earlier q, (1 - 1 / ((p : ℝ) - 1))

def atom (q : ℕ) (s : Finset ℕ) : ℝ := survival q / c s

def expect (q : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ s ∈ supports q, atom q s * f (x - log (c s))

def truncated (q : ℕ) (x : ℝ) := (supports q).filter (fun s => log (c s) ≤ x)

def cdf (q : ℕ) : ℝ → ℝ := expect q (fun y => if 0 ≤ y then 1 else 0)

def pulse (x : ℝ) : ℝ := max (1 - exp (-x)) 0 ^ 2

def G (q : ℕ) : ℝ → ℝ := expect q pulse

variable {q r : ℕ} {s : Finset ℕ} {x y : ℝ}

theorem survival_pos (q : ℕ) : 0 < survival q := by
  apply prod_pos
  intro p hp
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_earlier.mp hp).1
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith))

theorem atom_pos (hs : s ∈ supports q) : 0 < atom q s :=
  div_pos (survival_pos _) (c_pos hs)

theorem earlier_gap (hqr : q ≤ r)
    (h : ∀ p : ℕ, 3 ≤ p → p.Prime → q ≤ p → p < r → False) :
    earlier q = earlier r := by
  refine Subset.antisymm (earlier_mono hqr) ?_
  intro p hp
  obtain ⟨h3, hl, hp⟩ := mem_earlier.mp hp
  exact mem_earlier.mpr ⟨h3, lt_of_not_ge (fun he => h p h3 hp he hl), hp⟩

theorem expect_gap (hqr : q ≤ r)
    (h : ∀ p : ℕ, 3 ≤ p → p.Prime → q ≤ p → p < r → False) (f : ℝ → ℝ) :
    expect q f = expect r f := by
  unfold expect supports atom survival
  rw [earlier_gap hqr h]

theorem expect_initial (hq : q ≤ 3) (f : ℝ → ℝ) : expect q f = f := by
  have he : earlier q = ∅ := by
    ext p
    simp only [mem_earlier, notMem_empty, iff_false]
    omega
  funext x
  simp [expect, atom, survival, supports, he]

/-- Split the power set according to the last Bernoulli trial. -/
theorem atom_recurrence (hq : 3 ≤ q) (hp : q.Prime) (f : ℝ → ℝ) (x : ℝ) :
    expect (q+1) f x =
      (1 - 1 / ((q : ℝ) - 1)) * expect q f x +
      1 / ((q : ℝ) - 1) * expect q f (x - log ((q : ℝ) - 2)) := by
  have he : earlier (q+1) = insert q (earlier q) := by
    ext p
    rw [mem_insert, mem_earlier, mem_earlier]
    constructor
    · rintro ⟨h3, hl, h⟩
      rcases (Nat.le_of_lt_succ hl).eq_or_lt with h'|h'
      · exact Or.inl h'
      · exact Or.inr ⟨h3, h', h⟩
    · rintro (rfl|⟨h3,hl,h⟩)
      · exact ⟨hq, Nat.lt_succ_self _, hp⟩
      · exact ⟨h3, by omega, h⟩
  have hn : q ∉ earlier q := fun h => (mem_earlier.mp h).2.1.false
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 0 < (q : ℝ)-1 := by linarith
  have h2 : 0 < (q : ℝ)-2 := by linarith
  have hv : survival (q+1) = (1 - 1 / ((q : ℝ)-1)) * survival q := by
    rw [survival, he, prod_insert hn, survival]
  unfold expect supports atom
  rw [he, sum_powerset_insert hn, hv, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro s _
    ring
  · apply sum_congr rfl
    intro s hs
    have hc := c_pos (q := q) hs
    have hns : q ∉ s := fun h => hn (mem_powerset.mp hs h)
    rw [c_insert hns, Real.log_mul h2.ne' hc.ne', ← sub_sub]
    field_simp
    ring

theorem mass_one (q : ℕ) : ∑ s ∈ supports q, atom q s = 1 := by
  suffices ∀ x, expect q (fun _ => 1) x = 1 by simpa [expect] using this 0
  induction q with
  | zero => simp [expect_initial (show 0 ≤ 3 by decide)]
  | succ q ih =>
    intro x
    by_cases h : 3 ≤ q ∧ q.Prime
    · rw [atom_recurrence h.1 h.2, ih, ih]
      ring
    · have he := expect_gap (Nat.le_succ q) (by
        intro p h3 hp hq hl
        have : p = q := by omega
        exact h (this ▸ And.intro h3 hp)) (fun _ => 1)
      rw [← he, ih]

theorem expect_mono (q : ℕ) {f : ℝ → ℝ} (hf : Monotone f) : Monotone (expect q f) := by
  intro x y hxy
  exact sum_le_sum fun _ hs =>
    mul_le_mul_of_nonneg_left (hf (sub_le_sub hxy le_rfl)) (atom_pos hs).le

theorem expect_nonneg (q : ℕ) {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) (x : ℝ) :
    0 ≤ expect q f x :=
  sum_nonneg fun _ hs => mul_nonneg (atom_pos hs).le (hf _)

theorem expect_le_one (q : ℕ) {f : ℝ → ℝ} (hf : ∀ y, f y ≤ 1) (x : ℝ) :
    expect q f x ≤ 1 := by
  refine le_trans (sum_le_sum ?_) (mass_one q).le
  intro s hs
  exact mul_le_of_le_one_right (atom_pos hs).le (hf _)

theorem mem_truncated : s ∈ truncated q x ↔ s ∈ supports q ∧ log (c s) ≤ x :=
  mem_filter

theorem truncated_subset (q : ℕ) (x : ℝ) : truncated q x ⊆ supports q := filter_subset _ _

theorem cdf_eq (q : ℕ) (x : ℝ) :
    cdf q x = survival q * ∑ s ∈ truncated q x, 1 / c s := by
  rw [cdf, expect, truncated, sum_filter, mul_sum]
  apply sum_congr rfl
  intro s _
  simp [atom, sub_nonneg, mul_ite, div_eq_mul_inv]

theorem cdf_initial (hq : q ≤ 3) (x : ℝ) : cdf q x = if 0 ≤ x then 1 else 0 := by
  rw [cdf, expect_initial hq]

theorem cdf_succ (hq : 3 ≤ q) (hp : q.Prime) (x : ℝ) :
    cdf (q+1) x = (1 - 1 / ((q : ℝ) - 1)) * cdf q x +
      1 / ((q : ℝ) - 1) * cdf q (x - log ((q : ℝ) - 2)) :=
  atom_recurrence hq hp _ _

theorem pulse_nonneg (x : ℝ) : 0 ≤ pulse x := sq_nonneg _

theorem pulse_le_one (x : ℝ) : pulse x ≤ 1 := by
  have h : max (1 - exp (-x)) 0 ≤ 1 :=
    max_le (sub_le_self _ (exp_pos _).le) zero_le_one
  simpa only [pulse, one_pow] using pow_le_pow_left₀ (le_max_right _ _) h 2

theorem pulse_mono : Monotone pulse := by
  intro x y hxy
  exact pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub le_rfl (exp_le_exp.mpr (neg_le_neg hxy))) le_rfl) _

theorem pulse_zero (hx : x ≤ 0) : pulse x = 0 := by
  have he : 1 ≤ exp (-x) := Real.one_le_exp_iff.mpr (neg_nonneg.mpr hx)
  rw [pulse, max_eq_right (sub_nonpos.mpr he)]
  norm_num

theorem G_nonneg (q : ℕ) (x : ℝ) : 0 ≤ G q x := expect_nonneg q pulse_nonneg x
theorem G_le_one (q : ℕ) (x : ℝ) : G q x ≤ 1 := expect_le_one q pulse_le_one x
theorem G_mono (q : ℕ) : Monotone (G q) := expect_mono q pulse_mono
theorem G_initial (hq : q ≤ 3) : G q = pulse := expect_initial hq _

theorem G_succ (hq : 3 ≤ q) (hp : q.Prime) (x : ℝ) :
    G (q+1) x = (1 - 1 / ((q : ℝ) - 1)) * G q x +
      1 / ((q : ℝ) - 1) * G q (x - log ((q : ℝ) - 2)) :=
  atom_recurrence hq hp _ _

end Conjectures.Goldbach.GmxRoughFifthMass.Atoms
