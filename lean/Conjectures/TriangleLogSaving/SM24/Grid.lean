import Conjectures.TriangleLogSaving.SM24.Spec

noncomputable section
namespace Mesh24

open Finset

def edge (s r : ℝ) (i : ℕ) := s + i * (2*r)
def mid (s r : ℝ) (i : ℕ) := edge s r i + r

lemma edge_zero (s r : ℝ) : edge s r 0 = s := by simp [edge]

lemma edge_next (s r : ℝ) (i : ℕ) : edge s r (i+1) = edge s r i + 2*r := by
  unfold edge
  push_cast
  ring

lemma edge_le (s r : ℝ) (hr : 0 < r) {i j : ℕ} (h : i ≤ j) :
    edge s r i ≤ edge s r j := by
  unfold edge
  gcongr

lemma mid_left (s r : ℝ) (i : ℕ) : mid s r i-r = edge s r i :=
  by exact add_sub_cancel_right _ _

lemma mid_right (s r : ℝ) (i : ℕ) : mid s r i+r = edge s r (i+1) := by
  unfold mid
  rw [edge_next]
  ring

lemma disk_coords {s r : ℝ} {i : ℕ} {z : ℂ} (h : ‖z-(mid s r i:ℂ)‖ ≤ r) :
    edge s r i ≤ z.re ∧ z.re ≤ edge s r (i+1) ∧ |z.im| ≤ r := by
  have h1 := (Complex.abs_re_le_norm _).trans h
  have h2 := (Complex.abs_im_le_norm _).trans h
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
  rw [←mid_left s r i, ←mid_right s r i]
  rw [abs_le] at h1
  exact ⟨by linarith,by linarith,h2⟩

lemma disjoint_index {s r : ℝ} {i j : ℕ} {z : ℂ} (hr : 0 < r)
    (hi : ‖z-(mid s r i:ℂ)‖ < r) (hj : ‖z-(mid s r j:ℂ)‖ < r) : i = j := by
  have hi' := (Complex.abs_re_le_norm _).trans_lt hi
  have hj' := (Complex.abs_re_le_norm _).trans_lt hj
  rw [Complex.sub_re, Complex.ofReal_re,abs_lt] at hi' hj'
  rcases lt_trichotomy i j with h|h|h
  · have hl := edge_le s r hr (show i+1 ≤ j from h)
    rw [←mid_right s r i,←mid_left s r j] at hl
    linarith
  · exact h
  · have hl := edge_le s r hr (show j+1 ≤ i from h)
    rw [←mid_right s r j,←mid_left s r i] at hl
    linarith

lemma cover_segment {s r x : ℝ} {m : ℕ} (hm : 0 < m)
    (hl : s ≤ x) (hu : x ≤ edge s r m) :
    ∃ i ∈ range m, edge s r i ≤ x ∧ x ≤ edge s r (i+1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : edge s r m ≤ x
    · exact ⟨m,mem_range.mpr (by omega),h,hu⟩
    have hm' : 0 < m := by
      by_contra! he
      have eq : m = 0 := by omega
      rw [eq, edge_zero] at h
      exact h hl
    obtain ⟨i,hi,hi'⟩ := ih hm' (le_of_not_ge h)
    exact ⟨i, mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self _)), hi'⟩

lemma to_disk {s r q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 0 < m)
    {Z : ℂ → ℂ} (he : ∀ i ≤ m, Clear q Z (edge s r i))
    {z : ℂ} (hl : s ≤ z.re) (hu : z.re ≤ edge s r m)
    (ht : |z.im| ≤ 1/q^22) (hn : ¬Away q Z z.re) :
    ∃ i ∈ range m, ‖z-(mid s r i:ℂ)‖ < r := by
  have hq' : 0 < q := by linarith
  have ht' : |z.im| ≤ 1/q^21 :=
    ht.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hq.le (by norm_num)))
  obtain ⟨i,hi,h₁,h₂⟩ := cover_segment hm hl hu
  have hi' := mem_range.mp hi
  have hdist (k : ℕ) (hk : k ≤ m) : 1/q^21 < |z.re-edge s r k| := by
    by_contra! h
    apply hn
    intro u hu'
    apply he k hk u
    apply (abs_sub_le u z.re (edge s r k)).trans
    exact (add_le_add hu' h).trans_eq (by ring)
  have h₃ := hdist i hi'.le
  have h₄ := hdist (i+1) hi'
  rw [abs_of_nonneg (sub_nonneg.mpr h₁), ←mid_left s r i] at h₃
  rw [abs_of_nonpos (sub_nonpos.mpr h₂), ←mid_right s r i] at h₄
  refine ⟨i,hi,(Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im,Complex.ofReal_im,sub_zero]
  rw [←lt_sub_iff_add_lt, abs_lt]
  constructor <;> linarith

end Mesh24
