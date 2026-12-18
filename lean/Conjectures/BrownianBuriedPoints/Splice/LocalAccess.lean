import Conjectures.BrownianBuriedPoints.Splice.GridAccess
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UniformSpace.Compact

namespace Conjectures.BrownianBuriedPoints.LocalAccess

noncomputable section

open Set Topology Conjectures.BrownianBuriedPoints.GridAccess

/-! ### Part 1: Geometric realization of grid vertices, edges, and dual cells in `ℂ` -/

def gridPt (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

def hSeg (e : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | (e.1 : ℝ) ≤ z.re ∧ z.re ≤ (e.1 : ℝ) + 1 ∧ z.im = (e.2 : ℝ)}

def vSeg (e : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | z.re = (e.1 : ℝ) ∧ (e.2 : ℝ) ≤ z.im ∧ z.im ≤ (e.2 : ℝ) + 1}

def cellSq (c : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | (c.1 : ℝ) ≤ z.re ∧ z.re ≤ (c.1 : ℝ) + 1 ∧ (c.2 : ℝ) ≤ z.im ∧ z.im ≤ (c.2 : ℝ) + 1}

def cellCenter (c : ℤ × ℤ) : ℂ :=
  (((c.1 : ℝ) + 1 / 2 : ℝ) : ℂ) + (((c.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * Complex.I

def stepSeg (p q : ℤ × ℤ) : Set ℂ :=
  segment ℝ (gridPt p) (gridPt q)

lemma isClosed_cellSq (c : ℤ × ℤ) : IsClosed (cellSq c) := by
  unfold cellSq
  refine (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)))

lemma cellCenter_mem_cellSq (c : ℤ × ℤ) : cellCenter c ∈ cellSq c := by
  simp only [cellSq, cellCenter, Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
    sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add]
  constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

lemma stepSeg_eq_hSeg_right (p : ℤ × ℤ) : stepSeg p (p.1 + 1, p.2) = hSeg p := by
  ext z
  simp only [stepSeg, segment_eq_image, hSeg, gridPt, Set.mem_image, Set.mem_Icc,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.mul_im, Complex.one_re, Complex.one_im, Int.cast_add, Int.cast_one]
    constructor <;> [linarith; constructor <;> linarith]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨z.re - (p.1 : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Int.cast_add, Int.cast_one]
      ring
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Int.cast_add, Int.cast_one]
      linarith

lemma stepSeg_eq_vSeg_up (p : ℤ × ℤ) : stepSeg p (p.1, p.2 + 1) = vSeg p := by
  ext z
  simp only [stepSeg, segment_eq_image, vSeg, gridPt, Set.mem_image, Set.mem_Icc,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Int.cast_add, Int.cast_one]
    constructor <;> [linarith; constructor <;> linarith]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨z.im - (p.2 : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Int.cast_add, Int.cast_one]
      linarith
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Int.cast_add, Int.cast_one]
      ring

lemma stepSeg_symm (p q : ℤ × ℤ) : stepSeg p q = stepSeg q p :=
  segment_symm ℝ (gridPt p) (gridPt q)

lemma stepH_eq_one_seg {p q e : ℤ × ℤ} (h : stepH p q e = 1) : hSeg e = stepSeg p q := by
  unfold stepH at h
  split_ifs at h with hc
  · rcases hc with ⟨hq, he⟩ | ⟨hq, he⟩
    · rw [he, hq]; exact (stepSeg_eq_hSeg_right p).symm
    · rw [he, hq, stepSeg_symm]
      have h1 := stepSeg_eq_hSeg_right (p.1 - 1, p.2)
      have hp : ((p.1 - 1, p.2).1 + 1, (p.1 - 1, p.2).2) = p := by ext <;> simp
      rw [hp] at h1
      exact h1.symm
  · exact absurd h (by decide)

lemma stepV_eq_one_seg {p q e : ℤ × ℤ} (h : stepV p q e = 1) : vSeg e = stepSeg p q := by
  unfold stepV at h
  split_ifs at h with hc
  · rcases hc with ⟨hq, he⟩ | ⟨hq, he⟩
    · rw [he, hq]; exact (stepSeg_eq_vSeg_up p).symm
    · rw [he, hq, stepSeg_symm]
      have h1 := stepSeg_eq_vSeg_up (p.1, p.2 - 1)
      have hp : ((p.1, p.2 - 1).1, (p.1, p.2 - 1).2 + 1) = p := by ext <;> simp
      rw [hp] at h1
      exact h1.symm
  · exact absurd h (by decide)

/-! ### Part 2: Closed-square parity separation for connected sets in `ℂ` -/

lemma parity_eq_of_mem_cellSq_inter {h v : ℤ × ℤ → ZMod 2} {B : ℤ}
    (hbd : ∀ p : ℤ × ℤ, bdry h v p = 0)
    (hsuppH : ∀ k y : ℤ, B ≤ k → h (k, y) = 0)
    (hsuppV : ∀ k y : ℤ, B < k → v (k, y) = 0)
    {c₁ c₂ : ℤ × ℤ} {z : ℂ} (hz₁ : z ∈ cellSq c₁) (hz₂ : z ∈ cellSq c₂)
    (hH : ∀ e, h e ≠ 0 → z ∉ hSeg e) (hV : ∀ e, v e ≠ 0 → z ∉ vSeg e) :
    parity v B c₁ = parity v B c₂ := by
  rcases c₁ with ⟨i₁, j₁⟩
  rcases c₂ with ⟨i₂, j₂⟩
  rcases hz₁ with ⟨ha1, hb1, hc1, hd1⟩
  rcases hz₂ with ⟨ha2, hb2, hc2, hd2⟩
  have hdx : -1 ≤ i₂ - i₁ ∧ i₂ - i₁ ≤ 1 := by
    have h1 : (i₁ : ℝ) ≤ (i₂ : ℝ) + 1 := ha1.trans hb2
    have h2 : (i₂ : ℝ) ≤ (i₁ : ℝ) + 1 := ha2.trans hb1
    have h1' : i₁ ≤ i₂ + 1 := by exact_mod_cast h1
    have h2' : i₂ ≤ i₁ + 1 := by exact_mod_cast h2
    omega
  have hdy : -1 ≤ j₂ - j₁ ∧ j₂ - j₁ ≤ 1 := by
    have h1 : (j₁ : ℝ) ≤ (j₂ : ℝ) + 1 := hc1.trans hd2
    have h2 : (j₂ : ℝ) ≤ (j₁ : ℝ) + 1 := hc2.trans hd1
    have h1' : j₁ ≤ j₂ + 1 := by exact_mod_cast h1
    have h2' : j₂ ≤ j₁ + 1 := by exact_mod_cast h2
    omega
  have hstepX : ∀ i j : ℤ, (i : ℝ) + 1 = z.re → (j : ℝ) ≤ z.im → z.im ≤ (j : ℝ) + 1 →
      parity v B (i, j) = parity v B (i + 1, j) := by
    intro i j hre him1 him2
    have hst := parity_step_right v B (i, j) (fun k hk => hsuppV k j hk)
    have hv0 : v (i + 1, j) = 0 := by
      by_contra hne
      apply hV (i + 1, j) hne
      exact ⟨by push_cast; linarith, him1, him2⟩
    rw [hv0] at hst
    exact zmod2_eq_of_add_eq_zero hst
  have hstepY : ∀ i j : ℤ, (i : ℝ) ≤ z.re → z.re ≤ (i : ℝ) + 1 → (j : ℝ) + 1 = z.im →
      parity v B (i, j) = parity v B (i, j + 1) := by
    intro i j hre1 hre2 him
    have hst := parity_step_up h v B (i, j) hbd (fun k hk => hsuppH k (j + 1) hk)
    have hh0 : h (i, j + 1) = 0 := by
      by_contra hne
      apply hH (i, j + 1) hne
      exact ⟨hre1, hre2, by push_cast; linarith⟩
    rw [hh0] at hst
    exact zmod2_eq_of_add_eq_zero hst
  -- Walk from (i₁, j₁) to (i₂, j₁), then to (i₂, j₂)
  have h1 : parity v B (i₁, j₁) = parity v B (i₂, j₁) := by
    have hcase : i₂ = i₁ ∨ i₂ = i₁ + 1 ∨ i₁ = i₂ + 1 := by omega
    rcases hcase with rfl | rfl | rfl
    · rfl
    · have hre : (i₁ : ℝ) + 1 = z.re := by push_cast at ha2; linarith
      exact hstepX i₁ j₁ hre hc1 hd1
    · have hre : (i₂ : ℝ) + 1 = z.re := by push_cast at ha1; linarith
      exact (hstepX i₂ j₁ hre hc1 hd1).symm
  have h2 : parity v B (i₂, j₁) = parity v B (i₂, j₂) := by
    have hcase : j₂ = j₁ ∨ j₂ = j₁ + 1 ∨ j₁ = j₂ + 1 := by omega
    rcases hcase with rfl | rfl | rfl
    · rfl
    · have him : (j₁ : ℝ) + 1 = z.im := by push_cast at hc2; linarith
      exact hstepY i₂ j₁ ha2 hb2 him
    · have him : (j₂ : ℝ) + 1 = z.im := by push_cast at hc1; linarith
      exact (hstepY i₂ j₂ ha2 hb2 him).symm
  exact h1.trans h2

lemma parity_const_on_connected {h v : ℤ × ℤ → ZMod 2} {B : ℤ} (_hB : 1 ≤ B)
    (hbd : ∀ p : ℤ × ℤ, bdry h v p = 0)
    (hsuppH : ∀ k y : ℤ, B ≤ k → h (k, y) = 0)
    (hsuppV : ∀ k y : ℤ, B < k → v (k, y) = 0)
    {K : Set ℂ} (hK : IsConnected K)
    (hK_bdd : ∀ z ∈ K, -(B : ℝ) ≤ z.re ∧ z.re ≤ (B : ℝ) ∧ -(B : ℝ) ≤ z.im ∧ z.im ≤ (B : ℝ))
    (hKH : ∀ e, h e ≠ 0 → Disjoint K (hSeg e))
    (hKV : ∀ e, v e ≠ 0 → Disjoint K (vSeg e))
    {c₁ c₂ : ℤ × ℤ} {z₁ z₂ : ℂ}
    (hz₁K : z₁ ∈ K) (hz₁c : z₁ ∈ cellSq c₁)
    (hz₂K : z₂ ∈ K) (hz₂c : z₂ ∈ cellSq c₂) :
    parity v B c₁ = parity v B c₂ := by
  classical
  let box : Finset (ℤ × ℤ) := Finset.Icc (-B - 1) (B + 1) ×ˢ Finset.Icc (-B - 1) (B + 1)
  let U (b : ZMod 2) : Set ℂ := ⋃ c ∈ box.filter (fun c => parity v B c = b), cellSq c
  have hclosed : ∀ b : ZMod 2, IsClosed (U b) := fun b =>
    (Finset.finite_toSet _).isClosed_biUnion fun c _ => isClosed_cellSq c
  have hcov : K ⊆ U 0 ∪ U 1 := by
    intro z hz
    let c : ℤ × ℤ := (⌊z.re⌋, ⌊z.im⌋)
    have hzc : z ∈ cellSq c := ⟨Int.floor_le z.re, (Int.lt_floor_add_one z.re).le,
      Int.floor_le z.im, (Int.lt_floor_add_one z.im).le⟩
    have hb := hK_bdd z hz
    have hc_box : c ∈ box := by
      simp only [box, Finset.mem_product, Finset.mem_Icc, c]
      have h1 : -B - 1 ≤ ⌊z.re⌋ := by
        have : ((-B : ℤ) : ℝ) ≤ z.re := by push_cast; exact hb.1
        have := Int.le_floor.mpr this; omega
      have h2 : ⌊z.re⌋ ≤ B + 1 := by
        have : z.re < ((B + 1 : ℤ) : ℝ) := by push_cast; linarith
        have := Int.floor_lt.mpr this; omega
      have h3 : -B - 1 ≤ ⌊z.im⌋ := by
        have : ((-B : ℤ) : ℝ) ≤ z.im := by push_cast; exact hb.2.2.1
        have := Int.le_floor.mpr this; omega
      have h4 : ⌊z.im⌋ ≤ B + 1 := by
        have : z.im < ((B + 1 : ℤ) : ℝ) := by push_cast; linarith
        have := Int.floor_lt.mpr this; omega
      exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rcases zmod2_eq_zero_or_one (parity v B c) with hp0 | hp1
    · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hc_box, hp0⟩) hzc)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hc_box, hp1⟩) hzc)
  have hdisj : Disjoint (K ∩ U 0) (K ∩ U 1) := by
    rw [Set.disjoint_left]
    intro z ⟨hzK, hz0⟩ ⟨_, hz1⟩
    simp only [U, Set.mem_iUnion, Finset.mem_filter] at hz0 hz1
    rcases hz0 with ⟨d₀, ⟨_, hp0⟩, hzd₀⟩
    rcases hz1 with ⟨d₁, ⟨_, hp1⟩, hzd₁⟩
    have heq := parity_eq_of_mem_cellSq_inter hbd hsuppH hsuppV hzd₀ hzd₁
      (fun e he => Set.disjoint_left.mp (hKH e he) hzK)
      (fun e he => Set.disjoint_left.mp (hKV e he) hzK)
    rw [hp0, hp1] at heq
    exact absurd heq (by decide)
  by_contra hne
  -- Show z₁ and z₂ land in opposite U b, contradicting IsPreconnected K!
  have hz_mem_U : ∀ {z : ℂ} {c : ℤ × ℤ}, z ∈ K → z ∈ cellSq c → z ∈ U (parity v B c) := by
    intro z c hzK hzc
    rcases hcov hzK with h0 | h1
    · simp only [U, Set.mem_iUnion, Finset.mem_filter] at h0
      rcases h0 with ⟨d, ⟨hd_box, hpd⟩, hzd⟩
      have heq := parity_eq_of_mem_cellSq_inter hbd hsuppH hsuppV hzc hzd
        (fun e he => Set.disjoint_left.mp (hKH e he) hzK)
        (fun e he => Set.disjoint_left.mp (hKV e he) hzK)
      rw [heq, hpd]
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hd_box, hpd⟩) hzd
    · simp only [U, Set.mem_iUnion, Finset.mem_filter] at h1
      rcases h1 with ⟨d, ⟨hd_box, hpd⟩, hzd⟩
      have heq := parity_eq_of_mem_cellSq_inter hbd hsuppH hsuppV hzc hzd
        (fun e he => Set.disjoint_left.mp (hKH e he) hzK)
        (fun e he => Set.disjoint_left.mp (hKV e he) hzK)
      rw [heq, hpd]
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hd_box, hpd⟩) hzd
  have hne01 : (K ∩ U 0).Nonempty ∧ (K ∩ U 1).Nonempty := by
    rcases zmod2_eq_zero_or_one (parity v B c₁) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (parity v B c₂) with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact ⟨⟨z₁, hz₁K, h1 ▸ hz_mem_U hz₁K hz₁c⟩, ⟨z₂, hz₂K, h2 ▸ hz_mem_U hz₂K hz₂c⟩⟩
    · exact ⟨⟨z₂, hz₂K, h2 ▸ hz_mem_U hz₂K hz₂c⟩, ⟨z₁, hz₁K, h1 ▸ hz_mem_U hz₁K hz₁c⟩⟩
    · exact absurd (h1.trans h2.symm) hne
  have hpre := hK.isPreconnected
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hpre
  have hsub := hpre (U 0) (U 1) (hclosed 0) (hclosed 1) hcov
    (Set.disjoint_iff_inter_eq_empty.mp (by
      rw [Set.disjoint_left]
      intro z hzK ⟨hz0, hz1⟩
      exact Set.disjoint_left.mp hdisj ⟨hzK, hz0⟩ ⟨hzK, hz1⟩))
  rcases hsub with hsub0 | hsub1
  · rcases hne01.2 with ⟨z, hzK, hz1⟩
    exact Set.disjoint_left.mp hdisj ⟨hzK, hsub0 hzK⟩ ⟨hzK, hz1⟩
  · rcases hne01.1 with ⟨z, hzK, hz0⟩
    exact Set.disjoint_left.mp hdisj ⟨hzK, hz0⟩ ⟨hzK, hsub1 hzK⟩

/-! ### Part 3: Zero parity inside `Sq(2L)` and along non-boundary walks `P_k` -/

lemma parity_zero_in_box {h v : ℤ × ℤ → ZMod 2} {R : ℕ} {B : ℤ}
    (hR : 1 ≤ R)
    (hbd : ∀ p : ℤ × ℤ, bdry h v p = 0)
    (hsuppH : ∀ k y : ℤ, B ≤ k → h (k, y) = 0)
    (hsuppV : ∀ k y : ℤ, B < k → v (k, y) = 0)
    (h0 : parity v B (0, 0) = 0)
    (hnoH : ∀ x y : ℤ, -(R : ℤ) ≤ x → x < (R : ℤ) → -(R : ℤ) < y → y < (R : ℤ) → h (x, y) = 0)
    (hnoV : ∀ x y : ℤ, -(R : ℤ) < x → x < (R : ℤ) → -(R : ℤ) ≤ y → y < (R : ℤ) → v (x, y) = 0)
    (c : ℤ × ℤ) (hc : -(R : ℤ) ≤ c.1 ∧ c.1 < (R : ℤ) ∧ -(R : ℤ) ≤ c.2 ∧ c.2 < (R : ℤ)) :
    parity v B c = 0 := by
  -- First move horizontally from (0, 0) to (c.1, 0), then vertically to (c.1, c.2)
  have hrow0 : ∀ x : ℤ, -(R : ℤ) ≤ x → x < (R : ℤ) → parity v B (x, 0) = 0 := by
    intro x hx1 hx2
    by_cases hpos : 0 ≤ x
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos
      subst hn; clear hpos
      induction n with
      | zero => exact h0
      | succ n ih =>
        have hst := parity_step_right v B (n, 0) (fun k hk => hsuppV k 0 hk)
        have hv0 : v (↑n + 1, 0) = 0 := hnoV (↑n + 1) 0 (by omega) (by omega) (by omega) (by omega)
        rw [hv0, ih (by omega) (by omega), zero_add] at hst
        simpa [Nat.cast_add, Nat.cast_one] using hst
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -x by omega)
      have hx : x = -(n : ℤ) := by omega
      subst hx; clear hpos hn
      induction n with
      | zero => simpa using h0
      | succ n ih =>
        have hst := parity_step_right v B (-(↑(n + 1) : ℤ), 0) (fun k hk => hsuppV k 0 hk)
        have hadd : -(↑(n + 1) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
        rw [hadd] at hst
        have hv0 : v (-(n : ℤ), 0) = 0 := hnoV (-(n : ℤ)) 0 (by omega) (by omega) (by omega) (by omega)
        rw [hv0, ih (by omega) (by omega), add_zero] at hst
        exact hst
  have hcol : ∀ y : ℤ, -(R : ℤ) ≤ y → y < (R : ℤ) → parity v B (c.1, y) = 0 := by
    intro y hy1 hy2
    by_cases hpos : 0 ≤ y
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos
      subst hn; clear hpos
      induction n with
      | zero => exact hrow0 c.1 hc.1 hc.2.1
      | succ n ih =>
        have hst := parity_step_up h v B (c.1, n) hbd (fun k hk => hsuppH k _ hk)
        have hh0 : h (c.1, ↑n + 1) = 0 := hnoH c.1 (↑n + 1) hc.1 hc.2.1 (by omega) (by omega)
        rw [hh0, ih (by omega) (by omega), zero_add] at hst
        simpa [Nat.cast_add, Nat.cast_one] using hst
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -y by omega)
      have hy : y = -(n : ℤ) := by omega
      subst hy; clear hpos hn
      induction n with
      | zero => simpa using hrow0 c.1 hc.1 hc.2.1
      | succ n ih =>
        have hst := parity_step_up h v B (c.1, -(↑(n + 1) : ℤ)) hbd (fun k hk => hsuppH k _ hk)
        have hadd : -(↑(n + 1) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
        rw [hadd] at hst
        have hh0 : h (c.1, -(n : ℤ)) = 0 := hnoH c.1 (-(n : ℤ)) hc.1 hc.2.1 (by omega) (by omega)
        rw [hh0, ih (by omega) (by omega), add_zero] at hst
        exact hst
  exact hcol c.2 hc.2.2.1 hc.2.2.2

/-- If none of the 4 edges incident to vertex `w` is in `(h, v)`, then all 4 dual cells
touching `w` have the exact same parity. -/
lemma parity_four_cells_around_vertex {h v : ℤ × ℤ → ZMod 2} {B : ℤ}
    (hbd : ∀ p : ℤ × ℤ, bdry h v p = 0)
    (hsuppH : ∀ k y : ℤ, B ≤ k → h (k, y) = 0)
    (hsuppV : ∀ k y : ℤ, B < k → v (k, y) = 0)
    (w : ℤ × ℤ)
    (hHr : h w = 0) (_hHl : h (w.1 - 1, w.2) = 0)
    (hVu : v w = 0) (hVd : v (w.1, w.2 - 1) = 0)
    (c₁ c₂ : ℤ × ℤ)
    (hc₁ : (c₁.1 = w.1 ∨ c₁.1 = w.1 - 1) ∧ (c₁.2 = w.2 ∨ c₁.2 = w.2 - 1))
    (hc₂ : (c₂.1 = w.1 ∨ c₂.1 = w.1 - 1) ∧ (c₂.2 = w.2 ∨ c₂.2 = w.2 - 1)) :
    parity v B c₁ = parity v B c₂ := by
  have hbase : ∀ c : ℤ × ℤ, (c.1 = w.1 ∨ c.1 = w.1 - 1) ∧ (c.2 = w.2 ∨ c.2 = w.2 - 1) →
      parity v B c = parity v B w := by
    intro c ⟨hx, hy⟩
    have hstep1 : parity v B (c.1, c.2) = parity v B (w.1, c.2) := by
      rcases hx with hx' | hx'
      · rw [hx']
      · rw [hx']
        have hst := parity_step_right v B (w.1 - 1, c.2) (fun k hk => hsuppV k c.2 hk)
        have hadd : w.1 - 1 + 1 = w.1 := by ring
        rw [hadd] at hst
        have hv0 : v (w.1, c.2) = 0 := by rcases hy with hy' | hy' <;> rw [hy'] <;> assumption
        rw [hv0] at hst
        exact zmod2_eq_of_add_eq_zero hst
    have hstep2 : parity v B (w.1, c.2) = parity v B (w.1, w.2) := by
      rcases hy with hy' | hy'
      · rw [hy']
      · rw [hy']
        have hst := parity_step_up h v B (w.1, w.2 - 1) hbd (fun k hk => hsuppH k _ hk)
        have hadd : w.2 - 1 + 1 = w.2 := by ring
        rw [hadd, hHr] at hst
        exact zmod2_eq_of_add_eq_zero hst
    exact hstep1.trans hstep2
  exact (hbase c₁ hc₁).trans (hbase c₂ hc₂).symm

/-- Walk induction: if `P` is a grid walk whose initial vertex `w₀` has a touching cell with
parity 0, and every vertex of `P` (except possibly `getLast`) has no incident edges in `(h, v)`,
then every cell touching any non-last vertex of `P` has parity 0. -/
lemma parity_zero_along_walk {h v : ℤ × ℤ → ZMod 2} {B : ℤ}
    (hbd : ∀ p : ℤ × ℤ, bdry h v p = 0)
    (hsuppH : ∀ k y : ℤ, B ≤ k → h (k, y) = 0)
    (hsuppV : ∀ k y : ℤ, B < k → v (k, y) = 0) :
    ∀ (P : List (ℤ × ℤ)) (hP : P ≠ []), P.Nodup → IsGridWalk P →
      (∀ w ∈ P, w ≠ P.getLast hP →
        h w = 0 ∧ h (w.1 - 1, w.2) = 0 ∧ v w = 0 ∧ v (w.1, w.2 - 1) = 0) →
      (∃ c : ℤ × ℤ, (c.1 = (P.head hP).1 ∨ c.1 = (P.head hP).1 - 1) ∧
        (c.2 = (P.head hP).2 ∨ c.2 = (P.head hP).2 - 1) ∧ parity v B c = 0) →
      ∀ w ∈ P, w ≠ P.getLast hP →
        ∀ c : ℤ × ℤ, (c.1 = w.1 ∨ c.1 = w.1 - 1) ∧ (c.2 = w.2 ∨ c.2 = w.2 - 1) →
          parity v B c = 0
  | [], hP, _, _, _, _, _, _, _ => absurd rfl hP
  | [a], _, _, _, _, _, w, hw, hne => by
    simp only [List.mem_singleton] at hw
    exact absurd hw hne
  | a :: b :: rest, _, hnd, ⟨hadj, hrest⟩, hno, ⟨c₀, hc₀1, hc₀2, hc₀p⟩, w, hw, hne => by
    have ha_ne : a ≠ (a :: b :: rest).getLast (List.cons_ne_nil _ _) := by
      rw [List.getLast_cons (List.cons_ne_nil _ _)]
      intro h
      exact (List.nodup_cons.mp hnd).1 (h ▸ List.getLast_mem (List.cons_ne_nil _ _))
    have ha_free : h a = 0 ∧ h (a.1 - 1, a.2) = 0 ∧ v a = 0 ∧ v (a.1, a.2 - 1) = 0 :=
      hno a List.mem_cons_self ha_ne
    have hall_a : ∀ c : ℤ × ℤ, (c.1 = a.1 ∨ c.1 = a.1 - 1) ∧ (c.2 = a.2 ∨ c.2 = a.2 - 1) →
        parity v B c = 0 := fun c hc =>
      (parity_four_cells_around_vertex hbd hsuppH hsuppV a
        ha_free.1 ha_free.2.1 ha_free.2.2.1 ha_free.2.2.2 c c₀ hc ⟨hc₀1, hc₀2⟩).trans hc₀p
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hall_a
    · -- Find a shared cell between a and b!
      have hshared : ∃ c : ℤ × ℤ, (c.1 = b.1 ∨ c.1 = b.1 - 1) ∧ (c.2 = b.2 ∨ c.2 = b.2 - 1) ∧
          parity v B c = 0 := by
        rcases hadj with rfl | rfl | rfl | rfl
        · exact ⟨a, Or.inr (by simp), Or.inl rfl, hall_a a ⟨Or.inl rfl, Or.inl rfl⟩⟩
        · exact ⟨(a.1 - 1, a.2), Or.inl rfl, Or.inl rfl,
            hall_a (a.1 - 1, a.2) ⟨Or.inr rfl, Or.inl rfl⟩⟩
        · exact ⟨a, Or.inl rfl, Or.inr (by simp), hall_a a ⟨Or.inl rfl, Or.inl rfl⟩⟩
        · exact ⟨(a.1, a.2 - 1), Or.inl rfl, Or.inl rfl,
            hall_a (a.1, a.2 - 1) ⟨Or.inl rfl, Or.inr rfl⟩⟩
      have hno' : ∀ u ∈ b :: rest, u ≠ (b :: rest).getLast (List.cons_ne_nil _ _) →
          h u = 0 ∧ h (u.1 - 1, u.2) = 0 ∧ v u = 0 ∧ v (u.1, u.2 - 1) = 0 := by
        intro u hu hune
        refine hno u (List.mem_cons_of_mem a hu) ?_
        rwa [List.getLast_cons (List.cons_ne_nil b rest)]
      have hne' : w ≠ (b :: rest).getLast (List.cons_ne_nil _ _) := by
        rwa [List.getLast_cons (List.cons_ne_nil b rest)] at hne
      exact parity_zero_along_walk hbd hsuppH hsuppV (b :: rest) (List.cons_ne_nil _ _)
        (List.nodup_cons.mp hnd).2 hrest hno' hshared w hw' hne'

/-! ### Part 4: Continuous path to simple crossing grid walk -/

lemma exists_crossing_grid_walk {W : Set ℂ}
    {L : ℕ} (hL : 4 ≤ L)
    {p_in p_out : ℂ}
    (hin_box : |p_in.re| < (2 * L : ℝ) ∧ |p_in.im| < (2 * L : ℝ))
    (hout_box : (4 * L : ℝ) + 2 < max |p_out.re| |p_out.im|)
    (hbuf : ∃ γ : unitInterval → ℂ, Continuous γ ∧ γ 0 = p_in ∧ γ 1 = p_out ∧
      ∀ t : unitInterval, Metric.ball (γ t) 3 ⊆ W) :
    ∃ (P : List (ℤ × ℤ)) (hP : P ≠ []),
      P.Nodup ∧ IsGridWalk P ∧
      max |(P.head hP).1| |(P.head hP).2| = (2 * L : ℤ) ∧
      max |(P.getLast hP).1| |(P.getLast hP).2| = (4 * L : ℤ) ∧
      (∀ w ∈ P, w ≠ P.head hP → w ≠ P.getLast hP →
        (2 * L : ℤ) < max |w.1| |w.2| ∧ max |w.1| |w.2| < (4 * L : ℤ)) ∧
      (∀ p ∈ List.zip P P.tail, stepSeg p.1 p.2 ⊆ W) := by
  rcases hbuf with ⟨γ, hγ_cont, hγ0, hγ1, hγ_ball⟩
  -- Uniform continuity of γ on unitInterval gives K ≥ 1 with steps < 1/2
  have hunif : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous hγ_cont
  rw [Metric.uniformContinuous_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (1 / 2) (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hK_pos : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0] at hK; simp at hK
    have : (0 : ℝ) < 1 / δ := by positivity
    linarith
  let pt (j : ℕ) : unitInterval :=
    ⟨min 1 ((j : ℝ) / (K : ℝ)), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩
  let q (j : ℕ) : ℤ × ℤ := (⌊(γ (pt j)).re⌋, ⌊(γ (pt j)).im⌋)
  have hq_close : ∀ j : ℕ, j < K →
      |(q (j + 1)).1 - (q j).1| ≤ 1 ∧ |(q (j + 1)).2 - (q j).2| ≤ 1 := by
    intro j hj
    have hd_t : dist (pt (j + 1)) (pt j) < δ := by
      change |min 1 (((j + 1 : ℕ) : ℝ) / (K : ℝ)) - min 1 ((j : ℝ) / (K : ℝ))| < δ
      have h1 : ((j + 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : j + 1 ≤ K)
      have h2 : (j : ℝ) / (K : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : j ≤ K)
      rw [min_eq_right h1, min_eq_right h2, ← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
        abs_of_nonneg (by positivity)]
      rw [div_lt_iff₀ (by positivity)]
      have hK' : 1 / δ < (K : ℝ) := hK
      rwa [div_lt_iff₀ hδ_pos, mul_comm] at hK'
    have hdist : dist (γ (pt (j + 1))) (γ (pt j)) < 1 / 2 := hδ hd_t
    have hre : |(γ (pt (j + 1))).re - (γ (pt j)).re| < 1 / 2 := by
      have h1 : |(γ (pt (j + 1)) - γ (pt j)).re| ≤ ‖γ (pt (j + 1)) - γ (pt j)‖ :=
        Complex.abs_re_le_norm _
      rw [Complex.sub_re, ← dist_eq_norm] at h1
      exact h1.trans_lt hdist
    have him : |(γ (pt (j + 1))).im - (γ (pt j)).im| < 1 / 2 := by
      have h1 : |(γ (pt (j + 1)) - γ (pt j)).im| ≤ ‖γ (pt (j + 1)) - γ (pt j)‖ :=
        Complex.abs_im_le_norm _
      rw [Complex.sub_im, ← dist_eq_norm] at h1
      exact h1.trans_lt hdist
    have hfl : ∀ a b : ℝ, |a - b| < 1 / 2 → |⌊a⌋ - ⌊b⌋| ≤ 1 := by
      intro a b hab
      have h1 := Int.floor_le a
      have h2 := Int.lt_floor_add_one a
      have h3 := Int.floor_le b
      have h4 := Int.lt_floor_add_one b
      rw [abs_lt] at hab
      have hup : (⌊a⌋ : ℝ) - (⌊b⌋ : ℝ) < 2 := by linarith
      have hlo : -2 < (⌊a⌋ : ℝ) - (⌊b⌋ : ℝ) := by linarith
      have hup' : ⌊a⌋ - ⌊b⌋ < 2 := by exact_mod_cast hup
      have hlo' : -2 < ⌊a⌋ - ⌊b⌋ := by exact_mod_cast hlo
      rw [abs_le]; omega
    exact ⟨hfl _ _ hre, hfl _ _ him⟩
  -- Helper: expand a single step q j → q (j+1) into 0, 1, or 2 grid steps inside ball (γ (pt j)) 3
  let bridge (a b : ℤ × ℤ) : List (ℤ × ℤ) :=
    if a = b then []
    else if a.1 = b.1 ∨ a.2 = b.2 then [b]
    else [(b.1, a.2), b]
  -- Build raw walk from q 0 to q K by recursion on k ≤ K
  have hbuild : ∀ k ≤ K, ∃ (R : List (ℤ × ℤ)) (hR : R ≠ []),
      IsGridWalk R ∧ R.head hR = q 0 ∧ R.getLast hR = q k ∧
      ∀ p ∈ List.zip R R.tail, stepSeg p.1 p.2 ⊆ W := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨[q 0], List.cons_ne_nil _ _, trivial, rfl, rfl, by simp⟩
    | succ k ih =>
      obtain ⟨R, hR, hRw, hRhead, hRlast, hRseg⟩ := ih (by omega)
      have hcl := hq_close k (by omega)
      -- Every grid point within L∞ distance 1 of q k has Euclidean distance < 3 from γ (pt k)
      have hpt_ball : ∀ w : ℤ × ℤ, |w.1 - (q k).1| ≤ 1 → |w.2 - (q k).2| ≤ 1 →
          gridPt w ∈ Metric.ball (γ (pt k)) 3 := by
        intro w hw1 hw2
        rw [Metric.mem_ball, dist_eq_norm]
        have hre : |(gridPt w - γ (pt k)).re| ≤ 2 := by
          have hfl1 := Int.floor_le (γ (pt k)).re
          have hfl2 := Int.lt_floor_add_one (γ (pt k)).re
          have h1 : -1 ≤ (w.1 : ℝ) - (⌊(γ (pt k)).re⌋ : ℝ) ∧
              (w.1 : ℝ) - (⌊(γ (pt k)).re⌋ : ℝ) ≤ 1 := by
            have hab := abs_le.mp hw1
            exact ⟨by exact_mod_cast hab.1, by exact_mod_cast hab.2⟩
          simp only [Complex.sub_re, gridPt, Complex.add_re, Complex.intCast_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero]
          rw [abs_le]; constructor <;> linarith
        have him : |(gridPt w - γ (pt k)).im| ≤ 2 := by
          have hfl1 := Int.floor_le (γ (pt k)).im
          have hfl2 := Int.lt_floor_add_one (γ (pt k)).im
          have h1 : -1 ≤ (w.2 : ℝ) - (⌊(γ (pt k)).im⌋ : ℝ) ∧
              (w.2 : ℝ) - (⌊(γ (pt k)).im⌋ : ℝ) ≤ 1 := by
            have hab := abs_le.mp hw2
            exact ⟨by exact_mod_cast hab.1, by exact_mod_cast hab.2⟩
          simp only [Complex.sub_im, gridPt, Complex.add_im, Complex.intCast_im, Complex.mul_im,
            Complex.intCast_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          rw [abs_le]; constructor <;> linarith
        have hsq : ‖gridPt w - γ (pt k)‖ ^ 2 < 3 ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have h1 : (gridPt w - γ (pt k)).re ^ 2 ≤ 4 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (gridPt w - γ (pt k)).re]
          have h2 : (gridPt w - γ (pt k)).im ^ 2 ≤ 4 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (gridPt w - γ (pt k)).im]
          nlinarith
        nlinarith [norm_nonneg (gridPt w - γ (pt k))]
      have hseg_in : ∀ u v : ℤ × ℤ, |u.1 - (q k).1| ≤ 1 → |u.2 - (q k).2| ≤ 1 →
          |v.1 - (q k).1| ≤ 1 → |v.2 - (q k).2| ≤ 1 → stepSeg u v ⊆ W := by
        intro u v hu1 hu2 hv1 hv2
        exact ((convex_ball (γ (pt k)) 3).segment_subset
          (hpt_ball u hu1 hu2) (hpt_ball v hv1 hv2)).trans (hγ_ball (pt k))
      -- Helper to append a single adjacent vertex to a walk
      have happ1 : ∀ (U : List (ℤ × ℤ)) (hU : U ≠ []) (v : ℤ × ℤ),
          IsGridWalk U → GridAdj (U.getLast hU) v →
          stepSeg (U.getLast hU) v ⊆ W →
          (∀ p ∈ List.zip U U.tail, stepSeg p.1 p.2 ⊆ W) →
          ∃ (U' : List (ℤ × ℤ)) (hU' : U' ≠ []),
            IsGridWalk U' ∧ U'.head hU' = U.head hU ∧ U'.getLast hU' = v ∧
            ∀ p ∈ List.zip U' U'.tail, stepSeg p.1 p.2 ⊆ W := by
        intro U hU v hUw hadj hseg hUseg
        refine ⟨U ++ [v], List.append_ne_nil_of_right_ne_nil U (List.cons_ne_nil _ _), ?_, ?_, ?_, ?_⟩
        · clear hUseg hseg
          induction U with
          | nil => exact absurd rfl hU
          | cons x xs ihU =>
            cases xs with
            | nil =>
              simp only [List.getLast_singleton] at hadj
              exact ⟨hadj, trivial⟩
            | cons y ys =>
              simp only [List.cons_append]
              refine ⟨hUw.1, ihU (List.cons_ne_nil _ _) hUw.2 ?_⟩
              simpa [List.getLast_cons (List.cons_ne_nil y ys)] using hadj
        · rw [List.head_append_of_ne_nil hU]
        · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
        · intro p hp
          induction U with
          | nil => exact absurd rfl hU
          | cons x xs ihU =>
            cases xs with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.tail_cons, List.zip_cons_cons,
                List.zip_nil_right, List.mem_singleton] at hp
              subst hp
              simpa [List.getLast_singleton] using hseg
            | cons y ys =>
              simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
              rcases hp with rfl | hp'
              · exact hUseg (x, y) List.mem_cons_self
              · exact ihU (List.cons_ne_nil _ _) hUw.2
                  (by simpa [List.getLast_cons (List.cons_ne_nil y ys)] using hadj)
                  (by simpa [List.getLast_cons (List.cons_ne_nil y ys)] using hseg)
                  (fun q hq => hUseg q (List.mem_cons_of_mem _ hq)) hp'
      have hdx : (q (k + 1)).1 = (q k).1 ∨ (q (k + 1)).1 = (q k).1 + 1 ∨
          (q (k + 1)).1 = (q k).1 - 1 := by
        have := abs_le.mp hcl.1; omega
      have hdy : (q (k + 1)).2 = (q k).2 ∨ (q (k + 1)).2 = (q k).2 + 1 ∨
          (q (k + 1)).2 = (q k).2 - 1 := by
        have := abs_le.mp hcl.2; omega
      by_cases heq : q (k + 1) = q k
      · exact ⟨R, hR, hRw, hRhead, hRlast.trans heq.symm, hRseg⟩
      · by_cases haxis : (q (k + 1)).1 = (q k).1 ∨ (q (k + 1)).2 = (q k).2
        · have hadj : GridAdj (R.getLast hR) (q (k + 1)) := by
            rw [hRlast]; unfold GridAdj
            rcases haxis with hx | hy
            · rcases hdy with h | h | h
              · exact absurd (Prod.ext hx h) heq
              · exact Or.inr (Or.inr (Or.inl (Prod.ext hx h)))
              · exact Or.inr (Or.inr (Or.inr (Prod.ext hx h)))
            · rcases hdx with h | h | h
              · exact absurd (Prod.ext h hy) heq
              · exact Or.inl (Prod.ext h hy)
              · exact Or.inr (Or.inl (Prod.ext h hy))
          have hs : stepSeg (R.getLast hR) (q (k + 1)) ⊆ W := by
            rw [hRlast]
            exact hseg_in (q k) (q (k + 1)) (by simp) (by simp) hcl.1 hcl.2
          obtain ⟨R', hR', h1, h2, h3, h4⟩ := happ1 R hR (q (k + 1)) hRw hadj hs hRseg
          exact ⟨R', hR', h1, h2.trans hRhead, h3, h4⟩
        · push Not at haxis
          let mid : ℤ × ℤ := ((q (k + 1)).1, (q k).2)
          have hadj1 : GridAdj (R.getLast hR) mid := by
            rw [hRlast]; unfold GridAdj
            rcases hdx with h | h | h
            · exact absurd h haxis.1
            · exact Or.inl (Prod.ext h rfl)
            · exact Or.inr (Or.inl (Prod.ext h rfl))
          have hs1 : stepSeg (R.getLast hR) mid ⊆ W := by
            rw [hRlast]
            exact hseg_in (q k) mid (by simp) (by simp) hcl.1 (by simp [mid])
          obtain ⟨R1, hR1, h1w, h1head, h1last, h1seg⟩ := happ1 R hR mid hRw hadj1 hs1 hRseg
          have hadj2 : GridAdj (R1.getLast hR1) (q (k + 1)) := by
            rw [h1last]; unfold GridAdj
            rcases hdy with h | h | h
            · exact absurd h haxis.2
            · exact Or.inr (Or.inr (Or.inl (Prod.ext rfl h)))
            · exact Or.inr (Or.inr (Or.inr (Prod.ext rfl h)))
          have hs2 : stepSeg (R1.getLast hR1) (q (k + 1)) ⊆ W := by
            rw [h1last]
            exact hseg_in mid (q (k + 1)) hcl.1 (by simp [mid]) hcl.1 hcl.2
          obtain ⟨R2, hR2, h2w, h2head, h2last, h2seg⟩ := happ1 R1 hR1 (q (k + 1)) h1w hadj2 hs2 h1seg
          exact ⟨R2, hR2, h2w, h2head.trans (h1head.trans hRhead), h2last, h2seg⟩
  obtain ⟨R, hR, hRw, hRhead, hRlast, hRseg⟩ := hbuild K le_rfl
  -- Check start is inside [-2L, 2L] and end is outside [-4L, 4L]
  have hq0_in : max |(q 0).1| |(q 0).2| ≤ (2 * L : ℤ) := by
    have hpt0 : pt 0 = 0 := by ext; simp [pt]
    have hγ0' : γ (pt 0) = p_in := by rw [hpt0, hγ0]
    have h1 : |(⌊p_in.re⌋ : ℤ)| ≤ (2 * L : ℤ) := by
      have ha := Int.floor_le p_in.re
      have hb := Int.lt_floor_add_one p_in.re
      have hc := abs_lt.mp hin_box.1
      have hlo : -(2 * L : ℤ) ≤ ⌊p_in.re⌋ := by
        have : -((2 * L : ℤ) : ℝ) - 1 < (⌊p_in.re⌋ : ℝ) := by push_cast; linarith
        have : -(2 * L : ℤ) - 1 < ⌊p_in.re⌋ := by exact_mod_cast this
        omega
      have hhi : ⌊p_in.re⌋ ≤ (2 * L : ℤ) := by
        have : (⌊p_in.re⌋ : ℝ) < ((2 * L : ℤ) : ℝ) := by push_cast; linarith
        have : ⌊p_in.re⌋ < (2 * L : ℤ) := by exact_mod_cast this
        omega
      rw [abs_le]; exact ⟨hlo, hhi⟩
    have h2 : |(⌊p_in.im⌋ : ℤ)| ≤ (2 * L : ℤ) := by
      have ha := Int.floor_le p_in.im
      have hb := Int.lt_floor_add_one p_in.im
      have hc := abs_lt.mp hin_box.2
      have hlo : -(2 * L : ℤ) ≤ ⌊p_in.im⌋ := by
        have : -((2 * L : ℤ) : ℝ) - 1 < (⌊p_in.im⌋ : ℝ) := by push_cast; linarith
        have : -(2 * L : ℤ) - 1 < ⌊p_in.im⌋ := by exact_mod_cast this
        omega
      have hhi : ⌊p_in.im⌋ ≤ (2 * L : ℤ) := by
        have : (⌊p_in.im⌋ : ℝ) < ((2 * L : ℤ) : ℝ) := by push_cast; linarith
        have : ⌊p_in.im⌋ < (2 * L : ℤ) := by exact_mod_cast this
        omega
      rw [abs_le]; exact ⟨hlo, hhi⟩
    dsimp [q]; rw [hγ0']; exact max_le h1 h2
  have hqK_out : (4 * L : ℤ) ≤ max |(q K).1| |(q K).2| := by
    have hptK : pt K = 1 := by
      ext; simp only [pt, Set.Icc.coe_one, div_self (by positivity : (K : ℝ) ≠ 0), min_self]
    have hγ1' : γ (pt K) = p_out := by rw [hptK, hγ1]
    dsimp [q]; rw [hγ1']
    have hfl : ∀ a : ℝ, (4 * L : ℝ) + 2 < |a| → (4 * L : ℤ) ≤ |⌊a⌋| := by
      intro a ha
      have h1 := Int.floor_le a
      have h2 := Int.lt_floor_add_one a
      rcases lt_abs.mp ha with hpos | hneg
      · have h3 : ((4 * L : ℤ) : ℝ) < (⌊a⌋ : ℝ) := by push_cast; linarith
        have h3' : (4 * L : ℤ) < ⌊a⌋ := by exact_mod_cast h3
        exact (le_abs_self _).trans' h3'.le
      · have h3 : (⌊a⌋ : ℝ) < -((4 * L : ℤ) : ℝ) := by push_cast; linarith
        have h3' : ⌊a⌋ < -(4 * L : ℤ) := by exact_mod_cast h3
        exact (neg_le_abs _).trans' (by omega)
    rcases lt_max_iff.mp hout_box with hre | him
    · exact le_max_of_le_left (hfl _ hre)
    · exact le_max_of_le_right (hfl _ him)
  -- Trim R: find last vertex ≤ 2L and first subsequent vertex ≥ 4L!
  have hgrid_lip : ∀ a b : ℤ × ℤ, GridAdj a b →
      max |b.1| |b.2| ≤ max |a.1| |a.2| + 1 ∧ max |a.1| |a.2| ≤ max |b.1| |b.2| + 1 := by
    intro ⟨ax, ay⟩ ⟨bx, by'⟩ hadj
    rcases hadj with h | h | h | h <;> cases h <;> dsimp <;>
      simp only [abs_eq_max_neg] <;> omega
  -- Take a minimal-length subwalk of R whose head has max ≤ 2L and last has max ≥ 4L!
  have hex_sub : ∃ (S : List (ℤ × ℤ)) (hS : S ≠ []),
      IsGridWalk S ∧
      max |(S.head hS).1| |(S.head hS).2| ≤ (2 * L : ℤ) ∧
      (4 * L : ℤ) ≤ max |(S.getLast hS).1| |(S.getLast hS).2| ∧
      ∀ p ∈ List.zip S S.tail, stepSeg p.1 p.2 ⊆ W :=
    ⟨R, hR, hRw, hRhead ▸ hq0_in, hRlast ▸ hqK_out, hRseg⟩
  -- Strong induction on length to extract a walk with all interior vertices strictly in (2L, 4L)!
  have htrim : ∀ n : ℕ, ∀ (S : List (ℤ × ℤ)) (hS : S ≠ []), S.length = n →
      IsGridWalk S →
      max |(S.head hS).1| |(S.head hS).2| ≤ (2 * L : ℤ) →
      (4 * L : ℤ) ≤ max |(S.getLast hS).1| |(S.getLast hS).2| →
      (∀ p ∈ List.zip S S.tail, stepSeg p.1 p.2 ⊆ W) →
      ∃ (T : List (ℤ × ℤ)) (hT : T ≠ []),
        IsGridWalk T ∧
        max |(T.head hT).1| |(T.head hT).2| = (2 * L : ℤ) ∧
        max |(T.getLast hT).1| |(T.getLast hT).2| = (4 * L : ℤ) ∧
        (∀ w ∈ T, w ≠ T.head hT → w ≠ T.getLast hT →
          (2 * L : ℤ) < max |w.1| |w.2| ∧ max |w.1| |w.2| < (4 * L : ℤ)) ∧
        (∀ p ∈ List.zip T T.tail, stepSeg p.1 p.2 ⊆ W) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hS hlen hSw hhead hlast hseg
      cases S with
      | nil => exact absurd rfl hS
      | cons a rest =>
        cases rest with
        | nil =>
          simp only [List.head_cons, List.getLast_singleton] at hhead hlast
          omega
        | cons b rest' =>
          -- Check if any element of b :: rest' has max ≤ 2L (can drop a!)
          by_cases hlow : ∃ w ∈ b :: rest', max |w.1| |w.2| ≤ (2 * L : ℤ)
          · -- Drop the initial segment up to a point w ∈ b :: rest' with max ≤ 2L!
            obtain ⟨w, hw, hwle⟩ := hlow
            obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hw
            have hsub_len : (w :: l₂).length < n := by
              rw [← hlen, hsplit]; simp only [List.length_cons, List.length_append]; omega
            have hsub_w : IsGridWalk (w :: l₂) := by
              have hw_app : ∀ (u v : List (ℤ × ℤ)), IsGridWalk (u ++ v) → IsGridWalk v := by
                intro u; induction u with
                | nil => intro v hv; exact hv
                | cons x xs ihu =>
                  intro v hv; cases xs with
                  | nil => cases v with | nil => trivial | cons y ys => exact hv.2
                  | cons y ys => exact ihu v hv.2
              have : a :: b :: rest' = (a :: l₁) ++ (w :: l₂) := by simp [hsplit]
              rw [this] at hSw; exact hw_app (a :: l₁) (w :: l₂) hSw
            have hsub_last : (4 * L : ℤ) ≤ max |((w :: l₂).getLast (List.cons_ne_nil _ _)).1|
                |((w :: l₂).getLast (List.cons_ne_nil _ _)).2| := by
              have : (a :: b :: rest').getLast hS = (w :: l₂).getLast (List.cons_ne_nil _ _) := by
                rw [List.getLast_cons (List.cons_ne_nil _ _)]; simp [hsplit]
              rwa [← this]
            have hsub_seg : ∀ p ∈ List.zip (w :: l₂) (w :: l₂).tail, stepSeg p.1 p.2 ⊆ W := by
              intro p hp
              refine hseg p ?_
              have hsub_zip : ∀ (u v : List (ℤ × ℤ)),
                  ∀ q ∈ List.zip v v.tail, q ∈ List.zip (u ++ v) (u ++ v).tail := by
                intro u; induction u with
                | nil => intro v q hq; exact hq
                | cons x xs ihu =>
                  intro v q hq; cases xs with
                  | nil => cases v with | nil => simp at hq | cons y ys => exact List.mem_cons_of_mem _ hq
                  | cons y ys => exact List.mem_cons_of_mem _ (ihu v q hq)
              have heq : a :: b :: rest' = (a :: l₁) ++ (w :: l₂) := by simp [hsplit]
              rw [heq]; exact hsub_zip (a :: l₁) (w :: l₂) p hp
            exact ih (w :: l₂).length hsub_len (w :: l₂) (List.cons_ne_nil _ _) rfl
              hsub_w hwle hsub_last hsub_seg
          · -- Check if any element of (a :: b :: rest').dropLast has max ≥ 4L!
            push Not at hlow
            by_cases hhi : ∃ w ∈ (a :: b :: rest').dropLast, (4 * L : ℤ) ≤ max |w.1| |w.2|
            · obtain ⟨w, hw, hwge⟩ := hhi
              obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hw
              have hdrop : (a :: b :: rest') = (a :: b :: rest').dropLast ++ [(a :: b :: rest').getLast hS] :=
                (List.dropLast_append_getLast hS).symm
              let pref := l₁ ++ [w]
              have hpref_ne : pref ≠ [] := List.append_ne_nil_of_right_ne_nil l₁ (List.cons_ne_nil _ _)
              have hpref_len : pref.length < n := by
                have hlen_drop : (a :: b :: rest').dropLast.length < n := by
                  rw [← hlen, List.length_dropLast]; simp
                have h1 : pref.length ≤ (a :: b :: rest').dropLast.length := by
                  rw [hsplit]; simp [pref]
                omega
              have hdecomp : a :: b :: rest' = pref ++ (l₂ ++ [(a :: b :: rest').getLast hS]) := by
                have hdrop' : a :: b :: rest' = (l₁ ++ w :: l₂) ++ [(a :: b :: rest').getLast hS] := by
                  conv_lhs => rw [hdrop]
                  rw [hsplit]
                simpa [pref, List.append_assoc] using hdrop'
              have hpref_w : IsGridWalk pref := by
                have hw_pref : ∀ (u v : List (ℤ × ℤ)), IsGridWalk (u ++ v) → IsGridWalk u := by
                  intro u; induction u with
                  | nil => intro _ _; trivial
                  | cons x xs ihu =>
                    intro v hv; cases xs with
                    | nil => trivial
                    | cons y ys => exact ⟨hv.1, ihu v hv.2⟩
                rw [hdecomp] at hSw; exact hw_pref pref _ hSw
              have hpref_head : max |(pref.head hpref_ne).1| |(pref.head hpref_ne).2| ≤ (2 * L : ℤ) := by
                have : pref.head hpref_ne = (a :: b :: rest').head hS := by
                  have h1 : (pref ++ (l₂ ++ [(a :: b :: rest').getLast hS])).head
                      (List.append_ne_nil_of_left_ne_nil hpref_ne _) = pref.head hpref_ne :=
                    List.head_append_of_ne_nil hpref_ne
                  rw [← h1]
                  congr 1
                  exact hdecomp.symm
                rwa [this]
              have hpref_last : (4 * L : ℤ) ≤ max |(pref.getLast hpref_ne).1| |(pref.getLast hpref_ne).2| := by
                have : pref.getLast hpref_ne = w := by
                  simp [pref]
                rwa [this]
              have hpref_seg : ∀ p ∈ List.zip pref pref.tail, stepSeg p.1 p.2 ⊆ W := by
                intro p hp
                refine hseg p ?_
                have hzip_pref : ∀ (u v : List (ℤ × ℤ)),
                    ∀ q ∈ List.zip u u.tail, q ∈ List.zip (u ++ v) (u ++ v).tail := by
                  intro u; induction u with
                  | nil => intro v q hq; simp at hq
                  | cons x xs ihu =>
                    intro v q hq; cases xs with
                    | nil => simp at hq
                    | cons y ys =>
                      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hq
                      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.mem_cons]
                      rcases hq with rfl | hq'
                      · exact Or.inl rfl
                      · exact Or.inr (ihu v q hq')
                rw [hdecomp]; exact hzip_pref pref _ p hp
              exact ih pref.length hpref_len pref hpref_ne rfl hpref_w hpref_head hpref_last hpref_seg
            · -- Already minimal! Every non-head has > 2L, every non-last has < 4L!
              push Not at hhi
              have hhead_eq : max |a.1| |a.2| = (2 * L : ℤ) := by
                have hb_gt : (2 * L : ℤ) < max |b.1| |b.2| := hlow b List.mem_cons_self
                have hlip := (hgrid_lip a b hSw.1).1
                simp only [List.head_cons] at hhead
                omega
              have hlast_eq : max |((a :: b :: rest').getLast hS).1| |((a :: b :: rest').getLast hS).2| = (4 * L : ℤ) := by
                -- The predecessor of getLast is in dropLast, hence has max < 4L!
                have hpen : ∃ u ∈ (a :: b :: rest').dropLast, GridAdj u ((a :: b :: rest').getLast hS) := by
                  clear hhead hlast hlow hhi hseg hhead_eq hlen
                  induction rest' generalizing a b with
                  | nil => exact ⟨a, by simp, hSw.1⟩
                  | cons c cs ihc =>
                    obtain ⟨u, hu, hadj⟩ := ihc b c (List.cons_ne_nil _ _) hSw.2
                    refine ⟨u, ?_, ?_⟩
                    · simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
                      exact List.mem_cons_of_mem a hu
                    · simpa [List.getLast_cons (List.cons_ne_nil _ _)] using hadj
                obtain ⟨u, hu_drop, hadj_u⟩ := hpen
                have hu_lt : max |u.1| |u.2| < (4 * L : ℤ) := hhi u hu_drop
                have hlip := (hgrid_lip u _ hadj_u).1
                omega
              refine ⟨a :: b :: rest', hS, hSw, hhead_eq, hlast_eq, ?_, hseg⟩
              intro w hw hw_head hw_last
              have hw_gt : (2 * L : ℤ) < max |w.1| |w.2| := by
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact absurd rfl hw_head
                · exact hlow w hw'
              have hw_lt : max |w.1| |w.2| < (4 * L : ℤ) := by
                have hdrop := (List.dropLast_append_getLast hS).symm
                rw [hdrop] at hw
                rcases List.mem_append.mp hw with hw' | hw'
                · exact hhi w hw'
                · simp only [List.mem_singleton] at hw'
                  exact absurd hw' hw_last
              exact ⟨hw_gt, hw_lt⟩
  obtain ⟨T, hT, hTw, hThead, hTlast, hTint, hTseg⟩ :=
    htrim R.length R hR rfl hRw (hRhead ▸ hq0_in) (hRlast ▸ hqK_out) hRseg
  -- Apply exists_simple_subwalk to get Nodup while keeping all properties!
  obtain ⟨Q, hQ, hQnodup, hQw, hQhead, hQlast, hQsub, hQH, hQV⟩ := exists_simple_subwalk hT hTw
  refine ⟨Q, hQ, hQnodup, hQw, hQhead ▸ hThead, hQlast ▸ hTlast, ?_, ?_⟩
  · intro w hw hne1 hne2
    exact hTint w (hQsub w hw) (hQhead ▸ hne1) (hQlast ▸ hne2)
  · intro ⟨u, v⟩ huv
    -- Every edge of Q comes from a step of T!
    have hadj : GridAdj u v := by
      clear hQnodup hQhead hQlast hQsub hQH hQV hTseg
      induction Q with
      | nil => simp at huv
      | cons x xs ihQ =>
        cases xs with
        | nil => simp at huv
        | cons y ys =>
          simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at huv
          rcases huv with h | huv'
          · cases h; exact hQw.1
          · exact ihQ (List.cons_ne_nil _ _) hQw.2 huv'
    -- Wait: if Q is Nodup, can we prove step (u, v) ∈ zip T T.tail directly from hQH/hQV!
    -- Even better: for Nodup Q, walkH Q (or walkV Q) is 1 on the step (u, v)!
    have hstep_in_T : ∃ a b, (a, b) ∈ List.zip T T.tail ∧ stepSeg u v = stepSeg a b := by
      -- Since Q is Nodup, no other step of Q hits the same undirected edge!
      have huniq : ∀ (L : List (ℤ × ℤ)), L.Nodup → IsGridWalk L →
          ∀ p ∈ List.zip L L.tail,
            (∃ e, stepH p.1 p.2 e = 1 ∧ walkH L e = 1) ∨
            (∃ e, stepV p.1 p.2 e = 1 ∧ walkV L e = 1) := by
        intro L hLn hLw p hp
        induction L with
        | nil => simp at hp
        | cons x xs ihL =>
          cases xs with
          | nil => simp at hp
          | cons y ys =>
            have hx_not : x ∉ y :: ys := (List.nodup_cons.mp hLn).1
            simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
            rcases hp with rfl | hp'
            · rcases hLw.1 with hy | hy | hy | hy
              · left; refine ⟨x, by rw [hy, stepH_right]; simp, ?_⟩
                simp only [walkH, Pi.add_apply, hy, stepH_right, ite_true]
                have h0 : walkH ((x.1 + 1, x.2) :: ys) x = 0 := by
                  rw [← hy]; by_contra hne; exact hx_not (walkH_ne_zero_mem hne).1
                rw [h0, add_zero]
              · left; refine ⟨(x.1 - 1, x.2), by rw [hy, stepH_left]; simp, ?_⟩
                simp only [walkH, Pi.add_apply, hy, stepH_left, ite_true]
                have h0 : walkH ((x.1 - 1, x.2) :: ys) (x.1 - 1, x.2) = 0 := by
                  rw [← hy]; by_contra hne
                  have hmem := (walkH_ne_zero_mem hne).2
                  have : (y.1 + 1, y.2) = x := by rw [hy]; ext <;> simp
                  rw [this] at hmem; exact hx_not hmem
                rw [h0, add_zero]
              · right; refine ⟨x, by rw [hy, stepV_up]; simp, ?_⟩
                simp only [walkV, Pi.add_apply, hy, stepV_up, ite_true]
                have h0 : walkV ((x.1, x.2 + 1) :: ys) x = 0 := by
                  rw [← hy]; by_contra hne; exact hx_not (walkV_ne_zero_mem hne).1
                rw [h0, add_zero]
              · right; refine ⟨(x.1, x.2 - 1), by rw [hy, stepV_down]; simp, ?_⟩
                simp only [walkV, Pi.add_apply, hy, stepV_down, ite_true]
                have h0 : walkV ((x.1, x.2 - 1) :: ys) (x.1, x.2 - 1) = 0 := by
                  rw [← hy]; by_contra hne
                  have hmem := (walkV_ne_zero_mem hne).2
                  have : (y.1, y.2 + 1) = x := by rw [hy]; ext <;> simp
                  rw [this] at hmem; exact hx_not hmem
                rw [h0, add_zero]
            · rcases ihL (List.nodup_cons.mp hLn).2 hLw.2 hp' with ⟨e, hst, hwk⟩ | ⟨e, hst, hwk⟩
              · left; refine ⟨e, hst, ?_⟩
                simp only [walkH, Pi.add_apply, hwk]
                have h0 : stepH x y e = 0 := by
                  by_contra hne
                  have hmem := walkH_ne_zero_mem (by rw [hwk]; decide : walkH (y :: ys) e ≠ 0)
                  unfold stepH at hne
                  split_ifs at hne with hc
                  · rcases hc with ⟨_, rfl⟩ | ⟨hy, he⟩
                    · exact hx_not hmem.1
                    · have : (e.1 + 1, e.2) = x := by rw [he, hy]; ext <;> simp
                      rw [this] at hmem; exact hx_not hmem.2
                  · exact absurd rfl hne
                rw [h0, zero_add]
              · right; refine ⟨e, hst, ?_⟩
                simp only [walkV, Pi.add_apply, hwk]
                have h0 : stepV x y e = 0 := by
                  by_contra hne
                  have hmem := walkV_ne_zero_mem (by rw [hwk]; decide : walkV (y :: ys) e ≠ 0)
                  unfold stepV at hne
                  split_ifs at hne with hc
                  · rcases hc with ⟨_, rfl⟩ | ⟨hy, he⟩
                    · exact hx_not hmem.1
                    · have : (e.1, e.2 + 1) = x := by rw [he, hy]; ext <;> simp
                      rw [this] at hmem; exact hx_not hmem.2
                  · exact absurd rfl hne
                rw [h0, zero_add]
      rcases huniq Q hQnodup hQw (u, v) huv with ⟨e, hst, hwk⟩ | ⟨e, hst, hwk⟩
      · obtain ⟨a, b, hab, hstT⟩ := hQH e (by rw [hwk]; decide)
        exact ⟨a, b, hab, (stepH_eq_one_seg hst).symm.trans (stepH_eq_one_seg hstT)⟩
      · obtain ⟨a, b, hab, hstT⟩ := hQV e (by rw [hwk]; decide)
        exact ⟨a, b, hab, (stepV_eq_one_seg hst).symm.trans (stepV_eq_one_seg hstT)⟩
    obtain ⟨a, b, hab, hseg_eq⟩ := hstep_in_T
    rw [hseg_eq]
    exact hTseg (a, b) hab

end

end Conjectures.BrownianBuriedPoints.LocalAccess
