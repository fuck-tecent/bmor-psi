import Mathlib

/-!
# Initial-Form & Newton-Edge Obstruction for Odd Cycle Uniform Mixing

Given an odd `n ≥ 5`, an integer coordinate matrix `c : ZMod n → (Fin d → ℤ)` representing
`cos (2π r / n)` in a `ℚ`-basis of `span_ℚ {cos (2π r / n)}` (satisfying symmetry `c (-r) = c r`,
no constant nonzero functional, and the No-Parallel-Chords property from `Mann.lean`),
no polynomial `Q : MvPolynomial (Fin d) ℚ` with `Q.support.card ≥ 2` can divide the cleared
autocorrelation Laurent polynomials `P̃_m` for all `m ≠ 0` in `ZMod n`.
-/

noncomputable section

namespace CycleNoMixing

open scoped BigOperators

/-- Linear weight of a monomial exponent vector `e : Fin d →₀ ℕ` under `L : Fin d → ℝ`. -/
def monWt {d : ℕ} (L : Fin d → ℝ) (e : Fin d →₀ ℕ) : ℝ :=
  ∑ a : Fin d, L a * (e a : ℝ)

lemma monWt_add {d : ℕ} (L : Fin d → ℝ) (e1 e2 : Fin d →₀ ℕ) :
    monWt L (e1 + e2) = monWt L e1 + monWt L e2 := by
  simp only [monWt, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]

/-- Maximal weight among monomials in the support of a nonzero polynomial `f`. -/
def maxWt {d : ℕ} (L : Fin d → ℝ) (f : MvPolynomial (Fin d) ℚ) (hf : f ≠ 0) : ℝ :=
  f.support.sup' (MvPolynomial.support_nonempty.mpr hf) (monWt L)

lemma le_maxWt {d : ℕ} (L : Fin d → ℝ) {f : MvPolynomial (Fin d) ℚ} (hf : f ≠ 0)
    {e : Fin d →₀ ℕ} (he : e ∈ f.support) : monWt L e ≤ maxWt L f hf :=
  Finset.le_sup' (monWt L) he

lemma exists_mem_support_eq_maxWt {d : ℕ} (L : Fin d → ℝ) {f : MvPolynomial (Fin d) ℚ}
    (hf : f ≠ 0) : ∃ e ∈ f.support, monWt L e = maxWt L f hf := by
  obtain ⟨e, he, h⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hf) (monWt L)
  exact ⟨e, he, h.symm⟩

/-- Initial form of `f ≠ 0` with respect to weight `L`: the sum of all terms of maximal weight. -/
def inL {d : ℕ} (L : Fin d → ℝ) (f : MvPolynomial (Fin d) ℚ) (hf : f ≠ 0) :
    MvPolynomial (Fin d) ℚ :=
  ∑ e ∈ f.support.filter (fun e => monWt L e = maxWt L f hf),
    MvPolynomial.monomial e (f.coeff e)

lemma coeff_inL {d : ℕ} (L : Fin d → ℝ) {f : MvPolynomial (Fin d) ℚ} (hf : f ≠ 0)
    (e : Fin d →₀ ℕ) :
    (inL L f hf).coeff e = if monWt L e = maxWt L f hf then f.coeff e else 0 := by
  classical
  simp only [inL, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hwt : monWt L e = maxWt L f hf
  · simp only [hwt, ↓reduceIte]
    by_cases he : e ∈ f.support
    · rw [Finset.sum_eq_single e]
      · simp
      · intro x _ hxe; simp [hxe]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨he, hwt⟩) hnot
    · have h0 : f.coeff e = 0 := by
        simpa [MvPolynomial.mem_support_iff] using he
      rw [h0]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxe : x ≠ e := fun h => he (h ▸ (Finset.mem_filter.mp hx).1)
      simp [hxe]
  · simp only [hwt, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxe : x ≠ e := fun h => hwt (h ▸ (Finset.mem_filter.mp hx).2)
    simp [hxe]

lemma mem_support_inL {d : ℕ} (L : Fin d → ℝ) {f : MvPolynomial (Fin d) ℚ} (hf : f ≠ 0)
    (e : Fin d →₀ ℕ) :
    e ∈ (inL L f hf).support ↔ e ∈ f.support ∧ monWt L e = maxWt L f hf := by
  rw [MvPolynomial.mem_support_iff, coeff_inL, MvPolynomial.mem_support_iff]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma inL_ne_zero {d : ℕ} (L : Fin d → ℝ) {f : MvPolynomial (Fin d) ℚ} (hf : f ≠ 0) :
    inL L f hf ≠ 0 := by
  obtain ⟨e, he, hwt⟩ := exists_mem_support_eq_maxWt L hf
  intro h0
  have := (mem_support_inL L hf e).mpr ⟨he, hwt⟩
  rw [h0, MvPolynomial.support_zero] at this
  exact Finset.notMem_empty e this

lemma maxWt_mul {d : ℕ} (L : Fin d → ℝ) {f g : MvPolynomial (Fin d) ℚ}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    maxWt L (f * g) (mul_ne_zero hf hg) = maxWt L f hf + maxWt L g hg := by
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  have hprod_ne : inL L f hf * inL L g hg ≠ 0 := mul_ne_zero (inL_ne_zero L hf) (inL_ne_zero L hg)
  -- First, every term of `f * g` has weight `≤ maxWt L f + maxWt L g`
  have hle : maxWt L (f * g) hfg ≤ maxWt L f hf + maxWt L g hg := by
    refine Finset.sup'_le _ _ fun u hu => ?_
    have hne : (f * g).coeff u ≠ 0 := MvPolynomial.mem_support_iff.mp hu
    rw [MvPolynomial.coeff_mul] at hne
    obtain ⟨⟨e1, e2⟩, hmem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hu_eq : e1 + e2 = u := by simpa using hmem
    have he1 : e1 ∈ f.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hterm)
    have he2 : e2 ∈ g.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hterm)
    rw [← hu_eq, monWt_add]
    exact add_le_add (le_maxWt L hf he1) (le_maxWt L hg he2)
  -- Second, pick any `u ∈ (inL L f * inL L g).support`; its weight equals `maxWt L f + maxWt L g`
  -- AND `(f * g).coeff u = (inL L f * inL L g).coeff u ≠ 0`!
  obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
  have hne_u : (inL L f hf * inL L g hg).coeff u ≠ 0 := MvPolynomial.mem_support_iff.mp hu
  have hwt_u : monWt L u = maxWt L f hf + maxWt L g hg := by
    rw [MvPolynomial.coeff_mul] at hne_u
    obtain ⟨⟨e1, e2⟩, hmem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_u
    have hu_eq : e1 + e2 = u := by simpa using hmem
    have he1 := (mem_support_inL L hf e1).mp (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hterm))
    have he2 := (mem_support_inL L hg e2).mp (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hterm))
    rw [← hu_eq, monWt_add, he1.2, he2.2]
  have hcoeff_eq : (f * g).coeff u = (inL L f hf * inL L g hg).coeff u := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ⟨e1, e2⟩ hmem => ?_
    have hu_eq : e1 + e2 = u := by simpa using hmem
    rw [coeff_inL, coeff_inL]
    by_cases h1 : e1 ∈ f.support
    · by_cases h2 : e2 ∈ g.support
      · have hle1 := le_maxWt L hf h1
        have hle2 := le_maxWt L hg h2
        have hsum : monWt L e1 + monWt L e2 = maxWt L f hf + maxWt L g hg := by
          rw [← monWt_add, hu_eq, hwt_u]
        have heq1 : monWt L e1 = maxWt L f hf := by linarith
        have heq2 : monWt L e2 = maxWt L g hg := by linarith
        simp only [heq1, heq2, ↓reduceIte]
      · have h0 : g.coeff e2 = 0 := by simpa [MvPolynomial.mem_support_iff] using h2
        simp [h0]
    · have h0 : f.coeff e1 = 0 := by simpa [MvPolynomial.mem_support_iff] using h1
      simp [h0]
  have hu_fg : u ∈ (f * g).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_eq]; exact hne_u
  have hge : maxWt L f hf + maxWt L g hg ≤ maxWt L (f * g) hfg := by
    rw [← hwt_u]; exact le_maxWt L hfg hu_fg
  exact le_antisymm hle hge

lemma inL_mul {d : ℕ} (L : Fin d → ℝ) {f g : MvPolynomial (Fin d) ℚ}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    inL L (f * g) (mul_ne_zero hf hg) = inL L f hf * inL L g hg := by
  ext u
  rw [coeff_inL, maxWt_mul L hf hg]
  by_cases hwt : monWt L u = maxWt L f hf + maxWt L g hg
  · simp only [hwt, ↓reduceIte, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ⟨e1, e2⟩ hmem => ?_
    have hu_eq : e1 + e2 = u := by simpa using hmem
    rw [coeff_inL, coeff_inL]
    by_cases h1 : e1 ∈ f.support
    · by_cases h2 : e2 ∈ g.support
      · have hle1 := le_maxWt L hf h1
        have hle2 := le_maxWt L hg h2
        have hsum : monWt L e1 + monWt L e2 = maxWt L f hf + maxWt L g hg := by
          rw [← monWt_add, hu_eq, hwt]
        have heq1 : monWt L e1 = maxWt L f hf := by linarith
        have heq2 : monWt L e2 = maxWt L g hg := by linarith
        simp only [heq1, heq2, ↓reduceIte]
      · have h0 : g.coeff e2 = 0 := by simpa [MvPolynomial.mem_support_iff] using h2
        simp [h0]
    · have h0 : f.coeff e1 = 0 := by simpa [MvPolynomial.mem_support_iff] using h1
      simp [h0]
  · simp only [hwt, ↓reduceIte, MvPolynomial.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun ⟨e1, e2⟩ hmem => ?_
    have hu_eq : e1 + e2 = u := by simpa using hmem
    rw [coeff_inL, coeff_inL]
    split_ifs with h1 h2
    · exfalso; apply hwt; rw [← hu_eq, monWt_add, h1, h2]
    · ring
    · ring
    · ring

/-- If `f` has at least 2 terms in its support and `g ≠ 0`, then `f * g` also has at least 2 terms! -/
lemma two_le_support_card_mul {d : ℕ} {f g : MvPolynomial (Fin d) ℚ}
    (hf2 : 2 ≤ f.support.card) (hg : g ≠ 0) : 2 ≤ (f * g).support.card := by
  have hf : f ≠ 0 := by
    intro h0; rw [h0, MvPolynomial.support_zero, Finset.card_empty] at hf2; omega
  obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < f.support.card)
  -- Pick a coordinate `a` where `e1 a ≠ e2 a`
  have hex_a : ∃ a : Fin d, e1 a ≠ e2 a := by
    by_contra h
    push Not at h
    exact hne (Finsupp.ext h)
  obtain ⟨a, ha⟩ := hex_a
  let Lp : Fin d → ℝ := fun i => if i = a then 1 else 0
  let Lm : Fin d → ℝ := fun i => if i = a then -1 else 0
  have hwtp : ∀ e : Fin d →₀ ℕ, monWt Lp e = (e a : ℝ) := fun e => by
    simp [monWt, Lp]
  have hwtm : ∀ e : Fin d →₀ ℕ, monWt Lm e = -(e a : ℝ) := fun e => by
    simp [monWt, Lm]
  obtain ⟨up, hup, hup_wt⟩ := exists_mem_support_eq_maxWt Lp (mul_ne_zero hf hg)
  obtain ⟨um, hum, hum_wt⟩ := exists_mem_support_eq_maxWt Lm (mul_ne_zero hf hg)
  have hneq_u : up ≠ um := by
    intro heq
    subst heq
    have h1 := maxWt_mul Lp hf hg
    have h2 := maxWt_mul Lm hf hg
    -- `maxWt Lp f + maxWt Lm f > 0` because `e1 a ≠ e2 a`!
    have hf_strict : 0 < maxWt Lp f hf + maxWt Lm f hf := by
      have hp1 : (e1 a : ℝ) ≤ maxWt Lp f hf := hwtp e1 ▸ le_maxWt Lp hf he1
      have hp2 : (e2 a : ℝ) ≤ maxWt Lp f hf := hwtp e2 ▸ le_maxWt Lp hf he2
      have hm1 : -(e1 a : ℝ) ≤ maxWt Lm f hf := hwtm e1 ▸ le_maxWt Lm hf he1
      have hm2 : -(e2 a : ℝ) ≤ maxWt Lm f hf := hwtm e2 ▸ le_maxWt Lm hf he2
      have hne_r : (e1 a : ℝ) ≠ (e2 a : ℝ) := fun h => ha (Nat.cast_injective h)
      rcases lt_or_gt_of_ne hne_r with hlt | hgt <;> linarith
    have hg_nonneg : 0 ≤ maxWt Lp g hg + maxWt Lm g hg := by
      obtain ⟨eg, heg⟩ := MvPolynomial.support_nonempty.mpr hg
      have hp : (eg a : ℝ) ≤ maxWt Lp g hg := hwtp eg ▸ le_maxWt Lp hg heg
      have hm : -(eg a : ℝ) ≤ maxWt Lm g hg := hwtm eg ▸ le_maxWt Lm hg heg
      linarith
    have hsum0 : maxWt Lp (f * g) (mul_ne_zero hf hg) + maxWt Lm (f * g) (mul_ne_zero hf hg) = 0 := by
      rw [← hup_wt, ← hum_wt, hwtp, hwtm]; ring
    linarith
  exact Finset.one_lt_card.mpr ⟨up, hup, um, hum, hneq_u⟩

/-- If `Q ∣ P` (`P ≠ 0`) and `inL L Q` has at least 2 terms, then `inL L P` has at least 2 terms. -/
lemma two_le_support_card_inL_of_dvd {d : ℕ} (L : Fin d → ℝ) {Q P : MvPolynomial (Fin d) ℚ}
    (hQ : Q ≠ 0) (hP : P ≠ 0) (hdvd : Q ∣ P) (h2 : 2 ≤ (inL L Q hQ).support.card) :
    2 ≤ (inL L P hP).support.card := by
  rcases hdvd with ⟨R, rfl⟩
  have hR : R ≠ 0 := right_ne_zero_of_mul hP
  rw [inL_mul L hQ hR]
  exact two_le_support_card_mul h2 (inL_ne_zero L hR)

/-! ### Elementary Linear Algebra Avoidance & Edge-Hyperplane Lemma -/

/-- Dot product in `Fin d → ℝ`. -/
def dotR {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ a : Fin d, u a * v a

lemma dotR_add_left {d : ℕ} (u1 u2 v : Fin d → ℝ) :
    dotR (u1 + u2) v = dotR u1 v + dotR u2 v := by
  simp [dotR, add_mul, Finset.sum_add_distrib]

lemma dotR_smul_left {d : ℕ} (t : ℝ) (u v : Fin d → ℝ) :
    dotR (t • u) v = t * dotR u v := by
  simp [dotR, mul_assoc, Finset.mul_sum]

lemma dotR_sub_right {d : ℕ} (u v1 v2 : Fin d → ℝ) :
    dotR u (v1 - v2) = dotR u v1 - dotR u v2 := by
  simp [dotR, mul_sub, Finset.sum_sub_distrib]

lemma dotR_self_pos {d : ℕ} {u : Fin d → ℝ} (hu : u ≠ 0) : 0 < dotR u u := by
  have hex : ∃ a : Fin d, u a ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  obtain ⟨a, ha⟩ := hex
  have hnn : ∀ i : Fin d, 0 ≤ u i * u i := fun i => mul_self_nonneg (u i)
  have hpos : 0 < u a * u a := mul_self_pos.mpr ha
  exact Finset.sum_pos' (fun i _ => hnn i) ⟨a, Finset.mem_univ a, hpos⟩

/-- Given a finite set of vectors `W` in `Fin d → ℝ`, there exists `L` not orthogonal to any `w ∈ W`
(assuming `∀ w ∈ W, w ≠ 0`). -/
lemma exists_avoid_dot {d : ℕ} (W : Finset (Fin d → ℝ)) (hW : ∀ w ∈ W, w ≠ 0) :
    ∃ L : Fin d → ℝ, ∀ w ∈ W, dotR L w ≠ 0 := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert w0 s hnot ih =>
    obtain ⟨u, hu⟩ := ih fun w hw => hW w (Finset.mem_insert_of_mem hw)
    have hw0_ne : w0 ≠ 0 := hW w0 (Finset.mem_insert_self _ _)
    let bad : Finset ℝ := (insert w0 s).image (fun w => -(dotR u w) / (dotR w0 w))
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨u + t • w0, ?_⟩
    intro w hw
    rw [dotR_add_left, dotR_smul_left]
    intro hzero
    by_cases h0 : dotR w0 w = 0
    · rw [h0, mul_zero, add_zero] at hzero
      rcases Finset.mem_insert.mp hw with rfl | hws
      · exact (dotR_self_pos hw0_ne).ne' h0
      · exact hu w hws hzero
    · apply ht
      refine Finset.mem_image.mpr ⟨w, hw, ?_⟩
      field_simp [h0]
      linarith

/-- If `v : Fin d → ℝ` is not a scalar multiple of `u ≠ 0`, then `w ↦ dotR w v` is nonzero on `u⊥`. -/
lemma exists_orth_dot_ne_zero {d : ℕ} {u v : Fin d → ℝ} (hu : u ≠ 0)
    (hnot : ¬ ∃ t : ℝ, v = t • u) :
    ∃ w : Fin d → ℝ, dotR w u = 0 ∧ dotR w v ≠ 0 := by
  let t : ℝ := dotR v u / dotR u u
  let w : Fin d → ℝ := v - t • u
  have huu : dotR u u ≠ 0 := (dotR_self_pos hu).ne'
  have hwu : dotR w u = 0 := by
    simp only [w, dotR, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    have h1 : (∑ i : Fin d, v i * u i) = dotR v u := rfl
    have h2 : (∑ i : Fin d, u i * u i) = dotR u u := rfl
    rw [h1, h2]
    dsimp only [t]
    field_simp [huu]
    ring
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hnot
    refine ⟨t, ?_⟩
    exact sub_eq_zero.mp h0
  have hwv : dotR w v = dotR w w := by
    have : v = w + t • u := by simp [w]
    calc dotR w v = dotR w (w + t • u) := by rw [this]
      _ = dotR w w + t * dotR w u := by
        simp [dotR, mul_add, Finset.sum_add_distrib, mul_left_comm, ← Finset.mul_sum]
      _ = dotR w w := by rw [hwu, mul_zero, add_zero]
  exact ⟨w, hwu, by rw [hwv]; exact (dotR_self_pos hw_ne).ne'⟩

/-- Same avoidance lemma restricted to the hyperplane `u⊥`. -/
lemma exists_avoid_dot_orth {d : ℕ} {u : Fin d → ℝ} (hu : u ≠ 0)
    (W : Finset (Fin d → ℝ)) (hW : ∀ v ∈ W, ¬ ∃ t : ℝ, v = t • u) :
    ∃ w : Fin d → ℝ, dotR w u = 0 ∧ ∀ v ∈ W, dotR w v ≠ 0 := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨0, by simp [dotR], by simp⟩
  | @insert v0 s hnot ih =>
    obtain ⟨w1, hw1u, hw1⟩ := ih fun v hv => hW v (Finset.mem_insert_of_mem hv)
    obtain ⟨w2, hw2u, hw2v0⟩ := exists_orth_dot_ne_zero hu (hW v0 (Finset.mem_insert_self _ _))
    let bad : Finset ℝ := (insert v0 s).image (fun v => -(dotR w1 v) / (dotR w2 v))
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨w1 + t • w2, ?_, ?_⟩
    · rw [dotR_add_left, dotR_smul_left, hw1u, hw2u, mul_zero, add_zero]
    · intro v hv
      rw [dotR_add_left, dotR_smul_left]
      intro hzero
      by_cases h0 : dotR w2 v = 0
      · rw [h0, mul_zero, add_zero] at hzero
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact hw2v0 h0
        · exact hw1 v hvs hzero
      · apply ht
        refine Finset.mem_image.mpr ⟨v, hv, ?_⟩
        field_simp [h0]
        linarith

/-- **Edge-Hyperplane Lemma:**
Given a finite set `S : Finset (Fin d →₀ ℕ)` with `S.card ≥ 2` and a finite set `V : Finset (Fin d → ℝ)`
of vectors, there exist `e1, e2 ∈ S` (`e1 ≠ e2`) and a weight `L : Fin d → ℝ` such that:
1. `monWt L e1 = monWt L e2` and `∀ e ∈ S, monWt L e ≤ monWt L e1`;
2. `dotR L v ≠ 0` for every `v ∈ V` not parallel to `e2 - e1`. -/
lemma exists_edge_functional {d : ℕ} (S : Finset (Fin d →₀ ℕ)) (hS : 2 ≤ S.card)
    (V : Finset (Fin d → ℝ)) :
    ∃ e1 ∈ S, ∃ e2 ∈ S, e1 ≠ e2 ∧ ∃ L : Fin d → ℝ,
      monWt L e1 = monWt L e2 ∧
      (∀ e ∈ S, monWt L e ≤ monWt L e1) ∧
      (∀ v ∈ V, (¬ ∃ t : ℝ, v = t • (fun a => (e2 a : ℝ) - (e1 a : ℝ))) → dotR L v ≠ 0) := by
  classical
  let toR : (Fin d →₀ ℕ) → (Fin d → ℝ) := fun e a => (e a : ℝ)
  have hwt_eq : ∀ L e, monWt L e = dotR L (toR e) := fun _ _ => rfl
  -- Step 1: Pick `L0` injective on `S` via `exists_avoid_dot`
  let pairDiffs : Finset (Fin d → ℝ) :=
    ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).image fun p => toR p.1 - toR p.2
  have hpair_ne : ∀ w ∈ pairDiffs, w ≠ 0 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨a, b⟩, hmem, rfl⟩
    have hab : a ≠ b := (Finset.mem_filter.mp hmem).2
    intro hd; apply hab; ext i
    exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp (congrFun hd i))
  obtain ⟨L0, hL0⟩ := exists_avoid_dot pairDiffs hpair_ne
  have hL0_inj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → monWt L0 a ≠ monWt L0 b := by
    intro a ha b hb hab heq
    have hmem : (a, b) ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
    exact hL0 _ (Finset.mem_image_of_mem _ hmem) (by rw [dotR_sub_right]; exact sub_eq_zero.mpr heq)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e1, he1, he1_max⟩ := Finset.exists_max_image S (monWt L0) hSne
  let S' : Finset (Fin d →₀ ℕ) := S.erase e1
  have hS'ne : S'.Nonempty := by
    have : 1 ≤ S'.card := by rw [Finset.card_erase_of_mem he1]; omega
    exact Finset.card_pos.mp this
  have hgap_pos : ∀ e ∈ S', 0 < monWt L0 e1 - monWt L0 e := by
    intro e he
    have heS : e ∈ S := Finset.mem_of_mem_erase he
    have hne : e ≠ e1 := Finset.ne_of_mem_erase he
    exact sub_pos.mpr (lt_of_le_of_ne (he1_max e heS) (hL0_inj e heS e1 he1 hne))
  -- Step 2: Project `e ∈ S'` to `p e = (monWt L0 e1 - monWt L0 e)⁻¹ • (toR e - toR e1)`
  let proj : (Fin d →₀ ℕ) → (Fin d → ℝ) := fun e =>
    (monWt L0 e1 - monWt L0 e)⁻¹ • (toR e - toR e1)
  let pDiffs : Finset (Fin d → ℝ) :=
    ((S' ×ˢ S').filter (fun q => proj q.1 ≠ proj q.2)).image fun q => proj q.1 - proj q.2
  have hpDiff_ne : ∀ w ∈ pDiffs, w ≠ 0 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨a, b⟩, hmem, rfl⟩
    exact sub_ne_zero.mpr (Finset.mem_filter.mp hmem).2
  obtain ⟨L1, hL1⟩ := exists_avoid_dot pDiffs hpDiff_ne
  have hL1_inj : ∀ a ∈ S', ∀ b ∈ S', proj a ≠ proj b → dotR L1 (proj a) ≠ dotR L1 (proj b) := by
    intro a ha b hb hab heq
    have hmem : (a, b) ∈ (S' ×ˢ S').filter (fun q => proj q.1 ≠ proj q.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
    exact hL1 _ (Finset.mem_image_of_mem _ hmem) (by rw [dotR_sub_right]; exact sub_eq_zero.mpr heq)
  obtain ⟨e2, he2', he2_max⟩ := Finset.exists_max_image S' (fun e => dotR L1 (proj e)) hS'ne
  have he2 : e2 ∈ S := Finset.mem_of_mem_erase he2'
  have he12 : e1 ≠ e2 := (Finset.ne_of_mem_erase he2').symm
  let M : ℝ := dotR L1 (proj e2)
  let Lstar : Fin d → ℝ := L1 + M • L0
  have hLstar_diff : ∀ e ∈ S',
      monWt Lstar e - monWt Lstar e1 =
        (monWt L0 e1 - monWt L0 e) * (dotR L1 (proj e) - M) := by
    intro e he
    have hpos := (hgap_pos e he).ne'
    have h1 : dotR L1 (proj e) = (monWt L0 e1 - monWt L0 e)⁻¹ * (monWt L1 e - monWt L1 e1) := by
      change dotR L1 ((monWt L0 e1 - monWt L0 e)⁻¹ • (toR e - toR e1)) = _
      set c := (monWt L0 e1 - monWt L0 e)⁻¹
      dsimp only [dotR, monWt, toR]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : monWt Lstar e - monWt Lstar e1 =
        (monWt L1 e - monWt L1 e1) + M * (monWt L0 e - monWt L0 e1) := by
      simp only [Lstar, monWt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      ring
    rw [h2, h1]
    field_simp [hpos]
    ring
  have hLstar_e2 : monWt Lstar e1 = monWt Lstar e2 := by
    have h := hLstar_diff e2 he2'
    simp only [M, sub_self, mul_zero] at h
    linarith
  have hLstar_le : ∀ e ∈ S, monWt Lstar e ≤ monWt Lstar e1 := by
    intro e he
    by_cases h : e = e1
    · rw [h]
    · have he' : e ∈ S' := Finset.mem_erase.mpr ⟨h, he⟩
      have hd := hLstar_diff e he'
      have hpos := hgap_pos e he'
      have hle := he2_max e he'
      have hprod : (monWt L0 e1 - monWt L0 e) * (dotR L1 (proj e) - M) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hle)
      linarith
  let u : Fin d → ℝ := toR e2 - toR e1
  have hu_ne : u ≠ 0 := by
    intro h0; apply he12; ext i
    exact (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp (congrFun h0 i))).symm
  let Vbad : Finset (Fin d → ℝ) := V.filter (fun v => ¬ ∃ t : ℝ, v = t • u)
  obtain ⟨w, hwu, hw_v⟩ := exists_avoid_dot_orth hu_ne Vbad (fun v hv => (Finset.mem_filter.mp hv).2)
  -- Step 5: Pick `ε > 0` small enough so non-collinear `e ∈ S` stay strictly below `e1`,
  -- while avoiding the finitely many zeros `-(dotR Lstar v) / (dotR w v)` for `v ∈ Vbad`!
  let Snon : Finset (Fin d →₀ ℕ) := S'.filter (fun e => proj e ≠ proj e2)
  have hSnon_strict : ∀ e ∈ Snon, monWt Lstar e < monWt Lstar e1 := by
    intro e he
    have he' : e ∈ S' := (Finset.mem_filter.mp he).1
    have hne : proj e ≠ proj e2 := (Finset.mem_filter.mp he).2
    have hlt : dotR L1 (proj e) < M := lt_of_le_of_ne (he2_max e he') (hL1_inj e he' e2 he2' hne)
    have hpos := hgap_pos e he'
    have hd := hLstar_diff e he'
    have hneg : (monWt L0 e1 - monWt L0 e) * (dotR L1 (proj e) - M) < 0 :=
      mul_neg_of_pos_of_neg hpos (sub_neg.mpr hlt)
    linarith
  -- Choose a uniform `δ > 0` such that for all `0 < ε < δ` and all `e ∈ Snon`,
  -- `monWt (Lstar + ε • w) e < monWt (Lstar + ε • w) e1`
  have hex_delta : ∃ δ : ℝ, 0 < δ ∧
      ∀ e ∈ Snon, ∀ ε : ℝ, 0 < ε → ε < δ →
        monWt (Lstar + ε • w) e < monWt (Lstar + ε • w) e1 := by
    by_cases hne : Snon.Nonempty
    · let f : (Fin d →₀ ℕ) → ℝ := fun e =>
        (monWt Lstar e1 - monWt Lstar e) / (|monWt w e - monWt w e1| + 1)
      obtain ⟨e0, he0, he0_min⟩ := Finset.exists_min_image Snon f hne
      have hfpos : 0 < f e0 := by
        apply div_pos
        · exact sub_pos.mpr (hSnon_strict e0 he0)
        · linarith [abs_nonneg (monWt w e0 - monWt w e1)]
      refine ⟨f e0, hfpos, fun e he ε hεpos hεlt => ?_⟩
      have hle : f e0 ≤ f e := he0_min e he
      have hεlt' : ε < f e := lt_of_lt_of_le hεlt hle
      have hden : 0 < |monWt w e - monWt w e1| + 1 := by
        linarith [abs_nonneg (monWt w e - monWt w e1)]
      have hmul : ε * (|monWt w e - monWt w e1| + 1) < monWt Lstar e1 - monWt Lstar e :=
        (lt_div_iff₀ hden).mp hεlt'
      have habs : monWt w e - monWt w e1 ≤ |monWt w e - monWt w e1| := le_abs_self _
      have h1 : monWt (Lstar + ε • w) e = monWt Lstar e + ε * monWt w e := by
        rw [hwt_eq, dotR_add_left, dotR_smul_left]; rfl
      have h2 : monWt (Lstar + ε • w) e1 = monWt Lstar e1 + ε * monWt w e1 := by
        rw [hwt_eq, dotR_add_left, dotR_smul_left]; rfl
      rw [h1, h2]
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, by simp [hne]⟩
  obtain ⟨δ, hδpos, hδ⟩ := hex_delta
  -- Pick `ε ∈ (0, δ)` outside the finite set `badEps = Vbad.image (fun v => - dotR Lstar v / dotR w v)`
  let badEps : Finset ℝ := Vbad.image (fun v => -(dotR Lstar v) / (dotR w v))
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε ∉ badEps := by
    have hinf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδpos
    obtain ⟨ε, hεIoo, hεnot⟩ := hinf.exists_notMem_finset badEps
    exact ⟨ε, hεIoo.1, hεIoo.2, hεnot⟩
  obtain ⟨ε, hεpos, hεlt, hεnot⟩ := hex_eps
  let L : Fin d → ℝ := Lstar + ε • w
  refine ⟨e1, he1, e2, he2, he12, L, ?_, ?_, ?_⟩
  · -- `monWt L e1 = monWt L e2`
    have hweq : monWt w e2 = monWt w e1 := by
      have : monWt w e2 - monWt w e1 = dotR w u := by
        simp only [monWt, dotR, u, toR, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      linarith
    have h1 : monWt L e1 = monWt Lstar e1 + ε * monWt w e1 := by
      rw [hwt_eq, dotR_add_left, dotR_smul_left]; rfl
    have h2 : monWt L e2 = monWt Lstar e2 + ε * monWt w e2 := by
      rw [hwt_eq, dotR_add_left, dotR_smul_left]; rfl
    rw [h1, h2, hLstar_e2, hweq]
  · -- `∀ e ∈ S, monWt L e ≤ monWt L e1`
    intro e he
    by_cases h1 : e = e1
    · rw [h1]
    · have he' : e ∈ S' := Finset.mem_erase.mpr ⟨h1, he⟩
      by_cases hp : proj e = proj e2
      · -- `toR e - toR e1 = t • u`, so `monWt w e = monWt w e1` and `monWt Lstar e = monWt Lstar e1`!
        have hpos1 := (hgap_pos e he').ne'
        have hpos2 := (hgap_pos e2 he2').ne'
        have hcol : toR e - toR e1 =
            ((monWt L0 e1 - monWt L0 e) / (monWt L0 e1 - monWt L0 e2)) • u := by
          have h1' : toR e - toR e1 = (monWt L0 e1 - monWt L0 e) • proj e := by
            simp only [proj, smul_smul, mul_inv_cancel₀ hpos1, one_smul]
          rw [h1', hp]
          simp only [proj, u, smul_smul, div_eq_mul_inv]
        have hweq : monWt w e = monWt w e1 := by
          have hdiff : monWt w e - monWt w e1 = dotR w (toR e - toR e1) := by
            simp only [monWt, dotR, toR, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
          rw [hcol] at hdiff
          have h0 : dotR w (((monWt L0 e1 - monWt L0 e) / (monWt L0 e1 - monWt L0 e2)) • u) = 0 := by
            have hpull : dotR w (((monWt L0 e1 - monWt L0 e) / (monWt L0 e1 - monWt L0 e2)) • u) =
                ((monWt L0 e1 - monWt L0 e) / (monWt L0 e1 - monWt L0 e2)) * dotR w u := by
              simp only [dotR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [hpull, hwu, mul_zero]
          linarith
        have hstareq : monWt Lstar e = monWt Lstar e1 := by
          have := hLstar_diff e he'
          rw [hp] at this
          simp only [M, sub_self, mul_zero] at this
          linarith
        have ha : monWt L e = monWt Lstar e + ε * monWt w e := by
          rw [hwt_eq, dotR_add_left, dotR_smul_left]; rfl
        have hb : monWt L e1 = monWt Lstar e1 + ε * monWt w e1 := by
          rw [hwt_eq, dotR_add_left, dotR_smul_left]; rfl
        rw [ha, hb, hstareq, hweq]
      · exact (hδ e (Finset.mem_filter.mpr ⟨he', hp⟩) ε hεpos hεlt).le
  · -- `∀ v ∈ V, not parallel to u → dotR L v ≠ 0`
    intro v hv hnot hzero
    have hvbad : v ∈ Vbad := Finset.mem_filter.mpr ⟨hv, hnot⟩
    have hwv_ne : dotR w v ≠ 0 := hw_v v hvbad
    rw [show L = Lstar + ε • w from rfl, dotR_add_left, dotR_smul_left] at hzero
    apply hεnot
    refine Finset.mem_image.mpr ⟨v, hvbad, ?_⟩
    field_simp [hwv_ne]
    linarith

/-! ### Cleared Autocorrelation Polynomials & Main Obstruction Theorem -/

/-- Cleared autocorrelation polynomial `P̃_m(X) = ∑ r : ZMod n, X^(c(r+m) - c(r) + M)`. -/
def clearedAutoPoly {n d : ℕ} [NeZero n] (c : ZMod n → (Fin d → ℤ)) (m : ZMod n) (M : Fin d → ℕ) :
    MvPolynomial (Fin d) ℚ :=
  ∑ r : ZMod n, MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm fun a => (c (r + m) a - c r a + (M a : ℤ)).toNat) 1

lemma clearedAutoPoly_ne_zero {n d : ℕ} [NeZero n] (c : ZMod n → (Fin d → ℤ))
    (m : ZMod n) (M : Fin d → ℕ) : clearedAutoPoly c m M ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin d => (1 : ℚ))) h0
  simp only [clearedAutoPoly, map_sum, MvPolynomial.eval_monomial, one_pow, Finsupp.prod,
    Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    map_zero] at hev
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact hn hev

lemma coeff_clearedAutoPoly_pos {n d : ℕ} [NeZero n] (c : ZMod n → (Fin d → ℤ))
    (m : ZMod n) (M : Fin d → ℕ) (e : Fin d →₀ ℕ) :
    0 ≤ (clearedAutoPoly c m M).coeff e := by
  simp only [clearedAutoPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  exact Finset.sum_nonneg fun r _ => by split_ifs <;> norm_num

lemma mem_support_clearedAutoPoly_iff {n d : ℕ} [NeZero n] (c : ZMod n → (Fin d → ℤ))
    (m : ZMod n) (M : Fin d → ℕ) (e : Fin d →₀ ℕ) :
    e ∈ (clearedAutoPoly c m M).support ↔
      ∃ r : ZMod n, (Finsupp.equivFunOnFinite.symm fun a =>
        (c (r + m) a - c r a + (M a : ℤ)).toNat) = e := by
  rw [MvPolynomial.mem_support_iff]
  simp only [clearedAutoPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  constructor
  · intro hne
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    by_cases heq : (Finsupp.equivFunOnFinite.symm fun a =>
        (c (r + m) a - c r a + (M a : ℤ)).toNat) = e
    · exact ⟨r, heq⟩
    · simp [heq] at hr
  · rintro ⟨r0, hr0⟩
    have hpos : (0 : ℚ) < ∑ r : ZMod n, if (Finsupp.equivFunOnFinite.symm fun a =>
        (c (r + m) a - c r a + (M a : ℤ)).toNat) = e then 1 else 0 := by
      refine Finset.sum_pos' (fun r _ => by split_ifs <;> norm_num) ?_
      exact ⟨r0, Finset.mem_univ r0, by simp [hr0]⟩
    exact hpos.ne'

/-- **Main Newton-Edge Obstruction Theorem for Odd `n ≥ 5`:**
No polynomial `Q : MvPolynomial (Fin d) ℚ` with `Q.support.card ≥ 2` can divide `clearedAutoPoly c m (M m)`
for all nonzero `m : ZMod n`. -/
theorem newton_obstruction_odd {n d : ℕ} [NeZero n] (hn5 : 5 ≤ n) (hnodd : Odd n)
    (c : ZMod n → (Fin d → ℤ))
    (hc_sym : ∀ r : ZMod n, c (-r) = c r)
    (hc_span : ∀ L : Fin d → ℝ, L ≠ 0 →
      ∃ r s : ZMod n, (∑ a, L a * (c r a : ℝ)) ≠ (∑ a, L a * (c s a : ℝ)))
    (hc_distinct : ∀ r s : ZMod n, r ≠ s → r ≠ -s → c r ≠ c s)
    (hc_no_par : ∀ a b x y : ZMod n, a ≠ b → a ≠ -b → x ≠ y → x ≠ -y →
      (∃ t : ℝ, t ≠ 0 ∧ (fun i => (c a i - c b i : ℝ)) = t • (fun i => (c x i - c y i : ℝ))) →
      ((a = x ∨ a = -x) ∧ (b = y ∨ b = -y)) ∨ ((a = y ∨ a = -y) ∧ (b = x ∨ b = -x)))
    (M : ZMod n → (Fin d → ℕ))
    (hM : ∀ m : ZMod n, m ≠ 0 → ∀ r : ZMod n, ∀ a : Fin d, 0 ≤ c (r + m) a - c r a + (M m a : ℤ))
    (Q : MvPolynomial (Fin d) ℚ) (hQ2 : 2 ≤ Q.support.card)
    (hQdvd : ∀ m : ZMod n, m ≠ 0 → Q ∣ clearedAutoPoly c m (M m)) : False := by
  classical
  have hQne : Q ≠ 0 := by
    intro h0; rw [h0, MvPolynomial.support_zero, Finset.card_empty] at hQ2; omega
  -- Collect all nonzero chord difference vectors `c a - c b` in `ℝ^d`
  let V : Finset (Fin d → ℝ) :=
    ((Finset.univ : Finset (ZMod n × ZMod n)).filter (fun p => p.1 ≠ p.2 ∧ p.1 ≠ -p.2)).image
      fun p i => (c p.1 i - c p.2 i : ℝ)
  obtain ⟨e1, he1, e2, he2, he12, L, hLeq, hLmax, hLavoid⟩ :=
    exists_edge_functional Q.support hQ2 V
  have hL_ne : L ≠ 0 := by
    intro h0
    -- If `L = 0`, wait: `dotR L v = 0` for all `v`, which contradicts `hLavoid` if there is any `v ∈ V`
    -- not parallel to `e2 - e1`! Check: `V` has at least two non-parallel vectors for `n ≥ 5`!
    -- Even better: `hc_no_par` guarantees `V` has `C((n+1)/2, 2) ≥ 3` pairwise non-parallel vectors!
    have h01 : (0 : ZMod n) ≠ 1 ∧ (0 : ZMod n) ≠ -(1 : ZMod n) := by
      have h10 : (1 : ZMod n) ≠ 0 := by
        intro h; have := ZMod.val_one_eq_one_mod n
        rw [h, ZMod.val_zero] at this
        have : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
        omega
      have hneg : (0 : ZMod n) ≠ -(1 : ZMod n) := fun h => h10 (neg_eq_zero.mp h.symm)
      exact ⟨h10.symm, hneg⟩
    have h02 : (0 : ZMod n) ≠ 2 ∧ (0 : ZMod n) ≠ -(2 : ZMod n) := by
      have h20 : (2 : ZMod n) ≠ 0 := by
        intro h
        have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h)
        have hle := Nat.le_of_dvd (by decide) hdvd
        omega
      exact ⟨h20.symm, fun h => h20 (neg_eq_zero.mp h.symm)⟩
    let v1 : Fin d → ℝ := fun i => (c 0 i - c 1 i : ℝ)
    let v2 : Fin d → ℝ := fun i => (c 0 i - c 2 i : ℝ)
    have hv1 : v1 ∈ V := Finset.mem_image.mpr
      ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01⟩, rfl⟩
    have hv2 : v2 ∈ V := Finset.mem_image.mpr
      ⟨(0, 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h02⟩, rfl⟩
    have hv1_ne : v1 ≠ 0 := by
      intro h; apply hc_distinct 0 1 h01.1 h01.2; ext i
      have hi : (c 0 i : ℝ) - (c 1 i : ℝ) = 0 := congrFun h i
      exact_mod_cast sub_eq_zero.mp hi
    have hv2_ne : v2 ≠ 0 := by
      intro h; apply hc_distinct 0 2 h02.1 h02.2; ext i
      have hi : (c 0 i : ℝ) - (c 2 i : ℝ) = 0 := congrFun h i
      exact_mod_cast sub_eq_zero.mp hi
    -- Since `L = 0`, BOTH `v1` and `v2` must be parallel to `u = e2 - e1`, hence parallel to each other!
    have hp1 : ∃ t : ℝ, v1 = t • (fun a => (e2 a : ℝ) - (e1 a : ℝ)) := by
      by_contra hnot
      exact hLavoid v1 hv1 hnot (by simp [h0, dotR])
    have hp2 : ∃ t : ℝ, v2 = t • (fun a => (e2 a : ℝ) - (e1 a : ℝ)) := by
      by_contra hnot
      exact hLavoid v2 hv2 hnot (by simp [h0, dotR])
    rcases hp1 with ⟨t1, ht1⟩; rcases hp2 with ⟨t2, ht2⟩
    have ht1_ne : t1 ≠ 0 := fun h => hv1_ne (by rw [ht1, h, zero_smul])
    have ht2_ne : t2 ≠ 0 := fun h => hv2_ne (by rw [ht2, h, zero_smul])
    have hpar : v1 = (t1 / t2) • v2 := by
      rw [ht1, ht2, smul_smul, div_mul_cancel₀ _ ht2_ne]
    have hres := hc_no_par 0 1 0 2 h01.1 h01.2 h02.1 h02.2 ⟨t1 / t2, div_ne_zero ht1_ne ht2_ne, hpar⟩
    rcases hres with ⟨_, h12⟩ | ⟨h02', _⟩
    · rcases h12 with h | h
      · have : (1 : ZMod n) = 0 := by linear_combination -h
        exact h01.1 this.symm
      · have h3 : (3 : ZMod n) = 0 := by linear_combination h
        have hdvd : n ∣ 3 := (ZMod.natCast_eq_zero_iff 3 n).mp (by simpa using h3)
        have := Nat.le_of_dvd (by decide) hdvd; omega
    · rcases h02' with h | h
      · exact h02.1 h
      · exact h02.2 h
  -- `inL L Q` has at least 2 terms (`e1` and `e2`)!
  have hQ_max : maxWt L Q hQne = monWt L e1 :=
    le_antisymm (Finset.sup'_le _ _ hLmax) (le_maxWt L hQne he1)
  have hQ_inL2 : 2 ≤ (inL L Q hQne).support.card := by
    refine Finset.one_lt_card.mpr ⟨e1, ?_, e2, ?_, he12⟩
    · exact (mem_support_inL L hQne e1).mpr ⟨he1, hQ_max.symm⟩
    · exact (mem_support_inL L hQne e2).mpr ⟨he2, by rw [hQ_max, hLeq]⟩
  -- Define `α r = ∑ a, L a * (c r a : ℝ)`, max set `Smax`, min set `Smin`
  let α : ZMod n → ℝ := fun r => ∑ a : Fin d, L a * (c r a : ℝ)
  have hα_sym : ∀ r : ZMod n, α (-r) = α r := fun r => by simp [α, hc_sym]
  obtain ⟨rmax, _, hrmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod n)) α Finset.univ_nonempty
  obtain ⟨rmin, _, hrmin⟩ := Finset.exists_min_image (Finset.univ : Finset (ZMod n)) α Finset.univ_nonempty
  let Smax : Finset (ZMod n) := Finset.univ.filter (fun r => α r = α rmax)
  let Smin : Finset (ZMod n) := Finset.univ.filter (fun r => α r = α rmin)
  have hmin_lt_max : α rmin < α rmax := by
    obtain ⟨r1, r2, hne⟩ := hc_span L hL_ne
    have hle1 := hrmin r1 (Finset.mem_univ _)
    have hle2 := hrmin r2 (Finset.mem_univ _)
    have hge1 := hrmax r1 (Finset.mem_univ _)
    have hge2 := hrmax r2 (Finset.mem_univ _)
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> linarith
  have hdisj : Disjoint Smax Smin := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    have e1' : α r = α rmax := (Finset.mem_filter.mp h1).2
    have e2' : α r = α rmin := (Finset.mem_filter.mp h2).2
    linarith
  -- **Key property from `inL L (clearedAutoPoly c m (M m))` having `≥ 2` terms:**
  -- For EVERY `s ∈ Smax` and `r ∈ Smin`, `m = s - r ≠ 0`, and there are AT LEAST TWO `x ∈ Smin`
  -- such that `x + m ∈ Smax`!
  have hshift_two : ∀ s ∈ Smax, ∀ r ∈ Smin,
      2 ≤ (Smin.filter (fun x => x + (s - r) ∈ Smax)).card := by
    intro s hs r hr
    set m : ZMod n := s - r
    have hm_ne : m ≠ 0 := by
      intro h0
      have hsr : s = r := sub_eq_zero.mp h0
      exact Finset.disjoint_left.mp hdisj hs (hsr ▸ hr)
    have hPm_ne := clearedAutoPoly_ne_zero c m (M m)
    have h2 := two_le_support_card_inL_of_dvd L hQne hPm_ne (hQdvd m hm_ne) hQ_inL2
    obtain ⟨u1, hu1, u2, hu2, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < (inL L _ hPm_ne).support.card)
    have hu1' := (mem_support_inL L hPm_ne u1).mp hu1
    have hu2' := (mem_support_inL L hPm_ne u2).mp hu2
    obtain ⟨x1, hx1⟩ := (mem_support_clearedAutoPoly_iff c m (M m) u1).mp hu1'.1
    obtain ⟨x2, hx2⟩ := (mem_support_clearedAutoPoly_iff c m (M m) u2).mp hu2'.1
    have hx12 : x1 ≠ x2 := fun h => hu12 (by rw [← hx1, ← hx2, h])
    -- Compute `monWt L` of the exponent for any `x : ZMod n`
    let shiftExp : ZMod n → (Fin d →₀ ℕ) := fun x =>
      Finsupp.equivFunOnFinite.symm fun a => (c (x + m) a - c x a + (M m a : ℤ)).toNat
    have hwt_shift : ∀ x : ZMod n,
        monWt L (shiftExp x) = α (x + m) - α x + ∑ a : Fin d, L a * (M m a : ℝ) := by
      intro x
      simp only [monWt, shiftExp, α]
      have hcast : ∀ a : Fin d,
          (((Finsupp.equivFunOnFinite.symm fun a =>
            (c (x + m) a - c x a + (M m a : ℤ)).toNat) a : ℕ) : ℝ) =
            (c (x + m) a : ℝ) - (c x a : ℝ) + (M m a : ℝ) := by
        intro a
        have hnn := hM m hm_ne x a
        have h1 : (((c (x + m) a - c x a + (M m a : ℤ)).toNat : ℕ) : ℤ) =
            c (x + m) a - c x a + (M m a : ℤ) := Int.toNat_of_nonneg hnn
        have h2 : (((c (x + m) a - c x a + (M m a : ℤ)).toNat : ℕ) : ℝ) =
            ((c (x + m) a - c x a + (M m a : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
        simpa [Finsupp.equivFunOnFinite] using h2
      simp_rw [hcast]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    -- Note `shiftExp r ∈ (clearedAutoPoly c m (M m)).support`, with `r + m = s`!
    have hr_mem : shiftExp r ∈ (clearedAutoPoly c m (M m)).support :=
      (mem_support_clearedAutoPoly_iff c m (M m) _).mpr ⟨r, rfl⟩
    have hr_wt : monWt L (shiftExp r) = α rmax - α rmin + ∑ a : Fin d, L a * (M m a : ℝ) := by
      rw [hwt_shift r, show r + m = s by simp [m], (Finset.mem_filter.mp hs).2,
        (Finset.mem_filter.mp hr).2]
    have hmax_ge : α rmax - α rmin + ∑ a : Fin d, L a * (M m a : ℝ) ≤ maxWt L _ hPm_ne := by
      rw [← hr_wt]; exact le_maxWt L hPm_ne hr_mem
    have hgood : ∀ x : ZMod n, shiftExp x ∈ (inL L _ hPm_ne).support →
        x ∈ Smin.filter (fun x => x + m ∈ Smax) := by
      intro x hx
      have hwt_eq := ((mem_support_inL L hPm_ne _).mp hx).2
      rw [hwt_shift x] at hwt_eq
      have h1 : α (x + m) ≤ α rmax := hrmax (x + m) (Finset.mem_univ _)
      have h2 : α rmin ≤ α x := hrmin x (Finset.mem_univ _)
      have heq_max : α (x + m) = α rmax := by linarith
      have heq_min : α x = α rmin := by linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq_min⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq_max⟩⟩
    have hu1_in : shiftExp x1 ∈ (inL L _ hPm_ne).support := by rwa [show shiftExp x1 = u1 from hx1]
    have hu2_in : shiftExp x2 ∈ (inL L _ hPm_ne).support := by rwa [show shiftExp x2 = u2 from hx2]
    exact Finset.one_lt_card.mpr ⟨x1, hgood x1 hu1_in, x2, hgood x2 hu2_in, hx12⟩
  -- **Key property from `hLavoid` + `hc_no_par`:**
  -- Whenever `α a = α b` with `a ≠ b` and `a ≠ -b`, `c a - c b` MUST be parallel to `u = e2 - e1`!
  -- By `hc_no_par`, AT MOST ONE unordered pair of orbits `{a0, -a0}, {b0, -b0}` can have `α a0 = α b0`!
  have htie_unique : ∀ a b x y : ZMod n,
      a ≠ b → a ≠ -b → x ≠ y → x ≠ -y → α a = α b → α x = α y →
      ((a = x ∨ a = -x) ∧ (b = y ∨ b = -y)) ∨ ((a = y ∨ a = -y) ∧ (b = x ∨ b = -x)) := by
    intro a b x y hab1 hab2 hxy1 hxy2 hαab hαxy
    let vab : Fin d → ℝ := fun i => (c a i - c b i : ℝ)
    let vxy : Fin d → ℝ := fun i => (c x i - c y i : ℝ)
    have hvab_mem : vab ∈ V := Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab1, hab2⟩, rfl⟩
    have hvxy_mem : vxy ∈ V := Finset.mem_image.mpr
      ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy1, hxy2⟩, rfl⟩
    have hdot_ab : dotR L vab = 0 := by
      have : dotR L vab = α a - α b := by
        simp only [dotR, vab, α, mul_sub, Finset.sum_sub_distrib]
      linarith
    have hdot_xy : dotR L vxy = 0 := by
      have : dotR L vxy = α x - α y := by
        simp only [dotR, vxy, α, mul_sub, Finset.sum_sub_distrib]
      linarith
    have hp1 : ∃ t : ℝ, vab = t • (fun i => (e2 i : ℝ) - (e1 i : ℝ)) := by
      by_contra hnot; exact hLavoid vab hvab_mem hnot hdot_ab
    have hp2 : ∃ t : ℝ, vxy = t • (fun i => (e2 i : ℝ) - (e1 i : ℝ)) := by
      by_contra hnot; exact hLavoid vxy hvxy_mem hnot hdot_xy
    rcases hp1 with ⟨t1, ht1⟩; rcases hp2 with ⟨t2, ht2⟩
    have hvab_ne : vab ≠ 0 := by
      intro h; apply hc_distinct a b hab1 hab2; ext i
      exact_mod_cast sub_eq_zero.mp (congrFun h i)
    have hvxy_ne : vxy ≠ 0 := by
      intro h; apply hc_distinct x y hxy1 hxy2; ext i
      exact_mod_cast sub_eq_zero.mp (congrFun h i)
    have ht1_ne : t1 ≠ 0 := fun h => hvab_ne (by rw [ht1, h, zero_smul])
    have ht2_ne : t2 ≠ 0 := fun h => hvxy_ne (by rw [ht2, h, zero_smul])
    have hpar : vab = (t1 / t2) • vxy := by
      rw [ht1, ht2, smul_smul, div_mul_cancel₀ _ ht2_ne]
    exact hc_no_par a b x y hab1 hab2 hxy1 hxy2 ⟨t1 / t2, div_ne_zero ht1_ne ht2_ne, hpar⟩
  -- Deduce: EVERY `S ∈ {Smax, Smin}` has `S.card ≤ 4`, AND AT LEAST ONE of `Smax, Smin` is a single
  -- orbit `{r0, -r0}` (hence has `card ≤ 2`)!
  have hsingle_or_four :
      ((∃ r0 : ZMod n, Smin ⊆ {r0, -r0}) ∧ Smax.card ≤ 4) ∨
      ((∃ s0 : ZMod n, Smax ⊆ {s0, -s0}) ∧ Smin.card ≤ 4) := by
    have hcard_le4 : ∀ S : Finset (ZMod n), (∀ x ∈ S, ∀ y ∈ S, α x = α y) → S.card ≤ 4 := by
      intro S hS_eq
      by_cases h1 : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a ≠ -b
      · rcases h1 with ⟨a, ha, b, hb, hab1, hab2⟩
        have hsub : S ⊆ {a, -a, b, -b} := by
          intro x hx
          by_cases hxa : x = a ∨ x = -a
          · rcases hxa with rfl | rfl <;> simp
          · push Not at hxa
            have hres := htie_unique a b a x hab1 hab2 hxa.1.symm (fun h => hxa.2 (by rw [h, neg_neg]))
              (hS_eq a ha b hb) (hS_eq a ha x hx)
            rcases hres with ⟨_, hbx⟩ | ⟨hax', _⟩
            · rcases hbx with rfl | rfl <;> simp
            · rcases hax' with h | h
              · exact absurd h.symm hxa.1
              · exact absurd (by rw [h, neg_neg]) hxa.2
        calc S.card ≤ ({a, -a, b, -b} : Finset (ZMod n)).card := Finset.card_le_card hsub
          _ ≤ 4 := by
            refine le_trans (Finset.card_insert_le _ _) ?_
            refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
            refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
            simp
      · push Not at h1
        by_cases hne : S.Nonempty
        · rcases hne with ⟨a, ha⟩
          have hsub : S ⊆ {a, -a} := by
            intro x hx
            by_cases hxa : a = x
            · simp [hxa]
            · simp [h1 a ha x hx hxa]
          calc S.card ≤ ({a, -a} : Finset (ZMod n)).card := Finset.card_le_card hsub
            _ ≤ 2 := Finset.card_le_two
            _ ≤ 4 := by omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
    have hmax4 : Smax.card ≤ 4 := hcard_le4 Smax fun x hx y hy => by
      rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
    have hmin4 : Smin.card ≤ 4 := hcard_le4 Smin fun x hx y hy => by
      rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
    by_cases hmin_tie : ∃ a ∈ Smin, ∃ b ∈ Smin, a ≠ b ∧ a ≠ -b
    · right
      refine ⟨?_, hmin4⟩
      rcases hmin_tie with ⟨a, ha, b, hb, hab1, hab2⟩
      refine ⟨rmax, fun x hx => ?_⟩
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hres := htie_unique a b rmax x hab1 hab2 (Ne.symm hnot.1)
        (fun h => hnot.2 (by rw [h, neg_neg]))
        (by rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2])
        (by rw [(Finset.mem_filter.mp hx).2])
      -- Both branches force `rmax` or `-rmax` to equal `a` or `b`, so `rmax ∈ Smin` (by symmetry of `α`)!
      have hrmin_mem : rmax ∈ Smin := by
        rcases hres with ⟨h1, _⟩ | ⟨_, h2⟩
        · rcases h1 with h | h
          · exact h ▸ ha
          · have hα : α rmax = α a := by rw [← hα_sym rmax, ← h]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα.trans (Finset.mem_filter.mp ha).2⟩
        · rcases h2 with h | h
          · exact h ▸ hb
          · have hα : α rmax = α b := by rw [← hα_sym rmax, ← h]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα.trans (Finset.mem_filter.mp hb).2⟩
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) hrmin_mem
    · left
      refine ⟨?_, hmax4⟩
      push Not at hmin_tie
      refine ⟨rmin, fun x hx => ?_⟩
      by_cases h : rmin = x
      · simp [h]
      · have := hmin_tie rmin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) x hx h
        simp [show x = -rmin by rw [this, neg_neg]]
  -- **Final 15-line coset killer!**
  -- Abstract out the symmetric contradiction for `(A, B)` disjoint, symmetric, nonempty, `A ⊆ {r0, -r0}`,
  -- `B.card ≤ 4`, and `∀ s ∈ B, ∀ r ∈ A, 2 ≤ (A.filter (fun x => x + (s - r) ∈ B)).card`.
  have hkiller : ∀ (A B : Finset (ZMod n)),
      Disjoint A B → A.Nonempty → B.Nonempty →
      (∀ x ∈ B, -x ∈ B) →
      (∃ r0 : ZMod n, A ⊆ {r0, -r0}) → B.card ≤ 4 →
      (∀ s ∈ B, ∀ r ∈ A, 2 ≤ (A.filter (fun x => x + (s - r) ∈ B)).card) → False := by
    intro A B hAB hAne hBne hBsym ⟨r0, hAsub⟩ hB4 htwo
    -- `A.card ≤ 2`, and `2 ≤ A.card` from `htwo`, so `A = {r0, -r0}` with `r0 ≠ -r0`!
    obtain ⟨s0, hs0⟩ := hBne
    obtain ⟨ra, hra⟩ := hAne
    have hA2 : 2 ≤ A.card := le_trans (htwo s0 hs0 ra hra) (Finset.card_filter_le _ _)
    have hA_le2 : A.card ≤ 2 := le_trans (Finset.card_le_card hAsub) Finset.card_le_two
    have hAeq : A = {r0, -r0} := by
      have hcard_pair : ({r0, -r0} : Finset (ZMod n)).card ≤ 2 := Finset.card_le_two
      exact Finset.eq_of_subset_of_card_le hAsub (by omega)
    have hr0_ne : r0 ≠ -r0 := by
      intro h; rw [hAeq, ← h, Finset.pair_eq_singleton, Finset.card_singleton] at hA2; omega
    have h2r0_ne : (2 : ZMod n) * r0 ≠ 0 := by
      intro h; apply hr0_ne; linear_combination h
    -- For EVERY `s ∈ B`, `s + 2 * r0 ∈ B`!
    have hstep : ∀ s ∈ B, s + 2 * r0 ∈ B := by
      intro s hs
      have hneg_mem : -r0 ∈ A := by simp [hAeq]
      have h2f := htwo s hs (-r0) hneg_mem
      -- `A.filter (fun x => x + (s - (-r0)) ∈ B)` has card `≥ 2`, and `A` has card `2`,
      -- so EVERY element of `A` (in particular `r0`) satisfies `x + (s + r0) ∈ B`!
      have hfeq : A.filter (fun x => x + (s - -r0) ∈ B) = A :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hr0_in : r0 ∈ A.filter (fun x => x + (s - -r0) ∈ B) := by
        rw [hfeq, hAeq]; simp
      have hmem := (Finset.mem_filter.mp hr0_in).2
      have hadd_eq : r0 + (s - -r0) = s + 2 * r0 := by ring
      rwa [hadd_eq] at hmem
    -- Therefore `s0, s0 + 2*r0, s0 + 4*r0, s0 + 6*r0, s0 + 8*r0` all lie in `B`!
    -- Since `B.card ≤ 4`, two of these 5 elements coincide, so `k * (2 * r0) = 0` for some `k ∈ {1, 2, 3, 4}`!
    have hiter : ∀ k : ℕ, s0 + (k : ZMod n) * (2 * r0) ∈ B := by
      intro k
      induction k with
      | zero => simpa using hs0
      | succ k ih =>
        have := hstep _ ih
        simpa [Nat.cast_succ, add_mul, add_assoc] using this
    let f5 : Fin 5 → ZMod n := fun i => s0 + (i.val : ZMod n) * (2 * r0)
    have hf5_mem : ∀ i : Fin 5, f5 i ∈ B := fun i => hiter i.val
    have hnot_inj : ¬ Function.Injective f5 := by
      intro hinj
      have h5le : 5 ≤ B.card := by
        calc 5 = (Finset.univ.image f5).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          _ ≤ B.card := Finset.card_le_card fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hf5_mem i
      omega
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨i, j, hij_eq, hij_ne⟩
    -- WLOG `i < j`, so `1 ≤ j - i ≤ 4` and `((j - i : ℕ) : ZMod n) * (2 * r0) = 0`
    have hord : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ (k : ZMod n) * (2 * r0) = 0 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
      · refine ⟨j.val - i.val, by omega, by omega, ?_⟩
        have hsub : ((j.val - i.val : ℕ) : ZMod n) = (j.val : ZMod n) - (i.val : ZMod n) := by
          rw [Nat.cast_sub hlt.le]
        rw [hsub]
        linear_combination hij_eq.symm
      · refine ⟨i.val - j.val, by omega, by omega, ?_⟩
        have hsub : ((i.val - j.val : ℕ) : ZMod n) = (i.val : ZMod n) - (j.val : ZMod n) := by
          rw [Nat.cast_sub hgt.le]
        rw [hsub]
        linear_combination hij_eq
    rcases hord with ⟨k, hk1, hk4, hk0⟩
    -- Since `n` is odd, `2` is invertible in `ZMod n`!
    have h2_unit : IsUnit (2 : ZMod n) :=
      (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
        (by rcases hnodd with ⟨m, rfl⟩; omega))
    -- Rule out `k = 1, 2, 4` (`2 * r0 ≠ 0`, and `2` is a unit, so `2 * (2*r0) = 0` and `4 * (2*r0) = 0` are impossible!)
    have hk3 : k = 3 := by
      have hne1 : k ≠ 1 := fun h => by subst h; simp at hk0; exact h2r0_ne hk0
      have hne2 : k ≠ 2 := fun h => by
        subst h
        exact h2r0_ne (h2_unit.mul_left_cancel (by simpa using hk0))
      have hne4 : k ≠ 4 := fun h => by
        subst h
        have h4 : (2 : ZMod n) * ((2 : ZMod n) * (2 * r0)) = 0 := by linear_combination hk0
        have h2' : (2 : ZMod n) * (2 * r0) = 0 := h2_unit.mul_left_cancel (by simpa using h4)
        exact h2r0_ne (h2_unit.mul_left_cancel (by simpa using h2'))
      omega
    subst hk3
    -- So `3 * (2 * r0) = 0`, hence `3 * r0 = 0` (since `2` is a unit)!
    have h3r0 : (3 : ZMod n) * r0 = 0 := by
      have : (2 : ZMod n) * ((3 : ZMod n) * r0) = 0 := by linear_combination hk0
      exact h2_unit.mul_left_cancel (by simpa using this)
    -- Therefore `2 * r0 = -r0`! So `B` is closed under `+ (-r0)` and `+ r0`!
    -- Wait: `s0, s0 + r0, s0 - r0` are 3 distinct elements of `B`!
    -- Since `B` is symmetric (`-x ∈ B`), `B` also contains `-s0, -s0 - r0, -s0 + r0`!
    -- Since `B.card ≤ 4` and the two cosets `s0 + {0, r0, -r0}` and `-s0 + {0, r0, -r0}` each have size 3,
    -- they MUST overlap, forcing `2 * s0 ∈ {0, r0, -r0}`!
    -- Since `3 * r0 = 0` and `2` is a unit, `2 * s0 ∈ {0, r0, -r0}` implies `s0 ∈ {0, r0, -r0}`!
    -- Hence `s0 + {0, r0, -r0} = {0, r0, -r0} ⊆ B`, so `r0 ∈ B`!
    -- Contradicting `r0 ∈ A` and `Disjoint A B`!
    have hcoset : ∀ s ∈ B, s ∈ B ∧ s + r0 ∈ B ∧ s - r0 ∈ B := by
      intro s hs
      have h1 : s + 2 * r0 ∈ B := hstep s hs
      have h2 : s + 2 * r0 + 2 * r0 ∈ B := hstep _ h1
      have heq1 : s + 2 * r0 = s - r0 := by linear_combination h3r0
      have heq2 : s + 2 * r0 + 2 * r0 = s + r0 := by linear_combination h3r0
      exact ⟨hs, heq2 ▸ h2, heq1 ▸ h1⟩
    have hr0_ne0 : r0 ≠ 0 := fun h => h2r0_ne (by rw [h, mul_zero])
    let C1 : Finset (ZMod n) := {s0, s0 + r0, s0 - r0}
    let C2 : Finset (ZMod n) := {-s0, -s0 + r0, -s0 - r0}
    have hC1_sub : C1 ⊆ B := by
      intro x hx
      simp only [C1, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h <;> rw [h]
      · exact (hcoset s0 hs0).1
      · exact (hcoset s0 hs0).2.1
      · exact (hcoset s0 hs0).2.2
    have hC2_sub : C2 ⊆ B := by
      intro x hx
      have hns0 : -s0 ∈ B := hBsym s0 hs0
      simp only [C2, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h <;> rw [h]
      · exact (hcoset (-s0) hns0).1
      · exact (hcoset (-s0) hns0).2.1
      · exact (hcoset (-s0) hns0).2.2
    have hC1_card : C1.card = 3 := by
      have h1 : s0 ≠ s0 + r0 := fun h => hr0_ne0 (by linear_combination -h)
      have h2 : s0 ≠ s0 - r0 := fun h => hr0_ne0 (by linear_combination h)
      have h3 : s0 + r0 ≠ s0 - r0 := fun h => h2r0_ne (by linear_combination h)
      simp [C1, h1, h2, h3]
    have hC2_card : C2.card = 3 := by
      have h1 : -s0 ≠ -s0 + r0 := fun h => hr0_ne0 (by linear_combination -h)
      have h2 : -s0 ≠ -s0 - r0 := fun h => hr0_ne0 (by linear_combination h)
      have h3 : -s0 + r0 ≠ -s0 - r0 := fun h => h2r0_ne (by linear_combination h)
      simp [C2, h1, h2, h3]
    -- `C1` and `C2` cannot be disjoint since `3 + 3 = 6 > 4 ≥ B.card`!
    have hnot_disj : ¬ Disjoint C1 C2 := by
      intro hd
      have h6 : 6 ≤ B.card := by
        calc 6 = C1.card + C2.card := by omega
          _ = (C1 ∪ C2).card := (Finset.card_union_of_disjoint hd).symm
          _ ≤ B.card := Finset.card_le_card (Finset.union_subset hC1_sub hC2_sub)
      omega
    rw [Finset.not_disjoint_iff] at hnot_disj
    rcases hnot_disj with ⟨x, hx1, hx2⟩
    -- Extract `2 * s0 ∈ {0, r0, -r0}`
    have h2s0 : 2 * s0 = 0 ∨ 2 * s0 = r0 ∨ 2 * s0 = -r0 := by
      simp only [C1, C2, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; linear_combination h
      · right; right; linear_combination h
      · left; linear_combination h
      · right; left; linear_combination h - h3r0
      · right; left; linear_combination h
      · right; right; linear_combination h + h3r0
      · left; linear_combination h
    -- Multiply by `2⁻¹` using `2 * (-r0) = r0` and `2 * r0 = -r0`!
    have hs0_in : s0 = 0 ∨ s0 = r0 ∨ s0 = -r0 := by
      rcases h2s0 with h | h | h
      · left; exact h2_unit.mul_left_cancel (by simpa using h)
      · right; right
        have : (2 : ZMod n) * s0 = (2 : ZMod n) * (-r0) := by linear_combination h + h3r0
        exact h2_unit.mul_left_cancel this
      · right; left
        have : (2 : ZMod n) * s0 = (2 : ZMod n) * r0 := by linear_combination h - h3r0
        exact h2_unit.mul_left_cancel this
    -- In all 3 cases, `r0 ∈ C1 ⊆ B`!
    have hr0_in_B : r0 ∈ B := by
      apply hC1_sub
      simp only [C1, Finset.mem_insert, Finset.mem_singleton]
      rcases hs0_in with rfl | rfl | rfl
      · right; left; ring
      · left; rfl
      · right; right; linear_combination h3r0
    exact Finset.disjoint_left.mp hAB (by simp [hAeq]) hr0_in_B
  -- Apply `hkiller` to whichever of `(Smin, Smax)` or `(Smax, Smin)` has the single-orbit side!
  have hSmax_ne : Smax.Nonempty := ⟨rmax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hSmin_ne : Smin.Nonempty := ⟨rmin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hSmax_sym : ∀ x ∈ Smax, -x ∈ Smax := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hα_sym, (Finset.mem_filter.mp hx).2]⟩
  have hSmin_sym : ∀ x ∈ Smin, -x ∈ Smin := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hα_sym, (Finset.mem_filter.mp hx).2]⟩
  rcases hsingle_or_four with ⟨hA, hB4⟩ | ⟨hA, hB4⟩
  · exact hkiller Smin Smax hdisj.symm hSmin_ne hSmax_ne hSmax_sym hA hB4 hshift_two
  · refine hkiller Smax Smin hdisj hSmax_ne hSmin_ne hSmin_sym hA hB4 ?_
    -- Symmetrize `hshift_two`: `y ↦ y - (r - s) = y + (s - r)` bijects `{x ∈ Smin | x + (s - r) ∈ Smax}`
    -- with `{y ∈ Smax | y + (r - s) ∈ Smin}`!
    intro r hr s hs
    have h2 := hshift_two s hs r hr
    have hcard_eq : (Smin.filter (fun x => x + (s - r) ∈ Smax)).card =
        (Smax.filter (fun y => y + (r - s) ∈ Smin)).card := by
      refine Finset.card_bij (fun x _ => x + (s - r)) ?_ ?_ ?_
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨hx'.2, ?_⟩
        simpa [show x + (s - r) + (r - s) = x by ring] using hx'.1
      · intro x1 _ x2 _ heq; linear_combination heq
      · intro y hy
        have hy' := Finset.mem_filter.mp hy
        refine ⟨y + (r - s), Finset.mem_filter.mpr ⟨hy'.2, ?_⟩, by ring⟩
        simpa [show y + (r - s) + (s - r) = y by ring] using hy'.1
    omega

end CycleNoMixing
