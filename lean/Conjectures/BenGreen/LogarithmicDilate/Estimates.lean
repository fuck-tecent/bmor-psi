import Conjectures.BenGreen.LogarithmicDilate.Avoidance
-- Apache-2.0. Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eeefc60e52ede1e3bcc4dcddb76817fb013dc793/proofs/Green32.green_32.variants.log_regime.lean
-- Formal statement and definitions: Copyright 2026 The Formal Conjectures Authors.
-- Split and ported to 4.36.0 for Green 32 (logarithmic variant).
namespace OMA.Green32LogRegime
open Finset Filter Asymptotics
open scoped Pointwise Topology
noncomputable section
section GridBump

variable {p : ℕ} [NeZero p]

def lengthZ (x : ZMod p) : ℝ := |(x.valMinAbs : ℝ)|

omit [NeZero p] in
lemma lengthZ_nonneg (x : ZMod p) : 0 ≤ lengthZ x := abs_nonneg _

omit [NeZero p] in
lemma lengthZ_neg (x : ZMod p) : lengthZ (-x) = lengthZ x := by
  have h : |(-x).valMinAbs| = |x.valMinAbs| := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, ZMod.natAbs_valMinAbs_neg]
  unfold lengthZ
  exact_mod_cast h

lemma lengthZ_add (x y : ZMod p) : lengthZ (x + y) ≤ lengthZ x + lengthZ y := by
  have h := min_lift (p := p) (x.valMinAbs + y.valMinAbs)
  rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs] at h
  unfold lengthZ
  exact_mod_cast h.trans (abs_add_le _ _)

lemma lengthZ_sub (x y : ZMod p) : lengthZ (x - y) ≤ lengthZ x + lengthZ y := by
  simpa [sub_eq_add_neg, lengthZ_neg] using lengthZ_add x (-y)

def arc (p : ℕ) [NeZero p] (X : ℝ) := univ.filter fun x : ZMod p ↦ lengthZ x ≤ X

lemma arc_card {X : ℝ} (hx : 0 ≤ X) : ((arc p X).card : ℝ) ≤ 2 * X + 1 := by
  let N := ⌊X⌋₊
  have hb : (arc p X).card ≤ (Icc (-(N : ℤ)) (N : ℤ)).card := by
    refine card_le_card_of_injOn ZMod.valMinAbs ?_ ZMod.injective_valMinAbs.injOn
    intro i hi
    have hi' : i.valMinAbs.natAbs ≤ N :=
      Nat.le_floor (by simpa [lengthZ] using (mem_filter.mp hi).2 :
        (i.valMinAbs.natAbs : ℝ) ≤ X)
    change i.valMinAbs ∈ Icc (-(N : ℤ)) (N : ℤ)
    rw [mem_Icc]
    omega
  rw [Int.card_Icc] at hb
  have hc : (arc p X).card ≤ 2 * N + 1 := by omega
  have hd : ((arc p X).card : ℝ) ≤ 2 * (N : ℝ) + 1 := by exact_mod_cast hc
  linarith [show (N : ℝ) ≤ X from Nat.floor_le hx]

set_option maxHeartbeats 900000 in
lemma chord_grid (x : ZMod p) :
    4 * lengthZ x / p ≤ ‖ZMod.stdAddChar x - 1‖ ∧
    ‖ZMod.stdAddChar x - 1‖ ≤ 8 * lengthZ x / p := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast NeZero.pos p
  let t := 2 * Real.pi * (x.valMinAbs : ℝ) / p
  have hχ : ZMod.stdAddChar x = Complex.exp (Complex.I * (t : ℂ)) := by
    conv => lhs; rw [← ZMod.coe_valMinAbs x, ZMod.stdAddChar_coe]
    unfold t
    push_cast
    congr 1
    ring
  have ht : |t| = 2 * Real.pi * lengthZ x / p := by
    unfold t lengthZ
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hp]
  have hl : 2 * lengthZ x ≤ p := by
    have h : 2 * x.valMinAbs.natAbs ≤ p := by have := x.natAbs_valMinAbs_le; omega
    simpa [lengthZ] using (show 2 * (x.valMinAbs.natAbs : ℝ) ≤ p by exact_mod_cast h)
  rw [hχ]
  constructor
  · have hh : |t / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), ht]
      have h := mul_le_mul_of_nonneg_left hl Real.pi_pos.le
      field_simp
      linarith
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hh)
      (by norm_num : (0 : ℝ) ≤ 2))
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), ht]
    exact le_of_eq (by field_simp; ring)
  · refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)).trans ?_
    rw [Real.norm_eq_abs, ht]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [Real.pi_le_four]) (lengthZ_nonneg x)) hp.le

def smoothArc (M X : ℝ) (x : ZMod p) : ℝ :=
  (∑ z ∈ arc p (130 * X), kernel M (x - z)) / ∑ z : ZMod p, kernel M z

def bump (M X : ℝ) (x : ZMod p) : ℝ :=
  if lengthZ x ≤ 100 * X then 1 else if lengthZ x ≤ 160 * X then smoothArc M X x else 0

lemma kernel_sum_pos (M : ℝ) : 0 < ∑ z : ZMod p, kernel M z :=
  mass_pos (fun _ ↦ pin_pos _ _ _)

lemma kernel_sum_lower {M : ℝ} (hm : 1 ≤ M) :
    (p : ℝ) ≤ 20 * M * ∑ z : ZMod p, kernel M z := by
  have h := kernel_zero_lower (p := p) hm
  simp only [coeff, C, freq, AddChar.mulShift_apply, zero_mul, AddChar.map_zero_eq_one,
    Complex.one_re, mul_one, ← mul_div_assoc] at h
  have hp : 0 < (p : ℝ) := by exact_mod_cast NeZero.pos p
  linarith [(le_div_iff₀ hp).mp h]

lemma smoothArc_range (M X : ℝ) (x : ZMod p) :
    0 ≤ smoothArc M X x ∧ smoothArc M X x ≤ 1 := by
  have he : ∑ z : ZMod p, kernel M (x - z) = ∑ z : ZMod p, kernel M z :=
    Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ ↦ rfl
  refine ⟨div_nonneg (sum_nonneg fun _ _ ↦ (pin_pos _ _ _).le) (kernel_sum_pos M).le,
    (div_le_one (kernel_sum_pos M)).mpr ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ (pin_pos _ _ _).le)).trans_eq he

lemma bump_range (M X : ℝ) (x : ZMod p) : 0 ≤ bump M X x ∧ bump M X x ≤ 1 := by
  unfold bump
  split_ifs <;> first | exact smoothArc_range M X x | norm_num

lemma bump_support (M X : ℝ) (x : ZMod p) (hx : bump M X x ≠ 0) : lengthZ x ≤ 160 * X := by
  unfold bump at hx
  split_ifs at hx <;> first | contradiction | linarith [lengthZ_nonneg x]

lemma bump_mass (M : ℝ) {X : ℝ} (hx : 1 ≤ X) :
    ∑ x : ZMod p, bump M X x ≤ 321 * X := by
  have he : ∑ x : ZMod p, bump M X x = ∑ x ∈ arc p (160 * X), bump M X x := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro x _ h
    by_contra hn
    exact h (mem_filter.mpr ⟨mem_univ _, bump_support M X x hn⟩)
  rw [he]
  refine (sum_le_sum fun x _ ↦ (bump_range M X x).2).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one]
  linarith [arc_card (p := p) (show 0 ≤ 160 * X by linarith)]

set_option maxHeartbeats 900000 in
lemma bump_overlap (M : ℝ) {X N : ℝ} (hn : 0 ≤ N)
    (hscale : N * (320 * X) ≤ p) (x y : ZMod p) :
    bump M X y ≤ Real.exp 32 * kernel N (x - y) ∨ bump M X x = 0 := by
  by_cases h : bump M X x = 0
  · exact Or.inr h
  left
  by_cases hy : bump M X y = 0
  · rw [hy]
    exact (mul_pos (Real.exp_pos _) (pin_pos _ _ _)).le
  have hl : lengthZ (x - y) ≤ 320 * X := by
    linarith [lengthZ_sub x y, bump_support M X x h, bump_support M X y hy]
  have hp : 0 < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have hch : N * ‖ZMod.stdAddChar (x - y) - 1‖ ≤ 8 := by
    refine (mul_le_mul_of_nonneg_left (chord_grid _).2 hn).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left hl hn]
  have hs := pow_le_pow_left₀ (mul_nonneg hn (norm_nonneg _)) hch 2
  rw [mul_pow, chord_sq] at hs
  refine (bump_range M X y).2.trans ?_
  rw [kernel, pin, ← Real.exp_add, Real.one_le_exp_iff]
  linarith

lemma kernel_far {M X : ℝ} (hm : 0 ≤ M) (hx : 0 ≤ X) (x : ZMod p) (hl : X ≤ lengthZ x) :
    kernel M x ≤ Real.exp (-((M * X / p) ^ 2)) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have hc : 2 * (M * X / p) ≤ M * ‖ZMod.stdAddChar x - 1‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (chord_grid x).1 hm)
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) hp.le
  have hs := pow_le_pow_left₀ (by positivity) hc 2
  rw [mul_pow M, chord_sq] at hs
  apply Real.exp_le_exp.mpr
  linarith [sq_nonneg (M * X / p)]

set_option maxHeartbeats 900000 in
lemma bump_error {M X : ℝ} (hm : 1 ≤ M) (hx : 0 ≤ X) (x : ZMod p) :
    |bump M X x - smoothArc M X x| ≤ 20 * M * Real.exp (-((M * X / p) ^ 2)) := by
  let g := fun z : ZMod p ↦ kernel M (x - z)
  let s := arc p (130 * X)
  let E := Real.exp (-((M * X / p) ^ 2))
  have hbound (u : Finset (ZMod p)) (hu : ∀ z ∈ u, X ≤ lengthZ (x - z)) :
      ∑ z ∈ u, g z ≤ 20 * M * E * ∑ z : ZMod p, kernel M z := by
    refine (sum_le_sum fun z hz ↦ kernel_far (by linarith : 0 ≤ M) hx _ (hu z hz)).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_right_comm (20 * M) E]
    have hc : (u.card : ℝ) ≤ p := by exact_mod_cast (card_le_univ u).trans_eq (ZMod.card p)
    exact mul_le_mul_of_nonneg_right (hc.trans (kernel_sum_lower hm)) (Real.exp_pos _).le
  have hpos := kernel_sum_pos (p := p) M
  have hsum : ∑ z, g z = ∑ z : ZMod p, kernel M z :=
    Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ ↦ rfl
  unfold bump
  split
  · rename_i h
    rw [abs_of_nonneg (sub_nonneg.mpr (smoothArc_range M X x).2), smoothArc,
      one_sub_div hpos.ne', div_le_iff₀ hpos]
    have hi := sum_compl_add_sum s g
    rw [hsum] at hi
    change (∑ z : ZMod p, kernel M z) - ∑ z ∈ s, g z ≤ _
    rw [← hi, add_sub_cancel_right, hi]
    apply hbound
    intro z hz
    have hl : ¬ lengthZ z ≤ 130 * X := fun ht ↦
      mem_compl.mp hz (mem_filter.mpr ⟨mem_univ _, ht⟩)
    have ht := lengthZ_sub x (x - z)
    rw [sub_sub_cancel] at ht
    linarith
  · split
    · rw [sub_self, abs_zero]
      positivity
    · rename_i h
      rw [zero_sub, abs_neg, abs_of_nonneg (smoothArc_range M X x).1, smoothArc, div_le_iff₀ hpos]
      apply hbound
      intro z hz
      have hl := lengthZ_add (x - z) z
      rw [sub_add_cancel] at hl
      linarith [(mem_filter.mp hz).2]

end GridBump

section BumpSpectrum

variable {p : ℕ} [NeZero p]

lemma kernel_complex (M : ℝ) (x : ZMod p) :
    (kernel M x : ℂ) = ∑ h : ZMod p, (coeff (kernel M) h : ℂ) * ZMod.stdAddChar (h * x) := by
  have he := real_transform (coeff_neg (p := p) (kernel M)) (freq x)
  rw [← kernel_inversion M x]
  simp_rw [freq_swap x] at he
  simpa only [freq, AddChar.mulShift_apply, mul_comm x] using he.symm

def spectrum (c : ZMod p → ℂ) (x : ZMod p) := ∑ h, c h * ZMod.stdAddChar (h * x)

set_option maxHeartbeats 900000 in
lemma smooth_spectrum {X M L : ℝ} (hx : 1 ≤ X) (hm : 1 ≤ M)
    (hL : 261 * X * (20 * M) ≤ L * p) (y : ZMod p) :
    ∃ c : ZMod p → ℂ, (∀ h, ‖c h‖ ≤ L * coeff (kernel M) h) ∧
      ∀ x, (smoothArc M X (x - y) : ℂ) = spectrum c x := by
  let s := arc p (130 * X)
  let Z := ∑ z : ZMod p, kernel M z
  have hz : 0 < Z := kernel_sum_pos M
  have hp : 0 < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have hl : 0 ≤ L := nonneg_of_mul_nonneg_left (le_trans (by positivity) hL) hp
  have hs : (s.card : ℝ) ≤ L * Z := by
    have hcard : (s.card : ℝ) ≤ 261 * X := by
      linarith [arc_card (p := p) (show 0 ≤ 130 * X by linarith)]
    apply le_of_mul_le_mul_right _ (show 0 < 20 * M by positivity)
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 20 * M)
      _ ≤ L * p := hL
      _ ≤ L * Z * (20 * M) := by
        rw [mul_assoc, mul_comm Z]
        exact mul_le_mul_of_nonneg_left (kernel_sum_lower hm) hl
  let u := fun h z : ZMod p ↦ ZMod.stdAddChar (h * (-y - z))
  refine ⟨fun h ↦ (∑ z ∈ s, (coeff (kernel M) h : ℂ) * u h z) / (Z : ℂ), ?_, ?_⟩
  · intro h
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz, div_le_iff₀ hz]
    refine (norm_sum_le _ _).trans ?_
    have hc := kernel_coeff_nonneg M h
    simp only [u, norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc, sum_const, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hs hc]
  · intro x
    change (( (∑ z ∈ s, kernel M (x - y - z)) / Z : ℝ) : ℂ) = _
    rw [Complex.ofReal_div, Complex.ofReal_sum]
    simp only [kernel_complex, spectrum,
      div_mul_eq_mul_div, ← sum_div, sum_mul]
    rw [sum_comm]
    apply congrArg (· / (Z : ℂ))
    apply sum_congr rfl
    intro h _
    apply sum_congr rfl
    intro z _
    rw [show h * (x - y - z) = h * (-y - z) + h * x by ring, AddChar.map_add_eq_mul, mul_assoc]

lemma spectrum_mul (a : ZMod p) (c d : ZMod p → ℂ) (x : ZMod p) :
    spectrum c (a * x) * spectrum d x =
      spectrum (fun v ↦ ∑ h, c h * d (v - h * a)) x := by
  unfold spectrum
  simp only [sum_mul]
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.addLeft (h * a))
  intro v
  rw [show Equiv.addLeft (h * a) v = h * a + v from rfl, add_sub_cancel_left, add_mul, AddChar.map_add_eq_mul, mul_assoc h]
  ring

set_option maxHeartbeats 900000 in
lemma spectrum_prod (f : ZMod p → ℝ) (c : ZMod p → ℂ)
    (hf : ∀ x, (f x : ℂ) = spectrum c x) {M L : ℝ}
    (hc : ∀ h, ‖c h‖ ≤ L * coeff (kernel M) h) (hl : 0 ≤ L)
    (S : Finset (ZMod p)) :
    ∃ d : ZMod p → ℂ, (∀ v, ‖d v‖ ≤ L ^ S.card * coeff (bundle S M) v) ∧
      ∀ x, ((∏ a ∈ S, f (a * x) : ℝ) : ℂ) = spectrum d x := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun v ↦ if v = 0 then 1 else 0, ?_, ?_⟩
    · intro v
      by_cases hv : v = 0
      · have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
        simp [hv, coeff, bundle, C, freq, ZMod.card, hp]
      · simpa [hv] using coeff_nonneg (pinned_bundle ∅ M).test v
    · intro x
      simp [spectrum, ite_mul, AddChar.map_zero_eq_one]
  | @insert a S ha ih =>
    obtain ⟨d, hd, he⟩ := ih
    refine ⟨fun v ↦ ∑ h, c h * d (v - h * a), ?_, ?_⟩
    · intro v
      have hb : bundle (insert a S) M = fun x ↦ pin (freq a) (M ^ 2) x * bundle S M x :=
        funext fun _ ↦ prod_insert ha
      rw [hb, coeff_pin, card_insert_of_notMem ha, pow_succ, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro h _
      rw [norm_mul]
      exact (mul_le_mul (hc h) (hd _) (norm_nonneg _)
        (mul_nonneg hl (kernel_coeff_nonneg _ _))).trans_eq (by ring)
    · intro x
      rw [prod_insert ha, Complex.ofReal_mul, hf, he, spectrum_mul]

variable {w : ZMod p → ℝ}

set_option maxHeartbeats 900000 in
lemma spectrum_mean (hw : Pinned (ZMod p) w) (T : ℕ)
    {ι : Type*} [Fintype ι] (f : ZMod p → ℝ) (c : ι → ℂ) (v : ι → ZMod p)
    (hf : ∀ x, (f x : ℂ) = ∑ i, c i * ZMod.stdAddChar (v i * x)) :
    (mean (copies w T) (fun d ↦ f (total T d)) : ℂ) =
      ∑ i, c i * (phi w (v i) ^ T : ℝ) := by
  let W := copies w T
  have h (u : ZMod p) :
      (∑ d, (W d : ℂ) * ZMod.stdAddChar (u * total T d)) / ((∑ d, W d : ℝ) : ℂ) =
        ((phi w u ^ T : ℝ) : ℂ) := by
    unfold phi
    rw [← copies_transform hw.even]
    have ht := real_transform (hw.copies_law T).even ((freq u).compAddMonoidHom (total T))
    rw [mean, Complex.ofReal_div, ← ht]
    rfl
  change (((∑ d, W d * f (total T d)) / ∑ d, W d : ℝ) : ℂ) = _
  rw [Complex.ofReal_div, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, hf, mul_sum]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro i _
  rw [← h, ← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun d _ ↦ by ring

lemma spectrum_single (hw : Pinned (ZMod p) w) (T : ℕ) (a : ZMod p)
    (f : ZMod p → ℝ) (c : ZMod p → ℂ) (hf : ∀ x, (f x : ℂ) = spectrum c x) :
    (mean (copies w T) (fun d ↦ f (a * total T d)) : ℂ) =
      ∑ h, c h * (phi w (h * a) ^ T : ℝ) :=
  spectrum_mean hw T (fun x ↦ f (a * x)) c (fun h ↦ h * a)
    (fun x ↦ by simp only [hf, spectrum, mul_assoc])

lemma spectrum_pair (hw : Pinned (ZMod p) w) (T : ℕ) (a : ZMod p)
    (f g : ZMod p → ℝ) (c d : ZMod p → ℂ)
    (hf : ∀ x, (f x : ℂ) = spectrum c x) (hg : ∀ x, (g x : ℂ) = spectrum d x) :
    (mean (copies w T) (fun u ↦ f (a * total T u) * g (total T u)) : ℂ) =
      ∑ h, ∑ v, c h * d v * (phi w (h * a + v) ^ T : ℝ) := by
  rw [← Fintype.sum_prod_type' (fun h v ↦ c h * d v * (phi w (h * a + v) ^ T : ℝ))]
  apply spectrum_mean hw T (fun x ↦ f (a * x) * g x)
    (fun i : ZMod p × ZMod p ↦ c i.1 * d i.2) (fun i ↦ i.1 * a + i.2)
  intro x
  rw [Complex.ofReal_mul, hf, hg, spectrum, spectrum, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro h _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  rw [add_mul, AddChar.map_add_eq_mul, mul_assoc h]
  ring

end BumpSpectrum

section BumpDiscrepancy

variable {p : ℕ} [NeZero p] {w : ZMod p → ℝ}

def trial (w : ZMod p → ℝ) (T : ℕ) (f : ZMod p → ℝ) (a : ZMod p) :=
  mean (copies w T) (fun u ↦ f (a * total T u))

def trialSet (w : ZMod p → ℝ) (T : ℕ) (f : ZMod p → ℝ) (S : Finset (ZMod p)) :=
  mean (copies w T) (fun u ↦ ∏ a ∈ S, f (a * total T u))

lemma trial_bound (hw : Pinned (ZMod p) w) (T : ℕ) (a : ZMod p)
    (f : ZMod p → ℝ) (c : ZMod p → ℂ) (hf : ∀ x, (f x : ℂ) = spectrum c x)
    {M L : ℝ} (hc : ∀ h, ‖c h‖ ≤ L * coeff (kernel M) h) :
    |trial w T f a| ≤ L * q w M T a := by
  rw [trial, ← Real.norm_eq_abs, ← Complex.norm_real, spectrum_single hw T a f c hf,
    q_spectrum hw.even, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro h _
  have hp := pow_nonneg (phi_mem hw (h * a)).1 T
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc h) hp

set_option maxHeartbeats 900000 in
lemma trial_step (ho : OddGroup (ZMod p)) (hw : Pinned (ZMod p) w)
    (T : ℕ) (a : ZMod p) (S : Finset (ZMod p)) (ha : a ∉ S)
    (f : ZMod p → ℝ) (c : ZMod p → ℂ) (hf : ∀ x, (f x : ℂ) = spectrum c x)
    {M L e : ℝ} (hc : ∀ h, ‖c h‖ ≤ L * coeff (kernel M) h) (hl : 0 ≤ L)
    (he : 0 ≤ e) (he' : e ≤ 1)
    (hd : joint w M (T * 2) (insert a S) ≤
      (1 + 2 * e) * q w M (T * 2) a * joint w M (T * 2) S) :
    |trialSet w (T * 2) f (insert a S) - trial w (T * 2) f a * trialSet w (T * 2) f S| ≤
      L ^ (S.card + 1) * (4 * Real.sqrt e * (q w M (T * 2) a * joint w M (T * 2) S)) := by
  let g := fun x ↦ ∏ b ∈ S, f (b * x)
  obtain ⟨d, hd', hg⟩ := spectrum_prod f c hf hc hl S
  have hg' : (trialSet w (T * 2) f S : ℂ) = ∑ v, d v * (phi w v ^ (T * 2) : ℝ) :=
    spectrum_mean hw _ g d id hg
  have hp := spectrum_pair hw (T * 2) a f g c d hf hg
  have hi : trialSet w (T * 2) f (insert a S) =
      mean (copies w (T * 2)) (fun u ↦ f (a * total (T * 2) u) * g (total (T * 2) u)) := by
    simp only [trialSet, prod_insert ha, g]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (joint_replica ho hw M T S a ha he he' hd)
    (pow_nonneg hl _))
  rw [hi, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_mul,
    hp, hg', trial, spectrum_single hw _ a f c hf, sum_mul, ← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro h _
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro v _
  have aux (x y z : ℝ) :
      c h * d v * (x : ℂ) - c h * (y : ℂ) * (d v * (z : ℂ)) =
        c h * d v * ((x - y * z : ℝ) : ℂ) := by push_cast; ring
  rw [aux, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (hc h) (hd' v) (norm_nonneg _)
    (mul_nonneg hl (kernel_coeff_nonneg _ _))) (abs_nonneg _)).trans_eq ?_
  rw [pow_succ]
  ring

set_option maxHeartbeats 800000 in
lemma trial_discrepancy (ho : OddGroup (ZMod p)) (hw : Pinned (ZMod p) w)
    (T : ℕ) (f : ZMod p → ℝ) (c : ZMod p → ℂ) (hf : ∀ x, (f x : ℂ) = spectrum c x)
    {M L e : ℝ} (hm : 1 ≤ M) (hc : ∀ h, ‖c h‖ ≤ L * coeff (kernel M) h) (hl : 0 ≤ L)
    (he : 0 ≤ e) (he' : e ≤ 1)
    (A : Finset (ZMod p)) (G : ZMod p → ZMod p → Prop) (r : ℕ)
    (hdec : ∀ a ∈ A, ∀ S ⊆ A, S.card < r → a ∉ S → (∀ b ∈ S, ¬ G a b) →
      joint w M (T * 2) (insert a S) ≤ (1 + 2 * e) * q w M (T * 2) a * joint w M (T * 2) S)
    (I : Finset (ZMod p)) (hi : I ⊆ A) (hs : Separated G I) (hk : I.card ≤ r) :
    |trialSet w (T * 2) f I - ∏ a ∈ I, trial w (T * 2) f a| ≤
      4 * Real.sqrt e * I.card * (L * (1 + 2 * e)) ^ I.card * ∏ a ∈ I, q w M (T * 2) a := by
  induction I using Finset.induction_on with
  | empty =>
    have hz := mass_pos (hw.copies_law (T * 2)).pos
    simp [trialSet, mean, hz.ne']
  | @insert a I ha ih =>
    obtain ⟨haA, hi'⟩ := insert_subset_iff.mp hi
    rw [card_insert_of_notMem ha] at hk
    have hs' : Separated G I := fun b hb z hz ↦
      hs b (mem_insert_of_mem hb) z (mem_insert_of_mem hz)
    have hd := hdec a haA I hi' hk ha fun b hb ↦
      hs a (mem_insert_self ..) b (mem_insert_of_mem hb) (fun heq ↦ ha (heq.symm ▸ hb))
    have hj := independent_joint_bound hw M _ A G r he hdec I hi' hs' (by omega)
    have hq := (q_gt_zero hw hm (T * 2) a).le
    have hprod : 0 ≤ ∏ b ∈ I, q w M (T * 2) b :=
      prod_nonneg fun b _ ↦ (q_gt_zero hw hm _ _).le
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    refine (abs_sub_le _ (trial w (T * 2) f a * trialSet w (T * 2) f I) _).trans ?_
    rw [← mul_sub, abs_mul]
    refine (add_le_add (trial_step ho hw T a I ha f c hf hc hl he he' hd)
      (mul_le_mul (trial_bound hw _ a f c hf hc) (ih hi' hs' (by omega))
        (abs_nonneg _) (mul_nonneg hl hq))).trans ?_
    have hj' := mul_le_mul_of_nonneg_left hj hq
    have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj'
      (show 0 ≤ 4 * Real.sqrt e by positivity)) (pow_nonneg hl (I.card + 1))
    refine (add_le_add hu le_rfl).trans ?_
    rw [Nat.cast_succ, pow_succ, pow_succ]
    simp only [mul_pow]
    have hnn : 0 ≤ 4 * Real.sqrt e * L ^ I.card * L * (1 + 2 * e) ^ I.card *
        (q w M (T * 2) a * ∏ b ∈ I, q w M (T * 2) b) :=
      mul_nonneg (by positivity) (mul_nonneg hq hprod)
    have hfinal := mul_nonneg (mul_nonneg hnn he)
      (show 0 ≤ (I.card : ℝ) + 1 by positivity)
    linarith only [hfinal]

end BumpDiscrepancy

section Clip

lemma mean_close {G : Type*} [AddCommGroup G] [Fintype G] {w : G → ℝ}
    (hw : ∀ x, 0 < w x) {f g : G → ℝ} {E : ℝ} (he : ∀ x, |f x - g x| ≤ E) :
    |mean w f - mean w g| ≤ E := by
  rw [mean, mean, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos (mass_pos hw),
    div_le_iff₀ (mass_pos hw), mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  rw [← mul_sub, abs_mul, abs_of_pos (hw x), mul_comm E]
  exact mul_le_mul_of_nonneg_left (he x) (hw x).le

lemma prod_close {α : Type*} (S : Finset α) {f g : α → ℝ} {E : ℝ}
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) (he : ∀ x, |f x - g x| ≤ E) :
    |(∏ x ∈ S, f x) - ∏ x ∈ S, g x| ≤ S.card * E := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul]
    refine (abs_sub_le _ (f a * ∏ x ∈ S, g x) _).trans ?_
    rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, Finset.abs_prod]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hf a)).trans ih)
      ((mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
        (fun x _ ↦ hg x))).trans (he a))

variable {p : ℕ} [NeZero p] {w : ZMod p → ℝ}

lemma trial_range (hw : Pinned (ZMod p) w) (T : ℕ) {f : ZMod p → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (a : ZMod p) : 0 ≤ trial w T f a ∧ trial w T f a ≤ 1 := by
  have hp := (hw.copies_law T).pos
  exact ⟨div_nonneg (sum_nonneg fun d _ ↦ mul_nonneg (hp d).le (hf _).1) (mass_pos hp).le,
    mean_le_one hp (fun _ ↦ (hf _).2)⟩

set_option maxHeartbeats 900000 in
lemma bump_discrepancy (ho : OddGroup (ZMod p)) (hw : Pinned (ZMod p) w)
    (T : ℕ) (y : ZMod p) {M L e X : ℝ} (hm : 1 ≤ M) (hx : 1 ≤ X)
    (hL : 261 * X * (20 * M) ≤ L * p) (hl : 0 ≤ L) (he : 0 ≤ e) (he' : e ≤ 1)
    (A : Finset (ZMod p)) (G : ZMod p → ZMod p → Prop) (r : ℕ)
    (hdec : ∀ a ∈ A, ∀ S ⊆ A, S.card < r → a ∉ S → (∀ b ∈ S, ¬ G a b) →
      joint w M (T * 2) (insert a S) ≤ (1 + 2 * e) * q w M (T * 2) a * joint w M (T * 2) S)
    (I : Finset (ZMod p)) (hi : I ⊆ A) (hs : Separated G I) (hk : I.card ≤ r) :
    let f := fun x ↦ bump M X (x - y)
    |trialSet w (T * 2) f I - ∏ a ∈ I, trial w (T * 2) f a| ≤
      4 * Real.sqrt e * I.card * (L * (1 + 2 * e)) ^ I.card * (∏ a ∈ I, q w M (T * 2) a) +
      2 * I.card * (20 * M * Real.exp (-((M * X / p) ^ 2))) := by
  intro f
  let g := fun x ↦ smoothArc M X (x - y)
  let E := 20 * M * Real.exp (-((M * X / p) ^ 2))
  have hfg (x) : |f x - g x| ≤ E := bump_error hm (by linarith) _
  have hf (x) : 0 ≤ f x ∧ f x ≤ 1 := bump_range _ _ _
  have hg (x) : 0 ≤ g x ∧ g x ≤ 1 := smoothArc_range _ _ _
  have ht := (hw.copies_law (T * 2)).pos
  have habs {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) : |t| ≤ 1 := (abs_of_nonneg h.1).trans_le h.2
  have h1 : |trialSet w (T * 2) f I - trialSet w (T * 2) g I| ≤ I.card * E :=
    mean_close ht fun _ ↦ prod_close I (fun _ ↦ habs (hf _)) (fun _ ↦ habs (hg _)) (fun _ ↦ hfg _)
  have h2 : |(∏ a ∈ I, trial w (T * 2) f a) - ∏ a ∈ I, trial w (T * 2) g a| ≤ I.card * E :=
    prod_close I (fun a ↦ habs (trial_range hw _ hf a)) (fun a ↦ habs (trial_range hw _ hg a))
      (fun _ ↦ mean_close ht fun _ ↦ hfg _)
  obtain ⟨c, hc, heq⟩ := smooth_spectrum hx hm hL y
  have h3 := trial_discrepancy ho hw T g c heq hm hc hl he he' A G r hdec I hi hs hk
  rw [abs_sub_comm] at h2
  refine (abs_sub_le _ (trialSet w (T * 2) g I) _).trans ?_
  refine (add_le_add h1 ((abs_sub_le _ (∏ a ∈ I, trial w (T * 2) g a) _).trans
    (add_le_add h3 h2))).trans_eq ?_
  unfold E
  ring

end Clip

section WeightedFamilies

open scoped Classical

variable {α : Type*}

def family (A : Finset α) (G : α → α → Prop) (k : ℕ) :=
  (A.powersetCard k).filter (Separated G)

def weight (A : Finset α) (G : α → α → Prop) (u : α → ℝ) (k : ℕ) :=
  ∑ I ∈ family A G k, ∏ a ∈ I, u a

lemma family_mem {A I : Finset α} {G : α → α → Prop} {k : ℕ} :
    I ∈ family A G k ↔ (I ⊆ A ∧ I.card = k) ∧ Separated G I := by
  simp only [family, mem_filter, mem_powersetCard]

lemma weight_zero (A : Finset α) (G : α → α → Prop) (u : α → ℝ) :
    weight A G u 0 = 1 := by
  have hz : family A G 0 = {∅} := by
    ext I
    rw [family_mem, card_eq_zero, mem_singleton]
    exact ⟨fun h ↦ h.1.2, fun h ↦ by subst I; simp [Separated]⟩
  rw [weight, hz, sum_singleton, prod_empty]

lemma weight_nonneg {A : Finset α} (G : α → α → Prop) {u : α → ℝ}
    (hu : ∀ a ∈ A, 0 ≤ u a) (k : ℕ) : 0 ≤ weight A G u k :=
  sum_nonneg fun _ hi ↦ prod_nonneg fun a ha ↦ hu a ((family_mem.mp hi).1.1 ha)

variable [DecidableEq α]

def allowed (G : α → α → Prop) (I : Finset α) (a : α) : Prop :=
  a ∉ I ∧ ∀ b ∈ I, ¬ G a b

set_option maxHeartbeats 900000 in
lemma weight_step (A : Finset α) (G : α → α → Prop) (hs : ∀ a b, G a b → G b a)
    (u : α → ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * weight A G u (k + 1) =
      ∑ I ∈ family A G k, (∑ a ∈ A with allowed G I a, u a) * ∏ b ∈ I, u b := by
  have h (a : α) (ha : a ∈ A) :
      (∑ I ∈ family A G k with allowed G I a, u a * ∏ b ∈ I, u b) =
      ∑ J ∈ family A G (k + 1) with a ∈ J, ∏ b ∈ J, u b := by
    refine sum_bij' (fun I _ ↦ insert a I) (fun J _ ↦ J.erase a) ?_ ?_ ?_ ?_ ?_
    · intro I hi
      obtain ⟨hi, hn, hg⟩ := mem_filter.mp hi
      obtain ⟨⟨hI, hc⟩, hsep⟩ := family_mem.mp hi
      refine mem_filter.mpr ⟨family_mem.mpr ⟨⟨insert_subset ha hI, by
        rw [card_insert_of_notMem hn, hc]⟩, ?_⟩, mem_insert_self ..⟩
      intro b hb c hC hne
      rcases mem_insert.mp hb with rfl | hb' <;> rcases mem_insert.mp hC with rfl | hC'
      · exact (hne rfl).elim
      · exact hg c hC'
      · exact fun he ↦ hg b hb' (hs _ _ he)
      · exact hsep b hb' c hC' hne
    · intro J hj
      obtain ⟨hj, haJ⟩ := mem_filter.mp hj
      obtain ⟨⟨hJ, hc⟩, hsep⟩ := family_mem.mp hj
      refine mem_filter.mpr ⟨family_mem.mpr ⟨⟨(erase_subset ..).trans hJ, by
        rw [card_erase_of_mem haJ, hc, Nat.add_sub_cancel]⟩, ?_⟩, notMem_erase _ _, ?_⟩
      · exact fun b hb c hC ↦ hsep b (mem_of_mem_erase hb) c (mem_of_mem_erase hC)
      · exact fun b hb ↦ hsep a haJ b (mem_of_mem_erase hb) (mem_erase.mp hb).1.symm
    · exact fun I hi ↦ erase_insert (mem_filter.mp hi).2.1
    · exact fun J hj ↦ insert_erase (mem_filter.mp hj).2
    · exact fun I hi ↦ (prod_insert (mem_filter.mp hi).2.1).symm
  symm
  calc
    _ = ∑ a ∈ A, ∑ I ∈ family A G k with allowed G I a, u a * ∏ b ∈ I, u b := by
      simp only [sum_mul, sum_filter, ite_mul, zero_mul]
      rw [sum_comm]
    _ = ∑ a ∈ A, ∑ J ∈ family A G (k + 1) with a ∈ J, ∏ b ∈ J, u b :=
      sum_congr rfl h
    _ = _ := by
      simp only [sum_filter]
      rw [sum_comm, weight, mul_sum]
      apply sum_congr rfl
      intro J hj
      obtain ⟨⟨hJ, hc⟩, _⟩ := family_mem.mp hj
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hJ, sum_const,
        nsmul_eq_mul, hc, Nat.cast_add, Nat.cast_one]

set_option maxHeartbeats 900000 in
lemma allowed_loss {A I : Finset α} (G : α → α → Prop) {u : α → ℝ}
    (hu : ∀ a ∈ A, 0 ≤ u a) {B : ℝ}
    (hb : ∀ b ∈ A, (∑ a ∈ A with a = b ∨ G a b, u a) ≤ B) (hi : I ⊆ A) :
    (∑ a ∈ A, u a) - (∑ a ∈ A with allowed G I a, u a) ≤ I.card * B := by
  have he := sum_filter_add_sum_filter_not A (allowed G I) u
  rw [← he, add_sub_cancel_left]
  calc
    _ ≤ ∑ b ∈ I, ∑ a ∈ A with a = b ∨ G a b, u a := by
      simp only [sum_filter]
      rw [sum_comm (s := I)]
      apply sum_le_sum
      intro a ha
      have hn (b : α) (_ : b ∈ I) : 0 ≤ if a = b ∨ G a b then u a else 0 := by
        split <;> first | exact hu _ ha | exact le_rfl
      split
      · rename_i h
        have hex : ∃ b ∈ I, a = b ∨ G a b := by
          by_contra! bad
          exact h ⟨fun h' ↦ (bad a h').1 rfl, fun b hb ↦ (bad b hb).2⟩
        obtain ⟨b, hb, hab⟩ := hex
        simpa only [if_pos hab] using single_le_sum hn hb
      · exact sum_nonneg hn
    _ ≤ I.card * B := by
      simpa only [sum_const, nsmul_eq_mul] using
        sum_le_sum (s := I) (fun b hb' ↦ hb b (hi hb'))

set_option maxHeartbeats 600000 in
lemma weight_bounds {A : Finset α} (G : α → α → Prop) (hs : ∀ a b, G a b → G b a)
    {u : α → ℝ} (hu : ∀ a ∈ A, 0 ≤ u a) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ b ∈ A, (∑ a ∈ A with a = b ∨ G a b, u a) ≤ B) (k : ℕ) :
    let x := ∑ a ∈ A, u a
    weight A G u k ≤ x ^ k / k.factorial ∧
      x ^ k / k.factorial - weight A G u k ≤ (k : ℝ) ^ 2 * B * (1 + x) ^ k := by
  intro x
  have hx : 0 ≤ x := sum_nonneg hu
  induction k with
  | zero => simp [weight_zero]
  | succ k ih =>
    have hw := weight_nonneg G hu k
    have hstep : x * weight A G u k - ((k : ℝ) + 1) * weight A G u (k + 1) ≤
        k * B * weight A G u k := by
      rw [weight_step A G hs, weight, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_le_sum
      intro I hi
      obtain ⟨⟨hI, hc⟩, _⟩ := family_mem.mp hi
      rw [← sub_mul]
      have h := allowed_loss G hu hb hI
      rw [hc] at h
      exact mul_le_mul_of_nonneg_right h (prod_nonneg fun a ha ↦ hu a (hI ha))
    have he : ((k : ℝ) + 1) * (x ^ (k + 1) / (k + 1).factorial) =
        x * (x ^ k / k.factorial) := by
      rw [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp
    constructor
    · apply le_of_mul_le_mul_left _ (by positivity : 0 < (k : ℝ) + 1)
      rw [he, weight_step A G hs]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih.1 hx)
      rw [weight, mul_sum]
      exact sum_le_sum fun I hi ↦ mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a ha _ ↦ hu a ha))
        (prod_nonneg fun a ha ↦ hu a ((family_mem.mp hi).1.1 ha))
    · have hp : weight A G u k ≤ (1 + x) ^ k := by
        have hc : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
        exact ih.1.trans ((div_le_self (by positivity) hc).trans
          (pow_le_pow_left₀ hx (by linarith) _))
      rw [Nat.cast_succ, pow_succ (1 + x)]
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (k : ℝ) + 1)
      rw [mul_sub, he]
      have hd := mul_le_mul_of_nonneg_left ih.2 hx
      have hu' := mul_le_mul_of_nonneg_left hp (show 0 ≤ (k : ℝ) * B by positivity)
      have hbig : 0 ≤ ((k : ℝ) ^ 3 * (1 + x) + (k : ℝ) ^ 2 * (3 + 2 * x) +
          k * (2 + 3 * x) + (1 + x)) * B * (1 + x) ^ k := by positivity
      linarith only [hd, hu', hstep, hbig]

lemma weight_le_pow {A : Finset α} (G : α → α → Prop) (hs : ∀ a b, G a b → G b a)
    {u : α → ℝ} (hu : ∀ a ∈ A, 0 ≤ u a) (k : ℕ) :
    weight A G u k ≤ (∑ a ∈ A, u a) ^ k := by
  have hx := sum_nonneg hu
  have hh := weight_bounds G hs hu hx (fun _ _ ↦
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a ha _ ↦ hu a ha)) k
  have hc : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  exact hh.1.trans (div_le_self (pow_nonneg hx _) hc)

set_option maxHeartbeats 900000 in
lemma sum_discrepancies {A : Finset α} (G : α → α → Prop) (hs : ∀ a b, G a b → G b a)
    {u q : α → ℝ} (hu : ∀ a ∈ A, 0 ≤ u a) (hq : ∀ a ∈ A, 0 ≤ q a)
    {B C E : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hb : ∀ b ∈ A, (∑ a ∈ A with a = b ∨ G a b, u a) ≤ B)
    (k : ℕ) (P : Finset α → ℝ)
    (hd : ∀ I ∈ family A G k, |P I - ∏ a ∈ I, u a| ≤ C * (∏ a ∈ I, q a) + E) :
    let x := ∑ a ∈ A, u a
    |(∑ I ∈ family A G k, P I) - x ^ k / k.factorial| ≤
      C * (∑ a ∈ A, q a) ^ k + (A.card : ℝ) ^ k * E + (k : ℝ) ^ 2 * B * (1 + x) ^ k := by
  intro x
  refine (abs_sub_le _ (weight A G u k) _).trans (add_le_add ?_ ?_)
  · rw [weight, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hd).trans ?_)
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hc : (family A G k).card ≤ A.card ^ k :=
      (indep_le G A k).trans (Nat.choose_le_pow _ _)
    exact add_le_add (mul_le_mul_of_nonneg_left (weight_le_pow G hs hq k) hC)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hE)
  · have hh := weight_bounds G hs hu hB hb k
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hh.1)]
    exact hh.2

end WeightedFamilies

section ThinningSpace

open scoped Classical

variable {p : ℕ} [NeZero p] {w : ZMod p → ℝ}

def outcomes (A : Finset (ZMod p)) (T : ℕ) :=
  (univ : Finset (Fin T → ZMod p)) ×ˢ A.powerset

def law (A : Finset (ZMod p)) (w : ZMod p → ℝ) (T : ℕ) (f : ZMod p → ℝ)
    (i : (Fin T → ZMod p) × Finset (ZMod p)) :=
  copies w T i.1 / (∑ d, copies w T d) * coin A (fun a ↦ f (a * total T i.1)) i.2

lemma law_nonneg (hw : Pinned (ZMod p) w) (A : Finset (ZMod p)) (T : ℕ)
    {f : ZMod p → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (i) (hi : i ∈ outcomes A T) : 0 ≤ law A w T f i := by
  have ht := (hw.copies_law T).pos
  exact mul_nonneg (div_nonneg (ht _).le (mass_pos ht).le)
    (coin_nonneg (fun _ _ ↦ hf _) (mem_powerset.mp (mem_product.mp hi).2))

lemma law_mass (hw : Pinned (ZMod p) w) (A : Finset (ZMod p)) (T : ℕ) (f : ZMod p → ℝ) :
    ∑ i ∈ outcomes A T, law A w T f i = 1 := by
  rw [outcomes, sum_product]
  simp only [law, ← mul_sum, coin_mass, mul_one, ← sum_div]
  exact div_self (mass_pos (hw.copies_law T).pos).ne'

lemma law_moment (w : ZMod p → ℝ) (A : Finset (ZMod p)) (T : ℕ) (f : ZMod p → ℝ)
    (G : ZMod p → ZMod p → Prop) (k : ℕ) :
    (∑ i ∈ outcomes A T, law A w T f i * indepCount G i.2 k) =
      ∑ I ∈ family A G k, trialSet w T f I := by
  rw [outcomes, sum_product]
  simp only [law, mul_assoc, ← mul_sum, thin_moment, trialSet, mean, family]
  simp only [mul_sum, sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  exact sum_congr rfl fun d _ ↦ by ring

end ThinningSpace


section MomentAssembly

open scoped Classical

variable {ι α : Type*} [DecidableEq α]

def momentCap (k : ℕ) (D R : ℝ) :=
  (1 + D) ^ (k * 2) * ((2 * ((k * 2 : ℕ) : ℝ)) ^ (k * 2) +
    2 ^ (k * 2) * (k * 2).factorial * R)

set_option maxHeartbeats 900000 in
lemma restricted_moment {s t : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hm : ∑ i ∈ s, w i = 1) (ht : t ⊆ s)
    (S : ι → Finset α) (G : α → α → Prop) (hs : ∀ a b, G a b → G b a)
    (k : ℕ) {D R : ℝ} (hD : 0 ≤ D)
    (hd : ∀ i ∈ t, ∀ a ∈ S i, (((S i).filter fun b ↦ b ≠ a ∧ G b a).card : ℝ) ≤ D)
    (hr : ∑ i ∈ s, w i * indepCount G (S i) (k * 2) ≤ R) :
    ∑ i ∈ t, w i * ((S i).card.choose k : ℝ) ^ 2 ≤ momentCap k D R := by
  let F := fun i ↦ momentCap k D (indepCount G (S i) (k * 2))
  calc
    _ ≤ ∑ i ∈ t, w i * F i := sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (greedy_moment G hs (S i) hD (hd i hi) k) (hw i (ht hi))
    _ ≤ ∑ i ∈ s, w i * F i := sum_le_sum_of_subset_of_nonneg ht fun i hi _ ↦
      mul_nonneg (hw i hi) (by unfold F momentCap; positivity)
    _ ≤ _ := by
      let a := (1 + D) ^ (k * 2)
      let b := (2 * ((k * 2 : ℕ) : ℝ)) ^ (k * 2)
      let c := (2 : ℝ) ^ (k * 2) * (k * 2).factorial
      have he (i : ι) : w i * F i =
          a * (b * w i + c * (w i * indepCount G (S i) (k * 2))) := by
        unfold F momentCap a b c
        ring
      simp_rw [he]
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, hm, mul_one]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hr (by unfold c; positivity))) (by unfold a; positivity)

set_option maxHeartbeats 600000 in
lemma void_from_independent (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hm : ∑ i ∈ s, w i = 1)
    (S : ι → Finset α) (G : α → α → Prop) (hs : ∀ a b, G a b → G b a)
    (weak strong : Finset ι) (hwk : weak ⊆ s) (hst : strong ⊆ s)
    (hgood : ∀ i ∈ s, i ∉ weak → i ∉ strong → Separated G (S i))
    {P Q D d x : ℝ} (hp : ∑ i ∈ weak, w i ≤ P) (hq : ∑ i ∈ strong, w i ≤ Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (hweak : ∀ i ∈ weak, ∀ a ∈ S i, (((S i).filter fun b ↦ b ≠ a ∧ G b a).card : ℝ) ≤ D)
    (hstrong : ∀ i ∈ strong, ∀ a ∈ S i, (((S i).filter fun b ↦ b ≠ a ∧ G b a).card : ℝ) ≤ d)
    (hx : 0 ≤ x) (hx' : x ≤ 1200) (E : ℕ → ℝ)
    (hind : ∀ k ≤ Schedule.r,
      |(∑ i ∈ s, w i * indepCount G (S i) k) - x ^ k / k.factorial| ≤ E k)
    (K' : ℕ) (hK : K' = Schedule.K)
    (hbudget : (∑ k ∈ range (K' + 1), (E k +
      (Real.sqrt (P * momentCap k D (1200 ^ (k * 2) + E (k * 2))) +
       Real.sqrt (Q * momentCap k d (1200 ^ (k * 2) + E (k * 2)))))) < Real.exp (-1200) / 4) :
    Real.exp (-1200) / 2 < ∑ i ∈ s, if (S i).card = 0 then w i else 0 := by
  have ho := Schedule.odd_K
  have hl := poisson_lower hx hx'
  unfold Schedule.r at hind
  rw [← hK] at hind ho hl
  apply void_probability s w (fun i ↦ (S i).card) hw hx K' ho hl
  refine lt_of_le_of_lt ?_ hbudget
  apply sum_le_sum
  intro k hk
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  have hkr : k * 2 ≤ 2 * K' := by omega
  have hkr' : k ≤ 2 * K' := by omega
  have hr : (∑ i ∈ s, w i * indepCount G (S i) (k * 2)) ≤ 1200 ^ (k * 2) + E (k * 2) := by
    have hc : (1 : ℝ) ≤ (k * 2).factorial := by exact_mod_cast Nat.factorial_pos _
    have h := (div_le_self (pow_nonneg hx (k * 2)) hc).trans (pow_le_pow_left₀ hx hx' _)
    linarith [(abs_le.mp (hind _ hkr)).2]
  have hw' := restricted_moment hw hm hwk S G hs k hD hweak hr
  have hs' := restricted_moment hw hm hst S G hs k hd hstrong hr
  have he := edge_transfer s w hw S G k weak strong hwk hst hgood hp hq hw' hs'
  have hle : (∑ i ∈ s, w i * indepCount G (S i) k) ≤ ∑ i ∈ s, w i * (S i).card.choose k :=
    sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (indep_le _ _ _)) (hw i hi)
  rw [add_comm (E k)]
  refine (abs_sub_le _ (∑ i ∈ s, w i * indepCount G (S i) k) _).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  exact add_le_add he (hind _ hkr')

end MomentAssembly

section BumpMoments

open scoped Classical

variable {p : ℕ} [NeZero p] {w : ZMod p → ℝ}

def tupleError (e L R N Q B : ℝ) (k : ℕ) :=
  4 * Real.sqrt e * k * (L * (1 + 2 * e)) ^ k * Q ^ k +
    N ^ k * (2 * k * R) + (k : ℝ) ^ 2 * B * 1201 ^ k

lemma bump_trial_bound (hw : Pinned (ZMod p) w) (T : ℕ) (a y : ZMod p)
    {M L X : ℝ} (hm : 1 ≤ M) (hx : 1 ≤ X) (hL : 261 * X * (20 * M) ≤ L * p) :
    trial w T (fun x ↦ bump M X (x - y)) a ≤
      L * q w M T a + 20 * M * Real.exp (-((M * X / p) ^ 2)) := by
  obtain ⟨c, hc, heq⟩ := smooth_spectrum hx hm hL y
  have hh := trial_bound hw T a (fun x ↦ smoothArc M X (x - y)) c heq hc
  have he : |trial w T (fun x ↦ bump M X (x - y)) a -
      trial w T (fun x ↦ smoothArc M X (x - y)) a| ≤ 20 * M * Real.exp (-((M * X / p) ^ 2)) :=
    mean_close (hw.copies_law T).pos fun _ ↦ bump_error hm (by linarith) _
  linarith [(abs_le.mp hh).2, (abs_le.mp he).2]

set_option maxHeartbeats 600000 in
lemma bump_moments (ho : OddGroup (ZMod p)) (hw : Pinned (ZMod p) w)
    (T : ℕ) (y : ZMod p) {M L e X : ℝ} (hm : 1 ≤ M) (hx : 1 ≤ X)
    (hL : 261 * X * (20 * M) ≤ L * p) (hl : 0 ≤ L) (he : 0 ≤ e) (he' : e ≤ 1)
    (A : Finset (ZMod p)) (G : ZMod p → ZMod p → Prop) (hs : ∀ a b, G a b → G b a)
    (hdec : ∀ a ∈ A, ∀ S ⊆ A, S.card < Schedule.r → a ∉ S → (∀ b ∈ S, ¬ G a b) →
      joint w M (T * 2) (insert a S) ≤ (1 + 2 * e) * q w M (T * 2) a * joint w M (T * 2) S)
    {Q N B : ℝ} (hQ : ∑ a ∈ A, q w M (T * 2) a ≤ Q) (hN : (A.card : ℝ) ≤ N)
    (hB : 0 ≤ B)
    (hb : ∀ b ∈ A, (∑ a ∈ A with a = b ∨ G a b, trial w (T * 2) (fun x ↦ bump M X (x - y)) a) ≤ B)
    (hmu : (∑ a ∈ A, trial w (T * 2) (fun x ↦ bump M X (x - y)) a) ≤ 1200)
    (k : ℕ) (hk : k ≤ Schedule.r) :
    let f := fun x ↦ bump M X (x - y)
    let mu := ∑ a ∈ A, trial w (T * 2) f a
    |(∑ i ∈ outcomes A (T * 2), law A w (T * 2) f i * indepCount G i.2 k) -
      mu ^ k / k.factorial| ≤ tupleError e L (20 * M * Real.exp (-((M * X / p) ^ 2))) N Q B k := by
  intro f x
  have hu (a) (_ : a ∈ A) : 0 ≤ trial w (T * 2) f a :=
    (trial_range hw _ (fun _ ↦ bump_range _ _ _) a).1
  have hq (a) (_ : a ∈ A) : 0 ≤ q w M (T * 2) a := (q_gt_zero hw hm _ _).le
  have hC : 0 ≤ 4 * Real.sqrt e * k * (L * (1 + 2 * e)) ^ k := by positivity
  have hE : 0 ≤ 2 * k * (20 * M * Real.exp (-((M * X / p) ^ 2))) := by positivity
  rw [law_moment]
  refine (sum_discrepancies G hs hu hq hB hC hE hb k (trialSet w (T * 2) f) ?_).trans ?_
  · intro I hi
    obtain ⟨⟨hI, hc⟩, hsep⟩ := family_mem.mp hi
    have h := bump_discrepancy ho hw T y hm hx hL hl he he' A G Schedule.r hdec I hI hsep
      (hc.trans_le hk)
    simpa only [hc, f] using h
  · have hx0 : 0 ≤ x := sum_nonneg hu
    have h1 : 1 + x ≤ 1201 := by change x ≤ 1200 at hmu; linarith
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg hq) hQ _) hC)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hN _) hE))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 _) (by positivity))

end BumpMoments

section Concentration

variable {p : ℕ} [NeZero p] {ι : Type*}

def charge (s : Finset ι) (b : ι → ZMod p) (m : ι → ℝ) (x : ZMod p) :=
  ∑ i ∈ s, m i ^ 2 * (1 - C (freq (b i)) x)

lemma charge_nonneg (s : Finset ι) (b : ι → ZMod p) (m : ι → ℝ) (x : ZMod p) :
    0 ≤ charge s b m x :=
  sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (C_le_one _ _))

lemma density_exp (s : Finset ι) (b : ι → ZMod p) (m : ι → ℝ) (x : ZMod p) :
    density s b m x = Real.exp (-charge s b m x) := by
  rw [charge, ← sum_neg_distrib, Real.exp_sum, density]
  exact prod_congr rfl fun i _ ↦ by rw [pin]; congr 1; ring

lemma charge_mean (s : Finset ι) (b : ι → ZMod p) (m : ι → ℝ) {R : ℝ}
    (hpart : p * Real.exp (-R) ≤ ∑ x, density s b m x) :
    mean (density s b m) (charge s b m) ≤ R := by
  let w := density s b m
  have h (x : ZMod p) : w x * charge s b m x ≤ Real.exp (-R) + (R - 1) * w x := by
    have he : Real.exp (charge s b m x - R) * w x = Real.exp (-R) := by
      rw [show w x = _ from density_exp s b m x, ← Real.exp_add]
      congr 1
      ring
    have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (charge s b m x - R))
      ((pinned_density s b m).pos x).le
    change _ * w x ≤ _ * w x at hl
    linarith
  have hh := sum_le_sum (s := univ) fun x _ ↦ h x
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_sum] at hh
  rw [mean, div_le_iff₀ (mass_pos (pinned_density s b m).pos)]
  change p * Real.exp (-R) ≤ ∑ x, w x at hpart
  change (∑ x, w x * charge s b m x) ≤ R * ∑ x, w x
  linarith

lemma charge_formula {w : ZMod p → ℝ} (hw : Pinned (ZMod p) w)
    (s : Finset ι) (b : ι → ZMod p) (m : ι → ℝ) :
    mean w (charge s b m) = ∑ i ∈ s, m i ^ 2 * (1 - phi w (b i)) := by
  have hn := (mass_pos hw.pos).ne'
  unfold charge phi mean
  simp only [one_sub_div hn, ← mul_div_assoc, ← sum_div, ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun x _ ↦ by ring

set_option maxHeartbeats 900000 in
lemma charge_copies {w : ZMod p → ℝ} (hw : Pinned (ZMod p) w)
    (s : Finset ι) (b : ι → ZMod p) (m : ι → ℝ) (T : ℕ) :
    mean (copies w T) (fun d ↦ charge s b m (total T d)) ≤ T * mean w (charge s b m) := by
  let W := copies w T
  have ht (a : ZMod p) : phi w a ^ T =
      (∑ d, W d * C (freq a) (total T d)) / ∑ d, W d :=
    (copies_transform hw.even (freq a) T).symm
  have hn : (∑ d, W d) ≠ 0 := (mass_pos (hw.copies_law T).pos).ne'
  rw [charge_formula hw, mul_sum]
  calc
    _ = ∑ i ∈ s, m i ^ 2 * (1 - phi w (b i) ^ T) := by
      change (∑ d, W d * charge s b m (total T d)) / (∑ d, W d) = _
      simp only [charge, ht, one_sub_div hn, ← mul_div_assoc, ← sum_div, ← sum_sub_distrib, mul_sum]
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      exact sum_congr rfl fun x _ ↦ by ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have h := one_add_mul_le_pow (show -2 ≤ phi w (b i) - 1 by
        linarith [(phi_mem hw (b i)).1]) T
      rw [show 1 + (phi w (b i) - 1) = phi w (b i) by ring] at h
      rw [mul_left_comm (T : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

set_option maxHeartbeats 900000 in
lemma zero_atom {w : ZMod p → ℝ} (hw : Pinned (ZMod p) w) {T : ℕ} (hT : 1 ≤ T) :
    mean (copies w T) (fun d ↦ if total T d = 0 then 1 else 0) ≤ 1 / ∑ x, w x := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have he : p * mean (copies w T) (fun d ↦ if total T d = 0 then 1 else 0) =
      ∑ h, phi w h ^ T := by
    unfold phi
    simp_rw [← copies_transform hw.even _ T]
    unfold mean
    rw [← sum_div, sum_comm, ← mul_div_assoc, mul_sum]
    congr 1
    apply sum_congr rfl
    intro d _
    change _ = ∑ h, copies w T d * C (freq h) (total T d)
    rw [← mul_sum, ortho]
    by_cases hh : total T d = 0 <;> simp [hh, mul_comm]
  have hu : ∑ h, phi w h ≤ (p : ℝ) * (1 / ∑ x, w x) := by
    unfold phi mean
    rw [← sum_div, sum_comm, ← mul_div_assoc]
    simp only [← mul_sum, ortho, mul_ite, mul_zero, Fintype.sum_ite_eq']
    exact div_le_div_of_nonneg_right (by nlinarith [hw.le_one 0]) (mass_pos hw.pos).le
  apply le_of_mul_le_mul_left _ hp
  rw [he]
  exact (sum_le_sum fun h _ ↦ (pow_le_pow_of_le_one (phi_mem hw h).1
    (phi_mem hw h).2 hT).trans_eq (pow_one _)).trans hu

lemma lengthZ_nat (k : ℕ) (x : ZMod p) : lengthZ ((k : ZMod p) * x) ≤ k * lengthZ x := by
  induction k with
  | zero => simp [lengthZ]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Nat.cast_succ, add_mul, one_mul]
    exact (lengthZ_add _ _).trans (add_le_add ih le_rfl)

lemma lengthZ_int (k : ℤ) (x : ZMod p) : lengthZ ((k : ZMod p) * x) ≤ |(k : ℝ)| * lengthZ x := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using lengthZ_nat n x
  · simpa [neg_mul, lengthZ_neg] using lengthZ_nat n x

lemma lengthZ_sum (s : Finset ι) (u : ι → ZMod p) :
    lengthZ (∑ i ∈ s, u i) ≤ ∑ i ∈ s, lengthZ (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lengthZ]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (lengthZ_add _ _).trans (add_le_add le_rfl ih)

set_option maxHeartbeats 900000 in
lemma Cert.displacement {s : Finset ι} {b : ι → ZMod p} {m : ι → ℝ} {R U : ℝ}
    {z d : ZMod p} (hc : Cert s b m R z) (hm : ∀ i ∈ s, 0 ≤ m i)
    (hR : 0 ≤ R) (hU : 0 ≤ U) (hd : charge s b m d ≤ U ^ 2) :
    lengthZ (z * d) ≤ s.card * (R * (U * p)) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast NeZero.pos p
  obtain ⟨c, hbound, rfl⟩ := hc
  rw [sum_mul]
  refine (lengthZ_sum _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const (s := s)]
  apply sum_le_sum
  intro i hi
  have hh : m i ^ 2 * (1 - C (freq (b i)) d) ≤ U ^ 2 :=
    (single_le_sum (f := fun j ↦ m j ^ 2 * (1 - C (freq (b j)) d))
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (C_le_one _ _))) hi).trans hd
  have hch : m i * ‖ZMod.stdAddChar (b i * d) - 1‖ ≤ 2 * U := by
    have he : C (freq (b i)) d = C ZMod.stdAddChar (b i * d) := rfl
    rw [he] at hh
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, chord_sq]
    linarith [sq_nonneg U]
  have h := (mul_le_mul_of_nonneg_left (chord_grid (b i * d)).1 (hm i hi)).trans hch
  rw [← mul_div_assoc, div_le_iff₀ hp] at h
  rw [mul_assoc]
  refine (lengthZ_int _ _).trans ((mul_le_mul_of_nonneg_right (hbound i hi)
    (lengthZ_nonneg _)).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hU hp.le]) hR

end Concentration

section Escape

open scoped Classical

variable {p : ℕ} [NeZero p]

def clear (H X : ℝ) (y : ZMod p) : Prop :=
  ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ H → 101 * H * X < lengthZ ((k : ZMod p) * y)

set_option maxHeartbeats 900000 in
lemma Tracks.avoids {A V : Finset (ZMod p)} {C : ZMod p → Prop}
    {i : ℕ} {H X D : ℝ} {d y : ZMod p}
    (ht : Tracks A V C H i) (hx : 0 ≤ X) (hX : (p : ℝ) ≤ X * A.card)
    (hn : 0 < A.card) (hd : 0 ≤ D) (hD : D ≤ X) (hi : i * D ≤ 40 * X)
    (hc : ∀ z, C z → lengthZ (z * d) ≤ D)
    (hy : clear H X y) (hv : ∀ a ∈ V, 100 * X < lengthZ (a * d - y)) : Avoids A d y := by
  intro a ha z hz he
  have hnear : lengthZ (a * d - y) ≤ 60 * X := by
    rw [mul_comm a d, he, add_sub_cancel_left]
    have h : |(((z : ZMod p).valMinAbs : ℤ) : ℝ)| ≤ |(z : ℝ)| := by
      exact_mod_cast min_lift (p := p) z
    refine h.trans ?_
    apply le_of_mul_le_mul_right _ (show 0 < (A.card : ℝ) by exact_mod_cast hn)
    linarith
  obtain ⟨v, hpath, hstay⟩ := ht a ha
  have hpath' := hpath.bound (fun z ↦ lengthZ (z * d)) (by simp [lengthZ])
    (fun x y ↦ by rw [add_mul]; exact lengthZ_add _ _) hd hc
  have hv' : lengthZ (v * d - y) ≤ 100 * X := by
    have h := lengthZ_sub (a * d - y) ((a - v) * d)
    rw [sub_mul, sub_sub_sub_cancel_left] at h
    rw [sub_mul] at hpath'
    linarith
  rcases hstay with h | ⟨k, hk, hH, hcert⟩
  · exact (hv v h).not_ge hv'
  have h1 : 1 ≤ H := (show (1 : ℝ) ≤ k by exact_mod_cast hk).trans hH
  have h := lengthZ_sub ((k : ZMod p) * v * d) ((k : ZMod p) * (v * d - y))
  rw [mul_assoc, mul_sub, sub_sub_cancel] at h
  have hs := (lengthZ_nat k (v * d - y)).trans (mul_le_mul hH hv' (lengthZ_nonneg _) (by linarith))
  rw [mul_sub] at hs
  have hc' := hc _ hcert
  rw [mul_assoc] at hc'
  linarith [hy k hk hH, mul_le_mul_of_nonneg_right h1 hx]

set_option maxHeartbeats 900000 in
lemma clear_count [Fact p.Prime] {H X : ℝ} (hH : 1 ≤ H) (hp : H < p) (hx : 0 ≤ X) :
    ((univ.filter fun y : ZMod p ↦ ¬ clear H X y).card : ℝ) ≤ H * (202 * H * X + 1) := by
  let F := fun k : ℕ ↦ (univ : Finset (ZMod p)).filter fun y ↦
    lengthZ ((k : ZMod p) * y) ≤ 101 * H * X
  let s := Icc 1 ⌊H⌋₊
  have hsub : (univ.filter fun y : ZMod p ↦ ¬ clear H X y) ⊆ s.biUnion F := by
    intro y hy
    have hn := (mem_filter.mp hy).2
    unfold clear at hn
    push Not at hn
    obtain ⟨k, hk, h, h'⟩ := hn
    exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk, Nat.le_floor h⟩, mem_filter.mpr ⟨mem_univ _, h'⟩⟩
  have hsize (k : ℕ) (hk : k ∈ s) : ((F k).card : ℝ) ≤ 202 * H * X + 1 := by
    obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
    have hk' : (k : ℝ) < p := ((Nat.cast_le.mpr hk2).trans
      (Nat.floor_le (by linarith : 0 ≤ H))).trans_lt hp
    have hk'' : k < p := by exact_mod_cast hk'
    have hne : (k : ZMod p) ≠ 0 := by
      intro h
      have he := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hk'', ZMod.val_zero] at he
      omega
    have hle : (F k).card ≤ (arc p (101 * H * X)).card :=
      card_le_card_of_injOn (fun y ↦ (k : ZMod p) * y)
        (fun y hy ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩)
        (mul_right_injective₀ hne).injOn
    have hh := (Nat.cast_le.mpr hle).trans (arc_card (p := p)
      (show 0 ≤ 101 * H * X by positivity))
    linarith
  have hle := (card_le_card hsub).trans card_biUnion_le
  have hl : (((univ.filter fun y : ZMod p ↦ ¬ clear H X y).card : ℕ) : ℝ) ≤
      ∑ k ∈ s, ((F k).card : ℝ) := by exact_mod_cast hle
  refine (hl.trans (sum_le_sum hsize)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hs : s.card = ⌊H⌋₊ := by simp [s]
  rw [hs]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (by positivity)

lemma law_lift (A : Finset (ZMod p)) (w : ZMod p → ℝ) (T : ℕ) (f g : ZMod p → ℝ) :
    (∑ i ∈ outcomes A T, law A w T f i * g (total T i.1)) =
      mean (copies w T) (fun d ↦ g (total T d)) := by
  rw [outcomes, sum_product, mean, sum_div]
  apply sum_congr rfl
  intro d _
  simp only [law, ← sum_mul, ← mul_sum, coin_mass, mul_one]
  rw [div_mul_eq_mul_div]

set_option maxHeartbeats 900000 in
lemma escape_of_void (A V : Finset (ZMod p)) (w : ZMod p → ℝ) (hw : Pinned (ZMod p) w)
    (T : ℕ) (M X : ℝ) (y : ZMod p) (loss : ZMod p → ℝ) (hl : ∀ d, 0 ≤ loss d)
    (hbad : ∀ d, loss d < 1 → (∀ a ∈ V, 100 * X < lengthZ (a * d - y)) → d ≠ 0 ∧ Avoids A d y)
    (hvoid : mean (copies w T) (fun d ↦ loss (total T d)) <
      ∑ i ∈ outcomes V T, if i.2.card = 0 then law V w T (fun x ↦ bump M X (x - y)) i else 0) :
    ∃ d, d ≠ 0 ∧ Avoids A d y := by
  let f := fun x ↦ bump M X (x - y)
  by_contra! h
  rw [← law_lift V w T f loss] at hvoid
  apply hvoid.not_ge
  apply sum_le_sum
  intro i hi
  have hp := law_nonneg hw V T (f := f) (fun _ ↦ bump_range _ _ _) i hi
  split
  · rename_i hzero
    by_cases hpos : 1 ≤ loss (total T i.1)
    · exact le_mul_of_one_le_right hp hpos
    have hn : ¬ ∀ a ∈ V, 100 * X < lengthZ (a * total T i.1 - y) := by
      intro hv
      exact (h _ (hbad _ (lt_of_not_ge hpos) hv).1) (hbad _ (lt_of_not_ge hpos) hv).2
    push Not at hn
    obtain ⟨a, ha, hnear⟩ := hn
    have hf : f (a * total T i.1) = 1 := if_pos hnear
    have he : law V w T f i = 0 := by
      unfold law coin
      rw [card_eq_zero.mp hzero, sdiff_empty, prod_eq_zero (f := fun b ↦ 1 - f (b * total T i.1)) ha (sub_eq_zero.mpr hf.symm),
        mul_zero, mul_zero]
    change law V w T f i ≤ law V w T f i * _
    rw [he, zero_mul]
  · exact mul_nonneg hp (hl _)

end Escape

section GridAverages

open scoped Classical

variable {p : ℕ} [NeZero p] {w : ZMod p → ℝ}

lemma sum_trials (hw : Pinned (ZMod p) w) (T : ℕ) (a : ZMod p) (f : ZMod p → ℝ) :
    ∑ y : ZMod p, trial w T (fun x ↦ f (x - y)) a = ∑ x, f x := by
  have he (x : ZMod p) : ∑ y, f (x - y) = ∑ y, f y :=
    Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ ↦ rfl
  unfold trial mean
  rw [← sum_div, sum_comm]
  simp_rw [← mul_sum, he]
  rw [← sum_mul, mul_comm, mul_div_cancel_right₀ _ (mass_pos (hw.copies_law T).pos).ne']

lemma active_average (A : Finset (ZMod p)) (B : ZMod p → Finset (ZMod p))
    (q : ZMod p → ℝ) {U : ℝ} (hu : 0 ≤ U)
    (hn : ∀ a ∈ A, (B a).Nonempty) (hcard : ∀ a ∈ A, q a ≤ U * (B a).card) :
    (∑ y : ZMod p, ∑ a ∈ A with y ∈ active (B a), q a) ≤ A.card * (U * (4 * p)) := by
  simp only [sum_filter]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const (s := A)]
  apply sum_le_sum
  intro a ha
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (hcard a ha) (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (active_card _ (hn a ha)) hu

set_option maxHeartbeats 900000 in
lemma inactive_average (hw : Pinned (ZMod p) w) (T : ℕ) (a : ZMod p)
    (B : Finset (ZMod p)) (hn : B.Nonempty)
    {e X : ℝ} (hx : 1 ≤ X)
    (hs : ∀ h ∈ B, 1 - e ≤ phi w (h * a) ^ T)
    (hsmall : ∀ h ∈ B, 64 * (lengthZ h * (160 * X)) ≤ p) :
    (∑ y : ZMod p, if y ∈ active B then 0 else
      trial w T (fun x ↦ bump 0 X (x - y)) a) ≤ 4 * e * (321 * X) := by
  let W := copies w T
  let F := fun y x : ZMod p ↦ if y ∈ active B then (0 : ℝ) else bump 0 X (x - y)
  have hp : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  have hW := mass_pos (hw.copies_law T).pos
  have hpoint (x : ZMod p) :
      B.card * (∑ y, F y x) ≤ 4 * (B.card - wave B x) * (321 * X) := by
    have he : (∑ y, bump 0 X (x - y)) = ∑ y : ZMod p, bump 0 X y :=
      Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ ↦ rfl
    have hle : wave B x ≤ B.card := by
      simpa only [wave, sum_const, nsmul_eq_mul, mul_one] using
        (sum_le_sum (s := B) fun h _ ↦ C_le_one (freq h) x)
    by_cases h : 3 * B.card ≤ 4 * wave B x
    · have hz (y : ZMod p) : F y x = 0 := by
        unfold F
        split
        · rfl
        · rename_i hy
          by_contra hb
          have hl := bump_support 0 X _ hb
          have hnear : y ∈ active B := by
            have hh : ∀ u ∈ B, 64 * (|(u.valMinAbs : ℝ)| * |((y - x).valMinAbs : ℝ)|) ≤ p := by
              intro u hu
              have hlen : lengthZ (y - x) ≤ 160 * X := by
                rw [← neg_sub x y, lengthZ_neg]
                exact hl
              exact (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hlen (lengthZ_nonneg u)) (by norm_num : (0 : ℝ) ≤ 64)).trans
                (hsmall u hu)
            simpa using nearby_active B x (y - x).valMinAbs hh h
          exact hy hnear
      simp only [hz, sum_const_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) (by positivity)
    · have hf : ∑ y, F y x ≤ 321 * X := by
        refine le_trans ?_ (he.trans_le (bump_mass 0 hx))
        apply sum_le_sum
        intro y _
        unfold F
        split
        · exact (bump_range _ _ _).1
        · exact le_rfl
      exact (mul_le_mul_of_nonneg_left hf hp.le).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have he (y : ZMod p) :
      (if y ∈ active B then 0 else trial w T (fun x ↦ bump 0 X (x - y)) a) =
      (∑ d, W d * F y (a * total T d)) / ∑ d, W d := by
    by_cases hy : y ∈ active B
    · simp [hy, F]
    · simp only [hy, if_false, F]; rfl
  simp_rw [he]
  rw [← sum_div, sum_comm, div_le_iff₀ hW]
  simp_rw [← mul_sum]
  apply le_of_mul_le_mul_left _ hp
  have h1 := sum_le_sum (s := univ) fun d _ ↦
    mul_le_mul_of_nonneg_left (hpoint (a * total T d)) ((hw.copies_law T).pos d).le
  have h2 := (le_div_iff₀ hW).mp (wave_mean hw T a B hs)
  change B.card * (1 - e) * (∑ d, W d) ≤ ∑ d, W d * wave B (a * total T d) at h2
  have ha (d : Fin T → ZMod p) :
      W d * (4 * (B.card - wave B (a * total T d)) * (321 * X)) =
      4 * (W d * B.card - W d * wave B (a * total T d)) * (321 * X) := by ring
  change (∑ d, W d * (B.card * ∑ y, F y (a * total T d))) ≤
    ∑ d, W d * (4 * (B.card - wave B (a * total T d)) * (321 * X)) at h1
  simp_rw [mul_left_comm (W _) (B.card : ℝ), ha] at h1
  rw [← mul_sum, ← sum_mul, ← mul_sum, sum_sub_distrib, ← sum_mul] at h1
  linarith only [h1, mul_le_mul_of_nonneg_right h2 (show 0 ≤ X by linarith)]

end GridAverages

section Simultaneous

open scoped Classical

variable {p : ℕ} [NeZero p]

def CenterCost (P : ZMod p → Prop) (C : ℝ) : Prop :=
  ((univ.filter fun y ↦ ¬ P y).card : ℝ) ≤ C

lemma CenterCost.join {P Q R : ZMod p → Prop} {C D : ℝ} (hp : CenterCost P C)
    (hq : CenterCost Q D) (hr : ∀ y, P y → Q y → R y) : CenterCost R (C + D) := by
  have h : (univ.filter fun y ↦ ¬ R y) ⊆
      (univ.filter fun y ↦ ¬ P y) ∪ (univ.filter fun y ↦ ¬ Q y) := by
    intro y hy
    simp only [mem_union, mem_filter, mem_univ, true_and] at hy ⊢
    exact or_iff_not_imp_left.mpr fun h h' ↦ hy (hr y (not_not.mp h) h')
  have h' := (card_le_card h).trans (card_union_le _ _)
  unfold CenterCost at *
  have hh := Nat.cast_le (α := ℝ) |>.mpr h'
  rw [Nat.cast_add] at hh
  exact hh.trans (add_le_add hp hq)

lemma CenterCost.and {P Q : ZMod p → Prop} {C D : ℝ} (hp : CenterCost P C)
    (hq : CenterCost Q D) : CenterCost (fun y ↦ P y ∧ Q y) (C + D) :=
  hp.join hq fun _ h h' ↦ ⟨h, h'⟩

lemma CenterCost.average {f : ZMod p → ℝ} {T C : ℝ} (ht : 0 < T)
    (hf : ∀ y, 0 ≤ f y) (hs : ∑ y, f y ≤ C * T) :
    CenterCost (fun y ↦ f y ≤ T) C := by
  let s := univ.filter fun y ↦ ¬ f y ≤ T
  have h : (∑ _y ∈ s, T) ≤ ∑ y, f y :=
    (sum_le_sum (s := s) (fun y hy ↦ (lt_of_not_ge (mem_filter.mp hy).2).le)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ ↦ hf y))
  rw [sum_const, nsmul_eq_mul] at h
  exact le_of_mul_le_mul_right (h.trans hs) ht

lemma CenterCost.exists_center {P : ZMod p → Prop} {C : ℝ} (hc : CenterCost P C)
    (ht : C < p) : ∃ y, P y := by
  by_contra! hn
  unfold CenterCost at hc
  simp only [hn, not_false_eq_true, filter_true, card_univ, ZMod.card] at hc
  exact ht.not_ge hc

lemma select_center [Fact p.Prime] {H X : ℝ} (hH : 1 ≤ H) (hp : H < p) (hx : 0 ≤ X)
    {f g weak strong missing : ZMod p → ℝ} {Q P R E C₁ C₂ C₃ C₄ C₅ : ℝ}
    (hf : CenterCost (fun y ↦ f y ≤ 1200) C₁) (hg : CenterCost (fun y ↦ g y ≤ Q) C₂)
    (hw : CenterCost (fun y ↦ weak y ≤ P) C₃) (hs : CenterCost (fun y ↦ strong y ≤ R) C₄)
    (hm : CenterCost (fun y ↦ missing y ≤ E) C₅)
    (hcost : H * (202 * H * X + 1) + (C₁ + (C₂ + (C₃ + (C₄ + C₅)))) < p) :
    ∃ y, clear H X y ∧ f y ≤ 1200 ∧ g y ≤ Q ∧ weak y ≤ P ∧ strong y ≤ R ∧ missing y ≤ E := by
  have hc : CenterCost (clear (p := p) H X) (H * (202 * H * X + 1)) := clear_count hH hp hx
  exact (hc.and (hf.and (hg.and (hw.and (hs.and hm))))).exists_center hcost

end Simultaneous

section StageAssembly

structure Pins (p : ℕ) where
  ι : Type
  s : Finset ι
  b : ι → ZMod p
  m : ι → ℝ
  valid : ∀ i ∈ s, 1 ≤ m i

namespace Pins

variable {p : ℕ}

def start (p : ℕ) : Pins p := ⟨ZMod p, ∅, id, fun _ ↦ 1, by simp⟩

def cost (P : Pins p) := ∑ i ∈ P.s, Real.log (20 * P.m i)

def cert (P : Pins p) (R : ℝ) := Cert P.s P.b P.m R

def append (P : Pins p) {ι : Type} (s : Finset ι) (b : ι → ZMod p) (W : ℝ)
    (hw : 1 ≤ W) : Pins p where
  ι := P.ι ⊕ ι
  s := P.s.disjSum s
  b := Sum.elim P.b b
  m := Sum.elim P.m (fun _ ↦ W)
  valid := by
    rintro (i | j) h
    · exact P.valid i (inl_mem_disjSum.mp h)
    · exact hw

lemma cost_append (P : Pins p) {ι : Type} (s : Finset ι) (b : ι → ZMod p)
    {W : ℝ} (hw : 1 ≤ W) :
    (P.append s b W hw).cost = P.cost + s.card * Real.log (20 * W) := by
  simp only [cost, append, sum_disjSum, Sum.elim_inl, Sum.elim_inr, sum_const, nsmul_eq_mul]

lemma cert_append (P : Pins p) {ι : Type} (s : Finset ι) (b : ι → ZMod p)
    {W R : ℝ} (hw : 1 ≤ W) (hr : 0 ≤ R) {z : ZMod p} (h : P.cert R z) :
    (P.append s b W hw).cert R z :=
  Cert.extend h s b (fun _ ↦ W) (fun _ _ ↦ mul_nonneg hr (by linarith))

variable [Fact p.Prime]

def law (P : Pins p) := density P.s P.b P.m

lemma pinned (P : Pins p) : Pinned (ZMod p) P.law := pinned_density _ _ _

lemma part (P : Pins p) (hp : 2 < p) :
    p * Real.exp (-P.cost) ≤ ∑ x, P.law x := by
  have he : Real.exp (-P.cost) = ∏ i ∈ P.s, 1 / (20 * P.m i) := by
    rw [cost, ← sum_neg_distrib, Real.exp_sum]
    refine prod_congr rfl fun i hi ↦ ?_
    have h := P.valid i hi
    rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  have h := partition_grid hp P.s P.b P.m P.valid
  have hp' : 0 < (p : ℝ) := by exact_mod_cast NeZero.pos p
  rw [he, mul_comm]
  apply (le_div_iff₀ hp').mp
  simpa [mean, law, density, ZMod.card] using h

lemma force (P : Pins p) (hp : 2 < p) {R : ℝ}
    (hc : P.s.card * (2 * Real.exp (1 - R)) < Real.exp (-P.cost) * (1 / 2))
    (z : ZMod p) (hz : 1 / 2 ≤ phi P.law z) : P.cert R z := by
  rw [cost, ← sum_neg_distrib, Real.exp_sum] at hc
  apply force_phi hp P.s P.b P.m R P.valid _ z hz
  refine hc.trans_eq ?_
  congr 1
  refine prod_congr rfl fun i hi ↦ ?_
  have h := P.valid i hi
  rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

def amplify (P : Pins p) (d : ℕ) (F : ℝ) (hF : 1 ≤ F) : Pins p where
  ι := P.ι
  s := P.s
  b := fun i ↦ P.b i / (d.factorial : ZMod p)
  m := fun i ↦ F * P.m i
  valid := fun i hi ↦ one_le_mul_of_one_le_of_one_le hF (P.valid i hi)

lemma cost_amplify (P : Pins p) (d : ℕ) {F : ℝ} (hF : 1 ≤ F) :
    (P.amplify d F hF).cost = P.cost + P.s.card * Real.log F := by
  change (∑ i ∈ P.s, Real.log (20 * (F * P.m i))) = _
  rw [cost, ← nsmul_eq_mul, ← sum_const (s := P.s), ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h := P.valid i hi
  rw [mul_left_comm, mul_comm F, Real.log_mul (by positivity) (by positivity)]

lemma amplify_cert (P : Pins p) {d : ℕ} (hp : d < p) {F R R' : ℝ} (hF : 1 ≤ F)
    (hscale : d.factorial * R ≤ R' * F) {z : ZMod p} (h : P.cert R z) :
    (P.amplify d F hF).cert R' z :=
  Cert.preserve h ((IsUnit.natCast_factorial_iff_of_charP p).mpr hp).ne_zero
    (fun i hi ↦ zero_le_one.trans (P.valid i hi)) hscale

set_option maxHeartbeats 900000 in
lemma regularized (P : Pins p) (ho : OddGroup (ZMod p)) (A : Finset (ZMod p))
    {m M : ℝ} (hm : 1 ≤ m) (hM : 1 ≤ M)
    (T : ℕ → ℕ) (J r k : ℕ) {t e c E L R : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hk : 2 / t ^ r ≤ k) (he : 0 ≤ e) (hc : 0 < c) (hR : 0 ≤ R)
    (hprofit : c * (A.card * t) < E * (Real.log (1 + e) / 2))
    (hcost : A.card * (J * Real.log (20 * M)) ≤ c * L) :
    ∃ Q : Pins p, (Q.s.card : ℝ) ≤ P.s.card + L ∧
      Q.cost ≤ P.cost + L * Real.log (20 * m) ∧ (∀ z, P.cert R z → Q.cert R z) ∧
      ∃ D ⊆ A, (D.card : ℝ) ≤ E ∧ ∀ a ∈ A, a ∉ D → RegularAt Q.law A m M T J r k e a := by
  obtain ⟨l, hl, v, hv, hreg⟩ := regularize ho P.pinned A m hM T J r k ht ht' hk he hc hprofit hcost
  obtain ⟨ι, s, b, hs, _, heq⟩ := hv.factor
  refine ⟨P.append s b m hm, ?_, ?_, fun _ h ↦ P.cert_append s b hm hR h, ?_⟩
  · simp only [append, card_disjSum, hs, Nat.cast_add]
    exact add_le_add le_rfl hl
  · rw [cost_append, hs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hl (Real.log_nonneg (by linarith)))
  · have he' : (P.append s b m hm).law = v := by
      rw [heq]
      exact funext (density_disjSum _ _ _ _ _ _)
    rw [he']
    exact hreg

/-- The factorial change can be made in all three branches. Anchors are
adjoined afterwards, so their number never enters the amplification cost. -/
lemma reduce (P : Pins p) (A V : Finset (ZMod p)) (i : ℕ)
    {d : ℕ} (hp : d < p) {F W R R' H : ℝ} (hF : 1 ≤ F) (hw : 1 ≤ W)
    (hr : 0 ≤ R') (hle : R' ≤ R) (hscale : d.factorial * R ≤ R' * F) (hW : H ≤ R' * W)
    (ht : Tracks A V (P.cert R') H i)
    (Q : ZMod p → ℝ) (hQ : ∀ u, Q (-u) = Q u)
    (τ σ D E : ℝ) {t c z : ℝ} (htp : 0 < t) (ht' : t ≤ 1) (hc : 0 < c)
    (hz : 0 ≤ z) (hmiss : ∀ k : ℕ, D ≤ k → (1 - t) ^ k ≤ z)
    (hbudget : V.card * z + c * (V.card * t) < 1)
    (hτ : ∀ a, τ ≤ Q a → ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ H ∧ P.cert R ((h : ZMod p) * a))
    (hσ : ∀ a, σ ≤ Q a → ∃ h : ℕ, 1 ≤ h ∧ h ≤ d ∧ P.cert R ((h : ZMod p) * a)) :
    (∃ I ⊆ V, ((V \ I).card : ℝ) ≤ 3 * E ∧
      (∀ a ∈ I, Q a < τ ∧ ((neighbors V Q τ a).card : ℝ) < D) ∧
      ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Q (a - b) < σ) ∨
    ∃ I ⊆ V, I.card + E ≤ V.card ∧ ∃ U : Finset (ZMod p), c * U.card < 1 ∧
      Tracks A I (((P.amplify d F hF).append U id W hw).cert R') H (i + 1) := by
  let P' := P.amplify d F hF
  have hold (z : ZMod p) (h : P.cert R' z) : P'.cert R' z :=
    P.amplify_cert hp hF ((mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)).trans hscale) h
  have hkeep (U : Finset (ZMod p)) (z : ZMod p) (h : P.cert R' z) :
      (P'.append U id W hw).cert R' z := P'.cert_append U id hw hr (hold z h)
  have hsize (I : Finset (ZMod p)) (hi : I ⊆ V) (hs : E ≤ (V \ I).card) :
      (I.card : ℝ) + E ≤ V.card := by
    have he : ((V \ I).card : ℝ) + I.card = V.card := by exact_mod_cast card_sdiff_add_card_eq_card hi
    linarith
  have hremove (B : Finset (ZMod p)) (hb : B ⊆ V) (hs : E ≤ B.card) :
      ((V \ B).card : ℝ) + E ≤ V.card := by
    have he : ((V \ B).card : ℝ) + B.card = V.card := by exact_mod_cast card_sdiff_add_card_eq_card hb
    linarith
  rcases stage_dichotomy V Q hQ τ σ D E htp ht' hc hz hmiss hbudget with
    ⟨B, hb, hs, h⟩ | ⟨B, hb, hs, U, _, hu, h⟩ | ⟨I, hi, hs, h⟩ | h
  · right
    refine ⟨V \ B, sdiff_subset, hremove B hb hs, ∅, by simp, ht.advance (hkeep ∅) ?_⟩
    intro a ha hn
    have haB : a ∈ B := Classical.byContradiction fun h' ↦ hn (mem_sdiff.mpr ⟨ha, h'⟩)
    obtain ⟨k, hk, hk', hcert⟩ := hτ _ (h a haB)
    exact Or.inr ⟨k, hk, hk', P'.cert_append ∅ id hw hr (P.amplify_cert hp hF hscale hcert)⟩
  · right
    refine ⟨V \ B, sdiff_subset, hremove B hb hs, U, hu, ht.advance (hkeep U) ?_⟩
    intro a ha hn
    have haB : a ∈ B := Classical.byContradiction fun h' ↦ hn (mem_sdiff.mpr ⟨ha, h'⟩)
    obtain ⟨b, hbu, hq⟩ := h a haB
    obtain ⟨k, hk, hk', hcert⟩ := hτ _ hq
    exact Or.inr ⟨k, hk, hk', Cert.anchor (P.amplify_cert hp hF hscale hcert) hbu (hk'.trans hW)⟩
  · right
    refine ⟨I, hi, hsize I hi hs, ∅, by simp, ht.advance (hkeep ∅) ?_⟩
    intro a ha hn
    obtain ⟨b, hbi, hq⟩ := h a ha hn
    obtain ⟨k, hk, hk', hcert⟩ := hσ _ hq
    have hnew : P'.cert R' (a - b) := Cert.factorial hcert hk hk' hp
      (fun j hj ↦ zero_le_one.trans (P.valid j hj)) hscale
    exact Or.inl ⟨b, hbi, P'.cert_append ∅ id hw hr hnew⟩
  · exact Or.inl h

end Pins

end StageAssembly

namespace Schedule

/- Choosing the multiplier as an integer power avoids estimating log-factorial.
The exponent Z is fixed once for all stages. -/
def factor (n d Z : ℕ) : ℝ := (n : ℝ) ^ (d + Z + 2)
def radius (n Z : ℕ) : ℝ := 1 / (n : ℝ) ^ Z

lemma amplify_scale {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n) (Z : ℕ) :
    1 ≤ factor n d Z ∧ 0 ≤ radius n Z ∧ radius n Z ≤ (n : ℝ) ^ 2 ∧
    d.factorial * (n : ℝ) ^ 2 ≤ radius n Z * factor n d Z ∧
    (n : ℝ) ≤ radius n Z * (n : ℝ) ^ (Z + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hf : (d.factorial : ℝ) ≤ (n : ℝ) ^ d := by
    exact_mod_cast (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left hd d)
  unfold factor radius
  refine ⟨one_le_pow₀ hn', by positivity, (div_le_self zero_le_one
    (one_le_pow₀ hn')).trans (one_le_pow₀ hn'), ?_, ?_⟩
  · rw [pow_add, pow_add]
    refine (mul_le_mul_of_nonneg_right hf (sq_nonneg (n : ℝ))).trans_eq ?_
    field_simp
  · rw [pow_succ]
    exact le_of_eq (by field_simp)

lemma eventual_power {a b C : ℝ} (hab : a < b) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a ≤ C * (n : ℝ) ^ b := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds hc)] with n hn he
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  change (n : ℝ) ^ (-(b - a)) < C at he
  rw [neg_sub, Real.rpow_sub hn0] at he
  exact ((div_lt_iff₀ (by positivity)).mp he).le

lemma eventual_log_power {a b C : ℝ} (hab : a < b) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a * Real.log n ≤ C * (n : ℝ) ^ b := by
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (sub_pos.mpr hab)).bound hc)] with n hn h
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  change ‖Real.log n‖ ≤ C * ‖(n : ℝ) ^ (b - a)‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (n : ℝ) ^ (b - a))] at h
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h)
    (Real.rpow_nonneg hn0.le a)).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add hn0, show a + (b - a) = b by ring]

lemma next_size {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop,
      2 * (n : ℝ) ^ (1 - α b / 2) + (n : ℝ) ^ (1 - κ b / 2) ≤
        (n : ℝ) ^ (1 - κ b / 100) := by
  have hs : κ b / 100 < α b / 2 ∧ κ b / 100 < κ b / 2 := by
    norm_num [κ, γ, α, r, K]
    constructor <;> linarith
  filter_upwards [eventual_power (show 1 - α b / 2 < 1 - κ b / 100 by linarith [hs.1])
    (show (0 : ℝ) < 1 / 4 by norm_num),
    eventual_power (show 1 - κ b / 2 < 1 - κ b / 100 by linarith [hs.2])
    (show (0 : ℝ) < 1 / 2 by norm_num)] with n h1 h2
  linarith

lemma amplification_cost {b C : ℝ} (hb : 0 < b) (hc : 0 < C) (Z : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (d : ℝ) ≤ (n : ℝ) ^ (2 * γ b) →
      2 * (n : ℝ) ^ (1 - α b / 2) * Real.log (factor n d Z) ≤ C * n := by
  have hsl : 1 - α b / 2 + 2 * γ b < 1 := by
    linarith [(cost_slack hb).2.1, (exponents_pos hb).2.2.2.1]
  filter_upwards [eventually_ge_atTop 1, eventual_log_power hsl
    (by positivity : 0 < C / (2 * ((Z : ℝ) + 3)))] with n hn h
  intro d hd
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hx : 1 ≤ (n : ℝ) ^ (2 * γ b) := Real.one_le_rpow hn'
    (by linarith [(exponents_pos hb).2.2.2.1])
  have hd' : (d : ℝ) + Z + 2 ≤ ((Z : ℝ) + 3) * (n : ℝ) ^ (2 * γ b) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) Z]
  rw [Real.rpow_add hn0, Real.rpow_one, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  rw [factor, Real.log_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd' (Real.log_nonneg hn'))
    (show 0 ≤ 2 * (n : ℝ) ^ (1 - α b / 2) by positivity)
  linarith only [h, hh]

lemma fresh_cost {a C : ℝ} (ha : 0 < a) (hc : 0 < C) (Z : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 - a) * Real.log (20 * (n : ℝ) ^ Z) ≤ C * n := by
  filter_upwards [eventually_ge_atTop 20, eventual_log_power (show 1 - a < 1 by linarith)
    (by positivity : 0 < C / ((Z : ℝ) + 1))] with n hn h
  have hn' : 20 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  rw [Real.rpow_one, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  linarith only [h, mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hn')
    (show 0 ≤ (n : ℝ) ^ (1 - a) by positivity)]

end Schedule


end
end OMA.Green32LogRegime
