import Mathlib
namespace H13A
open Finset
noncomputable section
private def rad (m i : ℕ) : ℕ := 2 ^ (8 * m + i - 7)
private def Bb (m : ℕ) : ℕ := 2 ^ (9 * m + 10)
private def qc (m : ℕ) : ℕ := ⌈(Real.log ((2 ^ (12 * m) : ℕ) : ℝ)) ^ 2⌉₊
private def sp (c r a x : ℕ) : ℝ := ((r - Nat.dist c (x + a * r) : ℕ) : ℝ) / (r : ℝ)
private def sH (c r a x : ℕ) : Prop := x + (a - 1) * r < c ∧ c < x + (a + 1) * r
private def cL (W m t : ℕ) : ℕ := W - (t + 1) * 4 * Bb m
private def cR (W m t : ℕ) : ℕ := W + (t + 1) * 4 * Bb m
private def p2 (W m t i : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  a * sp (cL W m t) (rad m i) 48 x + b * sp (cR W m t) (rad m i) 80 x
private def w2 (W m : ℕ) (a : ℝ) (b : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ t ∈ range (qc m), ∑ i ∈ range m, p2 W m t i a (b i) x
private def cov (W : ℕ) (f : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ x ∈ range (2 * W + 1), f x * f (2 * W - x - h)
private def dv (f : ℕ → ℝ) (x : ℕ) : ℝ := f x - f (x - 1)
private def df (f : ℕ → ℝ) (h x : ℕ) : ℝ := f x - f (x - h)
private lemma radPos (m i : ℕ) : 0 < rad m i := by unfold rad; positivity
private lemma radNext (m i : ℕ) (hm : 64 ≤ m) : rad m (i + 1) = 2 * rad m i := by
  unfold rad
  rw [show 8 * m + (i + 1) - 7 = (8 * m + i - 7) + 1 by omega, pow_succ, mul_comm]
private lemma radH (m i : ℕ) (hm : 64 ≤ m) : 128 * rad m i = 2 ^ (8 * m + i) := by
  change 2 ^ 7 * 2 ^ (8 * m + i - 7) = (2 : ℕ) ^ (8 * m + i)
  rw [← pow_add, show 7 + (8 * m + i - 7) = 8 * m + i by omega]
private lemma rLeB (m i : ℕ) (hm : 64 ≤ m) (hi : i < m) :
    256 * rad m i ≤ Bb m := by
  have h1 : 256 * rad m i = 2 ^ (8 * m + i + 1) := by
    have := radH m i hm
    rw [show (256 : ℕ) = 2 * 128 by decide, mul_assoc, this, pow_succ, mul_comm]
  rw [h1, Bb]
  exact Nat.pow_le_pow_right (by decide) (by omega)
private lemma sizePoly (m : ℕ) (hm : 64 ≤ m) : (12 * m) ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ (2 : ℕ) j]
    have h : 64 * j ≤ j * j := Nat.mul_le_mul_right j hj
    nlinarith only [h, hj, ih]
private lemma qcB (m : ℕ) (hm : 64 ≤ m) :
    let N : ℕ := 2 ^ (12 * m)
    0 < Real.log (N : ℝ) ∧
    (Real.log (N : ℝ)) ^ 2 ≤ (qc m : ℝ) ∧
    1 ≤ qc m ∧ qc m ≤ 2 ^ m := by
  intro N
  have hN1 : 1 < N := by
    have : 2 ^ 1 ≤ 2 ^ (12 * m) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have lp : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN1)
  have pn : (N : ℝ) = (2 : ℝ) ^ (12 * m) := by simp [N]
  have log1 : Real.log (N : ℝ) ≤ 12 * (m : ℝ) := by
    rw [pn, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9])
  have log2 : (Real.log (N : ℝ)) ^ 2 ≤ ((2 ^ m : ℕ) : ℝ) := by
    refine (pow_le_pow_left₀ lp.le log1 2).trans ?_
    exact_mod_cast sizePoly m hm
  have hq_ge : (Real.log (N : ℝ)) ^ 2 ≤ (qc m : ℝ) := Nat.le_ceil _
  have hq_le : qc m ≤ 2 ^ m := by
    unfold qc
    exact Nat.ceil_le.mpr log2
  have hq_pos : 1 ≤ qc m := by
    have h0 : (0 : ℝ) < (qc m : ℝ) := lt_of_lt_of_le (sq_pos_of_pos lp) hq_ge
    have h1 : 0 < qc m := Nat.cast_pos.mp h0
    omega
  exact ⟨lp, hq_ge, hq_pos, hq_le⟩
private lemma blockRoom (m : ℕ) (hm : 64 ≤ m) :
    (qc m + 1) * 4 * Bb m + Bb m ≤ 2 ^ (12 * m) / 256 := by
  have hq := (qcB m hm).2.2.2
  have h1 : (qc m + 1) * 4 * Bb m + Bb m ≤ (2 ^ m + 2) * 4 * Bb m := by
    nlinarith
  have h2 : 2 ^ m + 2 ≤ 2 ^ (m + 1) := by
    rw [pow_succ]
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h3 : (2 ^ m + 2) * 4 * Bb m ≤ 2 ^ (m + 1) * 4 * 2 ^ (9 * m + 10) := by
    unfold Bb
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
  have h4 : 2 ^ (m + 1) * 4 * 2 ^ (9 * m + 10) = 2 ^ (10 * m + 13) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, ← pow_add]
    congr 1; omega
  have h5 : 256 * 2 ^ (10 * m + 13) ≤ 2 ^ (12 * m) := by
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega
private lemma spZ {c r a x : ℕ} (ha : 1 ≤ a) (hx : ¬ sH c r a x) :
    sp c r a x = 0 := by
  unfold sH at hx
  have h1 : r - Nat.dist c (x + a * r) = 0 := by
    unfold Nat.dist
    have hmul : a * r = (a - 1) * r + r := by
      cases a with
      | zero => omega
      | succ n => simp [Nat.add_mul, Nat.one_mul]
    have hmul2 : (a + 1) * r = a * r + r := by ring
    omega
  simp [sp, h1]
private lemma spike_nonneg (c r a x : ℕ) : 0 ≤ sp c r a x := by
  unfold sp; positivity
private lemma spike_le_one (c r a x : ℕ) : sp c r a x ≤ 1 := by
  unfold sp
  by_cases hr : r = 0
  · subst hr; simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr))]
    exact_mod_cast Nat.sub_le r _
private lemma spikeLip (c r a x h : ℕ) :
    |sp c r a x - sp c r a (x - h)| ≤ ((min h r : ℕ) : ℝ) / (r : ℝ) := by
  let u := x + a * r
  let v := x - h + a * r
  have hd : Nat.dist u v ≤ h := by
    dsimp only [u, v]
    rw [Nat.dist_add_add_right]
    unfold Nat.dist; omega
  have h1 := Nat.dist.triangle_inequality c u v
  have h2 := Nat.dist.triangle_inequality c v u
  rw [Nat.dist_comm v u] at h2
  let p := r - Nat.dist c u
  let q := r - Nat.dist c v
  have hu : p ≤ q + min h r := by dsimp only [p, q]; omega
  have hv : q ≤ p + min h r := by dsimp only [p, q]; omega
  have hu' : (p : ℝ) ≤ (q : ℝ) + ((min h r : ℕ) : ℝ) := by exact_mod_cast hu
  have hv' : (q : ℝ) ≤ (p : ℝ) + ((min h r : ℕ) : ℝ) := by exact_mod_cast hv
  change |(p : ℝ) / (r : ℝ) - (q : ℝ) / (r : ℝ)| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg r)
  exact abs_le.mpr ⟨by linarith only [hv'], by linarith only [hu']⟩
private lemma geoGrow {m i j k : ℕ} (hm : 64 ≤ m) (h : j + k ≤ i) :
    2 ^ k * rad m j ≤ rad m i := by
  unfold rad
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
private lemma geoStep {m i j : ℕ} (hm : 64 ≤ m) (h : j < i) :
    2 * rad m j ≤ rad m i := by
  simpa only [pow_one] using geoGrow (k := 1) (j := j) (i := i) hm h
private lemma shHitUnique {c m a i j x : ℕ} (hm : 64 ≤ m) (ha : a = 48 ∨ a = 80)
    (hi : sH c (rad m i) a x) (hj : sH c (rad m j) a x) : i = j := by
  unfold sH at hi hj
  rcases lt_trichotomy i j with h | h | h
  · have hs := geoStep hm h
    rcases ha with rfl | rfl <;> omega
  · exact h
  · have hs := geoStep hm h
    rcases ha with rfl | rfl <;> omega
private lemma shHitBand {c m a i x : ℕ} (hm : 64 ≤ m) (hi : i < m) (ha : a = 48 ∨ a = 80)
    (hx : sH c (rad m i) a x) : c < x + Bb m ∧ x < c := by
  have hb := rLeB m i hm hi
  unfold sH at hx
  rcases ha with rfl | rfl <;> omega
private lemma spDisj (W m : ℕ) (hm : 64 ≤ m)
    (hW : (qc m + 1) * 4 * Bb m + Bb m ≤ W)
    (t₁ t₂ i₁ i₂ : ℕ) (ht₁ : t₁ < qc m) (ht₂ : t₂ < qc m) (hi₁ : i₁ < m) (hi₂ : i₂ < m)
    (x : ℕ) :
    (sH (cL W m t₁) (rad m i₁) 48 x → sH (cL W m t₂) (rad m i₂) 48 x → t₁ = t₂ ∧ i₁ = i₂) ∧
    (sH (cR W m t₁) (rad m i₁) 80 x → sH (cR W m t₂) (rad m i₂) 80 x → t₁ = t₂ ∧ i₁ = i₂) ∧
    (sH (cL W m t₁) (rad m i₁) 48 x → ¬ sH (cR W m t₂) (rad m i₂) 80 x) := by
  have hB_pos : 0 < Bb m := by unfold Bb; positivity
  refine ⟨?_, ?_, ?_⟩
  · intro h1 h2
    have b1 := shHitBand hm hi₁ (Or.inl rfl) h1
    have b2 := shHitBand hm hi₂ (Or.inl rfl) h2
    have ht : t₁ = t₂ := by
      unfold cL at b1 b2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (t₁ + 1) * 4 * Bb m + 4 * Bb m ≤ (t₂ + 1) * 4 * Bb m := by
          have : t₁ + 1 + 1 ≤ t₂ + 1 := by omega
          nlinarith
        have : (t₂ + 1) * 4 * Bb m + Bb m ≤ W := by nlinarith
        omega
      · have : (t₂ + 1) * 4 * Bb m + 4 * Bb m ≤ (t₁ + 1) * 4 * Bb m := by
          have : t₂ + 1 + 1 ≤ t₁ + 1 := by omega
          nlinarith
        have : (t₁ + 1) * 4 * Bb m + Bb m ≤ W := by nlinarith
        omega
    subst ht
    exact ⟨rfl, shHitUnique hm (Or.inl rfl) h1 h2⟩
  · intro h1 h2
    have b1 := shHitBand hm hi₁ (Or.inr rfl) h1
    have b2 := shHitBand hm hi₂ (Or.inr rfl) h2
    have ht : t₁ = t₂ := by
      unfold cR at b1 b2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (t₁ + 1) * 4 * Bb m + 4 * Bb m ≤ (t₂ + 1) * 4 * Bb m := by
          have : t₁ + 1 + 1 ≤ t₂ + 1 := by omega
          nlinarith
        omega
      · have : (t₂ + 1) * 4 * Bb m + 4 * Bb m ≤ (t₁ + 1) * 4 * Bb m := by
          have : t₂ + 1 + 1 ≤ t₁ + 1 := by omega
          nlinarith
        omega
    subst ht
    exact ⟨rfl, shHitUnique hm (Or.inr rfl) h1 h2⟩
  · intro h1 h2
    have b1 := shHitBand hm hi₁ (Or.inl rfl) h1
    have b2 := shHitBand hm hi₂ (Or.inr rfl) h2
    unfold cL at b1
    unfold cR at b2
    have : 4 * Bb m ≤ (t₁ + 1) * 4 * Bb m := by nlinarith
    have : 4 * Bb m ≤ (t₂ + 1) * 4 * Bb m := by nlinarith
    omega
private lemma pkZ {W m t i : ℕ} {a b : ℝ} {x : ℕ}
    (hL : ¬ sH (cL W m t) (rad m i) 48 x) (hR : ¬ sH (cR W m t) (rad m i) 80 x) :
    p2 W m t i a b x = 0 := by
  unfold p2
  rw [spZ (by omega) hL, spZ (by omega) hR]
  ring
private lemma supportOne2 (W m : ℕ) (a : ℝ) (b : ℕ → ℝ) (hm : 64 ≤ m)
    (hW : (qc m + 1) * 4 * Bb m + Bb m ≤ W) (x : ℕ) :
    ∃ t ∈ range (qc m), ∃ i ∈ range m,
      ∀ t' ∈ range (qc m), ∀ i' ∈ range m, (t' ≠ t ∨ i' ≠ i) →
        p2 W m t' i' a (b i') x = 0 := by
  have hq := (qcB m hm).2.2.1
  by_cases hL : ∃ t ∈ range (qc m), ∃ i ∈ range m, sH (cL W m t) (rad m i) 48 x
  · rcases hL with ⟨t, ht, i, hi, hhit⟩
    refine ⟨t, ht, i, hi, fun t' ht' i' hi' hne => ?_⟩
    have hd := spDisj W m hm hW t t' i i'
      (mem_range.mp ht) (mem_range.mp ht') (mem_range.mp hi) (mem_range.mp hi') x
    refine pkZ ?_ (hd.2.2 hhit)
    intro hhit'
    have ⟨e1, e2⟩ := hd.1 hhit hhit'
    rcases hne with h | h <;> exact h (by omega)
  · by_cases hR : ∃ t ∈ range (qc m), ∃ i ∈ range m, sH (cR W m t) (rad m i) 80 x
    · rcases hR with ⟨t, ht, i, hi, hhit⟩
      refine ⟨t, ht, i, hi, fun t' ht' i' hi' hne => ?_⟩
      have hd := spDisj W m hm hW t t' i i'
        (mem_range.mp ht) (mem_range.mp ht') (mem_range.mp hi) (mem_range.mp hi') x
      refine pkZ (fun h1 => hL ⟨t', ht', i', hi', h1⟩) ?_
      intro hhit'
      have ⟨e1, e2⟩ := hd.2.1 hhit hhit'
      rcases hne with h | h <;> exact h (by omega)
    · refine ⟨0, mem_range.mpr (by omega), 0, mem_range.mpr (by omega), fun t' ht' i' hi' _ => ?_⟩
      exact pkZ (fun h1 => hL ⟨t', ht', i', hi', h1⟩)
        (fun h2 => hR ⟨t', ht', i', hi', h2⟩)
private lemma wave2_bound (W m : ℕ) (a K : ℝ) (b : ℕ → ℝ) (hm : 64 ≤ m)
    (hW : (qc m + 1) * 4 * Bb m + Bb m ≤ W)
    (ha : |a| ≤ K) (hb : ∀ i < m, |b i| ≤ K) (x : ℕ) :
    |w2 W m a b x| ≤ K := by
  obtain ⟨t, ht, i, hi, hzero⟩ := supportOne2 W m a b hm hW x
  have heq : w2 W m a b x = p2 W m t i a (b i) x := by
    unfold w2
    rw [sum_eq_single_of_mem t ht]
    · exact sum_eq_single_of_mem i hi (fun i' hi' hne => hzero t ht i' hi' (Or.inr hne))
    · intro t' ht' hne
      exact sum_eq_zero (fun i' hi' => hzero t' ht' i' hi' (Or.inl hne))
  rw [heq]
  have hd := spDisj W m hm hW t t i i
    (mem_range.mp ht) (mem_range.mp ht) (mem_range.mp hi) (mem_range.mp hi) x
  by_cases hL : sH (cL W m t) (rad m i) 48 x
  · have hR := hd.2.2 hL
    unfold p2
    rw [spZ (by omega) hR, mul_zero, show a * sp (cL W m t) (rad m i) 48 x + 0 = a * sp (cL W m t) (rad m i) 48 x by ring, abs_mul,
      abs_of_nonneg (spike_nonneg _ _ _ _)]
    exact (mul_le_of_le_one_right (abs_nonneg a) (spike_le_one _ _ _ _)).trans ha
  · unfold p2
    rw [spZ (by omega) hL, mul_zero, show 0 + b i * sp (cR W m t) (rad m i) 80 x = b i * sp (cR W m t) (rad m i) 80 x by ring, abs_mul,
      abs_of_nonneg (spike_nonneg _ _ _ _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (spike_le_one _ _ _ _)).trans
      (hb i (mem_range.mp hi))
private lemma wave2_support (W m : ℕ) (a : ℝ) (b : ℕ → ℝ) (hm : 64 ≤ m)
    (hW : (qc m + 1) * 4 * Bb m + Bb m ≤ W)
    (D : ℕ) (hD : (qc m + 1) * 4 * Bb m + Bb m ≤ D)
    (x : ℕ) (hx : x ≤ W - D ∨ W + D ≤ x) :
    w2 W m a b x = 0 := by
  unfold w2
  refine sum_eq_zero fun t ht => sum_eq_zero fun i hi => ?_
  have ht' := mem_range.mp ht
  have hi' := mem_range.mp hi
  refine pkZ ?_ ?_
  · intro h1
    have b1 := shHitBand hm hi' (Or.inl rfl) h1
    unfold cL at b1
    have h1 : (t + 1) * 4 * Bb m + Bb m ≤ D := by nlinarith
    have h2 : (t + 1) * 4 * Bb m + Bb m ≤ W := by nlinarith
    omega
  · intro h2
    have b2 := shHitBand hm hi' (Or.inr rfl) h2
    unfold cR at b2
    have : (t + 1) * 4 * Bb m ≤ D := by nlinarith
    omega
private lemma pkt2Lip (W m t i : ℕ) (a b K : ℝ) (ha : |a| ≤ K) (hb : |b| ≤ K) (x h : ℕ) :
    |p2 W m t i a b x - p2 W m t i a b (x - h)| ≤ 2 * K * ((min h (rad m i) : ℕ) : ℝ) / (rad m i : ℝ) := by
  have hp (c j : ℕ) (u : ℝ) (hu : |u| ≤ K) :
      |u * sp c (rad m i) j x - u * sp c (rad m i) j (x - h)| ≤
        K * (((min h (rad m i) : ℕ) : ℝ) / (rad m i : ℝ)) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul hu (spikeLip c (rad m i) j x h) (abs_nonneg _) ((abs_nonneg u).trans hu)
  unfold p2
  rw [add_sub_add_comm]
  have h1 := hp (cL W m t) 48 a ha
  have h2 := hp (cR W m t) 80 b hb
  have h3 := abs_add_le (a * sp (cL W m t) (rad m i) 48 x - a * sp (cL W m t) (rad m i) 48 (x - h))
    (b * sp (cR W m t) (rad m i) 80 x - b * sp (cR W m t) (rad m i) 80 (x - h))
  have h4 : K * (((min h (rad m i) : ℕ) : ℝ) / (rad m i : ℝ)) +
      K * (((min h (rad m i) : ℕ) : ℝ) / (rad m i : ℝ)) =
      2 * K * ((min h (rad m i) : ℕ) : ℝ) / (rad m i : ℝ) := by ring
  linarith
private lemma diffSmall2 (W m : ℕ) (a : ℝ) (b : ℕ → ℝ) (hm : 64 ≤ m)
    (hW : (qc m + 1) * 4 * Bb m + Bb m ≤ W) (h x : ℕ) :
    ∃ t₁ ∈ range (qc m), ∃ i₁ ∈ range m, ∃ t₂ ∈ range (qc m), ∃ i₂ ∈ range m,
      let T := fun t i => df (p2 W m t i a (b i)) h x
      df (w2 W m a b) h x =
        if t₁ = t₂ ∧ i₁ = i₂ then T t₁ i₁ else T t₁ i₁ + T t₂ i₂ := by
  obtain ⟨t₁, ht₁, i₁, hi₁, hz₁⟩ := supportOne2 W m a b hm hW x
  obtain ⟨t₂, ht₂, i₂, hi₂, hz₂⟩ := supportOne2 W m a b hm hW (x - h)
  refine ⟨t₁, ht₁, i₁, hi₁, t₂, ht₂, i₂, hi₂, ?_⟩
  dsimp only [df, w2]
  have hsum1 : (∑ t ∈ range (qc m), ∑ i ∈ range m, p2 W m t i a (b i) x) =
      p2 W m t₁ i₁ a (b i₁) x := by
    rw [sum_eq_single_of_mem t₁ ht₁]
    · exact sum_eq_single_of_mem i₁ hi₁ (fun i' hi' hne => hz₁ t₁ ht₁ i' hi' (Or.inr hne))
    · intro t' ht' hne
      exact sum_eq_zero (fun i' hi' => hz₁ t' ht' i' hi' (Or.inl hne))
  have hsum2 : (∑ t ∈ range (qc m), ∑ i ∈ range m, p2 W m t i a (b i) (x - h)) =
      p2 W m t₂ i₂ a (b i₂) (x - h) := by
    rw [sum_eq_single_of_mem t₂ ht₂]
    · exact sum_eq_single_of_mem i₂ hi₂ (fun i' hi' hne => hz₂ t₂ ht₂ i' hi' (Or.inr hne))
    · intro t' ht' hne
      exact sum_eq_zero (fun i' hi' => hz₂ t' ht' i' hi' (Or.inl hne))
  rw [hsum1, hsum2]
  by_cases e : t₁ = t₂ ∧ i₁ = i₂
  · rcases e with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right e]
    have hne1 : t₂ ≠ t₁ ∨ i₂ ≠ i₁ := by tauto
    have hne2 : t₁ ≠ t₂ ∨ i₁ ≠ i₂ := by tauto
    rw [hz₁ t₂ ht₂ i₂ hi₂ hne1, hz₂ t₁ ht₁ i₁ hi₁ hne2]
    ring
private lemma wave2Lip (W m : ℕ) (a K : ℝ) (b : ℕ → ℝ) (hm : 64 ≤ m)
    (hW : (qc m + 1) * 4 * Bb m + Bb m ≤ W)
    (ha : |a| ≤ K) (hb : ∀ i < m, |b i| ≤ K) (hK : ∀ i < m, 4 * K ≤ (rad m i : ℝ))
    (x : ℕ) : |dv (w2 W m a b) x| ≤ 1 := by
  have hh (t i : ℕ) (hi : i ∈ range m) : |df (p2 W m t i a (b i)) 1 x| ≤ 1 / 2 := by
    refine (pkt2Lip W m t i a (b i) K ha (hb i (mem_range.mp hi)) x 1).trans ?_
    have hr := radPos m i
    rw [min_eq_left (by omega : 1 ≤ rad m i), Nat.cast_one, mul_one,
      div_le_iff₀ (by exact_mod_cast hr : (0 : ℝ) < rad m i)]
    linarith only [hK i (mem_range.mp hi)]
  obtain ⟨t₁, _, i₁, hi₁, t₂, _, i₂, hi₂, he⟩ := diffSmall2 W m a b hm hW 1 x
  change |df (w2 W m a b) 1 x| ≤ 1
  dsimp only at he
  rw [he]
  split
  · exact (hh t₁ i₁ hi₁).trans (by norm_num)
  · have h1 := hh t₁ i₁ hi₁
    have h2 := hh t₂ i₂ hi₂
    have h3 := abs_add_le (df (p2 W m t₁ i₁ a (b i₁)) 1 x) (df (p2 W m t₂ i₂ a (b i₂)) 1 x)
    linarith
private lemma pkt2Energy (W m t i M h : ℕ) (a b K : ℝ) (ha : |a| ≤ K) (hb : |b| ≤ K)
    (hm : 64 ≤ m) (ht : t < qc m) (hi : i < m)
    (hW : (qc m + 1) * 4 * Bb m + Bb m ≤ W) :
    (∑ x ∈ Icc 1 M, (df (p2 W m t i a b) h x) ^ 2) ≤
      1024 * K ^ 2 * (((min h (rad m i) : ℕ) : ℝ) ^ 2 / (rad m i : ℝ)) := by
  set r := rad m i
  have hr : 0 < r := radPos m i
  have hbr := rLeB m i hm hi
  have hbr' : 256 * r ≤ Bb m := hbr
  have hcL : 81 * r ≤ cL W m t := by
    unfold cL
    have : (t + 1) * 4 * Bb m + Bb m ≤ W := by nlinarith
    omega
  have hcR : 81 * r ≤ cR W m t := by unfold cR; omega
  let JL := Ioc (cL W m t - 49 * r) (cL W m t - 47 * r) ∪
            Ioc (cL W m t - 49 * r + h) (cL W m t - 47 * r + h)
  let JR := Ioc (cR W m t - 81 * r) (cR W m t - 79 * r) ∪
            Ioc (cR W m t - 81 * r + h) (cR W m t - 79 * r + h)
  let J := JL ∪ JR
  let I := Icc 1 M ∩ J
  have hc : (I.card : ℝ) ≤ 256 * (r : ℝ) := by
    have hJL : JL.card ≤ 4 * r := by
      refine (card_union_le _ _).trans ?_
      rw [Nat.card_Ioc, Nat.card_Ioc]; omega
    have hJR : JR.card ≤ 4 * r := by
      refine (card_union_le _ _).trans ?_
      rw [Nat.card_Ioc, Nat.card_Ioc]; omega
    have hJ : J.card ≤ 256 * r := by
      dsimp only [J]
      have := card_union_le JL JR
      omega
    have hI : I.card ≤ 256 * r :=
      (card_le_card (inter_subset_right (s₁ := Icc 1 M) (s₂ := J))).trans hJ
    exact_mod_cast hI
  have hz (x : ℕ) (hx : x ∉ J) : df (p2 W m t i a b) h x = 0 := by
    simp only [J, JL, JR, mem_union, mem_Ioc] at hx
    have hL1 : ¬ sH (cL W m t) r 48 x := by unfold sH; omega
    have hR1 : ¬ sH (cR W m t) r 80 x := by unfold sH; omega
    have hL2 : ¬ sH (cL W m t) r 48 (x - h) := by unfold sH; omega
    have hR2 : ¬ sH (cR W m t) r 80 (x - h) := by unfold sH; omega
    rw [df, pkZ hL1 hR1, pkZ hL2 hR2, sub_self]
  have hr' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  calc
    _ = ∑ x ∈ I, (df (p2 W m t i a b) h x) ^ 2 := by
      symm
      refine sum_subset (inter_subset_left (s₁ := Icc 1 M) (s₂ := J)) ?_
      intro x hx hn
      have hx' : x ∉ J := fun hJ => hn (mem_inter.mpr ⟨hx, hJ⟩)
      rw [hz x hx']; norm_num
    _ ≤ ∑ _x ∈ I, (2 * K * ((min h r : ℕ) : ℝ) / (r : ℝ)) ^ 2 := by
      apply sum_le_sum
      intro x _
      have hq := pow_le_pow_left₀ (abs_nonneg _) (pkt2Lip W m t i a b K ha hb x h) 2
      rw [sq_abs] at hq
      exact hq
    _ = (I.card : ℝ) * (2 * K * ((min h r : ℕ) : ℝ) / (r : ℝ)) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ 256 * (r : ℝ) * (2 * K * ((min h r : ℕ) : ℝ) / (r : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by field_simp; ring
private lemma wave2Energy (W m M h : ℕ) (a K : ℝ) (b : ℕ → ℝ) (hm : 64 ≤ m)
    (hW : (qc m + 1) * 4 * Bb m + Bb m ≤ W)
    (ha : |a| ≤ K) (hb : ∀ i < m, |b i| ≤ K) :
    (∑ x ∈ Icc 1 M, (df (w2 W m a b) h x) ^ 2) ≤
      2048 * (qc m : ℝ) * K ^ 2 *
        (∑ i ∈ range m, ((min h (rad m i) : ℕ) : ℝ) ^ 2 / (rad m i : ℝ)) := by
  let T := fun t i x => df (p2 W m t i a (b i)) h x
  have hx (x : ℕ) :
      (df (w2 W m a b) h x) ^ 2 ≤
        2 * ∑ t ∈ range (qc m), ∑ i ∈ range m, (T t i x) ^ 2 := by
    obtain ⟨t₁, ht₁, i₁, hi₁, t₂, ht₂, i₂, hi₂, he⟩ := diffSmall2 W m a b hm hW h x
    change df (w2 W m a b) h x =
      if t₁ = t₂ ∧ i₁ = i₂ then T t₁ i₁ x else T t₁ i₁ x + T t₂ i₂ x at he
    rw [he]
    split
    · have hu1 := single_le_sum (f := fun i => (T t₁ i x) ^ 2) (fun _ _ => sq_nonneg _) hi₁
      have hu2 := single_le_sum (f := fun t => ∑ i ∈ range m, (T t i x) ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ht₁
      linarith only [hu1, hu2, sq_nonneg (T t₁ i₁ x)]
    · rename_i hne
      have hpair : (T t₁ i₁ x) ^ 2 + (T t₂ i₂ x) ^ 2 ≤
          ∑ t ∈ range (qc m), ∑ i ∈ range m, (T t i x) ^ 2 := by
        rw [← sum_product']
        have hsub : ({(t₁, i₁), (t₂, i₂)} : Finset (ℕ × ℕ)) ⊆ range (qc m) ×ˢ range m :=
          insert_subset (mem_product.mpr ⟨ht₁, hi₁⟩)
            (singleton_subset_iff.mpr (mem_product.mpr ⟨ht₂, hi₂⟩))
        have hne' : (t₁, i₁) ≠ (t₂, i₂) := fun h => hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        have hs := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ × ℕ => (T p.1 p.2 x) ^ 2) hsub
          (fun _ _ _ => sq_nonneg _)
        rw [sum_pair hne'] at hs
        exact hs
      nlinarith only [hpair, sq_nonneg (T t₁ i₁ x - T t₂ i₂ x)]
  calc
    _ ≤ ∑ x ∈ Icc 1 M, 2 * ∑ t ∈ range (qc m), ∑ i ∈ range m, (T t i x) ^ 2 :=
      sum_le_sum fun x _ => hx x
    _ = 2 * ∑ t ∈ range (qc m), ∑ i ∈ range m, ∑ x ∈ Icc 1 M, (T t i x) ^ 2 := by
      rw [← mul_sum]
      apply congrArg (2 * ·)
      rw [sum_comm]
      refine sum_congr rfl fun t _ => sum_comm
    _ ≤ 2 * ∑ t ∈ range (qc m), ∑ i ∈ range m,
        1024 * K ^ 2 * (((min h (rad m i) : ℕ) : ℝ) ^ 2 / (rad m i : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun t ht => sum_le_sum fun i hi => ?_) (by norm_num)
      exact pkt2Energy W m t i M h a (b i) K ha (hb i (mem_range.mp hi)) hm
        (mem_range.mp ht) (mem_range.mp hi) hW
    _ = _ := by
      set S : ℝ := ∑ i ∈ range m, ((min h (rad m i) : ℕ) : ℝ) ^ 2 / (rad m i : ℝ)
      have h1 : ∀ t ∈ range (qc m),
          (∑ i ∈ range m, 1024 * K ^ 2 * (((min h (rad m i) : ℕ) : ℝ) ^ 2 / (rad m i : ℝ))) =
          1024 * K ^ 2 * S :=
        fun _ _ => (mul_sum _ _ _).symm
      rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul]
      set Q : ℝ := (qc m : ℝ)
      show 2 * (Q * (1024 * K ^ 2 * S)) = 2048 * Q * K ^ 2 * S
      ring
private def sP (H r : ℝ) : ℝ := if r ≤ H then r else 2 * H - H ^ 2 / r
private lemma scalePotBound (H r : ℝ) (hp : 0 ≤ H) (hr : 0 < r) :
    0 ≤ sP H r ∧ sP H r ≤ 2 * H := by
  unfold sP
  split_ifs with h
  · exact ⟨hr.le, by linarith⟩
  · have hs : H ^ 2 / r ≤ H := by
      rw [div_le_iff₀ hr, sq]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) hp
    exact ⟨by linarith, sub_le_self _ (by positivity)⟩
private lemma scalePotStep (H r : ℝ) (hr : 0 < r) :
    (min H r) ^ 2 / r ≤ 2 * (sP H (2 * r) - sP H r) := by
  unfold sP
  by_cases h : r ≤ H
  · have he : r ^ 2 / r = r := by rw [sq, mul_div_cancel_right₀ r hr.ne']
    rw [min_eq_right h, he, ite_eq_left h]
    split_ifs with ht
    · linarith
    · have hp : 0 ≤ (H - r) * (3 * r - H) / r :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr h) (by linarith)) hr.le
      have e : 2 * (2 * H - H ^ 2 / (2 * r) - r) = r + (H - r) * (3 * r - H) / r := by
        field_simp; ring
      rw [e]
      exact le_add_of_nonneg_right hp
  · rw [min_eq_left (le_of_not_ge h), ite_eq_right h,
        ite_eq_right (show ¬ 2 * r ≤ H by linarith)]
    apply le_of_eq; field_simp; ring
private lemma scaleSum (m h : ℕ) (hm : 64 ≤ m) :
    (∑ i ∈ range m, ((min h (rad m i) : ℕ) : ℝ) ^ 2 / (rad m i : ℝ)) ≤ 4 * (h : ℝ) ∧
    (∑ i ∈ range m, ((min h (rad m i) : ℕ) : ℝ) ^ 2 / (rad m i : ℝ)) ≤ (rad m m : ℝ) := by
  let r := fun i => (rad m i : ℝ)
  have hp (i : ℕ) : 0 < r i := Nat.cast_pos.mpr (radPos m i)
  have hn (i : ℕ) : r (i + 1) = 2 * r i := by
    unfold r; rw [radNext m i hm, Nat.cast_mul, Nat.cast_ofNat]
  let F := fun i => sP h (r i)
  constructor
  · calc
      _ ≤ ∑ i ∈ range m, 2 * (F (i + 1) - F i) := by
        refine sum_le_sum fun i _ => ?_
        unfold F; rw [hn, Nat.cast_min]; exact scalePotStep h (r i) (hp i)
      _ = 2 * (F m - F 0) := by rw [← mul_sum, sum_range_sub F]
      _ ≤ _ := by
        have a : 0 ≤ F 0 := (scalePotBound h _ (by positivity) (hp 0)).1
        have b : F m ≤ 2 * h := (scalePotBound h _ (by positivity) (hp m)).2
        linarith only [a, b]
  · calc
      _ ≤ ∑ i ∈ range m, (r (i + 1) - r i) := by
        refine sum_le_sum fun i _ => ?_
        rw [hn, two_mul, add_sub_cancel_right, div_le_iff₀ (hp i)]
        have e : ((min h (rad m i) : ℕ) : ℝ) ≤ r i := Nat.cast_le.mpr (min_le_right _ _)
        simpa only [sq] using pow_le_pow_left₀ (by positivity) e 2
      _ = r m - r 0 := sum_range_sub r m
      _ ≤ r m := sub_le_self _ (hp 0).le
private lemma partSum (f : ℕ → ℝ) (x : ℕ) :
    ∑ y ∈ Ioc 0 x, dv f y = f x - f 0 := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le x), ih, dv, Nat.add_sub_cancel]
    ring
private lemma dSum (f : ℕ → ℝ) (h x : ℕ) :
    (∑ y ∈ Ioc (x - h) x, dv f y) = df f h x := by
  have he := sum_Ioc_consecutive (dv f) (Nat.zero_le (x - h)) (Nat.sub_le x h)
  rw [partSum, partSum] at he
  unfold df
  linarith only [he]
private lemma covShift (W : ℕ) (f : ℕ → ℝ) (hf : f 0 = 0) (a b : ℕ) :
    (∑ x ∈ range (2 * W + 1), f (x - a) * f (2 * W - x - b)) = cov W f (a + b) := by
  unfold cov
  have aux (x : ℕ) (hx : f (x - a) * f (2 * W - x - b) ≠ 0) : a < x := by
    by_contra! hn
    exact hx (by rw [Nat.sub_eq_zero_of_le hn, hf, zero_mul])
  refine sum_bij_ne_zero (fun x _ _ => x - a) ?_ ?_ ?_ ?_
  · intro x hx _
    exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp hx))
  · intro x _ hx y _ hy he
    have h1 := aux x hx
    have h2 := aux y hy
    omega
  · intro y _ hy
    have h : y + a ≤ 2 * W := by
      by_contra! hn
      exact hy (by rw [show 2 * W - y - (a + b) = 0 by omega, hf, mul_zero])
    refine ⟨y + a, mem_range.mpr (by omega), ?_, by omega⟩
    rw [Nat.add_sub_cancel, show 2 * W - (y + a) - b = 2 * W - y - (a + b) by omega]
    exact hy
  · intro x _ hx
    have h := aux x hx
    rw [show 2 * W - (x - a) - (a + b) = 2 * W - x - b by omega]
private lemma conv (W : ℕ) (f : ℕ → ℝ) (hf : f 0 = 0) (h : ℕ) :
    (∑ x ∈ Ico 1 (2 * W), df f h x * df f h (2 * W - x)) =
      cov W f 0 - 2 * cov W f h + cov W f (2 * h) := by
  have he : (∑ x ∈ Ico 1 (2 * W), df f h x * df f h (2 * W - x)) =
      ∑ x ∈ range (2 * W + 1), df f h x * df f h (2 * W - x) := by
    refine sum_subset (fun x hx => mem_range.mpr (by
      obtain ⟨_, hx'⟩ := mem_Ico.mp hx; omega)) ?_
    intro x hx hn
    simp only [mem_Ico, mem_range] at hx hn
    rcases show x = 0 ∨ x = 2 * W by omega with rfl | rfl <;> simp [df]
  have h1 := covShift W f hf h 0
  have h1' : (∑ x ∈ range (2 * W + 1), f (x - h) * f (2 * W - x)) = cov W f h := by
    simpa only [Nat.sub_zero, show h + 0 = h by omega] using h1
  have h2 := covShift W f hf h h
  rw [← two_mul] at h2
  rw [he]
  simp only [df, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [h1', h2]
  simp only [cov, Nat.sub_zero]
  ring
private lemma geoBand {n d : ℕ} (hh : d = 0 ∨ ∃ p : ℕ, d = 2 ^ p)
    (hlo : 32 * 2 ^ n < d) (hhi : d < 256 * 2 ^ n) :
    d = 64 * 2 ^ n ∨ d = 128 * 2 ^ n := by
  rcases hh with rfl | ⟨p, rfl⟩
  · omega
  have h1 : n + 5 < p := by
    by_contra! hp
    have hu : (2 : ℕ) ^ p ≤ 32 * 2 ^ n := by
      simpa only [pow_add, show (2 : ℕ) ^ 5 = 32 by decide] using
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show p ≤ 5 + n by omega))
    omega
  have h2 : p < n + 8 := by
    by_contra! hp
    have hl : 256 * (2 : ℕ) ^ n ≤ 2 ^ p := by
      simpa only [pow_add, show (2 : ℕ) ^ 8 = 256 by decide] using
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 + n ≤ p by omega))
    omega
  rcases (show p = 6 + n ∨ p = 7 + n by omega) with hp | hp
  · left; rw [hp, pow_add, show (2 : ℕ) ^ 6 = 64 by decide]
  · right; rw [hp, pow_add, show (2 : ℕ) ^ 7 = 128 by decide]
private lemma geoCases {m i j : ℕ} (hm : 64 ≤ m) (h : j ≤ i) :
    rad m i = rad m j ∨ rad m i = 2 * rad m j ∨
      rad m i = 4 * rad m j ∨ 8 * rad m j ≤ rad m i := by
  rcases (show i = j ∨ i = j + 1 ∨ i = j + 2 ∨ j + 3 ≤ i by omega) with h | h | h | h
  · exact Or.inl (congrArg (rad m) h)
  · right; left; unfold rad
    rw [show 8 * m + i - 7 = 1 + (8 * m + j - 7) by omega, pow_add, pow_one]
  · right; right; left; unfold rad
    rw [show 8 * m + i - 7 = 2 + (8 * m + j - 7) by omega, pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
  · right; right; right
    simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using geoGrow (k := 3) hm h
private lemma lrHitPair {W m t₁ t₂ i₁ i₂ x y d : ℕ} (hm : 64 ≤ m)
    (ht₁ : t₁ < qc m) (ht₂ : t₂ < qc m) (hi₁ : i₁ < m) (hi₂ : i₂ < m)
    (hW : (qc m + 1) * 4 * Bb m + Bb m ≤ W)
    (hd : d = 0 ∨ ∃ p : ℕ, d = 2 ^ p) (hd_le : d ≤ Bb m)
    (hs : x + y + d = 2 * W)
    (h1 : sH (cL W m t₁) (rad m i₁) 48 x) (h2 : sH (cR W m t₂) (rad m i₂) 80 y) :
    t₁ = t₂ ∧ i₁ = i₂ ∧ d = 128 * rad m i₁ := by
  have b1 := shHitBand hm hi₁ (Or.inl rfl) h1
  have b2 := shHitBand hm hi₂ (Or.inr rfl) h2
  have ht : t₁ = t₂ := by
    unfold cL at b1; unfold cR at b2
    have hB_pos : 0 < Bb m := by unfold Bb; positivity
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (t₁ + 1) * 4 * Bb m + 4 * Bb m ≤ (t₂ + 1) * 4 * Bb m := by
        have : t₁ + 1 + 1 ≤ t₂ + 1 := by omega
        nlinarith
      omega
    · have : (t₂ + 1) * 4 * Bb m + 4 * Bb m ≤ (t₁ + 1) * 4 * Bb m := by
        have : t₂ + 1 + 1 ≤ t₁ + 1 := by omega
        nlinarith
      have : (t₁ + 1) * 4 * Bb m + Bb m ≤ W := by nlinarith
      omega
  subst ht
  unfold sH cL at h1
  unfold sH cR at h2
  have h1' : (t₁ + 1) * 4 * Bb m ≤ W := by nlinarith
  have hsum_d : 47 * rad m i₁ + 79 * rad m i₂ < d ∧ d < 49 * rad m i₁ + 81 * rad m i₂ := by
    omega
  rcases le_total i₂ i₁ with hle | hle
  · have hc := geoCases hm hle
    have hlo : 32 * rad m i₁ < d := by omega
    have hhi : d < 256 * rad m i₁ := by omega
    have hbd : d = 64 * rad m i₁ ∨ d = 128 * rad m i₁ :=
      geoBand (n := 8 * m + i₁ - 7) hd hlo hhi
    have hno64 : d ≠ 64 * rad m i₁ := by
      rcases hc with h | h | h | h <;> omega
    have hd128 := hbd.resolve_left hno64
    refine ⟨rfl, ?_, hd128⟩
    by_contra hne
    have hs2 := geoStep hm (show i₂ < i₁ by omega)
    omega
  · have hc := geoCases hm hle
    have hlo : 32 * rad m i₂ < d := by omega
    have hhi : d < 256 * rad m i₂ := by omega
    have hbd : d = 64 * rad m i₂ ∨ d = 128 * rad m i₂ :=
      geoBand (n := 8 * m + i₂ - 7) hd hlo hhi
    have hno64 : d ≠ 64 * rad m i₂ := by
      rcases hc with h | h | h | h <;> omega
    have hd128 := hbd.resolve_left hno64
    have heq : i₁ = i₂ := by
      by_contra hne
      have hs2 := geoStep hm (show i₁ < i₂ by omega)
      omega
    subst heq
    exact ⟨rfl, rfl, hd128⟩
private def m0 (r : ℕ) : ℝ :=
  ∑ u ∈ range (2 * r + 1), (((r - Nat.dist r u : ℕ) : ℝ) / (r : ℝ)) ^ 2
private lemma mass0Lower (r : ℕ) (hr : 0 < r) : (r : ℝ) / 8 ≤ m0 r := by
  let J := Icc r (r + r / 2)
  have hj : J ⊆ range (2 * r + 1) := by
    intro u hu; obtain ⟨_, hu2⟩ := mem_Icc.mp hu; exact mem_range.mpr (by omega)
  have hc : (r : ℝ) ≤ 2 * (J.card : ℝ) := by
    have hh : r ≤ 2 * J.card := by dsimp only [J]; rw [Nat.card_Icc]; omega
    exact_mod_cast hh
  have hs (u : ℕ) (hu : u ∈ J) : (1 : ℝ) / 2 ≤ ((r - Nat.dist r u : ℕ) : ℝ) / (r : ℝ) := by
    obtain ⟨hl, hu2⟩ := mem_Icc.mp hu
    have hh : r ≤ 2 * (r - Nat.dist r u) := by
      rw [Nat.dist_eq_sub_of_le hl]; omega
    have hcast : (r : ℝ) ≤ 2 * ((r - Nat.dist r u : ℕ) : ℝ) := by exact_mod_cast hh
    rw [le_div_iff₀ (Nat.cast_pos.mpr hr : (0 : ℝ) < r)]
    linarith only [hcast]
  unfold m0
  calc
    _ ≤ ∑ _u ∈ J, (1 : ℝ) / 4 := by rw [sum_const, nsmul_eq_mul]; linarith only [hc]
    _ ≤ ∑ u ∈ J, (((r - Nat.dist r u : ℕ) : ℝ) / (r : ℝ)) ^ 2 := by
      apply sum_le_sum
      intro u hu
      exact (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (hs u hu) 2).trans_eq' (by norm_num)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hj (fun _ _ _ => sq_nonneg _)
private lemma spike_sq_sum (c r a W : ℕ) (ha : 1 ≤ a) (hr : 0 < r)
    (hlo : (a + 1) * r ≤ c) (hhi : c ≤ 2 * W + (a - 1) * r) :
    (∑ x ∈ range (2 * W + 1), (sp c r a x) ^ 2) = m0 r := by
  unfold m0
  refine sum_bij_ne_zero (fun x _ _ => x + (a + 1) * r - c) ?_ ?_ ?_ ?_
  · intro x _ hx
    have hhit : sH c r a x := by
      by_contra h
      exact hx (by rw [spZ ha h]; norm_num)
    unfold sH at hhit
    have hm : (a + 1) * r = (a - 1) * r + 2 * r := by
      have : a + 1 = (a - 1) + 2 := by omega
      rw [this, add_mul]
    exact mem_range.mpr (by omega)
  · intro x₁ _ hx₁ x₂ _ hx₂ heq
    have h1 : sH c r a x₁ := by
      by_contra h; exact hx₁ (by rw [spZ ha h]; norm_num)
    have h2 : sH c r a x₂ := by
      by_contra h; exact hx₂ (by rw [spZ ha h]; norm_num)
    unfold sH at h1 h2
    omega
  · intro u hu hu_ne
    have hu_lt : u < 2 * r + 1 := mem_range.mp hu
    have hdist_lt : Nat.dist r u < r := by
      by_contra hge
      have h0 : r - Nat.dist r u = 0 := by omega
      exact hu_ne (by simp [h0])
    have hu_pos : 0 < u ∧ u < 2 * r := by unfold Nat.dist at hdist_lt; omega
    have hmul : (a + 1) * r = a * r + r := by ring
    have hmul2 : (a + 1) * r = (a - 1) * r + 2 * r := by
      have : a + 1 = (a - 1) + 2 := by omega
      rw [this, add_mul]
    refine ⟨c + u - (a + 1) * r, mem_range.mpr (by omega), ?_, by omega⟩
    have hdeq : Nat.dist c (c + u - (a + 1) * r + a * r) = Nat.dist r u := by
      have hsub : c + u - (a + 1) * r + (a + 1) * r = c + u := Nat.sub_add_cancel (by omega)
      have hlin : c + u = (c + u - (a + 1) * r + a * r) + r := by omega
      exact Nat.dist_eq_intro hlin
    unfold sp
    rw [hdeq]
    exact hu_ne
  · intro x _ hx
    have hhit : sH c r a x := by
      by_contra h; exact hx (by rw [spZ ha h]; norm_num)
    unfold sH at hhit
    have hmul : (a + 1) * r = a * r + r := by ring
    have hdeq : Nat.dist c (x + a * r) = Nat.dist r (x + (a + 1) * r - c) := by
      have hsub : x + (a + 1) * r - c + c = x + (a + 1) * r := Nat.sub_add_cancel (by omega)
      have hlin : c + (x + (a + 1) * r - c) = (x + a * r) + r := by omega
      exact Nat.dist_eq_intro hlin
    unfold sp
    rw [hdeq]
private lemma pulseFlip2 (W m t i x : ℕ) (hm : 64 ≤ m) (ht : t < qc m) (hi : i < m)
    (hW : (qc m + 1) * 4 * Bb m + Bb m ≤ W) :
    sp (cL W m t) (rad m i) 48 (2 * W - x - 128 * rad m i) =
      sp (cR W m t) (rad m i) 80 x ∧
    sp (cR W m t) (rad m i) 80 (2 * W - x - 128 * rad m i) =
      sp (cL W m t) (rad m i) 48 x := by
  set r := rad m i
  have hbr := rLeB m i hm hi
  have h1 : (t + 1) * 4 * Bb m + Bb m ≤ W := by nlinarith
  constructor
  · unfold sp cL cR
    by_cases hx : x + 128 * r ≤ 2 * W
    · have he : Nat.dist (W - (t + 1) * 4 * Bb m) (2 * W - x - 128 * r + 48 * r) =
          Nat.dist (W + (t + 1) * 4 * Bb m) (x + 80 * r) := by
        rw [Nat.dist_comm (W + (t + 1) * 4 * Bb m) _]
        exact Nat.dist_eq_intro (by omega)
      rw [he]
    · have ha : r - Nat.dist (W - (t + 1) * 4 * Bb m) (2 * W - x - 128 * r + 48 * r) = 0 := by
        unfold Nat.dist; omega
      have hb : r - Nat.dist (W + (t + 1) * 4 * Bb m) (x + 80 * r) = 0 := by
        unfold Nat.dist; omega
      rw [ha, hb]
  · unfold sp cL cR
    by_cases hx : x + 128 * r ≤ 2 * W
    · have he : Nat.dist (W + (t + 1) * 4 * Bb m) (2 * W - x - 128 * r + 80 * r) =
          Nat.dist (W - (t + 1) * 4 * Bb m) (x + 48 * r) := by
        rw [Nat.dist_comm (W - (t + 1) * 4 * Bb m) _]
        exact Nat.dist_eq_intro (by omega)
      rw [he]
    · have ha : r - Nat.dist (W + (t + 1) * 4 * Bb m) (2 * W - x - 128 * r + 80 * r) = 0 := by
        unfold Nat.dist; omega
      have hb : r - Nat.dist (W - (t + 1) * 4 * Bb m) (x + 48 * r) = 0 := by
        unfold Nat.dist; omega
      rw [ha, hb]
private lemma pkt2Prod (W m t i : ℕ) (a b : ℝ) (hm : 64 ≤ m) (ht : t < qc m) (hi : i < m)
    (hW : (qc m + 1) * 4 * Bb m + Bb m ≤ W) :
    cov W (p2 W m t i a b) (128 * rad m i) = 2 * a * b * m0 (rad m i) := by
  set r := rad m i
  have hr : 0 < r := radPos m i
  have hbr := rLeB m i hm hi
  have h1 : (t + 1) * 4 * Bb m + Bb m ≤ W := by nlinarith
  have hsum : cov W (p2 W m t i a b) (128 * r) =
      a * b * (∑ x ∈ range (2 * W + 1), (sp (cL W m t) r 48 x) ^ 2) +
      a * b * (∑ x ∈ range (2 * W + 1), (sp (cR W m t) r 80 x) ^ 2) := by
    unfold cov
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold p2
    have hfl := pulseFlip2 W m t i x hm ht hi hW
    rw [hfl.1, hfl.2]
    have hd := spDisj W m hm hW t t i i ht ht hi hi x
    by_cases hL : sH (cL W m t) r 48 x
    · rw [spZ (by omega) (hd.2.2 hL)]; ring
    · rw [spZ (by omega) hL]; ring
  rw [hsum, spike_sq_sum (cL W m t) r 48 W (by omega) hr (by unfold cL; omega) (by unfold cL; omega),
    spike_sq_sum (cR W m t) r 80 W (by omega) hr (by unfold cR; omega) (by unfold cR; omega)]
  ring
private lemma covWave2 (W m : ℕ) (a : ℝ) (b : ℕ → ℝ) (hm : 64 ≤ m)
    (hW : (qc m + 1) * 4 * Bb m + Bb m ≤ W)
    (d : ℕ) (hd : d = 0 ∨ ∃ p : ℕ, d = 2 ^ p) (hd_le : d ≤ Bb m) :
    cov W (w2 W m a b) d =
      (qc m : ℝ) * ∑ i ∈ range m,
        if d = 128 * rad m i then 2 * a * b i * m0 (rad m i) else 0 := by
  let P (t i : ℕ) := p2 W m t i a (b i)
  have vanish (x t₁ t₂ i₁ i₂ : ℕ) (ht₁ : t₁ < qc m) (ht₂ : t₂ < qc m)
      (hi₁ : i₁ < m) (hi₂ : i₂ < m)
      (hbad : ¬ (t₁ = t₂ ∧ i₁ = i₂ ∧ d = 128 * rad m i₁)) :
      P t₁ i₁ x * P t₂ i₂ (2 * W - x - d) = 0 := by
    have hB_pos : 0 < Bb m := by unfold Bb; positivity
    have h1 : (t₁ + 1) * 4 * Bb m + Bb m ≤ W := by nlinarith
    have h2 : (t₂ + 1) * 4 * Bb m + Bb m ≤ W := by nlinarith
    by_cases hxL : sH (cL W m t₁) (rad m i₁) 48 x
    · by_cases hyR : sH (cR W m t₂) (rad m i₂) 80 (2 * W - x - d)
      · have b2 := shHitBand hm hi₂ (Or.inr rfl) hyR
        unfold cR at b2
        have hsum : x + (2 * W - x - d) + d = 2 * W := by omega
        exact (hbad (lrHitPair hm ht₁ ht₂ hi₁ hi₂ hW hd hd_le hsum hxL hyR)).elim
      · by_cases hyL : sH (cL W m t₂) (rad m i₂) 48 (2 * W - x - d)
        · have b1 := shHitBand hm hi₁ (Or.inl rfl) hxL
          have b2 := shHitBand hm hi₂ (Or.inl rfl) hyL
          unfold cL at b1 b2
          have : 4 * Bb m ≤ (t₁ + 1) * 4 * Bb m := by nlinarith
          have : 4 * Bb m ≤ (t₂ + 1) * 4 * Bb m := by nlinarith
          omega
        · exact mul_eq_zero_of_right _ (pkZ hyL hyR)
    · by_cases hxR : sH (cR W m t₁) (rad m i₁) 80 x
      · by_cases hyL : sH (cL W m t₂) (rad m i₂) 48 (2 * W - x - d)
        · have b1 := shHitBand hm hi₁ (Or.inr rfl) hxR
          have b2 := shHitBand hm hi₂ (Or.inl rfl) hyL
          unfold cR at b1; unfold cL at b2
          have hsum : (2 * W - x - d) + x + d = 2 * W := by omega
          have ⟨et, ei, ed⟩ := lrHitPair hm ht₂ ht₁ hi₂ hi₁ hW hd hd_le hsum hyL hxR
          exact (hbad ⟨et.symm, ei.symm, by rw [ei] at ed; exact ed⟩).elim
        · by_cases hyR : sH (cR W m t₂) (rad m i₂) 80 (2 * W - x - d)
          · have b1 := shHitBand hm hi₁ (Or.inr rfl) hxR
            have b2 := shHitBand hm hi₂ (Or.inr rfl) hyR
            unfold cR at b1 b2
            have : 4 * Bb m ≤ (t₁ + 1) * 4 * Bb m := by nlinarith
            have : 4 * Bb m ≤ (t₂ + 1) * 4 * Bb m := by nlinarith
            omega
          · exact mul_eq_zero_of_right _ (pkZ hyL hyR)
      · exact mul_eq_zero_of_left (pkZ hxL hxR) _
  set Q := qc m
  set M2W := 2 * W + 1
  change (∑ x ∈ range M2W,
    (∑ t₁ ∈ range Q, ∑ i₁ ∈ range m, P t₁ i₁ x) *
    (∑ t₂ ∈ range Q, ∑ i₂ ∈ range m, P t₂ i₂ (2 * W - x - d))) = _
  have hexp : ∀ x,
      (∑ t₁ ∈ range Q, ∑ i₁ ∈ range m, P t₁ i₁ x) *
      (∑ t₂ ∈ range Q, ∑ i₂ ∈ range m, P t₂ i₂ (2 * W - x - d)) =
      ∑ t₁ ∈ range Q, ∑ i₁ ∈ range m,
        P t₁ i₁ x * P t₁ i₁ (2 * W - x - d) := by
    intro x
    rw [sum_mul]
    refine sum_congr rfl fun t₁ ht₁ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun i₁ hi₁ => ?_
    rw [mul_sum]
    rw [sum_eq_single_of_mem t₁ ht₁]
    · rw [mul_sum]
      exact sum_eq_single_of_mem i₁ hi₁ fun i₂ hi₂ hne =>
        vanish x t₁ t₁ i₁ i₂ (mem_range.mp ht₁) (mem_range.mp ht₁)
          (mem_range.mp hi₁) (mem_range.mp hi₂) (fun h => hne h.2.1.symm)
    · intro t₂ ht₂ hne
      rw [mul_sum]
      exact sum_eq_zero fun i₂ hi₂ =>
        vanish x t₁ t₂ i₁ i₂ (mem_range.mp ht₁) (mem_range.mp ht₂)
          (mem_range.mp hi₁) (mem_range.mp hi₂) (fun h => hne h.1.symm)
  simp_rw [hexp]
  rw [sum_comm]
  have hswap : (∑ t ∈ range Q, ∑ x ∈ range M2W, ∑ i ∈ range m,
        P t i x * P t i (2 * W - x - d)) =
      ∑ t ∈ range Q, ∑ i ∈ range m,
        if d = 128 * rad m i then 2 * a * b i * m0 (rad m i) else 0 := by
    refine sum_congr rfl fun t ht => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    by_cases he : d = 128 * rad m i
    · rw [ite_eq_left he]
      change cov W (P t i) d = _
      rw [he]
      exact pkt2Prod W m t i a (b i) hm (mem_range.mp ht) (mem_range.mp hi) hW
    · rw [ite_eq_right he]
      exact sum_eq_zero fun x _ => vanish x t t i i (mem_range.mp ht) (mem_range.mp ht)
        (mem_range.mp hi) (mem_range.mp hi) (fun h => he h.2.2)
  rw [hswap, sum_const, card_range, nsmul_eq_mul]
private def pref (b : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ range j, b i
private def extP (m : ℕ) (b : ℕ → ℝ) (t : ℕ) : ℝ :=
  if 8 * m ≤ t ∧ t < 9 * m then pref b (t - 8 * m) else 0
private lemma extStep (m t : ℕ) (b : ℕ → ℝ) (hb : pref b m = 0) :
    extP m b (t + 1) - extP m b t = if 8 * m ≤ t ∧ t < 9 * m then b (t - 8 * m) else 0 := by
  by_cases h : 8 * m ≤ t ∧ t < 9 * m
  · have he : extP m b (t + 1) = pref b (t - 8 * m + 1) := by
      unfold extP
      split
      · rw [show t + 1 - 8 * m = t - 8 * m + 1 by omega]
      · rw [show t - 8 * m + 1 = m by omega, hb]
    rw [he, extP, ite_eq_left h, ite_eq_left h, pref, sum_range_succ, pref]; ring
  · rw [extP, extP, ite_eq_right h, ite_eq_right h]
    split
    · rw [show t + 1 - 8 * m = 0 by omega]; simp [pref]
    · ring
private lemma tune2 (m : ℕ) (hm : 64 ≤ m) (p : ℕ → ℝ)
    (hp : ∀ i < m, |p i| ≤ (Real.log ((2 ^ (12 * m) : ℕ) : ℝ)) ^ 2) :
    let N : ℕ := 2 ^ (12 * m)
    let a : ℝ := Real.sqrt (N : ℝ)
    ∃ b : ℕ → ℝ, (∀ i < m, |b i| ≤ 256 * a) ∧
      (∀ i < m, (qc m : ℝ) * (2 * a * b i * m0 (rad m i)) = 64 * (rad m i : ℝ) * (N : ℝ) * p i) := by
  intro N a
  have hqb := qcB m hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have ha : 0 < a := Real.sqrt_pos.mpr hN_pos
  have ha2 : a ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have hq_pos : (0 : ℝ) < (qc m : ℝ) := by exact_mod_cast hqb.2.2.1
  have hm_pos (i : ℕ) : 0 < m0 (rad m i) :=
    lt_of_lt_of_le (by have := radPos m i; positivity) (mass0Lower _ (radPos m i))
  refine ⟨fun i => 64 * (rad m i : ℝ) * (N : ℝ) * p i /
    ((qc m : ℝ) * (2 * a * m0 (rad m i))), ?_, ?_⟩
  · intro i hi
    have hden : 0 < (qc m : ℝ) * (2 * a * m0 (rad m i)) := by
      have := hm_pos i; positivity
    rw [abs_div, abs_of_pos hden, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 64 * (rad m i : ℝ) * (N : ℝ)), div_le_iff₀ hden]
    have hpq : |p i| ≤ (qc m : ℝ) := (hp i hi).trans hqb.2.1
    calc
      _ ≤ 64 * (rad m i : ℝ) * (N : ℝ) * (qc m : ℝ) :=
        mul_le_mul_of_nonneg_left hpq (by positivity)
      _ = 64 * (rad m i : ℝ) * (a * a) * (qc m : ℝ) := by rw [← sq, ha2]
      _ = 256 * a * ((qc m : ℝ) * (2 * a * ((rad m i : ℝ) / 8))) := by ring
      _ ≤ 256 * a * ((qc m : ℝ) * (2 * a * m0 (rad m i))) := by
        gcongr
        exact mass0Lower _ (radPos m i)
  · intro i _
    have hm' := hm_pos i
    have hden : (qc m : ℝ) * (2 * a * m0 (rad m i)) ≠ 0 := by positivity
    field_simp [hden]
private def oS (c m α : ℕ) (u : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ i ∈ range m, u i * sp c (rad m i) α x
private lemma oneSided_bound (c m α : ℕ) (u : ℕ → ℝ) (K : ℝ) (hm : 64 ≤ m)
    (hα : α = 48 ∨ α = 80) (hu : ∀ i < m, |u i| ≤ K) (hK : 0 ≤ K) (x : ℕ) :
    |oS c m α u x| ≤ K := by
  by_cases hh : ∃ i ∈ range m, sH c (rad m i) α x
  · rcases hh with ⟨i, hi, hhit⟩
    have heq : oS c m α u x = u i * sp c (rad m i) α x := by
      unfold oS
      refine sum_eq_single_of_mem i hi fun j hj hne => ?_
      have hn : ¬ sH c (rad m j) α x := fun h2 => hne (shHitUnique hm hα h2 hhit)
      rw [spZ (by rcases hα with rfl | rfl <;> omega) hn, mul_zero]
    rw [heq, abs_mul, abs_of_nonneg (spike_nonneg _ _ _ _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (spike_le_one _ _ _ _)).trans
      (hu i (mem_range.mp hi))
  · have h0 : oS c m α u x = 0 := by
      unfold oS
      refine sum_eq_zero fun i hi => ?_
      rw [spZ (by rcases hα with rfl | rfl <;> omega)
        (fun h => hh ⟨i, hi, h⟩), mul_zero]
    rw [h0, abs_zero]; exact hK
private lemma deriv_spike_l1 (c r α N : ℕ) (hα : 1 ≤ α) (hr : 0 < r) (hc : (α + 1) * r ≤ c) :
    (∑ x ∈ Icc 1 N, |dv (sp c r α) x|) ≤ 4 := by
  let J := Ioc (c - (α + 1) * r) (c - (α - 1) * r + 1)
  let I := Icc 1 N ∩ J
  have hI_card : (I.card : ℝ) ≤ 4 * (r : ℝ) := by
    have hJ : J.card ≤ 4 * r := by
      dsimp only [J]; rw [Nat.card_Ioc]
      have : (α + 1) * r = (α - 1) * r + 2 * r := by
        have : α + 1 = (α - 1) + 2 := by omega
        rw [this, add_mul]
      omega
    have hI : I.card ≤ 4 * r := (card_le_card (inter_subset_right (s₁ := Icc 1 N) (s₂ := J))).trans hJ
    exact_mod_cast hI
  have hz (x : ℕ) (hx : x ∉ J) : dv (sp c r α) x = 0 := by
    simp only [J, mem_Ioc] at hx
    have hmul : (α + 1) * r = (α - 1) * r + 2 * r := by
      have : α + 1 = (α - 1) + 2 := by omega
      rw [this, add_mul]
    have h1 : ¬ sH c r α x := by unfold sH; omega
    have h2 : ¬ sH c r α (x - 1) := by unfold sH; omega
    rw [dv, spZ hα h1, spZ hα h2, sub_self]
  calc
    (∑ x ∈ Icc 1 N, |dv (sp c r α) x|) = ∑ x ∈ I, |dv (sp c r α) x| := by
      symm
      refine sum_subset (inter_subset_left (s₁ := Icc 1 N) (s₂ := J)) ?_
      intro x hx hn
      rw [hz x (fun hJ => hn (mem_inter.mpr ⟨hx, hJ⟩)), abs_zero]
    _ ≤ ∑ _x ∈ I, (1 : ℝ) / (r : ℝ) := by
      refine sum_le_sum fun x _ => ?_
      have := spikeLip c r α x 1
      rw [min_eq_left (by omega : 1 ≤ r), Nat.cast_one] at this
      exact this
    _ = (I.card : ℝ) * (1 / (r : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (4 * (r : ℝ)) * (1 / (r : ℝ)) := mul_le_mul_of_nonneg_right hI_card (by positivity)
    _ = 4 := by have : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'; field_simp [this]
private lemma sum_by_parts_S (f₁ f₂ : ℕ → ℝ) (h1 : f₁ 0 = 0) (h2 : f₂ 0 = 0) (N : ℕ) :
    (∑ x ∈ Icc 1 N, dv f₁ x * f₂ (N - x)) =
      ∑ y ∈ Icc 1 N, f₁ (N - y) * dv f₂ y := by
  have hL : (∑ x ∈ Icc 1 N, dv f₁ x * f₂ (N - x)) =
      (∑ x ∈ range N, f₁ x * f₂ (N - x)) - (∑ x ∈ range N, f₁ x * f₂ (N - 1 - x)) := by
    have hsub : (∑ x ∈ Icc 1 N, dv f₁ x * f₂ (N - x)) =
        (∑ x ∈ Icc 1 N, f₁ x * f₂ (N - x)) - (∑ x ∈ Icc 1 N, f₁ (x - 1) * f₂ (N - x)) := by
      simp only [dv, sub_mul, sum_sub_distrib]
    rw [hsub]
    congr 1
    · refine sum_bij_ne_zero (fun x _ _ => x) ?_ ?_ ?_ ?_
      · intro x hx hne
        simp only [mem_Icc] at hx
        have hlt : x < N := by
          by_contra hge
          have heq : x = N := by omega
          subst heq; simp [h2] at hne
        exact mem_range.mpr hlt
      · intro _ _ _ _ _ _ h; exact h
      · intro x hx hne
        have hpos : 1 ≤ x := by
          by_contra h0
          have : x = 0 := by omega
          subst this; simp [h1] at hne
        exact ⟨x, mem_Icc.mpr ⟨hpos, (mem_range.mp hx).le⟩, hne, rfl⟩
      · intro _ _ _; rfl
    · refine sum_bij (fun x _ => x - 1) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_Icc] at hx; exact mem_range.mpr (by omega)
      · intro a ha b hb heq; simp only [mem_Icc] at ha hb; omega
      · intro y hy; exact ⟨y + 1, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hy; omega⟩, by omega⟩
      · intro x hx; simp only [mem_Icc] at hx; congr 2; omega
  have hR : (∑ y ∈ Icc 1 N, f₁ (N - y) * dv f₂ y) =
      (∑ x ∈ range N, f₁ x * f₂ (N - x)) - (∑ x ∈ range N, f₁ x * f₂ (N - 1 - x)) := by
    rw [← sum_sub_distrib]
    refine sum_bij (fun y _ => N - y) ?_ ?_ ?_ ?_
    · intro y hy; simp only [mem_Icc] at hy; exact mem_range.mpr (by omega)
    · intro a ha b hb heq; simp only [mem_Icc] at ha hb; omega
    · intro x hx; have hx' := mem_range.mp hx
      refine ⟨N - x, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro y hy; simp only [mem_Icc] at hy
      rw [show N - (N - y) = y by omega, show N - 1 - (N - y) = y - 1 by omega, dv, mul_sub]
  rw [hL, hR]
private lemma card_band_le_two (m D : ℕ) (hm : 64 ≤ m) :
    ((range m).filter (fun i => 45 * rad m i ≤ D ∧ D ≤ 164 * rad m i)).card ≤ 2 := by
  set S := (range m).filter (fun i => 45 * rad m i ≤ D ∧ D ≤ 164 * rad m i)
  by_cases hne : S.Nonempty
  · set i0 := S.min' hne
    have hi0 : i0 ∈ S := min'_mem S hne
    have hsub : S ⊆ {i0, i0 + 1} := by
      intro i hi
      have hle : i0 ≤ i := min'_le S i hi
      simp only [S, mem_filter] at hi0 hi
      have hlt : i < i0 + 2 := by
        by_contra hge
        have hg := geoGrow (k := 2) (j := i0) (i := i) hm (by omega)
        have : 4 * rad m i0 ≤ rad m i := by simpa using hg
        have hpos := radPos m i0
        omega
      simp only [mem_insert, mem_singleton]; omega
    exact (card_le_card hsub).trans (card_le_two)
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
private lemma oneSided_S_bound (c₁ c₂ m α₁ α₂ N : ℕ) (u₁ u₂ : ℕ → ℝ) (K : ℝ)
    (hm : 64 ≤ m) (hα₁ : α₁ = 48 ∨ α₁ = 80) (hα₂ : α₂ = 48 ∨ α₂ = 80)
    (hc₁ : ∀ i < m, (α₁ + 2) * rad m i ≤ c₁) (hc₂ : ∀ i < m, (α₂ + 2) * rad m i ≤ c₂)
    (hu₁ : ∀ i < m, |u₁ i| ≤ K) (hu₂ : ∀ i < m, |u₂ i| ≤ K) (hK : 0 ≤ K) :
    |∑ x ∈ Icc 1 N, dv (oS c₁ m α₁ u₁) x * oS c₂ m α₂ u₂ (N - x)| ≤ 16 * K ^ 2 := by
  have ha₁ : 1 ≤ α₁ := by rcases hα₁ with rfl | rfl <;> omega
  have ha₂ : 1 ≤ α₂ := by rcases hα₂ with rfl | rfl <;> omega
  have hderiv_sum : ∀ x, dv (oS c₁ m α₁ u₁) x =
      ∑ i₁ ∈ range m, u₁ i₁ * dv (sp c₁ (rad m i₁) α₁) x := by
    intro x
    unfold dv oS
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => by ring
  have hexp : (∑ x ∈ Icc 1 N, dv (oS c₁ m α₁ u₁) x * oS c₂ m α₂ u₂ (N - x)) =
      (∑ i₁ ∈ range m, ∑ i₂ ∈ range m,
        ∑ x ∈ Icc 1 N, (u₁ i₁ * dv (sp c₁ (rad m i₁) α₁) x) *
          (u₂ i₂ * sp c₂ (rad m i₂) α₂ (N - x))) := by
    have h1 : ∀ x, dv (oS c₁ m α₁ u₁) x * oS c₂ m α₂ u₂ (N - x) =
        ∑ i₁ ∈ range m, ∑ i₂ ∈ range m,
          (u₁ i₁ * dv (sp c₁ (rad m i₁) α₁) x) * (u₂ i₂ * sp c₂ (rad m i₂) α₂ (N - x)) := by
      intro x; rw [hderiv_sum x]; unfold oS; rw [sum_mul]; refine sum_congr rfl fun i₁ _ => mul_sum _ _ _
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun i₁ _ => sum_comm
  rw [hexp]
  set D := c₁ + c₂ - N
  set Band := (range m).filter (fun i => 45 * rad m i ≤ D ∧ D ≤ 164 * rad m i)
  have hterm_zero_ge : ∀ i₁ ∈ range m, ∀ i₂ ∈ range m, i₂ ≤ i₁ → i₁ ∉ Band →
      (∑ x ∈ Icc 1 N, (u₁ i₁ * dv (sp c₁ (rad m i₁) α₁) x) *
        (u₂ i₂ * sp c₂ (rad m i₂) α₂ (N - x))) = 0 := by
    intro i₁ hi₁ i₂ hi₂ hle hnb
    refine sum_eq_zero fun x hx => ?_
    by_contra hne
    have hd1 : dv (sp c₁ (rad m i₁) α₁) x ≠ 0 := by
      intro h0; exact hne (by rw [h0, mul_zero, zero_mul])
    have hs2 : sp c₂ (rad m i₂) α₂ (N - x) ≠ 0 := by
      intro h0; exact hne (by rw [h0, mul_zero, mul_zero])
    have hhit2 : sH c₂ (rad m i₂) α₂ (N - x) := by
      by_contra h; exact hs2 (spZ ha₂ h)
    have hhit1 : sH c₁ (rad m i₁) α₁ x ∨ sH c₁ (rad m i₁) α₁ (x - 1) := by
      by_contra h
      push_neg at h
      exact hd1 (by rw [dv, spZ ha₁ h.1, spZ ha₁ h.2, sub_self])
    have hr1 : rad m i₂ ≤ rad m i₁ := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · have := geoStep hm hlt; omega
    have hr1_pos : 1 ≤ rad m i₁ := radPos m i₁
    have hxN : x ≤ N := (mem_Icc.mp hx).2
    have hcx1 := hc₁ i₁ (mem_range.mp hi₁)
    have hcx2 := hc₂ i₂ (mem_range.mp hi₂)
    apply hnb
    simp only [Band, mem_filter, hi₁, true_and, D]
    unfold sH at hhit1 hhit2
    rcases hα₁ with rfl | rfl <;> rcases hα₂ with rfl | rfl <;> rcases hhit1 with h | h <;> omega
  have hterm_zero_lt : ∀ i₁ ∈ range m, ∀ i₂ ∈ range m, i₁ < i₂ → i₂ ∉ Band →
      (∑ x ∈ Icc 1 N, (u₁ i₁ * dv (sp c₁ (rad m i₁) α₁) x) *
        (u₂ i₂ * sp c₂ (rad m i₂) α₂ (N - x))) = 0 := by
    intro i₁ hi₁ i₂ hi₂ hlt hnb
    refine sum_eq_zero fun x hx => ?_
    by_contra hne
    have hd1 : dv (sp c₁ (rad m i₁) α₁) x ≠ 0 := by
      intro h0; exact hne (by rw [h0, mul_zero, zero_mul])
    have hs2 : sp c₂ (rad m i₂) α₂ (N - x) ≠ 0 := by
      intro h0; exact hne (by rw [h0, mul_zero, mul_zero])
    have hhit2 : sH c₂ (rad m i₂) α₂ (N - x) := by
      by_contra h; exact hs2 (spZ ha₂ h)
    have hhit1 : sH c₁ (rad m i₁) α₁ x ∨ sH c₁ (rad m i₁) α₁ (x - 1) := by
      by_contra h
      push_neg at h
      exact hd1 (by rw [dv, spZ ha₁ h.1, spZ ha₁ h.2, sub_self])
    have hr2 : rad m i₁ ≤ rad m i₂ := by have := geoStep hm hlt; omega
    have hr2_pos : 1 ≤ rad m i₂ := radPos m i₂
    have hxN : x ≤ N := (mem_Icc.mp hx).2
    have hcx1 := hc₁ i₁ (mem_range.mp hi₁)
    have hcx2 := hc₂ i₂ (mem_range.mp hi₂)
    apply hnb
    simp only [Band, mem_filter, hi₂, true_and, D]
    unfold sH at hhit1 hhit2
    rcases hα₁ with rfl | rfl <;> rcases hα₂ with rfl | rfl <;> rcases hhit1 with h | h <;> omega
  let T := fun i₁ i₂ => ∑ x ∈ Icc 1 N,
    (u₁ i₁ * dv (sp c₁ (rad m i₁) α₁) x) * (u₂ i₂ * sp c₂ (rad m i₂) α₂ (N - x))
  have hsplit : (∑ i₁ ∈ range m, ∑ i₂ ∈ range m, T i₁ i₂) =
      (∑ i₁ ∈ Band, ∑ i₂ ∈ (range m).filter (fun i₂ => i₂ ≤ i₁), T i₁ i₂) +
      (∑ i₂ ∈ Band, ∑ i₁ ∈ (range m).filter (fun i₁ => i₁ < i₂), T i₁ i₂) := by
    have h1 : (∑ i₁ ∈ range m, ∑ i₂ ∈ range m, T i₁ i₂) =
        (∑ i₁ ∈ range m, ∑ i₂ ∈ (range m).filter (fun i₂ => i₂ ≤ i₁), T i₁ i₂) +
        (∑ i₁ ∈ range m, ∑ i₂ ∈ (range m).filter (fun i₂ => ¬ i₂ ≤ i₁), T i₁ i₂) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i₁ _ => (sum_filter_add_sum_filter_not _ _ _).symm
    rw [h1]
    congr 1
    · symm
      refine sum_subset (filter_subset _ _) fun i₁ hi₁ hnb => ?_
      exact sum_eq_zero fun i₂ hi₂ =>
        hterm_zero_ge i₁ hi₁ i₂ (mem_filter.mp hi₂).1 (mem_filter.mp hi₂).2 hnb
    · have hswap : (∑ i₁ ∈ range m, ∑ i₂ ∈ (range m).filter (fun i₂ => ¬ i₂ ≤ i₁), T i₁ i₂) =
          ∑ i₂ ∈ range m, ∑ i₁ ∈ (range m).filter (fun i₁ => i₁ < i₂), T i₁ i₂ := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun i₂ _ => sum_congr rfl fun i₁ _ => ?_
        by_cases h : i₁ < i₂
        · rw [ite_eq_left (by omega : ¬ i₂ ≤ i₁), ite_eq_left h]
        · rw [ite_eq_right (by omega : ¬ ¬ i₂ ≤ i₁), ite_eq_right h]
      rw [hswap]
      symm
      refine sum_subset (filter_subset _ _) fun i₂ hi₂ hnb => ?_
      exact sum_eq_zero fun i₁ hi₁ =>
        hterm_zero_lt i₁ (mem_filter.mp hi₁).1 i₂ hi₂ (mem_filter.mp hi₁).2 hnb
  change |∑ i₁ ∈ range m, ∑ i₂ ∈ range m, T i₁ i₂| ≤ 16 * K ^ 2
  rw [hsplit]
  have hge_bd : ∀ i₁ ∈ Band, |∑ i₂ ∈ (range m).filter (fun i₂ => i₂ ≤ i₁), T i₁ i₂| ≤ 4 * K ^ 2 := by
    intro i₁ hi₁
    have hi₁m : i₁ < m := mem_range.mp (mem_filter.mp hi₁).1
    have hre : (∑ i₂ ∈ (range m).filter (fun i₂ => i₂ ≤ i₁), T i₁ i₂) =
        ∑ x ∈ Icc 1 N, (u₁ i₁ * dv (sp c₁ (rad m i₁) α₁) x) *
          (oS c₂ m α₂ (fun i₂ => if i₂ ≤ i₁ then u₂ i₂ else 0) (N - x)) := by
      simp only [T]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_sum]
      congr 1
      unfold oS
      rw [sum_filter]
      refine sum_congr rfl fun i₂ _ => ?_
      by_cases h : i₂ ≤ i₁ <;> simp [h]
    rw [hre]
    have hu2' : ∀ i < m, |if i ≤ i₁ then u₂ i else 0| ≤ K := by
      intro i hi; split_ifs; exact hu₂ i hi; rwa [abs_zero]
    calc
      |∑ x ∈ Icc 1 N, _| ≤ ∑ x ∈ Icc 1 N,
          |u₁ i₁ * dv (sp c₁ (rad m i₁) α₁) x| *
          |oS c₂ m α₂ (fun i₂ => if i₂ ≤ i₁ then u₂ i₂ else 0) (N - x)| := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
            rw [abs_mul]
      _ ≤ ∑ x ∈ Icc 1 N, (K * |dv (sp c₁ (rad m i₁) α₁) x|) * K := by
            refine sum_le_sum fun x _ => ?_
            refine mul_le_mul ?_ (oneSided_bound c₂ m α₂ _ K hm hα₂ hu2' hK (N - x))
              (abs_nonneg _) (by positivity)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hu₁ i₁ hi₁m) (abs_nonneg _)
      _ = K ^ 2 * ∑ x ∈ Icc 1 N, |dv (sp c₁ (rad m i₁) α₁) x| := by
            rw [mul_sum]; refine sum_congr rfl fun x _ => by ring
      _ ≤ K ^ 2 * 4 := mul_le_mul_of_nonneg_left (deriv_spike_l1 c₁ (rad m i₁) α₁ N ha₁ (radPos m i₁) (by have := hc₁ i₁ hi₁m; have := radPos m i₁; nlinarith)) (sq_nonneg K)
      _ = 4 * K ^ 2 := by ring
  have hlt_bd : ∀ i₂ ∈ Band, |∑ i₁ ∈ (range m).filter (fun i₁ => i₁ < i₂), T i₁ i₂| ≤ 4 * K ^ 2 := by
    intro i₂ hi₂
    have hi₂m : i₂ < m := mem_range.mp (mem_filter.mp hi₂).1
    let g1 := oS c₁ m α₁ (fun i₁ => if i₁ < i₂ then u₁ i₁ else 0)
    let g2 := fun y => u₂ i₂ * sp c₂ (rad m i₂) α₂ y
    have hre : (∑ i₁ ∈ (range m).filter (fun i₁ => i₁ < i₂), T i₁ i₂) =
        ∑ x ∈ Icc 1 N, dv g1 x * g2 (N - x) := by
      simp only [T]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_mul]
      congr 1
      simp only [dv, g1, oS, ← sum_sub_distrib, ← mul_sub, sum_filter]
      refine sum_congr rfl fun i₁ _ => ?_
      by_cases h : i₁ < i₂ <;> simp [h]
    have hg1_0 : g1 0 = 0 := by
      unfold g1 oS
      refine sum_eq_zero fun i₁ hi₁ => ?_
      have h0 : ¬ sH c₁ (rad m i₁) α₁ 0 := by
        have := hc₁ i₁ (mem_range.mp hi₁)
        unfold sH; rcases hα₁ with rfl | rfl <;> omega
      rw [spZ ha₁ h0, mul_zero]
    have hg2_0 : g2 0 = 0 := by
      unfold g2
      have h0 : ¬ sH c₂ (rad m i₂) α₂ 0 := by
        have := hc₂ i₂ hi₂m
        unfold sH; rcases hα₂ with rfl | rfl <;> omega
      rw [spZ ha₂ h0, mul_zero]
    rw [hre, sum_by_parts_S g1 g2 hg1_0 hg2_0 N]
    have hu1' : ∀ i < m, |if i < i₂ then u₁ i else 0| ≤ K := by
      intro i hi; split_ifs; exact hu₁ i hi; rwa [abs_zero]
    calc
      |∑ y ∈ Icc 1 N, g1 (N - y) * dv g2 y| ≤ ∑ y ∈ Icc 1 N, |g1 (N - y)| * |dv g2 y| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        rw [abs_mul]
      _ ≤ ∑ y ∈ Icc 1 N, K * (K * |dv (sp c₂ (rad m i₂) α₂) y|) := by
        refine sum_le_sum fun y _ => ?_
        have hd2 : dv g2 y = u₂ i₂ * dv (sp c₂ (rad m i₂) α₂) y := by
          unfold dv g2; ring
        rw [hd2, abs_mul]
        exact mul_le_mul (oneSided_bound c₁ m α₁ _ K hm hα₁ hu1' hK (N - y))
          (mul_le_mul_of_nonneg_right (hu₂ i₂ hi₂m) (abs_nonneg _))
          (by positivity) hK
      _ = K ^ 2 * ∑ y ∈ Icc 1 N, |dv (sp c₂ (rad m i₂) α₂) y| := by
        rw [mul_sum]; refine sum_congr rfl fun y _ => by ring
      _ ≤ K ^ 2 * 4 := mul_le_mul_of_nonneg_left (deriv_spike_l1 c₂ (rad m i₂) α₂ N ha₂ (radPos m i₂) (by have := hc₂ i₂ hi₂m; have := radPos m i₂; nlinarith)) (sq_nonneg K)
      _ = 4 * K ^ 2 := by ring
  have hcard : (Band.card : ℝ) ≤ 2 := by exact_mod_cast card_band_le_two m D hm
  calc
    |(∑ i₁ ∈ Band, _) + (∑ i₂ ∈ Band, _)|
        ≤ |∑ i₁ ∈ Band, _| + |∑ i₂ ∈ Band, _| := abs_add_le _ _
    _ ≤ (∑ i₁ ∈ Band, |∑ i₂ ∈ (range m).filter (fun i₂ => i₂ ≤ i₁), T i₁ i₂|) +
        (∑ i₂ ∈ Band, |∑ i₁ ∈ (range m).filter (fun i₁ => i₁ < i₂), T i₁ i₂|) := by
          linarith [abs_sum_le_sum_abs (fun i₁ => ∑ i₂ ∈ (range m).filter (fun i₂ => i₂ ≤ i₁), T i₁ i₂) Band,
            abs_sum_le_sum_abs (fun i₂ => ∑ i₁ ∈ (range m).filter (fun i₁ => i₁ < i₂), T i₁ i₂) Band]
    _ ≤ (∑ _i₁ ∈ Band, (4 * K ^ 2)) + (∑ _i₂ ∈ Band, (4 * K ^ 2)) := by
          linarith [sum_le_sum hge_bd, sum_le_sum hlt_bd]
    _ = (Band.card : ℝ) * (4 * K ^ 2) + (Band.card : ℝ) * (4 * K ^ 2) := by
          rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * (4 * K ^ 2) + 2 * (4 * K ^ 2) := by nlinarith [sq_nonneg K]
    _ = 16 * K ^ 2 := by ring
set_option maxHeartbeats 500000 in
private lemma wave2_S_bound (W m N : ℕ) (a K : ℝ) (b : ℕ → ℝ) (hm : 64 ≤ m)
    (hW : (qc m + 1) * 4 * Bb m + Bb m ≤ W)
    (ha : |a| ≤ K) (hb : ∀ i < m, |b i| ≤ K) (hK : 0 ≤ K) :
    |∑ x ∈ Icc 1 N, dv (w2 W m a b) x * w2 W m a b (N - x)| ≤
      64 * (qc m : ℝ) * K ^ 2 := by
  have hdecomp : ∀ x, w2 W m a b x =
      (∑ t ∈ range (qc m), oS (cL W m t) m 48 (fun _ => a) x) +
      (∑ t ∈ range (qc m), oS (cR W m t) m 80 b x) := by
    intro x
    unfold w2 oS p2
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => sum_add_distrib
  have hderiv : ∀ x, dv (w2 W m a b) x =
      (∑ t ∈ range (qc m), dv (oS (cL W m t) m 48 (fun _ => a)) x) +
      (∑ t ∈ range (qc m), dv (oS (cR W m t) m 80 b) x) := by
    intro x
    unfold dv
    rw [hdecomp x, hdecomp (x - 1), sum_sub_distrib, sum_sub_distrib]
    ring
  have hcross : ∀ (c₁ c₂ : ℕ → ℕ) (α₁ α₂ : ℕ) (u₁ u₂ : ℕ → ℝ),
      (α₁ = 48 ∨ α₁ = 80) → (α₂ = 48 ∨ α₂ = 80) →
      (∀ t < qc m, ∀ i < m, (α₁ + 2) * rad m i ≤ c₁ t) →
      (∀ t < qc m, ∀ i < m, (α₂ + 2) * rad m i ≤ c₂ t) →
      (∀ t < qc m, ∀ t' < qc m, t ≠ t' → 4 * Bb m ≤ Nat.dist (c₂ t) (c₂ t')) →
      (∀ i < m, |u₁ i| ≤ K) → (∀ i < m, |u₂ i| ≤ K) →
      |∑ t₁ ∈ range (qc m), ∑ t₂ ∈ range (qc m),
        ∑ x ∈ Icc 1 N, dv (oS (c₁ t₁) m α₁ u₁) x * oS (c₂ t₂) m α₂ u₂ (N - x)| ≤
      16 * (qc m : ℝ) * K ^ 2 := by
    intro c₁ c₂ α₁ α₂ u₁ u₂ hα₁ hα₂ hc₁ hc₂ hgap hu₁ hu₂
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      (∑ t₁ ∈ range (qc m), |∑ t₂ ∈ range (qc m),
          ∑ x ∈ Icc 1 N, dv (oS (c₁ t₁) m α₁ u₁) x * oS (c₂ t₂) m α₂ u₂ (N - x)|)
          ≤ ∑ _t₁ ∈ range (qc m), (16 * K ^ 2) := by
            refine sum_le_sum fun t₁ ht₁ => ?_
            let S2 := (range (qc m)).filter fun t₂ =>
              (∑ x ∈ Icc 1 N, dv (oS (c₁ t₁) m α₁ u₁) x * oS (c₂ t₂) m α₂ u₂ (N - x)) ≠ 0
            have hS2_card : S2.card ≤ 1 := by
              rw [card_le_one]
              intro s₁ hs₁ s₂ hs₂
              by_contra hne
              simp only [S2, mem_filter] at hs₁ hs₂
              have hex (s : ℕ) (hs : s < qc m)
                  (hsum : (∑ x ∈ Icc 1 N, dv (oS (c₁ t₁) m α₁ u₁) x *
                    oS (c₂ s) m α₂ u₂ (N - x)) ≠ 0) :
                  c₁ t₁ + c₂ s ≤ N + 2 * Bb m ∧ N ≤ c₁ t₁ + c₂ s := by
                have hex_x : ∃ x ∈ Icc 1 N, dv (oS (c₁ t₁) m α₁ u₁) x ≠ 0 ∧
                    oS (c₂ s) m α₂ u₂ (N - x) ≠ 0 := by
                  by_contra hall
                  push_neg at hall
                  apply hsum
                  refine sum_eq_zero fun x hx => ?_
                  by_cases h0 : dv (oS (c₁ t₁) m α₁ u₁) x = 0
                  · rw [h0, zero_mul]
                  · rw [hall x hx h0, mul_zero]
                rcases hex_x with ⟨x, hx, hd1, he2⟩
                have hx1 : ∃ i₁ ∈ range m, sH (c₁ t₁) (rad m i₁) α₁ x ∨
                    sH (c₁ t₁) (rad m i₁) α₁ (x - 1) := by
                  by_contra hall; push_neg at hall
                  apply hd1
                  simp only [dv, oS, ← sum_sub_distrib, ← mul_sub]
                  refine sum_eq_zero fun i₁ hi₁ => ?_
                  have hα1' : 1 ≤ α₁ := by rcases hα₁ with rfl | rfl <;> omega
                  rw [spZ hα1' (hall i₁ hi₁).1,
                    spZ hα1' (hall i₁ hi₁).2, sub_self, mul_zero]
                have hx2 : ∃ i₂ ∈ range m, sH (c₂ s) (rad m i₂) α₂ (N - x) := by
                  by_contra hall; push_neg at hall
                  apply he2
                  unfold oS
                  refine sum_eq_zero fun i₂ hi₂ => ?_
                  have hα2' : 1 ≤ α₂ := by rcases hα₂ with rfl | rfl <;> omega
                  rw [spZ hα2' (hall i₂ hi₂), mul_zero]
                rcases hx1 with ⟨i₁, hi₁, hh1⟩
                rcases hx2 with ⟨i₂, hi₂, hh2⟩
                have b2 := shHitBand hm (mem_range.mp hi₂) hα₂ hh2
                have hxN : x ≤ N := (mem_Icc.mp hx).2
                have hB_pos : 0 < Bb m := by unfold Bb; positivity
                rcases hh1 with h | h
                · have b1 := shHitBand hm (mem_range.mp hi₁) hα₁ h
                  omega
                · have b1 := shHitBand hm (mem_range.mp hi₁) hα₁ h
                  omega
              have h1 := hex s₁ (mem_range.mp hs₁.1) hs₁.2
              have h2 := hex s₂ (mem_range.mp hs₂.1) hs₂.2
              have hg := hgap s₁ (mem_range.mp hs₁.1) s₂ (mem_range.mp hs₂.1) hne
              unfold Nat.dist at hg
              have hB_pos : 0 < Bb m := by unfold Bb; positivity
              omega
            have hsub : (∑ t₂ ∈ range (qc m),
                  ∑ x ∈ Icc 1 N, dv (oS (c₁ t₁) m α₁ u₁) x * oS (c₂ t₂) m α₂ u₂ (N - x)) =
                ∑ t₂ ∈ S2,
                  ∑ x ∈ Icc 1 N, dv (oS (c₁ t₁) m α₁ u₁) x * oS (c₂ t₂) m α₂ u₂ (N - x) := by
              symm
              refine sum_subset (filter_subset _ _) fun t₂ ht₂ hnm => ?_
              simp only [S2, mem_filter, ht₂, true_and, not_not] at hnm
              exact hnm
            rw [hsub]
            calc
              |∑ t₂ ∈ S2, _| ≤ ∑ t₂ ∈ S2,
                  |∑ x ∈ Icc 1 N, dv (oS (c₁ t₁) m α₁ u₁) x * oS (c₂ t₂) m α₂ u₂ (N - x)| :=
                abs_sum_le_sum_abs _ _
              _ ≤ ∑ _t₂ ∈ S2, (16 * K ^ 2) := sum_le_sum fun t₂ ht₂ =>
                oneSided_S_bound (c₁ t₁) (c₂ t₂) m α₁ α₂ N u₁ u₂ K hm hα₁ hα₂
                  (hc₁ t₁ (mem_range.mp ht₁)) (hc₂ t₂ (mem_range.mp (mem_filter.mp ht₂).1))
                  hu₁ hu₂ hK
              _ = (S2.card : ℝ) * (16 * K ^ 2) := by rw [sum_const, nsmul_eq_mul]
              _ ≤ 1 * (16 * K ^ 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hS2_card) (by positivity)
              _ = 16 * K ^ 2 := by ring
      _ = 16 * (qc m : ℝ) * K ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hcL_ok : ∀ t < qc m, ∀ i < m, (48 + 2) * rad m i ≤ cL W m t := by
    intro t ht i hi
    have hbr := rLeB m i hm hi
    have : (t + 1) * 4 * Bb m + Bb m ≤ W := by nlinarith
    unfold cL; omega
  have hcR_ok : ∀ t < qc m, ∀ i < m, (80 + 2) * rad m i ≤ cR W m t := by
    intro t ht i hi
    have hbr := rLeB m i hm hi
    have : (t + 1) * 4 * Bb m + Bb m ≤ W := by nlinarith
    unfold cR; omega
  have hgapL : ∀ t < qc m, ∀ t' < qc m, t ≠ t' → 4 * Bb m ≤ Nat.dist (cL W m t) (cL W m t') := by
    intro t ht t' ht' hne
    have h1 : (t + 1) * 4 * Bb m + Bb m ≤ W := by nlinarith
    have h2 : (t' + 1) * 4 * Bb m + Bb m ≤ W := by nlinarith
    unfold cL Nat.dist
    rcases lt_or_gt_of_ne hne with h | h
    · have : (t + 1) * 4 * Bb m + 4 * Bb m ≤ (t' + 1) * 4 * Bb m := by
        have : t + 1 + 1 ≤ t' + 1 := by omega
        nlinarith
      omega
    · have : (t' + 1) * 4 * Bb m + 4 * Bb m ≤ (t + 1) * 4 * Bb m := by
        have : t' + 1 + 1 ≤ t + 1 := by omega
        nlinarith
      omega
  have hgapR : ∀ t < qc m, ∀ t' < qc m, t ≠ t' → 4 * Bb m ≤ Nat.dist (cR W m t) (cR W m t') := by
    intro t ht t' ht' hne
    unfold cR Nat.dist
    rcases lt_or_gt_of_ne hne with h | h
    · have : (t + 1) * 4 * Bb m + 4 * Bb m ≤ (t' + 1) * 4 * Bb m := by
        have : t + 1 + 1 ≤ t' + 1 := by omega
        nlinarith
      omega
    · have : (t' + 1) * 4 * Bb m + 4 * Bb m ≤ (t + 1) * 4 * Bb m := by
        have : t' + 1 + 1 ≤ t + 1 := by omega
        nlinarith
      omega
  have h4split : (∑ x ∈ Icc 1 N, dv (w2 W m a b) x * w2 W m a b (N - x)) =
      (∑ t₁ ∈ range (qc m), ∑ t₂ ∈ range (qc m),
        ∑ x ∈ Icc 1 N, dv (oS (cL W m t₁) m 48 (fun _ => a)) x *
          oS (cL W m t₂) m 48 (fun _ => a) (N - x)) +
      (∑ t₁ ∈ range (qc m), ∑ t₂ ∈ range (qc m),
        ∑ x ∈ Icc 1 N, dv (oS (cL W m t₁) m 48 (fun _ => a)) x *
          oS (cR W m t₂) m 80 b (N - x)) +
      (∑ t₁ ∈ range (qc m), ∑ t₂ ∈ range (qc m),
        ∑ x ∈ Icc 1 N, dv (oS (cR W m t₁) m 80 b) x *
          oS (cL W m t₂) m 48 (fun _ => a) (N - x)) +
      (∑ t₁ ∈ range (qc m), ∑ t₂ ∈ range (qc m),
        ∑ x ∈ Icc 1 N, dv (oS (cR W m t₁) m 80 b) x *
          oS (cR W m t₂) m 80 b (N - x)) := by
    have hpt : ∀ x, dv (w2 W m a b) x * w2 W m a b (N - x) =
        ((∑ t₁ ∈ range (qc m), dv (oS (cL W m t₁) m 48 (fun _ => a)) x) *
         (∑ t₂ ∈ range (qc m), oS (cL W m t₂) m 48 (fun _ => a) (N - x))) +
        ((∑ t₁ ∈ range (qc m), dv (oS (cL W m t₁) m 48 (fun _ => a)) x) *
         (∑ t₂ ∈ range (qc m), oS (cR W m t₂) m 80 b (N - x))) +
        ((∑ t₁ ∈ range (qc m), dv (oS (cR W m t₁) m 80 b) x) *
         (∑ t₂ ∈ range (qc m), oS (cL W m t₂) m 48 (fun _ => a) (N - x))) +
        ((∑ t₁ ∈ range (qc m), dv (oS (cR W m t₁) m 80 b) x) *
         (∑ t₂ ∈ range (qc m), oS (cR W m t₂) m 80 b (N - x))) := by
      intro x; rw [hderiv x, hdecomp (N - x)]; ring
    simp_rw [hpt, sum_add_distrib]
    have hswap (F G : ℕ → ℕ → ℝ) :
        (∑ x ∈ Icc 1 N, (∑ t₁ ∈ range (qc m), F t₁ x) * (∑ t₂ ∈ range (qc m), G t₂ x)) =
        ∑ t₁ ∈ range (qc m), ∑ t₂ ∈ range (qc m), ∑ x ∈ Icc 1 N, F t₁ x * G t₂ x := by
      simp_rw [sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun t₁ _ => sum_comm
    rw [hswap, hswap, hswap, hswap]
  rw [h4split]
  have bLL := hcross (cL W m) (cL W m) 48 48 (fun _ => a) (fun _ => a)
    (Or.inl rfl) (Or.inl rfl) hcL_ok hcL_ok hgapL (fun _ _ => ha) (fun _ _ => ha)
  have bLR := hcross (cL W m) (cR W m) 48 80 (fun _ => a) b
    (Or.inl rfl) (Or.inr rfl) hcL_ok hcR_ok hgapR (fun _ _ => ha) hb
  have bRL := hcross (cR W m) (cL W m) 80 48 b (fun _ => a)
    (Or.inr rfl) (Or.inl rfl) hcR_ok hcL_ok hgapL hb (fun _ _ => ha)
  have bRR := hcross (cR W m) (cR W m) 80 80 b b
    (Or.inr rfl) (Or.inr rfl) hcR_ok hcR_ok hgapR hb hb
  have htri : ∀ x1 x2 x3 x4 : ℝ, |x1 + x2 + x3 + x4| ≤ |x1| + |x2| + |x3| + |x4| := fun x1 x2 x3 x4 => by
    linarith [abs_add_le (x1 + x2 + x3) x4, abs_add_le (x1 + x2) x3, abs_add_le x1 x2]
  exact (htri _ _ _ _).trans (by linarith [bLL, bLR, bRL, bRR])
private def mk (k : ℕ) : ℕ := 64 * 2 ^ k
private def Nk (k : ℕ) : ℕ := 2 ^ (12 * mk k)
private def Wk (k : ℕ) : ℕ := Nk k / 2
private def Dk (k : ℕ) : ℕ := Nk k / 256
private lemma mk_ge64 (k : ℕ) : 64 ≤ mk k := by
  unfold mk; have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide); omega
private lemma mk_even (k : ℕ) : mk k % 2 = 0 := by unfold mk; omega
private lemma Nk_succ (k : ℕ) : Nk (k + 1) = Nk k * Nk k := by
  unfold Nk mk
  rw [← pow_add, pow_succ]
  congr 1; omega
private lemma Nk_pos (k : ℕ) : 0 < Nk k := by unfold Nk; positivity
private lemma Nk_ge256 (k : ℕ) : 256 ≤ Nk k := by
  unfold Nk
  have : 12 * mk k ≥ 8 := by have := mk_ge64 k; omega
  have h1 : 2 ^ 8 ≤ 2 ^ (12 * mk k) := Nat.pow_le_pow_right (by decide) this
  omega
private lemma Nk_ge16 (k : ℕ) : 16 ≤ Nk k := by have := Nk_ge256 k; omega
private lemma Nk_div256 (k : ℕ) : Nk k = 256 * Dk k := by
  unfold Dk Nk
  have hd : 256 ∣ 2 ^ (12 * mk k) := by
    have := mk_ge64 k
    exact pow_dvd_pow 2 (by omega : 8 ≤ 12 * mk k)
  exact (Nat.mul_div_cancel' hd).symm
private lemma Nk_div2 (k : ℕ) : Nk k = 2 * Wk k := by
  unfold Wk Nk
  have hd : 2 ∣ 2 ^ (12 * mk k) := dvd_pow_self 2 (by have := mk_ge64 k; omega)
  exact (Nat.mul_div_cancel' hd).symm
private lemma Nk_room (k : ℕ) :
    (qc (mk k) + 1) * 4 * Bb (mk k) + Bb (mk k) ≤ Dk k := by
  simpa [Dk, Nk] using blockRoom (mk k) (mk_ge64 k)
private lemma Nk_le_next (k : ℕ) : 256 * Nk k ≤ Nk (k + 1) := by
  rw [Nk_succ]
  have h0 : 256 ≤ Nk k := by
    unfold Nk
    have := mk_ge64 k
    have : 2 ^ 8 ≤ 2 ^ (12 * mk k) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact Nat.mul_le_mul_right (Nk k) h0
private lemma Nk_sq_le (k₁ k₂ : ℕ) (h : k₁ < k₂) : Nk k₁ * Nk k₁ ≤ Nk k₂ := by
  have h1 : k₁ + 1 ≤ k₂ := h
  rw [← Nk_succ]
  clear h
  induction k₂, h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have := Nk_le_next j
    omega
private lemma Nk_gt_idx (k : ℕ) : k + 1 < Wk k - Dk k := by
  have h256 := Nk_div256 k
  have h2 := Nk_div2 k
  have hlt : 12 * mk k < Nk k := by unfold Nk; exact Nat.lt_two_pow_self
  have hmk : k < mk k := by
    unfold mk
    have : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  omega
private def bk (k : ℕ) (j : ℕ) : ℝ :=
  if j % 2 = 0 then (Real.log (Nk k : ℝ)) ^ 2 else -((Real.log (Nk k : ℝ)) ^ 2)
private lemma pref_bk (k r : ℕ) :
    pref (bk k) r = if r % 2 = 0 then 0 else (Real.log (Nk k : ℝ)) ^ 2 := by
  induction r with
  | zero => simp [pref]
  | succ r ih =>
    rw [pref, sum_range_succ, ← pref, ih, bk]
    by_cases hr : r % 2 = 0
    · rw [ite_eq_left hr, ite_eq_left hr, ite_eq_right (by omega : ¬ (r + 1) % 2 = 0)]; ring
    · rw [ite_eq_right hr, ite_eq_right hr, ite_eq_left (by omega : (r + 1) % 2 = 0)]; ring
private lemma pref_bk_end (k : ℕ) : pref (bk k) (mk k) = 0 := by
  rw [pref_bk, ite_eq_left (mk_even k)]
private lemma pref_bk_bound (k r : ℕ) : |pref (bk k) r| ≤ (Real.log (Nk k : ℝ)) ^ 2 := by
  rw [pref_bk]
  split_ifs
  · rw [abs_zero]; positivity
  · rw [abs_of_nonneg (sq_nonneg _)]
private def vk (k : ℕ) : ℕ → ℝ :=
  Classical.choose (tune2 (mk k) (mk_ge64 k) (pref (bk k)) (fun i _ => pref_bk_bound k i))
private lemma vk_spec (k : ℕ) :
    (∀ i < mk k, |vk k i| ≤ 256 * Real.sqrt (Nk k : ℝ)) ∧
    (∀ i < mk k, (qc (mk k) : ℝ) * (2 * Real.sqrt (Nk k : ℝ) * vk k i * m0 (rad (mk k) i)) =
      64 * (rad (mk k) i : ℝ) * (Nk k : ℝ) * pref (bk k) i) :=
  Classical.choose_spec (tune2 (mk k) (mk_ge64 k) (pref (bk k)) (fun i _ => pref_bk_bound k i))
private def fk (k : ℕ) (x : ℕ) : ℝ :=
  w2 (Wk k) (mk k) (Real.sqrt (Nk k : ℝ)) (vk k) x
private lemma fkS (k x : ℕ) (hx : x ≤ Wk k - Dk k ∨ Wk k + Dk k ≤ x) : fk k x = 0 := by
  have h256 := Nk_div256 k
  have h2 := Nk_div2 k
  have hrm := Nk_room k
  exact wave2_support (Wk k) (mk k) _ _ (mk_ge64 k) (by omega) (Dk k) hrm x hx
private lemma fk_zero (k : ℕ) : fk k 0 = 0 := by
  have h256 := Nk_div256 k; have h2 := Nk_div2 k
  exact fkS k 0 (Or.inl (by omega))
private lemma fk_bound (k x : ℕ) : |fk k x| ≤ 256 * Real.sqrt (Nk k : ℝ) := by
  have h256 := Nk_div256 k; have h2 := Nk_div2 k; have hrm := Nk_room k
  have ha : |Real.sqrt (Nk k : ℝ)| ≤ 256 * Real.sqrt (Nk k : ℝ) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith [Real.sqrt_nonneg (Nk k : ℝ)]
  exact wave2_bound (Wk k) (mk k) _ (256 * Real.sqrt (Nk k : ℝ)) (vk k)
    (mk_ge64 k) (by omega) ha (vk_spec k).1 x
private lemma fk_lip (k x : ℕ) : |dv (fk k) x| ≤ 1 := by
  have h256 := Nk_div256 k; have h2 := Nk_div2 k; have hrm := Nk_room k
  have ha : |Real.sqrt (Nk k : ℝ)| ≤ 256 * Real.sqrt (Nk k : ℝ) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith [Real.sqrt_nonneg (Nk k : ℝ)]
  refine wave2Lip (Wk k) (mk k) _ (256 * Real.sqrt (Nk k : ℝ)) (vk k)
    (mk_ge64 k) (by omega) ha (vk_spec k).1 (fun i hi => ?_) x
  have hN : (Nk k : ℝ) = (2 : ℝ) ^ (12 * mk k) := by simp [Nk]
  have hs : Real.sqrt (Nk k : ℝ) = (2 : ℝ) ^ (6 * mk k) := by
    rw [hN, show 12 * mk k = 6 * mk k * 2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
  rw [hs, rad, Nat.cast_pow, Nat.cast_ofNat]
  have h1 : 4 * (256 * (2 : ℝ) ^ (6 * mk k)) = (2 : ℝ) ^ (10 + 6 * mk k) := by
    rw [pow_add]; ring
  rw [h1]
  have hmk := mk_ge64 k
  exact pow_le_pow_right₀ (by norm_num) (by omega)
private lemma fkDS (k x : ℕ) (hx : x ≤ Wk k - Dk k ∨ Wk k + Dk k + 1 ≤ x) :
    dv (fk k) x = 0 := by
  unfold dv
  rcases hx with h | h
  · rw [fkS k x (Or.inl h), fkS k (x - 1) (Or.inl (by omega)), sub_self]
  · rw [fkS k x (Or.inr (by omega)), fkS k (x - 1) (Or.inr (by omega)), sub_self]
private lemma fk_realize (k j : ℕ) (hj : j < mk k) :
    (∑ x ∈ Ico 1 (Nk k), df (fk k) (2 ^ (8 * mk k + j)) x *
        df (fk k) (2 ^ (8 * mk k + j)) (Nk k - x)) /
      (((2 ^ (8 * mk k + j) : ℕ) : ℝ) * (Nk k : ℝ)) = bk k j := by
  have h256 := Nk_div256 k; have h2 := Nk_div2 k; have hrm := Nk_room k
  have hmk := mk_ge64 k
  have hcov (t : ℕ) (ht : 2 ^ t ≤ Bb (mk k)) :
      cov (Wk k) (fk k) (2 ^ t) = (2 : ℝ) ^ t * (Nk k : ℝ) / 2 * extP (mk k) (bk k) t := by
    unfold fk
    rw [covWave2 (Wk k) (mk k) _ _ hmk (by omega) (2 ^ t) (Or.inr ⟨t, rfl⟩) ht]
    have indexEq (i : ℕ) (h : 2 ^ t = 128 * rad (mk k) i) : t = 8 * mk k + i := by
      rw [radH (mk k) i hmk] at h
      exact Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) h
    by_cases hband : 8 * mk k ≤ t ∧ t < 9 * mk k
    · have hi : t - 8 * mk k < mk k := by omega
      have hpow : 2 ^ t = 128 * rad (mk k) (t - 8 * mk k) := by
        rw [radH (mk k) (t - 8 * mk k) hmk, Nat.add_sub_of_le hband.1]
      have hr : (2 : ℝ) ^ t = 128 * (rad (mk k) (t - 8 * mk k) : ℝ) := by exact_mod_cast hpow
      unfold extP
      rw [ite_eq_left hband, sum_eq_single (t - 8 * mk k)]
      · rw [ite_eq_left hpow, (vk_spec k).2 _ hi, hr]; ring
      · intro i _ hne
        refine ite_eq_right fun heq => by have := indexEq i heq; omega
      · intro h; exact (h (mem_range.mpr hi)).elim
    · unfold extP
      rw [ite_eq_right hband, mul_zero]
      rw [sum_eq_zero, mul_zero]
      intro i hi
      refine ite_eq_right fun heq => by
        have h1 := indexEq i heq; have h2' := mem_range.mp hi; omega
  have hcov0 : cov (Wk k) (fk k) 0 = 0 := by
    unfold fk
    rw [covWave2 (Wk k) (mk k) _ _ hmk (by omega) 0 (Or.inl rfl) (by positivity)]
    rw [sum_eq_zero, mul_zero]
    intro i _
    refine ite_eq_right ?_
    rw [radH (mk k) i hmk]
    exact (pow_pos (by decide : 0 < (2 : ℕ)) (8 * mk k + i)).ne
  have hconv := conv (Wk k) (fk k) (fk_zero k) (2 ^ (8 * mk k + j))
  rw [← h2] at hconv
  have hle1 : 2 ^ (8 * mk k + j) ≤ Bb (mk k) := by
    unfold Bb; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hle2 : 2 ^ (8 * mk k + j + 1) ≤ Bb (mk k) := by
    unfold Bb; exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [hcov0, show 2 * 2 ^ (8 * mk k + j) = 2 ^ (8 * mk k + j + 1) by rw [pow_succ, mul_comm],
    hcov _ hle1, hcov _ hle2] at hconv
  rw [hconv]
  have hstep := extStep (mk k) (8 * mk k + j) (bk k) (pref_bk_end k)
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left] at hstep
  have hden : ((2 ^ (8 * mk k + j) : ℕ) : ℝ) * (Nk k : ℝ) ≠ 0 := by
    have := Nk_pos k; positivity
  rw [div_eq_iff hden, ← hstep, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  ring
private def fg (x : ℕ) : ℝ := ∑ k ∈ range (x + 1), fk k x
private def ag (x : ℕ) : ℝ := dv fg x
private lemma fglob_eq_sum (M x : ℕ) (hx : x ≤ M) :
    fg x = ∑ k ∈ range M, fk k x := by
  unfold fg
  by_cases hM : M ≤ x + 1
  · rcases show M = x ∨ M = x + 1 by omega with hMx | hMx
    · subst hMx
      rw [sum_range_succ]
      have h0 : fk M M = 0 := fkS M M (Or.inl (by have := Nk_gt_idx M; omega))
      linarith
    · subst hMx; rfl
  · refine sum_subset (range_mono (by omega)) fun k hk hnm => ?_
    simp only [mem_range] at hk hnm
    exact fkS k x (Or.inl (by have := Nk_gt_idx k; omega))
private lemma aglob_eq_sum (M x : ℕ) (hx : x ≤ M) :
    ag x = ∑ k ∈ range M, dv (fk k) x := by
  unfold ag dv
  rw [fglob_eq_sum M x hx, fglob_eq_sum M (x - 1) (by omega), ← sum_sub_distrib]
private lemma aglob_bound (x : ℕ) : |ag x| ≤ 1 := by
  rw [aglob_eq_sum (x + 1) x (by omega)]
  by_cases hex : ∃ k ∈ range (x + 1), dv (fk k) x ≠ 0
  · rcases hex with ⟨k, hk, hne⟩
    have heq : (∑ j ∈ range (x + 1), dv (fk j) x) = dv (fk k) x := by
      refine sum_eq_single_of_mem k hk fun j _ hjk => ?_
      have h256k := Nk_div256 k; have h2k := Nk_div2 k
      have h256j := Nk_div256 j; have h2j := Nk_div2 j
      have hkx : Wk k - Dk k < x ∧ x < Wk k + Dk k + 1 := by
        by_contra hbad
        exact hne (fkDS k x (by omega))
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hsq := Nk_sq_le j k hlt
        have hj256 := Nk_ge256 j
        have : 256 * Nk j ≤ Nk k := by nlinarith
        exact fkDS j x (Or.inr (by omega))
      · have hsq := Nk_sq_le k j hgt
        have hk256 := Nk_ge256 k
        have : 256 * Nk k ≤ Nk j := by nlinarith
        exact fkDS j x (Or.inl (by omega))
    rw [heq]
    exact fk_lip k x
  · push_neg at hex
    rw [sum_eq_zero hex, abs_zero]; norm_num
private lemma fglob_zero : fg 0 = 0 := by
  rw [fglob_eq_sum 0 0 le_rfl]; simp
private lemma exists_shell_above (N : ℕ) : ∃ K : ℕ, N < Wk K - Dk K :=
  ⟨N, by have := Nk_gt_idx N; omega⟩
private lemma shell_energy_bound (k N h : ℕ) (hN : 16 ≤ N) (h1 : 1 ≤ h) (hh : h ≤ N)
    (hactive : Wk k - Dk k ≤ N) :
    (∑ x ∈ Icc 1 (2 * N), (∑ j ∈ Ioc (x - h) (min x N), dv (fk k) j) ^ 2) ≤
      (10 : ℝ) ^ 14 * (h : ℝ) * (Nk k : ℝ) * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2 := by
  have h256 := Nk_div256 k; have h2 := Nk_div2 k; have hrm := Nk_room k
  have hmk := mk_ge64 k
  have hNk_le : Nk k ≤ 3 * N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast h1
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (N : ℝ) / (h : ℝ)) := by
    refine (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]).trans ?_
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hh_pos]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by norm_num)
  have hlog2_ge : (1 / 4 : ℝ) ≤ (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hlog_ge 2
    linarith
  have hsplit : (∑ x ∈ Icc 1 (2 * N), (∑ j ∈ Ioc (x - h) (min x N), dv (fk k) j) ^ 2) =
      (∑ x ∈ Icc 1 N, (df (fk k) h x) ^ 2) +
      (∑ x ∈ Icc (N + 1) (2 * N), (∑ j ∈ Ioc (x - h) (min x N), dv (fk k) j) ^ 2) := by
    have hunion : Icc 1 (2 * N) = Icc 1 N ∪ Icc (N + 1) (2 * N) := by
      ext x; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 N) (Icc (N + 1) (2 * N)) := by
      rw [disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
    rw [hunion, sum_union hdisj]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    rw [min_eq_left (mem_Icc.mp hx).2, dSum]
  rw [hsplit]
  have hpart2 : (∑ x ∈ Icc (N + 1) (2 * N), (∑ j ∈ Ioc (x - h) (min x N), dv (fk k) j) ^ 2) ≤
      (512 : ℝ) ^ 2 * (h : ℝ) * (Nk k : ℝ) := by
    let Tail := Icc (N + 1) (min (2 * N) (N + h))
    have hsub : (∑ x ∈ Icc (N + 1) (2 * N), (∑ j ∈ Ioc (x - h) (min x N), dv (fk k) j) ^ 2) =
        ∑ x ∈ Tail, (∑ j ∈ Ioc (x - h) (min x N), dv (fk k) j) ^ 2 := by
      symm
      refine sum_subset (fun x hx => by simp only [Tail, mem_Icc] at hx ⊢; omega) ?_
      intro x hx hnm
      simp only [Tail, mem_Icc] at hx hnm
      have hge : N ≤ x - h := by omega
      have hempty : Ioc (x - h) (min x N) = ∅ := by
        ext j; simp only [mem_Ioc, notMem_empty, iff_false]; omega
      rw [hempty, sum_empty]; norm_num
    rw [hsub]
    have hterm : ∀ x ∈ Tail, (∑ j ∈ Ioc (x - h) (min x N), dv (fk k) j) ^ 2 ≤
        (512 : ℝ) ^ 2 * (Nk k : ℝ) := by
      intro x hx
      simp only [Tail, mem_Icc] at hx
      rw [min_eq_right (by omega : N ≤ x)]
      by_cases hle : x - h ≤ N
      · have he := sum_Ioc_consecutive (dv (fk k)) (Nat.zero_le (x - h)) hle
        rw [partSum, partSum] at he
        have hval : (∑ j ∈ Ioc (x - h) N, dv (fk k) j) = fk k N - fk k (x - h) := by linarith
        rw [hval]
        have habs : |fk k N - fk k (x - h)| ≤ 512 * Real.sqrt (Nk k : ℝ) := by
          have h1 := fk_bound k N
          have h2 := fk_bound k (x - h)
          calc |fk k N - fk k (x - h)| ≤ |fk k N| + |fk k (x - h)| := abs_sub _ _
            _ ≤ 512 * Real.sqrt (Nk k : ℝ) := by linarith
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
        exact hsq
      · have hempty : Ioc (x - h) N = ∅ := by
          ext j; simp only [mem_Ioc, notMem_empty, iff_false]; omega
        rw [hempty, sum_empty, zero_pow (by decide)]; positivity
    have hTail_card : (Tail.card : ℝ) ≤ (h : ℝ) := by
      have : Tail.card ≤ h := by dsimp only [Tail]; rw [Nat.card_Icc]; omega
      exact_mod_cast this
    calc
      _ ≤ ∑ _x ∈ Tail, ((512 : ℝ) ^ 2 * (Nk k : ℝ)) := sum_le_sum hterm
      _ = (Tail.card : ℝ) * ((512 : ℝ) ^ 2 * (Nk k : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (h : ℝ) * ((512 : ℝ) ^ 2 * (Nk k : ℝ)) :=
          mul_le_mul_of_nonneg_right hTail_card (by positivity)
      _ = (512 : ℝ) ^ 2 * (h : ℝ) * (Nk k : ℝ) := by ring
  have hpart1 : (∑ x ∈ Icc 1 N, (df (fk k) h x) ^ 2) ≤
      (10 : ℝ) ^ 13 * (h : ℝ) * (Nk k : ℝ) * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2 := by
    have ha : |Real.sqrt (Nk k : ℝ)| ≤ 256 * Real.sqrt (Nk k : ℝ) := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith [Real.sqrt_nonneg (Nk k : ℝ)]
    have hwe := wave2Energy (Wk k) (mk k) N h (Real.sqrt (Nk k : ℝ)) (256 * Real.sqrt (Nk k : ℝ))
      (vk k) hmk (by omega) ha (vk_spec k).1
    have hK2 : (256 * Real.sqrt (Nk k : ℝ)) ^ 2 = (256 : ℝ) ^ 2 * (Nk k : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hK2] at hwe
    obtain ⟨sumH, sumR⟩ := scaleSum (mk k) h hmk
    have hqb := qcB (mk k) hmk
    have hq_le_2 : (qc (mk k) : ℝ) ≤ (Real.log (Nk k : ℝ)) ^ 2 + 1 := by
      have := Nat.ceil_lt_add_one (sq_nonneg (Real.log (Nk k : ℝ)))
      exact this.le
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (Nk k : ℝ) := by
      have h16 : (16 : ℝ) ≤ (Nk k : ℝ) := by exact_mod_cast Nk_ge16 k
      have hexp : Real.exp 1 < (Nk k : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h16
      rw [← Real.log_exp 1]
      exact (Real.log_lt_log (Real.exp_pos 1) hexp).le
    have hq_le_2log : (qc (mk k) : ℝ) ≤ 2 * (Real.log (Nk k : ℝ)) ^ 2 := by
      nlinarith
    by_cases hs : (h : ℝ) ≤ (2 : ℝ) ^ (10 * mk k)
    · have hratio : (2 : ℝ) ^ (2 * mk k) / 3 ≤ 2 * (N : ℝ) / (h : ℝ) := by
        have hNk_r : (Nk k : ℝ) = (2 : ℝ) ^ (12 * mk k) := by simp [Nk]
        have h3N : (Nk k : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hNk_le
        rw [div_le_div_iff₀ (by norm_num) hh_pos]
        calc
          (2 : ℝ) ^ (2 * mk k) * (h : ℝ) ≤ (2 : ℝ) ^ (2 * mk k) * (2 : ℝ) ^ (10 * mk k) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
          _ = (Nk k : ℝ) := by rw [← pow_add, show 2 * mk k + 10 * mk k = 12 * mk k by omega, hNk_r]
          _ ≤ 2 * (N : ℝ) * 3 := by linarith
      have h2m_ge : (2 : ℝ) ^ (mk k) ≤ (2 : ℝ) ^ (2 * mk k) / 3 := by
        have : (3 : ℝ) ≤ (2 : ℝ) ^ (mk k) := by
          have : 3 ≤ 2 ^ (mk k) := by
            have : 2 ^ 2 ≤ 2 ^ (mk k) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          exact_mod_cast this
        rw [le_div_iff₀ (by norm_num)]
        calc (2 : ℝ) ^ (mk k) * 3 ≤ (2 : ℝ) ^ (mk k) * (2 : ℝ) ^ (mk k) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = (2 : ℝ) ^ (2 * mk k) := by rw [← pow_add, show mk k + mk k = 2 * mk k by omega]
      have hlog_cmp : Real.log (Nk k : ℝ) ≤ 12 * Real.log (2 * (N : ℝ) / (h : ℝ)) := by
        have he : Real.log (Nk k : ℝ) = 12 * Real.log ((2 : ℝ) ^ (mk k)) := by
          have hNk_r : (Nk k : ℝ) = (2 : ℝ) ^ (12 * mk k) := by simp [Nk]
          rw [hNk_r, Real.log_pow, Real.log_pow]; push_cast; ring
        rw [he]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (h2m_ge.trans hratio)) (by norm_num)
      have hlog_sq : (Real.log (Nk k : ℝ)) ^ 2 ≤ 144 * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2 := by
        have := pow_le_pow_left₀ (by linarith) hlog_cmp 2
        linarith
      have hq_bd : (qc (mk k) : ℝ) ≤ 288 * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2 := by linarith
      refine hwe.trans ?_
      calc
        2048 * (qc (mk k) : ℝ) * ((256 : ℝ) ^ 2 * (Nk k : ℝ)) *
            (∑ i ∈ range (mk k), ((min h (rad (mk k) i) : ℕ) : ℝ) ^ 2 / (rad (mk k) i : ℝ))
            ≤ 2048 * (qc (mk k) : ℝ) * ((256 : ℝ) ^ 2 * (Nk k : ℝ)) * (4 * (h : ℝ)) :=
              mul_le_mul_of_nonneg_left sumH (by positivity)
        _ ≤ 2048 * (288 * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2) * ((256 : ℝ) ^ 2 * (Nk k : ℝ)) * (4 * (h : ℝ)) := by
              gcongr
        _ ≤ (10 : ℝ) ^ 13 * (h : ℝ) * (Nk k : ℝ) * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2 := by
              have hnn : 0 ≤ (h : ℝ) * (Nk k : ℝ) * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2 := by positivity
              linarith
    · have hhr : (qc (mk k) : ℝ) * (rad (mk k) (mk k) : ℝ) ≤ (h : ℝ) := by
        have hq2m : (qc (mk k) : ℝ) ≤ (2 : ℝ) ^ (mk k) := by exact_mod_cast hqb.2.2.2
        have hr9m : (rad (mk k) (mk k) : ℝ) ≤ (2 : ℝ) ^ (9 * mk k) := by
          rw [rad, Nat.cast_pow, Nat.cast_ofNat]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        calc
          (qc (mk k) : ℝ) * (rad (mk k) (mk k) : ℝ)
              ≤ (2 : ℝ) ^ (mk k) * (2 : ℝ) ^ (9 * mk k) := mul_le_mul hq2m hr9m (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (10 * mk k) := by rw [← pow_add, show mk k + 9 * mk k = 10 * mk k by omega]
          _ ≤ (h : ℝ) := le_of_not_ge hs
      refine hwe.trans ?_
      calc
        2048 * (qc (mk k) : ℝ) * ((256 : ℝ) ^ 2 * (Nk k : ℝ)) *
            (∑ i ∈ range (mk k), ((min h (rad (mk k) i) : ℕ) : ℝ) ^ 2 / (rad (mk k) i : ℝ))
            ≤ 2048 * (qc (mk k) : ℝ) * ((256 : ℝ) ^ 2 * (Nk k : ℝ)) * (rad (mk k) (mk k) : ℝ) :=
              mul_le_mul_of_nonneg_left sumR (by positivity)
        _ = 2048 * (256 : ℝ) ^ 2 * (Nk k : ℝ) * ((qc (mk k) : ℝ) * (rad (mk k) (mk k) : ℝ)) := by ring
        _ ≤ 2048 * (256 : ℝ) ^ 2 * (Nk k : ℝ) * (h : ℝ) :=
              mul_le_mul_of_nonneg_left hhr (by positivity)
        _ ≤ (10 : ℝ) ^ 13 * (h : ℝ) * (Nk k : ℝ) * (1 / 4 : ℝ) := by
              have hnn : 0 ≤ (h : ℝ) * (Nk k : ℝ) := by positivity
              linarith
        _ ≤ (10 : ℝ) ^ 13 * (h : ℝ) * (Nk k : ℝ) * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2 :=
              mul_le_mul_of_nonneg_left hlog2_ge (by positivity)
  have hpart2' : (512 : ℝ) ^ 2 * (h : ℝ) * (Nk k : ℝ) ≤
      (10 : ℝ) ^ 13 * (h : ℝ) * (Nk k : ℝ) * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2 := by
    have h1 : (512 : ℝ) ^ 2 * (h : ℝ) * (Nk k : ℝ) ≤ (10 : ℝ) ^ 13 * (h : ℝ) * (Nk k : ℝ) * (1 / 4 : ℝ) := by
      have hnn : 0 ≤ (h : ℝ) * (Nk k : ℝ) := by positivity
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hlog2_ge (by positivity))
  have hnn : 0 ≤ (h : ℝ) * (Nk k : ℝ) * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2 := by positivity
  linarith
private lemma aglob_energy (N : ℕ) (hN : 16 ≤ N) :
    ∀ h : ℕ, 1 ≤ h → h ≤ N →
      (∑ x ∈ Icc 1 (2 * N), (∑ j ∈ Ioc (x - h) (min x N), ag j) ^ 2) ≤
        (10 : ℝ) ^ 16 * (h : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2 := by
  intro h h1 hh
  let K := Nat.find (exists_shell_above N)
  have hK_spec : N < Wk K - Dk K := Nat.find_spec (exists_shell_above N)
  have hK_min : ∀ k < K, Wk k - Dk k ≤ N := fun k hk =>
    le_of_not_gt (Nat.find_min (exists_shell_above N) hk)
  have hD_eq : ∀ x ∈ Icc 1 (2 * N),
      (∑ j ∈ Ioc (x - h) (min x N), ag j) =
      ∑ k ∈ range K, ∑ j ∈ Ioc (x - h) (min x N), dv (fk k) j := by
    intro x _
    have hpt : ∀ j ∈ Ioc (x - h) (min x N), ag j = ∑ k ∈ range K, dv (fk k) j := by
      intro j hj
      have hjN : j ≤ N := (mem_Ioc.mp hj).2.trans (min_le_right _ _)
      rw [aglob_eq_sum (max K (N + 1)) j (hjN.trans (le_trans (Nat.le_succ N) (le_max_right _ _)))]
      symm
      refine sum_subset (range_mono (le_max_left _ _)) fun k hk hnm => ?_
      simp only [mem_range] at hk hnm
      have hge : K ≤ k := by omega
      have hle : Wk K - Dk K ≤ Wk k - Dk k := by
        rcases eq_or_lt_of_le hge with rfl | hlt
        · exact le_rfl
        · have hsq := Nk_sq_le K k hlt
          have h256K := Nk_ge256 K
          have : 256 * Nk K ≤ Nk k := by nlinarith
          have := Nk_div256 K; have := Nk_div2 K
          have := Nk_div256 k; have := Nk_div2 k
          omega
      exact fkDS k j (Or.inl (by omega))
    rw [sum_congr rfl hpt, sum_comm]
  by_cases hK0 : K = 0
  · have hzero : (∑ x ∈ Icc 1 (2 * N), (∑ j ∈ Ioc (x - h) (min x N), ag j) ^ 2) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rw [hD_eq x hx, hK0, range_zero, sum_empty, zero_pow (by decide)]
    rw [hzero]; positivity
  · set k0 := K - 1
    have hK_eq : K = k0 + 1 := by omega
    have hwcs : ∀ d : ℕ → ℝ,
        (∑ k ∈ range K, d k) ^ 2 ≤ 2 * ∑ k ∈ range K, (2 : ℝ) ^ (k0 - k) * (d k) ^ 2 := by
      intro d
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range K)
        (fun k => (1 / (2 : ℝ) ^ (k0 - k)).sqrt)
        (fun k => ((2 : ℝ) ^ (k0 - k)).sqrt * d k)
      have hprod : (∑ k ∈ range K, (1 / (2 : ℝ) ^ (k0 - k)).sqrt * (((2 : ℝ) ^ (k0 - k)).sqrt * d k)) =
          ∑ k ∈ range K, d k := by
        refine sum_congr rfl fun k _ => ?_
        have hp : 0 < (2 : ℝ) ^ (k0 - k) := by positivity
        rw [← mul_assoc, ← Real.sqrt_mul (by positivity), one_div_mul_cancel hp.ne',
          Real.sqrt_one, one_mul]
      have hsum_w : (∑ k ∈ range K, ((1 / (2 : ℝ) ^ (k0 - k)).sqrt) ^ 2) ≤ 2 := by
        have hsq : ∀ k ∈ range K, ((1 / (2 : ℝ) ^ (k0 - k)).sqrt) ^ 2 = (1 / 2 : ℝ) ^ (k0 - k) := by
          intro k _
          rw [Real.sq_sqrt (by positivity), one_div, ← inv_pow, one_div]
        rw [sum_congr rfl hsq]
        have hrev : (∑ k ∈ range (k0 + 1), (1 / 2 : ℝ) ^ (k0 - k)) =
            ∑ j ∈ range (k0 + 1), (1 / 2 : ℝ) ^ j := by
          refine sum_bij (fun k _ => k0 - k) ?_ ?_ ?_ ?_
          · intro k hk; exact mem_range.mpr (by have := mem_range.mp hk; omega)
          · intro a ha b hb heq; have := mem_range.mp ha; have := mem_range.mp hb; omega
          · intro j hj; have := mem_range.mp hj; exact ⟨k0 - j, mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        rw [hK_eq, hrev, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k0 + 1) := by positivity
        have heq : ((1 / 2 : ℝ) ^ (k0 + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (k0 + 1) := by ring
        linarith
      have hsum_d : (∑ k ∈ range K, (((2 : ℝ) ^ (k0 - k)).sqrt * d k) ^ 2) =
          ∑ k ∈ range K, (2 : ℝ) ^ (k0 - k) * (d k) ^ 2 := by
        refine sum_congr rfl fun k _ => ?_
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [hprod, hsum_d] at hcs
      have hnn : 0 ≤ ∑ k ∈ range K, (2 : ℝ) ^ (k0 - k) * (d k) ^ 2 :=
        sum_nonneg fun k _ => by positivity
      nlinarith
    have hsum_Nk : (∑ k ∈ range K, (2 : ℝ) ^ (k0 - k) * (Nk k : ℝ)) ≤ 6 * (N : ℝ) := by
      have hNk0 : (Nk k0 : ℝ) ≤ 3 * (N : ℝ) := by
        have hact := hK_min k0 (by omega)
        have := Nk_div256 k0; have := Nk_div2 k0
        exact_mod_cast (by omega : Nk k0 ≤ 3 * N)
      have hterm : ∀ k ∈ range K, (2 : ℝ) ^ (k0 - k) * (Nk k : ℝ) ≤
          (1 / 2 : ℝ) ^ (k0 - k) * (Nk k0 : ℝ) := by
        intro k hk
        have hle : k ≤ k0 := by have := mem_range.mp hk; omega
        rcases eq_or_lt_of_le hle with rfl | hlt
        · simp
        · have hstep : ∀ d : ℕ, 4 ^ d * Nk k ≤ Nk (k + d) := by
            intro d
            induction d with
            | zero => rw [pow_zero, one_mul]; exact le_rfl
            | succ d ih =>
              rw [pow_succ, ← Nat.add_assoc]
              have := Nk_le_next (k + d)
              nlinarith
          have h4 := hstep (k0 - k)
          rw [Nat.add_sub_of_le hle] at h4
          have h4r : ((4 : ℝ) ^ (k0 - k)) * (Nk k : ℝ) ≤ (Nk k0 : ℝ) := by exact_mod_cast h4
          have h4eq : (4 : ℝ) ^ (k0 - k) = (2 : ℝ) ^ (k0 - k) * (2 : ℝ) ^ (k0 - k) := by
            rw [← mul_pow]; norm_num
          rw [one_div, inv_pow, mul_comm ((2 : ℝ) ^ (k0 - k))⁻¹, ← div_eq_mul_inv]
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k0 - k))]
          rw [h4eq] at h4r
          linarith
      have hgeom : (∑ k ∈ range K, (1 / 2 : ℝ) ^ (k0 - k)) ≤ 2 := by
        have hrev : (∑ k ∈ range (k0 + 1), (1 / 2 : ℝ) ^ (k0 - k)) =
            ∑ j ∈ range (k0 + 1), (1 / 2 : ℝ) ^ j := by
          refine sum_bij (fun k _ => k0 - k) ?_ ?_ ?_ ?_
          · intro k hk; exact mem_range.mpr (by have := mem_range.mp hk; omega)
          · intro a ha b hb heq; have := mem_range.mp ha; have := mem_range.mp hb; omega
          · intro j hj; have := mem_range.mp hj; exact ⟨k0 - j, mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        rw [hK_eq, hrev, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have heq : ((1 / 2 : ℝ) ^ (k0 + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (k0 + 1) := by ring
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k0 + 1)]
      calc
        _ ≤ ∑ k ∈ range K, (1 / 2 : ℝ) ^ (k0 - k) * (Nk k0 : ℝ) := sum_le_sum hterm
        _ = (∑ k ∈ range K, (1 / 2 : ℝ) ^ (k0 - k)) * (Nk k0 : ℝ) := (sum_mul _ _ _).symm
        _ ≤ 2 * (Nk k0 : ℝ) := mul_le_mul_of_nonneg_right hgeom (Nat.cast_nonneg _)
        _ ≤ 6 * (N : ℝ) := by linarith
    calc
      (∑ x ∈ Icc 1 (2 * N), (∑ j ∈ Ioc (x - h) (min x N), ag j) ^ 2)
          = ∑ x ∈ Icc 1 (2 * N), (∑ k ∈ range K, ∑ j ∈ Ioc (x - h) (min x N), dv (fk k) j) ^ 2 :=
            sum_congr rfl fun x hx => by rw [hD_eq x hx]
      _ ≤ ∑ x ∈ Icc 1 (2 * N), 2 * ∑ k ∈ range K, (2 : ℝ) ^ (k0 - k) *
            (∑ j ∈ Ioc (x - h) (min x N), dv (fk k) j) ^ 2 :=
            sum_le_sum fun x _ => hwcs _
      _ = 2 * ∑ k ∈ range K, (2 : ℝ) ^ (k0 - k) *
            (∑ x ∈ Icc 1 (2 * N), (∑ j ∈ Ioc (x - h) (min x N), dv (fk k) j) ^ 2) := by
            rw [← mul_sum, sum_comm]
            congr 1; refine sum_congr rfl fun k _ => (mul_sum _ _ _).symm
      _ ≤ 2 * ∑ k ∈ range K, (2 : ℝ) ^ (k0 - k) *
            ((10 : ℝ) ^ 14 * (h : ℝ) * (Nk k : ℝ) * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) (by norm_num)
            exact mul_le_mul_of_nonneg_left
              (shell_energy_bound k N h hN h1 hh (hK_min k (mem_range.mp hk))) (by positivity)
      _ = 2 * (10 : ℝ) ^ 14 * (h : ℝ) * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2 *
            (∑ k ∈ range K, (2 : ℝ) ^ (k0 - k) * (Nk k : ℝ)) := by
            rw [mul_sum, mul_sum]; refine sum_congr rfl fun k _ => by ring
      _ ≤ 2 * (10 : ℝ) ^ 14 * (h : ℝ) * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2 * (6 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_Nk (by positivity)
      _ ≤ (10 : ℝ) ^ 16 * (h : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2 := by
            have hnn : 0 ≤ (h : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2 := by positivity
            linarith
set_option maxHeartbeats 500000 in
private lemma aglob_S_bound (N : ℕ) (hN : 16 ≤ N) :
    |∑ i ∈ Icc 1 (min N N), ag i * ∑ j ∈ Icc 1 (min N (N - i)), ag j| ≤
      (10 : ℝ) ^ 16 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  have hS_eq : (∑ i ∈ Icc 1 (min N N), ag i * ∑ j ∈ Icc 1 (min N (N - i)), ag j) =
      ∑ i ∈ Icc 1 N, ag i * fg (N - i) := by
    rw [min_self]
    refine sum_congr rfl fun i _ => ?_
    rw [min_eq_right (Nat.sub_le N i)]
    congr 1
    have he : Icc 1 (N - i) = Ioc 0 (N - i) := by ext j; simp only [mem_Icc, mem_Ioc]; omega
    rw [he]
    have hp := partSum fg (N - i)
    rw [fglob_zero, sub_zero] at hp
    exact hp
  rw [hS_eq]
  let K := Nat.find (exists_shell_above N)
  have hK_spec : N < Wk K - Dk K := Nat.find_spec (exists_shell_above N)
  have hK_min : ∀ k < K, Wk k - Dk k ≤ N := fun k hk =>
    le_of_not_gt (Nat.find_min (exists_shell_above N) hk)
  have ha_eq : ∀ x ≤ N, ag x = ∑ k ∈ range K, dv (fk k) x := by
    intro x hx
    rw [aglob_eq_sum (max K (N + 1)) x (hx.trans (le_trans (Nat.le_succ N) (le_max_right _ _)))]
    symm
    refine sum_subset (range_mono (le_max_left _ _)) fun k hk hnm => ?_
    simp only [mem_range] at hk hnm
    have hge : K ≤ k := by omega
    have hle : Wk K - Dk K ≤ Wk k - Dk k := by
      rcases eq_or_lt_of_le hge with rfl | hlt
      · exact le_rfl
      · have hsq := Nk_sq_le K k hlt; have h256K := Nk_ge256 K
        have : 256 * Nk K ≤ Nk k := by nlinarith
        have := Nk_div256 K; have := Nk_div2 K; have := Nk_div256 k; have := Nk_div2 k; omega
    exact fkDS k x (Or.inl (by omega))
  have hf_eq : ∀ x ≤ N, fg x = ∑ k ∈ range K, fk k x := by
    intro x hx
    rw [fglob_eq_sum (max K (N + 1)) x (hx.trans (le_trans (Nat.le_succ N) (le_max_right _ _)))]
    symm
    refine sum_subset (range_mono (le_max_left _ _)) fun k hk hnm => ?_
    simp only [mem_range] at hk hnm
    have hge : K ≤ k := by omega
    have hle : Wk K - Dk K ≤ Wk k - Dk k := by
      rcases eq_or_lt_of_le hge with rfl | hlt
      · exact le_rfl
      · have hsq := Nk_sq_le K k hlt; have h256K := Nk_ge256 K
        have : 256 * Nk K ≤ Nk k := by nlinarith
        have := Nk_div256 K; have := Nk_div2 K; have := Nk_div256 k; have := Nk_div2 k; omega
    exact fkS k x (Or.inl (by omega))
  have hdecomp : (∑ x ∈ Icc 1 N, ag x * fg (N - x)) =
      ∑ k₁ ∈ range K, ∑ k₂ ∈ range K, ∑ x ∈ Icc 1 N, dv (fk k₁) x * fk k₂ (N - x) := by
    have hpt : ∀ x ∈ Icc 1 N, ag x * fg (N - x) =
        ∑ k₁ ∈ range K, ∑ k₂ ∈ range K, dv (fk k₁) x * fk k₂ (N - x) := by
      intro x hx
      rw [ha_eq x (mem_Icc.mp hx).2, hf_eq (N - x) (Nat.sub_le N x), sum_mul]
      refine sum_congr rfl fun k₁ _ => mul_sum _ _ _
    rw [sum_congr rfl hpt]
    rw [sum_comm]
    refine sum_congr rfl fun k₁ _ => sum_comm
  rw [hdecomp]
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hexp : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h16
    rw [← Real.log_exp 1]; exact (Real.log_lt_log (Real.exp_pos 1) hexp).le
  have hpair_lt : ∀ k₁ ∈ range K, ∀ k₂ ∈ range K, k₁ < k₂ →
      |∑ x ∈ Icc 1 N, dv (fk k₁) x * fk k₂ (N - x)| ≤
        256 * (Nk k₁ : ℝ) * Real.sqrt (Nk k₂ : ℝ) := by
    intro k₁ _ k₂ _ _
    have hsub : (∑ x ∈ Icc 1 N, dv (fk k₁) x * fk k₂ (N - x)) =
        ∑ x ∈ Icc 1 (min N (Nk k₁)), dv (fk k₁) x * fk k₂ (N - x) := by
      symm
      refine sum_subset (fun x hx => by simp only [mem_Icc] at hx ⊢; omega) ?_
      intro x hx hnm
      simp only [mem_Icc] at hx hnm
      have := Nk_div256 k₁; have := Nk_div2 k₁
      rw [fkDS k₁ x (Or.inr (by omega)), zero_mul]
    rw [hsub]
    have hcard : ((Icc 1 (min N (Nk k₁))).card : ℝ) ≤ (Nk k₁ : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc 1 (min N (Nk k₁))).card ≤ Nk k₁)
    calc
      |∑ x ∈ Icc 1 (min N (Nk k₁)), _| ≤ ∑ x ∈ Icc 1 (min N (Nk k₁)),
          |dv (fk k₁) x| * |fk k₂ (N - x)| := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_); rw [abs_mul]
      _ ≤ ∑ _x ∈ Icc 1 (min N (Nk k₁)), (1 * (256 * Real.sqrt (Nk k₂ : ℝ))) :=
          sum_le_sum fun x _ => mul_le_mul (fk_lip k₁ x) (fk_bound k₂ (N - x))
            (abs_nonneg _) (by norm_num)
      _ = ((Icc 1 (min N (Nk k₁))).card : ℝ) * (256 * Real.sqrt (Nk k₂ : ℝ)) := by
          rw [sum_const, nsmul_eq_mul, one_mul]
      _ ≤ (Nk k₁ : ℝ) * (256 * Real.sqrt (Nk k₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 256 * (Nk k₁ : ℝ) * Real.sqrt (Nk k₂ : ℝ) := by ring
  have hpair_gt : ∀ k₁ ∈ range K, ∀ k₂ ∈ range K, k₂ < k₁ →
      |∑ x ∈ Icc 1 N, dv (fk k₁) x * fk k₂ (N - x)| ≤
        256 * (Nk k₂ : ℝ) * Real.sqrt (Nk k₁ : ℝ) := by
    intro k₁ _ k₂ _ _
    rw [sum_by_parts_S (fk k₁) (fk k₂) (fk_zero k₁) (fk_zero k₂) N]
    have hsub : (∑ y ∈ Icc 1 N, fk k₁ (N - y) * dv (fk k₂) y) =
        ∑ y ∈ Icc 1 (min N (Nk k₂)), fk k₁ (N - y) * dv (fk k₂) y := by
      symm
      refine sum_subset (fun y hy => by simp only [mem_Icc] at hy ⊢; omega) ?_
      intro y hy hnm
      simp only [mem_Icc] at hy hnm
      have := Nk_div256 k₂; have := Nk_div2 k₂
      rw [fkDS k₂ y (Or.inr (by omega)), mul_zero]
    rw [hsub]
    have hcard : ((Icc 1 (min N (Nk k₂))).card : ℝ) ≤ (Nk k₂ : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc 1 (min N (Nk k₂))).card ≤ Nk k₂)
    calc
      |∑ y ∈ Icc 1 (min N (Nk k₂)), _| ≤ ∑ y ∈ Icc 1 (min N (Nk k₂)),
          |fk k₁ (N - y)| * |dv (fk k₂) y| := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_); rw [abs_mul]
      _ ≤ ∑ _y ∈ Icc 1 (min N (Nk k₂)), ((256 * Real.sqrt (Nk k₁ : ℝ)) * 1) :=
          sum_le_sum fun y _ => mul_le_mul (fk_bound k₁ (N - y)) (fk_lip k₂ y)
            (abs_nonneg _) (by positivity)
      _ = ((Icc 1 (min N (Nk k₂))).card : ℝ) * (256 * Real.sqrt (Nk k₁ : ℝ)) := by
          rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (Nk k₂ : ℝ) * (256 * Real.sqrt (Nk k₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 256 * (Nk k₂ : ℝ) * Real.sqrt (Nk k₁ : ℝ) := by ring
  have hpair_eq : ∀ k ∈ range K,
      |∑ x ∈ Icc 1 N, dv (fk k) x * fk k (N - x)| ≤
        (10 : ℝ) ^ 9 * (Nk k : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    intro k hk
    have hk_act := hK_min k (mem_range.mp hk)
    have h256 := Nk_div256 k; have h2 := Nk_div2 k; have hrm := Nk_room k
    have ha : |Real.sqrt (Nk k : ℝ)| ≤ 256 * Real.sqrt (Nk k : ℝ) := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith [Real.sqrt_nonneg (Nk k : ℝ)]
    have hws := wave2_S_bound (Wk k) (mk k) N (Real.sqrt (Nk k : ℝ))
      (256 * Real.sqrt (Nk k : ℝ)) (vk k) (mk_ge64 k) (by omega) ha (vk_spec k).1 (by positivity)
    have hK2 : (256 * Real.sqrt (Nk k : ℝ)) ^ 2 = (256 : ℝ) ^ 2 * (Nk k : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hK2] at hws
    have hNk_le : Nk k ≤ 3 * N := by omega
    have hlog_cmp : Real.log (Nk k : ℝ) ≤ 3 * Real.log (N : ℝ) := by
      have h1 : Real.log (Nk k : ℝ) ≤ Real.log (3 * (N : ℝ)) :=
        Real.log_le_log (by exact_mod_cast Nk_pos k) (by exact_mod_cast hNk_le)
      have h3 : Real.log 3 ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ N))
      rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega : N ≠ 0))] at h1
      linarith
    have hq_bd : (qc (mk k) : ℝ) ≤ 10 * (Real.log (N : ℝ)) ^ 2 := by
      have h1 : (qc (mk k) : ℝ) ≤ (Real.log (Nk k : ℝ)) ^ 2 + 1 :=
        (Nat.ceil_lt_add_one (sq_nonneg _)).le
      have h2 : (Real.log (Nk k : ℝ)) ^ 2 ≤ 9 * (Real.log (N : ℝ)) ^ 2 := by
        have hnn : 0 ≤ Real.log (Nk k : ℝ) := (qcB (mk k) (mk_ge64 k)).1.le
        have := pow_le_pow_left₀ hnn hlog_cmp 2
        linarith
      nlinarith
    refine hws.trans ?_
    calc
      64 * (qc (mk k) : ℝ) * ((256 : ℝ) ^ 2 * (Nk k : ℝ))
          ≤ 64 * (10 * (Real.log (N : ℝ)) ^ 2) * ((256 : ℝ) ^ 2 * (Nk k : ℝ)) := by gcongr
      _ ≤ (10 : ℝ) ^ 9 * (Nk k : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
          have hnn : 0 ≤ (Nk k : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
          linarith
  have hsum_prev_le : ∀ k : ℕ, (∑ j ∈ range k, (Nk j : ℝ)) ≤ 2 * Real.sqrt (Nk k : ℝ) := by
    intro k
    cases k with
    | zero => simp only [range_zero, sum_empty]; positivity
    | succ k' =>
      have hterm : ∀ j ∈ range (k' + 1), (Nk j : ℝ) ≤ (1 / 2 : ℝ) ^ (k' - j) * (Nk k' : ℝ) := by
        intro j hj
        have hle : j ≤ k' := by have := mem_range.mp hj; omega
        have hstep : ∀ d : ℕ, 2 ^ d * Nk j ≤ Nk (j + d) := by
          intro d
          induction d with
          | zero => rw [pow_zero, one_mul]; exact le_rfl
          | succ d ih =>
            rw [pow_succ, ← Nat.add_assoc]
            have := Nk_le_next (j + d); nlinarith
        have h2 := hstep (k' - j)
        rw [Nat.add_sub_of_le hle] at h2
        have h2r : (2 : ℝ) ^ (k' - j) * (Nk j : ℝ) ≤ (Nk k' : ℝ) := by exact_mod_cast h2
        rw [one_div, inv_pow, mul_comm ((2 : ℝ) ^ (k' - j))⁻¹, ← div_eq_mul_inv,
          le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k' - j))]
        linarith
      have hgeom : (∑ j ∈ range (k' + 1), (1 / 2 : ℝ) ^ (k' - j)) ≤ 2 := by
        have hrev : (∑ j ∈ range (k' + 1), (1 / 2 : ℝ) ^ (k' - j)) =
            ∑ d ∈ range (k' + 1), (1 / 2 : ℝ) ^ d := by
          refine sum_bij (fun j _ => k' - j) ?_ ?_ ?_ ?_
          · intro j hj; exact mem_range.mpr (by have := mem_range.mp hj; omega)
          · intro a ha b hb heq; have := mem_range.mp ha; have := mem_range.mp hb; omega
          · intro d hd; have := mem_range.mp hd; exact ⟨k' - d, mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        rw [hrev, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have heq : ((1 / 2 : ℝ) ^ (k' + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (k' + 1) := by ring
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k' + 1)]
      have hsq : (Nk k' : ℝ) = Real.sqrt (Nk (k' + 1) : ℝ) := by
        rw [Nk_succ, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _)]
      calc
        _ ≤ ∑ j ∈ range (k' + 1), (1 / 2 : ℝ) ^ (k' - j) * (Nk k' : ℝ) := sum_le_sum hterm
        _ = (∑ j ∈ range (k' + 1), (1 / 2 : ℝ) ^ (k' - j)) * (Nk k' : ℝ) := (sum_mul _ _ _).symm
        _ ≤ 2 * (Nk k' : ℝ) := mul_le_mul_of_nonneg_right hgeom (Nat.cast_nonneg _)
        _ = 2 * Real.sqrt (Nk (k' + 1) : ℝ) := by rw [hsq]
  have hsum_Nk_le : (∑ k ∈ range K, (Nk k : ℝ)) ≤ 9 * (N : ℝ) := by
    by_cases hK0 : K = 0
    · rw [hK0, range_zero, sum_empty]; positivity
    · set k0 := K - 1
      have hK_eq : K = k0 + 1 := by omega
      have hNk0 : (Nk k0 : ℝ) ≤ 3 * (N : ℝ) := by
        have hact := hK_min k0 (by omega)
        have := Nk_div256 k0; have := Nk_div2 k0
        exact_mod_cast (by omega : Nk k0 ≤ 3 * N)
      rw [hK_eq, sum_range_succ]
      have hprev := hsum_prev_le k0
      have hrt_le : Real.sqrt (Nk k0 : ℝ) ≤ (Nk k0 : ℝ) := by
        have h1 : (1 : ℝ) ≤ (Nk k0 : ℝ) := by exact_mod_cast (by have := Nk_pos k0; omega : 1 ≤ Nk k0)
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, by nlinarith⟩
      linarith
  let S2 := fun k₁ k₂ => ∑ x ∈ Icc 1 N, dv (fk k₁) x * fk k₂ (N - x)
  have htri : |∑ k₁ ∈ range K, ∑ k₂ ∈ range K, S2 k₁ k₂| ≤
      ∑ k₁ ∈ range K, ∑ k₂ ∈ range K, |S2 k₁ k₂| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
  have hsplit3 : (∑ k₁ ∈ range K, ∑ k₂ ∈ range K, |S2 k₁ k₂|) =
      (∑ k ∈ range K, |S2 k k|) +
      (∑ k₂ ∈ range K, ∑ k₁ ∈ range k₂, |S2 k₁ k₂|) +
      (∑ k₁ ∈ range K, ∑ k₂ ∈ range k₁, |S2 k₁ k₂|) := by
    have hgen : ∀ (F : ℕ → ℕ → ℝ),
        (∑ k₁ ∈ range K, ∑ k₂ ∈ range K, F k₁ k₂) =
        (∑ k ∈ range K, F k k) +
        (∑ k₂ ∈ range K, ∑ k₁ ∈ range k₂, F k₁ k₂) +
        (∑ k₁ ∈ range K, ∑ k₂ ∈ range k₁, F k₁ k₂) := by
      intro F
      have hpt : ∀ k₁ ∈ range K, (∑ k₂ ∈ range K, F k₁ k₂) =
          F k₁ k₁ + (∑ k₂ ∈ (range K).filter (fun k₂ => k₁ < k₂), F k₁ k₂) +
            (∑ k₂ ∈ range k₁, F k₁ k₂) := by
        intro k₁ hk₁
        have h1 : (∑ k₂ ∈ range K, F k₁ k₂) =
            (∑ k₂ ∈ (range K).filter (fun k₂ => k₁ < k₂), F k₁ k₂) +
            (∑ k₂ ∈ (range K).filter (fun k₂ => ¬ k₁ < k₂), F k₁ k₂) :=
          (sum_filter_add_sum_filter_not _ _ _).symm
        have h2 : (range K).filter (fun k₂ => ¬ k₁ < k₂) = insert k₁ (range k₁) := by
          ext k₂; simp only [mem_filter, mem_range, mem_insert]; have := mem_range.mp hk₁; omega
        rw [h1, h2, sum_insert Finset.notMem_range_self]
        ring
      rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib]
      have hmid : (∑ k₁ ∈ range K, ∑ k₂ ∈ (range K).filter (fun k₂ => k₁ < k₂), F k₁ k₂) =
          ∑ k₂ ∈ range K, ∑ k₁ ∈ range k₂, F k₁ k₂ := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun k₂ hk₂ => ?_
        have hf : (range K).filter (fun k₁ => k₁ < k₂) = range k₂ := by
          ext k₁; simp only [mem_filter, mem_range]; have := mem_range.mp hk₂; omega
        rw [← sum_filter, hf]
      rw [hmid]
    exact hgen (fun k₁ k₂ => |S2 k₁ k₂|)
  have hdiag : (∑ k ∈ range K, |S2 k k|) ≤ 9 * (10 : ℝ) ^ 9 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    calc
      _ ≤ ∑ k ∈ range K, (10 : ℝ) ^ 9 * (Nk k : ℝ) * (Real.log (N : ℝ)) ^ 2 := sum_le_sum hpair_eq
      _ = (10 : ℝ) ^ 9 * (Real.log (N : ℝ)) ^ 2 * ∑ k ∈ range K, (Nk k : ℝ) := by
          rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
      _ ≤ (10 : ℝ) ^ 9 * (Real.log (N : ℝ)) ^ 2 * (9 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_Nk_le (by positivity)
      _ = 9 * (10 : ℝ) ^ 9 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
  have hoff1 : (∑ k₂ ∈ range K, ∑ k₁ ∈ range k₂, |S2 k₁ k₂|) ≤ 4608 * (N : ℝ) := by
    calc
      _ ≤ ∑ k₂ ∈ range K, ∑ k₁ ∈ range k₂, 256 * (Nk k₁ : ℝ) * Real.sqrt (Nk k₂ : ℝ) := by
          refine sum_le_sum fun k₂ hk₂ => sum_le_sum fun k₁ hk₁ => ?_
          have hk12 : k₁ < k₂ := mem_range.mp hk₁
          exact hpair_lt k₁ (mem_range.mpr (lt_trans hk12 (mem_range.mp hk₂))) k₂ hk₂ hk12
      _ = ∑ k₂ ∈ range K, 256 * Real.sqrt (Nk k₂ : ℝ) * (∑ k₁ ∈ range k₂, (Nk k₁ : ℝ)) := by
          refine sum_congr rfl fun k₂ _ => ?_
          rw [mul_sum]; refine sum_congr rfl fun k₁ _ => by ring
      _ ≤ ∑ k₂ ∈ range K, 256 * Real.sqrt (Nk k₂ : ℝ) * (2 * Real.sqrt (Nk k₂ : ℝ)) := by
          refine sum_le_sum fun k₂ _ =>
            mul_le_mul_of_nonneg_left (hsum_prev_le k₂) (by positivity)
      _ = 512 * ∑ k₂ ∈ range K, (Nk k₂ : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl fun k₂ _ => ?_
          have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (Nk k₂)); linarith
      _ ≤ 512 * (9 * (N : ℝ)) := mul_le_mul_of_nonneg_left hsum_Nk_le (by norm_num)
      _ = 4608 * (N : ℝ) := by ring
  have hoff2 : (∑ k₁ ∈ range K, ∑ k₂ ∈ range k₁, |S2 k₁ k₂|) ≤ 4608 * (N : ℝ) := by
    calc
      _ ≤ ∑ k₁ ∈ range K, ∑ k₂ ∈ range k₁, 256 * (Nk k₂ : ℝ) * Real.sqrt (Nk k₁ : ℝ) := by
          refine sum_le_sum fun k₁ hk₁ => sum_le_sum fun k₂ hk₂ => ?_
          have hk21 : k₂ < k₁ := mem_range.mp hk₂
          exact hpair_gt k₁ hk₁ k₂ (mem_range.mpr (lt_trans hk21 (mem_range.mp hk₁))) hk21
      _ = ∑ k₁ ∈ range K, 256 * Real.sqrt (Nk k₁ : ℝ) * (∑ k₂ ∈ range k₁, (Nk k₂ : ℝ)) := by
          refine sum_congr rfl fun k₁ _ => ?_
          rw [mul_sum]; refine sum_congr rfl fun k₂ _ => by ring
      _ ≤ ∑ k₁ ∈ range K, 256 * Real.sqrt (Nk k₁ : ℝ) * (2 * Real.sqrt (Nk k₁ : ℝ)) := by
          refine sum_le_sum fun k₁ _ =>
            mul_le_mul_of_nonneg_left (hsum_prev_le k₁) (by positivity)
      _ = 512 * ∑ k₁ ∈ range K, (Nk k₁ : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl fun k₁ _ => ?_
          have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (Nk k₁)); linarith
      _ ≤ 512 * (9 * (N : ℝ)) := mul_le_mul_of_nonneg_left hsum_Nk_le (by norm_num)
      _ = 4608 * (N : ℝ) := by ring
  have hlog2_ge1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
  have h4608 : 4608 * (N : ℝ) ≤ 4608 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hfin : |∑ k₁ ∈ range K, ∑ k₂ ∈ range K, S2 k₁ k₂| ≤
      9 * (10 : ℝ) ^ 9 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + 4608 * (N : ℝ) + 4608 * (N : ℝ) := by
    linarith [htri, hsplit3]
  have hNN : (0 : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
  linarith
private lemma aglob_A_lower (k : ℕ) :
    let N := Nk k
    let D := fun (h x : ℕ) => ∑ j ∈ Ioc (x - h) (min x N), ag j
    let A := fun (h t : ℕ) => (∑ x ∈ Ico 1 t, D h x * D h (t - x)) / ((h : ℝ) * (N : ℝ))
    let I := (range N).filter fun i =>
      4 * 2 ^ i ≤ N ∧ Real.log (N : ℝ) ≤ (2 : ℝ) ^ i ∧ (2 : ℝ) ^ i * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ)
    (1 / 12 : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤ ∑ i ∈ I, |A (2 ^ i) N| := by
  intro N D A I
  have hmk := mk_ge64 k
  have h256 := Nk_div256 k; have h2 := Nk_div2 k; have hrm := Nk_room k
  have hqb := qcB (mk k) hmk
  have hmemI : ∀ j < mk k, 8 * mk k + j ∈ I := by
    intro j hj
    simp only [I, mem_filter, mem_range]
    have hltN : 12 * mk k < N := by unfold N Nk; exact Nat.lt_two_pow_self
    have hbig : 4 * 2 ^ (8 * mk k + j) ≤ N := by
      change 2 ^ 2 * 2 ^ (8 * mk k + j) ≤ 2 ^ (12 * mk k)
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hlog_le_2m : Real.log (N : ℝ) ≤ (2 : ℝ) ^ (mk k) := by
      have h1 : (Real.log (N : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (mk k) := by
        have hq := hqb.2.2.2
        have hqr : (qc (mk k) : ℝ) ≤ (2 : ℝ) ^ (mk k) := by exact_mod_cast hq
        exact hqb.2.1.trans hqr
      have h2' : (1 : ℝ) ≤ (2 : ℝ) ^ (mk k) := one_le_pow₀ (by norm_num)
      nlinarith [sq_nonneg (Real.log (N : ℝ) - 1)]
    have hlog2_le_2m : (Real.log (N : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (mk k) := by
      have hqr : (qc (mk k) : ℝ) ≤ (2 : ℝ) ^ (mk k) := by exact_mod_cast hqb.2.2.2
      exact hqb.2.1.trans hqr
    refine ⟨by omega, hbig, hlog_le_2m.trans (pow_le_pow_right₀ (by norm_num) (by omega)), ?_⟩
    calc
      (2 : ℝ) ^ (8 * mk k + j) * (Real.log (N : ℝ)) ^ 2
          ≤ (2 : ℝ) ^ (8 * mk k + j) * (2 : ℝ) ^ (mk k) :=
            mul_le_mul_of_nonneg_left hlog2_le_2m (by positivity)
      _ = (2 : ℝ) ^ (8 * mk k + j + mk k) := (pow_add _ _ _).symm
      _ ≤ (2 : ℝ) ^ (12 * mk k) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (N : ℝ) := by simp [N, Nk]
  have hA_eq : ∀ j < mk k, A (2 ^ (8 * mk k + j)) N = bk k j := by
    intro j hj
    set h := 2 ^ (8 * mk k + j)
    have hh_le_Dk : h ≤ Dk k := by
      have h1 : 256 * h ≤ N := by
        change 2 ^ 8 * 2 ^ (8 * mk k + j) ≤ 2 ^ (12 * mk k)
        rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have ha_leN : ∀ u ≤ N, ag u = dv (fk k) u + ∑ r ∈ range k, dv (fk r) u := by
      intro u hu
      rw [aglob_eq_sum (max (k + 1) (N + 1)) u (hu.trans (le_trans (Nat.le_succ N) (le_max_right _ _)))]
      have hsub : (∑ r ∈ range (max (k + 1) (N + 1)), dv (fk r) u) =
          ∑ r ∈ range (k + 1), dv (fk r) u := by
        symm
        refine sum_subset (range_mono (le_max_left _ _)) fun r hr hnm => ?_
        simp only [mem_range] at hr hnm
        have hlt : k < r := by omega
        have hsq := Nk_sq_le k r hlt
        have h256k := Nk_ge256 k; have := Nk_div256 r; have := Nk_div2 r
        have : 256 * Nk k ≤ Nk r := by nlinarith
        exact fkDS r u (Or.inl (by omega))
      rw [hsub, sum_range_succ, add_comm]
    let Dprev := fun x => ∑ r ∈ range k, df (fk r) h x
    have hD_split : ∀ x ∈ Ico 1 N, D h x = df (fk k) h x + Dprev x := by
      intro x hx
      have hxN : x ≤ N := (mem_Ico.mp hx).2.le
      simp only [D, min_eq_left hxN]
      have hpt : ∀ u ∈ Ioc (x - h) x, ag u = dv (fk k) u + ∑ r ∈ range k, dv (fk r) u :=
        fun u hu => ha_leN u ((mem_Ioc.mp hu).2.trans hxN)
      rw [sum_congr rfl hpt, sum_add_distrib, dSum, sum_comm]
      congr 1; refine sum_congr rfl fun r _ => dSum (fk r) h x
    have hDprev_supp : ∀ x, Dprev x ≠ 0 → x < 2 * Dk k := by
      intro x hne
      by_contra hge
      apply hne
      refine sum_eq_zero fun r hr => ?_
      have hrk : r < k := mem_range.mp hr
      have hsq := Nk_sq_le r k hrk
      have h256r := Nk_ge256 r
      have := Nk_div256 r; have := Nk_div2 r
      have : 256 * Nk r ≤ Nk k := by nlinarith
      have hrN : Nk r ≤ Dk k := by omega
      rw [df, fkS r x (Or.inr (by omega)), fkS r (x - h) (Or.inr (by omega)), sub_self]
    have hD_high_zero : ∀ y, Wk k + Dk k + h < y → df (fk k) h y = 0 ∧ Dprev y = 0 := by
      intro y hy
      have hWD : Wk k = 128 * Dk k := by omega
      have hy1 : Wk k + Dk k ≤ y := le_trans (Nat.le_add_right _ h) hy.le
      have hy2 : Wk k + Dk k ≤ y - h := Nat.le_sub_of_add_le hy.le
      constructor
      · rw [df, fkS k y (Or.inr hy1), fkS k (y - h) (Or.inr hy2), sub_self]
      · by_contra hne
        have hlt := hDprev_supp y hne
        have h2D : 2 * Dk k ≤ Wk k + Dk k := by omega
        exact absurd (lt_of_le_of_lt (h2D.trans hy1) hlt) (lt_irrefl _)
    have hprod_eq : ∀ x ∈ Ico 1 N, D h x * D h (N - x) = df (fk k) h x * df (fk k) h (N - x) := by
      intro x hx
      have hx1 : 1 ≤ x := (mem_Ico.mp hx).1
      have hx2 : x < N := (mem_Ico.mp hx).2
      have hNx : N - x ∈ Ico 1 N := mem_Ico.mpr ⟨by omega, by omega⟩
      rw [hD_split x hx, hD_split (N - x) hNx]
      by_cases hp1 : Dprev x = 0
      · by_cases hp2 : Dprev (N - x) = 0
        · rw [hp1, hp2]; ring
        · have hlt := hDprev_supp (N - x) hp2
          have hz := hD_high_zero x (by omega)
          rw [hz.1, hz.2]; ring
      · have hlt := hDprev_supp x hp1
        have hz := hD_high_zero (N - x) (by omega)
        rw [hz.1, hz.2]; ring
    simp only [A]
    rw [sum_congr rfl hprod_eq]
    exact fk_realize k j hj
  let S := (range (mk k)).image (fun j => 8 * mk k + j)
  have hS_sub : S ⊆ I := by
    intro i hi
    rcases mem_image.mp hi with ⟨j, hj, rfl⟩
    exact hmemI j (mem_range.mp hj)
  have hlog_le : Real.log (N : ℝ) ≤ 12 * (mk k : ℝ) := by
    have hN_r : (N : ℝ) = (2 : ℝ) ^ (12 * mk k) := by simp [N, Nk]
    rw [hN_r, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9])
  calc
    (1 / 12 : ℝ) * (Real.log (N : ℝ)) ^ 3
        ≤ (mk k : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
          have h1 : (1 / 12 : ℝ) * Real.log (N : ℝ) ≤ (mk k : ℝ) := by linarith
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.log (N : ℝ)))
          linarith
    _ = ∑ _j ∈ range (mk k), (Real.log (N : ℝ)) ^ 2 := by
          rw [sum_const, card_range, nsmul_eq_mul]
    _ = ∑ j ∈ range (mk k), |A (2 ^ (8 * mk k + j)) N| := by
          refine sum_congr rfl fun j hj => ?_
          rw [hA_eq j (mem_range.mp hj), bk]
          split_ifs
          · rw [abs_of_nonneg (sq_nonneg _)]
          · rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
    _ = ∑ i ∈ S, |A (2 ^ i) N| := by
          symm
          exact sum_image (fun a _ b _ h => by omega)
    _ ≤ ∑ i ∈ I, |A (2 ^ i) N| :=
          sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => abs_nonneg _)
end
end H13A
theorem Conjectures.TriangleLogSaving.H13 : (open scoped Classical in
let S := fun (a : ℕ → ℝ) (N t : ℕ) =>
  ∑ i ∈ Finset.Icc 1 (min N t), a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
let D := fun (a : ℕ → ℝ) (N h x : ℕ) =>
  ∑ j ∈ Finset.Ioc (x-h) (min x N), a j
let Energy := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
let A := fun (a : ℕ → ℝ) (N h t : ℕ) =>
  (∑ x ∈ Finset.Ico 1 t, D a N h x * D a N h (t-x)) / ((h:ℝ)*N)
let I := fun N : ℕ => (Finset.range N).filter fun i =>
  4*2^i ≤ N ∧ Real.log N ≤ (2:ℝ)^i ∧ (2:ℝ)^i*Real.log N^2 ≤ N
∃ (a : ℕ → ℝ) (B u : ℝ), 0 < B ∧ 0 < u ∧ (∀ j ≥ 1, |a j| ≤ 1) ∧
(∀ N ≥ 16, Energy a N B ∧ |S a N N| ≤ B*N*Real.log N^2) ∧
∀ X : ℕ, ∃ N ≥ max 16 X,
 u*Real.log N^3 ≤ ∑ i ∈ I N, |A a N (2^i) N|) := by
  dsimp only
  refine ⟨H13A.ag, (10 : ℝ) ^ 16, 1 / 12,
    by norm_num, by norm_num,
    fun j _ => H13A.aglob_bound j,
    fun N hN => ⟨H13A.aglob_energy N hN,
      H13A.aglob_S_bound N hN⟩,
    ?_⟩
  intro X
  refine ⟨H13A.Nk X, ?_,
    H13A.aglob_A_lower X⟩
  have h16 := H13A.Nk_ge16 X
  have hgt := H13A.Nk_gt_idx X
  have h2 := H13A.Nk_div2 X
  omega
