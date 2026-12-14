import Mathlib

noncomputable section
open Finset
open scoped ComplexConjugate
namespace LRThree

/-!
An elementary Fourier argument using only squared geometric sums.
The sum of these kernels over a short arc of grid points is in [0,1]
and is at least 19/20 on the forbidden arc. Its first three factorial
moments are computed exactly, since a resonance on at most three indices
can only come from the constant terms. The resulting cubic bound leaves
a translate on which every index avoids the forbidden arc.
-/

/-! Factorial moments and a third-order upper bound for a union. -/

variable {m : ℕ}

def fac (v : Fin m → ℝ) : ℕ → Finset (Fin m) → ℝ
  | 0, _ => 1
  | t+1, s => ∑ i ∈ s, v i * fac v t (s.erase i)

lemma fac_insert (v : Fin m → ℝ) (t : ℕ) (s : Finset (Fin m)) (i : Fin m) (hi : i ∉ s) :
    fac v (t+1) (insert i s) = fac v (t+1) s + (t+1 : ℝ) * v i * fac v t s := by
  induction t generalizing s with
  | zero => simp [fac, hi, add_comm]
  | succ t ih =>
    rw [fac, sum_insert hi, erase_insert hi]
    have step : (∑ a ∈ s, v a * fac v (t + 1) ((insert i s).erase a)) =
        fac v (t+2) s + (t+1 : ℝ) * v i * fac v (t+1) s := by
      conv_rhs =>
        lhs; rw [fac]
      conv_rhs =>
        rhs; rhs; rw [fac]
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun a ha => ?_
      have h : i ≠ a := by rintro rfl; exact hi ha
      rw [erase_insert_of_ne h, ih _ (by simp [hi])]
      ring
    rw [step]
    push_cast
    ring

lemma fac_nonneg (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) (t : ℕ) (s : Finset (Fin m)) :
    0 ≤ fac v t s := by
  induction t generalizing s with
  | zero => simp [fac]
  | succ t ih =>
    rw [fac]
    exact sum_nonneg fun i _ => mul_nonneg (hv i) (ih _)

def upper (v : Fin m → ℝ) (s : Finset (Fin m)) : ℝ :=
  6 * fac v 1 s - 3 * fac v 2 s + fac v 3 s

lemma upper_insert (v : Fin m → ℝ) (s : Finset (Fin m)) (i : Fin m) (hi : i ∉ s) :
    upper v (insert i s) =
      (1 - v i) * upper v s + v i * (6 + fac v 3 s) := by
  unfold upper
  rw [fac_insert v 0 s i hi, fac_insert v 1 s i hi, fac_insert v 2 s i hi, show fac v 0 s = 1 from rfl]
  norm_num
  ring

lemma upper_nonneg (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, v i ≤ 1)
    (s : Finset (Fin m)) : 0 ≤ upper v s := by
  induction s using Finset.induction_on with
  | empty => simp [upper, fac]
  | insert i s hi ih =>
    rw [upper_insert v s i hi]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hv' i)) ih)
      (mul_nonneg (hv i) (add_nonneg (by norm_num) (fac_nonneg v hv 3 s)))

lemma upper_ge (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, v i ≤ 1)
    (i : Fin m) : 6 * v i ≤ upper v univ := by
  have hu := upper_insert v (univ.erase i) i (by simp)
  rw [insert_erase (mem_univ i)] at hu
  linarith [mul_nonneg (sub_nonneg.mpr (hv' i)) (upper_nonneg v hv hv' (univ.erase i)),
    mul_nonneg (hv i) (fac_nonneg v hv 3 (univ.erase i))]

/-! Discrete Fourier orthogonality on a grid. -/

def band (n : ℕ) := Icc (1 - (n : ℤ)) ((n : ℤ) - 1)

def wave (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))

@[simp] lemma wave_zero (x : ℝ) : wave 0 x = 1 := by simp [wave]

lemma wave_add (k l : ℤ) (x : ℝ) : wave (k+l) x = wave k x * wave l x := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  ring_nf

lemma wave_shift (k : ℤ) (r j p : ℕ) (x : ℝ) :
    wave k (x + (r : ℝ) * j / p) =
      wave k x * wave (k * (r : ℤ)) ((j : ℝ) / p) := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  ring_nf

lemma wave_ortho {p : ℕ} (hp : 0 < p) (k : ℤ) (h : ¬(p : ℤ) ∣ k) :
    (∑ j ∈ range p, wave k ((j : ℝ) / p)) = 0 := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let w := 2 * (Real.pi : ℂ) * Complex.I
  have hw : w ≠ 0 := by
    unfold w
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  let z := Complex.exp ((k : ℂ) / p * w)
  have hpow : z ^ p = 1 := by
    unfold z
    rw [← Complex.exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ hp']
    exact Complex.exp_int_mul_two_pi_mul_I _
  have hz : z ≠ 1 := by
    intro hz
    obtain ⟨b, hb⟩ := Complex.exp_eq_one_iff.mp hz
    have he : (k : ℂ) / p = b := mul_right_cancel₀ hw hb
    have he' : (k : ℂ) = p * (b : ℂ) := by rwa [mul_comm, ← div_eq_iff hp']
    exact h ⟨b, by exact_mod_cast he'⟩
  have hj (j : ℕ) : wave k ((j : ℝ) / p) = z ^ j := by
    unfold wave z w
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  simp_rw [hj]
  rw [geom_sum_eq hz, hpow, sub_self, zero_div]


/-! Non-resonance with a accumulated frequency z and t unused indices. -/

def Free (n p : ℕ) (r : Fin m → ℕ) (t : ℕ) (s : Finset (Fin m)) (z : ℤ) : Prop :=
  ∀ a : Fin m → ℤ, (∀ i, i ∉ s → a i = 0) →
    (univ.filter fun i => a i ≠ 0).card ≤ t → (∀ i, |a i| ≤ (n : ℤ)) →
    (p : ℤ) ∣ z + ∑ i, a i * (r i : ℤ) → z = 0 ∧ ∀ i, a i = 0

variable {n p t : ℕ} {r : Fin m → ℕ} {s : Finset (Fin m)} {z : ℤ}

lemma Free.zero (h : Free n p r t s z) (hz : (p : ℤ) ∣ z) : z = 0 :=
  (h (fun _ => 0) (by simp) (by simp) (by simp) (by simpa using hz)).1

lemma Free.step (h : Free n p r (t+1) s z) (i : Fin m) (hi : i ∈ s) (k : ℤ)
    (hk : k ∈ band n) :
    Free n p r t (s.erase i) (z + k * r i) ∧
    (z + k * (r i : ℤ) = 0 ↔ k = 0 ∧ z = 0) := by
  have step : ∀ a : Fin m → ℤ, (∀ j, j ∉ s.erase i → a j = 0) →
      (univ.filter fun j => a j ≠ 0).card ≤ t → (∀ j, |a j| ≤ (n : ℤ)) →
      (p : ℤ) ∣ z + k * r i + ∑ j, a j * (r j : ℤ) → k = 0 ∧ z = 0 ∧ ∀ j, a j = 0 := by
    intro a ha ht hb hd
    let b (j : Fin m) := (if j = i then k else 0) + a j
    have hai := ha i (by simp)
    have hs : ∀ j, j ∉ s → b j = 0 := by
      intro j hj
      have hne : j ≠ i := by rintro rfl; contradiction
      simp [b, hne, ha j (by simp [hj])]
    have hc : (univ.filter fun j => b j ≠ 0).card ≤ t+1 := by
      have sub : (univ.filter fun j => b j ≠ 0) ⊆
          insert i (univ.filter fun j => a j ≠ 0) := by
        intro j hj
        by_cases he : j = i
        · simp [he]
        · simpa [b, he] using hj
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ ht))
    have hb' : ∀ j, |b j| ≤ (n : ℤ) := by
      intro j
      by_cases he : j = i
      · subst j
        simp only [b, ite_true, hai, add_zero, abs_le]
        simp only [band, mem_Icc] at hk
        omega
      · simpa [b, he] using hb j
    have hd' : (p : ℤ) ∣ z + ∑ j, b j * (r j : ℤ) := by
      simpa [b, add_mul, sum_add_distrib, ite_mul, add_assoc] using hd
    obtain ⟨hz, hz'⟩ := h b hs hc hb' hd'
    have hk0 : k = 0 := by simpa [b, hai] using hz' i
    exact ⟨hk0, hz, fun j => by simpa [b, hk0] using hz' j⟩
  constructor
  · intro a ha ht hb hd
    obtain ⟨hk0, hz, ha0⟩ := step a ha ht hb hd
    exact ⟨by simp [hk0, hz], ha0⟩
  · constructor
    · intro he
      obtain ⟨hk0, hz, _⟩ := step (fun _ => 0) (by simp) (by simp) (by simp) (by simp [he])
      exact ⟨hk0, hz⟩
    · rintro ⟨h1,h2⟩
      simp [h1,h2]

def vals (p : ℕ) (V : ℝ → ℝ) (r : Fin m → ℕ) (θ : Fin m → ℝ)
    (j : ℕ) (i : Fin m) := V (θ i + (r i : ℝ) * j / p)

lemma expand_one (c : ℤ → ℂ) (V : ℝ → ℝ)
    (hc : ∀ x, (V x : ℂ) = ∑ k ∈ band n, c k * wave k x) (θ : Fin m → ℝ)
    (i : Fin m) (j : ℕ) (b : ℝ) :
    wave z ((j : ℝ) / p) * ((vals p V r θ j i * b : ℝ) : ℂ) =
      ∑ k ∈ band n, (c k * wave k (θ i)) *
        (wave (z + k * r i) ((j : ℝ) / p) * (b : ℂ)) := by
  unfold vals
  rw [Complex.ofReal_mul, hc, sum_mul, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [wave_shift, wave_add]
  ring

/-- Each selected index contributes only its zero Fourier coefficient.
The auxiliary frequency accounts for the indices already selected. -/
lemma fac_fourier (hn : 0 < n) (hp : 0 < p)
    (c : ℤ → ℂ) (V : ℝ → ℝ)
    (hc : ∀ x, (V x : ℂ) = ∑ k ∈ band n, c k * wave k x) (θ : Fin m → ℝ)
    (h : Free n p r t s z) :
    (∑ j ∈ range p, wave z ((j : ℝ) / p) * (fac (vals p V r θ j) t s : ℂ)) =
      if z = 0 then (p : ℂ) * (s.card.descFactorial t : ℂ) * c 0 ^ t else 0 := by
  induction t generalizing s z with
  | zero =>
    by_cases hz : z = 0
    · simp [hz, fac]
    · simpa [hz, fac] using wave_ortho hp z (fun hd => hz (h.zero hd))
  | succ t ih =>
    have h0 : (0 : ℤ) ∈ band n := by simp only [band, mem_Icc]; omega
    have piece (i : Fin m) (hi : i ∈ s) :
        (∑ j ∈ range p, wave z ((j : ℝ) / p) *
          ((vals p V r θ j i * fac (vals p V r θ j) t (s.erase i) : ℝ) : ℂ)) =
        if z = 0 then (p : ℂ) * ((s.card - 1).descFactorial t : ℂ) * c 0 ^ (t+1)
        else 0 := by
      simp_rw [expand_one c V hc θ]
      rw [sum_comm, sum_eq_single_of_mem 0 h0]
      · rw [← mul_sum, ih (h.step i hi 0 h0).1, card_erase_of_mem hi]
        simp only [wave_zero, mul_one, zero_mul, add_zero]
        split <;> ring
      · intro k hk hk0
        rw [← mul_sum, ih (h.step i hi k hk).1, ite_eq_right (fun he =>
          hk0 (((h.step i hi k hk).2).mp he).1), mul_zero]
    conv_lhs =>
      arg 2; ext j
      rw [fac, Complex.ofReal_sum, mul_sum]
    rw [sum_comm, sum_congr rfl piece, sum_const, nsmul_eq_mul]
    have df : s.card.descFactorial (t+1) = s.card * (s.card-1).descFactorial t := by
      cases s.card with
      | zero => simp [Nat.descFactorial_succ]
      | succ a => exact Nat.succ_descFactorial_succ a t
    rw [df, Nat.cast_mul]
    split <;> ring

lemma fac_mean (hn : 0 < n) (hp : 0 < p)
    (c : ℤ → ℂ) (V : ℝ → ℝ)
    (hc : ∀ x, (V x : ℂ) = ∑ k ∈ band n, c k * wave k x) (θ : Fin m → ℝ)
    (h : Free n p r 3 univ 0) (u : ℝ) (hu : c 0 = u) (ht : t ≤ 3) :
    (∑ j ∈ range p, fac (vals p V r θ j) t univ) =
      (p : ℝ) * (m.descFactorial t : ℝ) * u ^ t := by
  have h' : Free n p r t univ 0 := fun a ha hs => h a ha (hs.trans ht)
  apply Complex.ofReal_injective
  simpa [hu] using fac_fourier hn hp c V hc θ h'

lemma cubic_lt (x u : ℝ) (hx : 0 ≤ x) (hxu : x ≤ 63/50)
    (hu : 0 ≤ u) (hu' : u ≤ 21/200) :
    6*x - 3*x*(x-u) + x*(x-u)*(x-2*u) < 6 * (19/20) := by
  have h3 : x^3 ≤ (63/50 : ℝ)^3 := by gcongr
  have h2 : x*u ≤ 63/50 * (21/200 : ℝ) := by gcongr
  have h1 : x*u*u ≤ 63/50 * (21/200 : ℝ) * (21/200 : ℝ) := by gcongr
  nlinarith [sq_nonneg (x-1), mul_nonneg (sq_nonneg x) hu]

lemma mean_lt (hm : 2 ≤ m) (hm' : 5*m ≤ 3*n) (hn : 20 ≤ n)
    (u : ℝ) (hu : 0 ≤ u) (hub : u ≤ 21/(10*n)) :
    6 * (m.descFactorial 1 : ℝ) * u - 3 * (m.descFactorial 2 : ℝ) * u^2 +
      (m.descFactorial 3 : ℝ) * u^3 < 6 * (19/20) := by
  have hmR : 5*(m : ℝ) ≤ 3*n := by exact_mod_cast hm'
  have hnR : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hu' : u ≤ 21/200 := by
    apply hub.trans
    gcongr
    linarith
  have hx : m*u ≤ 63/50 := by
    refine (mul_le_mul_of_nonneg_left hub (Nat.cast_nonneg m)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < 10*n)]
    linarith
  have h := cubic_lt (m*u) u (by positivity) hx hu hu'
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
    Nat.cast_mul, Nat.cast_sub hm, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one,
    Nat.cast_ofNat]
  linarith

lemma exists_low {N : ℕ} (hm : 2 ≤ m) (hm' : 5*m ≤ 3*N) (hN : 20 ≤ N)
    (hn : 0 < n) (hp : 0 < p) (h : Free n p r 3 univ 0) (θ : Fin m → ℝ)
    (c : ℤ → ℂ) (V : ℝ → ℝ) (hc : ∀ x, (V x : ℂ) = ∑ k ∈ band n, c k * wave k x)
    (u : ℝ) (hu : 0 ≤ u) (hub : u ≤ 21/(10*N)) (h0 : c 0 = u) :
    ∃ j < p, upper (vals p V r θ j) univ < 6 * (19/20) := by
  have hV := fun t (ht : t ≤ 3) => fac_mean hn hp c V hc θ h _ h0 ht
  by_contra! hbad
  have hs := sum_le_sum (s := range p) fun j hj => hbad j (mem_range.mp hj)
  unfold upper at hs
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, hV 1 (by decide), hV 2 (by decide), hV 3 (by decide)] at hs
  have hc' := mul_lt_mul_of_pos_left (mean_lt hm hm' hN u hu hub)
    (show 0 < (p : ℝ) by exact_mod_cast hp)
  linarith only [hs, hc']

/-! A discrete Fejér approximation. The translates of the normalized
squared geometric sum along the grid form a partition of unity. -/

lemma wave_sub (k : ℤ) (x y : ℝ) : wave k (x-y) = wave k x * wave (-k) y := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  ring_nf

lemma wave_conj (k : ℤ) (x : ℝ) : conj (wave k x) = wave (-k) x := by
  unfold wave
  rw [← Complex.exp_conj]
  simp [map_ofNat]

lemma wave_norm (k : ℤ) (x : ℝ) : ‖wave k x‖ = 1 := by
  unfold wave
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

def kernel (n : ℕ) (x : ℝ) : ℝ := ‖∑ a ∈ range n, wave a x‖ ^ 2

def weights (n : ℕ) (k : ℤ) : ℂ :=
  ∑ a ∈ range n, ∑ b ∈ range n, if (a : ℤ) - b = k then 1 else 0

lemma kernel_series (n : ℕ) (x : ℝ) :
    (kernel n x : ℂ) = ∑ k ∈ band n, weights n k * wave k x := by
  rw [kernel, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
  unfold weights
  simp_rw [sum_mul]
  rw [sum_comm (s := band n)]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm (s := band n)]
  refine sum_congr rfl fun b hb => ?_
  have h : (a : ℤ) - b ∈ band n := by
    simp only [band, mem_Icc, mem_range] at *
    omega
  rw [sub_eq_add_neg] at h
  simp [ite_mul, sum_ite_eq, h, wave_conj, sub_eq_add_neg, wave_add]

lemma weights_zero (n : ℕ) : weights n 0 = n := by
  unfold weights
  simp only [sub_eq_zero, Int.natCast_inj]
  have diag (a : ℕ) (ha : a ∈ range n) :
      (∑ b ∈ range n, if a = b then (1 : ℂ) else 0) = 1 := by simp [ha]
  rw [sum_congr rfl diag]
  simp

def poly (n : ℕ) (T : Finset ℕ) (x : ℝ) : ℝ :=
  (∑ a ∈ T, kernel n (x - (a : ℝ) / n)) / n^2

def coeff (n : ℕ) (T : Finset ℕ) (k : ℤ) : ℂ :=
  weights n k * (∑ a ∈ T, wave (-k) ((a : ℝ) / n)) / n^2

lemma poly_series (n : ℕ) (T : Finset ℕ) (x : ℝ) :
    (poly n T x : ℂ) = ∑ k ∈ band n, coeff n T k * wave k x := by
  unfold poly
  push_cast
  simp_rw [kernel_series]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro k _
  unfold coeff
  simp_rw [wave_sub, ← mul_assoc]
  rw [← mul_sum]
  ring

lemma coeff_zero (hn : 0 < n) (T : Finset ℕ) : coeff n T 0 = (T.card : ℂ) / n := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [coeff, weights_zero]
  field_simp

lemma poly_full (hn : 0 < n) (x : ℝ) : poly n (range n) x = 1 := by
  apply Complex.ofReal_injective
  have h0 : (0 : ℤ) ∈ band n := by simp only [band, mem_Icc]; omega
  rw [poly_series, sum_eq_single_of_mem 0 h0]
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [coeff_zero hn, hn']
  · intro k hk hk0
    have hd : ¬(n : ℤ) ∣ -k := by
      intro hd
      have hab : (-k).natAbs < (n : ℤ).natAbs := by
        simp only [band, mem_Icc] at hk
        omega
      exact hk0 (neg_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hab))
    rw [coeff, wave_ortho hn (-k) hd, mul_zero, zero_div, zero_mul]

lemma poly_range (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ range n) (x : ℝ) :
    0 ≤ poly n T x ∧ poly n T x ≤ 1 := by
  constructor
  · unfold poly kernel
    positivity
  · rw [← poly_full hn x]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum_of_subset_of_nonneg hT
    exact fun _ _ _ => sq_nonneg _

lemma wave_int (x : ℝ) (a : ℤ) : wave 1 (x - a) = wave 1 x := by
  rw [wave_sub]
  have he : wave (-1) (a : ℝ) = 1 := by
    unfold wave
    convert Complex.exp_int_mul_two_pi_mul_I (-a) using 2
    push_cast
    ring
  rw [he, mul_one]

lemma gap_min {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, δ ≤ y → y ≤ 1-δ → c ≤ ‖wave 1 y - 1‖ := by
  let f : ℝ → ℝ := fun x => ‖wave 1 x - 1‖
  have hf : Continuous f := by unfold f wave; fun_prop
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show δ ≤ 1-δ by linarith)) hf.continuousOn
  refine ⟨f x, ?_, fun y hy hy' => hmin (show y ∈ Set.Icc δ (1-δ) from ⟨hy,hy'⟩)⟩
  apply norm_pos_iff.mpr
  apply sub_ne_zero.mpr
  intro he
  obtain ⟨b, hb⟩ := Complex.exp_eq_one_iff.mp he
  rw [Int.cast_one, mul_one, mul_comm] at hb
  have hw : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  have he' : x = (b : ℝ) := by exact_mod_cast (mul_right_cancel₀ hw hb)
  obtain ⟨hl, hu⟩ := hx
  have hb0 : 0 < b := by exact_mod_cast (show (0 : ℝ) < b by linarith)
  have hb1 : b < 1 := by exact_mod_cast (show (b : ℝ) < 1 by linarith)
  omega

lemma kernel_bound (n : ℕ) (x : ℝ) {c : ℝ} (hc : 0 < c) (hx : c ≤ ‖wave 1 x - 1‖) :
    kernel n x ≤ (2 / c)^2 := by
  have hp (a : ℕ) : wave a x = wave 1 x ^ a := by
    unfold wave
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  unfold kernel
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [le_div_iff₀ hc]
  simp_rw [hp]
  apply (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans
  rw [← norm_mul, geom_sum_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_pow, wave_norm, one_pow, norm_one]
  norm_num

lemma bad_tail {δ u c : ℝ}
    (hc : ∀ y : ℝ, δ ≤ y → y ≤ 1-δ → c ≤ ‖wave 1 y - 1‖)
    (x y : ℝ) (hbad : min (Int.fract x) (1 - Int.fract x) < u)
    (hy : u+δ ≤ y) (hy' : y ≤ 1-(u+δ)) : c ≤ ‖wave 1 (x-y) - 1‖ := by
  rcases min_lt_iff.mp hbad with h | h
  · have he : wave 1 (x-y) = wave 1 (Int.fract x + 1 - y) := by
      rw [← wave_int (x-y) (⌊x⌋ - 1)]
      unfold Int.fract
      push_cast
      ring_nf
    rw [he]
    exact hc _ (by linarith [Int.fract_nonneg x]) (by linarith)
  · have he : wave 1 (x-y) = wave 1 (Int.fract x - y) := by
      rw [← wave_int (x-y) ⌊x⌋]
      unfold Int.fract
      ring_nf
    rw [he]
    exact hc _ (by linarith) (by linarith [Int.fract_lt_one x])

lemma poly_large (hn : 0 < n) (S : Finset ℕ) (hs : S ⊆ range n)
    (x : ℝ) (A : ℝ) (ha : 0 ≤ A) (ha' : 20*A ≤ n)
    (h : ∀ i ∈ S, kernel n (x - i / (n : ℝ)) ≤ A) :
    19/20 ≤ poly n (range n \ S) x := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsn : (S.card : ℝ) ≤ n := by exact_mod_cast (card_le_card hs).trans (card_range n).le
  have hv : poly n (range n \ S) x + poly n S x = 1 := by
    unfold poly
    rw [← add_div, sum_sdiff hs]
    exact poly_full hn x
  have ht : poly n S x ≤ 1/20 := by
    unfold poly
    rw [div_le_iff₀ (by positivity : 0 < (n : ℝ)^2)]
    refine (sum_le_sum h).trans ?_
    rw [sum_const, nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hsn ha).trans
    nlinarith [mul_le_mul_of_nonneg_left ha' hnr.le]
  linarith

/-- Place grid points in the bad arc widened by 1/(20N) on both sides.
The omitted grid points contribute at most 1/20 on the bad arc. -/
lemma approximation (N : ℕ) (hN : 20 ≤ N) :
    ∃ (n : ℕ) (T : Finset ℕ), 0 < n ∧ T ⊆ range n ∧
      (T.card : ℝ) / n ≤ 21/(10*N) ∧
      ∀ x : ℝ, min (Int.fract x) (1 - Int.fract x) < 1/N → 19/20 ≤ poly n T x := by
  have hNr : (20 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  let δ := 1 / (20*(N : ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/2 := by
    unfold δ
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 20*N)]
    linarith
  obtain ⟨c, hc, hgap⟩ := gap_min hδ hδ'
  obtain ⟨l, hl⟩ := exists_nat_gt (20 * (2/c)^2)
  have hlr : 0 < (l : ℝ) := lt_of_le_of_lt (by positivity) hl
  have hl0 : 0 < l := by exact_mod_cast hlr
  let n := 20*N*l
  have hnl : 42*l ≤ n := Nat.mul_le_mul_right l (by omega)
  have hn : 0 < n := by omega
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  let S := Ico (21*l) (n-21*l)
  have hs : S ⊆ range n := by
    intro a ha
    simp only [S, mem_Ico, mem_range] at *
    omega
  refine ⟨n, range n \ S, hn, sdiff_subset, ?_, ?_⟩
  · have ct : (range n \ S).card = 42*l := by
      rw [card_sdiff_of_subset hs, card_range, Nat.card_Ico]
      omega
    rw [ct]
    unfold n
    push_cast
    apply le_of_eq
    field_simp
    ring
  · intro x hx
    have hln : (l : ℝ) ≤ n := by exact_mod_cast (show l ≤ n by omega)
    apply poly_large hn S hs x ((2/c)^2) (sq_nonneg _) (hl.le.trans hln)
    intro i hi
    have he : (1/(N : ℝ) + δ) * n = 21 * (l : ℝ) := by
      unfold δ n
      push_cast
      field_simp
      ring
    obtain ⟨hi1, hi2⟩ := mem_Ico.mp hi
    apply kernel_bound _ _ hc
    apply bad_tail hgap x _ hx
    · rw [le_div_iff₀ hnr, he]
      exact_mod_cast hi1
    · rw [div_le_iff₀ hnr, sub_mul, one_mul, he, le_sub_iff_add_le]
      exact_mod_cast (show i + 21*l ≤ n by omega)

end LRThree

open LRThree

theorem Conjectures.LonelyRunner.ThreeFrequencySafeTranslates : (by
  classical
  exact
    let dist := fun x : ℝ => min (Int.fract x) (1-Int.fract x)
    ∀ N : ℕ, 20 ≤ N →
      let m := N-1-2*N/5

      ∃ K P : ℕ, 0 < K ∧ ∀ p : ℕ, Nat.Prime p → P < p → N^2 < p →
        ∀ r : Fin m → ℕ, (∀ i, r i < p) →
        (∀ a : Fin m → ℤ, (Finset.univ.filter fun i => a i ≠ 0).card ≤ 3 →
          (∀ i, |a i| ≤ (K : ℤ)) → (p : ℤ) ∣ (∑ i, a i * (r i : ℤ)) →
          ∀ i, a i = 0) →
        ∀ θ : Fin m → ℝ, ∃ j : ℕ, j < p ∧
          ∀ i, 1/(N : ℝ) ≤ dist (θ i + (r i : ℝ)*j/p)) := by
  classical
  intro dist N hN m
  have hm : 2 ≤ m := by unfold m; omega
  have hm' : 5*m ≤ 3*N := by unfold m; omega
  obtain ⟨n, T, hn, hT, hsize, happ⟩ := approximation N hN
  refine ⟨n, 0, hn, ?_⟩
  intro p _ hp _ r _ hr θ
  have hf : Free n p r 3 univ 0 := by
    intro a _ hs hb hd
    exact ⟨rfl, hr a hs hb (by simpa using hd)⟩
  have h0 : coeff n T 0 = (((T.card : ℝ) / n : ℝ) : ℂ) := by
    rw [coeff_zero hn]
    push_cast
    rfl
  obtain ⟨j, hj, hlow⟩ := exists_low hm hm' hN hn hp hf θ (coeff n T) (poly n T)
    (poly_series n T) _ (by positivity) hsize h0
  refine ⟨j, hj, fun i => ?_⟩
  by_contra! hbad
  have h := upper_ge (vals p (poly n T) r θ j) (fun _ => (poly_range hn T hT _).1)
    (fun _ => (poly_range hn T hT _).2) i
  have hi : 19/20 ≤ vals p (poly n T) r θ j i := happ _ hbad
  linarith only [h, hi, hlow]
