import Conjectures.Goldbach.AgfQuatOneThreeMaximalAllspaceUniversalConjecture.Core

open scoped BigOperators

namespace MaxTrack3

open MaxCore

-- Section 1: Additive character e properties

private lemma h3_e_zero : e 0 = 1 := by
  simp [e]

private lemma h3_e_add (s t : ℝ) : e (s + t) = e s * e t := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma h3_e_neg (t : ℝ) : e (-t) = (e t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← h3_e_add, neg_add_cancel, h3_e_zero]

private lemma h3_e_one : e 1 = 1 := by
  unfold e
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) =
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_pi, Real.sin_two_pi]
  simp

private lemma h3_e_nat (n : ℕ) : e (n : ℝ) = 1 := by
  induction n with
  | zero => simp [h3_e_zero]
  | succ k ih =>
    push_cast
    rw [h3_e_add, ih, h3_e_one, mul_one]

private lemma h3_e_int (k : ℤ) : e (k : ℝ) = 1 := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact_mod_cast h3_e_nat n
  · push_cast
    rw [h3_e_neg, h3_e_nat, inv_one]

private lemma h3_e_nat_mul (n : ℕ) (t : ℝ) : e ((n : ℝ) * t) = (e t) ^ n := by
  induction n with
  | zero => simp [h3_e_zero]
  | succ k ih =>
    have hcast : ((k + 1 : ℕ) : ℝ) * t = (k : ℝ) * t + t := by
      push_cast
      ring
    rw [hcast, h3_e_add, ih, pow_succ]

private lemma h3_e_div_congr {q : ℕ} (hq : 0 < q) {u v : ℤ} (h : (q : ℤ) ∣ u - v) :
    e ((u : ℝ) / (q : ℝ)) = e ((v : ℝ) / (q : ℝ)) := by
  rcases h with ⟨k, hk⟩
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hu : u = v + (q : ℤ) * k := by linarith
  have hreal : (u : ℝ) / (q : ℝ) = (v : ℝ) / (q : ℝ) + (k : ℝ) := by
    rw [hu]
    push_cast
    field_simp [hq0]
  rw [hreal, h3_e_add, h3_e_int, mul_one]

private lemma h3_e_ne_one_of_Ioo {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : e θ ≠ 1 := by
  intro heq
  have hexp : e θ = (Real.cos (2 * Real.pi * θ) : ℂ) +
      (Real.sin (2 * Real.pi * θ) : ℂ) * Complex.I := by
    unfold e
    have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
        (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp] at heq
  have him : Real.sin (2 * Real.pi * θ) = 0 := by
    have h2 := congr_arg Complex.im heq
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.one_im] at h2
    linarith
  have hre : Real.cos (2 * Real.pi * θ) = 1 := by
    have h2 := congr_arg Complex.re heq
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re] at h2
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases lt_trichotomy (2 * Real.pi * θ) Real.pi with hlt | hmid | hgt
  · have hpos : 0 < Real.sin (2 * Real.pi * θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith) hlt
    linarith
  · rw [hmid, Real.cos_pi] at hre
    norm_num at hre
  · have hsub_pos : 0 < 2 * Real.pi - 2 * Real.pi * θ := by nlinarith
    have hsub_lt : 2 * Real.pi - 2 * Real.pi * θ < Real.pi := by nlinarith
    have hpos : 0 < Real.sin (2 * Real.pi - 2 * Real.pi * θ) :=
      Real.sin_pos_of_pos_of_lt_pi hsub_pos hsub_lt
    rw [Real.sin_two_pi_sub] at hpos
    linarith

private lemma h3_int_mul_ediv_add_emod (x y : ℤ) : y * Int.ediv x y + Int.emod x y = x :=
  Int.mul_ediv_add_emod x y

private lemma h3_e_div_ne_one {q : ℕ} (hq : 0 < q) {m : ℤ} (hndvd : ¬ ((q : ℤ) ∣ m)) :
    e ((m : ℝ) / (q : ℝ)) ≠ 1 := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  set r : ℤ := Int.emod m (q : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg m hqZ.ne'
  have hr_lt : r < (q : ℤ) := Int.emod_lt_of_pos m hqZ
  have hcongr : (q : ℤ) ∣ m - r := by
    refine ⟨Int.ediv m (q : ℤ), ?_⟩
    have hdiv := h3_int_mul_ediv_add_emod m (q : ℤ)
    dsimp [r]
    linarith
  have hr_ne : r ≠ 0 := by
    intro hr0
    apply hndvd
    rcases hcongr with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have : (0 : ℤ) < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne)
    exact_mod_cast this
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hrq_lt : (r : ℝ) / (q : ℝ) < 1 := by
    rw [div_lt_one hq_pos]
    exact_mod_cast hr_lt
  rw [h3_e_div_congr hq hcongr]
  exact h3_e_ne_one_of_Ioo (div_pos hr_pos hq_pos) hrq_lt

private lemma h3_prime_unit_sum {p : ℕ} (hp : Nat.Prime p) (m : ℤ) :
    ∑ a ∈ (Finset.range p).filter (fun a => Nat.Coprime a p),
      e ((a : ℝ) * (m : ℝ) / (p : ℝ)) =
    if (p : ℤ) ∣ m then ((p : ℂ) - 1) else (-1 : ℂ) := by
  have hfilt : (Finset.range p).filter (fun a => Nat.Coprime a p) = (Finset.range p).erase 0 := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hlt, hcop⟩
      refine ⟨?_, hlt⟩
      rintro rfl
      rw [Nat.coprime_zero_left] at hcop
      exact hp.ne_one hcop
    · rintro ⟨hne0, hlt⟩
      refine ⟨hlt, (hp.coprime_iff_not_dvd.mpr ?_).symm⟩
      intro hdvd
      have hle : p ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hdvd
      omega
  rw [hfilt]
  have h0_mem : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
  have hfull : ∑ a ∈ (Finset.range p).erase 0, e ((a : ℝ) * (m : ℝ) / (p : ℝ)) =
      (∑ a ∈ Finset.range p, e ((a : ℝ) * (m : ℝ) / (p : ℝ))) - 1 := by
    have hadd := Finset.add_sum_erase (Finset.range p)
      (fun a : ℕ => e ((a : ℝ) * (m : ℝ) / (p : ℝ))) h0_mem
    have h0val : e (((0 : ℕ) : ℝ) * (m : ℝ) / (p : ℝ)) = 1 := by
      simp [h3_e_zero]
    rw [h0val] at hadd
    exact eq_sub_of_add_eq' hadd
  rw [hfull]
  split_ifs with hdvd
  · rcases hdvd with ⟨k, rfl⟩
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hterm : ∀ a ∈ Finset.range p, e ((a : ℝ) * (((p : ℤ) * k : ℤ) : ℝ) / (p : ℝ)) = 1 := by
      intro a _
      have heq : (a : ℝ) * (((p : ℤ) * k : ℤ) : ℝ) / (p : ℝ) = (((a : ℤ) * k : ℤ) : ℝ) := by
        push_cast
        field_simp [hp0]
      rw [heq]
      exact h3_e_int ((a : ℤ) * k)
    rw [Finset.sum_congr rfl hterm]
    simp
  · set ζ : ℂ := e ((m : ℝ) / (p : ℝ))
    have hζ_ne : ζ ≠ 1 := h3_e_div_ne_one hp.pos hdvd
    have hpow_eq : ∀ a : ℕ, e ((a : ℝ) * (m : ℝ) / (p : ℝ)) = ζ ^ a := by
      intro a
      dsimp [ζ]
      rw [show (a : ℝ) * (m : ℝ) / (p : ℝ) = (a : ℝ) * ((m : ℝ) / (p : ℝ)) by ring]
      exact h3_e_nat_mul a ((m : ℝ) / (p : ℝ))
    have hsum_ζ : ∑ a ∈ Finset.range p, e ((a : ℝ) * (m : ℝ) / (p : ℝ)) = 0 := by
      simp_rw [hpow_eq]
      have hgeom : (ζ - 1) * (∑ a ∈ Finset.range p, ζ ^ a) = ζ ^ p - 1 :=
        mul_geom_sum ζ p
      have hζp : ζ ^ p = 1 := by
        rw [← hpow_eq p]
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        rw [mul_div_cancel_left₀ (m : ℝ) hp0]
        exact h3_e_int m
      rw [hζp, sub_self] at hgeom
      rcases mul_eq_zero.mp hgeom with h1 | h2
      · exact absurd (sub_eq_zero.mp h1) hζ_ne
      · exact h2
    rw [hsum_ζ]
    ring

-- Section 2: CRT Multiplicativity of Gsum and cq

private lemma h3_cq_one (P : QuadParams) : P.cq 1 = 1 := by
  unfold QuadParams.cq QuadParams.Gsum
  have hfilt : (Finset.range 1).filter (fun a => Nat.Coprime a 1) = {0} := by
    ext a
    simp
  rw [hfilt, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one, Nat.totient_one]
  simp [Finset.range_one, h3_e_zero]

private lemma h3_cq_of_not_squarefree (P : QuadParams) {q : ℕ} (hnsq : ¬ Squarefree q) :
    P.cq q = 0 := by
  unfold QuadParams.cq
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
  simp

private lemma h3_fInt_congr (P : QuadParams) (b : ℤ) {q : ℕ} {x y : ℤ}
    (h : (q : ℤ) ∣ x - y) : (q : ℤ) ∣ P.fInt b x - P.fInt b y := by
  rcases h with ⟨k, hk⟩
  refine ⟨k * ((P.A : ℤ) * (x + y) + b), ?_⟩
  unfold QuadParams.fInt
  have hx : x = y + (q : ℤ) * k := by linarith
  rw [hx]
  ring

private def h3_crtR (m n r₁ r₂ : ℕ) : ℕ :=
  (Int.emod ((r₁ : ℤ) * (n : ℤ) * Nat.gcdB m n + (r₂ : ℤ) * (m : ℤ) * Nat.gcdA m n)
    ((m * n : ℕ) : ℤ)).toNat

private lemma h3_crtR_props {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n)
    (r₁ r₂ : ℕ) :
    h3_crtR m n r₁ r₂ < m * n ∧
    (m : ℤ) ∣ (h3_crtR m n r₁ r₂ : ℤ) - (r₁ : ℤ) ∧
    (n : ℤ) ∣ (h3_crtR m n r₁ r₂ : ℤ) - (r₂ : ℤ) := by
  have hmn_pos : 0 < m * n := Nat.mul_pos hm hn
  have hmnZ_pos : (0 : ℤ) < ((m * n : ℕ) : ℤ) := by exact_mod_cast hmn_pos
  set z : ℤ := (r₁ : ℤ) * (n : ℤ) * Nat.gcdB m n + (r₂ : ℤ) * (m : ℤ) * Nat.gcdA m n
  set rem : ℤ := Int.emod z ((m * n : ℕ) : ℤ)
  have hrem_nonneg : 0 ≤ rem := Int.emod_nonneg z hmnZ_pos.ne'
  have hrem_lt : rem < ((m * n : ℕ) : ℤ) := Int.emod_lt_of_pos z hmnZ_pos
  have hcast : ((h3_crtR m n r₁ r₂ : ℕ) : ℤ) = rem := by
    unfold h3_crtR
    exact Int.toNat_of_nonneg hrem_nonneg
  have hlt : h3_crtR m n r₁ r₂ < m * n := by
    zify
    rw [hcast]
    exact hrem_lt
  have hbez : (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
    have h1 := Nat.gcd_eq_gcd_ab m n
    rw [hmn.gcd_eq_one] at h1
    push_cast at h1
    exact h1.symm
  have hrem_sub_z : ((m * n : ℕ) : ℤ) ∣ rem - z := by
    refine ⟨- Int.ediv z ((m * n : ℕ) : ℤ), ?_⟩
    have hdiv := h3_int_mul_ediv_add_emod z ((m * n : ℕ) : ℤ)
    change Int.emod z ((m * n : ℕ) : ℤ) - z = ((m * n : ℕ) : ℤ) * (- Int.ediv z ((m * n : ℕ) : ℤ))
    linarith
  rcases hrem_sub_z with ⟨q, hq⟩
  have hrem_eq : rem = z + (m : ℤ) * (n : ℤ) * q := by push_cast at hq; linarith
  have hdvd_m : (m : ℤ) ∣ (h3_crtR m n r₁ r₂ : ℤ) - (r₁ : ℤ) := by
    rw [hcast, hrem_eq]
    refine ⟨(n : ℤ) * q + ((r₂ : ℤ) - (r₁ : ℤ)) * Nat.gcdA m n, ?_⟩
    dsimp [z]
    linear_combination (r₁ : ℤ) * hbez
  have hdvd_n : (n : ℤ) ∣ (h3_crtR m n r₁ r₂ : ℤ) - (r₂ : ℤ) := by
    rw [hcast, hrem_eq]
    refine ⟨(m : ℤ) * q + ((r₁ : ℤ) - (r₂ : ℤ)) * Nat.gcdB m n, ?_⟩
    dsimp [z]
    linear_combination (r₂ : ℤ) * hbez
  exact ⟨hlt, hdvd_m, hdvd_n⟩

private lemma h3_eq_of_dvd_sub_lt {m r r' : ℕ} (hr : r < m) (hr' : r' < m)
    (hdvd : (m : ℤ) ∣ (r : ℤ) - (r' : ℤ)) : r = r' := by
  rcases hdvd with ⟨k, hk⟩
  by_cases hk0 : k = 0
  · subst hk0
    omega
  · rcases lt_or_gt_of_ne hk0 with hneg | hpos
    · have hk_le : k ≤ -1 := by omega
      have hmul : (m : ℤ) * k ≤ -(m : ℤ) := by nlinarith
      omega
    · have hk_ge : 1 ≤ k := by omega
      have hmul : (m : ℤ) ≤ (m : ℤ) * k := by nlinarith
      omega

private lemma h3_crtR_bij {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) :
    Set.InjOn (fun p : ℕ × ℕ => h3_crtR m n p.1 p.2)
      ((Finset.range m ×ˢ Finset.range n : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ∧
    (Finset.range m ×ˢ Finset.range n).image (fun p : ℕ × ℕ => h3_crtR m n p.1 p.2) =
      Finset.range (m * n) := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => h3_crtR m n p.1 p.2)
      ((Finset.range m ×ˢ Finset.range n : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
    have h1 := h3_crtR_props hm hn hmn p₁.1 p₁.2
    have h2 := h3_crtR_props hm hn hmn p₂.1 p₂.2
    have hm_dvd : (m : ℤ) ∣ (p₁.1 : ℤ) - (p₂.1 : ℤ) := by
      have hd := dvd_sub h2.2.1 h1.2.1
      rw [heq] at hd
      have hsimp : ((h3_crtR m n p₂.1 p₂.2 : ℤ) - (p₂.1 : ℤ)) -
          ((h3_crtR m n p₂.1 p₂.2 : ℤ) - (p₁.1 : ℤ)) = (p₁.1 : ℤ) - (p₂.1 : ℤ) := by ring
      rwa [hsimp] at hd
    have hn_dvd : (n : ℤ) ∣ (p₁.2 : ℤ) - (p₂.2 : ℤ) := by
      have hd := dvd_sub h2.2.2 h1.2.2
      rw [heq] at hd
      have hsimp : ((h3_crtR m n p₂.1 p₂.2 : ℤ) - (p₂.2 : ℤ)) -
          ((h3_crtR m n p₂.1 p₂.2 : ℤ) - (p₁.2 : ℤ)) = (p₁.2 : ℤ) - (p₂.2 : ℤ) := by ring
      rwa [hsimp] at hd
    ext
    · exact h3_eq_of_dvd_sub_lt hp₁.1 hp₂.1 hm_dvd
    · exact h3_eq_of_dvd_sub_lt hp₁.2 hp₂.2 hn_dvd
  refine ⟨hinj, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨p, _, rfl⟩
    exact Finset.mem_range.mpr (h3_crtR_props hm hn hmn p.1 p.2).1
  · rw [Finset.card_image_of_injOn hinj, Finset.card_product,
      Finset.card_range, Finset.card_range, Finset.card_range]

private lemma h3_nat_div_add_mod (x y : ℕ) : y * (x / y) + Nat.mod x y = x :=
  Nat.div_add_mod x y

private def h3_crtA (m n a₁ a₂ : ℕ) : ℕ :=
  Nat.mod (a₁ * n + a₂ * m) (m * n)

private lemma h3_crtA_mod_dvd (m n a₁ a₂ : ℕ) :
    ((m * n : ℕ) : ℤ) ∣ ((h3_crtA m n a₁ a₂ : ℕ) : ℤ) - ((a₁ * n + a₂ * m : ℕ) : ℤ) := by
  unfold h3_crtA
  refine ⟨- ((a₁ * n + a₂ * m) / (m * n) : ℤ), ?_⟩
  have hdiv : (m * n) * ((a₁ * n + a₂ * m) / (m * n)) +
      Nat.mod (a₁ * n + a₂ * m) (m * n) = a₁ * n + a₂ * m :=
    h3_nat_div_add_mod (a₁ * n + a₂ * m) (m * n)
  have hdivZ : (((m * n) * ((a₁ * n + a₂ * m) / (m * n)) +
      Nat.mod (a₁ * n + a₂ * m) (m * n) : ℕ) : ℤ) = ((a₁ * n + a₂ * m : ℕ) : ℤ) :=
    congr_arg Nat.cast hdiv
  push_cast at hdivZ ⊢
  linarith

private lemma h3_coprime_of_dvd_sub {m x y : ℕ} (hd : (m : ℤ) ∣ (x : ℤ) - (y : ℤ))
    (h : Nat.Coprime y m) : Nat.Coprime x m := by
  rw [← Nat.isCoprime_iff_coprime] at h ⊢
  rcases h with ⟨u, v, huv⟩
  rcases hd with ⟨k, hk⟩
  exact ⟨u, v - u * k, by linear_combination huv + u * hk⟩

private lemma h3_crtA_e_split {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a₁ a₂ : ℕ) (z z₁ z₂ : ℤ)
    (hz₁ : (m : ℤ) ∣ z - z₁) (hz₂ : (n : ℤ) ∣ z - z₂) :
    e (((h3_crtA m n a₁ a₂ : ℕ) : ℝ) * (z : ℝ) / ((m * n : ℕ) : ℝ)) =
      e ((a₁ : ℝ) * (z₁ : ℝ) / (m : ℝ)) * e ((a₂ : ℝ) * (z₂ : ℝ) / (n : ℝ)) := by
  have hmn_pos : 0 < m * n := Nat.mul_pos hm hn
  have hmod_dvd := h3_crtA_mod_dvd m n a₁ a₂
  have hprod_dvd : ((m * n : ℕ) : ℤ) ∣
      ((h3_crtA m n a₁ a₂ : ℕ) : ℤ) * z - ((a₁ * n + a₂ * m : ℕ) : ℤ) * z := by
    rcases hmod_dvd with ⟨k, hk⟩
    refine ⟨k * z, ?_⟩
    calc ((h3_crtA m n a₁ a₂ : ℕ) : ℤ) * z - ((a₁ * n + a₂ * m : ℕ) : ℤ) * z
        = (((h3_crtA m n a₁ a₂ : ℕ) : ℤ) - ((a₁ * n + a₂ * m : ℕ) : ℤ)) * z := by ring
      _ = ((m * n : ℕ) : ℤ) * k * z := by rw [hk]
      _ = ((m * n : ℕ) : ℤ) * (k * z) := by ring
  have hcast1 : ((h3_crtA m n a₁ a₂ : ℕ) : ℝ) * (z : ℝ) =
      ((((h3_crtA m n a₁ a₂ : ℕ) : ℤ) * z : ℤ) : ℝ) := by push_cast; ring
  have hcast2 : (((a₁ * n + a₂ * m : ℕ) : ℤ) * z : ℤ) =
      ((a₁ : ℤ) * (n : ℤ) + (a₂ : ℤ) * (m : ℤ)) * z := by push_cast; ring
  rw [hcast1, h3_e_div_congr hmn_pos hprod_dvd, hcast2]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsplit : (((((a₁ : ℤ) * (n : ℤ) + (a₂ : ℤ) * (m : ℤ)) * z : ℤ) : ℝ) / ((m * n : ℕ) : ℝ)) =
      (((a₁ : ℤ) * z : ℤ) : ℝ) / (m : ℝ) + (((a₂ : ℤ) * z : ℤ) : ℝ) / (n : ℝ) := by
    push_cast
    field_simp [hm0, hn0]
  rw [hsplit, h3_e_add]
  have hd1 : (m : ℤ) ∣ (a₁ : ℤ) * z - (a₁ : ℤ) * z₁ := by
    rcases hz₁ with ⟨k, hk⟩
    exact ⟨(a₁ : ℤ) * k, by linear_combination (a₁ : ℤ) * hk⟩
  have hd2 : (n : ℤ) ∣ (a₂ : ℤ) * z - (a₂ : ℤ) * z₂ := by
    rcases hz₂ with ⟨k, hk⟩
    exact ⟨(a₂ : ℤ) * k, by linear_combination (a₂ : ℤ) * hk⟩
  rw [h3_e_div_congr hm hd1, h3_e_div_congr hn hd2]
  push_cast
  rfl

private lemma h3_Gsum_crt (P : QuadParams) (b : ℤ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) (a₁ a₂ : ℕ) :
    P.Gsum b (h3_crtA m n a₁ a₂) (m * n) = P.Gsum b a₁ m * P.Gsum b a₂ n := by
  unfold QuadParams.Gsum
  obtain ⟨hinj, himg⟩ := h3_crtR_bij hm hn hmn
  rw [← himg, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  obtain ⟨_, hd1, hd2⟩ := h3_crtR_props hm hn hmn r₁ r₂
  exact h3_crtA_e_split hm hn a₁ a₂
    (P.fInt b (h3_crtR m n r₁ r₂ : ℤ)) (P.fInt b (r₁ : ℤ)) (P.fInt b (r₂ : ℤ))
    (h3_fInt_congr P b hd1) (h3_fInt_congr P b hd2)

private lemma h3_crtA_bij {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) :
    let Um := (Finset.range m).filter (fun a => Nat.Coprime a m)
    let Un := (Finset.range n).filter (fun a => Nat.Coprime a n)
    let Umn := (Finset.range (m * n)).filter (fun a => Nat.Coprime a (m * n))
    Set.InjOn (fun p : ℕ × ℕ => h3_crtA m n p.1 p.2)
      ((Um ×ˢ Un : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ∧
    (Um ×ˢ Un).image (fun p : ℕ × ℕ => h3_crtA m n p.1 p.2) = Umn := by
  intro Um Un Umn
  have hmn_pos : 0 < m * n := Nat.mul_pos hm hn
  have hcopZ : IsCoprime (m : ℤ) (n : ℤ) := hmn.isCoprime
  have hinj : Set.InjOn (fun p : ℕ × ℕ => h3_crtA m n p.1 p.2)
      ((Um ×ˢ Un : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    have h1m : p₁.1 < m := Finset.mem_range.mp (Finset.mem_filter.mp hp₁.1).1
    have h1n : p₁.2 < n := Finset.mem_range.mp (Finset.mem_filter.mp hp₁.2).1
    have h2m : p₂.1 < m := Finset.mem_range.mp (Finset.mem_filter.mp hp₂.1).1
    have h2n : p₂.2 < n := Finset.mem_range.mp (Finset.mem_filter.mp hp₂.2).1
    have hmn_dvd : ((m * n : ℕ) : ℤ) ∣
        ((p₁.1 * n + p₁.2 * m : ℕ) : ℤ) - ((p₂.1 * n + p₂.2 * m : ℕ) : ℤ) := by
      have hd1 := h3_crtA_mod_dvd m n p₁.1 p₁.2
      have hd2 := h3_crtA_mod_dvd m n p₂.1 p₂.2
      rw [heq] at hd1
      have hsub := dvd_sub hd2 hd1
      have hsimp : (((h3_crtA m n p₂.1 p₂.2 : ℕ) : ℤ) - ((p₂.1 * n + p₂.2 * m : ℕ) : ℤ)) -
          (((h3_crtA m n p₂.1 p₂.2 : ℕ) : ℤ) - ((p₁.1 * n + p₁.2 * m : ℕ) : ℤ)) =
          ((p₁.1 * n + p₁.2 * m : ℕ) : ℤ) - ((p₂.1 * n + p₂.2 * m : ℕ) : ℤ) := by ring
      rwa [hsimp] at hsub
    rcases hmn_dvd with ⟨q, hq⟩
    have hm_dvd_n : (m : ℤ) ∣ (n : ℤ) * ((p₁.1 : ℤ) - (p₂.1 : ℤ)) := by
      refine ⟨(n : ℤ) * q - ((p₁.2 : ℤ) - (p₂.2 : ℤ)), ?_⟩
      push_cast at hq
      linarith
    have hm_dvd : (m : ℤ) ∣ (p₁.1 : ℤ) - (p₂.1 : ℤ) :=
      hcopZ.dvd_of_dvd_mul_left hm_dvd_n
    have hn_dvd_m : (n : ℤ) ∣ (m : ℤ) * ((p₁.2 : ℤ) - (p₂.2 : ℤ)) := by
      refine ⟨(m : ℤ) * q - ((p₁.1 : ℤ) - (p₂.1 : ℤ)), ?_⟩
      push_cast at hq
      linarith
    have hn_dvd : (n : ℤ) ∣ (p₁.2 : ℤ) - (p₂.2 : ℤ) :=
      hcopZ.symm.dvd_of_dvd_mul_left hn_dvd_m
    ext
    · exact h3_eq_of_dvd_sub_lt h1m h2m hm_dvd
    · exact h3_eq_of_dvd_sub_lt h1n h2n hn_dvd
  refine ⟨hinj, ?_⟩
  have hsub : (Um ×ˢ Un).image (fun p : ℕ × ℕ => h3_crtA m n p.1 p.2) ⊆ Umn := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨⟨a₁, a₂⟩, hp, rfl⟩
    rw [Finset.mem_product] at hp
    have hcop1 : Nat.Coprime a₁ m := (Finset.mem_filter.mp hp.1).2
    have hcop2 : Nat.Coprime a₂ n := (Finset.mem_filter.mp hp.2).2
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hmn_pos, ?_⟩
    rw [Nat.coprime_mul_iff_right]
    rcases h3_crtA_mod_dvd m n a₁ a₂ with ⟨k, hk⟩
    constructor
    · refine h3_coprime_of_dvd_sub (y := a₁ * n) ⟨(n : ℤ) * k + (a₂ : ℤ), ?_⟩
        (hcop1.mul_left hmn.symm)
      push_cast at hk ⊢
      linarith
    · refine h3_coprime_of_dvd_sub (y := a₂ * m) ⟨(m : ℤ) * k + (a₁ : ℤ), ?_⟩
        (hcop2.mul_left hmn)
      push_cast at hk ⊢
      linarith
  have hcard_tot : ∀ q : ℕ, ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = q.totient := by
    intro q
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp [Nat.coprime_comm]
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_product,
    hcard_tot m, hcard_tot n, hcard_tot (m * n), Nat.totient_mul hmn]

private lemma h3_cq_mul_coprime (P : QuadParams) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) :
    P.cq (m * n) = P.cq m * P.cq n := by
  unfold QuadParams.cq
  obtain ⟨hinj, himg⟩ := h3_crtA_bij hm hn hmn
  rw [← himg, Finset.sum_image hinj, Finset.sum_product]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn,
    Nat.totient_mul hmn]
  have hsum_eq :
      (∑ a₁ ∈ (Finset.range m).filter (fun a => Nat.Coprime a m),
        ∑ a₂ ∈ (Finset.range n).filter (fun a => Nat.Coprime a n),
          e ((h3_crtA m n a₁ a₂ : ℝ) * (P.c : ℝ) / ((m * n : ℕ) : ℝ)) *
            P.Gsum P.b₁ (h3_crtA m n a₁ a₂) (m * n) *
            P.trip.Gsum P.b₂ (h3_crtA m n a₁ a₂) (m * n) *
            P.trip.Gsum P.b₃ (h3_crtA m n a₁ a₂) (m * n)) =
      (∑ a₁ ∈ (Finset.range m).filter (fun a => Nat.Coprime a m),
        e ((a₁ : ℝ) * (P.c : ℝ) / (m : ℝ)) *
          P.Gsum P.b₁ a₁ m * P.trip.Gsum P.b₂ a₁ m * P.trip.Gsum P.b₃ a₁ m) *
      (∑ a₂ ∈ (Finset.range n).filter (fun a => Nat.Coprime a n),
        e ((a₂ : ℝ) * (P.c : ℝ) / (n : ℝ)) *
          P.Gsum P.b₁ a₂ n * P.trip.Gsum P.b₂ a₂ n * P.trip.Gsum P.b₃ a₂ n) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    have he := h3_crtA_e_split hm hn a₁ a₂ P.c P.c P.c ⟨0, by simp⟩ ⟨0, by simp⟩
    rw [he, h3_Gsum_crt P P.b₁ hm hn hmn a₁ a₂,
      h3_Gsum_crt P.trip P.b₂ hm hn hmn a₁ a₂,
      h3_Gsum_crt P.trip P.b₃ hm hn hmn a₁ a₂]
    ring
  rw [hsum_eq]
  push_cast
  ring

-- Section 3: Prime evaluation and real singular series term h3_cr

private def h3_rho (P : QuadParams) (p : ℕ) : ℕ :=
  ((Finset.range p ×ˢ (Finset.range p ×ˢ Finset.range p)).filter
    (fun r : ℕ × ℕ × ℕ => (p : ℤ) ∣ P.FInt (r.1 : ℤ) (r.2.1 : ℤ) (r.2.2 : ℤ))).card

private noncomputable def h3_cp (P : QuadParams) (p : ℕ) : ℝ :=
  ((p : ℝ) ^ 2 - (h3_rho P p : ℝ)) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))

private noncomputable def h3_cr (P : QuadParams) (q : ℕ) : ℝ :=
  if Squarefree q then ∏ p ∈ q.primeFactors, h3_cp P p else 0

private lemma h3_cq_prime (P : QuadParams) {p : ℕ} (hp : Nat.Prime p) :
    P.cq p = (h3_cp P p : ℂ) := by
  unfold QuadParams.cq
  rw [ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp]
  set T3 : Finset (ℕ × ℕ × ℕ) := Finset.range p ×ˢ (Finset.range p ×ˢ Finset.range p)
  have htriple : ∀ a : ℕ,
      e ((a : ℝ) * (P.c : ℝ) / (p : ℝ)) *
        P.Gsum P.b₁ a p * P.trip.Gsum P.b₂ a p * P.trip.Gsum P.b₃ a p =
      ∑ r ∈ T3, e ((a : ℝ) * (P.FInt (r.1 : ℤ) (r.2.1 : ℤ) (r.2.2 : ℤ) : ℝ) / (p : ℝ)) := by
    intro a
    unfold QuadParams.Gsum
    have h1 : e ((a : ℝ) * (P.c : ℝ) / (p : ℝ)) *
        ∑ r ∈ Finset.range p, e ((a : ℝ) * (P.fInt P.b₁ (r : ℤ) : ℝ) / (p : ℝ)) =
      ∑ r₁ ∈ Finset.range p, e ((a : ℝ) * (P.c : ℝ) / (p : ℝ)) *
        e ((a : ℝ) * (P.fInt P.b₁ (r₁ : ℤ) : ℝ) / (p : ℝ)) := Finset.mul_sum _ _ _
    rw [h1, Finset.sum_mul, Finset.sum_mul]
    dsimp only [T3]
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₃ _ => ?_
    unfold QuadParams.FInt
    have hsplit : (a : ℝ) *
        ((P.c + P.fInt P.b₁ (r₁ : ℤ) + P.trip.fInt P.b₂ (r₂ : ℤ) + P.trip.fInt P.b₃ (r₃ : ℤ) : ℤ) : ℝ) /
        (p : ℝ) =
      (a : ℝ) * (P.c : ℝ) / (p : ℝ) + (a : ℝ) * (P.fInt P.b₁ (r₁ : ℤ) : ℝ) / (p : ℝ) +
      (a : ℝ) * (P.trip.fInt P.b₂ (r₂ : ℤ) : ℝ) / (p : ℝ) +
      (a : ℝ) * (P.trip.fInt P.b₃ (r₃ : ℤ) : ℝ) / (p : ℝ) := by push_cast; ring
    rw [hsplit, h3_e_add, h3_e_add, h3_e_add]; ring
  simp_rw [htriple]
  rw [Finset.sum_comm]
  simp_rw [h3_prime_unit_sum hp]
  have hcard_T3 : T3.card = p ^ 3 := by
    dsimp [T3]
    rw [Finset.card_product, Finset.card_product, Finset.card_range]
    ring
  have hite_eq : ∀ r : ℕ × ℕ × ℕ,
      (if (p : ℤ) ∣ P.FInt (r.1 : ℤ) (r.2.1 : ℤ) (r.2.2 : ℤ) then ((p : ℂ) - 1) else (-1 : ℂ)) =
      (if (p : ℤ) ∣ P.FInt (r.1 : ℤ) (r.2.1 : ℤ) (r.2.2 : ℤ) then (p : ℂ) else 0) - 1 := by
    intro r
    split_ifs <;> ring
  simp_rw [hite_eq]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  have hsum1 : ∑ _r ∈ T3.filter
      (fun r : ℕ × ℕ × ℕ => (p : ℤ) ∣ P.FInt (r.1 : ℤ) (r.2.1 : ℤ) (r.2.2 : ℤ)), (p : ℂ) =
      (h3_rho P p : ℂ) * (p : ℂ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    rfl
  have hsum2 : ∑ _r ∈ T3, (1 : ℂ) = ((p : ℂ) ^ 3) := by
    rw [Finset.sum_const, hcard_T3, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum1, hsum2]
  unfold h3_cp
  have hp2 : 2 ≤ p := hp.two_le
  have hcast_sub : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := Nat.cast_sub hp.one_lt.le
  rw [hcast_sub]
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1_ne : (p : ℂ) - 1 ≠ 0 := by
    have hp1_real : ((p : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    exact_mod_cast hp1_real
  push_cast
  field_simp [hp_ne, hp1_ne]
  ring

private lemma h3_prime_ndvd_prod {p : ℕ} {S : Finset ℕ} (hp : Nat.Prime p)
    (hS : ∀ r ∈ S, Nat.Prime r) (hp_not : p ∉ S) : ¬ (p ∣ ∏ r ∈ S, r) := by
  intro hdvd
  obtain ⟨r, hr, hpr⟩ := hp.prime.exists_mem_finset_dvd hdvd
  rcases (Nat.dvd_prime (hS r hr)).mp hpr with h1 | rfl
  · exact hp.ne_one h1
  · exact hp_not hr

private lemma h3_cq_prod_primes (P : QuadParams) {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) :
    P.cq (∏ p ∈ S, p) = ((∏ p ∈ S, h3_cp P p : ℝ) : ℂ) := by
  induction S using Finset.cons_induction with
  | empty => simp [h3_cq_one]
  | cons p S hp_not_mem ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_cons_self p S)
    have hS' : ∀ r ∈ S, Nat.Prime r := fun r hr => hS r (Finset.mem_cons.mpr (Or.inr hr))
    have hm_pos : 0 < ∏ r ∈ S, r := Finset.prod_pos fun r hr => (hS' r hr).pos
    have hcop : Nat.Coprime p (∏ r ∈ S, r) :=
      hp.coprime_iff_not_dvd.mpr (h3_prime_ndvd_prod hp hS' hp_not_mem)
    rw [Finset.prod_cons, Finset.prod_cons, h3_cq_mul_coprime P hp.pos hm_pos hcop,
      h3_cq_prime P hp, ih hS']
    push_cast; rfl

private lemma h3_squarefree_eq_prod_primeFactors :
    ∀ q : ℕ, 1 ≤ q → Squarefree q → (∏ p ∈ q.primeFactors, p) = q := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq1 hsq
    by_cases hq_eq : q = 1
    · subst hq_eq; simp
    · set p := q.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hq_eq
      set m := q / p
      have hpm_eq : p * m = q := Nat.mul_div_cancel' (Nat.minFac_dvd q)
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hpm_eq; omega)
      have hpm_ndvd : ¬ p ∣ m := fun hdiv =>
        hp.not_isUnit (hsq p (by rw [← hpm_eq]; exact mul_dvd_mul_left p hdiv))
      have hmsq : Squarefree m := fun x hx => hsq x (by rw [← hpm_eq]; exact dvd_mul_of_dvd_right hx p)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm_ndvd
      have hpf : q.primeFactors = insert p m.primeFactors := by
        rw [← hpm_eq, Nat.Coprime.primeFactors_mul hcop, hp.primeFactors]; ext x; simp
      have hp_not_mem : p ∉ m.primeFactors := by simp [Nat.mem_primeFactors, hpm_ndvd]
      rw [hpf, Finset.prod_insert hp_not_mem, ih m (Nat.div_lt_self (by omega) hp.one_lt) hm1 hmsq, hpm_eq]

private lemma h3_cq_eq_cr (P : QuadParams) {q : ℕ} (hq : 1 ≤ q) :
    P.cq q = (h3_cr P q : ℂ) := by
  unfold h3_cr
  by_cases hsq : Squarefree q
  · rw [ite_eq_left hsq]
    have hprod := h3_squarefree_eq_prod_primeFactors q hq hsq
    conv_lhs => rw [← hprod]
    exact h3_cq_prod_primes P (fun p hp => (Nat.mem_primeFactors.mp hp).1)
  · rw [ite_eq_right hsq, h3_cq_of_not_squarefree P hsq]
    simp

-- Section 4: Mod-p ternary quadratic solution counts in ZMod p

private lemma h3_zmod_intCast_eq_zero_iff (p : ℕ) (m : ℤ) :
    ((m : ZMod p) = 0) ↔ ((p : ℤ) ∣ m) := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact_mod_cast ZMod.natCast_eq_zero_iff n p
  · push_cast
    rw [neg_eq_zero, dvd_neg]
    exact_mod_cast ZMod.natCast_eq_zero_iff n p

private lemma h3_range_zmod_bij {p : ℕ} (hp : 0 < p) :
    haveI : NeZero p := ⟨hp.ne'⟩
    Set.InjOn (fun r : ℕ => (r : ZMod p)) ((Finset.range p : Finset ℕ) : Set ℕ) ∧
    (Finset.range p).image (fun r : ℕ => (r : ZMod p)) = Finset.univ := by
  have : NeZero p := ⟨hp.ne'⟩
  have hinj : Set.InjOn (fun r : ℕ => (r : ZMod p)) ((Finset.range p : Finset ℕ) : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have hdiff : (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ZMod p) = 0 := by
      push_cast
      exact sub_eq_zero.mpr heq
    have hdvd : (p : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) :=
      (h3_zmod_intCast_eq_zero_iff p ((r₁ : ℤ) - (r₂ : ℤ))).mp hdiff
    exact h3_eq_of_dvd_sub_lt hr₁ hr₂ hdvd
  refine ⟨hinj, ?_⟩
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, ZMod.card p, Finset.card_image_of_injOn hinj, Finset.card_range]

private lemma h3_rho_eq_zmod_card (P : QuadParams) {p : ℕ} (hp : Nat.Prime p) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    h3_rho P p =
      ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
        (fun x => (P.c : ZMod p) +
          ((P.A : ZMod p) * x.1 ^ 2 + (P.b₁ : ZMod p) * x.1) +
          ((P.trip.A : ZMod p) * x.2.1 ^ 2 + (P.b₂ : ZMod p) * x.2.1) +
          ((P.trip.A : ZMod p) * x.2.2 ^ 2 + (P.b₃ : ZMod p) * x.2.2) = 0)).card := by
  have : NeZero p := ⟨hp.ne_zero⟩
  unfold h3_rho
  obtain ⟨hinj1, himg1⟩ := h3_range_zmod_bij hp.pos
  set S3 := Finset.range p ×ˢ (Finset.range p ×ˢ Finset.range p)
  let φ : ℕ × ℕ × ℕ → ZMod p × ZMod p × ZMod p :=
    fun r => ((r.1 : ZMod p), (r.2.1 : ZMod p), (r.2.2 : ZMod p))
  have hinj3 : Set.InjOn φ (S3 : Set (ℕ × ℕ × ℕ)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product] at hr₁ hr₂
    rcases Prod.mk.inj heq with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    ext
    · exact hinj1 hr₁.1 hr₂.1 h1
    · exact hinj1 hr₁.2.1 hr₂.2.1 h2
    · exact hinj1 hr₁.2.2 hr₂.2.2 h3
  have himg3 : S3.image φ = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn hinj3]
    dsimp only [S3]
    rw [Finset.card_product, Finset.card_product, Finset.card_range,
      Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card p]
  let predZ : ZMod p × ZMod p × ZMod p → Prop :=
    fun x => (P.c : ZMod p) +
      ((P.A : ZMod p) * x.1 ^ 2 + (P.b₁ : ZMod p) * x.1) +
      ((P.trip.A : ZMod p) * x.2.1 ^ 2 + (P.b₂ : ZMod p) * x.2.1) +
      ((P.trip.A : ZMod p) * x.2.2 ^ 2 + (P.b₃ : ZMod p) * x.2.2) = 0
  have hpred : ∀ r : ℕ × ℕ × ℕ,
      ((p : ℤ) ∣ P.FInt (r.1 : ℤ) (r.2.1 : ℤ) (r.2.2 : ℤ)) ↔ predZ (φ r) := by
    intro r
    rw [← h3_zmod_intCast_eq_zero_iff p (P.FInt (r.1 : ℤ) (r.2.1 : ℤ) (r.2.2 : ℤ))]
    unfold QuadParams.FInt QuadParams.fInt
    dsimp [predZ, φ]
    push_cast
    rfl
  have hfilt_img : (S3.filter (fun r => (p : ℤ) ∣ P.FInt (r.1 : ℤ) (r.2.1 : ℤ) (r.2.2 : ℤ))).image φ =
      (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter predZ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, ⟨hr, hdvd⟩, rfl⟩
      exact (hpred r).mp hdvd
    · intro hx
      have hx_mem : x ∈ S3.image φ := by rw [himg3]; exact Finset.mem_univ x
      rcases Finset.mem_image.mp hx_mem with ⟨r, hr, rfl⟩
      exact ⟨r, ⟨hr, (hpred r).mpr hx⟩, rfl⟩
  rw [← hfilt_img, Finset.card_image_of_injOn]
  exact hinj3.mono (Finset.coe_subset.mpr (Finset.filter_subset _ S3))

private lemma h3_affine_lead_card {p : ℕ} [Fact p.Prime] (γ β₁ β₂ β₃ : ZMod p) (h1 : β₁ ≠ 0) :
    ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
      (fun x => γ + β₁ * x.1 + β₂ * x.2.1 + β₃ * x.2.2 = 0)).card = p ^ 2 := by
  let ψ : ZMod p × ZMod p → ZMod p × ZMod p × ZMod p :=
    fun y => (- β₁⁻¹ * (γ + β₂ * y.1 + β₃ * y.2), y.1, y.2)
  have hinj : Function.Injective ψ := fun _ _ heq => (Prod.mk.inj heq).2
  have himg : (Finset.univ : Finset (ZMod p × ZMod p)).image ψ =
      (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
        (fun x => γ + β₁ * x.1 + β₂ * x.2.1 + β₃ * x.2.2 = 0) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨y, rfl⟩
      dsimp [ψ]
      have hmul : β₁ * (- β₁⁻¹ * (γ + β₂ * y.1 + β₃ * y.2)) = -(γ + β₂ * y.1 + β₃ * y.2) := by
        calc β₁ * (- β₁⁻¹ * (γ + β₂ * y.1 + β₃ * y.2))
            = - (β₁ * β₁⁻¹) * (γ + β₂ * y.1 + β₃ * y.2) := by ring
          _ = -(γ + β₂ * y.1 + β₃ * y.2) := by rw [mul_inv_cancel₀ h1]; ring
      rw [hmul]
      ring
    · intro hx
      refine ⟨(x.2.1, x.2.2), ?_⟩
      dsimp [ψ]
      ext
      · have hx1 : -(γ + β₂ * x.2.1 + β₃ * x.2.2) = β₁ * x.1 := by linear_combination -hx
        calc - β₁⁻¹ * (γ + β₂ * x.2.1 + β₃ * x.2.2)
            = β₁⁻¹ * (-(γ + β₂ * x.2.1 + β₃ * x.2.2)) := by ring
          _ = β₁⁻¹ * (β₁ * x.1) := by rw [hx1]
          _ = x.1 := by rw [← mul_assoc, inv_mul_cancel₀ h1, one_mul]
      · rfl
      · rfl
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_prod, ZMod.card p, sq]

private lemma h3_affine_zmod_card {p : ℕ} [Fact p.Prime] (γ β₁ β₂ β₃ : ZMod p)
    (hγ : γ ≠ 0) :
    let cardS := ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
      (fun x => γ + β₁ * x.1 + β₂ * x.2.1 + β₃ * x.2.2 = 0)).card
    cardS = 0 ∨ cardS = p ^ 2 := by
  intro cardS
  by_cases h1 : β₁ ≠ 0
  · exact Or.inr (h3_affine_lead_card γ β₁ β₂ β₃ h1)
  · push Not at h1
    by_cases h2 : β₂ ≠ 0
    · right
      let σ : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p :=
        fun x => (x.2.1, x.1, x.2.2)
      have hinj : Function.Injective σ := by
        intro u v h
        rcases Prod.mk.inj h with ⟨ha, hb⟩
        rcases Prod.mk.inj hb with ⟨hc, hd⟩
        exact Prod.ext hc (Prod.ext ha hd)
      have himg : ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
          (fun y => γ + β₂ * y.1 + β₁ * y.2.1 + β₃ * y.2.2 = 0)).image σ =
        (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
          (fun x => γ + β₁ * x.1 + β₂ * x.2.1 + β₃ * x.2.2 = 0) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨y, hy, heq⟩ => by subst heq; dsimp [σ]; linear_combination hy,
          fun hx => ⟨σ x, by dsimp [σ]; linear_combination hx,
            Prod.ext rfl (Prod.ext rfl rfl)⟩⟩
      dsimp [cardS]
      rw [← himg, Finset.card_image_of_injective _ hinj]
      exact h3_affine_lead_card γ β₂ β₁ β₃ h2
    · push Not at h2
      by_cases h3 : β₃ ≠ 0
      · right
        let σ : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p :=
          fun x => (x.2.2, x.2.1, x.1)
        have hinj : Function.Injective σ := by
          intro u v h
          rcases Prod.mk.inj h with ⟨ha, hb⟩
          rcases Prod.mk.inj hb with ⟨hc, hd⟩
          exact Prod.ext hd (Prod.ext hc ha)
        have himg : ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
            (fun y => γ + β₃ * y.1 + β₂ * y.2.1 + β₁ * y.2.2 = 0)).image σ =
          (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
            (fun x => γ + β₁ * x.1 + β₂ * x.2.1 + β₃ * x.2.2 = 0) := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨y, hy, heq⟩ => by subst heq; dsimp [σ]; linear_combination hy,
            fun hx => ⟨σ x, by dsimp [σ]; linear_combination hx,
              Prod.ext rfl (Prod.ext rfl rfl)⟩⟩
        dsimp [cardS]
        rw [← himg, Finset.card_image_of_injective _ hinj]
        exact h3_affine_lead_card γ β₃ β₂ β₁ h3
      · push Not at h3
        left
        dsimp [cardS]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _
        simp [h1, h2, h3, hγ]

private lemma h3_cp_of_dvd_A (P : QuadParams) {p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ P.A) :
    0 ≤ h3_cp P p ∧ h3_cp P p ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hA0 : (P.A : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff P.A p).mpr hdvd
  have hc_ndvd : ¬ ((p : ℤ) ∣ P.c) := P.hcop p hp hdvd
  have hc_ne : (P.c : ZMod p) ≠ 0 := fun h0 => hc_ndvd ((h3_zmod_intCast_eq_zero_iff p P.c).mp h0)
  have hrho : h3_rho P p = 0 ∨ h3_rho P p = p ^ 2 := by
    rw [h3_rho_eq_zmod_card P hp]
    simp only [QuadParams.tripA, Nat.cast_mul, hA0, mul_zero, zero_mul, zero_add]
    exact h3_affine_zmod_card (P.c : ZMod p) (P.b₁ : ZMod p) (P.b₂ : ZMod p) (P.b₃ : ZMod p) hc_ne
  unfold h3_cp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  rcases hrho with h0 | hp_sq
  · rw [h0]
    push_cast
    rw [sub_zero]
    have hval : (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) = 1 / ((p : ℝ) - 1) := by
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    rw [hval]
    constructor
    · exact div_nonneg zero_le_one (by linarith)
    · rw [div_le_one (by linarith)]
      linarith
  · rw [hp_sq]
    push_cast
    rw [sub_self, zero_div]
    norm_num

private lemma h3_sq_fiber_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F] (t : F) :
    ((Finset.univ : Finset F).filter (fun x => x ^ 2 = t)).card ≤ 2 := by
  by_cases hne : ((Finset.univ : Finset F).filter (fun x => x ^ 2 = t)).Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    have hx₀_sq : x₀ ^ 2 = t := (Finset.mem_filter.mp hx₀).2
    have hsub : (Finset.univ : Finset F).filter (fun x => x ^ 2 = t) ⊆ {x₀, -x₀} := by
      intro x hx
      have hx_sq : x ^ 2 = x₀ ^ 2 := by rw [(Finset.mem_filter.mp hx).2, hx₀_sq]
      have hfac : (x - x₀) * (x + x₀) = 0 := by linear_combination hx_sq
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le x₀ {-x₀})
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

private lemma h3_exists_sq_add_sq_eq {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (r : ZMod p) :
    ∃ a b : ZMod p, a ^ 2 + b ^ 2 = r := by
  have hp : Nat.Prime p := Fact.out
  have hp_mod2 : ¬ (2 ∣ p) := by
    intro hdvd
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
    · omega
    · exact hp_odd h2.symm
  set S₁ : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).image (fun a => a ^ 2)
  have h2S₁ : p ≤ 2 * S₁.card := by
    have hcov : (Finset.univ : Finset (ZMod p)).card =
        ∑ u ∈ S₁, ((Finset.univ : Finset (ZMod p)).filter (fun a => a ^ 2 = u)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext a
        simp [S₁]
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        apply hne
        rw [← (Finset.mem_filter.mp ha₁).2, ← (Finset.mem_filter.mp ha₂).2]
    rw [Finset.card_univ, ZMod.card p] at hcov
    calc p = ∑ u ∈ S₁, ((Finset.univ : Finset (ZMod p)).filter (fun a => a ^ 2 = u)).card := hcov
      _ ≤ ∑ _u ∈ S₁, 2 := Finset.sum_le_sum fun u _ => h3_sq_fiber_le_two u
      _ = 2 * S₁.card := by simp [Nat.mul_comm]
  have hp1_le : p + 1 ≤ 2 * S₁.card := by
    by_contra hlt
    have heq : p = 2 * S₁.card := by omega
    exact hp_mod2 ⟨S₁.card, heq⟩
  set S₂ : Finset (ZMod p) := S₁.image (fun u => r - u)
  have hinj_neg : Function.Injective (fun u : ZMod p => r - u) := by
    intro u₁ u₂ heq
    linear_combination -heq
  have hcard_S₂ : S₂.card = S₁.card := Finset.card_image_of_injective S₁ hinj_neg
  have hunion_le : (S₁ ∪ S₂).card ≤ p := by
    calc (S₁ ∪ S₂).card ≤ (Finset.univ : Finset (ZMod p)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = p := by rw [Finset.card_univ, ZMod.card p]
  have hinter_pos : 0 < (S₁ ∩ S₂).card := by
    have hrel := Finset.card_union_add_card_inter S₁ S₂
    omega
  rcases Finset.card_pos.mp hinter_pos with ⟨u, hu⟩
  rw [Finset.mem_inter] at hu
  rcases Finset.mem_image.mp hu.1 with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hu.2 with ⟨v, hv, huv⟩
  rcases Finset.mem_image.mp hv with ⟨b, _, rfl⟩
  refine ⟨a, b, ?_⟩
  linear_combination -huv

private lemma h3_reduce {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (h3 : (3 : ZMod p) ≠ 0)
    (α γ b₁ b₂ b₃ : ZMod p) :
    ∃ β₂ β₃ : ZMod p,
      ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
        (fun x => γ + (α * x.1 ^ 2 + b₁ * x.1) +
          (3 * α * x.2.1 ^ 2 + b₂ * x.2.1) + (3 * α * x.2.2 ^ 2 + b₃ * x.2.2) = 0)).card =
      ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
        (fun x => γ + (α * x.1 ^ 2 + b₁ * x.1) +
          (α * x.2.1 ^ 2 + β₂ * x.2.1) + (α * x.2.2 ^ 2 + β₃ * x.2.2) = 0)).card := by
  obtain ⟨l, m, hlm⟩ := h3_exists_sq_add_sq_eq hp_odd (3 : ZMod p)
  let ψ : ZMod p × ZMod p → ZMod p × ZMod p := fun x =>
    (l * x.1 + m * x.2, m * x.1 - l * x.2)
  have hψ_inj : Function.Injective ψ := by
    intro x y he
    have h₁ : l * x.1 + m * x.2 = l * y.1 + m * y.2 := congrArg Prod.fst he
    have h₂ : m * x.1 - l * x.2 = m * y.1 - l * y.2 := congrArg Prod.snd he
    apply Prod.ext
    · apply mul_left_cancel₀ h3
      linear_combination l * h₁ + m * h₂ - (x.1 - y.1) * hlm
    · apply mul_left_cancel₀ h3
      linear_combination m * h₁ - l * h₂ - (x.2 - y.2) * hlm
  have hψ_surj : Function.Surjective ψ := Finite.injective_iff_surjective.mp hψ_inj
  obtain ⟨⟨β₂, β₃⟩, hβ⟩ := hψ_surj (b₂, b₃)
  have hβ₂ : l * β₂ + m * β₃ = b₂ := congrArg Prod.fst hβ
  have hβ₃ : m * β₂ - l * β₃ = b₃ := congrArg Prod.snd hβ
  refine ⟨β₂, β₃, ?_⟩
  let φ : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p := fun x => (x.1, ψ x.2)
  have hφ_inj : Function.Injective φ := by
    intro x y he
    exact Prod.ext (Prod.mk.inj he).1 (hψ_inj (Prod.mk.inj he).2)
  have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp hφ_inj
  have hrel : ∀ x : ZMod p × ZMod p × ZMod p,
      (γ + (α * x.1 ^ 2 + b₁ * x.1) +
        (3 * α * x.2.1 ^ 2 + b₂ * x.2.1) + (3 * α * x.2.2 ^ 2 + b₃ * x.2.2) = 0) ↔
      (γ + (α * (φ x).1 ^ 2 + b₁ * (φ x).1) +
        (α * (φ x).2.1 ^ 2 + β₂ * (φ x).2.1) + (α * (φ x).2.2 ^ 2 + β₃ * (φ x).2.2) = 0) := by
    intro x
    dsimp [φ, ψ]
    rw [← hβ₂, ← hβ₃]
    apply iff_of_eq
    congr 1
    linear_combination -α * (x.2.1 ^ 2 + x.2.2 ^ 2) * hlm
  rw [← Finset.card_image_of_injective _ hφ_inj]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hrel y).mp hy
  · intro hx
    obtain ⟨y, hy⟩ := hφ_surj x
    exact ⟨y, (hrel y).mpr (by rw [hy]; exact hx), hy⟩


private lemma h3_hyperbolic_zmod_card {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (Δ₀ : ZMod p) :
    ∃ k : ℕ, k ≤ 2 ∧
      ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
        (fun x => 4 * x.1 * x.2.1 - x.2.2 ^ 2 + Δ₀ = 0)).card = p * (p - 1) + p * k := by
  have hp : Nat.Prime p := Fact.out
  have h4 : (4 : ZMod p) ≠ 0 := by
    have h4eq : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [h4eq]
    exact mul_ne_zero h2 h2
  set R : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = Δ₀)
  refine ⟨R.card, h3_sq_fiber_le_two Δ₀, ?_⟩
  have hfiber : ∀ u : ZMod p,
      ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun st => 4 * st.1 * st.2 - u ^ 2 + Δ₀ = 0)).card =
      (p - 1) + (if u ^ 2 = Δ₀ then p else 0) := by
    intro u
    by_cases hu : u ^ 2 = Δ₀
    · rw [ite_eq_left hu]
      have hcond : ∀ st : ZMod p × ZMod p,
          (4 * st.1 * st.2 - u ^ 2 + Δ₀ = 0) ↔ (st.1 = 0 ∨ st.2 = 0) := by
        intro st
        rw [hu, show 4 * st.1 * st.2 - Δ₀ + Δ₀ = 4 * (st.1 * st.2) by ring]
        rw [mul_eq_zero, or_iff_right h4, mul_eq_zero]
      simp_rw [hcond]
      let A₁ : Finset (ZMod p × ZMod p) :=
        (Finset.univ : Finset (ZMod p)).image (fun t => (0, t))
      let A₂ : Finset (ZMod p × ZMod p) :=
        ((Finset.univ : Finset (ZMod p)).erase 0).image (fun s => (s, 0))
      have hunion : (Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun st => st.1 = 0 ∨ st.2 = 0) = A₁ ∪ A₂ := by
        ext st
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Finset.mem_erase, A₁, A₂]
        constructor
        · rintro (h1 | h2)
          · exact Or.inl ⟨st.2, Prod.ext h1.symm rfl⟩
          · by_cases hs0 : st.1 = 0
            · exact Or.inl ⟨st.2, Prod.ext hs0.symm rfl⟩
            · exact Or.inr ⟨st.1, ⟨hs0, trivial⟩, Prod.ext rfl h2.symm⟩
        · rintro (⟨t, rfl⟩ | ⟨s, _, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr rfl
      have hdisj : Disjoint A₁ A₂ := by
        rw [Finset.disjoint_left]
        intro st h1 h2
        rcases Finset.mem_image.mp h1 with ⟨t, _, hst1⟩
        rcases Finset.mem_image.mp h2 with ⟨s, hs, hst2⟩
        have hs_ne : s ≠ 0 := (Finset.mem_erase.mp hs).1
        have h0s : (0 : ZMod p) = s := (Prod.mk.inj (hst1.trans hst2.symm)).1
        exact hs_ne h0s.symm
      have hcard1 : A₁.card = p := by
        dsimp [A₁]
        rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => (Prod.mk.inj h).2),
          Finset.card_univ, ZMod.card p]
      have hcard2 : A₂.card = p - 1 := by
        dsimp [A₂]
        rw [Finset.card_image_of_injective _ (fun s₁ s₂ h => (Prod.mk.inj h).1),
          Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcard1, hcard2, Nat.add_comm]
    · rw [ite_eq_right hu, Nat.add_zero]
      have hdiff_ne : u ^ 2 - Δ₀ ≠ 0 := sub_ne_zero.mpr hu
      let ψ : ZMod p → ZMod p × ZMod p := fun s => (s, (4 * s)⁻¹ * (u ^ 2 - Δ₀))
      have hinj : Function.Injective ψ := fun s₁ s₂ h => (Prod.mk.inj h).1
      have himg : ((Finset.univ : Finset (ZMod p)).erase 0).image ψ =
          (Finset.univ : Finset (ZMod p × ZMod p)).filter
            (fun st => 4 * st.1 * st.2 - u ^ 2 + Δ₀ = 0) := by
        ext st
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_filter, true_and]
        constructor
        · rintro ⟨s, hs0, rfl⟩
          dsimp [ψ]
          have h4s : 4 * s ≠ 0 := mul_ne_zero h4 hs0
          calc 4 * s * ((4 * s)⁻¹ * (u ^ 2 - Δ₀)) - u ^ 2 + Δ₀
              = ((4 * s) * (4 * s)⁻¹) * (u ^ 2 - Δ₀) - u ^ 2 + Δ₀ := by ring
            _ = 0 := by rw [mul_inv_cancel₀ h4s]; ring
        · intro hst
          have hs0 : st.1 ≠ 0 := by
            intro h0
            rw [h0] at hst
            apply hdiff_ne
            linear_combination -hst
          have h4s : 4 * st.1 ≠ 0 := mul_ne_zero h4 hs0
          refine ⟨st.1, hs0, ?_⟩
          dsimp [ψ]
          ext
          · rfl
          · have hst2 : (4 * st.1) * st.2 = u ^ 2 - Δ₀ := by linear_combination hst
            calc (4 * st.1)⁻¹ * (u ^ 2 - Δ₀)
                = (4 * st.1)⁻¹ * ((4 * st.1) * st.2) := by rw [← hst2]
              _ = ((4 * st.1)⁻¹ * (4 * st.1)) * st.2 := by ring
              _ = st.2 := by rw [inv_mul_cancel₀ h4s, one_mul]
      rw [← himg, Finset.card_image_of_injective _ hinj,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
  have htotal : ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
      (fun x => 4 * x.1 * x.2.1 - x.2.2 ^ 2 + Δ₀ = 0)).card =
      ∑ u ∈ (Finset.univ : Finset (ZMod p)),
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun st => 4 * st.1 * st.2 - u ^ 2 + Δ₀ = 0)).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ s : ZMod p,
        (∑ t ∈ (Finset.univ : Finset (ZMod p)), ∑ u ∈ (Finset.univ : Finset (ZMod p)),
          if 4 * s * t - u ^ 2 + Δ₀ = 0 then (1 : ℕ) else 0) =
        ∑ u ∈ (Finset.univ : Finset (ZMod p)), ∑ t ∈ (Finset.univ : Finset (ZMod p)),
          if 4 * s * t - u ^ 2 + Δ₀ = 0 then (1 : ℕ) else 0 := fun _ => Finset.sum_comm
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [htotal]
  simp_rw [hfiber]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card p, smul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm R.card p]

private lemma h3_cp_of_not_dvd_A (P : QuadParams) {p : ℕ} (hp : Nat.Prime p)
    (hndvd : ¬ (p ∣ P.A)) :
    |h3_cp P p| ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) ∧
    |h3_cp P p| ≤ 1 / (Real.sqrt (p : ℝ)) ^ 3 := by
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    apply hndvd
    unfold QuadParams.A
    exact ⟨2 * P.D, by ring⟩
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have : Fact p.Prime := ⟨hp⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
    · exact hp.ne_one h1
    · exact hp_ne2 h2
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    have h4eq : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [h4eq]
    exact mul_ne_zero h2_ne h2_ne
  have hA_ne : (P.A : ZMod p) ≠ 0 := fun h0 => hndvd ((ZMod.natCast_eq_zero_iff P.A p).mp h0)
  set α : ZMod p := (P.A : ZMod p)
  set β₁ : ZMod p := (P.b₁ : ZMod p)
  set γ : ZMod p := (P.c : ZMod p)
  have hthree_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    exact hndvd (hdvd.trans (P.h3.trans (dvd_mul_left _ _)))
  obtain ⟨β₂, β₃, hreduce⟩ := h3_reduce hp_ne2 hthree_ne α γ β₁ P.b₂ P.b₃
  set Δ₀ : ZMod p := 4 * α * γ - β₁ ^ 2 - β₂ ^ 2 - β₃ ^ 2
  obtain ⟨a, b, hab⟩ := h3_exists_sq_add_sq_eq (p := p) hp_ne2 (-1)
  have h2α_ne : 2 * α ≠ 0 := mul_ne_zero h2_ne hA_ne
  let Φ : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p :=
    fun w =>
      let y₁ := a * (w.1 - w.2.1) - b * w.2.2
      let y₂ := b * (w.1 - w.2.1) + a * w.2.2
      let y₃ := w.1 + w.2.1
      ((2 * α)⁻¹ * (y₁ - β₁), (2 * α)⁻¹ * (y₂ - β₂), (2 * α)⁻¹ * (y₃ - β₃))
  let Ψ : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p :=
    fun x =>
      let y₁ := 2 * α * x.1 + β₁
      let y₂ := 2 * α * x.2.1 + β₂
      let y₃ := 2 * α * x.2.2 + β₃
      let r := -a * y₁ - b * y₂
      (2⁻¹ * (y₃ + r), 2⁻¹ * (y₃ - r), b * y₁ - a * y₂)
  have hba : a ^ 2 + b ^ 2 + 1 = 0 := by linear_combination hab
  have hunlin : ∀ y β : ZMod p, 2 * α * ((2 * α)⁻¹ * (y - β)) + β = y := fun y β => by
    rw [← mul_assoc, mul_inv_cancel₀ h2α_ne, one_mul]; ring
  have hlininv : ∀ x β : ZMod p, (2 * α)⁻¹ * (2 * α * x + β - β) = x := fun x β => by
    calc (2 * α)⁻¹ * (2 * α * x + β - β) = ((2 * α)⁻¹ * (2 * α)) * x := by ring
      _ = x := by rw [inv_mul_cancel₀ h2α_ne, one_mul]
  have hleft : ∀ w : ZMod p × ZMod p × ZMod p, Ψ (Φ w) = w := by
    intro w
    dsimp [Φ, Ψ]
    rw [hunlin, hunlin, hunlin]
    have hr : -a * (a * (w.1 - w.2.1) - b * w.2.2) - b * (b * (w.1 - w.2.1) + a * w.2.2) =
        w.1 - w.2.1 := by linear_combination -(w.1 - w.2.1) * hba
    have hu : b * (a * (w.1 - w.2.1) - b * w.2.2) - a * (b * (w.1 - w.2.1) + a * w.2.2) =
        w.2.2 := by linear_combination -w.2.2 * hba
    rw [hr, hu]
    ext
    · calc 2⁻¹ * (w.1 + w.2.1 + (w.1 - w.2.1)) = (2⁻¹ * 2) * w.1 := by ring
        _ = w.1 := by rw [inv_mul_cancel₀ h2_ne, one_mul]
    · calc 2⁻¹ * (w.1 + w.2.1 - (w.1 - w.2.1)) = (2⁻¹ * 2) * w.2.1 := by ring
        _ = w.2.1 := by rw [inv_mul_cancel₀ h2_ne, one_mul]
    · rfl
  have hright : ∀ x : ZMod p × ZMod p × ZMod p, Φ (Ψ x) = x := by
    intro x
    dsimp [Φ, Ψ]
    set y₁ := 2 * α * x.1 + β₁
    set y₂ := 2 * α * x.2.1 + β₂
    set y₃ := 2 * α * x.2.2 + β₃
    set r := -a * y₁ - b * y₂
    have hst_sub : 2⁻¹ * (y₃ + r) - 2⁻¹ * (y₃ - r) = r := by
      calc 2⁻¹ * (y₃ + r) - 2⁻¹ * (y₃ - r) = (2⁻¹ * 2) * r := by ring
        _ = r := by rw [inv_mul_cancel₀ h2_ne, one_mul]
    have hst_add : 2⁻¹ * (y₃ + r) + 2⁻¹ * (y₃ - r) = y₃ := by
      calc 2⁻¹ * (y₃ + r) + 2⁻¹ * (y₃ - r) = (2⁻¹ * 2) * y₃ := by ring
        _ = y₃ := by rw [inv_mul_cancel₀ h2_ne, one_mul]
    rw [hst_sub, hst_add]
    have h1 : a * r - b * (b * y₁ - a * y₂) = y₁ := by dsimp [r]; linear_combination -y₁ * hba
    have h2 : b * r + a * (b * y₁ - a * y₂) = y₂ := by dsimp [r]; linear_combination -y₂ * hba
    rw [h1, h2]
    exact Prod.ext (hlininv x.1 β₁) (Prod.ext (hlininv x.2.1 β₂) (hlininv x.2.2 β₃))
  have hinj_Φ : Function.Injective Φ := Function.LeftInverse.injective hleft
  have heq_pred : ∀ w : ZMod p × ZMod p × ZMod p,
      (γ + (α * (Φ w).1 ^ 2 + β₁ * (Φ w).1) +
           (α * (Φ w).2.1 ^ 2 + β₂ * (Φ w).2.1) +
           (α * (Φ w).2.2 ^ 2 + β₃ * (Φ w).2.2) = 0) ↔
      (4 * w.1 * w.2.1 - w.2.2 ^ 2 + Δ₀ = 0) := by
    intro w
    rw [← mul_eq_zero_iff_left (mul_ne_zero h4_ne hA_ne)]
    set y₁ := a * (w.1 - w.2.1) - b * w.2.2
    set y₂ := b * (w.1 - w.2.1) + a * w.2.2
    set y₃ := w.1 + w.2.1
    have hcomp : 4 * α * (γ + (α * (Φ w).1 ^ 2 + β₁ * (Φ w).1) +
        (α * (Φ w).2.1 ^ 2 + β₂ * (Φ w).2.1) +
        (α * (Φ w).2.2 ^ 2 + β₃ * (Φ w).2.2)) =
        y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + Δ₀ := by
      rw [← hunlin y₁ β₁, ← hunlin y₂ β₂, ← hunlin y₃ β₃]; dsimp [Φ, y₁, y₂, y₃, Δ₀]; ring
    have hquad : y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + Δ₀ = 4 * w.1 * w.2.1 - w.2.2 ^ 2 + Δ₀ := by
      dsimp [y₁, y₂, y₃]; linear_combination ((w.1 - w.2.1) ^ 2 + w.2.2 ^ 2) * hba
    rw [hcomp, hquad]
  have hrho_eq : h3_rho P p =
      ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
        (fun w => 4 * w.1 * w.2.1 - w.2.2 ^ 2 + Δ₀ = 0)).card := by
    rw [h3_rho_eq_zmod_card P hp, QuadParams.tripA]
    push_cast
    rw [hreduce]
    have himg : ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
        (fun w => 4 * w.1 * w.2.1 - w.2.2 ^ 2 + Δ₀ = 0)).image Φ =
      (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
        (fun x => γ + (α * x.1 ^ 2 + β₁ * x.1) +
          (α * x.2.1 ^ 2 + β₂ * x.2.1) + (α * x.2.2 ^ 2 + β₃ * x.2.2) = 0) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (heq_pred w).mpr hw
      · intro hx
        refine ⟨Ψ x, ?_, hright x⟩
        rw [← heq_pred (Ψ x), hright x]
        exact hx
    rw [← himg, Finset.card_image_of_injective _ hinj_Φ]
  obtain ⟨k, hk_le, hk_eq⟩ := h3_hyperbolic_zmod_card h2_ne Δ₀
  have hrho_val : (h3_rho P p : ℝ) = (p : ℝ) * ((p : ℝ) - 1) + (p : ℝ) * (k : ℝ) := by
    rw [hrho_eq, hk_eq]
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub hp.one_lt.le
    push_cast [hp1]
    ring
  have hp_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk_le_real : (k : ℝ) ≤ 2 := by exact_mod_cast hk_le
  have hnum_abs : |(p : ℝ) ^ 2 - (h3_rho P p : ℝ)| ≤ (p : ℝ) := by
    rw [hrho_val, abs_le]
    constructor <;> nlinarith
  have hbound1 : |h3_cp P p| ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    unfold h3_cp
    rw [abs_div, abs_of_pos (by nlinarith : 0 < (p : ℝ) ^ 2 * ((p : ℝ) - 1))]
    calc |(p : ℝ) ^ 2 - (h3_rho P p : ℝ)| / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))
        ≤ (p : ℝ) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) :=
          div_le_div_of_nonneg_right hnum_abs (by nlinarith)
      _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  refine ⟨hbound1, le_trans hbound1 ?_⟩
  have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by linarith)
  rw [one_div_le_one_div (by nlinarith) (pow_pos hsq_pos 3)]
  have hsq_le : ((Real.sqrt (p : ℝ)) ^ 3) ^ 2 ≤ ((p : ℝ) * ((p : ℝ) - 1)) ^ 2 := by
    have hs2 : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (by linarith)
    have hpow6 : ((Real.sqrt (p : ℝ)) ^ 3) ^ 2 = ((Real.sqrt (p : ℝ)) ^ 2) ^ 3 := by ring
    rw [hpow6, hs2]
    have hident : ((p : ℝ) * ((p : ℝ) - 1)) ^ 2 = (p : ℝ) ^ 3 * ((p : ℝ) - 2) + (p : ℝ) ^ 2 := by
      ring
    rw [hident]
    have hp3_pos : 0 ≤ (p : ℝ) ^ 3 := by positivity
    nlinarith
  by_contra hlt
  have hpos_lhs : 0 < (Real.sqrt (p : ℝ)) ^ 3 := pow_pos hsq_pos 3
  have hpos_rhs : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
  nlinarith [mul_self_lt_mul_self hpos_rhs.le (lt_of_not_ge hlt)]

-- Section 5: General bound on |h3_cr|, finite Euler product, tail, and main theorem

private lemma h3_prod_primes_dvd {S : Finset ℕ} {N : ℕ}
    (hprime : ∀ p ∈ S, Nat.Prime p) (hdvd : ∀ p ∈ S, p ∣ N) :
    (∏ p ∈ S, p) ∣ N := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p S hp_not_mem ih =>
    have hp : Nat.Prime p := hprime p (Finset.mem_cons_self p S)
    have hprime' : ∀ r ∈ S, Nat.Prime r := fun r hr => hprime r (Finset.mem_cons.mpr (Or.inr hr))
    have hcop : Nat.Coprime p (∏ r ∈ S, r) :=
      hp.coprime_iff_not_dvd.mpr (h3_prime_ndvd_prod hp hprime' hp_not_mem)
    rw [Finset.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_cons_self p S))
      (ih hprime' (fun r hr => hdvd r (Finset.mem_cons.mpr (Or.inr hr))))

private lemma h3_sqrt_prod_pow3 (S : Finset ℕ) :
    (Real.sqrt ((∏ p ∈ S, p : ℕ) : ℝ)) ^ 3 = ∏ p ∈ S, (Real.sqrt (p : ℝ)) ^ 3 := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p S _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg p), mul_pow, ih]

private lemma h3_cr_abs_le (P : QuadParams) {q : ℕ} (hq : 1 ≤ q) :
    |h3_cr P q| ≤ (Real.sqrt (P.A : ℝ)) ^ 3 / (Real.sqrt (q : ℝ)) ^ 3 := by
  have hA_pos : 0 < P.A := by
    unfold QuadParams.A
    exact Nat.mul_pos (by omega) P.hD
  unfold h3_cr
  by_cases hsq : Squarefree q
  · rw [ite_eq_left hsq, Finset.abs_prod]
    set S₁ := q.primeFactors.filter (fun p => p ∣ P.A)
    set S₂ := q.primeFactors.filter (fun p => ¬ (p ∣ P.A))
    have hsplit_prod : (∏ p ∈ q.primeFactors, |h3_cp P p|) =
        (∏ p ∈ S₁, |h3_cp P p|) * (∏ p ∈ S₂, |h3_cp P p|) := by
      dsimp [S₁, S₂]
      exact (Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p ∣ P.A)
        (fun p => |h3_cp P p|)).symm
    have hsplit_q : q = (∏ p ∈ S₁, p) * (∏ p ∈ S₂, p) := by
      rw [← h3_squarefree_eq_prod_primeFactors q hq hsq]
      dsimp [S₁, S₂]
      exact (Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p ∣ P.A) id).symm
    set d : ℕ := ∏ p ∈ S₁, p
    set r : ℕ := ∏ p ∈ S₂, p
    have hd_dvd : d ∣ P.A := h3_prod_primes_dvd
      (fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1)
      (fun p hp => (Finset.mem_filter.mp hp).2)
    have hd_le_A : d ≤ P.A := Nat.le_of_dvd hA_pos hd_dvd
    have hr_pos : 0 < r := Finset.prod_pos
      (fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos)
    have hprod1 : (∏ p ∈ S₁, |h3_cp P p|) ≤ 1 := by
      apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      intro p hp
      have hpr : Nat.Prime p := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
      have hpd : p ∣ P.A := (Finset.mem_filter.mp hp).2
      obtain ⟨h0, h1⟩ := h3_cp_of_dvd_A P hpr hpd
      rw [abs_of_nonneg h0]
      exact h1
    have hprod2 : (∏ p ∈ S₂, |h3_cp P p|) ≤ 1 / (Real.sqrt (r : ℝ)) ^ 3 := by
      calc (∏ p ∈ S₂, |h3_cp P p|)
          ≤ ∏ p ∈ S₂, (1 / (Real.sqrt (p : ℝ)) ^ 3) := by
            apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
            intro p hp
            have hpr : Nat.Prime p := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
            have hpnd : ¬ (p ∣ P.A) := (Finset.mem_filter.mp hp).2
            exact (h3_cp_of_not_dvd_A P hpr hpnd).2
        _ = 1 / (∏ p ∈ S₂, (Real.sqrt (p : ℝ)) ^ 3) := by simp
        _ = 1 / (Real.sqrt (r : ℝ)) ^ 3 := by rw [h3_sqrt_prod_pow3 S₂]
    rw [hsplit_prod]
    have hmul_le : (∏ p ∈ S₁, |h3_cp P p|) * (∏ p ∈ S₂, |h3_cp P p|) ≤
        1 / (Real.sqrt (r : ℝ)) ^ 3 := by
      calc (∏ p ∈ S₁, |h3_cp P p|) * (∏ p ∈ S₂, |h3_cp P p|)
          ≤ 1 * (1 / (Real.sqrt (r : ℝ)) ^ 3) :=
            mul_le_mul hprod1 hprod2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
        _ = 1 / (Real.sqrt (r : ℝ)) ^ 3 := one_mul _
    refine le_trans hmul_le ?_
    have hq_le_Ar : (q : ℝ) ≤ (P.A : ℝ) * (r : ℝ) := by
      have hnat : q ≤ P.A * r := by
        rw [hsplit_q]
        exact Nat.mul_le_mul_right r hd_le_A
      exact_mod_cast hnat
    have hsq_q_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
    have hsq_r_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hr_pos)
    rw [div_le_div_iff₀ (pow_pos hsq_r_pos 3) (pow_pos hsq_q_pos 3), one_mul,
      ← mul_pow, ← Real.sqrt_mul (Nat.cast_nonneg P.A)]
    exact pow_le_pow_left₀ hsq_q_pos.le (Real.sqrt_le_sqrt hq_le_Ar) 3
  · rw [ite_eq_right hsq, abs_zero]
    positivity

private lemma h3_weierstrass_prod {α : Type*} [DecidableEq α] (S : Finset α) (a : α → ℝ)
    (ha0 : ∀ i ∈ S, 0 ≤ a i) (ha1 : ∀ i ∈ S, a i ≤ 1) :
    1 - ∑ i ∈ S, a i ≤ ∏ i ∈ S, (1 - a i) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons x S hx ih =>
    have ha0' : ∀ i ∈ S, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_cons.mpr (Or.inr hi))
    have ha1' : ∀ i ∈ S, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_cons.mpr (Or.inr hi))
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_cons_self x S)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_cons_self x S)
    have hsum_nonneg : 0 ≤ ∑ i ∈ S, a i := Finset.sum_nonneg ha0'
    rw [Finset.sum_cons, Finset.prod_cons]
    calc 1 - (a x + ∑ i ∈ S, a i)
        ≤ (1 - a x) * (1 - ∑ i ∈ S, a i) := by nlinarith
      _ ≤ (1 - a x) * (∏ i ∈ S, (1 - a i)) :=
          mul_le_mul_of_nonneg_left (ih ha0' ha1') (by linarith)

private lemma h3_sum_inv_mul_pred_le_half (Q : ℕ) :
    ∑ n ∈ Finset.Icc 3 Q, (1 / ((n : ℝ) * ((n : ℝ) - 1))) ≤ 1 / 2 := by
  by_cases hQ : Q < 3
  · have hemp : Finset.Icc 3 Q = ∅ := Finset.Icc_eq_empty_of_lt hQ
    rw [hemp, Finset.sum_empty]
    norm_num
  · push Not at hQ
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, Q = k + 3 := ⟨Q - 3, by omega⟩
    have htele : ∀ m : ℕ,
        ∑ n ∈ Finset.Icc 3 (m + 3), (1 / ((n : ℝ) * ((n : ℝ) - 1))) =
          1 / 2 - 1 / ((m + 3 : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero =>
        rw [show 0 + 3 = 3 by rfl, Finset.Icc_self, Finset.sum_singleton]
        norm_num
      | succ m ih =>
        rw [show (m + 1) + 3 = (m + 3) + 1 by omega,
          Finset.sum_Icc_succ_top (by omega : 3 ≤ (m + 3) + 1), ih]
        have hm_ne : (m : ℝ) + 3 ≠ 0 := by positivity
        have hm1_ne : (m : ℝ) + 3 + 1 ≠ 0 := by positivity
        push_cast
        field_simp [hm_ne, hm1_ne]
        ring
    rw [htele k]
    have hpos : (0 : ℝ) ≤ 1 / ((k + 3 : ℕ) : ℝ) := by positivity
    linarith

private lemma h3_euler_prod_lower (P : QuadParams) (Q : ℕ) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ (Finset.Icc 2 Q).filter Nat.Prime, (1 + h3_cp P p) := by
  set Pr := (Finset.Icc 2 Q).filter Nat.Prime
  set a : ℕ → ℝ := fun n => if 3 ≤ n then 1 / ((n : ℝ) * ((n : ℝ) - 1)) else 0
  have ha0 : ∀ p ∈ Pr, 0 ≤ a p := by
    intro p _
    dsimp [a]
    split_ifs with h3
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
      exact div_nonneg zero_le_one (by nlinarith)
    · norm_num
  have ha1 : ∀ p ∈ Pr, a p ≤ 1 := by
    intro p _
    dsimp [a]
    split_ifs with h3
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
      rw [div_le_one (by nlinarith)]
      nlinarith
    · norm_num
  have hfactor : ∀ p ∈ Pr, 1 - a p ≤ 1 + h3_cp P p := by
    intro p hp
    have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    by_cases hdvd : p ∣ P.A
    · have h0 := (h3_cp_of_dvd_A P hpr hdvd).1
      have ha_nn := ha0 p hp
      linarith
    · have hp_ne2 : p ≠ 2 := by
        rintro rfl
        apply hdvd
        unfold QuadParams.A
        exact ⟨2 * P.D, by ring⟩
      have hp3 : 3 ≤ p := by
        have := hpr.two_le
        omega
      have habs := (h3_cp_of_not_dvd_A P hpr hdvd).1
      dsimp [a]
      rw [ite_eq_left hp3]
      linarith [(abs_le.mp habs).1]
  have hprod_ge : ∏ p ∈ Pr, (1 - a p) ≤ ∏ p ∈ Pr, (1 + h3_cp P p) :=
    Finset.prod_le_prod₀ (fun p hp => by linarith [ha1 p hp]) hfactor
  refine le_trans ?_ (le_trans (h3_weierstrass_prod Pr a ha0 ha1) hprod_ge)
  have hsum_le : ∑ p ∈ Pr, a p ≤ ∑ n ∈ Finset.Icc 3 Q, (1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
    have hfilt : ∑ p ∈ Pr, a p = ∑ p ∈ Pr.filter (fun n => 3 ≤ n), (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      dsimp only [a]
      rw [← Finset.sum_filter]
    rw [hfilt]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hpPr, hp3⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpIcc, _⟩ := Finset.mem_filter.mp hpPr
      exact Finset.mem_Icc.mpr ⟨hp3, (Finset.mem_Icc.mp hpIcc).2⟩
    · intro n hn _
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      exact div_nonneg zero_le_one (by nlinarith)
  linarith [h3_sum_inv_mul_pred_le_half Q]

private lemma h3_tail_sum_le {Q : ℕ} (hQ : 1 ≤ Q) (M : ℕ) :
    ∑ q ∈ Finset.Icc (Q + 1) M, (1 / (Real.sqrt (q : ℝ)) ^ 3) ≤ 2 / Real.sqrt (Q : ℝ) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      1 / (Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 3 ≤
        2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    set u := Real.sqrt (k : ℝ)
    set v := Real.sqrt ((k + 1 : ℕ) : ℝ)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr hk_pos
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
    have hu2 : u ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    have hv2 : v ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have huv : u ≤ v := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
    have hdiff : 2 / u - 2 / v = 2 * (v - u) / (u * v) := by
      field_simp [hu_pos.ne', hv_pos.ne']
    rw [hdiff, div_le_div_iff₀ (pow_pos hv_pos 3) (by positivity)]
    have hv2_sub : (v - u) * (v + u) = 1 := by
      calc (v - u) * (v + u) = v ^ 2 - u ^ 2 := by ring
        _ = 1 := by rw [hv2, hu2]; push_cast; ring
    have h1 : 1 * (u * v) * (v + u) ≤ 2 * v ^ 3 := by
      have : u * (v + u) ≤ 2 * v ^ 2 := by nlinarith
      nlinarith
    have h2 : 2 * (v - u) * v ^ 3 * (v + u) = 2 * v ^ 3 := by
      calc 2 * (v - u) * v ^ 3 * (v + u) = 2 * ((v - u) * (v + u)) * v ^ 3 := by ring
        _ = 2 * v ^ 3 := by rw [hv2_sub]; ring
    have hva_pos : 0 < v + u := by linarith
    nlinarith
  by_cases hlt : M < Q + 1
  · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty]
    positivity
  · push Not at hlt
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, M = Q + 1 + d := ⟨M - (Q + 1), by omega⟩
    have htele : ∀ m : ℕ,
        ∑ q ∈ Finset.Icc (Q + 1) (Q + 1 + m), (1 / (Real.sqrt (q : ℝ)) ^ 3) ≤
          2 / Real.sqrt (Q : ℝ) - 2 / Real.sqrt ((Q + 1 + m : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero =>
        rw [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
        exact hstep Q hQ
      | succ m ih =>
        rw [show Q + 1 + (m + 1) = (Q + 1 + m) + 1 by omega,
          Finset.sum_Icc_succ_top (by omega : Q + 1 ≤ (Q + 1 + m) + 1)]
        have hs := hstep (Q + 1 + m) (by omega)
        linarith
    have hd := htele d
    have hpos : 0 ≤ 2 / Real.sqrt ((Q + 1 + d : ℕ) : ℝ) := by positivity
    linarith

private lemma h3_prime_set_prod_inj {Pr : Finset ℕ} (hPr : ∀ p ∈ Pr, Nat.Prime p) :
    Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) ((Pr.powerset : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
  intro S₁ hS₁ S₂ hS₂ heq
  dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
  ext p
  constructor
  · intro hp1
    have hpp : Nat.Prime p := hPr p (hS₁ hp1)
    have hdvd : p ∣ ∏ r ∈ S₁, r := Finset.dvd_prod_of_mem id hp1
    rw [heq] at hdvd
    obtain ⟨q, hq2, hpq⟩ := hpp.prime.exists_mem_finset_dvd hdvd
    rcases (Nat.dvd_prime (hPr q (hS₂ hq2))).mp hpq with h1 | rfl
    · exact absurd h1 hpp.ne_one
    · exact hq2
  · intro hp2
    have hpp : Nat.Prime p := hPr p (hS₂ hp2)
    have hdvd : p ∣ ∏ r ∈ S₂, r := Finset.dvd_prod_of_mem id hp2
    rw [← heq] at hdvd
    obtain ⟨q, hq1, hpq⟩ := hpp.prime.exists_mem_finset_dvd hdvd
    rcases (Nat.dvd_prime (hPr q (hS₁ hq1))).mp hpq with h1 | rfl
    · exact absurd h1 hpp.ne_one
    · exact hq1

private lemma h3_squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p S hp_not_mem ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_cons_self p S)
    have hS' : ∀ r ∈ S, Nat.Prime r := fun r hr => hS r (Finset.mem_cons.mpr (Or.inr hr))
    obtain ⟨hsqS, hpfS⟩ := ih hS'
    have hcop : Nat.Coprime p (∏ r ∈ S, r) :=
      hp.coprime_iff_not_dvd.mpr (h3_prime_ndvd_prod hp hS' hp_not_mem)
    rw [Finset.prod_cons]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsqS⟩, ?_⟩
    rw [Nat.Coprime.primeFactors_mul hcop, hp.primeFactors, hpfS]
    ext x; simp

private lemma h3_trunc_sum_lower (P : QuadParams) {Q : ℕ} (hQ : 64 * P.A ^ 3 ≤ Q) :
    (1 / 4 : ℝ) ≤ ∑ q ∈ Finset.Icc 1 Q, h3_cr P q := by
  have hA_pos : 0 < P.A := by
    unfold QuadParams.A
    exact Nat.mul_pos (by omega) P.hD
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ P.A ^ 3 := Nat.one_le_pow 3 P.A hA_pos
    omega
  set Pr := (Finset.Icc 2 Q).filter Nat.Prime
  have hPr_prime : ∀ p ∈ Pr, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  set Qset : Finset ℕ := Pr.powerset.image (fun S => ∏ p ∈ S, p)
  have hinj := h3_prime_set_prod_inj hPr_prime
  have hQset_sum : ∑ q ∈ Qset, h3_cr P q = ∏ p ∈ Pr, (1 + h3_cp P p) := by
    rw [Finset.sum_image hinj, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_powerset] at hS
    obtain ⟨hsq, hpf⟩ := h3_squarefree_prod_primes (fun p hp => hPr_prime p (hS hp))
    unfold h3_cr
    rw [ite_eq_left hsq, hpf]
  set SqQ := (Finset.Icc 1 Q).filter Squarefree
  have htrunc_eq : ∑ q ∈ Finset.Icc 1 Q, h3_cr P q = ∑ q ∈ SqQ, h3_cr P q := by
    dsimp [SqQ]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hsq : Squarefree q
    · simp [hsq]
    · simp [h3_cr, hsq]
  have hSqQ_sub : SqQ ⊆ Qset := by
    intro q hq
    obtain ⟨hq_icc, hsq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1_q, hqQ⟩ := Finset.mem_Icc.mp hq_icc
    rw [Finset.mem_image]
    refine ⟨q.primeFactors, ?_, h3_squarefree_eq_prod_primeFactors q hq1_q hsq⟩
    rw [Finset.mem_powerset]
    intro p hp
    obtain ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have hp_le_q : p ≤ q := Nat.le_of_dvd (by omega) hpd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, le_trans hp_le_q hqQ⟩, hpr⟩
  have hdiff : (∏ p ∈ Pr, (1 + h3_cp P p)) - (∑ q ∈ Finset.Icc 1 Q, h3_cr P q) =
      ∑ q ∈ Qset \ SqQ, h3_cr P q := by
    rw [← hQset_sum, htrunc_eq, ← Finset.sum_sdiff hSqQ_sub]
    ring
  set M : ℕ := ∏ p ∈ Pr, p
  have hdiff_sub : Qset \ SqQ ⊆ Finset.Icc (Q + 1) M := by
    intro q hq
    obtain ⟨hq_in, hq_not⟩ := Finset.mem_sdiff.mp hq
    rcases Finset.mem_image.mp hq_in with ⟨S, hS, rfl⟩
    rw [Finset.mem_powerset] at hS
    have hS_prime : ∀ p ∈ S, Nat.Prime p := fun p hp => hPr_prime p (hS hp)
    have hsqS : Squarefree (∏ p ∈ S, p) := (h3_squarefree_prod_primes hS_prime).1
    have hposS : 1 ≤ ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hS_prime p hp).pos)
    have hgtQ : Q < ∏ p ∈ S, p := by
      by_contra hle
      push Not at hle
      exact hq_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hposS, hle⟩, hsqS⟩)
    have hleM : (∏ p ∈ S, p) ≤ M :=
      Finset.prod_le_prod_of_subset_of_one_le hS (fun p hp _ => (hPr_prime p hp).pos)
    exact Finset.mem_Icc.mpr ⟨by omega, hleM⟩
  have htail_bound : |∑ q ∈ Qset \ SqQ, h3_cr P q| ≤ 1 / 4 := by
    calc |∑ q ∈ Qset \ SqQ, h3_cr P q|
        ≤ ∑ q ∈ Qset \ SqQ, |h3_cr P q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Finset.Icc (Q + 1) M, |h3_cr P q| :=
          Finset.sum_le_sum_of_subset_of_nonneg hdiff_sub (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ q ∈ Finset.Icc (Q + 1) M,
            ((Real.sqrt (P.A : ℝ)) ^ 3 / (Real.sqrt (q : ℝ)) ^ 3) := by
          apply Finset.sum_le_sum
          intro q hq
          have hq_ge1 : 1 ≤ q := by
            have := (Finset.mem_Icc.mp hq).1
            omega
          exact h3_cr_abs_le P hq_ge1
      _ = (Real.sqrt (P.A : ℝ)) ^ 3 *
            (∑ q ∈ Finset.Icc (Q + 1) M, (1 / (Real.sqrt (q : ℝ)) ^ 3)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          ring
      _ ≤ (Real.sqrt (P.A : ℝ)) ^ 3 * (2 / Real.sqrt (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left (h3_tail_sum_le hQ1 M) (by positivity)
      _ ≤ 1 / 4 := by
          have hsqQ_pos : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hQ1)
          rw [mul_div_assoc', div_le_div_iff₀ hsqQ_pos (by norm_num)]
          have hQ_real : (64 : ℝ) * (P.A : ℝ) ^ 3 ≤ (Q : ℝ) := by exact_mod_cast hQ
          have hsqA2 : (Real.sqrt (P.A : ℝ)) ^ 2 = (P.A : ℝ) := Real.sq_sqrt (Nat.cast_nonneg P.A)
          have hsqQ2 : (Real.sqrt (Q : ℝ)) ^ 2 = (Q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg Q)
          have hsq_cmp : ((Real.sqrt (P.A : ℝ)) ^ 3 * 2 * 4) ^ 2 ≤ (1 * Real.sqrt (Q : ℝ)) ^ 2 := by
            calc ((Real.sqrt (P.A : ℝ)) ^ 3 * 2 * 4) ^ 2
                = 64 * ((Real.sqrt (P.A : ℝ)) ^ 2) ^ 3 := by ring
              _ = 64 * (P.A : ℝ) ^ 3 := by rw [hsqA2]
              _ ≤ (Q : ℝ) := hQ_real
              _ = (1 * Real.sqrt (Q : ℝ)) ^ 2 := by rw [one_mul, hsqQ2]
          nlinarith [show 0 ≤ (Real.sqrt (P.A : ℝ)) ^ 3 * 2 * 4 by positivity]
  have heuler := h3_euler_prod_lower P Q
  have hle_diff : (∏ p ∈ Pr, (1 + h3_cp P p)) - (∑ q ∈ Finset.Icc 1 Q, h3_cr P q) ≤ 1 / 4 := by
    rw [hdiff]
    exact le_trans (le_abs_self _) htail_bound
  linarith

private lemma h3_Qcut_eventually_ge (Q₀ : ℕ) :
    ∀ᶠ T : ℕ in Filter.atTop, Q₀ ≤ Qcut T := by
  rw [Filter.eventually_atTop]
  set K : ℕ := Q₀ + 1
  refine ⟨Nat.ceil (Real.exp (K : ℝ)) + 1, ?_⟩
  intro T hT
  unfold Qcut L
  have hT_ge : Real.exp (K : ℝ) ≤ (T : ℝ) := by
    calc Real.exp (K : ℝ) ≤ (Nat.ceil (Real.exp (K : ℝ)) : ℝ) := Nat.le_ceil _
      _ ≤ (T : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp (K : ℝ)) ≤ T)
  have hexp_pos : 0 < Real.exp (K : ℝ) := Real.exp_pos _
  have h2T_ge : Real.exp (K : ℝ) ≤ 2 * (T : ℝ) := by linarith
  have hlog_ge : (K : ℝ) ≤ Real.log (2 * (T : ℝ)) := by
    calc (K : ℝ) = Real.log (Real.exp (K : ℝ)) := (Real.log_exp (K : ℝ)).symm
      _ ≤ Real.log (2 * (T : ℝ)) := Real.log_le_log hexp_pos h2T_ge
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
    dsimp [K]
    exact_mod_cast (by omega : 1 ≤ Q₀ + 1)
  have hpow_ge : (Q₀ : ℝ) ≤ (Real.log (2 * (T : ℝ))) ^ 20 := by
    calc (Q₀ : ℝ) ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith
      _ ≤ (K : ℝ) ^ 20 := le_self_pow₀ hK1 (by omega)
      _ ≤ (Real.log (2 * (T : ℝ))) ^ 20 := pow_le_pow_left₀ (by positivity) hlog_ge 20
  exact Nat.le_floor hpow_ge

theorem singular_series_trunc_real_and_lower (P : MaxCore.QuadParams) :
    ∀ᶠ T : ℕ in Filter.atTop,
      (∑ q ∈ Finset.Icc 1 (MaxCore.Qcut T), P.cq q).im = 0 ∧
      (1 / 4 : ℝ) ≤ (∑ q ∈ Finset.Icc 1 (MaxCore.Qcut T), P.cq q).re := by
  filter_upwards [h3_Qcut_eventually_ge (64 * P.A ^ 3)] with T hT
  have hsum_eq : (∑ q ∈ Finset.Icc 1 (Qcut T), P.cq q) =
      ((∑ q ∈ Finset.Icc 1 (Qcut T), h3_cr P q : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    exact h3_cq_eq_cr P (Finset.mem_Icc.mp hq).1
  rw [hsum_eq, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, h3_trunc_sum_lower P hT⟩

end MaxTrack3
