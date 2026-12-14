import Mathlib

open Filter Topology Finset

namespace BrauerSiegel1947

/-! ### Section 1: Jacobi character `chi d`, Dirichlet L-series, and hyperbola limit -/

/-- The quadratic Dirichlet character modulo `d` given by the Jacobi symbol `(n / d)`. -/
def chi (d n : ℕ) : ℝ := (jacobiSym (n : ℤ) d : ℝ)

lemma chi_one (d : ℕ) : chi d 1 = 1 := by
  simp [chi]

lemma chi_zero {d : ℕ} (hd : 1 < d) : chi d 0 = 0 := by
  simp only [chi, Nat.cast_zero]
  rw [jacobiSym.zero_left (by omega)]
  simp

lemma chi_mul (d m n : ℕ) : chi d (m * n) = chi d m * chi d n := by
  simp only [chi, Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]

lemma chi_mod (d n : ℕ) : chi d (n % d) = chi d n := by
  simp only [chi]
  rw [Int.natCast_emod, ← jacobiSym.mod_left]

lemma chi_add_period (d n : ℕ) : chi d (n + d) = chi d n := by
  rw [← chi_mod, Nat.add_mod_right, chi_mod]

lemma chi_not_coprime_zero {d n : ℕ} (hd : d ≠ 0) (hnc : ¬ Nat.Coprime n d) : chi d n = 0 := by
  simp only [chi]
  have hg : ((n : ℤ).gcd d) ≠ 1 := by
    simpa [Int.gcd, Nat.Coprime] using hnc
  rw [(jacobiSym.eq_zero_iff).mpr ⟨hd, hg⟩]
  simp

lemma chi_coprime_pm1 {d n : ℕ} (hcop : Nat.Coprime n d) : chi d n = 1 ∨ chi d n = -1 := by
  simp only [chi]
  have hne0 : jacobiSym (n : ℤ) d ≠ 0 := by
    intro h0
    have := (jacobiSym.eq_zero_iff).mp h0
    have hg : ((n : ℤ).gcd d) = 1 := by simpa [Int.gcd, Nat.Coprime] using hcop
    exact this.2 hg
  rcases jacobiSym.trichotomy (n : ℤ) d with h0 | h1 | hm1
  · exact absurd h0 hne0
  · left; simp [h1]
  · right; simp [hm1]

lemma abs_chi_le_one (d n : ℕ) : |chi d n| ≤ 1 := by
  simp only [chi]
  rcases jacobiSym.trichotomy (n : ℤ) d with h0 | h1 | hm1
  · simp [h0]
  · simp [h1]
  · simp [hm1]

lemma chi_sub_one_eq_neg_one {d : ℕ} (hd4 : d % 4 = 3) : chi d (d - 1) = -1 := by
  have hd_pos : 0 < d := by omega
  have hd_odd : Odd d := ⟨d / 2, by omega⟩
  simp only [chi]
  have hmod : jacobiSym (((d - 1 : ℕ) : ℤ)) d = jacobiSym (-1 : ℤ) d := by
    rw [jacobiSym.mod_left (((d - 1 : ℕ) : ℤ)) d, jacobiSym.mod_left (-1 : ℤ) d]
    congr 1
    have h1 : (((d - 1 : ℕ) : ℤ)) = (d : ℤ) - 1 := by omega
    rw [h1]
    have h2 : ((d : ℤ) - 1) % (d : ℤ) = (-1 + (d : ℤ) * 1) % (d : ℤ) := by ring_nf
    rw [h2, Int.add_mul_emod_self_left]
  rw [hmod, jacobiSym.at_neg_one hd_odd]
  have hcast : ((d : ℕ) : ZMod 4) = 3 := by
    rw [← ZMod.natCast_mod d 4, hd4]
    rfl
  rw [hcast]
  have hχ4 : ZMod.χ₄ 3 = -1 := by decide
  rw [hχ4]
  simp

lemma chi_neg_one_exists {d : ℕ} (hd4 : d % 4 = 3) : ∃ n : ℕ, Nat.Coprime n d ∧ chi d n = -1 := by
  refine ⟨d - 1, ?_, chi_sub_one_eq_neg_one hd4⟩
  have hd1 : 1 ≤ d := by omega
  rw [Nat.coprime_comm]
  exact (Nat.coprime_self_sub_right hd1).mpr (Nat.coprime_one_right d)

lemma chi_sum_range_zero {d : ℕ} (hd4 : d % 4 = 3) :
    ∑ r ∈ Finset.range d, chi d r = 0 := by
  have hd_pos : 0 < d := by omega
  have hcop : Nat.Coprime (d - 1) d := by
    rw [Nat.coprime_comm]
    exact (Nat.coprime_self_sub_right (by omega : 1 ≤ d)).mpr (Nat.coprime_one_right d)
  have hmul_sum : ∑ r ∈ Finset.range d, chi d ((d - 1) * r % d) = ∑ r ∈ Finset.range d, chi d r := by
    refine Finset.sum_bij (fun r _ => (d - 1) * r % d) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ hd_pos)
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_range] at hr₁ hr₂
      have : NeZero d := ⟨by omega⟩
      have hmod : (((d - 1 : ℕ) : ZMod d) * (r₁ : ZMod d)) =
          (((d - 1 : ℕ) : ZMod d) * (r₂ : ZMod d)) := by
        have h1 : (((d - 1) * r₁ : ℕ) : ZMod d) = (((d - 1) * r₂ : ℕ) : ZMod d) := by
          rw [← ZMod.natCast_mod ((d - 1) * r₁) d, ← ZMod.natCast_mod ((d - 1) * r₂) d, heq]
        push_cast at h1; exact h1
      have hu : IsUnit (((d - 1 : ℕ) : ZMod d)) := (ZMod.isUnit_iff_coprime (d - 1) d).mpr hcop
      have hreq : (r₁ : ZMod d) = (r₂ : ZMod d) := hu.mul_left_cancel hmod
      have hval := congrArg ZMod.val hreq
      rw [ZMod.val_natCast_of_lt hr₁, ZMod.val_natCast_of_lt hr₂] at hval
      exact hval
    · intro y hy
      rw [Finset.mem_range] at hy
      have : NeZero d := ⟨by omega⟩
      have hinv : ((d - 1) * ((d - 1) * y % d)) % d = y := by
        have hsq : ((d - 1 : ℕ) : ZMod d) * ((d - 1 : ℕ) : ZMod d) = 1 := by
          have hcast : ((d - 1 : ℕ) : ZMod d) = -1 := by
            have : ((d - 1 + 1 : ℕ) : ZMod d) = 0 := by rw [Nat.sub_add_cancel (by omega)]; simp
            push_cast at this
            linear_combination this
          rw [hcast]; ring
        have hz : (((d - 1) * ((d - 1) * y % d) : ℕ) : ZMod d) = (y : ZMod d) := by
          push_cast
          rw [ZMod.natCast_mod]
          push_cast
          rw [← mul_assoc, hsq, one_mul]
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hy] at hval
        exact hval
      exact ⟨(d - 1) * y % d, Finset.mem_range.mpr (Nat.mod_lt _ hd_pos), hinv⟩
    · intro _ _; rfl
  have hneg : ∑ r ∈ Finset.range d, chi d ((d - 1) * r % d) = -(∑ r ∈ Finset.range d, chi d r) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [chi_mod, chi_mul, chi_sub_one_eq_neg_one hd4]
    ring
  linarith

lemma chi_sum_Icc_mul_zero {d : ℕ} (hd4 : d % 4 = 3) (q : ℕ) :
    ∑ m ∈ Finset.Icc 1 (d * q), chi d m = 0 := by
  have hd_pos : 0 < d := by omega
  have hblock : ∀ k : ℕ, ∑ m ∈ Finset.Icc (d * k + 1) (d * (k + 1)), chi d m = 0 := by
    intro k
    have hbij : ∑ m ∈ Finset.Icc (d * k + 1) (d * (k + 1)), chi d m =
        ∑ r ∈ Finset.range d, chi d r := by
      refine Finset.sum_bij (fun m _ => m % d) ?_ ?_ ?_ ?_
      · intro m _; exact Finset.mem_range.mpr (Nat.mod_lt m hd_pos)
      · intro m₁ hm₁ m₂ hm₂ heq
        rw [Finset.mem_Icc] at hm₁ hm₂
        have hmul_succ : d * (k + 1) = d * k + d := by ring
        by_cases h1 : m₁ = d * (k + 1)
        · have h1m : m₁ % d = 0 := by rw [h1, Nat.mul_mod_right]
          have h2m : m₂ % d = 0 := heq.symm.trans h1m
          obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h2m
          have ht_eq : t = k + 1 := by nlinarith
          rw [h1, ht, ht_eq]
        · have h1div : m₁ / d = k :=
            Nat.div_eq_of_lt_le (by rw [mul_comm]; omega) (by rw [mul_comm]; omega)
          by_cases h2 : m₂ = d * (k + 1)
          · have h2m : m₂ % d = 0 := by rw [h2, Nat.mul_mod_right]
            have h1m : m₁ % d = 0 := heq.trans h2m
            obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h1m
            have ht_eq : t = k + 1 := by nlinarith
            rw [h2, ht, ht_eq]
          · have h2div : m₂ / d = k :=
              Nat.div_eq_of_lt_le (by rw [mul_comm]; omega) (by rw [mul_comm]; omega)
            have e1 := Nat.div_add_mod m₁ d
            have e2 := Nat.div_add_mod m₂ d
            rw [h1div] at e1
            rw [h2div] at e2
            omega
      · intro r hr
        rw [Finset.mem_range] at hr
        by_cases hr0 : r = 0
        · refine ⟨d * (k + 1), Finset.mem_Icc.mpr ⟨by nlinarith, le_refl _⟩, ?_⟩
          rw [hr0, Nat.mul_mod_right]
        · refine ⟨d * k + r, Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩, ?_⟩
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · intro m _; exact (chi_mod d m).symm
    rw [hbij, chi_sum_range_zero hd4]
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Icc 1 (d * (q + 1)) =
        Finset.Icc 1 (d * q) ∪ Finset.Icc (d * q + 1) (d * (q + 1)) := by
      have : d * (q + 1) = d * q + d := by ring
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (d * q)) (Finset.Icc (d * q + 1) (d * (q + 1))) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_Icc] at hm1 hm2
      omega
    rw [hsplit, Finset.sum_union hdisj, ih, hblock q, add_zero]

lemma abs_chi_partial_sum_le {d : ℕ} (hd4 : d % 4 = 3) (M : ℕ) :
    |∑ m ∈ Finset.Icc 1 M, chi d m| ≤ (d : ℝ) := by
  have hd_pos : 0 < d := by omega
  let q := M / d
  let r := M % d
  have hM : d * q + r = M := Nat.div_add_mod M d
  have hsplit : Finset.Icc 1 M = Finset.Icc 1 (d * q) ∪ Finset.Icc (d * q + 1) M := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (d * q)) (Finset.Icc (d * q + 1) M) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2; rw [Finset.mem_Icc] at hm1 hm2; omega
  rw [hsplit, Finset.sum_union hdisj, chi_sum_Icc_mul_zero hd4 q, zero_add]
  calc |∑ m ∈ Finset.Icc (d * q + 1) M, chi d m|
      ≤ ∑ m ∈ Finset.Icc (d * q + 1) M, |chi d m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.Icc (d * q + 1) M, (1 : ℝ) :=
        Finset.sum_le_sum fun m _ => abs_chi_le_one d m
    _ = ((Finset.Icc (d * q + 1) M).card : ℝ) := by simp
    _ ≤ (d : ℝ) := by
        rw [Nat.card_Icc]
        have hr_lt : r < d := Nat.mod_lt M hd_pos
        exact_mod_cast (by omega : M + 1 - (d * q + 1) ≤ d)

lemma abel_sum_Ioc (d M N : ℕ) (_hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, chi d n / (n : ℝ) =
      (∑ j ∈ Finset.Icc 1 N, chi d j) / (N : ℝ) -
      (∑ j ∈ Finset.Icc 1 M, chi d j) / (M : ℝ) +
      ∑ n ∈ Finset.Ico M N,
        (∑ j ∈ Finset.Icc 1 n, chi d j) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc M (k + 1) = insert (k + 1) (Finset.Ioc M k) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hIco : Finset.Ico M (k + 1) = insert k (Finset.Ico M k) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp),
      hIcc, Finset.sum_insert (by simp)]
    ring

lemma telescope_Ico_inv (M N : ℕ) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ico M N, ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) =
      (1 : ℝ) / (M : ℝ) - (1 : ℝ) / (N : ℝ) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIco : Finset.Ico M (k + 1) = insert k (Finset.Ico M k) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih]
    ring

lemma chi_tail_bound {d : ℕ} (hd4 : d % 4 = 3) {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    |(∑ n ∈ Finset.Icc 1 N, chi d n / (n : ℝ)) - (∑ n ∈ Finset.Icc 1 M, chi d n / (n : ℝ))| ≤
      2 * (d : ℝ) / (M : ℝ) := by
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ioc M N := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M N) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left, abel_sum_Ioc d M N hM hMN]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1 : |(∑ j ∈ Finset.Icc 1 N, chi d j) / (N : ℝ)| ≤ (d : ℝ) / (N : ℝ) := by
    rw [abs_div, abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right (abs_chi_partial_sum_le hd4 N) hN_pos.le
  have h2 : |(∑ j ∈ Finset.Icc 1 M, chi d j) / (M : ℝ)| ≤ (d : ℝ) / (M : ℝ) := by
    rw [abs_div, abs_of_pos hM_pos]
    exact div_le_div_of_nonneg_right (abs_chi_partial_sum_le hd4 M) hM_pos.le
  have h3 : |∑ n ∈ Finset.Ico M N,
        (∑ j ∈ Finset.Icc 1 n, chi d j) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))| ≤
      (d : ℝ) * ((1 : ℝ) / (M : ℝ) - (1 : ℝ) / (N : ℝ)) := by
    calc _ ≤ ∑ n ∈ Finset.Ico M N,
            |(∑ j ∈ Finset.Icc 1 n, chi d j) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico M N, (d : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Finset.mem_Ico] at hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hdiff_nn : 0 ≤ (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
            have hlt : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
            have := one_div_le_one_div_of_le hn_pos hlt
            linarith
          rw [abs_mul, abs_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_right (abs_chi_partial_sum_le hd4 n) hdiff_nn
      _ = (d : ℝ) * ∑ n ∈ Finset.Ico M N, ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
      _ = (d : ℝ) * ((1 : ℝ) / (M : ℝ) - (1 : ℝ) / (N : ℝ)) := by rw [telescope_Ico_inv M N hMN]
  have htri := abs_add_le
    ((∑ j ∈ Finset.Icc 1 N, chi d j) / (N : ℝ) - (∑ j ∈ Finset.Icc 1 M, chi d j) / (M : ℝ))
    (∑ n ∈ Finset.Ico M N,
      (∑ j ∈ Finset.Icc 1 n, chi d j) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)))
  have htri2 := abs_sub
    ((∑ j ∈ Finset.Icc 1 N, chi d j) / (N : ℝ))
    ((∑ j ∈ Finset.Icc 1 M, chi d j) / (M : ℝ))
  have hring : (d : ℝ) / (N : ℝ) + (d : ℝ) / (M : ℝ) +
      (d : ℝ) * ((1 : ℝ) / (M : ℝ) - (1 : ℝ) / (N : ℝ)) = 2 * (d : ℝ) / (M : ℝ) := by ring
  linarith

lemma harmonic_le_one_add_log (d : ℕ) (hd : 1 ≤ d) :
    ∑ n ∈ Finset.Icc 1 d, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (d : ℝ) := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
    have hlog : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

lemma exists_L_value_and_upper_bound {d : ℕ} (hd4 : d % 4 = 3) :
    ∃ L : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, chi d n / (n : ℝ)) atTop (nhds L) ∧
      L ≤ 2 + Real.log (d : ℝ) := by
  let f : ℕ → ℝ := fun N => ∑ n ∈ Finset.Icc 1 N, chi d n / (n : ℝ)
  have hcauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    refine ⟨max 1 (⌈2 * (d : ℝ) / ε⌉₊ + 1), fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hbound : ∀ a b : ℕ, max 1 (⌈2 * (d : ℝ) / ε⌉₊ + 1) ≤ a → a ≤ b → |f b - f a| < ε := by
      intro a b ha hab
      have ha1 : 1 ≤ a := le_trans (le_max_left _ _) ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have ha_gt : 2 * (d : ℝ) / ε < (a : ℝ) := by
        have h1 : ⌈2 * (d : ℝ) / ε⌉₊ + 1 ≤ a := le_trans (le_max_right _ _) ha
        have h2 : 2 * (d : ℝ) / ε ≤ (⌈2 * (d : ℝ) / ε⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : (⌈2 * (d : ℝ) / ε⌉₊ : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h1
        linarith
      have hdiv : 2 * (d : ℝ) / (a : ℝ) < ε := by
        rw [div_lt_iff₀ ha_pos]
        have := (div_lt_iff₀ hε).mp ha_gt
        linarith
      exact lt_of_le_of_lt (chi_tail_bound hd4 ha1 hab) hdiv
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]; exact hbound m n hm hmn
    · exact hbound n m hn hnm
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, hL, ?_⟩
  have hle : ∀ N : ℕ, d ≤ N → f N ≤ 2 + Real.log (d : ℝ) := by
    intro N hNd
    have hd1 : 1 ≤ d := by omega
    have hsplit : Finset.Icc 1 N = Finset.Icc 1 d ∪ Finset.Ioc d N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 d) (Finset.Ioc d N) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp at h1 h2; omega
    have hfN : f N = (∑ n ∈ Finset.Icc 1 d, chi d n / (n : ℝ)) +
        ∑ n ∈ Finset.Ioc d N, chi d n / (n : ℝ) := by
      dsimp only [f]; rw [hsplit, Finset.sum_union hdisj]
    have hhead : ∑ n ∈ Finset.Icc 1 d, chi d n / (n : ℝ) ≤ 1 + Real.log (d : ℝ) := by
      calc ∑ n ∈ Finset.Icc 1 d, chi d n / (n : ℝ)
          ≤ ∑ n ∈ Finset.Icc 1 d, (1 : ℝ) / (n : ℝ) := by
            apply Finset.sum_le_sum
            intro n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by
              have := (Finset.mem_Icc.mp hn).1
              exact_mod_cast (by omega : 0 < n)
            exact div_le_div_of_nonneg_right ((le_abs_self _).trans (abs_chi_le_one d n)) hn_pos.le
        _ ≤ 1 + Real.log (d : ℝ) := harmonic_le_one_add_log d hd1
    have htail : ∑ n ∈ Finset.Ioc d N, chi d n / (n : ℝ) ≤ 1 := by
      rw [abel_sum_Ioc d d N hd1 hNd]
      have hSd : ∑ j ∈ Finset.Icc 1 d, chi d j = 0 := by
        simpa using chi_sum_Icc_mul_zero hd4 1
      rw [hSd, zero_div, sub_zero]
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have h1 : (∑ j ∈ Finset.Icc 1 N, chi d j) / (N : ℝ) ≤ (d : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right ((le_abs_self _).trans (abs_chi_partial_sum_le hd4 N)) hN_pos.le
      have h2 : ∑ n ∈ Finset.Ico d N,
            (∑ j ∈ Finset.Icc 1 n, chi d j) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
          (d : ℝ) * ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / (N : ℝ)) := by
        calc _ ≤ ∑ n ∈ Finset.Ico d N,
                (d : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
              apply Finset.sum_le_sum
              intro n hn
              rw [Finset.mem_Ico] at hn
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
              have hdiff_nn : 0 ≤ (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
                have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
                have := one_div_le_one_div_of_le hn_pos hle
                linarith
              exact mul_le_mul_of_nonneg_right
                ((le_abs_self _).trans (abs_chi_partial_sum_le hd4 n)) hdiff_nn
          _ = (d : ℝ) * ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / (N : ℝ)) := by
              rw [← Finset.mul_sum, telescope_Ico_inv d N hNd]
      have hring : (d : ℝ) / (N : ℝ) + (d : ℝ) * ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / (N : ℝ)) = 1 := by
        field_simp [hd_pos.ne', hN_pos.ne']; ring
      linarith
    linarith
  exact le_of_tendsto hL (Filter.eventually_atTop.mpr ⟨d, hle⟩)

lemma sum_divisor_chi_eq (d X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ n.divisors, chi d m =
      ∑ m ∈ Finset.Icc 1 X, chi d m * ((X / m : ℕ) : ℝ) := by
  have h1 : ∀ m ∈ Finset.Icc 1 X,
      chi d m * ((X / m : ℕ) : ℝ) = ∑ q ∈ Finset.Icc 1 (X / m), chi d m := by
    intro m _
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
    simp
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, m⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hn1, hnX⟩, ⟨hmdvd, hn0⟩⟩
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmdvd (by omega)
    have hm_le : m ≤ n := Nat.le_of_dvd (by omega) hmdvd
    refine ⟨⟨hm_pos, hm_le.trans hnX⟩, ?_, ?_⟩
    · exact Nat.div_pos hm_le hm_pos
    · exact Nat.div_le_div_right hnX
  · rintro ⟨n₁, m₁⟩ hp₁ ⟨n₂, m₂⟩ hp₂ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hm, hq⟩
    subst hm
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
    have hn1 : n₁ = m₁ * (n₁ / m₁) := (Nat.mul_div_cancel' hp₁.2.1).symm
    have hn2 : n₂ = m₁ * (n₂ / m₁) := (Nat.mul_div_cancel' hp₂.2.1).symm
    ext
    · rw [hn1, hn2, hq]
    · rfl
  · rintro ⟨m, q⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
    rcases hp with ⟨⟨hm1, hmX⟩, ⟨hq1, hqle⟩⟩
    have hmq_le : m * q ≤ X := by
      calc m * q ≤ m * (X / m) := Nat.mul_le_mul_left m hqle
        _ ≤ X := Nat.mul_div_le X m
    have hmq_pos : 1 ≤ m * q := Nat.mul_le_mul hm1 hq1
    refine ⟨⟨m * q, m⟩, ⟨⟨hmq_pos, hmq_le⟩, Nat.mem_divisors.mpr ⟨dvd_mul_right m q, Nat.pos_iff_ne_zero.mp hmq_pos⟩⟩, ?_⟩
    simp [Nat.mul_div_cancel_left q (by omega : 0 < m)]
  · intro _ _; rfl

lemma tendsto_divisor_sum_chi_div {d : ℕ} (hd4 : d % 4 = 3) {L : ℝ}
    (hL : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, chi d n / (n : ℝ)) atTop (nhds L)) :
    Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ n.divisors, chi d m) / (X : ℝ))
      atTop (nhds L) := by
  have hsqrt_top : Tendsto Nat.sqrt atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b * b, fun n hn => Nat.le_sqrt.mpr hn⟩
  have hmain : Tendsto (fun X : ℕ => ∑ m ∈ Finset.Icc 1 (Nat.sqrt X), chi d m / (m : ℝ))
      atTop (nhds L) := hL.comp hsqrt_top
  have herr_bound : ∀ X : ℕ, 1 ≤ X →
      |(∑ n ∈ Finset.Icc 1 X, ∑ m ∈ n.divisors, chi d m) / (X : ℝ) -
        ∑ m ∈ Finset.Icc 1 (Nat.sqrt X), chi d m / (m : ℝ)| ≤
      (2 * (d : ℝ) + 1) * ((Nat.sqrt X : ℝ) / (X : ℝ)) := by
    intro X hX
    let K := Nat.sqrt X
    have hK_le : K ≤ X := Nat.sqrt_le_self X
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    rw [sum_divisor_chi_eq]
    have hsplit : Finset.Icc 1 X = Finset.Icc 1 K ∪ Finset.Ioc K X := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Ioc K X) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, add_div]
    -- Part 1: 1 ≤ m ≤ K
    have hpart1 : |(∑ m ∈ Finset.Icc 1 K, chi d m * ((X / m : ℕ) : ℝ)) / (X : ℝ) -
        ∑ m ∈ Finset.Icc 1 K, chi d m / (m : ℝ)| ≤ (K : ℝ) / (X : ℝ) := by
      have heq : (∑ m ∈ Finset.Icc 1 K, chi d m * ((X / m : ℕ) : ℝ)) / (X : ℝ) -
          ∑ m ∈ Finset.Icc 1 K, chi d m / (m : ℝ) =
          (∑ m ∈ Finset.Icc 1 K, chi d m * (((X / m : ℕ) : ℝ) - (X : ℝ) / (m : ℝ))) / (X : ℝ) := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro m _
        field_simp [hX_pos.ne']
      rw [heq, abs_div, abs_of_pos hX_pos]
      apply div_le_div_of_nonneg_right _ hX_pos.le
      calc |∑ m ∈ Finset.Icc 1 K, chi d m * (((X / m : ℕ) : ℝ) - (X : ℝ) / (m : ℝ))|
          ≤ ∑ m ∈ Finset.Icc 1 K, |chi d m * (((X / m : ℕ) : ℝ) - (X : ℝ) / (m : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.Icc 1 K, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro m hm
            have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
            have hm_pos' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
            have hfrac : |((X / m : ℕ) : ℝ) - (X : ℝ) / (m : ℝ)| ≤ 1 := by
              have hdiv_mod : m * (X / m) + X % m = X := Nat.div_add_mod X m
              have hcast : (m : ℝ) * ((X / m : ℕ) : ℝ) + ((X % m : ℕ) : ℝ) = (X : ℝ) := by
                exact_mod_cast hdiv_mod
              have hdiff : ((X / m : ℕ) : ℝ) - (X : ℝ) / (m : ℝ) = -(((X % m : ℕ) : ℝ) / (m : ℝ)) := by
                field_simp [hm_pos'.ne']; linarith
              rw [hdiff, abs_neg, abs_of_nonneg (by positivity), div_le_one hm_pos']
              exact_mod_cast (Nat.mod_lt X hm_pos).le
            rw [abs_mul]
            calc |chi d m| * |((X / m : ℕ) : ℝ) - (X : ℝ) / (m : ℝ)|
                ≤ 1 * 1 := mul_le_mul (abs_chi_le_one d m) hfrac (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = (K : ℝ) := by simp
    -- Part 2: K < m ≤ X, swap sum over m and q
    have hswap : ∑ m ∈ Finset.Ioc K X, chi d m * ((X / m : ℕ) : ℝ) =
        ∑ q ∈ Finset.Icc 1 (X / (K + 1)), ∑ m ∈ Finset.Ioc K (X / q), chi d m := by
      have h1 : ∀ m ∈ Finset.Ioc K X,
          chi d m * ((X / m : ℕ) : ℝ) = ∑ q ∈ Finset.Icc 1 (X / m), chi d m := by
        intro m _
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]; simp
      rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨m, q⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
        rcases hp with ⟨⟨hKm, hmX⟩, ⟨hq1, hqle⟩⟩
        have hm_ge : K + 1 ≤ m := by omega
        have hmq_le : m * q ≤ X := by
          calc m * q ≤ m * (X / m) := Nat.mul_le_mul_left m hqle
            _ ≤ X := Nat.mul_div_le X m
        refine ⟨⟨hq1, ?_⟩, ⟨hKm, ?_⟩⟩
        · exact (Nat.le_div_iff_mul_le (by omega : 0 < K + 1)).mpr (by nlinarith)
        · exact (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr hmq_le
      · rintro ⟨m₁, q₁⟩ _ ⟨m₂, q₂⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨rfl, rfl⟩; rfl
      · rintro ⟨q, m⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
        rcases hp with ⟨⟨hq1, hqle⟩, ⟨hKm, hmle⟩⟩
        have hmq_le : m * q ≤ X := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hmle
        have hmX : m ≤ X := le_trans (Nat.le_mul_of_pos_right m (by omega)) hmq_le
        refine ⟨⟨m, q⟩, ⟨⟨hKm, hmX⟩, ⟨hq1, ?_⟩⟩, rfl⟩
        exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by rwa [mul_comm])
      · intro _ _; rfl
    have hpart2 : |(∑ m ∈ Finset.Ioc K X, chi d m * ((X / m : ℕ) : ℝ)) / (X : ℝ)| ≤
        2 * (d : ℝ) * ((K : ℝ) / (X : ℝ)) := by
      rw [hswap, abs_div, abs_of_pos hX_pos]
      have hdiv_le_K : X / (K + 1) ≤ K := by
        have hlt : X < (K + 1) * (K + 1) := by simpa [sq] using Nat.lt_succ_sqrt' X
        have := Nat.div_lt_of_lt_mul hlt
        omega
      have hsum_le : |∑ q ∈ Finset.Icc 1 (X / (K + 1)), ∑ m ∈ Finset.Ioc K (X / q), chi d m| ≤
          2 * (d : ℝ) * (K : ℝ) := by
        calc _ ≤ ∑ q ∈ Finset.Icc 1 (X / (K + 1)), |∑ m ∈ Finset.Ioc K (X / q), chi d m| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _q ∈ Finset.Icc 1 (X / (K + 1)), (2 * (d : ℝ)) := by
              apply Finset.sum_le_sum
              intro q hq
              by_cases hle : K ≤ X / q
              · have hsp : Finset.Icc 1 (X / q) = Finset.Icc 1 K ∪ Finset.Ioc K (X / q) := by
                  ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
                have hdj : Disjoint (Finset.Icc 1 K) (Finset.Ioc K (X / q)) := by
                  rw [Finset.disjoint_left]; intro m h1 h2; simp at h1 h2; omega
                have hsub : ∑ m ∈ Finset.Ioc K (X / q), chi d m =
                    (∑ m ∈ Finset.Icc 1 (X / q), chi d m) - (∑ m ∈ Finset.Icc 1 K, chi d m) := by
                  rw [hsp, Finset.sum_union hdj]; ring
                rw [hsub]
                calc _ ≤ |∑ m ∈ Finset.Icc 1 (X / q), chi d m| + |∑ m ∈ Finset.Icc 1 K, chi d m| :=
                      abs_sub _ _
                  _ ≤ (d : ℝ) + (d : ℝ) := by
                      exact add_le_add (abs_chi_partial_sum_le hd4 _) (abs_chi_partial_sum_le hd4 _)
                  _ = 2 * (d : ℝ) := by ring
              · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, abs_zero]
                positivity
          _ = ((X / (K + 1) : ℕ) : ℝ) * (2 * (d : ℝ)) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
          _ ≤ (K : ℝ) * (2 * (d : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hdiv_le_K) (by positivity)
          _ = 2 * (d : ℝ) * (K : ℝ) := by ring
      calc _ ≤ 2 * (d : ℝ) * (K : ℝ) / (X : ℝ) := div_le_div_of_nonneg_right hsum_le hX_pos.le
        _ = 2 * (d : ℝ) * ((K : ℝ) / (X : ℝ)) := by ring
    have hrearr :
        (∑ m ∈ Finset.Icc 1 K, chi d m * ((X / m : ℕ) : ℝ)) / (X : ℝ) +
          (∑ m ∈ Finset.Ioc K X, chi d m * ((X / m : ℕ) : ℝ)) / (X : ℝ) -
          ∑ m ∈ Finset.Icc 1 K, chi d m / (m : ℝ) =
        ((∑ m ∈ Finset.Icc 1 K, chi d m * ((X / m : ℕ) : ℝ)) / (X : ℝ) -
          ∑ m ∈ Finset.Icc 1 K, chi d m / (m : ℝ)) +
          (∑ m ∈ Finset.Ioc K X, chi d m * ((X / m : ℕ) : ℝ)) / (X : ℝ) := by ring
    rw [hrearr]
    have htri := abs_add_le
      ((∑ m ∈ Finset.Icc 1 K, chi d m * ((X / m : ℕ) : ℝ)) / (X : ℝ) -
        ∑ m ∈ Finset.Icc 1 K, chi d m / (m : ℝ))
      ((∑ m ∈ Finset.Ioc K X, chi d m * ((X / m : ℕ) : ℝ)) / (X : ℝ))
    linarith
  have herr_zero : Tendsto (fun X : ℕ => (2 * (d : ℝ) + 1) * ((Nat.sqrt X : ℝ) / (X : ℝ)))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun X : ℕ => (Nat.sqrt X : ℝ) / (X : ℝ)) atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun X : ℕ => (1 : ℝ) / Real.sqrt (X : ℝ)) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with X hX
        have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) hX_pos.le]
          exact_mod_cast (by simpa [sq] using Nat.sqrt_le X)
        calc (Nat.sqrt X : ℝ) / (X : ℝ)
            ≤ Real.sqrt (X : ℝ) / (X : ℝ) := div_le_div_of_nonneg_right hsq hX_pos.le
          _ = 1 / Real.sqrt (X : ℝ) := by
              have hsq_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
              rw [div_eq_div_iff hX_pos.ne' hsq_pos.ne', one_mul, Real.mul_self_sqrt hX_pos.le]
      · have h1 : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
    simpa using h0.const_mul (2 * (d : ℝ) + 1)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hmain) (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp herr_zero) (ε / 2) (by linarith)
  refine ⟨max 1 (max N₁ N₂), fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hXN1 : N₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXN2 : N₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have h1 := hN₁ X hXN1
  have h2 := hN₂ X hXN2
  rw [Real.dist_eq] at h1 h2 ⊢
  rw [sub_zero, abs_of_nonneg (by positivity)] at h2
  have h3 := herr_bound X hX1
  have htri : |(∑ n ∈ Finset.Icc 1 X, ∑ m ∈ n.divisors, chi d m) / (X : ℝ) - L| ≤
      |(∑ n ∈ Finset.Icc 1 X, ∑ m ∈ n.divisors, chi d m) / (X : ℝ) -
        ∑ m ∈ Finset.Icc 1 (Nat.sqrt X), chi d m / (m : ℝ)| +
      |∑ m ∈ Finset.Icc 1 (Nat.sqrt X), chi d m / (m : ℝ) - L| := by
    have := abs_add_le
      ((∑ n ∈ Finset.Icc 1 X, ∑ m ∈ n.divisors, chi d m) / (X : ℝ) -
        ∑ m ∈ Finset.Icc 1 (Nat.sqrt X), chi d m / (m : ℝ))
      (∑ m ∈ Finset.Icc 1 (Nat.sqrt X), chi d m / (m : ℝ) - L)
    simpa using this
  linarith

/-! ### Section 2: Reduced binary quadratic forms, SL₂(ℤ)-equivalence, and Gauss representation formula -/

/-- The exact finite set of reduced primitive positive-definite binary quadratic forms of discriminant `-d`. -/
noncomputable def ReducedFormSet (d : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  letI := Classical.propDecidable
  (Finset.Icc (1 : ℤ) (d : ℤ) ×ˢ
    (Finset.Icc (-(d : ℤ)) (d : ℤ) ×ˢ Finset.Icc (1 : ℤ) (d : ℤ))).filter
    (fun t =>
      let a := t.1; let b := t.2.1; let c := t.2.2;
      b ^ 2 - 4 * a * c = -(d : ℤ) ∧
      |b| ≤ a ∧ a ≤ c ∧
      ((|b| = a ∨ a = c) → 0 ≤ b) ∧
      Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)

/-- Predicate for a reduced primitive positive-definite form of discriminant `-d`. -/
def IsReduced (d : ℕ) (t : ℤ × ℤ × ℤ) : Prop :=
  0 < t.1 ∧
  t.2.1 ^ 2 - 4 * t.1 * t.2.2 = -(d : ℤ) ∧
  |t.2.1| ≤ t.1 ∧ t.1 ≤ t.2.2 ∧
  ((|t.2.1| = t.1 ∨ t.1 = t.2.2) → 0 ≤ t.2.1) ∧
  Nat.gcd (Nat.gcd t.1.natAbs t.2.1.natAbs) t.2.2.natAbs = 1

lemma mem_ReducedFormSet_iff {d : ℕ} (hd : 0 < d) (t : ℤ × ℤ × ℤ) :
    t ∈ ReducedFormSet d ↔ IsReduced d t := by
  classical
  rcases t with ⟨a, b, c⟩
  simp only [ReducedFormSet, IsReduced, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, hdisc, hba, hac, hsign, hprim⟩
    exact ⟨by omega, hdisc, hba, hac, hsign, hprim⟩
  · rintro ⟨ha, hdisc, hba, hac, hsign, hprim⟩
    have hb_sq : b ^ 2 ≤ a ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg b) hba
      simpa [sq_abs, sq] using this
    have h3a2 : 3 * a ^ 2 ≤ (d : ℤ) := by nlinarith
    have ha_le : a ≤ (d : ℤ) := by nlinarith
    have hb_le : -(d : ℤ) ≤ b ∧ b ≤ (d : ℤ) := by
      have := abs_le.mp hba
      omega
    have hc_le : c ≤ (d : ℤ) := by
      have h4ac : 4 * a * c = b ^ 2 + (d : ℤ) := by omega
      have h4c : 4 * c ≤ 4 * a * c := by nlinarith
      nlinarith
    exact ⟨⟨⟨by omega, ha_le⟩, hb_le, ⟨by omega, hc_le⟩⟩, hdisc, hba, hac, hsign, hprim⟩

/-- Evaluation of binary quadratic form `(a, b, c)` at `(x, y)`. -/
def evalForm (f : ℤ × ℤ × ℤ) (x y : ℤ) : ℤ :=
  f.1 * x ^ 2 + f.2.1 * x * y + f.2.2 * y ^ 2

/-- Right action of a 2x2 integer matrix `[[p, q], [r, s]]` on a binary quadratic form. -/
def actForm (p q r s : ℤ) (f : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (f.1 * p ^ 2 + f.2.1 * p * r + f.2.2 * r ^ 2,
   2 * f.1 * p * q + f.2.1 * (p * s + q * r) + 2 * f.2.2 * r * s,
   f.1 * q ^ 2 + f.2.1 * q * s + f.2.2 * s ^ 2)

lemma evalForm_actForm (p q r s : ℤ) (f : ℤ × ℤ × ℤ) (x y : ℤ) :
    evalForm (actForm p q r s f) x y = evalForm f (p * x + q * y) (r * x + s * y) := by
  simp only [evalForm, actForm]; ring

lemma disc_actForm (p q r s : ℤ) (f : ℤ × ℤ × ℤ) :
    (actForm p q r s f).2.1 ^ 2 - 4 * (actForm p q r s f).1 * (actForm p q r s f).2.2 =
      (p * s - q * r) ^ 2 * (f.2.1 ^ 2 - 4 * f.1 * f.2.2) := by
  simp only [actForm]; ring

lemma actForm_comp (p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : ℤ) (f : ℤ × ℤ × ℤ) :
    actForm p₂ q₂ r₂ s₂ (actForm p₁ q₁ r₁ s₁ f) =
      actForm (p₁ * p₂ + q₁ * r₂) (p₁ * q₂ + q₁ * s₂)
              (r₁ * p₂ + s₁ * r₂) (r₁ * q₂ + s₁ * s₂) f := by
  simp only [actForm]; ext <;> ring

lemma actForm_inv {p q r s : ℤ} (hdet : p * s - q * r = 1) (f : ℤ × ℤ × ℤ) :
    actForm s (-q) (-r) p (actForm p q r s f) = f := by
  rw [actForm_comp]
  have h1 : p * s + q * (-r) = 1 := by linarith
  have h2 : p * (-q) + q * p = 0 := by ring
  have h3 : r * s + s * (-r) = 0 := by ring
  have h4 : r * (-q) + s * p = 1 := by linarith
  rw [h1, h2, h3, h4]
  simp only [actForm]; ext <;> ring

lemma primitive_of_squarefree {d : ℕ} {a b c : ℤ} (hsq : Squarefree d)
    (hdisc : b ^ 2 - 4 * a * c = -(d : ℤ)) :
    Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1 := by
  let g := Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs
  have hg := Nat.dvd_gcd_iff.mp (dvd_refl g)
  have hab := Nat.dvd_gcd_iff.mp hg.1
  have castDvd : ∀ u : ℤ, g ∣ u.natAbs → (g : ℤ) ∣ u := fun u hu => by
    apply Int.natAbs_dvd_natAbs.mp; simpa using hu
  obtain ⟨x, hx⟩ := castDvd a hab.1
  obtain ⟨y, hy⟩ := castDvd b hab.2
  obtain ⟨z, hz⟩ := castDvd c hg.2
  have hdiv : (g : ℤ) * (g : ℤ) ∣ (d : ℤ) :=
    ⟨4 * x * z - y ^ 2, by rw [hx, hy, hz] at hdisc; linarith⟩
  exact Nat.isUnit_iff.mp (hsq g (by exact_mod_cast hdiv))

lemma exists_sl2_reduced {d : ℕ} (hd_pos : 0 < d) (hsq : Squarefree d) :
    ∀ n : ℕ, ∀ f : ℤ × ℤ × ℤ, f.1.natAbs = n → 0 < f.1 →
      f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -(d : ℤ) →
      ∃ p q r s : ℤ, p * s - q * r = 1 ∧ IsReduced d (actForm p q r s f) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ⟨a, b, c⟩ haN ha hdisc
    dsimp only at haN ha hdisc
    -- Step 1: shear by T^k so that -a < b' ≤ a
    let k : ℤ := (a - b) / (2 * a)
    let f1 := actForm 1 k 0 1 (a, b, c)
    have hf1_eq : f1 = (a, b + 2 * a * k, a * k ^ 2 + b * k + c) := by
      simp only [f1, actForm]; ext <;> ring
    have hrem := Int.emod_add_mul_ediv (a - b) (2 * a)
    have hlo := Int.emod_nonneg (a - b) (by omega : 2 * a ≠ 0)
    have hhi := Int.emod_lt_of_pos (a - b) (by omega : 0 < 2 * a)
    have hb1 : -a < f1.2.1 ∧ f1.2.1 ≤ a := by
      rw [hf1_eq]; dsimp only [k]; omega
    have hdisc1 : f1.2.1 ^ 2 - 4 * f1.1 * f1.2.2 = -(d : ℤ) := by
      rw [disc_actForm]; norm_num; exact hdisc
    have ha1 : f1.1 = a := by rw [hf1_eq]
    have hc1_pos : 0 < f1.2.2 := by
      by_contra h
      push Not at h
      nlinarith [sq_nonneg f1.2.1]
    by_cases hac : a < f1.2.2
    · refine ⟨1, k, 0, 1, by ring, ?_⟩
      change IsReduced d f1
      refine ⟨by omega, hdisc1, ?_, by omega, ?_, primitive_of_squarefree hsq hdisc1⟩
      · rw [abs_le]; omega
      · intro hbd
        rcases hbd with hba | h_eq
        · rw [ha1, abs_eq (by omega : 0 ≤ a)] at hba; omega
        · omega
    · by_cases heq : a = f1.2.2
      · by_cases hb0 : 0 ≤ f1.2.1
        · refine ⟨1, k, 0, 1, by ring, ?_⟩
          change IsReduced d f1
          refine ⟨by omega, hdisc1, ?_, by omega, fun _ => hb0,
            primitive_of_squarefree hsq hdisc1⟩
          rw [abs_le]; omega
        · -- Apply S = [[0, -1], [1, 0]] after T^k: maps (a, b1, a) to (a, -b1, a) with -b1 > 0
          let f2 := actForm 0 (-1) 1 0 f1
          have hf2_eq : f2 = (f1.2.2, -f1.2.1, f1.1) := by
            simp only [f2, actForm]; ext <;> ring
          have hcomp : actForm k (-1) 1 0 (a, b, c) = f2 := by
            have := actForm_comp 1 k 0 1 0 (-1) 1 0 (a, b, c)
            simpa [f2, f1] using this.symm
          refine ⟨k, -1, 1, 0, by ring, ?_⟩
          rw [hcomp]
          have hdisc2 : f2.2.1 ^ 2 - 4 * f2.1 * f2.2.2 = -(d : ℤ) := by
            rw [disc_actForm]; norm_num; exact hdisc1
          refine ⟨by rw [hf2_eq]; omega, hdisc2, ?_, ?_, ?_, primitive_of_squarefree hsq hdisc2⟩
          · rw [hf2_eq]; dsimp only; rw [abs_le]; omega
          · rw [hf2_eq]; dsimp only; omega
          · rw [hf2_eq]; dsimp only; intro _; omega
      · -- f1.2.2 < a: apply S = [[0, -1], [1, 0]] and recurse on smaller a
        have hlt : f1.2.2 < a := by omega
        let f2 := actForm 0 (-1) 1 0 f1
        have hf2_eq : f2 = (f1.2.2, -f1.2.1, f1.1) := by
          simp only [f2, actForm]; ext <;> ring
        have hsmall : f2.1.natAbs < n := by
          rw [hf2_eq, ← haN]
          exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hc1_pos.le hlt
        have hdisc2 : f2.2.1 ^ 2 - 4 * f2.1 * f2.2.2 = -(d : ℤ) := by
          rw [disc_actForm]; norm_num; exact hdisc1
        obtain ⟨p', q', r', s', hdet', hred'⟩ :=
          ih f2.1.natAbs hsmall f2 rfl (by rw [hf2_eq]; exact hc1_pos) hdisc2
        have hcomp1 : f2 = actForm k (-1) 1 0 (a, b, c) := by
          have := actForm_comp 1 k 0 1 0 (-1) 1 0 (a, b, c)
          simpa [f2, f1] using this
        rw [hcomp1, actForm_comp] at hred'
        refine ⟨_, _, _, _, ?_, hred'⟩
        linear_combination hdet'

lemma evalForm_reduced_ge_a {d : ℕ} {f : ℤ × ℤ × ℤ} (hf : IsReduced d f)
    {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) : f.1 ≤ evalForm f x y := by
  rcases f with ⟨a, b, c⟩
  dsimp only [IsReduced] at hf
  rcases hf with ⟨ha, _, hba, hac, _, _⟩
  simp only [evalForm]
  have hb_le : -(a * |x| * |y|) ≤ b * x * y := by
    have h1 : |b * x * y| ≤ a * |x| * |y| := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hba (abs_nonneg x)) (abs_nonneg y)
    linarith [(neg_abs_le (b * x * y))]
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr rfl)
    have hx1 : 1 ≤ |x| := Int.one_le_abs hx
    have hx2 : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith
  · by_cases hx : x = 0
    · subst hx
      have hy1 : 1 ≤ |y| := Int.one_le_abs hy
      have hy2 : 1 ≤ y ^ 2 := by rw [← sq_abs]; nlinarith
      nlinarith
    · have hx1 : 1 ≤ |x| := Int.one_le_abs hx
      have hy1 : 1 ≤ |y| := Int.one_le_abs hy
      have hsq : a * (|x| - |y|) ^ 2 ≥ 0 := mul_nonneg ha.le (sq_nonneg _)
      have hxy1 : 1 ≤ |x| * |y| := by nlinarith
      have h2 : a * x ^ 2 + b * x * y + c * y ^ 2 ≥
          a * (|x| - |y|) ^ 2 + a * |x| * |y| + (c - a) * y ^ 2 := by
        have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
        nlinarith
      have hcy : 0 ≤ (c - a) * y ^ 2 := mul_nonneg (by omega) (sq_nonneg y)
      nlinarith

private lemma sl2_reduced_r_eq_zero {d : ℕ} (hd3 : 3 < d) (hsq : Squarefree d) (hd4 : d % 4 = 3)
    {a b c b' c' p q r s : ℤ}
    (hf : IsReduced d (a, b, c)) (hg : IsReduced d (a, b', c'))
    (hdet : p * s - q * r = 1) (hact : actForm p q r s (a, b, c) = (a, b', c')) :
    r = 0 := by
  dsimp only [IsReduced] at hf hg
  rcases hf with ⟨ha, hdisc_f, hba, hac, hsign_f, _⟩
  rcases hg with ⟨_, hdisc_g, hb'a, ha'c', hsign_g, _⟩
  have hfpr : a * p ^ 2 + b * p * r + c * r ^ 2 = a := by
    have := congrArg Prod.fst hact; simpa [actForm] using this
  have hnot_eq_all : ¬ (a = c ∧ |b| = a) := by
    rintro ⟨rfl, hba_eq⟩
    have hb2 : b ^ 2 = a ^ 2 := by rw [← sq_abs, hba_eq]
    have h3 : 3 * a ^ 2 = (d : ℤ) := by linarith only [hb2, hdisc_f]
    have hdvd : a.natAbs * a.natAbs ∣ d := by
      refine ⟨3, ?_⟩
      have h1 : ((a.natAbs * a.natAbs : ℕ) : ℤ) = a ^ 2 := by
        rw [Nat.cast_mul, ← sq, Int.natAbs_sq]
      exact_mod_cast (show (d : ℤ) = ((a.natAbs * a.natAbs : ℕ) : ℤ) * 3 by linarith only [h1, h3])
    have ha1 : a.natAbs = 1 := Nat.isUnit_iff.mp (hsq a.natAbs hdvd)
    have ha_eq1 : a = 1 := by omega
    rw [ha_eq1] at h3; omega
  have hnot_eq_zero : ¬ (a = c ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    have hd_eq : (d : ℤ) = 4 * a ^ 2 := by linarith only [hdisc_f]
    omega
  by_contra hr_ne
  have hr1 : 1 ≤ |r| := Int.one_le_abs hr_ne
  by_cases hp0 : p = 0
  · subst hp0
    have hcr2 : c * r ^ 2 = a := by linarith only [hfpr]
    have hr2_ge1 : 1 ≤ r ^ 2 := by rw [← sq_abs]; nlinarith only [hr1]
    have hr2 : r ^ 2 = 1 := by nlinarith only [ha, hac, hcr2, hr2_ge1]
    have hca : c = a := by rw [hr2, mul_one] at hcr2; exact hcr2
    have hb_pos : 0 < b := by
      have hnn : 0 ≤ b := hsign_f (Or.inr hca.symm)
      have hbne : b ≠ 0 := fun h => hnot_eq_zero ⟨hca.symm, h⟩
      omega
    have hb_lt : b < a := by
      have hne : |b| ≠ a := fun h => hnot_eq_all ⟨hca.symm, h⟩
      rw [abs_of_pos hb_pos] at hne hba
      omega
    have hqr : q * r = -1 := by linarith only [hdet]
    have hr_pm : r = 1 ∨ r = -1 := sq_eq_one_iff.mp hr2
    have hb'_eq : b' = -b + 2 * a * (r * s) := by
      have := congrArg (fun t => t.2.1) hact
      simp only [actForm] at this
      have h1 : b * (0 * s + q * r) + 2 * c * r * s = -b + 2 * a * (r * s) := by
        rw [hqr, hca]; ring
      linarith only [this, h1]
    have hc'_eq : c' = a * q ^ 2 + b * q * s + a * s ^ 2 := by
      have := congrArg (fun t => t.2.2) hact
      simp only [actForm] at this
      rw [hca] at this; linarith only [this]
    set k := r * s
    have hba' := abs_le.mp hb'a
    have hk0 : k = 0 := by
      have h1 : -a ≤ -b + 2 * a * k := by linarith only [hba'.1, hb'_eq]
      have h2 : -b + 2 * a * k ≤ a := by linarith only [hba'.2, hb'_eq]
      nlinarith only [ha, hb_pos, hb_lt, h1, h2]
    have hs0 : s = 0 := by
      rcases hr_pm with rfl | rfl <;> simp [k] at hk0 <;> omega
    rw [hk0, mul_zero, add_zero] at hb'_eq
    rw [hs0, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hc'_eq
    have hq2 : q ^ 2 = 1 := by rcases hr_pm with rfl | rfl <;> nlinarith only [hqr]
    rw [hq2, mul_one] at hc'_eq
    have hb'_nn : 0 ≤ b' := hsign_g (Or.inr hc'_eq.symm)
    omega
  · have hp1 : 1 ≤ |p| := Int.one_le_abs hp0
    have hb_le : -(a * |p| * |r|) ≤ b * p * r := by
      have h1 : |b * p * r| ≤ a * |p| * |r| := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hba (abs_nonneg p)) (abs_nonneg r)
      linarith only [neg_abs_le (b * p * r), h1]
    have hp2 : p ^ 2 = |p| ^ 2 := (sq_abs p).symm
    have hr2 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
    have hdiff : a * (|p| - |r|) ^ 2 + (c - a) * r ^ 2 + (a * |p| * |r| + b * p * r) = a - a * |p| * |r| := by
      calc a * (|p| - |r|) ^ 2 + (c - a) * r ^ 2 + (a * |p| * |r| + b * p * r)
          = (a * p ^ 2 + b * p * r + c * r ^ 2) - a * |p| * |r| := by rw [hp2, hr2]; ring
        _ = a - a * |p| * |r| := by rw [hfpr]
    have hge1 : 0 ≤ a * (|p| - |r|) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    have hge2 : 0 ≤ (c - a) * r ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
    have hge3 : 0 ≤ a * |p| * |r| + b * p * r := by linarith only [hb_le]
    have hprod_le : a * (|p| * |r|) ≤ a := by linarith only [hdiff, hge1, hge2, hge3]
    have hprod_ge : 1 ≤ |p| * |r| := by nlinarith only [hp1, hr1]
    have hprod1 : |p| * |r| = 1 := by nlinarith only [ha, hprod_le, hprod_ge]
    have hpr1 : |p| = 1 ∧ |r| = 1 :=
      ⟨by nlinarith only [hp1, hr1, hprod1], by nlinarith only [hp1, hr1, hprod1]⟩
    have hdiff0 : a * (|p| - |r|) ^ 2 + (c - a) * r ^ 2 + (a * |p| * |r| + b * p * r) = 0 := by
      rw [hdiff, mul_assoc, hprod1, mul_one, sub_self]
    have hca_zero : (c - a) * r ^ 2 = 0 := by linarith only [hdiff0, hge1, hge2, hge3]
    have hr2_eq1 : r ^ 2 = 1 := by rw [hr2, hpr1.2]; norm_num
    have hca : c = a := by rw [hr2_eq1, mul_one] at hca_zero; omega
    have hba_eq : |b| = a := by
      have h1 : a * |p| * |r| + b * p * r = 0 := by linarith only [hdiff0, hge1, hge2, hge3]
      have h1' : b * p * r = -a := by rw [mul_assoc, hprod1, mul_one] at h1; linarith only [h1]
      have h2 : |b * p * r| = a := by rw [h1', abs_neg, abs_of_pos ha]
      rw [abs_mul, abs_mul, hpr1.1, hpr1.2, mul_one, mul_one] at h2
      exact h2
    exact hnot_eq_all ⟨hca.symm, hba_eq⟩

lemma sl2_reduced_unique_and_stab {d : ℕ} (hd3 : 3 < d) (hsq : Squarefree d) (hd4 : d % 4 = 3)
    {f g : ℤ × ℤ × ℤ} (hf : IsReduced d f) (hg : IsReduced d g)
    {p q r s : ℤ} (hdet : p * s - q * r = 1) (hact : actForm p q r s f = g) :
    f = g ∧ ((p = 1 ∧ q = 0 ∧ r = 0 ∧ s = 1) ∨ (p = -1 ∧ q = 0 ∧ r = 0 ∧ s = -1)) := by
  have hinv : actForm s (-q) (-r) p g = f := by
    rw [← hact]; exact actForm_inv hdet f
  have hpr_ne : p ≠ 0 ∨ r ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨hp, hr⟩; rw [hp, hr] at hdet; omega
  have hsr_ne : s ≠ 0 ∨ (-r) ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨hs, hr⟩; rw [hs, show r = 0 by omega] at hdet; omega
  have ha_le : f.1 ≤ g.1 := by
    have h1 : g.1 = evalForm f p r := by
      have := congrArg Prod.fst hact; simpa [actForm, evalForm] using this.symm
    rw [h1]; exact evalForm_reduced_ge_a hf hpr_ne
  have ha_ge : g.1 ≤ f.1 := by
    have h1 : f.1 = evalForm g s (-r) := by
      have := congrArg Prod.fst hinv; simpa [actForm, evalForm] using this.symm
    rw [h1]; exact evalForm_reduced_ge_a hg hsr_ne
  have ha_eq : f.1 = g.1 := le_antisymm ha_le ha_ge
  rcases f with ⟨a, b, c⟩
  rcases g with ⟨a', b', c'⟩
  dsimp only at ha_eq
  subst ha_eq
  have hr0 : r = 0 := sl2_reduced_r_eq_zero hd3 hsq hd4 hf hg hdet hact
  subst hr0
  dsimp only [IsReduced] at hf hg
  rcases hf with ⟨ha, _, hba, _, hsign_f, _⟩
  rcases hg with ⟨_, _, hb'a, _, hsign_g, _⟩
  have hps : p * s = 1 := by linarith only [hdet]
  have hp_pm : (p = 1 ∧ s = 1) ∨ (p = -1 ∧ s = -1) := by
    have hp2 : p ^ 2 = 1 := by
      have : p ∣ 1 := ⟨s, hps.symm⟩
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one this) with rfl | rfl <;> norm_num
    rcases sq_eq_one_iff.mp hp2 with rfl | rfl
    · left; exact ⟨rfl, by omega⟩
    · right; exact ⟨rfl, by omega⟩
  have hb'_eq : b' = b + 2 * a * (p * q) := by
    have := congrArg (fun t => t.2.1) hact
    simp only [actForm] at this
    rw [hps] at this; linarith only [this]
  set k := p * q
  have hba1 := abs_le.mp hba
  have hba2 := abs_le.mp hb'a
  have hk0 : k = 0 := by
    by_contra hk_ne
    have hdiff : b' - b = 2 * a * k := by linarith only [hb'_eq]
    by_cases hk_pos : 0 < k
    · have h2a : 2 * a ≤ b' - b := by nlinarith only [ha, hk_pos, hdiff]
      have hbm : b = -a := by omega
      have hbn : 0 ≤ b := hsign_f (Or.inl (by rw [hbm, abs_neg, abs_of_pos ha]))
      omega
    · have hk_le : k ≤ -1 := by omega
      have h2a : b' - b ≤ -(2 * a) := by nlinarith only [ha, hk_le, hdiff]
      have hb'm : b' = -a := by omega
      have hb'n : 0 ≤ b' := hsign_g (Or.inl (by rw [hb'm, abs_neg, abs_of_pos ha]))
      omega
  have hq0 : q = 0 := by rcases hp_pm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [k] at hk0 <;> omega
  subst hq0
  have hfg : (a, b, c) = (a, b', c') := by
    rw [← hact]
    rcases hp_pm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [actForm]; ext <;> ring)
  rcases hp_pm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hfg, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨hfg, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

lemma reduced_evalForm_bounds {d : ℕ} {f : ℤ × ℤ × ℤ} (hf : IsReduced d f)
    {x y : ℤ} {n : ℕ} (hval : evalForm f x y = (n : ℤ)) :
    |x| ≤ 2 * (n : ℤ) ∧ |y| ≤ 2 * (n : ℤ) := by
  rcases f with ⟨a, b, c⟩
  rcases hf with ⟨ha, _, hba, hac, _, _⟩
  simp only [evalForm] at hval
  have h2b : -(a * (x ^ 2 + y ^ 2)) ≤ 2 * b * x * y := by
    have h1 : |2 * b * x * y| ≤ 2 * a * |x| * |y| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hba (by norm_num)) (abs_nonneg x)) (abs_nonneg y)
    have h2 : 2 * |x| * |y| ≤ x ^ 2 + y ^ 2 := by
      have : 0 ≤ (|x| - |y|) ^ 2 := sq_nonneg _
      have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
      have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
      nlinarith
    have h3 : 2 * a * |x| * |y| ≤ a * (x ^ 2 + y ^ 2) := by nlinarith
    linarith [neg_abs_le (2 * b * x * y)]
  have hsum : x ^ 2 + y ^ 2 ≤ 2 * (n : ℤ) := by
    have : a * x ^ 2 + c * y ^ 2 ≤ 2 * (a * x ^ 2 + b * x * y + c * y ^ 2) := by nlinarith
    nlinarith [sq_nonneg x, sq_nonneg y]
  have hx_le : |x| ≤ x ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  have hy_le : |y| ≤ y ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg y]
  exact ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg x]⟩

/-- All representations `(x, y)` of `n` by `f`. -/
def allReps (f : ℤ × ℤ × ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) ×ˢ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))).filter
    (fun xy => evalForm f xy.1 xy.2 = (n : ℤ))

/-- Primitive representations `(x, y)` of `n` by `f` (`gcd(|x|, |y|) = 1`). -/
def primReps (f : ℤ × ℤ × ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  (allReps f n).filter (fun xy => Nat.gcd xy.1.natAbs xy.2.natAbs = 1)

lemma mem_allReps_iff {d : ℕ} {f : ℤ × ℤ × ℤ} (hf : IsReduced d f) {n : ℕ} (xy : ℤ × ℤ) :
    xy ∈ allReps f n ↔ evalForm f xy.1 xy.2 = (n : ℤ) := by
  simp only [allReps, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    have hb := reduced_evalForm_bounds hf h
    exact ⟨⟨abs_le.mp hb.1, abs_le.mp hb.2⟩, h⟩

lemma mem_primReps_iff {d : ℕ} {f : ℤ × ℤ × ℤ} (hf : IsReduced d f) {n : ℕ} (xy : ℤ × ℤ) :
    xy ∈ primReps f n ↔ evalForm f xy.1 xy.2 = (n : ℤ) ∧ Nat.gcd xy.1.natAbs xy.2.natAbs = 1 := by
  simp only [primReps, Finset.mem_filter, mem_allReps_iff hf]

/-- Solutions `B ∈ [0, 2n)` to `B^2 + d ≡ 0 (mod 4n)`. -/
def rootSet (d n : ℕ) : Finset ℕ :=
  (Finset.range (2 * n)).filter (fun B => (4 * (n : ℤ)) ∣ (B : ℤ) ^ 2 + (d : ℤ))

/-- Number of solutions `B ∈ [0, 2n)` to `B^2 ≡ -d (mod 4n)`. -/
def rho (d n : ℕ) : ℕ := (rootSet d n).card

lemma sum_primReps_eq_two_mul_rho {d : ℕ} (hd3 : 3 < d) (hsq : Squarefree d) (hd4 : d % 4 = 3)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ f ∈ ReducedFormSet d, (primReps f n).card = 2 * rho d n := by
  classical
  let P : Finset ((ℤ × ℤ × ℤ) × (ℤ × ℤ)) :=
    (ReducedFormSet d).sigma (fun f => primReps f n) |>.map
      ⟨fun s => (s.1, s.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
  have hcardP : P.card = ∑ f ∈ ReducedFormSet d, (primReps f n).card := by
    rw [Finset.card_map, Finset.card_sigma]
  -- For every (f, (p, r)) ∈ P, there exists a unique B ∈ rootSet d n such that
  -- ∃ q s, p*s - q*r = 1 ∧ (actForm p q r s f).2.1 = B.
  have hmap_ex : ∀ u : (ℤ × ℤ × ℤ) × (ℤ × ℤ), u ∈ P →
      ∃ B ∈ rootSet d n, ∃ q s : ℤ, u.2.1 * s - q * u.2.2 = 1 ∧
        (actForm u.2.1 q u.2.2 s u.1).2.1 = (B : ℤ) := by
    rintro ⟨f, ⟨p, r⟩⟩ hu
    simp only [P, Finset.mem_map, Finset.mem_sigma] at hu
    rcases hu with ⟨⟨f', pr'⟩, ⟨hf', hpr'⟩, hEq⟩
    have hff' : f' = f := congrArg Prod.fst hEq
    have hpr_eq : pr' = (p, r) := congrArg Prod.snd hEq
    rw [hff'] at hf'
    rw [hff', hpr_eq] at hpr'
    have hf_red : IsReduced d f := (mem_ReducedFormSet_iff (by omega) f).mp hf'
    obtain ⟨hval, hgcd⟩ := (mem_primReps_iff hf_red (p, r)).mp hpr'
    have hcop : IsCoprime p r := by
      rw [Int.isCoprime_iff_gcd_eq_one]; exact hgcd
    obtain ⟨s₀, q₀', hbez⟩ := hcop
    let q₀ : ℤ := -q₀'
    have hdet0 : p * s₀ - q₀ * r = 1 := by dsimp only [q₀]; linarith
    let g0 := actForm p q₀ r s₀ f
    have hg0_a : g0.1 = (n : ℤ) := by
      simp only [g0, actForm]; exact hval
    have hg0_disc : g0.2.1 ^ 2 - 4 * (n : ℤ) * g0.2.2 = -(d : ℤ) := by
      rw [← hg0_a, disc_actForm, hdet0, one_pow, one_mul]; exact hf_red.2.1
    let k : ℤ := -(g0.2.1 / (2 * (n : ℤ)))
    let Bz : ℤ := g0.2.1 % (2 * (n : ℤ))
    have hBz_nn : 0 ≤ Bz := Int.emod_nonneg g0.2.1 (by omega)
    have hBz_lt : Bz < 2 * (n : ℤ) := Int.emod_lt_of_pos g0.2.1 (by omega)
    let B : ℕ := Bz.toNat
    have hB_cast : (B : ℤ) = Bz := Int.toNat_of_nonneg hBz_nn
    have hB_lt : B < 2 * n := by omega
    let q := q₀ + p * k
    let s := s₀ + r * k
    have hdet : p * s - q * r = 1 := by dsimp only [q, s]; linear_combination hdet0
    have hcomp : actForm p q r s f = actForm 1 k 0 1 g0 := by
      dsimp only [g0]
      rw [actForm_comp]
      congr 1
      · ring
      · dsimp only [q]; ring
      · ring
      · dsimp only [s]; ring
    have hB_eq : (actForm p q r s f).2.1 = (B : ℤ) := by
      rw [hcomp, hB_cast]
      have : (actForm 1 k 0 1 g0).2.1 = g0.2.1 + 2 * (n : ℤ) * k := by
        simp only [actForm]; rw [hg0_a]; ring
      rw [this]
      have hmod := Int.emod_add_mul_ediv g0.2.1 (2 * (n : ℤ))
      dsimp only [Bz, k]; linarith
    have hdisc_B : (B : ℤ) ^ 2 - 4 * (n : ℤ) * (actForm p q r s f).2.2 = -(d : ℤ) := by
      have ha_eq : (actForm p q r s f).1 = (n : ℤ) := by
        simp only [actForm]; exact hval
      rw [← hB_eq, ← ha_eq, disc_actForm, hdet, one_pow, one_mul]; exact hf_red.2.1
    have hB_mem : B ∈ rootSet d n := by
      simp only [rootSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨hB_lt, ⟨(actForm p q r s f).2.2, by linarith⟩⟩
    exact ⟨B, hB_mem, q, s, hdet, hB_eq⟩
  -- Uniqueness of B for given u ∈ P
  have hB_unique : ∀ (f : ℤ × ℤ × ℤ) (p r q₁ s₁ q₂ s₂ : ℤ) (B₁ B₂ : ℕ),
      evalForm f p r = (n : ℤ) →
      p * s₁ - q₁ * r = 1 → p * s₂ - q₂ * r = 1 →
      (actForm p q₁ r s₁ f).2.1 = (B₁ : ℤ) → (actForm p q₂ r s₂ f).2.1 = (B₂ : ℤ) →
      B₁ < 2 * n → B₂ < 2 * n → B₁ = B₂ := by
    intro f p r q₁ s₁ q₂ s₂ B₁ B₂ hval hd1 hd2 h1 h2 hlt1 hlt2
    -- Matrix M₁⁻¹ M₂ has first column (1, 0), hence is [[1, k], [0, 1]]
    let k : ℤ := s₁ * q₂ - q₁ * s₂
    have hq2 : q₂ = q₁ + p * k := by
      dsimp only [k]
      have : p * (s₁ * q₂ - q₁ * s₂) = (p * s₁ - q₁ * r) * q₂ - q₁ * (p * s₂ - q₂ * r) := by ring
      rw [hd1, hd2] at this; linarith
    have hs2 : s₂ = s₁ + r * k := by
      dsimp only [k]
      have : r * (s₁ * q₂ - q₁ * s₂) = -s₁ * (p * s₂ - q₂ * r) + (p * s₁ - q₁ * r) * s₂ := by ring
      rw [hd1, hd2] at this; linarith
    have hcomp : actForm p q₂ r s₂ f = actForm 1 k 0 1 (actForm p q₁ r s₁ f) := by
      rw [actForm_comp]
      congr 1 <;> [ring; linarith; ring; linarith]
    have hdiff : (B₂ : ℤ) = (B₁ : ℤ) + 2 * (n : ℤ) * k := by
      set g₁ := actForm p q₁ r s₁ f
      have ha1 : g₁.1 = (n : ℤ) := by simp only [g₁, actForm]; exact hval
      have h1' : (actForm 1 k 0 1 g₁).2.1 = g₁.2.1 + 2 * g₁.1 * k := by
        simp only [actForm]; ring
      rw [← h2, hcomp, h1', ha1, h1]
    have hk0 : k = 0 := by nlinarith only [hdiff, hlt1, hlt2, hn]
    rw [hk0, mul_zero, add_zero] at hdiff
    exact_mod_cast hdiff.symm
  -- Define map Φ : P → ℕ choosing B
  let Φ : ((ℤ × ℤ × ℤ) × (ℤ × ℤ)) → ℕ := fun u =>
    if hu : u ∈ P then (hmap_ex u hu).choose else 0
  have hΦ_mem : ∀ u ∈ P, Φ u ∈ rootSet d n := by
    intro u hu; simp only [Φ, dif_pos hu]; exact (hmap_ex u hu).choose_spec.1
  -- Show every fiber over B ∈ rootSet d n has cardinality 2
  have hfiber_card : ∀ B ∈ rootSet d n, (P.filter (fun u => Φ u = B)).card = 2 := by
    intro B hB
    simp only [rootSet, Finset.mem_filter, Finset.mem_range] at hB
    rcases hB with ⟨hB_lt, C, hC⟩
    have hdisc_B : (B : ℤ) ^ 2 - 4 * (n : ℤ) * C = -(d : ℤ) := by linarith
    obtain ⟨p₀, q₀, r₀, s₀, hdet0, hred0⟩ :=
      exists_sl2_reduced (by omega : 0 < d) hsq n (n, B, C) (by simp) (by omega) hdisc_B
    set f₀ := actForm p₀ q₀ r₀ s₀ ((n : ℤ), (B : ℤ), C)
    -- Inverse matrix M = [[s₀, -q₀], [-r₀, p₀]] carries f₀ to (n, B, C)
    have hact_f0 : actForm s₀ (-q₀) (-r₀) p₀ f₀ = ((n : ℤ), (B : ℤ), C) :=
      actForm_inv hdet0 ((n : ℤ), (B : ℤ), C)
    have hdet_inv : s₀ * p₀ - (-q₀) * (-r₀) = 1 := by linarith
    have hf0_mem : f₀ ∈ ReducedFormSet d := (mem_ReducedFormSet_iff (by omega) f₀).mpr hred0
    have hval1 : evalForm f₀ s₀ (-r₀) = (n : ℤ) := by
      have := congrArg Prod.fst hact_f0; simpa [actForm, evalForm] using this
    have hgcd1 : Nat.gcd s₀.natAbs (-r₀).natAbs = 1 := by
      change Int.gcd s₀ (-r₀) = 1
      rw [← Int.isCoprime_iff_gcd_eq_one]
      exact ⟨p₀, q₀, by linarith only [hdet0]⟩
    have hu1_mem : (f₀, (s₀, -r₀)) ∈ P := by
      simp only [P, Finset.mem_map, Finset.mem_sigma]
      exact ⟨⟨f₀, (s₀, -r₀)⟩, ⟨hf0_mem, (mem_primReps_iff hred0 _).mpr ⟨hval1, hgcd1⟩⟩, rfl⟩
    have hu2_mem : (f₀, (-s₀, r₀)) ∈ P := by
      simp only [P, Finset.mem_map, Finset.mem_sigma]
      refine ⟨⟨f₀, (-s₀, r₀)⟩, ⟨hf0_mem, (mem_primReps_iff hred0 _).mpr ⟨?_, ?_⟩⟩, rfl⟩
      · simp only [evalForm] at hval1 ⊢; linarith
      · simpa [Int.natAbs_neg] using hgcd1
    have hu_ne : (f₀, (s₀, -r₀)) ≠ (f₀, (-s₀, r₀)) := by
      intro h
      simp only [Prod.mk.injEq] at h
      have hs0 : s₀ = 0 := by omega
      have hr0 : r₀ = 0 := by omega
      rw [hs0, hr0] at hdet0; omega
    have hset_eq : P.filter (fun u => Φ u = B) = {(f₀, (s₀, -r₀)), (f₀, (-s₀, r₀))} := by
      ext ⟨f, ⟨p, r⟩⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hu, hΦB⟩
        simp only [Φ, dif_pos hu] at hΦB
        have hspec := (hmap_ex (f, (p, r)) hu).choose_spec
        rw [hΦB] at hspec
        obtain ⟨_, q, s, hdet, hB_eq⟩ := hspec
        simp only [P, Finset.mem_map, Finset.mem_sigma] at hu
        rcases hu with ⟨⟨f', pr'⟩, ⟨hf', hpr'⟩, hEq⟩
        have hff' : f' = f := congrArg Prod.fst hEq
        have hpr_eq : pr' = (p, r) := congrArg Prod.snd hEq
        rw [hff'] at hf'
        rw [hff', hpr_eq] at hpr'
        have hf_red : IsReduced d f := (mem_ReducedFormSet_iff (by omega) f).mp hf'
        obtain ⟨hval, _⟩ := (mem_primReps_iff hf_red (p, r)).mp hpr'
        have hact_eq : actForm p q r s f = ((n : ℤ), (B : ℤ), C) := by
          have ha_eq : (actForm p q r s f).1 = (n : ℤ) := by simp only [actForm]; exact hval
          have hdisc := disc_actForm p q r s f
          rw [ha_eq, hB_eq, hdet, one_pow, one_mul, hf_red.2.1] at hdisc
          have hc_eq : (actForm p q r s f).2.2 = C := by nlinarith
          ext <;> [exact ha_eq; exact hB_eq; exact hc_eq]
        -- Then M_0 ∘ M carries f to f₀
        have hcarry : actForm (p * p₀ + q * r₀) (p * q₀ + q * s₀)
            (r * p₀ + s * r₀) (r * q₀ + s * s₀) f = f₀ := by
          rw [← actForm_comp, hact_eq]
        have hdet_c : (p * p₀ + q * r₀) * (r * q₀ + s * s₀) -
            (p * q₀ + q * s₀) * (r * p₀ + s * r₀) = 1 := by
          have : (p * p₀ + q * r₀) * (r * q₀ + s * s₀) -
              (p * q₀ + q * s₀) * (r * p₀ + s * r₀) = (p * s - q * r) * (p₀ * s₀ - q₀ * r₀) := by ring
          rw [this, hdet, hdet0, mul_one]
        obtain ⟨hff0, hstab⟩ :=
          sl2_reduced_unique_and_stab hd3 hsq hd4 hf_red hred0 hdet_c hcarry
        rcases hstab with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · left
          refine ⟨hff0, ?_, ?_⟩
          · have : p = (p * p₀ + q * r₀) * s₀ - (p * q₀ + q * s₀) * r₀ := by
              have : (p * p₀ + q * r₀) * s₀ - (p * q₀ + q * s₀) * r₀ = p * (p₀ * s₀ - q₀ * r₀) := by ring
              rw [this, hdet0, mul_one]
            rw [h1, h2] at this; linarith
          · have : r = (r * p₀ + s * r₀) * s₀ - (r * q₀ + s * s₀) * r₀ := by
              have : (r * p₀ + s * r₀) * s₀ - (r * q₀ + s * s₀) * r₀ = r * (p₀ * s₀ - q₀ * r₀) := by ring
              rw [this, hdet0, mul_one]
            rw [h3, h4] at this; linarith
        · right
          refine ⟨hff0, ?_, ?_⟩
          · have : p = (p * p₀ + q * r₀) * s₀ - (p * q₀ + q * s₀) * r₀ := by
              have : (p * p₀ + q * r₀) * s₀ - (p * q₀ + q * s₀) * r₀ = p * (p₀ * s₀ - q₀ * r₀) := by ring
              rw [this, hdet0, mul_one]
            rw [h1, h2] at this; linarith
          · have : r = (r * p₀ + s * r₀) * s₀ - (r * q₀ + s * s₀) * r₀ := by
              have : (r * p₀ + s * r₀) * s₀ - (r * q₀ + s * s₀) * r₀ = r * (p₀ * s₀ - q₀ * r₀) := by ring
              rw [this, hdet0, mul_one]
            rw [h3, h4] at this; linarith
      · rintro (⟨hff, hp, hr⟩ | ⟨hff, hp, hr⟩)
        · rw [hff, hp, hr]
          refine ⟨hu1_mem, ?_⟩
          simp only [Φ, dif_pos hu1_mem]
          obtain ⟨hmem', q', s', hdet', hB'⟩ := (hmap_ex (f₀, (s₀, -r₀)) hu1_mem).choose_spec
          have hlt' : (hmap_ex (f₀, (s₀, -r₀)) hu1_mem).choose < 2 * n :=
            Finset.mem_range.mp (Finset.mem_filter.mp hmem').1
          exact hB_unique f₀ s₀ (-r₀) q' s' (-q₀) p₀ _ B hval1 hdet' hdet_inv hB'
            (by rw [hact_f0]) hlt' hB_lt
        · rw [hff, hp, hr]
          refine ⟨hu2_mem, ?_⟩
          simp only [Φ, dif_pos hu2_mem]
          obtain ⟨hmem', q', s', hdet', hB'⟩ := (hmap_ex (f₀, (-s₀, r₀)) hu2_mem).choose_spec
          have hlt' : (hmap_ex (f₀, (-s₀, r₀)) hu2_mem).choose < 2 * n :=
            Finset.mem_range.mp (Finset.mem_filter.mp hmem').1
          have hact_neg : actForm (-s₀) q₀ r₀ (-p₀) f₀ = ((n : ℤ), (B : ℤ), C) := by
            rw [← hact_f0]; simp only [actForm]; ext <;> ring
          exact hB_unique f₀ (-s₀) r₀ q' s' q₀ (-p₀) _ B
            (by simp only [evalForm] at hval1 ⊢; linarith) hdet' (by linarith) hB'
            (by rw [hact_neg]) hlt' hB_lt
    rw [hset_eq, Finset.card_pair hu_ne]
  rw [← hcardP, Finset.card_eq_sum_card_fiberwise hΦ_mem, Finset.sum_congr rfl hfiber_card]
  simp [rho, mul_comm]

/-- Sum of `rho d (n / g^2)` over `g` with `g^2 ∣ n`. -/
def sqConvRho (d n : ℕ) : ℕ :=
  ∑ g ∈ n.divisors.filter (fun g => g * g ∣ n), rho d (n / (g * g))

lemma sum_allReps_eq_two_mul_sqConvRho {d : ℕ} (hd3 : 3 < d) (hsq : Squarefree d) (hd4 : d % 4 = 3)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ f ∈ ReducedFormSet d, (allReps f n).card = 2 * sqConvRho d n := by
  have hsingle : ∀ f ∈ ReducedFormSet d,
      (allReps f n).card =
        ∑ g ∈ n.divisors.filter (fun g => g * g ∣ n), (primReps f (n / (g * g))).card := by
    intro f hf
    have hf_red : IsReduced d f := (mem_ReducedFormSet_iff (by omega) f).mp hf
    let G : Finset ℕ := n.divisors.filter (fun g => g * g ∣ n)
    have hmap : ∀ xy ∈ allReps f n, Nat.gcd xy.1.natAbs xy.2.natAbs ∈ G := by
      intro ⟨x, y⟩ hxy
      have hval := (mem_allReps_iff hf_red (x, y)).mp hxy
      set g := Nat.gcd x.natAbs y.natAbs
      have hg_pos : 0 < g := by
        by_contra h0
        have hg0 : g = 0 := by omega
        have hx0 : x = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg0).1
        have hy0 : y = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg0).2
        rw [hx0, hy0] at hval; simp [evalForm] at hval; omega
      have hgx : (g : ℤ) ∣ x := Int.natAbs_dvd_natAbs.mp (by simpa using Nat.gcd_dvd_left x.natAbs y.natAbs)
      have hgy : (g : ℤ) ∣ y := Int.natAbs_dvd_natAbs.mp (by simpa using Nat.gcd_dvd_right x.natAbs y.natAbs)
      obtain ⟨x', hx'⟩ := hgx
      obtain ⟨y', hy'⟩ := hgy
      have hdiv : (g : ℤ) ^ 2 * evalForm f x' y' = (n : ℤ) := by
        rw [← hval, hx', hy']; simp only [evalForm]; ring
      have hnn : 0 ≤ evalForm f x' y' := by
        by_contra hlt
        push Not at hlt
        nlinarith [sq_pos_of_pos (show (0 : ℤ) < (g : ℤ) by omega)]
      have hgg_dvd : g * g ∣ n := by
        refine ⟨(evalForm f x' y').toNat, ?_⟩
        zify
        rw [Int.toNat_of_nonneg hnn]
        linarith
      simp only [G, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨dvd_trans (dvd_mul_right g g) hgg_dvd, by omega⟩, hgg_dvd⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    apply Finset.sum_congr rfl
    intro g hg
    simp only [G, Finset.mem_filter, Nat.mem_divisors] at hg
    rcases hg with ⟨⟨hgdvd, _⟩, hgg⟩
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgdvd (by omega)
    refine Finset.card_bij (fun xy _ => (xy.1 / (g : ℤ), xy.2 / (g : ℤ))) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter] at hxy
      rcases hxy with ⟨hxy_rep, hgcd_eq⟩
      have hval := (mem_allReps_iff hf_red (x, y)).mp hxy_rep
      have hgx : (g : ℤ) ∣ x :=
        Int.natAbs_dvd_natAbs.mp (by simpa [← hgcd_eq] using Nat.gcd_dvd_left x.natAbs y.natAbs)
      have hgy : (g : ℤ) ∣ y :=
        Int.natAbs_dvd_natAbs.mp (by simpa [← hgcd_eq] using Nat.gcd_dvd_right x.natAbs y.natAbs)
      obtain ⟨x', hx'⟩ := hgx
      obtain ⟨y', hy'⟩ := hgy
      have hqx : x / (g : ℤ) = x' := by rw [hx', Int.mul_ediv_cancel_left _ (by omega)]
      have hqy : y / (g : ℤ) = y' := by rw [hy', Int.mul_ediv_cancel_left _ (by omega)]
      rw [hqx, hqy, mem_primReps_iff hf_red]
      refine ⟨?_, ?_⟩
      · have h1 : (g : ℤ) ^ 2 * evalForm f x' y' = (n : ℤ) := by
          rw [← hval, hx', hy']; simp only [evalForm]; ring
        have h2 : (g : ℤ) ^ 2 * ((n / (g * g) : ℕ) : ℤ) = (n : ℤ) := by
          rw [sq, ← Nat.cast_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hgg]
        have hg2_ne : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
        exact mul_left_cancel₀ hg2_ne (h1.trans h2.symm)
      · have hnatx : x.natAbs = g * x'.natAbs := by
          rw [hx', Int.natAbs_mul, Int.natAbs_natCast]
        have hnaty : y.natAbs = g * y'.natAbs := by
          rw [hy', Int.natAbs_mul, Int.natAbs_natCast]
        rw [hnatx, hnaty, Nat.gcd_mul_left] at hgcd_eq
        exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hgcd_eq)
    · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
      simp only [Finset.mem_filter] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      have hgx1 : (g : ℤ) ∣ x₁ :=
        Int.natAbs_dvd_natAbs.mp (by simpa [← h₁.2] using Nat.gcd_dvd_left x₁.natAbs y₁.natAbs)
      have hgy1 : (g : ℤ) ∣ y₁ :=
        Int.natAbs_dvd_natAbs.mp (by simpa [← h₁.2] using Nat.gcd_dvd_right x₁.natAbs y₁.natAbs)
      have hgx2 : (g : ℤ) ∣ x₂ :=
        Int.natAbs_dvd_natAbs.mp (by simpa [← h₂.2] using Nat.gcd_dvd_left x₂.natAbs y₂.natAbs)
      have hgy2 : (g : ℤ) ∣ y₂ :=
        Int.natAbs_dvd_natAbs.mp (by simpa [← h₂.2] using Nat.gcd_dvd_right x₂.natAbs y₂.natAbs)
      ext
      · rw [← Int.mul_ediv_cancel' hgx1, ← Int.mul_ediv_cancel' hgx2, heq.1]
      · rw [← Int.mul_ediv_cancel' hgy1, ← Int.mul_ediv_cancel' hgy2, heq.2]
    · rintro ⟨x', y'⟩ hxy'
      obtain ⟨hval', hgcd'⟩ := (mem_primReps_iff hf_red (x', y')).mp hxy'
      refine ⟨((g : ℤ) * x', (g : ℤ) * y'), ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_allReps_iff hf_red]
        refine ⟨?_, ?_⟩
        · have h1 : evalForm f ((g : ℤ) * x') ((g : ℤ) * y') = (g : ℤ) ^ 2 * evalForm f x' y' := by
            simp only [evalForm]; ring
          rw [h1, hval']
          rw [sq, ← Nat.cast_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hgg]
        · simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left, hgcd', mul_one]
      · simp only [Prod.mk.injEq]
        exact ⟨Int.mul_ediv_cancel_left _ (by omega), Int.mul_ediv_cancel_left _ (by omega)⟩
  rw [Finset.sum_congr rfl hsingle, Finset.sum_comm]
  simp only [sqConvRho, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g hg
  simp only [Finset.mem_filter, Nat.mem_divisors] at hg
  have hq_pos : 1 ≤ n / (g * g) := Nat.div_pos (Nat.le_of_dvd (by omega) hg.2)
    (Nat.mul_pos (Nat.pos_of_dvd_of_pos hg.1.1 (by omega)) (Nat.pos_of_dvd_of_pos hg.1.1 (by omega)))
  exact sum_primReps_eq_two_mul_rho hd3 hsq hd4 hq_pos


end BrauerSiegel1947
