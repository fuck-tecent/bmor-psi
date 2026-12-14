import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIISmoothSingle

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators

section SmoothMajorTail

/-- Helper: elementary polynomial-vs-exponential bound `((n + 2 : ℕ) : ℝ) ^ 2 ≤ 10000 * ((2 : ℝ) ^ n) ^ (1 / 20)`. -/
private lemma sq_add_two_le_two_rpow (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) ^ 2 ≤ 10000 * ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 20) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2) ≤ 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
        rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2)]
    have := Real.log_le_log (Real.exp_pos (1 / 2)) h1
    rwa [Real.log_exp] at this
  have hexp : ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 20) = Real.exp ((Real.log 2 / 20) * (n : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rw [hexp]
  have hge : 1 + (Real.log 2 / 40) * (n : ℝ) ≤ Real.exp ((Real.log 2 / 40) * (n : ℝ)) := by
    linarith [Real.add_one_le_exp ((Real.log 2 / 40) * (n : ℝ))]
  have hsq : (1 + (Real.log 2 / 40) * (n : ℝ)) ^ 2 ≤ Real.exp ((Real.log 2 / 20) * (n : ℝ)) := by
    calc (1 + (Real.log 2 / 40) * (n : ℝ)) ^ 2
        ≤ (Real.exp ((Real.log 2 / 40) * (n : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
      _ = Real.exp ((Real.log 2 / 20) * (n : ℝ)) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hlin : ((n + 2 : ℕ) : ℝ) ≤ 100 * (1 + (Real.log 2 / 40) * (n : ℝ)) := by
    push_cast; nlinarith only [hlog2, Nat.cast_nonneg (α := ℝ) n]
  calc ((n + 2 : ℕ) : ℝ) ^ 2 ≤ (100 * (1 + (Real.log 2 / 40) * (n : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hlin 2
    _ = 10000 * (1 + (Real.log 2 / 40) * (n : ℝ)) ^ 2 := by ring
    _ ≤ 10000 * Real.exp ((Real.log 2 / 20) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)

/-- Helper: finite geometric series bound `∑ i ∈ range M, r^i ≤ 1 / (1 - r)` for `0 ≤ r < 1`. -/
private lemma sum_geom_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ i ∈ Finset.range M, r ^ i ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne]
  have h1 : r ^ M - 1 = -(1 - r ^ M) := by ring
  have h2 : r - 1 = -(1 - r) := by ring
  rw [h1, h2, neg_div_neg_eq]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  linarith [pow_nonneg hr0 M]

/-- Helper: dyadic shell `(u, v, j)` of smooth major-arc frequencies `q = 2^u * 5^v`, `|h| ∈ [H_lo, H_hi]`. -/
private noncomputable def smoothArcShell (k Q_maj Q₀ : ℕ) (t : ℕ × ℕ × ℕ) : Finset ℕ :=
  let q := 2 ^ t.1 * 5 ^ t.2.1
  let H_lo := if t.2.2 = 0 then 0 else 2 ^ (t.2.2 - 1)
  let H_hi := if t.2.2 = 0 then 0 else 2 ^ t.2.2
  @Finset.filter ℕ (fun a =>
    q ≤ Q_maj ∧ Q₀ < q * max 1 H_hi ∧
    ∃ b ∈ Finset.range q, ∃ h ∈ Finset.Icc (-(H_hi : ℤ)) (H_hi : ℤ),
      Nat.Coprime b q ∧ H_lo ≤ h.natAbs ∧
      ∃ z : ℤ, (a : ℝ) / ((10 ^ k : ℕ) : ℝ) = (b : ℝ) / (q : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ) + (z : ℝ))
    (fun _ => Classical.propDecidable _)
    (majorArcFreqsSmooth10 k Q_maj \ majorArcFreqsSmooth10 k Q₀)

private lemma mem_smoothArcShell {k Q_maj Q₀ : ℕ} {t : ℕ × ℕ × ℕ} {a : ℕ} :
    a ∈ smoothArcShell k Q_maj Q₀ t ↔
      a ∈ majorArcFreqsSmooth10 k Q_maj \ majorArcFreqsSmooth10 k Q₀ ∧
      2 ^ t.1 * 5 ^ t.2.1 ≤ Q_maj ∧
      Q₀ < (2 ^ t.1 * 5 ^ t.2.1) * max 1 (if t.2.2 = 0 then 0 else 2 ^ t.2.2) ∧
      ∃ b ∈ Finset.range (2 ^ t.1 * 5 ^ t.2.1),
        ∃ h ∈ Finset.Icc (-((if t.2.2 = 0 then 0 else 2 ^ t.2.2 : ℕ) : ℤ))
            ((if t.2.2 = 0 then 0 else 2 ^ t.2.2 : ℕ) : ℤ),
          Nat.Coprime b (2 ^ t.1 * 5 ^ t.2.1) ∧
          (if t.2.2 = 0 then 0 else 2 ^ (t.2.2 - 1)) ≤ h.natAbs ∧
          ∃ z : ℤ, (a : ℝ) / ((10 ^ k : ℕ) : ℝ) =
            (b : ℝ) / ((2 ^ t.1 * 5 ^ t.2.1 : ℕ) : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ) + (z : ℝ) := by
  unfold smoothArcShell
  exact @Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _

/-- Covering of `majorArcFreqsSmooth10 k Q_maj \ majorArcFreqsSmooth10 k Q₀` by dyadic shells. -/
private lemma smooth_major_shell_cover {k Q_maj Q₀ : ℕ}
    (hQ_le_2k : Q_maj ≤ 2 ^ k) :
    majorArcFreqsSmooth10 k Q_maj \ majorArcFreqsSmooth10 k Q₀ ⊆
      (Finset.range (Nat.log 2 Q_maj + 3) ×ˢ
        (Finset.range (Nat.log 2 Q_maj + 3) ×ˢ Finset.range (Nat.log 2 Q_maj + 3))).biUnion
          (smoothArcShell k Q_maj Q₀) := by
  classical
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  set L_uv : ℕ := Nat.log 2 Q_maj + 3
  have hXpos : 0 < X := by dsimp [X]; positivity
  intro a ha
  rcases Finset.mem_sdiff.mp ha with ⟨ha_maj, ha_not0⟩
  rcases Finset.mem_filter.mp ha_maj with ⟨ha_nt, q₁, b₁, hq₁_1, hq₁_le, hsm₁, hdist₁⟩
  set g : ℕ := Nat.gcd b₁.natAbs q₁
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right _ (by omega)
  set q : ℕ := q₁ / g
  have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le hg_pos).mpr
    (by rw [one_mul]; exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _))
  have hq_le : q ≤ Q_maj := (Nat.div_le_self q₁ g).trans hq₁_le
  have hq_dvd_q₁ : q ∣ q₁ := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  have hsm : coprime10Part q = 1 := by
    have hdvd_q : coprime10Part q ∣ q :=
      ⟨smooth10Part q, by rw [mul_comm]; exact (smooth10Part_mul_coprime10Part hq_pos).symm⟩
    have hdvd : coprime10Part q ∣ coprime10Part q₁ := by
      have h1 : coprime10Part q ∣ q₁ := dvd_trans hdvd_q hq_dvd_q₁
      have hcop : Nat.Coprime (coprime10Part q) (smooth10Part q₁) := by
        have h10 := coprime10Part_coprime_ten hq_pos
        have h2 : Nat.Coprime (coprime10Part q) 2 := h10.coprime_dvd_right (by norm_num)
        have h5 : Nat.Coprime (coprime10Part q) 5 := h10.coprime_dvd_right (by norm_num)
        unfold smooth10Part; exact (h2.pow_right _).mul_right (h5.pow_right _)
      have heq := smooth10Part_mul_coprime10Part hq₁_1
      rw [← heq] at h1
      exact hcop.dvd_of_dvd_mul_left h1
    rw [hsm₁] at hdvd; exact Nat.dvd_one.mp hdvd
  have hq_dvd_10k : q ∣ 10 ^ k := smooth10_dvd_pow10 hq_pos hsm (hq_le.trans hQ_le_2k)
  set b_int : ℤ := b₁ / (g : ℤ)
  have hbq_eq : (b_int : ℝ) / (q : ℝ) = (b₁ : ℝ) / (q₁ : ℝ) := by
    have hg_dvd_b : (g : ℤ) ∣ b₁ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hg_dvd_q : g ∣ q₁ := Nat.gcd_dvd_right _ _
    have hb_eq : (b₁ : ℝ) = (g : ℝ) * (b_int : ℝ) := by
      have : (g : ℤ) * b_int = b₁ := Int.mul_ediv_cancel' hg_dvd_b
      exact_mod_cast this.symm
    have hq_eq : (q₁ : ℝ) = (g : ℝ) * (q : ℝ) := by
      have : g * q = q₁ := Nat.mul_div_cancel' hg_dvd_q
      exact_mod_cast this.symm
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
    rw [hb_eq, hq_eq]; field_simp [hgR]
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (show 0 < q by omega)
  have hqZ_ne : (q : ℤ) ≠ 0 := hqZ_pos.ne'
  set b : ℕ := Int.toNat ((b_int % (q : ℤ) + (q : ℤ)) % (q : ℤ))
  have hb_nonneg : 0 ≤ (b_int % (q : ℤ) + (q : ℤ)) % (q : ℤ) := Int.emod_nonneg _ hqZ_ne
  have hb_lt : b < q := by
    have h1 := Int.emod_lt_of_pos (b_int % (q : ℤ) + (q : ℤ)) hqZ_pos
    have : (b : ℤ) < (q : ℤ) := by dsimp [b]; rw [Int.toNat_of_nonneg hb_nonneg]; exact h1
    exact_mod_cast this
  have hmod_b : (b : ℤ) ≡ b_int [ZMOD (q : ℤ)] := by
    dsimp [b]; rw [Int.toNat_of_nonneg hb_nonneg]
    change ((b_int % (q : ℤ) + (q : ℤ)) % (q : ℤ)) % (q : ℤ) = b_int % (q : ℤ)
    rw [Int.emod_emod, Int.add_emod_right, Int.emod_emod]
  have hcop_bq : Nat.Coprime b q := by
    have hcop_bi : Nat.Coprime b_int.natAbs q := by
      have hg_dvd_b : g ∣ b₁.natAbs := Nat.gcd_dvd_left _ _
      have hnatAbs : b_int.natAbs = b₁.natAbs / g := by
        have : (g : ℤ) * b_int = b₁ := Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hg_dvd_b)
        have h2 := congrArg Int.natAbs this
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h2
        exact (Nat.div_eq_of_eq_mul_right (by omega) h2.symm).symm
      rw [hnatAbs]
      exact Nat.coprime_div_gcd_div_gcd hg_pos
    have hgcd_eq : Int.gcd (b : ℤ) (q : ℤ) = Int.gcd b_int (q : ℤ) := by
      rcases Int.ModEq.dvd hmod_b.symm with ⟨t, ht⟩
      have hb_eq : (b : ℤ) = b_int + t * (q : ℤ) := by linarith
      rw [hb_eq, Int.gcd_comm, Int.gcd_add_mul_right_right, Int.gcd_comm]
    simpa [Nat.Coprime, Int.gcd] using hgcd_eq.trans hcop_bi
  set h : ℤ := (a : ℤ) - b_int * ((10 ^ k / q : ℕ) : ℤ)
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have h_eq : (a : ℝ) / X - (b_int : ℝ) / (q : ℝ) = (h : ℝ) / X := by
    have hmul : (q : ℝ) * ((10 ^ k / q : ℕ) : ℝ) = X := by
      have := Nat.mul_div_cancel' hq_dvd_10k; dsimp [X]; exact_mod_cast this
    have hdiv_eq : (b_int : ℝ) / (q : ℝ) = (b_int : ℝ) * ((10 ^ k / q : ℕ) : ℝ) / X := by
      have h0 : ((10 ^ k / q : ℕ) : ℝ) ≠ 0 := by
        have hpos : 0 < 10 ^ k / q := Nat.div_pos (Nat.le_of_dvd (by positivity) hq_dvd_10k) hq_pos
        exact_mod_cast hpos.ne'
      rw [← hmul, mul_div_mul_right _ _ h0]
    rw [hdiv_eq, ← sub_div]
    dsimp [h]; push_cast; rfl
  have hh_le_Q : h.natAbs ≤ Q_maj := by
    have habs : |(h : ℝ)| / X ≤ (Q_maj : ℝ) / ((q : ℝ) * X) := by
      rw [← abs_of_pos hXpos, ← abs_div, ← h_eq, hbq_eq, abs_of_pos hXpos]
      have hdist₁' : |(a : ℝ) / X - (b₁ : ℝ) / (q₁ : ℝ)| ≤ (Q_maj : ℝ) / ((q₁ : ℝ) * X) := hdist₁
      refine hdist₁'.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_)
      have hq_le1 : (q : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast Nat.div_le_self q₁ g
      exact mul_le_mul_of_nonneg_right hq_le1 hXpos.le
    have h1 : |(h : ℝ)| ≤ (Q_maj : ℝ) / (q : ℝ) := by
      have habs' : |(h : ℝ)| / X ≤ ((Q_maj : ℝ) / (q : ℝ)) / X := by
        simpa [div_div] using habs
      exact (div_le_div_iff_of_pos_right hXpos).mp habs'
    have h2 : (h.natAbs : ℝ) ≤ (Q_maj : ℝ) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
      have : (Q_maj : ℝ) / (q : ℝ) ≤ (Q_maj : ℝ) := div_le_self (Nat.cast_nonneg _) hq1
      have hcast : |(h : ℝ)| = (h.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      linarith
    exact_mod_cast h2
  have hgt_Q₀ : Q₀ < q * max 1 h.natAbs := by
    by_contra hle; push Not at hle
    apply ha_not0
    refine Finset.mem_filter.mpr ⟨ha_nt, q, b_int, hq_pos, ?_, hsm, ?_⟩
    · have : q ≤ q * max 1 h.natAbs := Nat.le_mul_of_pos_right q (le_max_left 1 _)
      omega
    · change |(a : ℝ) / X - (b_int : ℝ) / (q : ℝ)| ≤ (Q₀ : ℝ) / ((q : ℝ) * X)
      rw [h_eq, abs_div, abs_of_pos hXpos, div_le_iff₀ hXpos, div_mul_eq_mul_div,
        le_div_iff₀ (by positivity : 0 < (q : ℝ) * X)]
      have hmul : (q : ℝ) * |(h : ℝ)| ≤ (Q₀ : ℝ) := by
        have hnat : q * h.natAbs ≤ Q₀ := (Nat.mul_le_mul_left q (le_max_right 1 _)).trans hle
        have hR : ((q * h.natAbs : ℕ) : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hnat
        push_cast at hR; rw [← Int.cast_abs, Int.abs_eq_natAbs]; simpa using hR
      have : |(h : ℝ)| * ((q : ℝ) * X) = ((q : ℝ) * |(h : ℝ)|) * X := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hmul hXpos.le
  set u : ℕ := q.factorization 2
  set v : ℕ := q.factorization 5
  have hq_uv : q = 2 ^ u * 5 ^ v := by
    have := smooth10Part_mul_coprime10Part hq_pos
    rw [hsm, mul_one] at this
    simpa [smooth10Part, u, v] using this.symm
  have hu_lt : u < L_uv := by
    have h1 : 2 ^ u ≤ Q_maj := (Nat.le_mul_of_pos_right _ (by positivity)).trans (hq_uv ▸ hq_le)
    have h2 : u ≤ Nat.log 2 Q_maj := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h1
    dsimp [L_uv]; omega
  have hv_lt : v < L_uv := by
    have h1 : 2 ^ v ≤ Q_maj := (Nat.pow_le_pow_left (by norm_num) v).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans (hq_uv ▸ hq_le))
    have h2 : v ≤ Nat.log 2 Q_maj := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h1
    dsimp [L_uv]; omega
  set j : ℕ := if h.natAbs = 0 then 0 else Nat.log 2 h.natAbs + 1
  have hj_lt : j < L_uv := by
    dsimp [j]; split_ifs with h0
    · dsimp [L_uv]; omega
    · have : Nat.log 2 h.natAbs ≤ Nat.log 2 Q_maj := Nat.log_mono_right hh_le_Q
      dsimp [L_uv]; omega
  refine Finset.mem_biUnion.mpr ⟨(u, v, j),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hu_lt,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hv_lt, Finset.mem_range.mpr hj_lt⟩⟩, ?_⟩
  rw [mem_smoothArcShell]
  refine ⟨ha, hq_uv ▸ hq_le, ?_, b, Finset.mem_range.mpr (hq_uv ▸ hb_lt), h, ?_, ?_, ?_, ?_⟩
  · rw [← hq_uv]
    by_cases h0 : h.natAbs = 0
    · have hj0 : j = 0 := by simp [j, h0]
      simpa [hj0, h0] using hgt_Q₀
    · have hjpos : j = Nat.log 2 h.natAbs + 1 := by simp [j, h0]
      have hjne : j ≠ 0 := by omega
      simp only [hjne, ↓reduceIte]
      have hle_2j : h.natAbs ≤ 2 ^ j := by rw [hjpos]; exact (Nat.lt_pow_succ_log_self (by norm_num) h.natAbs).le
      exact lt_of_lt_of_le hgt_Q₀ (Nat.mul_le_mul_left q (max_le_max le_rfl hle_2j))
  · by_cases h0 : h.natAbs = 0
    · have hj0 : j = 0 := by simp [j, h0]
      have hz : h = 0 := Int.natAbs_eq_zero.mp h0
      simp [hj0, hz]
    · have hjpos : j = Nat.log 2 h.natAbs + 1 := by simp [j, h0]
      have hjne : j ≠ 0 := by omega
      simp only [hjne, ↓reduceIte, Finset.mem_Icc]
      have hle_2j : h.natAbs ≤ 2 ^ j := by rw [hjpos]; exact (Nat.lt_pow_succ_log_self (by norm_num) h.natAbs).le
      have habs_le : |h| ≤ ((2 ^ j : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hle_2j
      exact abs_le.mp habs_le
  · exact hq_uv ▸ hcop_bq
  · by_cases h0 : h.natAbs = 0
    · have hj0 : j = 0 := by simp [j, h0]
      simp [hj0]
    · have hjpos : j = Nat.log 2 h.natAbs + 1 := by simp [j, h0]
      have hjne : j ≠ 0 := by omega
      simp only [hjne, ↓reduceIte]
      rw [hjpos, Nat.add_sub_cancel]
      exact Nat.pow_log_le_self 2 h0
  · rcases Int.ModEq.dvd hmod_b with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [← hq_uv]
    have hzR : (b_int : ℝ) = (b : ℝ) + (q : ℝ) * (z : ℝ) := by
      have := congrArg (fun x : ℤ => (x : ℝ)) hz; push_cast at this; linarith
    have hax : (a : ℝ) / X = (b_int : ℝ) / (q : ℝ) + (h : ℝ) / X := by linarith
    calc (a : ℝ) / X = ((b : ℝ) + (q : ℝ) * (z : ℝ)) / (q : ℝ) + (h : ℝ) / X := by rw [hax, hzR]
      _ = (b : ℝ) / (q : ℝ) + (h : ℝ) / X + (z : ℝ) := by
          rw [add_div, mul_div_cancel_left₀ _ hq_posR.ne']; ring

/-- Shell bound for a single dyadic triple `t = (u, v, j)` of smooth major-arc frequencies. -/
private lemma smooth_major_shell_bound {a₀ k Q_maj Q₀ z₁ N₀ : ℕ}
    (ha₀ : a₀ < 10) (hk30 : 30 ≤ k) (hQ₀_ge1 : 1 ≤ Q₀) (hQ_pos : 1 ≤ Q_maj)
    (hQ_le8 : ((8 * Q_maj : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 100))
    (hQ_lt_pow2 : 32 * Q_maj < 10 ^ (k / 4))
    (hQ_le_2half : Q_maj ≤ 2 ^ (k / 2))
    (hk_big_bd : 100000 * (k : ℝ) ^ 4 ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 10000))
    (hz₁ : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z₁ : ℝ))
    (hN₀_lo : ((10 ^ k : ℕ) : ℝ) ^ ((35 : ℝ) / 100) ≤ (N₀ : ℝ))
    (hN₀_hi : (N₀ : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((45 : ℝ) / 100))
    (I_M I_N : Finset ℕ) (U : ℕ → ℕ) (α β : ℕ → ℂ)
    (hI_M : ∀ m ∈ I_M, m ∈ Finset.Icc 1 (10 ^ k / N₀) ∧ ∀ p : ℕ, p.Prime → p ∣ m → z₁ ≤ p)
    (hI_N : ∀ n ∈ I_N, n ∈ Finset.Ico N₀ (2 * N₀) ∧ ∀ p : ℕ, p.Prime → p ∣ n → z₁ ≤ p)
    (hU : ∀ n ∈ I_N, U n ≤ 10 ^ k / N₀)
    (hα : ∀ m ∈ I_M, ‖α m‖ ≤ 1)
    (hβ : ∀ n ∈ I_N, ‖β n‖ ≤ 1)
    (t : ℕ × ℕ × ℕ) (ht_mem : t ∈ Finset.range (Nat.log 2 Q_maj + 3) ×ˢ
      (Finset.range (Nat.log 2 Q_maj + 3) ×ˢ Finset.range (Nat.log 2 Q_maj + 3))) :
    ∑ a ∈ smoothArcShell k Q_maj Q₀ t,
        F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
          ‖∑ m ∈ I_M, ∑ n ∈ I_N,
              if m ≤ U n then
                α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))
              else 0‖ ≤
      (10 : ℝ) ^ 29 * (Q₀ : ℝ) ^ (-(1 : ℝ) / 22) *
        (((2 : ℝ) ^ (-(1 : ℝ) / 22)) ^ t.1 * ((2 : ℝ) ^ (-(1 : ℝ) / 22)) ^ t.2.1 *
          ((2 : ℝ) ^ (-(1 : ℝ) / 22)) ^ t.2.2) *
        (((10 ^ k : ℕ) : ℝ) / (k : ℝ) ^ 2) := by
  classical
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  have hXpos : 0 < X := by dsimp [X]; positivity
  set r2 : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 22)
  set u := t.1; set v := t.2.1; set j := t.2.2
  set q := 2 ^ u * 5 ^ v
  set H_lo := if j = 0 then 0 else 2 ^ (j - 1)
  set H_hi := if j = 0 then 0 else 2 ^ j
  let S_exp : ℕ → ℂ := fun a =>
    ∑ m ∈ I_M, ∑ n ∈ I_N,
      if m ≤ U n then α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / X)) else 0
  by_cases hemp : (smoothArcShell k Q_maj Q₀ t).Nonempty
  · rcases hemp with ⟨a₀', ha₀'⟩
    have ha₀'_spec := mem_smoothArcShell.mp ha₀'
    have hq_le : q ≤ Q_maj := ha₀'_spec.2.1
    have hgt_Q₀ : Q₀ < q * max 1 H_hi := ha₀'_spec.2.2.1
    have hq_pos : 1 ≤ q := Nat.mul_pos (by positivity) (by positivity)
    have hsm_q : coprime10Part q = 1 := by
      have h1 : smooth10Part q = q := by
        dsimp [q, smooth10Part]
        rw [Nat.factorization_mul (pow_ne_zero u (by norm_num)) (pow_ne_zero v (by norm_num))]
        simp only [Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
          Nat.Prime.factorization_pow Nat.prime_five, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by norm_num : (5 : ℕ) ≠ 2),
          Finsupp.single_eq_of_ne (by norm_num : (2 : ℕ) ≠ 5), add_zero, zero_add]
      have := smooth10Part_mul_coprime10Part hq_pos
      rw [h1] at this
      exact Nat.eq_of_mul_eq_mul_left (by omega) (this.trans (mul_one q).symm)
    set H_eff : ℕ := max 1 H_hi
    have hHeff_pos : 1 ≤ H_eff := le_max_left 1 _
    have hHeff_2j : H_eff = 2 ^ j := by
      dsimp [H_eff, H_hi]; split_ifs with hj0
      · simp [hj0]
      · exact max_eq_right (Nat.one_le_pow j 2 (by norm_num))
    have hHeff_le : H_eff ≤ 8 * Q_maj := by
      rw [hHeff_2j]
      have hj_lt : j < Nat.log 2 Q_maj + 3 :=
        Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp ht_mem).2).2
      have h1 : 2 ^ j ≤ 2 ^ (Nat.log 2 Q_maj + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ Nat.log 2 Q_maj ≤ Q_maj := Nat.pow_log_le_self 2 (by omega)
      have h3 : 2 ^ (Nat.log 2 Q_maj + 2) = 4 * 2 ^ Nat.log 2 Q_maj := by rw [pow_add]; ring
      omega
    -- Single-frequency bound on every a ∈ smoothArcShell
    have hS_pt : ∀ a ∈ smoothArcShell k Q_maj Q₀ t,
        ‖S_exp a‖ ≤ (10 : ℝ) ^ 11 * Real.sqrt ((Nat.log 2 (2 * H_eff) + 3 : ℕ) : ℝ) *
          X / ((k : ℝ) ^ 2 * Real.sqrt ((q * max 1 H_lo : ℕ) : ℝ)) := by
      intro a ha
      rcases (mem_smoothArcShell.mp ha).2.2.2 with ⟨b, hb, h, hh, hcop_bq, hHlo_le, z, ha_eq⟩
      have hh_le_Heff : h.natAbs ≤ H_eff := by
        rcases Finset.mem_Icc.mp hh with ⟨hlo, hhi⟩
        have h1 : h.natAbs ≤ H_hi := by
          have : |h| ≤ (H_hi : ℤ) := abs_le.mpr ⟨hlo, hhi⟩
          rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
        exact h1.trans (le_max_right 1 _)
      have hS_eq : S_exp a =
          ∑ m ∈ I_M, ∑ n ∈ I_N,
            if m ≤ U n then
              α m * β n * e (-(((b : ℝ) / (q : ℝ) + (h : ℝ) / X) * ((m * n : ℕ) : ℝ)))
            else 0 := by
        dsimp [S_exp]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        split_ifs
        · congr 1
          have harg : -(((a * (m * n) : ℕ) : ℝ) / X) =
              -(((b : ℝ) / (q : ℝ) + (h : ℝ) / X) * ((m * n : ℕ) : ℝ)) + ((-(z * ((m * n : ℕ) : ℤ)) : ℤ) : ℝ) := by
            have h1 : ((a * (m * n) : ℕ) : ℝ) / X = ((a : ℝ) / X) * ((m * n : ℕ) : ℝ) := by push_cast; ring
            rw [h1]; dsimp only [q, X]; rw [ha_eq]; push_cast; ring
          rw [harg, e_add_int]
        · rfl
      rw [hS_eq]
      have hsf := smooth_major_single_freq_le (k := k) (z₁ := z₁) (N₀ := N₀) (q := q) (b := b)
        (Q_maj := 8 * Q_maj) (by omega) hq_pos (by omega) hsm_q hcop_bq (h := h)
        (hh_le_Heff.trans hHeff_le) hQ_le8
        hz₁ hN₀_lo hN₀_hi hk_big_bd I_M I_N U α β hI_M hI_N hU hα hβ
      refine hsf.trans ?_
      refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)) hXpos.le
        have h1 : max 1 h.natAbs ≤ H_eff := max_le hHeff_pos hh_le_Heff
        have h2 : Nat.log 2 (2 * max 1 h.natAbs) ≤ Nat.log 2 (2 * H_eff) := Nat.log_mono_right (by omega)
        exact_mod_cast (show Nat.log 2 (2 * max 1 h.natAbs) + 3 ≤ Nat.log 2 (2 * H_eff) + 3 by omega)
      · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
        have : max 1 H_lo ≤ max 1 h.natAbs := max_le_max le_rfl hHlo_le
        exact_mod_cast Nat.mul_le_mul_left q this
    -- Sum F10 over smoothArcShell via sum_F10_smoothArc_shell_le
    have hF_sum : ∑ a ∈ smoothArcShell k Q_maj Q₀ t, F10 a₀ k ((a : ℝ) / X) ≤
        60000 * ((Nat.log 2 q + 2 : ℕ) : ℝ) * ((Nat.log 2 H_eff + 2 : ℕ) : ℝ) *
          ((q * H_eff : ℕ) : ℝ) ^ ((27 : ℝ) / 77) := by
      let pick : ℕ → ℕ × ℤ := fun a =>
        if hmem : a ∈ smoothArcShell k Q_maj Q₀ t then
          let hex := (mem_smoothArcShell.mp hmem).2.2.2
          (Classical.choose hex, Classical.choose (Classical.choose_spec hex).2)
        else (0, 0)
      have hpick_mem : ∀ a ∈ smoothArcShell k Q_maj Q₀ t,
          pick a ∈ Finset.range q ×ˢ Finset.Icc (-(H_eff : ℤ)) (H_eff : ℤ) := by
        intro a ha
        dsimp only [pick]; simp only [ha, ↓reduceDIte]
        set hex := (mem_smoothArcShell.mp ha).2.2.2
        have hb := (Classical.choose_spec hex).1
        have hh := (Classical.choose_spec (Classical.choose_spec hex).2).1
        refine Finset.mem_product.mpr ⟨hb, ?_⟩
        rcases Finset.mem_Icc.mp hh with ⟨h1, h2⟩
        have hHle : (H_hi : ℤ) ≤ (H_eff : ℤ) := by exact_mod_cast le_max_right 1 H_hi
        exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
      have hpick_inj : Set.InjOn pick (smoothArcShell k Q_maj Q₀ t : Set ℕ) := by
        intro a₁ ha₁ a₂ ha₂ heq
        have ha₁' : a₁ ∈ smoothArcShell k Q_maj Q₀ t := ha₁
        have ha₂' : a₂ ∈ smoothArcShell k Q_maj Q₀ t := ha₂
        dsimp only [pick] at heq; simp only [ha₁', ha₂', ↓reduceDIte] at heq
        have hb12 : Classical.choose (mem_smoothArcShell.mp ha₁').2.2.2 =
            Classical.choose (mem_smoothArcShell.mp ha₂').2.2.2 := congrArg Prod.fst heq
        have hh12 : Classical.choose (Classical.choose_spec (mem_smoothArcShell.mp ha₁').2.2.2).2 =
            Classical.choose (Classical.choose_spec (mem_smoothArcShell.mp ha₂').2.2.2).2 := congrArg Prod.snd heq
        rcases (Classical.choose_spec (Classical.choose_spec (mem_smoothArcShell.mp ha₁').2.2.2).2).2.2.2 with ⟨z₁', hz₁'⟩
        rcases (Classical.choose_spec (Classical.choose_spec (mem_smoothArcShell.mp ha₂').2.2.2).2).2.2.2 with ⟨z₂', hz₂'⟩
        have hb12R : ((Classical.choose (mem_smoothArcShell.mp ha₁').2.2.2 : ℕ) : ℝ) / ((2 ^ t.1 * 5 ^ t.2.1 : ℕ) : ℝ) =
            ((Classical.choose (mem_smoothArcShell.mp ha₂').2.2.2 : ℕ) : ℝ) / ((2 ^ t.1 * 5 ^ t.2.1 : ℕ) : ℝ) :=
          congrArg (fun x : ℕ => (x : ℝ) / ((2 ^ t.1 * 5 ^ t.2.1 : ℕ) : ℝ)) hb12
        have hh12R : ((Classical.choose (Classical.choose_spec (mem_smoothArcShell.mp ha₁').2.2.2).2 : ℤ) : ℝ) / ((10 ^ k : ℕ) : ℝ) =
            ((Classical.choose (Classical.choose_spec (mem_smoothArcShell.mp ha₂').2.2.2).2 : ℤ) : ℝ) / ((10 ^ k : ℕ) : ℝ) :=
          congrArg (fun x : ℤ => (x : ℝ) / ((10 ^ k : ℕ) : ℝ)) hh12
        have hsub : ((a₁ : ℝ) - (a₂ : ℝ)) / X = ((z₁' - z₂' : ℤ) : ℝ) := by
          dsimp only [X]; rw [sub_div, hz₁', hz₂', Int.cast_sub]; linarith only [hb12R, hh12R]
        have ha₁_lt : a₁ < 10 ^ k :=
          (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_sdiff.mp (mem_smoothArcShell.mp ha₁).1).1).1).1).2
        have ha₂_lt : a₂ < 10 ^ k :=
          (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_sdiff.mp (mem_smoothArcShell.mp ha₂).1).1).1).1).2
        have hdiff_lt : |((a₁ : ℝ) - (a₂ : ℝ)) / X| < 1 := by
          rw [abs_div, abs_of_pos hXpos, div_lt_one hXpos, abs_lt]
          have h1R : (a₁ : ℝ) < X := by dsimp [X]; exact_mod_cast ha₁_lt
          have h2R : (a₂ : ℝ) < X := by dsimp [X]; exact_mod_cast ha₂_lt
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a₁, Nat.cast_nonneg (α := ℝ) a₂]
        rw [hsub] at hdiff_lt
        have hz_eq : z₁' - z₂' = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hdiff_lt)
        rw [hz_eq, Int.cast_zero, div_eq_zero_iff] at hsub
        rcases hsub with h0 | hX0
        · have : (a₁ : ℝ) = (a₂ : ℝ) := by linarith
          exact_mod_cast this
        · exact absurd hX0 hXpos.ne'
      have hF_eq : ∀ a ∈ smoothArcShell k Q_maj Q₀ t,
          F10 a₀ k ((a : ℝ) / X) = F10 a₀ k (((pick a).1 : ℝ) / (q : ℝ) + ((pick a).2 : ℝ) / X) := by
        intro a ha
        dsimp only [pick]; simp only [ha, ↓reduceDIte]
        rcases (Classical.choose_spec (Classical.choose_spec (mem_smoothArcShell.mp ha).2.2.2).2).2.2.2 with ⟨z', hz'⟩
        dsimp only [q, X]
        conv_lhs => rw [hz']
        exact F10_periodic a₀ k _ z'
      have hsum_le : ∑ a ∈ smoothArcShell k Q_maj Q₀ t, F10 a₀ k ((a : ℝ) / X) ≤
          ∑ b ∈ Finset.range q, ∑ h ∈ Finset.Icc (-(H_eff : ℤ)) (H_eff : ℤ),
            F10 a₀ k ((b : ℝ) / (q : ℝ) + (h : ℝ) / X) := by
        rw [Finset.sum_congr rfl hF_eq, ← Finset.sum_product']
        have himg : ∑ a ∈ smoothArcShell k Q_maj Q₀ t, F10 a₀ k (((pick a).1 : ℝ) / (q : ℝ) + ((pick a).2 : ℝ) / X) =
            ∑ p ∈ (smoothArcShell k Q_maj Q₀ t).image pick, F10 a₀ k ((p.1 : ℝ) / (q : ℝ) + (p.2 : ℝ) / X) :=
          (Finset.sum_image (f := fun p : ℕ × ℤ => F10 a₀ k ((p.1 : ℝ) / (q : ℝ) + (p.2 : ℝ) / X))
            (fun x hx y hy hxy => hpick_inj hx hy hxy)).symm
        rw [himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hpick_mem)
          fun _ _ _ => F10_nonneg a₀ k _
      refine hsum_le.trans (sum_F10_smoothArc_shell_le ha₀ hq_pos hsm_q hHeff_pos ?_ ?_)
      · have h1 : Nat.log 10 (4 * q) < k / 4 :=
          Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt (by omega) hQ_lt_pow2)
        have h2 : Nat.log 10 (4 * H_eff) < k / 4 :=
          Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt (by omega) hQ_lt_pow2)
        omega
      · have h2 : Nat.log 10 (4 * H_eff) < k / 4 :=
          Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt (by omega) hQ_lt_pow2)
        exact hq_le.trans (hQ_le_2half.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    -- Combine hF_sum and hS_pt and apply the geometric decay bound in (u, v, j)
    have hprod_bd :
        ∑ a ∈ smoothArcShell k Q_maj Q₀ t, F10 a₀ k ((a : ℝ) / X) * ‖S_exp a‖ ≤
          (60000 * ((Nat.log 2 q + 2 : ℕ) : ℝ) * ((Nat.log 2 H_eff + 2 : ℕ) : ℝ) *
            ((q * H_eff : ℕ) : ℝ) ^ ((27 : ℝ) / 77)) *
          ((10 : ℝ) ^ 11 * Real.sqrt ((Nat.log 2 (2 * H_eff) + 3 : ℕ) : ℝ) *
            X / ((k : ℝ) ^ 2 * Real.sqrt ((q * max 1 H_lo : ℕ) : ℝ))) := by
      calc ∑ a ∈ smoothArcShell k Q_maj Q₀ t, F10 a₀ k ((a : ℝ) / X) * ‖S_exp a‖
          ≤ ∑ a ∈ smoothArcShell k Q_maj Q₀ t, F10 a₀ k ((a : ℝ) / X) *
              ((10 : ℝ) ^ 11 * Real.sqrt ((Nat.log 2 (2 * H_eff) + 3 : ℕ) : ℝ) *
                X / ((k : ℝ) ^ 2 * Real.sqrt ((q * max 1 H_lo : ℕ) : ℝ))) :=
            Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hS_pt a ha) (F10_nonneg a₀ k _)
        _ = (∑ a ∈ smoothArcShell k Q_maj Q₀ t, F10 a₀ k ((a : ℝ) / X)) *
              ((10 : ℝ) ^ 11 * Real.sqrt ((Nat.log 2 (2 * H_eff) + 3 : ℕ) : ℝ) *
                X / ((k : ℝ) ^ 2 * Real.sqrt ((q * max 1 H_lo : ℕ) : ℝ))) := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hF_sum (by positivity)
    refine hprod_bd.trans ?_
    have hHlo_ge : H_eff ≤ 2 * max 1 H_lo := by
      rw [hHeff_2j]; dsimp [H_lo]; split_ifs with hj0
      · simp [hj0]
      · have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega]
          rw [pow_succ, mul_comm]
        have h1 : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow _ 2 (by norm_num)
        omega
    set M_R : ℝ := ((q * H_eff : ℕ) : ℝ)
    have hMR_pos : 0 < M_R := by dsimp [M_R]; positivity
    have hMR_ge1 : 1 ≤ M_R := by dsimp [M_R]; exact_mod_cast Nat.mul_pos hq_pos hHeff_pos
    have hMR_gt_Q₀ : (Q₀ : ℝ) ≤ M_R := by dsimp [M_R]; exact_mod_cast hgt_Q₀.le
    have hsqrt_lo : Real.sqrt M_R / Real.sqrt 2 ≤ Real.sqrt ((q * max 1 H_lo : ℕ) : ℝ) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_mul (Nat.cast_nonneg _)]
      apply Real.sqrt_le_sqrt
      have hnat : q * H_eff ≤ (q * max 1 H_lo) * 2 := by nlinarith only [hHlo_ge]
      dsimp [M_R]; exact_mod_cast hnat
    have hlogq_le : ((Nat.log 2 q + 2 : ℕ) : ℝ) ≤ 3 * (((u + 2 : ℕ) : ℝ) * ((v + 2 : ℕ) : ℝ)) := by
      have hnat : Nat.log 2 q ≤ u + 3 * v := by
        have h5 : 5 ^ v ≤ 8 ^ v := Nat.pow_le_pow_left (by norm_num) v
        have h8 : 8 ^ v = 2 ^ (3 * v) := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
        have hle : q ≤ 2 ^ (u + 3 * v) := by dsimp [q]; rw [pow_add, ← h8]; exact Nat.mul_le_mul_left _ h5
        have hlt : q < 2 ^ (u + 3 * v + 1) := lt_of_le_of_lt hle (by rw [pow_succ]; omega)
        have := Nat.log_lt_of_lt_pow (by omega) hlt; omega
      have hR : (Nat.log 2 q : ℝ) ≤ (u : ℝ) + 3 * (v : ℝ) := by exact_mod_cast hnat
      push_cast; nlinarith only [hR, Nat.cast_nonneg (α := ℝ) u, Nat.cast_nonneg (α := ℝ) v]
    have hlogH_le : ((Nat.log 2 H_eff + 2 : ℕ) : ℝ) * Real.sqrt ((Nat.log 2 (2 * H_eff) + 3 : ℕ) : ℝ) ≤
        2 * ((j + 2 : ℕ) : ℝ) ^ 2 := by
      have h1 : Nat.log 2 H_eff = j := by rw [hHeff_2j]; exact Nat.log_pow (by norm_num) j
      have h2 : Nat.log 2 (2 * H_eff) = j + 1 := by
        rw [hHeff_2j, show 2 * 2 ^ j = 2 ^ (j + 1) by rw [pow_succ, mul_comm]]
        exact Nat.log_pow (by norm_num) (j + 1)
      rw [h1, h2]
      have hsq : Real.sqrt ((j + 1 + 3 : ℕ) : ℝ) ≤ 2 * ((j + 2 : ℕ) : ℝ) := by
        rw [Real.sqrt_le_iff]
        constructor
        · positivity
        · push_cast; nlinarith only [Nat.cast_nonneg (α := ℝ) j]
      have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) (j + 2))
      linarith only [hmul]
    have h2_le_5 : (2 : ℝ) ^ v ≤ (5 : ℝ) ^ v := pow_le_pow_left₀ (by norm_num) (by norm_num) v
    have hMR_ge_2 : (2 : ℝ) ^ u * (2 : ℝ) ^ v * (2 : ℝ) ^ j ≤ M_R := by
      dsimp [M_R, q]; rw [hHeff_2j]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2_le_5 (by positivity)) (by positivity)
    have hpoly_le : ((Nat.log 2 q + 2 : ℕ) : ℝ) *
          (((Nat.log 2 H_eff + 2 : ℕ) : ℝ) * Real.sqrt ((Nat.log 2 (2 * H_eff) + 3 : ℕ) : ℝ)) ≤
        6 * (10 : ℝ) ^ 12 * M_R ^ ((1 : ℝ) / 20) := by
      have hu2 := sq_add_two_le_two_rpow u
      have hv2 := sq_add_two_le_two_rpow v
      have hj2 := sq_add_two_le_two_rpow j
      have hu1 : ((u + 2 : ℕ) : ℝ) ≤ ((u + 2 : ℕ) : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ ((u + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ u + 2 by omega)
        nlinarith only [h1]
      have hv1 : ((v + 2 : ℕ) : ℝ) ≤ ((v + 2 : ℕ) : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ ((v + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ v + 2 by omega)
        nlinarith only [h1]
      calc ((Nat.log 2 q + 2 : ℕ) : ℝ) * (((Nat.log 2 H_eff + 2 : ℕ) : ℝ) * Real.sqrt ((Nat.log 2 (2 * H_eff) + 3 : ℕ) : ℝ))
          ≤ (3 * (((u + 2 : ℕ) : ℝ) * ((v + 2 : ℕ) : ℝ))) * (2 * ((j + 2 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul hlogq_le hlogH_le (by positivity) (by positivity)
        _ ≤ (3 * ((10000 * ((2 : ℝ) ^ u) ^ ((1 : ℝ) / 20)) * (10000 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 20)))) *
              (2 * (10000 * ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 20))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (hu1.trans hu2) (hv1.trans hv2) (by positivity) (by positivity)) (by norm_num))
              (mul_le_mul_of_nonneg_left hj2 (by norm_num)) (by positivity) (by positivity)
        _ = 6 * (10 : ℝ) ^ 12 * (((2 : ℝ) ^ u * (2 : ℝ) ^ v * (2 : ℝ) ^ j) ^ ((1 : ℝ) / 20)) := by
            rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]; ring
        _ ≤ 6 * (10 : ℝ) ^ 12 * M_R ^ ((1 : ℝ) / 20) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hMR_ge_2 (by norm_num)) (by positivity)
    have hexp_decay : M_R ^ ((1 : ℝ) / 20) * (M_R ^ ((27 : ℝ) / 77) / Real.sqrt M_R) ≤
        (Q₀ : ℝ) ^ (-(1 : ℝ) / 22) * (r2 ^ u * r2 ^ v * r2 ^ j) := by
      rw [Real.sqrt_eq_rpow, mul_div_assoc', ← Real.rpow_add hMR_pos, ← Real.rpow_sub hMR_pos]
      have h1 : M_R ^ ((1 : ℝ) / 20 + 27 / 77 - 1 / 2) ≤ M_R ^ (-(1 : ℝ) / 11) :=
        Real.rpow_le_rpow_of_exponent_le hMR_ge1 (by norm_num)
      refine h1.trans ?_
      have hsplit : M_R ^ (-(1 : ℝ) / 11) = M_R ^ (-(1 : ℝ) / 22) * M_R ^ (-(1 : ℝ) / 22) := by
        rw [← Real.rpow_add hMR_pos]; congr 1; norm_num
      rw [hsplit]
      have hQ_dec : M_R ^ (-(1 : ℝ) / 22) ≤ (Q₀ : ℝ) ^ (-(1 : ℝ) / 22) :=
        Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hQ₀_ge1) hMR_gt_Q₀ (by norm_num)
      have hr_dec : M_R ^ (-(1 : ℝ) / 22) ≤ r2 ^ u * r2 ^ v * r2 ^ j := by
        have h2 : M_R ^ (-(1 : ℝ) / 22) ≤ ((2 : ℝ) ^ u * (2 : ℝ) ^ v * (2 : ℝ) ^ j) ^ (-(1 : ℝ) / 22) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hMR_ge_2 (by norm_num)
        refine h2.trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
        dsimp [r2]
        have hrp : ∀ n : ℕ, ((2 : ℝ) ^ n) ^ (-(1 : ℝ) / 22) = ((2 : ℝ) ^ (-(1 : ℝ) / 22)) ^ n := fun n => by
          rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 22)) n, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        rw [hrp u, hrp v, hrp j]
      exact mul_le_mul hQ_dec hr_dec (by positivity) (by positivity)
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    calc (60000 * ((Nat.log 2 q + 2 : ℕ) : ℝ) * ((Nat.log 2 H_eff + 2 : ℕ) : ℝ) * M_R ^ ((27 : ℝ) / 77)) *
          ((10 : ℝ) ^ 11 * Real.sqrt ((Nat.log 2 (2 * H_eff) + 3 : ℕ) : ℝ) *
            X / ((k : ℝ) ^ 2 * Real.sqrt ((q * max 1 H_lo : ℕ) : ℝ)))
        ≤ (60000 * ((Nat.log 2 q + 2 : ℕ) : ℝ) * ((Nat.log 2 H_eff + 2 : ℕ) : ℝ) * M_R ^ ((27 : ℝ) / 77)) *
          ((10 : ℝ) ^ 11 * Real.sqrt ((Nat.log 2 (2 * H_eff) + 3 : ℕ) : ℝ) *
            X / ((k : ℝ) ^ 2 * (Real.sqrt M_R / Real.sqrt 2))) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hsqrt_lo (by positivity))) (by positivity)
      _ = (60000 * (10 : ℝ) ^ 11 * Real.sqrt 2) *
          (((Nat.log 2 q + 2 : ℕ) : ℝ) * (((Nat.log 2 H_eff + 2 : ℕ) : ℝ) * Real.sqrt ((Nat.log 2 (2 * H_eff) + 3 : ℕ) : ℝ))) *
          (M_R ^ ((27 : ℝ) / 77) / Real.sqrt M_R) * (X / (k : ℝ) ^ 2) := by
          have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          field_simp [(Real.sqrt_pos.mpr hMR_pos).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', hkposR.ne']
      _ ≤ (60000 * (10 : ℝ) ^ 11 * 2) * (6 * (10 : ℝ) ^ 12 * M_R ^ ((1 : ℝ) / 20)) *
          (M_R ^ ((27 : ℝ) / 77) / Real.sqrt M_R) * (X / (k : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt2 (by positivity)) hpoly_le (by positivity) (by positivity))
            (by positivity)) (by positivity)
      _ = (72 * (10 : ℝ) ^ 27) * (M_R ^ ((1 : ℝ) / 20) * (M_R ^ ((27 : ℝ) / 77) / Real.sqrt M_R)) * (X / (k : ℝ) ^ 2) := by ring
      _ ≤ (72 * (10 : ℝ) ^ 27) * ((Q₀ : ℝ) ^ (-(1 : ℝ) / 22) * (r2 ^ u * r2 ^ v * r2 ^ j)) * (X / (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_decay (by positivity)) (by positivity)
      _ ≤ (10 : ℝ) ^ 29 * (Q₀ : ℝ) ^ (-(1 : ℝ) / 22) * (r2 ^ u * r2 ^ v * r2 ^ j) * (X / (k : ℝ) ^ 2) := by
          have hnn : 0 ≤ (Q₀ : ℝ) ^ (-(1 : ℝ) / 22) * (r2 ^ u * r2 ^ v * r2 ^ j) * (X / (k : ℝ) ^ 2) := by positivity
          linarith only [hnn]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty]
    positivity

/-- **Main Smooth Medium Major-Arc Tail Theorem**:
For any `a₀ < 10`, `A : ℕ`, and `ε > 0`, there exist `Q₀ ≥ 1` and `K₀` such that for all `k ≥ K₀`,
for ANY `z₁`-rough dyadic box `(N₀, I_M, I_N, U, α, β)` with `z₁ ≥ (10^k)^(6/100)` and
`(10^k)^(35/100) ≤ N₀ ≤ (10^k)^(45/100)`:
`∑ a ∈ majorArcFreqsSmooth10 k (200 * k^(100*A+1000)) \ majorArcFreqsSmooth10 k Q₀,`
`    F10 a₀ k (a / 10^k) * ‖∑ m ∈ I_M, ∑ n ∈ I_N, (if m ≤ U n then α m * β n * e (-a*m*n/10^k) else 0)‖`
`  ≤ ε * 10^k / k^2`. -/
theorem typeII_dyadic_smooth_major_tail_le {a₀ : ℕ} (ha₀ : a₀ < 10) (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q₀ K₀ : ℕ), 1 ≤ Q₀ ∧
      ∀ k : ℕ, K₀ ≤ k →
        ∀ (z₁ N₀ : ℕ) (I_M I_N : Finset ℕ) (U : ℕ → ℕ) (α β : ℕ → ℂ),
          ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z₁ : ℝ) →
          ((10 ^ k : ℕ) : ℝ) ^ ((35 : ℝ) / 100) ≤ (N₀ : ℝ) →
          (N₀ : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((45 : ℝ) / 100) →
          (∀ m ∈ I_M, m ∈ Finset.Icc 1 (10 ^ k / N₀) ∧ ∀ p : ℕ, p.Prime → p ∣ m → z₁ ≤ p) →
          (∀ n ∈ I_N, n ∈ Finset.Ico N₀ (2 * N₀) ∧ ∀ p : ℕ, p.Prime → p ∣ n → z₁ ≤ p) →
          (∀ n ∈ I_N, U n ≤ 10 ^ k / N₀) →
          (∀ m ∈ I_M, ‖α m‖ ≤ 1) →
          (∀ n ∈ I_N, ‖β n‖ ≤ 1) →
          ∑ a ∈ majorArcFreqsSmooth10 k (200 * k ^ (100 * A + 1000)) \ majorArcFreqsSmooth10 k Q₀,
              F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
                ‖∑ m ∈ I_M, ∑ n ∈ I_N,
                    if m ≤ U n then
                      α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))
                    else 0‖ ≤
            ε * ((10 ^ k : ℕ) : ℝ) / (k : ℝ) ^ 2 := by
  classical
  set r2 : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 22)
  have hr2_pos : 0 < r2 := by dsimp [r2]; positivity
  have hr2_lt1 : r2 < 1 := by
    dsimp [r2]
    calc (2 : ℝ) ^ (-(1 : ℝ) / 22) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = 1 := Real.rpow_zero 2
  set C_geom : ℝ := (1 / (1 - r2)) ^ 3
  set C_tot : ℝ := (10 : ℝ) ^ 29 * C_geom
  have hCtot_pos : 0 < C_tot := by dsimp [C_tot, C_geom]; positivity
  set Q₀ : ℕ := Nat.ceil ((C_tot / ε) ^ (22 : ℕ)) + 2
  have hQ₀_ge1 : 1 ≤ Q₀ := by dsimp [Q₀]; omega
  obtain ⟨K_Q, hK_Q⟩ := eventually_poly_le_pow10_rpow (1600 : ℝ) (100 * A + 1000) (show (0 : ℝ) < 1 / 100 by norm_num)
  obtain ⟨K_big, hK_big⟩ := eventually_poly_le_pow10_rpow (100000 : ℝ) 4 (show (0 : ℝ) < 1 / 10000 by norm_num)
  obtain ⟨K_log, hK_log⟩ := eventually_poly_le_pow10_rpow (6400 : ℝ) (100 * A + 1000) (show (0 : ℝ) < 1 / 10 by norm_num)
  refine ⟨Q₀, max (max K_Q K_big) (max K_log 30), hQ₀_ge1, ?_⟩
  intro k hk z₁ N₀ I_M I_N U α β hz₁ hN₀_lo hN₀_hi hI_M hI_N hU hα hβ
  have hk_Q : K_Q ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk_big_n : K_big ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk_log : K_log ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk30 : 30 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  set Q_maj : ℕ := 200 * k ^ (100 * A + 1000)
  have hQ_pos : 1 ≤ Q_maj := by dsimp [Q_maj]; have : 1 ≤ k ^ (100 * A + 1000) := Nat.pow_pos (by omega); omega
  have hQ_le8 : ((8 * Q_maj : ℕ) : ℝ) ≤ X ^ ((1 : ℝ) / 100) := by
    have h := hK_Q k hk_Q
    dsimp [Q_maj, X]
    have hcast : ((8 * (200 * k ^ (100 * A + 1000)) : ℕ) : ℝ) = 1600 * (k : ℝ) ^ (100 * A + 1000) := by
      push_cast; ring
    rw [hcast]; exact h
  have hQ_le : (Q_maj : ℝ) ≤ X ^ ((1 : ℝ) / 100) := by
    have hle : (Q_maj : ℝ) ≤ ((8 * Q_maj : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left Q_maj (by norm_num)
    exact hle.trans hQ_le8
  have hk_big_bd : 100000 * (k : ℝ) ^ 4 ≤ X ^ ((1 : ℝ) / 10000) := hK_big k hk_big_n
  have hQ_lt_pow2 : 32 * Q_maj < 10 ^ (k / 4) := by
    have h1 := hK_log k hk_log
    have h2 : ((32 * Q_maj : ℕ) : ℝ) ≤ 6400 * (k : ℝ) ^ (100 * A + 1000) := by
      dsimp [Q_maj]; push_cast; linarith
    have h3 : X ^ ((1 : ℝ) / 10) < ((10 ^ (k / 4) : ℕ) : ℝ) := by
      have hXeq : X ^ ((1 : ℝ) / 10) = (10 : ℝ) ^ ((k : ℝ) / 10) := by
        dsimp [X]; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have h4eq : ((10 ^ (k / 4) : ℕ) : ℝ) = (10 : ℝ) ^ ((k / 4 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      rw [hXeq, h4eq]
      refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
      have hk4 : k < 4 * (k / 4 + 1) := by omega
      have hR : (k : ℝ) < 4 * ((k / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast hk4
      have hk30R : (30 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk30
      linarith
    have h4 : ((32 * Q_maj : ℕ) : ℝ) < ((10 ^ (k / 4) : ℕ) : ℝ) := (h2.trans h1).trans_lt h3
    exact_mod_cast h4
  have hQ_le_2half : Q_maj ≤ 2 ^ (k / 2) := by
    have h5 : (Q_maj : ℝ) ≤ ((2 ^ (k / 2) : ℕ) : ℝ) := by
      refine hQ_le.trans ?_
      have hXeq : X ^ ((1 : ℝ) / 100) = (10 : ℝ) ^ ((k : ℝ) / 100) := by
        dsimp [X]; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      have h2eq : ((2 ^ (k / 2) : ℕ) : ℝ) = (2 : ℝ) ^ ((k / 2 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      rw [hXeq, h2eq]
      calc (10 : ℝ) ^ ((k : ℝ) / 100) ≤ (16 : ℝ) ^ ((k : ℝ) / 100) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (4 * ((k : ℝ) / 100)) := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        _ ≤ (2 : ℝ) ^ ((k / 2 : ℕ) : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hk2 : k ≤ 2 * (k / 2) + 1 := by omega
            have hR : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hk2
            have hk30R : (30 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk30
            linarith
    exact_mod_cast h5
  set L_uv : ℕ := Nat.log 2 Q_maj + 3
  set idxSet : Finset (ℕ × ℕ × ℕ) := Finset.range L_uv ×ˢ (Finset.range L_uv ×ˢ Finset.range L_uv)
  let S_exp : ℕ → ℂ := fun a =>
    ∑ m ∈ I_M, ∑ n ∈ I_N,
      if m ≤ U n then α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / X)) else 0
  have hcover : majorArcFreqsSmooth10 k Q_maj \ majorArcFreqsSmooth10 k Q₀ ⊆
      idxSet.biUnion (smoothArcShell k Q_maj Q₀) :=
    smooth_major_shell_cover (hQ_le_2half.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hshell_bd : ∀ t ∈ idxSet,
      ∑ a ∈ smoothArcShell k Q_maj Q₀ t, F10 a₀ k ((a : ℝ) / X) * ‖S_exp a‖ ≤
        (10 : ℝ) ^ 29 * (Q₀ : ℝ) ^ (-(1 : ℝ) / 22) *
          (r2 ^ t.1 * r2 ^ t.2.1 * r2 ^ t.2.2) * (X / (k : ℝ) ^ 2) :=
    fun t ht => smooth_major_shell_bound ha₀ hk30 hQ₀_ge1 hQ_pos hQ_le8 hQ_lt_pow2 hQ_le_2half
      hk_big_bd hz₁ hN₀_lo hN₀_hi I_M I_N U α β hI_M hI_N hU hα hβ t ht
  have hsum_geom : ∑ t ∈ idxSet, (r2 ^ t.1 * r2 ^ t.2.1 * r2 ^ t.2.2) ≤ C_geom := by
    dsimp [idxSet]
    rw [Finset.sum_product, Finset.sum_congr rfl (fun u _ => Finset.sum_product _ _ _)]
    have hfac : ∑ u ∈ Finset.range L_uv, ∑ v ∈ Finset.range L_uv, ∑ j ∈ Finset.range L_uv,
          r2 ^ u * r2 ^ v * r2 ^ j = (∑ i ∈ Finset.range L_uv, r2 ^ i) ^ 3 := by
      rw [pow_three, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfac]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => pow_nonneg hr2_pos.le _)
      (sum_geom_le_inv_one_sub hr2_pos.le hr2_lt1 L_uv) 3
  have hQ₀_eps : C_tot * (Q₀ : ℝ) ^ (-(1 : ℝ) / 22) ≤ ε := by
    have h1 : (C_tot / ε) ^ (22 : ℕ) ≤ (Q₀ : ℝ) := by
      dsimp [Q₀]; push_cast; linarith [Nat.le_ceil ((C_tot / ε) ^ (22 : ℕ))]
    have h2 : (Q₀ : ℝ) ^ (-(1 : ℝ) / 22) ≤ ((C_tot / ε) ^ (22 : ℕ)) ^ (-(1 : ℝ) / 22) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
    have h3 : ((C_tot / ε) ^ (22 : ℕ)) ^ (-(1 : ℝ) / 22) = ε / C_tot := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hexp : ((22 : ℕ) : ℝ) * (-(1 : ℝ) / 22) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one, inv_div]
    rw [h3] at h2
    calc C_tot * (Q₀ : ℝ) ^ (-(1 : ℝ) / 22) ≤ C_tot * (ε / C_tot) := mul_le_mul_of_nonneg_left h2 hCtot_pos.le
      _ = ε := mul_div_cancel₀ ε hCtot_pos.ne'
  calc ∑ a ∈ majorArcFreqsSmooth10 k Q_maj \ majorArcFreqsSmooth10 k Q₀, F10 a₀ k ((a : ℝ) / X) * ‖S_exp a‖
      ≤ ∑ a ∈ idxSet.biUnion (smoothArcShell k Q_maj Q₀), F10 a₀ k ((a : ℝ) / X) * ‖S_exp a‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun a _ _ => mul_nonneg (F10_nonneg a₀ k _) (norm_nonneg _)
    _ ≤ ∑ t ∈ idxSet, ∑ a ∈ smoothArcShell k Q_maj Q₀ t, F10 a₀ k ((a : ℝ) / X) * ‖S_exp a‖ :=
        sum_biUnion_le_sum_sum _ (smoothArcShell k Q_maj Q₀) _ fun a => mul_nonneg (F10_nonneg a₀ k _) (norm_nonneg _)
    _ ≤ ∑ t ∈ idxSet, (10 : ℝ) ^ 29 * (Q₀ : ℝ) ^ (-(1 : ℝ) / 22) *
          (r2 ^ t.1 * r2 ^ t.2.1 * r2 ^ t.2.2) * (X / (k : ℝ) ^ 2) :=
        Finset.sum_le_sum hshell_bd
    _ = (10 : ℝ) ^ 29 * (Q₀ : ℝ) ^ (-(1 : ℝ) / 22) *
          (∑ t ∈ idxSet, (r2 ^ t.1 * r2 ^ t.2.1 * r2 ^ t.2.2)) * (X / (k : ℝ) ^ 2) := by
        rw [← Finset.sum_mul, Finset.mul_sum]
    _ ≤ (10 : ℝ) ^ 29 * (Q₀ : ℝ) ^ (-(1 : ℝ) / 22) * C_geom * (X / (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_geom (by positivity)) (by positivity)
    _ = (C_tot * (Q₀ : ℝ) ^ (-(1 : ℝ) / 22)) * (X / (k : ℝ) ^ 2) := by dsimp [C_tot]; ring
    _ ≤ ε * (X / (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hQ₀_eps (by positivity)
    _ = ε * X / (k : ℝ) ^ 2 := by ring

end SmoothMajorTail

end Maynard2019PrimesMissingDecimalDigit
