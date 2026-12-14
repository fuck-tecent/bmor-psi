import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelMinor

/-!
# Ramanujan Sum, Discrete Abel Summation, and Major-Arc Block Approximation

Proves `ramanujan_sum_eq_moebius`, `norm_abel_sum_exp_sub_le`, and
`norm_step_exp_sum_sub_le` for the major-arc comparison between `vonMangoldt` and `lambdaQ`.
-/

namespace MrtTt2018

open Finset Real Complex
open scoped ArithmeticFunction.Moebius

noncomputable section

/-- Ramanujan sum identity: for `1 ≤ q` and `gcd(|a|, q) = 1`, `∑_{r < q, gcd(r, q)=1} e(ar/q) = μ(q)`. -/
lemma ramanujan_sum_eq_moebius {a : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q) :
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ee (((a : ℝ) * (r : ℝ)) / (q : ℝ)) = ((μ q : ℤ) : ℂ) := by
  have hind : ∀ r : ℕ,
      (if Nat.Coprime r q then (1 : ℂ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ r then ((μ d : ℤ) : ℂ) else 0 := by
    intro r
    have h1 : (∑ d ∈ (Nat.gcd r q).divisors, (μ d : ℤ)) = if Nat.gcd r q = 1 then 1 else 0 := by
      have hm := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd r q)) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.coe_mul_zeta_apply] at hm
      simpa [ArithmeticFunction.one_apply] using hm
    have hset : (Nat.gcd r q).divisors = q.divisors.filter (fun d => d ∣ r) := by
      ext d; simp only [Nat.mem_divisors, mem_filter]
      constructor
      · rintro ⟨hd, _⟩; exact ⟨⟨hd.trans (Nat.gcd_dvd_right r q), by omega⟩, hd.trans (Nat.gcd_dvd_left r q)⟩
      · rintro ⟨⟨hdq, _⟩, hdr⟩; exact ⟨Nat.dvd_gcd hdr hdq, (Nat.gcd_pos_of_pos_right r (by omega)).ne'⟩
    rw [← Finset.sum_filter, ← hset, ← Int.cast_sum, h1]
    unfold Nat.Coprime; split_ifs <;> simp
  rw [Finset.sum_filter]
  have hrew : ∑ r ∈ Finset.range q, (if Nat.Coprime r q then ee ((a : ℝ) * (r : ℝ) / (q : ℝ)) else 0) =
      ∑ r ∈ Finset.range q, ∑ d ∈ q.divisors,
        if d ∣ r then ((μ d : ℤ) : ℂ) * ee ((a : ℝ) * (r : ℝ) / (q : ℝ)) else 0 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have hmul := congrArg (fun z : ℂ => z * ee ((a : ℝ) * (r : ℝ) / (q : ℝ))) (hind r)
    rw [Finset.sum_mul] at hmul
    convert hmul using 1
    · split_ifs <;> simp
    · exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
  rw [hrew, Finset.sum_comm]
  have hinner : ∀ d ∈ q.divisors,
      (∑ r ∈ Finset.range q, if d ∣ r then ((μ d : ℤ) : ℂ) * ee ((a : ℝ) * (r : ℝ) / (q : ℝ)) else 0) =
      if d = q then ((μ q : ℤ) : ℂ) else 0 := by
    intro d hd
    rcases Nat.mem_divisors.mp hd with ⟨hdq, _⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdq (by omega)
    let m := q / d
    have hdm : d * m = q := Nat.mul_div_cancel' hdq
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | hp
      · rw [h0, mul_zero] at hdm; omega
      · exact hp
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hbij : ∑ r ∈ (Finset.range q).filter (fun r => d ∣ r), ee ((a : ℝ) * (r : ℝ) / (q : ℝ)) =
        ∑ k ∈ Finset.range m, ee ((a : ℝ) / (m : ℝ)) ^ k := by
      symm
      refine Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
      · intro k hk
        refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right d k⟩
        rw [← hdm]; exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) hdpos
      · intro k₁ _ k₂ _ h; exact Nat.eq_of_mul_eq_mul_left hdpos h
      · intro r hr; rcases mem_filter.mp hr with ⟨hrq, k, rfl⟩
        refine ⟨k, mem_range.mpr ?_, rfl⟩
        have hlt : d * k < d * m := by rw [hdm]; exact mem_range.mp hrq
        exact Nat.lt_of_mul_lt_mul_left hlt
      · intro k _
        rw [← ee_nat_mul]; congr 1
        have hcast : (q : ℝ) = (d : ℝ) * (m : ℝ) := by exact_mod_cast hdm.symm
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
        have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
        rw [hcast, Nat.cast_mul]; field_simp [hdR, hmR]
    rw [hbij]
    by_cases hdq_eq : d = q
    · subst hdq_eq
      have hm1 : m = 1 := by dsimp only [m]; exact Nat.div_self hdpos
      rw [hm1]; simp [ee_int 0]
    · simp only [hdq_eq, ↓reduceIte]
      have hm2 : 2 ≤ m := by
        by_contra hlt; have : m = 1 := by omega
        rw [this, mul_one] at hdm; exact hdq_eq hdm
      have hne1 : ee ((a : ℝ) / (m : ℝ)) ≠ 1 := by
        intro h1
        have harg : (2 * (Real.pi : ℂ) * Complex.I * (((a : ℝ) / (m : ℝ) : ℝ) : ℂ)) =
            (((a : ℝ) / (m : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by ring
        rw [ee, harg, Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hcast : (((a : ℝ) / (m : ℝ) : ℝ) : ℂ) = (n : ℂ) := mul_right_cancel₀ h2pi hn
        have hR : (a : ℝ) / (m : ℝ) = (n : ℝ) := by exact_mod_cast hcast
        have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
        have haZ : a = n * (m : ℤ) := by
          have : (a : ℝ) = (n : ℝ) * (m : ℝ) := (div_eq_iff hmR).mp hR
          exact_mod_cast this
        have hmdvd : m ∣ a.natAbs := by
          have := congrArg Int.natAbs haZ
          rw [Int.natAbs_mul, Int.natAbs_natCast] at this
          exact ⟨n.natAbs, by rw [this, mul_comm]⟩
        have hmdvd_q : m ∣ q := ⟨d, by rw [mul_comm, hdm]⟩
        have h1' : m ∣ Nat.gcd a.natAbs q := Nat.dvd_gcd hmdvd hmdvd_q
        rw [hcop.gcd_eq_one] at h1'
        have := Nat.le_of_dvd (by norm_num) h1'; omega
      have hgeom : (∑ k ∈ Finset.range m, ee ((a : ℝ) / (m : ℝ)) ^ k) * (ee ((a : ℝ) / (m : ℝ)) - 1) = 0 := by
        rw [geom_sum_mul, ← ee_nat_mul]
        have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
        rw [show (m : ℝ) * ((a : ℝ) / (m : ℝ)) = (a : ℝ) by field_simp [hmR], ee_int a, sub_self]
      have h0 : ∑ k ∈ Finset.range m, ee ((a : ℝ) / (m : ℝ)) ^ k = 0 :=
        (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)
      rw [h0, mul_zero]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hsing : q.divisors.filter (fun d => d = q) = {q} := by
    ext d; simp only [mem_filter, Nat.mem_divisors, mem_singleton]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨h ▸ dvd_rfl, by omega⟩, h⟩⟩
  rw [hsing, Finset.sum_singleton]

/-- Discrete summation by parts against `e(β n)`. -/
lemma norm_abel_sum_exp_sub_le (N : ℕ) (β : ℝ) (A B : ℕ → ℂ) (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (E : ℝ) (hE0 : 0 ≤ E) (hAB : ∀ X ∈ Finset.Icc 1 N, ‖A X - B X‖ ≤ E) :
    ‖∑ n ∈ Finset.Icc 1 N, ((A n - A (n - 1)) - (B n - B (n - 1))) * ee (β * (n : ℝ))‖ ≤
      (1 + 2 * Real.pi * (N : ℝ) * |β|) * E := by
  let D : ℕ → ℂ := fun n => A n - B n
  have hD0 : D 0 = 0 := by simp [D, hA0, hB0]
  have hident : ∀ M : ℕ,
      ∑ n ∈ Finset.Icc 1 M, (D n - D (n - 1)) * ee (β * (n : ℝ)) =
        D M * ee (β * (M : ℝ)) +
          ∑ n ∈ Finset.Icc 1 (M - 1), D n * (ee (β * (n : ℝ)) - ee (β * ((n + 1 : ℕ) : ℝ))) := by
    intro M
    induction M with
    | zero => simp [hD0]
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hI : Finset.Icc 1 1 = {1} := by ext x; simp only [mem_Icc, mem_singleton]; omega
        have hE : Finset.Icc 1 0 = ∅ := by ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
        rw [hI, Nat.add_sub_cancel, hE]; simp [hD0]
      · have hI1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hI2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hI1, Finset.sum_insert (by simp only [mem_Icc]; omega), ih, Nat.add_sub_cancel,
          hI2, Finset.sum_insert (by simp only [mem_Icc]; omega)]
        ring
  have hrew : ∑ n ∈ Finset.Icc 1 N, ((A n - A (n - 1)) - (B n - B (n - 1))) * ee (β * (n : ℝ)) =
      ∑ n ∈ Finset.Icc 1 N, (D n - D (n - 1)) * ee (β * (n : ℝ)) :=
    Finset.sum_congr rfl fun n _ => by dsimp only [D]; ring
  rw [hrew, hident N]
  have h1 : ‖D N * ee (β * (N : ℝ))‖ ≤ E := by
    rw [norm_mul, norm_ee, mul_one]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [hD0, norm_zero]; exact hE0
    · exact hAB N (mem_Icc.mpr ⟨hN, le_rfl⟩)
  have h2 : ‖∑ n ∈ Finset.Icc 1 (N - 1), D n * (ee (β * (n : ℝ)) - ee (β * ((n + 1 : ℕ) : ℝ)))‖ ≤
      2 * Real.pi * (N : ℝ) * |β| * E := by
    have hterm : ∀ n ∈ Finset.Icc 1 (N - 1),
        ‖D n * (ee (β * (n : ℝ)) - ee (β * ((n + 1 : ℕ) : ℝ)))‖ ≤ E * (2 * Real.pi * |β|) := by
      intro n hn
      have hnN : n ∈ Finset.Icc 1 N := mem_Icc.mpr ⟨(mem_Icc.mp hn).1, by have := (mem_Icc.mp hn).2; omega⟩
      rw [norm_mul]
      have hdiff : ‖ee (β * (n : ℝ)) - ee (β * ((n + 1 : ℕ) : ℝ))‖ ≤ 2 * Real.pi * |β| := by
        have hfac : ee (β * (n : ℝ)) - ee (β * ((n + 1 : ℕ) : ℝ)) =
            -(ee (β * (n : ℝ)) * (ee β - 1)) := by
          have : β * ((n + 1 : ℕ) : ℝ) = β * (n : ℝ) + β := by push_cast; ring
          rw [this, ee_add]; ring
        rw [hfac, norm_neg, norm_mul, norm_ee, one_mul]
        exact norm_ee_sub_one_le β
      exact mul_le_mul (hAB n hnN) hdiff (norm_nonneg _) hE0
    calc _ ≤ ∑ n ∈ Finset.Icc 1 (N - 1), ‖D n * (ee (β * (n : ℝ)) - ee (β * ((n + 1 : ℕ) : ℝ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 (N - 1), (E * (2 * Real.pi * |β|)) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 (N - 1)).card : ℝ) * (E * (2 * Real.pi * |β|)) := by simp
      _ ≤ (N : ℝ) * (E * (2 * Real.pi * |β|)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Icc]; exact_mod_cast (by omega : N - 1 + 1 - 1 ≤ N)
      _ = 2 * Real.pi * (N : ℝ) * |β| * E := by ring
  calc _ ≤ ‖D N * ee (β * (N : ℝ))‖ +
          ‖∑ n ∈ Finset.Icc 1 (N - 1), D n * (ee (β * (n : ℝ)) - ee (β * ((n + 1 : ℕ) : ℝ)))‖ :=
        norm_add_le _ _
    _ ≤ E + 2 * Real.pi * (N : ℝ) * |β| * E := by linarith
    _ = (1 + 2 * Real.pi * (N : ℝ) * |β|) * E := by ring

/-- Major-arc block comparison: `‖∑_{m=1}^{N/d} e(β d m) - d⁻¹ ∑_{n=1}^N e(β n)‖ ≤ 2π N |β| + 1`. -/
lemma norm_step_exp_sum_sub_le {d N : ℕ} (hd : 1 ≤ d) (β : ℝ) :
    ‖(∑ m ∈ Finset.Icc 1 (N / d), ee (β * (d : ℝ) * (m : ℝ))) -
      ((d : ℝ) : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))‖ ≤
      2 * Real.pi * (N : ℝ) * |β| + 1 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdne : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  suffices hmul :
      ‖((d : ℝ) : ℂ) * (∑ m ∈ Finset.Icc 1 (N / d), ee (β * (d : ℝ) * (m : ℝ))) -
        ∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ))‖ ≤ (d : ℝ) * (2 * Real.pi * (N : ℝ) * |β| + 1) by
    have hrew : (∑ m ∈ Finset.Icc 1 (N / d), ee (β * (d : ℝ) * (m : ℝ))) -
        ((d : ℝ) : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ))) =
        ((d : ℝ) : ℂ)⁻¹ * (((d : ℝ) : ℂ) * (∑ m ∈ Finset.Icc 1 (N / d), ee (β * (d : ℝ) * (m : ℝ))) -
          ∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ))) := by field_simp [hdne]
    rw [hrew, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdpos,
      ← div_eq_inv_mul, div_le_iff₀ hdpos]
    linarith
  let q := N / d
  have hqd : q * d ≤ N := Nat.div_mul_le_self N d
  have hrem : N - q * d < d := by
    have hdm := Nat.div_add_mod N d; have := Nat.mod_lt N (by omega : 0 < d)
    dsimp only [q]; rw [mul_comm] at hdm; omega
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 (q * d) ∪ Finset.Icc (q * d + 1) N := by
    ext n; simp only [mem_Icc, mem_union]; omega
  have hdj : Disjoint (Finset.Icc 1 (q * d)) (Finset.Icc (q * d + 1) N) :=
    Finset.disjoint_left.mpr fun n h1 h2 => by simp only [mem_Icc] at h1 h2; omega
  have hpart : ∑ n ∈ Finset.Icc 1 (q * d), ee (β * (n : ℝ)) =
      ∑ m ∈ Finset.Icc 1 q, ∑ j ∈ Finset.range d, ee (β * (((m * d - j : ℕ) : ℝ))) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => p.1 * d - p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      rcases mem_product.mp hp with ⟨hm, hj⟩
      rcases mem_Icc.mp hm with ⟨hm1, hmq⟩; have hjd := mem_range.mp hj
      have hge : d ≤ p.1 * d := Nat.le_mul_of_pos_left d (by omega)
      have hle : p.1 * d ≤ q * d := Nat.mul_le_mul_right d hmq
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases mem_product.mp hp₁ with ⟨hm1, hj1⟩; rcases mem_product.mp hp₂ with ⟨hm2, hj2⟩
      have h1 := (mem_Icc.mp hm1).1; have h2 := (mem_Icc.mp hm2).1
      have hj1' := mem_range.mp hj1; have hj2' := mem_range.mp hj2
      have hge1 : d ≤ p₁.1 * d := Nat.le_mul_of_pos_left d (by omega)
      have hge2 : d ≤ p₂.1 * d := Nat.le_mul_of_pos_left d (by omega)
      have hm_eq : p₁.1 = p₂.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : p₁.1 * d + d ≤ p₂.1 * d := by nlinarith
          omega
        · have : p₂.1 * d + d ≤ p₁.1 * d := by nlinarith
          omega
      ext
      · exact hm_eq
      · rw [hm_eq] at heq; omega
    · intro n hn
      rcases mem_Icc.mp hn with ⟨hn1, hnqd⟩
      let m := (n - 1) / d + 1
      let j := m * d - n
      have hdm := Nat.div_add_mod (n - 1) d
      have hmod := Nat.mod_lt (n - 1) (by omega : 0 < d)
      have hmd_eq : m * d = d * ((n - 1) / d) + d := by dsimp only [m]; ring
      have hjlt : j < d := by dsimp only [j]; omega
      have hback : m * d - j = n := by dsimp only [j]; omega
      have hlt : (n - 1) / d < q := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by omega)
      have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
      have hmle : m ≤ q := Nat.succ_le_of_lt hlt
      refine ⟨(m, j), mem_product.mpr ⟨mem_Icc.mpr ⟨hm1, hmle⟩, mem_range.mpr hjlt⟩, hback⟩
  have hdsum : ((d : ℝ) : ℂ) * (∑ m ∈ Finset.Icc 1 q, ee (β * (d : ℝ) * (m : ℝ))) =
      ∑ m ∈ Finset.Icc 1 q, ∑ _j ∈ Finset.range d, ee (β * (d : ℝ) * (m : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by simp
  rw [hsplit, Finset.sum_union hdj, hpart, hdsum]
  have hrew : (∑ m ∈ Finset.Icc 1 q, ∑ _j ∈ Finset.range d, ee (β * (d : ℝ) * (m : ℝ))) -
      ((∑ m ∈ Finset.Icc 1 q, ∑ j ∈ Finset.range d, ee (β * (((m * d - j : ℕ) : ℝ)))) +
       ∑ n ∈ Finset.Icc (q * d + 1) N, ee (β * (n : ℝ))) =
      (∑ m ∈ Finset.Icc 1 q, ∑ j ∈ Finset.range d,
        (ee (β * (d : ℝ) * (m : ℝ)) - ee (β * (((m * d - j : ℕ) : ℝ))))) -
      ∑ n ∈ Finset.Icc (q * d + 1) N, ee (β * (n : ℝ)) := by
    rw [sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun m _ => (Finset.sum_sub_distrib _ _).symm
  rw [hrew]
  have hmain : ‖∑ m ∈ Finset.Icc 1 q, ∑ j ∈ Finset.range d,
      (ee (β * (d : ℝ) * (m : ℝ)) - ee (β * (((m * d - j : ℕ) : ℝ))))‖ ≤
      (d : ℝ) * (2 * Real.pi * (N : ℝ) * |β|) := by
    have hterm : ∀ m ∈ Finset.Icc 1 q, ∀ j ∈ Finset.range d,
        ‖ee (β * (d : ℝ) * (m : ℝ)) - ee (β * (((m * d - j : ℕ) : ℝ)))‖ ≤
          2 * Real.pi * (d : ℝ) * |β| := by
      intro m hm j hj
      have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
      have hjd : j < d := mem_range.mp hj
      have hle : j ≤ m * d := hjd.le.trans (Nat.le_mul_of_pos_left d (by omega))
      have hfac : ee (β * (d : ℝ) * (m : ℝ)) - ee (β * (((m * d - j : ℕ) : ℝ))) =
          ee (β * (((m * d - j : ℕ) : ℝ))) * (ee (β * (j : ℝ)) - 1) := by
        rw [mul_sub, mul_one, ← ee_add]
        congr 2; rw [Nat.cast_sub hle, Nat.cast_mul]; ring
      rw [hfac, norm_mul, norm_ee, one_mul]
      refine (norm_ee_sub_one_le (β * (j : ℝ))).trans ?_
      rw [abs_mul, Nat.abs_cast]
      have hjR : (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast hjd.le
      have h1 : |β| * (j : ℝ) ≤ |β| * (d : ℝ) := mul_le_mul_of_nonneg_left hjR (abs_nonneg β)
      nlinarith [Real.pi_pos]
    calc _ ≤ ∑ m ∈ Finset.Icc 1 q, ‖∑ j ∈ Finset.range d,
            (ee (β * (d : ℝ) * (m : ℝ)) - ee (β * (((m * d - j : ℕ) : ℝ))))‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 q, ∑ j ∈ Finset.range d,
            ‖ee (β * (d : ℝ) * (m : ℝ)) - ee (β * (((m * d - j : ℕ) : ℝ)))‖ :=
          Finset.sum_le_sum fun m _ => norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 q, ∑ _j ∈ Finset.range d, (2 * Real.pi * (d : ℝ) * |β|) :=
          Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun j hj => hterm m hm j hj
      _ = (q : ℝ) * (d : ℝ) * (2 * Real.pi * (d : ℝ) * |β|) := by simp [Nat.card_Icc, mul_assoc]
      _ ≤ (N : ℝ) * (2 * Real.pi * (d : ℝ) * |β|) := by
          have hqdR : (q : ℝ) * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqd
          exact mul_le_mul_of_nonneg_right hqdR (by positivity)
      _ = (d : ℝ) * (2 * Real.pi * (N : ℝ) * |β|) := by ring
  have htail : ‖∑ n ∈ Finset.Icc (q * d + 1) N, ee (β * (n : ℝ))‖ ≤ (d : ℝ) := by
    calc _ ≤ ∑ n ∈ Finset.Icc (q * d + 1) N, ‖ee (β * (n : ℝ))‖ := norm_sum_le _ _
      _ = ((Finset.Icc (q * d + 1) N).card : ℝ) := by simp [norm_ee]
      _ ≤ (d : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - (q * d + 1) ≤ d)
  calc _ ≤ ‖∑ m ∈ Finset.Icc 1 q, ∑ j ∈ Finset.range d,
          (ee (β * (d : ℝ) * (m : ℝ)) - ee (β * (((m * d - j : ℕ) : ℝ))))‖ +
        ‖∑ n ∈ Finset.Icc (q * d + 1) N, ee (β * (n : ℝ))‖ := norm_sub_le _ _
    _ ≤ (d : ℝ) * (2 * Real.pi * (N : ℝ) * |β|) + (d : ℝ) := by linarith
    _ = (d : ℝ) * (2 * Real.pi * (N : ℝ) * |β| + 1) := by ring

end

end MrtTt2018
