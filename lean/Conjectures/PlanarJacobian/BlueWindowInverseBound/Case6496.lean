import Conjectures.PlanarJacobian.BlueWindowInverseBound.LowerSlope

noncomputable section
namespace BlueWindowClass

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra BlueWindowClass.Chain

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

section Helpers6496

omit [CharZero k] [IsAlgClosed k] in
private theorem rootMultiplicity_pow_6496 (f : k[X]) (hf : f ≠ 0) (z : k) :
    ∀ n : ℕ, (f ^ n).rootMultiplicity z = n * f.rootMultiplicity z
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hf) hf),
      rootMultiplicity_pow_6496 f hf z n, Nat.succ_mul]

omit [CharZero k] [IsAlgClosed k] in
private theorem poly_eq_C_mul_pow_of_rootMult_6496 {R : k[X]} {α : k} {d : ℕ}
    (hR : R ≠ 0) (hdeg : R.natDegree = d) (hrm : R.rootMultiplicity α = d) :
    ∃ a : k, a ≠ 0 ∧ R = C a * (X - C α) ^ d := by
  obtain ⟨S, hS⟩ := pow_rootMultiplicity_dvd R α
  rw [hrm] at hS
  have hS_ne : S ≠ 0 := by intro h; apply hR; rw [hS, h, mul_zero]
  have hS_deg : S.natDegree = 0 := by
    have h1 := congrArg natDegree hS
    rw [hdeg, natDegree_mul (pow_ne_zero d (X_sub_C_ne_zero α)) hS_ne, natDegree_pow,
      natDegree_X_sub_C, mul_one] at h1
    omega
  have hS_C : S = C (S.coeff 0) := eq_C_of_natDegree_eq_zero hS_deg
  have ha_ne : S.coeff 0 ≠ 0 := by
    intro h; apply hS_ne; rw [hS_C, h, map_zero]
  refine ⟨S.coeff 0, ha_ne, ?_⟩
  rw [hS, mul_comm]
  conv_lhs => rw [hS_C]

omit [CharZero k] in
private theorem exists_sqrt_6496 (u : k) : ∃ r : k, r ^ 2 = u := by
  have hdeg2 : ((X : k[X]) ^ 2 - C u).degree ≠ 0 := by
    rw [degree_X_pow_sub_C (by decide) u]; decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root ((X : k[X]) ^ 2 - C u) hdeg2
  refine ⟨r, ?_⟩
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
  exact hr

private def L1Lower (m : ℤ) (f : L1 k) : Prop :=
  ∀ n : ℤ, n < m → f.coeff n = 0

omit [CharZero k] [IsAlgClosed k] in
private theorem L1Lower.mono {m1 m2 : ℤ} {f : L1 k} (hle : m1 ≤ m2) (hf : L1Lower m2 f) :
    L1Lower m1 f :=
  fun n hn => hf n (lt_of_lt_of_le hn hle)

omit [CharZero k] [IsAlgClosed k] in
private theorem L1Lower.step {m : ℤ} {f : L1 k} (hf : L1Lower m f) (hm : f.coeff m = 0) :
    L1Lower (m + 1) f := by
  intro n hn
  by_cases h : n = m
  · subst h; exact hm
  · exact hf n (by omega)

omit [CharZero k] [IsAlgClosed k] in
private theorem L1Lower.add {m : ℤ} {f g : L1 k} (hf : L1Lower m f) (hg : L1Lower m g) :
    L1Lower m (f + g) := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf n hn, hg n hn, add_zero]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1Lower.sub {m : ℤ} {f g : L1 k} (hf : L1Lower m f) (hg : L1Lower m g) :
    L1Lower m (f - g) := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hf n hn, hg n hn, sub_zero]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1Lower.neg {m : ℤ} {f : L1 k} (hf : L1Lower m f) : L1Lower m (-f) := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hf n hn, neg_zero]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1Lower.smul {m : ℤ} {f : L1 k} (r : k) (hf : L1Lower m f) :
    L1Lower m (r • f) := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, hf n hn, mul_zero]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1Lower.single {m e : ℤ} (a : k) (hle : m ≤ e) :
    L1Lower m (single e a : L1 k) := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by omega)]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1Lower.mul {m1 m2 : ℤ} {f g : L1 k} (hf : L1Lower m1 f) (hg : L1Lower m2 g) :
    L1Lower (m1 + m2) (f * g) := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hi_ge : m1 ≤ i := by
    by_contra hlt
    exact (Finsupp.mem_support_iff.mp hi) (hf i (by omega))
  have hj_ge : m2 ≤ j := by
    by_contra hlt
    exact (Finsupp.mem_support_iff.mp hj) (hg j (by omega))
  rw [ite_eq_right (by omega)]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1Lower.mul_coeff_min {m1 m2 : ℤ} {f g : L1 k}
    (hf : L1Lower m1 f) (hg : L1Lower m2 g) :
    (f * g).coeff (m1 + m2) = f.coeff m1 * g.coeff m2 := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single m1]
  · rw [Finsupp.sum_eq_single m2]
    · simp
    · intro j _ hne; rw [ite_eq_right (by omega)]
    · intro _; simp
  · intro i hi hne
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hi_ge : m1 ≤ i := by
      by_contra hlt; exact hi (hf i (by omega))
    have hj_ge : m2 ≤ j := by
      by_contra hlt; exact (Finsupp.mem_support_iff.mp hj) (hg j (by omega))
    rw [ite_eq_right (by omega)]
  · intro _; simp

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_single_mul_coeff (e : ℤ) (a : k) (f : L1 k) (n : ℤ) :
    (single e a * f).coeff n = a * f.coeff (n - e) := by
  rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_eq_single (n - e)]
  · rw [ite_eq_left (by ring)]
  · intro m _ hne; rw [ite_eq_right (by omega)]
  · intro _; simp

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_coeff_add (f g : L1 k) (n : ℤ) :
    (f + g).coeff n = f.coeff n + g.coeff n := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_coeff_sub (f g : L1 k) (n : ℤ) :
    (f - g).coeff n = f.coeff n - g.coeff n := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_coeff_smul (r : k) (f : L1 k) (n : ℤ) :
    (r • f).coeff n = r * f.coeff n := by
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

end Helpers6496

section Sweep16_6

/-- Lower-slope sweep at corner `2*(16, 6), 3*(16, 6)`: either reaches `(-Rlo, Slo)` directly,
or hits a coprime two-root face `(-R, S)` (`R ≤ 6`, `v / gcd(v, S - R) = 2`). -/
private theorem sweep_16_6 {F G : L k} {Rhi Shi Rlo Slo : ℤ} {c : k}
    (hRhi : 0 < Rhi) (hRlo : 0 < Rlo) (_hSlo_gt : Rlo < Slo)
    (hslope : Rhi * Slo ≤ Shi * Rlo)
    (hwt_lo : 0 < (-Rlo) * 16 + Slo * 6)
    (hcrit : Slo - Rlo ≤ 5 * ((-Rlo) * 16 + Slo * 6))
    (hnoint : ∀ n : ℤ, ¬ (Slo < n * Rlo ∧ n * Rhi < Shi))
    (hFhi : capped (-Rhi) Shi (2 * ((-Rhi) * 16 + Shi * 6)) F)
    (hGhi : capped (-Rhi) Shi (3 * ((-Rhi) * 16 + Shi * 6)) G)
    (hFclear : ∀ e ∈ F.coeff.support, wt (-Rhi) Shi e = 2 * ((-Rhi) * 16 + Shi * 6) → 12 ≤ e.2)
    (hGclear : ∀ e ∈ G.coeff.support, wt (-Rhi) Shi e = 3 * ((-Rhi) * 16 + Shi * 6) → 18 ≤ e.2)
    (hFcorn : F.coeff (32, 12) ≠ 0)
    (hGcorn : G.coeff (48, 18) ≠ 0)
    (hc : c ≠ 0) (hj : jac F G = single (0, 0) c) :
    (capped (-Rlo) Slo (2 * ((-Rlo) * 16 + Slo * 6)) F ∧
     capped (-Rlo) Slo (3 * ((-Rlo) * 16 + Slo * 6)) G) ∨
    ∃ (R S v : ℕ) (f : k[X]) (a b : k),
      0 < R ∧ R < S ∧ Nat.Coprime R S ∧ R ≤ 6 ∧
      Rhi * (S : ℤ) < Shi * (R : ℤ) ∧ Slo * (R : ℤ) < Rlo * (S : ℤ) ∧
      0 < v ∧ (-(R : ℤ)) * 16 + (S : ℤ) * 6 = (v : ℤ) ∧
      v / Nat.gcd v (S - R) = 2 ∧
      f.natDegree = 6 ∧ f.rootMultiplicity 0 < 6 ∧ a ≠ 0 ∧ b ≠ 0 ∧
      RowAt (-(R : ℤ)) (S : ℤ) F (2 * v) (C a * f ^ 2) ∧
      RowAt (-(R : ℤ)) (S : ℤ) G (3 * v) (C b * f ^ 3) ∧
      (∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y) ∧
      (∀ j ∈ f.support, ∃ i : ℤ, (-(R : ℤ)) * i + (S : ℤ) * j = (v : ℤ)) := by
  classical
  let offF : Finset (ℤ × ℤ) := F.coeff.support.image fun e => (32 - e.1, 12 - (e.2 : ℤ))
  let offG : Finset (ℤ × ℤ) := G.coeff.support.image fun e => (48 - e.1, 18 - (e.2 : ℤ))
  let Sset : Finset (ℤ × ℤ) := offF ∪ offG
  have hcap_iff : ∀ R T : ℤ,
      (capped (-R) T (2 * ((-R) * 16 + T * 6)) F ∧
       capped (-R) T (3 * ((-R) * 16 + T * 6)) G) ↔
      ∀ z ∈ Sset, R * z.1 ≤ T * z.2 := by
    intro R T
    constructor
    · rintro ⟨hF, hG⟩ z hz
      rcases Finset.mem_union.mp hz with h | h
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
        have hc := hF e he; simp only [wt] at hc; linarith
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
        have hc := hG e he; simp only [wt] at hc; linarith
    · intro h
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · have hz := h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
        simp only [wt]; linarith
      · have hz := h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
        simp only [wt]; linarith
  have hprior : ∀ z ∈ Sset, Rhi * z.1 ≤ Shi * z.2 := (hcap_iff Rhi Shi).mp ⟨hFhi, hGhi⟩
  rcases supporting_cut hRhi hRlo hslope hprior with done | ⟨ρ, σ, hρ, hle_hi, hlt_lo, hcap_S, hhit⟩
  · exact Or.inl ((hcap_iff Rlo Slo).mpr done)
  right
  obtain ⟨hFρ, hGρ⟩ := (hcap_iff ρ σ).mpr hcap_S
  have hstrict_hi : Rhi * σ < Shi * ρ := by
    refine lt_of_le_of_ne hle_hi fun heq => ?_
    rcases Finset.mem_union.mp hhit with h | h
    · obtain ⟨e, he, heq_e⟩ := Finset.mem_image.mp h
      rw [Prod.mk.injEq] at heq_e
      have hwt_e : wt (-Rhi) Shi e = 2 * ((-Rhi) * 16 + Shi * 6) := by
        simp only [wt]; linear_combination heq + Rhi * heq_e.1 - Shi * heq_e.2
      have hge := hFclear e he hwt_e
      omega
    · obtain ⟨e, he, heq_e⟩ := Finset.mem_image.mp h
      rw [Prod.mk.injEq] at heq_e
      have hwt_e : wt (-Rhi) Shi e = 3 * ((-Rhi) * 16 + Shi * 6) := by
        simp only [wt]; linear_combination heq + Rhi * heq_e.1 - Shi * heq_e.2
      have hge := hGclear e he hwt_e
      omega
  have hv_pos : 0 < (-ρ) * 16 + σ * 6 := by
    have h1 : 0 < (Rlo * σ - Slo * ρ) * 6 := by omega
    have h2 : Rlo * ((-ρ) * 16 + σ * 6) =
        ρ * ((-Rlo) * 16 + Slo * 6) + (Rlo * σ - Slo * ρ) * 6 := by ring
    have h3 : 0 < ρ * ((-Rlo) * 16 + Slo * 6) := mul_pos hρ hwt_lo
    nlinarith
  have hD_pos : 0 < σ - ρ := by nlinarith
  have hstrict_crit : σ - ρ < 5 * ((-ρ) * 16 + σ * 6) := by
    have h1 : 0 < Rlo * σ - Slo * ρ := by omega
    have h3 : Rlo * (5 * ((-ρ) * 16 + σ * 6) - (σ - ρ)) =
        ρ * (5 * ((-Rlo) * 16 + Slo * 6) - (Slo - Rlo)) + (Rlo * σ - Slo * ρ) * 29 := by ring
    have h4 : 0 ≤ ρ * (5 * ((-Rlo) * 16 + Slo * 6) - (Slo - Rlo)) :=
      mul_nonneg hρ.le (by omega)
    nlinarith
  have hσ_pos : 0 < σ := by omega
  let g0 : ℕ := Nat.gcd ρ.toNat σ.toNat
  have hg0_pos : 0 < g0 := Nat.gcd_pos_of_pos_left _ (by omega)
  let R : ℕ := ρ.toNat / g0
  let S : ℕ := σ.toNat / g0
  have hcop_RS : Nat.Coprime R S := Nat.coprime_div_gcd_div_gcd hg0_pos
  have hρ_eq : ρ = (g0 : ℤ) * R := by
    have : ρ.toNat = g0 * R := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    omega
  have hσ_eq : σ = (g0 : ℤ) * S := by
    have : σ.toNat = g0 * S := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    omega
  have hR_pos : 0 < R := by rw [hρ_eq] at hρ; nlinarith
  have hRS_lt : R < S := by rw [hρ_eq, hσ_eq] at hD_pos; nlinarith
  have hstrict_hi_RS : Rhi * (S : ℤ) < Shi * (R : ℤ) := by
    rw [hρ_eq, hσ_eq] at hstrict_hi; nlinarith
  have hlt_lo_RS : Slo * (R : ℤ) < Rlo * (S : ℤ) := by
    rw [hρ_eq, hσ_eq] at hlt_lo; nlinarith
  have hv0_pos : 0 < (-(R : ℤ)) * 16 + (S : ℤ) * 6 := by
    rw [hρ_eq, hσ_eq] at hv_pos; nlinarith
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le hv0_pos.le
  have hv_nat : 0 < v := by omega
  have hcrit_RS : (S : ℤ) - (R : ℤ) < 5 * (v : ℤ) := by
    rw [hρ_eq, hσ_eq] at hstrict_crit; nlinarith
  have hFR : capped (-(R : ℤ)) (S : ℤ) ((2 * v : ℕ) : ℤ) F := by
    intro e he
    have h := hFρ e he
    simp only [wt] at h ⊢
    rw [hρ_eq, hσ_eq] at h
    have hmul : (g0 : ℤ) * (-(R : ℤ) * e.1 + (S : ℤ) * e.2) ≤ (g0 : ℤ) * ((2 * v : ℕ) : ℤ) := by
      push_cast; linear_combination h + 2 * (g0 : ℤ) * hv
    exact le_of_mul_le_mul_left hmul (by omega)
  have hGR : capped (-(R : ℤ)) (S : ℤ) ((3 * v : ℕ) : ℤ) G := by
    intro e he
    have h := hGρ e he
    simp only [wt] at h ⊢
    rw [hρ_eq, hσ_eq] at h
    have hmul : (g0 : ℤ) * (-(R : ℤ) * e.1 + (S : ℤ) * e.2) ≤ (g0 : ℤ) * ((3 * v : ℕ) : ℤ) := by
      push_cast; linear_combination h + 3 * (g0 : ℤ) * hv
    exact le_of_mul_le_mul_left hmul (by omega)
  have hdegF : (topRow (-(R : ℤ)) (S : ℤ) ((2 * v : ℕ) : ℤ) F).natDegree = 12 := by
    have heqF : (-(R : ℤ)) * 32 + (S : ℤ) * ((12 : ℕ) : ℤ) = ((2 * v : ℕ) : ℤ) := by
      push_cast; linear_combination 2 * hv
    have heqFhi : (-Rhi) * 32 + Shi * ((12 : ℕ) : ℤ) = 2 * ((-Rhi) * 16 + Shi * 6) := by ring
    rw [← heqF]
    exact neg_cut_degree (by omega) hstrict_hi_RS (heqFhi ▸ hFhi) hFcorn
  have hdegG : (topRow (-(R : ℤ)) (S : ℤ) ((3 * v : ℕ) : ℤ) G).natDegree = 18 := by
    have heqG : (-(R : ℤ)) * 48 + (S : ℤ) * ((18 : ℕ) : ℤ) = ((3 * v : ℕ) : ℤ) := by
      push_cast; linear_combination 3 * hv
    have heqGhi : (-Rhi) * 48 + Shi * ((18 : ℕ) : ℤ) = 3 * ((-Rhi) * 16 + Shi * 6) := by ring
    rw [← heqG]
    exact neg_cut_degree (by omega) hstrict_hi_RS (heqGhi ▸ hGhi) hGcorn
  have hcomm := row_commute_pq (p := 2) (q := 3) (ρ := -(R : ℤ)) (σ := (S : ℤ)) (d := v)
    (by decide) (by decide) hv_nat (by push_cast; linarith) hFR hGR hj
  have hother : (∃ j ∈ (topRow (-(R : ℤ)) (S : ℤ) ((2 * v : ℕ) : ℤ) F).support, j < 12) ∨
      (∃ j ∈ (topRow (-(R : ℤ)) (S : ℤ) ((3 * v : ℕ) : ℤ) G).support, j < 18) := by
    rcases Finset.mem_union.mp hhit with h | h
    · left
      obtain ⟨e, he, heq_e⟩ := Finset.mem_image.mp h
      rw [Prod.mk.injEq] at heq_e
      have hwt_e : wt (-(R : ℤ)) (S : ℤ) (e.1, e.2) = ((2 * v : ℕ) : ℤ) := by
        simp only [wt]
        have h1 : (-ρ) * e.1 + σ * (e.2 : ℤ) = 2 * ((-ρ) * 16 + σ * 6) := by
          linear_combination ρ * heq_e.1 - σ * heq_e.2
        rw [hρ_eq, hσ_eq] at h1
        have hmul : (g0 : ℤ) * (-(R : ℤ) * e.1 + (S : ℤ) * e.2) = (g0 : ℤ) * ((2 * v : ℕ) : ℤ) := by
          push_cast; linear_combination h1 + 2 * (g0 : ℤ) * hv
        exact mul_left_cancel₀ (by omega) hmul
      refine ⟨e.2, mem_support_iff.mpr ?_, by omega⟩
      rw [topRow_coeff (ρ := -(R : ℤ)) (σ := (S : ℤ)) (d := ((2 * v : ℕ) : ℤ)) (by omega) hwt_e F]
      exact Finsupp.mem_support_iff.mp he
    · right
      obtain ⟨e, he, heq_e⟩ := Finset.mem_image.mp h
      rw [Prod.mk.injEq] at heq_e
      have hwt_e : wt (-(R : ℤ)) (S : ℤ) (e.1, e.2) = ((3 * v : ℕ) : ℤ) := by
        simp only [wt]
        have h1 : (-ρ) * e.1 + σ * (e.2 : ℤ) = 3 * ((-ρ) * 16 + σ * 6) := by
          linear_combination ρ * heq_e.1 - σ * heq_e.2
        rw [hρ_eq, hσ_eq] at h1
        have hmul : (g0 : ℤ) * (-(R : ℤ) * e.1 + (S : ℤ) * e.2) = (g0 : ℤ) * ((3 * v : ℕ) : ℤ) := by
          push_cast; linear_combination h1 + 3 * (g0 : ℤ) * hv
        exact mul_left_cancel₀ (by omega) hmul
      refine ⟨e.2, mem_support_iff.mpr ?_, by omega⟩
      rw [topRow_coeff (ρ := -(R : ℤ)) (σ := (S : ℤ)) (d := ((3 * v : ℕ) : ℤ)) (by omega) hwt_e G]
      exact Finsupp.mem_support_iff.mp he
  obtain ⟨f, a, b, hf_deg, ha, hb, hF_eq, hG_eq, hf_low, hf_grid⟩ :=
    common_face_grid_pq (p := 2) (q := 3) (ρ := -(R : ℤ)) (σ := (S : ℤ)) (u := 16) (v := 6) (h := v)
      (by decide) (by decide) (by decide) (by decide) hdegF hdegG hcomm hv
      (topRow_grid (-(R : ℤ)) (S : ℤ) _ F) (topRow_grid (-(R : ℤ)) (S : ℤ) _ G) hother
  have hf_ne : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hFrow : RowAt (-(R : ℤ)) (S : ℤ) F (2 * v) (C a * f ^ 2) :=
    ⟨hFR, hF_eq, mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero 2 hf_ne)⟩
  have hGrow : RowAt (-(R : ℤ)) (S : ℤ) G (3 * v) (C b * f ^ 3) :=
    ⟨hGR, hG_eq, mul_ne_zero (C_ne_zero.mpr hb) (pow_ne_zero 3 hf_ne)⟩
  have htwo : ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y := by
    by_contra hone
    have hlow_b : ∃ j ∈ (C a * f ^ 2).support, j < 12 := by
      have htr : (C a * f ^ 2).rootMultiplicity 0 = 2 * f.rootMultiplicity 0 := by
        rw [rootMultiplicity_C_mul ha, rootMultiplicity_pow_6496 f hf_ne 0 2]
      refine ⟨(C a * f ^ 2).natTrailingDegree, natTrailingDegree_mem_support_of_ne_zero hFrow.nz, ?_⟩
      rw [← rootMultiplicity_eq_natTrailingDegree', htr]; omega
    have hone_b : ¬ ∃ x y : k, (C a * f ^ 2).IsRoot x ∧ (C a * f ^ 2).IsRoot y ∧ x ≠ y := by
      rintro ⟨x, y, hx, hy, hxy⟩
      have hx' : f.IsRoot x := by
        simp only [IsRoot, eval_mul, eval_C, eval_pow] at hx
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_left ha)
      have hy' : f.IsRoot y := by
        simp only [IsRoot, eval_mul, eval_C, eval_pow] at hy
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy).resolve_left ha)
      exact hone ⟨x, y, hx', hy', hxy⟩
    have hdeg_b : (C a * f ^ 2).natDegree = 12 := by rw [← hF_eq]; exact hdegF
    have hline_b : (-(R : ℤ)) * 32 + (S : ℤ) * ((12 : ℕ) : ℤ) = ((2 * v : ℕ) : ℤ) := by
      push_cast; linear_combination 2 * hv
    obtain ⟨n, hn⟩ := single_angle_neg (by omega) hFrow hline_b hdeg_b hlow_b hone_b
    apply hnoint n
    refine ⟨?_, ?_⟩
    · have : Slo * (R : ℤ) < (n * Rlo) * (R : ℤ) := by rw [hn] at hlt_lo_RS; linarith
      exact lt_of_mul_lt_mul_right this (by omega)
    · have : (n * Rhi) * (R : ℤ) < Shi * (R : ℤ) := by rw [hn] at hstrict_hi_RS; linarith
      exact lt_of_mul_lt_mul_right this (by omega)
  obtain ⟨x, y, hx, hy, hxy⟩ := htwo
  have ⟨hm_gt, hm_16, hm_6⟩ := corner_denominator_pq (l := 1) (p := 2) (d := v) (D := S - R)
    (a := 16) (b := 6) (by decide) (by omega) (by omega) hv_nat (by omega)
    (by simpa using hv) hFrow hf_deg hc hj hx hy hxy
  have hm_eq2 : v / Nat.gcd v (S - R) = 2 := by
    have h2 : v / Nat.gcd v (S - R) ∣ 2 := Nat.dvd_gcd hm_16 hm_6
    have hle := Nat.le_of_dvd (by decide) h2
    omega
  have hR_le6 : R ≤ 6 := by
    have hj0_mem : f.rootMultiplicity 0 ∈ f.support := row_ord_mem hf_ne
    obtain ⟨i0, hi0⟩ := hf_grid _ hj0_mem
    have hZ : (R : ℤ) ∣ (S : ℤ) * ((6 - f.rootMultiplicity 0 : ℕ) : ℤ) := by
      refine ⟨16 - i0, ?_⟩
      rw [Nat.cast_sub hf_low.le]
      linear_combination hv - hi0
    have hN : R ∣ S * (6 - f.rootMultiplicity 0) := by exact_mod_cast hZ
    have hdvd : R ∣ 6 - f.rootMultiplicity 0 := hcop_RS.dvd_of_dvd_mul_left hN
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  exact ⟨R, S, v, f, a, b, hR_pos, hRS_lt, hcop_RS, hR_le6, hstrict_hi_RS, hlt_lo_RS,
    hv_nat, hv, hm_eq2, hf_deg, hf_low, ha, hb, hFrow, hGrow, ⟨x, y, hx, hy, hxy⟩, hf_grid⟩

/-- Kills the `(9, 4)` lower corner on `(-2, 7)` via `(-2, 7) -> (-1, 3) -> (-19, 44)`. -/
private theorem kill_corner_9_4 {F G : L k} {c : k}
    (hFcap : capped (-2) 7 20 F) (hGcap : capped (-2) 7 30 G)
    (hFclear : ∀ e ∈ F.coeff.support, wt (-2) 7 e = 20 → 8 ≤ e.2)
    (hGclear : ∀ e ∈ G.coeff.support, wt (-2) 7 e = 30 → 12 ≤ e.2)
    (hFcorn : F.coeff (18, 8) ≠ 0) (hGcorn : G.coeff (27, 12) ≠ 0)
    (hc : c ≠ 0) (hj : jac F G = single (0, 0) c) : False := by
  have ⟨hF3, hG3⟩ := coprime_lower_sweep (p := 2) (q := 3) (i0 := 9) (j0 := 4)
    (Rhi := 2) (Shi := 7) (Rlo := 1) (Slo := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun n ⟨h1, h2⟩ => by omega)
    (by simpa using hFcap) (by simpa using hGcap)
    (fun e he hw => hFclear e he (by simpa using hw))
    (fun e he hw => hGclear e he (by simpa using hw))
    (by simpa using hFcorn) (by simpa using hGcorn) hc hj
  obtain ⟨γ, _, _, _, _, hrowF3, hrowG3, hFcorn3, hGcorn3, hFcl3, hGcl3, hj3⟩ :=
    integer_slope_shift (p := 2) (q := 3) (i0 := 9) (j0 := 4) (n := 3) (Rhi := 2) (Shi := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by simpa using hFcap) (by simpa using hGcap)
      hF3 hG3 (by simpa using hFcorn) (by simpa using hGcorn) hc hj
  have ⟨hF19, hG19⟩ := coprime_lower_sweep (p := 2) (q := 3) (i0 := 9) (j0 := 4)
    (Rhi := 1) (Shi := 3) (Rlo := 19) (Slo := 44) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun n ⟨h1, h2⟩ => by omega)
    (by simpa using hrowF3.cap) (by simpa using hrowG3.cap) hFcl3 hGcl3 hFcorn3 hGcorn3 hc hj3
  exact critical_stop_contra (p := 2) (q := 3) (d := 5) (R := 19) (S := 44)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa using hF19) (by simpa using hG19) hc hj3

/-- Kills the `(8, 3)` corner on `(-1, 6)` via `(-1, 6) -> (-1, 5) -> (-1, 4) -> (-1, 3) -> (-14, 39)`. -/
private theorem kill_corner_8_3 {F G : L k} {c : k}
    (hFcap : capped (-1) 6 20 F) (hGcap : capped (-1) 6 30 G)
    (hFclear : ∀ e ∈ F.coeff.support, wt (-1) 6 e = 20 → 6 ≤ e.2)
    (hGclear : ∀ e ∈ G.coeff.support, wt (-1) 6 e = 30 → 9 ≤ e.2)
    (hFcorn : F.coeff (16, 6) ≠ 0) (hGcorn : G.coeff (24, 9) ≠ 0)
    (hc : c ≠ 0) (hj : jac F G = single (0, 0) c) : False := by
  -- (-1, 6) -> (-1, 5)
  have ⟨hF5, hG5⟩ := coprime_lower_sweep (p := 2) (q := 3) (i0 := 8) (j0 := 3)
    (Rhi := 1) (Shi := 6) (Rlo := 1) (Slo := 5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun n ⟨h1, h2⟩ => by omega)
    (by simpa using hFcap) (by simpa using hGcap)
    (fun e he hw => hFclear e he (by simpa using hw))
    (fun e he hw => hGclear e he (by simpa using hw))
    (by simpa using hFcorn) (by simpa using hGcorn) hc hj
  obtain ⟨γ5, _, _, _, _, hrowF5, hrowG5, hFcorn5, hGcorn5, hFcl5, hGcl5, hj5⟩ :=
    integer_slope_shift (p := 2) (q := 3) (i0 := 8) (j0 := 3) (n := 5) (Rhi := 1) (Shi := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by simpa using hFcap) (by simpa using hGcap)
      hF5 hG5 (by simpa using hFcorn) (by simpa using hGcorn) hc hj
  -- (-1, 5) -> (-1, 4)
  have ⟨hF4, hG4⟩ := coprime_lower_sweep (p := 2) (q := 3) (i0 := 8) (j0 := 3)
    (Rhi := 1) (Shi := 5) (Rlo := 1) (Slo := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun n ⟨h1, h2⟩ => by omega)
    (by simpa using hrowF5.cap) (by simpa using hrowG5.cap) hFcl5 hGcl5 hFcorn5 hGcorn5 hc hj5
  obtain ⟨γ4, _, _, _, _, hrowF4, hrowG4, hFcorn4, hGcorn4, hFcl4, hGcl4, hj4⟩ :=
    integer_slope_shift (p := 2) (q := 3) (i0 := 8) (j0 := 3) (n := 4) (Rhi := 1) (Shi := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by simpa using hrowF5.cap) (by simpa using hrowG5.cap)
      hF4 hG4 hFcorn5 hGcorn5 hc hj5
  -- (-1, 4) -> (-1, 3)
  have ⟨hF3, hG3⟩ := coprime_lower_sweep (p := 2) (q := 3) (i0 := 8) (j0 := 3)
    (Rhi := 1) (Shi := 4) (Rlo := 1) (Slo := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun n ⟨h1, h2⟩ => by omega)
    (by simpa using hrowF4.cap) (by simpa using hrowG4.cap) hFcl4 hGcl4 hFcorn4 hGcorn4 hc hj4
  obtain ⟨γ3, _, _, _, _, hrowF3, hrowG3, hFcorn3, hGcorn3, hFcl3, hGcl3, hj3⟩ :=
    integer_slope_shift (p := 2) (q := 3) (i0 := 8) (j0 := 3) (n := 3) (Rhi := 1) (Shi := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by simpa using hrowF4.cap) (by simpa using hrowG4.cap)
      hF3 hG3 hFcorn4 hGcorn4 hc hj4
  -- (-1, 3) -> (-14, 39)
  have ⟨hF14, hG14⟩ := coprime_lower_sweep (p := 2) (q := 3) (i0 := 8) (j0 := 3)
    (Rhi := 1) (Shi := 3) (Rlo := 14) (Slo := 39) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun n ⟨h1, h2⟩ => by omega)
    (by simpa using hrowF3.cap) (by simpa using hrowG3.cap) hFcl3 hGcl3 hFcorn3 hGcorn3 hc hj3
  exact critical_stop_contra (p := 2) (q := 3) (d := 5) (R := 14) (S := 39)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa using hF14) (by simpa using hG14) hc hj3

/-- Kills the `(-2, 7)` face on `(F, G)` via explicit ODE classification of `2*f*w' - f'*w = f`. -/
private theorem kill_two_seven {F G : L k} {f : k[X]} {a b c : k}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hj : jac F G = single (0, 0) c)
    (hf_deg : f.natDegree = 6) (hf_low : f.rootMultiplicity 0 < 6)
    (hrowF : RowAt (-2) 7 F 20 (C a * f ^ 2))
    (hrowG : RowAt (-2) 7 G 30 (C b * f ^ 3))
    (htwo : ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y)
    (hgrid : ∀ j ∈ f.support, ∃ i : ℤ, (-2) * i + 7 * (j : ℤ) = 10) : False := by
  have hf_ne : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have heven : ∀ j ∈ f.support, j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 6 := by
    intro j hj
    have hle : j ≤ 6 := hf_deg ▸ le_natDegree_of_mem_supp j hj
    obtain ⟨i, hi⟩ := hgrid j hj
    omega
  let c6 : k := f.coeff 6
  have hc6_ne : c6 ≠ 0 := by
    dsimp only [c6]; rw [← hf_deg]; exact leadingCoeff_ne_zero.mpr hf_ne
  let f0 : k[X] := C c6⁻¹ * f
  let a4 : k := f0.coeff 4
  let a2 : k := f0.coeff 2
  let a0 : k := f0.coeff 0
  have hf0_eq : f0 = X ^ 6 + C a4 * X ^ 4 + C a2 * X ^ 2 + C a0 := by
    ext j
    have h6 : f0.coeff 6 = 1 := by
      dsimp only [f0]; rw [coeff_C_mul]; exact inv_mul_cancel₀ hc6_ne
    by_cases hj : j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 6
    · rcases hj with rfl | rfl | rfl | rfl
      · simp [a0]
      · simp [a2]
      · simp [a4]
      · simp [h6]
    · have hf0j : f0.coeff j = 0 := by
        dsimp only [f0]; rw [coeff_C_mul]
        have hfj : f.coeff j = 0 := by
          by_contra hne; exact hj (heven j (mem_support_iff.mpr hne))
        rw [hfj, mul_zero]
      rw [hf0j]
      simp only [Polynomial.coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]
      have h0 : j ≠ 0 := by omega
      have h2 : j ≠ 2 := by omega
      have h4 : j ≠ 4 := by omega
      have h6' : j ≠ 6 := by omega
      simp [h0, h2, h4, h6']
  have hf_eq_f0 : f = C c6 * f0 := by
    dsimp only [f0]; rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc6_ne, map_one, one_mul]
  obtain ⟨_, w, hw_ode, _⟩ := power_companion (p := 2) (d := 10) (D := 5) (ρ := -2) (σ := 7)
    (by decide) (by decide) (by decide) (by decide) hrowF hc hj
  obtain ⟨x, y, hx, hy, hxy⟩ := htwo
  have hw_bal := companion_balance hf_ne (by decide) (by norm_num : ((-2 : ℤ) : k) ≠ 0) hx hy hxy hw_ode
  rw [hf_deg] at hw_bal
  have hw_deg : w.natDegree = 3 := by omega
  let w0 : k[X] := C (-(5 : k) / 2) * w
  have hw0_deg : w0.natDegree = 3 := by
    dsimp only [w0]; rw [natDegree_C_mul (by norm_num), hw_deg]
  let w3 : k := w0.coeff 3
  let w2 : k := w0.coeff 2
  let w1 : k := w0.coeff 1
  let w0c : k := w0.coeff 0
  have hw0_eq : w0 = C w3 * X ^ 3 + C w2 * X ^ 2 + C w1 * X + C w0c := by
    ext j
    by_cases hj : j ≤ 3
    · interval_cases j <;> simp [w3, w2, w1, w0c]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      have h3 : j ≠ 3 := by omega
      have h2 : j ≠ 2 := by omega
      have h1 : j ≠ 1 := by omega
      have h0 : j ≠ 0 := by omega
      simp [h3, h2, h1, h0]
  have hode0 : (2 : k[X]) * f0 * w0.derivative - f0.derivative * w0 - f0 = 0 := by
    have hscale : C (-(1 : k) / 2) * C c6⁻¹ *
        (C ((10 : ℕ) : k) * f * w.derivative - C ((5 : ℕ) : k) * f.derivative * w - C ((-2 : ℤ) : k) * f) = 0 := by
      rw [sub_eq_zero.mpr hw_ode, mul_zero]
    have hder_w0 : w0.derivative = C (-(5 : k) / 2) * w.derivative := by
      dsimp only [w0]; rw [derivative_C_mul]
    have hder_f0 : f0.derivative = C c6⁻¹ * f.derivative := by
      dsimp only [f0]; rw [derivative_C_mul]
    rw [hder_w0, hder_f0]
    dsimp only [f0, w0]
    have h10 : (C ((10 : ℕ) : k) : k[X]) = 10 := by rw [Nat.cast_ofNat, map_ofNat]
    have h5 : (C ((5 : ℕ) : k) : k[X]) = 5 := by rw [Nat.cast_ofNat, map_ofNat]
    have hm2 : (C ((-2 : ℤ) : k) : k[X]) = -2 := by rw [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]
    have hhalf : (C (-(1 : k) / 2) : k[X]) * 2 = -1 := by
      rw [← map_ofNat C 2, ← C_mul, show -(1 : k) / 2 * 2 = -1 by norm_num, map_neg, map_one]
    have h52 : (C (-(5 : k) / 2) : k[X]) * 2 = -5 := by
      rw [← map_ofNat C 2, ← C_mul, show -(5 : k) / 2 * 2 = -5 by norm_num, map_neg, map_ofNat]
    rw [h10, h5, hm2] at hscale
    apply mul_left_cancel₀ (show (2 : k[X]) ≠ 0 by norm_num)
    linear_combination 2 * hscale + (2 * C c6⁻¹ * f * w.derivative) * h52 -
      (10 * C c6⁻¹ * f * w.derivative - 5 * C c6⁻¹ * f.derivative * w + 2 * C c6⁻¹ * f) * hhalf -
      (C c6⁻¹ * f.derivative * w) * h52
  have hexp : (2 : k[X]) * f0 * w0.derivative - f0.derivative * w0 - f0 =
      C (-2 * w2) * X ^ 7 +
      C (2 * a4 * w3 - 4 * w1 - 1) * X ^ 6 +
      C (-6 * w0c) * X ^ 5 +
      C (4 * a2 * w3 - 2 * a4 * w1 - a4) * X ^ 4 +
      C (2 * a2 * w2 - 4 * a4 * w0c) * X ^ 3 +
      C (6 * a0 * w3 - a2) * X ^ 2 +
      C (4 * a0 * w2 - 2 * a2 * w0c) * X +
      C (a0 * (2 * w1 - 1)) := by
    have hf0' : f0.derivative = (6 : k[X]) * X ^ 5 + C (4 * a4) * X ^ 3 + C (2 * a2) * X := by
      rw [hf0_eq]
      simp only [derivative_add, derivative_pow, derivative_mul, derivative_C, derivative_X,
        zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat, map_mul, map_ofNat]
      ring
    have hw0' : w0.derivative = C (3 * w3) * X ^ 2 + C (2 * w2) * X + C w1 := by
      rw [hw0_eq]
      simp only [derivative_add, derivative_pow, derivative_mul, derivative_C, derivative_X,
        zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat, map_mul, map_ofNat]
      ring
    rw [hf0', hw0', hf0_eq, hw0_eq]
    simp only [map_sub, map_mul, map_neg, map_ofNat, map_one]
    ring
  rw [hexp] at hode0
  have heq6 : 2 * a4 * w3 - 4 * w1 - 1 = 0 := by
    have h := congrArg (fun p : k[X] => p.coeff 6) hode0
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Polynomial.coeff_zero,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h
  have heq4 : 4 * a2 * w3 - 2 * a4 * w1 - a4 = 0 := by
    have h := congrArg (fun p : k[X] => p.coeff 4) hode0
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Polynomial.coeff_zero,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h
  have heq2 : 6 * a0 * w3 - a2 = 0 := by
    have h := congrArg (fun p : k[X] => p.coeff 2) hode0
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Polynomial.coeff_zero,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h
  have heq0 : a0 * (2 * w1 - 1) = 0 := by
    have h := congrArg (fun p : k[X] => p.coeff 0) hode0
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Polynomial.coeff_zero,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h
  have hrowF_row : topRow (-2) 7 20 F = C a * f ^ 2 := by simpa using hrowF.row
  have hrowG_row : topRow (-2) 7 30 G = C b * f ^ 3 := by simpa using hrowG.row
  by_cases ha0 : a0 = 0
  · -- Case 1: a0 = 0 => a2 = 0, f = C c6 * X^4 * (X^2 + C a4), lower corner (9, 4)
    have ha2 : a2 = 0 := by linear_combination -heq2 + 6 * w3 * ha0
    have ha4_ne : a4 ≠ 0 := by
      intro ha4
      have hf_mono : f = C c6 * X ^ 6 := by
        rw [hf_eq_f0, hf0_eq, ha4, ha2, ha0]; simp
      have hrm6 : f.rootMultiplicity 0 = 6 := by
        classical
        have hrmX : (X : k[X]).rootMultiplicity 0 = 1 := by
          simpa using rootMultiplicity_X_sub_C (R := k) (x := 0) (y := 0)
        rw [hf_mono, rootMultiplicity_C_mul hc6_ne, rootMultiplicity_pow_6496 X X_ne_zero 0 6, hrmX, mul_one]
      omega
    have hf_form : f = C c6 * X ^ 4 * (X ^ 2 + C a4) := by
      rw [hf_eq_f0, hf0_eq, ha2, ha0]; simp only [map_zero, zero_mul, add_zero]; ring
    have hF_form : C a * f ^ 2 = C (a * c6 ^ 2) * X ^ 8 * (X ^ 2 + C a4) ^ 2 := by
      rw [hf_form]; simp only [map_mul, map_pow]; ring
    have hG_form : C b * f ^ 3 = C (b * c6 ^ 3) * X ^ 12 * (X ^ 2 + C a4) ^ 3 := by
      rw [hf_form]; simp only [map_mul, map_pow]; ring
    have hFclear : ∀ e ∈ F.coeff.support, wt (-2) 7 e = 20 → 8 ≤ e.2 := by
      intro e he hwt
      have hc_nz := Finsupp.mem_support_iff.mp he
      have h1 := topRow_coeff (ρ := -2) (σ := 7) (d := 20) (by decide) hwt F
      rw [hrowF_row, hF_form] at h1
      have hne : (C (a * c6 ^ 2) * X ^ 8 * (X ^ 2 + C a4) ^ 2).coeff e.2 ≠ 0 := h1.symm ▸ hc_nz
      by_contra hlt
      have h0 : (X ^ 8 * (C (a * c6 ^ 2) * (X ^ 2 + C a4) ^ 2)).coeff e.2 = 0 := by
        rw [coeff_X_pow_mul', ite_eq_right (by omega)]
      apply hne
      convert h0 using 2; ring
    have hGclear : ∀ e ∈ G.coeff.support, wt (-2) 7 e = 30 → 12 ≤ e.2 := by
      intro e he hwt
      have hc_nz := Finsupp.mem_support_iff.mp he
      have h1 := topRow_coeff (ρ := -2) (σ := 7) (d := 30) (by decide) hwt G
      rw [hrowG_row, hG_form] at h1
      have hne : (C (b * c6 ^ 3) * X ^ 12 * (X ^ 2 + C a4) ^ 3).coeff e.2 ≠ 0 := h1.symm ▸ hc_nz
      by_contra hlt
      have h0 : (X ^ 12 * (C (b * c6 ^ 3) * (X ^ 2 + C a4) ^ 3)).coeff e.2 = 0 := by
        rw [coeff_X_pow_mul', ite_eq_right (by omega)]
      apply hne
      convert h0 using 2; ring
    have hFcorn : F.coeff (18, 8) ≠ 0 := by
      have h1 := topRow_coeff (ρ := -2) (σ := 7) (d := 20) (by decide)
        (i := 18) (j := 8) (by decide) F
      rw [hrowF_row, hF_form] at h1
      rw [← h1]
      have hval : (C (a * c6 ^ 2) * X ^ 8 * (X ^ 2 + C a4) ^ 2).coeff 8 = a * c6 ^ 2 * a4 ^ 2 := by
        have hmul : C (a * c6 ^ 2) * X ^ 8 * (X ^ 2 + C a4) ^ 2 =
            X ^ 8 * (C (a * c6 ^ 2) * (X ^ 2 + C a4) ^ 2) := by ring
        rw [hmul, coeff_X_pow_mul', ite_eq_left (le_refl 8), Nat.sub_self, coeff_C_mul,
          Polynomial.coeff_zero_eq_eval_zero]
        simp
      rw [hval]
      exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hc6_ne)) (pow_ne_zero 2 ha4_ne)
    have hGcorn : G.coeff (27, 12) ≠ 0 := by
      have h1 := topRow_coeff (ρ := -2) (σ := 7) (d := 30) (by decide)
        (i := 27) (j := 12) (by decide) G
      rw [hrowG_row, hG_form] at h1
      rw [← h1]
      have hval : (C (b * c6 ^ 3) * X ^ 12 * (X ^ 2 + C a4) ^ 3).coeff 12 = b * c6 ^ 3 * a4 ^ 3 := by
        have hmul : C (b * c6 ^ 3) * X ^ 12 * (X ^ 2 + C a4) ^ 3 =
            X ^ 12 * (C (b * c6 ^ 3) * (X ^ 2 + C a4) ^ 3) := by ring
        rw [hmul, coeff_X_pow_mul', ite_eq_left (le_refl 12), Nat.sub_self, coeff_C_mul,
          Polynomial.coeff_zero_eq_eval_zero]
        simp
      rw [hval]
      exact mul_ne_zero (mul_ne_zero hb (pow_ne_zero 3 hc6_ne)) (pow_ne_zero 3 ha4_ne)
    exact kill_corner_9_4 hrowF.cap hrowG.cap hFclear hGclear hFcorn hGcorn hc hj
  · -- Case 2: a0 ≠ 0 => f = C c6 * (X^2 - C u)^3, ramify 2 + shiftMap 6 r => corner (8, 3)
    have hw1_eq : 2 * w1 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_left ha0)
    have ha4w3 : 2 * a4 * w3 = 3 := by linear_combination heq6 + 2 * hw1_eq
    have ha4_ne : a4 ≠ 0 := by intro h; rw [h] at ha4w3; norm_num at ha4w3
    have hw3_ne : w3 ≠ 0 := by intro h; rw [h] at ha4w3; norm_num at ha4w3
    let u : k := -(a4 / 3)
    have hu_ne : u ≠ 0 := by
      dsimp only [u]; exact neg_ne_zero.mpr (div_ne_zero ha4_ne (by norm_num))
    have ha4_u : a4 = -3 * u := by dsimp only [u]; field_simp
    have ha2_u : a2 = 3 * u ^ 2 := by
      have h1 : 2 * a2 * w3 = a4 := by linear_combination (1 / 2 : k) * heq4 + (1 / 2 : k) * a4 * hw1_eq
      have h2 : 3 * a2 = a4 ^ 2 := by
        apply mul_right_cancel₀ hw3_ne
        linear_combination (3 / 2 : k) * h1 - (1 / 2 : k) * a4 * ha4w3
      rw [ha4_u] at h2
      linear_combination (1 / 3 : k) * h2
    have ha0_u : a0 = -u ^ 3 := by
      have h2 : 6 * a0 * w3 = a2 := by linear_combination heq2
      have h3 : 9 * a0 = a2 * a4 := by
        apply mul_right_cancel₀ hw3_ne
        calc 9 * a0 * w3 = (3 / 2 : k) * (6 * a0 * w3) := by ring
          _ = (3 / 2 : k) * a2 := by rw [h2]
          _ = a2 * ((1 / 2 : k) * (2 * a4 * w3)) := by rw [ha4w3]; ring
          _ = a2 * a4 * w3 := by ring
      rw [ha4_u, ha2_u] at h3
      linear_combination (1 / 9 : k) * h3
    have hf0_cube : f0 = (X ^ 2 - C u) ^ 3 := by
      rw [hf0_eq, ha4_u, ha2_u, ha0_u]
      simp only [map_neg, map_mul, map_pow, map_ofNat]
      ring
    obtain ⟨r, hr_sq⟩ := exists_sqrt_6496 u
    have hr_ne : r ≠ 0 := by intro h; rw [h, zero_pow (by decide)] at hr_sq; exact hu_ne hr_sq.symm
    have h2r_ne : 2 * r ≠ 0 := mul_ne_zero (by norm_num) hr_ne
    have hf_fact : f = C c6 * (X - C r) ^ 3 * (X + C r) ^ 3 := by
      rw [hf_eq_f0, hf0_cube, ← hr_sq]
      simp only [map_pow]
      ring
    -- Apply ramify 2
    let Fr : L k := ramify 2 F
    let Gr : L k := ramify 2 G
    obtain ⟨hjr, hcr_ne⟩ := ramify_unit (F := F) (G := G) (l := 2) (by decide) hc hj
    have hFr_cap : capped (-1) 6 20 Fr := by
      have hcap2 := hrowF.cap.ramified 2
      intro e he
      have h := hcap2 e he
      simp only [wt] at h ⊢
      push_cast at h
      linarith
    have hGr_cap : capped (-1) 6 30 Gr := by
      have hcap2 := hrowG.cap.ramified 2
      intro e he
      have h := hcap2 e he
      simp only [wt] at h ⊢
      push_cast at h
      linarith
    have hFr_top : topRow (-1) 6 20 Fr = C (a * c6 ^ 2) * (X - C r) ^ 6 * (X + C r) ^ 6 := by
      have h1 := topRow_ramify (k := k) (by decide : 0 < 2) (-2) 7 20 F
      have h2 : topRow (-1) 6 20 Fr = topRow (-2) 12 40 Fr := by
        unfold topRow
        apply Finsupp.sum_congr
        intro e _
        have heq : wt (-1) 6 e = 20 ↔ wt (-2) 12 e = 40 := by simp only [wt]; omega
        simp only [heq]
      rw [h2, show (40 : ℤ) = (2 : ℕ) * (20 : ℤ) by decide,
        show (12 : ℤ) = (2 : ℕ) * (7 : ℤ) + ((2 : ℕ) - 1 : ℤ) * (-2 : ℤ) by decide,
        h1, hrowF_row, hf_fact]
      simp only [map_mul, map_pow]; ring
    have hGr_top : topRow (-1) 6 30 Gr = C (b * c6 ^ 3) * (X - C r) ^ 9 * (X + C r) ^ 9 := by
      have h1 := topRow_ramify (k := k) (by decide : 0 < 2) (-2) 7 30 G
      have h2 : topRow (-1) 6 30 Gr = topRow (-2) 12 60 Gr := by
        unfold topRow
        apply Finsupp.sum_congr
        intro e _
        have heq : wt (-1) 6 e = 30 ↔ wt (-2) 12 e = 60 := by simp only [wt]; omega
        simp only [heq]
      rw [h2, show (60 : ℤ) = (2 : ℕ) * (30 : ℤ) by decide,
        show (12 : ℤ) = (2 : ℕ) * (7 : ℤ) + ((2 : ℕ) - 1 : ℤ) * (-2 : ℤ) by decide,
        h1, hrowG_row, hf_fact]
      simp only [map_mul, map_pow]; ring
    have hXadd_ne : (X : k[X]) + C r ≠ 0 := by
      intro h; have := congrArg (Polynomial.eval 0) h; simp [hr_ne] at this
    have hFr_row : RowAt (-1) 6 Fr 20 (C (a * c6 ^ 2) * (X - C r) ^ 6 * (X + C r) ^ 6) :=
      ⟨hFr_cap, hFr_top, mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero ha (pow_ne_zero 2 hc6_ne)))
        (pow_ne_zero 6 (X_sub_C_ne_zero r))) (pow_ne_zero 6 hXadd_ne)⟩
    have hGr_row : RowAt (-1) 6 Gr 30 (C (b * c6 ^ 3) * (X - C r) ^ 9 * (X + C r) ^ 9) :=
      ⟨hGr_cap, hGr_top, mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero hb (pow_ne_zero 3 hc6_ne)))
        (pow_ne_zero 9 (X_sub_C_ne_zero r))) (pow_ne_zero 9 hXadd_ne)⟩
    -- Apply shiftMap 6 r
    let Fs : L k := shiftMap 6 r Fr
    let Gs : L k := shiftMap 6 r Gr
    have hjs : jac Fs Gs = single (0, 0) (((2 : ℕ) : k) * c) := by
      dsimp only [Fs, Gs]; rw [shiftMap_jac, hjr, shiftMap_constant]
    have hFs_row0 := shiftMap_self_row r hFr_row
    have hGs_row0 := shiftMap_self_row r hGr_row
    have hFs_comp : (C (a * c6 ^ 2) * (X - C r) ^ 6 * (X + C r) ^ 6).comp (X + C r) =
        C (a * c6 ^ 2) * X ^ 6 * (X + C (2 * r)) ^ 6 := by
      simp only [mul_comp, C_comp, pow_comp, sub_comp, add_comp, X_comp, add_sub_cancel_right,
        map_mul, map_ofNat]
      ring
    have hGs_comp : (C (b * c6 ^ 3) * (X - C r) ^ 9 * (X + C r) ^ 9).comp (X + C r) =
        C (b * c6 ^ 3) * X ^ 9 * (X + C (2 * r)) ^ 9 := by
      simp only [mul_comp, C_comp, pow_comp, sub_comp, add_comp, X_comp, add_sub_cancel_right,
        map_mul, map_ofNat]
      ring
    rw [hFs_comp] at hFs_row0
    rw [hGs_comp] at hGs_row0
    have hFs_row_eq : topRow (-1) 6 20 Fs = C (a * c6 ^ 2) * X ^ 6 * (X + C (2 * r)) ^ 6 := by
      simpa using hFs_row0.row
    have hGs_row_eq : topRow (-1) 6 30 Gs = C (b * c6 ^ 3) * X ^ 9 * (X + C (2 * r)) ^ 9 := by
      simpa using hGs_row0.row
    have hFs_clear : ∀ e ∈ Fs.coeff.support, wt (-1) 6 e = 20 → 6 ≤ e.2 := by
      intro e he hwt
      have hc_nz := Finsupp.mem_support_iff.mp he
      have h1 := topRow_coeff (ρ := -1) (σ := 6) (d := 20) (by decide) hwt Fs
      rw [hFs_row_eq] at h1
      have hne : (C (a * c6 ^ 2) * X ^ 6 * (X + C (2 * r)) ^ 6).coeff e.2 ≠ 0 := h1.symm ▸ hc_nz
      by_contra hlt
      have h0 : (X ^ 6 * (C (a * c6 ^ 2) * (X + C (2 * r)) ^ 6)).coeff e.2 = 0 := by
        rw [coeff_X_pow_mul', ite_eq_right (by omega)]
      apply hne; convert h0 using 2; ring
    have hGs_clear : ∀ e ∈ Gs.coeff.support, wt (-1) 6 e = 30 → 9 ≤ e.2 := by
      intro e he hwt
      have hc_nz := Finsupp.mem_support_iff.mp he
      have h1 := topRow_coeff (ρ := -1) (σ := 6) (d := 30) (by decide) hwt Gs
      rw [hGs_row_eq] at h1
      have hne : (C (b * c6 ^ 3) * X ^ 9 * (X + C (2 * r)) ^ 9).coeff e.2 ≠ 0 := h1.symm ▸ hc_nz
      by_contra hlt
      have h0 : (X ^ 9 * (C (b * c6 ^ 3) * (X + C (2 * r)) ^ 9)).coeff e.2 = 0 := by
        rw [coeff_X_pow_mul', ite_eq_right (by omega)]
      apply hne; convert h0 using 2; ring
    have hFs_corn : Fs.coeff (16, 6) ≠ 0 := by
      have h1 := topRow_coeff (ρ := -1) (σ := 6) (d := 20) (by decide)
        (i := 16) (j := 6) (by decide) Fs
      rw [hFs_row_eq] at h1
      rw [← h1]
      have hval : (C (a * c6 ^ 2) * X ^ 6 * (X + C (2 * r)) ^ 6).coeff 6 =
          a * c6 ^ 2 * (2 * r) ^ 6 := by
        have hmul : C (a * c6 ^ 2) * X ^ 6 * (X + C (2 * r)) ^ 6 =
            X ^ 6 * (C (a * c6 ^ 2) * (X + C (2 * r)) ^ 6) := by ring
        rw [hmul, coeff_X_pow_mul', ite_eq_left (le_refl 6), Nat.sub_self, coeff_C_mul,
          Polynomial.coeff_zero_eq_eval_zero]
        simp
      rw [hval]
      exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hc6_ne)) (pow_ne_zero 6 h2r_ne)
    have hGs_corn : Gs.coeff (24, 9) ≠ 0 := by
      have h1 := topRow_coeff (ρ := -1) (σ := 6) (d := 30) (by decide)
        (i := 24) (j := 9) (by decide) Gs
      rw [hGs_row_eq] at h1
      rw [← h1]
      have hval : (C (b * c6 ^ 3) * X ^ 9 * (X + C (2 * r)) ^ 9).coeff 9 =
          b * c6 ^ 3 * (2 * r) ^ 9 := by
        have hmul : C (b * c6 ^ 3) * X ^ 9 * (X + C (2 * r)) ^ 9 =
            X ^ 9 * (C (b * c6 ^ 3) * (X + C (2 * r)) ^ 9) := by ring
        rw [hmul, coeff_X_pow_mul', ite_eq_left (le_refl 9), Nat.sub_self, coeff_C_mul,
          Polynomial.coeff_zero_eq_eval_zero]
        simp
      rw [hval]
      exact mul_ne_zero (mul_ne_zero hb (pow_ne_zero 3 hc6_ne)) (pow_ne_zero 9 h2r_ne)
    exact kill_corner_8_3 hFs_row0.cap hGs_row0.cap hFs_clear hGs_clear hFs_corn hGs_corn hcr_ne hjs

/-- Sweeps `(-1, 4)` to `(-1, 3)` on `(F2, G2)` (killing `(-2, 7)`), then shifts at `(-1, 3)`
to obtain `(F3, G3)` with monomial `(-1, 3)` faces and `capped 1 (-3) 0`. -/
private theorem step_to_neg_one_three {F2 G2 : L k} {aP aQ α c : k}
    (haP : aP ≠ 0) (haQ : aQ ≠ 0) (hα : α ≠ 0) (hc : c ≠ 0)
    (hj2 : jac F2 G2 = single (0, 0) c)
    (hlowP : capped 1 (-3) 0 F2) (hlowQ : capped 1 (-3) 0 G2)
    (hrowP4 : RowAt (-1) 4 F2 16 (C aP * (X + C α) ^ 4 * X ^ 12))
    (hrowQ4 : RowAt (-1) 4 G2 24 (C aQ * (X + C α) ^ 6 * X ^ 18)) :
    ∃ (F3 G3 : L k) (a3 b3 : k), a3 ≠ 0 ∧ b3 ≠ 0 ∧
      capped 1 (-3) 0 F3 ∧ capped 1 (-3) 0 G3 ∧
      RowAt (-1) 3 F3 4 (C a3 * X ^ 12) ∧ RowAt (-1) 3 G3 6 (C b3 * X ^ 18) ∧
      jac F3 G3 = single (0, 0) c := by
  have hrowP4_eq : topRow (-1) 4 16 F2 = C aP * (X + C α) ^ 4 * X ^ 12 := by simpa using hrowP4.row
  have hrowQ4_eq : topRow (-1) 4 24 G2 = C aQ * (X + C α) ^ 6 * X ^ 18 := by simpa using hrowQ4.row
  have hFclear : ∀ e ∈ F2.coeff.support, wt (-1) 4 e = 16 → 12 ≤ e.2 := by
    intro e he hwt
    have hc_nz := Finsupp.mem_support_iff.mp he
    have h1 := topRow_coeff (ρ := -1) (σ := 4) (d := 16) (by decide) hwt F2
    rw [hrowP4_eq] at h1
    have hne : (C aP * (X + C α) ^ 4 * X ^ 12).coeff e.2 ≠ 0 := h1.symm ▸ hc_nz
    by_contra hlt
    have h0 : (X ^ 12 * (C aP * (X + C α) ^ 4)).coeff e.2 = 0 := by
      rw [coeff_X_pow_mul', ite_eq_right (by omega)]
    apply hne; convert h0 using 2; ring
  have hGclear : ∀ e ∈ G2.coeff.support, wt (-1) 4 e = 24 → 18 ≤ e.2 := by
    intro e he hwt
    have hc_nz := Finsupp.mem_support_iff.mp he
    have h1 := topRow_coeff (ρ := -1) (σ := 4) (d := 24) (by decide) hwt G2
    rw [hrowQ4_eq] at h1
    have hne : (C aQ * (X + C α) ^ 6 * X ^ 18).coeff e.2 ≠ 0 := h1.symm ▸ hc_nz
    by_contra hlt
    have h0 : (X ^ 18 * (C aQ * (X + C α) ^ 6)).coeff e.2 = 0 := by
      rw [coeff_X_pow_mul', ite_eq_right (by omega)]
    apply hne; convert h0 using 2; ring
  have hFcorn : F2.coeff (32, 12) ≠ 0 := by
    have h1 := topRow_coeff (ρ := -1) (σ := 4) (d := 16) (by decide)
      (i := 32) (j := 12) (by decide) F2
    rw [hrowP4_eq] at h1
    rw [← h1]
    have hval : (C aP * (X + C α) ^ 4 * X ^ 12).coeff 12 = aP * α ^ 4 := by
      have hmul : C aP * (X + C α) ^ 4 * X ^ 12 = X ^ 12 * (C aP * (X + C α) ^ 4) := by ring
      rw [hmul, coeff_X_pow_mul', ite_eq_left (le_refl 12), Nat.sub_self, coeff_C_mul,
        Polynomial.coeff_zero_eq_eval_zero]
      simp
    rw [hval]
    exact mul_ne_zero haP (pow_ne_zero 4 hα)
  have hGcorn : G2.coeff (48, 18) ≠ 0 := by
    have h1 := topRow_coeff (ρ := -1) (σ := 4) (d := 24) (by decide)
      (i := 48) (j := 18) (by decide) G2
    rw [hrowQ4_eq] at h1
    rw [← h1]
    have hval : (C aQ * (X + C α) ^ 6 * X ^ 18).coeff 18 = aQ * α ^ 6 := by
      have hmul : C aQ * (X + C α) ^ 6 * X ^ 18 = X ^ 18 * (C aQ * (X + C α) ^ 6) := by ring
      rw [hmul, coeff_X_pow_mul', ite_eq_left (le_refl 18), Nat.sub_self, coeff_C_mul,
        Polynomial.coeff_zero_eq_eval_zero]
      simp
    rw [hval]
    exact mul_ne_zero haQ (pow_ne_zero 6 hα)
  have ⟨hF3, hG3⟩ : capped (-1) 3 4 F2 ∧ capped (-1) 3 6 G2 := by
    rcases sweep_16_6 (Rhi := 1) (Shi := 4) (Rlo := 1) (Slo := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun n ⟨h1, h2⟩ => by omega)
        (by simpa using hrowP4.cap) (by simpa using hrowQ4.cap)
        (fun e he hw => hFclear e he (by simpa using hw))
        (fun e he hw => hGclear e he (by simpa using hw))
        hFcorn hGcorn hc hj2 with done | ⟨R, S, v, f, a, b, hR_pos, hRS_lt, hcop, _, hlt4, hgt3,
          hv_pos, hv_eq, hm2, hf_deg, hf_low, ha_ne, hb_ne, hrowF, hrowG, htwo, hgrid⟩
    · exact ⟨by simpa using done.1, by simpa using done.2⟩
    · exfalso
      -- v / gcd(v, S - R) = 2 implies v | 2*(S - R); with 3*R < S < 4*R this forces (R, S) = (2, 7)!
      have hv_dvd : v ∣ 2 * (S - R) := by
        have h1 : v = 2 * Nat.gcd v (S - R) := by
          have := (Nat.mul_div_cancel' (Nat.gcd_dvd_left v (S - R))).symm
          rw [hm2, mul_comm] at this; exact this
        rw [h1]
        exact Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_right v (S - R))
      obtain ⟨t, ht⟩ := hv_dvd
      have ht_pos : 0 < t := by
        by_contra! h0; rw [show t = 0 by omega, mul_zero] at ht; omega
      have ht_eq1 : t = 1 := by
        by_contra hne
        have h2 : 2 ≤ t := by omega
        have hle : 2 * v ≤ 2 * (S - R) := by
          have := Nat.mul_le_mul_left v h2; linarith
        omega
      rw [ht_eq1, mul_one] at ht
      have h2S7R : 2 * S = 7 * R := by omega
      have hR_eq2 : R = 2 := by
        have h2R : 2 ∣ R := (by decide : Nat.Coprime 2 7).dvd_of_dvd_mul_left ⟨S, h2S7R.symm⟩
        have hR2 : R ∣ 2 := hcop.dvd_of_dvd_mul_right ⟨7, by linarith⟩
        exact Nat.dvd_antisymm hR2 h2R
      have hS_eq7 : S = 7 := by omega
      have hv_eq10 : v = 10 := by omega
      subst hR_eq2; subst hS_eq7; subst hv_eq10
      exact kill_two_seven ha_ne hb_ne hc hj2 hf_deg hf_low
        (by simpa using hrowF) (by simpa using hrowG) htwo
        (fun j hj => by simpa using hgrid j hj)
  -- At (-1, 3): deg 12 and 18, single root γ, shiftMap 3 γ
  have hdegF3 : (topRow (-1) 3 4 F2).natDegree = 12 :=
    neg_cut_degree (Rhi := 1) (Shi := 4) (ρ := 1) (σ := 3) (i0 := 32) (j0 := 12)
      (by decide) (by decide) (by simpa using hrowP4.cap) hFcorn
  have hdegG3 : (topRow (-1) 3 6 G2).natDegree = 18 :=
    neg_cut_degree (Rhi := 1) (Shi := 4) (ρ := 1) (σ := 3) (i0 := 48) (j0 := 18)
      (by decide) (by decide) (by simpa using hrowQ4.cap) hGcorn
  have hcomm3 := row_commute_pq (p := 2) (q := 3) (ρ := -1) (σ := 3) (d := 2)
    (by decide) (by decide) (by decide) (by decide) (by simpa using hF3) (by simpa using hG3) hj2
  obtain ⟨f, a0, b0, hf_deg, ha0, hb0, hF3_eq, hG3_eq⟩ :=
    face_root_pq (p := 2) (q := 3) (v := 6) (by decide) (by decide) (by decide) (by decide)
      hdegF3 hdegG3 (by simpa using hcomm3)
  have hf_ne : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hrowF3 : RowAt (-1) 3 F2 4 (C a0 * f ^ 2) :=
    ⟨hF3, hF3_eq, mul_ne_zero (C_ne_zero.mpr ha0) (pow_ne_zero 2 hf_ne)⟩
  have hrowG3 : RowAt (-1) 3 G2 6 (C b0 * f ^ 3) :=
    ⟨hG3, hG3_eq, mul_ne_zero (C_ne_zero.mpr hb0) (pow_ne_zero 3 hf_ne)⟩
  have hone3 : ¬ ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y := by
    rintro ⟨x, y, hx, hy, hxy⟩
    have ⟨hm_gt, _, _⟩ := corner_denominator_pq (l := 1) (p := 2) (d := 2) (D := 2)
      (a := 16) (b := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hrowF3 hf_deg hc hj2 hx hy hxy
    norm_num at hm_gt
  obtain ⟨γ, hγ_ord⟩ := single_order hf_ne hf_deg hone3
  obtain ⟨s0, hs0_ne, hf_form⟩ := poly_eq_C_mul_pow_of_rootMult_6496 hf_ne hf_deg hγ_ord
  let F3 : L k := shiftMap 3 γ F2
  let G3 : L k := shiftMap 3 γ G2
  have hF3_low : capped 1 (-3) 0 F3 := shiftMap_preserves_capped_below (K := 3) (N := 3) (by decide) γ hlowP
  have hG3_low : capped 1 (-3) 0 G3 := shiftMap_preserves_capped_below (K := 3) (N := 3) (by decide) γ hlowQ
  have hF3_row := shiftMap_self_row γ hrowF3
  have hG3_row := shiftMap_self_row γ hrowG3
  have hf_comp : f.comp (X + C γ) = C s0 * X ^ 6 := by
    rw [hf_form, mul_comp, C_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
  have hFp_comp : (C a0 * f ^ 2).comp (X + C γ) = C (a0 * s0 ^ 2) * X ^ 12 := by
    rw [mul_comp, C_comp, pow_comp, hf_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, ← pow_mul]
  have hGq_comp : (C b0 * f ^ 3).comp (X + C γ) = C (b0 * s0 ^ 3) * X ^ 18 := by
    rw [mul_comp, C_comp, pow_comp, hf_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, ← pow_mul]
  rw [hFp_comp] at hF3_row
  rw [hGq_comp] at hG3_row
  have hj3 : jac F3 G3 = single (0, 0) c := by
    dsimp only [F3, G3]; rw [shiftMap_jac, hj2, shiftMap_constant]
  exact ⟨F3, G3, a0 * s0 ^ 2, b0 * s0 ^ 3, mul_ne_zero ha0 (pow_ne_zero 2 hs0_ne),
    mul_ne_zero hb0 (pow_ne_zero 3 hs0_ne), hF3_low, hG3_low, hF3_row, hG3_row, hj3⟩

/-- From `(F3, G3)` with monomial `(-1, 3)` faces, sweeps to `(-4, 11)`, kills `r = 0` via `(-29, 79)`,
and produces `r ≠ 0` with `RowAt (-4) 11 F3 4 (C a3 * X^4 * (X^4 - C r)^2)` and `capped (-3) 8 2 F3`. -/
private theorem step_to_neg_four_eleven {F3 G3 : L k} {a3 b3 c : k}
    (ha3 : a3 ≠ 0) (hb3 : b3 ≠ 0) (hc : c ≠ 0) (hj3 : jac F3 G3 = single (0, 0) c)
    (hrowF3 : RowAt (-1) 3 F3 4 (C a3 * X ^ 12))
    (hrowG3 : RowAt (-1) 3 G3 6 (C b3 * X ^ 18)) :
    ∃ r : k, r ≠ 0 ∧
      RowAt (-4) 11 F3 4 (C a3 * X ^ 4 * (X ^ 4 - C r) ^ 2) ∧
      capped (-3) 8 2 F3 := by
  have hrowF3_eq : topRow (-1) 3 4 F3 = C a3 * X ^ 12 := by simpa using hrowF3.row
  have hrowG3_eq : topRow (-1) 3 6 G3 = C b3 * X ^ 18 := by simpa using hrowG3.row
  have hFclear3 : ∀ e ∈ F3.coeff.support, wt (-1) 3 e = 4 → 12 ≤ e.2 := by
    intro e he hwt
    have hc_nz := Finsupp.mem_support_iff.mp he
    have h1 := topRow_coeff (ρ := -1) (σ := 3) (d := 4) (by decide) hwt F3
    rw [hrowF3_eq] at h1
    have hne : (C a3 * X ^ 12).coeff e.2 ≠ 0 := h1.symm ▸ hc_nz
    rw [coeff_C_mul, coeff_X_pow] at hne
    by_contra hlt; rw [ite_eq_right (by omega), mul_zero] at hne; exact hne rfl
  have hGclear3 : ∀ e ∈ G3.coeff.support, wt (-1) 3 e = 6 → 18 ≤ e.2 := by
    intro e he hwt
    have hc_nz := Finsupp.mem_support_iff.mp he
    have h1 := topRow_coeff (ρ := -1) (σ := 3) (d := 6) (by decide) hwt G3
    rw [hrowG3_eq] at h1
    have hne : (C b3 * X ^ 18).coeff e.2 ≠ 0 := h1.symm ▸ hc_nz
    rw [coeff_C_mul, coeff_X_pow] at hne
    by_contra hlt; rw [ite_eq_right (by omega), mul_zero] at hne; exact hne rfl
  have hFcorn : F3.coeff (32, 12) ≠ 0 := by
    have h1 := topRow_coeff (ρ := -1) (σ := 3) (d := 4) (by decide) (i := 32) (j := 12) (by decide) F3
    rw [hrowF3_eq, coeff_C_mul, coeff_X_pow_self, mul_one] at h1
    exact h1.symm ▸ ha3
  have hGcorn : G3.coeff (48, 18) ≠ 0 := by
    have h1 := topRow_coeff (ρ := -1) (σ := 3) (d := 6) (by decide) (i := 48) (j := 18) (by decide) G3
    rw [hrowG3_eq, coeff_C_mul, coeff_X_pow_self, mul_one] at h1
    exact h1.symm ▸ hb3
  -- Sweep (-1, 3) -> (-4, 11)
  have ⟨hF4, hG4⟩ : capped (-4) 11 4 F3 ∧ capped (-4) 11 6 G3 := by
    rcases sweep_16_6 (Rhi := 1) (Shi := 3) (Rlo := 4) (Slo := 11)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun n ⟨h1, h2⟩ => by omega)
        (by simpa using hrowF3.cap) (by simpa using hrowG3.cap)
        (fun e he hw => hFclear3 e he (by simpa using hw))
        (fun e he hw => hGclear3 e he (by simpa using hw))
        hFcorn hGcorn hc hj3 with done | ⟨R, S, v, _, _, _, hR_pos, _, hcop, hR_le6, hlt3, hgt11,
          hv_pos, hv_eq, hm2, _⟩
    · exact ⟨by simpa using done.1, by simpa using done.2⟩
    · exfalso
      have hv_dvd : v ∣ 2 * (S - R) := by
        have h1 : v = 2 * Nat.gcd v (S - R) := by
          have := (Nat.mul_div_cancel' (Nat.gcd_dvd_left v (S - R))).symm
          rw [hm2, mul_comm] at this; exact this
        rw [h1]
        exact Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_right v (S - R))
      have hv_formula : v = 6 * S - 16 * R := by omega
      rw [hv_formula] at hv_dvd
      have hS_lt18 : S < 18 := by omega
      interval_cases R <;> interval_cases S <;> omega
  -- Analyze (-4, 11) face
  have hdegF4 : (topRow (-4) 11 4 F3).natDegree = 12 :=
    neg_cut_degree (Rhi := 1) (Shi := 3) (ρ := 4) (σ := 11) (i0 := 32) (j0 := 12)
      (by decide) (by decide) (by simpa using hrowF3.cap) hFcorn
  have hdegG4 : (topRow (-4) 11 6 G3).natDegree = 18 :=
    neg_cut_degree (Rhi := 1) (Shi := 3) (ρ := 4) (σ := 11) (i0 := 48) (j0 := 18)
      (by decide) (by decide) (by simpa using hrowG3.cap) hGcorn
  have hcomm4 := row_commute_pq (p := 2) (q := 3) (ρ := -4) (σ := 11) (d := 2)
    (by decide) (by decide) (by decide) (by decide) (by simpa using hF4) (by simpa using hG4) hj3
  obtain ⟨f, a4, b4, hf_deg, ha4, hb4, hF4_eq, hG4_eq⟩ :=
    face_root_pq (p := 2) (q := 3) (v := 6) (by decide) (by decide) (by decide) (by decide)
      hdegF4 hdegG4 (by simpa using hcomm4)
  have hf_ne : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hf_grid : ∀ j ∈ f.support, ∃ i : ℤ, (-4) * i + 11 * (j : ℤ) = 2 :=
    power_grid_pq (p := 2) (ρ := -4) (σ := 11) (u := 16) (v := 6) (h := 2)
      (by decide) ha4 hf_deg hF4_eq (by decide) (topRow_grid (-4) 11 4 F3)
  have hsupp4 : ∀ j ∈ f.support, j = 2 ∨ j = 6 := by
    intro j hj
    have hle : j ≤ 6 := hf_deg ▸ le_natDegree_of_mem_supp j hj
    obtain ⟨i, hi⟩ := hf_grid j hj
    omega
  let c6 : k := f.coeff 6
  have hc6_ne : c6 ≠ 0 := by dsimp only [c6]; rw [← hf_deg]; exact leadingCoeff_ne_zero.mpr hf_ne
  let r : k := -(f.coeff 2 / c6)
  have hf_form : f = C c6 * X ^ 2 * (X ^ 4 - C r) := by
    ext j
    by_cases hj : j = 2 ∨ j = 6
    · rcases hj with rfl | rfl
      · have hval : (C c6 * X ^ 2 * (X ^ 4 - C r)).coeff 2 = -(c6 * r) := by
          have : C c6 * X ^ 2 * (X ^ 4 - C r) = C c6 * X ^ 6 - C (c6 * r) * X ^ 2 := by
            simp only [map_mul]; ring
          rw [this]
          simp only [Polynomial.coeff_sub, coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, zero_sub]
        rw [hval]; dsimp only [r]; field_simp
      · have hval : (C c6 * X ^ 2 * (X ^ 4 - C r)).coeff 6 = c6 := by
          have : C c6 * X ^ 2 * (X ^ 4 - C r) = C c6 * X ^ 6 - C (c6 * r) * X ^ 2 := by
            simp only [map_mul]; ring
          rw [this]
          simp only [Polynomial.coeff_sub, coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, sub_zero]
        rw [hval]
    · have hfj : f.coeff j = 0 := by
        by_contra hne; exact hj (hsupp4 j (mem_support_iff.mpr hne))
      rw [hfj]
      have : C c6 * X ^ 2 * (X ^ 4 - C r) = C c6 * X ^ 6 - C (c6 * r) * X ^ 2 := by
        simp only [map_mul]; ring
      rw [this, Polynomial.coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
      have h2 : j ≠ 2 := by omega
      have h6 : j ≠ 6 := by omega
      simp [h2, h6]
  have ha4_eq : a4 * c6 ^ 2 = a3 := by
    have h1 := topRow_coeff (ρ := -4) (σ := 11) (d := 4) (by decide) (i := 32) (j := 12) (by decide) F3
    have h2 := topRow_coeff (ρ := -1) (σ := 3) (d := 4) (by decide) (i := 32) (j := 12) (by decide) F3
    rw [hrowF3_eq, coeff_C_mul, coeff_X_pow_self, mul_one] at h2
    rw [hF4_eq, hf_form] at h1
    have h12 : (C a4 * (C c6 * X ^ 2 * (X ^ 4 - C r)) ^ 2).coeff 12 = a4 * c6 ^ 2 := by
      have : C a4 * (C c6 * X ^ 2 * (X ^ 4 - C r)) ^ 2 =
          C (a4 * c6 ^ 2) * X ^ 12 - C (2 * a4 * c6 ^ 2 * r) * X ^ 8 +
          C (a4 * c6 ^ 2 * r ^ 2) * X ^ 4 := by
        simp only [map_mul, map_pow, map_ofNat]; ring
      rw [this]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, coeff_C_mul_X_pow, Nat.reduceEqDiff,
        ↓reduceIte, sub_zero, add_zero]
    rw [h12] at h1
    exact h1.trans h2.symm
  have hF4_form : C a4 * f ^ 2 = C a3 * X ^ 4 * (X ^ 4 - C r) ^ 2 := by
    rw [hf_form, ← ha4_eq]; simp only [map_mul, map_pow]; ring
  have hG4_form : C b4 * f ^ 3 = C (b4 * c6 ^ 3) * X ^ 6 * (X ^ 4 - C r) ^ 3 := by
    rw [hf_form]; simp only [map_mul, map_pow]; ring
  rw [hF4_form] at hF4_eq
  rw [hG4_form] at hG4_eq
  by_cases hr : r = 0
  · -- Subcase r = 0: monomial (-4, 11), sweep to (-29, 79) and critical_stop_contra!
    exfalso
    rw [hr, map_zero, sub_zero] at hF4_eq hG4_eq
    have hFclear4 : ∀ e ∈ F3.coeff.support, wt (-4) 11 e = 4 → 12 ≤ e.2 := by
      intro e he hwt
      have hc_nz := Finsupp.mem_support_iff.mp he
      have h1 := topRow_coeff (ρ := -4) (σ := 11) (d := 4) (by decide) hwt F3
      rw [hF4_eq] at h1
      have hne : (C a3 * X ^ 4 * (X ^ 4) ^ 2).coeff e.2 ≠ 0 := h1.symm ▸ hc_nz
      have hmono : C a3 * X ^ 4 * (X ^ 4) ^ 2 = C a3 * X ^ 12 := by ring
      rw [hmono, coeff_C_mul, coeff_X_pow] at hne
      by_contra hlt; rw [ite_eq_right (by omega), mul_zero] at hne; exact hne rfl
    have hGclear4 : ∀ e ∈ G3.coeff.support, wt (-4) 11 e = 6 → 18 ≤ e.2 := by
      intro e he hwt
      have hc_nz := Finsupp.mem_support_iff.mp he
      have h1 := topRow_coeff (ρ := -4) (σ := 11) (d := 6) (by decide) hwt G3
      rw [hG4_eq] at h1
      have hne : (C (b4 * c6 ^ 3) * X ^ 6 * (X ^ 4) ^ 3).coeff e.2 ≠ 0 := h1.symm ▸ hc_nz
      have hmono : C (b4 * c6 ^ 3) * X ^ 6 * (X ^ 4) ^ 3 = C (b4 * c6 ^ 3) * X ^ 18 := by ring
      rw [hmono, coeff_C_mul, coeff_X_pow] at hne
      by_contra hlt; rw [ite_eq_right (by omega), mul_zero] at hne; exact hne rfl
    have ⟨hF29, hG29⟩ : capped (-29) 79 20 F3 ∧ capped (-29) 79 30 G3 := by
      rcases sweep_16_6 (Rhi := 4) (Shi := 11) (Rlo := 29) (Slo := 79)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun n ⟨h1, h2⟩ => by omega)
          (by simpa using hF4) (by simpa using hG4)
          (fun e he hw => hFclear4 e he (by simpa using hw))
          (fun e he hw => hGclear4 e he (by simpa using hw))
          hFcorn hGcorn hc hj3 with done | ⟨R, S, _, _, _, _, _, _, _, hR_le6, hlt11, hgt79, _⟩
      · exact ⟨by simpa using done.1, by simpa using done.2⟩
      · exfalso; omega
    exact critical_stop_contra (p := 2) (q := 3) (d := 10) (R := 29) (S := 79)
      (by decide) (by decide) (by decide) (by decide)
      (by simpa using hF29) (by simpa using hG29) hc hj3
  · -- Subcase r ≠ 0: lower corner (10, 4) = 2*(5, 2), (15, 6) = 3*(5, 2), sweep (-4, 11) -> (-3, 8)!
    have hFclear52 : ∀ e ∈ F3.coeff.support, wt (-4) 11 e = 4 → 4 ≤ e.2 := by
      intro e he hwt
      have hc_nz := Finsupp.mem_support_iff.mp he
      have h1 := topRow_coeff (ρ := -4) (σ := 11) (d := 4) (by decide) hwt F3
      rw [hF4_eq] at h1
      have hne : (C a3 * X ^ 4 * (X ^ 4 - C r) ^ 2).coeff e.2 ≠ 0 := h1.symm ▸ hc_nz
      by_contra hlt
      have h0 : (X ^ 4 * (C a3 * (X ^ 4 - C r) ^ 2)).coeff e.2 = 0 := by
        rw [coeff_X_pow_mul', ite_eq_right (by omega)]
      apply hne; convert h0 using 2; ring
    have hGclear52 : ∀ e ∈ G3.coeff.support, wt (-4) 11 e = 6 → 6 ≤ e.2 := by
      intro e he hwt
      have hc_nz := Finsupp.mem_support_iff.mp he
      have h1 := topRow_coeff (ρ := -4) (σ := 11) (d := 6) (by decide) hwt G3
      rw [hG4_eq] at h1
      have hne : (C (b4 * c6 ^ 3) * X ^ 6 * (X ^ 4 - C r) ^ 3).coeff e.2 ≠ 0 := h1.symm ▸ hc_nz
      by_contra hlt
      have h0 : (X ^ 6 * (C (b4 * c6 ^ 3) * (X ^ 4 - C r) ^ 3)).coeff e.2 = 0 := by
        rw [coeff_X_pow_mul', ite_eq_right (by omega)]
      apply hne; convert h0 using 2; ring
    have hFcorn52 : F3.coeff (10, 4) ≠ 0 := by
      have h1 := topRow_coeff (ρ := -4) (σ := 11) (d := 4) (by decide) (i := 10) (j := 4) (by decide) F3
      rw [hF4_eq] at h1
      rw [← h1]
      have hval : (C a3 * X ^ 4 * (X ^ 4 - C r) ^ 2).coeff 4 = a3 * r ^ 2 := by
        have hmul : C a3 * X ^ 4 * (X ^ 4 - C r) ^ 2 = X ^ 4 * (C a3 * (X ^ 4 - C r) ^ 2) := by ring
        rw [hmul, coeff_X_pow_mul', ite_eq_left (le_refl 4), Nat.sub_self, coeff_C_mul,
          Polynomial.coeff_zero_eq_eval_zero]
        simp
      rw [hval]
      exact mul_ne_zero ha3 (pow_ne_zero 2 hr)
    have hGcorn52 : G3.coeff (15, 6) ≠ 0 := by
      have h1 := topRow_coeff (ρ := -4) (σ := 11) (d := 6) (by decide) (i := 15) (j := 6) (by decide) G3
      rw [hG4_eq] at h1
      rw [← h1]
      have hval : (C (b4 * c6 ^ 3) * X ^ 6 * (X ^ 4 - C r) ^ 3).coeff 6 = -(b4 * c6 ^ 3 * r ^ 3) := by
        have hmul : C (b4 * c6 ^ 3) * X ^ 6 * (X ^ 4 - C r) ^ 3 =
            X ^ 6 * (C (b4 * c6 ^ 3) * (X ^ 4 - C r) ^ 3) := by ring
        rw [hmul, coeff_X_pow_mul', ite_eq_left (le_refl 6), Nat.sub_self, coeff_C_mul,
          Polynomial.coeff_zero_eq_eval_zero]
        simp only [eval_pow, eval_sub, eval_X, eval_C, zero_pow (by decide : 4 ≠ 0), zero_sub]
        ring
      rw [hval]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hb4 (pow_ne_zero 3 hc6_ne)) (pow_ne_zero 3 hr))
    have ⟨hF38, _⟩ := coprime_lower_sweep (p := 2) (q := 3) (i0 := 5) (j0 := 2)
      (Rhi := 4) (Shi := 11) (Rlo := 3) (Slo := 8) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun n ⟨h1, h2⟩ => by omega)
      (by simpa using hF4) (by simpa using hG4)
      (fun e he hw => hFclear52 e he (by simpa using hw))
      (fun e he hw => hGclear52 e he (by simpa using hw))
      (by simpa using hFcorn52) (by simpa using hGcorn52) hc hj3
    have hrowF4_nz : C a3 * X ^ 4 * (X ^ 4 - C r) ^ 2 ≠ 0 := by
      rw [← hF4_eq]; exact ne_zero_of_natDegree_gt (n := 0) (by omega)
    exact ⟨r, hr, ⟨hF4, hF4_eq, hrowF4_nz⟩, by simpa using hF38⟩

end Sweep16_6

section Deg4Kill824

omit [CharZero k] [IsAlgClosed k] in
private theorem single_neg3_pow_eq (n : ℕ) (a : k) :
    (single (-3 * (n : ℤ)) a : L1 k) = a • ((single (-3 : ℤ) (1 : k) : L1 k) ^ n) := by
  rw [single_pow, one_pow, smul_single, smul_eq_mul, mul_one, nsmul_eq_mul]
  congr 1; ring

omit [IsAlgClosed k] in
private theorem deg4_PZ_eq (p3 p2 p1 p0 : L1 k) :
    let h : L1 k := single (-12 : ℤ) ((1 : k) / 4) * p3
    let lin : (L1 k)[X] := C (single (-3 : ℤ) 1) * X + C (-h)
    let A : L1 k := single (-6 : ℤ) ((1 : k) / 2) * p2 - single (-18 : ℤ) ((3 : k) / 16) * (p3 * p3)
    let B : L1 k := single (-27 : ℤ) ((1 : k) / 8) * (p3 * p3 * p3) -
        single (-15 : ℤ) ((1 : k) / 2) * (p2 * p3) + single (-3 : ℤ) 1 * p1
    let T : L1 k := single (-36 : ℤ) (-(3 : k) / 64) * (p3 * p3 * p3 * p3) +
        single (-24 : ℤ) ((1 : k) / 4) * (p2 * p3 * p3) -
        single (-12 : ℤ) ((1 : k) / 4) * (p2 * p2) -
        single (-12 : ℤ) ((1 : k) / 4) * (p1 * p3) + p0
    (C (single (12 : ℤ) 1) * X ^ 4 + C p3 * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0).comp lin =
      (X ^ 2 + C A) ^ 2 + C B * X + C T := by
  intro h lin A B T
  let y : L1 k := single (-3 : ℤ) (1 : k)
  let z : L1 k := single (3 : ℤ) (1 : k)
  have hzy : z * y = 1 := by
    dsimp only [z, y]; rw [L1_single_mul_single, add_neg_cancel, mul_one]; exact AddMonoidAlgebra.one_def.symm
  have hz4 : (single (12 : ℤ) (1 : k) : L1 k) = z ^ 4 := by
    dsimp only [z]; rw [single_pow, one_pow, nsmul_eq_mul]; rfl
  let u : L1 k := single (0 : ℤ) ((256 : k)⁻¹)
  have h256_L1 : (256 : L1 k) = single (0 : ℤ) (256 : k) := by
    simpa using (L1_single_zero_nat (k := k) 256).symm
  have hu : (256 : L1 k) * u = 1 := by
    dsimp only [u]
    rw [h256_L1, L1_single_mul_single, add_zero, mul_inv_cancel₀ (by norm_num)]
    exact AddMonoidAlgebra.one_def.symm
  have hsc : ∀ (n : ℕ) (a : k) (m : ℕ), a * (256 : k) = (m : k) →
      (single (-3 * (n : ℤ)) a : L1 k) = (m : L1 k) * u * y ^ n := by
    intro n a m hm
    rw [single_neg3_pow_eq n a, L1_smul_eq_single_mul]
    congr 1
    have ha : a = (m : k) * (256 : k)⁻¹ := by
      have h256 : (256 : k) ≠ 0 := by norm_num
      field_simp [h256]; exact hm
    dsimp only [u]
    rw [← L1_single_zero_nat m, L1_single_mul_single, add_zero, ha]
  have hh_eq : h = (64 : L1 k) * u * y ^ 4 * p3 := by
    dsimp only [h]; rw [show (-12 : ℤ) = -3 * (4 : ℕ) by decide, hsc 4 _ 64 (by norm_num)]; rfl
  have hA_eq : A = (128 : L1 k) * u * y ^ 2 * p2 - (48 : L1 k) * u * y ^ 6 * (p3 * p3) := by
    dsimp only [A]
    rw [show (-6 : ℤ) = -3 * (2 : ℕ) by decide, hsc 2 _ 128 (by norm_num),
      show (-18 : ℤ) = -3 * (6 : ℕ) by decide, hsc 6 _ 48 (by norm_num)]
    norm_cast
  have hB_eq : B = (32 : L1 k) * u * y ^ 9 * (p3 * p3 * p3) -
      (128 : L1 k) * u * y ^ 5 * (p2 * p3) + y * p1 := by
    dsimp only [B]
    rw [show (-27 : ℤ) = -3 * (9 : ℕ) by decide, hsc 9 _ 32 (by norm_num),
      show (-15 : ℤ) = -3 * (5 : ℕ) by decide, hsc 5 _ 128 (by norm_num)]
    norm_cast
  have hT_eq : T = -((12 : L1 k) * u * y ^ 12 * (p3 * p3 * p3 * p3)) +
      (64 : L1 k) * u * y ^ 8 * (p2 * p3 * p3) -
      (64 : L1 k) * u * y ^ 4 * (p2 * p2) -
      (64 : L1 k) * u * y ^ 4 * (p1 * p3) + p0 := by
    dsimp only [T]
    have hneg : (single (-36 : ℤ) (-(3 : k) / 64) : L1 k) = -single (-36 : ℤ) ((3 : k) / 64) := by
      rw [← single_neg]; congr 1; ring
    rw [hneg, show (-36 : ℤ) = -3 * (12 : ℕ) by decide, hsc 12 _ 12 (by norm_num),
      show (-24 : ℤ) = -3 * (8 : ℕ) by decide, hsc 8 _ 64 (by norm_num),
      show (-12 : ℤ) = -3 * (4 : ℕ) by decide, hsc 4 _ 64 (by norm_num)]
    norm_cast; ring
  have hCzy : C z * C y = (1 : (L1 k)[X]) := by rw [← map_mul, hzy, map_one]
  have hCu : (256 : (L1 k)[X]) * C u = 1 := by rw [← map_ofNat C 256, ← map_mul, hu, map_one]
  dsimp only [lin]
  rw [hz4, hh_eq, hA_eq, hB_eq, hT_eq]
  simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp, map_add, map_sub, map_mul, map_neg,
    map_pow, map_ofNat]
  -- Reduce z^4*y^4 = 1 and 256*u = 1
  have hz_y4 : C z ^ 4 * C y ^ 4 = (1 : (L1 k)[X]) := by rw [← mul_pow, hCzy, one_pow]
  apply mul_left_cancel₀ (show (256 : (L1 k)[X]) ≠ 0 by
    intro h0; have := congrArg (fun p => p.coeff 0) h0
    rw [Polynomial.coeff_ofNat_zero, Polynomial.coeff_zero, h256_L1] at this
    have h256 := congrArg (fun f : L1 k => f.coeff 0) this
    simp at h256)
  have hCu2 : (256 : (L1 k)[X]) * C u ^ 2 = C u := by linear_combination C u * hCu
  have hCu3 : (256 : (L1 k)[X]) * C u ^ 3 = C u ^ 2 := by linear_combination C u ^ 2 * hCu
  have hCu4 : (256 : (L1 k)[X]) * C u ^ 4 = C u ^ 3 := by linear_combination C u ^ 3 * hCu
  set Z := C z; set Y := C y; set U := C u
  set P3 := C p3; set P2 := C p2
  linear_combination
    (4294967296 * P3 ^ 4 * U ^ 4 * Y ^ 12 - 268435456 * P3 ^ 3 * U ^ 3 * X * Y ^ 9 +
     6291456 * P3 ^ 2 * U ^ 2 * X ^ 2 * Y ^ 6 - 65536 * P3 * U * X ^ 3 * Y ^ 3 +
     256 * X ^ 4) * hz_y4 +
    (-256 * P2 * X ^ 2 * Y ^ 2 - 256 * P3 * X ^ 3 * Y ^ 3) * hCu +
    (-16384 * P2 ^ 2 * Y ^ 4 + 16384 * P2 * P3 ^ 2 * Y ^ 8 - 3072 * P3 ^ 4 * Y ^ 12 +
     8192 * P3 ^ 3 * X * Y ^ 9 + 24576 * P3 ^ 2 * X ^ 2 * Y ^ 6) * hCu2 +
    (-196608 * P3 ^ 4 * Y ^ 12 - 1048576 * P3 ^ 3 * X * Y ^ 9) * hCu3 +
    (16777216 * P3 ^ 4 * Y ^ 12) * hCu4

omit [CharZero k] [IsAlgClosed k] in
private theorem deg4_QZ_eq (Q_L : (L1 k)[X]) (h : L1 k)
    (hQL_c6 : Q_L.coeff 6 = single (18 : ℤ) 1)
    (hQL_hi : ∀ i : ℕ, 6 < i → Q_L.coeff i = 0) :
    let Q_Z : (L1 k)[X] := Q_L.comp (C (single (-3 : ℤ) 1) * X + C (-h))
    Q_Z = X ^ 6 + C (Q_Z.coeff 5) * X ^ 5 + C (Q_Z.coeff 4) * X ^ 4 +
      C (Q_Z.coeff 3) * X ^ 3 + C (Q_Z.coeff 2) * X ^ 2 + C (Q_Z.coeff 1) * X + C (Q_Z.coeff 0) := by
  intro Q_Z
  let lin : (L1 k)[X] := C (single (-3 : ℤ) 1) * X + C (-h)
  have hQZ_def : Q_Z = Q_L.comp lin := rfl
  have hQL_eq : Q_L = C (single (18 : ℤ) 1) * X ^ 6 + C (Q_L.coeff 5) * X ^ 5 +
      C (Q_L.coeff 4) * X ^ 4 + C (Q_L.coeff 3) * X ^ 3 + C (Q_L.coeff 2) * X ^ 2 +
      C (Q_L.coeff 1) * X + C (Q_L.coeff 0) := by
    ext i
    by_cases hi : i ≤ 6
    · interval_cases i <;> simp [hQL_c6]
    · rw [hQL_hi i (by omega)]
      simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      have h6 : i ≠ 6 := by omega
      have h5 : i ≠ 5 := by omega
      have h4 : i ≠ 4 := by omega
      have h3 : i ≠ 3 := by omega
      have h2 : i ≠ 2 := by omega
      have h1 : i ≠ 1 := by omega
      have h0 : i ≠ 0 := by omega
      simp [h6, h5, h4, h3, h2, h1, h0]
  have hlin_deg : lin.natDegree ≤ 1 := by dsimp only [lin]; compute_degree!
  have hQZ_deg : Q_Z.natDegree ≤ 6 := by
    rw [hQZ_def]
    have hQL_deg : Q_L.natDegree ≤ 6 := natDegree_le_iff_coeff_eq_zero.mpr hQL_hi
    exact natDegree_comp_le.trans (by nlinarith)
  have hQZ_c6 : Q_Z.coeff 6 = 1 := by
    rw [hQZ_def, hQL_eq]
    simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp]
    have hdeg_lt : ∀ (m : ℕ) (u : L1 k), m < 6 → (C u * lin ^ m).coeff 6 = 0 := by
      intro m u hm
      apply coeff_eq_zero_of_natDegree_lt
      have h1 : (C u * lin ^ m).natDegree ≤ (C u).natDegree + (lin ^ m).natDegree := natDegree_mul_le
      have h2 : (lin ^ m).natDegree ≤ m * lin.natDegree := natDegree_pow_le
      simp only [natDegree_C, zero_add] at h1
      nlinarith
    have h5 : (C (Q_L.coeff 5) * lin ^ 5).coeff 6 = 0 := hdeg_lt 5 _ (by decide)
    have h4 : (C (Q_L.coeff 4) * lin ^ 4).coeff 6 = 0 := hdeg_lt 4 _ (by decide)
    have h3 : (C (Q_L.coeff 3) * lin ^ 3).coeff 6 = 0 := hdeg_lt 3 _ (by decide)
    have h2 : (C (Q_L.coeff 2) * lin ^ 2).coeff 6 = 0 := hdeg_lt 2 _ (by decide)
    have h1 : (C (Q_L.coeff 1) * lin).coeff 6 = 0 := by
      simpa [pow_one] using hdeg_lt 1 (Q_L.coeff 1) (by decide)
    have h0 : (C (Q_L.coeff 0)).coeff 6 = 0 := by simp
    simp only [Polynomial.coeff_add, h5, h4, h3, h2, h1, h0, add_zero]
    dsimp only [lin]
    have hpow6 : (C (single (-3 : ℤ) (1 : k)) * X + C (-h)) ^ 6 =
        C (single (-3 : ℤ) (1 : k) ^ 6) * X ^ 6 +
        ((C (single (-3 : ℤ) (1 : k)) * X + C (-h)) ^ 6 - C (single (-3 : ℤ) (1 : k) ^ 6) * X ^ 6) := by
      ring
    have hrem_deg : ((C (single (-3 : ℤ) (1 : k)) * X + C (-h)) ^ 6 -
        C (single (-3 : ℤ) (1 : k) ^ 6) * X ^ 6).natDegree ≤ 5 := by
      have : (C (single (-3 : ℤ) (1 : k)) * X + C (-h)) ^ 6 -
          C (single (-3 : ℤ) (1 : k) ^ 6) * X ^ 6 =
          C (6 * single (-3 : ℤ) (1 : k) ^ 5 * (-h)) * X ^ 5 +
          C (15 * single (-3 : ℤ) (1 : k) ^ 4 * (-h) ^ 2) * X ^ 4 +
          C (20 * single (-3 : ℤ) (1 : k) ^ 3 * (-h) ^ 3) * X ^ 3 +
          C (15 * single (-3 : ℤ) (1 : k) ^ 2 * (-h) ^ 4) * X ^ 2 +
          C (6 * single (-3 : ℤ) (1 : k) * (-h) ^ 5) * X + C ((-h) ^ 6) := by
        simp only [map_mul, map_pow, map_ofNat]; ring
      rw [this]; compute_degree!
    rw [hpow6, mul_add, Polynomial.coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hrem_deg (by decide)), mul_zero, add_zero,
      coeff_X_pow_self, mul_one, single_pow, L1_single_mul_single]
    rw [one_pow, mul_one, nsmul_eq_mul, show (18 : ℤ) + (6 : ℕ) * (-3 : ℤ) = 0 by decide]
    exact AddMonoidAlgebra.one_def.symm
  ext i
  by_cases hi : i ≤ 6
  · interval_cases i <;> simp [hQZ_c6]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp only [Polynomial.coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    have h6 : i ≠ 6 := by omega
    have h5 : i ≠ 5 := by omega
    have h4 : i ≠ 4 := by omega
    have h3 : i ≠ 3 := by omega
    have h2 : i ≠ 2 := by omega
    have h1 : i ≠ 1 := by omega
    have h0 : i ≠ 0 := by omega
    simp [h6, h5, h4, h3, h2, h1, h0]

/-- Pole-order contradiction via `realizeK 3` + `Z = Y^3*(X + h)` + `deg4_integrals`. -/
private theorem kill_deg4_8_24 {F3 G3 : L k} {a3 b3 r c : k}
    (ha3 : a3 ≠ 0) (hb3 : b3 ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0)
    (hj3 : jac F3 G3 = single (0, 0) c)
    (hlowP : capped 1 (-3) 0 F3) (hlowQ : capped 1 (-3) 0 G3)
    (hrowP3 : RowAt (-1) 3 F3 4 (C a3 * X ^ 12))
    (hrowQ3 : RowAt (-1) 3 G3 6 (C b3 * X ^ 18))
    (hrowP4 : RowAt (-4) 11 F3 4 (C a3 * X ^ 4 * (X ^ 4 - C r) ^ 2))
    (hcapP38 : capped (-3) 8 2 F3) : False := by
  obtain ⟨P0, hP0_ins, hP0_coeff⟩ := realizeK 3 F3 hlowP
  obtain ⟨Q0, hQ0_ins, hQ0_coeff⟩ := realizeK 3 G3 hlowQ
  have hjac0 : jac9 P0 Q0 = monomial 1 (C (-c)) :=
    realizeK_jac (K := 3) (by decide) hP0_ins hQ0_ins hj3
  have hrowP3_eq : topRow (-1) 3 4 F3 = C a3 * X ^ 12 := by simpa using hrowP3.row
  have hrowQ3_eq : topRow (-1) 3 6 G3 = C b3 * X ^ 18 := by simpa using hrowQ3.row
  have hrowP4_eq : topRow (-4) 11 4 F3 = C a3 * X ^ 4 * (X ^ 4 - C r) ^ 2 := by simpa using hrowP4.row
  -- Degree bounds and leading coefficients of P0 and Q0
  have hP0_hi : ∀ i : ℕ, 4 < i → P0.coeff i = 0 := by
    intro i hi; ext j
    rw [hP0_coeff, Polynomial.coeff_zero]
    by_contra hne
    have hle := hrowP3.cap _ (Finsupp.mem_support_iff.mpr hne)
    simp only [wt] at hle; omega
  have hQ0_hi : ∀ i : ℕ, 6 < i → Q0.coeff i = 0 := by
    intro i hi; ext j
    rw [hQ0_coeff, Polynomial.coeff_zero]
    by_contra hne
    have hle := hrowQ3.cap _ (Finsupp.mem_support_iff.mpr hne)
    simp only [wt] at hle; omega
  have hP0_c4 : P0.coeff 4 = monomial 12 a3 := by
    ext j
    rw [hP0_coeff, coeff_monomial]
    have hwt : wt (-1) 3 (3 * (j : ℤ) - 4, j) = 4 := by simp [wt]
    have h1 := topRow_coeff (ρ := -1) (σ := 3) (d := 4) (by decide) hwt F3
    rw [hrowP3_eq, coeff_C_mul, coeff_X_pow] at h1
    push_cast
    rw [← h1]
    by_cases hj : 12 = j
    · subst hj; simp
    · simp [Ne.symm hj]
  have hQ0_c6 : Q0.coeff 6 = monomial 18 b3 := by
    ext j
    rw [hQ0_coeff, coeff_monomial]
    have hwt : wt (-1) 3 (3 * (j : ℤ) - 6, j) = 6 := by simp [wt]
    have h1 := topRow_coeff (ρ := -1) (σ := 3) (d := 6) (by decide) hwt G3
    rw [hrowQ3_eq, coeff_C_mul, coeff_X_pow] at h1
    push_cast
    rw [← h1]
    by_cases hj : 18 = j
    · subst hj; simp
    · simp [Ne.symm hj]
  -- Support lower bounds and boundary values on P0.coeff 3, 2, 1, 0
  have hP0_c3_low : ∀ j : ℕ, j < 8 → (P0.coeff 3).coeff j = 0 := by
    intro j hj; rw [hP0_coeff]
    by_contra hne
    have hle := hrowP4.cap _ (Finsupp.mem_support_iff.mpr hne)
    simp only [wt] at hle; omega
  have hP0_c2_low : ∀ j : ℕ, j < 4 → (P0.coeff 2).coeff j = 0 := by
    intro j hj; rw [hP0_coeff]
    by_contra hne
    have hle := hrowP4.cap _ (Finsupp.mem_support_iff.mpr hne)
    simp only [wt] at hle; omega
  have hP0_c1_low : (P0.coeff 1).coeff 0 = 0 := by
    rw [hP0_coeff]
    by_contra hne
    have hle := hcapP38 _ (Finsupp.mem_support_iff.mpr hne)
    simp only [wt] at hle; omega
  have hP0_c3_8 : (P0.coeff 3).coeff 8 = -(2 * a3 * r) := by
    rw [hP0_coeff]
    have h1 := topRow_coeff (ρ := -4) (σ := 11) (d := 4) (by decide)
      (i := 3 * (8 : ℤ) - 3) (j := 8) (by decide) F3
    rw [hrowP4_eq] at h1
    rw [show (3 : ℕ) * ((8 : ℕ) : ℤ) - (3 : ℕ) = 3 * (8 : ℤ) - 3 by decide, ← h1]
    have hexp : C a3 * X ^ 4 * (X ^ 4 - C r) ^ 2 =
        C a3 * X ^ 12 - C (2 * a3 * r) * X ^ 8 + C (a3 * r ^ 2) * X ^ 4 := by
      simp only [map_mul, map_pow, map_ofNat]; ring
    rw [hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, coeff_C_mul_X_pow, Nat.reduceEqDiff,
      ↓reduceIte, zero_sub, add_zero]
  have hP0_c2_4 : (P0.coeff 2).coeff 4 = a3 * r ^ 2 := by
    rw [hP0_coeff]
    have h1 := topRow_coeff (ρ := -4) (σ := 11) (d := 4) (by decide)
      (i := 3 * (4 : ℤ) - 2) (j := 4) (by decide) F3
    rw [hrowP4_eq] at h1
    rw [show (3 : ℕ) * ((4 : ℕ) : ℤ) - (2 : ℕ) = 3 * (4 : ℤ) - 2 by decide, ← h1]
    have hexp : C a3 * X ^ 4 * (X ^ 4 - C r) ^ 2 =
        C a3 * X ^ 12 - C (2 * a3 * r) * X ^ 8 + C (a3 * r ^ 2) * X ^ 4 := by
      simp only [map_mul, map_pow, map_ofNat]; ring
    rw [hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, coeff_C_mul_X_pow, Nat.reduceEqDiff,
      ↓reduceIte, sub_zero, zero_add]
  -- Lift to (L1 k)[X] and rescale leading coefficients to Y^12 and Y^18
  let P_L : (L1 k)[X] := C (single (0 : ℤ) a3⁻¹) * liftL1 P0
  let Q_L : (L1 k)[X] := C (single (0 : ℤ) b3⁻¹) * liftL1 Q0
  let p3 : L1 k := P_L.coeff 3
  let p2 : L1 k := P_L.coeff 2
  let p1 : L1 k := P_L.coeff 1
  let p0 : L1 k := P_L.coeff 0
  have hPL_c4 : P_L.coeff 4 = single (12 : ℤ) 1 := by
    dsimp only [P_L]
    rw [coeff_C_mul, liftL1_coeff, hP0_c4, embedY_monomial, L1_single_mul_single, zero_add,
      inv_mul_cancel₀ ha3]
    rfl
  have hPL_eq : P_L = C (single (12 : ℤ) 1) * X ^ 4 + C p3 * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0 := by
    ext i
    by_cases hi : i ≤ 4
    · interval_cases i
      · simp [p0]
      · simp [p1]
      · simp [p2]
      · simp [p3]
      · simp [hPL_c4]
    · have h0 : P_L.coeff i = 0 := by
        dsimp only [P_L]
        rw [coeff_C_mul, liftL1_coeff, hP0_hi i (by omega), map_zero, mul_zero]
      rw [h0]
      simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      have h4 : i ≠ 4 := by omega
      have h3 : i ≠ 3 := by omega
      have h2 : i ≠ 2 := by omega
      have h1 : i ≠ 1 := by omega
      have h0' : i ≠ 0 := by omega
      simp [h4, h3, h2, h1, h0']
  have hQL_c6 : Q_L.coeff 6 = single (18 : ℤ) 1 := by
    dsimp only [Q_L]
    rw [coeff_C_mul, liftL1_coeff, hQ0_c6, embedY_monomial, L1_single_mul_single, zero_add,
      inv_mul_cancel₀ hb3]
    rfl
  have hQL_hi : ∀ i : ℕ, 6 < i → Q_L.coeff i = 0 := by
    intro i hi; dsimp only [Q_L]
    rw [coeff_C_mul, liftL1_coeff, hQ0_hi i hi, map_zero, mul_zero]
  -- Support lower bounds and boundary coefficients of p3, p2, p1, p0
  have hp_coeff : ∀ (i : ℕ) (n : ℤ), (P_L.coeff i).coeff n =
      if 0 ≤ n then a3⁻¹ * (P0.coeff i).coeff n.toNat else 0 := by
    intro i n
    dsimp only [P_L]
    rw [coeff_C_mul, liftL1_coeff, L1_single_mul_coeff, sub_zero, embedY_coeff]
    split_ifs <;> simp
  have hp3_low : L1Lower 8 p3 := by
    intro n hn; dsimp only [p3]; rw [hp_coeff]
    split_ifs with h0
    · rw [hP0_c3_low n.toNat (by omega), mul_zero]
    · rfl
  have hp2_low : L1Lower 4 p2 := by
    intro n hn; dsimp only [p2]; rw [hp_coeff]
    split_ifs with h0
    · rw [hP0_c2_low n.toNat (by omega), mul_zero]
    · rfl
  have hp1_low : L1Lower 1 p1 := by
    intro n hn; dsimp only [p1]; rw [hp_coeff]
    split_ifs with h0
    · have : n.toNat = 0 := by omega
      rw [this, hP0_c1_low, mul_zero]
    · rfl
  have hp0_low : L1Lower 0 p0 := by
    intro n hn; dsimp only [p0]; rw [hp_coeff, ite_eq_right (by omega)]
  have hp3_8 : p3.coeff 8 = -(2 * r) := by
    dsimp only [p3]; rw [hp_coeff, ite_eq_left (by decide), show (8 : ℤ).toNat = 8 by decide, hP0_c3_8]
    field_simp
  have hp2_4 : p2.coeff 4 = r ^ 2 := by
    dsimp only [p2]; rw [hp_coeff, ite_eq_left (by decide), show (4 : ℤ).toNat = 4 by decide, hP0_c2_4]
    field_simp
  -- Compute L1jac P_L Q_L
  let c0 : k := -c * a3⁻¹ * b3⁻¹
  have hc0_ne : c0 ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc) (inv_ne_zero ha3)) (inv_ne_zero hb3)
  have hjacL : L1jac P_L Q_L = C (single (0 : ℤ) c0) * X := by
    have hL0 : L1jac (liftL1 P0) (liftL1 Q0) = C (single (0 : ℤ) (-c)) * X := by
      rw [← liftL1_jac, hjac0, ← C_mul_X_pow_eq_monomial, pow_one, map_mul]
      have he : embedY (C (-c)) = single (0 : ℤ) (-c) := by
        rw [← monomial_zero_left, embedY_monomial]; rfl
      change Polynomial.map embedY (C (C (-c))) * Polynomial.map embedY X = C (single (0 : ℤ) (-c)) * X
      rw [Polynomial.map_C, Polynomial.map_X, he]
    dsimp only [P_L, Q_L]
    rw [L1jac, derivative_C_mul, derivative_C_mul, dYP_mul, dYP_mul, dYP_C, dYP_C]
    simp only [dY_single_zero, map_zero, zero_mul, zero_add]
    have hfac : C (single (0 : ℤ) a3⁻¹) * (liftL1 P0).derivative *
          (C (single (0 : ℤ) b3⁻¹) * dYP (liftL1 Q0)) -
        C (single (0 : ℤ) a3⁻¹) * dYP (liftL1 P0) *
          (C (single (0 : ℤ) b3⁻¹) * (liftL1 Q0).derivative) =
        C (single (0 : ℤ) a3⁻¹ * single (0 : ℤ) b3⁻¹) * L1jac (liftL1 P0) (liftL1 Q0) := by
      rw [L1jac, map_mul]; ring
    have hsc : (single (0 : ℤ) a3⁻¹ : L1 k) * single (0 : ℤ) b3⁻¹ * single (0 : ℤ) (-c) =
        single (0 : ℤ) c0 := by
      rw [L1_single_mul_single, L1_single_mul_single, add_zero, add_zero]
      congr 1; dsimp only [c0]; ring
    rw [hfac, hL0, ← mul_assoc, ← map_mul, hsc]
  -- Change variable X ↦ Y^(-3)*X - h where h = (1/4)*Y^(-12)*p3
  let h : L1 k := single (-12 : ℤ) ((1 : k) / 4) * p3
  let lin : (L1 k)[X] := C (single (-3 : ℤ) 1) * X + C (-h)
  let P_Z : (L1 k)[X] := P_L.comp lin
  let Q_Z : (L1 k)[X] := Q_L.comp lin
  have hjacZ : L1jac P_Z Q_Z = C (single (-6 : ℤ) c0) * X + C (single (-3 : ℤ) (-c0) * h) := by
    dsimp only [P_Z, Q_Z, lin]
    rw [L1jac_comp_linear, hjacL, mul_comp, C_comp, X_comp]
    have hl : C (single (-3 : ℤ) (1 : k)) * (C (single (0 : ℤ) c0) * (C (single (-3 : ℤ) 1) * X + C (-h))) =
        C (single (-3 : ℤ) (1 : k) * single (0 : ℤ) c0 * single (-3 : ℤ) 1) * X +
        C (single (-3 : ℤ) (1 : k) * single (0 : ℤ) c0 * (-h)) := by
      simp only [map_mul]; ring
    rw [hl]
    have h1 : (single (-3 : ℤ) (1 : k) : L1 k) * single (0 : ℤ) c0 * single (-3 : ℤ) 1 = single (-6 : ℤ) c0 := by
      rw [L1_single_mul_single, L1_single_mul_single]; congr 1; ring
    have h2 : (single (-3 : ℤ) (1 : k) : L1 k) * single (0 : ℤ) c0 * (-h) = single (-3 : ℤ) (-c0) * h := by
      rw [L1_single_mul_single, add_zero, one_mul, mul_neg, ← neg_mul, ← single_neg]
    rw [h1, h2]
  -- Compute A, B, T so that P_Z = (X^2 + C A)^2 + C B * X + C T
  let A : L1 k := single (-6 : ℤ) ((1 : k) / 2) * p2 - single (-18 : ℤ) ((3 : k) / 16) * (p3 * p3)
  let B : L1 k := single (-27 : ℤ) ((1 : k) / 8) * (p3 * p3 * p3) -
      single (-15 : ℤ) ((1 : k) / 2) * (p2 * p3) + single (-3 : ℤ) 1 * p1
  let T : L1 k := single (-36 : ℤ) (-(3 : k) / 64) * (p3 * p3 * p3 * p3) +
      single (-24 : ℤ) ((1 : k) / 4) * (p2 * p3 * p3) -
      single (-12 : ℤ) ((1 : k) / 4) * (p2 * p2) -
      single (-12 : ℤ) ((1 : k) / 4) * (p1 * p3) + p0
  have hPZ_eq : P_Z = (X ^ 2 + C A) ^ 2 + C B * X + C T := by
    dsimp only [P_Z, lin, h, A, B, T]; rw [hPL_eq]; exact deg4_PZ_eq p3 p2 p1 p0
  have hQZ_eq : Q_Z = X ^ 6 + C (Q_Z.coeff 5) * X ^ 5 + C (Q_Z.coeff 4) * X ^ 4 +
      C (Q_Z.coeff 3) * X ^ 3 + C (Q_Z.coeff 2) * X ^ 2 + C (Q_Z.coeff 1) * X + C (Q_Z.coeff 0) :=
    deg4_QZ_eq Q_L h hQL_c6 hQL_hi
  -- Support lower bounds on A, B, T and A.coeff (-2) = -r^2 / 4 ≠ 0
  have hp3_sq_low : L1Lower 16 (p3 * p3) := by simpa using hp3_low.mul hp3_low
  have hp3_cu_low : L1Lower 24 (p3 * p3 * p3) := by simpa using hp3_sq_low.mul hp3_low
  have hp3_4_low : L1Lower 32 (p3 * p3 * p3 * p3) := by simpa using hp3_cu_low.mul hp3_low
  have hp2p3_low : L1Lower 12 (p2 * p3) := by simpa using hp2_low.mul hp3_low
  have hp2p3_sq_low : L1Lower 20 (p2 * p3 * p3) := by simpa using hp2p3_low.mul hp3_low
  have hp2_sq_low : L1Lower 8 (p2 * p2) := by simpa using hp2_low.mul hp2_low
  have hp1p3_low : L1Lower 9 (p1 * p3) := by simpa using hp1_low.mul hp3_low
  have hA_low : L1Lower (-2) A := by
    dsimp only [A]
    have h1 : L1Lower (-2) (single (-6 : ℤ) ((1 : k) / 2) * p2) := by
      simpa using (L1Lower.single (m := -6) ((1 : k) / 2) le_rfl).mul hp2_low
    have h2 : L1Lower (-2) (single (-18 : ℤ) ((3 : k) / 16) * (p3 * p3)) := by
      simpa using (L1Lower.single (m := -18) ((3 : k) / 16) le_rfl).mul hp3_sq_low
    exact h1.sub h2
  have hA_m2 : A.coeff (-2) = -(r ^ 2 / 4) := by
    dsimp only [A]
    rw [L1_coeff_sub, L1_single_mul_coeff, L1_single_mul_coeff,
      show (-2 : ℤ) - -6 = 4 by decide, show (-2 : ℤ) - -18 = 16 by decide,
      hp2_4, show (16 : ℤ) = 8 + 8 by decide, hp3_low.mul_coeff_min hp3_low, hp3_8]
    ring
  have hA_m2_ne : A.coeff (-2) ≠ 0 := by
    rw [hA_m2]; exact neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hr) (by norm_num))
  have hB_low3 : L1Lower (-3) B := by
    dsimp only [B]
    have h1 : L1Lower (-3) (single (-27 : ℤ) ((1 : k) / 8) * (p3 * p3 * p3)) := by
      simpa using (L1Lower.single (m := -27) ((1 : k) / 8) le_rfl).mul hp3_cu_low
    have h2 : L1Lower (-3) (single (-15 : ℤ) ((1 : k) / 2) * (p2 * p3)) := by
      simpa using (L1Lower.single (m := -15) ((1 : k) / 2) le_rfl).mul hp2p3_low
    have h3 : L1Lower (-2) (single (-3 : ℤ) (1 : k) * p1) := by
      simpa using (L1Lower.single (m := -3) (1 : k) le_rfl).mul hp1_low
    exact (h1.sub h2).add (h3.mono (by decide))
  have hB_m3 : B.coeff (-3) = 0 := by
    dsimp only [B]
    have h3c : (p3 * p3 * p3).coeff 24 = (-(2 * r)) ^ 3 := by
      rw [show (24 : ℤ) = 16 + 8 by decide, hp3_sq_low.mul_coeff_min hp3_low,
        show (16 : ℤ) = 8 + 8 by decide, hp3_low.mul_coeff_min hp3_low, hp3_8]; ring
    have h23 : (p2 * p3).coeff 12 = r ^ 2 * -(2 * r) := by
      rw [show (12 : ℤ) = 4 + 8 by decide, hp2_low.mul_coeff_min hp3_low, hp2_4, hp3_8]
    rw [L1_coeff_add, L1_coeff_sub, L1_single_mul_coeff, L1_single_mul_coeff, L1_single_mul_coeff,
      show (-3 : ℤ) - -27 = 24 by decide, show (-3 : ℤ) - -15 = 12 by decide,
      show (-3 : ℤ) - -3 = 0 by decide, h3c, h23, hp1_low 0 (by decide)]
    ring
  have hB_low : L1Lower (-2) B := by simpa using hB_low3.step hB_m3
  have hT_low4 : L1Lower (-4) T := by
    dsimp only [T]
    have h1 : L1Lower (-4) (single (-36 : ℤ) (-(3 : k) / 64) * (p3 * p3 * p3 * p3)) := by
      simpa using (L1Lower.single (m := -36) (-(3 : k) / 64) le_rfl).mul hp3_4_low
    have h2 : L1Lower (-4) (single (-24 : ℤ) ((1 : k) / 4) * (p2 * p3 * p3)) := by
      simpa using (L1Lower.single (m := -24) ((1 : k) / 4) le_rfl).mul hp2p3_sq_low
    have h3 : L1Lower (-4) (single (-12 : ℤ) ((1 : k) / 4) * (p2 * p2)) := by
      simpa using (L1Lower.single (m := -12) ((1 : k) / 4) le_rfl).mul hp2_sq_low
    have h4 : L1Lower (-3) (single (-12 : ℤ) ((1 : k) / 4) * (p1 * p3)) := by
      simpa using (L1Lower.single (m := -12) ((1 : k) / 4) le_rfl).mul hp1p3_low
    exact (((h1.add h2).sub h3).sub (h4.mono (by decide))).add (hp0_low.mono (by decide))
  have hT_m4 : T.coeff (-4) = 0 := by
    dsimp only [T]
    have h34 : (p3 * p3 * p3 * p3).coeff 32 = (-(2 * r)) ^ 4 := by
      rw [show (32 : ℤ) = 24 + 8 by decide, hp3_cu_low.mul_coeff_min hp3_low,
        show (24 : ℤ) = 16 + 8 by decide, hp3_sq_low.mul_coeff_min hp3_low,
        show (16 : ℤ) = 8 + 8 by decide, hp3_low.mul_coeff_min hp3_low, hp3_8]; ring
    have h233 : (p2 * p3 * p3).coeff 20 = r ^ 2 * (-(2 * r)) ^ 2 := by
      rw [show (20 : ℤ) = 12 + 8 by decide, hp2p3_low.mul_coeff_min hp3_low,
        show (12 : ℤ) = 4 + 8 by decide, hp2_low.mul_coeff_min hp3_low, hp2_4, hp3_8]; ring
    have h22 : (p2 * p2).coeff 8 = (r ^ 2) ^ 2 := by
      rw [show (8 : ℤ) = 4 + 4 by decide, hp2_low.mul_coeff_min hp2_low, hp2_4]; ring
    rw [L1_coeff_add, L1_coeff_sub, L1_coeff_sub, L1_coeff_add,
      L1_single_mul_coeff, L1_single_mul_coeff, L1_single_mul_coeff, L1_single_mul_coeff,
      show (-4 : ℤ) - -36 = 32 by decide, show (-4 : ℤ) - -24 = 20 by decide,
      show (-4 : ℤ) - -12 = 8 by decide, h34, h233, h22,
      hp1p3_low 8 (by decide), hp0_low (-4) (by decide)]
    ring
  have hT_low : L1Lower (-3) T := by simpa using hT_low4.step hT_m4
  -- Apply deg4_integrals!
  rw [hPZ_eq, hQZ_eq] at hjacZ
  have hJcoeff : ∀ m : ℕ, 2 ≤ m →
      (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
        (X ^ 6 + C (Q_Z.coeff 5) * X ^ 5 + C (Q_Z.coeff 4) * X ^ 4 + C (Q_Z.coeff 3) * X ^ 3 +
         C (Q_Z.coeff 2) * X ^ 2 + C (Q_Z.coeff 1) * X + C (Q_Z.coeff 0))).coeff m = 0 := by
    intro m hm
    rw [hjacZ, Polynomial.coeff_add, coeff_C_mul_X, coeff_C]
    have h1 : m ≠ 1 := by omega
    have h0 : m ≠ 0 := by omega
    simp [h1, h0]
  have hJ1 : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
        (X ^ 6 + C (Q_Z.coeff 5) * X ^ 5 + C (Q_Z.coeff 4) * X ^ 4 + C (Q_Z.coeff 3) * X ^ 3 +
         C (Q_Z.coeff 2) * X ^ 2 + C (Q_Z.coeff 1) * X + C (Q_Z.coeff 0))).coeff 1 =
      single (-6 : ℤ) c0 := by
    rw [hjacZ, Polynomial.coeff_add, coeff_C_mul_X, coeff_C]; simp
  obtain ⟨c5, c4, c3, c2, c1, c0_int, _, _, _, _, _, _, hI2_eq, hI1_eq, _⟩ :=
    deg4_integrals (hJcoeff 8 (by decide)) (hJcoeff 7 (by decide)) (hJcoeff 6 (by decide))
      (hJcoeff 5 (by decide)) (hJcoeff 4 (by decide)) (hJcoeff 3 (by decide))
  rw [hJcoeff 2 (by decide)] at hI2_eq
  rw [hJ1] at hI1_eq
  have hdY_I2 : dY ((3 : k) • (B * T) + (2 * c1) • A + (2 * c2) • B +
      ((3 : k) / 2 * c3) • (A * A) + (3 * c3) • T +
      ((5 : k) / 4 * c5) • (A * A * A) + ((5 : k) / 2 * c5) • (A * T) +
      ((5 : k) / 8 * c5) • (B * B)) = 0 := neg_eq_zero.mp hI2_eq.symm
  obtain ⟨k2, hI2⟩ := (dY_eq_zero_iff _).mp hdY_I2
  -- Step 1: [Y^(-6)] of I2 = single 0 k2 gives c5 = 0
  have hAA_low : L1Lower (-4) (A * A) := by simpa using hA_low.mul hA_low
  have hBT_low : L1Lower (-5) (B * T) := by simpa using hB_low.mul hT_low
  have hAT_low : L1Lower (-5) (A * T) := by simpa using hA_low.mul hT_low
  have hBB_low : L1Lower (-4) (B * B) := by simpa using hB_low.mul hB_low
  have hc5_zero : c5 = 0 := by
    have h6 := congrArg (fun f : L1 k => f.coeff (-6)) hI2
    simp only [L1_coeff_add, L1_coeff_smul, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at h6
    rw [ite_eq_right (by decide), hBT_low (-6) (by decide), hA_low (-6) (by decide),
      hB_low (-6) (by decide), hAA_low (-6) (by decide), hT_low (-6) (by decide),
      hAT_low (-6) (by decide), hBB_low (-6) (by decide),
      show (-6 : ℤ) = (-4 : ℤ) + (-2 : ℤ) by decide, hAA_low.mul_coeff_min hA_low,
      show (-4 : ℤ) = (-2 : ℤ) + (-2 : ℤ) by decide, hA_low.mul_coeff_min hA_low] at h6
    have hmul : (5 : k) / 4 * c5 * (A.coeff (-2)) ^ 3 = 0 := by linear_combination h6
    have h54_ne : (5 : k) / 4 ≠ 0 := by norm_num
    have hA3_ne : (A.coeff (-2)) ^ 3 ≠ 0 := pow_ne_zero 3 hA_m2_ne
    have h1 := (mul_eq_zero.mp hmul).resolve_right hA3_ne
    exact (mul_eq_zero.mp h1).resolve_left h54_ne
  subst hc5_zero
  simp only [mul_zero, zero_smul, add_zero, sub_zero] at hI2 hI1_eq
  -- Step 2: [Y^(-5)] of I2 = single 0 k2 gives B_{-2} * T_{-3} = 0
  have hBT_zero : B.coeff (-2) * T.coeff (-3) = 0 := by
    have h5 := congrArg (fun f : L1 k => f.coeff (-5)) hI2
    simp only [L1_coeff_add, L1_coeff_smul, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at h5
    rw [ite_eq_right (by decide), hA_low (-5) (by decide), hB_low (-5) (by decide),
      hAA_low (-5) (by decide), hT_low (-5) (by decide),
      show (-5 : ℤ) = (-2 : ℤ) + (-3 : ℤ) by decide, hB_low.mul_coeff_min hT_low] at h5
    have h3 : (3 : k) * (B.coeff (-2) * T.coeff (-3)) = 0 := by linear_combination h5
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  -- Step 3: Integrate I1 from dY I1 = single (-6) c0
  obtain ⟨k1, hI1⟩ := dY_eq_single_neg (m := 5) (by decide) hI1_eq.symm
  -- [Y^(-6)] of I1 gives A_{-2} * B_{-2}^2 - T_{-3}^2 = 0
  have hAB_low : L1Lower (-4) (A * B) := by simpa using hA_low.mul hB_low
  have hAB2_eq_T2 : A.coeff (-2) * (B.coeff (-2)) ^ 2 = (T.coeff (-3)) ^ 2 := by
    have hABB : (A * B * B).coeff (-6) = A.coeff (-2) * B.coeff (-2) * B.coeff (-2) := by
      rw [show (-6 : ℤ) = (-4 : ℤ) + (-2 : ℤ) by decide, hAB_low.mul_coeff_min hB_low,
        show (-4 : ℤ) = (-2 : ℤ) + (-2 : ℤ) by decide, hA_low.mul_coeff_min hB_low]
    have hTT : (T * T).coeff (-6) = T.coeff (-3) * T.coeff (-3) := by
      rw [show (-6 : ℤ) = (-3 : ℤ) + (-3 : ℤ) by decide, hT_low.mul_coeff_min hT_low]
    have h6 := congrArg (fun f : L1 k => f.coeff (-6)) hI1
    simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at h6
    rw [ite_eq_right (by decide), ite_eq_right (by decide), hB_low (-6) (by decide),
      hT_low (-6) (by decide), hAB_low (-6) (by decide), hABB, hTT] at h6
    linear_combination (2 / 3 : k) * h6
  have hBm2 : B.coeff (-2) = 0 := by
    rcases mul_eq_zero.mp hBT_zero with hB0 | hT0
    · exact hB0
    · rw [hT0, zero_pow (by decide)] at hAB2_eq_T2
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hAB2_eq_T2).resolve_left hA_m2_ne)
  have hTm3 : T.coeff (-3) = 0 := by
    rw [hBm2, zero_pow (by decide), mul_zero] at hAB2_eq_T2
    exact eq_zero_of_pow_eq_zero hAB2_eq_T2.symm
  -- Step 4: Now B ≥ -1 and T ≥ -2, so I1 ≥ -4, contradicting I1.coeff (-5) = -c0 / 5 ≠ 0!
  have hB_low1 : L1Lower (-1) B := by simpa using hB_low.step hBm2
  have hT_low2 : L1Lower (-2) T := by simpa using hT_low.step hTm3
  have hI1_low4 : L1Lower (-4)
      (((3 : k) / 2) • (A * B * B) - ((3 : k) / 2) • (T * T) - c1 • B - (2 * c2) • T +
        ((3 : k) / 2 * c3) • (A * B)) := by
    have h1 : L1Lower (-4) (A * B * B) := by simpa using (hA_low.mul hB_low1).mul hB_low1
    have h2 : L1Lower (-4) (T * T) := by simpa using hT_low2.mul hT_low2
    have h3 : L1Lower (-3) (A * B) := by simpa using hA_low.mul hB_low1
    exact ((((h1.smul _).sub (h2.smul _)).sub ((hB_low1.mono (by decide)).smul _)).sub
      ((hT_low2.mono (by decide)).smul _)).add ((h3.mono (by decide)).smul _)
  have h5_zero : (single (-((5 : ℕ) : ℤ)) (-c0 / ((5 : ℕ) : k)) + single (0 : ℤ) k1 : L1 k).coeff (-5) = 0 := by
    rw [← hI1]; exact hI1_low4 (-5) (by decide)
  rw [L1_coeff_add, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply, ite_eq_left (by decide), ite_eq_right (by decide), add_zero, Nat.cast_ofNat] at h5_zero
  exact div_ne_zero (neg_ne_zero.mpr hc0_ne) (by norm_num) h5_zero

end Deg4Kill824

section Main824

/-- Main theorem excluding `(2, 3), (8, 24)` (`deg = (64, 96)`). -/
theorem exclude_8_24_23 {P Q : Plane k} (s0 : StandardPQ P Q 2 3 8 24) : False := by
  obtain ⟨P', Q', s, hcorner1, hQ_cap1, hQ_corner, hQ_supp⟩ := s0.diagonal_center
  obtain ⟨c, hc, hj⟩ := rotated_bracket (P := P') (Q := Q') s.jacobian
  obtain ⟨dx, dy, g, u, v, f, l, step, hg_root, _⟩ := s.record
  obtain ⟨hx, hy, hg⟩ := step_8_24 step
  change 8 - dx = 2 at hx; change 24 - dy = 0 at hy
  have hdy_le : dy ≤ 24 := l.bound
  have hdx : dx = 6 := by omega
  have hdy : dy = 24 := by omega
  subst hdx; subst hdy; subst hg
  obtain ⟨u_root, hu_ne, hu_rm⟩ := hg_root.resolve_left (by decide)
  have hrowP_emb : RowAt 4 (-1) (embed P') 16 (C u * f ^ 2) :=
    reweight (r := 4) (t := -1) (e := 16) (by decide) (by decide) (by simp [start]) (by simp [start]) l.face.left
  have hrowQ_emb : RowAt 4 (-1) (embed Q') 24 (C v * f ^ 3) :=
    reweight (r := 4) (t := -1) (e := 24) (by decide) (by decide) (by simp [start]) (by simp [start]) l.face.right
  obtain ⟨Rp, hRp_eq, hrowP_rot⟩ :=
    rotate_face_general (A := 1) (B := 4) (M := 4) (by decide) (by decide) (by decide) hrowP_emb
  obtain ⟨Rq, hRq_eq, hrowQ_rot⟩ :=
    rotate_face_general (A := 1) (B := 4) (M := 6) (by decide) (by decide) (by decide) hrowQ_emb
  let α : k := u_root ^ 4
  have hα_ne : α ≠ 0 := pow_ne_zero 4 hu_ne
  have hRp_ne : Rp ≠ 0 := by intro h; apply hrowP_emb.nz; rw [hRp_eq, h, zero_comp]
  have hRq_ne : Rq ≠ 0 := by intro h; apply hrowQ_emb.nz; rw [hRq_eq, h, zero_comp]
  have hf_deg : f.natDegree = 24 := l.face.degree
  have hRp_deg : Rp.natDegree = 12 := by
    have h1 := congrArg natDegree hRp_eq
    rw [natDegree_C_mul l.face.scaleP, natDegree_pow, hf_deg, natDegree_comp, natDegree_X_pow] at h1
    omega
  have hRq_deg : Rq.natDegree = 18 := by
    have h1 := congrArg natDegree hRq_eq
    rw [natDegree_C_mul l.face.scaleQ, natDegree_pow, hf_deg, natDegree_comp, natDegree_X_pow] at h1
    omega
  have hRp_rm : Rp.rootMultiplicity α = 12 := by
    have h1 : (C u * f ^ 2).rootMultiplicity u_root = 12 := by
      rw [rootMultiplicity_C_mul l.face.scaleP, rootMultiplicity_pow_6496 f l.face.root u_root 2, hu_rm]
    rw [hRp_eq, pullback_order hRp_ne hu_ne (by decide : 0 < 4)] at h1
    exact h1
  have hRq_rm : Rq.rootMultiplicity α = 18 := by
    have h1 : (C v * f ^ 3).rootMultiplicity u_root = 18 := by
      rw [rootMultiplicity_C_mul l.face.scaleQ, rootMultiplicity_pow_6496 f l.face.root u_root 3, hu_rm]
    rw [hRq_eq, pullback_order hRq_ne hu_ne (by decide : 0 < 4)] at h1
    exact h1
  obtain ⟨aP, haP_ne, hRp_form⟩ := poly_eq_C_mul_pow_of_rootMult_6496 hRp_ne hRp_deg hRp_rm
  obtain ⟨aQ, haQ_ne, hRq_form⟩ := poly_eq_C_mul_pow_of_rootMult_6496 hRq_ne hRq_deg hRq_rm
  have hmainP : RowAt (-1) 4 (rotated P') 16 (C aP * X ^ 4 * (X - C α) ^ 12) := by
    have h1 : X ^ 4 * Rp.comp (X ^ 1) = C aP * X ^ 4 * (X - C α) ^ 12 := by
      rw [pow_one, comp_X, hRp_form, ← mul_assoc, mul_comm (X ^ 4)]
    change RowAt (-1) 4 (rotated P') 16 _ at hrowP_rot
    rwa [h1] at hrowP_rot
  have hmainQ : RowAt (-1) 4 (rotated Q') 24 (C aQ * X ^ 6 * (X - C α) ^ 18) := by
    have h1 : X ^ 6 * Rq.comp (X ^ 1) = C aQ * X ^ 6 * (X - C α) ^ 18 := by
      rw [pow_one, comp_X, hRq_form, ← mul_assoc, mul_comm (X ^ 6)]
    change RowAt (-1) 4 (rotated Q') 24 _ at hrowQ_rot
    rwa [h1] at hrowQ_rot
  have hP_supp : ∀ e ∈ (rotated P').coeff.support, e.2 ≤ 16 := by
    intro e he
    rw [rotated_support] at he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    exact (s.left w hw).1
  have hmainP_deg : (C aP * X ^ 4 * (X - C α) ^ 12).natDegree = 16 := by
    have h1 : C aP * X ^ 4 ≠ 0 := mul_ne_zero (C_ne_zero.mpr haP_ne) (pow_ne_zero 4 X_ne_zero)
    rw [natDegree_mul h1 (pow_ne_zero 12 (X_sub_C_ne_zero α)),
      natDegree_C_mul haP_ne, natDegree_X_pow, natDegree_pow, natDegree_X_sub_C]
  have hdiv16 : ∀ m : ℕ, 16 ∣ (4 - 1) * m → 2 ∣ m → 2 * 8 ∣ m := fun m h16 _ =>
    (by decide : Nat.Coprime 16 3).dvd_of_dvd_mul_left h16
  obtain ⟨β, hcapP1, hcapQ1, hmainP1, _, _, hj1⟩ :=
    advance_to_three (p := 2) (q := 3) (a := 8) (A := 1) (B := 4) (d0 := 16)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hmainP hmainP_deg (by decide) (by simp [IsRoot]) (by simp [IsRoot]) hα_ne hdiv16
      hcorner1 hP_supp hQ_cap1 hQ_corner hQ_supp hc hj
  have hmainQ1 : RowAt (-1) 4 (shiftMap 2 β (rotated Q')) 24 (C aQ * X ^ 6 * (X - C α) ^ 18) :=
    shiftMap_preserves_neg_face (A := 1) (B := 4) (N := 2) (β := β) (by decide) (by decide) hmainQ
  -- Shift by shiftMap 4 α
  let F2 : L k := shiftMap 4 α (shiftMap 2 β (rotated P'))
  let G2 : L k := shiftMap 4 α (shiftMap 2 β (rotated Q'))
  have hlowP2 : capped 1 (-3) 0 F2 :=
    shiftMap_preserves_capped_below (K := 3) (N := 4) (by decide) α hcapP1
  have hlowQ2 : capped 1 (-3) 0 G2 :=
    shiftMap_preserves_capped_below (K := 3) (N := 4) (by decide) α hcapQ1
  have hrowP2 : RowAt (-1) 4 F2 16 (C aP * (X + C α) ^ 4 * X ^ 12) := by
    have h := shiftMap_self_row α hmainP1
    have hcP : (C aP * X ^ 4 * (X - C α) ^ 12).comp (X + C α) =
        C aP * (X + C α) ^ 4 * X ^ 12 := by
      simp only [mul_comp, C_comp, pow_comp, sub_comp, X_comp, add_sub_cancel_right]
    rwa [hcP] at h
  have hrowQ2 : RowAt (-1) 4 G2 24 (C aQ * (X + C α) ^ 6 * X ^ 18) := by
    have h := shiftMap_self_row α hmainQ1
    have hcQ : (C aQ * X ^ 6 * (X - C α) ^ 18).comp (X + C α) =
        C aQ * (X + C α) ^ 6 * X ^ 18 := by
      simp only [mul_comp, C_comp, pow_comp, sub_comp, X_comp, add_sub_cancel_right]
    rwa [hcQ] at h
  have hj2 : jac F2 G2 = single (0, 0) c := by
    dsimp only [F2, G2]; rw [shiftMap_jac, hj1, shiftMap_constant]
  obtain ⟨F3, G3, a3, b3, ha3, hb3, hlowP3, hlowQ3, hrowP3, hrowQ3, hj3⟩ :=
    step_to_neg_one_three haP_ne haQ_ne hα_ne hc hj2 hlowP2 hlowQ2 hrowP2 hrowQ2
  obtain ⟨r, hr, hrowP4, hcapP38⟩ :=
    step_to_neg_four_eleven ha3 hb3 hc hj3 hrowP3 hrowQ3
  exact kill_deg4_8_24 ha3 hb3 hr hc hj3 hlowP3 hlowQ3 hrowP3 hrowQ3 hrowP4 hcapP38

end Main824

end BlueWindowClass
