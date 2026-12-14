import Mathlib

noncomputable section

namespace Ms19FormalGraphProof

open MvPowerSeries

abbrev M := MvPowerSeries (Fin 2) ℂ
abbrev S := PowerSeries ℂ

private def ev (b : S) (g : M) : S :=
  MvPowerSeries.subst (![PowerSeries.X, b] : Fin 2 → S) g

private lemma hasSubst_ev {b : S} (hb : PowerSeries.constantCoeff b = 0) :
    MvPowerSeries.HasSubst (![PowerSeries.X, b] : Fin 2 → S) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => ?_
  fin_cases i
  · exact PowerSeries.constantCoeff_X
  · exact hb

private lemma coeff_unit_eq (n : ℕ) (f : S) :
    MvPowerSeries.coeff (Finsupp.single () n) f = PowerSeries.coeff n f := rfl

private lemma coeff_X_mul_eq (s : Fin 2) (f : M) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d ((MvPowerSeries.X s : M) * f) =
      if Finsupp.single s 1 ≤ d then MvPowerSeries.coeff (d - Finsupp.single s 1) f else 0 := by
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  split_ifs with h
  · rw [one_mul]
  · rfl

private lemma coeff_X_pow_eq (s : Fin 2) (k : ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d ((MvPowerSeries.X s : M) ^ k) =
      if d = Finsupp.single s k then 1 else 0 := by
  induction k generalizing d with
  | zero =>
    simp only [pow_zero, Finsupp.single_zero, MvPowerSeries.coeff_one]
  | succ k ih =>
    rw [pow_succ', coeff_X_mul_eq]
    by_cases hle : Finsupp.single s 1 ≤ d
    · simp only [hle, ite_true]
      rw [ih (d - Finsupp.single s 1)]
      have hiff : d - Finsupp.single s 1 = Finsupp.single s k ↔ d = Finsupp.single s (k + 1) := by
        constructor
        · intro heq
          have h1 := tsub_add_cancel_of_le hle
          rw [heq, ← Finsupp.single_add] at h1
          exact h1.symm
        · intro heq
          rw [heq, Finsupp.single_add]
          ext t
          simp
      simp [hiff]
    · rw [ite_eq_right (fun h => absurd h hle)]
      have hne : d ≠ Finsupp.single s (k + 1) := by
        intro heq
        apply hle
        rw [heq]
        intro t
        by_cases ht : t = s
        · subst ht; simp
        · simp [ht]
      rw [ite_eq_right (fun h => absurd h hne)]

private lemma coeff_mul_eq_zero_of_lt {f g : S} {k : ℕ}
    (hf : ∀ m < k, PowerSeries.coeff m f = 0)
    (hg : PowerSeries.constantCoeff g = 0) :
    ∀ m < k + 1, PowerSeries.coeff m (f * g) = 0 := by
  intro m hm
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun pq hpq => ?_
  have hsum : pq.1 + pq.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
  by_cases h2 : pq.2 = 0
  · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff, hg, mul_zero]
  · have h1 : pq.1 < k := by omega
    rw [hf pq.1 h1, zero_mul]

private lemma coeff_pow_eq_zero_of_lt {b : S} (hb : PowerSeries.constantCoeff b = 0) :
    ∀ j m : ℕ, m < j → PowerSeries.coeff m (b ^ j) = 0 := by
  intro j
  induction j with
  | zero => intro m hm; omega
  | succ j ih =>
    intro m hm
    rw [pow_succ]
    exact coeff_mul_eq_zero_of_lt ih hb m hm

private lemma coeff_X_pow_mul_eq (i n : ℕ) (f : S) :
    PowerSeries.coeff n ((PowerSeries.X : S) ^ i * f) =
      if i ≤ n then PowerSeries.coeff (n - i) f else 0 := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, ih n]
      split_ifs with h1 h2 h2
      · simp
      · omega
      · omega
      · rfl

private lemma coeff_pow_congr_of_le {b b' : S} {N : ℕ}
    (h : ∀ k ≤ N, PowerSeries.coeff k b = PowerSeries.coeff k b') :
    ∀ j m : ℕ, m ≤ N → PowerSeries.coeff m (b ^ j) = PowerSeries.coeff m (b' ^ j) := by
  intro j
  induction j with
  | zero => intro m _; simp
  | succ j ih =>
    intro m hm
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    have hsum : pq.1 + pq.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    rw [ih pq.1 (by omega), h pq.2 (by omega)]

private lemma coeff_pow_congr_of_lt {b b' : S} (hb : PowerSeries.constantCoeff b = 0)
    (hb' : PowerSeries.constantCoeff b' = 0) {n : ℕ}
    (h : ∀ k < n, PowerSeries.coeff k b = PowerSeries.coeff k b')
    {j : ℕ} (hj : 2 ≤ j) :
    PowerSeries.coeff n (b ^ j) = PowerSeries.coeff n (b' ^ j) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hj' : 1 ≤ j' := by omega
  rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun pq hpq => ?_
  have hsum : pq.1 + pq.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
  by_cases h1 : pq.1 = 0
  · rw [h1, coeff_pow_eq_zero_of_lt hb j' 0 (by omega),
      coeff_pow_eq_zero_of_lt hb' j' 0 (by omega), zero_mul, zero_mul]
  · by_cases h2 : pq.2 = 0
    · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff,
        hb, hb', mul_zero, mul_zero]
    · have hp1 : pq.1 ≤ n - 1 := by omega
      have hp2 : pq.2 < n := by omega
      have hle : ∀ k ≤ n - 1, PowerSeries.coeff k b = PowerSeries.coeff k b' :=
        fun k hk => h k (by omega)
      rw [coeff_pow_congr_of_le hle j' pq.1 hp1, h pq.2 hp2]

private lemma prod_fin2_subst (b : S) (d : Fin 2 →₀ ℕ) :
    (d.prod fun s k => (![PowerSeries.X, b] : Fin 2 → S) s ^ k) =
      (PowerSeries.X : S) ^ (d 0) * b ^ (d 1) := by
  have hsub : d.support ⊆ (Finset.univ : Finset (Fin 2)) := Finset.subset_univ _
  rw [Finsupp.prod, Finset.prod_subset hsub]
  · simp [Fin.prod_univ_two]
  · intro s _ hs
    have h0 : d s = 0 := Finsupp.notMem_support_iff.mp hs
    rw [h0, pow_zero]

private lemma coeff_ev_split_diff {R : M} (hR0 : MvPowerSeries.constantCoeff R = 0)
    {b b' : S} (hb : PowerSeries.constantCoeff b = 0) (hb' : PowerSeries.constantCoeff b' = 0)
    {n : ℕ} (h : ∀ k < n, PowerSeries.coeff k b = PowerSeries.coeff k b') :
    PowerSeries.coeff n (ev b R) -
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) R * PowerSeries.coeff n b =
    PowerSeries.coeff n (ev b' R) -
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) R * PowerSeries.coeff n b' := by
  let e01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let f1 : (Fin 2 →₀ ℕ) → ℂ := fun d =>
    MvPowerSeries.coeff d R • PowerSeries.coeff n
      (d.prod fun s k => (![PowerSeries.X, b] : Fin 2 → S) s ^ k)
  let f2 : (Fin 2 →₀ ℕ) → ℂ := fun d =>
    MvPowerSeries.coeff d R • PowerSeries.coeff n
      (d.prod fun s k => (![PowerSeries.X, b'] : Fin 2 → S) s ^ k)
  have hfin1 : f1.HasFiniteSupport :=
    MvPowerSeries.coeff_subst_finite (hasSubst_ev hb) R (Finsupp.single () n)
  have hfin2 : f2.HasFiniteSupport :=
    MvPowerSeries.coeff_subst_finite (hasSubst_ev hb') R (Finsupp.single () n)
  have hev1 : PowerSeries.coeff n (ev b R) = ∑ᶠ d, f1 d := by
    rw [← coeff_unit_eq, ev, MvPowerSeries.coeff_subst (hasSubst_ev hb) R (Finsupp.single () n)]
    rfl
  have hev2 : PowerSeries.coeff n (ev b' R) = ∑ᶠ d, f2 d := by
    rw [← coeff_unit_eq, ev, MvPowerSeries.coeff_subst (hasSubst_ev hb') R (Finsupp.single () n)]
    rfl
  have hterm_e01_1 : f1 e01 = MvPowerSeries.coeff e01 R * PowerSeries.coeff n b := by
    dsimp [f1]
    rw [prod_fin2_subst]
    have h0 : e01 0 = 0 := by simp [e01]
    have h1 : e01 1 = 1 := by simp [e01]
    rw [h0, h1, pow_zero, one_mul, pow_one]
  have hterm_e01_2 : f2 e01 = MvPowerSeries.coeff e01 R * PowerSeries.coeff n b' := by
    dsimp [f2]
    rw [prod_fin2_subst]
    have h0 : e01 0 = 0 := by simp [e01]
    have h1 : e01 1 = 1 := by simp [e01]
    rw [h0, h1, pow_zero, one_mul, pow_one]
  have hdiff_zero : ∀ d : Fin 2 →₀ ℕ, d ≠ e01 → f1 d - f2 d = 0 := by
    intro d hd
    dsimp [f1, f2]
    rw [prod_fin2_subst, prod_fin2_subst]
    by_cases hdi : d 0 = 0
    · by_cases hdj : d 1 = 0
      · have hd0 : d = 0 := by
          ext s; fin_cases s <;> simp [hdi, hdj]
        rw [hd0, MvPowerSeries.coeff_zero_eq_constantCoeff, hR0]
        ring
      · by_cases hdj1 : d 1 = 1
        · exfalso; apply hd
          ext s; fin_cases s <;> simp [e01, hdi, hdj1]
        · have hdj2 : 2 ≤ d 1 := by omega
          rw [hdi, pow_zero, one_mul, one_mul, coeff_pow_congr_of_lt hb hb' h hdj2, sub_self]
    · have hdi1 : 1 ≤ d 0 := by omega
      rw [coeff_X_pow_mul_eq, coeff_X_pow_mul_eq]
      split_ifs with hle
      · have hle' : ∀ k ≤ n - d 0, PowerSeries.coeff k b = PowerSeries.coeff k b' :=
          fun k hk => h k (by omega)
        rw [coeff_pow_congr_of_le hle' (d 1) (n - d 0) le_rfl, sub_self]
      · ring
  have hsum_sub : ∑ᶠ d, (f1 d - f2 d) = f1 e01 - f2 e01 :=
    finsum_eq_single (fun d => f1 d - f2 d) e01 hdiff_zero
  have hsub_eq : (∑ᶠ d, f1 d) - (∑ᶠ d, f2 d) = ∑ᶠ d, (f1 d - f2 d) :=
    (finsum_sub_distrib hfin1 hfin2).symm
  rw [hev1, hev2]
  linear_combination hsub_eq + hsum_sub + hterm_e01_1 - hterm_e01_2

/-! ### Recursive construction and uniqueness of `b` -/

private def buildTrunc (R : M) : ℕ → S
  | 0 => 0
  | n + 1 =>
    let prev := buildTrunc R n
    let c := -(MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) R)⁻¹ *
      PowerSeries.coeff (n + 1) (ev prev R)
    prev + PowerSeries.C c * (PowerSeries.X : S) ^ (n + 1)

private lemma coeff_buildTrunc_of_gt (R : M) :
    ∀ n k : ℕ, n < k → PowerSeries.coeff k (buildTrunc R n) = 0 := by
  intro n
  induction n with
  | zero => intro k _; simp [buildTrunc]
  | succ n ih =>
    intro k hk
    simp only [buildTrunc, map_add, PowerSeries.coeff_C_mul_X_pow]
    rw [ih k (by omega), ite_eq_right (fun h => by omega), add_zero]

private lemma coeff_buildTrunc_of_le (R : M) :
    ∀ n k : ℕ, k ≤ n → PowerSeries.coeff k (buildTrunc R n) = PowerSeries.coeff k (buildTrunc R k) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    rw [hk0]
  | succ n ih =>
    intro k hk
    by_cases hkn : k ≤ n
    · simp only [buildTrunc, map_add, PowerSeries.coeff_C_mul_X_pow]
      rw [ite_eq_right (fun h => by omega), add_zero, ih k hkn]
    · have hk1 : k = n + 1 := by omega
      subst hk1; rfl

private lemma constantCoeff_buildTrunc (R : M) (n : ℕ) :
    PowerSeries.constantCoeff (buildTrunc R n) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_buildTrunc_of_le R n 0 (Nat.zero_le n)]
  simp [buildTrunc]

private lemma coeff_succ_buildTrunc (R : M) (n : ℕ) :
    PowerSeries.coeff (n + 1) (buildTrunc R (n + 1)) =
      -(MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) R)⁻¹ *
        PowerSeries.coeff (n + 1) (ev (buildTrunc R n) R) := by
  simp only [buildTrunc, map_add, PowerSeries.coeff_C_mul_X_pow, ite_true]
  rw [coeff_buildTrunc_of_gt R n (n + 1) (Nat.lt_succ_self n), zero_add]

private lemma exists_unique_root (R : M) (hR0 : MvPowerSeries.constantCoeff R = 0)
    (hR1 : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) R ≠ 0) :
    ∃! b : S, PowerSeries.constantCoeff b = 0 ∧ ev b R = 0 := by
  let b : S := PowerSeries.mk fun n => PowerSeries.coeff n (buildTrunc R n)
  have hb0 : PowerSeries.constantCoeff b = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
    simp [buildTrunc]
  have hev0 : ev b R = 0 := by
    ext n
    rw [map_zero]
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, ev]
      exact MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_ev hb0)
        (fun i => by fin_cases i; exact PowerSeries.constantCoeff_X; exact hb0) hR0
    | succ n =>
      let b' : S := buildTrunc R n
      have hb'0 : PowerSeries.constantCoeff b' = 0 := constantCoeff_buildTrunc R n
      have hagree : ∀ k < n + 1, PowerSeries.coeff k b = PowerSeries.coeff k b' := by
        intro k hk
        dsimp [b, b']
        rw [PowerSeries.coeff_mk, coeff_buildTrunc_of_le R n k (by omega)]
      have hsplit := coeff_ev_split_diff hR0 hb0 hb'0 hagree
      have hbn' : PowerSeries.coeff (n + 1) b' = 0 := coeff_buildTrunc_of_gt R n (n + 1) (Nat.lt_succ_self n)
      have hbn : PowerSeries.coeff (n + 1) b =
          -(MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) R)⁻¹ *
            PowerSeries.coeff (n + 1) (ev b' R) := by
        dsimp [b, b']
        rw [PowerSeries.coeff_mk, coeff_succ_buildTrunc]
      rw [hbn', mul_zero, sub_zero, hbn] at hsplit
      have hmul : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) R *
          (-(MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) R)⁻¹ *
            PowerSeries.coeff (n + 1) (ev b' R)) =
          -PowerSeries.coeff (n + 1) (ev b' R) := by
        field_simp [hR1]
      linear_combination hsplit + hmul
  refine ⟨b, ⟨hb0, hev0⟩, ?_⟩
  rintro b' ⟨hb'0, hev'0⟩
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hb'0, hb0]
    | succ n =>
      have hsplit := coeff_ev_split_diff hR0 hb'0 hb0 ih
      rw [hev'0, hev0, map_zero] at hsplit
      have hmul : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) R *
          (PowerSeries.coeff (n + 1) b' - PowerSeries.coeff (n + 1) b) = 0 := by
        linear_combination -hsplit
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact absurd h1 hR1
      · exact sub_eq_zero.mp h2

/-! ### Lifting `S → M`, translation automorphism `Φ`, and kernel = `(R)` -/

private def liftX0 (f : S) : M :=
  PowerSeries.subst (MvPowerSeries.X (0 : Fin 2)) f

private lemma hasSubst_X0_unit :
    MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X (0 : Fin 2) : M)) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => MvPowerSeries.constantCoeff_X (0 : Fin 2)

private lemma ev_liftX0 {b : S} (hb : PowerSeries.constantCoeff b = 0) (f : S) :
    ev b (liftX0 f) = f := by
  unfold ev liftX0
  rw [PowerSeries.subst_def]
  have hcomp := MvPowerSeries.subst_comp_subst_apply (R := ℂ) (S := ℂ) (T := ℂ)
    hasSubst_X0_unit (hasSubst_ev hb) f
  rw [hcomp]
  have hfun : (fun _ : Unit => MvPowerSeries.subst (![PowerSeries.X, b] : Fin 2 → S) (MvPowerSeries.X (0 : Fin 2) : M)) =
      (MvPowerSeries.X : Unit → S) := by
    funext u
    cases u
    exact MvPowerSeries.subst_X (R := ℂ) (S := ℂ) (hasSubst_ev hb) (0 : Fin 2)
  rw [hfun, MvPowerSeries.subst_self, id_eq]

private lemma constantCoeff_liftX0 {f : S} (hf : PowerSeries.constantCoeff f = 0) :
    MvPowerSeries.constantCoeff (liftX0 f) = 0 := by
  unfold liftX0
  rw [PowerSeries.subst_def]
  exact MvPowerSeries.constantCoeff_subst_eq_zero hasSubst_X0_unit
    (fun _ => MvPowerSeries.constantCoeff_X (0 : Fin 2)) hf

private lemma coeff_01_liftX0 (f : S) :
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) (liftX0 f) = 0 := by
  unfold liftX0
  rw [PowerSeries.subst_def, MvPowerSeries.coeff_subst hasSubst_X0_unit]
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  have hprod : (d.prod fun _ k => (MvPowerSeries.X (0 : Fin 2) : M) ^ k) =
      (MvPowerSeries.X (0 : Fin 2) : M) ^ (d ()) := by
    have hsub : d.support ⊆ (Finset.univ : Finset Unit) := Finset.subset_univ _
    rw [Finsupp.prod, Finset.prod_subset hsub]
    · simp
    · intro u _ hu
      rw [Finsupp.notMem_support_iff.mp hu, pow_zero]
  rw [hprod, coeff_X_pow_eq]
  have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) (d ()) := by
    intro heq
    have h1 := congrArg (fun x : Fin 2 →₀ ℕ => x 1) heq
    simp at h1
  rw [ite_eq_right (fun h => absurd h hne), smul_zero]

private lemma ev_zero_eq_zero_iff (h : M) :
    ev 0 h = 0 ↔ MvPowerSeries.X (1 : Fin 2) ∣ h := by
  have h0 : PowerSeries.constantCoeff (0 : S) = 0 := map_zero _
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n (ev 0 h) =
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n) h := by
    intro n
    rw [← coeff_unit_eq, ev, MvPowerSeries.coeff_subst (hasSubst_ev h0) h (Finsupp.single () n)]
    rw [finsum_eq_single _ (Finsupp.single (0 : Fin 2) n)]
    · rw [prod_fin2_subst]
      simp
    · intro d hd
      rw [prod_fin2_subst, coeff_unit_eq]
      by_cases h1 : d 1 = 0
      · have h0ne : d 0 ≠ n := by
          intro heq; apply hd
          ext s; fin_cases s <;> simp [h1, heq]
        rw [h1, pow_zero, mul_one, PowerSeries.coeff_X_pow, ite_eq_right (fun h => absurd h h0ne.symm), smul_zero]
      · rw [zero_pow h1, mul_zero, map_zero, smul_zero]
  constructor
  · intro hev
    let q : M := fun d => h (d + Finsupp.single 1 1)
    refine ⟨q, ?_⟩
    ext d
    rw [coeff_X_mul_eq]
    by_cases h1 : d 1 = 0
    · have hnot : ¬ Finsupp.single (1 : Fin 2) 1 ≤ d := by
        intro hle
        have := hle 1
        simp [h1] at this
      rw [ite_eq_right (fun h => absurd h hnot)]
      have hd_eq : d = Finsupp.single (0 : Fin 2) (d 0) := by
        ext s; fin_cases s <;> simp [h1]
      rw [hd_eq, ← hcoeff (d 0), hev, map_zero]
    · have hle : Finsupp.single (1 : Fin 2) 1 ≤ d := by
        intro s; fin_cases s <;> simp [Nat.one_le_iff_ne_zero.mpr h1]
      simp only [hle, ite_true]
      change MvPowerSeries.coeff d h = h ((d - Finsupp.single 1 1) + Finsupp.single 1 1)
      rw [tsub_add_cancel_of_le hle]
      rfl
  · rintro ⟨q, rfl⟩
    ext n
    rw [map_zero, hcoeff n, coeff_X_mul_eq]
    have hnot : ¬ Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single (0 : Fin 2) n := by
      intro hle
      have := hle 1
      simp at this
    rw [ite_eq_right (fun h => absurd h hnot)]

private lemma coeff_01_translate {R B0 : M} (hR0 : MvPowerSeries.constantCoeff R = 0)
    (hB0 : MvPowerSeries.constantCoeff B0 = 0)
    (hB01 : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) B0 = 0) :
    let a : Fin 2 → M := ![MvPowerSeries.X 0, MvPowerSeries.X 1 + B0]
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) (MvPowerSeries.subst a R) =
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) R := by
  dsimp only
  let a : Fin 2 → M := ![MvPowerSeries.X 0, MvPowerSeries.X 1 + B0]
  have ha0 : ∀ s : Fin 2, MvPowerSeries.constantCoeff (a s) = 0 := fun s => by
    fin_cases s
    · exact MvPowerSeries.constantCoeff_X (0 : Fin 2)
    · change MvPowerSeries.constantCoeff (MvPowerSeries.X (1 : Fin 2) + B0) = 0
      rw [map_add, MvPowerSeries.constantCoeff_X (1 : Fin 2), hB0, add_zero]
  have ha : MvPowerSeries.HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
  let e01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hprod_a : ∀ d : Fin 2 →₀ ℕ,
      (d.prod fun s k => a s ^ k) = (MvPowerSeries.X 0 : M) ^ (d 0) * (MvPowerSeries.X 1 + B0) ^ (d 1) := by
    intro d
    have hsub : d.support ⊆ (Finset.univ : Finset (Fin 2)) := Finset.subset_univ _
    rw [Finsupp.prod, Finset.prod_subset hsub]
    · simp [Fin.prod_univ_two, a]
    · intro s _ hs
      rw [Finsupp.notMem_support_iff.mp hs, pow_zero]
  have hmul_01_zero : ∀ f g : M, MvPowerSeries.constantCoeff f = 0 → MvPowerSeries.constantCoeff g = 0 →
      MvPowerSeries.coeff e01 (f * g) = 0 := by
    intro f g hf hg
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq => ?_
    have hsum : pq.1 + pq.2 = e01 := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    have h0 : pq.1 0 + pq.2 0 = 0 := by
      have := congrArg (fun x : Fin 2 →₀ ℕ => x 0) hsum; simpa [e01] using this
    have h1 : pq.1 1 + pq.2 1 = 1 := by
      have := congrArg (fun x : Fin 2 →₀ ℕ => x 1) hsum; simpa [e01] using this
    by_cases hp1 : pq.1 1 = 0
    · have hp1z : pq.1 = 0 := by ext s; fin_cases s <;> simp <;> omega
      rw [hp1z, MvPowerSeries.coeff_zero_eq_constantCoeff, hf, zero_mul]
    · have hp2z : pq.2 = 0 := by ext s; fin_cases s <;> simp <;> omega
      rw [hp2z, MvPowerSeries.coeff_zero_eq_constantCoeff, hg, mul_zero]
  rw [MvPowerSeries.coeff_subst ha R e01, finsum_eq_single _ e01]
  · rw [hprod_a]
    have h0 : e01 0 = 0 := by simp [e01]
    have h1 : e01 1 = 1 := by simp [e01]
    rw [h0, h1, pow_zero, one_mul, pow_one, map_add, MvPowerSeries.coeff_X, hB01, add_zero, smul_eq_mul]
    simp [e01]
  · intro d hd
    rw [hprod_a]
    by_cases hi : d 0 = 0
    · by_cases hj : d 1 = 0
      · have hd0 : d = 0 := by ext s; fin_cases s <;> simp [hi, hj]
        rw [hd0, MvPowerSeries.coeff_zero_eq_constantCoeff, hR0, zero_smul]
      · by_cases hj1 : d 1 = 1
        · exfalso; apply hd
          ext s; fin_cases s <;> simp [e01, hi, hj1]
        · obtain ⟨k, hk⟩ : ∃ k, d 1 = k + 1 := ⟨d 1 - 1, by omega⟩
          have hk1 : 1 ≤ k := by omega
          rw [hi, pow_zero, one_mul, hk, pow_succ]
          have hpow0 : MvPowerSeries.constantCoeff ((MvPowerSeries.X (1 : Fin 2) + B0) ^ k) = 0 := by
            rw [map_pow, map_add, MvPowerSeries.constantCoeff_X (1 : Fin 2), hB0, add_zero, zero_pow (by omega)]
          have hlin0 : MvPowerSeries.constantCoeff (MvPowerSeries.X (1 : Fin 2) + B0) = 0 := by
            rw [map_add, MvPowerSeries.constantCoeff_X (1 : Fin 2), hB0, add_zero]
          rw [hmul_01_zero _ _ hpow0 hlin0, smul_zero]
    · obtain ⟨k, hk⟩ : ∃ k, d 0 = k + 1 := ⟨d 0 - 1, by omega⟩
      rw [hk, pow_succ', mul_assoc, coeff_X_mul_eq]
      have hnot : ¬ Finsupp.single (0 : Fin 2) 1 ≤ e01 := by
        intro hle; have := hle 0; simp [e01] at this
      rw [ite_eq_right (fun h => absurd h hnot), smul_zero]

theorem main_proof :
    let M := MvPowerSeries (Fin 2) ℂ
    let S := PowerSeries ℂ
    let X : S := PowerSeries.X
    let ev := fun (b : S) (g : M) => MvPowerSeries.subst ![X, b] g
    let chart := fun (R : M) (b : S) => PowerSeries.constantCoeff b = 0 ∧
      Function.Surjective (ev b) ∧ ∀ g : M, (ev b g = 0 ↔ R ∣ g)
    ∀ R : M, MvPowerSeries.constantCoeff R = 0 →
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) R ≠ 0 →
      ∃! b : S, chart R b := by
  classical
  dsimp only
  intro R hR0 hR1
  obtain ⟨b, ⟨hb0, hevR⟩, hb_uniq⟩ := exists_unique_root R hR0 hR1
  have hsurj : Function.Surjective (ev b) := fun f => ⟨liftX0 f, ev_liftX0 hb0 f⟩
  have hker : ∀ g : M, ev b g = 0 ↔ R ∣ g := by
    let B0 : M := liftX0 b
    have hB0_cc : MvPowerSeries.constantCoeff B0 = 0 := constantCoeff_liftX0 hb0
    have hB0_01 : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) B0 = 0 := coeff_01_liftX0 b
    let aΦ : Fin 2 → M := ![MvPowerSeries.X 0, MvPowerSeries.X 1 + B0]
    let aΨ : Fin 2 → M := ![MvPowerSeries.X 0, MvPowerSeries.X 1 - B0]
    have haΦ : MvPowerSeries.HasSubst aΦ := MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => by
      fin_cases s
      · exact MvPowerSeries.constantCoeff_X (0 : Fin 2)
      · change MvPowerSeries.constantCoeff (MvPowerSeries.X (1 : Fin 2) + B0) = 0
        rw [map_add, MvPowerSeries.constantCoeff_X (1 : Fin 2), hB0_cc, add_zero]
    have haΨ : MvPowerSeries.HasSubst aΨ := MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => by
      fin_cases s
      · exact MvPowerSeries.constantCoeff_X (0 : Fin 2)
      · change MvPowerSeries.constantCoeff (MvPowerSeries.X (1 : Fin 2) - B0) = 0
        rw [map_sub, MvPowerSeries.constantCoeff_X (1 : Fin 2), hB0_cc, sub_zero]
    have hΨB0 : MvPowerSeries.subst aΨ B0 = B0 := by
      dsimp [B0, liftX0]
      rw [PowerSeries.subst_def]
      have hcomp := MvPowerSeries.subst_comp_subst_apply (R := ℂ) (S := ℂ) (T := ℂ)
        hasSubst_X0_unit haΨ b
      rw [hcomp]
      have hfun : (fun _ : Unit => MvPowerSeries.subst aΨ (MvPowerSeries.X (0 : Fin 2) : M)) =
          (fun _ : Unit => (MvPowerSeries.X (0 : Fin 2) : M)) := by
        funext u
        have hX := MvPowerSeries.subst_X (R := ℂ) (S := ℂ) haΨ (0 : Fin 2)
        simpa [aΨ] using hX
      rw [hfun]
    have hΨΦ : ∀ g : M, MvPowerSeries.subst aΨ (MvPowerSeries.subst aΦ g) = g := by
      intro g
      rw [MvPowerSeries.subst_comp_subst_apply haΦ haΨ]
      have hfun : (fun s : Fin 2 => MvPowerSeries.subst aΨ (aΦ s)) = MvPowerSeries.X := by
        funext s
        fin_cases s
        · exact MvPowerSeries.subst_X haΨ (0 : Fin 2)
        · change MvPowerSeries.subst aΨ (MvPowerSeries.X 1 + B0) = MvPowerSeries.X 1
          rw [MvPowerSeries.subst_add haΨ, MvPowerSeries.subst_X haΨ (1 : Fin 2), hΨB0]
          change (MvPowerSeries.X 1 - B0) + B0 = MvPowerSeries.X 1
          ring
      rw [hfun, MvPowerSeries.subst_self, id_eq]
    have h0_cc : PowerSeries.constantCoeff (0 : S) = 0 := map_zero _
    have hev0_Φ : ∀ g : M, ev 0 (MvPowerSeries.subst aΦ g) = ev b g := by
      intro g
      unfold ev
      rw [MvPowerSeries.subst_comp_subst_apply haΦ (hasSubst_ev h0_cc)]
      have hfun : (fun s : Fin 2 => MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → S) (aΦ s)) =
          (![PowerSeries.X, b] : Fin 2 → S) := by
        funext s
        fin_cases s
        · exact MvPowerSeries.subst_X (hasSubst_ev h0_cc) (0 : Fin 2)
        · change ev 0 (MvPowerSeries.X 1 + B0) = b
          rw [ev, MvPowerSeries.subst_add (hasSubst_ev h0_cc), MvPowerSeries.subst_X (hasSubst_ev h0_cc) (1 : Fin 2)]
          have hB0_ev : ev 0 B0 = b := ev_liftX0 h0_cc b
          change 0 + ev 0 B0 = b
          rw [zero_add, hB0_ev]
      rw [hfun]
    have hR'_dvd : MvPowerSeries.X (1 : Fin 2) ∣ MvPowerSeries.subst aΦ R := by
      rw [← ev_zero_eq_zero_iff, hev0_Φ R]
      exact hevR
    obtain ⟨U, hU⟩ := hR'_dvd
    have hU_cc : MvPowerSeries.constantCoeff U ≠ 0 := by
      have h1 : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) (MvPowerSeries.subst aΦ R) =
          MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) R :=
        coeff_01_translate hR0 hB0_cc hB0_01
      rw [hU, coeff_X_mul_eq] at h1
      simp only [le_refl, ite_true, tsub_self, MvPowerSeries.coeff_zero_eq_constantCoeff] at h1
      rwa [h1]
    have hU_unit : IsUnit U := MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hU_cc)
    intro g
    constructor
    · intro hge
      have hX1_dvd : MvPowerSeries.X (1 : Fin 2) ∣ MvPowerSeries.subst aΦ g := by
        rw [← ev_zero_eq_zero_iff, hev0_Φ g]; exact hge
      obtain ⟨q, hq⟩ := hX1_dvd
      obtain ⟨u, hu⟩ := hU_unit
      let uinv : M := ((u⁻¹ : Mˣ) : M)
      have hu_mul : (u : M) * uinv = 1 := by
        dsimp [uinv]
        exact_mod_cast Units.mul_inv u
      have hΦg : MvPowerSeries.subst aΦ g = MvPowerSeries.subst aΦ R * (uinv * q) := by
        rw [hq, hU, ← hu]
        calc
          (MvPowerSeries.X (1 : Fin 2) : M) * q
              = (MvPowerSeries.X (1 : Fin 2) : M) * (1 * q) := by rw [one_mul]
          _ = (MvPowerSeries.X (1 : Fin 2) : M) * (((u : M) * uinv) * q) := by rw [hu_mul]
          _ = ((MvPowerSeries.X (1 : Fin 2) : M) * (u : M)) * (uinv * q) := by ring
      refine ⟨MvPowerSeries.subst aΨ (uinv * q), ?_⟩
      calc
        g = MvPowerSeries.subst aΨ (MvPowerSeries.subst aΦ g) := (hΨΦ g).symm
        _ = MvPowerSeries.subst aΨ (MvPowerSeries.subst aΦ R * (uinv * q)) := by rw [hΦg]
        _ = MvPowerSeries.subst aΨ (MvPowerSeries.subst aΦ R) * MvPowerSeries.subst aΨ (uinv * q) :=
              MvPowerSeries.subst_mul haΨ _ _
        _ = R * MvPowerSeries.subst aΨ (uinv * q) := by rw [hΨΦ R]
    · rintro ⟨q, rfl⟩
      rw [ev, MvPowerSeries.subst_mul (hasSubst_ev hb0)]
      change ev b R * ev b q = 0
      rw [hevR, zero_mul]
  refine ⟨b, ⟨hb0, hsurj, hker⟩, ?_⟩
  rintro b' ⟨hb'0, _, hker'⟩
  exact hb_uniq b' ⟨hb'0, (hker' R).mpr dvd_rfl⟩

end Ms19FormalGraphProof

end

theorem Conjectures.Erdos.Ms19FormalGraph : (by
  classical
  exact
    let M := MvPowerSeries (Fin 2) ℂ
    let S := PowerSeries ℂ
    let X : S := PowerSeries.X
    let ev := fun (b : S) (g : M) => MvPowerSeries.subst ![X,b] g
    let chart := fun (R : M) (b : S) => PowerSeries.constantCoeff b = 0 ∧
      Function.Surjective (ev b) ∧ ∀ g : M, (ev b g = 0 ↔ R ∣ g)
    ∀ R : M, MvPowerSeries.constantCoeff R = 0 →
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) R ≠ 0 →
      ∃! b : S, chart R b) := by
  exact Ms19FormalGraphProof.main_proof
