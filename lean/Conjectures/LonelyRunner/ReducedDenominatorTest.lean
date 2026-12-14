import Mathlib

private lemma fract_nat_div_eq (n D : ℕ) (hD : 0 < D) :
    Int.fract ((n : ℝ) / (D : ℝ)) = ((n % D : ℕ) : ℝ) / (D : ℝ) := by
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD)
  have hdiv : (n : ℝ) / (D : ℝ) = ((n % D : ℕ) : ℝ) / (D : ℝ) + (((n / D : ℕ) : ℤ) : ℝ) := by
    have h := Nat.div_add_mod n D
    have hR : (n : ℝ) = (D : ℝ) * (n / D : ℕ) + (n % D : ℕ) := by exact_mod_cast h.symm
    rw [hR, add_div, mul_div_cancel_left₀ _ hD', Int.cast_natCast]
    ring
  rw [hdiv, Int.fract_add_intCast, Int.fract_eq_self]
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rw [div_lt_one (Nat.cast_pos.mpr hD)]
  exact_mod_cast Nat.mod_lt n hD

private lemma rho_nat_div_eq (n D : ℕ) (hD : 0 < D) :
    min (Int.fract ((n : ℝ) / (D : ℝ))) (1 - Int.fract ((n : ℝ) / (D : ℝ))) =
      min (((n % D : ℕ) : ℝ) / (D : ℝ)) ((((D - n % D : ℕ) : ℝ)) / (D : ℝ)) := by
  rw [fract_nat_div_eq n D hD]
  congr 1
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD)
  have hle : n % D ≤ D := le_of_lt (Nat.mod_lt n hD)
  rw [Nat.cast_sub hle, sub_div, div_self hD']

private lemma exists_mod_inv_of_coprime {a D : ℕ} (hD : 2 ≤ D) (hcop : Nat.Coprime a D) :
    ∃ b : ℕ, 0 < b ∧ b < D ∧ Nat.Coprime b D ∧ (a * b) % D = 1 := by
  have : NeZero D := ⟨by omega⟩
  have : Fact (1 < D) := ⟨by omega⟩
  let u : (ZMod D)ˣ := ZMod.unitOfCoprime a hcop
  let b : ℕ := ((u⁻¹ : (ZMod D)ˣ) : ZMod D).val
  have hb_lt : b < D := ZMod.val_lt _
  have hab_zmod : ((a * b : ℕ) : ZMod D) = 1 := by
    push_cast
    change ((u : ZMod D) * (((u⁻¹ : (ZMod D)ˣ) : ZMod D).val : ZMod D)) = 1
    rw [ZMod.natCast_zmod_val]
    exact Units.mul_inv u
  have hab_mod : (a * b) % D = 1 := by
    have h1 := congr_arg ZMod.val hab_zmod
    rw [ZMod.val_natCast, ZMod.val_one] at h1
    exact h1
  have hb_pos : 0 < b := by
    by_contra hb0
    have hb_eq : b = 0 := by omega
    rw [hb_eq, mul_zero, Nat.zero_mod] at hab_mod
    omega
  have hb_cop : Nat.Coprime b D := by
    refine Nat.coprime_of_mul_modEq_one a ?_
    change (b * a) % D = 1 % D
    rw [mul_comm, hab_mod, Nat.mod_eq_of_lt (by omega)]
  exact ⟨b, hb_pos, hb_lt, hb_cop, hab_mod⟩

private lemma mul_mod_eq_zero_iff {v a D : ℕ} (hcop : Nat.Coprime a D) :
    (v * a) % D = 0 ↔ v % D = 0 := by
  rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    exact hcop.symm.dvd_of_dvd_mul_right h
  · intro h
    exact dvd_mul_of_dvd_left h a

private lemma mul_mod_eq_one_iff {v a b D : ℕ} (hb_lt : b < D)
    (hab : (a * b) % D = 1) :
    (v * a) % D = 1 ↔ v % D = b := by
  constructor
  · intro h
    have h1 : (v * a * b) % D = b := by
      rw [Nat.mul_mod, h, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hb_lt]
    have h2 : (v * a * b) % D = v % D := by
      rw [mul_assoc, Nat.mul_mod, hab, mul_one, Nat.mod_mod]
    omega
  · intro h
    have h1 : (v * a) % D = (b * a) % D := by
      rw [Nat.mul_mod, h, Nat.mul_mod b a D, Nat.mod_eq_of_lt hb_lt]
    rw [h1, mul_comm, hab]

private lemma mul_mod_eq_sub_one_iff {v a b D : ℕ} (hD : 2 ≤ D) (hb_pos : 0 < b) (hb_lt : b < D)
    (hab : (a * b) % D = 1) :
    (v * a) % D = D - 1 ↔ v % D = D - b := by
  have hD0 : 0 < D := by omega
  have hva_lt : (v * a) % D < D := Nat.mod_lt _ hD0
  have hv_lt : v % D < D := Nat.mod_lt _ hD0
  have h1 : (v * a) % D = D - 1 ↔ (v * a + 1) % D = 0 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < D)]
    constructor
    · intro h
      rw [h]
      have hsum : D - 1 + 1 = D := by omega
      rw [hsum, Nat.mod_self]
    · intro h
      have hlt : (v * a) % D + 1 ≤ D := by omega
      rcases lt_or_eq_of_le hlt with hlt' | heq
      · rw [Nat.mod_eq_of_lt hlt'] at h; omega
      · omega
  have h2 : v % D = D - b ↔ (v + b) % D = 0 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hb_lt]
    constructor
    · intro h
      rw [h]
      have hsum : D - b + b = D := by omega
      rw [hsum, Nat.mod_self]
    · intro h
      have hdvd : D ∣ v % D + b := Nat.dvd_of_mod_eq_zero h
      rcases hdvd with ⟨k, hk⟩
      have hk1 : k = 1 := by
        rcases k with _ | _ | k
        · omega
        · rfl
        · nlinarith
      have hsum : v % D + b = D := by rw [hk, hk1, mul_one]
      omega
  rw [h1, h2]
  constructor
  · intro h
    have h3 : ((v * a + 1) * b) % D = 0 := by
      rw [Nat.mul_mod, h, zero_mul, Nat.zero_mod]
    have h4 : ((v * a + 1) * b) % D = (v + b) % D := by
      have : (v * a + 1) * b = v * (a * b) + b := by ring
      rw [this, Nat.add_mod, Nat.mul_mod, hab, mul_one, Nat.mod_mod, ← Nat.add_mod]
    omega
  · intro h
    have h3 : ((v + b) * a) % D = 0 := by
      rw [Nat.mul_mod, h, zero_mul, Nat.zero_mod]
    have h4 : ((v + b) * a) % D = (v * a + 1) % D := by
      have : (v + b) * a = v * a + a * b := by ring
      rw [this, Nat.add_mod, hab, Nat.add_mod (v * a) 1 D, Nat.mod_eq_of_lt (by omega : 1 < D)]
    omega

theorem Conjectures.LonelyRunner.ReducedDenominatorTest : (by
  classical
  exact ∀ (N D : ℕ), 2 ≤ N → 2 ≤ D → D ≤ 2 * N →
    ∀ (v : Fin (N - 1) → ℕ), (∀ i, 0 < v i) →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    ((∃ a : ℕ, 0 < a ∧ a < D ∧ Nat.Coprime a D ∧
        ∀ i, 1 / (N : ℝ) ≤ ρ ((v i : ℝ) * (a : ℝ) / (D : ℝ))) ↔
      (∀ i, v i % D ≠ 0) ∧
        (D ≤ N ∨ ∃ b : ℕ, 0 < b ∧ b < D ∧ Nat.Coprime b D ∧
          ∀ i, v i % D ≠ b ∧ v i % D ≠ D - b))) := by
  classical
  intro N D hN hD hD2N v _hv ρ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hD0 : 0 < D := by omega
  have hcond : ∀ (n : ℕ),
      1 / (N : ℝ) ≤ ρ ((n : ℝ) / (D : ℝ)) ↔
        D ≤ (n % D) * N ∧ D ≤ (D - n % D) * N := by
    intro n
    dsimp only [ρ]
    rw [rho_nat_div_eq n D hD0, le_min_iff, div_le_div_iff₀ hNpos hDpos,
      div_le_div_iff₀ hNpos hDpos, one_mul]
    norm_cast
  constructor
  · rintro ⟨a, ha_pos, ha_lt, ha_cop, hsafe⟩
    have hsafe' : ∀ i, D ≤ ((v i * a) % D) * N ∧ D ≤ (D - (v i * a) % D) * N := by
      intro i
      have hi := hsafe i
      have heq : (v i : ℝ) * (a : ℝ) / (D : ℝ) = ((v i * a : ℕ) : ℝ) / (D : ℝ) := by push_cast; rfl
      rw [heq] at hi
      exact (hcond (v i * a)).mp hi
    have hnz : ∀ i, v i % D ≠ 0 := by
      intro i h0
      have hmul0 : (v i * a) % D = 0 := (mul_mod_eq_zero_iff ha_cop).mpr h0
      have ⟨h1, _⟩ := hsafe' i
      rw [hmul0, zero_mul] at h1
      omega
    refine ⟨hnz, ?_⟩
    by_cases hDN : D ≤ N
    · exact Or.inl hDN
    · right
      obtain ⟨b, hb_pos, hb_lt, hb_cop, hab⟩ := exists_mod_inv_of_coprime hD ha_cop
      refine ⟨b, hb_pos, hb_lt, hb_cop, ?_⟩
      intro i
      have ⟨h1, h2⟩ := hsafe' i
      constructor
      · intro hvb
        have h1' : (v i * a) % D = 1 := (mul_mod_eq_one_iff hb_lt hab).mpr hvb
        rw [h1', one_mul] at h1
        omega
      · intro hvdb
        have h2' : (v i * a) % D = D - 1 :=
          (mul_mod_eq_sub_one_iff hD hb_pos hb_lt hab).mpr hvdb
        rw [h2'] at h2
        have hsub : D - (D - 1) = 1 := by omega
        rw [hsub, one_mul] at h2
        omega
  · rintro ⟨hnz, hDN | ⟨b, hb_pos, hb_lt, hb_cop, hmiss⟩⟩
    · refine ⟨1, by omega, by omega, Nat.coprime_one_left D, ?_⟩
      intro i
      have heq : (v i : ℝ) * (1 : ℕ) / (D : ℝ) = ((v i : ℕ) : ℝ) / (D : ℝ) := by push_cast; ring
      rw [heq, hcond]
      have hlt : v i % D < D := Nat.mod_lt _ hD0
      have hne : v i % D ≠ 0 := hnz i
      have hge1 : 1 ≤ v i % D := by omega
      have hge2 : 1 ≤ D - v i % D := by omega
      exact ⟨by nlinarith, by nlinarith⟩
    · obtain ⟨a, ha_pos, ha_lt, ha_cop, hba⟩ := exists_mod_inv_of_coprime hD hb_cop
      have hab : (a * b) % D = 1 := by rw [mul_comm]; exact hba
      refine ⟨a, ha_pos, ha_lt, ha_cop, ?_⟩
      intro i
      have heq : (v i : ℝ) * (a : ℝ) / (D : ℝ) = ((v i * a : ℕ) : ℝ) / (D : ℝ) := by push_cast; rfl
      rw [heq, hcond]
      have hlt : (v i * a) % D < D := Nat.mod_lt _ hD0
      have hne0 : (v i * a) % D ≠ 0 := fun h => hnz i ((mul_mod_eq_zero_iff ha_cop).mp h)
      have hne1 : (v i * a) % D ≠ 1 := fun h =>
        (hmiss i).1 ((mul_mod_eq_one_iff hb_lt hab).mp h)
      have hneD1 : (v i * a) % D ≠ D - 1 := fun h =>
        (hmiss i).2 ((mul_mod_eq_sub_one_iff hD hb_pos hb_lt hab).mp h)
      have hge2 : 2 ≤ (v i * a) % D := by omega
      have hge2' : 2 ≤ D - (v i * a) % D := by omega
      exact ⟨by nlinarith, by nlinarith⟩
