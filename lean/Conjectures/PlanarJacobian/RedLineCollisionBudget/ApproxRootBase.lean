import Mathlib
import Conjectures.PlanarJacobian.RedLineCollisionBudget.SeriesRoots

noncomputable section

namespace Conjectures.PlanarJacobian.RedLineCollisionBudgetAux

/-! ### 1. Approximate `d`-th roots `App_d(F)` over any `CommRing R` with `IsUnit (d : R)` -/

lemma poly_finset_sum_coeff {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

lemma divByMonic_unique {K : Type*} [Field K] {A Q R M : Polynomial K} (hM : M.Monic)
    (heq : A = R + M * Q) (hR : R.degree < M.degree) : A /ₘ M = Q := by
  have hdiv := Polynomial.modByMonic_add_div A M
  have hsub : M * (A /ₘ M - Q) = R - A %ₘ M := by linear_combination hdiv + heq
  by_contra hne
  have hq_ne := sub_ne_zero.mpr hne
  have hlt := lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
    (max_lt hR (Polynomial.degree_modByMonic_lt A hM))
  have hge : M.degree ≤ (M * (A /ₘ M - Q)).degree := by
    rw [Polynomial.degree_eq_natDegree hM.ne_zero,
      Polynomial.degree_eq_natDegree (mul_ne_zero hM.ne_zero hq_ne),
      hM.natDegree_mul' hq_ne]
    exact_mod_cast Nat.le_add_right M.natDegree (A /ₘ M - Q).natDegree
  rw [hsub] at hge
  exact not_lt_of_ge hge hlt

lemma divByMonic_add' {K : Type*} [Field K] {A B M : Polynomial K} (hM : M.Monic) :
    (A + B) /ₘ M = A /ₘ M + B /ₘ M := by
  apply divByMonic_unique hM (R := A %ₘ M + B %ₘ M)
  · have hA := Polynomial.modByMonic_add_div A M
    have hB := Polynomial.modByMonic_add_div B M
    linear_combination -hA - hB
  · exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (Polynomial.degree_modByMonic_lt A hM) (Polynomial.degree_modByMonic_lt B hM))

lemma divByMonic_sub' {K : Type*} [Field K] {A B M : Polynomial K} (hM : M.Monic) :
    (A - B) /ₘ M = A /ₘ M - B /ₘ M := by
  apply divByMonic_unique hM (R := A %ₘ M - B %ₘ M)
  · have hA := Polynomial.modByMonic_add_div A M
    have hB := Polynomial.modByMonic_add_div B M
    linear_combination -hA + hB
  · exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
      (max_lt (Polynomial.degree_modByMonic_lt A hM) (Polynomial.degree_modByMonic_lt B hM))

lemma divByMonic_C_mul' {K : Type*} [Field K] (c : K) {A M : Polynomial K} (hM : M.Monic) :
    (Polynomial.C c * A) /ₘ M = Polynomial.C c * (A /ₘ M) := by
  apply divByMonic_unique hM (R := Polynomial.C c * (A %ₘ M))
  · have hA := Polynomial.modByMonic_add_div A M
    linear_combination -Polynomial.C c * hA
  · by_cases hc : c = 0
    · rw [hc, map_zero, zero_mul, Polynomial.degree_zero]
      exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hM.ne_zero)
    · rw [Polynomial.degree_C_mul hc]
      exact Polynomial.degree_modByMonic_lt A hM

def IsApproxRoot {R : Type*} [CommRing R] (d e : ℕ) (F G : Polynomial R) : Prop :=
  G.Monic ∧ G.natDegree = e ∧ ∀ j : ℕ, (d - 1) * e ≤ j → (F - G ^ d).coeff j = 0

lemma IsApproxRoot.map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    [Nontrivial S] {d e : ℕ} {F G : Polynomial R} (h : IsApproxRoot d e F G) :
    IsApproxRoot d e (F.map φ) (G.map φ) := by
  refine ⟨h.1.map φ, by rw [h.1.natDegree_map φ, h.2.1], fun j hj => ?_⟩
  rw [← Polynomial.map_pow, ← Polynomial.map_sub, Polynomial.coeff_map, h.2.2 j hj, map_zero]

private lemma coeff_add_pow_top {R : Type*} [CommRing R] [Nontrivial R]
    {G : Polynomial R} (hG : G.Monic) {e : ℕ} (hGe : G.natDegree = e)
    (d : ℕ) (hd : 1 ≤ d) (r : ℕ) (hr : r < e) (c : R) :
    ∀ j : ℕ, e * d - (r + 1) ≤ j →
      ((G + Polynomial.C c * Polynomial.X ^ (e - 1 - r)) ^ d - G ^ d).coeff j =
        if j = e * d - (r + 1) then (d : R) * c else 0 := by
  let w : Polynomial R := Polynomial.C c * Polynomial.X ^ (e - 1 - r)
  have hbin : (G + w) ^ d - G ^ d =
      ∑ k ∈ Finset.Icc 1 d, Polynomial.C (Nat.choose d k : R) * G ^ (d - k) * w ^ k := by
    rw [add_comm G w, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
      mul_one, add_sub_cancel_right]
    -- Reindex range d (k' = 0..d-1) <-> Icc 1 d (k = k' + 1)
    refine Finset.sum_bij (fun k' _ => k' + 1) ?_ ?_ ?_ ?_
    · intro k' hk'; rw [Finset.mem_range] at hk'; rw [Finset.mem_Icc]; omega
    · intro a _ b _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k' _
      simp only [Nat.sub_add_eq, mul_comm, mul_left_comm, mul_assoc, Polynomial.C_eq_natCast]
  intro j hj
  rw [hbin, poly_finset_sum_coeff]
  have h1mem : 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_rfl, hd⟩
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.choose_one_right, pow_one, w, Polynomial.C_eq_natCast]
    have hmul : (d : Polynomial R) * G ^ (d - 1) * (Polynomial.C c * Polynomial.X ^ (e - 1 - r)) =
        Polynomial.C ((d : R) * c) * (G ^ (d - 1) * Polynomial.X ^ (e - 1 - r)) := by
      simp only [map_mul, Polynomial.C_eq_natCast]; ring
    rw [hmul, Polynomial.coeff_C_mul, mul_comm (G ^ (d - 1)), Polynomial.coeff_X_pow_mul']
    have hsub_le : e - 1 - r ≤ j := by
      have : e - 1 - r ≤ e * d - (r + 1) := by
        have : e ≤ e * d := Nat.le_mul_of_pos_right e (by omega)
        omega
      omega
    rw [ite_eq_left hsub_le]
    have hdeg_pow : (G ^ (d - 1)).natDegree = (d - 1) * e := by
      rw [hG.natDegree_pow, hGe, mul_comm]
    have hmon_pow : (G ^ (d - 1)).Monic := hG.pow (d - 1)
    by_cases hjeq : j = e * d - (r + 1)
    · rw [ite_eq_left hjeq]
      have hidx : j - (e - 1 - r) = (d - 1) * e := by
        have h1 : (d - 1) * e + e = e * d := by
          calc (d - 1) * e + e = (d - 1 + 1) * e := by ring
            _ = d * e := by rw [Nat.sub_add_cancel hd]
            _ = e * d := mul_comm d e
        omega
      rw [hidx, ← hdeg_pow]
      change (d : R) * c * (G ^ (d - 1)).leadingCoeff = (d : R) * c
      rw [hmon_pow.leadingCoeff, mul_one]
    · rw [ite_eq_right hjeq]
      have hgt : (d - 1) * e < j - (e - 1 - r) := by
        have h1 : (d - 1) * e + e = e * d := by
          calc (d - 1) * e + e = (d - 1 + 1) * e := by ring
            _ = d * e := by rw [Nat.sub_add_cancel hd]
            _ = e * d := mul_comm d e
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg_pow]; exact hgt), mul_zero]
  · intro k hk hk1
    have hk2 : 2 ≤ k := by have := Finset.mem_Icc.mp hk; omega
    have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
    -- Show degree of term is < e * d - (r + 1) ≤ j
    have hdeg_lt : (Polynomial.C (Nat.choose d k : R) * G ^ (d - k) * w ^ k).natDegree < j ∨
        Polynomial.C (Nat.choose d k : R) * G ^ (d - k) * w ^ k = 0 := by
      by_cases h0 : Polynomial.C (Nat.choose d k : R) * G ^ (d - k) * w ^ k = 0
      · exact Or.inr h0
      · left
        have h1 : (Polynomial.C (Nat.choose d k : R) * G ^ (d - k) * w ^ k).natDegree ≤
            (G ^ (d - k)).natDegree + (w ^ k).natDegree := by
          calc (Polynomial.C (Nat.choose d k : R) * G ^ (d - k) * w ^ k).natDegree
              ≤ (Polynomial.C (Nat.choose d k : R) * G ^ (d - k)).natDegree + (w ^ k).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ (Polynomial.C (Nat.choose d k : R)).natDegree + (G ^ (d - k)).natDegree +
                (w ^ k).natDegree := Nat.add_le_add_right Polynomial.natDegree_mul_le _
            _ = (G ^ (d - k)).natDegree + (w ^ k).natDegree := by simp
        have h2 : (G ^ (d - k)).natDegree = (d - k) * e := by
          rw [hG.natDegree_pow, hGe, mul_comm]
        have h3 : (w ^ k).natDegree ≤ k * (e - 1 - r) := by
          have hw_deg : w.natDegree ≤ e - 1 - r := by
            calc w.natDegree ≤ (Polynomial.C c).natDegree + (Polynomial.X ^ (e - 1 - r)).natDegree :=
                  Polynomial.natDegree_mul_le
              _ = e - 1 - r := by simp
          calc (w ^ k).natDegree ≤ k * w.natDegree := Polynomial.natDegree_pow_le
            _ ≤ k * (e - 1 - r) := Nat.mul_le_mul_left k hw_deg
        have h4 : (d - k) * e + k * (e - 1 - r) < e * d - (r + 1) := by
          have h5 : (d - k) * e + k * e = e * d := by
            calc (d - k) * e + k * e = (d - k + k) * e := by ring
              _ = d * e := by rw [Nat.sub_add_cancel hkd]
              _ = e * d := mul_comm d e
          have h6 : k * (e - 1 - r) + k * (r + 1) = k * e := by
            calc k * (e - 1 - r) + k * (r + 1) = k * ((e - 1 - r) + (r + 1)) := by ring
              _ = k * e := by congr 1; omega
          have h7 : r + 1 < k * (r + 1) := by nlinarith
          omega
        omega
    rcases hdeg_lt with hlt | h0
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    · rw [h0, Polynomial.coeff_zero]
  · intro h; exact absurd h1mem h

theorem exists_approx_root {R : Type*} [CommRing R] [Nontrivial R]
    (d e : ℕ) (hd : 1 ≤ d) (_he : 1 ≤ e) (hu : IsUnit (d : R))
    (F : Polynomial R) (hFmon : F.Monic) (hFdeg : F.natDegree = e * d) :
    ∃ G : Polynomial R, IsApproxRoot d e F G := by
  obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu
  -- Inductively build G_r with coeff j of (F - G_r^d) = 0 for all j ≥ e * d - r!
  have hstep : ∀ r : ℕ, r ≤ e →
      ∃ G : Polynomial R, G.Monic ∧ G.natDegree = e ∧
        ∀ j : ℕ, e * d - r ≤ j → (F - G ^ d).coeff j = 0 := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨Polynomial.X ^ e, Polynomial.monic_X_pow e, Polynomial.natDegree_X_pow e, fun j hj => ?_⟩
      rw [Nat.sub_zero] at hj
      rw [← pow_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
      by_cases hjeq : j = e * d
      · subst hjeq
        rw [ite_eq_left rfl, ← hFdeg]
        change F.leadingCoeff - 1 = 0
        rw [hFmon.leadingCoeff, sub_self]
      · rw [ite_eq_right hjeq,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
    | succ r ih =>
      intro hr
      obtain ⟨G, hGmon, hGdeg, hGcoeff⟩ := ih (by omega)
      let c : R := u * (F - G ^ d).coeff (e * d - (r + 1))
      let w : Polynomial R := Polynomial.C c * Polynomial.X ^ (e - 1 - r)
      let G' : Polynomial R := G + w
      have hw_deg : w.degree < G.degree := by
        rw [Polynomial.degree_eq_natDegree hGmon.ne_zero, hGdeg]
        by_cases hw0 : w = 0
        · simp [hw0]
        · rw [Polynomial.degree_eq_natDegree hw0]
          have : w.natDegree ≤ e - 1 - r := by
            calc w.natDegree ≤ (Polynomial.C c).natDegree + (Polynomial.X ^ (e - 1 - r)).natDegree :=
                  Polynomial.natDegree_mul_le
              _ = e - 1 - r := by simp
          exact_mod_cast (by omega : w.natDegree < e)
      have hG'mon : G'.Monic := hGmon.add_of_left hw_deg
      have hG'deg : G'.natDegree = e := by
        rw [Polynomial.natDegree_add_eq_left_of_degree_lt hw_deg, hGdeg]
      refine ⟨G', hG'mon, hG'deg, fun j hj => ?_⟩
      have hdiff : F - G' ^ d = (F - G ^ d) - (G' ^ d - G ^ d) := by ring
      rw [hdiff, Polynomial.coeff_sub, coeff_add_pow_top hGmon hGdeg d hd r (by omega) c j hj]
      by_cases hjeq : j = e * d - (r + 1)
      · subst hjeq
        rw [ite_eq_left rfl]
        dsimp only [c]
        rw [← mul_assoc, hu_eq, one_mul, sub_self]
      · rw [ite_eq_right hjeq, sub_zero]
        exact hGcoeff j (by omega)
  obtain ⟨G, hGmon, hGdeg, hGcoeff⟩ := hstep e le_rfl
  refine ⟨G, hGmon, hGdeg, fun j hj => hGcoeff j ?_⟩
  have h1 : (d - 1) * e = e * d - e := by
    have h2 : (d - 1) * e + e = e * d := by
      calc (d - 1) * e + e = (d - 1 + 1) * e := by ring
        _ = d * e := by rw [Nat.sub_add_cancel hd]
        _ = e * d := mul_comm d e
    omega
  omega

theorem approx_root_unique {R : Type*} [CommRing R] [Nontrivial R] [NoZeroDivisors R]
    (d e : ℕ) (hd : 1 ≤ d) (hu : IsUnit (d : R))
    {F G₁ G₂ : Polynomial R} (h1 : IsApproxRoot d e F G₁) (h2 : IsApproxRoot d e F G₂) :
    G₁ = G₂ := by
  by_contra hne
  let Δ : Polynomial R := G₁ - G₂
  have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hne
  have hΔ_lt : Δ.natDegree < e := by
    by_contra hge; push Not at hge
    have hle : Δ.natDegree ≤ e := by
      calc Δ.natDegree ≤ max G₁.natDegree G₂.natDegree := Polynomial.natDegree_sub_le _ _
        _ = e := by rw [h1.2.1, h2.2.1, max_self]
    have heq : Δ.natDegree = e := by omega
    have hlc : Δ.leadingCoeff = 0 := by
      change Δ.coeff Δ.natDegree = 0
      rw [heq, Polynomial.coeff_sub]
      have h1c : G₁.coeff e = 1 := by rw [← h1.2.1]; exact h1.1.leadingCoeff
      have h2c : G₂.coeff e = 1 := by rw [← h2.2.1]; exact h2.1.leadingCoeff
      rw [h1c, h2c, sub_self]
    exact Polynomial.leadingCoeff_ne_zero.mpr hΔ_ne hlc
  set m := Δ.natDegree
  let top : ℕ := (d - 1) * e + m
  have hdiff0 : (G₁ ^ d - G₂ ^ d).coeff top = 0 := by
    have hrew : G₁ ^ d - G₂ ^ d = (F - G₂ ^ d) - (F - G₁ ^ d) := by ring
    rw [hrew, Polynomial.coeff_sub, h2.2.2 top (by omega), h1.2.2 top (by omega), sub_self]
  have hbin : G₁ ^ d - G₂ ^ d =
      ∑ k ∈ Finset.Icc 1 d, Polynomial.C (Nat.choose d k : R) * G₂ ^ (d - k) * Δ ^ k := by
    have hG1 : G₁ = Δ + G₂ := by simp [Δ]
    rw [hG1, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
      mul_one, add_sub_cancel_right]
    refine Finset.sum_bij (fun k' _ => k' + 1) ?_ ?_ ?_ ?_
    · intro k' hk'; rw [Finset.mem_range] at hk'; rw [Finset.mem_Icc]; omega
    · intro a _ b _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k' _
      simp only [Nat.sub_add_eq, mul_comm, mul_assoc, Polynomial.C_eq_natCast]
  rw [hbin, poly_finset_sum_coeff] at hdiff0
  have h1mem : 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_rfl, hd⟩
  rw [Finset.sum_eq_single 1] at hdiff0
  · simp only [Nat.choose_one_right, pow_one, Polynomial.C_eq_natCast] at hdiff0
    have hrew : (d : Polynomial R) * G₂ ^ (d - 1) * Δ = Polynomial.C (d : R) * (G₂ ^ (d - 1) * Δ) := by
      simp only [Polynomial.C_eq_natCast]; ring
    rw [hrew, Polynomial.coeff_C_mul] at hdiff0
    have hdeg_prod : (G₂ ^ (d - 1) * Δ).natDegree = top := by
      have hmon : (G₂ ^ (d - 1)).Monic := h2.1.pow (d - 1)
      rw [hmon.natDegree_mul' hΔ_ne, h2.1.natDegree_pow, h2.2.1]
    have hlc_prod : (G₂ ^ (d - 1) * Δ).coeff top = Δ.leadingCoeff := by
      rw [← hdeg_prod]
      change (G₂ ^ (d - 1) * Δ).leadingCoeff = Δ.leadingCoeff
      rw [Polynomial.leadingCoeff_mul, (h2.1.pow (d - 1)).leadingCoeff, one_mul]
    rw [hlc_prod] at hdiff0
    have hlc0 : Δ.leadingCoeff = 0 := by
      obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu
      have h1 := congrArg (u * ·) hdiff0
      rw [← mul_assoc, mul_comm u (d : R), hu_eq, one_mul, mul_zero] at h1
      exact h1
    exact Polynomial.leadingCoeff_ne_zero.mpr hΔ_ne hlc0
  · intro k hk hk1
    have hk2 : 2 ≤ k := by have := Finset.mem_Icc.mp hk; omega
    have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
    have hdeg_lt : (Polynomial.C (Nat.choose d k : R) * G₂ ^ (d - k) * Δ ^ k).natDegree < top ∨
        Polynomial.C (Nat.choose d k : R) * G₂ ^ (d - k) * Δ ^ k = 0 := by
      by_cases h0 : Polynomial.C (Nat.choose d k : R) * G₂ ^ (d - k) * Δ ^ k = 0
      · exact Or.inr h0
      · left
        have h1d : (Polynomial.C (Nat.choose d k : R) * G₂ ^ (d - k) * Δ ^ k).natDegree ≤
            (G₂ ^ (d - k)).natDegree + (Δ ^ k).natDegree := by
          calc (Polynomial.C (Nat.choose d k : R) * G₂ ^ (d - k) * Δ ^ k).natDegree
              ≤ (Polynomial.C (Nat.choose d k : R) * G₂ ^ (d - k)).natDegree + (Δ ^ k).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ (Polynomial.C (Nat.choose d k : R)).natDegree + (G₂ ^ (d - k)).natDegree +
                (Δ ^ k).natDegree := Nat.add_le_add_right Polynomial.natDegree_mul_le _
            _ = (G₂ ^ (d - k)).natDegree + (Δ ^ k).natDegree := by simp
        have h2d : (G₂ ^ (d - k)).natDegree = (d - k) * e := by
          rw [h2.1.natDegree_pow, h2.2.1, mul_comm]
        have h3d : (Δ ^ k).natDegree ≤ k * m := Polynomial.natDegree_pow_le
        have h4d : (d - k) * e + k * m < (d - 1) * e + m := by
          have hsub : (d - 1) * e = (d - k) * e + (k - 1) * e := by
            calc (d - 1) * e = ((d - k) + (k - 1)) * e := by congr 1; omega
              _ = (d - k) * e + (k - 1) * e := by ring
          have hkm : k * m = (k - 1) * m + m := by
            calc k * m = ((k - 1) + 1) * m := by congr 1; omega
              _ = (k - 1) * m + m := by ring
          have hlt' : (k - 1) * m < (k - 1) * e := Nat.mul_lt_mul_of_pos_left hΔ_lt (by omega)
          omega
        omega
    rcases hdeg_lt with hlt | h0
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    · rw [h0, Polynomial.coeff_zero]
  · intro h; exact absurd h1mem h

/-! ### 2. Lagrange sup-valuation `normGe` and `H₀`-adic digit bounds -/

section LagrangeBounds

variable {k : Type*} [Field k]
variable {e : ℕ} (α : Fin e → LaurentSeries k)

def H0Poly : Polynomial (LaurentSeries k) :=
  ∏ j : Fin e, (Polynomial.X - Polynomial.C (α j))

lemma H0Poly_monic : (H0Poly α).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (α j))

lemma H0Poly_natDegree : (H0Poly α).natDegree = e := by
  rw [H0Poly, Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (α j))]
  simp

lemma H0Poly_eval_α (j : Fin e) : (H0Poly α).eval (α j) = 0 := by
  rw [H0Poly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

lemma H0Poly_deriv_eval_α (j : Fin e) :
    (H0Poly α).derivative.eval (α j) = ∏ r ∈ Finset.univ.erase j, (α j - α r) := by
  classical
  rw [H0Poly, derivative_prod_X_sub_C, eval_finset_sum]
  rw [Finset.sum_eq_single j]
  · rw [Polynomial.eval_prod]
    apply Finset.prod_congr rfl
    intro r _; simp
  · intro b _ hb
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb.symm, Finset.mem_univ _⟩) (by simp)
  · intro h; exact absurd (Finset.mem_univ j) h

def degLt (e : ℕ) (Q : Polynomial (LaurentSeries k)) : Prop :=
  ∀ j : ℕ, e ≤ j → Q.coeff j = 0

lemma degLt_zero : degLt e (0 : Polynomial (LaurentSeries k)) := fun _ _ => rfl

lemma degLt_add {P Q : Polynomial (LaurentSeries k)} (hP : degLt e P) (hQ : degLt e Q) :
    degLt e (P + Q) := fun j hj => by rw [Polynomial.coeff_add, hP j hj, hQ j hj, add_zero]

lemma degLt_sub {P Q : Polynomial (LaurentSeries k)} (hP : degLt e P) (hQ : degLt e Q) :
    degLt e (P - Q) := fun j hj => by rw [Polynomial.coeff_sub, hP j hj, hQ j hj, sub_self]

lemma degLt_neg {P : Polynomial (LaurentSeries k)} (hP : degLt e P) :
    degLt e (-P) := fun j hj => by rw [Polynomial.coeff_neg, hP j hj, neg_zero]

lemma degLt_C_mul (c : LaurentSeries k) {P : Polynomial (LaurentSeries k)} (hP : degLt e P) :
    degLt e (Polynomial.C c * P) := fun j hj => by rw [Polynomial.coeff_C_mul, hP j hj, mul_zero]

lemma degLt_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (LaurentSeries k))
    (h : ∀ i ∈ s, degLt e (f i)) : degLt e (∑ i ∈ s, f i) := by
  intro j hj
  rw [poly_finset_sum_coeff]
  exact Finset.sum_eq_zero fun i hi => h i hi j hj

lemma degLt_of_natDegree_lt {P : Polynomial (LaurentSeries k)} (h : P.natDegree < e) :
    degLt e P := fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma natDegree_lt_of_degLt {P : Polynomial (LaurentSeries k)} (he : 1 ≤ e) (h : degLt e P) :
    P.natDegree < e := by
  by_cases h0 : P = 0
  · rw [h0, Polynomial.natDegree_zero]; omega
  · by_contra hge; push Not at hge
    exact Polynomial.leadingCoeff_ne_zero.mpr h0 (h P.natDegree hge)

lemma degLt_modByMonic_H0 (A : Polynomial (LaurentSeries k)) :
    degLt e (A %ₘ H0Poly α) := by
  by_cases h0 : A %ₘ H0Poly α = 0
  · rw [h0]; exact degLt_zero
  · have hdeg := Polynomial.degree_modByMonic_lt A (H0Poly_monic α)
    rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree (H0Poly_monic α).ne_zero,
      H0Poly_natDegree] at hdeg
    exact degLt_of_natDegree_lt (WithBot.coe_lt_coe.mp hdeg)

lemma eq_zero_of_degLt_eval_eq_zero (he : 1 ≤ e) (hinj : Function.Injective α)
    {Q : Polynomial (LaurentSeries k)} (hQ : degLt e Q)
    (heval : ∀ j : Fin e, Q.eval (α j) = 0) : Q = 0 := by
  classical
  by_contra hne
  have hsub : (Finset.univ.image α).val ⊆ Q.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨j, _, rfl⟩ := hx
    exact (Polynomial.mem_roots hne).mpr (heval j)
  have hcard : e ≤ Multiset.card Q.roots := by
    calc e = Fintype.card (Fin e) := (Fintype.card_fin e).symm
      _ = (Finset.univ.image α).card := (Finset.card_image_of_injective _ hinj).symm
      _ = Multiset.card (Finset.univ.image α).val := rfl
      _ ≤ Multiset.card Q.roots := Multiset.card_le_card (Multiset.le_iff_subset (Finset.univ.image α).nodup |>.mpr hsub)
  have hle := Polynomial.card_roots' Q
  have hlt := natDegree_lt_of_degLt he hQ
  omega

lemma lagrange_basis_degLt (j : Fin e) :
    degLt e (∏ r ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α r))) := by
  classical
  have hdeg : (∏ r ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α r))).natDegree = e - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C (α r))]
    simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  have he1 : 1 ≤ e := Fin.pos j
  exact degLt_of_natDegree_lt (by omega)

lemma lagrange_interp (he : 1 ≤ e) (hinj : Function.Injective α)
    {Q : Polynomial (LaurentSeries k)} (hQ : degLt e Q) :
    Q = ∑ j : Fin e, Polynomial.C (Q.eval (α j) / (H0Poly α).derivative.eval (α j)) *
          ∏ r ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α r)) := by
  classical
  have hH'_ne : ∀ j : Fin e, (H0Poly α).derivative.eval (α j) ≠ 0 := by
    intro j
    rw [H0Poly_deriv_eval_α]
    exact Finset.prod_ne_zero_iff.mpr fun r hr =>
      sub_ne_zero.mpr (fun heq => (Finset.mem_erase.mp hr).1 (hinj heq).symm)
  apply sub_eq_zero.mp
  apply eq_zero_of_degLt_eval_eq_zero α he hinj
  · exact degLt_sub hQ (degLt_sum _ _ fun j _ => degLt_C_mul _ (lagrange_basis_degLt α j))
  · intro i
    rw [Polynomial.eval_sub, eval_finset_sum]
    rw [Finset.sum_eq_single i]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hprod : (∏ r ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α r)).eval (α i)) =
          (H0Poly α).derivative.eval (α i) := by
        rw [H0Poly_deriv_eval_α]
        apply Finset.prod_congr rfl; intro r _; simp
      rw [hprod, div_mul_cancel₀ _ (hH'_ne i), sub_self]
    · intro j _ hji
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have h0 : (∏ r ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α r)).eval (α i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) (by simp)
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- `normGe α Q r` means `deg Q < e` and `v_s(Q(α_j)) ≥ r` for all `j : Fin e`. -/
def normGe (Q : Polynomial (LaurentSeries k)) (r : ℤ) : Prop :=
  degLt e Q ∧ ∀ j : Fin e, valGe (Q.eval (α j)) r

lemma normGe_zero (r : ℤ) : normGe α 0 r :=
  ⟨degLt_zero, fun _ => by simpa using valGe_zero r⟩

lemma normGe_mono {Q : Polynomial (LaurentSeries k)} {r₁ r₂ : ℤ}
    (h : normGe α Q r₁) (hle : r₂ ≤ r₁) : normGe α Q r₂ :=
  ⟨h.1, fun j => valGe_mono (h.2 j) hle⟩

lemma normGe_add {P Q : Polynomial (LaurentSeries k)} {r : ℤ}
    (hP : normGe α P r) (hQ : normGe α Q r) : normGe α (P + Q) r :=
  ⟨degLt_add hP.1 hQ.1, fun j => by rw [Polynomial.eval_add]; exact valGe_add (hP.2 j) (hQ.2 j)⟩

lemma normGe_sub {P Q : Polynomial (LaurentSeries k)} {r : ℤ}
    (hP : normGe α P r) (hQ : normGe α Q r) : normGe α (P - Q) r :=
  ⟨degLt_sub hP.1 hQ.1, fun j => by rw [Polynomial.eval_sub]; exact valGe_sub (hP.2 j) (hQ.2 j)⟩

lemma normGe_C_mul {c : LaurentSeries k} {r₁ r₂ : ℤ} (hc : valGe c r₁)
    {Q : Polynomial (LaurentSeries k)} (hQ : normGe α Q r₂) :
    normGe α (Polynomial.C c * Q) (r₁ + r₂) :=
  ⟨degLt_C_mul c hQ.1, fun j => by
    rw [Polynomial.eval_mul, Polynomial.eval_C]; exact valGe_mul hc (hQ.2 j)⟩

lemma normGe_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (LaurentSeries k)) (r : ℤ)
    (h : ∀ i ∈ s, normGe α (f i) r) : normGe α (∑ i ∈ s, f i) r :=
  ⟨degLt_sum s f fun i hi => (h i hi).1, fun j => by
    rw [eval_finset_sum]
    exact valGe_sum s _ r fun i hi => (h i hi).2 j⟩

/-- Key 5-line divided-difference bound: `‖(Q - Q(α_j)) / (Y - α_j)‖_α ≥ ‖Q‖_α - (m_h - 1)`. -/
lemma divided_diff_normGe (he : 1 ≤ e) {m_h M : ℤ}
    (hsep : ∀ i j : Fin e, i ≠ j → α i - α j ≠ 0 ∧ (α i - α j).order < m_h)
    (hH0' : ∀ j : Fin e, (H0Poly α).derivative.eval (α j) ≠ 0 ∧
      ((H0Poly α).derivative.eval (α j)).order = M)
    {Q : Polynomial (LaurentSeries k)} {r : ℤ} (hQ : normGe α Q r) (j : Fin e) :
    ∃ D : Polynomial (LaurentSeries k),
      Q - Polynomial.C (Q.eval (α j)) = (Polynomial.X - Polynomial.C (α j)) * D ∧
      normGe α D (r - (m_h - 1)) := by
  classical
  have hinj : Function.Injective α := by
    intro a b hab
    by_contra hne
    exact (hsep a b hne).1 (sub_eq_zero.mpr hab)
  let D : Polynomial (LaurentSeries k) :=
    ∑ i ∈ Finset.univ.erase j,
      Polynomial.C ((Q.eval (α i) - Q.eval (α j)) / (H0Poly α).derivative.eval (α i)) *
      ∏ s ∈ (Finset.univ.erase i).erase j, (Polynomial.X - Polynomial.C (α s))
  have hQsub_deg : degLt e (Q - Polynomial.C (Q.eval (α j))) :=
    degLt_sub hQ.1 (degLt_of_natDegree_lt (by simp; omega))
  have hfac : Q - Polynomial.C (Q.eval (α j)) = (Polynomial.X - Polynomial.C (α j)) * D := by
    have hlag := lagrange_interp α he hinj hQsub_deg
    rw [hlag]
    simp only [Polynomial.eval_sub, Polynomial.eval_C]
    rw [Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [sub_self, zero_div, map_zero, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    have hji : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ hji]
    ring
  have hD_deg : degLt e D := by
    apply degLt_sum
    intro i hi
    apply degLt_C_mul
    have hdeg : (∏ s ∈ (Finset.univ.erase i).erase j, (Polynomial.X - Polynomial.C (α s))).natDegree < e := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun s _ => Polynomial.monic_X_sub_C (α s))]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      have hle : ((Finset.univ.erase i).erase j).card ≤ (Finset.univ : Finset (Fin e)).card - 1 := by
        calc ((Finset.univ.erase i).erase j).card ≤ (Finset.univ.erase i).card := Finset.card_erase_le
          _ = (Finset.univ : Finset (Fin e)).card - 1 := Finset.card_erase_of_mem (Finset.mem_univ i)
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    exact degLt_of_natDegree_lt hdeg
  refine ⟨D, hfac, hD_deg, fun l => ?_⟩
  by_cases hlj : l = j
  · subst hlj
    rw [eval_finset_sum]
    apply valGe_sum
    intro i hi
    have hij : i ≠ l := (Finset.mem_erase.mp hi).1
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hprod_eq : (∏ s ∈ (Finset.univ.erase i).erase l, (Polynomial.X - Polynomial.C (α s)).eval (α l)) =
        (H0Poly α).derivative.eval (α l) / (α l - α i) := by
      have h1 : (α l - α i) *
          ∏ s ∈ (Finset.univ.erase i).erase l, (Polynomial.X - Polynomial.C (α s)).eval (α l) =
          (H0Poly α).derivative.eval (α l) := by
        rw [H0Poly_deriv_eval_α]
        have hmem : i ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        rw [← Finset.mul_prod_erase _ _ hmem]
        congr 1
        apply Finset.prod_congr
        · ext s; simp [and_comm]
        · intro s _; simp
      exact eq_div_of_mul_eq (hsep l i hij.symm).1 (by rw [mul_comm]; exact h1)
    rw [hprod_eq]
    have hrew : (Q.eval (α i) - Q.eval (α l)) / (H0Poly α).derivative.eval (α i) *
        ((H0Poly α).derivative.eval (α l) / (α l - α i)) =
        ((Q.eval (α i) - Q.eval (α l)) / (α l - α i)) *
        ((H0Poly α).derivative.eval (α l) / (H0Poly α).derivative.eval (α i)) := by ring
    rw [hrew]
    have hv1 : valGe ((Q.eval (α i) - Q.eval (α l)) / (α l - α i)) (r - (m_h - 1)) := by
      have h1 := valGe_div (valGe_sub (hQ.2 i) (hQ.2 l)) (hsep l i hij.symm).1 rfl
      exact valGe_mono h1 (by have := (hsep l i hij.symm).2; omega)
    have hv2 : valGe ((H0Poly α).derivative.eval (α l) / (H0Poly α).derivative.eval (α i)) 0 := by
      have h1 := valGe_div (valGe_of_ne_zero (hH0' l).1) (hH0' i).1 (hH0' i).2
      rw [(hH0' l).2, sub_self] at h1
      exact h1
    simpa using valGe_mul hv1 hv2
  · have hev := congrArg (Polynomial.eval (α l)) hfac
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at hev
    have hDeq : D.eval (α l) = (Q.eval (α l) - Q.eval (α j)) / (α l - α j) :=
      eq_div_of_mul_eq (hsep l j hlj).1 (by rw [mul_comm]; exact hev.symm)
    rw [hDeq]
    have h1 := valGe_div (valGe_sub (hQ.2 l) (hQ.2 j)) (hsep l j hlj).1 rfl
    exact valGe_mono h1 (by have := (hsep l j hlj).2; omega)

/-- Product of two degree-`< e` polynomials split mod `H₀`:
`(Q₁ * Q₂) %ₘ H₀` has `normGe _ (r₁ + r₂)` and `(Q₁ * Q₂) /ₘ H₀` has `normGe _ (r₁ + r₂ - (M + m_h - 1))`. -/
lemma mul_divMod_H0_normGe (he : 1 ≤ e) {m_h M : ℤ}
    (hsep : ∀ i j : Fin e, i ≠ j → α i - α j ≠ 0 ∧ (α i - α j).order < m_h)
    (hH0' : ∀ j : Fin e, (H0Poly α).derivative.eval (α j) ≠ 0 ∧
      ((H0Poly α).derivative.eval (α j)).order = M)
    {Q₁ Q₂ : Polynomial (LaurentSeries k)} {r₁ r₂ : ℤ}
    (h1 : normGe α Q₁ r₁) (h2 : normGe α Q₂ r₂) :
    normGe α ((Q₁ * Q₂) %ₘ H0Poly α) (r₁ + r₂) ∧
    normGe α ((Q₁ * Q₂) /ₘ H0Poly α) (r₁ + r₂ - (M + m_h - 1)) := by
  classical
  have hinj : Function.Injective α := by
    intro a b hab
    by_contra hne
    exact (hsep a b hne).1 (sub_eq_zero.mpr hab)
  have hrem_norm : normGe α ((Q₁ * Q₂) %ₘ H0Poly α) (r₁ + r₂) := by
    refine ⟨degLt_modByMonic_H0 α _, fun j => ?_⟩
    have hdiv := Polynomial.modByMonic_add_div (Q₁ * Q₂) (H0Poly α)
    have hev := congrArg (Polynomial.eval (α j)) hdiv
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, H0Poly_eval_α,
      zero_mul, add_zero] at hev
    rw [hev]
    exact valGe_mul (h1.2 j) (h2.2 j)
  -- Express Q₁ * Q₂ = rem' + H₀ * quot' directly via Lagrange on Q₁ and divided diff on Q₂!
  choose D hD_eq hD_norm using fun j : Fin e => divided_diff_normGe α he hsep hH0' h2 j
  let c : Fin e → LaurentSeries k := fun j => Q₁.eval (α j) / (H0Poly α).derivative.eval (α j)
  let rem' : Polynomial (LaurentSeries k) :=
    ∑ j : Fin e, Polynomial.C (c j * Q₂.eval (α j)) *
      ∏ s ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α s))
  let quot' : Polynomial (LaurentSeries k) := ∑ j : Fin e, Polynomial.C (c j) * D j
  have hdecomp : Q₁ * Q₂ = rem' + H0Poly α * quot' := by
    have hQ1 := lagrange_interp α he hinj h1.1
    conv_lhs => rw [hQ1]
    rw [Finset.sum_mul, Finset.mul_sum]
    dsimp only [rem', quot']
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hQ2_split : Q₂ = Polynomial.C (Q₂.eval (α j)) + (Polynomial.X - Polynomial.C (α j)) * D j := by
      linear_combination hD_eq j
    have hH0_split : (Polynomial.X - Polynomial.C (α j)) *
        ∏ s ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α s)) = H0Poly α :=
      Finset.mul_prod_erase Finset.univ (fun s => Polynomial.X - Polynomial.C (α s)) (Finset.mem_univ j)
    conv_lhs => rw [hQ2_split]
    rw [mul_add, map_mul]
    congr 1
    · ring
    · calc Polynomial.C (c j) * (∏ s ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α s))) *
            ((Polynomial.X - Polynomial.C (α j)) * D j)
          = ((Polynomial.X - Polynomial.C (α j)) *
              ∏ s ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α s))) *
            (Polynomial.C (c j) * D j) := by ring
        _ = H0Poly α * (Polynomial.C (c j) * D j) := by rw [hH0_split]
  have hrem'_deg : degLt e rem' :=
    degLt_sum _ _ fun j _ => degLt_C_mul _ (lagrange_basis_degLt α j)
  have hquot_eq : (Q₁ * Q₂) /ₘ H0Poly α = quot' := by
    have hdiv := Polynomial.modByMonic_add_div (Q₁ * Q₂) (H0Poly α)
    have hsub : H0Poly α * ((Q₁ * Q₂) /ₘ H0Poly α - quot') = rem' - (Q₁ * Q₂) %ₘ H0Poly α := by
      linear_combination hdiv + hdecomp
    have hrem_zero : rem' - (Q₁ * Q₂) %ₘ H0Poly α = 0 := by
      by_contra hne
      have hdeg_lt : (rem' - (Q₁ * Q₂) %ₘ H0Poly α).natDegree < e :=
        natDegree_lt_of_degLt he (degLt_sub hrem'_deg (degLt_modByMonic_H0 α _))
      have hq_ne : (Q₁ * Q₂) /ₘ H0Poly α - quot' ≠ 0 := fun h0 => hne (by simp [← hsub, h0])
      have hdeg_ge : e ≤ (H0Poly α * ((Q₁ * Q₂) /ₘ H0Poly α - quot')).natDegree := by
        rw [(H0Poly_monic α).natDegree_mul' hq_ne, H0Poly_natDegree]; omega
      rw [hsub] at hdeg_ge; omega
    rw [hrem_zero] at hsub
    have h0 := (mul_eq_zero.mp hsub).resolve_left (H0Poly_monic α).ne_zero
    exact sub_eq_zero.mp h0
  refine ⟨hrem_norm, ?_⟩
  rw [hquot_eq]
  apply normGe_sum
  intro j _
  have hc_val : valGe (c j) (r₁ - M) := valGe_div (h1.2 j) (hH0' j).1 (hH0' j).2
  have hterm := normGe_C_mul α hc_val (hD_norm j)
  exact normGe_mono α hterm (by omega)

/-- `H₀`-adic digit bound for a product of `m ≥ 1` polynomials of degree `< e`:
`∏ i, P i = ∑ t : Fin m, A t * H₀^t` with `normGe (A t) ((∑ i, r i) - t * (M + m_h - 1))`. -/
lemma h0_adic_prod_normGe (he : 1 ≤ e) {m_h M : ℤ}
    (hsep : ∀ i j : Fin e, i ≠ j → α i - α j ≠ 0 ∧ (α i - α j).order < m_h)
    (hH0' : ∀ j : Fin e, (H0Poly α).derivative.eval (α j) ≠ 0 ∧
      ((H0Poly α).derivative.eval (α j)).order = M) :
    ∀ (m : ℕ) (_hm : 1 ≤ m) (P : Fin m → Polynomial (LaurentSeries k)) (r : Fin m → ℤ),
      (∀ i : Fin m, normGe α (P i) (r i)) →
      ∃ A : Fin m → Polynomial (LaurentSeries k),
        (∏ i : Fin m, P i) = ∑ t : Fin m, A t * H0Poly α ^ (t : ℕ) ∧
        ∀ t : Fin m, normGe α (A t) ((∑ i : Fin m, r i) - (t : ℤ) * (M + m_h - 1)) := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ P r hP
    cases m with
    | zero =>
      refine ⟨fun _ => P 0, ?_, ?_⟩
      · simp
      · intro t; fin_cases t; simpa using hP 0
    | succ m' =>
      let P' : Fin (m' + 1) → Polynomial (LaurentSeries k) := fun i => P i.castSucc
      let r' : Fin (m' + 1) → ℤ := fun i => r i.castSucc
      obtain ⟨A', hA'_eq, hA'_norm⟩ := ih (by omega) P' r' (fun i => hP i.castSucc)
      let Plast := P (Fin.last (m' + 1))
      let rlast := r (Fin.last (m' + 1))
      have hlast : normGe α Plast rlast := hP (Fin.last (m' + 1))
      let Rem : Fin (m' + 1) → Polynomial (LaurentSeries k) :=
        fun t => (A' t * Plast) %ₘ H0Poly α
      let Quot : Fin (m' + 1) → Polynomial (LaurentSeries k) :=
        fun t => (A' t * Plast) /ₘ H0Poly α
      let A : Fin (m' + 2) → Polynomial (LaurentSeries k) := fun t =>
        (if ht : t.1 < m' + 1 then Rem ⟨t.1, ht⟩ else 0) +
        (if ht0 : 0 < t.1 then Quot ⟨t.1 - 1, by omega⟩ else 0)
      refine ⟨A, ?_, ?_⟩
      · rw [Fin.prod_univ_castSucc]
        change (∏ i : Fin (m' + 1), P' i) * Plast = _
        rw [hA'_eq, Finset.sum_mul]
        have hstep : ∑ t : Fin (m' + 1), A' t * H0Poly α ^ (t : ℕ) * Plast =
            (∑ t : Fin (m' + 1), Rem t * H0Poly α ^ (t : ℕ)) +
            (∑ t : Fin (m' + 1), Quot t * H0Poly α ^ ((t : ℕ) + 1)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro t _
          have hdiv := Polynomial.modByMonic_add_div (A' t * Plast) (H0Poly α)
          calc A' t * H0Poly α ^ (t : ℕ) * Plast
              = (A' t * Plast) * H0Poly α ^ (t : ℕ) := by ring
            _ = (Rem t + H0Poly α * Quot t) * H0Poly α ^ (t : ℕ) := by rw [← hdiv]
            _ = Rem t * H0Poly α ^ (t : ℕ) + Quot t * H0Poly α ^ ((t : ℕ) + 1) := by
              rw [pow_succ]; ring
        rw [hstep]
        -- Match RHS ∑ t : Fin (m' + 2), A t * H₀^t
        have hrhs : ∑ t : Fin (m' + 2), A t * H0Poly α ^ (t : ℕ) =
            (∑ t : Fin (m' + 2), (if ht : t.1 < m' + 1 then Rem ⟨t.1, ht⟩ else 0) * H0Poly α ^ (t : ℕ)) +
            (∑ t : Fin (m' + 2), (if ht0 : 0 < t.1 then Quot ⟨t.1 - 1, by omega⟩ else 0) * H0Poly α ^ (t : ℕ)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro t _; simp only [A, add_mul]
        rw [hrhs]
        congr 1
        · conv_rhs => rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, zero_mul, add_zero]
          apply Finset.sum_congr rfl
          intro t _
          simp only [Fin.val_castSucc, dite_eq_left t.isLt, Fin.eta]
        · conv_rhs => rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, zero_mul, zero_add]
          apply Finset.sum_congr rfl
          intro t _
          simp
      · intro t
        have hsum_r : ∑ i : Fin (m' + 2), r i = (∑ i : Fin (m' + 1), r' i) + rlast :=
          Fin.sum_univ_castSucc r
        rw [hsum_r]
        apply normGe_add
        · split_ifs with ht
          · have hdm := mul_divMod_H0_normGe α he hsep hH0' (hA'_norm ⟨t.1, ht⟩) hlast
            exact normGe_mono α hdm.1 (by dsimp; omega)
          · exact normGe_zero α _
        · split_ifs with ht0
          · have hdm := mul_divMod_H0_normGe α he hsep hH0' (hA'_norm ⟨t.1 - 1, by omega⟩) hlast
            have hcast : (((t.1 - 1 : ℕ) : ℤ)) = (t.1 : ℤ) - 1 := by omega
            refine normGe_mono α hdm.2 ?_
            dsimp only
            rw [hcast]; ring_nf; rfl
          · exact normGe_zero α _

/-- Dividing an `H₀`-adic sum `∑_{t < m} A t * H₀^t` (shifted by `H₀^{d-m}`) by `H₀^{d-1}` extracts `A (m - 1)`! -/
lemma divByMonic_H0_adic_top (he : 1 ≤ e) {m d : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d)
    (A : Fin m → Polynomial (LaurentSeries k)) (hA : ∀ t, degLt e (A t)) :
    ((∑ t : Fin m, A t * H0Poly α ^ (t : ℕ)) * H0Poly α ^ (d - m)) /ₘ (H0Poly α ^ (d - 1)) =
      A ⟨m - 1, by omega⟩ := by
  have hmon : (H0Poly α ^ (d - 1)).Monic := (H0Poly_monic α).pow (d - 1)
  let low : Polynomial (LaurentSeries k) :=
    (∑ t ∈ (Finset.univ : Finset (Fin m)).filter (fun t => t.1 < m - 1),
      A t * H0Poly α ^ (t : ℕ)) * H0Poly α ^ (d - m)
  have hsplit : (∑ t : Fin m, A t * H0Poly α ^ (t : ℕ)) * H0Poly α ^ (d - m) =
      low + H0Poly α ^ (d - 1) * A ⟨m - 1, by omega⟩ := by
    have hmem : (⟨m - 1, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
    have hfilt : (Finset.univ : Finset (Fin m)).erase ⟨m - 1, by omega⟩ =
        (Finset.univ : Finset (Fin m)).filter (fun t => t.1 < m - 1) := by
      ext t; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
      constructor
      · intro hne; have := t.isLt; have : t.1 ≠ m - 1 := fun h => hne (Fin.ext h); omega
      · intro hlt heq; have hval : t.1 = m - 1 := congrArg Fin.val heq; omega
    rw [← Finset.add_sum_erase _ _ hmem, hfilt, add_mul, add_comm]
    congr 1
    rw [mul_assoc, ← pow_add, show m - 1 + (d - m) = d - 1 by omega, mul_comm]
  have hlow_deg : low.degree < (H0Poly α ^ (d - 1)).degree := by
    by_cases hlow0 : low = 0
    · rw [hlow0, Polynomial.degree_zero]
      exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hmon.ne_zero)
    · rw [Polynomial.degree_eq_natDegree hmon.ne_zero, (H0Poly_monic α).natDegree_pow,
        H0Poly_natDegree, Polynomial.degree_eq_natDegree hlow0]
      have hsum_lt : (∑ t ∈ (Finset.univ : Finset (Fin m)).filter (fun t => t.1 < m - 1),
          A t * H0Poly α ^ (t : ℕ)).natDegree < (m - 1) * e ∨
          (∑ t ∈ (Finset.univ : Finset (Fin m)).filter (fun t => t.1 < m - 1),
          A t * H0Poly α ^ (t : ℕ)) = 0 := by
        by_cases hs0 : (∑ t ∈ (Finset.univ : Finset (Fin m)).filter (fun t => t.1 < m - 1),
            A t * H0Poly α ^ (t : ℕ)) = 0
        · exact Or.inr hs0
        · left
          have hm1_pos : 0 < (m - 1) * e := by
            by_contra h0
            have hm1 : m = 1 := by
              by_contra hne1
              exact h0 (Nat.mul_pos (by omega) he)
            apply hs0
            apply Finset.sum_eq_zero
            intro t ht; have := (Finset.mem_filter.mp ht).2; omega
          have hbound : ∀ s : Finset (Fin m), (∀ t ∈ s, t.1 < m - 1) →
              (∑ t ∈ s, A t * H0Poly α ^ (t : ℕ)).natDegree < (m - 1) * e := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; rw [Finset.sum_empty, Polynomial.natDegree_zero]; exact hm1_pos
            | insert a s ha ih =>
              intro hs
              rw [Finset.sum_insert ha]
              have ha_lt : (A a * H0Poly α ^ (a : ℕ)).natDegree < (m - 1) * e := by
                have halt : a.1 < m - 1 := hs a (Finset.mem_insert_self a s)
                have h1 : (A a * H0Poly α ^ (a : ℕ)).natDegree ≤
                    (A a).natDegree + (H0Poly α ^ (a : ℕ)).natDegree := Polynomial.natDegree_mul_le
                have h2 : (A a).natDegree < e := natDegree_lt_of_degLt he (hA a)
                have h3 : (H0Poly α ^ (a : ℕ)).natDegree = a.1 * e := by
                  rw [(H0Poly_monic α).natDegree_pow, H0Poly_natDegree, mul_comm]
                have h4 : a.1 * e + e ≤ (m - 1) * e := by
                  have : (a.1 + 1) * e ≤ (m - 1) * e := Nat.mul_le_mul_right e (by omega)
                  linarith
                omega
              have hs_lt : (∑ t ∈ s, A t * H0Poly α ^ (t : ℕ)).natDegree < (m - 1) * e :=
                ih (fun t ht => hs t (Finset.mem_insert_of_mem ht))
              exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ha_lt hs_lt)
          exact hbound _ (fun t ht => (Finset.mem_filter.mp ht).2)
      rcases hsum_lt with hlt | hs0
      · have hlow_lt : low.natDegree < (d - 1) * e := by
          calc low.natDegree
              ≤ (∑ t ∈ (Finset.univ : Finset (Fin m)).filter (fun t => t.1 < m - 1),
                  A t * H0Poly α ^ (t : ℕ)).natDegree + (H0Poly α ^ (d - m)).natDegree :=
                Polynomial.natDegree_mul_le
            _ < (m - 1) * e + (d - m) * e := by
                rw [(H0Poly_monic α).natDegree_pow, H0Poly_natDegree, mul_comm (d - m) e]
                omega
            _ = (d - 1) * e := by
                calc (m - 1) * e + (d - m) * e = ((m - 1) + (d - m)) * e := by ring
                  _ = (d - 1) * e := by congr 1; omega
        exact_mod_cast hlow_lt
      · exact absurd (by simp [low, hs0]) hlow0
  have hdiv := Polynomial.modByMonic_add_div
    ((∑ t : Fin m, A t * H0Poly α ^ (t : ℕ)) * H0Poly α ^ (d - m)) (H0Poly α ^ (d - 1))
  have hsub : H0Poly α ^ (d - 1) *
      (((∑ t : Fin m, A t * H0Poly α ^ (t : ℕ)) * H0Poly α ^ (d - m)) /ₘ (H0Poly α ^ (d - 1)) -
        A ⟨m - 1, by omega⟩) =
      low - ((∑ t : Fin m, A t * H0Poly α ^ (t : ℕ)) * H0Poly α ^ (d - m)) %ₘ (H0Poly α ^ (d - 1)) := by
    linear_combination hdiv + hsplit
  have hrem_deg : (low - ((∑ t : Fin m, A t * H0Poly α ^ (t : ℕ)) * H0Poly α ^ (d - m)) %ₘ (H0Poly α ^ (d - 1))).degree <
      (H0Poly α ^ (d - 1)).degree := by
    exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
      (max_lt hlow_deg (Polynomial.degree_modByMonic_lt _ hmon))
  by_contra hne
  have hq_ne : ((∑ t : Fin m, A t * H0Poly α ^ (t : ℕ)) * H0Poly α ^ (d - m)) /ₘ (H0Poly α ^ (d - 1)) -
      A ⟨m - 1, by omega⟩ ≠ 0 := sub_ne_zero.mpr hne
  have hge : (H0Poly α ^ (d - 1)).degree ≤
      (H0Poly α ^ (d - 1) * (((∑ t : Fin m, A t * H0Poly α ^ (t : ℕ)) * H0Poly α ^ (d - m)) /ₘ (H0Poly α ^ (d - 1)) -
        A ⟨m - 1, by omega⟩)).degree := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero,
      Polynomial.degree_eq_natDegree (mul_ne_zero hmon.ne_zero hq_ne),
      hmon.natDegree_mul' hq_ne]
    exact_mod_cast Nat.le_add_right _ _
  rw [hsub] at hge
  exact not_lt_of_ge hge hrem_deg

/-- Translating between `normGe` and coefficient valuations. -/
lemma normGe_coeff_bounds (he : 1 ≤ e) {M : ℤ}
    (hinj : Function.Injective α)
    (hH0' : ∀ j : Fin e, (H0Poly α).derivative.eval (α j) ≠ 0 ∧
      ((H0Poly α).derivative.eval (α j)).order = M) :
    ∃ C₀ C₁ : ℤ,
      (∀ (Q : Polynomial (LaurentSeries k)) (r : ℤ), normGe α Q r →
        ∀ i : ℕ, valGe (Q.coeff i) (r - C₀)) ∧
      (∀ (Q : Polynomial (LaurentSeries k)) (r : ℤ), degLt e Q →
        (∀ i : ℕ, i < e → valGe (Q.coeff i) r) → normGe α Q (r - C₁)) := by
  classical
  -- Find lower bound -K (K ≥ 0) for orders of all α j
  let K : ℤ := (Finset.univ : Finset (Fin e)).sup' ⟨⟨0, he⟩, Finset.mem_univ _⟩
    (fun j => max 0 (-(α j).order))
  have hK_nn : 0 ≤ K := le_trans (le_max_left 0 _)
    (Finset.le_sup' (fun j => max 0 (-(α j).order)) (Finset.mem_univ ⟨0, he⟩))
  have hα_val : ∀ j : Fin e, valGe (α j) (-K) := by
    intro j
    by_cases h0 : α j = 0
    · rw [h0]; exact valGe_zero _
    · have hle : -(α j).order ≤ K := le_trans (le_max_right 0 _)
        (Finset.le_sup' (fun j => max 0 (-(α j).order)) (Finset.mem_univ j))
      exact valGe_mono (valGe_of_ne_zero h0) (by omega)
  have hbasis_coeff : ∀ (s : Finset (Fin e)) (i : ℕ),
      valGe ((∏ r ∈ s, (Polynomial.X - Polynomial.C (α r))).coeff i) (-(s.card : ℤ) * K) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro i
      simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, neg_zero, zero_mul,
        Polynomial.coeff_one]
      split_ifs
      · exact valGe_C 1
      · exact valGe_zero 0
    | insert a s ha ih =>
      intro i
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have h2 : valGe (α a * (∏ r ∈ s, (Polynomial.X - Polynomial.C (α r))).coeff i)
          (-((s.card : ℤ) + 1) * K) := by
        have hm := valGe_mul (hα_val a) (ih i)
        exact valGe_mono hm (by ring_nf; rfl)
      cases i with
      | zero =>
        simp only [Polynomial.coeff_X_mul_zero]
        exact valGe_sub (valGe_zero _) h2
      | succ i =>
        simp only [Polynomial.coeff_X_mul]
        exact valGe_sub (valGe_mono (ih i) (by nlinarith)) h2
  refine ⟨M + (e : ℤ) * K, (e : ℤ) * K, ?_, ?_⟩
  · intro Q r hQ i
    rw [lagrange_interp α he hinj hQ.1, poly_finset_sum_coeff]
    apply valGe_sum
    intro j _
    rw [Polynomial.coeff_C_mul]
    have hv1 : valGe (Q.eval (α j) / (H0Poly α).derivative.eval (α j)) (r - M) :=
      valGe_div (hQ.2 j) (hH0' j).1 (hH0' j).2
    have hv2 := hbasis_coeff (Finset.univ.erase j) i
    have hcard : (Finset.univ.erase j : Finset (Fin e)).card ≤ e := by
      calc (Finset.univ.erase j).card ≤ (Finset.univ : Finset (Fin e)).card := Finset.card_erase_le
        _ = e := Fintype.card_fin e
    have hv2' : valGe ((∏ s ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α s))).coeff i)
        (-(e : ℤ) * K) := valGe_mono hv2 (by nlinarith)
    exact valGe_mono (valGe_mul hv1 hv2') (by ring_nf; rfl)
  · intro Q r hQdeg hQcoeff
    refine ⟨hQdeg, fun j => ?_⟩
    have hsum : Q.eval (α j) = ∑ i ∈ Finset.range e, Q.coeff i * (α j) ^ i := by
      have hQeq : Q = ∑ i ∈ Finset.range e, Polynomial.C (Q.coeff i) * Polynomial.X ^ i := by
        conv_lhs => rw [Polynomial.as_sum_range' Q e (natDegree_lt_of_degLt he hQdeg)]
        simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
      conv_lhs => rw [hQeq]
      simp [eval_finset_sum]
    rw [hsum]
    apply valGe_sum
    intro i hi
    have hilt : i < e := Finset.mem_range.mp hi
    have hv1 := hQcoeff i hilt
    have hv2 := valGe_pow (hα_val j) i
    exact valGe_mono (valGe_mul hv1 hv2) (by nlinarith)

end LagrangeBounds

end Conjectures.PlanarJacobian.RedLineCollisionBudgetAux
