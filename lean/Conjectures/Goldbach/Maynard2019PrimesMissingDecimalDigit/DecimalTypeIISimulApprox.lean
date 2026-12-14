import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIISimulApproxCore
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIIHybridPstar

/-!
Rank-2 simultaneous approximation bound (`B₁`) for Maynard (2019) Base-10 Restricted Digits
Type II estimates.

Main theorem: `card_simulApproxPairs_le`, bounding `#(simulApproxPairs (10^k) N K E')`
by combining:
- Case 1 (`8 * Q * Q_max ≤ d₂ * G₁^2 * X`): `hybrid_sq_well_spaced_le` (`1/21`) on `q₁_red`
  paired with `hybrid_well_spaced_le` (`27/77`) on `q₂_red` (sharing fixed `r ∣ q₁_red`).
- Case 2 (`d₂ * G₁^2 * X < 8 * Q * Q_max`): `card_centers_near_point_le` directly on `E'`
  paired with `sum_arc_single_q_cs_le` (tracking `smooth10Part q = d₂ * smooth10Part g₁`).
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators

section SimulApproxDecomp

/-- Ordered simultaneous-approximation pairs inside a dyadic + exact-`d₂` block
`(Q, G₁, G₂, R, d₂)` with `g₁ ≤ g₂`. -/
noncomputable def simulBlock (X : ℕ) (Q_max : ℝ) (Q G₁ G₂ R d₂ : ℕ) (E' : Finset ℕ) :
    Finset (ℕ × ℕ) := by
  classical
  exact (E' ×ˢ E').filter (fun p =>
    ∃ (g₁ g₂ r b₁ b₂ : ℕ),
      G₁ ≤ g₁ ∧ g₁ < 2 * G₁ ∧
      G₂ ≤ g₂ ∧ g₂ < 2 * G₂ ∧
      R ≤ r ∧ r < 2 * R ∧
      Q ≤ g₁ * g₂ * r ∧ g₁ * g₂ * r < 2 * Q ∧
      g₁ ≤ g₂ ∧
      smooth10Part (g₂ * r) = d₂ ∧
      b₁ < g₂ * r ∧ Nat.Coprime b₁ (g₂ * r) ∧
      b₂ < g₁ * r ∧ Nat.Coprime b₂ (g₁ * r) ∧
      distInt ((p.1 : ℝ) / (X : ℝ) - (b₁ : ℝ) / ((g₂ * r : ℕ) : ℝ)) ≤
        Q_max / (((g₁ * g₂ * r : ℕ) : ℝ) * (X : ℝ)) ∧
      distInt ((p.2 : ℝ) / (X : ℝ) - (b₂ : ℝ) / ((g₁ * r : ℕ) : ℝ)) ≤
        Q_max / (((g₁ * g₂ * r : ℕ) : ℝ) * (X : ℝ)))

/-- Reduce any witness `(q, b₁, b₂)` of `simulApproxPairs` to coprime reduced fractions
`b₁' / (g₂ * r)` and `b₂' / (g₁ * r)` with `q' = g₁ * g₂ * r ≤ Q_max`. -/
lemma simulApprox_reduced_witness {X : ℕ} (hX : 1 ≤ X) {N K : ℝ} (hN : 0 < N) (hK : 0 < K)
    {E' : Finset ℕ} {p : ℕ × ℕ} (hp : p ∈ simulApproxPairs X N K E') :
    let Q_max : ℝ := 100 * (X : ℝ) / (N * K)
    ∃ (g₁ g₂ r b₁ b₂ : ℕ),
      1 ≤ g₁ ∧ 1 ≤ g₂ ∧ 1 ≤ r ∧
      ((g₁ * g₂ * r : ℕ) : ℝ) ≤ Q_max ∧
      b₁ < g₂ * r ∧ Nat.Coprime b₁ (g₂ * r) ∧
      b₂ < g₁ * r ∧ Nat.Coprime b₂ (g₁ * r) ∧
      distInt ((p.1 : ℝ) / (X : ℝ) - (b₁ : ℝ) / ((g₂ * r : ℕ) : ℝ)) ≤
        Q_max / (((g₁ * g₂ * r : ℕ) : ℝ) * (X : ℝ)) ∧
      distInt ((p.2 : ℝ) / (X : ℝ) - (b₂ : ℝ) / ((g₁ * r : ℕ) : ℝ)) ≤
        Q_max / (((g₁ * g₂ * r : ℕ) : ℝ) * (X : ℝ)) := by
  classical
  intro Q_max
  unfold simulApproxPairs at hp
  rcases Finset.mem_filter.mp hp with ⟨_, q, z₁, z₂, hq1, hq_le, hd1, hd2⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  -- Step 1: divide (q, z₁, z₂) by g₀ = gcd(q, gcd(|z₁|, |z₂|))
  set g₀ : ℕ := Nat.gcd q (Nat.gcd z₁.natAbs z₂.natAbs)
  have hg₀_pos : 1 ≤ g₀ := by
    have : 0 < Nat.gcd q (Nat.gcd z₁.natAbs z₂.natAbs) := Nat.gcd_pos_of_pos_left _ (by omega)
    omega
  have hg₀_dvd_q : g₀ ∣ q := Nat.gcd_dvd_left _ _
  have hg₀_dvd_z1 : (g₀ : ℤ) ∣ z₁ := by
    have h1 : g₀ ∣ z₁.natAbs := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    exact Int.natCast_dvd.mpr h1
  have hg₀_dvd_z2 : (g₀ : ℤ) ∣ z₂ := by
    have h2 : g₀ ∣ z₂.natAbs := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    exact Int.natCast_dvd.mpr h2
  set q' : ℕ := q / g₀
  set w₁ : ℤ := z₁ / (g₀ : ℤ)
  set w₂ : ℤ := z₂ / (g₀ : ℤ)
  have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hg₀_dvd_q) (by omega)
  have hq'_mul : g₀ * q' = q := Nat.mul_div_cancel' hg₀_dvd_q
  have hw1_mul : (g₀ : ℤ) * w₁ = z₁ := Int.mul_ediv_cancel' hg₀_dvd_z1
  have hw2_mul : (g₀ : ℤ) * w₂ = z₂ := Int.mul_ediv_cancel' hg₀_dvd_z2
  have hq'_le : (q' : ℝ) ≤ Q_max := le_trans (by exact_mod_cast Nat.div_le_self q g₀) hq_le
  -- Primitive gcd(q', gcd(|w₁|, |w₂|)) = 1
  have hprim : Nat.gcd q' (Nat.gcd w₁.natAbs w₂.natAbs) = 1 := by
    set d := Nat.gcd q' (Nat.gcd w₁.natAbs w₂.natAbs)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
    have hd_q' : d ∣ q' := Nat.gcd_dvd_left _ _
    have hd_w1 : d ∣ w₁.natAbs := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hd_w2 : d ∣ w₂.natAbs := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hgd_q : g₀ * d ∣ q := by rw [← hq'_mul]; exact Nat.mul_dvd_mul_left g₀ hd_q'
    have hgd_z1 : g₀ * d ∣ z₁.natAbs := by
      have : z₁.natAbs = g₀ * w₁.natAbs := by
        have := congrArg Int.natAbs hw1_mul; simpa [Int.natAbs_mul] using this.symm
      rw [this]; exact Nat.mul_dvd_mul_left g₀ hd_w1
    have hgd_z2 : g₀ * d ∣ z₂.natAbs := by
      have : z₂.natAbs = g₀ * w₂.natAbs := by
        have := congrArg Int.natAbs hw2_mul; simpa [Int.natAbs_mul] using this.symm
      rw [this]; exact Nat.mul_dvd_mul_left g₀ hd_w2
    have hgd_dvd : g₀ * d ∣ g₀ := Nat.dvd_gcd hgd_q (Nat.dvd_gcd hgd_z1 hgd_z2)
    have hle : g₀ * d ≤ g₀ := Nat.le_of_dvd (by omega) hgd_dvd
    nlinarith
  -- Step 2: take nonnegative residues r₁, r₂ mod q'
  have hq'Z_pos : (0 : ℤ) < (q' : ℤ) := by exact_mod_cast hq'_pos
  set r₁ : ℕ := (w₁ % (q' : ℤ)).toNat
  set r₂ : ℕ := (w₂ % (q' : ℤ)).toNat
  have hr1_lt : r₁ < q' := by
    have h1 := Int.emod_nonneg w₁ hq'Z_pos.ne'
    have h2 := Int.emod_lt_of_pos w₁ hq'Z_pos
    omega
  have hr2_lt : r₂ < q' := by
    have h1 := Int.emod_nonneg w₂ hq'Z_pos.ne'
    have h2 := Int.emod_lt_of_pos w₂ hq'Z_pos
    omega
  have hr1_cast : (r₁ : ℤ) = w₁ % (q' : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg w₁ hq'Z_pos.ne')
  have hr2_cast : (r₂ : ℤ) = w₂ % (q' : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg w₂ hq'Z_pos.ne')
  -- g₁ = gcd(q', r₁), g₂ = gcd(q', r₂) are coprime!
  set g₁ : ℕ := Nat.gcd q' r₁
  set g₂ : ℕ := Nat.gcd q' r₂
  have hg1_pos : 1 ≤ g₁ := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg2_pos : 1 ≤ g₂ := Nat.gcd_pos_of_pos_left _ (by omega)
  have hcop_g12 : Nat.Coprime g₁ g₂ := by
    unfold Nat.Coprime
    set d := Nat.gcd g₁ g₂
    have hd_q' : d ∣ q' := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hd_r1 : d ∣ r₁ := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hd_r2 : d ∣ r₂ := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hd_w1 : d ∣ w₁.natAbs := by
      have hid : w₁ = (q' : ℤ) * (w₁ / (q' : ℤ)) + (r₁ : ℤ) := by
        rw [hr1_cast]; exact (Int.mul_ediv_add_emod w₁ (q' : ℤ)).symm
      have hdZ : (d : ℤ) ∣ w₁ := by
        rw [hid]
        exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd_q') _)
          (Int.natCast_dvd_natCast.mpr hd_r1)
      exact Int.natCast_dvd.mp hdZ
    have hd_w2 : d ∣ w₂.natAbs := by
      have hid : w₂ = (q' : ℤ) * (w₂ / (q' : ℤ)) + (r₂ : ℤ) := by
        rw [hr2_cast]; exact (Int.mul_ediv_add_emod w₂ (q' : ℤ)).symm
      have hdZ : (d : ℤ) ∣ w₂ := by
        rw [hid]
        exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd_q') _)
          (Int.natCast_dvd_natCast.mpr hd_r2)
      exact Int.natCast_dvd.mp hdZ
    have hd_dvd1 : d ∣ 1 := by
      rw [← hprim]; exact Nat.dvd_gcd hd_q' (Nat.dvd_gcd hd_w1 hd_w2)
    exact Nat.dvd_one.mp hd_dvd1
  have hg12_dvd : g₁ * g₂ ∣ q' :=
    hcop_g12.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  set r : ℕ := q' / (g₁ * g₂)
  have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd (by omega) hg12_dvd) (Nat.mul_pos hg1_pos hg2_pos)
  have hq'_eq : g₁ * g₂ * r = q' := Nat.mul_div_cancel' hg12_dvd
  set b₁ : ℕ := r₁ / g₁
  set b₂ : ℕ := r₂ / g₂
  have hb1_mul : g₁ * b₁ = r₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hb2_mul : g₂ * b₂ = r₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hq1_div : q' / g₁ = g₂ * r := by
    have : g₁ * (g₂ * r) = q' := by rw [← mul_assoc]; exact hq'_eq
    rw [← this, Nat.mul_div_cancel_left _ (by omega)]
  have hq2_div : q' / g₂ = g₁ * r := by
    have : g₂ * (g₁ * r) = q' := by calc g₂ * (g₁ * r) = g₁ * g₂ * r := by ring
      _ = q' := hq'_eq
    rw [← this, Nat.mul_div_cancel_left _ (by omega)]
  have hb1_lt : b₁ < g₂ * r := by
    have : g₁ * b₁ < g₁ * (g₂ * r) := by rw [hb1_mul, ← mul_assoc, hq'_eq]; exact hr1_lt
    exact (Nat.mul_lt_mul_left (by omega : 0 < g₁)).mp this
  have hb2_lt : b₂ < g₁ * r := by
    have : g₂ * b₂ < g₂ * (g₁ * r) := by
      rw [hb2_mul]; calc r₂ < q' := hr2_lt
        _ = g₁ * g₂ * r := hq'_eq.symm
        _ = g₂ * (g₁ * r) := by ring
    exact (Nat.mul_lt_mul_left (by omega : 0 < g₂)).mp this
  have hcop1 : Nat.Coprime b₁ (g₂ * r) := by
    rw [← hq1_div]
    exact (Nat.coprime_div_gcd_div_gcd (by omega : 0 < g₁)).symm
  have hcop2 : Nat.Coprime b₂ (g₁ * r) := by
    rw [← hq2_div]
    exact (Nat.coprime_div_gcd_div_gcd (by omega : 0 < g₂)).symm
  -- Distance bounds
  have hdist_helper : ∀ (a : ℕ) (z w : ℤ) (rn bn gd qred : ℕ),
      (g₀ : ℤ) * w = z →
      (rn : ℤ) = w % (q' : ℤ) →
      gd * bn = rn →
      gd * qred = q' →
      1 ≤ gd → 1 ≤ qred →
      |(a : ℝ) / (X : ℝ) - (z : ℝ) / (q : ℝ)| ≤ 100 / (N * K * (q : ℝ)) →
      distInt ((a : ℝ) / (X : ℝ) - (bn : ℝ) / (qred : ℝ)) ≤
        Q_max / ((q' : ℝ) * (X : ℝ)) := by
    intro a z w rn bn gd qred hzw hrw hbn hqred hgd hqred1 hdz
    have hq'posR : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
    have hg₀posR : (0 : ℝ) < (g₀ : ℝ) := by exact_mod_cast hg₀_pos
    have hgdposR : (0 : ℝ) < (gd : ℝ) := by exact_mod_cast hgd
    have hqredposR : (0 : ℝ) < (qred : ℝ) := by exact_mod_cast hqred1
    have hzq : (z : ℝ) / (q : ℝ) = (w : ℝ) / (q' : ℝ) := by
      have hzR : (z : ℝ) = (g₀ : ℝ) * (w : ℝ) := by exact_mod_cast hzw.symm
      have hqR : (q : ℝ) = (g₀ : ℝ) * (q' : ℝ) := by exact_mod_cast hq'_mul.symm
      rw [hzR, hqR]; field_simp [hg₀posR.ne', hq'posR.ne']
    have hbr : (bn : ℝ) / (qred : ℝ) = (rn : ℝ) / (q' : ℝ) := by
      have hrR : (rn : ℝ) = (gd : ℝ) * (bn : ℝ) := by exact_mod_cast hbn.symm
      have hqR : (q' : ℝ) = (gd : ℝ) * (qred : ℝ) := by exact_mod_cast hqred.symm
      rw [hrR, hqR]; field_simp [hgdposR.ne', hqredposR.ne']
    have hw_div : (w : ℝ) / (q' : ℝ) = (rn : ℝ) / (q' : ℝ) + ((w / (q' : ℤ) : ℤ) : ℝ) := by
      have hid : w = (q' : ℤ) * (w / (q' : ℤ)) + (rn : ℤ) := by
        rw [hrw]; exact (Int.mul_ediv_add_emod w (q' : ℤ)).symm
      have hidR : (w : ℝ) = (q' : ℝ) * ((w / (q' : ℤ) : ℤ) : ℝ) + (rn : ℝ) := by exact_mod_cast hid
      rw [hidR]; field_simp [hq'posR.ne']; ring
    have hrew : (a : ℝ) / (X : ℝ) - (bn : ℝ) / (qred : ℝ) =
        ((a : ℝ) / (X : ℝ) - (z : ℝ) / (q : ℝ)) + ((w / (q' : ℤ) : ℤ) : ℝ) := by
      rw [hbr, hzq, hw_div]; ring
    rw [hrew, distInt_add_int]
    calc distInt ((a : ℝ) / (X : ℝ) - (z : ℝ) / (q : ℝ))
        ≤ |(a : ℝ) / (X : ℝ) - (z : ℝ) / (q : ℝ) - ((0 : ℤ) : ℝ)| := distInt_le_abs_sub_int _ 0
      _ = |(a : ℝ) / (X : ℝ) - (z : ℝ) / (q : ℝ)| := by simp
      _ ≤ 100 / (N * K * (q : ℝ)) := hdz
      _ ≤ 100 / (N * K * (q' : ℝ)) := by
          have hq'_le_q : (q' : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_le_self q g₀
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hq'_le_q (by positivity))
      _ = Q_max / ((q' : ℝ) * (X : ℝ)) := by
          dsimp [Q_max]; field_simp [hN.ne', hK.ne', hq'posR.ne', hXpos.ne']
  refine ⟨g₁, g₂, r, b₁, b₂, hg1_pos, hg2_pos, hr_pos, by rw [hq'_eq]; exact hq'_le,
    hb1_lt, hcop1, hb2_lt, hcop2, ?_, ?_⟩
  · rw [hq'_eq]
    exact hdist_helper p.1 z₁ w₁ r₁ b₁ g₁ (g₂ * r) hw1_mul hr1_cast hb1_mul
      (by rw [← mul_assoc]; exact hq'_eq) hg1_pos (Nat.mul_pos hg2_pos hr_pos) hd1
  · rw [hq'_eq]
    exact hdist_helper p.2 z₂ w₂ r₂ b₂ g₂ (g₁ * r) hw2_mul hr2_cast hb2_mul
      (by calc g₂ * (g₁ * r) = g₁ * g₂ * r := by ring
        _ = q' := hq'_eq) hg2_pos (Nat.mul_pos hg1_pos hr_pos) hd2

end SimulApproxDecomp

section BlockBounds

/-- Helper: if `E' ⊆ Finset.range Y` and `F ≤ F10 a₀ k (a / Y)` on `E'`, then
`#(E' ∩ arc) ≤ (1 / F) * ∑ a ∈ arc, F10 a₀ k (a / Y)`. -/
private lemma card_inter_arc_le_div_F {a₀ k E_arc : ℕ} {F : ℝ} (hF : 0 < F)
    (E' : Finset ℕ) (hE'F : ∀ a ∈ E', F ≤ F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ))) (θ : ℝ) :
    (((E' ∩ arcGridPts (10 ^ k) E_arc θ).card : ℝ)) ≤
      (1 / F) * ∑ a ∈ arcGridPts (10 ^ k) E_arc θ, F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) := by
  have h1 : F * (((E' ∩ arcGridPts (10 ^ k) E_arc θ).card : ℝ)) ≤
      ∑ a ∈ arcGridPts (10 ^ k) E_arc θ, F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) := by
    calc F * (((E' ∩ arcGridPts (10 ^ k) E_arc θ).card : ℝ))
        = ∑ _a ∈ E' ∩ arcGridPts (10 ^ k) E_arc θ, F := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ E' ∩ arcGridPts (10 ^ k) E_arc θ, F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun a ha => hE'F a (Finset.mem_inter.mp ha).1
      _ ≤ ∑ a ∈ arcGridPts (10 ^ k) E_arc θ, F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (fun _ _ _ => F10_nonneg a₀ k _)
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hF]; exact h1

/-- Helper: if `F ≤ F10 a₀ k (a / Y)` on `E'`, then
`#(E' ∩ arc) ≤ (1 / F^(235/154)) * ∑ a ∈ arc, F10 a₀ k (a / Y)^(235/154)`. -/
private lemma card_inter_arc_le_div_F_pstar {a₀ k E_arc : ℕ} {F : ℝ} (hF : 0 < F)
    (E' : Finset ℕ) (hE'F : ∀ a ∈ E', F ≤ F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ))) (θ : ℝ) :
    (((E' ∩ arcGridPts (10 ^ k) E_arc θ).card : ℝ)) ≤
      (1 / F ^ ((235 : ℝ) / 154)) * ∑ a ∈ arcGridPts (10 ^ k) E_arc θ,
        (F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ))) ^ ((235 : ℝ) / 154) := by
  have h1 : F ^ ((235 : ℝ) / 154) * (((E' ∩ arcGridPts (10 ^ k) E_arc θ).card : ℝ)) ≤
      ∑ a ∈ arcGridPts (10 ^ k) E_arc θ,
        (F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ))) ^ ((235 : ℝ) / 154) := by
    calc F ^ ((235 : ℝ) / 154) * (((E' ∩ arcGridPts (10 ^ k) E_arc θ).card : ℝ))
        = ∑ _a ∈ E' ∩ arcGridPts (10 ^ k) E_arc θ, F ^ ((235 : ℝ) / 154) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ E' ∩ arcGridPts (10 ^ k) E_arc θ,
            (F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ))) ^ ((235 : ℝ) / 154) :=
          Finset.sum_le_sum fun a ha =>
            Real.rpow_le_rpow hF.le (hE'F a (Finset.mem_inter.mp ha).1) (by norm_num)
      _ ≤ ∑ a ∈ arcGridPts (10 ^ k) E_arc θ,
            (F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ))) ^ ((235 : ℝ) / 154) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (fun _ _ _ => Real.rpow_nonneg (F10_nonneg a₀ k _) _)
  rw [one_div, inv_mul_eq_div, le_div_iff₀' (Real.rpow_pos_of_pos hF _)]; exact h1

set_option maxHeartbeats 600000 in
/-- **Case 1 block bound** (`8 * Q * Q_max ≤ d₂ * G₁^2 * 10^k`):
Uses `hybrid_pstar_well_spaced_le` (`p = 235/154`, exponent `1679/12320`) on `q₁_red`
paired with the geometric mean `(73/154, 81/154)` of `hybrid_well_spaced_le` (`27/77`)
and the trivial count `≤ 1536 * Q_max` on `q₂_red`, matching `1 / F^2` identically with
saving `Q_max^(-2093/59290 + eps_div)`. -/
lemma card_simulBlock_case1_le {a₀ k Q G₁ G₂ R d₂ : ℕ} (ha₀ : a₀ < 10) (hk : 2 ≤ k)
    (hQ : 1 ≤ Q) (hG1 : 1 ≤ G₁) (_hG2 : 1 ≤ G₂) (hR : 1 ≤ R) (hd2 : 1 ≤ d₂)
    (hG12 : G₁ ≤ G₂) (hprod : G₁ * G₂ * R < 2 * Q)
    {Q_max F C_div eps_div : ℝ} (hQle : (Q : ℝ) ≤ Q_max) (hQX : 2000 * Q_max ≤ ((10 ^ k : ℕ) : ℝ))
    (hF : 0 < F) (hC_div : 0 < C_div) (heps_div : 0 < eps_div) (heps_le1 : eps_div ≤ 1)
    (hdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ eps_div)
    (hcase1 : 8 * (Q : ℝ) * Q_max ≤ (d₂ : ℝ) * (G₁ : ℝ) ^ 2 * ((10 ^ k : ℕ) : ℝ))
    (E' : Finset ℕ) (hE' : E' ⊆ Finset.range (10 ^ k))
    (hE'F : ∀ a ∈ E', F ≤ F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ))) :
    ((simulBlock (10 ^ k) Q_max Q G₁ G₂ R d₂ E').card : ℝ) ≤
      10 ^ 17 * (k : ℝ) ^ 3 * C_div * Q_max ^ ((457603 : ℝ) / 474320 + eps_div) / F ^ 2 := by
  classical
  set Y : ℕ := 10 ^ k
  have hYpos : (0 : ℝ) < (Y : ℝ) := by dsimp [Y]; positivity
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hQmax_ge1 : (1 : ℝ) ≤ Q_max := le_trans (by exact_mod_cast hQ) hQle
  have hQmax_pos : (0 : ℝ) < Q_max := by linarith
  by_cases hemp : simulBlock Y Q_max Q G₁ G₂ R d₂ E' = ∅
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  -- Since simulBlock is nonempty, d₂ * G₁ < 2 * Q and G₁ < 2 * Q, so δ₁ < 1
  obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  unfold simulBlock at hp0
  rcases Finset.mem_filter.mp hp0 with ⟨_, g10, g20, r0, _, _, hg10_lo, _, _, _, _, _,
    _, hq0_hi, _, hd2_eq0, _, _, _, _, _, _⟩
  have hd2_le_q10 : d₂ ≤ g20 * r0 := by
    rw [← hd2_eq0]
    exact smooth10Part_le (Nat.mul_pos (by omega) (by omega))
  have hd2_G1_lt : d₂ * G₁ < 2 * Q := by
    calc d₂ * G₁ ≤ (g20 * r0) * g10 := Nat.mul_le_mul hd2_le_q10 hg10_lo
      _ = g10 * g20 * r0 := by ring
      _ < 2 * Q := hq0_hi
  have hG1_lt_2Q : G₁ < 2 * Q := by
    calc G₁ ≤ g10 := hg10_lo
      _ ≤ g10 * (g20 * r0) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
      _ = g10 * g20 * r0 := by ring
      _ < 2 * Q := hq0_hi
  set E_arc : ℕ := Nat.ceil (Q_max / (Q : ℝ))
  have hE_ge1 : 1 ≤ E_arc := by
    have h1 : (1 : ℝ) ≤ Q_max / (Q : ℝ) := (one_le_div hQpos).mpr hQle
    have : 1 ≤ Nat.ceil (Q_max / (Q : ℝ)) := by exact_mod_cast h1.trans (Nat.le_ceil _)
    exact this
  have hE_le : (E_arc : ℝ) ≤ 2 * Q_max / (Q : ℝ) := by
    have h1 : (1 : ℝ) ≤ Q_max / (Q : ℝ) := (one_le_div hQpos).mpr hQle
    have h2 : (E_arc : ℝ) ≤ Q_max / (Q : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    rw [mul_div_assoc]; linarith
  -- Set S₁ of reduced fractions (q₁, b₁) with d₂ ∣ q₁ and q₁ ≤ 2 * Q / G₁
  set M₁ : ℕ := 2 * Q / G₁
  have hM1_ge1 : 1 ≤ M₁ := Nat.div_pos (by omega) (by omega)
  set S₁ : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 M₁).filter (fun (q₁ : ℕ) => d₂ ∣ q₁)).biUnion
      (fun q₁ => ((Finset.range q₁).filter (fun (b₁ : ℕ) => Nat.Coprime b₁ q₁)).image (fun b₁ => (q₁, b₁)))
  -- For each r, set S₂ r of reduced fractions (q₂, b₂) with r ∣ q₂ and q₂ ≤ 4 * G₁ * R
  let S₂ : ℕ → Finset (ℕ × ℕ) := fun r =>
    ((Finset.Icc 1 (4 * G₁ * R)).filter (fun (q₂ : ℕ) => r ∣ q₂)).biUnion
      (fun q₂ => ((Finset.range q₂).filter (fun (b₂ : ℕ) => Nat.Coprime b₂ q₂)).image (fun b₂ => (q₂, b₂)))
  -- Every p ∈ simulBlock is covered by some s₁ ∈ S₁, a₁ ∈ E' ∩ arc(s₁), r ∈ q₁.divisors ∩ [R, 2R),
  -- s₂ ∈ S₂ r, a₂ ∈ E' ∩ arc(s₂).
  have hcover : simulBlock Y Q_max Q G₁ G₂ R d₂ E' ⊆
      S₁.biUnion (fun s₁ =>
        (E' ∩ arcGridPts Y E_arc ((s₁.2 : ℝ) / (s₁.1 : ℝ))).biUnion (fun a₁ =>
          (s₁.1.divisors.filter (fun (r : ℕ) => R ≤ r ∧ r < 2 * R)).biUnion (fun r =>
            (S₂ r).biUnion (fun s₂ =>
              (E' ∩ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ))).image (fun a₂ => (a₁, a₂)))))) := by
    intro p hp
    unfold simulBlock at hp
    rcases Finset.mem_filter.mp hp with ⟨hprod_p, g₁, g₂, r, b₁, b₂,
      hg1_lo, hg1_hi, hg2_lo, hg2_hi, hr_lo, hr_hi, hq_lo, hq_hi, _, hd2_eq,
      hb1_lt, hcop1, hb2_lt, hcop2, hdist1, hdist2⟩
    rcases Finset.mem_product.mp hprod_p with ⟨ha1E, ha2E⟩
    set q₁ := g₂ * r
    set q₂ := g₁ * r
    have hq1_pos : 1 ≤ q₁ := Nat.mul_pos (by omega) (by omega)
    have hq2_pos : 1 ≤ q₂ := Nat.mul_pos (by omega) (by omega)
    have hq1_le_M1 : q₁ ≤ M₁ := by
      dsimp [M₁]
      rw [Nat.le_div_iff_mul_le (by omega : 0 < G₁)]
      calc q₁ * G₁ ≤ (g₂ * r) * g₁ := Nat.mul_le_mul_left _ hg1_lo
        _ = g₁ * g₂ * r := by ring
        _ ≤ 2 * Q := hq_hi.le
    have hq2_le : q₂ ≤ 4 * G₁ * R := by
      calc q₂ = g₁ * r := rfl
        _ ≤ (2 * G₁) * (2 * R) := Nat.mul_le_mul hg1_hi.le hr_hi.le
        _ = 4 * G₁ * R := by ring
    have hd2_dvd : d₂ ∣ q₁ := by rw [← hd2_eq]; exact smooth10Part_dvd hq1_pos
    have hs1_mem : (q₁, b₁) ∈ S₁ := by
      refine Finset.mem_biUnion.mpr ⟨q₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1_pos, hq1_le_M1⟩, hd2_dvd⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨b₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb1_lt, hcop1⟩, rfl⟩
    have hs2_mem : (q₂, b₂) ∈ S₂ r := by
      refine Finset.mem_biUnion.mpr ⟨q₂, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq2_pos, hq2_le⟩, ⟨g₁, by ring⟩⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨b₂, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb2_lt, hcop2⟩, rfl⟩
    have hr_div : r ∈ q₁.divisors.filter (fun (r : ℕ) => R ≤ r ∧ r < 2 * R) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨g₂, by ring⟩, by omega⟩, hr_lo, hr_hi⟩
    have hEY_ge : Q_max / (((g₁ * g₂ * r : ℕ) : ℝ) * (Y : ℝ)) ≤ (E_arc : ℝ) / (Y : ℝ) := by
      have hQ_le_q : (Q : ℝ) ≤ ((g₁ * g₂ * r : ℕ) : ℝ) := by exact_mod_cast hq_lo
      have hq_posR : (0 : ℝ) < ((g₁ * g₂ * r : ℕ) : ℝ) := lt_of_lt_of_le hQpos hQ_le_q
      calc Q_max / (((g₁ * g₂ * r : ℕ) : ℝ) * (Y : ℝ))
          ≤ Q_max / ((Q : ℝ) * (Y : ℝ)) :=
            div_le_div_of_nonneg_left hQmax_pos.le (mul_pos hQpos hYpos)
              (mul_le_mul_of_nonneg_right hQ_le_q hYpos.le)
        _ = (Q_max / (Q : ℝ)) / (Y : ℝ) := by ring
        _ ≤ (E_arc : ℝ) / (Y : ℝ) := div_le_div_of_nonneg_right (Nat.le_ceil _) hYpos.le
    have ha1_arc : p.1 ∈ E' ∩ arcGridPts Y E_arc ((b₁ : ℝ) / (q₁ : ℝ)) := by
      refine Finset.mem_inter.mpr ⟨ha1E, ?_⟩
      unfold arcGridPts
      exact Finset.mem_filter.mpr ⟨hE' ha1E, hdist1.trans hEY_ge⟩
    have ha2_arc : p.2 ∈ E' ∩ arcGridPts Y E_arc ((b₂ : ℝ) / (q₂ : ℝ)) := by
      refine Finset.mem_inter.mpr ⟨ha2E, ?_⟩
      unfold arcGridPts
      exact Finset.mem_filter.mpr ⟨hE' ha2E, hdist2.trans hEY_ge⟩
    refine Finset.mem_biUnion.mpr ⟨(q₁, b₁), hs1_mem,
      Finset.mem_biUnion.mpr ⟨p.1, ha1_arc,
        Finset.mem_biUnion.mpr ⟨r, hr_div,
          Finset.mem_biUnion.mpr ⟨(q₂, b₂), hs2_mem,
            Finset.mem_image.mpr ⟨p.2, ha2_arc, rfl⟩⟩⟩⟩⟩
  -- Bound the inner sum over s₂ ∈ S₂ r via geometric mean of L¹ hybrid bound and trivial bound ≤ 1536 * Q_max
  have hS2_triv : ∀ r : ℕ, R ≤ r → r < 2 * R →
      ∑ s₂ ∈ S₂ r, (((E' ∩ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ))).card : ℝ)) ≤
        1536 * Q_max := by
    intro r hr_lo _
    have hY1 : 1 ≤ Y := Nat.one_le_pow k 10 (by norm_num)
    have hcard_S2 : ((S₂ r).card : ℝ) ≤ 16 * (G₁ : ℝ) ^ 2 * (R : ℝ) := by
      have hq_sub : (Finset.Icc 1 (4 * G₁ * R)).filter (fun (q₂ : ℕ) => r ∣ q₂) ⊆
          (Finset.Icc 1 (4 * G₁)).image (fun m => m * r) := by
        intro q₂ hq₂
        rcases Finset.mem_filter.mp hq₂ with ⟨hq₂_icc, ⟨m, hm⟩⟩
        have hm_pos : 1 ≤ m := by
          have h1 := (Finset.mem_Icc.mp hq₂_icc).1
          by_contra h0
          have hm0 : m = 0 := by omega
          rw [hm0, mul_zero] at hm
          omega
        have hm_le : m ≤ 4 * G₁ := by
          have h2 := (Finset.mem_Icc.mp hq₂_icc).2
          have : m * R ≤ 4 * G₁ * R := by
            calc m * R ≤ m * r := Nat.mul_le_mul_left m hr_lo
              _ = r * m := mul_comm _ _
              _ = q₂ := hm.symm
              _ ≤ 4 * G₁ * R := h2
          exact Nat.le_of_mul_le_mul_right this (by omega)
        exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, by linarith⟩
      have hnat : (S₂ r).card ≤ (4 * G₁) * (4 * G₁ * R) := by
        dsimp [S₂]
        refine Finset.card_biUnion_le.trans ?_
        calc ∑ q₂ ∈ (Finset.Icc 1 (4 * G₁ * R)).filter (fun (q₂ : ℕ) => r ∣ q₂),
              (((Finset.range q₂).filter (fun (b₂ : ℕ) => Nat.Coprime b₂ q₂)).image (fun b₂ => (q₂, b₂))).card
            ≤ ∑ _q₂ ∈ (Finset.Icc 1 (4 * G₁ * R)).filter (fun (q₂ : ℕ) => r ∣ q₂), (4 * G₁ * R) := by
              refine Finset.sum_le_sum fun q₂ hq₂ => ?_
              refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
              rw [Finset.card_range]; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₂).1).2
          _ = ((Finset.Icc 1 (4 * G₁ * R)).filter (fun (q₂ : ℕ) => r ∣ q₂)).card * (4 * G₁ * R) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (4 * G₁) * (4 * G₁ * R) := by
              refine Nat.mul_le_mul_right _ ((Finset.card_le_card hq_sub).trans (Finset.card_image_le.trans ?_))
              rw [Nat.card_Icc]; omega
      have hR : ((S₂ r).card : ℝ) ≤ ((4 * G₁ * (4 * G₁ * R) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hR; linarith
    have harc_le : ∀ s₂ : ℕ × ℕ,
        (((E' ∩ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ))).card : ℝ)) ≤ 48 * Q_max / (Q : ℝ) := by
      intro s₂
      have h1 : (((E' ∩ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ))).card : ℝ)) ≤
          ((arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      have h2 := card_arcGridPts_le (E := E_arc) hY1 ((s₂.2 : ℝ) / (s₂.1 : ℝ))
      have hE1 : (1 : ℝ) ≤ (E_arc : ℝ) := by exact_mod_cast hE_ge1
      have h3 : 16 * (E_arc : ℝ) + 8 ≤ 24 * (E_arc : ℝ) := by linarith
      have h4 : 24 * (E_arc : ℝ) ≤ 48 * Q_max / (Q : ℝ) := by
        calc 24 * (E_arc : ℝ) ≤ 24 * (2 * Q_max / (Q : ℝ)) := mul_le_mul_of_nonneg_left hE_le (by norm_num)
          _ = 48 * Q_max / (Q : ℝ) := by ring
      linarith
    have hG11R : ((G₁ * G₁ * R : ℕ) : ℝ) ≤ 2 * (Q : ℝ) := by
      have hnat : G₁ * G₁ * R ≤ 2 * Q :=
        le_trans (Nat.mul_le_mul_right R (Nat.mul_le_mul_left G₁ hG12)) hprod.le
      exact_mod_cast hnat
    calc ∑ s₂ ∈ S₂ r, (((E' ∩ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ))).card : ℝ))
        ≤ ∑ _s₂ ∈ S₂ r, (48 * Q_max / (Q : ℝ)) := Finset.sum_le_sum fun s₂ _ => harc_le s₂
      _ = ((S₂ r).card : ℝ) * (48 * Q_max / (Q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (16 * (G₁ : ℝ) ^ 2 * (R : ℝ)) * (48 * Q_max / (Q : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_S2 (by positivity)
      _ = 768 * Q_max * (((G₁ * G₁ * R : ℕ) : ℝ) / (Q : ℝ)) := by push_cast; ring
      _ ≤ 768 * Q_max * (2 * (Q : ℝ) / (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hG11R hQpos.le) (by positivity)
      _ = 1536 * Q_max := by field_simp [hQpos.ne']; ring
  have hS2_bound : ∀ r : ℕ, R ≤ r → r < 2 * R →
      ∑ s₂ ∈ S₂ r, (((E' ∩ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ))).card : ℝ)) ≤
        (160000 * (4 + 3 * (k : ℝ)) / F) * (64 * Q_max) ^ ((27 : ℝ) / 77) := by
    intro r hr_lo _
    set δ₂ : ℝ := (R : ℝ) / ((4 * G₁ * R : ℕ) : ℝ) ^ 2
    have hδ₂_pos : 0 < δ₂ := by dsimp [δ₂]; positivity
    have hδ₂_le1 : δ₂ ≤ 1 := by
      dsimp [δ₂]
      rw [div_le_one (by positivity)]
      have h1 : (R : ℝ) ≤ ((4 * G₁ * R : ℕ) : ℝ) := by
        have : R ≤ 4 * G₁ * R := by nlinarith
        exact_mod_cast this
      have h2 : (1 : ℝ) ≤ ((4 * G₁ * R : ℕ) : ℝ) := by
        have : 1 ≤ 4 * G₁ * R := by nlinarith
        exact_mod_cast this
      nlinarith
    have hsep2 : ∀ s ∈ S₂ r, ∀ t ∈ S₂ r, s ≠ t →
        δ₂ ≤ distInt ((s.2 : ℝ) / (s.1 : ℝ) - (t.2 : ℝ) / (t.1 : ℝ)) := by
      intro s hs t ht hne
      rcases Finset.mem_biUnion.mp hs with ⟨qs, hqs, hms⟩
      rcases Finset.mem_image.mp hms with ⟨bs, hbs, hseq⟩
      rcases Finset.mem_filter.mp hqs with ⟨hqs_icc, hr_qs⟩
      rcases Finset.mem_filter.mp hbs with ⟨hbs_rng, hcop_s⟩
      rcases Finset.mem_biUnion.mp ht with ⟨qt, hqt, hmt⟩
      rcases Finset.mem_image.mp hmt with ⟨bt, hbt, hteq⟩
      rcases Finset.mem_filter.mp hqt with ⟨hqt_icc, hr_qt⟩
      rcases Finset.mem_filter.mp hbt with ⟨hbt_rng, hcop_t⟩
      subst hseq; subst hteq
      have hbase := reduced_frac_sep_of_dvd (d := r) (M := 4 * G₁ * R)
        (by omega) (Finset.mem_Icc.mp hqs_icc).1 (Finset.mem_Icc.mp hqt_icc).1
        (Finset.mem_Icc.mp hqs_icc).2 (Finset.mem_Icc.mp hqt_icc).2
        hr_qs hr_qt (Finset.mem_range.mp hbs_rng) (Finset.mem_range.mp hbt_rng)
        hcop_s hcop_t hne
      have hR_le_r : (R : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_lo
      exact le_trans (div_le_div_of_nonneg_right hR_le_r (by positivity)) hbase
    have hhyb := hybrid_well_spaced_le ha₀ (by omega : 1 ≤ k) hE_ge1 hδ₂_pos hδ₂_le1
      (S₂ r) (fun s => (s.2 : ℝ) / (s.1 : ℝ)) hsep2
    have hEδ2 : (E_arc : ℝ) / δ₂ ≤ 64 * Q_max := by
      have hG11R : ((G₁ * G₁ * R : ℕ) : ℝ) ≤ 2 * (Q : ℝ) := by
        have hnat : G₁ * G₁ * R ≤ 2 * Q := by
          calc G₁ * G₁ * R ≤ G₁ * G₂ * R := Nat.mul_le_mul_right R (Nat.mul_le_mul_left G₁ hG12)
            _ ≤ 2 * Q := hprod.le
        exact_mod_cast hnat
      have hRposR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
      calc (E_arc : ℝ) / δ₂
          = (E_arc : ℝ) * (16 * (G₁ : ℝ) ^ 2 * (R : ℝ)) := by
            dsimp [δ₂]; push_cast; field_simp [hRposR.ne']; ring
        _ ≤ (2 * Q_max / (Q : ℝ)) * (16 * (G₁ : ℝ) ^ 2 * (R : ℝ)) :=
            mul_le_mul_of_nonneg_right hE_le (by positivity)
        _ = 32 * Q_max * (((G₁ * G₁ * R : ℕ) : ℝ) / (Q : ℝ)) := by push_cast; ring
        _ ≤ 32 * Q_max * (2 * (Q : ℝ) / (Q : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hG11R hQpos.le) (by positivity)
        _ = 64 * Q_max := by field_simp [hQpos.ne']; ring
    have hterm2 : ((E_arc : ℝ) / δ₂) / (Y : ℝ) ^ ((50 : ℝ) / 77) ≤
        ((E_arc : ℝ) / δ₂) ^ ((27 : ℝ) / 77) := by
      have hleY : (E_arc : ℝ) / δ₂ ≤ (Y : ℝ) := hEδ2.trans (by linarith)
      have hu_pos : 0 < (E_arc : ℝ) / δ₂ := by positivity
      have hpow : ((E_arc : ℝ) / δ₂) ^ ((50 : ℝ) / 77) ≤ (Y : ℝ) ^ ((50 : ℝ) / 77) :=
        Real.rpow_le_rpow hu_pos.le hleY (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      calc (E_arc : ℝ) / δ₂ = ((E_arc : ℝ) / δ₂) ^ ((27 : ℝ) / 77) * ((E_arc : ℝ) / δ₂) ^ ((50 : ℝ) / 77) := by
            rw [← Real.rpow_add hu_pos]; norm_num
        _ ≤ ((E_arc : ℝ) / δ₂) ^ ((27 : ℝ) / 77) * (Y : ℝ) ^ ((50 : ℝ) / 77) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    calc ∑ s₂ ∈ S₂ r, (((E' ∩ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ))).card : ℝ))
        ≤ ∑ s₂ ∈ S₂ r, (1 / F) *
            ∑ a ∈ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ)), F10 a₀ k ((a : ℝ) / (Y : ℝ)) :=
          Finset.sum_le_sum fun s₂ _ => card_inter_arc_le_div_F hF E' hE'F _
      _ = (1 / F) * ∑ s₂ ∈ S₂ r,
            ∑ a ∈ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ)), F10 a₀ k ((a : ℝ) / (Y : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / F) * (80000 * (4 + 3 * (k : ℝ)) *
            (((E_arc : ℝ) / δ₂) ^ ((27 : ℝ) / 77) +
              ((E_arc : ℝ) / δ₂) / (Y : ℝ) ^ ((50 : ℝ) / 77))) :=
          mul_le_mul_of_nonneg_left hhyb (by positivity)
      _ ≤ (1 / F) * (80000 * (4 + 3 * (k : ℝ)) * (2 * ((E_arc : ℝ) / δ₂) ^ ((27 : ℝ) / 77))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (by positivity)
      _ ≤ (1 / F) * (80000 * (4 + 3 * (k : ℝ)) * (2 * (64 * Q_max) ^ ((27 : ℝ) / 77))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hEδ2 (by norm_num)) (by norm_num)) (by positivity))
            (by positivity)
      _ = (160000 * (4 + 3 * (k : ℝ)) / F) * (64 * Q_max) ^ ((27 : ℝ) / 77) := by ring
  -- Bound the outer sum over s₁ ∈ S₁ via hybrid_sq_well_spaced_le
  set δ₁ : ℝ := (d₂ : ℝ) * (G₁ : ℝ) ^ 2 / (4 * (Q : ℝ) ^ 2)
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hδ₁_le1 : δ₁ ≤ 1 := by
    dsimp [δ₁]
    rw [div_le_one (by positivity)]
    have hnat : d₂ * G₁ ^ 2 ≤ 4 * Q ^ 2 := by
      calc d₂ * G₁ ^ 2 = (d₂ * G₁) * G₁ := by ring
        _ ≤ (2 * Q) * (2 * Q) := Nat.mul_le_mul hd2_G1_lt.le hG1_lt_2Q.le
        _ = 4 * Q ^ 2 := by ring
    exact_mod_cast hnat
  have hsep1 : ∀ s ∈ S₁, ∀ t ∈ S₁, s ≠ t →
      δ₁ ≤ distInt ((s.2 : ℝ) / (s.1 : ℝ) - (t.2 : ℝ) / (t.1 : ℝ)) := by
    intro s hs t ht hne
    rcases Finset.mem_biUnion.mp hs with ⟨qs, hqs, hms⟩
    rcases Finset.mem_image.mp hms with ⟨bs, hbs, hseq⟩
    rcases Finset.mem_filter.mp hqs with ⟨hqs_icc, hd_qs⟩
    rcases Finset.mem_filter.mp hbs with ⟨hbs_rng, hcop_s⟩
    rcases Finset.mem_biUnion.mp ht with ⟨qt, hqt, hmt⟩
    rcases Finset.mem_image.mp hmt with ⟨bt, hbt, hteq⟩
    rcases Finset.mem_filter.mp hqt with ⟨hqt_icc, hd_qt⟩
    rcases Finset.mem_filter.mp hbt with ⟨hbt_rng, hcop_t⟩
    subst hseq; subst hteq
    have hbase := reduced_frac_sep_of_dvd (d := d₂) (M := M₁)
      hd2 (Finset.mem_Icc.mp hqs_icc).1 (Finset.mem_Icc.mp hqt_icc).1
      (Finset.mem_Icc.mp hqs_icc).2 (Finset.mem_Icc.mp hqt_icc).2
      hd_qs hd_qt (Finset.mem_range.mp hbs_rng) (Finset.mem_range.mp hbt_rng)
      hcop_s hcop_t hne
    have hM1_le : (M₁ : ℝ) ≤ 2 * (Q : ℝ) / (G₁ : ℝ) := by
      have hG1posR : (0 : ℝ) < (G₁ : ℝ) := by exact_mod_cast hG1
      rw [le_div_iff₀ hG1posR]
      have : M₁ * G₁ ≤ 2 * Q := Nat.div_mul_le_self (2 * Q) G₁
      exact_mod_cast this
    have hM1_sq : (M₁ : ℝ) ^ 2 ≤ (2 * (Q : ℝ) / (G₁ : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hM1_le 2
    have hδ_le : δ₁ ≤ (d₂ : ℝ) / (M₁ : ℝ) ^ 2 := by
      have hrew : δ₁ = (d₂ : ℝ) / (2 * (Q : ℝ) / (G₁ : ℝ)) ^ 2 := by
        dsimp [δ₁]; have hG1ne : (G₁ : ℝ) ≠ 0 := by exact_mod_cast (show G₁ ≠ 0 by omega)
        field_simp [hG1ne]; ring
      rw [hrew]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hM1_sq
    exact hδ_le.trans hbase
  have hS1_bound :
      ∑ s₁ ∈ S₁, (((E' ∩ arcGridPts Y E_arc ((s₁.2 : ℝ) / (s₁.1 : ℝ))).card : ℝ)) ≤
        (800000 * (4 + 3 * (k : ℝ)) ^ 2 / F ^ ((235 : ℝ) / 154)) *
          (8 * Q_max ^ 2) ^ ((1679 : ℝ) / 12320) := by
    have hhyb := hybrid_pstar_well_spaced_le ha₀ (by omega : 1 ≤ k) hE_ge1 hδ₁_pos hδ₁_le1
      S₁ (fun s => (s.2 : ℝ) / (s.1 : ℝ)) hsep1
    have hEδ1_le : (E_arc : ℝ) / δ₁ ≤ 8 * (Q : ℝ) * Q_max / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2) := by
      have hrew : (E_arc : ℝ) / δ₁ = (E_arc : ℝ) * (4 * (Q : ℝ) ^ 2 / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2)) := by
        dsimp [δ₁]; rw [div_div_eq_mul_div, mul_div_assoc]
      rw [hrew]
      calc (E_arc : ℝ) * (4 * (Q : ℝ) ^ 2 / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2))
          ≤ (2 * Q_max / (Q : ℝ)) * (4 * (Q : ℝ) ^ 2 / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hE_le (by positivity)
        _ = 8 * (Q : ℝ) * Q_max / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2) := by field_simp [hQpos.ne']; ring
    have hEδ1_le_Y : (E_arc : ℝ) / δ₁ ≤ (Y : ℝ) := by
      refine hEδ1_le.trans ?_
      rw [div_le_iff₀ (by positivity)]
      linarith only [hcase1]
    have hEδ1_le_8Q2 : (E_arc : ℝ) / δ₁ ≤ 8 * Q_max ^ 2 := by
      have hd2G1_ge1 : (1 : ℝ) ≤ (d₂ : ℝ) * (G₁ : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd2
        have h2 : (1 : ℝ) ≤ (G₁ : ℝ) := by exact_mod_cast hG1
        have h3 : (1 : ℝ) ≤ (G₁ : ℝ) ^ 2 := by nlinarith only [h2]
        nlinarith only [h1, h3]
      calc (E_arc : ℝ) / δ₁ ≤ 8 * (Q : ℝ) * Q_max / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2) := hEδ1_le
        _ ≤ 8 * (Q : ℝ) * Q_max / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hd2G1_ge1
        _ = 8 * (Q : ℝ) * Q_max := by rw [div_one]
        _ ≤ 8 * Q_max * Q_max :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQle (by norm_num)) hQmax_pos.le
        _ = 8 * Q_max ^ 2 := by ring
    have hterm2 : ((E_arc : ℝ) / δ₁) / (Y : ℝ) ^ ((10641 : ℝ) / 12320) ≤
        ((E_arc : ℝ) / δ₁) ^ ((1679 : ℝ) / 12320) := by
      have hu_pos : 0 < (E_arc : ℝ) / δ₁ := by positivity
      have hpow : ((E_arc : ℝ) / δ₁) ^ ((10641 : ℝ) / 12320) ≤ (Y : ℝ) ^ ((10641 : ℝ) / 12320) :=
        Real.rpow_le_rpow hu_pos.le hEδ1_le_Y (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      calc (E_arc : ℝ) / δ₁ = ((E_arc : ℝ) / δ₁) ^ ((1679 : ℝ) / 12320) * ((E_arc : ℝ) / δ₁) ^ ((10641 : ℝ) / 12320) := by
            rw [← Real.rpow_add hu_pos]; norm_num
        _ ≤ ((E_arc : ℝ) / δ₁) ^ ((1679 : ℝ) / 12320) * (Y : ℝ) ^ ((10641 : ℝ) / 12320) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    calc ∑ s₁ ∈ S₁, (((E' ∩ arcGridPts Y E_arc ((s₁.2 : ℝ) / (s₁.1 : ℝ))).card : ℝ))
        ≤ ∑ s₁ ∈ S₁, (1 / F ^ ((235 : ℝ) / 154)) *
            ∑ a ∈ arcGridPts Y E_arc ((s₁.2 : ℝ) / (s₁.1 : ℝ)),
              (F10 a₀ k ((a : ℝ) / (Y : ℝ))) ^ ((235 : ℝ) / 154) :=
          Finset.sum_le_sum fun s₁ _ => card_inter_arc_le_div_F_pstar hF E' hE'F _
      _ = (1 / F ^ ((235 : ℝ) / 154)) * ∑ s₁ ∈ S₁,
            ∑ a ∈ arcGridPts Y E_arc ((s₁.2 : ℝ) / (s₁.1 : ℝ)),
              (F10 a₀ k ((a : ℝ) / (Y : ℝ))) ^ ((235 : ℝ) / 154) := by rw [← Finset.mul_sum]
      _ ≤ (1 / F ^ ((235 : ℝ) / 154)) * (400000 * (4 + 3 * (k : ℝ)) ^ 2 *
            (((E_arc : ℝ) / δ₁) ^ ((1679 : ℝ) / 12320) +
              ((E_arc : ℝ) / δ₁) / (Y : ℝ) ^ ((10641 : ℝ) / 12320))) :=
          mul_le_mul_of_nonneg_left hhyb (by positivity)
      _ ≤ (1 / F ^ ((235 : ℝ) / 154)) * (400000 * (4 + 3 * (k : ℝ)) ^ 2 *
            (2 * ((E_arc : ℝ) / δ₁) ^ ((1679 : ℝ) / 12320))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (by positivity)
      _ ≤ (1 / F ^ ((235 : ℝ) / 154)) * (400000 * (4 + 3 * (k : ℝ)) ^ 2 *
            (2 * (8 * Q_max ^ 2) ^ ((1679 : ℝ) / 12320))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hEδ1_le_8Q2 (by norm_num)) (by norm_num))
            (by positivity)) (by positivity)
      _ = (800000 * (4 + 3 * (k : ℝ)) ^ 2 / F ^ ((235 : ℝ) / 154)) *
            (8 * Q_max ^ 2) ^ ((1679 : ℝ) / 12320) := by ring
  -- Combine via union bound over hcover
  have hcard_nat : (simulBlock Y Q_max Q G₁ G₂ R d₂ E').card ≤
      ∑ s₁ ∈ S₁,
        (E' ∩ arcGridPts Y E_arc ((s₁.2 : ℝ) / (s₁.1 : ℝ))).card *
          ∑ r ∈ s₁.1.divisors.filter (fun (r : ℕ) => R ≤ r ∧ r < 2 * R),
            ∑ s₂ ∈ S₂ r, (E' ∩ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ))).card := by
    calc (simulBlock Y Q_max Q G₁ G₂ R d₂ E').card
        ≤ (S₁.biUnion (fun s₁ =>
            (E' ∩ arcGridPts Y E_arc ((s₁.2 : ℝ) / (s₁.1 : ℝ))).biUnion (fun a₁ =>
              (s₁.1.divisors.filter (fun (r : ℕ) => R ≤ r ∧ r < 2 * R)).biUnion (fun r =>
                (S₂ r).biUnion (fun s₂ =>
                  (E' ∩ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ))).image (fun a₂ => (a₁, a₂))))))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ s₁ ∈ S₁,
            ((E' ∩ arcGridPts Y E_arc ((s₁.2 : ℝ) / (s₁.1 : ℝ))).biUnion (fun a₁ =>
              (s₁.1.divisors.filter (fun (r : ℕ) => R ≤ r ∧ r < 2 * R)).biUnion (fun r =>
                (S₂ r).biUnion (fun s₂ =>
                  (E' ∩ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ))).image (fun a₂ => (a₁, a₂)))))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ s₁ ∈ S₁, ∑ _a₁ ∈ E' ∩ arcGridPts Y E_arc ((s₁.2 : ℝ) / (s₁.1 : ℝ)),
            ∑ r ∈ s₁.1.divisors.filter (fun (r : ℕ) => R ≤ r ∧ r < 2 * R),
              ∑ s₂ ∈ S₂ r, (E' ∩ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ))).card := by
          refine Finset.sum_le_sum fun s₁ _ => ?_
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a₁ _ => ?_)
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => ?_)
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s₂ _ => Finset.card_image_le)
      _ = ∑ s₁ ∈ S₁,
            (E' ∩ arcGridPts Y E_arc ((s₁.2 : ℝ) / (s₁.1 : ℝ))).card *
              ∑ r ∈ s₁.1.divisors.filter (fun (r : ℕ) => R ≤ r ∧ r < 2 * R),
                ∑ s₂ ∈ S₂ r, (E' ∩ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ))).card := by
          refine Finset.sum_congr rfl fun s₁ _ => ?_
          rw [Finset.sum_const, smul_eq_mul]
  have hcard_R : ((simulBlock Y Q_max Q G₁ G₂ R d₂ E').card : ℝ) ≤
      ∑ s₁ ∈ S₁,
        (((E' ∩ arcGridPts Y E_arc ((s₁.2 : ℝ) / (s₁.1 : ℝ))).card : ℝ)) *
          ∑ r ∈ s₁.1.divisors.filter (fun (r : ℕ) => R ≤ r ∧ r < 2 * R),
            ∑ s₂ ∈ S₂ r, (((E' ∩ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ))).card : ℝ)) := by
    exact_mod_cast hcard_nat
  -- Geometric mean (73/154, 81/154) of hS2_bound and hS2_triv
  have hS2_geom : ∀ r : ℕ, R ≤ r → r < 2 * R →
      ∑ s₂ ∈ S₂ r, (((E' ∩ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ))).card : ℝ)) ≤
        10 ^ 7 * (4 + 3 * (k : ℝ)) / F ^ ((73 : ℝ) / 154) *
          Q_max ^ ((73 : ℝ) / 154 * ((27 : ℝ) / 77) + (81 : ℝ) / 154) := by
    intro r hr_lo hr_hi
    set Xsum : ℝ := ∑ s₂ ∈ S₂ r, (((E' ∩ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ))).card : ℝ))
    have hXnn : 0 ≤ Xsum := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hA : Xsum ≤ 1600000 * (4 + 3 * (k : ℝ)) / F * Q_max ^ ((27 : ℝ) / 77) := by
      have h1 := hS2_bound r hr_lo hr_hi
      have h64 : (64 * Q_max) ^ ((27 : ℝ) / 77) ≤ 10 * Q_max ^ ((27 : ℝ) / 77) := by
        rw [Real.mul_rpow (by norm_num) hQmax_pos.le]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hlt : (64 : ℝ) ^ ((27 : ℝ) / 77) ≤ (64 : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have hsq : (64 : ℝ) ^ ((1 : ℝ) / 2) = 8 := by
          rw [show (64 : ℝ) = (8 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      calc Xsum ≤ (160000 * (4 + 3 * (k : ℝ)) / F) * (64 * Q_max) ^ ((27 : ℝ) / 77) := h1
        _ ≤ (160000 * (4 + 3 * (k : ℝ)) / F) * (10 * Q_max ^ ((27 : ℝ) / 77)) :=
            mul_le_mul_of_nonneg_left h64 (by positivity)
        _ = 1600000 * (4 + 3 * (k : ℝ)) / F * Q_max ^ ((27 : ℝ) / 77) := by ring
    have hB : Xsum ≤ 1536 * Q_max := hS2_triv r hr_lo hr_hi
    by_cases hX0 : Xsum = 0
    · rw [hX0]; positivity
    have hXpos : 0 < Xsum := lt_of_le_of_ne hXnn (Ne.symm hX0)
    have hgm : Xsum ≤ (1600000 * (4 + 3 * (k : ℝ)) / F * Q_max ^ ((27 : ℝ) / 77)) ^ ((73 : ℝ) / 154) *
        (1536 * Q_max) ^ ((81 : ℝ) / 154) := by
      calc Xsum = Xsum ^ ((73 : ℝ) / 154 + (81 : ℝ) / 154) := by
            rw [show ((73 : ℝ) / 154 + (81 : ℝ) / 154) = 1 by norm_num, Real.rpow_one]
        _ = Xsum ^ ((73 : ℝ) / 154) * Xsum ^ ((81 : ℝ) / 154) := Real.rpow_add hXpos _ _
        _ ≤ (1600000 * (4 + 3 * (k : ℝ)) / F * Q_max ^ ((27 : ℝ) / 77)) ^ ((73 : ℝ) / 154) *
            (1536 * Q_max) ^ ((81 : ℝ) / 154) :=
            mul_le_mul (Real.rpow_le_rpow hXnn hA (by norm_num))
              (Real.rpow_le_rpow hXnn hB (by norm_num))
              (Real.rpow_nonneg hXnn _)
              (Real.rpow_nonneg (by positivity) _)
    refine hgm.trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow (by positivity) hF.le,
      Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul hQmax_pos.le,
      Real.mul_rpow (by norm_num) hQmax_pos.le]
    have hc1 : (1600000 : ℝ) ^ ((73 : ℝ) / 154) ≤ 1600 := by
      have h1 : (1600000 : ℝ) ^ ((73 : ℝ) / 154) ≤ (1600000 : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h2 : (1600000 : ℝ) ^ ((1 : ℝ) / 2) ≤ (1600 ^ 2 : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      have h3 : ((1600 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) = 1600 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have hc2 : (1536 : ℝ) ^ ((81 : ℝ) / 154) ≤ 1536 := by
      calc (1536 : ℝ) ^ ((81 : ℝ) / 154) ≤ (1536 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 1536 := Real.rpow_one _
    have h43 : (4 + 3 * (k : ℝ)) ^ ((73 : ℝ) / 154) ≤ 4 + 3 * (k : ℝ) := by
      have hge1 : (1 : ℝ) ≤ 4 + 3 * (k : ℝ) := by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
      calc (4 + 3 * (k : ℝ)) ^ ((73 : ℝ) / 154) ≤ (4 + 3 * (k : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
        _ = 4 + 3 * (k : ℝ) := Real.rpow_one _
    have hqcomb : Q_max ^ ((27 : ℝ) / 77 * ((73 : ℝ) / 154)) * Q_max ^ ((81 : ℝ) / 154) =
        Q_max ^ ((73 : ℝ) / 154 * ((27 : ℝ) / 77) + (81 : ℝ) / 154) := by
      rw [← Real.rpow_add hQmax_pos]; congr 1; ring
    have hconst : (1600 : ℝ) * 1536 ≤ 10 ^ 7 := by norm_num
    calc (1600000 : ℝ) ^ ((73 : ℝ) / 154) * (4 + 3 * (k : ℝ)) ^ ((73 : ℝ) / 154) / F ^ ((73 : ℝ) / 154) *
          Q_max ^ ((27 : ℝ) / 77 * ((73 : ℝ) / 154)) *
          ((1536 : ℝ) ^ ((81 : ℝ) / 154) * Q_max ^ ((81 : ℝ) / 154))
        = ((1600000 : ℝ) ^ ((73 : ℝ) / 154) * (1536 : ℝ) ^ ((81 : ℝ) / 154)) *
          (4 + 3 * (k : ℝ)) ^ ((73 : ℝ) / 154) / F ^ ((73 : ℝ) / 154) *
          (Q_max ^ ((27 : ℝ) / 77 * ((73 : ℝ) / 154)) * Q_max ^ ((81 : ℝ) / 154)) := by ring
      _ ≤ (1600 * 1536) * (4 + 3 * (k : ℝ)) / F ^ ((73 : ℝ) / 154) *
          Q_max ^ ((73 : ℝ) / 154 * ((27 : ℝ) / 77) + (81 : ℝ) / 154) := by
          rw [hqcomb]
          have h12 := mul_le_mul hc1 hc2 (by positivity) (by positivity)
          have h123 := mul_le_mul h12 h43 (by positivity) (by positivity)
          have h4 := div_le_div_of_nonneg_right h123 (Real.rpow_nonneg hF.le ((73 : ℝ) / 154))
          exact mul_le_mul_of_nonneg_right h4 (by positivity)
      _ ≤ 10 ^ 7 * (4 + 3 * (k : ℝ)) / F ^ ((73 : ℝ) / 154) *
          Q_max ^ ((73 : ℝ) / 154 * ((27 : ℝ) / 77) + (81 : ℝ) / 154) := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity)) (by positivity)
  -- Bound the divisor count for each s₁ ∈ S₁ (since s₁.1 ≤ M₁ ≤ 2 * Q ≤ 2 * Q_max)
  have hinner_bd : ∀ s₁ ∈ S₁,
      ∑ r ∈ s₁.1.divisors.filter (fun (r : ℕ) => R ≤ r ∧ r < 2 * R),
        ∑ s₂ ∈ S₂ r, (((E' ∩ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ))).card : ℝ)) ≤
      (C_div * (2 * Q_max) ^ eps_div) *
        (10 ^ 7 * (4 + 3 * (k : ℝ)) / F ^ ((73 : ℝ) / 154) *
          Q_max ^ ((73 : ℝ) / 154 * ((27 : ℝ) / 77) + (81 : ℝ) / 154)) := by
    intro s₁ hs₁
    rcases Finset.mem_biUnion.mp hs₁ with ⟨q₁, hq₁, hm₁⟩
    rcases Finset.mem_image.mp hm₁ with ⟨b₁, _, hseq⟩
    rcases Finset.mem_filter.mp hq₁ with ⟨hq₁_icc, _⟩
    subst hseq
    have hq1_pos : 1 ≤ q₁ := (Finset.mem_Icc.mp hq₁_icc).1
    have hq1_le : (q₁ : ℝ) ≤ 2 * Q_max := by
      have h1 : q₁ ≤ 2 * Q := le_trans (Finset.mem_Icc.mp hq₁_icc).2 (Nat.div_le_self _ _)
      have h2 : (q₁ : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast h1
      linarith
    have hdiv_le : ((q₁.divisors.filter (fun (r : ℕ) => R ≤ r ∧ r < 2 * R)).card : ℝ) ≤
        C_div * (2 * Q_max) ^ eps_div := by
      calc ((q₁.divisors.filter (fun (r : ℕ) => R ≤ r ∧ r < 2 * R)).card : ℝ)
          ≤ (q₁.divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        _ ≤ C_div * (q₁ : ℝ) ^ eps_div := hdiv q₁ hq1_pos
        _ ≤ C_div * (2 * Q_max) ^ eps_div :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hq1_le heps_div.le) hC_div.le
    calc ∑ r ∈ q₁.divisors.filter (fun (r : ℕ) => R ≤ r ∧ r < 2 * R),
          ∑ s₂ ∈ S₂ r, (((E' ∩ arcGridPts Y E_arc ((s₂.2 : ℝ) / (s₂.1 : ℝ))).card : ℝ))
        ≤ ∑ _r ∈ q₁.divisors.filter (fun (r : ℕ) => R ≤ r ∧ r < 2 * R),
            (10 ^ 7 * (4 + 3 * (k : ℝ)) / F ^ ((73 : ℝ) / 154) *
              Q_max ^ ((73 : ℝ) / 154 * ((27 : ℝ) / 77) + (81 : ℝ) / 154)) :=
          Finset.sum_le_sum fun r hr =>
            hS2_geom r (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2
      _ = ((q₁.divisors.filter (fun (r : ℕ) => R ≤ r ∧ r < 2 * R)).card : ℝ) *
            (10 ^ 7 * (4 + 3 * (k : ℝ)) / F ^ ((73 : ℝ) / 154) *
              Q_max ^ ((73 : ℝ) / 154 * ((27 : ℝ) / 77) + (81 : ℝ) / 154)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_div * (2 * Q_max) ^ eps_div) *
            (10 ^ 7 * (4 + 3 * (k : ℝ)) / F ^ ((73 : ℝ) / 154) *
              Q_max ^ ((73 : ℝ) / 154 * ((27 : ℝ) / 77) + (81 : ℝ) / 154)) :=
          mul_le_mul_of_nonneg_right hdiv_le (by positivity)
  -- Final numeric cleanup
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h43k : 4 + 3 * (k : ℝ) ≤ 5 * (k : ℝ) := by linarith
  have hF_prod : F ^ ((235 : ℝ) / 154) * F ^ ((73 : ℝ) / 154) = F ^ 2 := by
    rw [← Real.rpow_add hF, show ((235 : ℝ) / 154 + (73 : ℝ) / 154) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hrpow_comb :
      (8 * Q_max ^ 2) ^ ((1679 : ℝ) / 12320) * (2 * Q_max) ^ eps_div *
        Q_max ^ ((73 : ℝ) / 154 * ((27 : ℝ) / 77) + (81 : ℝ) / 154) ≤
        16 * Q_max ^ ((457603 : ℝ) / 474320 + eps_div) := by
    have h1 : (8 * Q_max ^ 2) ^ ((1679 : ℝ) / 12320) ≤ 8 * Q_max ^ ((1679 : ℝ) / 6160) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast Q_max 2,
        ← Real.rpow_mul hQmax_pos.le]
      have h8 : (8 : ℝ) ^ ((1679 : ℝ) / 12320) ≤ 8 := by
        calc (8 : ℝ) ^ ((1679 : ℝ) / 12320) ≤ (8 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 8 := Real.rpow_one 8
      rw [show (2 : ℕ) * ((1679 : ℝ) / 12320) = (1679 : ℝ) / 6160 by norm_num]
      exact mul_le_mul_of_nonneg_right h8 (by positivity)
    have h3 : (2 * Q_max) ^ eps_div ≤ 2 * Q_max ^ eps_div := by
      rw [Real.mul_rpow (by norm_num) hQmax_pos.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (2 : ℝ) ^ eps_div ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) heps_le1
        _ = 2 := Real.rpow_one 2
    have hmul12 := mul_le_mul h1 h3 (by positivity) (by positivity)
    have hpow_sum : Q_max ^ ((1679 : ℝ) / 6160) * Q_max ^ eps_div *
        Q_max ^ ((73 : ℝ) / 154 * ((27 : ℝ) / 77) + (81 : ℝ) / 154) =
        Q_max ^ ((457603 : ℝ) / 474320 + eps_div) := by
      rw [← Real.rpow_add hQmax_pos, ← Real.rpow_add hQmax_pos]; congr 1; linarith
    calc (8 * Q_max ^ 2) ^ ((1679 : ℝ) / 12320) * (2 * Q_max) ^ eps_div *
          Q_max ^ ((73 : ℝ) / 154 * ((27 : ℝ) / 77) + (81 : ℝ) / 154)
        ≤ (8 * Q_max ^ ((1679 : ℝ) / 6160) * (2 * Q_max ^ eps_div)) *
          Q_max ^ ((73 : ℝ) / 154 * ((27 : ℝ) / 77) + (81 : ℝ) / 154) :=
          mul_le_mul_of_nonneg_right hmul12 (by positivity)
      _ = 16 * (Q_max ^ ((1679 : ℝ) / 6160) * Q_max ^ eps_div *
          Q_max ^ ((73 : ℝ) / 154 * ((27 : ℝ) / 77) + (81 : ℝ) / 154)) := by ring
      _ = 16 * Q_max ^ ((457603 : ℝ) / 474320 + eps_div) := by rw [hpow_sum]
  calc ((simulBlock Y Q_max Q G₁ G₂ R d₂ E').card : ℝ)
      ≤ ∑ s₁ ∈ S₁, (((E' ∩ arcGridPts Y E_arc ((s₁.2 : ℝ) / (s₁.1 : ℝ))).card : ℝ)) *
          ((C_div * (2 * Q_max) ^ eps_div) *
            (10 ^ 7 * (4 + 3 * (k : ℝ)) / F ^ ((73 : ℝ) / 154) *
              Q_max ^ ((73 : ℝ) / 154 * ((27 : ℝ) / 77) + (81 : ℝ) / 154))) :=
        hcard_R.trans (Finset.sum_le_sum fun s₁ hs₁ =>
          mul_le_mul_of_nonneg_left (hinner_bd s₁ hs₁) (Nat.cast_nonneg _))
    _ = (∑ s₁ ∈ S₁, (((E' ∩ arcGridPts Y E_arc ((s₁.2 : ℝ) / (s₁.1 : ℝ))).card : ℝ))) *
          ((C_div * (2 * Q_max) ^ eps_div) *
            (10 ^ 7 * (4 + 3 * (k : ℝ)) / F ^ ((73 : ℝ) / 154) *
              Q_max ^ ((73 : ℝ) / 154 * ((27 : ℝ) / 77) + (81 : ℝ) / 154))) := by
        rw [← Finset.sum_mul]
    _ ≤ ((800000 * (4 + 3 * (k : ℝ)) ^ 2 / F ^ ((235 : ℝ) / 154)) *
          (8 * Q_max ^ 2) ^ ((1679 : ℝ) / 12320)) *
          ((C_div * (2 * Q_max) ^ eps_div) *
            (10 ^ 7 * (4 + 3 * (k : ℝ)) / F ^ ((73 : ℝ) / 154) *
              Q_max ^ ((73 : ℝ) / 154 * ((27 : ℝ) / 77) + (81 : ℝ) / 154))) :=
        mul_le_mul_of_nonneg_right hS1_bound (by positivity)
    _ = 800000 * 10 ^ 7 * (4 + 3 * (k : ℝ)) ^ 3 * C_div *
          ((8 * Q_max ^ 2) ^ ((1679 : ℝ) / 12320) * (2 * Q_max) ^ eps_div *
            Q_max ^ ((73 : ℝ) / 154 * ((27 : ℝ) / 77) + (81 : ℝ) / 154)) /
          (F ^ ((235 : ℝ) / 154) * F ^ ((73 : ℝ) / 154)) := by ring
    _ = 800000 * 10 ^ 7 * (4 + 3 * (k : ℝ)) ^ 3 * C_div *
          ((8 * Q_max ^ 2) ^ ((1679 : ℝ) / 12320) * (2 * Q_max) ^ eps_div *
            Q_max ^ ((73 : ℝ) / 154 * ((27 : ℝ) / 77) + (81 : ℝ) / 154)) / F ^ 2 := by rw [hF_prod]
    _ ≤ 800000 * 10 ^ 7 * (5 * (k : ℝ)) ^ 3 * C_div *
          (16 * Q_max ^ ((457603 : ℝ) / 474320 + eps_div)) / F ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h3k : (4 + 3 * (k : ℝ)) ^ 3 ≤ (5 * (k : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h43k 3
        have hmul := mul_le_mul h3k hrpow_comb (by positivity) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 800000 * 10 ^ 7 * C_div)
        linarith
    _ ≤ 10 ^ 17 * (k : ℝ) ^ 3 * C_div * Q_max ^ ((457603 : ℝ) / 474320 + eps_div) / F ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hnn : 0 ≤ (k : ℝ) ^ 3 * C_div * Q_max ^ ((457603 : ℝ) / 474320 + eps_div) := by positivity
        have hc : (800000 : ℝ) * 10 ^ 7 * 5 ^ 3 * 16 ≤ 10 ^ 17 := by norm_num
        calc 800000 * 10 ^ 7 * (5 * (k : ℝ)) ^ 3 * C_div *
              (16 * Q_max ^ ((457603 : ℝ) / 474320 + eps_div))
            = (800000 * 10 ^ 7 * 5 ^ 3 * 16) * ((k : ℝ) ^ 3 * C_div * Q_max ^ ((457603 : ℝ) / 474320 + eps_div)) := by ring
          _ ≤ 10 ^ 17 * ((k : ℝ) ^ 3 * C_div * Q_max ^ ((457603 : ℝ) / 474320 + eps_div)) :=
              mul_le_mul_of_nonneg_right hc hnn
          _ = 10 ^ 17 * (k : ℝ) ^ 3 * C_div * Q_max ^ ((457603 : ℝ) / 474320 + eps_div) := by ring

/-- **Case 2 block bound** (`d₂ * G₁^2 * 10^k < 8 * Q * Q_max`):
Uses `card_centers_near_point_le` directly on `E'` for `a₁` paired with
`sum_arc_single_q_cs_le` on `q = g₁ * q₁_red` for `a₂`. -/
lemma card_simulBlock_case2_le {a₀ k Q G₁ G₂ R d₂ : ℕ} (ha₀ : a₀ < 10) (hk : 2 ≤ k)
    (hQ : 1 ≤ Q) (hG1 : 1 ≤ G₁) (hd2 : 1 ≤ d₂)
    {Q_max F : ℝ} (hQle : (Q : ℝ) ≤ Q_max) (hQX : 2000 * Q_max ≤ ((10 ^ k : ℕ) : ℝ))
    (hF : 0 < F)
    (hcase2 : (d₂ : ℝ) * (G₁ : ℝ) ^ 2 * ((10 ^ k : ℕ) : ℝ) < 8 * (Q : ℝ) * Q_max)
    (E' : Finset ℕ) (hE' : E' ⊆ Finset.range (10 ^ k))
    (hE'F : ∀ a ∈ E', F ≤ F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ))) :
    ((simulBlock (10 ^ k) Q_max Q G₁ G₂ R d₂ E').card : ℝ) ≤
      10 ^ 11 * (k : ℝ) ^ 2 * (E'.card : ℝ) * Q_max ^ 3 /
        (F * ((10 ^ k : ℕ) : ℝ) ^ ((31 : ℝ) / 21)) := by
  classical
  set Y : ℕ := 10 ^ k
  have hY1 : 1 ≤ Y := Nat.one_le_pow k 10 (by norm_num)
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hG1pos : (0 : ℝ) < (G₁ : ℝ) := by exact_mod_cast hG1
  have hd2pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast hd2
  have hQmax_ge1 : (1 : ℝ) ≤ Q_max := le_trans (by exact_mod_cast hQ) hQle
  have hQmax_pos : (0 : ℝ) < Q_max := by linarith
  by_cases hemp : simulBlock Y Q_max Q G₁ G₂ R d₂ E' = ∅
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  set E_arc : ℕ := Nat.ceil (Q_max / (Q : ℝ))
  have hE_ge1 : 1 ≤ E_arc := by
    have h1 : (1 : ℝ) ≤ Q_max / (Q : ℝ) := (one_le_div hQpos).mpr hQle
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hE_ge_rat : Q_max / (Q : ℝ) ≤ (E_arc : ℝ) := Nat.le_ceil _
  have hE_le : (E_arc : ℝ) ≤ 2 * Q_max / (Q : ℝ) := by
    have h1 : (1 : ℝ) ≤ Q_max / (Q : ℝ) := (one_le_div hQpos).mpr hQle
    have h2 : (E_arc : ℝ) ≤ Q_max / (Q : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    rw [mul_div_assoc]; linarith
  set M₁ : ℕ := 2 * Q / G₁
  set S₁ : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 M₁).filter (fun (q₁ : ℕ) => smooth10Part q₁ = d₂)).biUnion
      (fun q₁ => ((Finset.range q₁).filter (fun (b₁ : ℕ) => Nat.Coprime b₁ q₁)).image (fun b₁ => (q₁, b₁)))
  -- For each q, let R_q := (Finset.range q).biUnion (fun b => E' ∩ arcGridPts Y E_arc (b / q))
  let Rq : ℕ → Finset ℕ := fun q =>
    (Finset.range q).biUnion (fun b => E' ∩ arcGridPts Y E_arc ((b : ℝ) / (q : ℝ)))
  -- Every (a₁, a₂) ∈ simulBlock is covered by a₁ ∈ E', s₁ ∈ S₁ with a₁ ∈ arc(s₁), g₁ ∈ [G₁, 2G₁), a₂ ∈ Rq (g₁ * s₁.1)
  have hcover : simulBlock Y Q_max Q G₁ G₂ R d₂ E' ⊆
      E'.biUnion (fun a₁ =>
        (S₁.filter (fun s₁ => distInt ((a₁ : ℝ) / (Y : ℝ) - (s₁.2 : ℝ) / (s₁.1 : ℝ)) ≤
            (E_arc : ℝ) / (Y : ℝ))).biUnion (fun s₁ =>
          (Finset.Ico G₁ (2 * G₁)).biUnion (fun g₁ =>
            (Rq (g₁ * s₁.1)).image (fun a₂ => (a₁, a₂))))) := by
    intro p hp
    unfold simulBlock at hp
    rcases Finset.mem_filter.mp hp with ⟨hprod_p, g₁, g₂, r, b₁, b₂,
      hg1_lo, hg1_hi, hg2_lo, _, hr_lo, _, hq_lo, hq_hi, _, hd2_eq,
      hb1_lt, hcop1, hb2_lt, _, hdist1, hdist2⟩
    rcases Finset.mem_product.mp hprod_p with ⟨ha1E, ha2E⟩
    set q₁ := g₂ * r
    set q := g₁ * q₁
    have hq1_pos : 1 ≤ q₁ := Nat.mul_pos (by omega) (by omega)
    have hq_eq : q = g₁ * g₂ * r := by dsimp [q, q₁]; ring
    have hq1_le_M1 : q₁ ≤ M₁ := by
      dsimp [M₁]
      rw [Nat.le_div_iff_mul_le (by omega : 0 < G₁)]
      calc q₁ * G₁ ≤ (g₂ * r) * g₁ := Nat.mul_le_mul_left _ hg1_lo
        _ = g₁ * g₂ * r := by ring
        _ ≤ 2 * Q := hq_hi.le
    have hs1_mem : (q₁, b₁) ∈ S₁ := by
      refine Finset.mem_biUnion.mpr ⟨q₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1_pos, hq1_le_M1⟩, hd2_eq⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨b₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb1_lt, hcop1⟩, rfl⟩
    have hEY_ge : Q_max / (((g₁ * g₂ * r : ℕ) : ℝ) * (Y : ℝ)) ≤ (E_arc : ℝ) / (Y : ℝ) := by
      have hQ_le_q : (Q : ℝ) ≤ ((g₁ * g₂ * r : ℕ) : ℝ) := by exact_mod_cast hq_lo
      calc Q_max / (((g₁ * g₂ * r : ℕ) : ℝ) * (Y : ℝ))
          ≤ Q_max / ((Q : ℝ) * (Y : ℝ)) :=
            div_le_div_of_nonneg_left hQmax_pos.le (by positivity)
              (mul_le_mul_of_nonneg_right hQ_le_q hYpos.le)
        _ = (Q_max / (Q : ℝ)) / (Y : ℝ) := by ring
        _ ≤ (E_arc : ℝ) / (Y : ℝ) := div_le_div_of_nonneg_right hE_ge_rat hYpos.le
    have ha2_Rq : p.2 ∈ Rq (g₁ * q₁) := by
      dsimp [Rq]
      refine Finset.mem_biUnion.mpr ⟨g₂ * b₂, ?_, ?_⟩
      · rw [Finset.mem_range]
        calc g₂ * b₂ < g₂ * (g₁ * r) := Nat.mul_lt_mul_of_pos_left hb2_lt (by omega)
          _ = g₁ * (g₂ * r) := by ring
      · refine Finset.mem_inter.mpr ⟨ha2E, ?_⟩
        unfold arcGridPts
        refine Finset.mem_filter.mpr ⟨hE' ha2E, ?_⟩
        have hfrac : ((g₂ * b₂ : ℕ) : ℝ) / ((g₁ * q₁ : ℕ) : ℝ) = (b₂ : ℝ) / ((g₁ * r : ℕ) : ℝ) := by
          have hg2ne : (g₂ : ℝ) ≠ 0 := by exact_mod_cast (show g₂ ≠ 0 by omega)
          have hg1ne : (g₁ : ℝ) ≠ 0 := by exact_mod_cast (show g₁ ≠ 0 by omega)
          have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
          dsimp [q₁]; push_cast; field_simp [hg2ne, hg1ne, hrne]
        rw [hfrac]
        exact hdist2.trans hEY_ge
    refine Finset.mem_biUnion.mpr ⟨p.1, ha1E,
      Finset.mem_biUnion.mpr ⟨(q₁, b₁), Finset.mem_filter.mpr ⟨hs1_mem, hdist1.trans hEY_ge⟩,
        Finset.mem_biUnion.mpr ⟨g₁, Finset.mem_Ico.mpr ⟨hg1_lo, hg1_hi⟩,
          Finset.mem_image.mpr ⟨p.2, ha2_Rq, rfl⟩⟩⟩⟩
  -- 1) Bound #(Rq (g₁ * s₁.1)) via sum_arc_single_q_cs_le for every s₁ ∈ S₁ and g₁ ∈ [G₁, 2G₁)
  have hRq_bound : ∀ s₁ ∈ S₁, ∀ g₁ ∈ Finset.Ico G₁ (2 * G₁),
      ((Rq (g₁ * s₁.1)).card : ℝ) ≤
        200000 * (4 + 3 * (k : ℝ)) ^ 2 / F *
          (Q_max / (Q : ℝ)) ^ ((27 : ℝ) / 77) *
          ((Y : ℝ) * (Q : ℝ) / Q_max) ^ ((1 : ℝ) / 42) *
          ((Q : ℝ) * Q_max / (Y : ℝ)) ^ ((1 : ℝ) / 2) := by
    intro s₁ hs₁ g₁ hg₁
    rcases Finset.mem_biUnion.mp hs₁ with ⟨q₁, hq₁, hm₁⟩
    rcases Finset.mem_image.mp hm₁ with ⟨b₁, _, hseq⟩
    rcases Finset.mem_filter.mp hq₁ with ⟨hq₁_icc, hsm_q1⟩
    subst hseq
    have hq1_pos : 1 ≤ q₁ := (Finset.mem_Icc.mp hq₁_icc).1
    have hq1_le_M1 : q₁ ≤ M₁ := (Finset.mem_Icc.mp hq₁_icc).2
    have hg1_lo : G₁ ≤ g₁ := (Finset.mem_Ico.mp hg₁).1
    have hg1_hi : g₁ < 2 * G₁ := (Finset.mem_Ico.mp hg₁).2
    set q : ℕ := g₁ * q₁
    have hq_pos : 1 ≤ q := Nat.mul_pos (by omega) hq1_pos
    have hq_le_4Q : q ≤ 4 * Q := by
      have h1 : q₁ * G₁ ≤ 2 * Q := le_trans (Nat.mul_le_mul_right G₁ hq1_le_M1) (Nat.div_mul_le_self _ _)
      calc q = g₁ * q₁ := rfl
        _ ≤ (2 * G₁) * q₁ := Nat.mul_le_mul_right q₁ hg1_hi.le
        _ = 2 * (q₁ * G₁) := by ring
        _ ≤ 2 * (2 * Q) := Nat.mul_le_mul_left 2 h1
        _ = 4 * Q := by ring
    have hsm_q_le : (smooth10Part q : ℝ) ≤ 16 * (Q : ℝ) * Q_max / (Y : ℝ) := by
      rw [show smooth10Part q = smooth10Part g₁ * smooth10Part q₁ from
        smooth10Part_mul_eq (by omega) hq1_pos, hsm_q1]
      have hsm_g1 : smooth10Part g₁ ≤ 2 * G₁ := le_trans (smooth10Part_le (by omega)) hg1_hi.le
      have h1 : ((smooth10Part g₁ * d₂ : ℕ) : ℝ) ≤ 2 * (d₂ : ℝ) * (G₁ : ℝ) ^ 2 := by
        have hG1_le_sq : G₁ ≤ G₁ ^ 2 := by nlinarith
        have hnat : smooth10Part g₁ * d₂ ≤ 2 * d₂ * G₁ ^ 2 := by
          calc smooth10Part g₁ * d₂ ≤ (2 * G₁) * d₂ := Nat.mul_le_mul_right d₂ hsm_g1
            _ = 2 * d₂ * G₁ := by ring
            _ ≤ 2 * d₂ * G₁ ^ 2 := Nat.mul_le_mul_left (2 * d₂) hG1_le_sq
        exact_mod_cast hnat
      rw [le_div_iff₀ hYpos]
      nlinarith [hcase2]
    have hsmall : 200 * q * E_arc < Y := by
      have hR : (200 * q * E_arc : ℝ) < (Y : ℝ) := by
        have hqR : (q : ℝ) ≤ 4 * (Q : ℝ) := by exact_mod_cast hq_le_4Q
        calc (200 * q * E_arc : ℝ) = 200 * (q : ℝ) * (E_arc : ℝ) := by ring
          _ ≤ 200 * (4 * (Q : ℝ)) * (2 * Q_max / (Q : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hqR (by norm_num)) hE_le (by positivity) (by positivity)
          _ = 1600 * Q_max := by field_simp [hQpos.ne']; ring
          _ < 2000 * Q_max := by linarith
          _ ≤ (Y : ℝ) := hQX
      exact_mod_cast hR
    have hcs_q := sum_arc_single_q_cs_le ha₀ hq_pos hE_ge1 hsmall
    -- Bound #(Rq q) ≤ (1/F) * ∑ b < q, ∑ a ∈ arc(b/q), F10(a/Y)
    have hRq_F : ((Rq q).card : ℝ) ≤
        (1 / F) * ∑ b ∈ Finset.range q,
          ∑ a ∈ arcGridPts Y E_arc ((b : ℝ) / (q : ℝ)), F10 a₀ k ((a : ℝ) / (Y : ℝ)) := by
      have hcard_nat : (Rq q).card ≤
          ∑ b ∈ Finset.range q, (E' ∩ arcGridPts Y E_arc ((b : ℝ) / (q : ℝ))).card :=
        Finset.card_biUnion_le
      have hcard_R : ((Rq q).card : ℝ) ≤
          ∑ b ∈ Finset.range q, (((E' ∩ arcGridPts Y E_arc ((b : ℝ) / (q : ℝ))).card : ℝ)) := by
        exact_mod_cast hcard_nat
      calc ((Rq q).card : ℝ)
          ≤ ∑ b ∈ Finset.range q, (1 / F) *
              ∑ a ∈ arcGridPts Y E_arc ((b : ℝ) / (q : ℝ)), F10 a₀ k ((a : ℝ) / (Y : ℝ)) :=
            hcard_R.trans (Finset.sum_le_sum fun b _ => card_inter_arc_le_div_F hF E' hE'F _)
        _ = (1 / F) * ∑ b ∈ Finset.range q,
              ∑ a ∈ arcGridPts Y E_arc ((b : ℝ) / (q : ℝ)), F10 a₀ k ((a : ℝ) / (Y : ℝ)) := by
            rw [← Finset.mul_sum]
    -- Simplify factors in hcs_q
    have hE27 : (E_arc : ℝ) ^ ((27 : ℝ) / 77) ≤ 2 * (Q_max / (Q : ℝ)) ^ ((27 : ℝ) / 77) := by
      calc (E_arc : ℝ) ^ ((27 : ℝ) / 77)
          ≤ (2 * (Q_max / (Q : ℝ))) ^ ((27 : ℝ) / 77) :=
            Real.rpow_le_rpow (by positivity) (by rw [← mul_div_assoc]; exact hE_le) (by norm_num)
        _ = (2 : ℝ) ^ ((27 : ℝ) / 77) * (Q_max / (Q : ℝ)) ^ ((27 : ℝ) / 77) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * (Q_max / (Q : ℝ)) ^ ((27 : ℝ) / 77) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (2 : ℝ) ^ ((27 : ℝ) / 77) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hYE42 : ((Y : ℝ) / (E_arc : ℝ)) ^ ((1 : ℝ) / 42) ≤
        ((Y : ℝ) * (Q : ℝ) / Q_max) ^ ((1 : ℝ) / 42) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have hrew : (Y : ℝ) * (Q : ℝ) / Q_max = (Y : ℝ) / (Q_max / (Q : ℝ)) := by
        field_simp [hQpos.ne', hQmax_pos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_left hYpos.le (by positivity) hE_ge_rat
    have hsqrt_le :
        Real.sqrt (6400 * ((q : ℝ) ^ 2 * (E_arc : ℝ)) / (Y : ℝ) + 8 * (smooth10Part q : ℝ)) ≤
          500 * ((Q : ℝ) * Q_max / (Y : ℝ)) ^ ((1 : ℝ) / 2) := by
      have hq2E : (q : ℝ) ^ 2 * (E_arc : ℝ) ≤ 32 * (Q : ℝ) * Q_max := by
        have hqR : (q : ℝ) ≤ 4 * (Q : ℝ) := by exact_mod_cast hq_le_4Q
        have hq2 : (q : ℝ) ^ 2 ≤ 16 * (Q : ℝ) ^ 2 := by nlinarith
        calc (q : ℝ) ^ 2 * (E_arc : ℝ)
            ≤ (16 * (Q : ℝ) ^ 2) * (2 * Q_max / (Q : ℝ)) :=
              mul_le_mul hq2 hE_le (by positivity) (by positivity)
          _ = 32 * (Q : ℝ) * Q_max := by field_simp [hQpos.ne']; ring
      have hrad : 6400 * ((q : ℝ) ^ 2 * (E_arc : ℝ)) / (Y : ℝ) + 8 * (smooth10Part q : ℝ) ≤
          250000 * ((Q : ℝ) * Q_max / (Y : ℝ)) := by
        have h1 : 6400 * ((q : ℝ) ^ 2 * (E_arc : ℝ)) / (Y : ℝ) ≤
            204800 * ((Q : ℝ) * Q_max / (Y : ℝ)) := by
          calc 6400 * ((q : ℝ) ^ 2 * (E_arc : ℝ)) / (Y : ℝ)
              ≤ 6400 * (32 * (Q : ℝ) * Q_max) / (Y : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq2E (by norm_num)) hYpos.le
            _ = 204800 * ((Q : ℝ) * Q_max / (Y : ℝ)) := by ring
        have h2 : 8 * (smooth10Part q : ℝ) ≤ 128 * ((Q : ℝ) * Q_max / (Y : ℝ)) := by
          calc 8 * (smooth10Part q : ℝ)
              ≤ 8 * (16 * (Q : ℝ) * Q_max / (Y : ℝ)) :=
                mul_le_mul_of_nonneg_left hsm_q_le (by norm_num)
            _ = 128 * ((Q : ℝ) * Q_max / (Y : ℝ)) := by ring
        have hnn : 0 ≤ (Q : ℝ) * Q_max / (Y : ℝ) := by positivity
        linarith only [h1, h2, hnn]
      calc Real.sqrt (6400 * ((q : ℝ) ^ 2 * (E_arc : ℝ)) / (Y : ℝ) + 8 * (smooth10Part q : ℝ))
          ≤ Real.sqrt (250000 * ((Q : ℝ) * Q_max / (Y : ℝ))) := Real.sqrt_le_sqrt hrad
        _ = Real.sqrt (500 ^ 2) * Real.sqrt ((Q : ℝ) * Q_max / (Y : ℝ)) := by
            rw [show (250000 : ℝ) = 500 ^ 2 by norm_num, Real.sqrt_mul (by positivity)]
        _ = 500 * ((Q : ℝ) * Q_max / (Y : ℝ)) ^ ((1 : ℝ) / 2) := by
            rw [Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow]
    calc ((Rq q).card : ℝ)
        ≤ (1 / F) * (120 * (4 + 3 * (k : ℝ)) ^ 2 * (E_arc : ℝ) ^ ((27 : ℝ) / 77) *
            ((Y : ℝ) / (E_arc : ℝ)) ^ ((1 : ℝ) / 42) *
            Real.sqrt (6400 * ((q : ℝ) ^ 2 * (E_arc : ℝ)) / (Y : ℝ) + 8 * (smooth10Part q : ℝ))) :=
          hRq_F.trans (mul_le_mul_of_nonneg_left hcs_q (by positivity))
      _ ≤ (1 / F) * (120 * (4 + 3 * (k : ℝ)) ^ 2 * (2 * (Q_max / (Q : ℝ)) ^ ((27 : ℝ) / 77)) *
            ((Y : ℝ) * (Q : ℝ) / Q_max) ^ ((1 : ℝ) / 42) *
            (500 * ((Q : ℝ) * Q_max / (Y : ℝ)) ^ ((1 : ℝ) / 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h12 := mul_le_mul hE27 hYE42 (by positivity) (by positivity)
          have h123 := mul_le_mul h12 hsqrt_le (by positivity) (by positivity)
          have h4 := mul_le_mul_of_nonneg_left h123 (by positivity : (0 : ℝ) ≤ 120 * (4 + 3 * (k : ℝ)) ^ 2)
          linarith
      _ = 120000 * (4 + 3 * (k : ℝ)) ^ 2 / F *
            (Q_max / (Q : ℝ)) ^ ((27 : ℝ) / 77) *
            ((Y : ℝ) * (Q : ℝ) / Q_max) ^ ((1 : ℝ) / 42) *
            ((Q : ℝ) * Q_max / (Y : ℝ)) ^ ((1 : ℝ) / 2) := by ring
      _ ≤ 200000 * (4 + 3 * (k : ℝ)) ^ 2 / F *
            (Q_max / (Q : ℝ)) ^ ((27 : ℝ) / 77) *
            ((Y : ℝ) * (Q : ℝ) / Q_max) ^ ((1 : ℝ) / 42) *
            ((Q : ℝ) * Q_max / (Y : ℝ)) ^ ((1 : ℝ) / 2) := by
          have hnn : 0 ≤ (4 + 3 * (k : ℝ)) ^ 2 / F *
              (Q_max / (Q : ℝ)) ^ ((27 : ℝ) / 77) *
              ((Y : ℝ) * (Q : ℝ) / Q_max) ^ ((1 : ℝ) / 42) *
              ((Q : ℝ) * Q_max / (Y : ℝ)) ^ ((1 : ℝ) / 2) := by positivity
          have hrew1 : 120000 * (4 + 3 * (k : ℝ)) ^ 2 / F *
              (Q_max / (Q : ℝ)) ^ ((27 : ℝ) / 77) *
              ((Y : ℝ) * (Q : ℝ) / Q_max) ^ ((1 : ℝ) / 42) *
              ((Q : ℝ) * Q_max / (Y : ℝ)) ^ ((1 : ℝ) / 2) =
            120000 * ((4 + 3 * (k : ℝ)) ^ 2 / F *
              (Q_max / (Q : ℝ)) ^ ((27 : ℝ) / 77) *
              ((Y : ℝ) * (Q : ℝ) / Q_max) ^ ((1 : ℝ) / 42) *
              ((Q : ℝ) * Q_max / (Y : ℝ)) ^ ((1 : ℝ) / 2)) := by ring
          have hrew2 : 200000 * (4 + 3 * (k : ℝ)) ^ 2 / F *
              (Q_max / (Q : ℝ)) ^ ((27 : ℝ) / 77) *
              ((Y : ℝ) * (Q : ℝ) / Q_max) ^ ((1 : ℝ) / 42) *
              ((Q : ℝ) * Q_max / (Y : ℝ)) ^ ((1 : ℝ) / 2) =
            200000 * ((4 + 3 * (k : ℝ)) ^ 2 / F *
              (Q_max / (Q : ℝ)) ^ ((27 : ℝ) / 77) *
              ((Y : ℝ) * (Q : ℝ) / Q_max) ^ ((1 : ℝ) / 42) *
              ((Q : ℝ) * Q_max / (Y : ℝ)) ^ ((1 : ℝ) / 2)) := by ring
          rw [hrew1, hrew2]; linarith only [hnn]
  -- 2) For each a₁ ∈ E', bound #{s₁ ∈ S₁ | a₁ ∈ arc(s₁)} via card_centers_near_point_le
  set δ₁ : ℝ := (d₂ : ℝ) * (G₁ : ℝ) ^ 2 / (4 * (Q : ℝ) ^ 2)
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hsep1 : ∀ s ∈ S₁, ∀ t ∈ S₁, s ≠ t →
      δ₁ ≤ distInt ((s.2 : ℝ) / (s.1 : ℝ) - (t.2 : ℝ) / (t.1 : ℝ)) := by
    intro s hs t ht hne
    rcases Finset.mem_biUnion.mp hs with ⟨qs, hqs, hms⟩
    rcases Finset.mem_image.mp hms with ⟨bs, hbs, hseq⟩
    rcases Finset.mem_filter.mp hqs with ⟨hqs_icc, hsm_qs⟩
    rcases Finset.mem_filter.mp hbs with ⟨hbs_rng, hcop_s⟩
    rcases Finset.mem_biUnion.mp ht with ⟨qt, hqt, hmt⟩
    rcases Finset.mem_image.mp hmt with ⟨bt, hbt, hteq⟩
    rcases Finset.mem_filter.mp hqt with ⟨hqt_icc, hsm_qt⟩
    rcases Finset.mem_filter.mp hbt with ⟨hbt_rng, hcop_t⟩
    subst hseq; subst hteq
    have hd_qs : d₂ ∣ qs := by rw [← hsm_qs]; exact smooth10Part_dvd (Finset.mem_Icc.mp hqs_icc).1
    have hd_qt : d₂ ∣ qt := by rw [← hsm_qt]; exact smooth10Part_dvd (Finset.mem_Icc.mp hqt_icc).1
    have hbase := reduced_frac_sep_of_dvd (d := d₂) (M := M₁)
      hd2 (Finset.mem_Icc.mp hqs_icc).1 (Finset.mem_Icc.mp hqt_icc).1
      (Finset.mem_Icc.mp hqs_icc).2 (Finset.mem_Icc.mp hqt_icc).2
      hd_qs hd_qt (Finset.mem_range.mp hbs_rng) (Finset.mem_range.mp hbt_rng)
      hcop_s hcop_t hne
    have hM1_le : (M₁ : ℝ) ≤ 2 * (Q : ℝ) / (G₁ : ℝ) := by
      rw [le_div_iff₀ hG1pos]
      exact_mod_cast Nat.div_mul_le_self (2 * Q) G₁
    have hM1_sq : (M₁ : ℝ) ^ 2 ≤ (2 * (Q : ℝ) / (G₁ : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hM1_le 2
    have hM1_pos : 0 < (M₁ : ℝ) := by
      have : 1 ≤ M₁ := le_trans (Finset.mem_Icc.mp hqs_icc).1 (Finset.mem_Icc.mp hqs_icc).2
      exact_mod_cast this
    have hδ_le : δ₁ ≤ (d₂ : ℝ) / (M₁ : ℝ) ^ 2 := by
      have hrew : δ₁ = (d₂ : ℝ) / (2 * (Q : ℝ) / (G₁ : ℝ)) ^ 2 := by
        dsimp [δ₁]; field_simp [hG1pos.ne']; ring
      rw [hrew]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hM1_sq
    exact hδ_le.trans hbase
  have ha1_near : ∀ a₁ : ℕ,
      (((S₁.filter (fun s₁ => distInt ((a₁ : ℝ) / (Y : ℝ) - (s₁.2 : ℝ) / (s₁.1 : ℝ)) ≤
          (E_arc : ℝ) / (Y : ℝ))).card : ℝ)) ≤
        200 * ((Q : ℝ) * Q_max / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2 * (Y : ℝ))) := by
    intro a₁
    have hc := card_centers_near_point_le (E := E_arc) hY1 hδ₁_pos S₁
      (fun s => (s.2 : ℝ) / (s.1 : ℝ)) hsep1 ((a₁ : ℝ) / (Y : ℝ))
    have hEδY : (E_arc : ℝ) / (δ₁ * (Y : ℝ)) ≤ 8 * ((Q : ℝ) * Q_max / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2 * (Y : ℝ))) := by
      have hrew : (E_arc : ℝ) / (δ₁ * (Y : ℝ)) =
          (E_arc : ℝ) * (4 * (Q : ℝ) ^ 2 / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2 * (Y : ℝ))) := by
        dsimp [δ₁]; field_simp [hQpos.ne', hG1pos.ne', hd2pos.ne', hYpos.ne']
      rw [hrew]
      calc (E_arc : ℝ) * (4 * (Q : ℝ) ^ 2 / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2 * (Y : ℝ)))
          ≤ (2 * Q_max / (Q : ℝ)) * (4 * (Q : ℝ) ^ 2 / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2 * (Y : ℝ))) :=
            mul_le_mul_of_nonneg_right hE_le (by positivity)
        _ = 8 * ((Q : ℝ) * Q_max / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2 * (Y : ℝ))) := by
            field_simp [hQpos.ne']; ring
    have hge1 : (1 : ℝ) ≤ 8 * ((Q : ℝ) * Q_max / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2 * (Y : ℝ))) := by
      have h1 : 1 < 8 * (Q : ℝ) * Q_max / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2 * (Y : ℝ)) :=
        (one_lt_div (by positivity)).mpr hcase2
      have h2 : 8 * (Q : ℝ) * Q_max / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2 * (Y : ℝ)) =
          8 * ((Q : ℝ) * Q_max / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2 * (Y : ℝ))) := by ring
      linarith only [h1, h2]
    have hhc_rew : 4 * (4 * (E_arc : ℝ) / (δ₁ * (Y : ℝ)) + 2) =
        16 * ((E_arc : ℝ) / (δ₁ * (Y : ℝ))) + 8 := by ring
    rw [hhc_rew] at hc
    linarith only [hc, hEδY, hge1]
  -- Combine via union bound over hcover
  have hcard_nat : (simulBlock Y Q_max Q G₁ G₂ R d₂ E').card ≤
      ∑ a₁ ∈ E',
        ∑ s₁ ∈ S₁.filter (fun s₁ => distInt ((a₁ : ℝ) / (Y : ℝ) - (s₁.2 : ℝ) / (s₁.1 : ℝ)) ≤
            (E_arc : ℝ) / (Y : ℝ)),
          ∑ g₁ ∈ Finset.Ico G₁ (2 * G₁), (Rq (g₁ * s₁.1)).card := by
    calc (simulBlock Y Q_max Q G₁ G₂ R d₂ E').card
        ≤ (E'.biUnion (fun a₁ =>
            (S₁.filter (fun s₁ => distInt ((a₁ : ℝ) / (Y : ℝ) - (s₁.2 : ℝ) / (s₁.1 : ℝ)) ≤
                (E_arc : ℝ) / (Y : ℝ))).biUnion (fun s₁ =>
              (Finset.Ico G₁ (2 * G₁)).biUnion (fun g₁ =>
                (Rq (g₁ * s₁.1)).image (fun a₂ => (a₁, a₂)))))).card := Finset.card_le_card hcover
      _ ≤ ∑ a₁ ∈ E', ∑ s₁ ∈ S₁.filter (fun s₁ => distInt ((a₁ : ℝ) / (Y : ℝ) - (s₁.2 : ℝ) / (s₁.1 : ℝ)) ≤
              (E_arc : ℝ) / (Y : ℝ)),
            ∑ g₁ ∈ Finset.Ico G₁ (2 * G₁), (Rq (g₁ * s₁.1)).card := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a₁ _ => ?_)
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s₁ _ => ?_)
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun g₁ _ => Finset.card_image_le)
  have hcard_R : ((simulBlock Y Q_max Q G₁ G₂ R d₂ E').card : ℝ) ≤
      ∑ a₁ ∈ E',
        ∑ s₁ ∈ S₁.filter (fun s₁ => distInt ((a₁ : ℝ) / (Y : ℝ) - (s₁.2 : ℝ) / (s₁.1 : ℝ)) ≤
            (E_arc : ℝ) / (Y : ℝ)),
          ∑ g₁ ∈ Finset.Ico G₁ (2 * G₁), ((Rq (g₁ * s₁.1)).card : ℝ) := by
    exact_mod_cast hcard_nat
  set B_Rq : ℝ := 200000 * (4 + 3 * (k : ℝ)) ^ 2 / F *
    (Q_max / (Q : ℝ)) ^ ((27 : ℝ) / 77) *
    ((Y : ℝ) * (Q : ℝ) / Q_max) ^ ((1 : ℝ) / 42) *
    ((Q : ℝ) * Q_max / (Y : ℝ)) ^ ((1 : ℝ) / 2)
  have hB_nn : 0 ≤ B_Rq := by dsimp [B_Rq]; positivity
  have hsum_le : ((simulBlock Y Q_max Q G₁ G₂ R d₂ E').card : ℝ) ≤
      (E'.card : ℝ) * (200 * ((Q : ℝ) * Q_max / (Y : ℝ))) * B_Rq := by
    have hstep : ((simulBlock Y Q_max Q G₁ G₂ R d₂ E').card : ℝ) ≤
        ∑ a₁ ∈ E',
          (200 * ((Q : ℝ) * Q_max / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2 * (Y : ℝ)))) * ((G₁ : ℝ) * B_Rq) := by
      refine hcard_R.trans (Finset.sum_le_sum fun a₁ _ => ?_)
      calc ∑ s₁ ∈ S₁.filter (fun s₁ => distInt ((a₁ : ℝ) / (Y : ℝ) - (s₁.2 : ℝ) / (s₁.1 : ℝ)) ≤
                (E_arc : ℝ) / (Y : ℝ)),
              ∑ g₁ ∈ Finset.Ico G₁ (2 * G₁), ((Rq (g₁ * s₁.1)).card : ℝ)
          ≤ ∑ _s₁ ∈ S₁.filter (fun s₁ => distInt ((a₁ : ℝ) / (Y : ℝ) - (s₁.2 : ℝ) / (s₁.1 : ℝ)) ≤
                (E_arc : ℝ) / (Y : ℝ)), ((G₁ : ℝ) * B_Rq) := by
            refine Finset.sum_le_sum fun s₁ hs₁ => ?_
            calc ∑ g₁ ∈ Finset.Ico G₁ (2 * G₁), ((Rq (g₁ * s₁.1)).card : ℝ)
                ≤ ∑ _g₁ ∈ Finset.Ico G₁ (2 * G₁), B_Rq :=
                  Finset.sum_le_sum fun g₁ hg₁ => hRq_bound s₁ (Finset.mem_filter.mp hs₁).1 g₁ hg₁
              _ = ((Finset.Ico G₁ (2 * G₁)).card : ℝ) * B_Rq := by rw [Finset.sum_const, nsmul_eq_mul]
              _ = (G₁ : ℝ) * B_Rq := by rw [Nat.card_Ico, show 2 * G₁ - G₁ = G₁ by omega]
        _ = (((S₁.filter (fun s₁ => distInt ((a₁ : ℝ) / (Y : ℝ) - (s₁.2 : ℝ) / (s₁.1 : ℝ)) ≤
                (E_arc : ℝ) / (Y : ℝ))).card : ℝ)) * ((G₁ : ℝ) * B_Rq) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (200 * ((Q : ℝ) * Q_max / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2 * (Y : ℝ)))) * ((G₁ : ℝ) * B_Rq) :=
            mul_le_mul_of_nonneg_right (ha1_near a₁) (by positivity)
    have hd2G1_ge1 : (1 : ℝ) ≤ (d₂ : ℝ) * (G₁ : ℝ) := by
      have h1 : (1 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd2
      have h2 : (1 : ℝ) ≤ (G₁ : ℝ) := by exact_mod_cast hG1
      nlinarith
    have hsimp_fac :
        (200 * ((Q : ℝ) * Q_max / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2 * (Y : ℝ)))) * ((G₁ : ℝ) * B_Rq) ≤
          (200 * ((Q : ℝ) * Q_max / (Y : ℝ))) * B_Rq := by
      have heq : (200 * ((Q : ℝ) * Q_max / ((d₂ : ℝ) * (G₁ : ℝ) ^ 2 * (Y : ℝ)))) * ((G₁ : ℝ) * B_Rq) =
          (200 * ((Q : ℝ) * Q_max / (Y : ℝ)) * B_Rq) / ((d₂ : ℝ) * (G₁ : ℝ)) := by
        field_simp [hG1pos.ne', hd2pos.ne', hYpos.ne']
      rw [heq]
      exact div_le_self (by positivity) hd2G1_ge1
    calc ((simulBlock Y Q_max Q G₁ G₂ R d₂ E').card : ℝ)
        ≤ ∑ _a₁ ∈ E', (200 * ((Q : ℝ) * Q_max / (Y : ℝ))) * B_Rq :=
          hstep.trans (Finset.sum_le_sum fun _ _ => hsimp_fac)
      _ = (E'.card : ℝ) * (200 * ((Q : ℝ) * Q_max / (Y : ℝ))) * B_Rq := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Combine powers of Q, Q_max, Y: Q^(271/231) * Q_max^(422/231) * Y^(-31/21) ≤ Q_max^3 / Y^(31/21)
  have hrpow_id :
      ((Q : ℝ) * Q_max / (Y : ℝ)) *
        (Q_max / (Q : ℝ)) ^ ((27 : ℝ) / 77) *
        ((Y : ℝ) * (Q : ℝ) / Q_max) ^ ((1 : ℝ) / 42) *
        ((Q : ℝ) * Q_max / (Y : ℝ)) ^ ((1 : ℝ) / 2) ≤
      Q_max ^ 3 / (Y : ℝ) ^ ((31 : ℝ) / 21) := by
    have hlhs :
        ((Q : ℝ) * Q_max / (Y : ℝ)) *
          (Q_max / (Q : ℝ)) ^ ((27 : ℝ) / 77) *
          ((Y : ℝ) * (Q : ℝ) / Q_max) ^ ((1 : ℝ) / 42) *
          ((Q : ℝ) * Q_max / (Y : ℝ)) ^ ((1 : ℝ) / 2) =
        (Q : ℝ) ^ ((271 : ℝ) / 231) * Q_max ^ ((422 : ℝ) / 231) / (Y : ℝ) ^ ((31 : ℝ) / 21) := by
      rw [Real.div_rpow hQmax_pos.le hQpos.le,
        Real.div_rpow (by positivity) hQmax_pos.le, Real.mul_rpow hYpos.le hQpos.le,
        Real.div_rpow (by positivity) hYpos.le, Real.mul_rpow hQpos.le hQmax_pos.le]
      have hQ_comb : (Q : ℝ) * ((Q : ℝ) ^ ((27 : ℝ) / 77))⁻¹ * (Q : ℝ) ^ ((1 : ℝ) / 42) *
          (Q : ℝ) ^ ((1 : ℝ) / 2) = (Q : ℝ) ^ ((271 : ℝ) / 231) := by
        calc (Q : ℝ) * ((Q : ℝ) ^ ((27 : ℝ) / 77))⁻¹ * (Q : ℝ) ^ ((1 : ℝ) / 42) * (Q : ℝ) ^ ((1 : ℝ) / 2)
            = (Q : ℝ) ^ (1 : ℝ) * (Q : ℝ) ^ (-((27 : ℝ) / 77)) * (Q : ℝ) ^ ((1 : ℝ) / 42) *
                (Q : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [Real.rpow_one, Real.rpow_neg hQpos.le]
          _ = (Q : ℝ) ^ ((1 : ℝ) + -((27 : ℝ) / 77) + (1 : ℝ) / 42 + (1 : ℝ) / 2) := by
              rw [← Real.rpow_add hQpos, ← Real.rpow_add hQpos, ← Real.rpow_add hQpos]
          _ = (Q : ℝ) ^ ((271 : ℝ) / 231) := by congr 1; norm_num
      have hQm_comb : Q_max * Q_max ^ ((27 : ℝ) / 77) * (Q_max ^ ((1 : ℝ) / 42))⁻¹ *
          Q_max ^ ((1 : ℝ) / 2) = Q_max ^ ((422 : ℝ) / 231) := by
        calc Q_max * Q_max ^ ((27 : ℝ) / 77) * (Q_max ^ ((1 : ℝ) / 42))⁻¹ * Q_max ^ ((1 : ℝ) / 2)
            = Q_max ^ (1 : ℝ) * Q_max ^ ((27 : ℝ) / 77) * Q_max ^ (-((1 : ℝ) / 42)) *
                Q_max ^ ((1 : ℝ) / 2) := by
              rw [Real.rpow_one, Real.rpow_neg hQmax_pos.le]
          _ = Q_max ^ ((1 : ℝ) + (27 : ℝ) / 77 + -((1 : ℝ) / 42) + (1 : ℝ) / 2) := by
              rw [← Real.rpow_add hQmax_pos, ← Real.rpow_add hQmax_pos, ← Real.rpow_add hQmax_pos]
          _ = Q_max ^ ((422 : ℝ) / 231) := by congr 1; norm_num
      have hY_comb : (Y : ℝ) ^ ((1 : ℝ) / 42) / ((Y : ℝ) * (Y : ℝ) ^ ((1 : ℝ) / 2)) =
          ((Y : ℝ) ^ ((31 : ℝ) / 21))⁻¹ := by
        rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hYpos.le,
          show (Y : ℝ)⁻¹ = (Y : ℝ) ^ (-1 : ℝ) from (Real.rpow_neg_one _).symm,
          ← Real.rpow_neg hYpos.le, ← Real.rpow_add hYpos, ← Real.rpow_add hYpos]
        congr 1; norm_num
      have hrew :
          ((Q : ℝ) * Q_max / (Y : ℝ)) *
            (Q_max ^ ((27 : ℝ) / 77) / (Q : ℝ) ^ ((27 : ℝ) / 77)) *
            ((Y : ℝ) ^ ((1 : ℝ) / 42) * (Q : ℝ) ^ ((1 : ℝ) / 42) / Q_max ^ ((1 : ℝ) / 42)) *
            ((Q : ℝ) ^ ((1 : ℝ) / 2) * Q_max ^ ((1 : ℝ) / 2) / (Y : ℝ) ^ ((1 : ℝ) / 2)) =
          ((Q : ℝ) * ((Q : ℝ) ^ ((27 : ℝ) / 77))⁻¹ * (Q : ℝ) ^ ((1 : ℝ) / 42) * (Q : ℝ) ^ ((1 : ℝ) / 2)) *
            (Q_max * Q_max ^ ((27 : ℝ) / 77) * (Q_max ^ ((1 : ℝ) / 42))⁻¹ * Q_max ^ ((1 : ℝ) / 2)) *
            ((Y : ℝ) ^ ((1 : ℝ) / 42) / ((Y : ℝ) * (Y : ℝ) ^ ((1 : ℝ) / 2))) := by
        ring
      rw [hrew, hQ_comb, hQm_comb, hY_comb, ← div_eq_mul_inv]
    rw [hlhs]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc (Q : ℝ) ^ ((271 : ℝ) / 231) * Q_max ^ ((422 : ℝ) / 231)
        ≤ Q_max ^ ((271 : ℝ) / 231) * Q_max ^ ((422 : ℝ) / 231) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hQpos.le hQle (by norm_num)) (by positivity)
      _ = Q_max ^ ((271 : ℝ) / 231 + (422 : ℝ) / 231) := (Real.rpow_add hQmax_pos _ _).symm
      _ = Q_max ^ (3 : ℕ) := by
          rw [show ((271 : ℝ) / 231 + (422 : ℝ) / 231) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h43k : (4 + 3 * (k : ℝ)) ^ 2 ≤ 25 * (k : ℝ) ^ 2 := by nlinarith only [hk_ge2]
  calc ((simulBlock Y Q_max Q G₁ G₂ R d₂ E').card : ℝ)
      ≤ (E'.card : ℝ) * (200 * ((Q : ℝ) * Q_max / (Y : ℝ))) * B_Rq := hsum_le
    _ = 40000000 * (4 + 3 * (k : ℝ)) ^ 2 * (E'.card : ℝ) / F *
          (((Q : ℝ) * Q_max / (Y : ℝ)) *
            (Q_max / (Q : ℝ)) ^ ((27 : ℝ) / 77) *
            ((Y : ℝ) * (Q : ℝ) / Q_max) ^ ((1 : ℝ) / 42) *
            ((Q : ℝ) * Q_max / (Y : ℝ)) ^ ((1 : ℝ) / 2)) := by dsimp [B_Rq]; ring
    _ ≤ 40000000 * (25 * (k : ℝ) ^ 2) * (E'.card : ℝ) / F * (Q_max ^ 3 / (Y : ℝ) ^ ((31 : ℝ) / 21)) := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h43k (by norm_num : (0 : ℝ) ≤ 40000000))
          (Nat.cast_nonneg E'.card)
        have h2 := div_le_div_of_nonneg_right h1 hF.le
        exact mul_le_mul h2 hrpow_id (by positivity) (by positivity)
    _ = 10 ^ 9 * (k : ℝ) ^ 2 * (E'.card : ℝ) * Q_max ^ 3 / (F * (Y : ℝ) ^ ((31 : ℝ) / 21)) := by ring
    _ ≤ 10 ^ 11 * (k : ℝ) ^ 2 * (E'.card : ℝ) * Q_max ^ 3 / (F * (Y : ℝ) ^ ((31 : ℝ) / 21)) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hnn : 0 ≤ (k : ℝ) ^ 2 * (E'.card : ℝ) * Q_max ^ 3 := by positivity
        nlinarith only [hnn]

/-- Unified single-block bound (Case 1 or Case 2) for any dyadic block with `2^jQ ≤ Q_max`. -/
private lemma card_simulBlock_dyadic_le {a₀ k jQ jG1 jG2 jR u2 v2 : ℕ} (ha₀ : a₀ < 10) (hk : 2 ≤ k)
    {Q_max F C_div eps_div : ℝ} (hQle : ((2 ^ jQ : ℕ) : ℝ) ≤ Q_max)
    (hQX : 2000 * Q_max ≤ ((10 ^ k : ℕ) : ℝ))
    (hF : 0 < F) (hC_div : 0 < C_div) (heps_div : 0 < eps_div) (heps_le1 : eps_div ≤ 1)
    (hdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ eps_div)
    (E' : Finset ℕ) (hE' : E' ⊆ Finset.range (10 ^ k))
    (hE'F : ∀ a ∈ E', F ≤ F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ))) :
    ((simulBlock (10 ^ k) Q_max (2 ^ jQ) (2 ^ jG1) (2 ^ jG2) (2 ^ jR) (2 ^ u2 * 5 ^ v2) E').card : ℝ) ≤
      10 ^ 17 * (k : ℝ) ^ 3 * C_div * Q_max ^ ((457603 : ℝ) / 474320 + eps_div) / F ^ 2 +
      10 ^ 11 * (k : ℝ) ^ 2 * (E'.card : ℝ) * Q_max ^ 3 / (F * ((10 ^ k : ℕ) : ℝ) ^ ((31 : ℝ) / 21)) := by
  classical
  set Y : ℕ := 10 ^ k
  set Q := 2 ^ jQ
  set G₁ := 2 ^ jG1
  set G₂ := 2 ^ jG2
  set R := 2 ^ jR
  set d₂ := 2 ^ u2 * 5 ^ v2
  have hQmax_pos : 0 < Q_max := lt_of_lt_of_le (by dsimp [Q]; positivity) hQle
  by_cases hemp : simulBlock Y Q_max Q G₁ G₂ R d₂ E' = ∅
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  unfold simulBlock at hp0
  rcases Finset.mem_filter.mp hp0 with ⟨_, g₁, g₂, r, _, _, hg1_lo, _, hg2_lo, hg2_hi,
    hr_lo, _, _, hq_hi, hg12, _, _, _, _, _, _, _⟩
  have hQ1' : 1 ≤ Q := Nat.one_le_pow _ 2 (by norm_num)
  have hG1' : 1 ≤ G₁ := Nat.one_le_pow _ 2 (by norm_num)
  have hG2' : 1 ≤ G₂ := Nat.one_le_pow _ 2 (by norm_num)
  have hR' : 1 ≤ R := Nat.one_le_pow _ 2 (by norm_num)
  have hd2' : 1 ≤ d₂ := Nat.mul_pos (Nat.one_le_pow _ 2 (by norm_num)) (Nat.one_le_pow _ 5 (by norm_num))
  have hG12_blk : G₁ ≤ G₂ := by
    have hlt : 2 ^ jG1 < 2 ^ (jG2 + 1) := by rw [pow_succ, mul_comm]; omega
    have hjle : jG1 ≤ jG2 := by
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt; omega
    exact Nat.pow_le_pow_right (by norm_num) hjle
  have hprod_blk : G₁ * G₂ * R < 2 * Q := by
    calc G₁ * G₂ * R ≤ g₁ * g₂ * r := Nat.mul_le_mul (Nat.mul_le_mul hg1_lo hg2_lo) hr_lo
      _ < 2 * Q := hq_hi
  by_cases hc1 : 8 * (Q : ℝ) * Q_max ≤ (d₂ : ℝ) * (G₁ : ℝ) ^ 2 * (Y : ℝ)
  · have h1 := card_simulBlock_case1_le ha₀ hk hQ1' hG1' hG2' hR' hd2' hG12_blk hprod_blk
      hQle hQX hF hC_div heps_div heps_le1 hdiv hc1 E' hE' hE'F
    have hnn2 : 0 ≤ 10 ^ 11 * (k : ℝ) ^ 2 * (E'.card : ℝ) * Q_max ^ 3 / (F * (Y : ℝ) ^ ((31 : ℝ) / 21)) := by
      positivity
    linarith only [h1, hnn2]
  · push Not at hc1
    have h2 := card_simulBlock_case2_le (G₂ := G₂) (R := R) ha₀ hk hQ1' hG1' hd2' hQle hQX hF hc1 E' hE' hE'F
    have hnn1 : 0 ≤ 10 ^ 17 * (k : ℝ) ^ 3 * C_div * Q_max ^ ((457603 : ℝ) / 474320 + eps_div) / F ^ 2 := by
      positivity
    linarith only [h2, hnn1]

/-- **Main Rank-2 Simultaneous Approximation Bound (`B₁`)**:
For `a₀ < 10`, `2 ≤ k`, `Q_max = 100 * 10^k / (N * K) ∈ [1, 10^k / 2000]`, and `E' ⊆ [0, 10^k)`
on which `F10 a₀ k (a / 10^k) ≥ F > 0`,
`#(simulApproxPairs (10^k) N K E')` is bounded by the Case 1 (`hybrid_sq` × `hybrid`) plus
Case 2 (`card_centers_near_point` × `sum_arc_single_q_cs`) terms. -/
theorem card_simulApproxPairs_le {a₀ k : ℕ} (ha₀ : a₀ < 10) (hk : 2 ≤ k)
    {N K F C_div eps_div : ℝ} (hN : 0 < N) (hK : 0 < K) (hF : 0 < F)
    (hC_div : 0 < C_div) (heps_div : 0 < eps_div) (heps_le1 : eps_div ≤ 1)
    (hdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ eps_div)
    (hQ1 : 1 ≤ 100 * ((10 ^ k : ℕ) : ℝ) / (N * K))
    (hQX : 2000 * (100 * ((10 ^ k : ℕ) : ℝ) / (N * K)) ≤ ((10 ^ k : ℕ) : ℝ))
    (E' : Finset ℕ) (hE' : E' ⊆ Finset.range (10 ^ k))
    (hE'F : ∀ a ∈ E', F ≤ F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ))) :
    let Q_max : ℝ := 100 * ((10 ^ k : ℕ) : ℝ) / (N * K)
    ((simulApproxPairs (10 ^ k) N K E').card : ℝ) ≤
      10 ^ 21 * (k : ℝ) ^ 9 *
        (C_div * Q_max ^ ((457603 : ℝ) / 474320 + eps_div) / F ^ 2 +
          (E'.card : ℝ) * Q_max ^ 3 / (F * ((10 ^ k : ℕ) : ℝ) ^ ((31 : ℝ) / 21))) := by
  classical
  intro Q_max
  set Y : ℕ := 10 ^ k
  have hY1 : 1 ≤ Y := Nat.one_le_pow k 10 (by norm_num)
  -- Dyadic index upper bound: every q ≤ Q_max < 10^k < 2^(4*k) has log₂ q < 4*k,
  -- and its 2- and 5-valuations are < 4*k.
  have h10k_lt_2 : Y < 2 ^ (4 * k) := by
    dsimp [Y]
    rw [show (2 : ℕ) ^ (4 * k) = ((2 : ℕ) ^ 4) ^ k from pow_mul (2 : ℕ) 4 k]
    exact Nat.pow_lt_pow_left (by norm_num : 10 < (2 : ℕ) ^ 4) (by omega)
  -- Ordered pairs (g₁ ≤ g₂) covered by the ≤ (4*k)^6 blocks with 2^jQ ≤ Q_max
  set JQset : Finset ℕ := (Finset.range (4 * k)).filter (fun (jQ : ℕ) => ((2 ^ jQ : ℕ) : ℝ) ≤ Q_max)
  set OrdPairs : Finset (ℕ × ℕ) :=
    JQset.biUnion (fun jQ =>
      (Finset.range (4 * k)).biUnion (fun jG1 =>
        (Finset.range (4 * k)).biUnion (fun jG2 =>
          (Finset.range (4 * k)).biUnion (fun jR =>
            (Finset.range (4 * k)).biUnion (fun u2 =>
              (Finset.range (4 * k)).biUnion (fun v2 =>
                simulBlock Y Q_max (2 ^ jQ) (2 ^ jG1) (2 ^ jG2) (2 ^ jR) (2 ^ u2 * 5 ^ v2) E'))))))
  -- Every p ∈ simulApproxPairs lies in OrdPairs or its swap Prod.swap p lies in OrdPairs
  have hmem_ord : ∀ p ∈ simulApproxPairs Y N K E', p ∈ OrdPairs ∨ Prod.swap p ∈ OrdPairs := by
    intro p hp
    have hprod_p : p ∈ E' ×ˢ E' := by
      unfold simulApproxPairs at hp; exact (Finset.mem_filter.mp hp).1
    rcases Finset.mem_product.mp hprod_p with ⟨ha1E, ha2E⟩
    obtain ⟨g₁, g₂, r, b₁, b₂, hg1, hg2, hr, hq_le, hb1_lt, hcop1, hb2_lt, hcop2, hd1, hd2⟩ :=
      simulApprox_reduced_witness hY1 hN hK hp
    have hpack : ∀ (a₁ a₂ gA gB r0 bA bB : ℕ),
        a₁ ∈ E' → a₂ ∈ E' → 1 ≤ gA → 1 ≤ gB → 1 ≤ r0 → gA ≤ gB →
        ((gA * gB * r0 : ℕ) : ℝ) ≤ Q_max →
        bA < gB * r0 → Nat.Coprime bA (gB * r0) →
        bB < gA * r0 → Nat.Coprime bB (gA * r0) →
        distInt ((a₁ : ℝ) / (Y : ℝ) - (bA : ℝ) / ((gB * r0 : ℕ) : ℝ)) ≤
          Q_max / (((gA * gB * r0 : ℕ) : ℝ) * (Y : ℝ)) →
        distInt ((a₂ : ℝ) / (Y : ℝ) - (bB : ℝ) / ((gA * r0 : ℕ) : ℝ)) ≤
          Q_max / (((gA * gB * r0 : ℕ) : ℝ) * (Y : ℝ)) →
        (a₁, a₂) ∈ OrdPairs := by
      intro a₁ a₂ gA gB r0 bA bB ha1 ha2 hgA hgB hr0 hgAB hq_le' hbA hcA hbB hcB hdA hdB
      set q0 := gA * gB * r0
      have hq0_pos : 1 ≤ q0 := Nat.mul_pos (Nat.mul_pos hgA hgB) hr0
      have hq0_lt_Y : q0 < Y := by
        have h1 : (q0 : ℝ) < (Y : ℝ) := by linarith
        exact_mod_cast h1
      have hq0_lt_2 : q0 < 2 ^ (4 * k) := lt_trans hq0_lt_Y h10k_lt_2
      have hgA_lt : gA < 2 ^ (4 * k) :=
        lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_right gA hgB) (Nat.le_mul_of_pos_right _ hr0)) hq0_lt_2
      have hgB_lt : gB < 2 ^ (4 * k) :=
        lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_left gB hgA) (Nat.le_mul_of_pos_right _ hr0)) hq0_lt_2
      have hr0_lt : r0 < 2 ^ (4 * k) :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left r0 (Nat.mul_pos hgA hgB)) hq0_lt_2
      have hq1_lt : gB * r0 < 2 ^ (4 * k) :=
        lt_of_le_of_lt (by
          have hle : gB * r0 ≤ gA * (gB * r0) := Nat.le_mul_of_pos_left _ hgA
          have heq : gA * (gB * r0) = q0 := by dsimp [q0]; ring
          omega) hq0_lt_2
      set jQ := Nat.log 2 q0
      set jG1 := Nat.log 2 gA
      set jG2 := Nat.log 2 gB
      set jR := Nat.log 2 r0
      set u2 := (gB * r0).factorization 2
      set v2 := (gB * r0).factorization 5
      have hjQ : jQ < 4 * k := Nat.log_lt_of_lt_pow (by omega) hq0_lt_2
      have hjG1 : jG1 < 4 * k := Nat.log_lt_of_lt_pow (by omega) hgA_lt
      have hjG2 : jG2 < 4 * k := Nat.log_lt_of_lt_pow (by omega) hgB_lt
      have hjR : jR < 4 * k := Nat.log_lt_of_lt_pow (by omega) hr0_lt
      have hu2 : u2 < 4 * k := by
        have h1 : 2 ^ u2 ≤ gB * r0 := Nat.le_of_dvd (Nat.mul_pos hgB hr0) (Nat.ordProj_dvd _ 2)
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt h1 hq1_lt)
      have hv2 : v2 < 4 * k := by
        have h1 : 5 ^ v2 ≤ gB * r0 := Nat.le_of_dvd (Nat.mul_pos hgB hr0) (Nat.ordProj_dvd _ 5)
        have h2 : 2 ^ v2 ≤ 5 ^ v2 := Nat.pow_le_pow_left (by norm_num) v2
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt (le_trans h2 h1) hq1_lt)
      have hjQ_mem : jQ ∈ JQset := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjQ, ?_⟩
        have h1 : ((2 ^ jQ : ℕ) : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : q0 ≠ 0)
        exact h1.trans hq_le'
      refine Finset.mem_biUnion.mpr ⟨jQ, hjQ_mem,
        Finset.mem_biUnion.mpr ⟨jG1, Finset.mem_range.mpr hjG1,
          Finset.mem_biUnion.mpr ⟨jG2, Finset.mem_range.mpr hjG2,
            Finset.mem_biUnion.mpr ⟨jR, Finset.mem_range.mpr hjR,
              Finset.mem_biUnion.mpr ⟨u2, Finset.mem_range.mpr hu2,
                Finset.mem_biUnion.mpr ⟨v2, Finset.mem_range.mpr hv2, ?_⟩⟩⟩⟩⟩⟩
      unfold simulBlock
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha1, ha2⟩, gA, gB, r0, bA, bB,
        Nat.pow_log_le_self 2 (by omega),
        by rw [mul_comm, ← pow_succ]; exact Nat.lt_pow_succ_log_self (by norm_num) gA,
        Nat.pow_log_le_self 2 (by omega),
        by rw [mul_comm, ← pow_succ]; exact Nat.lt_pow_succ_log_self (by norm_num) gB,
        Nat.pow_log_le_self 2 (by omega),
        by rw [mul_comm, ← pow_succ]; exact Nat.lt_pow_succ_log_self (by norm_num) r0,
        Nat.pow_log_le_self 2 (by omega),
        by rw [mul_comm 2 (2 ^ jQ), ← pow_succ]; exact Nat.lt_pow_succ_log_self (by norm_num) q0,
        hgAB, rfl, hbA, hcA, hbB, hcB, hdA, hdB⟩
    rcases le_total g₁ g₂ with hle | hge
    · left; exact hpack p.1 p.2 g₁ g₂ r b₁ b₂ ha1E ha2E hg1 hg2 hr hle hq_le hb1_lt hcop1 hb2_lt hcop2 hd1 hd2
    · right
      have hcomm : g₂ * g₁ * r = g₁ * g₂ * r := by ring
      exact hpack p.2 p.1 g₂ g₁ r b₂ b₁ ha2E ha1E hg2 hg1 hr hge (by rw [hcomm]; exact hq_le)
        hb2_lt hcop2 hb1_lt hcop1 (by rw [hcomm]; exact hd2) (by rw [hcomm]; exact hd1)
  have hsym_card : (simulApproxPairs Y N K E').card ≤ 2 * OrdPairs.card := by
    have hsub : simulApproxPairs Y N K E' ⊆ OrdPairs ∪ OrdPairs.image Prod.swap := by
      intro p hp
      rcases hmem_ord p hp with h1 | h2
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Prod.swap p, h2, Prod.swap_swap p⟩)
    calc (simulApproxPairs Y N K E').card
        ≤ (OrdPairs ∪ OrdPairs.image Prod.swap).card := Finset.card_le_card hsub
      _ ≤ OrdPairs.card + (OrdPairs.image Prod.swap).card := Finset.card_union_le _ _
      _ ≤ OrdPairs.card + OrdPairs.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * OrdPairs.card := by omega
  -- Bound each individual block (empty blocks give 0; nonempty blocks satisfy all hypotheses of Case 1 or Case 2!)
  set B_blk : ℝ :=
    10 ^ 17 * (k : ℝ) ^ 3 * C_div * Q_max ^ ((457603 : ℝ) / 474320 + eps_div) / F ^ 2 +
    10 ^ 11 * (k : ℝ) ^ 2 * (E'.card : ℝ) * Q_max ^ 3 / (F * (Y : ℝ) ^ ((31 : ℝ) / 21))
  have hblk_bd : ∀ jQ ∈ JQset, ∀ jG1 jG2 jR u2 v2 : ℕ,
      ((simulBlock Y Q_max (2 ^ jQ) (2 ^ jG1) (2 ^ jG2) (2 ^ jR) (2 ^ u2 * 5 ^ v2) E').card : ℝ) ≤
        B_blk := by
    intro jQ hjQ jG1 jG2 jR u2 v2
    exact card_simulBlock_dyadic_le ha₀ hk (Finset.mem_filter.mp hjQ).2 hQX hF hC_div
      heps_div heps_le1 hdiv E' hE' hE'F
  -- Union bound over the ≤ (4*k)^6 blocks
  have hord_nat : OrdPairs.card ≤
      ∑ jQ ∈ JQset, ∑ jG1 ∈ Finset.range (4 * k), ∑ jG2 ∈ Finset.range (4 * k),
        ∑ jR ∈ Finset.range (4 * k), ∑ u2 ∈ Finset.range (4 * k), ∑ v2 ∈ Finset.range (4 * k),
          (simulBlock Y Q_max (2 ^ jQ) (2 ^ jG1) (2 ^ jG2) (2 ^ jR) (2 ^ u2 * 5 ^ v2) E').card := by
    dsimp [OrdPairs]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun jQ _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun jG1 _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun jG2 _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun jR _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u2 _ => Finset.card_biUnion_le)
  have hord_R : (OrdPairs.card : ℝ) ≤ ((4 * k : ℕ) : ℝ) ^ 6 * B_blk := by
    have hcast : (OrdPairs.card : ℝ) ≤
        ∑ jQ ∈ JQset, ∑ jG1 ∈ Finset.range (4 * k), ∑ jG2 ∈ Finset.range (4 * k),
          ∑ jR ∈ Finset.range (4 * k), ∑ u2 ∈ Finset.range (4 * k), ∑ v2 ∈ Finset.range (4 * k),
            ((simulBlock Y Q_max (2 ^ jQ) (2 ^ jG1) (2 ^ jG2) (2 ^ jR) (2 ^ u2 * 5 ^ v2) E').card : ℝ) := by
      exact_mod_cast hord_nat
    have hJQ_card : (JQset.card : ℝ) ≤ ((4 * k : ℕ) : ℝ) := by
      have : JQset.card ≤ (Finset.range (4 * k)).card := Finset.card_filter_le _ _
      rw [Finset.card_range] at this; exact_mod_cast this
    calc (OrdPairs.card : ℝ)
        ≤ ∑ _jQ ∈ JQset, ∑ _jG1 ∈ Finset.range (4 * k), ∑ _jG2 ∈ Finset.range (4 * k),
            ∑ _jR ∈ Finset.range (4 * k), ∑ _u2 ∈ Finset.range (4 * k), ∑ _v2 ∈ Finset.range (4 * k),
              B_blk :=
          hcast.trans (Finset.sum_le_sum fun jQ hjQ =>
            Finset.sum_le_sum fun jG1 _ => Finset.sum_le_sum fun jG2 _ =>
            Finset.sum_le_sum fun jR _ => Finset.sum_le_sum fun u2 _ =>
            Finset.sum_le_sum fun v2 _ => hblk_bd jQ hjQ jG1 jG2 jR u2 v2)
      _ = (JQset.card : ℝ) * ((4 * k : ℕ) : ℝ) ^ 5 * B_blk := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ((4 * k : ℕ) : ℝ) * ((4 * k : ℕ) : ℝ) ^ 5 * B_blk := by
          have hBnn : 0 ≤ B_blk := by dsimp [B_blk]; positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJQ_card (by positivity)) hBnn
      _ = ((4 * k : ℕ) : ℝ) ^ 6 * B_blk := by ring
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hB_le : B_blk ≤ 10 ^ 17 * (k : ℝ) ^ 3 *
      (C_div * Q_max ^ ((457603 : ℝ) / 474320 + eps_div) / F ^ 2 +
        (E'.card : ℝ) * Q_max ^ 3 / (F * (Y : ℝ) ^ ((31 : ℝ) / 21))) := by
    dsimp [B_blk]
    have h1 : 10 ^ 11 * (k : ℝ) ^ 2 ≤ 10 ^ 17 * (k : ℝ) ^ 3 := by nlinarith
    have h2 : 0 ≤ (E'.card : ℝ) * Q_max ^ 3 / (F * (Y : ℝ) ^ ((31 : ℝ) / 21)) := by positivity
    have h3 : 10 ^ 11 * (k : ℝ) ^ 2 * (E'.card : ℝ) * Q_max ^ 3 / (F * (Y : ℝ) ^ ((31 : ℝ) / 21)) =
        (10 ^ 11 * (k : ℝ) ^ 2) * ((E'.card : ℝ) * Q_max ^ 3 / (F * (Y : ℝ) ^ ((31 : ℝ) / 21))) := by ring
    have h4 : 10 ^ 17 * (k : ℝ) ^ 3 * C_div * Q_max ^ ((457603 : ℝ) / 474320 + eps_div) / F ^ 2 =
        (10 ^ 17 * (k : ℝ) ^ 3) * (C_div * Q_max ^ ((457603 : ℝ) / 474320 + eps_div) / F ^ 2) := by ring
    rw [h3, h4, mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h1 h2)
  calc ((simulApproxPairs Y N K E').card : ℝ)
      ≤ 2 * (OrdPairs.card : ℝ) := by exact_mod_cast hsym_card
    _ ≤ 2 * (((4 * k : ℕ) : ℝ) ^ 6 * B_blk) := mul_le_mul_of_nonneg_left hord_R (by norm_num)
    _ ≤ 2 * (((4 * k : ℕ) : ℝ) ^ 6 * (10 ^ 17 * (k : ℝ) ^ 3 *
          (C_div * Q_max ^ ((457603 : ℝ) / 474320 + eps_div) / F ^ 2 +
            (E'.card : ℝ) * Q_max ^ 3 / (F * (Y : ℝ) ^ ((31 : ℝ) / 21))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB_le (by positivity)) (by norm_num)
    _ = 8192 * 10 ^ 17 * (k : ℝ) ^ 9 *
          (C_div * Q_max ^ ((457603 : ℝ) / 474320 + eps_div) / F ^ 2 +
            (E'.card : ℝ) * Q_max ^ 3 / (F * (Y : ℝ) ^ ((31 : ℝ) / 21))) := by
        push_cast; ring
    _ ≤ 10 ^ 21 * (k : ℝ) ^ 9 *
          (C_div * Q_max ^ ((457603 : ℝ) / 474320 + eps_div) / F ^ 2 +
            (E'.card : ℝ) * Q_max ^ 3 / (F * (Y : ℝ) ^ ((31 : ℝ) / 21))) := by
        have hnn : 0 ≤ (k : ℝ) ^ 9 *
            (C_div * Q_max ^ ((457603 : ℝ) / 474320 + eps_div) / F ^ 2 +
              (E'.card : ℝ) * Q_max ^ 3 / (F * (Y : ℝ) ^ ((31 : ℝ) / 21))) := by positivity
        nlinarith only [hnn]

end BlockBounds

end Maynard2019PrimesMissingDecimalDigit

