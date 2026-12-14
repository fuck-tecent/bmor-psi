import Mathlib
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.IncompleteKloosterman

open Finset BigOperators

namespace WeakChen17693

private lemma zmod_isUnit_iff_coprime_natAbs (y : ℤ) (n : ℕ) :
    IsUnit (y : ZMod n) ↔ Nat.Coprime y.natAbs n := by
  rcases Int.eq_nat_or_neg y with ⟨m, rfl | rfl⟩
  · simpa only [Int.natAbs_natCast, Int.cast_natCast] using ZMod.isUnit_iff_coprime m n
  · have hneg : IsUnit (-(m : ZMod n)) ↔ IsUnit (m : ZMod n) := by
      simp only [isUnit_iff_exists_inv]
      exact ⟨fun ⟨b, hb⟩ => ⟨-b, by rw [← neg_mul_neg, neg_neg]; exact hb⟩,
             fun ⟨b, hb⟩ => ⟨-b, by rw [neg_mul_neg]; exact hb⟩⟩
    rw [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, hneg]
    exact ZMod.isUnit_iff_coprime m n

theorem dispersion_bezout_quotient_identity
    {m0 r1 r2 N u1 u2 d1g d2p d3p k0 : ℤ}
    (hd1g : d1g ≠ 0)
    (hm1 : m0 * r1 = N + u1 * (d1g * d2p))
    (hm2 : m0 * r2 = N + u2 * (d1g * d3p))
    (hr : r2 - r1 = k0 * d1g) :
    u1 * (d2p * r2) + N * k0 = u2 * (d3p * r1) := by
  apply mul_left_cancel₀ hd1g
  have h1 : r2 * (m0 * r1) = r1 * (m0 * r2) := by ring
  rw [hm1, hm2] at h1
  have h2 : d1g * (u1 * (d2p * r2) - u2 * (d3p * r1)) = -N * (r2 - r1) := by
    linarith
  have h3 : -N * (r2 - r1) = d1g * (-N * k0) := by
    rw [hr]
    ring
  linarith

theorem dispersion_bezout_mod_congr
    {m0 r1 r2 N u1 u2 d1g d2p d3p k0 : ℤ}
    (hd1g : d1g ≠ 0)
    (hm1 : m0 * r1 = N + u1 * (d1g * d2p))
    (hm2 : m0 * r2 = N + u2 * (d1g * d3p))
    (hr : r2 - r1 = k0 * d1g) :
    (d3p * r1) ∣ (u1 * (d2p * r2) + N * k0) := by
  refine ⟨u2, ?_⟩
  have h := dispersion_bezout_quotient_identity hd1g hm1 hm2 hr
  linarith

/-- Single-modulus divisibility identity collapsing `m0 / (d1g * d2p * d3p)` into
a smooth term `N / (L * r1)` minus a single Kloosterman inverse modulo `d3p * r1`. -/
theorem crt_single_kloosterman_dvd
    {m0 r1 r2 N d1g d2p d3p k0 invV : ℤ}
    (hm1 : (d1g * d2p) ∣ (m0 * r1 - N))
    (hm2 : (d1g * d3p) ∣ (m0 * r2 - N))
    (hr : r2 - r1 = k0 * d1g)
    (hcop_L_Q : IsCoprime (d1g * d2p) (d3p * r1))
    (hinv : (d3p * r1) ∣ ((d2p * r2) * invV - 1)) :
    ((d1g * d2p) * (d3p * r1)) ∣
      ((m0 * r1 - N) + N * k0 * (d1g * d2p) * invV) := by
  apply hcop_L_Q.mul_dvd
  · obtain ⟨u, hu⟩ := hm1
    refine ⟨u + N * k0 * invV, ?_⟩
    rw [hu]
    ring
  · have hd3_m2 : d3p ∣ (m0 * r2 - N) := dvd_trans ⟨d1g, mul_comm d1g d3p⟩ hm2
    obtain ⟨v, hv⟩ := hd3_m2
    obtain ⟨w, hw⟩ := hinv
    have hr1_eq : r1 = r2 - k0 * d1g := by linarith
    refine ⟨v * d2p * invV - (m0 * r1 - N) * w, ?_⟩
    have hpoly :
        (m0 * r1 - N) + N * k0 * (d1g * d2p) * invV =
          ((m0 * r1 - N) * (d2p * r2) + N * k0 * (d1g * d2p)) * invV -
            (m0 * r1 - N) * ((d2p * r2) * invV - 1) := by
      ring
    have hcore :
        (m0 * r1 - N) * (d2p * r2) + N * k0 * (d1g * d2p) =
          d2p * r1 * (m0 * r2 - N) := by
      have hsub : N * r2 - N * k0 * d1g = N * r1 := by rw [hr1_eq]; ring
      linear_combination -d2p * hsub
    rw [hpoly, hcore, hv, hw]
    ring

/-- Additive character factorization for the off-diagonal CRT residue `m0` modulo
`L = d1g * d2p * d3p` when `r2 - r1 = k0 * d1g`. -/
theorem crt_single_kloosterman_eC
    {m0 r1 r2 N d1g d2p d3p : ℕ} {h k0 : ℤ}
    (hd1g : 1 ≤ d1g) (hd2p : 1 ≤ d2p) (hd3p : 1 ≤ d3p) (hr1 : 1 ≤ r1)
    (hm1 : ((d1g * d2p : ℕ) : ℤ) ∣ ((m0 : ℤ) * (r1 : ℤ) - (N : ℤ)))
    (hm2 : ((d1g * d3p : ℕ) : ℤ) ∣ ((m0 : ℤ) * (r2 : ℤ) - (N : ℤ)))
    (hr : (r2 : ℤ) - (r1 : ℤ) = k0 * (d1g : ℤ))
    (hcop_A1_Q : Nat.Coprime (d1g * d2p) (d3p * r1))
    (hcop_B_Q : Nat.Coprime (d2p * r2) (d3p * r1)) :
    let Q := d3p * r1
    let L := d1g * d2p * d3p
    let _ : NeZero Q := ⟨by positivity⟩
    SwitchSqrt.eC (((h : ℝ) * (m0 : ℝ)) / (L : ℝ)) =
      SwitchSqrt.eC (((h : ℝ) * (N : ℝ)) / ((L : ℝ) * (r1 : ℝ))) *
        SwitchSqrt.eC ((- (h : ℝ) * (N : ℝ) * (k0 : ℝ) *
          ((((d2p * r2 : ℕ) : ZMod Q)⁻¹).val : ℝ)) / (Q : ℝ)) := by
  intro Q L _
  set invV : ℕ := (((d2p * r2 : ℕ) : ZMod Q)⁻¹).val
  have hunit : IsUnit ((d2p * r2 : ℕ) : ZMod Q) :=
    (ZMod.isUnit_iff_coprime (d2p * r2) Q).mpr hcop_B_Q
  have hinv_zmod : (((d2p * r2) * invV : ℕ) : ZMod Q) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ hunit
  have hinv_dvd : (Q : ℤ) ∣ (((d2p * r2 : ℕ) : ℤ) * (invV : ℤ) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h1 : (d2p : ZMod Q) * (r2 : ZMod Q) * (invV : ZMod Q) = 1 := by
      simpa [Nat.cast_mul, mul_assoc] using hinv_zmod
    rw [h1, sub_self]
  have hdvd := crt_single_kloosterman_dvd (m0 := (m0 : ℤ)) (r1 := (r1 : ℤ))
    (r2 := (r2 : ℤ)) (N := (N : ℤ)) (d1g := (d1g : ℤ)) (d2p := (d2p : ℤ))
    (d3p := (d3p : ℤ)) (k0 := k0) (invV := (invV : ℤ))
    (by simpa using hm1) (by simpa using hm2) hr
    (Nat.isCoprime_iff_coprime.mpr hcop_A1_Q)
    (by simpa [Q] using hinv_dvd)
  obtain ⟨z, hz⟩ := hdvd
  rw [← SwitchSqrt.eC_add]
  apply SwitchSqrt.eC_eq_of_int_sub (k := h * z)
  have hzR : ((m0 : ℝ) * (r1 : ℝ) - (N : ℝ)) +
      (N : ℝ) * (k0 : ℝ) * ((d1g : ℝ) * (d2p : ℝ)) * (invV : ℝ) =
      ((d1g : ℝ) * (d2p : ℝ)) * ((d3p : ℝ) * (r1 : ℝ)) * (z : ℝ) := by
    exact_mod_cast hz
  have hLQ_eq : (Q : ℝ) = (d3p : ℝ) * (r1 : ℝ) := by dsimp [Q]; push_cast; rfl
  have hLL_eq : (L : ℝ) = (d1g : ℝ) * (d2p : ℝ) * (d3p : ℝ) := by dsimp [L]; push_cast; rfl
  rw [hLQ_eq, hLL_eq]
  have hd1R : (d1g : ℝ) ≠ 0 := by exact_mod_cast (show d1g ≠ 0 by omega)
  have hd2R : (d2p : ℝ) ≠ 0 := by exact_mod_cast (show d2p ≠ 0 by omega)
  have hd3R : (d3p : ℝ) ≠ 0 := by exact_mod_cast (show d3p ≠ 0 by omega)
  have hr1R : (r1 : ℝ) ≠ 0 := by exact_mod_cast (show r1 ≠ 0 by omega)
  push_cast
  field_simp [hd1R, hd2R, hd3R, hr1R]
  linear_combination (h : ℝ) * hzR

private lemma crt_inv_phase_split
    {g q' : ℕ} (hg : 1 ≤ g) (hq' : 1 ≤ q') (hcop : Nat.Coprime g q')
    (A x : ℤ) (hunit : IsUnit (x : ZMod (g * q'))) :
    let _ : NeZero g := ⟨by omega⟩
    let _ : NeZero q' := ⟨by omega⟩
    let _ : NeZero (g * q') := ⟨by positivity⟩
    SwitchSqrt.eC (((A : ℝ) * ((((x : ZMod (g * q'))⁻¹).val : ℕ) : ℝ)) / ((g * q' : ℕ) : ℝ)) =
      SwitchSqrt.eC (((((A * ((((q' : ZMod g)⁻¹).val : ℕ) : ℤ) : ℤ) : ℝ) *
          ((((x : ZMod g)⁻¹).val : ℕ) : ℝ)) / (g : ℝ))) *
        SwitchSqrt.eC (((((A * ((((g : ZMod q')⁻¹).val : ℕ) : ℤ) : ℤ) : ℝ) *
          ((((x : ZMod q')⁻¹).val : ℕ) : ℝ)) / (q' : ℝ))) := by
  let _ : NeZero g := ⟨by omega⟩
  let _ : NeZero q' := ⟨by omega⟩
  let _ : NeZero (g * q') := ⟨by positivity⟩
  set u : ℕ := ((x : ZMod (g * q'))⁻¹).val
  set ug : ℕ := ((x : ZMod g)⁻¹).val
  set uq : ℕ := ((x : ZMod q')⁻¹).val
  set ig : ℕ := ((q' : ZMod g)⁻¹).val
  set iq : ℕ := ((g : ZMod q')⁻¹).val
  have hxu : (x : ZMod (g * q')) * (u : ZMod (g * q')) = 1 := by
    rw [ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ hunit
  have hcop_x : Nat.Coprime x.natAbs (g * q') :=
    (zmod_isUnit_iff_coprime_natAbs x (g * q')).mp hunit
  have hx_g : IsUnit (x : ZMod g) :=
    (zmod_isUnit_iff_coprime_natAbs x g).mpr (Nat.coprime_mul_iff_right.mp hcop_x).1
  have hx_q : IsUnit (x : ZMod q') :=
    (zmod_isUnit_iff_coprime_natAbs x q').mpr (Nat.coprime_mul_iff_right.mp hcop_x).2
  have hdiv_g : (g : ℤ) ∣ ((u : ℤ) - ((q' : ℤ) * (ig : ℤ) * (ug : ℤ) + (g : ℤ) * (iq : ℤ) * (uq : ℤ))) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hig : (q' : ZMod g) * (ig : ZMod g) = 1 := by
      rw [ZMod.natCast_zmod_val]
      exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime q' g).mpr hcop.symm)
    have hug : (x : ZMod g) * (ug : ZMod g) = 1 := by
      rw [ZMod.natCast_zmod_val]; exact ZMod.mul_inv_of_unit _ hx_g
    have hu_g : (x : ZMod g) * (u : ZMod g) = 1 := by
      simpa using congrArg (ZMod.castHom (dvd_mul_right g q') (ZMod g)) hxu
    have heq_u : (u : ZMod g) = (ug : ZMod g) :=
      hx_g.mul_left_cancel (hu_g.trans hug.symm)
    rw [ZMod.natCast_self, zero_mul, zero_mul, add_zero, hig, one_mul, heq_u, sub_self]
  have hdiv_q : (q' : ℤ) ∣ ((u : ℤ) - ((q' : ℤ) * (ig : ℤ) * (ug : ℤ) + (g : ℤ) * (iq : ℤ) * (uq : ℤ))) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hiq : (g : ZMod q') * (iq : ZMod q') = 1 := by
      rw [ZMod.natCast_zmod_val]
      exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime g q').mpr hcop)
    have huq : (x : ZMod q') * (uq : ZMod q') = 1 := by
      rw [ZMod.natCast_zmod_val]; exact ZMod.mul_inv_of_unit _ hx_q
    have hu_q : (x : ZMod q') * (u : ZMod q') = 1 := by
      simpa using congrArg (ZMod.castHom (dvd_mul_left q' g) (ZMod q')) hxu
    have heq_u : (u : ZMod q') = (uq : ZMod q') :=
      hx_q.mul_left_cancel (hu_q.trans huq.symm)
    rw [ZMod.natCast_self, zero_mul, zero_mul, zero_add, hiq, one_mul, heq_u, sub_self]
  obtain ⟨z, hz⟩ := (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd hdiv_g hdiv_q
  rw [← SwitchSqrt.eC_add]
  apply SwitchSqrt.eC_eq_of_int_sub (k := A * z)
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  have hqR : (q' : ℝ) ≠ 0 := by exact_mod_cast (show q' ≠ 0 by omega)
  have hzR : (u : ℝ) - ((q' : ℝ) * (ig : ℝ) * (ug : ℝ) + (g : ℝ) * (iq : ℝ) * (uq : ℝ)) =
      (g : ℝ) * (q' : ℝ) * (z : ℝ) := by exact_mod_cast hz
  push_cast
  field_simp [hgR, hqR]
  linear_combination (A : ℝ) * hzR

theorem incomplete_kloosterman_ap_squarefree_le
    (q L k : ℕ) [hq_nz : NeZero q] (hq_sq : Squarefree q) (b A : ℤ) (α : ℝ)
    (hL_le : L ≤ q / Nat.gcd k q) :
    ‖∑ t ∈ (Finset.range L).filter (fun t : ℕ => IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)),
        SwitchSqrt.eC (α * (t : ℝ)) *
          SwitchSqrt.eC (((A : ℝ) * (((((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ))‖ ≤
      ((Nat.divisors q).card : ℝ) *
        Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) *
        (2 * Real.log (q : ℝ) + 6) := by
  have hdecomp : ∃ g q' : ℕ,
      1 ≤ g ∧ 1 ≤ q' ∧ g ∣ k ∧ Nat.Coprime g q' ∧ Nat.Coprime k q' ∧
        q / Nat.gcd k q = q' ∧ g * q' = q := by
    let g0 := Nat.gcd k q
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hg_dvd_q : g0 ∣ q := Nat.gcd_dvd_right k q
    have hg_dvd_k : g0 ∣ k := Nat.gcd_dvd_left k q
    have hg_pos : 1 ≤ g0 := Nat.pos_of_dvd_of_pos hg_dvd_q hq_pos
    let q0 := q / g0
    have hq_eq : g0 * q0 = q := Nat.mul_div_cancel' hg_dvd_q
    have hq0_pos : 1 ≤ q0 := by
      have : 0 < q0 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq_eq; omega
      omega
    have hcop_gq0 : Nat.Coprime g0 q0 :=
      Nat.coprime_of_squarefree_mul (hq_eq.symm ▸ hq_sq)
    have hcop_kq0 : Nat.Coprime k q0 := by
      refine Nat.coprime_of_dvd fun p hp hpk hpq0 => ?_
      have hpq : p ∣ q := hq_eq ▸ dvd_mul_of_dvd_right hpq0 g0
      have hpg : p ∣ g0 := Nat.dvd_gcd hpk hpq
      exact hp.not_dvd_one (hcop_gq0.gcd_eq_one ▸ Nat.dvd_gcd hpg hpq0)
    exact ⟨g0, q0, hg_pos, hq0_pos, hg_dvd_k, hcop_gq0, hcop_kq0, rfl, hq_eq⟩
  rcases hdecomp with ⟨g, q', hg_pos, hq'_pos, hg_dvd_k, hcop_gq', hcop_kq', hdiv_eq, hq_eq⟩
  rw [hdiv_eq] at hL_le
  subst hq_eq
  have hq_pos : 1 ≤ g * q' := Nat.mul_pos hg_pos hq'_pos
  let _ : NeZero g := ⟨by omega⟩
  let _ : NeZero q' := ⟨by omega⟩
  have hunit_g_iff : ∀ t : ℕ,
      IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod g) ↔ IsUnit (b : ZMod g) := by
    intro t
    have hkt_g : (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod g) = (b : ZMod g) := by
      obtain ⟨m, hm⟩ := hg_dvd_k
      have hkZ : (k : ZMod g) = 0 := by rw [hm, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      push_cast
      rw [hkZ, zero_mul, zero_add]
    rw [hkt_g]
  by_cases hbu : IsUnit (b : ZMod g)
  · have hfilt_eq :
        (Finset.range L).filter (fun t : ℕ => IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod (g * q'))) =
        (Finset.range L).filter (fun t : ℕ => IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q')) := by
      ext t
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      rw [zmod_isUnit_iff_coprime_natAbs, zmod_isUnit_iff_coprime_natAbs, Nat.coprime_mul_iff_right]
      have hg_t : Nat.Coprime ((k : ℤ) * (t : ℤ) + b).natAbs g :=
        (zmod_isUnit_iff_coprime_natAbs _ g).mp ((hunit_g_iff t).mpr hbu)
      exact ⟨fun h => h.2, fun h => ⟨hg_t, h⟩⟩
    set ig : ℕ := ((q' : ZMod g)⁻¹).val
    set iq : ℕ := ((g : ZMod q')⁻¹).val
    set Ag : ℤ := A * (ig : ℤ)
    set Aq : ℤ := A * (iq : ℤ)
    set c_const : ℂ := SwitchSqrt.eC (((Ag : ℝ) * ((((b : ZMod g)⁻¹).val : ℕ) : ℝ)) / (g : ℝ))
    have hc_norm : ‖c_const‖ = 1 := SwitchSqrt.norm_eC _
    have hsum_eq :
        (∑ t ∈ (Finset.range L).filter (fun t : ℕ => IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod (g * q'))),
          SwitchSqrt.eC (α * (t : ℝ)) *
            SwitchSqrt.eC (((A : ℝ) * (((((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod (g * q'))⁻¹).val : ℝ)) / ((g * q' : ℕ) : ℝ))) =
        c_const *
          ∑ t ∈ (Finset.range L).filter (fun t : ℕ => IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q')),
            SwitchSqrt.eC (α * (t : ℝ)) *
              SwitchSqrt.eC (((Aq : ℝ) * (((((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q')⁻¹).val : ℝ)) / (q' : ℝ)) := by
      conv_lhs => rw [hfilt_eq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht_q : t ∈ (Finset.range L).filter
          (fun t : ℕ => IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod (g * q'))) := hfilt_eq.symm ▸ ht
      have hu_prod : IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod (g * q')) := (Finset.mem_filter.mp ht_q).2
      have hsplit := crt_inv_phase_split hg_pos hq'_pos hcop_gq' A ((k : ℤ) * (t : ℤ) + b) hu_prod
      have hkt_g : (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod g) = (b : ZMod g) := by
        obtain ⟨m, hm⟩ := hg_dvd_k
        have hkZ : (k : ZMod g) = 0 := by rw [hm, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        push_cast
        rw [hkZ, zero_mul, zero_add]
      rw [hsplit, hkt_g]
      dsimp only [c_const, Ag, Aq, ig, iq]
      ring
    rw [hsum_eq, norm_mul, hc_norm, one_mul]
    have hkl := SwitchSqrt.incomplete_kloosterman_ap_bound q' L k b Aq α hcop_kq'
    have hcop_iq : Nat.Coprime iq q' := by
      have hiq : (g : ZMod q') * (iq : ZMod q') = 1 := by
        rw [ZMod.natCast_zmod_val]
        exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime g q').mpr hcop_gq')
      refine (ZMod.isUnit_iff_coprime iq q').mp ?_
      rw [isUnit_iff_exists_inv]
      exact ⟨(g : ZMod q'), by rw [mul_comm]; exact hiq⟩
    have hgcd_le : Nat.gcd Aq.natAbs q' ≤ Nat.gcd A.natAbs q' := by
      refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq'_pos)
        (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
      have hd_q' : Nat.gcd Aq.natAbs q' ∣ q' := Nat.gcd_dvd_right _ _
      have hd_Aq : Nat.gcd Aq.natAbs q' ∣ A.natAbs * iq := by
        have h1 : Aq.natAbs = A.natAbs * iq := by
          dsimp [Aq]
          rw [Int.natAbs_mul, Int.natAbs_natCast]
        rw [← h1]
        exact Nat.gcd_dvd_left _ _
      exact (hcop_iq.symm.coprime_dvd_left hd_q').dvd_of_dvd_mul_right hd_Aq
    have hgcd_q : Nat.gcd A.natAbs q' ≤ Nat.gcd A.natAbs (g * q') :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq_pos)
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left q' g)))
    have hdiv_le : (Nat.divisors q').card ≤ (Nat.divisors (g * q')).card :=
      Finset.card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne (g * q')) (dvd_mul_left q' g))
    have hq'_le_q : (q' : ℝ) ≤ ((g * q' : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hq_pos (dvd_mul_left q' g)
    have hLq'_le1 : (L : ℝ) / (q' : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hq'_pos)]
      exact_mod_cast hL_le
    set dAq : ℕ := Nat.gcd Aq.natAbs q'
    have hdAq_le_q' : (dAq : ℝ) ≤ (q' : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hq'_pos (Nat.gcd_dvd_right _ _)
    have hdAq_le_sqrt : (dAq : ℝ) ≤ Real.sqrt ((dAq : ℝ) * (q' : ℝ)) := by
      have h1 : (dAq : ℝ) ^ 2 ≤ (dAq : ℝ) * (q' : ℝ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hdAq_le_q' (Nat.cast_nonneg _)
      calc (dAq : ℝ) = Real.sqrt ((dAq : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt ((dAq : ℝ) * (q' : ℝ)) := Real.sqrt_le_sqrt h1
    have hsqrt_mono : Real.sqrt ((dAq : ℝ) * (q' : ℝ)) ≤
        Real.sqrt ((Nat.gcd A.natAbs (g * q') : ℝ) * ((g * q' : ℕ) : ℝ)) := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul (by exact_mod_cast (hgcd_le.trans hgcd_q)) hq'_le_q
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hlog_mono : Real.log (q' : ℝ) ≤ Real.log ((g * q' : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hq'_pos) hq'_le_q
    have htau_R : ((Nat.divisors q').card : ℝ) ≤ ((Nat.divisors (g * q')).card : ℝ) := by
      exact_mod_cast hdiv_le
    have hfirst : ((L : ℝ) / (q' : ℝ)) * ((Nat.divisors q').card : ℝ) * (dAq : ℝ) ≤
        ((Nat.divisors (g * q')).card : ℝ) *
          Real.sqrt ((Nat.gcd A.natAbs (g * q') : ℝ) * ((g * q' : ℕ) : ℝ)) := by
      calc ((L : ℝ) / (q' : ℝ)) * ((Nat.divisors q').card : ℝ) * (dAq : ℝ)
          ≤ 1 * ((Nat.divisors (g * q')).card : ℝ) * (dAq : ℝ) := by
            apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul hLq'_le1 htau_R (Nat.cast_nonneg _) zero_le_one
            · exact Nat.cast_nonneg _
        _ = ((Nat.divisors (g * q')).card : ℝ) * (dAq : ℝ) := by ring
        _ ≤ ((Nat.divisors (g * q')).card : ℝ) *
              Real.sqrt ((Nat.gcd A.natAbs (g * q') : ℝ) * ((g * q' : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (hdAq_le_sqrt.trans hsqrt_mono) (Nat.cast_nonneg _)
    have hsecond : ((Nat.divisors q').card : ℝ) * Real.sqrt ((dAq : ℝ) * (q' : ℝ)) *
          ((L : ℝ) / (q' : ℝ) + 2 * (Real.log (q' : ℝ) + 2)) ≤
        ((Nat.divisors (g * q')).card : ℝ) *
          Real.sqrt ((Nat.gcd A.natAbs (g * q') : ℝ) * ((g * q' : ℕ) : ℝ)) *
          (2 * Real.log ((g * q' : ℕ) : ℝ) + 5) := by
      apply mul_le_mul
      · exact mul_le_mul htau_R hsqrt_mono (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      · linarith only [hLq'_le1, hlog_mono]
      · have : 0 ≤ Real.log (q' : ℝ) := Real.log_nonneg (by exact_mod_cast hq'_pos)
        positivity
      · exact mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    calc ‖∑ t ∈ (Finset.range L).filter (fun t : ℕ => IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q')),
            SwitchSqrt.eC (α * (t : ℝ)) *
              SwitchSqrt.eC (((Aq : ℝ) * (((((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q')⁻¹).val : ℝ)) / (q' : ℝ))‖
        ≤ ((L : ℝ) / (q' : ℝ)) * ((Nat.divisors q').card : ℝ) * (dAq : ℝ) +
            ((Nat.divisors q').card : ℝ) * Real.sqrt ((dAq : ℝ) * (q' : ℝ)) *
              ((L : ℝ) / (q' : ℝ) + 2 * (Real.log (q' : ℝ) + 2)) := hkl
      _ ≤ ((Nat.divisors (g * q')).card : ℝ) *
            Real.sqrt ((Nat.gcd A.natAbs (g * q') : ℝ) * ((g * q' : ℕ) : ℝ)) +
            ((Nat.divisors (g * q')).card : ℝ) *
              Real.sqrt ((Nat.gcd A.natAbs (g * q') : ℝ) * ((g * q' : ℕ) : ℝ)) *
              (2 * Real.log ((g * q' : ℕ) : ℝ) + 5) := add_le_add hfirst hsecond
      _ = ((Nat.divisors (g * q')).card : ℝ) *
            Real.sqrt ((Nat.gcd A.natAbs (g * q') : ℝ) * ((g * q' : ℕ) : ℝ)) *
            (2 * Real.log ((g * q' : ℕ) : ℝ) + 6) := by ring
  · have hemp : (Finset.range L).filter
        (fun t : ℕ => IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod (g * q'))) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hu
      have hcop_t := (zmod_isUnit_iff_coprime_natAbs _ (g * q')).mp hu
      rw [Nat.coprime_mul_iff_right] at hcop_t
      have hug : IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod g) :=
        (zmod_isUnit_iff_coprime_natAbs _ g).mpr hcop_t.1
      exact hbu ((hunit_g_iff t).mp hug)
    rw [hemp, Finset.sum_empty, norm_zero]
    have : 0 ≤ Real.log ((g * q' : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hq_pos)
    positivity

end WeakChen17693
