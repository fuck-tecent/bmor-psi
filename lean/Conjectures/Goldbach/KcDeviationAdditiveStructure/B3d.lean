import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.FiniteSingularProductLower
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.KcDeviationAdditiveStructure.P0
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B1
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B2
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B4
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B3a
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B3b
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B3c

namespace KCDevAdd

open Complex Real Finset MeasureTheory Set Filter ArithmeticFunction DirichletCharacter
open scoped BigOperators Topology Interval Classical

/-! ### Reusable algebraic, sum, integral, and bump helpers for B3 -/

private lemma b3_add_orth_mod_q (q : ℕ) [NeZero q] (u v : (ZMod q)ˣ) :
    (∑ b ∈ Finset.range q,
      GoldbachDensity.rationalAdditivePhase q b (u : ZMod q) *
        starRingEnd ℂ (GoldbachDensity.rationalAdditivePhase q b (v : ZMod q))) =
      if u = v then (q : ℂ) else 0 := by
  have hq_pos : 0 < q := NeZero.pos q
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hterm : ∀ b : ℕ,
      GoldbachDensity.rationalAdditivePhase q b (u : ZMod q) *
        starRingEnd ℂ (GoldbachDensity.rationalAdditivePhase q b (v : ZMod q)) =
      (Complex.exp (2 * (Real.pi : ℂ) * I * ((((u : ZMod q).val : ℤ) - ((v : ZMod q).val : ℤ) : ℤ) : ℂ) / (q : ℂ))) ^ b := by
    intro b
    have hu := GoldbachDensity.rationalAdditivePhase_nat q b (u : ZMod q).val
    have hv := GoldbachDensity.rationalAdditivePhase_nat q b (v : ZMod q).val
    simp only [ZMod.natCast_zmod_val] at hu hv
    rw [hu, hv, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_I, Complex.conj_ofReal]
    push_cast; field_simp [hqC]; ring
  simp_rw [hterm]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ite_false]
    let d : ℤ := ((u : ZMod q).val : ℤ) - ((v : ZMod q).val : ℤ)
    let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * I * (d : ℂ) / (q : ℂ))
    have hd_ne : d ≠ 0 := by
      intro h0
      have hval : (u : ZMod q).val = (v : ZMod q).val := by omega
      apply huv; apply Units.ext
      rw [← ZMod.natCast_zmod_val (u : ZMod q), ← ZMod.natCast_zmod_val (v : ZMod q), hval]
    have hu_lt : (u : ZMod q).val < q := ZMod.val_lt _
    have hv_lt : (v : ZMod q).val < q := ZMod.val_lt _
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hpi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have h2 : (d : ℂ) / (q : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi_ne
        calc
          2 * (Real.pi : ℂ) * I * ((d : ℂ) / (q : ℂ))
              = 2 * (Real.pi : ℂ) * I * (d : ℂ) / (q : ℂ) := by ring
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * I) := hk
          _ = 2 * (Real.pi : ℂ) * I * (k : ℂ) := by ring
      have h3 : (d : ℂ) = (k : ℂ) * (q : ℂ) := (div_eq_iff hqC).mp h2
      have h4 : d = k * (q : ℤ) := by exact_mod_cast h3
      have hk_ne : k ≠ 0 := fun hk0 => hd_ne (by simp [h4, hk0])
      have habs_lt : -(q : ℤ) < d ∧ d < (q : ℤ) := by dsimp [d]; omega
      have hq_posZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast NeZero.pos q
      rcases lt_or_gt_of_ne hk_ne with hkl | hkg
      · have : k ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ k := by omega
        nlinarith
    have hζ_pow : ζ ^ q = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul]
      have harg : (q : ℂ) * (2 * (Real.pi : ℂ) * I * (d : ℂ) / (q : ℂ)) = (d : ℂ) * (2 * (Real.pi : ℂ) * I) := by
        field_simp [hqC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    change (∑ b ∈ Finset.range q, ζ ^ b) = 0
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]

private lemma b3_mul_orth_mod_q (q : ℕ) [NeZero q] (χ1 χ2 : DirichletCharacter ℂ q) :
    (∑ u : (ZMod q)ˣ, starRingEnd ℂ (χ1 (u : ZMod q)) * χ2 (u : ZMod q)) =
      if χ1 = χ2 then (q.totient : ℂ) else 0 := by
  have hnorm1 : ∀ (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ), ‖χ (u : ZMod q)‖ = 1 := by
    intro χ u
    have h1 : χ (u : ZMod q) * χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have h2 : ‖χ (u : ZMod q)‖ * ‖χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q)‖ = 1 := by rw [← norm_mul, h1, norm_one]
    have hle1 : ‖χ (u : ZMod q)‖ ≤ 1 := χ.norm_le_one _
    have hle2 : ‖χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q)‖ ≤ 1 := χ.norm_le_one _
    nlinarith [norm_nonneg (χ (u : ZMod q)), norm_nonneg (χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q))]
  let f : (ZMod q)ˣ → ℂ := fun u => starRingEnd ℂ (χ1 (u : ZMod q)) * χ2 (u : ZMod q)
  have hf_mul : ∀ a u : (ZMod q)ˣ, f (a * u) = f a * f u := by
    intro a u; dsimp [f]; rw [map_mul, map_mul, map_mul]; ring
  by_cases hχ : χ1 = χ2
  · subst hχ
    simp only [ite_true]
    have h1 : ∀ u : (ZMod q)ˣ, f u = 1 := by
      intro u; dsimp [f]; rw [Complex.conj_mul', hnorm1, Complex.ofReal_one, one_pow]
    change (∑ u : (ZMod q)ˣ, f u) = (q.totient : ℂ)
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient]
  · simp only [hχ, ite_false]
    have hex : ∃ a : (ZMod q)ˣ, χ1 (a : ZMod q) ≠ χ2 (a : ZMod q) := by
      by_contra hall; push Not at hall; apply hχ
      apply DFunLike.ext; intro x
      by_cases hx : IsUnit x
      · obtain ⟨u, rfl⟩ := hx; exact hall u
      · rw [MulChar.map_nonunit χ1 hx, MulChar.map_nonunit χ2 hx]
    obtain ⟨a, ha⟩ := hex
    have hfa_ne : f a ≠ 1 := by
      intro hfa
      apply ha
      have h1 : χ1 (a : ZMod q) * f a = χ2 (a : ZMod q) := by
        dsimp [f]
        calc
          χ1 (a : ZMod q) * (starRingEnd ℂ (χ1 (a : ZMod q)) * χ2 (a : ZMod q))
              = (χ1 (a : ZMod q) * starRingEnd ℂ (χ1 (a : ZMod q))) * χ2 (a : ZMod q) := by ring
          _ = (((‖χ1 (a : ZMod q)‖ : ℂ) ^ 2)) * χ2 (a : ZMod q) := by rw [Complex.mul_conj']
          _ = χ2 (a : ZMod q) := by rw [hnorm1, Complex.ofReal_one, one_pow, one_mul]
      rw [hfa, mul_one] at h1; exact h1
    have hshift : f a * (∑ u : (ZMod q)ˣ, f u) = ∑ u : (ZMod q)ˣ, f u := by
      rw [Finset.mul_sum]; simp_rw [← hf_mul]
      exact Equiv.sum_comp (Equiv.mulLeft a) f
    have hzero : (f a - 1) * (∑ u : (ZMod q)ˣ, f u) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hfa_ne)

private lemma b3_parseval_mod_q (q : ℕ) [NeZero q] (Δ : DirichletCharacter ℂ q → ℂ) :
    (∑ b ∈ Finset.range q,
      ‖∑ χ : DirichletCharacter ℂ q,
        GoldbachDensity.charCoefficient (fun u : (ZMod q)ˣ => GoldbachDensity.rationalAdditivePhase q b (u : ZMod q)) χ * Δ χ‖ ^ 2) =
      ((q : ℝ) / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q, ‖Δ χ‖ ^ 2 := by
  have hφC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  let g : (ZMod q)ˣ → ℂ := fun u => ∑ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ (u : ZMod q)) * Δ χ
  have hrew : ∀ b : ℕ,
      (∑ χ : DirichletCharacter ℂ q,
        GoldbachDensity.charCoefficient (fun u : (ZMod q)ˣ => GoldbachDensity.rationalAdditivePhase q b (u : ZMod q)) χ * Δ χ) =
      (q.totient : ℂ)⁻¹ * ∑ u : (ZMod q)ˣ, GoldbachDensity.rationalAdditivePhase q b (u : ZMod q) * g u := by
    intro b
    simp only [GoldbachDensity.charCoefficient, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    dsimp [g]; rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro χ _; ring
  simp_rw [hrew]
  have hconj_inv : starRingEnd ℂ ((q.totient : ℂ)⁻¹) = (q.totient : ℂ)⁻¹ := by simp
  have hstep1 :
      (∑ b ∈ Finset.range q,
        ((q.totient : ℂ)⁻¹ * ∑ u : (ZMod q)ˣ, GoldbachDensity.rationalAdditivePhase q b (u : ZMod q) * g u) *
        starRingEnd ℂ ((q.totient : ℂ)⁻¹ * ∑ u : (ZMod q)ˣ, GoldbachDensity.rationalAdditivePhase q b (u : ZMod q) * g u)) =
      ((q.totient : ℂ)⁻¹ ^ 2) *
        ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ, (g u * starRingEnd ℂ (g v)) *
          ∑ b ∈ Finset.range q, GoldbachDensity.rationalAdditivePhase q b (u : ZMod q) *
            starRingEnd ℂ (GoldbachDensity.rationalAdditivePhase q b (v : ZMod q)) := by
    have hinner : ∀ b : ℕ,
        ((q.totient : ℂ)⁻¹ * ∑ u : (ZMod q)ˣ, GoldbachDensity.rationalAdditivePhase q b (u : ZMod q) * g u) *
        starRingEnd ℂ ((q.totient : ℂ)⁻¹ * ∑ u : (ZMod q)ˣ, GoldbachDensity.rationalAdditivePhase q b (u : ZMod q) * g u) =
        ((q.totient : ℂ)⁻¹ ^ 2) *
          ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ,
            (g u * starRingEnd ℂ (g v)) *
              (GoldbachDensity.rationalAdditivePhase q b (u : ZMod q) *
                starRingEnd ℂ (GoldbachDensity.rationalAdditivePhase q b (v : ZMod q))) := by
      intro b
      rw [map_mul, hconj_inv, map_sum]
      have hexp :
          (∑ u : (ZMod q)ˣ, GoldbachDensity.rationalAdditivePhase q b (u : ZMod q) * g u) *
          (∑ v : (ZMod q)ˣ, starRingEnd ℂ (GoldbachDensity.rationalAdditivePhase q b (v : ZMod q) * g v)) =
          ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ,
            (g u * starRingEnd ℂ (g v)) *
              (GoldbachDensity.rationalAdditivePhase q b (u : ZMod q) *
                starRingEnd ℂ (GoldbachDensity.rationalAdditivePhase q b (v : ZMod q))) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
        rw [map_mul]; ring
      rw [← hexp]; ring
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    rw [← Finset.mul_sum]
  rw [hstep1]
  simp_rw [b3_add_orth_mod_q, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hstep2 :
      (∑ u : (ZMod q)ˣ, g u * starRingEnd ℂ (g u) * (q : ℂ)) =
        (q : ℂ) * (q.totient : ℂ) * ∑ χ : DirichletCharacter ℂ q, Δ χ * starRingEnd ℂ (Δ χ) := by
    have hgg : (∑ u : (ZMod q)ˣ, g u * starRingEnd ℂ (g u)) =
        (q.totient : ℂ) * ∑ χ : DirichletCharacter ℂ q, Δ χ * starRingEnd ℂ (Δ χ) := by
      have hexp : ∀ u : (ZMod q)ˣ, g u * starRingEnd ℂ (g u) =
          ∑ χ1 : DirichletCharacter ℂ q, ∑ χ2 : DirichletCharacter ℂ q,
            (Δ χ1 * starRingEnd ℂ (Δ χ2)) * (starRingEnd ℂ (χ1 (u : ZMod q)) * χ2 (u : ZMod q)) := by
        intro u; dsimp [g]; rw [map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro χ1 _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro χ2 _
        rw [map_mul, Complex.conj_conj]; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hsw : (∑ χ1 : DirichletCharacter ℂ q, ∑ u : (ZMod q)ˣ, ∑ χ2 : DirichletCharacter ℂ q,
            (Δ χ1 * starRingEnd ℂ (Δ χ2)) * (starRingEnd ℂ (χ1 (u : ZMod q)) * χ2 (u : ZMod q))) =
          ∑ χ1 : DirichletCharacter ℂ q, ∑ χ2 : DirichletCharacter ℂ q,
            (Δ χ1 * starRingEnd ℂ (Δ χ2)) * ∑ u : (ZMod q)ˣ, starRingEnd ℂ (χ1 (u : ZMod q)) * χ2 (u : ZMod q) := by
        apply Finset.sum_congr rfl; intro χ1 _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro χ2 _
        rw [← Finset.mul_sum]
      rw [hsw]
      simp_rw [b3_mul_orth_mod_q, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul]
      ring
    rw [← Finset.sum_mul, hgg]; ring
  rw [hstep2]
  field_simp [hφC]

private lemma b3_charCoeff_one_eq_ramanujan (q : ℕ) [NeZero q] (b : ℕ) :
    GoldbachDensity.charCoefficient
      (fun x : (ZMod q)ˣ => GoldbachDensity.rationalAdditivePhase q b (x : ZMod q)) 1 =
      ramanujanSum q b / (q.totient : ℂ) := by
  unfold GoldbachDensity.charCoefficient ramanujanSum
  congr 1
  apply Finset.sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q).val)
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ h
    apply Units.ext
    simpa using congrArg (fun n : ℕ => (n : ZMod q)) h
  · intro c hc
    obtain ⟨hc_lt, hcop⟩ := Finset.mem_filter.mp hc
    exact ⟨ZMod.unitOfCoprime c hcop, Finset.mem_univ _,
      by simp [ZMod.val_natCast_of_lt (Finset.mem_range.mp hc_lt)]⟩
  · intro u _
    have hnat := GoldbachDensity.rationalAdditivePhase_nat q b (u : ZMod q).val
    simp only [ZMod.natCast_zmod_val] at hnat
    simp [hnat, MulChar.one_apply (Units.isUnit u)]

private lemma b3_ramanujan_sq_sum (q : ℕ) [NeZero q] :
    (∑ b ∈ Finset.range q, ‖ramanujanSum q b‖ ^ 2) = (q : ℝ) * (q.totient : ℝ) := by
  have h1 := b3_parseval_mod_q q (fun χ => if χ = 1 then (q.totient : ℂ) else 0)
  have hφC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hLHS : ∀ b ∈ Finset.range q,
      ‖∑ χ : DirichletCharacter ℂ q,
        GoldbachDensity.charCoefficient (fun u : (ZMod q)ˣ => GoldbachDensity.rationalAdditivePhase q b (u : ZMod q)) χ *
          (if χ = 1 then (q.totient : ℂ) else 0)‖ ^ 2 = ‖ramanujanSum q b‖ ^ 2 := by
    intro b _
    have hsum : (∑ χ : DirichletCharacter ℂ q,
        GoldbachDensity.charCoefficient (fun u : (ZMod q)ˣ => GoldbachDensity.rationalAdditivePhase q b (u : ZMod q)) χ *
          (if χ = 1 then (q.totient : ℂ) else 0)) = ramanujanSum q b := by
      simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [b3_charCoeff_one_eq_ramanujan, div_mul_cancel₀ _ hφC]
    rw [hsum]
  rw [Finset.sum_congr rfl hLHS] at h1
  rw [h1]
  have hRHS : (∑ χ : DirichletCharacter ℂ q, ‖if χ = 1 then (q.totient : ℂ) else 0‖ ^ 2) = (q.totient : ℝ) ^ 2 := by
    have hterm : ∀ χ : DirichletCharacter ℂ q,
        ‖if χ = 1 then (q.totient : ℂ) else 0‖ ^ 2 = if χ = 1 then (q.totient : ℝ) ^ 2 else 0 := by
      intro χ; by_cases h : χ = 1 <;> simp [h]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hRHS]
  have hφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  field_simp [hφ]

private lemma b3_wLap_inv_sq_integral {N ξ : ℝ} (hN : 0 < N) (_hξ : 0 ≤ ξ) :
    (∫ u in (-ξ)..ξ, (‖wLap N u‖ ^ 2)⁻¹) ≤ N / 2 := by
  have heq : (fun u : ℝ => (‖wLap N u‖ ^ 2)⁻¹) = fun u => N ^ 2 * (1 + (2 * Real.pi * N * u) ^ 2)⁻¹ := by
    funext u; rw [b3_wLap_norm_sq]
    field_simp [hN.ne']
  rw [heq, intervalIntegral.integral_const_mul]
  have hderiv : ∀ x ∈ Set.uIcc (-ξ) ξ,
      HasDerivAt (fun u : ℝ => (2 * Real.pi * N)⁻¹ * Real.arctan (2 * Real.pi * N * u))
        ((1 + (2 * Real.pi * N * x) ^ 2)⁻¹) x := fun x _ => by
    have h1 : HasDerivAt (fun u : ℝ => 2 * Real.pi * N * u) (2 * Real.pi * N) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 * Real.pi * N)
    have h2 := ((Real.hasDerivAt_arctan (2 * Real.pi * N * x)).comp x h1).const_mul (2 * Real.pi * N)⁻¹
    have hval : (1 + (2 * Real.pi * N * x) ^ 2)⁻¹ =
        (2 * Real.pi * N)⁻¹ * ((1 + (2 * Real.pi * N * x) ^ 2)⁻¹ * (2 * Real.pi * N)) := by
      field_simp [Real.pi_pos.ne', hN.ne']
    rw [hval]
    simpa only [Function.comp_def, one_div] using h2
  have hcont : Continuous (fun u : ℝ => (1 + (2 * Real.pi * N * u) ^ 2)⁻¹) :=
    Continuous.inv₀ (continuous_const.add ((continuous_const.mul continuous_id).pow 2))
      (fun u => (by positivity : (0 : ℝ) < 1 + (2 * Real.pi * N * u) ^ 2).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have h1 := Real.arctan_lt_pi_div_two (2 * Real.pi * N * ξ)
  have h2 := Real.neg_pi_div_two_lt_arctan (2 * Real.pi * N * (-ξ))
  have hsub : (2 * Real.pi * N)⁻¹ * Real.arctan (2 * Real.pi * N * ξ) -
      (2 * Real.pi * N)⁻¹ * Real.arctan (2 * Real.pi * N * -ξ) ≤ (2 * N)⁻¹ := by
    have ha : Real.arctan (2 * Real.pi * N * ξ) - Real.arctan (2 * Real.pi * N * -ξ) ≤ Real.pi := by linarith
    calc
      (2 * Real.pi * N)⁻¹ * Real.arctan (2 * Real.pi * N * ξ) -
          (2 * Real.pi * N)⁻¹ * Real.arctan (2 * Real.pi * N * -ξ)
          = (2 * Real.pi * N)⁻¹ * (Real.arctan (2 * Real.pi * N * ξ) - Real.arctan (2 * Real.pi * N * -ξ)) := by ring
      _ ≤ (2 * Real.pi * N)⁻¹ * Real.pi := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = (2 * N)⁻¹ := by field_simp [Real.pi_pos.ne', hN.ne']
  calc
    N ^ 2 * ((2 * Real.pi * N)⁻¹ * Real.arctan (2 * Real.pi * N * ξ) -
        (2 * Real.pi * N)⁻¹ * Real.arctan (2 * Real.pi * N * -ξ))
        ≤ N ^ 2 * (2 * N)⁻¹ := mul_le_mul_of_nonneg_left hsub (sq_nonneg N)
    _ = N / 2 := by field_simp [hN.ne']

private lemma b3_intervalIntegral_eq_haar (a : ℝ) (f : AddCircle (1 : ℝ) → ℝ) :
    (∫ t in a..(a + 1), f (t : AddCircle (1 : ℝ))) =
      ∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle := by
  have h := fourierCoeff_eq_intervalIntegral (T := (1 : ℝ)) (fun x => (f x : ℂ)) 0 a
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, div_one] at h
  rw [integral_complex_ofReal, intervalIntegral.integral_ofReal] at h
  exact_mod_cast h.symm

set_option maxHeartbeats 2500000 in
theorem lemma5_rational_grid_variance :
    ∃ C5 : ℝ, 0 < C5 ∧ ∀ (N ξ : ℝ) (q : ℕ),
      9 ≤ N → 1 ≤ q → (q : ℝ) ≤ N → 0 < ξ → ξ ≤ 2 →
      (∫ u : ℝ in (-ξ)..ξ,
        ∑ b ∈ Finset.range q,
          ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N q b u‖ ^ 2) ≤
        C5 * (q : ℝ) * N * ξ * (LVal N) ^ 2 := by
  obtain ⟨CZ, hCZ, hZbd⟩ := b3_ZChar_l2_bound
  obtain ⟨CL, hCL, hLbd⟩ := b3_LChar_l2_bound
  obtain ⟨CF, hCF, hFbd⟩ := FSum_l2_bound
  let C_small : ℝ := 1024 + 4 * (CZ + CL)
  let C_large : ℝ := 16 * CF + 2
  refine ⟨max C_small C_large, lt_of_lt_of_le (by dsimp [C_small]; positivity) (le_max_left _ _), ?_⟩
  intro N ξ q hN hq1 hqN hξ0 hξ2
  have _ : NeZero q := ⟨by omega⟩
  have hN0 : 0 < N := by linarith
  have hq_pos : 0 < q := by omega
  have hqR_pos : 0 < (q : ℝ) := by exact_mod_cast hq_pos
  have hφ_pos : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
  have hL_ge2 : (2 : ℝ) ≤ LVal N := b3_LVal_ge_two hN
  have hF_cont : Continuous (FSum N) :=
    GoldbachDensityCircle.series_continuous (GoldbachDensityCircle.mangoldtWeight_summable (by linarith))
  have hw_cont : Continuous (fun u : ℝ => wLap N u) := b3_wLap_continuous N
  have hterm_cont : ∀ b : ℕ, Continuous (fun u : ℝ =>
      ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N q b u‖ ^ 2) := by
    intro b
    have h1 : Continuous (fun u : ℝ => FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ))) :=
      hF_cont.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.add continuous_id))
    have h2 : Continuous (fun u : ℝ => sApprox N q b u) := by
      have hrew : (fun u : ℝ => sApprox N q b u) =
          fun u => (ramanujanSum q b / (q.totient : ℂ)) * (wLap N u)⁻¹ := by
        funext u; unfold sApprox; rw [div_mul_eq_div_div, div_eq_mul_inv]
      rw [hrew]
      exact continuous_const.mul (hw_cont.inv₀ fun u => GoldbachDensity.phase_den_ne hN0 u)
    exact (h1.sub h2).norm.pow 2
  by_cases hξ_half : ξ ≤ 1 / 2
  · -- Small ξ ≤ 1/2: additive → multiplicative Parseval + explicit formula + B3 L2 bounds
    have hbad : GoldbachDensity.badMass q N ≤ 4 * (LVal N) ^ 2 := by
      have h1 := GoldbachDensity.badMass_bound q (by linarith : (1 : ℝ) ≤ N)
      have hlogq : Real.log (q : ℝ) ≤ LVal N := Real.log_le_log hqR_pos (by linarith)
      have hlogN : Real.log N + 1 ≤ 2 * LVal N := by
        have : Real.log N ≤ LVal N := Real.log_le_log hN0 (by linarith)
        linarith
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv : Real.log (q : ℝ) / Real.log 2 ≤ 2 * LVal N := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]
        have hqR1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        nlinarith [Real.log_nonneg hqR1]
      calc
        GoldbachDensity.badMass q N ≤ (Real.log (q : ℝ) / Real.log 2) * (Real.log N + 1) := h1
        _ ≤ (2 * LVal N) * (2 * LVal N) :=
              mul_le_mul hdiv hlogN (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ N)]) (by positivity)
        _ = 4 * (LVal N) ^ 2 := by ring
    have hbad_sq : (GoldbachDensity.badMass q N) ^ 2 ≤ 256 * N * (LVal N) ^ 2 := by
      have hbad_nn : 0 ≤ GoldbachDensity.badMass q N :=
        tsum_nonneg fun n => by split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
      have h1 := pow_le_pow_left₀ hbad_nn hbad 2
      have h2 := b3_log_sq_le_N hN
      calc
        (GoldbachDensity.badMass q N) ^ 2 ≤ (4 * (LVal N) ^ 2) ^ 2 := h1
        _ = 16 * (LVal N) ^ 2 * (LVal N) ^ 2 := by ring
        _ ≤ 16 * (16 * N) * (LVal N) ^ 2 := by gcongr
        _ = 256 * N * (LVal N) ^ 2 := by ring
    have hpt : ∀ u : ℝ,
        (∑ b ∈ Finset.range q,
          ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N q b u‖ ^ 2) ≤
        512 * (q : ℝ) * N * (LVal N) ^ 2 +
          4 * ((q : ℝ) / (q.totient : ℝ)) *
            ∑ χ : DirichletCharacter ℂ q, (‖ZChar χ (wLap N u)‖ ^ 2 + ‖LChar χ (wLap N u)‖ ^ 2) := by
      intro u
      let z : ℂ := wLap N u
      have hz_re : 0 < z.re := by dsimp [z]; rw [b3_wLap_re]; exact inv_pos.mpr hN0
      let Δ : DirichletCharacter ℂ q → ℂ := fun χ =>
        GoldbachDensity.smoothedTwist χ z - (if χ = 1 then z⁻¹ else 0)
      have hΔ_eq : ∀ χ : DirichletCharacter ℂ q, Δ χ = -ZChar χ z + LChar χ z :=
        fun χ => smoothedTwist_explicit_formula χ hz_re
      have hstep_b : ∀ b ∈ Finset.range q,
          ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N q b u‖ ^ 2 ≤
            2 * (GoldbachDensity.badMass q N) ^ 2 +
            2 * ‖∑ χ : DirichletCharacter ℂ q,
              GoldbachDensity.charCoefficient
                (fun x : (ZMod q)ˣ => GoldbachDensity.rationalAdditivePhase q b (x : ZMod q)) χ * Δ χ‖ ^ 2 := by
        intro b _
        have hF_loc : FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) =
            ∑' n : ℕ, GoldbachDensity.rationalAdditivePhase q b (n : ZMod q) *
              GoldbachDensity.arcDampedWeight z n := by
          have h := GoldbachDensity.local_mangoldt_sum N u q b
          simpa only [FSum, z, wLap, GoldbachDensityCircle.arcCenter, add_comm u] using h
        have hrexp := GoldbachDensity.rational_expansion_error q (GoldbachDensity.rationalAdditivePhase q b)
          (GoldbachDensity.norm_rationalAdditivePhase q b) (by linarith : (1 : ℝ) ≤ N)
          (GoldbachDensity.arcDampedWeight z) (GoldbachDensity.norm_arcDampedWeight N u)
        have htw_eq : ∀ χ : DirichletCharacter ℂ q,
            GoldbachDensity.sequenceTwist χ (GoldbachDensity.arcDampedWeight z) =
              GoldbachDensity.smoothedTwist χ z := by
          intro χ; unfold GoldbachDensity.sequenceTwist GoldbachDensity.smoothedTwist GoldbachDensity.arcDampedWeight
          apply tsum_congr; intro n; ring
        simp_rw [htw_eq] at hrexp
        have hc1_eq : GoldbachDensity.charCoefficient
            (fun x : (ZMod q)ˣ => GoldbachDensity.rationalAdditivePhase q b (x : ZMod q)) 1 * z⁻¹ =
            sApprox N q b u := by
          rw [b3_charCoeff_one_eq_ramanujan]
          unfold sApprox; dsimp [z]; ring
        have hdiff_split :
            FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N q b u =
            ((∑' n : ℕ, GoldbachDensity.rationalAdditivePhase q b (n : ZMod q) *
                GoldbachDensity.arcDampedWeight z n) -
              ∑ χ : DirichletCharacter ℂ q, GoldbachDensity.charCoefficient
                (fun x : (ZMod q)ˣ => GoldbachDensity.rationalAdditivePhase q b (x : ZMod q)) χ *
                GoldbachDensity.smoothedTwist χ z) +
            ∑ χ : DirichletCharacter ℂ q, GoldbachDensity.charCoefficient
              (fun x : (ZMod q)ˣ => GoldbachDensity.rationalAdditivePhase q b (x : ZMod q)) χ * Δ χ := by
          rw [hF_loc, ← hc1_eq]
          have hsub : (∑ χ : DirichletCharacter ℂ q, GoldbachDensity.charCoefficient
              (fun x : (ZMod q)ˣ => GoldbachDensity.rationalAdditivePhase q b (x : ZMod q)) χ * Δ χ) =
              (∑ χ : DirichletCharacter ℂ q, GoldbachDensity.charCoefficient
                (fun x : (ZMod q)ˣ => GoldbachDensity.rationalAdditivePhase q b (x : ZMod q)) χ *
                GoldbachDensity.smoothedTwist χ z) -
              GoldbachDensity.charCoefficient
                (fun x : (ZMod q)ˣ => GoldbachDensity.rationalAdditivePhase q b (x : ZMod q)) 1 * z⁻¹ := by
            dsimp [Δ]; simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [hsub]; ring
        rw [hdiff_split]
        refine (b3_two_sq_add _ _).trans ?_
        have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hrexp 2
        linarith
      refine (Finset.sum_le_sum hstep_b).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum, b3_parseval_mod_q q Δ]
      have h1 : (q : ℝ) * (2 * (GoldbachDensity.badMass q N) ^ 2) ≤ 512 * (q : ℝ) * N * (LVal N) ^ 2 := by
        nlinarith [hbad_sq, hqR_pos]
      have h2 : ∑ χ : DirichletCharacter ℂ q, ‖Δ χ‖ ^ 2 ≤
          2 * ∑ χ : DirichletCharacter ℂ q, (‖ZChar χ z‖ ^ 2 + ‖LChar χ z‖ ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro χ _
        rw [hΔ_eq χ]
        have := b3_two_sq_add (-ZChar χ z) (LChar χ z)
        rw [norm_neg] at this; linarith
      have hqφ_nn : 0 ≤ (q : ℝ) / (q.totient : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 hqφ_nn]
    have hZc_fn : ∀ χ : DirichletCharacter ℂ q, Continuous (fun u : ℝ => ‖ZChar χ (wLap N u)‖ ^ 2) :=
      fun χ => ((b3_ZChar_continuous χ hN0).norm).pow 2
    have hLc_fn : ∀ χ : DirichletCharacter ℂ q, Continuous (fun u : ℝ => ‖LChar χ (wLap N u)‖ ^ 2) :=
      fun χ => ((b3_LChar_continuous χ hN0).norm).pow 2
    have hZL_cont : ∀ χ : DirichletCharacter ℂ q,
        Continuous (fun u : ℝ => ‖ZChar χ (wLap N u)‖ ^ 2 + ‖LChar χ (wLap N u)‖ ^ 2) :=
      fun χ => (hZc_fn χ).add (hLc_fn χ)
    have hLHS_cont : Continuous (fun u : ℝ => ∑ b ∈ Finset.range q,
        ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N q b u‖ ^ 2) :=
      b3_continuous_sum _ _ fun b _ => hterm_cont b
    have hR2_cont : Continuous (fun u : ℝ => 4 * ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : DirichletCharacter ℂ q, (‖ZChar χ (wLap N u)‖ ^ 2 + ‖LChar χ (wLap N u)‖ ^ 2)) :=
      continuous_const.mul (b3_continuous_sum _ _ fun χ _ => hZL_cont χ)
    have hRHS_cont : Continuous (fun u : ℝ => 512 * (q : ℝ) * N * (LVal N) ^ 2 +
        4 * ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q, (‖ZChar χ (wLap N u)‖ ^ 2 + ‖LChar χ (wLap N u)‖ ^ 2)) :=
      continuous_const.add hR2_cont
    have hmono := intervalIntegral.integral_mono_on (by linarith : -ξ ≤ ξ)
      (hLHS_cont.intervalIntegrable (-ξ) ξ (μ := volume)) (hRHS_cont.intervalIntegrable (-ξ) ξ (μ := volume)) (fun u _ => hpt u)
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (hR2_cont.intervalIntegrable (-ξ) ξ (μ := volume)),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      b3_intervalIntegral_finset_sum _ _ (fun χ _ => (hZL_cont χ).intervalIntegrable (-ξ) ξ (μ := volume))] at hmono
    have hchar_sum : (∑ χ : DirichletCharacter ℂ q,
        ∫ u in (-ξ)..ξ, (‖ZChar χ (wLap N u)‖ ^ 2 + ‖LChar χ (wLap N u)‖ ^ 2)) ≤
        (q.totient : ℝ) * ((CZ + CL) * N * ξ * (LVal N) ^ 2) := by
      have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
        rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      calc
        (∑ χ : DirichletCharacter ℂ q,
            ∫ u in (-ξ)..ξ, (‖ZChar χ (wLap N u)‖ ^ 2 + ‖LChar χ (wLap N u)‖ ^ 2))
            ≤ ∑ _χ : DirichletCharacter ℂ q, (CZ + CL) * N * ξ * (LVal N) ^ 2 := by
              apply Finset.sum_le_sum; intro χ _
              rw [intervalIntegral.integral_add ((hZc_fn χ).intervalIntegrable _ _) ((hLc_fn χ).intervalIntegrable _ _)]
              linarith [hZbd N ξ q χ hN hqN hξ0 hξ_half, hLbd N ξ q χ hN hqN hξ0 hξ_half]
        _ = (q.totient : ℝ) * ((CZ + CL) * N * ξ * (LVal N) ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hcalc1 : (ξ - -ξ) * (512 * (q : ℝ) * N * (LVal N) ^ 2) = 1024 * (q : ℝ) * N * ξ * (LVal N) ^ 2 := by ring
    have hcalc2 : 4 * ((q : ℝ) / (q.totient : ℝ)) * ((q.totient : ℝ) * ((CZ + CL) * N * ξ * (LVal N) ^ 2)) =
        4 * (CZ + CL) * (q : ℝ) * N * ξ * (LVal N) ^ 2 := by field_simp [hφ_pos.ne']
    have hC : C_small ≤ max C_small C_large := le_max_left _ _
    have hbase : 0 ≤ (q : ℝ) * N * ξ * (LVal N) ^ 2 := by positivity
    refine hmono.trans ?_
    have hstep := add_le_add_left (mul_le_mul_of_nonneg_left hchar_sum (by positivity : 0 ≤ 4 * ((q : ℝ) / (q.totient : ℝ))))
      ((ξ - -ξ) * (512 * (q : ℝ) * N * (LVal N) ^ 2))
    rw [hcalc1, hcalc2] at hstep
    calc
      (ξ - -ξ) * (512 * (q : ℝ) * N * (LVal N) ^ 2) +
          4 * ((q : ℝ) / (q.totient : ℝ)) *
            ∑ χ : DirichletCharacter ℂ q, ∫ u in (-ξ)..ξ, (‖ZChar χ (wLap N u)‖ ^ 2 + ‖LChar χ (wLap N u)‖ ^ 2)
          ≤ 1024 * (q : ℝ) * N * ξ * (LVal N) ^ 2 + 4 * (CZ + CL) * (q : ℝ) * N * ξ * (LVal N) ^ 2 := by
            linarith [hstep, hcalc1]
      _ = C_small * (q : ℝ) * N * ξ * (LVal N) ^ 2 := by dsimp [C_small]; ring
      _ ≤ max C_small C_large * (q : ℝ) * N * ξ * (LVal N) ^ 2 := by nlinarith
  · -- Large ξ ∈ (1/2, 2]: direct triangle + FSum_l2_bound + Ramanujan orthogonality
    push Not at hξ_half
    have hpt : ∀ u : ℝ,
        (∑ b ∈ Finset.range q,
          ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N q b u‖ ^ 2) ≤
        (2 * ∑ b ∈ Finset.range q, ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) +
        (2 * ((q : ℝ) / (q.totient : ℝ)) * (‖wLap N u‖ ^ 2)⁻¹) := by
      intro u
      have h1 : (∑ b ∈ Finset.range q,
          ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N q b u‖ ^ 2) ≤
          ∑ b ∈ Finset.range q,
            (2 * ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 + 2 * ‖sApprox N q b u‖ ^ 2) :=
        Finset.sum_le_sum fun b _ => b3_two_sq_sub _ _
      refine h1.trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      have hs_eq : (∑ b ∈ Finset.range q, ‖sApprox N q b u‖ ^ 2) =
          ((q : ℝ) / (q.totient : ℝ)) * (‖wLap N u‖ ^ 2)⁻¹ := by
        have ht : ∀ b : ℕ, ‖sApprox N q b u‖ ^ 2 = ‖ramanujanSum q b‖ ^ 2 * ((q.totient : ℝ) ^ 2)⁻¹ * (‖wLap N u‖ ^ 2)⁻¹ := by
          intro b; unfold sApprox; rw [norm_div, norm_mul, Complex.norm_natCast, div_pow, mul_pow]
          field_simp [hφ_pos.ne', (norm_pos_iff.mpr (GoldbachDensity.phase_den_ne hN0 u)).ne']
        simp_rw [ht, ← Finset.sum_mul, b3_ramanujan_sq_sum q]
        field_simp [hφ_pos.ne']
      rw [hs_eq]; ring
    have hF_sum_cont : Continuous (fun u : ℝ => ∑ b ∈ Finset.range q,
        ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) :=
      b3_continuous_sum _ _ fun b _ =>
        ((hF_cont.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.add continuous_id))).norm).pow 2
    have hw_inv_cont : Continuous (fun u : ℝ => (‖wLap N u‖ ^ 2)⁻¹) :=
      (hw_cont.norm.pow 2).inv₀ (fun u => pow_ne_zero 2 (norm_ne_zero_iff.mpr (GoldbachDensity.phase_den_ne hN0 u)))
    have hLHS_cont : Continuous (fun u : ℝ => ∑ b ∈ Finset.range q,
        ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N q b u‖ ^ 2) :=
      b3_continuous_sum _ _ fun b _ => hterm_cont b
    have hF2_cont : Continuous (fun u : ℝ => 2 * ∑ b ∈ Finset.range q,
        ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) :=
      continuous_const.mul hF_sum_cont
    have hw2_cont : Continuous (fun u : ℝ => 2 * ((q : ℝ) / (q.totient : ℝ)) * (‖wLap N u‖ ^ 2)⁻¹) :=
      continuous_const.mul hw_inv_cont
    have hF_each_cont : ∀ b : ℕ, Continuous (fun u : ℝ =>
        ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) := fun b =>
      ((hF_cont.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.add continuous_id))).norm).pow 2
    have hR_large_cont : Continuous (fun u : ℝ =>
        (2 * ∑ b ∈ Finset.range q, ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) +
        (2 * ((q : ℝ) / (q.totient : ℝ)) * (‖wLap N u‖ ^ 2)⁻¹)) :=
      hF2_cont.add hw2_cont
    have hmono := intervalIntegral.integral_mono_on (by linarith : -ξ ≤ ξ)
      (hLHS_cont.intervalIntegrable (-ξ) ξ (μ := volume))
      (hR_large_cont.intervalIntegrable (-ξ) ξ (μ := volume))
      (fun u _ => hpt u)
    rw [intervalIntegral.integral_add (hF2_cont.intervalIntegrable (-ξ) ξ (μ := volume))
      (hw2_cont.intervalIntegrable (-ξ) ξ (μ := volume)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      b3_intervalIntegral_finset_sum _ _ (fun b _ => (hF_each_cont b).intervalIntegrable (-ξ) ξ (μ := volume))] at hmono
    have hF_term : ∀ b ∈ Finset.range q,
        (∫ u in (-ξ)..ξ, ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) ≤ 4 * CF * N * LVal N := by
      intro b _
      have hc : Continuous (fun u : ℝ => ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) :=
        ((hF_cont.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.add continuous_id))).norm).pow 2
      have hsub : (∫ u in (-ξ)..ξ, ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) ≤
          ∫ u in (-2 : ℝ)..(2 : ℝ), ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by norm_num)]
        exact setIntegral_mono_set hc.integrableOn_Ioc (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      have hper : ∀ a : ℝ, (∫ u in a..(a + 1), ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) =
          ∫ x : AddCircle (1 : ℝ), ‖FSum N x‖ ^ 2 ∂AddCircle.haarAddCircle := by
        intro a
        have hcomp := intervalIntegral.integral_comp_add_left
          (f := fun y : ℝ => ‖FSum N (y : AddCircle (1 : ℝ))‖ ^ 2) ((b : ℝ) / (q : ℝ)) (a := a) (b := a + 1)
        rw [hcomp, show (b : ℝ) / (q : ℝ) + (a + 1) = ((b : ℝ) / (q : ℝ) + a) + 1 by ring]
        exact b3_intervalIntegral_eq_haar ((b : ℝ) / (q : ℝ) + a) (fun x => ‖FSum N x‖ ^ 2)
      have hsplit : (∫ u in (-2 : ℝ)..(2 : ℝ), ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) =
          4 * ∫ x : AddCircle (1 : ℝ), ‖FSum N x‖ ^ 2 ∂AddCircle.haarAddCircle := by
        have h12 := intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (-2) (-1) (μ := volume)) (hc.intervalIntegrable (-1) 0 (μ := volume))
        have h13 := intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (-2) 0 (μ := volume)) (hc.intervalIntegrable 0 1 (μ := volume))
        have h14 := intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (-2) 1 (μ := volume)) (hc.intervalIntegrable 1 2 (μ := volume))
        have p1 := hper (-2); rw [show (-2 : ℝ) + 1 = -1 by norm_num] at p1
        have p2 := hper (-1); rw [show (-1 : ℝ) + 1 = 0 by norm_num] at p2
        have p3 := hper 0; rw [show (0 : ℝ) + 1 = 1 by norm_num] at p3
        have p4 := hper 1; rw [show (1 : ℝ) + 1 = 2 by norm_num] at p4
        linarith
      refine hsub.trans ?_
      rw [hsplit]
      linarith [hFbd N hN]
    have hF_all : 2 * (∑ b ∈ Finset.range q, ∫ u in (-ξ)..ξ,
        ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) ≤
        16 * CF * (q : ℝ) * N * ξ * (LVal N) ^ 2 := by
      have hsum := (Finset.sum_le_sum hF_term).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      have h1 : 2 * ((q : ℝ) * (4 * CF * N * LVal N)) = 8 * CF * (q : ℝ) * N * LVal N := by ring
      have h2 : 8 * CF * (q : ℝ) * N * LVal N ≤ 16 * CF * (q : ℝ) * N * ξ * (LVal N) ^ 2 := by
        have hξL : (1 : ℝ) ≤ 2 * ξ * LVal N := by nlinarith
        have hnn : 0 ≤ 8 * CF * (q : ℝ) * N * LVal N := by positivity
        nlinarith
      linarith
    have hs_all : 2 * ((q : ℝ) / (q.totient : ℝ)) * (∫ u in (-ξ)..ξ, (‖wLap N u‖ ^ 2)⁻¹) ≤
        2 * (q : ℝ) * N * ξ * (LVal N) ^ 2 := by
      have hint := b3_wLap_inv_sq_integral hN0 hξ0.le
      have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
      have hqφ : (q : ℝ) / (q.totient : ℝ) ≤ (q : ℝ) := div_le_self hqR_pos.le hφ1
      have h1 : 2 * ((q : ℝ) / (q.totient : ℝ)) * (∫ u in (-ξ)..ξ, (‖wLap N u‖ ^ 2)⁻¹) ≤ (q : ℝ) * N := by
        have ha := mul_le_mul_of_nonneg_left hint (show 0 ≤ 2 * ((q : ℝ) / (q.totient : ℝ)) by positivity)
        have hb : 2 * ((q : ℝ) / (q.totient : ℝ)) * (N / 2) = ((q : ℝ) / (q.totient : ℝ)) * N := by ring
        rw [hb] at ha
        exact ha.trans (mul_le_mul_of_nonneg_right hqφ hN0.le)
      have hξL2 : (1 : ℝ) ≤ 2 * ξ * (LVal N) ^ 2 := by nlinarith [sq_nonneg (LVal N)]
      have hqN_nn : 0 ≤ (q : ℝ) * N := by positivity
      nlinarith
    have hC : C_large ≤ max C_small C_large := le_max_right _ _
    have hbase : 0 ≤ (q : ℝ) * N * ξ * (LVal N) ^ 2 := by positivity
    calc
      (∫ u in (-ξ)..ξ, ∑ b ∈ Finset.range q,
          ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N q b u‖ ^ 2)
          ≤ 16 * CF * (q : ℝ) * N * ξ * (LVal N) ^ 2 + 2 * (q : ℝ) * N * ξ * (LVal N) ^ 2 := by
            linarith [hmono, hF_all, hs_all]
      _ = C_large * (q : ℝ) * N * ξ * (LVal N) ^ 2 := by dsimp [C_large]; ring
      _ ≤ max C_small C_large * (q : ℝ) * N * ξ * (LVal N) ^ 2 := by nlinarith

end KCDevAdd
