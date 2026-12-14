import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSFourierDefs
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellMoments

/- DSRam -/
section SourceDSRam

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from MajorArcGRHAux to compiler version 4.36.0 in namespace WangDS. -/

namespace WangDS
open Finset
open scoped Classical
noncomputable def ramSum (n : ℕ) : ℂ :=
  ∑ b ∈ (range n).filter (fun b => b.Coprime n),
    Complex.exp (2 * Real.pi * Complex.I * b / n)

lemma sum_range_exp (n : ℕ) (hn : 0 < n) :
    ∑ c ∈ range n, Complex.exp (2 * Real.pi * Complex.I * c / n) =
      if n = 1 then 1 else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  have hpow : ∀ c : ℕ, Complex.exp (2 * Real.pi * Complex.I * c / n) =
      Complex.exp (2 * Real.pi * Complex.I / n) ^ c := by
    intro c
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  split_ifs with h1
  · subst h1
    simp
  · exact hζ.geom_sum_eq_zero (by omega)

lemma sum_fiber_gcd (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    ∑ c ∈ (range (d * m)).filter (fun c => (d * m).gcd c = d),
        Complex.exp (2 * Real.pi * Complex.I * c / ((d * m : ℕ) : ℂ)) = ramSum m := by
  unfold ramSum
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine Finset.sum_nbij' (fun c => c / d) (fun b => d * b) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hlt, hg⟩ := Finset.mem_filter.mp hc
    have hlt' := Finset.mem_range.mp hlt
    have hdc : d ∣ c := by
      have := Nat.gcd_dvd_right (d * m) c
      rwa [hg] at this
    obtain ⟨c', rfl⟩ := hdc
    rw [Nat.gcd_mul_left] at hg
    have hg' : m.gcd c' = 1 := Nat.eq_of_mul_eq_mul_left hd (by rw [hg, mul_one])
    have hc' : c' < m := lt_of_mul_lt_mul_left hlt' (Nat.zero_le d)
    show d * c' / d ∈ (range m).filter (fun b => b.Coprime m)
    rw [Nat.mul_div_cancel_left c' hd]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc', Nat.Coprime.symm hg'⟩
  · intro b hb
    obtain ⟨hlt, hcop⟩ := Finset.mem_filter.mp hb
    have hlt' := Finset.mem_range.mp hlt
    have hg : m.gcd b = 1 := Nat.Coprime.symm hcop
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mul_lt_mul_of_pos_left hlt' hd), ?_⟩
    rw [Nat.gcd_mul_left, hg, mul_one]
  · intro c hc
    obtain ⟨_, hg⟩ := Finset.mem_filter.mp hc
    have hdc : d ∣ c := by
      have := Nat.gcd_dvd_right (d * m) c
      rwa [hg] at this
    exact Nat.mul_div_cancel' hdc
  · intro b _
    exact Nat.mul_div_cancel_left b hd
  · intro c hc
    obtain ⟨_, hg⟩ := Finset.mem_filter.mp hc
    have hdc : d ∣ c := by
      have := Nat.gcd_dvd_right (d * m) c
      rwa [hg] at this
    obtain ⟨c', rfl⟩ := hdc
    rw [Nat.mul_div_cancel_left c' hd]
    congr 1
    push_cast
    field_simp

lemma sum_divisors_ramSum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, ramSum d = if n = 1 then 1 else 0 := by
  have h1 : ∑ c ∈ range n, Complex.exp (2 * Real.pi * Complex.I * c / n) =
      ∑ d ∈ n.divisors, ∑ c ∈ (range n).filter (fun c => n.gcd c = d),
        Complex.exp (2 * Real.pi * Complex.I * c / n) :=
    (Finset.sum_fiberwise_of_maps_to (g := fun c => n.gcd c) (t := n.divisors)
      (fun c _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n c, hn.ne'⟩) _).symm
  have h2 : ∀ d ∈ n.divisors, ∑ c ∈ (range n).filter (fun c => n.gcd c = d),
      Complex.exp (2 * Real.pi * Complex.I * c / n) = ramSum (n / d) := by
    intro d hd
    obtain ⟨m, rfl⟩ := (Nat.mem_divisors.mp hd).1
    have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    rw [Nat.mul_div_cancel_left m hd0]
    exact sum_fiber_gcd d m hd0 hm0
  rw [← sum_range_exp n hn, h1, Finset.sum_congr rfl h2, Nat.sum_div_divisors]

/-- The sum of the primitive `n`-th roots of unity is `μ(n)`. -/
theorem ramSum_eq_moebius (n : ℕ) (hn : 0 < n) :
    ramSum n = ((ArithmeticFunction.moebius n : ℤ) : ℂ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := ramSum)
    (g := fun n => if n = 1 then (1 : ℂ) else 0)).mp
    (fun n hn => sum_divisors_ramSum n hn) n hn
  rw [← h]
  refine (Finset.sum_eq_single (n, 1) ?_ ?_).trans ?_
  · rintro ⟨x, y⟩ hx hne
    have hxy : x * y = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hy : y ≠ 1 := by
      rintro rfl
      apply hne
      rw [← hxy, mul_one]
    simp [hy]
  · intro hnot
    exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one n, hn.ne'⟩) hnot
  · simp

theorem sum_units_stdAddChar (q : ℕ) [NeZero q] :
    ∑ y : (ZMod q)ˣ, ZMod.stdAddChar (y : ZMod q) = ramSum q := by
  unfold ramSum
  refine Finset.sum_bij (fun y _ => (y : ZMod q).val) ?_ ?_ ?_ ?_
  · intro y _
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime y⟩
  · intro y₁ _ y₂ _ h
    exact Units.ext (ZMod.val_injective q h)
  · intro b hb
    obtain ⟨hlt, hcop⟩ := Finset.mem_filter.mp hb
    refine ⟨ZMod.unitOfCoprime b hcop, Finset.mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (Finset.mem_range.mp hlt)]
  · intro y _
    have h := ZMod.stdAddChar_coe (N := q) (((y : ZMod q).val : ℕ) : ℤ)
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
    exact h

/-- Ramanujan's sum `c_q(a) = μ(q)` for `a` a unit mod `q`. -/
theorem sum_units_stdAddChar_mul (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) :
    ∑ y : (ZMod q)ˣ, ZMod.stdAddChar ((u : ZMod q) * (y : ZMod q)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  rw [← ramSum_eq_moebius q (NeZero.pos q), ← sum_units_stdAddChar q]
  exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ (fun y => by simp)

lemma stdAddChar_mul_natCast (q : ℕ) [NeZero q] (a m : ℕ) :
    ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) = e ((m : ℝ) * ((a : ℝ) / q)) := by
  have h := ZMod.stdAddChar_coe (N := q) ((a * m : ℕ) : ℤ)
  simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast] at h
  rw [h]
  unfold e
  congr 1
  push_cast
  ring

end WangDS

end SourceDSRam

/- DSCharacters -/
section SourceDSCharacters

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from MajorArcGRHAux to compiler version 4.36.0 in namespace WangDS. -/

namespace WangDS
open Finset
open scoped Classical
lemma norm_stdAddChar (q : ℕ) [NeZero q] (x : ZMod q) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

/-! ## Characters: expansion, Parseval, Cauchy–Schwarz -/

section Characters

variable {q : ℕ} [NeZero q]

/-- The coefficient of `χ` in the expansion of a function on the reduced residues:
`∑_{y unit} χ(y⁻¹) F(y)`. -/
noncomputable def gcoef (F : ZMod q → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ y : (ZMod q)ˣ, χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q) * F (y : ZMod q)

lemma sum_char_mul_gcoef (F : ZMod q → ℂ) (u : (ZMod q)ˣ) :
    ∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q) * gcoef F χ =
      (q.totient : ℂ) * F (u : ZMod q) := by
  have key : ∀ y : (ZMod q)ˣ,
      ∑ χ : DirichletCharacter ℂ q,
        χ (u : ZMod q) * (χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q) * F (y : ZMod q)) =
      if y = u then (q.totient : ℂ) * F (u : ZMod q) else 0 := by
    intro y
    have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ y.isUnit (u : ZMod q)
    rw [ZMod.inv_coe_unit] at h
    have h' : ∑ χ : DirichletCharacter ℂ q,
        χ (u : ZMod q) * (χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q) * F (y : ZMod q)) =
        (∑ χ : DirichletCharacter ℂ q,
          χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q) * χ (u : ZMod q)) * F (y : ZMod q) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun χ _ => by ring
    rw [h', h]
    by_cases hyu : y = u
    · subst hyu
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · have hne : (y : ZMod q) ≠ (u : ZMod q) := fun h'' => hyu (Units.ext h'')
      rw [ite_eq_right hne, ite_eq_right hyu, zero_mul]
  unfold gcoef
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [key]
  rw [Finset.sum_ite_eq' Finset.univ u, ite_eq_left (Finset.mem_univ u)]

lemma sum_char_natCast_mul_gcoef (F : ZMod q → ℂ) (n : ℕ) :
    ∑ χ : DirichletCharacter ℂ q, χ (n : ZMod q) * gcoef F χ =
      if n.Coprime q then (q.totient : ℂ) * F (n : ZMod q) else 0 := by
  by_cases hn : n.Coprime q
  · rw [ite_eq_left hn]
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n q).mpr hn
    rw [← hu]
    exact sum_char_mul_gcoef F u
  · rw [ite_eq_right hn]
    have hx : ¬ IsUnit (n : ZMod q) := fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h)
    exact Finset.sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit χ hx, zero_mul]

omit [NeZero q] in
lemma conj_char_inv (χ : DirichletCharacter ℂ q) (y : (ZMod q)ˣ) :
    (starRingEnd ℂ) (χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q)) = χ (y : ZMod q) := by
  have h1 : χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q) * χ (y : ZMod q) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have h2 : (starRingEnd ℂ) (χ (y : ZMod q)) * χ (y : ZMod q) = 1 := by
    rw [Complex.conj_mul', DirichletCharacter.unit_norm_eq_one]
    simp
  have h3 : χ (y : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have h4 : χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q) = (starRingEnd ℂ) (χ (y : ZMod q)) :=
    mul_right_cancel₀ h3 (h1.trans h2.symm)
  rw [h4, Complex.conj_conj]

lemma conj_gcoef (F : ZMod q → ℂ) (χ : DirichletCharacter ℂ q) :
    (starRingEnd ℂ) (gcoef F χ) =
      ∑ z : (ZMod q)ˣ, χ (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q)) := by
  unfold gcoef
  rw [map_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [map_mul, conj_char_inv]

/-- Parseval for the coefficients `gcoef`. -/
lemma sum_norm_sq_gcoef (F : ZMod q → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖gcoef F χ‖ ^ 2 =
      (q.totient : ℝ) * ∑ z : (ZMod q)ˣ, ‖F (z : ZMod q)‖ ^ 2 := by
  have h : ∑ χ : DirichletCharacter ℂ q, gcoef F χ * (starRingEnd ℂ) (gcoef F χ) =
      (q.totient : ℂ) *
        ∑ z : (ZMod q)ˣ, F (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q)) := by
    have hstep : ∀ z : (ZMod q)ˣ,
        ∑ χ : DirichletCharacter ℂ q,
          gcoef F χ * (χ (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q))) =
        (q.totient : ℂ) * (F (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q))) := by
      intro z
      have h' : ∑ χ : DirichletCharacter ℂ q,
          gcoef F χ * (χ (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q))) =
          (∑ χ : DirichletCharacter ℂ q, χ (z : ZMod q) * gcoef F χ) *
            (starRingEnd ℂ) (F (z : ZMod q)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun χ _ => by ring
      rw [h', sum_char_mul_gcoef]
      ring
    calc ∑ χ : DirichletCharacter ℂ q, gcoef F χ * (starRingEnd ℂ) (gcoef F χ)
        = ∑ χ : DirichletCharacter ℂ q, ∑ z : (ZMod q)ˣ,
            gcoef F χ * (χ (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q))) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [conj_gcoef, Finset.mul_sum]
      _ = ∑ z : (ZMod q)ˣ, ∑ χ : DirichletCharacter ℂ q,
            gcoef F χ * (χ (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q))) :=
          Finset.sum_comm
      _ = ∑ z : (ZMod q)ˣ,
            (q.totient : ℂ) * (F (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q))) :=
          Finset.sum_congr rfl fun z _ => hstep z
      _ = _ := (Finset.mul_sum _ _ _).symm
  simp_rw [Complex.mul_conj'] at h
  exact_mod_cast h

end Characters

end WangDS

end SourceDSCharacters

/- DoubleSieve5TypeI2ShellCharacters -/
section SourceDoubleSieve5TypeI2ShellCharacters

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5TypeI2ShellCharacters to compiler version 4.36.0 in namespace WangDS. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset MeasureTheory DS5Plan
open scoped Classical

noncomputable section

private theorem char_sum_units_zero {h : ℕ} [NeZero h]
    (χ : DirichletCharacter ℂ h) (hχ : χ ≠ 1) :
    (∑ a : (ZMod h)ˣ, χ (a : ZMod h)) = 0 := by
  have hex : ∃ u : (ZMod h)ˣ, χ (u : ZMod h) ≠ 1 := by
    by_contra! hh
    apply hχ
    ext z
    rw [MulChar.one_apply_coe, hh]
  obtain ⟨u, hu⟩ := hex
  apply eq_zero_of_mul_eq_self_left hu
  rw [mul_sum]
  simp only [← map_mul, ← Units.val_mul]
  exact Equiv.sum_comp (Equiv.mulLeft u) (fun a : (ZMod h)ˣ => χ (a : ZMod h))

private theorem gcoef_mul_right {h : ℕ} [NeZero h] (F : ZMod h → ℂ)
    (u : (ZMod h)ˣ) (χ : DirichletCharacter ℂ h) :
    gcoef (fun z => F (z * (u : ZMod h))) χ = χ (u : ZMod h) * gcoef F χ := by
  unfold gcoef
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight u) _ _ (fun a => ?_)
  have hu : χ (u : ZMod h) * χ (((a * u)⁻¹ : (ZMod h)ˣ) : ZMod h) =
      χ ((a⁻¹ : (ZMod h)ˣ) : ZMod h) := by
    rw [← map_mul, ← Units.val_mul, mul_inv_rev, mul_inv_cancel_left]
  simp only [Equiv.coe_mulRight, Units.val_mul]
  rw [← mul_assoc, hu]

private theorem gcoef_project {h : ℕ} [NeZero h] (F : ZMod h → ℂ)
    (χ : DirichletCharacter ℂ h) :
    gcoef (fun z => F z - unitMean (fun a : (ZMod h)ˣ => F (a : ZMod h))) χ =
      if χ = 1 then 0 else gcoef F χ := by
  rw [show gcoef (fun z => F z - unitMean (fun a : (ZMod h)ˣ => F (a : ZMod h))) χ =
    gcoef F χ - (∑ a : (ZMod h)ˣ, χ (↑(a⁻¹) : ZMod h)) * unitMean (fun a : (ZMod h)ˣ => F (a : ZMod h)) by
      simp only [gcoef, mul_sub, sum_sub_distrib, sum_mul]]
  by_cases hc : χ = 1
  · subst χ
    have hφ : (h.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos h)).ne'
    simp only [ite_true, gcoef, MulChar.one_apply_coe, one_mul, sum_const, card_univ,
      nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient]
    change (∑ a : (ZMod h)ˣ, F a) - (h.totient : ℂ) * ((∑ a : (ZMod h)ˣ, F a) / (h.totient : ℂ)) = 0
    field_simp
    simp
  · have heq : (∑ a : (ZMod h)ˣ, χ (↑(a⁻¹) : ZMod h)) = ∑ a : (ZMod h)ˣ, χ (a : ZMod h) :=
      Equiv.sum_comp (Equiv.inv ((ZMod h)ˣ)) (fun a : (ZMod h)ˣ => χ (a : ZMod h))
    rw [ite_eq_right hc, heq, char_sum_units_zero χ hc, zero_mul, sub_zero]

set_option maxHeartbeats 800000 in
/-- Multiplicative Parseval for the projected chart. The principal character
drops out before any bound on the twisted sums is applied. -/
theorem projected_character_identity {h : ℕ} [NeZero h] {ι : Type*}
    (I : Finset ι) (k : ι → (ZMod h)ˣ) (c : ι → ℂ) (F : ZMod h → ℂ) :
    (h.totient : ℝ) * ∑ a : (ZMod h)ˣ, ‖project (fun a =>
      ∑ j ∈ I, c j * F ((a : ZMod h) * (k j : ZMod h))) a‖ ^ 2 =
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ h)).erase 1,
          ‖gcoef F χ‖ ^ 2 * ‖∑ j ∈ I, c j * χ (k j : ZMod h)‖ ^ 2 := by
  let G (z : ZMod h) := ∑ j ∈ I, c j * F (z * (k j : ZMod h))
  have hg (χ : DirichletCharacter ℂ h) :
      gcoef G χ = gcoef F χ * ∑ j ∈ I, c j * χ (k j : ZMod h) := by
    calc
      _ = ∑ a : (ZMod h)ˣ, ∑ j ∈ I,
          c j * (χ (↑(a⁻¹) : ZMod h) * F ((a : ZMod h) * (k j : ZMod h))) := by
        unfold gcoef G
        simp only [mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring
      _ = ∑ j ∈ I, c j * gcoef (fun z => F (z * (k j : ZMod h))) χ := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => by rw [gcoef, mul_sum]
      _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by rw [gcoef_mul_right]; ring
  change (h.totient : ℝ) * ∑ a : (ZMod h)ˣ, ‖G a - unitMean (fun z : (ZMod h)ˣ => G (z : ZMod h))‖ ^ 2 = _
  rw [← sum_norm_sq_gcoef (fun z => G z - unitMean (fun a : (ZMod h)ˣ => G (a : ZMod h)))]
  have heq (χ : DirichletCharacter ℂ h) :
      ‖gcoef (fun z => G z - unitMean (fun a : (ZMod h)ˣ => G (a : ZMod h))) χ‖ ^ 2 =
        if χ ≠ 1 then ‖gcoef F χ‖ ^ 2 * ‖∑ j ∈ I, c j * χ (k j : ZMod h)‖ ^ 2 else 0 := by
    rw [gcoef_project, hg]
    by_cases hχ : χ = 1 <;> simp [hχ, mul_pow]
  simp_rw [heq]
  rw [← sum_filter]
  congr 1
  ext χ
  simp

/-- A uniform local square bound for the nonprincipal twisted sums controls the
projected chart over the original full unit group. -/
theorem projected_character_arc_le {q h : ℕ} [NeZero q] [NeZero h] (hh : h ∣ q)
    {ι : Type*} (I : Finset ι) (k : ι → (ZMod h)ˣ) (c : ι → ℝ → ℂ) (F : ZMod h → ℂ)
    (Δ M : ℝ) (hM : 0 ≤ M) (hc : ∀ i ∈ I, Continuous (c i))
    (hF : ∀ a : (ZMod h)ˣ, ‖F a‖ ≤ 1)
    (htwist : ∀ χ : DirichletCharacter ℂ h, χ ≠ 1 →
      (∫ β in Set.Icc (-Δ) Δ, ‖∑ i ∈ I, c i β * χ (k i : ZMod h)‖ ^ 2) ≤ M) :
    (∫ β in Set.Icc (-Δ) Δ, ∑ a : (ZMod q)ˣ, ‖project (fun v =>
      ∑ i ∈ I, c i β * F ((ZMod.unitsMap hh v : (ZMod h)ˣ) * (k i : ZMod h))) a‖ ^ 2) ≤
        (q.totient : ℝ) * M := by
  let R := Set.Icc (-Δ) Δ
  let Iχ := (univ : Finset (DirichletCharacter ℂ h)).erase 1
  let g (β : ℝ) (a : (ZMod h)ˣ) := ∑ i ∈ I, c i β * F ((a : ZMod h) * (k i : ZMod h))
  let v (χ : DirichletCharacter ℂ h) (β : ℝ) := ‖∑ i ∈ I, c i β * χ (k i : ZMod h)‖ ^ 2
  have hi (χ : DirichletCharacter ℂ h) : IntegrableOn (v χ) R :=
    ((continuous_finsetSum I (fun i hi => (hc i hi).mul continuous_const)).norm.pow 2).integrableOn_Icc
  have hφ : 0 < (h.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos h)
  have hnorm : (∑ χ ∈ Iχ, ‖gcoef F χ‖ ^ 2) ≤ (h.totient : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ h, ‖gcoef F χ‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = (h.totient : ℝ) * ∑ z : (ZMod h)ˣ, ‖F z‖ ^ 2 := sum_norm_sq_gcoef F
      _ ≤ (h.totient : ℝ) * ∑ _z : (ZMod h)ˣ, (1 : ℝ) ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => pow_le_pow_left₀ (norm_nonneg _) (hF z) 2) hφ.le
      _ = _ := by simp [nsmul_eq_mul, ZMod.card_units_eq_totient, pow_two]
  have hsum (β : ℝ) :
      (h.totient : ℝ) * ∑ a : (ZMod h)ˣ, ‖project (g β) a‖ ^ 2 =
        ∑ χ ∈ Iχ, ‖gcoef F χ‖ ^ 2 * v χ β := projected_character_identity I k (fun i => c i β) F
  have hlocal : (h.totient : ℝ) * (∫ β in R, ∑ a : (ZMod h)ˣ, ‖project (g β) a‖ ^ 2) ≤
      (h.totient : ℝ) ^ 2 * M := calc
    _ = ∫ β in R, ∑ χ ∈ Iχ, ‖gcoef F χ‖ ^ 2 * v χ β := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall hsum)
    _ ≤ ∑ χ ∈ Iχ, ‖gcoef F χ‖ ^ 2 * M := by
      rw [integral_finsetSum Iχ (fun χ _ => (hi χ).const_mul _)]
      refine sum_le_sum fun χ hχ => ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (htwist χ (mem_erase.mp hχ).1) (sq_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hnorm hM
  have hend : (∫ β in R, ∑ a : (ZMod h)ˣ, ‖project (g β) a‖ ^ 2) ≤ (h.totient : ℝ) * M := by
    apply (mul_le_mul_iff_right₀ hφ).mp
    simpa only [pow_two, mul_assoc] using hlocal
  have hlift (β : ℝ) :
      (∑ a : (ZMod q)ˣ, ‖project (fun v => g β (ZMod.unitsMap hh v)) a‖ ^ 2) =
        ((q.totient : ℝ) / h.totient) * ∑ a : (ZMod h)ˣ, ‖project (g β) a‖ ^ 2 := by
    simp_rw [project_unitsMap hh]
    rw [sum_pullback (ZMod.unitsMap hh) (ZMod.unitsMap_surjective hh)
      (fun a => ‖project (g β) a‖ ^ 2), ZMod.card_units_eq_totient, ZMod.card_units_eq_totient]
  change (∫ β in R, ∑ a : (ZMod q)ˣ, ‖project (fun v => g β (ZMod.unitsMap hh v)) a‖ ^ 2) ≤ _
  simp_rw [hlift]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hend (by positivity)).trans_eq ?_
  rw [← mul_assoc, div_mul_cancel₀ _ hφ.ne']

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellCharacters

/- DSOsc -/
section SourceDSOsc

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from MajorArcSqrtAuxOscillatory to compiler version 4.36.0 in namespace WangDS. -/

namespace WangDS

open Complex MeasureTheory Set
open scoped Interval

theorem majorArc_hasDerivAt_twist (β x : ℝ) :
    HasDerivAt (fun t : ℝ => e (t * β))
      ((((2 * Real.pi * β : ℝ) : ℂ) * I) * e (x * β)) x := by
  have he (t : ℝ) : Complex.exp (((2 * Real.pi * β * t : ℝ) : ℂ) * I) = e (t * β) := by
    unfold e
    push_cast
    congr 1
    ring
  have h := ((((hasDerivAt_id x).const_mul (2 * Real.pi * β)).ofReal_comp).mul_const I).cexp
  simpa only [id_eq, mul_one, he, mul_comm (e (x * β))] using h

theorem majorArc_continuous_twist (β : ℝ) : Continuous (fun t : ℝ => e (t * β)) :=
  continuous_iff_continuousAt.mpr fun t => (majorArc_hasDerivAt_twist β t).continuousAt

end WangDS

end SourceDSOsc
