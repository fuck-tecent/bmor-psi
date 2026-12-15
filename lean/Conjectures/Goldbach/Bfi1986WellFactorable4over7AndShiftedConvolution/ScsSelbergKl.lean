import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdAnalytic

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Selberg Kloosterman Identity (`ScsSelbergKl`).

Exports:
- `kloostermanSum_swap`, `kloostermanSum_neg_both`, `stdAddChar_crt`, `kloostermanSum_crt`,
  `kloostermanSum_prime_pow_vanish`, `kloostermanSum_prime_zero_unit`,
  `kloostermanSum_prime_pow_selberg`, `kloostermanSum_selberg`,
  and `kloostermanSum_selberg_scs` (matching `BilateralLocal.geomTerm`).
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped FourierTransform ComplexConjugate BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus
open Bfi47Spec.Watt

/-! ### 1. Selberg Kloosterman Identity (`kloostermanSum_selberg`) -/

/-- Inverse of `ZMod.unitOfCoprime` equals the `ZMod` ring inverse. -/
theorem coe_unitOfCoprime_inv {q : ℕ} [NeZero q] (a : ℕ) (h : a.Coprime q) :
    (↑(ZMod.unitOfCoprime a h)⁻¹ : ZMod q) = (a : ZMod q)⁻¹ := by
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr h
  have hmul : (a : ZMod q) * (a : ZMod q)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
  have h1 : (↑(ZMod.unitOfCoprime a h) : ZMod q) = (a : ZMod q) := ZMod.coe_unitOfCoprime a h
  calc (↑(ZMod.unitOfCoprime a h)⁻¹ : ZMod q)
      = (↑(ZMod.unitOfCoprime a h)⁻¹ : ZMod q) * ((a : ZMod q) * (a : ZMod q)⁻¹) := by rw [hmul, mul_one]
    _ = ((↑(ZMod.unitOfCoprime a h)⁻¹ : ZMod q) * (↑(ZMod.unitOfCoprime a h) : ZMod q)) * (a : ZMod q)⁻¹ := by
          rw [h1, mul_assoc]
    _ = (a : ZMod q)⁻¹ := by rw [Units.inv_mul, one_mul]

/-- Summand of Selberg's Kloosterman identity at divisor `d`. -/
def scsSelbergTerm (q : ℕ) [NeZero q] (k l : ℤ) (w : (ZMod q)ˣ) (d : ℕ) : ℂ :=
  if hd : d ∣ q ∧ 0 < d then
    have : NeZero (q / d) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hd.1) hd.2).ne'⟩
    (d : ℂ) * kloostermanSum (q / d)
      (((k / (d : ℤ)) * (l / (d : ℤ)) : ℤ) : ZMod (q / d))
      (ZMod.castHom (Nat.div_dvd_of_dvd hd.1) (ZMod (q / d)) (w : ZMod q))
  else 0

theorem scsSelbergTerm_of_dvd {q : ℕ} [NeZero q] {k l : ℤ} {w : (ZMod q)ˣ} {d : ℕ}
    (hdq : d ∣ q) (hd_pos : 0 < d) :
    have : NeZero (q / d) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hdq) hd_pos).ne'⟩
    scsSelbergTerm q k l w d =
      (d : ℂ) * kloostermanSum (q / d)
        (((k / (d : ℤ)) * (l / (d : ℤ)) : ℤ) : ZMod (q / d))
        (ZMod.castHom (Nat.div_dvd_of_dvd hdq) (ZMod (q / d)) (w : ZMod q)) := by
  unfold scsSelbergTerm
  simp only [hdq, hd_pos, and_self, ↓reduceDIte]

/-- Symmetry of Kloosterman sums `S(m, n; q) = S(n, m; q)` via `u ↦ u⁻¹`. -/
theorem kloostermanSum_swap {q : ℕ} [NeZero q] (m n : ZMod q) :
    kloostermanSum q m n = kloostermanSum q n m := by
  unfold kloostermanSum
  refine (Equiv.sum_comp (Equiv.inv (ZMod q)ˣ)
    (fun u : (ZMod q)ˣ => ZMod.stdAddChar (m * (u : ZMod q) + n * (↑u⁻¹ : ZMod q)))).symm.trans ?_
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Equiv.inv_apply, inv_inv]
  congr 1; ring

/-- Sign invariance `S(-m, -n; q) = S(m, n; q)` via `u ↦ -u`. -/
theorem kloostermanSum_neg_both {q : ℕ} [NeZero q] (m n : ZMod q) :
    kloostermanSum q (-m) (-n) = kloostermanSum q m n := by
  have h1 := kloostermanSum_transfer_unit q (-m) (-n) (-1 : (ZMod q)ˣ)
  simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, neg_neg] at h1
  have h2 : ((-1 : (ZMod q)ˣ) : ZMod q) * (-n) = n := by simp
  have h3 := kloostermanSum_transfer_unit q m n (-1 : (ZMod q)ˣ)
  -- Directly reindex `u ↦ (-1) * u`:
  unfold kloostermanSum
  refine (Equiv.sum_comp (Equiv.mulLeft (-1 : (ZMod q)ˣ))
    (fun u : (ZMod q)ˣ => ZMod.stdAddChar ((-m) * (u : ZMod q) + (-n) * (↑u⁻¹ : ZMod q)))).symm.trans ?_
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Equiv.coe_mulLeft, Units.val_mul, Units.val_neg, Units.val_one, mul_inv_rev, inv_neg, inv_one]
  congr 1; ring

/-- Additive character factorization under CRT (`q₁.Coprime q₂`). -/
theorem stdAddChar_crt {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] [NeZero (q₁ * q₂)]
    (hcop : q₁.Coprime q₂) (x : ZMod (q₁ * q₂)) :
    ZMod.stdAddChar x =
      ZMod.stdAddChar ((ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) x) * ((q₂ : ZMod q₁)⁻¹)) *
      ZMod.stdAddChar ((ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) x) * ((q₁ : ZMod q₂)⁻¹)) := by
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast NeZero.pos q₁
  have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast NeZero.pos q₂
  have hq1_C : (q₁ : ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos q₁).ne'
  have hq2_C : (q₂ : ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos q₂).ne'
  -- Bezout integers `a * q₂ + b * q₁ = 1`.
  have hbez : (Nat.gcd q₂ q₁ : ℤ) = (q₂ : ℤ) * Nat.gcdA q₂ q₁ + (q₁ : ℤ) * Nat.gcdB q₂ q₁ :=
    Nat.gcd_eq_gcd_ab q₂ q₁
  rw [hcop.symm.gcd_eq_one, Nat.cast_one] at hbez
  set a : ℤ := Nat.gcdA q₂ q₁
  set b : ℤ := Nat.gcdB q₂ q₁
  have ha_inv : ((a : ZMod q₁)) = (q₂ : ZMod q₁)⁻¹ := by
    have hunit : IsUnit (q₂ : ZMod q₁) := (ZMod.isUnit_iff_coprime q₂ q₁).mpr hcop.symm
    have hmul : (q₂ : ZMod q₁) * (a : ZMod q₁) = 1 := by
      have h1 := congrArg (fun t : ℤ => (t : ZMod q₁)) hbez.symm
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
        ZMod.natCast_self, zero_mul, add_zero] using h1
    calc (a : ZMod q₁) = (q₂ : ZMod q₁)⁻¹ * ((q₂ : ZMod q₁) * (a : ZMod q₁)) := by
          rw [← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul]
      _ = (q₂ : ZMod q₁)⁻¹ := by rw [hmul, mul_one]
  have hb_inv : ((b : ZMod q₂)) = (q₁ : ZMod q₂)⁻¹ := by
    have hunit : IsUnit (q₁ : ZMod q₂) := (ZMod.isUnit_iff_coprime q₁ q₂).mpr hcop
    have hmul : (q₁ : ZMod q₂) * (b : ZMod q₂) = 1 := by
      have h1 := congrArg (fun t : ℤ => (t : ZMod q₂)) hbez.symm
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
        ZMod.natCast_self, zero_mul, zero_add] using h1
    calc (b : ZMod q₂) = (q₁ : ZMod q₂)⁻¹ * ((q₁ : ZMod q₂) * (b : ZMod q₂)) := by
          rw [← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul]
      _ = (q₁ : ZMod q₂)⁻¹ := by rw [hmul, mul_one]
  set z : ℤ := (x.val : ℤ)
  have hx_eq : x = (z : ZMod (q₁ * q₂)) := by simp [z]
  have hx1_eq : ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) x = (z : ZMod q₁) := by
    rw [hx_eq]; simp
  have hx2_eq : ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) x = (z : ZMod q₂) := by
    rw [hx_eq]; simp
  rw [hx1_eq, hx2_eq, ← ha_inv, ← hb_inv, ← Int.cast_mul, ← Int.cast_mul, hx_eq]
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 1
  have hbezC : (1 : ℂ) = (q₂ : ℂ) * (a : ℂ) + (q₁ : ℂ) * (b : ℂ) := by exact_mod_cast hbez
  push_cast
  have hsplit : (z : ℂ) / ((q₁ : ℂ) * (q₂ : ℂ)) = (z : ℂ) * (a : ℂ) / (q₁ : ℂ) + (z : ℂ) * (b : ℂ) / (q₂ : ℂ) := by
    field_simp [hq1_C, hq2_C]
    calc (z : ℂ) = (z : ℂ) * 1 := (mul_one _).symm
      _ = (z : ℂ) * ((q₂ : ℂ) * (a : ℂ) + (q₁ : ℂ) * (b : ℂ)) := by rw [← hbezC]
      _ = _ := by ring
  calc 2 * (Real.pi : ℂ) * I * (z : ℂ) / ((q₁ : ℂ) * (q₂ : ℂ))
      = 2 * (Real.pi : ℂ) * I * ((z : ℂ) / ((q₁ : ℂ) * (q₂ : ℂ))) := by ring
    _ = 2 * (Real.pi : ℂ) * I * ((z : ℂ) * (a : ℂ) / (q₁ : ℂ) + (z : ℂ) * (b : ℂ) / (q₂ : ℂ)) := by rw [hsplit]
    _ = _ := by ring

/-- Exact CRT multiplicativity of Kloosterman sums for coprime moduli `q₁, q₂`. -/
theorem kloostermanSum_crt {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] [NeZero (q₁ * q₂)]
    (hcop : q₁.Coprime q₂) (m n : ZMod (q₁ * q₂)) :
    kloostermanSum (q₁ * q₂) m n =
      kloostermanSum q₁
        ((ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) m) * ((q₂ : ZMod q₁)⁻¹))
        ((ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) n) * ((q₂ : ZMod q₁)⁻¹)) *
      kloostermanSum q₂
        ((ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) m) * ((q₁ : ZMod q₂)⁻¹))
        ((ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) n) * ((q₁ : ZMod q₂)⁻¹)) := by
  let e : ZMod (q₁ * q₂) ≃+* ZMod q₁ × ZMod q₂ := ZMod.chineseRemainder hcop
  let eu : (ZMod (q₁ * q₂))ˣ ≃* (ZMod q₁)ˣ × (ZMod q₂)ˣ :=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  have he1 : ∀ x : ZMod (q₁ * q₂), (e x).1 = ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) x := fun x => by
    have hx : x = (x.val : ZMod (q₁ * q₂)) := (ZMod.natCast_zmod_val x).symm
    rw [hx, map_natCast, map_natCast]; rfl
  have he2 : ∀ x : ZMod (q₁ * q₂), (e x).2 = ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) x := fun x => by
    have hx : x = (x.val : ZMod (q₁ * q₂)) := (ZMod.natCast_zmod_val x).symm
    rw [hx, map_natCast, map_natCast]; rfl
  have heu1 : ∀ u : (ZMod (q₁ * q₂))ˣ, ((eu u).1 : ZMod q₁) = ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (u : ZMod (q₁ * q₂)) :=
    fun u => he1 (u : ZMod (q₁ * q₂))
  have heu2 : ∀ u : (ZMod (q₁ * q₂))ˣ, ((eu u).2 : ZMod q₂) = ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (u : ZMod (q₁ * q₂)) :=
    fun u => he2 (u : ZMod (q₁ * q₂))
  unfold kloostermanSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Equiv.sum_comp eu.toEquiv.symm _).symm.trans ?_
  have hprod_univ : (Finset.univ : Finset (ZMod q₁)ˣ) ×ˢ (Finset.univ : Finset (ZMod q₂)ˣ) = Finset.univ :=
    Finset.univ_product_univ
  rw [hprod_univ]
  refine Finset.sum_congr rfl fun p _ => ?_
  set u := eu.symm p
  have hp1 : (p.1 : ZMod q₁) = ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (u : ZMod (q₁ * q₂)) := by
    have : eu u = p := eu.apply_symm_apply p
    rw [← this]; exact heu1 u
  have hp2 : (p.2 : ZMod q₂) = ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (u : ZMod (q₁ * q₂)) := by
    have : eu u = p := eu.apply_symm_apply p
    rw [← this]; exact heu2 u
  have hp1_inv : (↑p.1⁻¹ : ZMod q₁) = ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (↑u⁻¹ : ZMod (q₁ * q₂)) := by
    have : eu (u⁻¹) = p⁻¹ := by rw [map_inv, eu.apply_symm_apply]
    have h1 := heu1 (u⁻¹); rw [this] at h1; exact h1
  have hp2_inv : (↑p.2⁻¹ : ZMod q₂) = ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (↑u⁻¹ : ZMod (q₁ * q₂)) := by
    have : eu (u⁻¹) = p⁻¹ := by rw [map_inv, eu.apply_symm_apply]
    have h2 := heu2 (u⁻¹); rw [this] at h2; exact h2
  change ZMod.stdAddChar (m * (u : ZMod (q₁ * q₂)) + n * (↑u⁻¹ : ZMod (q₁ * q₂))) = _
  rw [stdAddChar_crt hcop]
  simp only [map_add, map_mul, ← hp1, ← hp2, ← hp1_inv, ← hp2_inv]
  congr 2 <;> ring

/-- Vanishing of `S(p * m, w; p^e)` for prime `p`, `e ≥ 2`, and `w ∈ (ZMod (p^e))ˣ`. -/
theorem kloostermanSum_prime_pow_vanish {p e : ℕ} (hp : Nat.Prime p) (he : 2 ≤ e)
    [NeZero (p ^ e)] (m : ℤ) (w : (ZMod (p ^ e))ˣ) :
    kloostermanSum (p ^ e) (((p : ℤ) * m : ℤ) : ZMod (p ^ e)) (w : ZMod (p ^ e)) = 0 := by
  have hp_pos : 0 < p := hp.pos
  have : NeZero (p ^ (e - 1)) := ⟨(pow_pos hp_pos _).ne'⟩
  have hdvd : p ^ (e - 1) ∣ p ^ e := pow_dvd_pow p (Nat.sub_le e 1)
  have hpe_eq : p * p ^ (e - 1) = p ^ e := by
    conv_rhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
  let φ_r : ZMod (p ^ e) →+* ZMod (p ^ (e - 1)) := ZMod.castHom hdvd (ZMod (p ^ (e - 1)))
  let φ_u : (ZMod (p ^ e))ˣ →* (ZMod (p ^ (e - 1)))ˣ := Units.map φ_r.toMonoidHom
  have hsurj : Function.Surjective φ_u := ZMod.unitsMap_surjective hdvd
  -- Construct the exact `p`-element kernel subgroup `t ↦ 1 + p^(e-1) * t` (`t : Fin p`)!
  have hsq_zero : ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow p (by omega)
  let shift (t : Fin p) : (ZMod (p ^ e))ˣ :=
    { val := 1 + ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) * (t.val : ZMod (p ^ e))
      inv := 1 - ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) * (t.val : ZMod (p ^ e))
      val_inv := by
        calc (1 + ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) * (t.val : ZMod (p ^ e))) *
              (1 - ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) * (t.val : ZMod (p ^ e)))
            = 1 - ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) ^ 2 * (t.val : ZMod (p ^ e)) ^ 2 := by ring
          _ = 1 := by rw [hsq_zero, zero_mul, sub_zero]
      inv_val := by
        calc (1 - ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) * (t.val : ZMod (p ^ e))) *
              (1 + ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) * (t.val : ZMod (p ^ e)))
            = 1 - ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) ^ 2 * (t.val : ZMod (p ^ e)) ^ 2 := by ring
          _ = 1 := by rw [hsq_zero, zero_mul, sub_zero] }
  have hshift_ker : ∀ t : Fin p, φ_u (shift t) = 1 := fun t => by
    apply Units.ext
    change φ_r (1 + ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) * (t.val : ZMod (p ^ e))) = 1
    simp only [φ_r, map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
  have hshift_inj : Function.Injective shift := fun t₁ t₂ heq => by
    have hval := congrArg Units.val heq
    dsimp only [shift] at hval
    have hsub : ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) * ((t₁.val : ZMod (p ^ e)) - (t₂.val : ZMod (p ^ e))) = 0 := by
      linear_combination hval
    have hdvd_z : ((p ^ e : ℕ) : ℤ) ∣ ((p ^ (e - 1) : ℕ) : ℤ) * ((t₁.val : ℤ) - (t₂.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_sub] using hsub
    have hdvd_p : (p : ℤ) ∣ (t₁.val : ℤ) - (t₂.val : ℤ) := by
      have h1 : ((p ^ e : ℕ) : ℤ) = ((p ^ (e - 1) : ℕ) : ℤ) * (p : ℤ) := by
        exact_mod_cast (mul_comm p (p ^ (e - 1)) ▸ hpe_eq).symm
      rw [h1] at hdvd_z
      exact (mul_dvd_mul_iff_left (by positivity : ((p ^ (e - 1) : ℕ) : ℤ) ≠ 0)).mp hdvd_z
    rcases hdvd_p with ⟨c, hc⟩
    have ht1 : (t₁.val : ℤ) < p := by exact_mod_cast t₁.isLt
    have ht2 : (t₂.val : ℤ) < p := by exact_mod_cast t₂.isLt
    have hc0 : c = 0 := by nlinarith
    rw [hc0, mul_zero] at hc
    have hteq : (t₁.val : ℤ) = (t₂.val : ℤ) := by linarith
    exact Fin.ext (by exact_mod_cast hteq)
  -- Group `kloostermanSum` by fibers of `φ_u`, and show every fiber sum vanishes!
  unfold kloostermanSum
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (ZMod (p ^ e))ˣ))
    (t := (Finset.univ : Finset (ZMod (p ^ (e - 1)))ˣ)) (g := φ_u) (fun _ _ => Finset.mem_univ _)
    (f := fun u => ZMod.stdAddChar ((((p : ℤ) * m : ℤ) : ZMod (p ^ e)) * (u : ZMod (p ^ e)) +
      (w : ZMod (p ^ e)) * (↑u⁻¹ : ZMod (p ^ e))))).symm
  rw [hfib]
  refine Finset.sum_eq_zero fun v _ => ?_
  obtain ⟨u₀, rfl⟩ := hsurj v
  -- Biject the fiber `{u | φ_u u = φ_u u₀}` with `Fin p` via `t ↦ u₀ * shift t`!
  have hcard_fib : (Finset.univ.filter (fun u : (ZMod (p ^ e))ˣ => φ_u u = φ_u u₀)).card = p := by
    have hcard_eq : (Finset.univ.filter (fun u : (ZMod (p ^ e))ˣ => φ_u u = φ_u u₀)).card =
        (Finset.univ.filter (fun u : (ZMod (p ^ e))ˣ => φ_u u = 1)).card := by
      refine Finset.card_bij (fun u _ => u * u₀⁻¹) (fun u hu => ?_) (fun a _ b _ h => mul_right_cancel h) (fun k hk => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; rw [map_mul, map_inv, hu, mul_inv_cancel]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨k * u₀, by simp [map_mul, hk], by simp⟩
    have htot : Fintype.card (ZMod (p ^ e))ˣ =
        Fintype.card (ZMod (p ^ (e - 1)))ˣ * (Finset.univ.filter (fun u : (ZMod (p ^ e))ˣ => φ_u u = 1)).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ZMod (p ^ e))ˣ))
        (t := (Finset.univ : Finset (ZMod (p ^ (e - 1)))ˣ)) (f := φ_u) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ] at h1; rw [h1]
      have hconst : ∀ y ∈ (Finset.univ : Finset (ZMod (p ^ (e - 1)))ˣ),
          (Finset.univ.filter (fun u => φ_u u = y)).card =
            (Finset.univ.filter (fun u => φ_u u = 1)).card := fun y _ => by
        obtain ⟨uy, rfl⟩ := hsurj y
        refine Finset.card_bij (fun u _ => u * uy⁻¹) (fun u hu => ?_) (fun a _ b _ h => mul_right_cancel h) (fun k hk => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; rw [map_mul, map_inv, hu, mul_inv_cancel]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨k * uy, by simp [map_mul, hk], by simp⟩
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at htot
    have hphi_eq : Nat.totient (p ^ e) = Nat.totient (p ^ (e - 1)) * p := by
      rw [Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp (by omega)]
      have he2 : e - 1 = (e - 1 - 1) + 1 := by omega
      conv_lhs => rw [he2, pow_succ]
      ring
    rw [hcard_eq]
    have hpos : 0 < Nat.totient (p ^ (e - 1)) := Nat.totient_pos.mpr (pow_pos hp_pos _)
    nlinarith
  have hfib_eq : Finset.univ.filter (fun u : (ZMod (p ^ e))ˣ => φ_u u = φ_u u₀) =
      Finset.univ.image (fun t : Fin p => u₀ * shift t) := by
    symm; refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hshift_ker, mul_one]
    · rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => hshift_inj (mul_left_cancel h)),
        Finset.card_fin, hcard_fib]
  rw [hfib_eq, Finset.sum_image (fun t₁ _ t₂ _ h => hshift_inj (mul_left_cancel h))]
  -- Factor out the `t`-independent phase and evaluate the geometric sum over `Fin p`!
  set c_val : ℕ := ((w : ZMod (p ^ e)) * (↑u₀⁻¹ : ZMod (p ^ e))).val
  have hp_not_dvd : ¬ (p ∣ c_val) := by
    have hunit : IsUnit ((w : ZMod (p ^ e)) * (↑u₀⁻¹ : ZMod (p ^ e))) := (w * u₀⁻¹).isUnit
    have hcop : c_val.Coprime (p ^ e) := by
      have := (ZMod.isUnit_iff_coprime c_val (p ^ e)).mp (by simpa only [c_val, ZMod.natCast_zmod_val] using hunit)
      exact this
    intro hd
    have h1 : p ∣ Nat.gcd c_val (p ^ e) := Nat.dvd_gcd hd (dvd_pow_self p (by omega))
    rw [hcop.gcd_eq_one] at h1; exact hp.not_dvd_one h1
  let ζ : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * I * ((c_val : ℂ) / (p : ℂ)))
  have hterm : ∀ t : Fin p,
      ZMod.stdAddChar ((((p : ℤ) * m : ℤ) : ZMod (p ^ e)) * ((u₀ * shift t : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) +
        (w : ZMod (p ^ e)) * (↑(u₀ * shift t)⁻¹ : ZMod (p ^ e))) =
      ZMod.stdAddChar ((((p : ℤ) * m : ℤ) : ZMod (p ^ e)) * (u₀ : ZMod (p ^ e)) +
        (w : ZMod (p ^ e)) * (↑u₀⁻¹ : ZMod (p ^ e))) * ζ ^ t.val := fun t => by
    have hpm_kill : (((p : ℤ) * m : ℤ) : ZMod (p ^ e)) * ((u₀ * shift t : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) =
        (((p : ℤ) * m : ℤ) : ZMod (p ^ e)) * (u₀ : ZMod (p ^ e)) := by
      simp only [Units.val_mul, shift, Int.cast_mul, Int.cast_natCast]
      have hpe0' : (p : ZMod (p ^ e)) * ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) = 0 := by
        rw [← Nat.cast_mul, hpe_eq, ZMod.natCast_self]
      calc (p : ZMod (p ^ e)) * (m : ZMod (p ^ e)) * ((u₀ : ZMod (p ^ e)) * (1 + ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) * (t.val : ZMod (p ^ e))))
          = (p : ZMod (p ^ e)) * (m : ZMod (p ^ e)) * (u₀ : ZMod (p ^ e)) +
            ((p : ZMod (p ^ e)) * ((p ^ (e - 1) : ℕ) : ZMod (p ^ e))) * ((m : ZMod (p ^ e)) * (u₀ : ZMod (p ^ e)) * (t.val : ZMod (p ^ e))) := by ring
        _ = (p : ZMod (p ^ e)) * (m : ZMod (p ^ e)) * (u₀ : ZMod (p ^ e)) := by
            rw [hpe0', zero_mul, add_zero]
    have hwinv : (w : ZMod (p ^ e)) * (↑(u₀ * shift t)⁻¹ : ZMod (p ^ e)) =
        (w : ZMod (p ^ e)) * (↑u₀⁻¹ : ZMod (p ^ e)) +
        (-(((p ^ (e - 1) : ℕ) * (c_val * t.val) : ℕ) : ZMod (p ^ e))) := by
      have hc_eq : (c_val : ZMod (p ^ e)) = (w : ZMod (p ^ e)) * (↑u₀⁻¹ : ZMod (p ^ e)) :=
        ZMod.natCast_zmod_val _
      rw [mul_inv_rev, Units.val_mul]
      change (w : ZMod (p ^ e)) * ((1 - ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) * (t.val : ZMod (p ^ e))) * (↑u₀⁻¹ : ZMod (p ^ e))) = _
      push_cast; rw [hc_eq]; ring
    rw [hpm_kill, hwinv, ← add_assoc, AddChar.map_add_eq_mul]
    congr 1
    rw [← Int.cast_natCast, ← Int.cast_neg, ZMod.stdAddChar_coe]
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]
    congr 1
    have hpeC : ((p : ℂ) ^ e) = (p : ℂ) * ((p : ℂ) ^ (e - 1)) := by exact_mod_cast hpe_eq.symm
    have hp_C : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    have hpe1_C : ((p : ℂ) ^ (e - 1)) ≠ 0 := by exact_mod_cast (pow_pos hp_pos (e - 1)).ne'
    push_cast; rw [hpeC]; field_simp [hp_C, hpe1_C]
  rw [Finset.sum_congr rfl fun t _ => hterm t, ← Finset.mul_sum]
  suffices hζ_sum : (∑ t : Fin p, ζ ^ t.val) = 0 by rw [hζ_sum, mul_zero]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have hpi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have heq_c : -((c_val : ℂ) / (p : ℂ)) = (k : ℂ) := by
      apply mul_left_cancel₀ hpi_ne
      calc 2 * (Real.pi : ℂ) * I * (-((c_val : ℂ) / (p : ℂ)))
          = -2 * (Real.pi : ℂ) * I * ((c_val : ℂ) / (p : ℂ)) := by ring
        _ = (k : ℂ) * (2 * (Real.pi : ℂ) * I) := hk
        _ = 2 * (Real.pi : ℂ) * I * (k : ℂ) := by ring
    have hp_C : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    have hkc : -(c_val : ℂ) = (k : ℂ) * (p : ℂ) := by
      rw [← heq_c]; field_simp [hp_C]
    have hkz : -(c_val : ℤ) = k * (p : ℤ) := by exact_mod_cast hkc
    have hd : (p : ℤ) ∣ (c_val : ℤ) := ⟨-k, by linarith⟩
    exact hp_not_dvd (Int.natCast_dvd_natCast.mp hd)
  have hζ_pow : ζ ^ p = 1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]
    have hp_C : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    have he : (p : ℂ) * (-2 * (Real.pi : ℂ) * I * ((c_val : ℂ) / (p : ℂ))) =
        ((-c_val : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
      push_cast; field_simp [hp_C]
    rw [he]; exact Complex.exp_int_mul_two_pi_mul_I (-c_val : ℤ)
  have hgeom : (ζ - 1) * (∑ t : Fin p, ζ ^ t.val) = ζ ^ p - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun n => ζ ^ n), mul_comm]
    exact geom_sum_mul ζ p
  rw [hζ_pow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne1)

/-- For prime `p` and `w ∈ (ZMod p)ˣ`, `S(0, w; p) = -1`. -/
theorem kloostermanSum_prime_zero_unit {p : ℕ} (hp : Nat.Prime p) [NeZero p] (w : (ZMod p)ˣ) :
    kloostermanSum p 0 (w : ZMod p) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold kloostermanSum
  have hrew : (∑ u : (ZMod p)ˣ, ZMod.stdAddChar ((0 : ZMod p) * (u : ZMod p) + (w : ZMod p) * (↑u⁻¹ : ZMod p))) =
      ∑ u : (ZMod p)ˣ, ZMod.stdAddChar (u : ZMod p) := by
    refine (Equiv.sum_comp ((Equiv.inv (ZMod p)ˣ).trans (Equiv.mulLeft w)) _).symm.trans ?_
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [zero_mul, zero_add, Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft,
      mul_inv_rev, inv_inv, Units.val_mul]
    congr 1; calc (w : ZMod p) * ((u : ZMod p) * (↑w⁻¹ : ZMod p)) = ((w : ZMod p) * (↑w⁻¹ : ZMod p)) * (u : ZMod p) := by ring
      _ = (u : ZMod p) := by rw [Units.mul_inv, one_mul]
  rw [hrew]
  -- Sum over all `x : ZMod p` is `0`, and `x = 0` contributes `1`, so units sum to `-1`!
  have hall : (∑ x : ZMod p, ZMod.stdAddChar x) = 0 := by
    let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * I / (p : ℂ))
    have hsum_eq : (∑ x : ZMod p, ZMod.stdAddChar x) = ∑ k ∈ Finset.range p, ζ ^ k := by
      refine Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
        (fun x₁ _ x₂ _ h => ZMod.val_injective p h)
        (fun k hk => ⟨(k : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun x _ => ?_)
      conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast, ZMod.stdAddChar_coe]
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hsum_eq]
    have hp_C : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1; rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hpi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have h2 : (1 : ℂ) = (k : ℂ) * (p : ℂ) := by
        apply mul_left_cancel₀ hpi_ne
        have : 2 * (Real.pi : ℂ) * I / (p : ℂ) * (p : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * I) * (p : ℂ) :=
          congrArg (· * (p : ℂ)) hk
        rw [div_mul_cancel₀ _ hp_C] at this
        calc 2 * (Real.pi : ℂ) * I * 1 = 2 * (Real.pi : ℂ) * I := mul_one _
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * I) * (p : ℂ) := this
          _ = 2 * (Real.pi : ℂ) * I * ((k : ℂ) * (p : ℂ)) := by ring
      have h2z : (1 : ℤ) = k * (p : ℤ) := by exact_mod_cast h2
      have hd : (p : ℤ) ∣ 1 := ⟨k, by linarith⟩
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)
    have hζ_pow : ζ ^ p = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]
      have he : (p : ℂ) * (2 * (Real.pi : ℂ) * I / (p : ℂ)) = ((1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
        push_cast; field_simp [hp_C]
      rw [he]; exact Complex.exp_int_mul_two_pi_mul_I 1
    have hgeom : (∑ k ∈ Finset.range p, ζ ^ k) * (ζ - 1) = ζ ^ p - 1 := geom_sum_mul ζ p
    rw [hζ_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
  have hsplit : (∑ x : ZMod p, ZMod.stdAddChar x) = ZMod.stdAddChar (0 : ZMod p) + ∑ u : (ZMod p)ˣ, ZMod.stdAddChar (u : ZMod p) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    congr 1
    symm
    refine Finset.sum_bij (fun u _ => (u : ZMod p))
      (fun u _ => Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
      (fun u₁ _ u₂ _ h => Units.ext h)
      (fun x hx => ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [AddChar.map_zero_eq_one] at hsplit
  linear_combination hall - hsplit

/-- Selberg's Kloosterman identity for prime powers `q = p^e`. -/
theorem kloostermanSum_prime_pow_selberg {p : ℕ} (hp : Nat.Prime p) [NeZero p] :
    ∀ (e : ℕ) (k l : ℤ) (w : (ZMod (p ^ e))ˣ),
      kloostermanSum (p ^ e) (k : ZMod (p ^ e)) ((l : ZMod (p ^ e)) * (w : ZMod (p ^ e))) =
        ∑ d ∈ (Nat.gcd (Nat.gcd k.natAbs l.natAbs) (p ^ e)).divisors,
          scsSelbergTerm (p ^ e) k l w d := by
  intro e
  induction e with
  | zero =>
    intro k l w
    have h1 : (Nat.gcd (Nat.gcd k.natAbs l.natAbs) (p ^ 0)).divisors = {1} := by simp
    rw [h1, Finset.sum_singleton, scsSelbergTerm_of_dvd (one_dvd _) Nat.one_pos]
    simp only [Nat.cast_one, Int.ediv_one, Nat.div_one, one_mul]
    have hgen : ∀ (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] (h1 : M₁ = 1) (h2 : M₂ = 1) (a b : ZMod M₁) (c d' : ZMod M₂),
        kloostermanSum M₁ a b = kloostermanSum M₂ c d' := by
      intro M₁ M₂ _ _ h1 h2 a b c d'; subst h1; subst h2; unfold kloostermanSum
      exact Finset.sum_congr rfl fun u _ => congrArg ZMod.stdAddChar (Subsingleton.elim _ _)
    have : NeZero (p ^ 0 / 1) := by rw [Nat.div_one]; infer_instance
    exact hgen (p ^ 0) (p ^ 0 / 1) (pow_zero p) (by rw [Nat.div_one, pow_zero]) _ _ _ _
  | succ e ih =>
    intro k l w
    by_cases hboth : p ∣ k.natAbs ∧ p ∣ l.natAbs
    · -- Both `p ∣ k` and `p ∣ l`:
      have hpk : (p : ℤ) ∣ k := Int.natCast_dvd.mpr hboth.1
      have hpl : (p : ℤ) ∣ l := Int.natCast_dvd.mpr hboth.2
      rcases hpk with ⟨k₁, rfl⟩
      rcases hpl with ⟨l₁, rfl⟩
      cases e with
      | zero =>
        -- `q = p^1 = p`, `k = p * k₁`, `l = p * l₁`: LHS = `p - 1`, RHS = `S(0, w; p) + p * S(k₁*l₁, w; 1) = -1 + p`!
        have hgcd : Nat.gcd (Nat.gcd ((p : ℤ) * k₁).natAbs ((p : ℤ) * l₁).natAbs) (p ^ 1) = p := by
          rw [pow_one]
          refine Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
            (Nat.dvd_gcd (Nat.dvd_gcd (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_right _ _)
              (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_right _ _)) dvd_rfl)
        have hLHS : kloostermanSum (p ^ 1) ((((p : ℤ) * k₁ : ℤ) : ZMod (p ^ 1)))
            ((((p : ℤ) * l₁ : ℤ) : ZMod (p ^ 1)) * (w : ZMod (p ^ 1))) = (p : ℂ) - 1 := by
          have h0 : (((p : ℤ) * k₁ : ℤ) : ZMod (p ^ 1)) = 0 := by
            rw [pow_one]; push_cast; simp
          have h0' : (((p : ℤ) * l₁ : ℤ) : ZMod (p ^ 1)) = 0 := by
            rw [pow_one]; push_cast; simp
          rw [h0, h0', zero_mul]
          unfold kloostermanSum
          simp only [zero_mul, add_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            ZMod.card_units_eq_totient, pow_one, Nat.totient_prime hp]
          rw [Nat.cast_sub hp.pos]; norm_num
        change kloostermanSum (p ^ 1) ((((p : ℤ) * k₁ : ℤ) : ZMod (p ^ 1)))
            ((((p : ℤ) * l₁ : ℤ) : ZMod (p ^ 1)) * (w : ZMod (p ^ 1))) =
          ∑ d ∈ (Nat.gcd (Nat.gcd ((p : ℤ) * k₁).natAbs ((p : ℤ) * l₁).natAbs) (p ^ 1)).divisors,
            scsSelbergTerm (p ^ 1) ((p : ℤ) * k₁) ((p : ℤ) * l₁) w d
        rw [hLHS]
        have hdivs : (Nat.gcd (Nat.gcd ((p : ℤ) * k₁).natAbs ((p : ℤ) * l₁).natAbs) (p ^ 1)).divisors = {1, p} := by
          rw [hgcd, hp.divisors]
        -- Rewrite RHS explicitly over `{1, p}`!
        have h1ne : (1 : ℕ) ≠ p := hp.ne_one.symm
        have hRHS : (∑ d ∈ (Nat.gcd (Nat.gcd ((p : ℤ) * k₁).natAbs ((p : ℤ) * l₁).natAbs) (p ^ 1)).divisors,
              scsSelbergTerm (p ^ 1) ((p : ℤ) * k₁) ((p : ℤ) * l₁) w d) =
            (-1 : ℂ) + (p : ℂ) := by
          rw [hdivs, Finset.sum_pair h1ne]
          congr 1
          · rw [scsSelbergTerm_of_dvd (one_dvd _) Nat.one_pos]
            have : NeZero (p ^ 1 / 1) := by rw [Nat.div_one]; infer_instance
            have h1eq : p ^ 1 / 1 = p := by rw [Nat.div_one, pow_one]
            have hkl_eq : kloostermanSum (p ^ 1 / 1)
                (((((p : ℤ) * k₁) / (1 : ℤ)) * (((p : ℤ) * l₁) / (1 : ℤ)) : ℤ) : ZMod (p ^ 1 / 1))
                (ZMod.castHom (Nat.div_dvd_of_dvd (one_dvd (p ^ 1))) (ZMod (p ^ 1 / 1)) (w : ZMod (p ^ 1))) = -1 := by
              have h0_eq : (((((p : ℤ) * k₁) / (1 : ℤ)) * (((p : ℤ) * l₁) / (1 : ℤ)) : ℤ) : ZMod (p ^ 1 / 1)) = 0 := by
                rw [Int.ediv_one, Int.ediv_one, Nat.div_one, pow_one]; push_cast; simp
              rw [h0_eq]
              have hgen : ∀ (M : ℕ) [NeZero M] (hM : M = p ^ 1) (hdv : M ∣ p ^ 1),
                  kloostermanSum M 0 (ZMod.castHom hdv (ZMod M) (w : ZMod (p ^ 1))) =
                  kloostermanSum (p ^ 1) 0 (w : ZMod (p ^ 1)) := by
                intro M _ hM hdv; subst hM; simp
              rw [hgen (p ^ 1 / 1) (Nat.div_one _) _]
              have hgen2 : ∀ (M : ℕ) [NeZero M] (hM : M = p) (u : (ZMod M)ˣ),
                  kloostermanSum M 0 (u : ZMod M) = -1 := by
                intro M _ hM u; subst hM; exact kloostermanSum_prime_zero_unit hp u
              exact hgen2 (p ^ 1) (pow_one p) w
            rw [Nat.cast_one, one_mul, Nat.cast_one, hkl_eq]
          · rw [scsSelbergTerm_of_dvd (by rw [pow_one]) hp.pos]
            have hpp : p ^ 1 / p = 1 := by rw [pow_one, Nat.div_self hp.pos]
            have : NeZero (p ^ 1 / p) := by rw [hpp]; infer_instance
            have hkl1 : kloostermanSum (p ^ 1 / p)
                (((((p : ℤ) * k₁) / (p : ℤ)) * (((p : ℤ) * l₁) / (p : ℤ)) : ℤ) : ZMod (p ^ 1 / p))
                (ZMod.castHom (Nat.div_dvd_of_dvd (by rw [pow_one])) (ZMod (p ^ 1 / p)) (w : ZMod (p ^ 1))) = 1 := by
              unfold kloostermanSum
              have hcard1 : Fintype.card (ZMod (p ^ 1 / p))ˣ = 1 := by
                rw [ZMod.card_units_eq_totient, hpp]; decide
              have hzero : ∀ u : (ZMod (p ^ 1 / p))ˣ, ZMod.stdAddChar
                  ((((((p : ℤ) * k₁) / (p : ℤ)) * (((p : ℤ) * l₁) / (p : ℤ)) : ℤ) : ZMod (p ^ 1 / p)) * (u : ZMod (p ^ 1 / p)) +
                    (ZMod.castHom (Nat.div_dvd_of_dvd (by rw [pow_one])) (ZMod (p ^ 1 / p)) (w : ZMod (p ^ 1))) * (↑u⁻¹ : ZMod (p ^ 1 / p))) = 1 := fun u => by
                have hsub : Subsingleton (ZMod (p ^ 1 / p)) := by rw [hpp]; infer_instance
                have harg : ((((((p : ℤ) * k₁) / (p : ℤ)) * (((p : ℤ) * l₁) / (p : ℤ)) : ℤ) : ZMod (p ^ 1 / p)) * (u : ZMod (p ^ 1 / p)) +
                    (ZMod.castHom (Nat.div_dvd_of_dvd (by rw [pow_one])) (ZMod (p ^ 1 / p)) (w : ZMod (p ^ 1))) * (↑u⁻¹ : ZMod (p ^ 1 / p))) = 0 :=
                  Subsingleton.elim _ _
                rw [harg, AddChar.map_zero_eq_one]
              rw [Finset.sum_congr rfl fun u _ => hzero u, Finset.sum_const, Finset.card_univ, hcard1, one_nsmul]
            rw [hkl1, mul_one]
        rw [hRHS]; ring
      | succ e' =>
        -- `q = p^(e'+2)` (`e'+2 ≥ 2`): LHS = `p * S(k₁, l₁ * w; p^(e'+1))` by `kloostermanSum_mul_common`,
        -- and on RHS `d = 1` vanishes by `kloostermanSum_prime_pow_vanish` while `d = p * d'` gives `p * IH`!
        have : NeZero (p ^ (e' + 1)) := ⟨(pow_pos hp.pos (e' + 1)).ne'⟩
        have : NeZero (p * p ^ (e' + 1)) := ⟨(mul_pos hp.pos (pow_pos hp.pos (e' + 1))).ne'⟩
        have hpe_eq : p * p ^ (e' + 1) = p ^ (e' + 2) := (pow_succ' p (e' + 1)).symm
        have hdvd1 : p ^ (e' + 1) ∣ p ^ (e' + 2) := pow_dvd_pow p (Nat.le_succ _)
        let w' : (ZMod (p ^ (e' + 1)))ˣ := Units.map (ZMod.castHom hdvd1 (ZMod (p ^ (e' + 1)))).toMonoidHom w
        have hLHS_red : kloostermanSum (p ^ (e' + 2))
            ((((p : ℤ) * k₁ : ℤ) : ZMod (p ^ (e' + 2))))
            ((((p : ℤ) * l₁ : ℤ) : ZMod (p ^ (e' + 2))) * (w : ZMod (p ^ (e' + 2)))) =
            (p : ℂ) * kloostermanSum (p ^ (e' + 1)) (k₁ : ZMod (p ^ (e' + 1)))
              ((l₁ : ZMod (p ^ (e' + 1))) * (w' : ZMod (p ^ (e' + 1)))) := by
          set w_int : ℤ := ((w : ZMod (p ^ (e' + 2))).val : ℤ)
          have hw_eq : (w : ZMod (p ^ (e' + 2))) = (w_int : ZMod (p ^ (e' + 2))) := by simp [w_int]
          have hw'_eq : (w' : ZMod (p ^ (e' + 1))) = (w_int : ZMod (p ^ (e' + 1))) := by
            change ZMod.castHom hdvd1 (ZMod (p ^ (e' + 1))) (w : ZMod (p ^ (e' + 2))) = _
            rw [hw_eq]; simp
          have hmul_b : (((p : ℤ) * l₁ : ℤ) : ZMod (p ^ (e' + 2))) * (w : ZMod (p ^ (e' + 2))) =
              (((p : ℤ) * (l₁ * w_int) : ℤ) : ZMod (p ^ (e' + 2))) := by rw [hw_eq]; push_cast; ring
          have hmul_b' : (l₁ : ZMod (p ^ (e' + 1))) * (w' : ZMod (p ^ (e' + 1))) =
              ((l₁ * w_int : ℤ) : ZMod (p ^ (e' + 1))) := by rw [hw'_eq]; push_cast; rfl
          rw [hmul_b, hmul_b']
          have hmc := kloostermanSum_mul_common (d_s := p) (N := p ^ (e' + 1)) hp.pos k₁ (l₁ * w_int)
          have htot : (Nat.totient (p * p ^ (e' + 1)) : ℝ) / (Nat.totient (p ^ (e' + 1)) : ℝ) = (p : ℝ) := by
            rw [hpe_eq, Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp (by omega)]
            simp only [show e' + 2 - 1 = e' + 1 by omega, show e' + 1 - 1 = e' by omega]
            have hne : ((p ^ e' * (p - 1) : ℕ) : ℝ) ≠ 0 := by
              have : 0 < p ^ e' * (p - 1) := Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)
              exact_mod_cast this.ne'
            have hpow : ((p ^ (e' + 1) * (p - 1) : ℕ) : ℝ) = (p : ℝ) * ((p ^ e' * (p - 1) : ℕ) : ℝ) := by
              push_cast; rw [pow_succ]; ring
            rw [hpow, mul_div_cancel_right₀ _ hne]
          have htotC : (((Nat.totient (p * p ^ (e' + 1)) : ℝ) : ℂ) / ((Nat.totient (p ^ (e' + 1)) : ℝ) : ℂ)) = (p : ℂ) := by
            exact_mod_cast htot
          rw [htotC] at hmc
          have heq_mod : ∀ (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] (hN : N₁ = N₂) (a b : ℤ),
              kloostermanSum N₁ (a : ZMod N₁) (b : ZMod N₁) = kloostermanSum N₂ (a : ZMod N₂) (b : ZMod N₂) := by
            intro N₁ N₂ _ _ hN a b; subst hN; rfl
          rw [← heq_mod (p * p ^ (e' + 1)) (p ^ (e' + 2)) hpe_eq]
          exact hmc
        change kloostermanSum (p ^ (e' + 2)) ((((p : ℤ) * k₁ : ℤ) : ZMod (p ^ (e' + 2))))
            ((((p : ℤ) * l₁ : ℤ) : ZMod (p ^ (e' + 2))) * (w : ZMod (p ^ (e' + 2)))) =
          ∑ d ∈ (Nat.gcd (Nat.gcd ((p : ℤ) * k₁).natAbs ((p : ℤ) * l₁).natAbs) (p ^ (e' + 2))).divisors,
            scsSelbergTerm (p ^ (e' + 2)) ((p : ℤ) * k₁) ((p : ℤ) * l₁) w d
        rw [hLHS_red, ih k₁ l₁ w', Finset.mul_sum]
        -- Split RHS divisors into `d = 1` (vanishes!) and `d = p * d'` (`d' ∣ gcd(k₁, l₁, p^(e'+1))`)!
        set G_big := Nat.gcd (Nat.gcd ((p : ℤ) * k₁).natAbs ((p : ℤ) * l₁).natAbs) (p ^ (e' + 2))
        set G_sm := Nat.gcd (Nat.gcd k₁.natAbs l₁.natAbs) (p ^ (e' + 1))
        have hG_eq : G_big = p * G_sm := by
          dsimp only [G_big, G_sm]
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, ← hpe_eq,
            Nat.gcd_mul_left, Nat.gcd_mul_left]
        have h1_mem : 1 ∈ G_big.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by
          rw [hG_eq]; exact (mul_pos hp.pos (Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos _))).ne'⟩
        rw [← Finset.add_sum_erase _ _ h1_mem]
        have hd1_zero : scsSelbergTerm (p ^ (e' + 2)) ((p : ℤ) * k₁) ((p : ℤ) * l₁) w 1 = 0 := by
          rw [scsSelbergTerm_of_dvd (one_dvd _) Nat.one_pos]
          rw [Nat.cast_one, one_mul, Nat.cast_one, Int.ediv_one, Int.ediv_one]
          have : NeZero (p ^ (e' + 2) / 1) := by rw [Nat.div_one]; infer_instance
          have hgen : ∀ (M : ℕ) [NeZero M] (hM : M = p ^ (e' + 2)) (hdv : M ∣ p ^ (e' + 2)) (m : ℤ),
              kloostermanSum M (m : ZMod M) (ZMod.castHom hdv (ZMod M) (w : ZMod (p ^ (e' + 2)))) =
              kloostermanSum (p ^ (e' + 2)) (m : ZMod (p ^ (e' + 2))) (w : ZMod (p ^ (e' + 2))) := by
            intro M _ hM hdv m; subst hM; simp
          rw [hgen (p ^ (e' + 2) / 1) (Nat.div_one _) _ _,
            show (p : ℤ) * k₁ * ((p : ℤ) * l₁) = (p : ℤ) * (k₁ * ((p : ℤ) * l₁)) by ring]
          exact kloostermanSum_prime_pow_vanish hp (by omega) _ w
        rw [hd1_zero, zero_add]
        -- Biject `G_sm.divisors` with `G_big.divisors.erase 1` via `d' ↦ p * d'`!
        refine Finset.sum_bij (fun d' _ => p * d') (fun d' hd' => ?_)
          (fun d₁ _ d₂ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h) (fun d hd => ?_) (fun d' hd' => ?_)
        · obtain ⟨hd'G, hGne⟩ := Nat.mem_divisors.mp hd'
          have hd'1 : 1 ≤ d' := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hd'G; exact hGne hd'G
          refine Finset.mem_erase.mpr ⟨by have := hp.two_le; nlinarith, Nat.mem_divisors.mpr ⟨?_, ?_⟩⟩
          · rw [hG_eq]; exact mul_dvd_mul_left p hd'G
          · rw [hG_eq]; exact mul_ne_zero hp.pos.ne' hGne
        · obtain ⟨hd_ne1, hd_mem⟩ := Finset.mem_erase.mp hd
          obtain ⟨hdG, hGne⟩ := Nat.mem_divisors.mp hd_mem
          have hd_pow : d ∣ p ^ (e' + 2) := hdG.trans (Nat.gcd_dvd_right _ _)
          obtain ⟨r, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd_pow
          have hr_pos : 1 ≤ r := by
            rcases eq_or_ne r 0 with rfl | hr0
            · exact False.elim (hd_ne1 (pow_zero p))
            · omega
          refine ⟨p ^ (r - 1), Nat.mem_divisors.mpr ⟨?_, ?_⟩, ?_⟩
          · rw [hG_eq] at hdG
            have hpr : p ^ r = p * p ^ (r - 1) := by conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
            rw [hpr] at hdG
            exact (mul_dvd_mul_iff_left hp.pos.ne').mp hdG
          · exact (Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos _)).ne'
          · conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
        · have hd'q : d' ∣ p ^ (e' + 1) := (Nat.dvd_of_mem_divisors hd').trans (Nat.gcd_dvd_right _ _)
          have hd'_pos : 0 < d' := Nat.pos_of_mem_divisors hd'
          have hpd'q : p * d' ∣ p ^ (e' + 2) := by rw [← hpe_eq]; exact mul_dvd_mul_left p hd'q
          rw [scsSelbergTerm_of_dvd hd'q hd'_pos, scsSelbergTerm_of_dvd hpd'q (mul_pos hp.pos hd'_pos)]
          have hdiv_eq : p ^ (e' + 2) / (p * d') = p ^ (e' + 1) / d' := by
            rw [← hpe_eq, Nat.mul_div_mul_left _ _ hp.pos]
          have hk_div : ((p : ℤ) * k₁) / ((p * d' : ℕ) : ℤ) = k₁ / (d' : ℤ) := by
            push_cast; exact Int.mul_ediv_mul_of_pos k₁ (d' : ℤ) (by exact_mod_cast hp.pos)
          have hl_div : ((p : ℤ) * l₁) / ((p * d' : ℕ) : ℤ) = l₁ / (d' : ℤ) := by
            push_cast; exact Int.mul_ediv_mul_of_pos l₁ (d' : ℤ) (by exact_mod_cast hp.pos)
          rw [hk_div, hl_div, Nat.cast_mul, mul_assoc]
          congr 1
          have : NeZero (p ^ (e' + 1) / d') := ⟨(Nat.div_pos (Nat.le_of_dvd (pow_pos hp.pos _) hd'q) hd'_pos).ne'⟩
          have : NeZero (p ^ (e' + 2) / (p * d')) := ⟨(Nat.div_pos (Nat.le_of_dvd (pow_pos hp.pos _) hpd'q) (mul_pos hp.pos hd'_pos)).ne'⟩
          have hcast_eq : ∀ (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] (hN : N₁ = N₂)
              (h1 : N₁ ∣ p ^ (e' + 1)) (h2 : N₂ ∣ p ^ (e' + 2)) (m : ℤ),
              kloostermanSum N₁ (m : ZMod N₁) (ZMod.castHom h1 (ZMod N₁) (w' : ZMod (p ^ (e' + 1)))) =
              kloostermanSum N₂ (m : ZMod N₂) (ZMod.castHom h2 (ZMod N₂) (w : ZMod (p ^ (e' + 2)))) := by
            intro N₁ N₂ _ _ hN h1 h2 m; subst hN
            congr 1
            change ZMod.castHom h1 (ZMod N₁) (ZMod.castHom hdvd1 (ZMod (p ^ (e' + 1))) (w : ZMod (p ^ (e' + 2)))) = _
            rw [← RingHom.comp_apply, ZMod.castHom_comp]
          exact congrArg ((d' : ℂ) * ·) (hcast_eq _ _ hdiv_eq.symm _ _ _)
    · -- Either `p ∤ k` OR `p ∤ l`: `gcd(k, l, p^(e+1)) = 1`, so RHS has only `d = 1`!
      have hgcd1 : Nat.gcd (Nat.gcd k.natAbs l.natAbs) (p ^ (e + 1)) = 1 := by
        have hdvd : Nat.gcd (Nat.gcd k.natAbs l.natAbs) (p ^ (e + 1)) ∣ p ^ (e + 1) := Nat.gcd_dvd_right _ _
        obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp hdvd
        rcases eq_or_ne r 0 with rfl | hr0
        · simpa using hr
        · exfalso
          have hp_dvd : p ∣ Nat.gcd (Nat.gcd k.natAbs l.natAbs) (p ^ (e + 1)) := by
            rw [hr]; exact dvd_pow_self p hr0
          have hp_kl : p ∣ Nat.gcd k.natAbs l.natAbs := hp_dvd.trans (Nat.gcd_dvd_left _ _)
          exact hboth ⟨hp_kl.trans (Nat.gcd_dvd_left _ _), hp_kl.trans (Nat.gcd_dvd_right _ _)⟩
      have hRHS : (∑ d ∈ (Nat.gcd (Nat.gcd k.natAbs l.natAbs) (p ^ (e + 1))).divisors,
            scsSelbergTerm (p ^ (e + 1)) k l w d) =
          kloostermanSum (p ^ (e + 1)) ((k * l : ℤ) : ZMod (p ^ (e + 1))) (w : ZMod (p ^ (e + 1))) := by
        have h1mem : (Nat.gcd (Nat.gcd k.natAbs l.natAbs) (p ^ (e + 1))).divisors = {1} := by rw [hgcd1]; decide
        rw [h1mem, Finset.sum_singleton, scsSelbergTerm_of_dvd (one_dvd _) Nat.one_pos]
        rw [Nat.cast_one, one_mul, Nat.cast_one, Int.ediv_one, Int.ediv_one]
        have hgen : ∀ (M : ℕ) [NeZero M] (hM : M = p ^ (e + 1)) (hdv : M ∣ p ^ (e + 1)) (m : ℤ),
            kloostermanSum M (m : ZMod M) (ZMod.castHom hdv (ZMod M) (w : ZMod (p ^ (e + 1)))) =
            kloostermanSum (p ^ (e + 1)) (m : ZMod (p ^ (e + 1))) (w : ZMod (p ^ (e + 1))) := by
          intro M _ hM hdv m; subst hM; simp
        have : NeZero (p ^ (e + 1) / 1) := by rw [Nat.div_one]; infer_instance
        exact hgen (p ^ (e + 1) / 1) (Nat.div_one _) _ _
      rw [hRHS]
      -- If `p ∤ k`, transfer unit `k` from slot 1 to slot 2 then swap & transfer `w`; if `p ∤ l`, transfer unit `l`!
      rw [not_and_or] at hboth
      rcases hboth with hpk | hpl
      · have hcop_k : k.natAbs.Coprime (p ^ (e + 1)) := (hp.coprime_iff_not_dvd.mpr hpk).symm.pow_right _
        have hk_unit : IsUnit (k : ZMod (p ^ (e + 1))) := by
          have hu : IsUnit (k.natAbs : ZMod (p ^ (e + 1))) := (ZMod.isUnit_iff_coprime _ _).mpr hcop_k
          rcases Int.natAbs_eq k with hpos | hneg
          · rwa [hpos, Int.cast_natCast]
          · rw [hneg, Int.cast_neg, Int.cast_natCast]; exact hu.neg
        obtain ⟨uk, huk⟩ := hk_unit
        calc kloostermanSum (p ^ (e + 1)) (k : ZMod (p ^ (e + 1))) ((l : ZMod (p ^ (e + 1))) * (w : ZMod (p ^ (e + 1))))
            = kloostermanSum (p ^ (e + 1)) ((uk : ZMod (p ^ (e + 1))) * 1) ((l : ZMod (p ^ (e + 1))) * (w : ZMod (p ^ (e + 1)))) := by
              rw [huk, mul_one]
          _ = kloostermanSum (p ^ (e + 1)) 1 ((uk : ZMod (p ^ (e + 1))) * ((l : ZMod (p ^ (e + 1))) * (w : ZMod (p ^ (e + 1))))) :=
              (kloostermanSum_transfer_unit _ 1 _ uk).symm
          _ = kloostermanSum (p ^ (e + 1)) ((w : ZMod (p ^ (e + 1))) * ((k * l : ℤ) : ZMod (p ^ (e + 1)))) 1 := by
              rw [kloostermanSum_swap, huk]; congr 1; push_cast; ring
          _ = kloostermanSum (p ^ (e + 1)) ((k * l : ℤ) : ZMod (p ^ (e + 1))) ((w : ZMod (p ^ (e + 1))) * 1) :=
              (kloostermanSum_transfer_unit _ _ 1 w).symm
          _ = _ := by rw [mul_one]
      · have hcop_l : l.natAbs.Coprime (p ^ (e + 1)) := (hp.coprime_iff_not_dvd.mpr hpl).symm.pow_right _
        have hl_unit : IsUnit (l : ZMod (p ^ (e + 1))) := by
          have hu : IsUnit (l.natAbs : ZMod (p ^ (e + 1))) := (ZMod.isUnit_iff_coprime _ _).mpr hcop_l
          rcases Int.natAbs_eq l with hpos | hneg
          · rwa [hpos, Int.cast_natCast]
          · rw [hneg, Int.cast_neg, Int.cast_natCast]; exact hu.neg
        obtain ⟨ul, hul⟩ := hl_unit
        calc kloostermanSum (p ^ (e + 1)) (k : ZMod (p ^ (e + 1))) ((l : ZMod (p ^ (e + 1))) * (w : ZMod (p ^ (e + 1))))
            = kloostermanSum (p ^ (e + 1)) (k : ZMod (p ^ (e + 1))) ((ul : ZMod (p ^ (e + 1))) * (w : ZMod (p ^ (e + 1)))) := by rw [hul]
          _ = kloostermanSum (p ^ (e + 1)) ((ul : ZMod (p ^ (e + 1))) * (k : ZMod (p ^ (e + 1)))) (w : ZMod (p ^ (e + 1))) :=
              kloostermanSum_transfer_unit _ _ _ ul
          _ = _ := by rw [hul]; congr 1; push_cast; ring

set_option maxHeartbeats 800000 in
/-- **Selberg's Kloosterman Identity** for ALL `q ≥ 1`, `k l : ℤ`, and `w ∈ (ZMod q)ˣ`! -/
theorem kloostermanSum_selberg :
    ∀ (q : ℕ) [NeZero q] (k l : ℤ) (w : (ZMod q)ˣ),
      kloostermanSum q (k : ZMod q) ((l : ZMod q) * (w : ZMod q)) =
        ∑ d ∈ (Nat.gcd (Nat.gcd k.natAbs l.natAbs) q).divisors,
          scsSelbergTerm q k l w d := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro _ k l w
    have hq_pos : 0 < q := NeZero.pos q
    rcases eq_or_ne q 1 with rfl | hq1
    · simp only [Nat.gcd_one_right, Nat.divisors_one, Finset.sum_singleton]
      rw [scsSelbergTerm_of_dvd (dvd_refl 1) Nat.one_pos]
      simp only [Nat.cast_one, Int.ediv_one, Nat.div_one, one_mul]
      unfold kloostermanSum
      refine Finset.sum_congr rfl fun u _ => congrArg ZMod.stdAddChar (Subsingleton.elim _ _)
    · obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq1
      have : NeZero p := ⟨hp.pos.ne'⟩
      set e₁ : ℕ := q.factorization p
      set q₁ : ℕ := p ^ e₁ with hq1_def
      set q₂ : ℕ := ordCompl[p] q
      have hq_mul : q₁ * q₂ = q := Nat.ordProj_mul_ordCompl_eq_self q p
      have hcop : q₁.Coprime q₂ :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hq_pos.ne')).pow_left e₁
      have hq1_pos : 0 < q₁ := pow_pos hp.pos e₁
      have hq2_pos : 0 < q₂ := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hq_mul; omega)
      have : NeZero q₁ := ⟨hq1_pos.ne'⟩
      have : NeZero q₂ := ⟨hq2_pos.ne'⟩
      have : NeZero (q₁ * q₂) := ⟨(mul_pos hq1_pos hq2_pos).ne'⟩
      have hq1_gt1 : 1 < q₁ := by
        have hd1 : p ∣ q₁ := dvd_pow_self p (Nat.Prime.factorization_pos_of_dvd hp hq_pos.ne' hpq).ne'
        exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hq1_pos hd1)
      have hq2_lt : q₂ < q := by nlinarith
      -- Transport `q` to `q₁ * q₂`!
      clear_value e₁ q₁ q₂
      subst hq_mul
      -- Apply `kloostermanSum_crt` on LHS!
      let u_q2 : (ZMod q₁)ˣ := ZMod.unitOfCoprime q₂ hcop.symm
      let u_q1 : (ZMod q₂)ˣ := ZMod.unitOfCoprime q₁ hcop
      let w₁ : (ZMod q₁)ˣ := Units.map (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)).toMonoidHom w * (u_q2⁻¹) ^ 2
      let w₂ : (ZMod q₂)ˣ := Units.map (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)).toMonoidHom w * (u_q1⁻¹) ^ 2
      have hLHS_crt : kloostermanSum (q₁ * q₂) (k : ZMod (q₁ * q₂)) ((l : ZMod (q₁ * q₂)) * (w : ZMod (q₁ * q₂))) =
          kloostermanSum q₁ (k : ZMod q₁) ((l : ZMod q₁) * (w₁ : ZMod q₁)) *
          kloostermanSum q₂ (k : ZMod q₂) ((l : ZMod q₂) * (w₂ : ZMod q₂)) := by
        rw [kloostermanSum_crt hcop]
        congr 1
        · have h1 : ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (k : ZMod (q₁ * q₂)) * (q₂ : ZMod q₁)⁻¹ =
              (↑u_q2⁻¹ : ZMod q₁) * (k : ZMod q₁) := by
            simp only [map_intCast, u_q2, coe_unitOfCoprime_inv]; ring
          have h2 : ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) ((l : ZMod (q₁ * q₂)) * (w : ZMod (q₁ * q₂))) * (q₂ : ZMod q₁)⁻¹ =
              (l : ZMod q₁) * (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (w : ZMod (q₁ * q₂)) * (↑u_q2⁻¹ : ZMod q₁)) := by
            simp only [map_mul, map_intCast, u_q2, coe_unitOfCoprime_inv]; ring
          rw [h1, h2, ← kloostermanSum_transfer_unit q₁ (k : ZMod q₁) _ u_q2⁻¹]
          congr 1
          have hw1_val : (w₁ : ZMod q₁) = ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (w : ZMod (q₁ * q₂)) * (↑u_q2⁻¹ : ZMod q₁) ^ 2 := by
            dsimp only [w₁]; rw [Units.val_mul, Units.val_pow_eq_pow_val]; rfl
          rw [hw1_val]; ring
        · have h1 : ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (k : ZMod (q₁ * q₂)) * (q₁ : ZMod q₂)⁻¹ =
              (↑u_q1⁻¹ : ZMod q₂) * (k : ZMod q₂) := by
            simp only [map_intCast, u_q1, coe_unitOfCoprime_inv]; ring
          have h2 : ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) ((l : ZMod (q₁ * q₂)) * (w : ZMod (q₁ * q₂))) * (q₁ : ZMod q₂)⁻¹ =
              (l : ZMod q₂) * (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (w : ZMod (q₁ * q₂)) * (↑u_q1⁻¹ : ZMod q₂)) := by
            simp only [map_mul, map_intCast, u_q1, coe_unitOfCoprime_inv]; ring
          rw [h1, h2, ← kloostermanSum_transfer_unit q₂ (k : ZMod q₂) _ u_q1⁻¹]
          congr 1
          have hw2_val : (w₂ : ZMod q₂) = ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (w : ZMod (q₁ * q₂)) * (↑u_q1⁻¹ : ZMod q₂) ^ 2 := by
            dsimp only [w₂]; rw [Units.val_mul, Units.val_pow_eq_pow_val]; rfl
          rw [hw2_val]; ring
      have hq1_selberg : kloostermanSum q₁ (k : ZMod q₁) ((l : ZMod q₁) * (w₁ : ZMod q₁)) =
          ∑ d ∈ (Nat.gcd (Nat.gcd k.natAbs l.natAbs) q₁).divisors, scsSelbergTerm q₁ k l w₁ d := by
        have hgen : ∀ (M : ℕ) [NeZero M] (hM : M = p ^ e₁) (u : (ZMod M)ˣ),
            kloostermanSum M (k : ZMod M) ((l : ZMod M) * (u : ZMod M)) =
              ∑ d ∈ (Nat.gcd (Nat.gcd k.natAbs l.natAbs) M).divisors, scsSelbergTerm M k l u d := by
          intro M _ hM u; subst hM; exact kloostermanSum_prime_pow_selberg hp e₁ k l u
        exact hgen q₁ hq1_def w₁
      rw [hLHS_crt, hq1_selberg, ih q₂ hq2_lt k l w₂]
      -- Expand product of the two divisor sums via `Nat.Coprime` divisor bijection `d = d₁ * d₂`!
      have hgcd_mul_cop : ∀ (c a b : ℕ), a.Coprime b → Nat.gcd c (a * b) = Nat.gcd c a * Nat.gcd c b := fun c a b hab => by
        have hcop_g : (Nat.gcd c a).Coprime (Nat.gcd c b) :=
          (hab.coprime_dvd_left (Nat.gcd_dvd_right c a)).coprime_dvd_right (Nat.gcd_dvd_right c b)
        refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left c a) (Nat.gcd_dvd_left c b))
          (mul_dvd_mul (Nat.gcd_dvd_right c a) (Nat.gcd_dvd_right c b)))
        set g := Nat.gcd c (a * b)
        rcases eq_or_ne g 0 with hg0 | hg_ne
        · rw [hg0]; exact zero_dvd_iff.mpr (by
            have hc0 : c = 0 := by have := Nat.gcd_eq_zero_iff.mp hg0; exact this.1
            have hab0 : a * b = 0 := (Nat.gcd_eq_zero_iff.mp hg0).2
            rcases mul_eq_zero.mp hab0 with rfl | rfl <;> simp [hc0])
        · have hg_pos : 0 < g := Nat.pos_of_ne_zero hg_ne
          have hga_pos : 0 < Nat.gcd g a := Nat.gcd_pos_of_pos_left a hg_pos
          have hg_fac : Nat.gcd g a * (g / Nat.gcd g a) = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left g a)
          have hcop_q : (g / Nat.gcd g a).Coprime (a / Nat.gcd g a) := Nat.coprime_div_gcd_div_gcd hga_pos
          have hd_ab : g / Nat.gcd g a ∣ (a / Nat.gcd g a) * b := by
            have h1 : g ∣ a * b := Nat.gcd_dvd_right c (a * b)
            have h2 : Nat.gcd g a * (g / Nat.gcd g a) ∣ Nat.gcd g a * ((a / Nat.gcd g a) * b) := by
              rwa [hg_fac, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right g a)]
            exact (mul_dvd_mul_iff_left hga_pos.ne').mp h2
          have hd_b : g / Nat.gcd g a ∣ b := hcop_q.dvd_of_dvd_mul_left hd_ab
          have hd_c : g / Nat.gcd g a ∣ c := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left g a)).trans (Nat.gcd_dvd_left c (a * b))
          rw [← hg_fac]
          exact mul_dvd_mul (Nat.dvd_gcd ((Nat.gcd_dvd_left g a).trans (Nat.gcd_dvd_left c (a * b))) (Nat.gcd_dvd_right g a))
            (Nat.dvd_gcd hd_c hd_b)
      set G₁ := Nat.gcd (Nat.gcd k.natAbs l.natAbs) q₁
      set G₂ := Nat.gcd (Nat.gcd k.natAbs l.natAbs) q₂
      have hG_cop : G₁.Coprime G₂ := hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _) |>.coprime_dvd_right (Nat.gcd_dvd_right _ _)
      have hG_mul : Nat.gcd (Nat.gcd k.natAbs l.natAbs) (q₁ * q₂) = G₁ * G₂ := by
        dsimp only [G₁, G₂]; exact hgcd_mul_cop _ _ _ hcop
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_bij (fun dp _ => dp.1 * dp.2) (fun dp hdp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
        (fun d hd => ?_) (fun dp hdp => ?_)
      · obtain ⟨hd1, hd2⟩ := Finset.mem_product.mp hdp
        rw [hG_mul]
        exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hd1) (Nat.dvd_of_mem_divisors hd2),
          mul_ne_zero (Nat.gcd_pos_of_pos_right _ hq1_pos).ne' (Nat.gcd_pos_of_pos_right _ hq2_pos).ne'⟩
      · obtain ⟨h1a, h1b⟩ := Finset.mem_product.mp hp₁
        obtain ⟨h2a, h2b⟩ := Finset.mem_product.mp hp₂
        have hc1 : p₁.1.Coprime p₂.2 := (hG_cop.coprime_dvd_left (Nat.dvd_of_mem_divisors h1a)).coprime_dvd_right (Nat.dvd_of_mem_divisors h2b)
        have hc2 : p₂.1.Coprime p₁.2 := (hG_cop.coprime_dvd_left (Nat.dvd_of_mem_divisors h2a)).coprime_dvd_right (Nat.dvd_of_mem_divisors h1b)
        have he1 : p₁.1 = p₂.1 := Nat.dvd_antisymm
          (hc1.dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩) (hc2.dvd_of_dvd_mul_right ⟨p₂.2, heq⟩)
        have he2 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors h1a) (by rw [← he1] at heq; exact heq)
        exact Prod.ext he1 he2
      · rw [hG_mul] at hd
        obtain ⟨hdG, _⟩ := Nat.mem_divisors.mp hd
        refine ⟨(Nat.gcd d G₁, Nat.gcd d G₂), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, (Nat.gcd_pos_of_pos_right _ hq1_pos).ne'⟩
        · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, (Nat.gcd_pos_of_pos_right _ hq2_pos).ne'⟩
        · rw [← hgcd_mul_cop d G₁ G₂ hG_cop, Nat.gcd_eq_left hdG]
      · obtain ⟨hd1_m, hd2_m⟩ := Finset.mem_product.mp hdp
        set d₁ := dp.1; set d₂ := dp.2
        have hd1_q1 : d₁ ∣ q₁ := (Nat.dvd_of_mem_divisors hd1_m).trans (Nat.gcd_dvd_right _ _)
        have hd2_q2 : d₂ ∣ q₂ := (Nat.dvd_of_mem_divisors hd2_m).trans (Nat.gcd_dvd_right _ _)
        have hd1_pos : 0 < d₁ := Nat.pos_of_mem_divisors hd1_m
        have hd2_pos : 0 < d₂ := Nat.pos_of_mem_divisors hd2_m
        rw [scsSelbergTerm_of_dvd hd1_q1 hd1_pos, scsSelbergTerm_of_dvd hd2_q2 hd2_pos,
          scsSelbergTerm_of_dvd (mul_dvd_mul hd1_q1 hd2_q2) (mul_pos hd1_pos hd2_pos)]
        have : NeZero (q₁ / d₁) := ⟨(Nat.div_pos (Nat.le_of_dvd hq1_pos hd1_q1) hd1_pos).ne'⟩
        have : NeZero (q₂ / d₂) := ⟨(Nat.div_pos (Nat.le_of_dvd hq2_pos hd2_q2) hd2_pos).ne'⟩
        have : NeZero ((q₁ * q₂) / (d₁ * d₂)) := ⟨(Nat.div_pos (Nat.le_of_dvd (mul_pos hq1_pos hq2_pos) (mul_dvd_mul hd1_q1 hd2_q2)) (mul_pos hd1_pos hd2_pos)).ne'⟩
        have hdiv_mul : (q₁ * q₂) / (d₁ * d₂) = (q₁ / d₁) * (q₂ / d₂) := by
          rw [← Nat.mul_div_cancel' hd1_q1, ← Nat.mul_div_cancel' hd2_q2]
          have h1 : d₁ * (q₁ / d₁) * (d₂ * (q₂ / d₂)) = (d₁ * d₂) * ((q₁ / d₁) * (q₂ / d₂)) := by ring
          rw [h1, Nat.mul_div_cancel_left _ (mul_pos hd1_pos hd2_pos)]
          rw [Nat.mul_div_cancel_left _ hd1_pos, Nat.mul_div_cancel_left _ hd2_pos]
        have hcop_div : (q₁ / d₁).Coprime (q₂ / d₂) :=
          (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd1_q1)).coprime_dvd_right (Nat.div_dvd_of_dvd hd2_q2)
        have hd1_k : (d₁ : ℤ) ∣ k := Int.natCast_dvd.mpr ((Nat.dvd_of_mem_divisors hd1_m).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)))
        have hd2_k : (d₂ : ℤ) ∣ k := Int.natCast_dvd.mpr ((Nat.dvd_of_mem_divisors hd2_m).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)))
        have hd1_l : (d₁ : ℤ) ∣ l := Int.natCast_dvd.mpr ((Nat.dvd_of_mem_divisors hd1_m).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)))
        have hd2_l : (d₂ : ℤ) ∣ l := Int.natCast_dvd.mpr ((Nat.dvd_of_mem_divisors hd2_m).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)))
        rw [Nat.cast_mul]
        calc (d₁ : ℂ) * kloostermanSum (q₁ / d₁) _ _ * ((d₂ : ℂ) * kloostermanSum (q₂ / d₂) _ _)
            = ((d₁ : ℂ) * (d₂ : ℂ)) * (kloostermanSum (q₁ / d₁) _ _ * kloostermanSum (q₂ / d₂) _ _) := by ring
          _ = ((d₁ : ℂ) * (d₂ : ℂ)) * kloostermanSum ((q₁ * q₂) / (d₁ * d₂)) _ _ := by
              congr 1
              have htransport :
                  kloostermanSum ((q₁ * q₂) / (d₁ * d₂))
                    (((k / ((d₁ * d₂ : ℕ) : ℤ)) * (l / ((d₁ * d₂ : ℕ) : ℤ)) : ℤ) : ZMod ((q₁ * q₂) / (d₁ * d₂)))
                    (ZMod.castHom (Nat.div_dvd_of_dvd (mul_dvd_mul hd1_q1 hd2_q2)) (ZMod ((q₁ * q₂) / (d₁ * d₂))) (w : ZMod (q₁ * q₂))) =
                  kloostermanSum ((q₁ / d₁) * (q₂ / d₂))
                    (((k / ((d₁ * d₂ : ℕ) : ℤ)) * (l / ((d₁ * d₂ : ℕ) : ℤ)) : ℤ) : ZMod ((q₁ / d₁) * (q₂ / d₂)))
                    (ZMod.castHom (mul_dvd_mul (Nat.div_dvd_of_dvd hd1_q1) (Nat.div_dvd_of_dvd hd2_q2))
                      (ZMod ((q₁ / d₁) * (q₂ / d₂))) (w : ZMod (q₁ * q₂))) := by
                have hgen : ∀ (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] (hM : M₁ = M₂) (h1 : M₁ ∣ q₁ * q₂) (h2 : M₂ ∣ q₁ * q₂) (m : ℤ),
                    kloostermanSum M₁ (m : ZMod M₁) (ZMod.castHom h1 (ZMod M₁) (w : ZMod (q₁ * q₂))) =
                    kloostermanSum M₂ (m : ZMod M₂) (ZMod.castHom h2 (ZMod M₂) (w : ZMod (q₁ * q₂))) := by
                  intro M₁ M₂ _ _ hM h1 h2 m; subst hM; rfl
                exact hgen _ _ hdiv_mul _ _ _
              rw [htransport, kloostermanSum_crt hcop_div]
              refine congrArg₂ (· * ·) ?_ ?_
              · have hc_d2 : d₂.Coprime (q₁ / d₁) :=
                  (hcop.symm.coprime_dvd_left hd2_q2).coprime_dvd_right (Nat.div_dvd_of_dvd hd1_q1)
                let ud2 : (ZMod (q₁ / d₁))ˣ := ZMod.unitOfCoprime d₂ hc_d2
                let uq2d : (ZMod (q₁ / d₁))ˣ := ZMod.unitOfCoprime (q₂ / d₂) hcop_div.symm
                have hmul_u : ((ud2 : ZMod (q₁ / d₁)) * (uq2d : ZMod (q₁ / d₁))) =
                    ZMod.castHom (Nat.div_dvd_of_dvd hd1_q1) (ZMod (q₁ / d₁)) (q₂ : ZMod q₁) := by
                  simp only [ud2, uq2d, ZMod.coe_unitOfCoprime, map_natCast, ← Nat.cast_mul, Nat.mul_div_cancel' hd2_q2]
                have hk_rel : (((k / ((d₁ * d₂ : ℕ) : ℤ)) : ℤ) : ZMod (q₁ / d₁)) * (ud2 : ZMod (q₁ / d₁)) =
                    (((k / (d₁ : ℤ)) : ℤ) : ZMod (q₁ / d₁)) := by
                  have hkd : (d₁ : ℤ) * (d₂ : ℤ) ∣ k := by
                    have hcd : (d₁ : ℤ).natAbs.Coprime (d₂ : ℤ).natAbs := by
                      simpa using (hcop.coprime_dvd_left hd1_q1).coprime_dvd_right hd2_q2
                    exact Int.natCast_dvd.mpr (hcd.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hd1_k) (Int.natCast_dvd.mp hd2_k))
                  have h1 : (k / ((d₁ * d₂ : ℕ) : ℤ)) * (d₂ : ℤ) = k / (d₁ : ℤ) := by
                    have hd1_ne : (d₁ : ℤ) ≠ 0 := by exact_mod_cast hd1_pos.ne'
                    apply Int.eq_of_mul_eq_mul_left hd1_ne
                    calc (d₁ : ℤ) * (k / ((d₁ * d₂ : ℕ) : ℤ) * (d₂ : ℤ))
                        = ((d₁ * d₂ : ℕ) : ℤ) * (k / ((d₁ * d₂ : ℕ) : ℤ)) := by push_cast; ring
                      _ = k := Int.mul_ediv_cancel' (by push_cast; exact hkd)
                      _ = (d₁ : ℤ) * (k / (d₁ : ℤ)) := (Int.mul_ediv_cancel' hd1_k).symm
                  have := congrArg (fun t : ℤ => (t : ZMod (q₁ / d₁))) h1
                  simpa only [Int.cast_mul, Int.cast_natCast, ud2, ZMod.coe_unitOfCoprime] using this
                have hl_rel : (((l / ((d₁ * d₂ : ℕ) : ℤ)) : ℤ) : ZMod (q₁ / d₁)) * (ud2 : ZMod (q₁ / d₁)) =
                    (((l / (d₁ : ℤ)) : ℤ) : ZMod (q₁ / d₁)) := by
                  have hld : (d₁ : ℤ) * (d₂ : ℤ) ∣ l := by
                    have hcd : (d₁ : ℤ).natAbs.Coprime (d₂ : ℤ).natAbs := by
                      simpa using (hcop.coprime_dvd_left hd1_q1).coprime_dvd_right hd2_q2
                    exact Int.natCast_dvd.mpr (hcd.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hd1_l) (Int.natCast_dvd.mp hd2_l))
                  have h1 : (l / ((d₁ * d₂ : ℕ) : ℤ)) * (d₂ : ℤ) = l / (d₁ : ℤ) := by
                    have hd1_ne : (d₁ : ℤ) ≠ 0 := by exact_mod_cast hd1_pos.ne'
                    apply Int.eq_of_mul_eq_mul_left hd1_ne
                    calc (d₁ : ℤ) * (l / ((d₁ * d₂ : ℕ) : ℤ) * (d₂ : ℤ))
                        = ((d₁ * d₂ : ℕ) : ℤ) * (l / ((d₁ * d₂ : ℕ) : ℤ)) := by push_cast; ring
                      _ = l := Int.mul_ediv_cancel' (by push_cast; exact hld)
                      _ = (d₁ : ℤ) * (l / (d₁ : ℤ)) := (Int.mul_ediv_cancel' hd1_l).symm
                  have := congrArg (fun t : ℤ => (t : ZMod (q₁ / d₁))) h1
                  simpa only [Int.cast_mul, Int.cast_natCast, ud2, ZMod.coe_unitOfCoprime] using this
                have huq2_cast : ZMod.castHom (Nat.div_dvd_of_dvd hd1_q1) (ZMod (q₁ / d₁)) (↑u_q2⁻¹ : ZMod q₁) =
                    (↑ud2⁻¹ : ZMod (q₁ / d₁)) * (↑uq2d⁻¹ : ZMod (q₁ / d₁)) := by
                  have h1 : ZMod.castHom (Nat.div_dvd_of_dvd hd1_q1) (ZMod (q₁ / d₁)) (↑u_q2⁻¹ : ZMod q₁) *
                      ((ud2 : ZMod (q₁ / d₁)) * (uq2d : ZMod (q₁ / d₁))) = 1 := by
                    rw [hmul_u, show (q₂ : ZMod q₁) = (u_q2 : ZMod q₁) from (ZMod.coe_unitOfCoprime _ _).symm,
                      ← map_mul, Units.inv_mul, map_one]
                  calc ZMod.castHom (Nat.div_dvd_of_dvd hd1_q1) (ZMod (q₁ / d₁)) (↑u_q2⁻¹ : ZMod q₁)
                      = (ZMod.castHom (Nat.div_dvd_of_dvd hd1_q1) (ZMod (q₁ / d₁)) (↑u_q2⁻¹ : ZMod q₁) *
                          ((ud2 : ZMod (q₁ / d₁)) * (uq2d : ZMod (q₁ / d₁)))) *
                        ((↑ud2⁻¹ : ZMod (q₁ / d₁)) * (↑uq2d⁻¹ : ZMod (q₁ / d₁))) := by
                          have ha := Units.mul_inv ud2; have hb := Units.mul_inv uq2d
                          calc _ = ZMod.castHom (Nat.div_dvd_of_dvd hd1_q1) (ZMod (q₁ / d₁)) (↑u_q2⁻¹ : ZMod q₁) * 1 * 1 := by ring
                            _ = ZMod.castHom (Nat.div_dvd_of_dvd hd1_q1) (ZMod (q₁ / d₁)) (↑u_q2⁻¹ : ZMod q₁) *
                                ((ud2 : ZMod (q₁ / d₁)) * (↑ud2⁻¹ : ZMod (q₁ / d₁))) *
                                ((uq2d : ZMod (q₁ / d₁)) * (↑uq2d⁻¹ : ZMod (q₁ / d₁))) := by rw [ha, hb]
                            _ = _ := by ring
                    _ = _ := by rw [h1, one_mul]
                have hcast_w : ZMod.castHom (dvd_mul_right (q₁ / d₁) (q₂ / d₂)) (ZMod (q₁ / d₁))
                    (ZMod.castHom (mul_dvd_mul (Nat.div_dvd_of_dvd hd1_q1) (Nat.div_dvd_of_dvd hd2_q2))
                      (ZMod ((q₁ / d₁) * (q₂ / d₂))) (w : ZMod (q₁ * q₂))) =
                    ZMod.castHom (Nat.div_dvd_of_dvd hd1_q1) (ZMod (q₁ / d₁))
                      (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (w : ZMod (q₁ * q₂))) := by
                  rw [← RingHom.comp_apply, ← RingHom.comp_apply, ZMod.castHom_comp, ZMod.castHom_comp]
                have hslot1 : (((k / (d₁ : ℤ)) * (l / (d₁ : ℤ)) : ℤ) : ZMod (q₁ / d₁)) =
                    (↑(ud2 ^ 2 * uq2d) : ZMod (q₁ / d₁)) *
                      (ZMod.castHom (dvd_mul_right (q₁ / d₁) (q₂ / d₂)) (ZMod (q₁ / d₁))
                        (((k / ((d₁ * d₂ : ℕ) : ℤ)) * (l / ((d₁ * d₂ : ℕ) : ℤ)) : ℤ) : ZMod ((q₁ / d₁) * (q₂ / d₂))) *
                        ((q₂ / d₂ : ZMod (q₁ / d₁))⁻¹)) := by
                  rw [map_intCast]
                  simp only [Int.cast_mul, Units.val_mul, Units.val_pow_eq_pow_val,
                    show ((q₂ / d₂ : ℕ) : ZMod (q₁ / d₁))⁻¹ = (↑uq2d⁻¹ : ZMod (q₁ / d₁)) from (coe_unitOfCoprime_inv _ _).symm]
                  rw [← hk_rel, ← hl_rel]
                  have huq_id : (uq2d : ZMod (q₁ / d₁)) * (↑uq2d⁻¹ : ZMod (q₁ / d₁)) = 1 := Units.mul_inv uq2d
                  calc _ = ((ud2 : ZMod (q₁ / d₁)) ^ 2 * (((k / ((d₁ * d₂ : ℕ) : ℤ)) : ZMod (q₁ / d₁)) *
                              ((l / ((d₁ * d₂ : ℕ) : ℤ)) : ZMod (q₁ / d₁)))) * 1 := by ring
                    _ = _ := by rw [← huq_id]; ring
                have hslot2 : ZMod.castHom (Nat.div_dvd_of_dvd hd1_q1) (ZMod (q₁ / d₁)) (w₁ : ZMod q₁) *
                    (↑(ud2 ^ 2 * uq2d) : ZMod (q₁ / d₁)) =
                    ZMod.castHom (dvd_mul_right (q₁ / d₁) (q₂ / d₂)) (ZMod (q₁ / d₁))
                      (ZMod.castHom (mul_dvd_mul (Nat.div_dvd_of_dvd hd1_q1) (Nat.div_dvd_of_dvd hd2_q2))
                        (ZMod ((q₁ / d₁) * (q₂ / d₂))) (w : ZMod (q₁ * q₂))) *
                      ((q₂ / d₂ : ZMod (q₁ / d₁))⁻¹) := by
                  rw [hcast_w, show ((q₂ / d₂ : ℕ) : ZMod (q₁ / d₁))⁻¹ = (↑uq2d⁻¹ : ZMod (q₁ / d₁)) from (coe_unitOfCoprime_inv _ _).symm]
                  have hw1_val : (w₁ : ZMod q₁) = ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (w : ZMod (q₁ * q₂)) * (↑u_q2⁻¹ : ZMod q₁) ^ 2 := by
                    dsimp only [w₁]; rw [Units.val_mul, Units.val_pow_eq_pow_val]; rfl
                  rw [hw1_val]
                  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, huq2_cast]
                  have h1 : (ud2 : ZMod (q₁ / d₁)) * (↑ud2⁻¹ : ZMod (q₁ / d₁)) = 1 := Units.mul_inv ud2
                  have h2 : (uq2d : ZMod (q₁ / d₁)) * (↑uq2d⁻¹ : ZMod (q₁ / d₁)) = 1 := Units.mul_inv uq2d
                  calc _ = ZMod.castHom (Nat.div_dvd_of_dvd hd1_q1) (ZMod (q₁ / d₁))
                            (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (w : ZMod (q₁ * q₂))) *
                            ((ud2 : ZMod (q₁ / d₁)) * (↑ud2⁻¹ : ZMod (q₁ / d₁))) ^ 2 *
                            ((uq2d : ZMod (q₁ / d₁)) * (↑uq2d⁻¹ : ZMod (q₁ / d₁))) * (↑uq2d⁻¹ : ZMod (q₁ / d₁)) := by ring
                    _ = _ := by rw [h1, h2, one_pow, mul_one, mul_one]
                rw [hslot1, ← kloostermanSum_transfer_unit, ← hslot2]; congr 1; ring
              · have hc_d1 : d₁.Coprime (q₂ / d₂) :=
                  (hcop.coprime_dvd_left hd1_q1).coprime_dvd_right (Nat.div_dvd_of_dvd hd2_q2)
                let ud1 : (ZMod (q₂ / d₂))ˣ := ZMod.unitOfCoprime d₁ hc_d1
                let uq1d : (ZMod (q₂ / d₂))ˣ := ZMod.unitOfCoprime (q₁ / d₁) hcop_div
                have hmul_u : ((ud1 : ZMod (q₂ / d₂)) * (uq1d : ZMod (q₂ / d₂))) =
                    ZMod.castHom (Nat.div_dvd_of_dvd hd2_q2) (ZMod (q₂ / d₂)) (q₁ : ZMod q₂) := by
                  simp only [ud1, uq1d, ZMod.coe_unitOfCoprime, map_natCast, ← Nat.cast_mul, Nat.mul_div_cancel' hd1_q1]
                have hk_rel : (((k / ((d₁ * d₂ : ℕ) : ℤ)) : ℤ) : ZMod (q₂ / d₂)) * (ud1 : ZMod (q₂ / d₂)) =
                    (((k / (d₂ : ℤ)) : ℤ) : ZMod (q₂ / d₂)) := by
                  have hkd : (d₁ : ℤ) * (d₂ : ℤ) ∣ k := by
                    have hcd : (d₁ : ℤ).natAbs.Coprime (d₂ : ℤ).natAbs := by
                      simpa using (hcop.coprime_dvd_left hd1_q1).coprime_dvd_right hd2_q2
                    exact Int.natCast_dvd.mpr (hcd.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hd1_k) (Int.natCast_dvd.mp hd2_k))
                  have h1 : (k / ((d₁ * d₂ : ℕ) : ℤ)) * (d₁ : ℤ) = k / (d₂ : ℤ) := by
                    have hd2_ne : (d₂ : ℤ) ≠ 0 := by exact_mod_cast hd2_pos.ne'
                    apply Int.eq_of_mul_eq_mul_left hd2_ne
                    calc (d₂ : ℤ) * (k / ((d₁ * d₂ : ℕ) : ℤ) * (d₁ : ℤ))
                        = ((d₁ * d₂ : ℕ) : ℤ) * (k / ((d₁ * d₂ : ℕ) : ℤ)) := by push_cast; ring
                      _ = k := Int.mul_ediv_cancel' (by push_cast; exact hkd)
                      _ = (d₂ : ℤ) * (k / (d₂ : ℤ)) := (Int.mul_ediv_cancel' hd2_k).symm
                  have := congrArg (fun t : ℤ => (t : ZMod (q₂ / d₂))) h1
                  simpa only [Int.cast_mul, Int.cast_natCast, ud1, ZMod.coe_unitOfCoprime] using this
                have hl_rel : (((l / ((d₁ * d₂ : ℕ) : ℤ)) : ℤ) : ZMod (q₂ / d₂)) * (ud1 : ZMod (q₂ / d₂)) =
                    (((l / (d₂ : ℤ)) : ℤ) : ZMod (q₂ / d₂)) := by
                  have hld : (d₁ : ℤ) * (d₂ : ℤ) ∣ l := by
                    have hcd : (d₁ : ℤ).natAbs.Coprime (d₂ : ℤ).natAbs := by
                      simpa using (hcop.coprime_dvd_left hd1_q1).coprime_dvd_right hd2_q2
                    exact Int.natCast_dvd.mpr (hcd.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hd1_l) (Int.natCast_dvd.mp hd2_l))
                  have h1 : (l / ((d₁ * d₂ : ℕ) : ℤ)) * (d₁ : ℤ) = l / (d₂ : ℤ) := by
                    have hd2_ne : (d₂ : ℤ) ≠ 0 := by exact_mod_cast hd2_pos.ne'
                    apply Int.eq_of_mul_eq_mul_left hd2_ne
                    calc (d₂ : ℤ) * (l / ((d₁ * d₂ : ℕ) : ℤ) * (d₁ : ℤ))
                        = ((d₁ * d₂ : ℕ) : ℤ) * (l / ((d₁ * d₂ : ℕ) : ℤ)) := by push_cast; ring
                      _ = l := Int.mul_ediv_cancel' (by push_cast; exact hld)
                      _ = (d₂ : ℤ) * (l / (d₂ : ℤ)) := (Int.mul_ediv_cancel' hd2_l).symm
                  have := congrArg (fun t : ℤ => (t : ZMod (q₂ / d₂))) h1
                  simpa only [Int.cast_mul, Int.cast_natCast, ud1, ZMod.coe_unitOfCoprime] using this
                have huq1_cast : ZMod.castHom (Nat.div_dvd_of_dvd hd2_q2) (ZMod (q₂ / d₂)) (↑u_q1⁻¹ : ZMod q₂) =
                    (↑ud1⁻¹ : ZMod (q₂ / d₂)) * (↑uq1d⁻¹ : ZMod (q₂ / d₂)) := by
                  have h1 : ZMod.castHom (Nat.div_dvd_of_dvd hd2_q2) (ZMod (q₂ / d₂)) (↑u_q1⁻¹ : ZMod q₂) *
                      ((ud1 : ZMod (q₂ / d₂)) * (uq1d : ZMod (q₂ / d₂))) = 1 := by
                    rw [hmul_u, show (q₁ : ZMod q₂) = (u_q1 : ZMod q₂) from (ZMod.coe_unitOfCoprime _ _).symm,
                      ← map_mul, Units.inv_mul, map_one]
                  calc ZMod.castHom (Nat.div_dvd_of_dvd hd2_q2) (ZMod (q₂ / d₂)) (↑u_q1⁻¹ : ZMod q₂)
                      = (ZMod.castHom (Nat.div_dvd_of_dvd hd2_q2) (ZMod (q₂ / d₂)) (↑u_q1⁻¹ : ZMod q₂) *
                          ((ud1 : ZMod (q₂ / d₂)) * (uq1d : ZMod (q₂ / d₂)))) *
                        ((↑ud1⁻¹ : ZMod (q₂ / d₂)) * (↑uq1d⁻¹ : ZMod (q₂ / d₂))) := by
                          have ha := Units.mul_inv ud1; have hb := Units.mul_inv uq1d
                          calc _ = ZMod.castHom (Nat.div_dvd_of_dvd hd2_q2) (ZMod (q₂ / d₂)) (↑u_q1⁻¹ : ZMod q₂) * 1 * 1 := by ring
                            _ = ZMod.castHom (Nat.div_dvd_of_dvd hd2_q2) (ZMod (q₂ / d₂)) (↑u_q1⁻¹ : ZMod q₂) *
                                ((ud1 : ZMod (q₂ / d₂)) * (↑ud1⁻¹ : ZMod (q₂ / d₂))) *
                                ((uq1d : ZMod (q₂ / d₂)) * (↑uq1d⁻¹ : ZMod (q₂ / d₂))) := by rw [ha, hb]
                            _ = _ := by ring
                    _ = _ := by rw [h1, one_mul]
                have hcast_w : ZMod.castHom (dvd_mul_left (q₂ / d₂) (q₁ / d₁)) (ZMod (q₂ / d₂))
                    (ZMod.castHom (mul_dvd_mul (Nat.div_dvd_of_dvd hd1_q1) (Nat.div_dvd_of_dvd hd2_q2))
                      (ZMod ((q₁ / d₁) * (q₂ / d₂))) (w : ZMod (q₁ * q₂))) =
                    ZMod.castHom (Nat.div_dvd_of_dvd hd2_q2) (ZMod (q₂ / d₂))
                      (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (w : ZMod (q₁ * q₂))) := by
                  rw [← RingHom.comp_apply, ← RingHom.comp_apply, ZMod.castHom_comp, ZMod.castHom_comp]
                have hslot1 : (((k / (d₂ : ℤ)) * (l / (d₂ : ℤ)) : ℤ) : ZMod (q₂ / d₂)) =
                    (↑(ud1 ^ 2 * uq1d) : ZMod (q₂ / d₂)) *
                      (ZMod.castHom (dvd_mul_left (q₂ / d₂) (q₁ / d₁)) (ZMod (q₂ / d₂))
                        (((k / ((d₁ * d₂ : ℕ) : ℤ)) * (l / ((d₁ * d₂ : ℕ) : ℤ)) : ℤ) : ZMod ((q₁ / d₁) * (q₂ / d₂))) *
                        ((q₁ / d₁ : ZMod (q₂ / d₂))⁻¹)) := by
                  rw [map_intCast]
                  simp only [Int.cast_mul, Units.val_mul, Units.val_pow_eq_pow_val,
                    show ((q₁ / d₁ : ℕ) : ZMod (q₂ / d₂))⁻¹ = (↑uq1d⁻¹ : ZMod (q₂ / d₂)) from (coe_unitOfCoprime_inv _ _).symm]
                  rw [← hk_rel, ← hl_rel]
                  have huq_id : (uq1d : ZMod (q₂ / d₂)) * (↑uq1d⁻¹ : ZMod (q₂ / d₂)) = 1 := Units.mul_inv uq1d
                  calc _ = ((ud1 : ZMod (q₂ / d₂)) ^ 2 * (((k / ((d₁ * d₂ : ℕ) : ℤ)) : ZMod (q₂ / d₂)) *
                              ((l / ((d₁ * d₂ : ℕ) : ℤ)) : ZMod (q₂ / d₂)))) * 1 := by ring
                    _ = _ := by rw [← huq_id]; ring
                have hslot2 : ZMod.castHom (Nat.div_dvd_of_dvd hd2_q2) (ZMod (q₂ / d₂)) (w₂ : ZMod q₂) *
                    (↑(ud1 ^ 2 * uq1d) : ZMod (q₂ / d₂)) =
                    ZMod.castHom (dvd_mul_left (q₂ / d₂) (q₁ / d₁)) (ZMod (q₂ / d₂))
                      (ZMod.castHom (mul_dvd_mul (Nat.div_dvd_of_dvd hd1_q1) (Nat.div_dvd_of_dvd hd2_q2))
                        (ZMod ((q₁ / d₁) * (q₂ / d₂))) (w : ZMod (q₁ * q₂))) *
                      ((q₁ / d₁ : ZMod (q₂ / d₂))⁻¹) := by
                  rw [hcast_w, show ((q₁ / d₁ : ℕ) : ZMod (q₂ / d₂))⁻¹ = (↑uq1d⁻¹ : ZMod (q₂ / d₂)) from (coe_unitOfCoprime_inv _ _).symm]
                  have hw2_val : (w₂ : ZMod q₂) = ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (w : ZMod (q₁ * q₂)) * (↑u_q1⁻¹ : ZMod q₂) ^ 2 := by
                    dsimp only [w₂]; rw [Units.val_mul, Units.val_pow_eq_pow_val]; rfl
                  rw [hw2_val]
                  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, huq1_cast]
                  have h1 : (ud1 : ZMod (q₂ / d₂)) * (↑ud1⁻¹ : ZMod (q₂ / d₂)) = 1 := Units.mul_inv ud1
                  have h2 : (uq1d : ZMod (q₂ / d₂)) * (↑uq1d⁻¹ : ZMod (q₂ / d₂)) = 1 := Units.mul_inv uq1d
                  calc _ = ZMod.castHom (Nat.div_dvd_of_dvd hd2_q2) (ZMod (q₂ / d₂))
                            (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (w : ZMod (q₁ * q₂))) *
                            ((ud1 : ZMod (q₂ / d₂)) * (↑ud1⁻¹ : ZMod (q₂ / d₂))) ^ 2 *
                            ((uq1d : ZMod (q₂ / d₂)) * (↑uq1d⁻¹ : ZMod (q₂ / d₂))) * (↑uq1d⁻¹ : ZMod (q₂ / d₂)) := by ring
                    _ = _ := by rw [h1, h2, one_pow, mul_one, mul_one]
                rw [hslot1, ← kloostermanSum_transfer_unit, ← hslot2]; congr 1; ring

set_option maxHeartbeats 800000 in
/-- Exact SCS form of Selberg's identity matching `BilateralLocal.geomTerm (a * j) 1 q'' ε`! -/
theorem kloostermanSum_selberg_scs {q' a j h₁ : ℕ} [NeZero q']
    (hcop_h : q'.Coprime h₁) (hcop_j : q'.Coprime j) (hcop_a : a.Coprime q')
    (k l : ℤ) :
    let ε : ℤ := -(Int.sign k * Int.sign l)
    kloostermanSum q' (k : ZMod q')
        (-((l : ZMod q') * (h₁ : ZMod q') * ((j * a : ZMod q')⁻¹))) =
      ∑ d ∈ (Nat.gcd (Nat.gcd k.natAbs l.natAbs) q').divisors,
        if hd : d ∣ q' ∧ 0 < d then
          have : NeZero (q' / d) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos q') hd.1) hd.2).ne'⟩
          have hcop_aj : (a * j).Coprime (q' / d) :=
            (hcop_a.mul_left hcop_j.symm).coprime_dvd_right (Nat.div_dvd_of_dvd hd.1)
          (d : ℂ) * kloostermanSum (q' / d) (h₁ : ZMod (q' / d))
            ((↑(ZMod.unitOfCoprime (a * j) hcop_aj)⁻¹ : ZMod (q' / d)) *
              ((ε : ZMod (q' / d)) * (((k.natAbs / d) * (l.natAbs / d) : ℕ) : ZMod (q' / d))))
        else 0 := by
  intro ε
  have hcop_aj0 : (a * j).Coprime q' := hcop_a.mul_left hcop_j.symm
  let u_aj : (ZMod q')ˣ := ZMod.unitOfCoprime (a * j) hcop_aj0
  let u_h : (ZMod q')ˣ := ZMod.unitOfCoprime h₁ hcop_h.symm
  let w : (ZMod q')ˣ := (-1 : (ZMod q')ˣ) * u_h * u_aj⁻¹
  have hw_val : (w : ZMod q') = -((h₁ : ZMod q') * ((j * a : ZMod q')⁻¹)) := by
    dsimp only [w, u_h, u_aj]
    simp only [Units.val_mul, Units.val_neg, Units.val_one, ZMod.coe_unitOfCoprime,
      coe_unitOfCoprime_inv, Nat.cast_mul, mul_comm (a : ZMod q') (j : ZMod q')]
    ring
  have hlhs_eq : -((l : ZMod q') * (h₁ : ZMod q') * ((j * a : ZMod q')⁻¹)) =
      (l : ZMod q') * (w : ZMod q') := by rw [hw_val]; ring
  rw [hlhs_eq, kloostermanSum_selberg q' k l w]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdq : d ∣ q' := (Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right _ _)
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  rw [scsSelbergTerm_of_dvd hdq hd_pos]
  simp only [hdq, hd_pos, and_self, ↓reduceDIte]
  congr 1
  have : NeZero (q' / d) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos q') hdq) hd_pos).ne'⟩
  have hcop_aj : (a * j).Coprime (q' / d) := hcop_aj0.coprime_dvd_right (Nat.div_dvd_of_dvd hdq)
  have hcop_h' : h₁.Coprime (q' / d) := hcop_h.symm.coprime_dvd_right (Nat.div_dvd_of_dvd hdq)
  let u_aj' : (ZMod (q' / d))ˣ := ZMod.unitOfCoprime (a * j) hcop_aj
  let u_h' : (ZMod (q' / d))ˣ := ZMod.unitOfCoprime h₁ hcop_h'
  -- Express `(k / d) * (l / d)` as `(-ε) * ((k.natAbs / d) * (l.natAbs / d))`!
  have hd_k : d ∣ k.natAbs := (Nat.dvd_of_mem_divisors hd).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  have hd_l : d ∣ l.natAbs := (Nat.dvd_of_mem_divisors hd).trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  have hkd_eq : k / (d : ℤ) = Int.sign k * ((k.natAbs / d : ℕ) : ℤ) := by
    have hd_ne : (d : ℤ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    apply Int.eq_of_mul_eq_mul_right hd_ne
    rw [Int.ediv_mul_cancel (Int.natCast_dvd.mpr hd_k), mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel hd_k, Int.sign_mul_natAbs]
  have hld_eq : l / (d : ℤ) = Int.sign l * ((l.natAbs / d : ℕ) : ℤ) := by
    have hd_ne : (d : ℤ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    apply Int.eq_of_mul_eq_mul_right hd_ne
    rw [Int.ediv_mul_cancel (Int.natCast_dvd.mpr hd_l), mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel hd_l, Int.sign_mul_natAbs]
  have hprod_eq : (k / (d : ℤ)) * (l / (d : ℤ)) = (-ε) * (((k.natAbs / d) * (l.natAbs / d) : ℕ) : ℤ) := by
    rw [hkd_eq, hld_eq]; dsimp only [ε]; push_cast; ring
  have hw_cast : ZMod.castHom (Nat.div_dvd_of_dvd hdq) (ZMod (q' / d)) (w : ZMod q') =
      -((u_h' : ZMod (q' / d)) * (↑u_aj'⁻¹ : ZMod (q' / d))) := by
    have hinv_cast : ZMod.castHom (Nat.div_dvd_of_dvd hdq) (ZMod (q' / d)) (↑u_aj⁻¹ : ZMod q') =
        (↑u_aj'⁻¹ : ZMod (q' / d)) := by
      have hu' : (u_aj' : ZMod (q' / d)) = ZMod.castHom (Nat.div_dvd_of_dvd hdq) (ZMod (q' / d)) (u_aj : ZMod q') := by
        simp only [u_aj, u_aj', ZMod.coe_unitOfCoprime, map_natCast]
      have h1 : ZMod.castHom (Nat.div_dvd_of_dvd hdq) (ZMod (q' / d)) (↑u_aj⁻¹ : ZMod q') * (u_aj' : ZMod (q' / d)) = 1 := by
        rw [hu', ← map_mul, Units.inv_mul, map_one]
      calc ZMod.castHom (Nat.div_dvd_of_dvd hdq) (ZMod (q' / d)) (↑u_aj⁻¹ : ZMod q')
          = ZMod.castHom (Nat.div_dvd_of_dvd hdq) (ZMod (q' / d)) (↑u_aj⁻¹ : ZMod q') *
              ((u_aj' : ZMod (q' / d)) * (↑u_aj'⁻¹ : ZMod (q' / d))) := by rw [Units.mul_inv, mul_one]
        _ = (ZMod.castHom (Nat.div_dvd_of_dvd hdq) (ZMod (q' / d)) (↑u_aj⁻¹ : ZMod q') * (u_aj' : ZMod (q' / d))) *
              (↑u_aj'⁻¹ : ZMod (q' / d)) := by rw [mul_assoc]
        _ = (↑u_aj'⁻¹ : ZMod (q' / d)) := by rw [h1, one_mul]
    dsimp only [w]
    simp only [Units.val_mul, Units.val_neg, Units.val_one, map_mul, map_neg, map_one,
      u_h, ZMod.coe_unitOfCoprime, map_natCast, hinv_cast, u_h']
    ring
  rw [hprod_eq, hw_cast, Int.cast_mul, Int.cast_neg, neg_mul, kloostermanSum_neg_both]
  rw [mul_comm (u_h' : ZMod (q' / d)), kloostermanSum_transfer_unit _ _ (u_h' : ZMod (q' / d)) u_aj'⁻¹]
  rw [kloostermanSum_swap]
  simp only [u_h', u_aj', ZMod.coe_unitOfCoprime, Int.cast_natCast]

end Bfi47Scs
