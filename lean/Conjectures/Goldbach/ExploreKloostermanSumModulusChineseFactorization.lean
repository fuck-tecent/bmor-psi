import Mathlib

namespace KlooCRT

def units (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (fun x => Nat.Coprime x n)

private theorem coprime_mod_iff (x n : ℕ) : Nat.Coprime (x % n) n ↔ Nat.Coprime x n := by
  simp only [Nat.Coprime, ← Nat.gcd_rec n x, Nat.gcd_comm n x]

theorem mod_mem_units {x n : ℕ} (hn : 2 ≤ n) (h : Nat.Coprime x n) : x % n ∈ units n := by
  have hc := (coprime_mod_iff x n).mpr h
  have hne : x % n ≠ 0 := by
    intro e
    rw [e, Nat.coprime_zero_left] at hc
    omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Nat.mod_lt _ (by omega)).le⟩, hc⟩

private theorem lt_of_mem_units {x n : ℕ} (hn : 2 ≤ n) (hx : x ∈ units n) : x < n := by
  obtain ⟨hmem, hcop⟩ := Finset.mem_filter.mp hx
  refine lt_of_le_of_ne (Finset.mem_Icc.mp hmem).2 ?_
  intro e
  subst x
  rw [Nat.coprime_self] at hcop
  omega

theorem sum_units_crt {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hrs : Nat.Coprime r s)
    (h : ℕ → ℕ → ℂ) :
    (∑ x ∈ units (r*s), h (Nat.mod x r) (Nat.mod x s)) = ∑ u ∈ units r, ∑ v ∈ units s, h u v := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun x _ => (x % r, x % s)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    have hcop := Nat.coprime_mul_iff_right.mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_product.mpr ⟨mod_mem_units hr hcop.1, mod_mem_units hs hcop.2⟩
  · intro x hx y hy he
    have hxyr : Nat.ModEq r x y := congrArg Prod.fst he
    have hxys : Nat.ModEq s x y := congrArg Prod.snd he
    have hm : 2 ≤ r*s := by nlinarith
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hrs).mp ⟨hxyr,hxys⟩).eq_of_lt_of_lt
      (lt_of_mem_units hm hx) (lt_of_mem_units hm hy)
  · rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
    let z := Nat.chineseRemainder hrs u v
    have hzr : z.val % r = u := Eq.trans z.property.1 (Nat.mod_eq_of_lt (lt_of_mem_units hr hu))
    have hzs : z.val % s = v := Eq.trans z.property.2 (Nat.mod_eq_of_lt (lt_of_mem_units hs hv))
    have hcop : Nat.Coprime z.val (r*s) := by
      rw [Nat.coprime_mul_iff_right, ← coprime_mod_iff z.val r, ← coprime_mod_iff z.val s, hzr, hzs]
      exact ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩
    have hzlt : z.val < r*s := Nat.chineseRemainder_lt_mul hrs _ _ (by omega) (by omega)
    have hzpos : 0 < z.val := by
      by_contra! hz
      have hzero : z.val = 0 := by omega
      rw [hzero, Nat.zero_mod] at hzr
      have hu1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
      omega
    exact ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hzpos,hzlt.le⟩,hcop⟩, Prod.ext hzr hzs⟩

end KlooCRT

namespace KloostermanCRT

theorem phase_crt {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) {A c d : ℤ}
    (h : A ≡ (s : ℤ) * c + (r : ℤ) * d [ZMOD (r : ℤ) * (s : ℤ)]) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (A : ℂ) / (((r * s : ℕ) : ℝ) : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) / (r : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (s : ℂ)) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  have he : A = (s : ℤ) * c + (r : ℤ) * d + (r : ℤ) * (s : ℤ) * k := by
    linarith only [hk]
  have hC := congrArg (fun z : ℤ => (z : ℂ)) he
  push_cast at hC
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  let τ : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  change Complex.exp (τ * (A : ℂ) / (((r * s : ℕ) : ℝ) : ℂ)) =
    Complex.exp (τ * (c : ℂ) / (r : ℂ)) * Complex.exp (τ * (d : ℂ) / (s : ℂ))
  rw [Complex.ofReal_natCast, Nat.cast_mul, hC]
  have e : τ * ((s : ℂ) * c + (r : ℂ) * d + (r : ℂ) * (s : ℂ) * k) /
      ((r : ℂ) * (s : ℂ)) =
      (τ * c / r + τ * d / s) + (k : ℂ) * τ := by
    field_simp [hr', hs']
  rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end KloostermanCRT

namespace KloostermanCRT

private theorem component_modEq {q t tInv x Xinv localInv : ℕ} (a b : ℤ)
    (hq : 2 ≤ q) (ht : (t * tInv) % q = 1)
    (hx : x * Xinv ≡ 1 [MOD q]) (hu : ((x % q) * localInv) % q = 1) :
    a * (x : ℤ) + b * (Xinv : ℤ) ≡
      (t : ℤ) * (a * (tInv : ℤ) * ((x % q : ℕ) : ℤ) +
        b * (tInv : ℤ) * (localInv : ℤ)) [ZMOD (q : ℤ)] := by
  have to_zmod {y z : ℕ} (h : (y * z) % q = 1) :
      (y : ZMod q) * (z : ZMod q) = 1 := by
    have h' : y * z ≡ 1 [MOD q] := h.trans (Nat.mod_eq_of_lt (by omega : 1 < q)).symm
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h'
  have hX : (x : ZMod q) * (Xinv : ZMod q) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
  have hU : (x : ZMod q) * (localInv : ZMod q) = 1 := by
    simpa only [ZMod.natCast_mod] using to_zmod hu
  have heq : (Xinv : ZMod q) = (localInv : ZMod q) := by
    calc (Xinv : ZMod q) = (Xinv : ZMod q) * ((x : ZMod q) * localInv) := by rw [hU, mul_one]
         _ = ((x : ZMod q) * Xinv) * localInv := by ring
         _ = localInv := by rw [hX, one_mul]
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  push_cast
  rw [heq]
  have hOne := to_zmod ht
  linear_combination -((a : ZMod q) * x + (b : ZMod q) * localInv) * hOne

theorem summand_modEq {r s r_inv s_inv x : ℕ} (a b : ℤ)
    (inv_r inv_s inv_rs : ℕ → ℕ)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hrs : Nat.Coprime r s)
    (hr_inv : (r * r_inv) % s = 1) (hs_inv : (s * s_inv) % r = 1)
    (hrx : ((x % r) * inv_r (x % r)) % r = 1)
    (hsx : ((x % s) * inv_s (x % s)) % s = 1)
    (hrst : (x * inv_rs x) % (r * s) = 1) :
    a * (x : ℤ) + b * (inv_rs x : ℤ) ≡
      (s : ℤ) * (a * (s_inv : ℤ) * ((x % r : ℕ) : ℤ) +
        b * (s_inv : ℤ) * (inv_r (x % r) : ℤ)) +
      (r : ℤ) * (a * (r_inv : ℤ) * ((x % s : ℕ) : ℤ) +
        b * (r_inv : ℤ) * (inv_s (x % s) : ℤ)) [ZMOD (r : ℤ) * (s : ℤ)] := by
  have hx : x * inv_rs x ≡ 1 [MOD r * s] :=
    hrst.trans (Nat.mod_eq_of_lt (by nlinarith : 1 < r*s)).symm
  have hR := component_modEq a b hr hs_inv (hx.of_dvd (dvd_mul_right r s)) hrx
  have hS := component_modEq a b hs hr_inv (hx.of_dvd (dvd_mul_left s r)) hsx
  apply (Int.modEq_and_modEq_iff_modEq_mul (m := (r : ℤ)) (n := (s : ℤ)) hrs).mp
  constructor
  · exact hR.trans Int.modEq_add_fac_self.symm
  · rw [add_comm ((s : ℤ) * _) ((r : ℤ) * _)]
    exact hS.trans Int.modEq_add_fac_self.symm

end KloostermanCRT

theorem Conjectures.Goldbach.ExploreKloostermanSumModulusChineseFactorization : (letI := Classical.propDecidable;
∀ (r s r_inv s_inv : ℕ) (a b : ℤ) (inv_r inv_s inv_rs : ℕ → ℕ),
  2 ≤ r → 2 ≤ s → Nat.Coprime r s →
  (r * r_inv) % s = 1 → (s * s_inv) % r = 1 →
  (∀ x ∈ Finset.Icc 1 r, Nat.Coprime x r → (x * inv_r x) % r = 1) →
  (∀ x ∈ Finset.Icc 1 s, Nat.Coprime x s → (x * inv_s x) % s = 1) →
  (∀ x ∈ Finset.Icc 1 (r * s), Nat.Coprime x (r * s) → (x * inv_rs x) % (r * s) = 1) →
  (∑ x ∈ (Finset.Icc 1 (r * s)).filter (fun x : ℕ => Nat.Coprime x (r * s)),
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((a : ℂ) * (x : ℂ) + (b : ℂ) * ((inv_rs x : ℕ) : ℂ)) / (((r * s : ℕ) : ℝ) : ℂ))) =
  (∑ x ∈ (Finset.Icc 1 r).filter (fun x : ℕ => Nat.Coprime x r),
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((a : ℂ) * (s_inv : ℂ) * (x : ℂ) + (b : ℂ) * (s_inv : ℂ) * ((inv_r x : ℕ) : ℂ)) / (r : ℂ))) *
  (∑ y ∈ (Finset.Icc 1 s).filter (fun y : ℕ => Nat.Coprime y s),
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((a : ℂ) * (r_inv : ℂ) * (y : ℂ) + (b : ℂ) * (r_inv : ℂ) * ((inv_s y : ℕ) : ℂ)) / (s : ℂ)))) := by
  classical
  intro r s ri si a b ir invS irs hr hs hrs hri hsi hir his hirs
  let leftPhase (u : ℕ) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((a : ℂ) * si * u + (b : ℂ) * si * ir u) / (r : ℂ))
  let rightPhase (v : ℕ) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((a : ℂ) * ri * v + (b : ℂ) * ri * invS v) / (s : ℂ))
  let totalPhase (x : ℕ) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((a : ℂ)*x + (b : ℂ)*irs x) / (((r*s : ℕ) : ℝ) : ℂ))
  have eqU (n : ℕ) [DecidablePred (fun x : ℕ => Nat.Coprime x n)] :
      (Finset.Icc 1 n).filter (fun x : ℕ => Nat.Coprime x n) = KlooCRT.units n := by
    ext x
    simp only [KlooCRT.units, Finset.mem_filter]
  simp only [eqU]
  change (∑ x ∈ KlooCRT.units (r*s), totalPhase x) =
    (∑ u ∈ KlooCRT.units r, leftPhase u) * (∑ v ∈ KlooCRT.units s, rightPhase v)
  calc
    _ = ∑ x ∈ KlooCRT.units (r*s), leftPhase (Nat.mod x r) * rightPhase (Nat.mod x s) := by
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨hI,hxunit⟩ := Finset.mem_filter.mp hx
      have hparts := Nat.coprime_mul_iff_right.mp hxunit
      obtain ⟨hIu,hU⟩ := Finset.mem_filter.mp (KlooCRT.mod_mem_units hr hparts.1)
      obtain ⟨hIv,hV⟩ := Finset.mem_filter.mp (KlooCRT.mod_mem_units hs hparts.2)
      have hcongr := KloostermanCRT.summand_modEq a b ir invS irs hr hs hrs hri hsi
        (hir (x % r) hIu hU) (his (x % s) hIv hV) (hirs x hI hxunit)
      have h := KloostermanCRT.phase_crt hr hs hcongr
      have rem (n : ℕ) : x % n = Nat.mod x n := rfl
      simpa only [rem, totalPhase, leftPhase, rightPhase, Int.cast_add, Int.cast_mul, Int.cast_natCast] using h
    _ = ∑ u ∈ KlooCRT.units r, ∑ v ∈ KlooCRT.units s, leftPhase u * rightPhase v :=
      KlooCRT.sum_units_crt hr hs hrs (fun u v => leftPhase u * rightPhase v)
    _ = _ := by rw [Finset.sum_mul]; simp only [Finset.mul_sum]
