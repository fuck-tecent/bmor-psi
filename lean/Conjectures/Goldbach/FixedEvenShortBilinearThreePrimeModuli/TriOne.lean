import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFiber
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriGeomKernel
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriGeom
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOneApply

/- TriComplete -/
section

/-! Complete the sum by writing q = n/j - x, so n - qj = jx.
The new variable x runs through the units, including when the modulus is one. -/

open Finset Goldbach.Dyadic2k.HighModulus
namespace Tri
noncomputable section

variable {s s' t n j : ℕ} [NeZero n] [NeZero t]

private theorem units_recip {c : ℕ} {a b : ZMod c} (ha : IsUnit a) (hb : IsUnit b) :
    (a*b)⁻¹ = a⁻¹*b⁻¹ := by
  apply ZMod.inv_eq_of_mul_eq_one
  rw [mul_mul_mul_comm, ZMod.mul_inv_of_unit _ ha, ZMod.mul_inv_of_unit _ hb, mul_one]

private theorem cancel_recip {c : ℕ} {s j : ZMod c} (hs : IsUnit s) (hj : IsUnit j)
    (a : ZMod c) (x : (ZMod c)ˣ) :
    a*j*(s*(j*x))⁻¹ = a*s⁻¹*(↑x⁻¹ : ZMod c) := by
  rw [units_recip hs (hj.mul x.isUnit), units_recip hj x.isUnit, ZMod.inv_coe_unit]
  calc
    _ = a*s⁻¹*(↑x⁻¹ : ZMod c)*(j*j⁻¹) := by ring
    _ = _ := by rw [ZMod.mul_inv_of_unit _ hj, mul_one]

private theorem combine_recip {c : ℕ} {s s' : ZMod c} (hs : IsUnit s) (hs' : IsUnit s')
    (A h h' x : ZMod c) :
    A*h*s⁻¹*x + -(A*h'*s'⁻¹*x) =
      A*(h*s'-h'*s)*(s*s')⁻¹*x := by
  rw [units_recip hs hs']
  calc
    _ = A*h*s⁻¹*x*(s'*s'⁻¹) - A*h'*s'⁻¹*x*(s*s⁻¹) := by
      rw [ZMod.mul_inv_of_unit _ hs, ZMod.mul_inv_of_unit _ hs', mul_one, mul_one,
        sub_eq_add_neg]
    _ = _ := by ring

private theorem offset_char (hj : j.Coprime (n*t)) (m : ℤ) :
    ZMod.stdAddChar ((n:ZMod (n*t))*((m:ZMod (n*t))*(j:ZMod (n*t))⁻¹)) =
      ZMod.stdAddChar ((m:ZMod t)*(j:ZMod t)⁻¹) := by
  let π := ZMod.castHom (dvd_mul_left t n) (ZMod t)
  have hi : π (j:ZMod (n*t))⁻¹ = (j:ZMod t)⁻¹ := by
    refine (ZMod.inv_eq_of_mul_eq_one _ _ _ ?_).symm
    simpa only [map_mul, map_natCast, map_one] using
      congrArg π (ZMod.coe_mul_inv_eq_one _ hj)
  have hπ (x : ZMod (n*t)) :
      ZMod.stdAddChar ((n:ZMod (n*t))*x) = ZMod.stdAddChar (π x) := by
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, (k:ZMod (n*t)) = x :=
      ⟨x.val, by rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩
    rw [map_intCast, ← Int.cast_natCast n, ← Int.cast_mul, ZMod.stdAddChar_coe,
      ZMod.stdAddChar_coe]
    congr 1
    push_cast
    have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have ht : (t:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne t
    field_simp
  rw [hπ, map_mul, hi, map_intCast]

private theorem unit_sum {c : ℕ} [NeZero c] {j : ZMod c} (hj : IsUnit j) (n : ZMod c)
    (f : ZMod c → ZMod c → ℂ) :
    (∑ q : ZMod c, if IsUnit (n-q*j) then f q (n-q*j) else 0) =
      ∑ x : (ZMod c)ˣ, f (n*j⁻¹ - x) (j*x) := by
  have h (x : ZMod c) : n - (n*j⁻¹ - x)*j = j*x := by
    rw [sub_mul, mul_assoc, ZMod.inv_mul_of_unit _ hj]
    ring
  rw [← sum_filter]
  symm
  refine sum_bij (fun x _ => n*j⁻¹ - (x:ZMod c)) ?_ ?_ ?_ ?_
  · intro x _
    rw [mem_filter, h]
    exact ⟨mem_univ _, hj.mul x.isUnit⟩
  · intro x _ y _ he
    exact Units.ext (sub_right_injective he)
  · intro q hq
    have hu := (mem_filter.mp hq).2
    have hv : IsUnit (n*j⁻¹ - q) := by
      have hv' := h (n*j⁻¹ - q)
      rw [sub_sub_cancel] at hv'
      rw [hv'] at hu
      exact isUnit_of_mul_isUnit_right hu
    exact ⟨hv.unit, mem_univ _, by rw [hv.unit_spec, sub_sub_cancel]⟩
  · intro x _
    rw [h]

theorem complete_one (hj : j.Coprime (n*t)) (hs : s.Coprime (n*t))
    (hs' : s'.Coprime (n*t)) (A : ℕ) (h h' m : ℤ) :
    completeOne A s s' t n j h h' m =
      ZMod.stdAddChar ((m:ZMod t)*(j:ZMod t)⁻¹) *
      kloostermanSum (n*t) (-(m:ZMod (n*t)))
        ((((A:ℤ)*(h*s'-h'*s) : ℤ) : ZMod (n*t)) * ((s*s':ℕ) : ZMod (n*t))⁻¹) := by
  have uj := (ZMod.isUnit_iff_coprime _ _).mpr hj
  have us := (ZMod.isUnit_iff_coprime _ _).mpr hs
  have us' := (ZMod.isUnit_iff_coprime _ _).mpr hs'
  rw [completeOne_eq, ← offset_char hj, kloostermanSum, Finset.mul_sum]
  simp only [mul_ite, mul_zero]
  have hsum := unit_sum uj (n:ZMod (n*t)) (fun q y =>
    ZMod.stdAddChar ((m:ZMod (n*t))*q) *
      (phaseOne A s t n y.val j h * star (phaseOne A s' t n y.val j h')))
  refine hsum.trans (sum_congr rfl fun x _ => ?_)
  rw [phaseOne_eq, phaseOne_eq, ZMod.natCast_zmod_val, cancel_recip us uj,
    cancel_recip us' uj, Complex.star_def, ← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul, combine_recip us us',
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  ring

theorem complete_one_non (hj : ¬ j.Coprime n) (A s s' : ℕ) (h h' m : ℤ) :
    completeOne A s s' t n j h h' m = 0 := by
  rw [completeOne_eq]
  refine sum_eq_zero fun q _ => ?_
  have hu : ¬ IsUnit ((n:ZMod (n*t))-q*j) := by
    intro hq
    have hh := hq.map (ZMod.castHom (dvd_mul_right n t) (ZMod n))
    rw [map_sub, map_mul, map_natCast, map_natCast, ZMod.natCast_self, zero_sub,
      ← neg_mul] at hh
    exact hj ((ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_right hh))
  rw [ite_eq_right hu, mul_zero]

theorem complete_one_same (hj : j.Coprime (n*t)) (hs : s.Coprime (n*t))
    (A : ℕ) (h h' m : ℤ) :
    completeOne A s s t n j h h' m =
      ZMod.stdAddChar ((m:ZMod t)*(j:ZMod t)⁻¹) *
      kloostermanSum (n*t) (-(m:ZMod (n*t)))
        ((((A:ℤ)*(h-h') : ℤ) : ZMod (n*t)) * (s : ZMod (n*t))⁻¹) := by
  have us := (ZMod.isUnit_iff_coprime _ _).mpr hs
  rw [complete_one hj hs hs]
  congr 2
  push_cast
  rw [units_recip us us]
  calc
    _ = (A:ZMod (n*t))*(h-h')*(s:ZMod (n*t))⁻¹*((s:ZMod (n*t))*(s:ZMod (n*t))⁻¹) := by ring
    _ = _ := by rw [ZMod.mul_inv_of_unit _ us, mul_one]

theorem complete_klo (hj : j.Coprime (n*t)) (hs : s.Coprime (n*t))
    (hs' : s'.Coprime (n*t)) (A : ℕ) (h h' m : ℤ)
    (hr : (if s=s' then s else s*s').Coprime (n*t)) :
    completeOne A s s' t n j h h' m =
      ZMod.stdAddChar ((m:ZMod t)*(j:ZMod t)⁻¹) *
      kloostermanSum (n*t) (-(m:ZMod (n*t)))
        ((↑(ZMod.unitOfCoprime _ hr)⁻¹ : ZMod (n*t)) *
          (((if s=s' then h-h' else h*s'-h'*s : ℤ) : ZMod (n*t)) * A)) := by
  rw [← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime]
  by_cases hss : s = s'
  · subst s'
    rw [complete_one_same hj hs, ite_eq_left rfl, ite_eq_left rfl,
      Int.cast_mul, Int.cast_natCast, mul_comm _ (s:ZMod (n*t))⁻¹, mul_comm (A:ZMod (n*t))]
  · rw [complete_one hj hs hs', ite_eq_right hss, ite_eq_right hss,
      Int.cast_mul, Int.cast_natCast, mul_comm _ ((s*s':ℕ) : ZMod (n*t))⁻¹,
      mul_comm (A:ZMod (n*t))]

theorem complete_one_zero (hj : j.Coprime (n*t)) (hs : s.Coprime (n*t))
    (hs' : s'.Coprime (n*t)) (A : ℕ) (h h' : ℤ) :
    completeOne A s s' t n j h h' 0 =
      kloostermanSum (n*t) 0 (((A:ℤ)*(h*s'-h'*s) : ℤ) : ZMod (n*t)) := by
  have hc := Nat.coprime_mul_iff_left.mpr (And.intro hs hs')
  rw [complete_one hj hs hs', Int.cast_zero, Int.cast_zero, zero_mul, neg_zero,
    AddChar.map_zero_eq_one, one_mul, mul_comm _ ((s*s':ℕ):ZMod (n*t))⁻¹,
    ← ZMod.coe_unitOfCoprime (s*s') hc, ZMod.inv_coe_unit,
    kloostermanSum_transfer_unit, mul_zero]

end
end Tri

end

/- TriGeomComplete -/
section

/-! Reinsert coprimality with the shift by Möbius inversion.
The divisor identity follows Goldbach-Proofs, BB.First.moebius_coprime
(PortWangSieveSbbSameBandPairLowerPremise.MixBound, Apache-2.0). -/

open Finset Filter
noncomputable section
namespace Tri
namespace Geom

private theorem coprime_weight {j : ℕ} (hj : 0 < j) (n : ℕ) :
    (∑ d ∈ j.divisors.filter (· ∣ n), (ArithmeticFunction.moebius d : ℂ)) =
      if j.Coprime n then 1 else 0 := by
  have hm : j.divisors.filter (· ∣ n) = (j.gcd n).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hj.ne',
      (Nat.gcd_pos_of_pos_left n hj).ne', ne_eq, not_false_eq_true, and_true]
  rw [hm, ← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  simp only [Nat.coprime_iff_gcd_eq_one, Int.cast_ite, Int.cast_zero, Int.cast_one]

theorem moebius_bound {j : ℕ} (hj : 0 < j) (S : Finset ℕ) (f g : ℕ → ℂ) (C : ℝ)
    (h : ∀ n ∈ S, f n = if j.Coprime n then g n else 0)
    (hb : ∀ d ∈ j.divisors, ‖∑ n ∈ S.filter (d ∣ ·), g n‖ ≤ C) :
    ‖∑ n ∈ S, f n‖ ≤ (j.divisors.card:ℝ) * C := by
  have he : (∑ n ∈ S, f n) = ∑ d ∈ j.divisors, (ArithmeticFunction.moebius d : ℂ) *
      ∑ n ∈ S.filter (d ∣ ·), g n := by
    simp only [sum_filter, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [h n hn, ← sum_filter, ← sum_mul, coprime_weight hj n]
    simp only [ite_mul, one_mul, zero_mul]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ j.divisors, C := by
      refine sum_le_sum fun d hd => ?_
      rw [norm_mul]
      have h₁ : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans (hb d hd)
    _ = _ := by simp

theorem complete_eq {s s' t n j : ℕ} [NeZero n] [NeZero t] (hj : j.Coprime t)
    (hs : (s*s').Coprime (n*t)) (A : ℕ) (h h' m : ℤ) :
    completeOne A s s' t n j h h' m =
      if j.Coprime n then geomOne A s s' t n j h h' m else 0 := by
  split
  · rename_i hn
    have hr := level_coprime.mpr hs
    obtain ⟨hs, hs'⟩ := Nat.coprime_mul_iff_left.mp hs
    exact (complete_klo (Nat.coprime_mul_iff_right.mpr ⟨hn,hj⟩) hs hs' A h h' m hr).trans
      (geomOne_eq A j h h' m hr).symm
  · rename_i hn
    exact complete_one_non hn A s s' h h' m

end Geom
theorem geom_complete : ∀ᶠ x : ℕ in atTop, ∀ {D Q U E s s' t j : ℕ},
    Scale x D Q U → 0 < E → 0 < j → (E:ℝ)*j ≤ F Q U →
    s.Prime → s'.Prime → D ≤ s → s ≤ 2*D → D ≤ s' → s' ≤ 2*D → D ≤ t → t ≤ 2*D →
    Odd (s*s') → Odd t → (s*s').Coprime t → (E*(2*x)).Coprime (s*s'*t) →
    j.Coprime (E*(2*x)) → j.Coprime (s*s'*t) →
    ∀ A : Finset (ℤ × ℤ), (∀ z ∈ A,
      z.1 ∈ Slope.freq ⌊L x * B x D Q U⌋₊ ∧ z.2 ∈ Slope.freq ⌊L x * B x D Q U⌋₊ ∧
      z.1*s' - z.2*s ≠ 0) →
    ∀ a : ℤ → ℤ → ℤ → ℂ,
    (∀ z ∈ A, ∀ m ∈ Slope.freq ⌊L x * F Q U * D / E⌋₊, ‖a z.1 z.2 m‖ ≤ 1) →
    ‖∑ n ∈ (Icc 1 (4*U)).filter (fun n => (s*s').Coprime n),
      ∑ z ∈ A, ∑ m ∈ Slope.freq ⌊L x * F Q U * D / E⌋₊,
        a z.1 z.2 m * (Wc ((n:ℝ)/U) * Wh ((m:ℝ)*E*Q/((n:ℝ)*t)) *
          completeOne (E*(2*x)) s s' t n j z.1 z.2 m / ((n:ℂ)*t))‖ ≤
      (if s = s' then (D:ℝ) else 1) * U * (x:ℝ)^(-0.005:ℝ) := by
  filter_upwards [geom_sum, BB.Spectrum.Sel.budget_eventually 0.01 (by norm_num)] with x hg hτ
  intro D Q U E s s' t j h he hj hej hs hs' hds hsu hds' hsu' hdt htu
    ho hot hst hco hjc hjsst A ha a hw
  let g := fun n : ℕ => ∑ z ∈ A, ∑ m ∈ Slope.freq ⌊L x * F Q U * D / E⌋₊,
    a z.1 z.2 m * (Wc ((n:ℝ)/U) * Wh ((m:ℝ)*E*Q/((n:ℝ)*t)) *
      geomOne (E*(2*x)) s s' t n j z.1 z.2 m / ((n:ℂ)*t))
  let Z : ℝ := if s = s' then D else 1
  have hZ : 0 ≤ Z := by unfold Z; split <;> positivity
  have hx : 0 < x := by have := h.hx; omega
  refine (Geom.moebius_bound hj _ _ g (Z * U * (x:ℝ)^(-0.006:ℝ)) ?_ ?_).trans ?_
  · intro n hn
    obtain ⟨hn,hns⟩ := mem_filter.mp hn
    let : NeZero n := ⟨(show 0 < n from (mem_Icc.mp hn).1).ne'⟩
    let : NeZero t := ⟨(h.hd.trans_le hdt).ne'⟩
    have heq := Geom.complete_eq (Nat.coprime_mul_iff_right.mp hjsst).2
      (Nat.coprime_mul_iff_right.mpr ⟨hns,hst⟩) (E*(2*x))
    by_cases hcp : j.Coprime n
    · simp only [heq, ite_eq_left hcp, g]
    · simp [heq, hcp]
  · intro d hd
    have hdj := Nat.dvd_of_mem_divisors hd
    have hed : (E:ℝ)*d ≤ F Q U :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_dvd hj hdj))
        (Nat.cast_nonneg E)).trans hej
    have heq : (Icc 1 (4*U)).filter (fun n => (s*s').Coprime n ∧ d ∣ n) =
        (Icc 1 (4*U)).filter (fun n => d ∣ n ∧ (s*s').Coprime n) := by
      ext n
      simp only [mem_filter, and_comm]
    rw [filter_filter, heq]
    exact hg (j := j) h he (Nat.pos_of_mem_divisors hd) hed hs hs' hds hsu hds' hsu' hdt htu
      ho hot hst hco (hjc.of_dvd_left hdj) (hjsst.of_dvd_left hdj) A ha a hw
  · have hjx : j ≤ x := by
      have hu : 1 ≤ (E:ℝ) := by exact_mod_cast he
      have hl := (le_mul_of_one_le_left (Nat.cast_nonneg j) hu).trans
        (hej.trans (Geom.sizes h).2.1)
      exact_mod_cast hl
    have htau := hτ.tau j (by
      have h₁ := Nat.le_self_pow (by decide : 10 ≠ 0) x
      have h₂ := Nat.le_self_pow (by decide : 2 ≠ 0) (x^10)
      omega)
    calc
      _ ≤ (x:ℝ)^(0.01/10:ℝ) * (Z * U * (x:ℝ)^(-0.006:ℝ)) :=
        mul_le_mul_of_nonneg_right htau (by positivity)
      _ = Z * U * ((x:ℝ)^(0.01/10:ℝ) * (x:ℝ)^(-0.006:ℝ)) := by ring
      _ = Z * U * (x:ℝ)^(-0.005:ℝ) := by
        rw [← Real.rpow_add (by positivity : 0 < (x:ℝ))]
        norm_num

end Tri
end

end

/- TriOne -/
section

namespace Tri
open Filter

theorem fiber_one : ∀ᶠ x : ℕ in atTop, ∀ {D Q U E p t j : ℕ},
    Cluster x D Q U E p t j → p = 1 → FiberAt x D Q U E p t j (ks x D Q U E) :=
  fiber_one_of geom_complete

end Tri

end
