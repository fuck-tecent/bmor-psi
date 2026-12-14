import Mathlib
import Conjectures.SieveParity.KloostermanPrimePowerWeil
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.WeilLFunction

namespace FouvryMichelCorrelation

def residues (p : ℕ) (h : ℤ) : Finset ℕ :=
  (Finset.Icc 1 (p - 1)).filter (fun x : ℕ => ¬ ((p : ℤ) ∣ ((x : ℤ) + h)))

def points (p : ℕ) [NeZero p] (h : ZMod p) : Finset (ZMod p) :=
  Finset.univ.filter (fun x => x ≠ 0 ∧ x + h ≠ 0)

noncomputable def phaseSum (p : ℕ) [Fact p.Prime] (a b h : ZMod p) : ℂ :=
  ∑ x ∈ points p h, ZMod.stdAddChar (a * x⁻¹ - a * (x + h)⁻¹ + b * x)

theorem sum_eq_phaseSum (p : ℕ) [Fact p.Prime] (a b h : ℤ) :
    (∑ x ∈ residues p h,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((a * ((x : ZMod p)⁻¹.val : ℤ) -
           a * ((((x : ℤ) + h : ℤ) : ZMod p)⁻¹.val : ℤ) +
           b * (x : ℤ)) : ℤ) : ℂ) / (p : ℂ))) = phaseSum p a b h := by
  classical
  unfold phaseSum
  apply Finset.sum_bij (fun (x : ℕ) _ => (x : ZMod p))
  · intro x hx
    obtain ⟨hxI, hh⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hxI
    have hp := (Fact.out : p.Prime).pos
    have hxlt : x < p := by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro he
      have := congrArg ZMod.val he
      simp [ZMod.val_natCast_of_lt hxlt, Nat.ne_of_gt hx1] at this
    · intro he
      apply hh
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa using he
  · intro x hx y hy he
    have hp := (Fact.out : p.Prime).pos
    have hx2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    have hy2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
    have hxlt : x < p := by omega
    have hylt : y < p := by omega
    simpa [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] using congrArg ZMod.val he
  · intro y hy
    obtain ⟨_, hy0, hyh⟩ := Finset.mem_filter.mp hy
    refine ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ZMod.natCast_zmod_val y⟩
    · have : y.val ≠ 0 := by simpa using hy0
      omega
    · have := y.val_lt
      omega
    · intro hd
      apply hyh
      have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
      simpa using he
  · intro x _
    rw [← ZMod.stdAddChar_coe]
    congr 1
    push_cast
    simp

theorem card_points (p : ℕ) [Fact p.Prime] (h : ZMod p) (hh : h ≠ 0) :
    (points p h).card = p - 2 := by
  classical
  have he : points p h = ((Finset.univ : Finset (ZMod p)).erase 0).erase (-h) := by
    ext x
    simp [points, eq_neg_iff_add_eq_zero, and_comm]
  rw [he, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _)]
  · simp [ZMod.card]
    omega
  · simp [hh]

theorem small_prime (p : ℕ) [Fact p.Prime] (a b h : ZMod p)
    (hh : h ≠ 0) (hp : p ≤ 19) : ‖phaseSum p a b h‖ ≤ 4 * Real.sqrt p := by
  have hp2 := (Fact.out : p.Prime).two_le
  calc
    ‖phaseSum p a b h‖ ≤ ∑ x ∈ points p h,
        ‖ZMod.stdAddChar (a * x⁻¹ - a * (x + h)⁻¹ + b * x)‖ := norm_sum_le _ _
    _ = (p : ℝ) - 2 := by
      simp [card_points p h hh, Nat.cast_sub hp2]
    _ ≤ 4 * Real.sqrt p := by
      have hu : (p : ℝ) ≤ 19 := by exact_mod_cast hp
      have hl : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p)
      have hprod := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)
      by_contra! hn
      have := mul_self_lt_mul_self (by positivity : 0 ≤ 4 * Real.sqrt (p : ℝ)) hn
      nlinarith

end FouvryMichelCorrelation

namespace FouvryMichelCorrelation

open Finset Conjectures.SieveParity.KloostermanPrimePowerWeil_aux

variable {p : ℕ} [Fact p.Prime]

/-- At the two regular denominators the reciprocal difference has positive coefficient. -/
theorem mobius_phase (a h x : ZMod p) (hh : h ≠ 0) (hx : x ≠ 0) (hxh : x + h ≠ 0) :
    a / x - a / (x + h) =
      (a / h) * (x / (x + h) + (x / (x + h))⁻¹ - 2) := by
  rw [inv_div]
  field_simp [hx, hh, hxh]
  ring

private theorem mobius_left (h x : ZMod p) (hh : h ≠ 0) (hx : x + h ≠ 0) :
    h * (x / (x + h)) / (1 - x / (x + h)) = x := by
  have he : 1 - x / (x + h) = h / (x + h) := by
    field_simp [hx]
    ring
  rw [he]
  field_simp [hx, hh]

/-- The missing point of the complete sum is one, where the shifted phase vanishes. -/
theorem untwisted_eq_kloosterman (a h : ZMod p) (hh : h ≠ 0) :
    (∑ x ∈ univ.filter (fun x : ZMod p => x ≠ 0 ∧ x + h ≠ 0),
      ZMod.stdAddChar (a / x - a / (x + h))) =
      ZMod.stdAddChar (-(2 * (a / h))) *
        completeKloosterman p (a / h) ((a / h).val : ℤ) - 1 := by
  classical
  let c := a / h
  let s := univ.filter (fun t : ZMod p => t ≠ 0)
  let g := fun t : ZMod p => ZMod.stdAddChar (c * (t + t⁻¹ - 2))
  have h1 : (1 : ZMod p) ∈ s := by simp [s]
  have hg1 : g 1 = 1 := by simp [g, sub_self, one_add_one_eq_two]
  have hchange :
      (∑ x ∈ univ.filter (fun x : ZMod p => x ≠ 0 ∧ x + h ≠ 0),
        ZMod.stdAddChar (a / x - a / (x + h))) = ∑ t ∈ s.erase 1, g t := by
    apply sum_bij (fun (x : ZMod p) _ => x / (x + h))
    · intro x hx
      obtain ⟨hx0, hxh⟩ := (mem_filter.mp hx).2
      apply mem_erase.mpr
      refine ⟨?_, mem_filter.mpr ⟨mem_univ _, div_ne_zero hx0 hxh⟩⟩
      intro he
      have he' := (div_eq_iff hxh).mp he
      apply hh
      linear_combination -he'
    · intro x hx y hy he
      have hx' := ((mem_filter.mp hx).2).2
      have hy' := ((mem_filter.mp hy).2).2
      simpa only [mobius_left h x hh hx', mobius_left h y hh hy'] using
        congrArg (fun t : ZMod p => h * t / (1 - t)) he
    · intro t ht
      obtain ⟨ht1, htS⟩ := mem_erase.mp ht
      have ht0 := (mem_filter.mp htS).2
      have hd : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
      let x := h * t / (1 - t)
      have he : x + h = h / (1 - t) := by
        dsimp [x]
        field_simp [hd]
        ring
      have hxh : x + h ≠ 0 := by rw [he]; exact div_ne_zero hh hd
      refine ⟨x, mem_filter.mpr ⟨mem_univ _, div_ne_zero (mul_ne_zero hh ht0) hd, hxh⟩, ?_⟩
      rw [div_eq_iff hxh, he]
      dsimp [x]
      ring
    · intro x hx
      obtain ⟨hx0, hxh⟩ := (mem_filter.mp hx).2
      exact congrArg ZMod.stdAddChar (mobius_phase a h x hh hx0 hxh)
  have hcomplete : (∑ t ∈ s, g t) =
      ZMod.stdAddChar (-(2 * c)) * completeKloosterman p c (c.val : ℤ) := by
    rw [completeKloosterman_eq, Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [isUnit_iff_ne_zero, ← sum_filter]
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    change ZMod.stdAddChar _ = _ * _
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hchange]
  exact eq_sub_of_add_eq (by rw [← hg1, sum_erase_add _ _ h1, hcomplete])

/-- The prime Weil estimate costs one extra unit for the omitted point. -/
theorem untwisted_norm_le (a h : ZMod p) (ha : a ≠ 0) (hh : h ≠ 0) :
    ‖∑ x ∈ univ.filter (fun x : ZMod p => x ≠ 0 ∧ x + h ≠ 0),
      ZMod.stdAddChar (a * x⁻¹ - a * (x + h)⁻¹ + 0 * x)‖ ≤ 4 * Real.sqrt p := by
  simp only [zero_mul, add_zero, ← div_eq_mul_inv]
  rw [untwisted_eq_kloosterman a h hh]
  let c := a / h
  have hc : c ≠ 0 := div_ne_zero ha hh
  have hc' : ((c.val : ℤ) : ZMod p) = c := by simp
  have hd : ¬ (p : ℤ) ∣ (c.val : ℤ) := by
    intro hd
    apply hc
    rw [← hc']
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have hw := completeKloosterman_prime_primitive_weil p (c.val : ℤ) (c.val : ℤ) (Or.inl hd)
  rw [hc'] at hw
  have hs : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by
    exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, stdAddChar_norm, one_mul, norm_one]
  change ‖completeKloosterman p c (c.val : ℤ)‖ + 1 ≤ _
  linarith

end FouvryMichelCorrelation

namespace FouvryMichelCorrelation

set_option maxHeartbeats 2000000 in
theorem of_nonzero_bound
    (H : ∀ (p : ℕ) [Fact p.Prime] (a b h : ZMod p),
      19 < p → a ≠ 0 → b ≠ 0 → h ≠ 0 → ‖phaseSum p a b h‖ ≤ 4 * Real.sqrt p) :
    (letI := Classical.propDecidable;
∀ (p : ℕ) (a b h : ℤ),
  Nat.Prime p → 3 ≤ p →
  Nat.Coprime a.natAbs p → Nat.Coprime h.natAbs p →
  ‖∑ x ∈ (Finset.Icc 1 (p - 1)).filter
      (fun x : ℕ => ¬ ((p : ℤ) ∣ ((x : ℤ) + h))),
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((a * ((x : ZMod p)⁻¹.val : ℤ) -
           a * ((((x : ℤ) + h : ℤ) : ZMod p)⁻¹.val : ℤ) +
           b * (x : ℤ)) : ℤ) : ℂ) / (p : ℂ))‖ ≤
    4 * Real.sqrt (p : ℝ)) := by
  classical
  intro p a b h hp _ ha hh
  let _ : Fact p.Prime := ⟨hp⟩
  have nz (t : ℤ) (ht : Nat.Coprime t.natAbs p) : (t : ZMod p) ≠ 0 := by
    intro he
    exact hp.coprime_iff_not_dvd.mp ht.symm
      (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he))
  suffices hn : ‖phaseSum p a b h‖ ≤ 4 * Real.sqrt p by
    rw [← sum_eq_phaseSum] at hn
    convert hn using 3
    ext x
    simp [residues]
  by_cases hs : p ≤ 19
  · exact small_prime p a b h (nz h hh) hs
  by_cases hb : (b : ZMod p) = 0
  · rw [hb]
    unfold phaseSum points
    convert untwisted_norm_le a h (nz a ha) (nz h hh) using 3
  exact H p a b h (by omega) (nz a ha) hb (nz h hh)

end FouvryMichelCorrelation

/- Translation by a multiple of X²(X+h)² preserves both logarithmic derivatives and shifts the next coefficient of a monic polynomial. -/

namespace FouvryMichelCorrelation

open Polynomial Finset Conjectures.SieveParity.KloostermanPrimePowerWeil_aux

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- The second reciprocal is evaluated after translating the polynomial by minus h. -/
def weight (a b h : ZMod p) : (ZMod p)[X] →* ℂ :=
  (harcosEtaHom b a).toMonoidHom *
    ((harcosEtaHom 0 (-a)).toMonoidHom.comp (taylorAlgHom (-h)).toMonoidHom)

private theorem weight_monic (a b h : ZMod p) (F : (ZMod p)[X]) (hm : F.Monic) :
    weight a b h F = if F.eval 0 = 0 ∨ F.eval (-h) = 0 then 0 else
      ZMod.stdAddChar (-b * F.nextCoeff - a * (F.derivative.eval 0 / F.eval 0) +
        a * (F.derivative.eval (-h) / F.eval (-h))) := by
  change harcosEta b a F * harcosEta 0 (-a) (taylor (-h) F) = _
  have hc : F.coeff 1 = F.derivative.eval 0 := by
    simp [← coeff_zero_eq_eval_zero, coeff_derivative]
  simp only [harcosEta, taylor_coeff_zero, taylor_coeff_one, coeff_zero_eq_eval_zero F,
    hc, hm.leadingCoeff, div_one, neg_zero, zero_mul, zero_sub, neg_mul, neg_neg]
  by_cases h₀ : F.eval 0 = 0
  · simp [h₀]
  by_cases h₁ : F.eval (-h) = 0
  · simp [h₁]
  simp [h₀, h₁, AddChar.map_add_eq_mul]

private def direction (h : ZMod p) (n : ℕ) : (ZMod p)[X] :=
  X ^ (n - 5) * (X * (X + C h)) ^ 2

private theorem direction_monic (h : ZMod p) (n : ℕ) : (direction h n).Monic :=
  (monic_X_pow _).mul ((monic_X.mul (monic_X_add_C h)).pow 2)

private theorem direction_degree (h : ZMod p) (n : ℕ) (hn : 5 ≤ n) :
    (direction h n).natDegree = n - 1 := by
  rw [direction, (monic_X_pow _).natDegree_mul ((monic_X.mul (monic_X_add_C h)).pow 2),
    (monic_X.mul (monic_X_add_C h)).natDegree_pow, monic_X.natDegree_mul (monic_X_add_C h),
    natDegree_X_pow, natDegree_X, natDegree_X_add_C]
  omega

private theorem direction_jets (h t : ZMod p) (ht : t = 0 ∨ t = -h) (n : ℕ) :
    (direction h n).eval t = 0 ∧ (direction h n).derivative.eval t = 0 := by
  have hz : (X * (X + C h) : (ZMod p)[X]).eval t = 0 := by
    rcases ht with rfl | rfl <;> simp
  simp [direction, derivative_mul, derivative_pow, hz, eval_mul, eval_pow] at *

private theorem translate_mem (u h : ZMod p) (n : ℕ) (hn : 5 ≤ n)
    (F : (ZMod p)[X]) (hF : F ∈ harcosMonicPolynomials p n) :
    F + C u * direction h n ∈ harcosMonicPolynomials p n := by
  obtain ⟨hm, hd⟩ := (mem_harcosMonicPolynomials n F).mp hF
  have hlt : (C u * direction h n).degree < F.degree := by
    apply degree_lt_degree
    have := natDegree_C_mul_le u (direction h n)
    rw [direction_degree h n hn] at this
    omega
  exact (mem_harcosMonicPolynomials n _).mpr
    ⟨hm.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans hd⟩

private theorem weight_translate (a b h u : ZMod p) (n : ℕ) (hn : 5 ≤ n)
    (F : (ZMod p)[X]) (hF : F ∈ harcosMonicPolynomials p n) :
    weight a b h (F + C u * direction h n) =
      ZMod.stdAddChar (-b * u) * weight a b h F := by
  obtain ⟨hm, hd⟩ := (mem_harcosMonicPolynomials n F).mp hF
  obtain ⟨hm', hd'⟩ := (mem_harcosMonicPolynomials n _).mp (translate_mem u h n hn F hF)
  have htop : (direction h n).coeff (n - 1) = 1 := by
    rw [← direction_degree h n hn, coeff_natDegree, (direction_monic h n).leadingCoeff]
  have hnext : (F + C u * direction h n).nextCoeff = F.nextCoeff + u := by
    simp [nextCoeff, hd, hd', show n ≠ 0 by omega, coeff_C_mul, htop]
  have j₀ := direction_jets h 0 (Or.inl rfl) n
  have j₁ := direction_jets h (-h) (Or.inr rfl) n
  rw [weight_monic _ _ _ _ hm', weight_monic _ _ _ _ hm]
  simp only [eval_add, eval_mul, eval_C, derivative_add, derivative_C_mul,
    j₀.1, j₀.2, j₁.1, j₁.2, mul_zero, add_zero, hnext]
  split
  · simp
  · rw [← AddChar.map_add_eq_mul]
    congr 1
    ring

/-- High monic-degree sums cancel by translating the next coefficient. -/
theorem weight_coefficient_eq_zero (a b h : ZMod p) (hb : b ≠ 0) (n : ℕ) (hn : 5 ≤ n) :
    harcosEulerCoefficient (weight a b h) n = 0 := by
  classical
  let s := harcosMonicPolynomials p n
  let W := weight a b h
  let Q := direction h n
  have he : (∑ F ∈ s, W (F + C 1 * Q)) = ∑ F ∈ s, W F := by
    apply sum_bij (fun F _ => F + C 1 * Q)
    · exact fun F hF => translate_mem 1 h n hn F hF
    · intro F _ G _ heq
      exact add_right_cancel heq
    · intro G hG
      refine ⟨G + C (-1) * Q, translate_mem (-1) h n hn G hG, ?_⟩
      simp
    · intro F _
      rfl
  have hscale : ZMod.stdAddChar (-b) * (∑ F ∈ s, W F) = ∑ F ∈ s, W F := by
    rw [Finset.mul_sum, ← he]
    apply sum_congr rfl
    intro F hF
    simpa [Q, W] using (weight_translate a b h 1 n hn F hF).symm
  have hne : ZMod.stdAddChar (-b) ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
    exact fun heq => (neg_ne_zero.mpr hb) (ZMod.injective_stdAddChar heq)
  change (∑ F ∈ s, W F) = 0
  exact (mul_eq_zero.mp (show (ZMod.stdAddChar (-b) - 1) * (∑ F ∈ s, W F) = 0 by
    rw [sub_mul, one_mul, hscale, sub_self])).resolve_left (sub_ne_zero.mpr hne)
end

end FouvryMichelCorrelation

namespace FouvryMichelCorrelation

open Polynomial Finset Conjectures.SieveParity.KloostermanPrimePowerWeil_aux

variable {p : ℕ} [Fact p.Prime]
variable (K : Type*) [Field K] [Fintype K] [Algebra (ZMod p) K]

omit [Fintype K] in
private theorem trace_shift_minpoly (h : ZMod p) (x : K) :
    taylor (-h) (minpoly (ZMod p) x) = minpoly (ZMod p) (x + algebraMap (ZMod p) K h) := by
  simp only [minpoly.add_algebraMap, taylor_apply, map_neg, sub_eq_add_neg]

private theorem trace_regular_power (a b h : ZMod p) (x : K)
    (hx : x ≠ 0) (hs : x + algebraMap (ZMod p) K h ≠ 0)
    (η : (ZMod p)[X] →* ℂ)
    (hη : ∀ f, η f = harcosEta b a f * harcosEta 0 (-a) (taylor (-h) f)) :
    ZMod.stdAddChar (Algebra.trace (ZMod p) K
      (algebraMap (ZMod p) K a / x -
        algebraMap (ZMod p) K a / (x + algebraMap (ZMod p) K h) +
        algebraMap (ZMod p) K b * x)) =
      η (minpoly (ZMod p) x) ^ (Module.finrank (ZMod p) K / (minpoly (ZMod p) x).natDegree) := by
  have h₁ := harcos_minpoly_eta_power p K b a 1 x hx
  have h₂ := harcos_minpoly_eta_power p K 0 (-a) 1 _ hs
  simp only [Nat.cast_one, one_mul, map_zero, zero_mul, zero_add, map_neg, neg_div] at h₁ h₂
  rw [← trace_shift_minpoly K h x, natDegree_taylor] at h₂
  rw [hη, mul_pow, ← h₁, ← h₂, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [map_add, map_sub]
  ring

private theorem trace_unit_orbits [DecidableEq K] (η : (ZMod p)[X] →* ℂ)
    (hzero : ∀ f : (ZMod p)[X], f.coeff 0 = 0 → η f = 0) :
    (∑ t : Kˣ, η (minpoly (ZMod p) (t : K)) ^
      (Module.finrank (ZMod p) K / (minpoly (ZMod p) (t : K)).natDegree)) =
    harcosEulerLogCoefficient η (Module.finrank (ZMod p) K) := by
  classical
  let n := Module.finrank (ZMod p) K
  have hn : 0 < n := Module.finrank_pos
  let g := fun k : (ZMod p)[X] => η k ^ (n / k.natDegree)
  calc
    _ = ∑ k ∈ harcosMinpolyOrbits p K, ∑ t ∈ harcosMinpolyFiber p K k,
          g (minpoly (ZMod p) (t : K)) := by
      have horbits := (sum_fiberwise_of_maps_to (s := univ) (t := harcosMinpolyOrbits p K)
        (g := fun t : Kˣ => minpoly (ZMod p) (t : K))
        (fun t _ => (harcos_mem_minpolyOrbits p K _).mpr ⟨t, rfl⟩)
        (fun t => g (minpoly (ZMod p) (t : K)))).symm
      refine horbits.trans (sum_congr rfl fun k _ => sum_congr ?_ fun _ _ => rfl)
      ext t
      simp [harcos_mem_minpolyFiber]
    _ = ∑ k ∈ harcosMinpolyOrbits p K, (k.natDegree : ℂ) * g k := by
      apply sum_congr rfl
      intro k hk
      calc
        _ = ∑ _t ∈ harcosMinpolyFiber p K k, g k :=
          sum_congr rfl fun t ht => congrArg g ((harcos_mem_minpolyFiber p K k t).mp ht)
        _ = _ := by rw [sum_const, harcos_minpolyFiber_card p K k hk, nsmul_eq_mul]
    _ = _ := by
      rw [harcosEulerLogCoefficient_eq_flat η n hn.ne']
      apply sum_subset
      · intro k hk
        obtain ⟨hm, hi, _, hd⟩ := (harcos_mem_minpolyOrbits_iff p K k).mp hk
        exact mem_filter.mpr ⟨(mem_harcosEulerPrimes n k).mpr
          ⟨hm, hi, Nat.le_of_dvd hn hd⟩, hd⟩
      · intro k hk hnot
        obtain ⟨hprime, hd⟩ := mem_filter.mp hk
        obtain ⟨hm, hi, hle⟩ := (mem_harcosEulerPrimes n k).mp hprime
        have hc : k.coeff 0 = 0 := by
          by_contra hc
          exact hnot ((harcos_mem_minpolyOrbits_iff p K k).mpr ⟨hm, hi, hc, hd⟩)
        simp [g, hzero k hc, (Nat.div_pos hle hi.natDegree_pos).ne']

/-- The rational-phase trace sum in any finite extension is the logarithmic
Euler coefficient indexed by its degree over the prime field. -/
theorem trace_sum_eq_eulerLogCoefficient [DecidableEq K] (a b h : ZMod p)
    (η : (ZMod p)[X] →* ℂ)
    (hη : ∀ f, η f = harcosEta b a f * harcosEta 0 (-a) (taylor (-h) f)) :
    (∑ x ∈ univ.filter (fun x : K => x ≠ 0 ∧ x + algebraMap (ZMod p) K h ≠ 0),
      ZMod.stdAddChar (Algebra.trace (ZMod p) K
        (algebraMap (ZMod p) K a / x -
          algebraMap (ZMod p) K a / (x + algebraMap (ZMod p) K h) +
          algebraMap (ZMod p) K b * x))) =
    harcosEulerLogCoefficient η (Module.finrank (ZMod p) K) := by
  classical
  let g := fun x : K => η (minpoly (ZMod p) x) ^
    (Module.finrank (ZMod p) K / (minpoly (ZMod p) x).natDegree)
  let s := univ.filter (fun t : Kˣ => (t : K) + algebraMap (ZMod p) K h ≠ 0)
  calc
    _ = ∑ t ∈ s, g (t : K) := by
      symm
      apply sum_bij (fun (t : Kˣ) _ => (t : K))
      · intro t ht
        exact mem_filter.mpr ⟨mem_univ _, t.ne_zero, (mem_filter.mp ht).2⟩
      · exact fun t _ u _ he => Units.ext he
      · intro x hx
        obtain ⟨hx, hs⟩ := (mem_filter.mp hx).2
        exact ⟨Units.mk0 x hx, mem_filter.mpr ⟨mem_univ _, hs⟩, rfl⟩
      · intro t ht
        exact (trace_regular_power K a b h t t.ne_zero (mem_filter.mp ht).2 η hη).symm
    _ = ∑ t : Kˣ, g (t : K) := by
      apply sum_subset (subset_univ _)
      intro t _ ht
      have hs : (t : K) + algebraMap (ZMod p) K h = 0 := by
        by_contra hs
        exact ht (mem_filter.mpr ⟨mem_univ _, hs⟩)
      have hi := IsIntegral.of_finite (ZMod p) (t : K)
      have hd := Nat.le_of_dvd (Module.finrank_pos (R := ZMod p) (M := K)) (minpoly.degree_dvd hi)
      have he := (Nat.div_pos hd (minpoly.irreducible hi).natDegree_pos).ne'
      simp [g, hη, trace_shift_minpoly K, hs, harcosEta, he]
    _ = _ := trace_unit_orbits K η (fun f hc => by simp [hη, harcosEta, hc])

/-- In degree one the trace disappears and the Euler coefficient is the original sum. -/
theorem base_sum_eq_eulerLogCoefficient (a b h : ZMod p) (η : (ZMod p)[X] →* ℂ)
    (hη : ∀ f, η f = harcosEta b a f * harcosEta 0 (-a) (taylor (-h) f)) :
    (∑ x ∈ univ.filter (fun x : ZMod p => x ≠ 0 ∧ x + h ≠ 0),
      ZMod.stdAddChar (a / x - a / (x + h) + b * x)) = harcosEulerLogCoefficient η 1 := by
  simpa using trace_sum_eq_eulerLogCoefficient (ZMod p) a b h η hη

/-- For the Galois field the coefficient index is the specified positive degree. -/
theorem galoisField_sum_eq_eulerLogCoefficient (n : ℕ) (hn : n ≠ 0)
    [Fintype (GaloisField p n)] [DecidableEq (GaloisField p n)] (a b h : ZMod p)
    (η : (ZMod p)[X] →* ℂ)
    (hη : ∀ f, η f = harcosEta b a f * harcosEta 0 (-a) (taylor (-h) f)) :
    (∑ x ∈ univ.filter (fun x : GaloisField p n =>
        x ≠ 0 ∧ x + algebraMap (ZMod p) (GaloisField p n) h ≠ 0),
      ZMod.stdAddChar (Algebra.trace (ZMod p) (GaloisField p n)
        (algebraMap (ZMod p) (GaloisField p n) a / x -
          algebraMap (ZMod p) (GaloisField p n) a /
            (x + algebraMap (ZMod p) (GaloisField p n) h) +
          algebraMap (ZMod p) (GaloisField p n) b * x))) = harcosEulerLogCoefficient η n := by
  simpa only [GaloisField.finrank p hn] using
    trace_sum_eq_eulerLogCoefficient (GaloisField p n) a b h η hη

end FouvryMichelCorrelation

namespace FouvryMichelCorrelation

open Polynomial Finset
open Conjectures.SieveParity.KloostermanPrimePowerWeil_aux
open Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- Normalization at zero makes the factors indexed by inverse roots have constant term one. -/
private theorem factor_at_zero (L : ℂ[X]) (hL0 : L.eval 0 = 1) :
    L = ((L.roots.map (fun r => r⁻¹)).map (fun α => 1 - C α * X)).prod := by
  have hsplit : L.Splits := IsAlgClosed.splits L
  have hprod := hsplit.eq_prod_roots
  have hnonzero : ∀ r ∈ L.roots, r ≠ 0 := by
    intro r hr h0
    subst h0
    have hL_ne : L ≠ 0 := fun hL => by
      have h0 : L.eval 0 = 0 := by rw [hL, eval_zero]
      rw [hL0] at h0
      exact one_ne_zero h0
    have hroot : L.IsRoot 0 := (mem_roots hL_ne).mp hr
    rw [IsRoot, hL0] at hroot
    exact one_ne_zero hroot
  have hlin : (L.roots.map (fun r => X - C r)).prod =
      (L.roots.map (fun r => C (-r))).prod *
        (L.roots.map (fun r => 1 - C r⁻¹ * X)).prod := by
    rw [← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun r hr => ?_
    have hr0 := hnonzero r hr
    rw [mul_sub, mul_one, ← mul_assoc, ← C_mul]
    simp [hr0]
    ring
  have hL_fac : L = C (L.leadingCoeff * (L.roots.map (fun r => -r)).prod) *
      (L.roots.map (fun r => 1 - C r⁻¹ * X)).prod := by
    conv_lhs => rw [hprod, hlin]
    have hc : (L.roots.map (fun r => C (-r))).prod = C (L.roots.map (fun r => -r)).prod := by
      have hmap : L.roots.map (fun r => C (-r)) = (L.roots.map (fun x => -x)).map C := by
        rw [Multiset.map_map]; rfl
      rw [hmap, map_multiset_prod]
    rw [hc, C_mul, mul_assoc]
  have hev := congrArg (eval (0 : ℂ)) hL_fac
  rw [hL0, eval_mul, eval_C, eval_multiset_prod] at hev
  have hev1 : (Multiset.map (eval 0) (L.roots.map (fun r => 1 - C r⁻¹ * X))).prod = 1 := by
    rw [Multiset.map_map]
    have h1 : Multiset.map ((eval 0) ∘ (fun r : ℂ => 1 - C r⁻¹ * X)) L.roots =
        Multiset.map (fun _ => (1 : ℂ)) L.roots :=
      Multiset.map_congr rfl fun r _ => by simp
    rw [h1, Multiset.prod_map_one]
  rw [hev1, mul_one] at hev
  conv_lhs => rw [hL_fac, ← hev, C_1, one_mul]
  rw [Multiset.map_map]
  rfl

/-- The diagonal coefficients of the truncated prime logs give the full logarithmic derivative. -/
private theorem euler_log_series (η : (ZMod p)[X] →* ℂ) :
    PowerSeries.mk (harcosEulerLogCoefficient η) =
      PowerSeries.X * PowerSeries.derivative (harcosEulerSeries η) *
        (harcosEulerSeries η)⁻¹ := by
  have hzero : PowerSeries.constantCoeff (harcosEulerSeries η) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, harcosEulerSeries,
      PowerSeries.coeff_mk, harcosEulerCoefficient_zero]
    exact one_ne_zero
  apply (PowerSeries.eq_mul_inv_iff_mul_eq hzero).2
  apply PowerSeries.ext
  intro n
  calc
    _ = PowerSeries.coeff n (harcosEulerLog η n * harcosEulerSeries η) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rw [PowerSeries.coeff_mk, harcosEulerLog_coeff η n ij.1 (by omega)]
    _ = (n : ℂ) * harcosEulerCoefficient η n := harcosEulerLog_mul_coeff η n n le_rfl
    _ = _ := by
      cases n with
      | zero => simp
      | succ j =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
            harcosEulerSeries, PowerSeries.coeff_mk]
          push_cast
          ring

private theorem factor_log_coeff (αs : Multiset ℂ) {k : ℕ} (hk : 1 ≤ k) :
    let F := (αs.map (fun α => 1 - PowerSeries.C α * PowerSeries.X)).prod
    PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative F * F⁻¹) =
      -(αs.map (fun α => α ^ k)).sum := by
  dsimp only
  rw [logDeriv_multiset_prod]
  · rw [map_multiset_sum, Multiset.map_map]
    have hterm : ∀ α ∈ αs,
        PowerSeries.coeff k
            (PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C α * PowerSeries.X) *
              (1 - PowerSeries.C α * PowerSeries.X)⁻¹) =
          -(α ^ k) := by
      intro α _
      have h1 := coeff_one_sub_inv_mul_deriv α (d := 1) (k := k) le_rfl hk
      simp only [one_dvd, ↓reduceIte, Nat.cast_one, one_mul, Nat.div_one, pow_one] at h1
      rw [← neg_eq_iff_eq_neg, ← map_neg]
      simpa [pow_one] using h1
    have hsum : (Multiset.map (PowerSeries.coeff k ∘
        fun f => PowerSeries.X * PowerSeries.derivative f * f⁻¹)
        (αs.map fun α => 1 - PowerSeries.C α * PowerSeries.X)).sum =
        (αs.map (fun α => -(α ^ k))).sum := by
      congr 1
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun α hα => hterm α hα
    rw [hsum]
    have hneg_sum : (αs.map (fun α => -(α ^ k))).sum = -(αs.map (fun α => α ^ k)).sum := by
      have hneg_map : αs.map (fun α => -(α ^ k)) = (αs.map (fun α => α ^ k)).map Neg.neg :=
        (Multiset.map_map Neg.neg (fun α => α ^ k) αs).symm
      rw [hneg_map, Multiset.sum_map_neg]
      simp
    rw [hneg_sum]
  · intro f hf
    rw [Multiset.mem_map] at hf
    obtain ⟨α, _, rfl⟩ := hf
    simp

/-- The same multiset, counted with multiplicity, factors the series and represents every
positive logarithmic coefficient. The bound on its size comes from polynomial truncation. -/
theorem euler_reciprocal_roots (η : (ZMod p)[X] →* ℂ)
    (hvan : ∀ n ≥ 5, harcosEulerCoefficient η n = 0) :
    ∃ αs : Multiset ℂ, αs.card ≤ 4 ∧
      harcosEulerSeries η = (αs.map (fun α => 1 - PowerSeries.C α * PowerSeries.X)).prod ∧
      ∀ k ≥ 1, harcosEulerLogCoefficient η k = -(αs.map (fun α => α ^ k)).sum := by
  classical
  let L := PowerSeries.trunc 5 (harcosEulerSeries η)
  let αs := L.roots.map (fun r => r⁻¹)
  have hL0 : L.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero]
    simp [L, PowerSeries.coeff_trunc, harcosEulerSeries, harcosEulerCoefficient_zero]
  have hseries : harcosEulerSeries η = (L : PowerSeries ℂ) := by
    apply PowerSeries.ext
    intro n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    by_cases hn : n < 5
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn, harcosEulerSeries, PowerSeries.coeff_mk, hvan n (by omega)]
  have hpoly : L = (αs.map (fun α => 1 - C α * X)).prod := factor_at_zero L hL0
  have hfac : harcosEulerSeries η =
      (αs.map (fun α => 1 - PowerSeries.C α * PowerSeries.X)).prod := by
    rw [hseries, ← Polynomial.coeToPowerSeries.ringHom_apply]
    conv_lhs => rw [hpoly]
    rw [map_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun α _ => ?_)
    simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  refine ⟨αs, ?_, hfac, ?_⟩
  · have hd : L.natDegree < 5 := PowerSeries.natDegree_trunc_lt _ 4
    change (L.roots.map (fun r => r⁻¹)).card ≤ 4
    rw [Multiset.card_map]
    exact (Polynomial.card_roots' L).trans (by omega)
  · intro k hk
    have h := congrArg (PowerSeries.coeff k) (euler_log_series η)
    rw [PowerSeries.coeff_mk, hfac] at h
    exact h.trans (factor_log_coeff αs hk)

/-- An eventual bound on the even logarithmic coefficients controls the first coefficient. -/
theorem euler_first_bound (η : (ZMod p)[X] →* ℂ)
    (hvan : ∀ n ≥ 5, harcosEulerCoefficient η n = 0)
    (hgrowth : ∃ (m₀ : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ m ≥ m₀,
      ‖harcosEulerLogCoefficient η (2 * m)‖ ≤ B * (p : ℝ) ^ m) :
    ‖harcosEulerLogCoefficient η 1‖ ≤ 4 * Real.sqrt (p : ℝ) := by
  obtain ⟨αs, hcard, _, hpow⟩ := euler_reciprocal_roots η hvan
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr : ∀ α ∈ αs, ‖α‖ ≤ Real.sqrt (p : ℝ) := by
    apply ray_limit_norm_le_sqrt αs hp
    obtain ⟨m₀, B, hB, hm⟩ := hgrowth
    refine ⟨max m₀ 1, B, hB, fun m h => ?_⟩
    have hb := hm m ((le_max_left _ _).trans h)
    rw [hpow (2 * m) (by omega), norm_neg] at hb
    exact hb
  have h1 : harcosEulerLogCoefficient η 1 = -αs.sum := by simpa using hpow 1 le_rfl
  rw [h1, norm_neg]
  exact (multiset_norm_sum_le_card_mul αs (Real.sqrt_nonneg _) hr).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.sqrt_nonneg _))

end

end FouvryMichelCorrelation

namespace FouvryMichelCorrelation

theorem sum_over_fibers {α β R : Type*} [Fintype β] [DecidableEq β] [Semiring R]
    (s : Finset α) (f : α → β) (g : β → R) :
    ∑ y : β, ((s.filter (fun x => f x = y)).card : R) * g y =
      ∑ x ∈ s, g (f x) := by
  classical
  calc
    _ = ∑ y : β, ∑ x ∈ s, if f x = y then g y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_filter]
      simp
    _ = _ := by rw [Finset.sum_comm]; simp

theorem norm_sum_of_fiber_upper {α β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset α) (f : α → β) (χ : β → ℂ)
    (hzero : ∑ y, χ y = 0) (hunit : ∀ y, ‖χ y‖ = 1)
    (M : ℝ) (hm : ∀ y, ((s.filter (fun x => f x = y)).card : ℝ) ≤ M) :
    ‖∑ x ∈ s, χ (f x)‖ ≤ Fintype.card β * M - s.card := by
  classical
  let N (y : β) := (s.filter (fun x => f x = y)).card
  have hsum : ∑ y, (N y : ℝ) = s.card := by
    simpa [N] using sum_over_fibers (R := ℝ) s f (fun _ => 1)
  have hz : ∑ y, (M : ℂ) * χ y = 0 := by rw [← Finset.mul_sum, hzero, mul_zero]
  have he : ∑ y, (((N y : ℝ) - M : ℝ) : ℂ) * χ y = ∑ x ∈ s, χ (f x) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_natCast, sub_mul, Finset.sum_sub_distrib, hz,
      sub_zero]
    exact sum_over_fibers s f χ
  rw [← he]
  calc
    _ ≤ ∑ y, ‖(((N y : ℝ) - M : ℝ) : ℂ) * χ y‖ := norm_sum_le _ _
    _ = ∑ y, (M - N y) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [norm_mul, hunit, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (hm y)), neg_sub]
    _ = _ := by simp [Finset.sum_sub_distrib, hsum]

end FouvryMichelCorrelation

namespace FouvryMichelCorrelation

open Finset Conjectures.SieveParity.KloostermanPrimePowerWeil_aux

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
  [DecidableEq K] [Algebra (ZMod p) K]

/-- A shift with trace minus t picks out the trace-t fiber, with p points above each x. -/
theorem shifted_point_card (D : Finset K) (f : K → K) (c : K) (t : ZMod p)
    (hc : Algebra.trace (ZMod p) K c = -t) :
    (univ.filter (fun z : K × K => z.1 ∈ D ∧ z.2 ^ p - z.2 = f z.1 + c)).card =
      p * (D.filter (fun x => Algebra.trace (ZMod p) K (f x) = t)).card := by
  classical
  calc
    _ = ∑ x ∈ D, (univ.filter (fun y : K => y ^ p - y = f x + c)).card := by
      have hD : (univ.filter (fun x : K => x ∈ D)) = D := by ext x; simp
      conv_rhs => rw [← hD]
      rw [card_filter, Fintype.sum_prod_type, sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ D
      · simp only [hx, true_and, ite_true, card_filter]
      · simp only [hx, false_and, ite_false, sum_const_zero]
    _ = ∑ x ∈ D, if Algebra.trace (ZMod p) K (f x) = t then p else 0 := by
      apply sum_congr rfl
      intro x _
      simpa only [ZMod.card, map_add, hc, ← sub_eq_add_neg, sub_eq_zero] using
        harcos_artinSchreier_fiber_card (ZMod p) K (f x + c)
    _ = _ := by
      rw [card_filter, mul_sum]
      apply sum_congr rfl
      intro x _
      split_ifs <;> simp

/-- Uniform upper bounds for all shifted point counts control the trace character sum. -/
theorem norm_trace_phase_of_point_upper (a b h : K) (hh : h ≠ 0)
    (s : ℕ) (hs : 1 ≤ s) (hcard : Fintype.card K = s ^ 2) (A : ℝ)
    (hupper : ∀ c : K,
      ((univ.filter (fun z : K × K => (z.1 ≠ 0 ∧ z.1 + h ≠ 0) ∧
        z.2 ^ p - z.2 = b * z.1 + (a * h) / (z.1 * (z.1 + h)) + c)).card : ℝ) ≤
          (s : ℝ) ^ 2 + A * s) :
    ‖∑ x ∈ univ.filter (fun x : K => x ≠ 0 ∧ x + h ≠ 0),
      ZMod.stdAddChar (Algebra.trace (ZMod p) K
        (a * x⁻¹ - a * (x + h)⁻¹ + b * x))‖ ≤ (A + 2) * s := by
  classical
  let D := univ.filter (fun x : K => x ≠ 0 ∧ x + h ≠ 0)
  let f := fun x : K => b * x + (a * h) / (x * (x + h))
  let T := Algebra.trace (ZMod p) K
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm (t : ZMod p) :
      ((D.filter (fun x => T (f x) = t)).card : ℝ) ≤ ((s : ℝ) ^ 2 + A * s) / p := by
    obtain ⟨c, hc⟩ := Algebra.trace_surjective (ZMod p) K (-t)
    have he := shifted_point_card D f c t hc
    have hu := hupper c
    simp only [D, mem_filter, mem_univ, true_and, f] at he
    rw [he, Nat.cast_mul] at hu
    exact (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hu)
  have hz : ∑ t : ZMod p, ZMod.stdAddChar t = 0 := by
    have he : ∑ t : ZMod p, ZMod.stdAddChar (1 * t) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p one_ne_zero)
    simpa using he
  have hb := norm_sum_of_fiber_upper D (fun x => T (f x)) ZMod.stdAddChar hz
    stdAddChar_norm _ hm
  have hD : D = ((univ : Finset K).erase 0).erase (-h) := by
    ext x
    simp [D, eq_neg_iff_add_eq_zero, and_comm]
  have hsize : D.card + 2 = Fintype.card K := by
    have h0 : (0 : K) ∈ (univ : Finset K) := mem_univ _
    have hn : -h ∈ (univ : Finset K).erase 0 := by simp [hh]
    rw [hD]
    have hfirst := card_erase_add_one h0
    have hsecond := card_erase_add_one hn
    rw [card_univ] at hfirst
    omega
  have hsizeR : (D.card : ℝ) + 2 = (s : ℝ) ^ 2 := by
    exact_mod_cast hsize.trans hcard
  have hphase (x : K) (hx : x ∈ D) :
      a * x⁻¹ - a * (x + h)⁻¹ + b * x = f x := by
    obtain ⟨hx0, hxh⟩ := (mem_filter.mp hx).2
    dsimp [f]
    field_simp [hx0, hxh]
    ring
  calc
    _ = ‖∑ x ∈ D, ZMod.stdAddChar (T (f x))‖ := by
      apply congrArg norm
      apply sum_congr rfl
      intro x hx
      rw [hphase x hx]
    _ ≤ _ := hb.trans (by
      rw [ZMod.card, mul_comm (p : ℝ), div_mul_cancel₀ _ hp.ne']
      have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
      nlinarith)

end FouvryMichelCorrelation

namespace FouvryMichelCorrelation.Point

def gap (p : ℕ) := 2 * p * p

def weight (p i j : ℕ) := p * i + (2 * p + 1) * j

def xIndex (p w : ℕ) := w / p - 2 * (w % p)

theorem weight_mod {p i j : ℕ} (hj : j < p) : weight p i j % p = j := by
  rw [show weight p i j = j + (i + 2 * j) * p by unfold weight; ring]
  simp [Nat.mod_eq_of_lt hj]

theorem weight_indices {p w : ℕ} (hp : 0 < p) (hw : gap p ≤ w) :
    weight p (xIndex p w) (w % p) = w := by
  have hm := Nat.mod_lt w hp
  have hquot : 2 * p ≤ w / p := (Nat.le_div_iff_mul_le hp).mpr hw
  have hc : w / p - 2 * (w % p) + 2 * (w % p) = w / p := by omega
  calc
    weight p (xIndex p w) (w % p) =
        w % p + p * (w / p - 2 * (w % p) + 2 * (w % p)) := by
      unfold xIndex weight
      ring
    _ = w := by rw [hc, Nat.mod_add_div]

theorem weight_inj {p i j k t : ℕ} (hj : j < p) (ht : t < p)
    (he : weight p i j = weight p k t) : i = k ∧ j = t := by
  have h : j = t := by simpa only [weight_mod hj, weight_mod ht] using congrArg (· % p) he
  subst t
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_right_cancel he), rfl⟩

theorem square_dimension {s g : ℕ} (hs : (g + 3) ^ 2 ≤ s) :
    s * (s - 1) + (s + 2 * g + 2) + 1 < (s - g) * (s + 2 * g + 2 + 1 - g) := by
  have hg : g ≤ s := by nlinarith
  have hs1 : 1 ≤ s := by nlinarith
  have hsub := Nat.sub_add_cancel hg
  have hsub' := Nat.sub_add_cancel hs1
  rw [show s + 2 * g + 2 + 1 - g = s + g + 3 by omega]
  nlinarith only [hs, congrArg (fun x => x * (s + g + 3)) hsub,
    congrArg (fun x => s * x) hsub']

theorem square_weight_bound {s g : ℕ} :
    s - 1 + s * (s + 2 * g + 2) ≤ s ^ 2 + (2 * g + 3) * s := by
  calc
    _ ≤ s + s * (s + 2 * g + 2) := by omega
    _ = _ := by ring

theorem frobenius_weight_inj {s u v u' v' : ℕ} (hu : u < s) (hu' : u' < s)
    (he : u + s * v = u' + s * v') : u = u' ∧ v = v' := by
  have h : u = u' := by
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hu'] using
      congrArg (· % s) he
  subst u'
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) (Nat.add_left_cancel he)⟩

theorem matrix_kernel {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    (C : ι → κ → K) (hdim : Fintype.card κ < Fintype.card ι) :
    ∃ d : ι → K, d ≠ 0 ∧ ∀ k, ∑ i, d i * C i k = 0 := by
  classical
  let L : (ι → K) →ₗ[K] (κ → K) :=
    { toFun := fun v k => ∑ i, v i * C i k
      map_add' := by intro v w; ext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c v; ext k; simp [mul_assoc, Finset.mul_sum] }
  by_contra! hn
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    by_contra hd0
    obtain ⟨k, hk⟩ := hn d hd0
    exact hk (congrFun hd k)
  have := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_fintype_fun_eq_card] at this
  omega

theorem swap_relation {K ι : Type*} [Field K] [Fintype K] [Fintype ι]
    {p k : ℕ} [Fact p.Prime] [CharP K p] (s : ℕ) (hs : s = p ^ k)
    (hcard : Fintype.card K = s * s) (d u v : ι → K)
    (he : ∑ i, d i * u i ^ s * v i = 0) :
    ∑ i, d i ^ s * u i * v i ^ s = 0 := by
  have hpow (x : K) : (x ^ s) ^ s = x := by
    rw [← pow_mul, ← hcard, FiniteField.pow_card]
  have hh := congrArg (iterateFrobenius K p k) he
  simpa only [map_sum, map_mul, map_zero, iterateFrobenius_def, ← hs, hpow] using hh

end FouvryMichelCorrelation.Point

noncomputable section

namespace FouvryMichelCorrelation.Point

open Polynomial Finset

variable {K : Type*} [Field K]

def denominator (h : K) : K[X] := X * (X + C h)

def linearTerm (p : ℕ) (h : K) : K[X] := denominator h ^ (p - 1)

def constantTerm (p : ℕ) (a b h c : K) : K[X] :=
  linearTerm p h * (C b * X * denominator h + C (a * h) + C c * denominator h)

theorem scaled_equation {p : ℕ} (hp : 0 < p) (a b h c x y : K)
    (hx : x ≠ 0) (hxh : x + h ≠ 0)
    (hy : y ^ p - y = a / x - a / (x + h) + b * x + c) :
    ((denominator h).eval x * y) ^ p =
      (linearTerm p h).eval x * ((denominator h).eval x * y) +
        (constantTerm p a b h c).eval x := by
  have hd : (denominator h).eval x * (y ^ p - y) =
      b * x * (denominator h).eval x + a * h + c * (denominator h).eval x := by
    rw [hy]
    simp only [denominator, eval_mul, eval_add, eval_X, eval_C]
    field_simp
    ring
  have he : p = (p - 1) + 1 := by omega
  simp only [mul_pow, linearTerm, constantTerm, eval_mul, eval_pow, eval_add, eval_C, eval_X]
  rw [show ((denominator h).eval x) ^ p = ((denominator h).eval x) ^ (p - 1) *
    (denominator h).eval x by conv_lhs => rw [he, pow_succ]]
  linear_combination ((denominator h).eval x) ^ (p - 1) * hd

theorem denominator_degree (h : K) : (denominator h).natDegree = 2 := by
  rw [denominator, natDegree_mul X_ne_zero (X_add_C_ne_zero h), natDegree_X, natDegree_X_add_C]

theorem linearTerm_degree (p : ℕ) (h : K) :
    (linearTerm p h).natDegree = (p - 1) * 2 := by
  simp [linearTerm, natDegree_pow, denominator_degree]

theorem constantTerm_degree {p : ℕ} (hp : 0 < p) (a b h c : K) (hb : b ≠ 0) :
    (constantTerm p a b h c).natDegree = 2 * p + 1 := by
  have hd : denominator h ≠ 0 := by
    intro hz
    simpa [hz] using denominator_degree h
  have htop : (C b * X * denominator h).natDegree = 3 := by
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hb) X_ne_zero) hd,
      natDegree_C_mul hb, natDegree_X, denominator_degree]
  have hnext : (C b * X * denominator h + C (a * h)).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, htop]; decide : (C (a * h)).natDegree <
      (C b * X * denominator h).natDegree), htop]
  have hlow : (C c * denominator h).natDegree ≤ 2 := by
    simpa [denominator_degree] using (natDegree_mul_le (p := C c) (q := denominator h))
  have hfull : (C b * X * denominator h + C (a * h) + C c * denominator h).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), hnext]
  have hn : C b * X * denominator h + C (a * h) + C c * denominator h ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hfull
    omega
  rw [constantTerm, natDegree_mul (show linearTerm p h ≠ 0 from pow_ne_zero _ hd) hn, linearTerm_degree, hfull]
  omega

end FouvryMichelCorrelation.Point

end

/- Encode X^i Y^j at degree p i + (2p+1) j. In reducing Y^p, the term of degree 2p+1 in X determines the leading degree. -/

noncomputable section

namespace FouvryMichelCorrelation.Point

open Polynomial

variable {K : Type*} [Field K]

def reducedPower (p : ℕ) (hp : 2 ≤ p) (A B : K[X]) (j : ℕ) : K[X] :=
  if _hj : j < p then X ^ ((2 * p + 1) * j)
  else
    expand K p A * reducedPower p hp A B (j - p + 1) +
    expand K p B * reducedPower p hp A B (j - p)
termination_by j
decreasing_by all_goals omega

theorem reducedPower_degree {p : ℕ} (hp : 2 ≤ p) (A B : K[X])
    (hA : A.natDegree ≤ 2 * (p - 1)) (hB : B.natDegree = 2 * p + 1) (j : ℕ) :
    (reducedPower p hp A B j).natDegree = (2 * p + 1) * j ∧
      reducedPower p hp A B j ≠ 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [reducedPower]
    split_ifs with hj
    · exact ⟨natDegree_X_pow _, pow_ne_zero _ X_ne_zero⟩
    have hj' : j = (j - p) + p := by omega
    have hi := ih (j - p + 1) (by omega)
    have hk := ih (j - p) (by omega)
    have hb : B ≠ 0 := by
      intro hz
      rw [hz, natDegree_zero] at hB
      omega
    have hn := mul_ne_zero ((expand_ne_zero (by omega : 0 < p)).mpr hb) hk.2
    have ht : (expand K p B * reducedPower p hp A B (j - p)).natDegree =
        (2 * p + 1) * j := by
      rw [natDegree_mul ((expand_ne_zero (by omega : 0 < p)).mpr hb) hk.2,
        natDegree_expand, hB, hk.1]
      conv_rhs => rw [hj', Nat.mul_add]
      omega
    have hs : (expand K p A * reducedPower p hp A B (j - p + 1)).natDegree <
        (expand K p B * reducedPower p hp A B (j - p)).natDegree := by
      apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_expand, hi.1, ht]
      have hu := Nat.mul_le_mul_right p hA
      have hv : p - 1 + 1 = p := by omega
      have he : (p - 1) * p + p = p * p := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, hv]
      conv_rhs => rw [hj', Nat.mul_add]
      rw [Nat.mul_add, Nat.mul_one]
      nlinarith
    have hd := natDegree_add_eq_right_of_natDegree_lt hs
    refine ⟨hd.trans ht, ?_⟩
    intro hz
    rw [hz, natDegree_zero, ht] at hd
    have : 0 < (2 * p + 1) * j := Nat.mul_pos (by omega) (by omega)
    omega

end FouvryMichelCorrelation.Point

end

noncomputable section

namespace FouvryMichelCorrelation.Point

open Polynomial Finset

variable {K : Type*} [Field K]

def packedEval (p : ℕ) (x z : K) : K[X] →ₗ[K] K :=
  lsum (fun n => LinearMap.toSpanSingleton K K (x ^ (n / p) * z ^ (n % p)))

theorem packedEval_monomial (p n : ℕ) (x z c : K) :
    packedEval p x z (monomial n c) = c * (x ^ (n / p) * z ^ (n % p)) := by
  change (monomial n c).sum _ = _
  rw [sum_monomial_index _ _ (by simp)]
  rfl

theorem packedEval_X_pow (p n : ℕ) (x z : K) :
    packedEval p x z (X ^ n) = x ^ (n / p) * z ^ (n % p) := by
  simpa only [← smul_X_eq_monomial, one_smul, one_mul] using packedEval_monomial p n x z 1

theorem packedEval_expand_mul {p : ℕ} (hp : 0 < p) (x z : K) (A P : K[X]) :
    packedEval p x z (expand K p A * P) = A.eval x * packedEval p x z P := by
  induction A using Polynomial.induction_on' with
  | add A B ha hb => simp only [map_add, add_mul, eval_add, ha, hb]
  | monomial n a =>
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simp only [mul_add, map_add, hP, hQ]
    | monomial k b =>
      rw [expand_monomial, monomial_mul_monomial, packedEval_monomial,
        packedEval_monomial, eval_monomial]
      rw [Nat.mul_comm n p, Nat.mul_add_div hp, Nat.mul_add_mod]
      rw [pow_add]
      ring

def residuePoly (p r : ℕ) : K[X] →ₗ[K] K[X] :=
  lsum (fun n => LinearMap.toSpanSingleton K K[X]
    (if n % p = r then X ^ (n / p) else 0))

theorem residuePoly_monomial (p r n : ℕ) (c : K) :
    residuePoly p r (monomial n c) =
      if n % p = r then monomial (n / p) c else 0 := by
  change (monomial n c).sum _ = _
  rw [sum_monomial_index _ _ (by simp)]
  change c • (if n % p = r then (X : K[X]) ^ (n / p) else 0) = _
  split_ifs <;> simp [smul_X_eq_monomial]

theorem residuePoly_coeff {p : ℕ} (hp : 0 < p) {r : ℕ} (hr : r < p)
    (P : K[X]) (k : ℕ) : (residuePoly p r P).coeff k = P.coeff (r + p * k) := by
  induction P using Polynomial.induction_on' with
  | add A B ha hb => simp only [map_add, coeff_add, ha, hb]
  | monomial n c =>
    rw [residuePoly_monomial]
    by_cases he : n = r + p * k
    · subst n
      have hd : (r + p * k) / p = k := by
        rw [Nat.add_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hr, Nat.add_zero]
      have hm : (r + p * k) % p = r := by simp [Nat.mod_eq_of_lt hr]
      simp only [hm, ite_true, hd, coeff_monomial_same]
    · have hn : ¬ (n % p = r ∧ n / p = k) := by
        rintro ⟨h₁,h₂⟩
        apply he
        rw [← h₁, ← h₂, Nat.mod_add_div]
      by_cases hm : n % p = r
      · have hk : n / p ≠ k := fun h => hn ⟨hm,h⟩
        simp [hm, coeff_monomial, hk, he]
      · simp [hm, coeff_monomial, he]

theorem residuePoly_deg {p : ℕ} (hp : 0 < p) {r : ℕ} (hr : r < p) (P : K[X]) :
    p * (residuePoly p r P).natDegree ≤ P.natDegree := by
  by_cases hz : residuePoly p r P = 0
  · simp [hz]
  have h := leadingCoeff_ne_zero.mpr hz
  rw [← coeff_natDegree, residuePoly_coeff hp hr] at h
  have := le_natDegree_of_ne_zero h
  omega

theorem residuePoly_exists {p : ℕ} (hp : 0 < p) (P : K[X]) (hn : P ≠ 0) :
    ∃ j : Fin p, residuePoly p j.val P ≠ 0 := by
  refine ⟨⟨P.natDegree % p, Nat.mod_lt _ hp⟩, ?_⟩
  intro hz
  have he := residuePoly_coeff hp (Nat.mod_lt P.natDegree hp) P (P.natDegree / p)
  rw [hz, coeff_zero, Nat.mod_add_div, coeff_natDegree] at he
  exact (leadingCoeff_ne_zero.mpr hn) he.symm

theorem packedEval_eq_residues {p : ℕ} (hp : 0 < p) (x z : K) (P : K[X]) :
    packedEval p x z P = ∑ j : Fin p, (residuePoly p j.val P).eval x * z ^ j.val := by
  classical
  induction P using Polynomial.induction_on' with
  | add A B ha hb =>
    simp only [map_add, eval_add, add_mul, sum_add_distrib, ha, hb]
  | monomial n c =>
    let j : Fin p := ⟨n % p, Nat.mod_lt _ hp⟩
    rw [Finset.sum_eq_single j]
    · simp [j, residuePoly_monomial, packedEval_monomial, eval_monomial, mul_assoc]
    · intro i _ hij
      have hne : n % p ≠ i.val := fun h => hij (Fin.ext h.symm)
      simp [residuePoly_monomial, hne]
    · simp

end FouvryMichelCorrelation.Point

end

noncomputable section

namespace FouvryMichelCorrelation.Point

open Polynomial

variable {K : Type*} [Field K]

theorem packedEval_reducedPower {p : ℕ} (hp : 2 ≤ p) (A B : K[X]) (x z Y : K)
    (hz : x ^ 2 * z = Y) (hY : Y ^ p = A.eval x * Y + B.eval x) (j : ℕ) :
    packedEval p x z (reducedPower p hp A B j) = Y ^ j := by
  have hp0 : 0 < p := by omega
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [reducedPower]
    split_ifs with hj
    · rw [packedEval_X_pow, show (2 * p + 1) * j = p * (2 * j) + j by ring,
        Nat.mul_add_div hp0, Nat.div_eq_of_lt hj, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hj, pow_mul, ← mul_pow, hz]
    · rw [map_add, packedEval_expand_mul hp0, packedEval_expand_mul hp0,
        ih (j - p + 1) (by omega), ih (j - p) (by omega), pow_succ]
      conv_rhs => rw [show j = j - p + p by omega, pow_add, hY]
      ring

def encodedMonomial (p : ℕ) (hp : 2 ≤ p) (a b h c : K) (i j : ℕ) : K[X] :=
  expand K p (X ^ i) * reducedPower p hp (linearTerm p h) (constantTerm p a b h c) j

theorem encodedMonomial_data {p : ℕ} (hp : 2 ≤ p) (a b h c : K) (hb : b ≠ 0) (i j : ℕ) :
    (encodedMonomial p hp a b h c i j).natDegree = weight p i j ∧
      encodedMonomial p hp a b h c i j ≠ 0 := by
  have hR := reducedPower_degree hp (linearTerm p h) (constantTerm p a b h c)
    (by rw [linearTerm_degree, Nat.mul_comm]) (constantTerm_degree (by omega) a b h c hb) j
  have hX : expand K p ((X : K[X]) ^ i) ≠ 0 :=
    (expand_ne_zero (by omega : 0 < p)).mpr (pow_ne_zero _ X_ne_zero)
  unfold encodedMonomial
  refine ⟨?_, mul_ne_zero hX hR.2⟩
  rw [natDegree_mul hX hR.2, natDegree_expand, natDegree_X_pow, hR.1, weight, Nat.mul_comm i p]

theorem encodedMonomial_eval {p : ℕ} (hp : 2 ≤ p) (a b h c x y : K)
    (hx : x ≠ 0) (hxh : x + h ≠ 0)
    (hy : y ^ p - y = b * x + (a * h) / (x * (x + h)) + c) (i j : ℕ) :
    packedEval p x (((x + h) / x) * y) (encodedMonomial p hp a b h c i j) =
      x ^ i * ((denominator h).eval x * y) ^ j := by
  have he : y ^ p - y = a / x - a / (x + h) + b * x + c := by
    rw [hy]
    field_simp
    ring
  have hz : x ^ 2 * (((x + h) / x) * y) = (denominator h).eval x * y := by
    simp only [denominator, eval_mul, eval_add, eval_X, eval_C]
    field_simp
  rw [encodedMonomial, packedEval_expand_mul (by omega : 0 < p), eval_pow, eval_X,
    packedEval_reducedPower hp _ _ _ _ _ hz (scaled_equation (by omega) a b h c x y hx hxh he)]

end FouvryMichelCorrelation.Point

end

/- Over a field of size s², a relation among u^s v gives a polynomial vanishing at rational points by raising that relation to the s-th power. The reversed products u v^s have distinct degrees. -/

namespace FouvryMichelCorrelation.Point

open Polynomial Finset

private theorem sum_ne_zero_of_degrees {K ι : Type*} [Field K] [Fintype ι]
    (R : ι → K[X]) (d : ι → K) (hd : d ≠ 0) (hn : ∀ i, R i ≠ 0)
    (hi : Function.Injective (fun i => (R i).natDegree)) :
    ∑ i, d i • R i ≠ 0 := by
  classical
  let U := univ.filter (fun i => d i ≠ 0)
  have hu : U.Nonempty := by
    by_contra! he
    apply hd
    funext i
    by_contra hh
    have : i ∈ U := mem_filter.mpr ⟨mem_univ _, hh⟩
    simp [he] at this
  obtain ⟨m, hm, hmax⟩ := exists_max_image U (fun i => (R i).natDegree) hu
  have hm0 := (mem_filter.mp hm).2
  intro hz
  have hc := congrArg (lcoeff K (R m).natDegree) hz
  simp only [map_sum, map_smul, smul_eq_mul, map_zero, lcoeff_apply] at hc
  rw [sum_eq_single m] at hc
  · rw [coeff_natDegree] at hc
    exact (mul_ne_zero hm0 (leadingCoeff_ne_zero.mpr (hn m))) hc
  · intro i _ him
    by_cases hd0 : d i = 0
    · simp [hd0]
    have hle := hmax i (mem_filter.mpr ⟨mem_univ _, hd0⟩)
    simp [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hle (fun hh => him (hi hh)))]
  · simp

set_option maxHeartbeats 2000000 in
theorem certificate_exists {K : Type*} [Field K] [Fintype K]
    (p k : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ) (hs : s = p ^ k)
    (hcard : Fintype.card K = s * s) (hsize : (gap p + 3) ^ 2 ≤ s)
    (B : ℕ → ℕ → K[X]) (hBn : ∀ i j, B i j ≠ 0)
    (hBw : ∀ i j, (B i j).natDegree = weight p i j) :
    ∃ P : K[X], P ≠ 0 ∧ P.natDegree ≤ s ^ 2 + (2 * gap p + 3) * s ∧
      ∀ (E : K[X] →ₗ[K] K) (x y : K), (∀ i j, E (B i j) = x ^ i * y ^ j) → E P = 0 := by
  classical
  let g := gap p
  let m := s + 2 * g + 2
  let N := s * (s - 1) + m
  let I := Fin (s-g) × Fin (m+1-g)
  let L (t : I) := g + t.1.val
  let R (t : I) := g + t.2.val
  let ix := xIndex p
  let iy := fun w => w % p
  let T (t : I) (l r : ℕ) :=
    B (l * ix (L t) + r * ix (R t)) (l * iy (L t) + r * iy (R t))
  have hp := (Fact.out : p.Prime).pos
  have hL (t : I) : L t < s := by
    have ht := t.1.isLt
    dsimp [L]
    omega
  have hR (t : I) : R t ≤ m := by
    have ht := t.2.isLt
    dsimp [R]
    omega
  have wt (t : I) (l r : ℕ) : (T t l r).natDegree = l * L t + r * R t := by
    have hl := weight_indices (w := L t) hp (by dsimp [L, g]; omega)
    have hr := weight_indices (w := R t) hp (by dsimp [R, g]; omega)
    rw [show (T t l r).natDegree = _ from hBw _ _]
    calc
      _ = l * weight p (ix (L t)) (iy (L t)) + r * weight p (ix (R t)) (iy (R t)) := by
        unfold weight
        ring
      _ = _ := by rw [hl, hr]
  have hdim : Fintype.card (Fin (N+1)) < Fintype.card I := by
    simpa only [I, Fintype.card_fin, Fintype.card_prod, N, m] using square_dimension hsize
  obtain ⟨d, hd, hker⟩ := matrix_kernel
    (fun (t : I) (j : Fin (N+1)) => (T t s 1).coeff j) hdim
  have hrel : ∑ t, d t • T t s 1 = 0 := by
    ext n
    change lcoeff K n (∑ t, d t • T t s 1) = 0
    simp only [map_sum, map_smul, smul_eq_mul, lcoeff_apply]
    by_cases hn : n ≤ N
    · exact hker ⟨n, by omega⟩
    apply sum_eq_zero
    intro t _
    have hdeg : (T t s 1).natDegree ≤ N := by
      rw [wt, one_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left s (by have := hL t; omega)) (hR t)
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  let P := ∑ t, (d t ^ s) • T t 1 s
  refine ⟨P, ?_, ?_, ?_⟩
  · apply sum_ne_zero_of_degrees
    · intro hz
      apply hd
      funext t
      by_contra hh
      exact (pow_ne_zero s hh) (congrFun hz t)
    · intro t
      exact hBn _ _
    · intro t v he
      change (T t 1 s).natDegree = (T v 1 s).natDegree at he
      simp only [wt, one_mul] at he
      obtain ⟨hl, hr⟩ := frobenius_weight_inj (hL t) (hL v) he
      exact Prod.ext (Fin.ext (Nat.add_left_cancel hl)) (Fin.ext (Nat.add_left_cancel hr))
  · apply (natDegree_sum_le_of_forall_le _ _ _).trans square_weight_bound
    intro t _
    apply (natDegree_smul_le _ _).trans
    rw [wt, one_mul]
    exact Nat.add_le_add (by have := hL t; omega) (Nat.mul_le_mul_left s (hR t))
  · intro E x y hE
    let u (t : I) := x ^ ix (L t) * y ^ iy (L t)
    let v (t : I) := x ^ ix (R t) * y ^ iy (R t)
    have hv (t : I) (l r : ℕ) : E (T t l r) = u t ^ l * v t ^ r := by
      dsimp [T, u, v]
      rw [hE]
      simp only [pow_add, mul_pow, mul_comm l (ix _), mul_comm l (iy _),
        mul_comm r (ix _), mul_comm r (iy _), pow_mul]
      ring
    have hh := congrArg E hrel
    simp only [map_sum, map_smul, smul_eq_mul, map_zero, hv, pow_one] at hh
    dsimp only [P]
    simp only [map_sum, map_smul, smul_eq_mul, hv, pow_one]
    simpa only [mul_assoc] using swap_relation s hs hcard d u v (by
      simpa only [mul_assoc] using hh)

end FouvryMichelCorrelation.Point

/- Above each admissible x a nonempty fiber has p points. A polynomial of degree less than p in the fiber variable must therefore vanish coefficient by coefficient. -/

namespace FouvryMichelCorrelation.Point

open Finset Polynomial Conjectures.SieveParity.KloostermanPrimePowerWeil_aux

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
  [DecidableEq K] [Algebra (ZMod p) K]

/-- On a full fiber the specialization has p roots and degree less than p.
Scaling the variable by a nonzero denominator preserves each coefficient's vanishing. -/
private theorem coeff_zero_on_fiber (c d : K) (hd : d ≠ 0) (r : Fin p → K)
    (hc : Algebra.trace (ZMod p) K c = 0)
    (hvanish : ∀ y : K, y ^ p - y = c → ∑ j, r j * (d * y) ^ (j : ℕ) = 0)
    (j : Fin p) : r j = 0 := by
  classical
  let v := fun i : Fin p => r i * d ^ (i : ℕ)
  let Q := ofFn p v
  let T := univ.filter (fun y : K => y ^ p - y = c)
  have hcard : T.card = p := by
    simpa only [T, ZMod.card, hc, ite_true] using harcos_artinSchreier_fiber_card (ZMod p) K c
  have hzero : Q = 0 := by
    by_contra hQ
    have hle : T.card ≤ Q.natDegree := by
      apply card_le_degree_of_subset_roots
      intro y hy
      apply (mem_roots hQ).mpr
      have hy' := hvanish y (mem_filter.mp (show y ∈ T from hy)).2
      simpa only [IsRoot.def, Q, ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial,
        v, mul_pow, mul_assoc] using hy'
    rw [hcard] at hle
    exact (ofFn_natDegree_lt (Fact.out : p.Prime).pos v).not_ge hle
  have he : v j = 0 := by
    simpa only [Q, ofFn_coeff_eq_val_of_lt v j.isLt, coeff_zero] using
      congrArg (fun P : K[X] => P.coeff (j : ℕ)) hzero
  exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hd)

/-- A nonzero reduced certificate bounds the number of admissible affine points. -/
theorem point_card_le_of_certificate (S : Finset K) (f D : K → K) (R : Fin p → K[X])
    (B : ℕ) (hD : ∀ x ∈ S, D x ≠ 0) (hR : ∃ j, R j ≠ 0)
    (hdeg : ∀ j, R j ≠ 0 → p * (R j).natDegree ≤ B)
    (hvanish : ∀ x ∈ S, ∀ y : K, y ^ p - y = f x →
      ∑ j, (R j).eval x * (D x * y) ^ (j : ℕ) = 0) :
    (univ.filter (fun z : K × K => z.1 ∈ S ∧ z.2 ^ p - z.2 = f z.1)).card ≤ B := by
  classical
  obtain ⟨j, hj⟩ := hR
  let T := S.filter (fun x => Algebra.trace (ZMod p) K (f x) = 0)
  have hroots : T.card ≤ (R j).natDegree := by
    apply card_le_degree_of_subset_roots
    intro x hx
    obtain ⟨hxS, hxT⟩ := mem_filter.mp (show x ∈ T from hx)
    exact (mem_roots hj).mpr
      (coeff_zero_on_fiber (f x) (D x) (hD x hxS) (fun i => (R i).eval x)
        hxT (hvanish x hxS) j)
  calc
    _ = ∑ x ∈ S, (univ.filter (fun y : K => y ^ p - y = f x)).card := by
      have hS : (univ.filter (fun x : K => x ∈ S)) = S := by ext x; simp
      conv_rhs => rw [← hS]
      rw [card_filter, Fintype.sum_prod_type, sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ S
      · simp only [hx, true_and, ite_true, card_filter]
      · simp only [hx, false_and, ite_false, sum_const_zero]
    _ = ∑ x ∈ S, if Algebra.trace (ZMod p) K (f x) = 0 then p else 0 := by
      apply sum_congr rfl
      intro x _
      simpa only [ZMod.card] using harcos_artinSchreier_fiber_card (ZMod p) K (f x)
    _ = p * T.card := by simp [T, ← sum_filter, Nat.mul_comm]
    _ ≤ p * (R j).natDegree := Nat.mul_le_mul_left p hroots
    _ ≤ B := hdeg j hj

end FouvryMichelCorrelation.Point

namespace FouvryMichelCorrelation.Point

open Polynomial Finset

theorem square_point_bound (p k : ℕ) [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [CharP K p] (a b h c : K) (hb : b ≠ 0)
    (hs : (gap p + 3) ^ 2 ≤ p ^ k) (hcard : Fintype.card K = (p ^ k) ^ 2) :
    (univ.filter (fun z : K × K => (z.1 ≠ 0 ∧ z.1 + h ≠ 0) ∧
      z.2 ^ p - z.2 = b * z.1 + (a * h) / (z.1 * (z.1 + h)) + c)).card ≤
        (p ^ k) ^ 2 + (2 * gap p + 3) * (p ^ k) := by
  classical
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  have hp := (Fact.out : p.Prime).two_le
  have hp0 := (Fact.out : p.Prime).pos
  obtain ⟨P, hn, hd, hv⟩ := certificate_exists p k (p ^ k) rfl
    (by simpa only [pow_two] using hcard) hs (encodedMonomial p hp a b h c)
    (fun i j => (encodedMonomial_data hp a b h c hb i j).2)
    (fun i j => (encodedMonomial_data hp a b h c hb i j).1)
  let S := univ.filter (fun x : K => x ≠ 0 ∧ x + h ≠ 0)
  let f := fun x : K => b * x + (a * h) / (x * (x + h)) + c
  have upper := point_card_le_of_certificate S f (fun x => (x + h) / x)
    (fun j : Fin p => residuePoly p j.val P) _ (fun x hx => by
      obtain ⟨hx0,hxh⟩ := (mem_filter.mp hx).2
      exact div_ne_zero hxh hx0) (residuePoly_exists hp0 P hn)
    (fun j _ => (residuePoly_deg hp0 j.isLt P).trans hd) (by
      intro x hx y hy
      obtain ⟨hx0,hxh⟩ := (mem_filter.mp hx).2
      rw [← packedEval_eq_residues hp0]
      exact hv (packedEval p x (((x + h) / x) * y)) x ((denominator h).eval x * y)
        (encodedMonomial_eval hp a b h c x y hx0 hxh hy))
  simpa only [S, f, mem_filter, mem_univ, true_and] using upper

end FouvryMichelCorrelation.Point

namespace FouvryMichelCorrelation

open Finset Polynomial Conjectures.SieveParity.KloostermanPrimePowerWeil_aux

theorem bound_of_square_point_count
    (p : ℕ) [Fact p.Prime] (a b h : ZMod p) (hb : b ≠ 0) (hh : h ≠ 0)
    (H : ∀ (k : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p]
      (u v t c : K), v ≠ 0 → (Point.gap p + 3) ^ 2 ≤ p ^ k →
      Fintype.card K = (p ^ k) ^ 2 →
      (univ.filter (fun z : K × K => (z.1 ≠ 0 ∧ z.1 + t ≠ 0) ∧
        z.2 ^ p - z.2 = v * z.1 + (u * t) / (z.1 * (z.1 + t)) + c)).card ≤
          (p ^ k) ^ 2 + (2 * Point.gap p + 3) * p ^ k) :
    ‖phaseSum p a b h‖ ≤ 4 * Real.sqrt p := by
  classical
  let η := weight a b h
  have hη (f : (ZMod p)[X]) :
      η f = harcosEta b a f * harcosEta 0 (-a) (taylor (-h) f) := rfl
  have he : phaseSum p a b h = harcosEulerLogCoefficient η 1 := by
    simpa only [phaseSum, points, div_eq_mul_inv] using
      base_sum_eq_eulerLogCoefficient a b h η hη
  rw [he]
  apply euler_first_bound η (weight_coefficient_eq_zero a b h hb)
  let g := Point.gap p
  refine ⟨(g + 3) ^ 2, ((2 * g + 3 : ℕ) : ℝ) + 2, by positivity, ?_⟩
  intro k hk
  have hkpos : 0 < k := lt_of_lt_of_le (by positivity : 0 < (g + 3) ^ 2) hk
  have hk0 : 2 * k ≠ 0 := by omega
  let K := GaloisField p (2 * k)
  let _ : Fintype K := Fintype.ofFinite K
  let _ : DecidableEq K := Classical.decEq K
  let φ := algebraMap (ZMod p) K
  have hs : 1 ≤ p ^ k := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hsize : Fintype.card K = (p ^ k) ^ 2 := by
    simpa only [K, Nat.card_eq_fintype_card, ← pow_mul, mul_comm k 2] using
      GaloisField.card p (2 * k) hk0
  have hk' : (g + 3) ^ 2 ≤ p ^ k := by
    exact hk.trans ((Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)
  have hpoint (c : K) :
      ((univ.filter (fun z : K × K => (z.1 ≠ 0 ∧ z.1 + φ h ≠ 0) ∧
        z.2 ^ p - z.2 = φ b * z.1 + (φ a * φ h) / (z.1 * (z.1 + φ h)) + c)).card : ℝ) ≤
        ((p ^ k : ℕ) : ℝ) ^ 2 + (↑(2 * g + 3 : ℕ) : ℝ) * ↑(p ^ k : ℕ) := by
    exact_mod_cast H k K (φ a) (φ b) (φ h) c ((map_ne_zero φ).mpr hb) hk' hsize
  have hn := norm_trace_phase_of_point_upper (p := p) (φ a) (φ b) (φ h)
    ((map_ne_zero φ).mpr hh) (p ^ k) hs hsize (↑(2 * g + 3 : ℕ) : ℝ) hpoint
  rw [← galoisField_sum_eq_eulerLogCoefficient (2 * k) hk0 a b h η hη]
  simpa only [div_eq_mul_inv, Nat.cast_pow] using hn

end FouvryMichelCorrelation
